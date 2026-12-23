// SPDX-License-Identifier: GPL-3.0-or-later

#include "path.h"

#include <atomic>
#include <cerrno>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <dirent.h>
#include <fcntl.h>
#if __has_include(<linux/openat2.h>)
#include <linux/openat2.h>
#endif
#include <mutex>
#include <string>
#include <string_view>
#include <sys/file.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/xattr.h>
#include <unistd.h>
#include <vector>

#include "darwin.h"
#include "log.h"
#include "open_guard.h"

namespace idroid::path {
namespace {

char g_root[kMax];
char g_shm[kMax + 32];
size_t g_root_len;
char g_cwd[kMax] = "/";
// A thread's own working directory (__pthread_chdir, __pthread_fchdir), or empty: the
// process's. Relative paths the thread names are taken from it while it has one.
thread_local std::string t_cwd;

// Appends component c (length n) to the guest path buffer p (length *len).
bool append(char* p, size_t* len, const char* c, size_t n) {
  if (*len + 1 + n + 1 > kMax) return false;
  if (*len == 0 || p[*len - 1] != '/') p[(*len)++] = '/';
  memcpy(p + *len, c, n);
  *len += n;
  p[*len] = 0;
  return true;
}

void pop(char* p, size_t* len) {
  while (*len > 1 && p[*len - 1] != '/') --*len;
  if (*len > 1) --*len;
  p[*len] = 0;
}

bool to_host(const char* guest, char* host) {
  size_t n = strlen(guest);
  if (g_root_len + n + 1 > kMax) return false;
  memcpy(host, g_root, g_root_len);
  memcpy(host + g_root_len, guest, n + 1);
  return true;
}

constexpr std::string_view kHardLinkDirName = ".idroid-links";
constexpr std::string_view kHardLinkDirSeg = "/.idroid-links/";

enum class ContainerKind { kNone, kAppData, kPluginData, kAppGroup };

struct ContainerRoot {
  ContainerKind kind = ContainerKind::kNone;
  size_t host_end = 0;  // offset into host_path right after <UUID>
};

const char* host_to_guest_rel(const char* host_path) {
  if (!g_root_len || !host_path) return nullptr;
  if (g_root_len == 1 && g_root[0] == '/') return host_path[0] == '/' ? host_path : nullptr;
  if (strncmp(host_path, g_root, g_root_len) != 0 || host_path[g_root_len] != '/') return nullptr;
  return host_path + g_root_len;
}

ContainerRoot parse_container(const char* host_path) {
  const char* rel = host_to_guest_rel(host_path);
  if (!rel) return {};
  const size_t base = static_cast<size_t>(rel - host_path);
  struct Prefix {
    std::string_view str;
    ContainerKind kind;
  };
  static constexpr Prefix kPrefixes[] = {
      {"/private/var/mobile/Containers/Data/Application/", ContainerKind::kAppData},
      {"/private/var/mobile/Containers/Data/PluginKitPlugin/", ContainerKind::kPluginData},
      {"/private/var/mobile/Containers/Shared/AppGroup/", ContainerKind::kAppGroup},
      {"/private/var/containers/Data/Application/", ContainerKind::kAppData},
      {"/private/var/containers/Data/PluginKitPlugin/", ContainerKind::kPluginData},
      {"/private/var/containers/Shared/AppGroup/", ContainerKind::kAppGroup},
  };
  const std::string_view rsv(rel);
  for (const auto& p : kPrefixes) {
    if (!rsv.starts_with(p.str)) continue;
    const char* id = rel + p.str.size();
    if (!*id || *id == '/') return {};
    const char* slash = strchr(id, '/');
    const size_t id_len = slash ? static_cast<size_t>(slash - id) : strlen(id);
    if (id_len == 0 || (id_len == 1 && id[0] == '.') ||
        (id_len == 2 && id[0] == '.' && id[1] == '.'))
      return {};
    return {p.kind, base + p.str.size() + id_len};
  }
  return {};
}

bool is_container_ancestor(const char* host_path) {
  const char* rel = host_to_guest_rel(host_path);
  if (!rel) return false;
  std::string_view rsv(rel);
  while (rsv.size() > 1 && rsv.back() == '/') rsv.remove_suffix(1);
  if (rsv == "/") return true;
  static constexpr std::string_view kBases[] = {
      "/private/var/mobile/Containers/Data/Application",
      "/private/var/mobile/Containers/Data/PluginKitPlugin",
      "/private/var/mobile/Containers/Shared/AppGroup",
      "/private/var/containers/Data/Application",
      "/private/var/containers/Data/PluginKitPlugin",
      "/private/var/containers/Shared/AppGroup",
  };
  for (std::string_view b : kBases) {
    if (b == rsv || (b.starts_with(rsv) && b[rsv.size()] == '/')) return true;
  }
  return false;
}

bool same_container(const char* a, const ContainerRoot& ca, const char* b, const ContainerRoot& cb) {
  return ca.kind != ContainerKind::kNone && ca.host_end == cb.host_end &&
         memcmp(a, b, ca.host_end) == 0;
}

bool is_in_hardlink_dir(const char* host_path, const ContainerRoot& cr) {
  const char* tail = host_path + cr.host_end;
  if (tail[0] != '/') return false;
  if (strncmp(tail + 1, kHardLinkDirName.data(), kHardLinkDirName.size()) != 0) return false;
  const char after = tail[1 + kHardLinkDirName.size()];
  return after == '\0' || after == '/';
}

bool parse_backing_ino(const char* host_path, const ContainerRoot& cr, ino_t* ino_out) {
  const char* tail = host_path + cr.host_end;
  if (strncmp(tail, kHardLinkDirSeg.data(), kHardLinkDirSeg.size()) != 0) return false;
  const char* digits = tail + kHardLinkDirSeg.size();
  if (!*digits) return false;
  uint64_t val = 0;
  for (const char* p = digits; *p; ++p) {
    if (*p < '0' || *p > '9') return false;
    const uint64_t d = static_cast<uint64_t>(*p - '0');
    if (val > (UINT64_MAX - d) / 10) return false;
    val = val * 10 + d;
  }
  if (ino_out) *ino_out = static_cast<ino_t>(val);
  return true;
}

// Whether an alias in `alias_path` (container `ca`) may validly reference a backing file in
// `body_path` (container `cb`): either the same container, or a shared AppGroup backing store
// referenced by an app/plugin container (preserving app-to-app sandbox isolation).
bool alias_matches_backing_container(const char* alias_path, const ContainerRoot& ca,
                                     const char* body_path, const ContainerRoot& cb) {
  if (same_container(alias_path, ca, body_path, cb)) return true;
  return cb.kind == ContainerKind::kAppGroup &&
         (ca.kind == ContainerKind::kAppData || ca.kind == ContainerKind::kPluginData);
}

constexpr size_t kSysCacheSlots = 1024;
struct alignas(64) SysCacheSlot {
  std::atomic_flag busy{};
  bool valid{false};
  uint8_t kind{0};  // 1 = dir, 2 = symlink
  uint16_t klen{0};
  uint16_t tlen{0};
  uint64_t hash{0};
  char key[256];
  char target[256];
};
SysCacheSlot g_sys_cache[kSysCacheSlots];

uint64_t fnv1a(const char* s, size_t n) {
  uint64_t h = 14695981039346656037ull;
  for (size_t i = 0; i < n; ++i) {
    h ^= static_cast<uint8_t>(s[i]);
    h *= 1099511628211ull;
  }
  return h;
}

bool has_prefix(const char* s, size_t len, const char* p, size_t plen) {
  return len >= plen && memcmp(s, p, plen) == 0 && (len == plen || s[plen] == '/');
}

bool is_cacheable_system_prefix(const char* guest, size_t len) {
  if (len < 4 || len >= 256 || guest[0] != '/') return false;
  if (has_prefix(guest, len, "/System", 7)) {
    // is_macos_sealed_guest_path already excludes the writable mounts.
    if (has_prefix(guest, len, "/System/Library/Caches", 22)) return false;
    return true;
  }
  if (has_prefix(guest, len, "/usr", 4)) {
    if (has_prefix(guest, len, "/usr/local", 10)) return false;
    return true;
  }
  return has_prefix(guest, len, "/bin", 4) || has_prefix(guest, len, "/sbin", 5);
}

bool sys_cache_lookup(const char* key, size_t klen, uint64_t h, uint8_t* kind_out,
                      char* target_out, size_t* tlen_out) {
  SysCacheSlot& slot = g_sys_cache[h & (kSysCacheSlots - 1)];
  if (slot.busy.test_and_set(std::memory_order_acquire)) return false;
  bool hit = false;
  if (slot.valid && slot.hash == h && slot.klen == klen && memcmp(slot.key, key, klen) == 0) {
    if (slot.kind == 1) {
      *kind_out = 1;
      hit = true;
    } else if (slot.kind == 2 && slot.tlen < 256) {
      *kind_out = 2;
      if (tlen_out) *tlen_out = slot.tlen;
      memcpy(target_out, slot.target, slot.tlen + 1);
      hit = true;
    }
  }
  slot.busy.clear(std::memory_order_release);
  return hit;
}

void sys_cache_insert(const char* key, size_t klen, uint64_t h, uint8_t kind,
                      const char* target, size_t tlen) {
  if (klen >= 256 || (kind == 2 && tlen >= 256)) return;
  SysCacheSlot& slot = g_sys_cache[h & (kSysCacheSlots - 1)];
  if (slot.busy.test_and_set(std::memory_order_acquire)) return;
  slot.valid = false;
  slot.hash = h;
  slot.klen = static_cast<uint16_t>(klen);
  slot.kind = kind;
  memcpy(slot.key, key, klen + 1);
  if (kind == 2) {
    slot.tlen = static_cast<uint16_t>(tlen);
    memcpy(slot.target, target, tlen + 1);
  } else {
    slot.tlen = 0;
  }
  slot.valid = true;
  slot.busy.clear(std::memory_order_release);
}

}  // namespace

void set_root(const char* r_in) {
  // Absolute: host paths read back from /proc/self/fd are matched against it.
  char abs[kMax];
  const char* r = realpath(r_in, abs) ? abs : r_in;
  g_root_len = strlen(r);
  while (g_root_len > 1 && r[g_root_len - 1] == '/') --g_root_len;
  memcpy(g_root, r, g_root_len);
  g_root[g_root_len] = 0;
  if (!g_shm[0]) snprintf(g_shm, sizeof g_shm, "%s/../.ikernel-shm", g_root);
  for (SysCacheSlot& slot : g_sys_cache) slot.valid = false;
}

const char* root() { return g_root; }
size_t root_len() { return g_root_len; }

void set_shm_parent(const char* dir) {
  char abs[kMax];
  snprintf(g_shm, sizeof g_shm, "%s/.ikernel-shm", realpath(dir, abs) ? abs : dir);
}

const char* shm_dir() { return g_shm; }
const char* cwd() { return t_cwd.empty() ? g_cwd : t_cwd.c_str(); }
const char* process_cwd() { return g_cwd; }

void thread_cwd_clear() { t_cwd.clear(); }

void fork_child() {
  // XNU's fdcopy: a child forked by a thread with a directory of its own starts there.
  if (t_cwd.empty()) return;
  strcpy(g_cwd, t_cwd.c_str());
  t_cwd.clear();
}

// Use only on hosts known to allow openat2 (some Android syscall filters
// predate it). Check the entire spelling on every lookup. In particular, no
// cached assumption about a writable directory survives a rename or symlink
// replacement. Resolving symlinks still requires the guest-root rules below.
static bool direct_lookup(const char* path, size_t n, bool follow_last, char* host,
                          struct stat* st_out, bool* have_st) {
#if defined(SYS_openat2) && defined(RESOLVE_NO_SYMLINKS)
  if (!darwin::g_macos_ssv || path[0] != '/' || n < 10 || path[n - 1] == '/') return false;
  if (strstr(path, "/.idroid-links") != nullptr) return false;
  if (strncmp(path, "/Users/", 7) && strncmp(path, "/Applications/", 14) &&
      strncmp(path, "/Library/", 9) && strncmp(path, "/private/var/", 13)) return false;
  for (size_t i = 0; i < n; ++i) {
    if (path[i] == 0) return false;
    if (path[i] != '/') continue;
    const char* s = path + i + 1;
    if (*s == '/' || (*s == '.' && (!s[1] || s[1] == '/' ||
        (s[1] == '.' && (!s[2] || s[2] == '/'))))) return false;
  }
  if (!to_host(path, host)) return false;
  struct open_how how{};
  how.flags = O_PATH | O_CLOEXEC;
  // O_PATH | O_NOFOLLOW may pin a final symlink itself, never its target.
  if (!follow_last) how.flags |= O_NOFOLLOW;
  how.resolve = RESOLVE_NO_SYMLINKS;
  // change_fd and fork may neither replace nor inherit the temporary
  // descriptor. Never wait here: the caller can already hold a lock that
  // fork takes after the open guard. The walker needs no descriptor.
  std::unique_lock guard(trap::g_open_lock, std::try_to_lock);
  if (!guard || trap::g_execing) return false;
  int fd = static_cast<int>(syscall(SYS_openat2, AT_FDCWD, host, &how, sizeof how));
  if (fd < 0) return false;
  if (follow_last && st_out && have_st) *have_st = fstat(fd, st_out) == 0;
  close(fd);
  return true;
#else
  return false;
#endif
}

static int resolve_impl(const char* guest, bool follow_last, char* host_out, char* guest_out,
                        const char* base, bool no_link_anywhere,
                        struct stat* st_out, bool* have_st) {
  if (have_st) *have_st = false;
  if (!guest) return darwin::EFAULT_;
  // pending: the rest of the path still to walk; out: the resolved guest prefix.
  char pending[kMax], out[kMax], link[kMax], tmp[kMax];
  size_t plen = strlen(guest);
  if (plen >= kMax) return darwin::ENAMETOOLONG_;
  if (plen == 0) return darwin::ENOENT_;
  memcpy(pending, guest, plen);
  pending[plen] = 0;
  if (g_direct_lookup && !no_link_anywhere &&
      direct_lookup(pending, plen, follow_last, tmp, st_out, have_st)) {
    if (guest_out) memcpy(guest_out, pending, plen + 1);
    memcpy(host_out, tmp, g_root_len + plen + 1);
    ILOG(kPath, "path %s -> %s", pending, host_out);
    return 0;
  }
  // "/.nofollow/" (XNU vfs_lookup.c lookup_check_for_resolve_prefix) strips the prefix
  // and sets CN_NOFOLLOW_ANY: any symlink encountered during traversal fails with ELOOP
  // (including the final component when follow_last is true), while calls that do not
  // follow the final component (lstat, unlink, rename, open(O_SYMLINK), ...) still
  // address a final symlink itself. Bare "/.nofollow/" resolves to "/".
  static constexpr char kNoFollow[] = "/.nofollow/";
  bool prefixed = false;
  if (plen >= sizeof kNoFollow - 1 && !memcmp(pending, kNoFollow, sizeof kNoFollow - 1)) {
    memmove(pending + 1, pending + sizeof kNoFollow - 1, plen - (sizeof kNoFollow - 1) + 1);
    pending[0] = '/';
    prefixed = true;
  }
  size_t olen;
  if (guest[0] == '/') {
    out[0] = '/'; out[1] = 0; olen = 1;
  } else {
    const char* b = base ? base : cwd();
    olen = strlen(b);
    memcpy(out, b, olen + 1);
  }
  int links = 0;
  size_t pos = 0;
  while (true) {
    while (pending[pos] == '/') ++pos;
    if (!pending[pos]) break;
    size_t end = pos;
    while (pending[end] && pending[end] != '/') ++end;
    size_t n = end - pos;
    bool last = true;
    for (size_t k = end; pending[k]; ++k)
      if (pending[k] != '/') { last = false; break; }
    // "." and ".." are entries of a directory: what they follow has to be one. A file
    // before them is ENOTDIR, as XNU's namei answers, and one that is not there ENOENT.
    if ((n == 1 && pending[pos] == '.') || (n == 2 && pending[pos] == '.' && pending[pos + 1] == '.')) {
      if (!to_host(out, tmp)) return darwin::ENAMETOOLONG_;
      struct stat st;
      if (lstat(tmp, &st) != 0) return darwin::err(errno);
      if (!S_ISDIR(st.st_mode)) return darwin::ENOTDIR_;
      if (n == 2) pop(out, &olen);
      pos = end;
      continue;
    }
    size_t saved = olen;
    if (!append(out, &olen, pending + pos, n)) return darwin::ENAMETOOLONG_;
    if (n == kHardLinkDirName.size() &&
        memcmp(pending + pos, kHardLinkDirName.data(), n) == 0) {
      if (!to_host(out, tmp)) return darwin::ENAMETOOLONG_;
      const ContainerRoot cr = parse_container(tmp);
      if (cr.kind != ContainerKind::kNone && is_in_hardlink_dir(tmp, cr))
        return darwin::ENOENT_;
    }
    pos = end;
    if (last && !follow_last) break;
    // A lookup that may pass through no link is left to the walk below, which answers it.
    const bool cacheable = !prefixed && !no_link_anywhere && darwin::is_macos_sealed_guest_path(out) &&
                           is_cacheable_system_prefix(out, olen);
    uint64_t ch = 0;
    ssize_t ln = 0;
    if (cacheable) {
      ch = fnv1a(out, olen);
      uint8_t ckind = 0;
      size_t clen = 0;
      if (sys_cache_lookup(out, olen, ch, &ckind, link, &clen)) {
        if (ckind == 1 && (!last || !st_out)) continue;
        if (ckind == 2) {
          ln = static_cast<ssize_t>(clen);
          goto follow_link;
        }
      }
    }
    if (!to_host(out, tmp)) return darwin::ENAMETOOLONG_;
    struct stat st;
    if (lstat(tmp, &st) != 0) {
      // Once an intermediate component does not exist (ENOENT), none of its
      // descendants can be symlinks. Append the remaining normalized components
      // without issuing redundant lstat() calls unless "." or ".." appears,
      // which keeps existing traversal semantics intact.
      if (!last && errno == ENOENT) {
        size_t rp = pos;
        bool has_dot = false;
        while (pending[rp]) {
          while (pending[rp] == '/') ++rp;
          if (!pending[rp]) break;
          size_t re = rp;
          while (pending[re] && pending[re] != '/') ++re;
          size_t rn = re - rp;
          if ((rn == 1 && pending[rp] == '.') ||
              (rn == 2 && pending[rp] == '.' && pending[rp + 1] == '.')) {
            has_dot = true;
            break;
          }
          rp = re;
        }
        if (!has_dot) {
          while (pending[pos]) {
            while (pending[pos] == '/') ++pos;
            if (!pending[pos]) break;
            size_t re = pos;
            while (pending[re] && pending[re] != '/') ++re;
            if (!append(out, &olen, pending + pos, re - pos)) return darwin::ENAMETOOLONG_;
            pos = re;
          }
          break;
        }
      }
      continue;
    }
    if (!S_ISLNK(st.st_mode)) {
      if (cacheable && S_ISDIR(st.st_mode)) sys_cache_insert(out, olen, ch, 1, nullptr, 0);
      if (last && follow_last && st_out && have_st) {
        *st_out = st;
        *have_st = true;
      }
      continue;
    }
    // A lookup that may not pass through a link at all stops at the first one it meets in
    // the middle of the path, the way XNU's namei answers FSOPT_NOFOLLOW_ANY. A path
    // under "/.nofollow/" (that prefix taken off above) passes through none: that is
    // XNU's own rule (vfs_lookup.c), and the one main's resolver keeps as well.
    // An internal hard-link alias stands for a regular file, not a guest symlink, so
    // it is still traversed under "/.nofollow/" and NOFOLLOW_ANY, and keeps the alias's
    // own guest path rather than exposing .idroid-links/<inode>.
    {
      char alias_body[kMax];
      const bool is_alias = hardlink_alias(tmp, alias_body);
      if ((prefixed || no_link_anywhere) && !is_alias) return darwin::ELOOP_;
      if (is_alias) {
        if (!last) return darwin::ENOTDIR_;
        if (guest_out) memcpy(guest_out, out, olen + 1);
        for (int retry = 0; retry < 4; ++retry) {
          struct stat ast{};
          if (lstat(alias_body, &ast) == 0 && S_ISREG(ast.st_mode)) {
            if (st_out && have_st) {
              *st_out = ast;
              *have_st = true;
            }
            break;
          }
          if (st_out && have_st) *have_st = false;
          if (!hardlink_alias(tmp, alias_body)) break;
        }
        memcpy(host_out, alias_body, strlen(alias_body) + 1);
        ILOG(kPath, "path %s -> %s", guest, host_out);
        return 0;
      }
    }
    if (++links > 32) return darwin::ELOOP_;
    ln = readlink(tmp, link, sizeof link - 1);
    if (ln <= 0) continue;
    link[ln] = 0;
    if (cacheable) sys_cache_insert(out, olen, ch, 2, link, static_cast<size_t>(ln));
    goto do_rewrite;
  follow_link:
    if (prefixed || no_link_anywhere || ++links > 32) return darwin::ELOOP_;
  do_rewrite:
    // New pending = link target + rest of the old pending.
    size_t rest = strlen(pending + pos);
    if (static_cast<size_t>(ln) + rest + 1 >= kMax) return darwin::ENAMETOOLONG_;
    memmove(pending + ln, pending + pos, rest + 1);
    memcpy(pending, link, ln);
    pos = 0;
    if (link[0] == '/') { out[0] = '/'; out[1] = 0; olen = 1; }
    else { olen = saved; out[olen] = 0; if (olen == 0) { out[0] = '/'; out[1] = 0; olen = 1; } }
  }
  if (guest_out) memcpy(guest_out, out, olen + 1);
  // Device nodes are the host's (null, zero, random, urandom, tty, ...).
  if (strncmp(out, "/dev/", 5) == 0 && olen < kMax) {
    if (have_st) *have_st = false;
    // Darwin names a PTY slave /dev/ttysNNN; the host's is /dev/pts/N.
    // (The master, /dev/ptmx, and a slave named /dev/pts/N already pass
    // through unchanged.) The guest name stays /dev/ttysNNN.
    if (strncmp(out, "/dev/ttys", 9) == 0 && out[9]) {
      unsigned ptn = 0;
      bool digits = true;
      for (const char* p = out + 9; *p; ++p) {
        if (*p < '0' || *p > '9' || ptn > 1000000u) { digits = false; break; }
        ptn = ptn * 10 + static_cast<unsigned>(*p - '0');
      }
      if (digits) {
        snprintf(host_out, kMax, "/dev/pts/%u", ptn);
        return 0;
      }
    }
    memcpy(host_out, out, olen + 1);
    return 0;
  }
  if (!to_host(out, host_out)) return darwin::ENAMETOOLONG_;
  ILOG(kPath, "path %s -> %s", guest, host_out);
  return 0;
}

int fd_guest_path(int fd, char* out, char* sealed_host) {
  char proc[64], host[kMax];
  format_proc_self_fd(proc, sizeof proc, fd);
  ssize_t n = readlink(proc, host, sizeof host);
  if (n <= 0) return darwin::EBADF_;
  if (n == sizeof host) return darwin::ENAMETOOLONG_;
  host[n] = 0;
  if (hardlink_fd_guest_path(fd, host, out, kMax)) {
    if (sealed_host) sealed_host[0] = 0;
    return 0;
  }
  const bool rooted = strip_root(host, out);
  if (!rooted) strcpy(out, host);
  if (sealed_host) {
    // The kernel's path to an open directory is already canonical. Keep
    // mutable paths, virtual devices and unlinked directories on the walk.
    if (rooted && darwin::is_macos_sealed_guest_path(out) &&
        is_cacheable_system_prefix(out, strlen(out)) && !std::string_view(host).ends_with(" (deleted)"))
      memcpy(sealed_host, host, n + 1);
    else
      sealed_host[0] = 0;
  }
  return 0;
}

static int set_cwd(const char* resolved, const struct stat& st, bool thread) {
  if (!S_ISDIR(st.st_mode)) return darwin::ENOTDIR_;
  if (thread) t_cwd = resolved;
  else strcpy(g_cwd, resolved);
  return 0;
}

int chdir_fd(int fd, bool thread) {
  char guest[kMax], sealed[kMax];
  if (int e = fd_guest_path(fd, guest, sealed)) return e;
  if (!sealed[0]) return chdir(guest, thread);
  struct stat st;
  // The caller can replace fd after the path read. Check that same sealed path.
  if (stat(sealed, &st) != 0) return darwin::err(errno);
  return set_cwd(guest, st, thread);
}

int chdir(const char* guest, bool thread) {
  char host[kMax], resolved[kMax];
  struct stat st;
  bool have_st;
  if (int e = resolve_impl(guest, true, host, resolved, nullptr, false, &st, &have_st)) return e;
  if (!have_st && stat(host, &st) != 0) return darwin::err(errno);
  return set_cwd(resolved, st, thread);
}

int resolve(const char* guest, bool follow_last, char* host_out, char* guest_out,
            const char* base, bool no_link_anywhere) {
  return resolve_impl(guest, follow_last, host_out, guest_out, base, no_link_anywhere,
                      nullptr, nullptr);
}

int resolve_stat(const char* guest, bool follow_last, char* host_out, struct stat* st_out,
                 bool* have_st, const char* base, char* guest_out) {
  return resolve_impl(guest, follow_last, host_out, guest_out, base, false, st_out, have_st);
}

namespace {

// Serializes all container hard-link mutations across threads and processes using a
// dedicated host-only lock file tied to the shared firmware root (independent of per-boot
// --scratch directories). If the parent of g_root is not writable, falls back to a single
// root-shared lock inside private/var/mobile/Containers rather than per-boot g_shm, and
// fails the mutation if neither root-shared lock can be acquired. Never opens, closes, or
// flocks guest inodes, so guest flock(2)/O_EXLOCK cannot deadlock and POSIX F_SETLK
// record locks are never dropped by a temporary close().
class HardlinkLock {
 public:
  HardlinkLock() : open_guard_(trap::g_open_lock) {
    char lock_path[kMax + 64];
    if (g_root_len > 1) {
      snprintf(lock_path, sizeof lock_path, "%s.idroid-hardlinks.lock", g_root);
      fd_ = open(lock_path, O_CREAT | O_RDWR | O_CLOEXEC, 0600);
      if (fd_ < 0) {
        snprintf(lock_path, sizeof lock_path,
                 "%s/private/var/mobile/Containers/.idroid-hardlinks.lock", g_root);
        fd_ = open(lock_path, O_CREAT | O_RDWR | O_CLOEXEC, 0600);
      }
      if (fd_ < 0 && errno == ENOENT) {
        snprintf(lock_path, sizeof lock_path,
                 "%s/private/var/containers/.idroid-hardlinks.lock", g_root);
        fd_ = open(lock_path, O_CREAT | O_RDWR | O_CLOEXEC, 0600);
      }
    } else if (g_root_len == 1 && g_root[0] == '/') {
      fd_ = open("/private/var/mobile/Containers/.idroid-hardlinks.lock",
                 O_CREAT | O_RDWR | O_CLOEXEC, 0600);
      if (fd_ < 0 && errno == ENOENT) {
        fd_ = open("/private/var/containers/.idroid-hardlinks.lock",
                   O_CREAT | O_RDWR | O_CLOEXEC, 0600);
      }
    }
    if (fd_ < 0) {
      err_ = errno ? errno : EACCES;
      return;
    }
    while (flock(fd_, LOCK_EX) != 0) {
      if (errno == EINTR) continue;
      err_ = errno;
      close(fd_);
      fd_ = -1;
      return;
    }
  }
  ~HardlinkLock() {
    if (fd_ >= 0) close(fd_);
  }
  HardlinkLock(const HardlinkLock&) = delete;
  HardlinkLock& operator=(const HardlinkLock&) = delete;
  bool ok() const { return fd_ >= 0; }
  int err() const { return err_; }

 private:
  Hold open_guard_;
  int fd_ = -1;
  int err_ = 0;
};

enum HardlinkState : uint8_t {
  kHlCommitted = 0,
  kHlPendingAdd = 1,
  kHlPendingRemove = 2,
  kHlUnlinkedHint = 3,
  kHlPendingPromote = 4,  // alias_ino == 0, guest_path == old_body_guest
};

struct HardlinkEntry {
  uint64_t alias_ino = 0;
  uint8_t state = kHlCommitted;
  std::string guest_path;
};

struct HardlinkMeta {
  std::vector<HardlinkEntry> entries;

  uint32_t live_count() const {
    uint32_t count = 0;
    for (const auto& e : entries) {
      if (e.state == kHlCommitted || e.state == kHlPendingRemove) ++count;
    }
    return count;
  }

  bool has_pending() const {
    for (const auto& e : entries) {
      if (e.state == kHlPendingAdd || e.state == kHlPendingRemove ||
          e.state == kHlPendingPromote)
        return true;
    }
    return false;
  }
};

constexpr size_t kHardlinkMetaHeaderBytes = 12;
constexpr size_t kHardlinkEntryHeaderBytes = 12;
constexpr size_t kHardlinkMetaMaxBytes = 65536;

bool encode_hardlink_meta(const HardlinkMeta& meta, std::vector<uint8_t>* out) {
  if (meta.entries.size() > UINT16_MAX) return false;
  size_t total = kHardlinkMetaHeaderBytes;
  for (const auto& e : meta.entries) {
    if (e.guest_path.empty() || e.guest_path.size() >= kMax || e.guest_path.size() > UINT16_MAX)
      return false;
    total += kHardlinkEntryHeaderBytes + e.guest_path.size();
    if (total > kHardlinkMetaMaxBytes) return false;
  }
  out->resize(total);
  uint8_t* p = out->data();
  const uint32_t magic = darwin::kHardLinksMagic;
  const uint32_t live = meta.live_count();
  const uint16_t count = static_cast<uint16_t>(meta.entries.size());
  const uint16_t flags = 0;
  memcpy(p + 0, &magic, 4);
  memcpy(p + 4, &live, 4);
  memcpy(p + 8, &count, 2);
  memcpy(p + 10, &flags, 2);
  size_t off = kHardlinkMetaHeaderBytes;
  for (const auto& e : meta.entries) {
    const uint64_t ino = e.alias_ino;
    const uint16_t plen = static_cast<uint16_t>(e.guest_path.size());
    memcpy(p + off, &ino, 8);
    p[off + 8] = e.state;
    p[off + 9] = 0;
    memcpy(p + off + 10, &plen, 2);
    memcpy(p + off + 12, e.guest_path.data(), plen);
    off += kHardlinkEntryHeaderBytes + plen;
  }
  return true;
}

bool decode_hardlink_meta(const uint8_t* data, size_t n, HardlinkMeta* out) {
  if (n < kHardlinkMetaHeaderBytes) return false;
  uint32_t magic = 0, live = 0;
  uint16_t count = 0, flags = 0;
  memcpy(&magic, data + 0, 4);
  memcpy(&live, data + 4, 4);
  memcpy(&count, data + 8, 2);
  memcpy(&flags, data + 10, 2);
  (void)live;
  (void)flags;
  if (magic != darwin::kHardLinksMagic) return false;
  HardlinkMeta parsed;
  parsed.entries.reserve(count);
  size_t off = kHardlinkMetaHeaderBytes;
  for (uint16_t i = 0; i < count; ++i) {
    if (off + kHardlinkEntryHeaderBytes > n) return false;
    uint64_t ino = 0;
    uint16_t plen = 0;
    memcpy(&ino, data + off, 8);
    const uint8_t state = data[off + 8];
    memcpy(&plen, data + off + 10, 2);
    off += kHardlinkEntryHeaderBytes;
    if (state > kHlPendingPromote || plen == 0 || plen >= kMax || off + plen > n) return false;
    HardlinkEntry e;
    e.alias_ino = ino;
    e.state = state;
    e.guest_path.assign(reinterpret_cast<const char*>(data + off), plen);
    off += plen;
    parsed.entries.push_back(std::move(e));
  }
  if (off != n) return false;
  *out = std::move(parsed);
  return true;
}

int read_hardlink_meta_path(const char* body, HardlinkMeta* out) {
  uint8_t buf[4096];
  ssize_t n = lgetxattr(body, darwin::kHardLinks, buf, sizeof buf);
  if (n >= 0) return decode_hardlink_meta(buf, static_cast<size_t>(n), out) ? 0 : EIO;
  if (errno != ERANGE) return errno;
  ssize_t need = lgetxattr(body, darwin::kHardLinks, nullptr, 0);
  if (need < 0) return errno;
  if (static_cast<size_t>(need) > kHardlinkMetaMaxBytes) return EIO;
  std::vector<uint8_t> big(static_cast<size_t>(need));
  n = lgetxattr(body, darwin::kHardLinks, big.data(), big.size());
  if (n < 0) return errno;
  return decode_hardlink_meta(big.data(), static_cast<size_t>(n), out) ? 0 : EIO;
}

int read_hardlink_meta_fd(int fd, HardlinkMeta* out) {
  uint8_t buf[4096];
  ssize_t n = fgetxattr(fd, darwin::kHardLinks, buf, sizeof buf);
  if (n >= 0) return decode_hardlink_meta(buf, static_cast<size_t>(n), out) ? 0 : EIO;
  if (errno != ERANGE) return errno;
  ssize_t need = fgetxattr(fd, darwin::kHardLinks, nullptr, 0);
  if (need < 0) return errno;
  if (static_cast<size_t>(need) > kHardlinkMetaMaxBytes) return EIO;
  std::vector<uint8_t> big(static_cast<size_t>(need));
  n = fgetxattr(fd, darwin::kHardLinks, big.data(), big.size());
  if (n < 0) return errno;
  return decode_hardlink_meta(big.data(), static_cast<size_t>(n), out) ? 0 : EIO;
}

int write_hardlink_meta(const char* body, const HardlinkMeta& meta) {
  std::vector<uint8_t> encoded;
  if (!encode_hardlink_meta(meta, &encoded)) return EMLINK;
  if (lsetxattr(body, darwin::kHardLinks, encoded.data(), encoded.size(), 0) == 0) return 0;
  return (errno == ENOSPC || errno == E2BIG) ? EMLINK : errno;
}

void cleanup_empty_hardlink_dir(const char* body_path) {
  const char* slash = strrchr(body_path, '/');
  if (!slash) return;
  std::string dir(body_path, static_cast<size_t>(slash - body_path));
  (void)rmdir(dir.c_str());
}

bool alias_link_live_at(const char* alias_host, uint64_t want_alias_ino,
                        const char* want_body_guest) {
  struct stat lst{};
  if (lstat(alias_host, &lst) != 0 || !S_ISLNK(lst.st_mode) ||
      static_cast<uint64_t>(lst.st_ino) != want_alias_ino)
    return false;
  char target[kMax];
  const ssize_t n = readlink(alias_host, target, sizeof target - 1);
  if (n <= 0) return false;
  target[n] = '\0';
  return strcmp(target, want_body_guest) == 0;
}

// Creates a temporary staging symlink inside the private .idroid-links directory so
// interrupted promotions never leave visible staging files in guest directories.
bool make_private_staging_symlink(const char* target_guest, const char* links_dir,
                                  std::string* tmp_out, ino_t* ino_out, int* err_out) {
  static std::atomic<uint64_t> seq{0};
  const int tid = static_cast<int>(syscall(SYS_gettid));
  for (int attempt = 0; attempt < 16; ++attempt) {
    char suffix[64];
    snprintf(suffix, sizeof suffix, ".stage-%d-%llu", tid,
             static_cast<unsigned long long>(seq.fetch_add(1, std::memory_order_relaxed)));
    std::string tmp = std::string(links_dir) + "/" + suffix;
    if (symlink(target_guest, tmp.c_str()) == 0) {
      struct stat lst{};
      if (lstat(tmp.c_str(), &lst) != 0) {
        int e = errno;
        unlink(tmp.c_str());
        if (err_out) *err_out = e;
        return false;
      }
      *tmp_out = std::move(tmp);
      if (ino_out) *ino_out = lst.st_ino;
      return true;
    }
    if (errno != EEXIST) {
      if (err_out) *err_out = errno;
      return false;
    }
  }
  if (err_out) *err_out = EEXIST;
  return false;
}

void cleanup_staging_symlinks_for(const char* body_path, const char* body_guest) {
  const char* slash = strrchr(body_path, '/');
  if (!slash || !body_guest) return;
  std::string dir(body_path, static_cast<size_t>(slash - body_path));
  DIR* d = opendir(dir.c_str());
  if (!d) return;
  std::vector<std::string> doomed;
  while (dirent* de = readdir(d)) {
    if (strncmp(de->d_name, ".stage-", 7) != 0) continue;
    std::string entry = dir + "/" + de->d_name;
    struct stat st{};
    if (lstat(entry.c_str(), &st) != 0 || !S_ISLNK(st.st_mode)) continue;
    char target[kMax];
    ssize_t n = readlink(entry.c_str(), target, sizeof target - 1);
    if (n > 0) {
      target[n] = '\0';
      if (strcmp(target, body_guest) == 0) doomed.push_back(std::move(entry));
    }
  }
  closedir(d);
  for (const auto& p : doomed) (void)unlink(p.c_str());
}

// Reconciles any crash-interrupted kHlPendingAdd / kHlPendingRemove / kHlPendingPromote
// entries against the live directory entries on disk. Must be called under HardlinkLock.
int reconcile_meta(const char* body, HardlinkMeta* meta) {
  if (!meta->has_pending()) return 0;
  const char* body_guest = host_to_guest_rel(body);
  if (!body_guest) return EIO;
  const char* body_slash = strrchr(body, '/');
  std::string body_dir =
      body_slash ? std::string(body, static_cast<size_t>(body_slash - body)) : std::string();
  std::string promote_old_guest;
  for (const auto& e : meta->entries) {
    if (e.state == kHlPendingPromote) {
      promote_old_guest = e.guest_path;
      break;
    }
  }
  const bool promoted_moved =
      !promote_old_guest.empty() && promote_old_guest != body_guest;
  std::vector<HardlinkEntry> kept;
  kept.reserve(meta->entries.size());
  auto already_kept = [&](uint64_t ino) {
    for (const auto& k : kept) {
      if (k.alias_ino == ino) return true;
    }
    return false;
  };
  std::string last_hint;
  int retarget_err = 0;

  // First pass: collect committed entries and any already-live pending entries (including
  // aliases that were already retargeted to body_guest before an interruption).
  std::vector<HardlinkEntry> need_retarget;
  for (auto& e : meta->entries) {
    if (e.state == kHlPendingPromote) continue;
    if (e.state == kHlUnlinkedHint) {
      if (last_hint.empty()) last_hint = e.guest_path;
      continue;
    }
    if (e.state == kHlCommitted) {
      if (!already_kept(e.alias_ino)) kept.push_back(std::move(e));
      continue;
    }
    char alias_host[kMax];
    if (!to_host(e.guest_path.c_str(), alias_host)) {
      if (last_hint.empty()) last_hint = e.guest_path;
      continue;
    }
    if (alias_link_live_at(alias_host, e.alias_ino, body_guest)) {
      if (!already_kept(e.alias_ino)) {
        e.state = kHlCommitted;
        kept.push_back(std::move(e));
      }
      continue;
    }
    if (promoted_moved && e.state == kHlPendingRemove &&
        alias_link_live_at(alias_host, e.alias_ino, promote_old_guest.c_str())) {
      need_retarget.push_back(std::move(e));
      continue;
    }
    if (last_hint.empty()) last_hint = e.guest_path;
  }

  // Second pass: finish retargeting surviving pre-promotion aliases safely. Each
  // replacement symlink is staged inside .idroid-links/ and its new inode is persisted as
  // kHlPendingAdd on `body` BEFORE renaming it over the guest alias, so any crash or
  // metadata-write failure leaves the live alias recognized by the next reconciliation.
  for (size_t i = 0; i < need_retarget.size(); ++i) {
    auto& e = need_retarget[i];
    char alias_host[kMax];
    if (!to_host(e.guest_path.c_str(), alias_host) || body_dir.empty()) {
      if (!retarget_err) retarget_err = EIO;
      kept.push_back(std::move(e));
      continue;
    }
    std::string tmp;
    ino_t new_ino = 0;
    int terr = 0;
    if (!make_private_staging_symlink(body_guest, body_dir.c_str(), &tmp, &new_ino, &terr)) {
      if (!retarget_err) retarget_err = terr;
      kept.push_back(std::move(e));
      continue;
    }
    // Persist the replacement inode as kHlPendingAdd alongside remaining entries BEFORE
    // mutating alias_host.
    HardlinkMeta journal;
    journal.entries.reserve(kept.size() + (need_retarget.size() - i) + 2);
    journal.entries.push_back({0, kHlPendingPromote, promote_old_guest});
    for (const auto& k : kept) journal.entries.push_back(k);
    for (size_t j = i; j < need_retarget.size(); ++j) journal.entries.push_back(need_retarget[j]);
    journal.entries.push_back({static_cast<uint64_t>(new_ino), kHlPendingAdd, e.guest_path});
    if (int jerr = write_hardlink_meta(body, journal)) {
      unlink(tmp.c_str());
      if (!retarget_err) retarget_err = jerr;
      kept.push_back(std::move(e));
      continue;
    }
    if (rename(tmp.c_str(), alias_host) != 0) {
      int rerr = errno;
      unlink(tmp.c_str());
      if (!retarget_err) retarget_err = rerr;
      kept.push_back(std::move(e));
      continue;
    }
    if (!already_kept(static_cast<uint64_t>(new_ino))) {
      kept.push_back({static_cast<uint64_t>(new_ino), kHlCommitted, std::move(e.guest_path)});
    }
  }

  if (retarget_err != 0) {
    kept.push_back({0, kHlPendingPromote, promote_old_guest});
    meta->entries = std::move(kept);
    (void)write_hardlink_meta(body, *meta);
    return retarget_err;
  }
  meta->entries = std::move(kept);
  if (meta->live_count() == 0) {
    HardlinkMeta unlinked;
    if (!last_hint.empty()) {
      unlinked.entries.push_back({0, kHlUnlinkedHint, std::move(last_hint)});
    }
    (void)write_hardlink_meta(body, unlinked);
    (void)unlink(body);
    cleanup_staging_symlinks_for(body, body_guest);
    cleanup_empty_hardlink_dir(body);
    if (promoted_moved) {
      char old_host[kMax];
      struct stat ost{};
      if (to_host(promote_old_guest.c_str(), old_host) && lstat(old_host, &ost) == 0 &&
          S_ISLNK(ost.st_mode)) {
        (void)unlink(old_host);
        cleanup_empty_hardlink_dir(old_host);
      }
    }
    meta->entries.clear();
    return 0;
  }
  int werr = write_hardlink_meta(body, *meta);
  if (werr != 0) return werr;
  cleanup_staging_symlinks_for(body, body_guest);
  if (promoted_moved) {
    char old_host[kMax];
    struct stat ost{};
    if (to_host(promote_old_guest.c_str(), old_host) && lstat(old_host, &ost) == 0 &&
        S_ISLNK(ost.st_mode)) {
      (void)unlink(old_host);
      cleanup_empty_hardlink_dir(old_host);
    }
  }
  return 0;
}

bool hardlink_alias_raw(const char* name, char* body, ino_t* alias_ino_out) {
  const ContainerRoot cn = parse_container(name);
  if (cn.kind == ContainerKind::kNone || is_in_hardlink_dir(name, cn)) return false;
  for (int attempt = 0; attempt < 8; ++attempt) {
    struct stat lst{};
    if (lstat(name, &lst) != 0 || !S_ISLNK(lst.st_mode)) return false;
    char target[kMax];
    const ssize_t n = readlink(name, target, sizeof target - 1);
    if (n <= 0 || target[0] != '/') return false;
    target[n] = '\0';
    // Revalidate whether a concurrent promotion retargeted `name` between our readlink
    // and checking the old backing / forwarding entry; if so, retry seamlessly.
    auto changed = [&]() -> bool {
      struct stat cur{};
      if (lstat(name, &cur) != 0 || !S_ISLNK(cur.st_mode)) return false;
      if (cur.st_ino != lst.st_ino) return true;
      char cur_target[kMax];
      const ssize_t cn_len = readlink(name, cur_target, sizeof cur_target - 1);
      if (cn_len <= 0) return false;
      cur_target[cn_len] = '\0';
      return strcmp(cur_target, target) != 0;
    };
    const bool root_slash = g_root_len == 1 && g_root[0] == '/';
    const int len = root_slash ? snprintf(body, kMax, "%s", target)
                               : snprintf(body, kMax, "%s%s", g_root, target);
    if (len < 0 || static_cast<size_t>(len) >= kMax) return false;
    ContainerRoot cb = parse_container(body);
    ino_t want_ino = 0;
    if (cb.kind == ContainerKind::kNone || !parse_backing_ino(body, cb, &want_ino) ||
        !alias_matches_backing_container(name, cn, body, cb)) {
      if (changed()) continue;
      return false;
    }
    struct stat bst{};
    if (lstat(body, &bst) != 0) {
      if (changed()) continue;
      return false;
    }
    bool via_forward = false;
    if (S_ISLNK(bst.st_mode)) {
      // Follow a single forwarding hop left at old_body during an in-flight/interrupted
      // AppGroup promotion, verified against kHlPendingPromote on the target backing file.
      char fwd_target[kMax];
      const ssize_t fn = readlink(body, fwd_target, sizeof fwd_target - 1);
      if (fn <= 0 || fwd_target[0] != '/') {
        if (changed()) continue;
        return false;
      }
      fwd_target[fn] = '\0';
      char fwd_body[kMax];
      const int flen = root_slash ? snprintf(fwd_body, sizeof fwd_body, "%s", fwd_target)
                                  : snprintf(fwd_body, sizeof fwd_body, "%s%s", g_root, fwd_target);
      if (flen < 0 || static_cast<size_t>(flen) >= sizeof fwd_body) return false;
      const ContainerRoot cfwd = parse_container(fwd_body);
      ino_t fwd_ino = 0;
      if (cfwd.kind != ContainerKind::kAppGroup || !parse_backing_ino(fwd_body, cfwd, &fwd_ino) ||
          fwd_ino != want_ino || !alias_matches_backing_container(name, cn, fwd_body, cfwd)) {
        if (changed()) continue;
        return false;
      }
      if (lstat(fwd_body, &bst) != 0 || !S_ISREG(bst.st_mode) || bst.st_ino != want_ino) {
        if (changed()) continue;
        return false;
      }
      memcpy(body, fwd_body, static_cast<size_t>(flen) + 1);
      via_forward = true;
    } else if (!S_ISREG(bst.st_mode) || bst.st_ino != want_ino) {
      if (changed()) continue;
      return false;
    }
    HardlinkMeta meta;
    if (read_hardlink_meta_path(body, &meta) != 0) {
      if (changed()) continue;
      if (!via_forward) {
        struct stat re_bst{};
        if (lstat(body, &re_bst) != 0 || S_ISLNK(re_bst.st_mode)) continue;
      }
      return false;
    }
    if (via_forward) {
      bool matches_promote = false;
      for (const auto& e : meta.entries) {
        if (e.state == kHlPendingPromote && e.guest_path == target) {
          matches_promote = true;
          break;
        }
      }
      if (!matches_promote) {
        if (changed()) continue;
        return false;
      }
    }
    const uint64_t lino = static_cast<uint64_t>(lst.st_ino);
    for (const auto& e : meta.entries) {
      if (e.alias_ino == lino &&
          (e.state == kHlCommitted || e.state == kHlPendingAdd || e.state == kHlPendingRemove)) {
        if (alias_ino_out) *alias_ino_out = lst.st_ino;
        return true;
      }
    }
    if (changed()) continue;
    return false;
  }
  return false;
}

// Moves an app-local backing file into a Shared/AppGroup container's .idroid-links
// directory without changing its inode, keeping old_body as a live forwarding symlink
// via RENAME_EXCHANGE until every alias is retargeted and metadata is committed.
// Must be called under HardlinkLock.
int promote_backing_to_group(const char* old_body, const ContainerRoot& old_cb,
                             const char* group_host_prefix, size_t group_root_len,
                             HardlinkMeta* meta, std::string* new_body_out) {
  if (old_cb.kind != ContainerKind::kAppData && old_cb.kind != ContainerKind::kPluginData)
    return EACCES;
  if (int e = reconcile_meta(old_body, meta)) return e;
  if (meta->live_count() == 0) return ENOENT;
  struct stat bst{};
  if (lstat(old_body, &bst) != 0) return errno;
  if (!S_ISREG(bst.st_mode)) return EIO;
  const char* old_body_guest = host_to_guest_rel(old_body);
  if (!old_body_guest) return EIO;

  std::string new_dir(group_host_prefix, group_root_len);
  new_dir += "/";
  new_dir.append(kHardLinkDirName.data(), kHardLinkDirName.size());
  if (mkdir(new_dir.c_str(), 0700) != 0 && errno != EEXIST) return errno;
  struct stat dst_dir_st{};
  if (lstat(new_dir.c_str(), &dst_dir_st) != 0 || !S_ISDIR(dst_dir_st.st_mode)) return ENOTDIR;
  std::string new_body = new_dir + "/" + std::to_string(bst.st_ino);
  const char* new_body_guest = host_to_guest_rel(new_body.c_str());
  if (!new_body_guest) return EIO;

  struct Retarget {
    std::string alias_host;
    std::string alias_guest;
    uint64_t old_ino = 0;
    std::string tmp_host;
    ino_t new_ino = 0;
  };
  std::vector<Retarget> plan;
  plan.reserve(meta->entries.size());
  for (const auto& e : meta->entries) {
    if (e.state != kHlCommitted) continue;
    char alias_host[kMax];
    if (!to_host(e.guest_path.c_str(), alias_host) ||
        !alias_link_live_at(alias_host, e.alias_ino, old_body_guest)) {
      // Never move the backing inode if any committed alias cannot be accounted for.
      for (const auto& prev : plan) unlink(prev.tmp_host.c_str());
      cleanup_empty_hardlink_dir(new_body.c_str());
      return EIO;
    }
    Retarget r;
    r.alias_host = alias_host;
    r.alias_guest = e.guest_path;
    r.old_ino = e.alias_ino;
    int err = 0;
    if (!make_private_staging_symlink(new_body_guest, new_dir.c_str(), &r.tmp_host, &r.new_ino, &err)) {
      for (const auto& prev : plan) unlink(prev.tmp_host.c_str());
      cleanup_empty_hardlink_dir(new_body.c_str());
      return err;
    }
    plan.push_back(std::move(r));
  }
  if (plan.empty()) {
    cleanup_empty_hardlink_dir(new_body.c_str());
    return ENOENT;
  }

  // Persist the recoverable promotion journal on old_body BEFORE moving it.
  HardlinkMeta orig_meta = *meta;
  HardlinkMeta trans;
  trans.entries.reserve(plan.size() * 2 + 1);
  trans.entries.push_back({0, kHlPendingPromote, old_body_guest});
  for (const auto& r : plan) {
    trans.entries.push_back({r.old_ino, kHlPendingRemove, r.alias_guest});
    trans.entries.push_back({static_cast<uint64_t>(r.new_ino), kHlPendingAdd, r.alias_guest});
  }
  if (int werr = write_hardlink_meta(old_body, trans)) {
    for (const auto& r : plan) unlink(r.tmp_host.c_str());
    cleanup_empty_hardlink_dir(new_body.c_str());
    return werr;
  }

  // Place a forwarding symlink at new_body so RENAME_EXCHANGE leaves old_body pointing to
  // new_body_guest while new_body receives the backing inode with zero missing-file window.
  struct stat existing_new{};
  if (lstat(new_body.c_str(), &existing_new) == 0) {
    if (!S_ISLNK(existing_new.st_mode) || unlink(new_body.c_str()) != 0) {
      (void)write_hardlink_meta(old_body, orig_meta);
      for (const auto& r : plan) unlink(r.tmp_host.c_str());
      return EIO;
    }
  }
  if (symlink(new_body_guest, new_body.c_str()) != 0) {
    int err = errno;
    (void)write_hardlink_meta(old_body, orig_meta);
    for (const auto& r : plan) unlink(r.tmp_host.c_str());
    cleanup_empty_hardlink_dir(new_body.c_str());
    return err;
  }
  if (syscall(SYS_renameat2, AT_FDCWD, old_body, AT_FDCWD, new_body.c_str(),
              2 /*RENAME_EXCHANGE*/) != 0) {
    int err = errno;
    unlink(new_body.c_str());
    (void)write_hardlink_meta(old_body, orig_meta);
    for (const auto& r : plan) unlink(r.tmp_host.c_str());
    cleanup_empty_hardlink_dir(new_body.c_str());
    return err;
  }

  HardlinkMeta committed;
  committed.entries.reserve(plan.size());
  int first_err = 0;
  for (const auto& r : plan) {
    if (rename(r.tmp_host.c_str(), r.alias_host.c_str()) == 0) {
      committed.entries.push_back({static_cast<uint64_t>(r.new_ino), kHlCommitted, r.alias_guest});
    } else {
      if (!first_err) first_err = errno;
      unlink(r.tmp_host.c_str());
      committed.entries.push_back({r.old_ino, kHlPendingRemove, r.alias_guest});
    }
  }
  if (first_err != 0) {
    // Keep the forwarding symlink at old_body and kHlPendingPromote so remaining old aliases
    // stay resolvable and reconcile_meta can finish retargeting later.
    committed.entries.push_back({0, kHlPendingPromote, old_body_guest});
    (void)write_hardlink_meta(new_body.c_str(), committed);
    return first_err;
  }
  if (int werr = write_hardlink_meta(new_body.c_str(), committed)) {
    // Keep old_body forwarding symlink and trans journal intact on write failure.
    return werr;
  }
  (void)unlink(old_body);
  cleanup_empty_hardlink_dir(old_body);
  *meta = std::move(committed);
  *new_body_out = std::move(new_body);
  return 0;
}

bool container_pair_allowed(const char* src, const ContainerRoot& cs,
                            const char* dst, const ContainerRoot& cd) {
  if (same_container(src, cs, dst, cd)) return true;
  if (cs.kind == ContainerKind::kAppGroup &&
      (cd.kind == ContainerKind::kAppData || cd.kind == ContainerKind::kPluginData))
    return true;
  if (cd.kind == ContainerKind::kAppGroup &&
      (cs.kind == ContainerKind::kAppData || cs.kind == ContainerKind::kPluginData))
    return true;
  return false;
}

bool parent_dir_ok(const char* path, int* err_out) {
  const char* slash = strrchr(path, '/');
  if (!slash || slash == path) return true;
  std::string parent(path, static_cast<size_t>(slash - path));
  struct stat pst{};
  if (lstat(parent.c_str(), &pst) != 0) {
    if (err_out) *err_out = errno;
    return false;
  }
  if (!S_ISDIR(pst.st_mode)) {
    if (err_out) *err_out = ENOTDIR;
    return false;
  }
  return true;
}

// Emulates a hard link inside an app or AppGroup container when Android SELinux denies link(2)
// on app_data_file. Moves the regular file once into <container>/.idroid-links/<inode> via
// RENAME_EXCHANGE, stores an explicit crash-recoverable alias membership table in
// user.idroid.hardlinks, and exposes all guest names as aliases pointing to that single inode.
int publish_container_link(const char* src, const char* dst, int orig_error) {
  const ContainerRoot cs = parse_container(src);
  const ContainerRoot cd = parse_container(dst);
  if (cs.kind == ContainerKind::kNone || cd.kind == ContainerKind::kNone) return orig_error;
  if (src[cs.host_end] != '/' || dst[cd.host_end] != '/') return orig_error;
  if (is_in_hardlink_dir(dst, cd)) return orig_error;
  const bool src_is_backing_path = parse_backing_ino(src, cs, nullptr);
  if (is_in_hardlink_dir(src, cs) && !src_is_backing_path) return orig_error;
  // Validate the requested source/destination container pair independently of where
  // the backing inode is currently stored (so cross-app links stay refused after promotion).
  if (!src_is_backing_path && !container_pair_allowed(src, cs, dst, cd)) return orig_error;

  const char* dst_guest = host_to_guest_rel(dst);
  if (!dst_guest) return EIO;

  HardlinkLock lock;
  if (!lock.ok()) return lock.err();

  struct stat dst_st{};
  if (lstat(dst, &dst_st) == 0) return EEXIST;
  if (errno != ENOENT) return errno;
  int perr = 0;
  if (!parent_dir_ok(dst, &perr)) return perr;

  struct stat src_st{};
  if (lstat(src, &src_st) != 0) return errno;
  if (S_ISDIR(src_st.st_mode)) return EPERM;

  std::string body;
  if (S_ISLNK(src_st.st_mode)) {
    char body_buf[kMax];
    if (!hardlink_alias_raw(src, body_buf, nullptr)) return orig_error;
    body = body_buf;
  } else if (S_ISREG(src_st.st_mode) && src_is_backing_path) {
    ino_t want_ino = 0;
    if (!parse_backing_ino(src, cs, &want_ino) || src_st.st_ino != want_ino) return orig_error;
    body = src;
  } else if (!S_ISREG(src_st.st_mode)) {
    return orig_error;
  }

  if (!body.empty()) {
    HardlinkMeta meta;
    if (int e = read_hardlink_meta_path(body.c_str(), &meta)) return e == ENODATA ? ENOENT : e;
    if (int e = reconcile_meta(body.c_str(), &meta)) return e;
    if (meta.live_count() == 0) return ENOENT;
    const ContainerRoot cb = parse_container(body.c_str());
    if (!alias_matches_backing_container(dst, cd, body.c_str(), cb)) {
      if (cd.kind == ContainerKind::kAppGroup &&
          (cb.kind == ContainerKind::kAppData || cb.kind == ContainerKind::kPluginData)) {
        std::string promoted;
        if (int e = promote_backing_to_group(body.c_str(), cb, dst, cd.host_end, &meta, &promoted))
          return e;
        body = std::move(promoted);
      } else {
        return orig_error;
      }
    }
    const char* guest_target = host_to_guest_rel(body.c_str());
    if (!guest_target) return EIO;
    const size_t body_slash = body.rfind('/');
    if (body_slash == std::string::npos) return EIO;
    std::string body_dir = body.substr(0, body_slash);
    std::string tmp_dst;
    ino_t dst_ino = 0;
    int terr = 0;
    if (!make_private_staging_symlink(guest_target, body_dir.c_str(), &tmp_dst, &dst_ino, &terr))
      return terr;
    meta.entries.push_back({static_cast<uint64_t>(dst_ino), kHlPendingAdd, dst_guest});
    if (int e = write_hardlink_meta(body.c_str(), meta)) {
      unlink(tmp_dst.c_str());
      return e;
    }
    if (syscall(SYS_renameat2, AT_FDCWD, tmp_dst.c_str(), AT_FDCWD, dst,
                1u /*RENAME_NOREPLACE*/) != 0) {
      int e = errno;
      unlink(tmp_dst.c_str());
      meta.entries.pop_back();
      (void)write_hardlink_meta(body.c_str(), meta);
      return e;
    }
    meta.entries.back().state = kHlCommitted;
    if (int e = write_hardlink_meta(body.c_str(), meta)) {
      unlink(dst);
      meta.entries.pop_back();
      (void)write_hardlink_meta(body.c_str(), meta);
      return e;
    }
    return 0;
  }

  // Initial materialization of an ordinary container regular file.
  std::string backing_dir;
  if (same_container(src, cs, dst, cd)) {
    backing_dir = std::string(src, cs.host_end) + "/" + std::string(kHardLinkDirName);
  } else if (cs.kind == ContainerKind::kAppGroup &&
             (cd.kind == ContainerKind::kAppData || cd.kind == ContainerKind::kPluginData)) {
    backing_dir = std::string(src, cs.host_end) + "/" + std::string(kHardLinkDirName);
  } else if (cd.kind == ContainerKind::kAppGroup &&
             (cs.kind == ContainerKind::kAppData || cs.kind == ContainerKind::kPluginData)) {
    backing_dir = std::string(dst, cd.host_end) + "/" + std::string(kHardLinkDirName);
  } else {
    return orig_error;
  }
  if (src_st.st_nlink != 1) return orig_error;
  const char* src_guest = host_to_guest_rel(src);
  if (!src_guest) return EIO;

  if (mkdir(backing_dir.c_str(), 0700) != 0 && errno != EEXIST) return errno;
  struct stat dst_dir_st{};
  if (lstat(backing_dir.c_str(), &dst_dir_st) != 0 || !S_ISDIR(dst_dir_st.st_mode))
    return ENOTDIR;
  body = backing_dir + "/" + std::to_string(src_st.st_ino);
  struct stat existing_body{};
  if (lstat(body.c_str(), &existing_body) == 0) {
    if (!S_ISLNK(existing_body.st_mode) || unlink(body.c_str()) != 0) return EIO;
  }
  const char* guest_target = host_to_guest_rel(body.c_str());
  if (!guest_target) return EIO;

  std::string tmp_dst;
  ino_t dst_ino = 0;
  int terr = 0;
  if (!make_private_staging_symlink(guest_target, backing_dir.c_str(), &tmp_dst, &dst_ino, &terr)) {
    cleanup_empty_hardlink_dir(body.c_str());
    return terr;
  }
  if (symlink(guest_target, body.c_str()) != 0) {
    int e = errno;
    unlink(tmp_dst.c_str());
    cleanup_empty_hardlink_dir(body.c_str());
    return e;
  }
  struct stat body_sym_st{};
  if (lstat(body.c_str(), &body_sym_st) != 0) {
    int e = errno;
    unlink(body.c_str());
    unlink(tmp_dst.c_str());
    cleanup_empty_hardlink_dir(body.c_str());
    return e;
  }
  const ino_t src_alias_ino = body_sym_st.st_ino;

  HardlinkMeta meta;
  meta.entries.push_back({static_cast<uint64_t>(src_alias_ino), kHlCommitted, src_guest});
  meta.entries.push_back({static_cast<uint64_t>(dst_ino), kHlPendingAdd, dst_guest});
  if (int e = write_hardlink_meta(src, meta)) {
    unlink(body.c_str());
    unlink(tmp_dst.c_str());
    cleanup_empty_hardlink_dir(body.c_str());
    return e;
  }
  if (syscall(SYS_renameat2, AT_FDCWD, src, AT_FDCWD, body.c_str(), 2 /*RENAME_EXCHANGE*/) != 0) {
    int e = errno;
    (void)lremovexattr(src, darwin::kHardLinks);
    unlink(body.c_str());
    unlink(tmp_dst.c_str());
    cleanup_empty_hardlink_dir(body.c_str());
    return e;
  }
  struct stat post_body{};
  if (lstat(body.c_str(), &post_body) != 0 || post_body.st_ino != src_st.st_ino) {
    unlink(tmp_dst.c_str());
    return EIO;
  }
  if (syscall(SYS_renameat2, AT_FDCWD, tmp_dst.c_str(), AT_FDCWD, dst,
              1u /*RENAME_NOREPLACE*/) != 0) {
    int e = errno;
    unlink(tmp_dst.c_str());
    struct stat cur_src{}, cur_body{};
    if (lstat(src, &cur_src) == 0 && cur_src.st_ino == src_alias_ino &&
        lstat(body.c_str(), &cur_body) == 0 && cur_body.st_ino == src_st.st_ino &&
        syscall(SYS_renameat2, AT_FDCWD, body.c_str(), AT_FDCWD, src, 2 /*RENAME_EXCHANGE*/) == 0) {
      unlink(body.c_str());
      (void)lremovexattr(src, darwin::kHardLinks);
      cleanup_empty_hardlink_dir(body.c_str());
    } else {
      meta.entries.pop_back();
      (void)write_hardlink_meta(body.c_str(), meta);
    }
    return e;
  }
  meta.entries.back().state = kHlCommitted;
  if (int e = write_hardlink_meta(body.c_str(), meta)) {
    unlink(dst);
    meta.entries.pop_back();
    (void)write_hardlink_meta(body.c_str(), meta);
    return e;
  }
  return 0;
}

const char* webkit_cache_dir(const char* guest) {
  if (const char* c = strstr(guest, "/NetworkCache/")) return c;
  return strstr(guest, "/WebKitCache/");
}

bool network_cache_link(const char* src, const char* dst) {
  const char* cache = webkit_cache_dir(src + g_root_len);
  const char* blobs = cache ? strstr(cache, "/Blobs/") : nullptr;
  if (!blobs || strncmp(src, dst, blobs - src)) return false;
  std::string_view record(dst + (blobs - src));
  return record.starts_with("/Records/") && record.ends_with("-blob");
}

// WebKit counts each immutable body once via Blobs and deletes it when only
// that name remains. Android can deny hard links, so give the hash and records
// aliases to one file outside WebKit's non-recursive scan of Blobs.
int publish_blob(int fd, const char* src, const char* dst) {
  std::string body = src;
  uint32_t links = 1;
  if (body.find("/Blobs/.idroid/") != std::string::npos) {
    if (fgetxattr(fd, darwin::kBlobLinks, &links, sizeof links) != sizeof links) return EIO;
  } else {
    struct stat st;
    if (fstat(fd, &st)) return errno;
    if (!S_ISREG(st.st_mode) || st.st_nlink != 1) return EACCES;
    std::string parent = body.substr(0, body.rfind('/') + 1);
    std::string dir = parent + ".idroid";
    std::string target = ".idroid/" + std::to_string(st.st_ino);
    body = parent + target;
    if (mkdir(dir.c_str(), 0700) && errno != EEXIST) return errno;
    if (lstat(dir.c_str(), &st) || !S_ISDIR(st.st_mode)) return ENOTDIR;
    if (fsetxattr(fd, darwin::kBlobLinks, &links, sizeof links, 0)) return errno;
    // Exchange the file and its alias without a window where the hash is missing.
    if (symlink(target.c_str(), body.c_str())) return errno;
    if (syscall(SYS_renameat2, AT_FDCWD, src, AT_FDCWD, body.c_str(), 2 /*RENAME_EXCHANGE*/)) {
      int error = errno;
      unlink(body.c_str());
      return error;
    }
  }
  if (symlink(body.c_str() + g_root_len, dst)) return errno;
  ++links;
  if (!fsetxattr(fd, darwin::kBlobLinks, &links, sizeof links, 0)) return 0;
  int error = errno;
  unlink(dst);
  return error;
}

// Checks whether a symlink inside .idroid-links/ is still referenced as kHlPendingPromote
// by its target backing file (reconciling the target first). Only unlinks the entry when
// it is positively confirmed stale (self-pointing interrupted setup, target ENOENT, or
// decoded target metadata with no matching kHlPendingPromote). Preserves the entry and
// returns a non-zero errno on any inspection, I/O, or metadata error. Must be called
// under HardlinkLock.
int check_or_reclaim_links_symlink(const char* entry, bool* keep_out) {
  *keep_out = true;
  char target[kMax];
  const ssize_t n = readlink(entry, target, sizeof target - 1);
  if (n < 0) {
    if (errno == ENOENT) {
      *keep_out = false;
      return 0;
    }
    return errno ? errno : EIO;
  }
  if (static_cast<size_t>(n) >= sizeof target - 1) return ENAMETOOLONG;
  if (n == 0 || target[0] != '/') return EIO;
  target[n] = '\0';
  char fwd_host[kMax];
  if (!to_host(target, fwd_host)) return ENAMETOOLONG;
  if (strcmp(fwd_host, entry) == 0) {
    // Self-pointing symlink left only if initial materialization crashed before RENAME_EXCHANGE.
    (void)unlink(entry);
    *keep_out = false;
    return 0;
  }
  HardlinkMeta meta;
  if (int rerr = read_hardlink_meta_path(fwd_host, &meta)) {
    if (rerr == ENOENT) {
      (void)unlink(entry);
      *keep_out = false;
      return 0;
    }
    return rerr;
  }
  if (meta.has_pending()) {
    if (int rerr = reconcile_meta(fwd_host, &meta)) return rerr;
    if (int rerr = read_hardlink_meta_path(fwd_host, &meta)) {
      if (rerr == ENOENT) {
        (void)unlink(entry);
        *keep_out = false;
        return 0;
      }
      return rerr;
    }
  }
  const char* entry_guest = host_to_guest_rel(entry);
  if (!entry_guest) return EIO;
  for (const auto& e : meta.entries) {
    if (e.state == kHlPendingPromote && e.guest_path == entry_guest) {
      *keep_out = true;
      return 0;
    }
  }
  (void)unlink(entry);
  *keep_out = false;
  return 0;
}

struct MovedAlias {
  std::string old_host;
  std::string new_host;
  std::string old_guest;
  std::string new_guest;
  std::string body;
  ino_t alias_ino = 0;
};

// Iteratively walks a directory tree using heap storage and a single scratch buffer
// (avoiding deep recursion on the trap stack) and propagates any traversal error so a
// move is refused rather than silently skipping aliases in an unvisited subtree.
int collect_aliases_under(const std::string& dir_host, const std::string& old_root,
                          const std::string& new_root, std::vector<MovedAlias>* out) {
  std::vector<std::string> stack;
  stack.push_back(dir_host);
  std::vector<char> body_buf(kMax);
  while (!stack.empty()) {
    std::string cur = std::move(stack.back());
    stack.pop_back();
    DIR* d = opendir(cur.c_str());
    if (!d) return errno ? errno : EIO;
    const bool hide_links = is_container_root(cur.c_str());
    int err = 0;
    while (true) {
      errno = 0;
      dirent* de = readdir(d);
      if (!de) {
        if (errno != 0) err = errno;
        break;
      }
      if (!strcmp(de->d_name, ".") || !strcmp(de->d_name, "..")) continue;
      if (hide_links && !strcmp(de->d_name, kHardLinkDirName.data())) {
        // Moving or exchanging a container root (or an ancestor directory) would relocate
        // its .idroid-links backing files away from surviving aliases (including external
        // app aliases after an AppGroup's own visible alias was unlinked). Reconcile any
        // pending entries first, and refuse the move if any live backing entry remains.
        std::string links_dir = cur + "/" + std::string(kHardLinkDirName);
        DIR* ld = opendir(links_dir.c_str());
        if (!ld) {
          if (errno != ENOENT) {
            err = errno ? errno : EIO;
            break;
          }
          continue;
        }
        std::vector<std::string> bnames;
        while (true) {
          errno = 0;
          dirent* lde = readdir(ld);
          if (!lde) {
            if (errno != 0) err = errno;
            break;
          }
          if (!strcmp(lde->d_name, ".") || !strcmp(lde->d_name, "..")) continue;
          bnames.emplace_back(lde->d_name);
        }
        closedir(ld);
        if (err != 0) break;
        for (const auto& bn : bnames) {
          std::string bp = links_dir + "/" + bn;
          struct stat bst{};
          if (lstat(bp.c_str(), &bst) != 0) {
            if (errno == ENOENT) continue;
            err = errno ? errno : EIO;
            break;
          }
          if (S_ISREG(bst.st_mode)) {
            HardlinkMeta bmeta;
            if (int rerr = read_hardlink_meta_path(bp.c_str(), &bmeta)) {
              err = rerr;
              break;
            }
            if (bmeta.has_pending()) {
              if (int rerr = reconcile_meta(bp.c_str(), &bmeta)) {
                err = rerr;
                break;
              }
            }
            if (bmeta.live_count() > 0) {
              err = EXDEV;
              break;
            }
          } else if (S_ISLNK(bst.st_mode)) {
            bool keep = false;
            if (int rerr = check_or_reclaim_links_symlink(bp.c_str(), &keep)) {
              err = rerr;
              break;
            }
            if (keep) {
              err = EXDEV;
              break;
            }
          }
        }
        if (err != 0) break;
        (void)rmdir(links_dir.c_str());
        continue;
      }
      std::string child = cur + "/" + de->d_name;
      struct stat st{};
      if (lstat(child.c_str(), &st) != 0) {
        err = errno ? errno : EIO;
        break;
      }
      if (S_ISDIR(st.st_mode)) {
        stack.push_back(std::move(child));
      } else if (S_ISLNK(st.st_mode)) {
        ino_t alias_ino = 0;
        if (hardlink_alias_raw(child.c_str(), body_buf.data(), &alias_ino)) {
          std::string rel_suffix = child.substr(old_root.size());
          std::string dst_host = new_root + rel_suffix;
          const char* og = host_to_guest_rel(child.c_str());
          const char* ng = host_to_guest_rel(dst_host.c_str());
          if (!og || !ng) {
            err = EIO;
            break;
          }
          out->push_back(
              {std::move(child), std::move(dst_host), og, ng, body_buf.data(), alias_ino});
        }
      }
    }
    closedir(d);
    if (err != 0) return err;
  }
  return 0;
}

bool dir_has_entries(const char* dir_host) {
  DIR* d = opendir(dir_host);
  if (!d) return false;
  bool any = false;
  while (dirent* de = readdir(d)) {
    if (strcmp(de->d_name, ".") != 0 && strcmp(de->d_name, "..") != 0) {
      any = true;
      break;
    }
  }
  closedir(d);
  return any;
}

bool validate_moved_aliases(const std::vector<MovedAlias>& moved) {
  for (const auto& m : moved) {
    const ContainerRoot cb = parse_container(m.body.c_str());
    const ContainerRoot cn = parse_container(m.new_host.c_str());
    if (cn.kind == ContainerKind::kNone || is_in_hardlink_dir(m.new_host.c_str(), cn)) return false;
    if (alias_matches_backing_container(m.new_host.c_str(), cn, m.body.c_str(), cb)) continue;
    if (cn.kind == ContainerKind::kAppGroup &&
        (cb.kind == ContainerKind::kAppData || cb.kind == ContainerKind::kPluginData))
      continue;
    return false;
  }
  return true;
}

int reconcile_moved_aliases(std::vector<MovedAlias>& moved) {
  std::vector<std::string> done;
  for (auto& m : moved) {
    bool seen = false;
    for (const auto& b : done) {
      if (b == m.body) {
        seen = true;
        break;
      }
    }
    if (!seen) {
      HardlinkMeta meta;
      if (int e = read_hardlink_meta_path(m.body.c_str(), &meta)) return e;
      if (int e = reconcile_meta(m.body.c_str(), &meta)) return e;
      done.push_back(m.body);
    }
    struct stat lst{};
    if (lstat(m.old_host.c_str(), &lst) != 0) return errno;
    m.alias_ino = lst.st_ino;
  }
  return 0;
}

int promote_moved_aliases(std::vector<MovedAlias>& moved,
                          std::vector<std::pair<std::string, std::string>>& promoted_map) {
  for (auto& m : moved) {
    for (const auto& kv : promoted_map) {
      if (kv.first == m.body) {
        m.body = kv.second;
        struct stat lst{};
        if (lstat(m.old_host.c_str(), &lst) != 0) return errno;
        m.alias_ino = lst.st_ino;
        break;
      }
    }
    const ContainerRoot cb = parse_container(m.body.c_str());
    const ContainerRoot cn = parse_container(m.new_host.c_str());
    if (alias_matches_backing_container(m.new_host.c_str(), cn, m.body.c_str(), cb)) continue;
    HardlinkMeta meta;
    if (int e = read_hardlink_meta_path(m.body.c_str(), &meta)) return e;
    std::string new_body;
    if (int e = promote_backing_to_group(m.body.c_str(), cb, m.new_host.c_str(), cn.host_end,
                                         &meta, &new_body))
      return e;
    promoted_map.emplace_back(m.body, new_body);
    m.body = std::move(new_body);
    struct stat lst{};
    if (lstat(m.old_host.c_str(), &lst) != 0) return errno;
    m.alias_ino = lst.st_ino;
  }
  return 0;
}

struct StagedBodyRename {
  std::string body;
  HardlinkMeta orig_meta;
  HardlinkMeta final_meta;
};

// Stages recoverable old (kHlPendingRemove) and new (kHlPendingAdd) alias paths on every
// affected backing file BEFORE rename(2) mutates the directory tree. On error, rolls back
// every staged backing file so metadata failures never strand live aliases.
int stage_moved_alias_paths(const std::vector<MovedAlias>& from_moved,
                            const std::vector<MovedAlias>& to_moved,
                            std::vector<StagedBodyRename>* staged_out) {
  std::vector<const MovedAlias*> all;
  all.reserve(from_moved.size() + to_moved.size());
  for (const auto& m : from_moved) all.push_back(&m);
  for (const auto& m : to_moved) all.push_back(&m);
  if (all.empty()) return 0;

  std::vector<std::string> bodies;
  for (const MovedAlias* m : all) {
    bool found = false;
    for (const auto& b : bodies) {
      if (b == m->body) {
        found = true;
        break;
      }
    }
    if (!found) bodies.push_back(m->body);
  }

  auto rollback = [&]() {
    for (const auto& s : *staged_out) (void)write_hardlink_meta(s.body.c_str(), s.orig_meta);
    staged_out->clear();
  };

  for (const auto& b : bodies) {
    HardlinkMeta orig;
    if (int e = read_hardlink_meta_path(b.c_str(), &orig)) {
      rollback();
      return e;
    }
    if (int e = reconcile_meta(b.c_str(), &orig)) {
      rollback();
      return e;
    }
    HardlinkMeta staged = orig;
    HardlinkMeta committed = orig;
    for (const MovedAlias* m : all) {
      if (m->body != b) continue;
      if (m->old_guest == m->new_guest) continue;
      bool matched = false;
      for (auto& e : staged.entries) {
        if (e.alias_ino == static_cast<uint64_t>(m->alias_ino) && e.state == kHlCommitted) {
          e.state = kHlPendingRemove;
          matched = true;
          break;
        }
      }
      if (!matched) {
        rollback();
        return EIO;
      }
      staged.entries.push_back({static_cast<uint64_t>(m->alias_ino), kHlPendingAdd, m->new_guest});
      for (auto& e : committed.entries) {
        if (e.alias_ino == static_cast<uint64_t>(m->alias_ino) && e.state == kHlCommitted) {
          e.guest_path = m->new_guest;
          break;
        }
      }
    }
    if (int e = write_hardlink_meta(b.c_str(), staged)) {
      rollback();
      return e;
    }
    staged_out->push_back({b, std::move(orig), std::move(committed)});
  }
  return 0;
}

}  // namespace

bool jb_rootless_path(const char* p) {
  if (!g_root_len || strncmp(p, g_root, g_root_len) || p[g_root_len] != '/') return false;
  const char* rel = p + g_root_len;
  return strncmp(rel, "/private/var/jb", 15) == 0 && (rel[15] == 0 || rel[15] == '/');
}

// Android SELinux denies file:link on app_data_file (EACCES), which breaks dpkg's status-old and
// .dpkg-tmp backup hard links under /private/var/jb. Materialize an atomic sibling copy with
// preserved guest owner/mode and publish via RENAME_NOREPLACE so EEXIST semantics stay intact.
int copy_jb_link(const char* src, const char* dst) {
  struct stat dst_st;
  if (lstat(dst, &dst_st) == 0) return EEXIST;
  struct stat st;
  if (lstat(src, &st) != 0) return errno;
  if (!S_ISREG(st.st_mode) && !S_ISLNK(st.st_mode)) return EPERM;

  static std::atomic<uint64_t> seq{0};
  const char* slash = strrchr(dst, '/');
  std::string dir = slash ? std::string(dst, static_cast<size_t>(slash - dst + 1)) : std::string();
  char suffix[64];
  snprintf(suffix, sizeof suffix, ".idroid-link-%d-%llu",
           static_cast<int>(syscall(SYS_gettid)),
           static_cast<unsigned long long>(seq.fetch_add(1, std::memory_order_relaxed)));
  std::string tmp = dir + suffix;

  if (S_ISLNK(st.st_mode)) {
    char target[kMax];
    ssize_t len = readlink(src, target, sizeof target - 1);
    if (len < 0) return errno;
    target[len] = '\0';
    if (symlink(target, tmp.c_str()) != 0) return errno;
    if (syscall(SYS_renameat2, AT_FDCWD, tmp.c_str(), AT_FDCWD, dst, 1u /*RENAME_NOREPLACE*/) != 0) {
      int e = errno;
      unlink(tmp.c_str());
      return e;
    }
    return 0;
  }

  darwin::apply_guest_mode(st, src, -1, false);
  int in = open(src, O_RDONLY | O_CLOEXEC | O_NOFOLLOW);
  if (in < 0) return errno;
  int out = open(tmp.c_str(), O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0600);
  if (out < 0) {
    int e = errno;
    close(in);
    return e;
  }
  char buf[65536];
  int copy_err = 0;
  for (;;) {
    ssize_t n = read(in, buf, sizeof buf);
    if (n < 0) {
      if (errno == EINTR) continue;
      copy_err = errno;
      break;
    }
    if (n == 0) break;
    for (ssize_t w = 0; w < n;) {
      ssize_t k = write(out, buf + w, static_cast<size_t>(n - w));
      if (k < 0) {
        if (errno == EINTR) continue;
        copy_err = errno;
        break;
      }
      w += k;
    }
    if (copy_err) break;
  }
  close(in);
  if (!copy_err) {
    (void)darwin::set_owner(tmp.c_str(), out, st.st_uid, st.st_gid, false, true);
    (void)darwin::set_guest_mode(tmp.c_str(), out, st.st_mode & 07777, false);
  }
  if (close(out) != 0 && !copy_err) copy_err = errno;
  if (copy_err) {
    unlink(tmp.c_str());
    return copy_err;
  }
  if (syscall(SYS_renameat2, AT_FDCWD, tmp.c_str(), AT_FDCWD, dst, 1u /*RENAME_NOREPLACE*/) != 0) {
    int e = errno;
    unlink(tmp.c_str());
    return e;
  }
  return 0;
}

int link_fallback(const char* src, const char* dst, int error) {
  if (error != EACCES && error != EPERM) return error;
  if (!host_to_guest_rel(src)) return error;
  if (network_cache_link(src, dst)) {
    struct stat st;
    if (!lstat(dst, &st)) return EEXIST;
    int fd = open(src, O_RDONLY | O_NONBLOCK | O_CLOEXEC | O_NOFOLLOW);
    if (fd < 0) return errno;
    error = flock(fd, LOCK_EX) ? errno : publish_blob(fd, src, dst);
    close(fd);
    return error;
  }
  if (jb_rootless_path(src) && jb_rootless_path(dst)) {
    return copy_jb_link(src, dst);
  }
  if (in_container(src) && in_container(dst)) {
    return publish_container_link(src, dst, error);
  }
  return error;
}

bool in_container(const char* host_path) {
  return parse_container(host_path).kind != ContainerKind::kNone;
}

bool is_container_root(const char* host_path) {
  const ContainerRoot cr = parse_container(host_path);
  if (cr.kind == ContainerKind::kNone) return false;
  const char* tail = host_path + cr.host_end;
  while (*tail == '/') ++tail;
  return *tail == '\0';
}

bool is_hardlink_backing(const char* host_path) {
  const ContainerRoot cr = parse_container(host_path);
  return cr.kind != ContainerKind::kNone && parse_backing_ino(host_path, cr, nullptr);
}

bool hardlink_alias(const char* name, char* body) {
  return hardlink_alias_raw(name, body, nullptr);
}

bool hardlink_fd_guest_path(int fd, const char* host_path, char* guest_out, size_t cap) {
  if (!host_path || !guest_out || cap == 0) return false;
  std::string clean(host_path);
  constexpr std::string_view kDeleted = " (deleted)";
  if (clean.size() > kDeleted.size() &&
      clean.compare(clean.size() - kDeleted.size(), kDeleted.size(), kDeleted) == 0) {
    clean.resize(clean.size() - kDeleted.size());
  }
  if (!is_hardlink_backing(clean.c_str())) return false;
  HardlinkMeta meta;
  if (read_hardlink_meta_fd(fd, &meta) != 0 || meta.entries.empty()) return false;
  std::string promote_old_guest;
  for (const auto& e : meta.entries) {
    if (e.state == kHlPendingPromote) {
      promote_old_guest = e.guest_path;
      break;
    }
  }
  const char* body_guest = host_to_guest_rel(clean.c_str());
  const std::string* chosen = nullptr;
  if (body_guest) {
    for (const auto& e : meta.entries) {
      if (e.state != kHlCommitted && e.state != kHlPendingAdd && e.state != kHlPendingRemove)
        continue;
      char alias_host[kMax];
      if (!to_host(e.guest_path.c_str(), alias_host)) continue;
      if (alias_link_live_at(alias_host, e.alias_ino, body_guest) ||
          (!promote_old_guest.empty() && e.state == kHlPendingRemove &&
           alias_link_live_at(alias_host, e.alias_ino, promote_old_guest.c_str()))) {
        chosen = &e.guest_path;
        break;
      }
    }
  }
  if (!chosen) {
    for (const auto& e : meta.entries) {
      if (e.state == kHlCommitted || e.state == kHlPendingAdd || e.state == kHlPendingRemove) {
        chosen = &e.guest_path;
        break;
      }
    }
  }
  if (!chosen) {
    for (const auto& e : meta.entries) {
      if (e.state == kHlUnlinkedHint) {
        chosen = &e.guest_path;
        break;
      }
    }
  }
  if (!chosen) return false;
  if (chosen->size() + 1 > cap) return false;
  memcpy(guest_out, chosen->c_str(), chosen->size() + 1);
  return true;
}

bool find_hardlink_alias_guest(const char* host_path,
                               bool (*visitor)(const char* guest_path, void* ctx), void* ctx) {
  if (!host_path || !visitor) return false;
  char body_buf[kMax];
  const char* body = nullptr;
  HardlinkMeta meta;
  const ContainerRoot cr = parse_container(host_path);
  ino_t want_ino = 0;
  const bool is_backing_path =
      cr.kind != ContainerKind::kNone && parse_backing_ino(host_path, cr, &want_ino);
  for (int attempt = 0; attempt < 2; ++attempt) {
    body = nullptr;
    if (is_backing_path) {
      struct stat bst{};
      if (lstat(host_path, &bst) != 0) return false;
      if (S_ISREG(bst.st_mode) && bst.st_ino == want_ino) {
        body = host_path;
      } else if (S_ISLNK(bst.st_mode)) {
        char fwd_target[kMax];
        const ssize_t fn = readlink(host_path, fwd_target, sizeof fwd_target - 1);
        if (fn <= 0 || fwd_target[0] != '/') return false;
        fwd_target[fn] = '\0';
        if (!to_host(fwd_target, body_buf)) return false;
        const ContainerRoot cfwd = parse_container(body_buf);
        ino_t fwd_ino = 0;
        if (cfwd.kind != ContainerKind::kAppGroup || !parse_backing_ino(body_buf, cfwd, &fwd_ino) ||
            fwd_ino != want_ino || lstat(body_buf, &bst) != 0 || !S_ISREG(bst.st_mode) ||
            bst.st_ino != want_ino)
          return false;
        body = body_buf;
      } else {
        return false;
      }
    } else if (hardlink_alias_raw(host_path, body_buf, nullptr)) {
      body = body_buf;
    } else {
      return false;
    }
    if (read_hardlink_meta_path(body, &meta) == 0) break;
    if (attempt == 0 && is_backing_path && body == host_path) continue;
    return false;
  }
  if (!body || meta.entries.empty()) return false;
  const char* body_guest = host_to_guest_rel(body);
  if (!body_guest) return false;
  std::string promote_old_guest;
  for (const auto& e : meta.entries) {
    if (e.state == kHlPendingPromote) {
      promote_old_guest = e.guest_path;
      break;
    }
  }
  std::vector<std::string> seen;
  for (const auto& e : meta.entries) {
    if (e.state != kHlCommitted && e.state != kHlPendingAdd && e.state != kHlPendingRemove)
      continue;
    bool dup = false;
    for (const auto& s : seen) {
      if (s == e.guest_path) {
        dup = true;
        break;
      }
    }
    if (dup) continue;
    char alias_host[kMax];
    if (!to_host(e.guest_path.c_str(), alias_host)) continue;
    if (alias_link_live_at(alias_host, e.alias_ino, body_guest) ||
        (!promote_old_guest.empty() && e.state == kHlPendingRemove &&
         alias_link_live_at(alias_host, e.alias_ino, promote_old_guest.c_str()))) {
      seen.push_back(e.guest_path);
      if (visitor(e.guest_path.c_str(), ctx)) return true;
    }
  }
  return false;
}

bool blob_alias(const char* name, char* body) {
  if (strncmp(name, g_root, g_root_len) || name[g_root_len] != '/' || !webkit_cache_dir(name + g_root_len))
    return false;
  // The link's own target, in one of the two forms publish_blob writes: the hash's
  // ".idroid/INODE" beside it in Blobs, or a record's guest path to that file. A guest's link
  // that only leads through one of them is the guest's, and stays a link.
  char target[kMax];
  const ssize_t n = readlink(name, target, sizeof target - 1);
  if (n <= 0) return false;
  target[n] = 0;
  const char* slash = strrchr(name, '/');
  int len;
  if (!strncmp(target, ".idroid/", 8)) {
    if (slash - name < 6 || strncmp(slash - 6, "/Blobs", 6)) return false;
    len = snprintf(body, kMax, "%.*s/%s", static_cast<int>(slash - name), name, target);
  } else if (target[0] == '/') {
    len = snprintf(body, kMax, "%s%s", g_root, target);
  } else {
    return false;
  }
  if (len < 0 || static_cast<size_t>(len) >= kMax) return false;
  // The body is in the same cache's Blobs/.idroid, named by its inode, and counts its links.
  const char* backing = strstr(body, "/Blobs/.idroid/");
  if (!backing || strncmp(body, name, backing - body)) return false;
  const char* inode = backing + strlen("/Blobs/.idroid/");
  if (!*inode || strspn(inode, "0123456789") != strlen(inode)) return false;
  struct stat st;
  uint32_t links;
  return !lstat(body, &st) && S_ISREG(st.st_mode) &&
         lgetxattr(body, darwin::kBlobLinks, &links, sizeof links) == sizeof links;
}

int unlink_file(const char* name) {
  const char* rel = host_to_guest_rel(name);
  if (rel && webkit_cache_dir(rel) &&
      (strstr(rel, "/Blobs/") || std::string_view(name).ends_with("-blob"))) {
    char body[kMax];
    if (resolve(rel, true, body) || !strcmp(body, name)) return unlink(name);
    const char* backing = strstr(body, "/Blobs/.idroid/");
    if (!backing || strncmp(body, name, backing - body)) return unlink(name);
    int fd = open(body, O_RDONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK);
    if (fd < 0) return errno == ENOENT ? unlink(name) : -1;
    uint32_t links;
    int error = 0;
    if (flock(fd, LOCK_EX)) error = errno;
    else if (fgetxattr(fd, darwin::kBlobLinks, &links, sizeof links) != sizeof links || !links) {
      error = unlink(name) ? errno : 0;
    } else {
      --links;
      if (fsetxattr(fd, darwin::kBlobLinks, &links, sizeof links, 0)) error = errno;
      else if (unlink(name)) {
        error = errno;
        ++links;
        fsetxattr(fd, darwin::kBlobLinks, &links, sizeof links, 0);
      } else if (!links && unlink(body)) error = errno;
    }
    close(fd);
    if (!error) return 0;
    errno = error;
    return -1;
  }

  const ContainerRoot cn = parse_container(name);
  if (cn.kind == ContainerKind::kNone) return unlink(name);
  if (is_in_hardlink_dir(name, cn)) {
    errno = ENOENT;
    return -1;
  }

  HardlinkLock lock;
  if (!lock.ok()) {
    errno = lock.err();
    return -1;
  }
  char body[kMax];
  ino_t alias_ino = 0;
  if (!hardlink_alias_raw(name, body, &alias_ino)) return unlink(name);

  HardlinkMeta meta;
  if (read_hardlink_meta_path(body, &meta) != 0) return unlink(name);
  if (int e = reconcile_meta(body, &meta)) {
    errno = e;
    return -1;
  }
  // Refresh alias_ino: reconcile_meta() may have retargeted an unretargeted pre-promotion
  // alias to a new symlink inode.
  struct stat cur_alias{};
  if (lstat(name, &cur_alias) != 0) return -1;
  alias_ino = cur_alias.st_ino;
  size_t idx = meta.entries.size();
  for (size_t i = 0; i < meta.entries.size(); ++i) {
    if (meta.entries[i].alias_ino == static_cast<uint64_t>(alias_ino) &&
        meta.entries[i].state == kHlCommitted) {
      idx = i;
      break;
    }
  }
  if (idx == meta.entries.size()) return unlink(name);

  std::string last_guest = meta.entries[idx].guest_path;
  meta.entries[idx].state = kHlPendingRemove;
  if (int e = write_hardlink_meta(body, meta)) {
    errno = e;
    return -1;
  }
  if (unlink(name) != 0) {
    int err = errno;
    meta.entries[idx].state = kHlCommitted;
    (void)write_hardlink_meta(body, meta);
    errno = err;
    return -1;
  }
  meta.entries.erase(meta.entries.begin() + static_cast<ptrdiff_t>(idx));
  if (meta.live_count() == 0) {
    HardlinkMeta unlinked;
    unlinked.entries.push_back({0, kHlUnlinkedHint, std::move(last_guest)});
    (void)write_hardlink_meta(body, unlinked);
    if (unlink(body) != 0 && errno != ENOENT) {
      int err = errno;
      cleanup_empty_hardlink_dir(body);
      errno = err;
      return -1;
    }
    cleanup_empty_hardlink_dir(body);
    return 0;
  }
  (void)write_hardlink_meta(body, meta);
  return 0;
}

int rename_file(const char* from, const char* to, unsigned flags) {
  auto raw = [&]() -> int {
    return flags ? static_cast<int>(syscall(SYS_renameat2, AT_FDCWD, from, AT_FDCWD, to, flags))
                 : rename(from, to);
  };
  const ContainerRoot cf = parse_container(from);
  const ContainerRoot ct = parse_container(to);
  if (cf.kind == ContainerKind::kNone && ct.kind == ContainerKind::kNone &&
      !is_container_ancestor(from) && !is_container_ancestor(to))
    return raw();
  if ((cf.kind != ContainerKind::kNone && is_in_hardlink_dir(from, cf)) ||
      (ct.kind != ContainerKind::kNone && is_in_hardlink_dir(to, ct))) {
    errno = ENOENT;
    return -1;
  }

  HardlinkLock lock;
  if (!lock.ok()) {
    errno = lock.err();
    return -1;
  }

  struct stat from_st{}, to_st{};
  const bool from_exists = (lstat(from, &from_st) == 0);
  if (!from_exists) return raw();
  const bool to_exists = (lstat(to, &to_st) == 0);
  const bool is_noreplace = (flags & 1u) != 0;
  const bool is_exchange = (flags & 2u) != 0;
  if (is_noreplace && to_exists) return raw();
  if (is_exchange && !to_exists) return raw();
  if (!is_exchange && !parent_dir_ok(to, nullptr)) return raw();
  if (!is_exchange && to_exists) {
    if (S_ISDIR(from_st.st_mode) != S_ISDIR(to_st.st_mode)) return raw();
    if (S_ISDIR(from_st.st_mode) && dir_has_entries(to)) return raw();
  }
  if (!is_exchange && S_ISDIR(from_st.st_mode)) {
    const size_t flen = strlen(from);
    if (strncmp(to, from, flen) == 0 && to[flen] == '/') return raw();
  }

  char from_body[kMax] = {}, to_body[kMax] = {};
  ino_t from_alias_ino = 0, to_alias_ino = 0;
  const bool from_is_alias =
      S_ISLNK(from_st.st_mode) && hardlink_alias_raw(from, from_body, &from_alias_ino);
  bool to_is_alias =
      to_exists && S_ISLNK(to_st.st_mode) && hardlink_alias_raw(to, to_body, &to_alias_ino);

  // POSIX: rename(a, b) where a and b refer to the same inode is a no-op.
  if (flags == 0 && from_is_alias && to_is_alias && strcmp(from_body, to_body) == 0) return 0;

  auto strip_trailing_slash = [](const char* p) {
    std::string s(p);
    while (s.size() > 1 && s.back() == '/') s.pop_back();
    return s;
  };
  const std::string from_norm = strip_trailing_slash(from);
  const std::string to_norm = strip_trailing_slash(to);
  std::vector<MovedAlias> from_moved, to_moved;
  if (from_is_alias) {
    const char* og = host_to_guest_rel(from_norm.c_str());
    const char* ng = host_to_guest_rel(to_norm.c_str());
    if (!og || !ng) {
      errno = EXDEV;
      return -1;
    }
    from_moved.push_back({from_norm, to_norm, og, ng, from_body, from_alias_ino});
  } else if (S_ISDIR(from_st.st_mode)) {
    if (int e = collect_aliases_under(from_norm, from_norm, to_norm, &from_moved)) {
      errno = e;
      return -1;
    }
  }
  if (is_exchange) {
    if (to_is_alias) {
      const char* og = host_to_guest_rel(to_norm.c_str());
      const char* ng = host_to_guest_rel(from_norm.c_str());
      if (!og || !ng) {
        errno = EXDEV;
        return -1;
      }
      to_moved.push_back({to_norm, from_norm, og, ng, to_body, to_alias_ino});
    } else if (S_ISDIR(to_st.st_mode)) {
      if (int e = collect_aliases_under(to_norm, to_norm, from_norm, &to_moved)) {
        errno = e;
        return -1;
      }
    }
  }

  if (!validate_moved_aliases(from_moved) || !validate_moved_aliases(to_moved)) {
    errno = EXDEV;
    return -1;
  }

  // Reconcile every affected backing file BEFORE changing any names so a surviving
  // pending-remove alias or interrupted promotion is resolved while old paths still exist.
  if (int e = reconcile_moved_aliases(from_moved)) {
    errno = e;
    return -1;
  }
  if (int e = reconcile_moved_aliases(to_moved)) {
    errno = e;
    return -1;
  }

  std::vector<std::pair<std::string, std::string>> promoted_map;
  if (int e = promote_moved_aliases(from_moved, promoted_map)) {
    errno = e;
    return -1;
  }
  if (int e = promote_moved_aliases(to_moved, promoted_map)) {
    errno = e;
    return -1;
  }

  std::vector<StagedBodyRename> staged_renames;
  if (int e = stage_moved_alias_paths(from_moved, to_moved, &staged_renames)) {
    errno = e;
    return -1;
  }
  auto rollback_staged = [&]() {
    for (const auto& s : staged_renames) (void)write_hardlink_meta(s.body.c_str(), s.orig_meta);
  };

  if (flags == 0 && to_is_alias) {
    // Re-check `to` in case reconciliation or promotion retargeted its backing file.
    to_is_alias = hardlink_alias_raw(to, to_body, &to_alias_ino);
  }

  if (flags == 0 && to_is_alias) {
    HardlinkMeta to_meta;
    bool have_meta = (read_hardlink_meta_path(to_body, &to_meta) == 0);
    if (have_meta) {
      if (int e = reconcile_meta(to_body, &to_meta)) {
        rollback_staged();
        errno = e;
        return -1;
      }
      // Refresh to_alias_ino in case reconcile_meta() retargeted an unretargeted alias.
      struct stat cur_to{};
      if (lstat(to, &cur_to) == 0) to_alias_ino = cur_to.st_ino;
    }
    size_t idx = to_meta.entries.size();
    if (have_meta) {
      for (size_t i = 0; i < to_meta.entries.size(); ++i) {
        if (to_meta.entries[i].alias_ino == static_cast<uint64_t>(to_alias_ino) &&
            to_meta.entries[i].state == kHlCommitted) {
          idx = i;
          break;
        }
      }
    }
    std::string last_guest;
    if (idx < to_meta.entries.size()) {
      last_guest = to_meta.entries[idx].guest_path;
      to_meta.entries[idx].state = kHlPendingRemove;
      if (int e = write_hardlink_meta(to_body, to_meta)) {
        rollback_staged();
        errno = e;
        return -1;
      }
    }
    if (raw() != 0) {
      int err = errno;
      if (idx < to_meta.entries.size()) {
        to_meta.entries[idx].state = kHlCommitted;
        (void)write_hardlink_meta(to_body, to_meta);
      }
      rollback_staged();
      errno = err;
      return -1;
    }
    if (idx < to_meta.entries.size()) {
      to_meta.entries.erase(to_meta.entries.begin() + static_cast<ptrdiff_t>(idx));
      if (to_meta.live_count() == 0) {
        HardlinkMeta unlinked;
        unlinked.entries.push_back({0, kHlUnlinkedHint, std::move(last_guest)});
        (void)write_hardlink_meta(to_body, unlinked);
        (void)unlink(to_body);
        cleanup_empty_hardlink_dir(to_body);
      } else {
        (void)write_hardlink_meta(to_body, to_meta);
      }
    }
  } else {
    if (raw() != 0) {
      int err = errno;
      rollback_staged();
      errno = err;
      return -1;
    }
  }

  for (const auto& s : staged_renames) {
    (void)write_hardlink_meta(s.body.c_str(), s.final_meta);
  }
  return 0;
}

void reconcile_container_hardlinks(const char* container_root_host) {
  if (!container_root_host || !is_container_root(container_root_host)) return;
  HardlinkLock lock;
  if (!lock.ok()) return;
  std::string dir(container_root_host);
  while (dir.size() > 1 && dir.back() == '/') dir.pop_back();
  dir += "/";
  dir.append(kHardLinkDirName.data(), kHardLinkDirName.size());
  DIR* d = opendir(dir.c_str());
  if (!d) return;
  std::vector<std::string> names;
  while (dirent* de = readdir(d)) {
    if (strcmp(de->d_name, ".") != 0 && strcmp(de->d_name, "..") != 0)
      names.emplace_back(de->d_name);
  }
  closedir(d);

  for (const auto& name : names) {
    std::string entry = dir + "/" + name;
    struct stat st{};
    if (lstat(entry.c_str(), &st) != 0) continue;
    if (S_ISREG(st.st_mode)) {
      HardlinkMeta meta;
      if (read_hardlink_meta_path(entry.c_str(), &meta) != 0) continue;
      if (meta.has_pending()) {
        (void)reconcile_meta(entry.c_str(), &meta);
      } else if (meta.live_count() == 0) {
        (void)unlink(entry.c_str());
      }
    } else if (S_ISLNK(st.st_mode)) {
      bool keep = false;
      (void)check_or_reclaim_links_symlink(entry.c_str(), &keep);
    }
  }
  (void)rmdir(dir.c_str());
}

}  // namespace idroid::path
