// SPDX-License-Identifier: GPL-3.0-or-later

#include "path.h"

#include <atomic>
#include <cerrno>
#include <cstdio>
#include <mutex>
#include <fcntl.h>
#if __has_include(<linux/openat2.h>)
#include <linux/openat2.h>
#endif
#include <string>
#include <string_view>
#include <sys/file.h>
#include <sys/syscall.h>
#include <sys/xattr.h>
#include <cstdlib>

#include <cstring>
#include <sys/stat.h>
#include <unistd.h>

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
    // it is still traversed under "/.nofollow/" and NOFOLLOW_ANY.
    char alias_body[kMax];
    if ((prefixed || no_link_anywhere) && !hardlink_alias(tmp, alias_body)) return darwin::ELOOP_;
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
                 bool* have_st, const char* base) {
  return resolve_impl(guest, follow_last, host_out, nullptr, base, false, st_out, have_st);
}

namespace {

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

bool container_link_backing_dir(const char* src, const char* dst, std::string* backing_dir_out) {
  const ContainerRoot cs = parse_container(src);
  const ContainerRoot cd = parse_container(dst);
  if (cs.kind == ContainerKind::kNone || cd.kind == ContainerKind::kNone) return false;
  if (src[cs.host_end] != '/' || dst[cd.host_end] != '/') return false;
  if (is_in_hardlink_dir(dst, cd)) return false;
  if (parse_backing_ino(src, cs, nullptr)) {
    if (!alias_matches_backing_container(dst, cd, src, cs)) return false;
    *backing_dir_out = std::string(src, cs.host_end) + "/" + std::string(kHardLinkDirName);
    return true;
  }
  if (is_in_hardlink_dir(src, cs)) return false;
  if (same_container(src, cs, dst, cd)) {
    *backing_dir_out = std::string(src, cs.host_end) + "/" + std::string(kHardLinkDirName);
    return true;
  }
  if (cs.kind == ContainerKind::kAppGroup &&
      (cd.kind == ContainerKind::kAppData || cd.kind == ContainerKind::kPluginData)) {
    *backing_dir_out = std::string(src, cs.host_end) + "/" + std::string(kHardLinkDirName);
    return true;
  }
  if (cd.kind == ContainerKind::kAppGroup &&
      (cs.kind == ContainerKind::kAppData || cs.kind == ContainerKind::kPluginData)) {
    *backing_dir_out = std::string(dst, cd.host_end) + "/" + std::string(kHardLinkDirName);
    return true;
  }
  return false;
}

void cleanup_empty_hardlink_dir(const char* body_path) {
  const char* slash = strrchr(body_path, '/');
  if (!slash) return;
  std::string dir(body_path, static_cast<size_t>(slash - body_path));
  (void)rmdir(dir.c_str());
}

// Emulates a hard link inside an app or AppGroup container when Android SELinux denies link(2)
// on app_data_file. Moves the regular file once into <container>/.idroid-links/<inode> via
// RENAME_EXCHANGE, tracks its link count in user.idroid.hardlinks, and exposes all guest names
// as aliases pointing to that single inode.
int publish_container_link(int fd, const char* src, const char* dst, const std::string& backing_dir) {
  struct stat st;
  if (fstat(fd, &st)) return errno;
  if (!S_ISREG(st.st_mode)) return S_ISDIR(st.st_mode) ? EPERM : EACCES;

  std::string body;
  uint32_t links = 0;
  bool materialized = false;
  ssize_t xlen = fgetxattr(fd, darwin::kHardLinks, &links, sizeof links);
  if (xlen == sizeof links) {
    if (links == 0) return ENOENT;
    if (links == UINT32_MAX) return EMLINK;
    // Another thread may have materialized `src` while we waited on flock(fd); find the live
    // backing path through /proc/self/fd.
    char proc[64], live[kMax];
    format_proc_self_fd(proc, sizeof proc, fd);
    ssize_t n = readlink(proc, live, sizeof live - 1);
    if (n <= 0) return EIO;
    live[n] = '\0';
    const ContainerRoot cb = parse_container(live);
    const ContainerRoot cd = parse_container(dst);
    ino_t live_ino = 0;
    if (cb.kind == ContainerKind::kNone || !parse_backing_ino(live, cb, &live_ino) ||
        live_ino != st.st_ino || !alias_matches_backing_container(dst, cd, live, cb))
      return EACCES;
    body.assign(live, static_cast<size_t>(n));
  } else if (xlen >= 0) {
    return EIO;
  } else if (errno != ENODATA) {
    return errno;
  } else {
    if (st.st_nlink != 1) return EACCES;
    struct stat lst;
    if (lstat(src, &lst) != 0) return errno;
    if (lst.st_dev != st.st_dev || lst.st_ino != st.st_ino) return ENOENT;
    if (lstat(dst, &lst) == 0) return EEXIST;
    if (errno != ENOENT) return errno;
    // Validate dst's parent before moving src into .idroid-links.
    if (const char* slash = strrchr(dst, '/'); slash && slash > dst) {
      std::string parent(dst, static_cast<size_t>(slash - dst));
      struct stat pst;
      if (lstat(parent.c_str(), &pst) != 0) return errno;
      if (!S_ISDIR(pst.st_mode)) return ENOTDIR;
    }
    if (mkdir(backing_dir.c_str(), 0700) && errno != EEXIST) return errno;
    struct stat dst_dir_st;
    if (lstat(backing_dir.c_str(), &dst_dir_st) || !S_ISDIR(dst_dir_st.st_mode)) return ENOTDIR;
    body = backing_dir + "/" + std::to_string(st.st_ino);
    const char* guest_target = host_to_guest_rel(body.c_str());
    if (!guest_target) return EIO;
    links = 1;
    if (fsetxattr(fd, darwin::kHardLinks, &links, sizeof links, 0)) return errno;
    if (symlink(guest_target, body.c_str())) {
      int error = errno;
      fremovexattr(fd, darwin::kHardLinks);
      return error;
    }
    if (syscall(SYS_renameat2, AT_FDCWD, src, AT_FDCWD, body.c_str(), 2 /*RENAME_EXCHANGE*/)) {
      int error = errno;
      unlink(body.c_str());
      fremovexattr(fd, darwin::kHardLinks);
      cleanup_empty_hardlink_dir(body.c_str());
      return error;
    }
    materialized = true;
  }

  const char* guest_target = host_to_guest_rel(body.c_str());
  if (!guest_target) return EIO;
  if (symlink(guest_target, dst)) {
    int error = errno;
    if (materialized) {
      if (syscall(SYS_renameat2, AT_FDCWD, body.c_str(), AT_FDCWD, src, 2 /*RENAME_EXCHANGE*/) == 0) {
        unlink(body.c_str());
        fremovexattr(fd, darwin::kHardLinks);
        cleanup_empty_hardlink_dir(body.c_str());
      }
    }
    return error;
  }
  ++links;
  if (!fsetxattr(fd, darwin::kHardLinks, &links, sizeof links, 0)) return 0;
  int error = errno;
  unlink(dst);
  return error;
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
  std::string backing_dir;
  if (container_link_backing_dir(src, dst, &backing_dir)) {
    struct stat st;
    if (!lstat(dst, &st)) return EEXIST;
    int fd = open(src, O_RDONLY | O_NONBLOCK | O_CLOEXEC | O_NOFOLLOW);
    if (fd < 0) return errno == ELOOP ? error : errno;
    error = flock(fd, LOCK_EX) ? errno : publish_container_link(fd, src, dst, backing_dir);
    close(fd);
    return error;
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
  const ContainerRoot cn = parse_container(name);
  if (cn.kind == ContainerKind::kNone || is_in_hardlink_dir(name, cn)) return false;
  char target[kMax];
  const ssize_t n = readlink(name, target, sizeof target - 1);
  if (n <= 0 || target[0] != '/') return false;
  target[n] = '\0';
  const bool root_slash = g_root_len == 1 && g_root[0] == '/';
  const int len = root_slash ? snprintf(body, kMax, "%s", target)
                             : snprintf(body, kMax, "%s%s", g_root, target);
  if (len < 0 || static_cast<size_t>(len) >= kMax) return false;
  const ContainerRoot cb = parse_container(body);
  ino_t want_ino = 0;
  if (cb.kind == ContainerKind::kNone || !parse_backing_ino(body, cb, &want_ino) ||
      !alias_matches_backing_container(name, cn, body, cb))
    return false;
  struct stat st;
  uint32_t links;
  return !lstat(body, &st) && S_ISREG(st.st_mode) && st.st_ino == want_ino &&
         lgetxattr(body, darwin::kHardLinks, &links, sizeof links) == sizeof links;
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
  for (int tries = 0; tries < 4; ++tries) {
    char body[kMax];
    if (!hardlink_alias(name, body)) return unlink(name);
    int fd = open(body, O_RDONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK);
    if (fd < 0) return errno == ENOENT ? unlink(name) : -1;
    uint32_t links;
    int error = 0;
    bool retry = false;
    if (flock(fd, LOCK_EX)) {
      error = errno;
    } else {
      char check[kMax];
      if (!hardlink_alias(name, check)) {
        // Name was unlinked or replaced by a non-alias while waiting on flock(fd).
        error = unlink(name) ? errno : 0;
      } else if (strcmp(check, body) != 0) {
        // Name was replaced by an alias to a different backing file; retry on that one.
        retry = true;
      } else if (fgetxattr(fd, darwin::kHardLinks, &links, sizeof links) != sizeof links || !links) {
        error = unlink(name) ? errno : 0;
      } else {
        --links;
        if (fsetxattr(fd, darwin::kHardLinks, &links, sizeof links, 0)) {
          error = errno;
        } else if (unlink(name)) {
          error = errno;
          ++links;
          fsetxattr(fd, darwin::kHardLinks, &links, sizeof links, 0);
        } else if (!links) {
          if (unlink(body) && errno != ENOENT) error = errno;
          cleanup_empty_hardlink_dir(body);
        }
      }
    }
    close(fd);
    if (retry) continue;
    if (!error) return 0;
    errno = error;
    return -1;
  }
  return unlink(name);
}

int rename_file(const char* from, const char* to, unsigned flags) {
  auto raw = [&]() -> int {
    return flags ? static_cast<int>(syscall(SYS_renameat2, AT_FDCWD, from, AT_FDCWD, to, flags))
                 : rename(from, to);
  };
  if (flags != 0) return raw();
  for (int tries = 0; tries < 4; ++tries) {
    char to_body[kMax];
    if (!hardlink_alias(to, to_body)) return raw();
    char from_body[kMax];
    if (hardlink_alias(from, from_body) && strcmp(from_body, to_body) == 0) return 0;
    int fd = open(to_body, O_RDONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK);
    if (fd < 0) return raw();
    if (flock(fd, LOCK_EX) != 0) {
      int err = errno;
      close(fd);
      errno = err;
      return -1;
    }
    char check[kMax];
    if (!hardlink_alias(to, check)) {
      close(fd);
      return raw();
    }
    if (strcmp(check, to_body) != 0) {
      close(fd);
      continue;
    }
    if (hardlink_alias(from, from_body) && strcmp(from_body, to_body) == 0) {
      close(fd);
      return 0;
    }
    if (rename(from, to) != 0) {
      int err = errno;
      close(fd);
      errno = err;
      return -1;
    }
    uint32_t links = 0;
    if (fgetxattr(fd, darwin::kHardLinks, &links, sizeof links) == sizeof links && links > 0) {
      --links;
      if (fsetxattr(fd, darwin::kHardLinks, &links, sizeof links, 0) == 0 && links == 0) {
        (void)unlink(to_body);
        cleanup_empty_hardlink_dir(to_body);
      }
    }
    close(fd);
    return 0;
  }
  return raw();
}

}  // namespace idroid::path
