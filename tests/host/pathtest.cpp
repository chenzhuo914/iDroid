// SPDX-License-Identifier: GPL-3.0-or-later

// Host test of path::resolve (built for Android, run on the device): "." and ".." are
// looked up inside a directory, as XNU's namei does, so a path prefix that is a file is
// ENOTDIR and one that is not there ENOENT; symbolic links are resolved before them.
//   scripts/test-host.sh
#include <fcntl.h>
#include <atomic>
#include <cerrno>
#include <cstdarg>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <sys/file.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <sys/xattr.h>
#include <thread>
#include <tuple>
#include <unistd.h>
#include <vector>

#include "../../kernel/darwin.h"
#include "../../kernel/open_guard.h"
#include "../../kernel/path.h"
#include "../../kernel/sandbox.h"

namespace idroid {
uint32_t g_log_mask = 0;
void logf(const char* fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  vfprintf(stderr, fmt, ap);
  va_end(ap);
  fputc(10, stderr);
}
[[noreturn]] void fatal(const char* fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  vfprintf(stderr, fmt, ap);
  va_end(ap);
  abort();
}
}  // namespace idroid

using namespace idroid;

static int failures;

// Like openlock's probe_race, target the next free descriptor. Both
// change_fd on an empty slot and open_before_fork take this guard. At
// that point a temporary lookup fd must never be visible to either.
static void lookup_race(const char* name, const struct stat& expected) {
  const int source = open("/dev/null", O_RDONLY);
  const int slot = dup(source);
  if (slot < 0 || close(slot)) {
    if (source >= 0) close(source);
    ++failures;
    return;
  }
  auto check = [&] {
    char host[path::kMax];
    struct stat st{};
    bool have = false;
    return !path::resolve_stat(name, true, host, &st, &have) && have &&
           st.st_dev == expected.st_dev && st.st_ino == expected.st_ino;
  };
  {
    Hold guard(trap::g_open_lock);
    if (!check()) ++failures;  // fallback must also work with the guard held
  }
  std::atomic<bool> started{false}, stop{false};
  bool lookup_ok = true, slot_ok = true;
  std::thread reader([&] {
    do {
      if (!check()) lookup_ok = false;
      started = true;
    } while (!stop);
  });
  while (!started) std::this_thread::yield();
  for (int i = 0; i < 1024; ++i) {
    {
      Hold guard(trap::g_open_lock);
      if (fcntl(slot, F_GETFD) >= 0 || errno != EBADF || dup2(source, slot) != slot) {
        slot_ok = false;
        break;
      }
    }
    struct stat st{};
    if (fstat(slot, &st) || !S_ISCHR(st.st_mode) || close(slot)) {
      slot_ok = false;
      break;
    }
  }
  stop = true;
  reader.join();
  close(source);
  if (!lookup_ok || !slot_ok) {
    fprintf(stderr, "FAIL direct lookup racing descriptor replacement\n");
    ++failures;
  }
}

// Resolves path; it has to fail with want (0: succeed), into host_want when given.
static void expect(const char* path, int want, const char* host_want = nullptr, bool follow = true,
                   bool no_link_anywhere = false) {
  char host[path::kMax];
  int e = path::resolve(path, follow, host, nullptr, nullptr, no_link_anywhere);
  if (e != want) {
    fprintf(stderr, "FAIL %s: errno %d, want %d\n", path, e, want);
    ++failures;
  } else if (want == 0 && host_want && strcmp(host, host_want) != 0) {
    fprintf(stderr, "FAIL %s: host %s, want %s\n", path, host, host_want);
    ++failures;
  } else {
    printf("ok %s\n", path);
  }
}

// Linux CI normally permits link(2). Exercise the same fallback as a denied Android link
// for both iOS (NetworkCache) and macOS Safari (WebKitCache/Version 17/Records/...).
static bool cache_links(const char* base_guest, bool nested_records) {
  std::string cache = std::string(path::root()) + base_guest;
  std::string blobs = cache + "/Blobs", records = cache + "/Records";
  std::string rec_dir = nested_records ? records + "/part/Resource" : records;
  std::string hash = blobs + "/hash";
  std::string record = rec_dir + "/key-blob", other = rec_dir + "/other-blob";
  if (mkdir(cache.c_str(), 0700) || mkdir(blobs.c_str(), 0700) || mkdir(records.c_str(), 0700)) return false;
  if (nested_records && (mkdir((records + "/part").c_str(), 0700) || mkdir(rec_dir.c_str(), 0700))) return false;
  FILE* f = fopen(hash.c_str(), "w");
  if (!f) return false;
  fputs("body", f);
  fclose(f);

  char body[path::kMax];
  auto check = [&](const char* guest, unsigned links) {
    struct stat st;
    if (path::resolve(guest, true, body) || stat(body, &st)) return false;
    darwin::apply_guest_mode(st, body, -1);
    return st.st_nlink == links && st.st_size == 4;
  };
  std::string source = std::string(base_guest) + "/Blobs/hash";
  std::string rec_guest = std::string(base_guest) + (nested_records ? "/Records/part/Resource/key-blob" : "/Records/key-blob");
  bool ok = path::link_fallback(hash.c_str(), record.c_str(), EACCES) == 0 && check(source.c_str(), 2);
  // A second link starts from the hash again, now the alias link_fallback left there (WebKit
  // links the hash to each record): linkat takes the alias for the body it stands for.
  char alias[path::kMax];
  if (ok) ok = path::blob_alias(hash.c_str(), alias) && !strcmp(alias, body);
  // A guest's own link to the hash leads to the body too, but is no alias: it stays a link.
  std::string guest_link = blobs + "/guest-link";
  if (ok && symlink("hash", guest_link.c_str())) ok = false;
  if (ok && path::blob_alias(guest_link.c_str(), alias)) {
    fprintf(stderr, "FAIL a guest link to the hash alias taken for one\n");
    ok = false;
  }
  unlink(guest_link.c_str());
  if (ok) ok = path::link_fallback(alias, other.c_str(), EPERM) == 0 && check(source.c_str(), 3);
  if (ok) ok = check((std::string(base_guest) + (nested_records ? "/Records/part/Resource/other-blob" : "/Records/other-blob")).c_str(), 3);
  if (ok) ok = check(rec_guest.c_str(), 3);
  if (path::unlink_file(record.c_str()) || !check(source.c_str(), 2)) ok = false;
  if (path::unlink_file(other.c_str()) || !check(source.c_str(), 1)) ok = false;
  if (path::unlink_file(hash.c_str()) || access(body, F_OK) == 0 || errno != ENOENT) ok = false;
  rmdir((blobs + "/.idroid").c_str());
  rmdir(blobs.c_str());
  if (nested_records) {
    rmdir(rec_dir.c_str());
    rmdir((records + "/part").c_str());
  }
  rmdir(records.c_str());
  rmdir(cache.c_str());
  return ok;
}

int main() {
  const char* tmp = getenv("TMPDIR");
  if (!tmp || !*tmp) tmp = access("/data/local/tmp", W_OK) == 0 ? "/data/local/tmp" : "/tmp";
  char root[path::kMax], p[path::kMax], want[path::kMax];
  snprintf(root, sizeof root, "%s/pathtest.XXXXXX", tmp);
  if (!mkdtemp(root)) {
    perror("mkdtemp");
    return 2;
  }
  auto at = [&](const char* rel, char* out) { snprintf(out, path::kMax, "%s%s", root, rel); };
  at("/dir", p); mkdir(p, 0755);
  at("/dir/sub", p); mkdir(p, 0755);
  at("/dir/file", p); if (FILE* f = fopen(p, "w")) fclose(f);
  at("/other", p); mkdir(p, 0755);
  at("/link", p); symlink("dir", p);
  path::set_shm_parent(root);
  path::set_root(root);
  if (!cache_links("/NetworkCache", false)) {
    fprintf(stderr, "FAIL NetworkCache blob links\n");
    ++failures;
  }
  at("/WebKitCache", p); mkdir(p, 0700);
  if (!cache_links("/WebKitCache/Version 17", true)) {
    fprintf(stderr, "FAIL WebKitCache blob links\n");
    ++failures;
  }
  // Unrelated directories and cross-cache targets must keep the original link(2) error.
  std::string unrelated_src = std::string(root) + "/dir/file";
  std::string unrelated_dst = std::string(root) + "/other/key-blob";
  if (path::link_fallback(unrelated_src.c_str(), unrelated_dst.c_str(), EACCES) != EACCES) {
    fprintf(stderr, "FAIL unrelated link_fallback should return EACCES\n");
    ++failures;
  }
  std::string cross_src = std::string(root) + "/NetworkCache/Blobs/hash";
  std::string cross_dst = std::string(root) + "/WebKitCache/Records/key-blob";
  if (path::link_fallback(cross_src.c_str(), cross_dst.c_str(), EACCES) != EACCES) {
    fprintf(stderr, "FAIL cross-cache link_fallback should return EACCES\n");
    ++failures;
  }
  at("/WebKitCache", p); rmdir(p);
  // A guest's own links are no aliases of a body: outside a cache, and inside one.
  char alias[path::kMax];
  at("/link", p);
  if (path::blob_alias(p, alias)) {
    fprintf(stderr, "FAIL an ordinary link taken for a blob alias\n");
    ++failures;
  }
  at("/NetworkCache", p); mkdir(p, 0700);
  at("/NetworkCache/Blobs", p); mkdir(p, 0700);
  at("/NetworkCache/Blobs/real", p); if (FILE* f = fopen(p, "w")) fclose(f);
  at("/NetworkCache/Blobs/guest-link", p); symlink("real", p);
  if (path::blob_alias(p, alias)) {
    fprintf(stderr, "FAIL a guest link in Blobs taken for a blob alias\n");
    ++failures;
  } else {
    printf("ok blob aliases are publish_blob's links only\n");
  }
  unlink(p);
  at("/NetworkCache/Blobs/real", p); unlink(p);
  at("/NetworkCache/Blobs", p); rmdir(p);
  at("/NetworkCache", p); rmdir(p);

  // A path through directories: "." and ".." take back what they follow.
  at("/dir/file", want);
  expect("/dir/sub/../file", 0, want);
  expect("/.nofollow/dir/file", 0, want, false);
  expect("/.nofollow//dir/file", 0, want);
  expect("/.nofollow/link/file", darwin::ELOOP_, nullptr, false);
  expect("/.nofollow/link", darwin::ELOOP_);
  at("/link", want);
  expect("/.nofollow/link", 0, want, false);
  at("/.nofollow-other", want);
  expect("/.nofollow-other", 0, want);
  at("/dir", want);
  expect("/dir/../dir", 0, want);
  expect("/dir/sub/../../dir", 0, want);
  // The guest's "/" is the root and a slash: resolve keeps it as root + "/".
  snprintf(want, sizeof want, "%s/", root);
  expect("/..", 0, want);
  expect("/.", 0, want);

  // What ".." follows must be a directory, as XNU's namei checks: a file is ENOTDIR,
  // and a component that is not there is ENOENT, never skipped over.
  expect("/dir/file/..", darwin::ENOTDIR_);
  expect("/dir/file/.", darwin::ENOTDIR_);
  expect("/dir/file/.", darwin::ENOTDIR_, nullptr, false);
  expect("/missing/../dir", darwin::ENOENT_);

  // A symbolic link is resolved first: ".." is the target's.
  at("/dir/file", want);
  expect("/link/../dir/file", 0, want);

  // Relative paths start from the working directory, which is a directory too.
  if (path::chdir("/dir")) {
    fprintf(stderr, "FAIL chdir /dir\n");
    ++failures;
  } else {
    at("/dir/file", want);
    expect("sub/../file", 0, want);
    snprintf(want, sizeof want, "%s/", root);
    expect("..", 0, want);
  }

  // "/.nofollow/" (XNU CN_NOFOLLOW_ANY) forbids traversing any symlink: following calls
  // fail with ELOOP on a link anywhere (last component included), while non-following calls
  // (follow = false, e.g. lstat/unlink/rename/open(O_SYMLINK)) still address a final link
  // itself and fail with ELOOP only when a link lies in the middle.
  at("/dir/file", want);
  expect("/.nofollow/dir/file", 0, want);
  at("/dir", want);  // without the prefix a link is followed
  expect("/link", 0, want);
  expect("/.nofollow/link", darwin::ELOOP_, nullptr, true);
  at("/link", want);
  expect("/.nofollow/link", 0, want, false);
  expect("/.nofollow/link/file", darwin::ELOOP_, nullptr, false);
  expect("/.nofollow/link/../dir", darwin::ELOOP_, nullptr, true);
  at("/dir/file", want);
  expect("/.nofollow/dir/../dir/file", 0, want);
  expect("/.nofollow/missing", 0, nullptr);  // resolve does not look: the host call reports it
  // Explicit no_link_anywhere (FSOPT_NOFOLLOW_ANY): ELOOP on a link in the middle, while
  // follow = false still reaches a link at the end.
  at("/dir/file", want);
  expect("/link/file", 0, want, true, false);
  expect("/link/file", darwin::ELOOP_, nullptr, true, true);
  expect("/link/file", darwin::ELOOP_, nullptr, false, true);
  at("/link", want);
  expect("/link", 0, want, false, true);
  at("/dir/file", want);
  expect("/dir/sub/../file", 0, want, true, true);
  // The name alone is not the prefix: it is an ordinary component, which is not there.
  snprintf(want, sizeof want, "%s/.nofollow", root);
  expect("/.nofollow", 0, want);
  // With the slash after it the prefix is the whole path: the root, as XNU resolves it.
  snprintf(want, sizeof want, "%s/", root);
  expect("/.nofollow/", 0, want);

  // The optional single-lookup path must agree with the walk and must not
  // reuse the previous identity of a writable directory.
  {
    at("/Users", p); mkdir(p, 0755);
    at("/Users/app", p); mkdir(p, 0755);
    at("/Users/app/cache", p); mkdir(p, 0755);
    at("/Users/app/cache/.file", p); if (FILE* f = fopen(p, "w")) fclose(f);
    darwin::g_macos_ssv = true;
    // Match the kernel's opt-in on Android hosts with older syscall filters.
#ifdef __ANDROID__
    path::g_direct_lookup = getenv("IDROID_TEST_DIRECT_LOOKUP") != nullptr;
#else
    path::g_direct_lookup = true;
#endif
    const char* file = "/Users/app/cache/.file";
    char host[path::kMax], guest[path::kMax];
    struct stat st{}, expected{};
    bool have = false;
    if (stat(p, &expected) || path::resolve_stat(file, true, host, &st, &have) || !have ||
        strcmp(host, p) || st.st_ino != expected.st_ino || st.st_dev != expected.st_dev ||
        path::resolve(file, true, host, guest) || strcmp(host, p) || strcmp(guest, file)) {
      fprintf(stderr, "FAIL mutable path spelling or metadata\n");
      ++failures;
    }
    if (path::g_direct_lookup) lookup_race(file, expected);
    expect("/Users/app//cache/./.file", 0, p);
    expect("/Users/app/cache/../cache/.file", 0, p);
    expect("/Users/app/cache/.file/..", darwin::ENOTDIR_);
    at("/Users/app/cache/new", want);
    expect("/Users/app/cache/new", 0, want);
    unlink(p);
    at("/Users/app/cache", p); rmdir(p);
    if (symlink("/dir", p)) { perror("symlink"); ++failures; }
    expect("/Users/app/cache", 0, p, false);
    expect("/Users/app/cache/file", darwin::ELOOP_, nullptr, true, true);
    expect("/.nofollow/Users/app/cache/file", darwin::ELOOP_);
    at("/dir/file", want);
    expect("/Users/app/cache/file", 0, want);
    unlink(p);
    if (symlink("../../other", p)) { perror("symlink"); ++failures; }
    at("/other", want);
    expect("/Users/app/cache", 0, want);
    unlink(p);
    at("/Users/app", p); rmdir(p);
    at("/Users", p); rmdir(p);
    path::g_direct_lookup = false;
    darwin::g_macos_ssv = false;
  }

  // System path cache: writable iOS roots (g_macos_ssv == false) must never cache
  // symlinks across mutations, while sealed macOS roots cache eligible entries, reuse
  // final lstat metadata in resolve_stat, and stay race-free on slot collisions.
  {
    auto mk = [&](const char* rel) {
      at(rel, p);
      mkdir(p, 0755);
    };
    auto touch = [&](const char* rel, const char* body) {
      at(rel, p);
      if (FILE* f = fopen(p, "w")) {
        fputs(body, f);
        fclose(f);
      }
    };
    mk("/usr");
    mk("/usr/lib");
    mk("/usr/local");
    mk("/System");
    mk("/System/Library");
    mk("/System/Library/Caches");
    mk("/System/Volumes");
    mk("/System/Volumes/Data");
    touch("/usr/lib/a", "a");
    touch("/usr/lib/b", "bb");
    touch("/usr/local/a", "a");
    touch("/usr/local/b", "bb");
    at("/usr/lib/link", p);
    symlink("a", p);
    at("/usr/local/link", p);
    symlink("a", p);

    // 1. iOS (unsealed): replacing symlink must be visible immediately.
    darwin::g_macos_ssv = false;
    at("/usr/lib/a", want);
    expect("/usr/lib/link", 0, want);
    at("/usr/lib/link", p);
    unlink(p);
    symlink("b", p);
    at("/usr/lib/b", want);
    expect("/usr/lib/link", 0, want);

    // 2. macOS sealed root: verify resolve_stat returns final metadata and exclusions stay uncached.
    darwin::g_macos_ssv = true;
    struct stat rst{};
    bool have_st = false;
    char host_buf[path::kMax];
    if (path::resolve_stat("/usr/lib/b", true, host_buf, &rst, &have_st) != 0 || !have_st ||
        rst.st_size != 2) {
      fprintf(stderr, "FAIL resolve_stat metadata reuse\n");
      ++failures;
    } else {
      printf("ok resolve_stat metadata reuse\n");
    }
    // fchdir may use the host's canonical directory only inside the sealed
    // tree. Neither a file nor an invalid fd may change the caller's cwd.
    for (const char* dir : {"/usr/lib", "/usr/local", "/System/Library/Caches", "/System/Volumes/Data"}) {
      const std::string old = path::process_cwd();
      at(dir, p);
      int fd = open(p, O_RDONLY | O_DIRECTORY);
      char guest[path::kMax], sealed[path::kMax];
      const bool immutable = !strcmp(dir, "/usr/lib");
      if (fd < 0 || path::fd_guest_path(fd, guest, sealed) || strcmp(guest, dir) ||
          strcmp(sealed, immutable ? p : "") || path::chdir_fd(fd, true) ||
          strcmp(path::cwd(), dir) || old != path::process_cwd()) {
        fprintf(stderr, "FAIL fchdir for %s\n", dir);
        ++failures;
      }
      if (fd >= 0) close(fd);
      path::thread_cwd_clear();
    }
    {
      const std::string old = path::cwd();
      at("/usr/lib/a", p);
      int fd = open(p, O_RDONLY);
      if (fd < 0 || path::chdir_fd(fd) != darwin::ENOTDIR_ || path::chdir_fd(-1) != darwin::EBADF_ ||
          old != path::cwd()) {
        fprintf(stderr, "FAIL fchdir invalid or non-directory fd\n");
        ++failures;
      }
      if (fd >= 0) close(fd);
    }

    // /usr/local is Data's (a firmlink): writable, as the rest of /usr is not.
    if (!darwin::is_macos_sealed_guest_path("/usr/lib/a") || darwin::is_macos_sealed_guest_path("/usr/local/share") ||
        darwin::is_macos_sealed_guest_path("/usr/local") || !darwin::is_macos_sealed_guest_path("/usr/localx")) {
      fprintf(stderr, "FAIL /usr/local writable on a sealed system\n");
      ++failures;
    } else {
      printf("ok /usr/local writable on a sealed system\n");
    }
    // Excluded writable subtree (/usr/local) must reflect symlink replacement even when ssv=true.
    at("/usr/local/a", want);
    expect("/usr/local/link", 0, want);
    at("/usr/local/link", p);
    unlink(p);
    symlink("b", p);
    at("/usr/local/b", want);
    expect("/usr/local/link", 0, want);

    // A cached link does not take a lookup that may pass through none past it: with
    // /usr/lib/link resolved (and cached) above, "/.nofollow/" and FSOPT_NOFOLLOW_ANY
    // still answer ELOOP for it, the last component (when followed) and the middle of a path alike.
    {
      char through[path::kMax];
      // Resolved the way most callers do (no nofollow asked for), which caches the link.
      at("/usr/lib/b", want);
      if (path::resolve("/usr/lib/link", true, through) != 0 || strcmp(through, want) != 0) {
        fprintf(stderr, "FAIL /usr/lib/link before the cached-link checks\n");
        ++failures;
      }
      if (path::resolve("/.nofollow/usr/lib/link", true, through) != darwin::ELOOP_) {
        fprintf(stderr, "FAIL /.nofollow/ past a cached link\n");
        ++failures;
      }
      struct stat lst{};
      bool got = false;
      if (path::resolve_stat("/.nofollow/usr/lib/link", true, through, &lst, &got) !=
              darwin::ELOOP_ || got) {
        fprintf(stderr, "FAIL resolve_stat /.nofollow/ past a cached link\n");
        ++failures;
      }
      at("/usr/lib/link", want);
      if (path::resolve("/.nofollow/usr/lib/link", false, through) != 0 ||
          strcmp(through, want) != 0) {
        fprintf(stderr, "FAIL /.nofollow/ non-following on a cached link\n");
        ++failures;
      }
      at("/usr/lib/linkdir", p);
      symlink(".", p);
      if (path::resolve("/usr/lib/linkdir/b", true, through) != 0) {  // caches the link on the way
        fprintf(stderr, "FAIL /usr/lib/linkdir/b\n");
        ++failures;
      }
      if (path::resolve("/usr/lib/linkdir/b", true, through, nullptr, nullptr, true) !=
          darwin::ELOOP_) {
        fprintf(stderr, "FAIL no link anywhere past a cached link\n");
        ++failures;
      }
      at("/usr/lib/linkdir", p);
      unlink(p);
    }

    // 3. Concurrent lookups and replacements across colliding hash slots (TSan-safe).
    auto fnv1a_test = [](const char* s, size_t n) {
      uint64_t h = 14695981039346656037ull;
      for (size_t i = 0; i < n; ++i) {
        h ^= static_cast<uint8_t>(s[i]);
        h *= 1099511628211ull;
      }
      return h;
    };
    struct Entry {
      std::string guest;
      std::string host;
    };
    std::vector<Entry> entries;
    // Build 8 distinct /usr/lib/<name> entries hashing to the same slot so threads churn it.
    const uint64_t target_slot = fnv1a_test("/usr/lib/c0", 11) & 1023;
    for (int i = 0; entries.size() < 8 && i < 100000; ++i) {
      std::string g = "/usr/lib/c" + std::to_string(i);
      if ((fnv1a_test(g.c_str(), g.size()) & 1023) == target_slot) {
        std::string tg = "/usr/lib/t" + std::to_string(entries.size());
        at(tg.c_str(), p);
        if (FILE* f = fopen(p, "w")) fclose(f);
        at(g.c_str(), p);
        symlink(tg.c_str() + 9, p);
        at(tg.c_str(), want);
        entries.push_back({g, want});
      }
    }
    std::atomic<int> bad{0};
    std::vector<std::thread> workers;
    for (int t = 0; t < 4; ++t) {
      workers.emplace_back([&, t]() {
        char h[path::kMax];
        for (int iter = 0; iter < 4000; ++iter) {
          const Entry& e = entries[(iter + t) % entries.size()];
          struct stat st_local{};
          bool got_st = false;
          if (path::resolve_stat(e.guest.c_str(), true, h, &st_local, &got_st) != 0 || !got_st ||
              e.host != h) {
            bad.fetch_add(1, std::memory_order_relaxed);
            break;
          }
        }
      });
    }
    for (auto& w : workers) w.join();
    if (bad.load() != 0) {
      fprintf(stderr, "FAIL concurrent path cache collision stress (%d)\n", bad.load());
      ++failures;
    } else {
      printf("ok concurrent path cache collision stress\n");
    }

    // Cleanup temporary trees.
    darwin::g_macos_ssv = false;
    for (size_t i = 0; i < entries.size(); ++i) {
      unlink((std::string(root) + entries[i].guest).c_str());
      unlink((std::string(root) + "/usr/lib/t" + std::to_string(i)).c_str());
    }
    for (const char* f : {"/usr/lib/a", "/usr/lib/b", "/usr/lib/link",
                          "/usr/local/a", "/usr/local/b", "/usr/local/link"}) {
      at(f, p);
      unlink(p);
    }
    for (const char* d : {"/usr/lib", "/usr/local", "/usr",
                          "/System/Library/Caches", "/System/Library",
                          "/System/Volumes/Data", "/System/Volumes", "/System"}) {
      at(d, p);
      rmdir(p);
    }
  }

  // Container single-inode hard-link fallback under /private/var/mobile/Containers.
  {
    auto mk = [&](const char* rel) {
      char d[path::kMax];
      at(rel, d);
      mkdir(d, 0755);
    };
    mk("/private");
    mk("/private/var");
    mk("/private/var/mobile");
    mk("/private/var/mobile/Containers");
    mk("/private/var/mobile/Containers/Data");
    mk("/private/var/mobile/Containers/Data/Application");
    mk("/private/var/mobile/Containers/Data/Application/APP1");
    mk("/private/var/mobile/Containers/Data/Application/APP1/tmp");
    mk("/private/var/mobile/Containers/Data/Application/APP1/Documents");
    mk("/private/var/mobile/Containers/Data/Application/APP2");
    mk("/private/var/mobile/Containers/Shared");
    mk("/private/var/mobile/Containers/Shared/AppGroup");
    mk("/private/var/mobile/Containers/Shared/AppGroup/GRP1");
    mk("/private/var/mobile/Containers/Shared/AppGroup/GRP1/Media");

    const std::string app1 = "/private/var/mobile/Containers/Data/Application/APP1";
    const std::string app2 = "/private/var/mobile/Containers/Data/Application/APP2";
    const std::string grp1 = "/private/var/mobile/Containers/Shared/AppGroup/GRP1";

    auto host_of = [&](const std::string& guest) { return std::string(root) + guest; };
    auto stat_guest = [&](const std::string& guest, struct stat* out) {
      char resolved[path::kMax];
      if (path::resolve(guest.c_str(), true, resolved) != 0) return false;
      if (stat(resolved, out) != 0) return false;
      darwin::apply_guest_mode(*out, resolved, -1);
      return true;
    };

    // 1. Missing parent directory fails cleanly and rolls back without leaving .idroid-links.
    std::string p1 = host_of(app1 + "/tmp/photo.jpg");
    {
      int fd = open(p1.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
      if (fd >= 0) {
        (void)write(fd, "hello", 5);
        close(fd);
      }
    }
    struct stat orig_st{};
    bool ok_c = (lstat(p1.c_str(), &orig_st) == 0 && S_ISREG(orig_st.st_mode));
    std::string missing_dst = host_of(app1 + "/nope/photo.jpg");
    struct stat after_fail{};
    ok_c = ok_c && path::link_fallback(p1.c_str(), missing_dst.c_str(), EACCES) == ENOENT &&
           lstat(p1.c_str(), &after_fail) == 0 && S_ISREG(after_fail.st_mode) &&
           after_fail.st_ino == orig_st.st_ino &&
           access(host_of(app1 + "/.idroid-links").c_str(), F_OK) != 0;

    // 2. Same-container hard link shares one inode, propagates writes, and supports 3+ names.
    std::string p2 = host_of(app1 + "/Documents/photo.jpg");
    std::string p3 = host_of(app1 + "/Documents/photo-copy.jpg");
    ok_c = ok_c && path::link_fallback(p1.c_str(), p2.c_str(), EACCES) == 0;
    ok_c = ok_c && path::link_fallback(p1.c_str(), p2.c_str(), EACCES) == EEXIST;
    char body1[path::kMax] = {}, body2[path::kMax] = {};
    ok_c = ok_c && path::hardlink_alias(p1.c_str(), body1) &&
           path::hardlink_alias(p2.c_str(), body2) && strcmp(body1, body2) == 0;
    struct stat s1{}, s2{};
    ok_c = ok_c && stat_guest(app1 + "/tmp/photo.jpg", &s1) &&
           stat_guest(app1 + "/Documents/photo.jpg", &s2) &&
           s1.st_ino == orig_st.st_ino && s2.st_ino == orig_st.st_ino &&
           s1.st_nlink == 2 && s2.st_nlink == 2 && s1.st_size == 5;

    // Writes through p1 are visible through p2 (single inode).
    {
      char resolved[path::kMax];
      if (path::resolve((app1 + "/tmp/photo.jpg").c_str(), true, resolved) == 0) {
        int fd = open(resolved, O_WRONLY | O_APPEND);
        if (fd >= 0) {
          (void)write(fd, "!", 1);
          close(fd);
        }
      }
      if (path::resolve((app1 + "/Documents/photo.jpg").c_str(), true, resolved) == 0) {
        int fd = open(resolved, O_RDONLY);
        char buf[16] = {};
        ssize_t n = fd >= 0 ? read(fd, buf, sizeof buf) : -1;
        if (fd >= 0) close(fd);
        ok_c = ok_c && n == 6 && memcmp(buf, "hello!", 6) == 0;
      } else {
        ok_c = false;
      }
    }

    // Third hard link from the backing body via hardlink_alias.
    ok_c = ok_c && path::link_fallback(body1, p3.c_str(), EPERM) == 0 &&
           stat_guest(app1 + "/Documents/photo-copy.jpg", &s2) &&
           s2.st_ino == orig_st.st_ino && s2.st_nlink == 3;

    // /.nofollow/ traverses internal hard-link aliases but still rejects guest symlinks.
    std::string guest_sym = host_of(app1 + "/Documents/guest-sym");
    ok_c = ok_c && symlink("photo.jpg", guest_sym.c_str()) == 0;
    char alias_tmp[path::kMax] = {};
    ok_c = ok_c && !path::hardlink_alias(guest_sym.c_str(), alias_tmp);
    ok_c = ok_c && path::resolve(("/.nofollow" + app1 + "/Documents/photo.jpg").c_str(), true, alias_tmp) == 0 &&
           strcmp(alias_tmp, body1) == 0;
    ok_c = ok_c && path::resolve(("/.nofollow" + app1 + "/Documents/guest-sym").c_str(), true, alias_tmp) == darwin::ELOOP_;

    // Guest symlink and directory are not turned into container hard links.
    std::string sym_dst = host_of(app1 + "/Documents/guest-sym-2");
    std::string dir_dst = host_of(app1 + "/Documents/tmp-link");
    ok_c = ok_c && path::link_fallback(guest_sym.c_str(), sym_dst.c_str(), EACCES) == EACCES &&
           path::link_fallback(host_of(app1 + "/tmp").c_str(), dir_dst.c_str(), EACCES) == EPERM;
    unlink(guest_sym.c_str());

    // Cross-app forged symlink in APP2 pointing to APP1/.idroid-links is rejected.
    std::string forged = host_of(app2 + "/forged");
    ok_c = ok_c && symlink(body1 + path::root_len(), forged.c_str()) == 0 &&
           !path::hardlink_alias(forged.c_str(), alias_tmp);
    unlink(forged.c_str());

    // Cross-app Data/Application -> Data/Application link_fallback is refused.
    std::string app2_dst = host_of(app2 + "/stolen.jpg");
    ok_c = ok_c && path::link_fallback(body1, app2_dst.c_str(), EACCES) == EACCES;

    // rename_file: same-inode rename is a no-op; moving an alias keeps it valid; overwriting
    // an alias decrements st_nlink.
    std::string p3_moved = host_of(app1 + "/Documents/photo-moved.jpg");
    ok_c = ok_c && path::rename_file(p1.c_str(), p2.c_str()) == 0 &&
           stat_guest(app1 + "/tmp/photo.jpg", &s1) && s1.st_nlink == 3;
    ok_c = ok_c && path::rename_file(p3.c_str(), p3_moved.c_str()) == 0 &&
           access(p3.c_str(), F_OK) != 0 &&
           stat_guest(app1 + "/Documents/photo-moved.jpg", &s2) &&
           s2.st_ino == orig_st.st_ino && s2.st_nlink == 3;

    std::string repl = host_of(app1 + "/Documents/replacement.jpg");
    {
      int fd = open(repl.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
      if (fd >= 0) {
        (void)write(fd, "new", 3);
        close(fd);
      }
    }
    ok_c = ok_c && path::rename_file(repl.c_str(), p3_moved.c_str()) == 0 &&
           !path::hardlink_alias(p3_moved.c_str(), alias_tmp) &&
           stat_guest(app1 + "/tmp/photo.jpg", &s1) && s1.st_nlink == 2;
    unlink(p3_moved.c_str());

    // Unlink remaining aliases; last unlink removes backing file and empty .idroid-links.
    ok_c = ok_c && path::unlink_file(p2.c_str()) == 0 &&
           stat_guest(app1 + "/tmp/photo.jpg", &s1) && s1.st_nlink == 1;
    ok_c = ok_c && path::unlink_file(p1.c_str()) == 0 &&
           access(body1, F_OK) != 0 &&
           access(host_of(app1 + "/.idroid-links").c_str(), F_OK) != 0;

    // 3. Cross-container Data/Application -> Shared/AppGroup stores backing file in AppGroup.
    std::string wa_src = host_of(app1 + "/tmp/wa.jpg");
    std::string wa_dst = host_of(grp1 + "/Media/wa.jpg");
    {
      int fd = open(wa_src.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
      if (fd >= 0) {
        (void)write(fd, "jpeg", 4);
        close(fd);
      }
    }
    struct stat wa_orig{};
    ok_c = ok_c && lstat(wa_src.c_str(), &wa_orig) == 0 &&
           path::link_fallback(wa_src.c_str(), wa_dst.c_str(), EACCES) == 0 &&
           path::hardlink_alias(wa_src.c_str(), body1) &&
           path::hardlink_alias(wa_dst.c_str(), body2) && strcmp(body1, body2) == 0 &&
           strstr(body1, "/Shared/AppGroup/GRP1/.idroid-links/") != nullptr &&
           stat_guest(app1 + "/tmp/wa.jpg", &s1) && stat_guest(grp1 + "/Media/wa.jpg", &s2) &&
           s1.st_ino == wa_orig.st_ino && s2.st_ino == wa_orig.st_ino &&
           s1.st_nlink == 2 && s2.st_nlink == 2;
    // Overwriting the last remaining alias via rename_file removes the backing file and dir.
    ok_c = ok_c && path::unlink_file(wa_src.c_str()) == 0 &&
           stat_guest(grp1 + "/Media/wa.jpg", &s2) && s2.st_nlink == 1;
    std::string wa_new = host_of(grp1 + "/Media/wa-new.jpg");
    {
      int fd = open(wa_new.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
      if (fd >= 0) close(fd);
    }
    ok_c = ok_c && path::rename_file(wa_new.c_str(), wa_dst.c_str()) == 0 &&
           access(body1, F_OK) != 0 &&
           access(host_of(grp1 + "/.idroid-links").c_str(), F_OK) != 0;
    unlink(wa_dst.c_str());

    // 4. Concurrent link_fallback race from one unmaterialized source file, including
    // callers that still pass the original path after another thread exchanged it into an alias.
    std::string race_src = host_of(app1 + "/tmp/race.bin");
    {
      int fd = open(race_src.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
      if (fd >= 0) {
        (void)write(fd, "race", 4);
        close(fd);
      }
    }
    struct stat race_orig{};
    ok_c = ok_c && lstat(race_src.c_str(), &race_orig) == 0;
    constexpr int kRaceThreads = 6;
    std::atomic<int> race_err{0};
    std::vector<std::thread> racers;
    racers.reserve(kRaceThreads);
    for (int t = 0; t < kRaceThreads; ++t) {
      racers.emplace_back([&, t] {
        std::string dst = host_of(app1 + "/Documents/race-" + std::to_string(t));
        if (path::link_fallback(race_src.c_str(), dst.c_str(), EACCES) != 0)
          race_err.fetch_add(1, std::memory_order_relaxed);
      });
    }
    for (auto& w : racers) w.join();
    // Deterministic follow-up: calling link_fallback directly on the now-alias src succeeds.
    std::string after_alias_dst = host_of(app1 + "/Documents/race-after");
    ok_c = ok_c && race_err.load() == 0 &&
           path::link_fallback(race_src.c_str(), after_alias_dst.c_str(), EACCES) == 0 &&
           stat_guest(app1 + "/tmp/race.bin", &s1) &&
           s1.st_ino == race_orig.st_ino && s1.st_nlink == 2 + kRaceThreads;
    ok_c = ok_c && path::unlink_file(after_alias_dst.c_str()) == 0;
    for (int t = 0; t < kRaceThreads; ++t) {
      std::string dst = host_of(app1 + "/Documents/race-" + std::to_string(t));
      if (path::unlink_file(dst.c_str()) != 0) ok_c = false;
    }
    ok_c = ok_c && path::unlink_file(race_src.c_str()) == 0 &&
           access(host_of(app1 + "/.idroid-links").c_str(), F_OK) != 0;

    // 5. Guest flock(LOCK_EX) and POSIX fcntl(F_SETLK) record locks survive link/rename/unlink
    // without deadlocking or being dropped by an internal close().
    {
      std::string lk1 = host_of(app1 + "/tmp/locked.db");
      std::string lk2 = host_of(app1 + "/Documents/locked-2.db");
      std::string lk3 = host_of(app1 + "/Documents/locked-3.db");
      std::string lk_rep = host_of(app1 + "/Documents/locked-rep.db");
      int lfd = open(lk1.c_str(), O_RDWR | O_CREAT | O_TRUNC, 0600);
      bool ok_lk = lfd >= 0 && write(lfd, "dbdata", 6) == 6;
      struct flock fl{};
      fl.l_type = F_WRLCK;
      fl.l_whence = SEEK_SET;
      fl.l_start = 0;
      fl.l_len = 0;
      ok_lk = ok_lk && flock(lfd, LOCK_EX | LOCK_NB) == 0 && fcntl(lfd, F_SETLK, &fl) == 0;
      ok_lk = ok_lk && path::link_fallback(lk1.c_str(), lk2.c_str(), EACCES) == 0;
      ok_lk = ok_lk && path::link_fallback(lk1.c_str(), lk3.c_str(), EACCES) == 0;
      {
        int rfd = open(lk_rep.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (rfd >= 0) close(rfd);
      }
      ok_lk = ok_lk && path::rename_file(lk_rep.c_str(), lk3.c_str()) == 0;
      ok_lk = ok_lk && path::unlink_file(lk2.c_str()) == 0;
      unlink(lk3.c_str());

      // Verify from a forked child that both flock and POSIX record lock are still held.
      char lk_body[path::kMax] = {};
      ok_lk = ok_lk && path::hardlink_alias(lk1.c_str(), lk_body);
      if (ok_lk) {
        pid_t pid = fork();
        if (pid == 0) {
          int cfd = open(lk_body, O_RDWR);
          int rc = 1;
          if (cfd >= 0) {
            struct flock probe{};
            probe.l_type = F_WRLCK;
            probe.l_whence = SEEK_SET;
            probe.l_start = 0;
            probe.l_len = 0;
            const bool rec_held = (fcntl(cfd, F_GETLK, &probe) == 0 && probe.l_type == F_WRLCK);
            const bool flock_held = (flock(cfd, LOCK_EX | LOCK_NB) != 0 && errno == EWOULDBLOCK);
            close(cfd);
            rc = (rec_held && flock_held) ? 0 : 1;
          }
          _exit(rc);
        }
        int status = 0;
        ok_lk = pid > 0 && waitpid(pid, &status, 0) == pid && WIFEXITED(status) &&
                WEXITSTATUS(status) == 0;
      }

      // Open-fd guest path reports the live alias, and still reports it (never .idroid-links)
      // with st_nlink == 0 after the final alias is unlinked.
      char fd_gpath[path::kMax] = {};
      ok_lk = ok_lk && path::fd_guest_path(lfd, fd_gpath) == 0 &&
              strcmp(fd_gpath, (app1 + "/tmp/locked.db").c_str()) == 0;
      ok_lk = ok_lk && path::unlink_file(lk1.c_str()) == 0;
      struct stat fst{};
      ok_lk = ok_lk && fstat(lfd, &fst) == 0;
      if (ok_lk) {
        darwin::apply_guest_mode(fst, "", lfd);
        ok_lk = fst.st_nlink == 0;
      }
      ok_lk = ok_lk && path::fd_guest_path(lfd, fd_gpath) == 0 &&
              strcmp(fd_gpath, (app1 + "/tmp/locked.db").c_str()) == 0 &&
              strstr(fd_gpath, ".idroid-links") == nullptr;
      if (lfd >= 0) close(lfd);
      ok_lk = ok_lk && access(host_of(app1 + "/.idroid-links").c_str(), F_OK) != 0;
      if (!ok_lk) {
        fprintf(stderr, "FAIL container hardlink guest locks and open-unlinked fd_guest_path\n");
        ok_c = false;
      }
    }

    // 6. Guest path privacy + same-container forged symlink rejection.
    {
      std::string g1 = host_of(app1 + "/tmp/priv1.jpg");
      std::string g2 = host_of(app1 + "/Documents/priv2.jpg");
      int fd = open(g1.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
      if (fd >= 0) {
        (void)write(fd, "priv", 4);
        close(fd);
      }
      char h_out[path::kMax] = {}, g_out[path::kMax] = {}, b_out[path::kMax] = {};
      bool ok_p = path::link_fallback(g1.c_str(), g2.c_str(), EACCES) == 0 &&
                  path::hardlink_alias(g1.c_str(), b_out) &&
                  path::resolve((app1 + "/Documents/priv2.jpg").c_str(), true, h_out, g_out) == 0 &&
                  strcmp(h_out, b_out) == 0 &&
                  strcmp(g_out, (app1 + "/Documents/priv2.jpg").c_str()) == 0 &&
                  path::resolve((app1 + "/.idroid-links").c_str(), true, h_out) == darwin::ENOENT_ &&
                  path::resolve((app1 + "/.idroid-links").c_str(), false, h_out) == darwin::ENOENT_ &&
                  path::resolve(b_out + path::root_len(), true, h_out) == darwin::ENOENT_ &&
                  path::resolve(b_out + path::root_len(), false, h_out) == darwin::ENOENT_ &&
                  path::unlink_file(b_out) == -1 && errno == ENOENT;

      // Same-container guest symlink pointing directly at APP1/.idroid-links/<ino> is NOT an
      // internal alias, cannot open the backing file, and unlinking it keeps st_nlink == 2.
      std::string same_forged = host_of(app1 + "/Documents/same-forged");
      ok_p = ok_p && symlink(b_out + path::root_len(), same_forged.c_str()) == 0 &&
             !path::hardlink_alias(same_forged.c_str(), alias_tmp) &&
             path::resolve((app1 + "/Documents/same-forged").c_str(), true, h_out) == darwin::ENOENT_ &&
             path::unlink_file(same_forged.c_str()) == 0 &&
             stat_guest(app1 + "/tmp/priv1.jpg", &s1) && s1.st_nlink == 2 &&
             access(b_out, F_OK) == 0;
      ok_p = ok_p && path::unlink_file(g1.c_str()) == 0 && path::unlink_file(g2.c_str()) == 0 &&
             access(host_of(app1 + "/.idroid-links").c_str(), F_OK) != 0;
      if (!ok_p) {
        fprintf(stderr, "FAIL container guest path privacy and same-container forged symlink\n");
        ok_c = false;
      }
    }

    // 7. Promoting an app-local backing file into Shared/AppGroup on later AppGroup link
    // and on renaming an alias or directory containing aliases into Shared/AppGroup.
    {
      std::string a1 = host_of(app1 + "/tmp/prom1.jpg");
      std::string a2 = host_of(app1 + "/Documents/prom2.jpg");
      std::string g3 = host_of(grp1 + "/Media/prom3.jpg");
      int fd = open(a1.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
      if (fd >= 0) {
        (void)write(fd, "prom", 4);
        close(fd);
      }
      struct stat orig_p{};
      bool ok_m = lstat(a1.c_str(), &orig_p) == 0 &&
                  path::link_fallback(a1.c_str(), a2.c_str(), EACCES) == 0 &&
                  path::link_fallback(a2.c_str(), g3.c_str(), EACCES) == 0;
      char b1[path::kMax] = {}, b2[path::kMax] = {}, b3[path::kMax] = {};
      ok_m = ok_m && path::hardlink_alias(a1.c_str(), b1) &&
             path::hardlink_alias(a2.c_str(), b2) && path::hardlink_alias(g3.c_str(), b3) &&
             strcmp(b1, b2) == 0 && strcmp(b1, b3) == 0 &&
             strstr(b1, "/Shared/AppGroup/GRP1/.idroid-links/") != nullptr &&
             access(host_of(app1 + "/.idroid-links").c_str(), F_OK) != 0 &&
             stat_guest(app1 + "/tmp/prom1.jpg", &s1) && s1.st_ino == orig_p.st_ino &&
             s1.st_nlink == 3 &&
             stat_guest(grp1 + "/Media/prom3.jpg", &s2) && s2.st_ino == orig_p.st_ino &&
             s2.st_nlink == 3;
      ok_m = ok_m && path::unlink_file(a1.c_str()) == 0 && path::unlink_file(a2.c_str()) == 0 &&
             path::unlink_file(g3.c_str()) == 0 &&
             access(host_of(grp1 + "/.idroid-links").c_str(), F_OK) != 0;

      // Single alias move into AppGroup promotes backing file; invalid cross-app/outside moves
      // fail with EXDEV without mutating namespace.
      std::string mv1 = host_of(app1 + "/tmp/mv1.jpg");
      std::string mv2 = host_of(app1 + "/Documents/mv2.jpg");
      std::string mv_grp = host_of(grp1 + "/Media/mv2.jpg");
      std::string mv_app2 = host_of(app2 + "/mv2.jpg");
      std::string mv_out = std::string(root) + "/other/mv2.jpg";
      fd = open(mv1.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
      if (fd >= 0) {
        (void)write(fd, "mv", 2);
        close(fd);
      }
      struct stat orig_mv{};
      ok_m = ok_m && lstat(mv1.c_str(), &orig_mv) == 0 &&
             path::link_fallback(mv1.c_str(), mv2.c_str(), EACCES) == 0 &&
             path::rename_file(mv2.c_str(), mv_app2.c_str()) == -1 && errno == EXDEV &&
             path::rename_file(mv2.c_str(), mv_out.c_str()) == -1 && errno == EXDEV &&
             path::rename_file(mv2.c_str(), mv_grp.c_str()) == 0 &&
             path::hardlink_alias(mv1.c_str(), b1) && path::hardlink_alias(mv_grp.c_str(), b2) &&
             strcmp(b1, b2) == 0 && strstr(b1, "/Shared/AppGroup/GRP1/.idroid-links/") != nullptr &&
             access(host_of(app1 + "/.idroid-links").c_str(), F_OK) != 0 &&
             stat_guest(grp1 + "/Media/mv2.jpg", &s2) && s2.st_ino == orig_mv.st_ino &&
             s2.st_nlink == 2;
      // RENAME_EXCHANGE swaps two aliases cleanly.
      ok_m = ok_m && path::rename_file(mv1.c_str(), mv_grp.c_str(), 2u /*RENAME_EXCHANGE*/) == 0 &&
             path::hardlink_alias(mv1.c_str(), b1) && path::hardlink_alias(mv_grp.c_str(), b2) &&
             strcmp(b1, b2) == 0 &&
             path::unlink_file(mv1.c_str()) == 0 && path::unlink_file(mv_grp.c_str()) == 0 &&
             access(host_of(grp1 + "/.idroid-links").c_str(), F_OK) != 0;

      // Directory containing aliases moved into AppGroup promotes backing file; moving into APP2
      // fails with EXDEV without mutating.
      std::string dir_src = host_of(app1 + "/Documents/album");
      std::string dir_app2 = host_of(app2 + "/album");
      std::string dir_grp = host_of(grp1 + "/Media/album");
      ok_m = ok_m && mkdir(dir_src.c_str(), 0755) == 0;
      std::string d_a = dir_src + "/a.jpg";
      std::string d_b = dir_src + "/b.jpg";
      std::string d_c = host_of(app1 + "/tmp/c.jpg");
      fd = open(d_a.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
      if (fd >= 0) {
        (void)write(fd, "dir", 3);
        close(fd);
      }
      struct stat orig_d{};
      ok_m = ok_m && lstat(d_a.c_str(), &orig_d) == 0 &&
             path::link_fallback(d_a.c_str(), d_b.c_str(), EACCES) == 0 &&
             path::link_fallback(d_a.c_str(), d_c.c_str(), EACCES) == 0 &&
             path::rename_file(dir_src.c_str(), dir_app2.c_str()) == -1 && errno == EXDEV &&
             path::rename_file(dir_src.c_str(), dir_grp.c_str()) == 0 &&
             path::hardlink_alias((dir_grp + "/a.jpg").c_str(), b1) &&
             path::hardlink_alias((dir_grp + "/b.jpg").c_str(), b2) &&
             path::hardlink_alias(d_c.c_str(), b3) &&
             strcmp(b1, b2) == 0 && strcmp(b1, b3) == 0 &&
             strstr(b1, "/Shared/AppGroup/GRP1/.idroid-links/") != nullptr &&
             access(host_of(app1 + "/.idroid-links").c_str(), F_OK) != 0 &&
             stat_guest(grp1 + "/Media/album/a.jpg", &s1) && s1.st_ino == orig_d.st_ino &&
             s1.st_nlink == 3;
      ok_m = ok_m && path::unlink_file((dir_grp + "/a.jpg").c_str()) == 0 &&
             path::unlink_file((dir_grp + "/b.jpg").c_str()) == 0 &&
             path::unlink_file(d_c.c_str()) == 0 && rmdir(dir_grp.c_str()) == 0 &&
             access(host_of(grp1 + "/.idroid-links").c_str(), F_OK) != 0;
      if (!ok_m) {
        fprintf(stderr, "FAIL container AppGroup promotion and directory rename\n");
        ok_c = false;
      }
    }

    // 8. Crash recovery for interrupted link (pending-add) and interrupted unlink (pending-remove).
    {
      auto append_xattr_entry = [](const char* body, uint64_t ino, uint8_t state,
                                   const std::string& guest) -> bool {
        uint8_t buf[4096];
        ssize_t n = lgetxattr(body, darwin::kHardLinks, buf, sizeof buf);
        if (n < 12) return false;
        uint16_t cnt = 0;
        memcpy(&cnt, buf + 8, 2);
        ++cnt;
        memcpy(buf + 8, &cnt, 2);
        size_t off = static_cast<size_t>(n);
        uint16_t plen = static_cast<uint16_t>(guest.size());
        if (off + 12 + plen > sizeof buf) return false;
        memcpy(buf + off, &ino, 8);
        buf[off + 8] = state;
        buf[off + 9] = 0;
        memcpy(buf + off + 10, &plen, 2);
        memcpy(buf + off + 12, guest.data(), plen);
        return lsetxattr(body, darwin::kHardLinks, buf, off + 12 + plen, 0) == 0;
      };
      auto set_first_entry_state = [](const char* body, uint8_t state) -> bool {
        uint8_t buf[4096];
        ssize_t n = lgetxattr(body, darwin::kHardLinks, buf, sizeof buf);
        if (n < 24) return false;
        buf[12 + 8] = state;
        return lsetxattr(body, darwin::kHardLinks, buf, static_cast<size_t>(n), 0) == 0;
      };

      // 8a: Interrupted link where c3 was published on disk before final xattr commit.
      std::string c1 = host_of(app1 + "/tmp/cr1.jpg");
      std::string c2 = host_of(app1 + "/Documents/cr2.jpg");
      std::string c3 = host_of(app1 + "/Documents/cr3.jpg");
      int fd = open(c1.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
      if (fd >= 0) {
        (void)write(fd, "safe", 4);
        close(fd);
      }
      char cbody[path::kMax] = {};
      struct stat c3_st{};
      bool ok_r = path::link_fallback(c1.c_str(), c2.c_str(), EACCES) == 0 &&
                  path::hardlink_alias(c1.c_str(), cbody) &&
                  symlink(cbody + path::root_len(), c3.c_str()) == 0 &&
                  lstat(c3.c_str(), &c3_st) == 0 &&
                  append_xattr_entry(cbody, static_cast<uint64_t>(c3_st.st_ino), 1 /*kHlPendingAdd*/,
                                     app1 + "/Documents/cr3.jpg") &&
                  path::unlink_file(c1.c_str()) == 0 && path::unlink_file(c2.c_str()) == 0 &&
                  access(cbody, F_OK) == 0 &&
                  stat_guest(app1 + "/Documents/cr3.jpg", &s1) && s1.st_nlink == 1;
      // 8b: Interrupted link where target was never published on disk -> discarded cleanly.
      ok_r = ok_r &&
             append_xattr_entry(cbody, 999999999ULL, 1 /*kHlPendingAdd*/,
                                app1 + "/Documents/never-published.jpg") &&
             path::unlink_file(c3.c_str()) == 0 && access(cbody, F_OK) != 0 &&
             access(host_of(app1 + "/.idroid-links").c_str(), F_OK) != 0;

      // 8c: Interrupted unlink where u1 was marked pending-remove before unlink(u1) ran.
      std::string u1 = host_of(app1 + "/tmp/un1.jpg");
      std::string u2 = host_of(app1 + "/Documents/un2.jpg");
      fd = open(u1.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
      if (fd >= 0) {
        (void)write(fd, "keep", 4);
        close(fd);
      }
      ok_r = ok_r && path::link_fallback(u1.c_str(), u2.c_str(), EACCES) == 0 &&
             path::hardlink_alias(u1.c_str(), cbody) &&
             set_first_entry_state(cbody, 2 /*kHlPendingRemove*/) &&
             path::unlink_file(u2.c_str()) == 0 && access(cbody, F_OK) == 0 &&
             stat_guest(app1 + "/tmp/un1.jpg", &s1) && s1.st_nlink == 1 &&
             path::unlink_file(u1.c_str()) == 0 && access(cbody, F_OK) != 0 &&
             access(host_of(app1 + "/.idroid-links").c_str(), F_OK) != 0;
      if (!ok_r) {
        fprintf(stderr, "FAIL container hardlink crash recovery\n");
        ok_c = false;
      }
    }

    // 9. Link-versus-atomic-replace serialization stress test.
    {
      std::string target = host_of(app1 + "/tmp/save-target.bin");
      {
        int fd = open(target.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (fd >= 0) {
          (void)write(fd, "v0", 2);
          close(fd);
        }
      }
      std::atomic<bool> stop{false};
      std::atomic<int> err_count{0};
      std::thread saver([&] {
        for (int i = 0; i < 64; ++i) {
          std::string tmpf = host_of(app1 + "/tmp/save-tmp-" + std::to_string(i));
          int fd = open(tmpf.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
          if (fd >= 0) {
            (void)write(fd, "vN", 2);
            close(fd);
          }
          if (path::rename_file(tmpf.c_str(), target.c_str()) != 0) {
            err_count.fetch_add(1, std::memory_order_relaxed);
            unlink(tmpf.c_str());
          }
        }
        stop = true;
      });
      int seq = 0;
      while (!stop) {
        std::string bkp = host_of(app1 + "/Documents/save-bkp-" + std::to_string(seq++));
        int e = path::link_fallback(target.c_str(), bkp.c_str(), EACCES);
        if (e == 0) {
          if (path::unlink_file(bkp.c_str()) != 0) err_count.fetch_add(1, std::memory_order_relaxed);
        } else {
          err_count.fetch_add(1, std::memory_order_relaxed);
        }
        std::this_thread::yield();
      }
      saver.join();
      bool ok_s = err_count.load() == 0 && path::unlink_file(target.c_str()) == 0 &&
                  access(host_of(app1 + "/.idroid-links").c_str(), F_OK) != 0;
      if (!ok_s) {
        fprintf(stderr, "FAIL container link-vs-replace serialization (%d)\n", err_count.load());
        ok_c = false;
      }
    }

    // 10. Follow-up regression coverage:
    // (a) Interrupted AppGroup promotion recovery (before any alias retargeted & mid-retarget)
    // (b) Renaming a sole surviving pending-remove alias (direct and via parent directory)
    // (c) Staged rename crash recovery + promotion
    // (d) Unreadable subtree refuses directory move instead of skipping aliases
    // (e) Cross-app Data/Application -> Data/Application link stays refused after promotion
    // (f) Cross-process HardlinkLock serialization across distinct --scratch directories
    // (g) Interrupted final unlink reclaimed via reconcile_container_hardlinks
    {
      auto set_xattr_raw = [](const char* body, uint32_t live,
                              const std::vector<std::tuple<uint64_t, uint8_t, std::string>>& ents) {
        std::vector<uint8_t> buf(12, 0);
        const uint32_t magic = darwin::kHardLinksMagic;
        const uint16_t cnt = static_cast<uint16_t>(ents.size());
        memcpy(buf.data() + 0, &magic, 4);
        memcpy(buf.data() + 4, &live, 4);
        memcpy(buf.data() + 8, &cnt, 2);
        for (const auto& [ino, st, g] : ents) {
          const size_t off = buf.size();
          const uint16_t plen = static_cast<uint16_t>(g.size());
          buf.resize(off + 12 + plen);
          memcpy(buf.data() + off, &ino, 8);
          buf[off + 8] = st;
          buf[off + 9] = 0;
          memcpy(buf.data() + off + 10, &plen, 2);
          memcpy(buf.data() + off + 12, g.data(), plen);
        }
        return lsetxattr(body, darwin::kHardLinks, buf.data(), buf.size(), 0) == 0;
      };

      bool ok_f = true;

      // (a) Interrupted AppGroup promotion right after RENAME_EXCHANGE (neither alias retargeted).
      {
        std::string p1 = host_of(app1 + "/tmp/iprom1.jpg");
        std::string p2 = host_of(app1 + "/Documents/iprom2.jpg");
        std::string p3 = host_of(grp1 + "/Media/iprom3.jpg");
        int fd = open(p1.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (fd >= 0) {
          (void)write(fd, "iprom", 5);
          close(fd);
        }
        struct stat orig{};
        char old_body[path::kMax] = {};
        ok_f = ok_f && lstat(p1.c_str(), &orig) == 0 &&
               path::link_fallback(p1.c_str(), p2.c_str(), EACCES) == 0 &&
               path::hardlink_alias(p1.c_str(), old_body);
        struct stat s_p1{}, s_p2{};
        ok_f = ok_f && lstat(p1.c_str(), &s_p1) == 0 && lstat(p2.c_str(), &s_p2) == 0;
        std::string gdir = host_of(grp1 + "/.idroid-links");
        std::string new_body = gdir + "/" + std::to_string(orig.st_ino);
        std::string new_guest = grp1 + "/.idroid-links/" + std::to_string(orig.st_ino);
        std::string old_guest = std::string(old_body + path::root_len());
        ok_f = ok_f && (mkdir(gdir.c_str(), 0700) == 0 || errno == EEXIST) &&
               set_xattr_raw(old_body, 2,
                             {{0, 4 /*kHlPendingPromote*/, old_guest},
                              {static_cast<uint64_t>(s_p1.st_ino), 2 /*kHlPendingRemove*/,
                               app1 + "/tmp/iprom1.jpg"},
                              {static_cast<uint64_t>(s_p2.st_ino), 2 /*kHlPendingRemove*/,
                               app1 + "/Documents/iprom2.jpg"}}) &&
               symlink(new_guest.c_str(), new_body.c_str()) == 0 &&
               syscall(SYS_renameat2, AT_FDCWD, old_body, AT_FDCWD, new_body.c_str(),
                       2 /*RENAME_EXCHANGE*/) == 0;
        // Even before recovery runs, both un-retargeted aliases still resolve to new_body.
        char r1[path::kMax] = {}, r2[path::kMax] = {};
        ok_f = ok_f && path::hardlink_alias(p1.c_str(), r1) &&
               path::hardlink_alias(p2.c_str(), r2) && strcmp(r1, new_body.c_str()) == 0 &&
               strcmp(r2, new_body.c_str()) == 0;
        // Next mutation finishes promotion recovery, retargets both aliases, and removes old_body.
        ok_f = ok_f && path::link_fallback(p1.c_str(), p3.c_str(), EACCES) == 0 &&
               access(old_body, F_OK) != 0 &&
               access(host_of(app1 + "/.idroid-links").c_str(), F_OK) != 0 &&
               stat_guest(app1 + "/tmp/iprom1.jpg", &s1) && s1.st_ino == orig.st_ino &&
               s1.st_nlink == 3 &&
               stat_guest(app1 + "/Documents/iprom2.jpg", &s2) && s2.st_ino == orig.st_ino &&
               s2.st_nlink == 3 &&
               path::unlink_file(p1.c_str()) == 0 && path::unlink_file(p2.c_str()) == 0 &&
               path::unlink_file(p3.c_str()) == 0 && access(gdir.c_str(), F_OK) != 0;

        // Also test mid-retarget interruption (p1 already points to new_body, p2 still points to old_body).
        fd = open(p1.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (fd >= 0) {
          (void)write(fd, "midpr", 5);
          close(fd);
        }
        ok_f = ok_f && lstat(p1.c_str(), &orig) == 0 &&
               path::link_fallback(p1.c_str(), p2.c_str(), EACCES) == 0 &&
               path::hardlink_alias(p1.c_str(), old_body) &&
               lstat(p1.c_str(), &s_p1) == 0 && lstat(p2.c_str(), &s_p2) == 0;
        new_body = gdir + "/" + std::to_string(orig.st_ino);
        new_guest = grp1 + "/.idroid-links/" + std::to_string(orig.st_ino);
        old_guest = std::string(old_body + path::root_len());
        std::string p1_tmp = p1 + ".tmp";
        struct stat s_p1_new{};
        ok_f = ok_f && (mkdir(gdir.c_str(), 0700) == 0 || errno == EEXIST) &&
               symlink(new_guest.c_str(), p1_tmp.c_str()) == 0 &&
               lstat(p1_tmp.c_str(), &s_p1_new) == 0 &&
               set_xattr_raw(old_body, 2,
                             {{0, 4 /*kHlPendingPromote*/, old_guest},
                              {static_cast<uint64_t>(s_p1.st_ino), 2 /*kHlPendingRemove*/,
                               app1 + "/tmp/iprom1.jpg"},
                              {static_cast<uint64_t>(s_p1_new.st_ino), 1 /*kHlPendingAdd*/,
                               app1 + "/tmp/iprom1.jpg"},
                              {static_cast<uint64_t>(s_p2.st_ino), 2 /*kHlPendingRemove*/,
                               app1 + "/Documents/iprom2.jpg"}}) &&
               symlink(new_guest.c_str(), new_body.c_str()) == 0 &&
               syscall(SYS_renameat2, AT_FDCWD, old_body, AT_FDCWD, new_body.c_str(),
                       2 /*RENAME_EXCHANGE*/) == 0 &&
               rename(p1_tmp.c_str(), p1.c_str()) == 0 &&
               path::unlink_file(p1.c_str()) == 0 &&
               access(old_body, F_OK) != 0 &&
               stat_guest(app1 + "/Documents/iprom2.jpg", &s2) && s2.st_ino == orig.st_ino &&
               s2.st_nlink == 1 && path::unlink_file(p2.c_str()) == 0 &&
               access(gdir.c_str(), F_OK) != 0;

        // Promotion stops with EIO (without moving old_body) if a committed alias is missing.
        fd = open(p1.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (fd >= 0) {
          (void)write(fd, "eio", 3);
          close(fd);
        }
        ok_f = ok_f && path::link_fallback(p1.c_str(), p2.c_str(), EACCES) == 0 &&
               path::hardlink_alias(p1.c_str(), old_body) &&
               unlink(p2.c_str()) == 0 &&
               path::link_fallback(p1.c_str(), p3.c_str(), EACCES) == EIO &&
               access(old_body, F_OK) == 0 && access(p3.c_str(), F_OK) != 0 &&
               path::unlink_file(p1.c_str()) == 0;
        // Clean up the orphaned committed entry from the simulated external unlink of p2.
        unlink(old_body);
        rmdir(host_of(app1 + "/.idroid-links").c_str());
      }

      // (b) Renaming a sole surviving pending-remove alias (direct & parent directory rename).
      {
        std::string r1 = host_of(app1 + "/tmp/pr1.jpg");
        std::string r2 = host_of(app1 + "/Documents/pr2.jpg");
        std::string r1_mv = host_of(app1 + "/Documents/pr1-mv.jpg");
        int fd = open(r1.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (fd >= 0) {
          (void)write(fd, "pr", 2);
          close(fd);
        }
        char body[path::kMax] = {};
        struct stat sr1{};
        ok_f = ok_f && path::link_fallback(r1.c_str(), r2.c_str(), EACCES) == 0 &&
               path::hardlink_alias(r1.c_str(), body) && path::unlink_file(r2.c_str()) == 0 &&
               lstat(r1.c_str(), &sr1) == 0 &&
               set_xattr_raw(body, 1,
                             {{static_cast<uint64_t>(sr1.st_ino), 2 /*kHlPendingRemove*/,
                               app1 + "/tmp/pr1.jpg"}}) &&
               path::rename_file(r1.c_str(), r1_mv.c_str()) == 0 &&
               access(body, F_OK) == 0 && stat_guest(app1 + "/Documents/pr1-mv.jpg", &s1) &&
               s1.st_nlink == 1;

        // Move into a directory, mark pending-remove again, and rename the parent directory.
        std::string pdir1 = host_of(app1 + "/Documents/pdir1");
        std::string pdir2 = host_of(app1 + "/Documents/pdir2");
        std::string in_d1 = pdir1 + "/pr1.jpg";
        ok_f = ok_f && mkdir(pdir1.c_str(), 0755) == 0 &&
               path::rename_file(r1_mv.c_str(), in_d1.c_str()) == 0 &&
               lstat(in_d1.c_str(), &sr1) == 0 &&
               set_xattr_raw(body, 1,
                             {{static_cast<uint64_t>(sr1.st_ino), 2 /*kHlPendingRemove*/,
                               app1 + "/Documents/pdir1/pr1.jpg"}}) &&
               path::rename_file(pdir1.c_str(), pdir2.c_str()) == 0 &&
               access(body, F_OK) == 0 && stat_guest(app1 + "/Documents/pdir2/pr1.jpg", &s1) &&
               s1.st_nlink == 1 && path::unlink_file((pdir2 + "/pr1.jpg").c_str()) == 0 &&
               rmdir(pdir2.c_str()) == 0 &&
               access(host_of(app1 + "/.idroid-links").c_str(), F_OK) != 0;
      }

      // (c) Staged rename crash recovery + subsequent AppGroup promotion.
      {
        std::string s_a = host_of(app1 + "/tmp/sr_a.jpg");
        std::string s_b = host_of(app1 + "/Documents/sr_b.jpg");
        std::string s_b2 = host_of(app1 + "/Documents/sr_b_new.jpg");
        std::string s_g = host_of(grp1 + "/Media/sr_g.jpg");
        int fd = open(s_a.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (fd >= 0) {
          (void)write(fd, "sr", 2);
          close(fd);
        }
        char body[path::kMax] = {};
        struct stat st_a{}, st_b{};
        ok_f = ok_f && path::link_fallback(s_a.c_str(), s_b.c_str(), EACCES) == 0 &&
               path::hardlink_alias(s_a.c_str(), body) && lstat(s_a.c_str(), &st_a) == 0 &&
               lstat(s_b.c_str(), &st_b) == 0 &&
               set_xattr_raw(body, 2,
                             {{static_cast<uint64_t>(st_a.st_ino), 0 /*kHlCommitted*/,
                               app1 + "/tmp/sr_a.jpg"},
                              {static_cast<uint64_t>(st_b.st_ino), 2 /*kHlPendingRemove*/,
                               app1 + "/Documents/sr_b.jpg"},
                              {static_cast<uint64_t>(st_b.st_ino), 1 /*kHlPendingAdd*/,
                               app1 + "/Documents/sr_b_new.jpg"}}) &&
               rename(s_b.c_str(), s_b2.c_str()) == 0 &&
               path::unlink_file(s_a.c_str()) == 0 && access(body, F_OK) == 0 &&
               path::link_fallback(s_b2.c_str(), s_g.c_str(), EACCES) == 0 &&
               stat_guest(app1 + "/Documents/sr_b_new.jpg", &s1) && s1.st_nlink == 2 &&
               path::unlink_file(s_b2.c_str()) == 0 && path::unlink_file(s_g.c_str()) == 0 &&
               access(host_of(grp1 + "/.idroid-links").c_str(), F_OK) != 0;
      }

      // (d) Unreadable subtree refuses directory move instead of silently skipping aliases.
      if (geteuid() != 0) {
        std::string u_orig = host_of(app1 + "/tmp/u_orig.jpg");
        std::string u_parent = host_of(app1 + "/Documents/u_parent");
        std::string u_sub = u_parent + "/secret";
        std::string u_alias = u_sub + "/u_alias.jpg";
        std::string u_dst = host_of(grp1 + "/Media/u_parent");
        int fd = open(u_orig.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (fd >= 0) {
          (void)write(fd, "u", 1);
          close(fd);
        }
        ok_f = ok_f && mkdir(u_parent.c_str(), 0755) == 0 && mkdir(u_sub.c_str(), 0755) == 0 &&
               path::link_fallback(u_orig.c_str(), u_alias.c_str(), EACCES) == 0 &&
               chmod(u_sub.c_str(), 0000) == 0 &&
               path::rename_file(u_parent.c_str(), u_dst.c_str()) == -1 && errno == EACCES &&
               access(u_parent.c_str(), F_OK) == 0 && access(u_dst.c_str(), F_OK) != 0;
        chmod(u_sub.c_str(), 0755);
        ok_f = ok_f && path::unlink_file(u_alias.c_str()) == 0 &&
               path::unlink_file(u_orig.c_str()) == 0 && rmdir(u_sub.c_str()) == 0 &&
               rmdir(u_parent.c_str()) == 0 &&
               access(host_of(app1 + "/.idroid-links").c_str(), F_OK) != 0;
      }

      // (e) Cross-app Data/Application -> Data/Application link stays refused after promotion.
      {
        std::string x1 = host_of(app1 + "/tmp/xp1.jpg");
        std::string xg = host_of(grp1 + "/Media/xp_grp.jpg");
        std::string x2_bad = host_of(app2 + "/xp_stolen.jpg");
        std::string x2_ok = host_of(app2 + "/xp_from_grp.jpg");
        int fd = open(x1.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (fd >= 0) {
          (void)write(fd, "xp", 2);
          close(fd);
        }
        ok_f = ok_f && path::link_fallback(x1.c_str(), xg.c_str(), EACCES) == 0 &&
               path::link_fallback(x1.c_str(), x2_bad.c_str(), EACCES) == EACCES &&
               access(x2_bad.c_str(), F_OK) != 0 &&
               path::link_fallback(xg.c_str(), x2_ok.c_str(), EACCES) == 0 &&
               stat_guest(app2 + "/xp_from_grp.jpg", &s1) && s1.st_nlink == 3 &&
               path::unlink_file(x1.c_str()) == 0 && path::unlink_file(xg.c_str()) == 0 &&
               path::unlink_file(x2_ok.c_str()) == 0 &&
               access(host_of(grp1 + "/.idroid-links").c_str(), F_OK) != 0;
      }

      // (f) Cross-process HardlinkLock serialization with different --scratch directories.
      {
        std::string xp_src = host_of(app1 + "/tmp/xproc.bin");
        int fd = open(xp_src.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (fd >= 0) {
          (void)write(fd, "xproc", 5);
          close(fd);
        }
        struct stat xp_orig{};
        ok_f = ok_f && lstat(xp_src.c_str(), &xp_orig) == 0;
        pid_t pid = fork();
        if (pid == 0) {
          std::string alt_scratch = std::string(root) + "/other";
          path::set_shm_parent(alt_scratch.c_str());
          int rc = 0;
          for (int k = 0; k < 4; ++k) {
            std::string dst = host_of(app1 + "/Documents/xproc-c-" + std::to_string(k));
            if (path::link_fallback(xp_src.c_str(), dst.c_str(), EACCES) != 0) rc = 1;
          }
          _exit(rc);
        }
        for (int k = 0; k < 4; ++k) {
          std::string dst = host_of(app1 + "/Documents/xproc-p-" + std::to_string(k));
          if (path::link_fallback(xp_src.c_str(), dst.c_str(), EACCES) != 0) ok_f = false;
        }
        int status = 0;
        ok_f = ok_f && pid > 0 && waitpid(pid, &status, 0) == pid && WIFEXITED(status) &&
               WEXITSTATUS(status) == 0 && stat_guest(app1 + "/tmp/xproc.bin", &s1) &&
               s1.st_ino == xp_orig.st_ino && s1.st_nlink == 9;
        for (int k = 0; k < 4; ++k) {
          if (path::unlink_file(host_of(app1 + "/Documents/xproc-c-" + std::to_string(k)).c_str()) != 0)
            ok_f = false;
          if (path::unlink_file(host_of(app1 + "/Documents/xproc-p-" + std::to_string(k)).c_str()) != 0)
            ok_f = false;
        }
        ok_f = ok_f && path::unlink_file(xp_src.c_str()) == 0 &&
               access(host_of(app1 + "/.idroid-links").c_str(), F_OK) != 0;
      }

      // (g) Interrupted final unlink leaves orphan backing file; reconcile_container_hardlinks
      // reclaims it so rmdir(container) succeeds.
      {
        std::string app_rm = "/private/var/mobile/Containers/Data/Application/APP_RM";
        std::string app_rm_host = host_of(app_rm);
        ok_f = ok_f && mkdir(app_rm_host.c_str(), 0755) == 0;
        std::string f1 = app_rm_host + "/f1";
        std::string f2 = app_rm_host + "/f2";
        int fd = open(f1.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (fd >= 0) {
          (void)write(fd, "rm", 2);
          close(fd);
        }
        char body[path::kMax] = {};
        struct stat sf1{};
        ok_f = ok_f && path::link_fallback(f1.c_str(), f2.c_str(), EACCES) == 0 &&
               path::hardlink_alias(f1.c_str(), body) && path::unlink_file(f2.c_str()) == 0 &&
               lstat(f1.c_str(), &sf1) == 0 &&
               set_xattr_raw(body, 1,
                             {{static_cast<uint64_t>(sf1.st_ino), 2 /*kHlPendingRemove*/,
                               app_rm + "/f1"}}) &&
               unlink(f1.c_str()) == 0 && access(body, F_OK) == 0 &&
               rmdir(app_rm_host.c_str()) == -1 && errno == ENOTEMPTY;
        path::reconcile_container_hardlinks(app_rm_host.c_str());
        auto gone = [](const std::string& path_s) {
          struct stat lst{};
          return lstat(path_s.c_str(), &lst) == -1 && errno == ENOENT;
        };
        ok_f = ok_f && gone(body) && rmdir(app_rm_host.c_str()) == 0;
      }

      // (h) Interrupted promotion: F_GETPATH must never expose .idroid-links/<ino> from
      // kHlPendingPromote, private .stage-* symlinks are cleaned up, and recovery is safe
      // even if interrupted mid-retargeting.
      auto gone = [](const std::string& path_s) {
        struct stat lst{};
        return lstat(path_s.c_str(), &lst) == -1 && errno == ENOENT;
      };
      {
        std::string p1 = host_of(app1 + "/Documents/prom_fgp1.bin");
        std::string p2 = host_of(app1 + "/Documents/prom_fgp2.bin");
        int fd = open(p1.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (fd >= 0) {
          (void)write(fd, "fgp", 3);
          close(fd);
        }
        char old_body[path::kMax] = {};
        struct stat sp1{}, sp2{}, sb{};
        ok_f = ok_f && path::link_fallback(p1.c_str(), p2.c_str(), EACCES) == 0 &&
               path::hardlink_alias(p1.c_str(), old_body) && lstat(p1.c_str(), &sp1) == 0 &&
               lstat(p2.c_str(), &sp2) == 0 && lstat(old_body, &sb) == 0;
        std::string grp_links = host_of(grp1 + "/.idroid-links");
        (void)mkdir(grp_links.c_str(), 0700);
        std::string new_body = grp_links + "/" + std::to_string(sb.st_ino);
        std::string old_body_guest = app1 + "/.idroid-links/" + std::to_string(sb.st_ino);
        std::string new_body_guest = grp1 + "/.idroid-links/" + std::to_string(sb.st_ino);
        std::string leftover_stage = grp_links + "/.stage-leftover-test";
        ok_f = ok_f &&
               set_xattr_raw(old_body, 2,
                             {{0, 4 /*kHlPendingPromote*/, old_body_guest},
                              {static_cast<uint64_t>(sp1.st_ino), 2 /*kHlPendingRemove*/,
                               app1 + "/Documents/prom_fgp1.bin"},
                              {static_cast<uint64_t>(sp2.st_ino), 2 /*kHlPendingRemove*/,
                               app1 + "/Documents/prom_fgp2.bin"}}) &&
               symlink(new_body_guest.c_str(), new_body.c_str()) == 0 &&
               symlink(new_body_guest.c_str(), leftover_stage.c_str()) == 0 &&
               syscall(SYS_renameat2, AT_FDCWD, old_body, AT_FDCWD, new_body.c_str(),
                       2 /*RENAME_EXCHANGE*/) == 0;
        // Before recovery: F_GETPATH on an open fd must report a visible guest alias, never
        // the hidden .idroid-links path from kHlPendingPromote.
        char rhost[path::kMax] = {};
        ok_f = ok_f && path::resolve((app1 + "/Documents/prom_fgp1.bin").c_str(), true, rhost) == 0;
        int rfd = open(rhost, O_RDONLY);
        char fgp[path::kMax] = {};
        ok_f = ok_f && rfd >= 0 && path::hardlink_fd_guest_path(rfd, rhost, fgp, sizeof fgp) &&
               strstr(fgp, "/.idroid-links/") == nullptr &&
               (std::string(fgp) == app1 + "/Documents/prom_fgp1.bin" ||
                std::string(fgp) == app1 + "/Documents/prom_fgp2.bin");
        if (rfd >= 0) close(rfd);
        // Simulate partial recovery where p1 was already retargeted (new inode journaled as
        // kHlPendingAdd) and p2 still points through old_body.
        std::string mid_tmp = grp_links + "/.stage-mid-test";
        struct stat smid{};
        ok_f = ok_f && symlink(new_body_guest.c_str(), mid_tmp.c_str()) == 0 &&
               lstat(mid_tmp.c_str(), &smid) == 0 &&
               set_xattr_raw(new_body.c_str(), 2,
                             {{0, 4 /*kHlPendingPromote*/, old_body_guest},
                              {static_cast<uint64_t>(sp1.st_ino), 2 /*kHlPendingRemove*/,
                               app1 + "/Documents/prom_fgp1.bin"},
                              {static_cast<uint64_t>(smid.st_ino), 1 /*kHlPendingAdd*/,
                               app1 + "/Documents/prom_fgp1.bin"},
                              {static_cast<uint64_t>(sp2.st_ino), 2 /*kHlPendingRemove*/,
                               app1 + "/Documents/prom_fgp2.bin"}}) &&
               rename(mid_tmp.c_str(), p1.c_str()) == 0;
        // Trigger full recovery via link_fallback; verify both aliases survive, old_body and
        // leftover .stage-* are truly unlinked (lstat ENOENT, not access()), and no staging
        // files remain.
        std::string p3 = host_of(grp1 + "/Media/prom_fgp3.bin");
        ok_f = ok_f && path::link_fallback(p1.c_str(), p3.c_str(), EACCES) == 0 &&
               stat_guest(app1 + "/Documents/prom_fgp1.bin", &s1) && s1.st_ino == sb.st_ino &&
               s1.st_nlink == 3 && stat_guest(app1 + "/Documents/prom_fgp2.bin", &s2) &&
               s2.st_ino == sb.st_ino && s2.st_nlink == 3 &&
               gone(old_body) && gone(leftover_stage) &&
               path::unlink_file(p1.c_str()) == 0 && path::unlink_file(p2.c_str()) == 0 &&
               path::unlink_file(p3.c_str()) == 0 && gone(new_body);
      }

      // (i) Unlink and rename-overwrite as the FIRST recovery operation on an unretargeted
      // pre-promotion alias must refresh the alias inode after reconcile_meta().
      {
        // Case 1: unlink_file on sole unretargeted alias reclaims the backing file.
        std::string u1 = host_of(app1 + "/Documents/prom_unlk1.bin");
        std::string u2 = host_of(app1 + "/Documents/prom_unlk2.bin");
        int fd = open(u1.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (fd >= 0) { (void)write(fd, "u1", 2); close(fd); }
        char ob[path::kMax] = {};
        struct stat su1{}, sob{};
        ok_f = ok_f && path::link_fallback(u1.c_str(), u2.c_str(), EACCES) == 0 &&
               path::unlink_file(u2.c_str()) == 0 &&
               path::hardlink_alias(u1.c_str(), ob) && lstat(u1.c_str(), &su1) == 0 &&
               lstat(ob, &sob) == 0;
        std::string gl = host_of(grp1 + "/.idroid-links");
        (void)mkdir(gl.c_str(), 0700);
        std::string nb = gl + "/" + std::to_string(sob.st_ino);
        std::string obg = app1 + "/.idroid-links/" + std::to_string(sob.st_ino);
        std::string nbg = grp1 + "/.idroid-links/" + std::to_string(sob.st_ino);
        ok_f = ok_f &&
               set_xattr_raw(ob, 1,
                             {{0, 4 /*kHlPendingPromote*/, obg},
                              {static_cast<uint64_t>(su1.st_ino), 2 /*kHlPendingRemove*/,
                               app1 + "/Documents/prom_unlk1.bin"}}) &&
               symlink(nbg.c_str(), nb.c_str()) == 0 &&
               syscall(SYS_renameat2, AT_FDCWD, ob, AT_FDCWD, nb.c_str(), 2) == 0 &&
               path::unlink_file(u1.c_str()) == 0 && gone(nb) && gone(ob);

        // Case 2: rename-overwrite on one of two unretargeted aliases decrements nlink to 1.
        std::string o1 = host_of(app1 + "/Documents/prom_ovw1.bin");
        std::string o2 = host_of(app1 + "/Documents/prom_ovw2.bin");
        std::string osrc = host_of(app1 + "/Documents/prom_ovw_src.bin");
        fd = open(o1.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (fd >= 0) { (void)write(fd, "ov", 2); close(fd); }
        fd = open(osrc.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (fd >= 0) { (void)write(fd, "rp", 2); close(fd); }
        struct stat so1{}, so2{}, so_b{};
        ok_f = ok_f && path::link_fallback(o1.c_str(), o2.c_str(), EACCES) == 0 &&
               path::hardlink_alias(o1.c_str(), ob) && lstat(o1.c_str(), &so1) == 0 &&
               lstat(o2.c_str(), &so2) == 0 && lstat(ob, &so_b) == 0;
        (void)mkdir(gl.c_str(), 0700);
        nb = gl + "/" + std::to_string(so_b.st_ino);
        obg = app1 + "/.idroid-links/" + std::to_string(so_b.st_ino);
        nbg = grp1 + "/.idroid-links/" + std::to_string(so_b.st_ino);
        ok_f = ok_f &&
               set_xattr_raw(ob, 2,
                             {{0, 4 /*kHlPendingPromote*/, obg},
                              {static_cast<uint64_t>(so1.st_ino), 2 /*kHlPendingRemove*/,
                               app1 + "/Documents/prom_ovw1.bin"},
                              {static_cast<uint64_t>(so2.st_ino), 2 /*kHlPendingRemove*/,
                               app1 + "/Documents/prom_ovw2.bin"}}) &&
               symlink(nbg.c_str(), nb.c_str()) == 0 &&
               syscall(SYS_renameat2, AT_FDCWD, ob, AT_FDCWD, nb.c_str(), 2) == 0 &&
               path::rename_file(osrc.c_str(), o1.c_str(), 0) == 0 &&
               stat_guest(app1 + "/Documents/prom_ovw2.bin", &s2) && s2.st_ino == so_b.st_ino &&
               s2.st_nlink == 1 && path::unlink_file(o2.c_str()) == 0 &&
               gone(nb) && gone(ob) && unlink(o1.c_str()) == 0;
      }

      // (j) Moving an AppGroup root when only an external app alias references its backing
      // file must fail with EXDEV rather than stranding the app's surviving file.
      {
        std::string grp_mv = "/private/var/mobile/Containers/Shared/AppGroup/GRP_MV";
        std::string grp_mv2 = "/private/var/mobile/Containers/Shared/AppGroup/GRP_MV2";
        std::string grp_mv_host = host_of(grp_mv);
        std::string grp_mv2_host = host_of(grp_mv2);
        ok_f = ok_f && mkdir(grp_mv_host.c_str(), 0755) == 0;
        std::string ext_src = host_of(app1 + "/Documents/ext_only.bin");
        std::string grp_dst = grp_mv_host + "/g.bin";
        int fd = open(ext_src.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (fd >= 0) { (void)write(fd, "ext", 3); close(fd); }
        struct stat sext{};
        ok_f = ok_f && lstat(ext_src.c_str(), &sext) == 0 &&
               path::link_fallback(ext_src.c_str(), grp_dst.c_str(), EACCES) == 0 &&
               path::unlink_file(grp_dst.c_str()) == 0;
        errno = 0;
        ok_f = ok_f && path::rename_file(grp_mv_host.c_str(), grp_mv2_host.c_str(), 0) == -1 &&
               errno == EXDEV && stat_guest(app1 + "/Documents/ext_only.bin", &s1) &&
               s1.st_ino == sext.st_ino && s1.st_nlink == 1;
        // Once the external alias is unlinked, the empty AppGroup root can be renamed.
        ok_f = ok_f && path::unlink_file(ext_src.c_str()) == 0 &&
               path::rename_file(grp_mv_host.c_str(), grp_mv2_host.c_str(), 0) == 0 &&
               rmdir(grp_mv2_host.c_str()) == 0;
      }

      // (k) Concurrent reader resolving an alias during AppGroup promotion must never see a
      // missing file or inconsistent inode.
      {
        for (int round = 0; round < 50 && ok_f; ++round) {
          std::string a_rel = app1 + "/Documents/race_p_" + std::to_string(round);
          std::string b_rel = app1 + "/tmp/race_p_" + std::to_string(round);
          std::string g_rel = grp1 + "/Media/race_p_" + std::to_string(round);
          std::string a_h = host_of(a_rel), b_h = host_of(b_rel), g_h = host_of(g_rel);
          int fd = open(a_h.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
          if (fd >= 0) { (void)write(fd, "race", 4); close(fd); }
          struct stat sorig{};
          ok_f = ok_f && lstat(a_h.c_str(), &sorig) == 0 &&
                 path::link_fallback(a_h.c_str(), b_h.c_str(), EACCES) == 0;
          std::atomic<bool> start{false}, done{false}, read_err{false};
          std::thread reader([&]() {
            start.store(true, std::memory_order_release);
            while (!done.load(std::memory_order_acquire)) {
              char resolved[path::kMax] = {};
              struct stat rst{};
              bool have = false;
              if (path::resolve_stat(a_rel.c_str(), true, resolved, &rst, &have) != 0 ||
                  (!have && stat(resolved, &rst) != 0) || rst.st_ino != sorig.st_ino) {
                read_err.store(true, std::memory_order_relaxed);
                break;
              }
            }
          });
          while (!start.load(std::memory_order_acquire)) {}
          ok_f = ok_f && path::link_fallback(a_h.c_str(), g_h.c_str(), EACCES) == 0;
          done.store(true, std::memory_order_release);
          reader.join();
          ok_f = ok_f && !read_err.load(std::memory_order_relaxed) &&
                 path::unlink_file(a_h.c_str()) == 0 && path::unlink_file(b_h.c_str()) == 0 &&
                 path::unlink_file(g_h.c_str()) == 0;
        }
      }

      // (l) Read-only parent of g_root falls back to a single root-shared lock inside
      // Containers (never per-boot g_shm), serializing processes with distinct scratch dirs.
      {
        char ro_parent[path::kMax];
        snprintf(ro_parent, sizeof ro_parent, "%s/idroid-ro-lock-XXXXXX", tmp);
        bool ok_l = (mkdtemp(ro_parent) != nullptr);
        std::string subroot = std::string(ro_parent) + "/root";
        std::string sub_app = subroot + "/private/var/mobile/Containers/Data/Application/APP_RO";
        if (ok_l) {
          for (const char* rel : {"/private", "/private/var", "/private/var/mobile",
                                  "/private/var/mobile/Containers",
                                  "/private/var/mobile/Containers/Data",
                                  "/private/var/mobile/Containers/Data/Application",
                                  "/private/var/mobile/Containers/Data/Application/APP_RO"}) {
            std::string d = subroot + rel;
            if (mkdir(subroot.c_str(), 0755) != 0 && errno != EEXIST) ok_l = false;
            if (mkdir(d.c_str(), 0755) != 0 && errno != EEXIST) ok_l = false;
          }
        }
        std::string ro_src = sub_app + "/src.bin";
        if (ok_l) {
          int fd = open(ro_src.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
          if (fd >= 0) { (void)write(fd, "ro", 2); close(fd); }
          else ok_l = false;
        }
        // Make parent read-only so <subroot>.idroid-hardlinks.lock fails with EACCES.
        if (ok_l && geteuid() != 0 && chmod(ro_parent, 0555) == 0) {
          path::set_root(subroot.c_str());
          pid_t pid = fork();
          if (pid == 0) {
            std::string s2_dir = subroot + "/scratch2";
            (void)mkdir(s2_dir.c_str(), 0755);
            path::set_shm_parent(s2_dir.c_str());
            int rc = 0;
            for (int k = 0; k < 4; ++k) {
              std::string dst = sub_app + "/c-" + std::to_string(k);
              if (path::link_fallback(ro_src.c_str(), dst.c_str(), EACCES) != 0) rc = 1;
            }
            _exit(rc);
          }
          std::string s1_dir = subroot + "/scratch1";
          (void)mkdir(s1_dir.c_str(), 0755);
          path::set_shm_parent(s1_dir.c_str());
          for (int k = 0; k < 4; ++k) {
            std::string dst = sub_app + "/p-" + std::to_string(k);
            if (path::link_fallback(ro_src.c_str(), dst.c_str(), EACCES) != 0) ok_l = false;
          }
          int st_child = 0;
          struct stat sro{};
          ok_l = ok_l && pid > 0 && waitpid(pid, &st_child, 0) == pid && WIFEXITED(st_child) &&
                 WEXITSTATUS(st_child) == 0 &&
                 access((subroot + "/private/var/mobile/Containers/.idroid-hardlinks.lock").c_str(),
                        F_OK) == 0 &&
                 access((subroot + ".idroid-hardlinks.lock").c_str(), F_OK) != 0;
          char rhost[path::kMax] = {};
          ok_l = ok_l &&
                 path::resolve("/private/var/mobile/Containers/Data/Application/APP_RO/src.bin",
                               true, rhost) == 0 &&
                 lstat(rhost, &sro) == 0;
          if (ok_l) darwin::apply_guest_mode(sro, rhost, -1);
          ok_l = ok_l && sro.st_nlink == 9;
          for (int k = 0; k < 4; ++k) {
            (void)path::unlink_file((sub_app + "/c-" + std::to_string(k)).c_str());
            (void)path::unlink_file((sub_app + "/p-" + std::to_string(k)).c_str());
          }
          (void)path::unlink_file(ro_src.c_str());
          (void)chmod(ro_parent, 0755);
          path::set_root(root);
          path::set_shm_parent(root);
          unlink((subroot + "/private/var/mobile/Containers/.idroid-hardlinks.lock").c_str());
          rmdir((subroot + "/scratch1").c_str());
          rmdir((subroot + "/scratch2").c_str());
        } else if (ok_l) {
          unlink(ro_src.c_str());
        }
        for (const char* rel : {"/private/var/mobile/Containers/Data/Application/APP_RO",
                                "/private/var/mobile/Containers/Data/Application",
                                "/private/var/mobile/Containers/Data",
                                "/private/var/mobile/Containers",
                                "/private/var/mobile", "/private/var", "/private", ""}) {
          rmdir((subroot + rel).c_str());
        }
        rmdir(ro_parent);
        ok_f = ok_f && ok_l;
      }

      // (m) File-specific sandbox extension survives hard-link conversion and AppGroup
      // promotion when evaluated against the resolved guest-visible alias path, while a
      // sibling alias outside the granted path remains denied.
      {
        std::string g_photo = app1 + "/Documents/sb_photo.jpg";
        std::string g_other = app1 + "/tmp/sb_copy.jpg";
        std::string g_grp = grp1 + "/Media/sb_shared.jpg";
        std::string h_photo = host_of(g_photo), h_other = host_of(g_other), h_grp = host_of(g_grp);
        int fd = open(h_photo.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (fd >= 0) { (void)write(fd, "sb", 2); close(fd); }
        idroid::sandbox::ExtensionTable exts;
        exts.add(idroid::sandbox::Access::kReadOnly, g_photo.c_str());
        auto allowed_for_app2 = [&](const std::string& guest_req, bool write) -> bool {
          char hp_out[path::kMax] = {}, gp_out[path::kMax] = {};
          struct stat st_out{};
          bool have = false;
          if (path::resolve_stat(guest_req.c_str(), true, hp_out, &st_out, &have, nullptr, gp_out) != 0)
            return false;
          char norm[idroid::sandbox::kMaxSubjectLen];
          if (!idroid::sandbox::target_requires_extension(app2.c_str(), gp_out, norm, sizeof norm))
            return true;
          return exts.allows(norm, write);
        };
        // Before conversion, after same-container link, and after AppGroup promotion:
        ok_f = ok_f && allowed_for_app2(g_photo, false) && !allowed_for_app2(g_photo, true) &&
               path::link_fallback(h_photo.c_str(), h_other.c_str(), EACCES) == 0 &&
               allowed_for_app2(g_photo, false) && !allowed_for_app2(g_photo, true) &&
               !allowed_for_app2(g_other, false) &&
               path::link_fallback(h_photo.c_str(), h_grp.c_str(), EACCES) == 0 &&
               allowed_for_app2(g_photo, false) && !allowed_for_app2(g_photo, true) &&
               !allowed_for_app2(g_other, false) &&
               path::unlink_file(h_photo.c_str()) == 0 && path::unlink_file(h_other.c_str()) == 0 &&
               path::unlink_file(h_grp.c_str()) == 0;
      }

      // (n) Stale forwarding symlink left after committed promotion does not block moving
      // the old application container once all aliases are gone.
      {
        std::string app_stale = "/private/var/mobile/Containers/Data/Application/APP_STALE";
        std::string app_stale2 = "/private/var/mobile/Containers/Data/Application/APP_STALE2";
        std::string hs = host_of(app_stale), hs2 = host_of(app_stale2);
        ok_f = ok_f && mkdir(hs.c_str(), 0755) == 0;
        std::string f1 = hs + "/f1.bin", g1 = host_of(grp1 + "/Media/stale_g1.bin");
        int fd = open(f1.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (fd >= 0) { (void)write(fd, "st", 2); close(fd); }
        char nb[path::kMax] = {};
        struct stat snb{};
        ok_f = ok_f && path::link_fallback(f1.c_str(), g1.c_str(), EACCES) == 0 &&
               path::hardlink_alias(g1.c_str(), nb) && lstat(nb, &snb) == 0 &&
               path::unlink_file(f1.c_str()) == 0;
        // Recreate a stale forwarding symlink in APP_STALE/.idroid-links/<ino> pointing to
        // the committed AppGroup backing file (which has no kHlPendingPromote).
        std::string old_links = hs + "/.idroid-links";
        std::string stale_fwd = old_links + "/" + std::to_string(snb.st_ino);
        std::string nb_guest = grp1 + "/.idroid-links/" + std::to_string(snb.st_ino);
        ok_f = ok_f && (mkdir(old_links.c_str(), 0700) == 0 || errno == EEXIST) &&
               symlink(nb_guest.c_str(), stale_fwd.c_str()) == 0 &&
               path::rename_file(hs.c_str(), hs2.c_str(), 0) == 0 &&
               gone(hs2 + "/.idroid-links/" + std::to_string(snb.st_ino)) &&
               rmdir(hs2.c_str()) == 0 && path::unlink_file(g1.c_str()) == 0 && gone(nb);
      }

      // (o) Synchronized open-vs-first-link retry: opening a regular container file while
      // another thread converts it into an internal hard-link alias never fails with ENOENT/ELOOP.
      {
        for (int round = 0; round < 30 && ok_f; ++round) {
          std::string a_rel = app1 + "/Documents/first_open_" + std::to_string(round);
          std::string b_rel = app1 + "/tmp/first_open_" + std::to_string(round);
          std::string a_h = host_of(a_rel), b_h = host_of(b_rel);
          int fd = open(a_h.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
          if (fd >= 0) { (void)write(fd, "open", 4); close(fd); }
          struct stat sorig{};
          ok_f = ok_f && lstat(a_h.c_str(), &sorig) == 0;
          std::atomic<bool> ready{false}, stop{false}, open_err{false};
          std::thread opener([&]() {
            ready.store(true, std::memory_order_release);
            while (!stop.load(std::memory_order_acquire)) {
              int ofd = -1;
              for (int attempt = 0; attempt < 4; ++attempt) {
                char rhost[path::kMax] = {};
                if (path::resolve(a_rel.c_str(), true, rhost) != 0) {
                  open_err.store(true, std::memory_order_relaxed);
                  break;
                }
                const bool backing = path::is_hardlink_backing(rhost);
                ofd = open(rhost, O_RDONLY | O_CLOEXEC | O_NOFOLLOW);
                if (ofd >= 0) break;
                char ac[path::kMax];
                if ((errno == ENOENT || errno == ELOOP) && attempt < 3 &&
                    (backing || path::hardlink_alias(rhost, ac)))
                  continue;
                open_err.store(true, std::memory_order_relaxed);
                break;
              }
              if (ofd >= 0) {
                struct stat fst{};
                if (fstat(ofd, &fst) != 0 || fst.st_ino != sorig.st_ino)
                  open_err.store(true, std::memory_order_relaxed);
                close(ofd);
              }
              if (open_err.load(std::memory_order_relaxed)) break;
            }
          });
          while (!ready.load(std::memory_order_acquire)) {}
          ok_f = ok_f && path::link_fallback(a_h.c_str(), b_h.c_str(), EACCES) == 0;
          stop.store(true, std::memory_order_release);
          opener.join();
          ok_f = ok_f && !open_err.load(std::memory_order_relaxed) &&
                 path::unlink_file(a_h.c_str()) == 0 && path::unlink_file(b_h.c_str()) == 0;
        }
      }

      // (p) Shared inode cache holding a denied private app alias does not block an authorized
      // peer: find_hardlink_alias_guest discovers an authorized AppGroup or granted sibling
      // alias, while still finding none when no alias is permitted.
      {
        std::string g_priv = app1 + "/Documents/byid_priv.bin";
        std::string g_grp = grp1 + "/Media/byid_grp.bin";
        std::string h_priv = host_of(g_priv), h_grp = host_of(g_grp);
        int fd = open(h_priv.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (fd >= 0) { (void)write(fd, "byid", 4); close(fd); }
        char backing[path::kMax] = {};
        ok_f = ok_f && path::link_fallback(h_priv.c_str(), h_grp.c_str(), EACCES) == 0 &&
               path::resolve(g_priv.c_str(), true, backing) == 0 &&
               path::is_hardlink_backing(backing);

        idroid::sandbox::ExtensionTable empty_exts;
        idroid::sandbox::PolicyContext app2_ctx{};
        app2_ctx.euid = 501;
        app2_ctx.self_container = app2.c_str();
        app2_ctx.extensions = &empty_exts;
        struct SearchCtx {
          const idroid::sandbox::PolicyContext* ctx;
          std::string found;
        };
        auto finder = [](const char* cand, void* v) -> bool {
          auto* c = static_cast<SearchCtx*>(v);
          if (!idroid::sandbox::should_deny_path(*c->ctx, cand, false)) {
            c->found = cand;
            return true;
          }
          return false;
        };
        // Private alias is denied to app2; find_hardlink_alias_guest locates the AppGroup alias.
        SearchCtx grp_ctx{&app2_ctx, {}};
        ok_f = ok_f && idroid::sandbox::should_deny_path(app2_ctx, g_priv.c_str(), false) &&
               path::find_hardlink_alias_guest(backing, finder, &grp_ctx) &&
               grp_ctx.found == g_grp &&
               path::unlink_file(h_priv.c_str()) == 0 && path::unlink_file(h_grp.c_str()) == 0;

        // Private-only hard link (two aliases in APP1): app2 with no extension finds none;
        // app2 with a file-specific extension on the second alias discovers that alias.
        std::string g_p1 = app1 + "/Documents/byid_p1.bin";
        std::string g_p2 = app1 + "/tmp/byid_p2.bin";
        std::string h_p1 = host_of(g_p1), h_p2 = host_of(g_p2);
        fd = open(h_p1.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (fd >= 0) { (void)write(fd, "priv", 4); close(fd); }
        char pbacking[path::kMax] = {};
        ok_f = ok_f && path::link_fallback(h_p1.c_str(), h_p2.c_str(), EACCES) == 0 &&
               path::resolve(g_p1.c_str(), true, pbacking) == 0 &&
               path::is_hardlink_backing(pbacking);
        SearchCtx deny_ctx{&app2_ctx, {}};
        ok_f = ok_f && !path::find_hardlink_alias_guest(pbacking, finder, &deny_ctx) &&
               deny_ctx.found.empty();
        idroid::sandbox::ExtensionTable p2_exts;
        p2_exts.add(idroid::sandbox::Access::kReadOnly, g_p2.c_str());
        app2_ctx.extensions = &p2_exts;
        SearchCtx p2_ctx{&app2_ctx, {}};
        ok_f = ok_f && idroid::sandbox::should_deny_path(app2_ctx, g_p1.c_str(), false) &&
               path::find_hardlink_alias_guest(pbacking, finder, &p2_ctx) &&
               p2_ctx.found == g_p2 &&
               path::unlink_file(h_p1.c_str()) == 0 && path::unlink_file(h_p2.c_str()) == 0;
      }

      // (q) Clone-style regular-file pin retries cleanly when first hard link converts src
      // between initial lstat and O_NOFOLLOW open.
      {
        for (int round = 0; round < 30 && ok_f; ++round) {
          std::string a_h = host_of(app1 + "/Documents/clone_src_" + std::to_string(round));
          std::string b_h = host_of(app1 + "/tmp/clone_dst_" + std::to_string(round));
          int fd = open(a_h.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
          if (fd >= 0) { (void)write(fd, "clone", 5); close(fd); }
          struct stat sorig{};
          ok_f = ok_f && lstat(a_h.c_str(), &sorig) == 0;
          std::atomic<bool> ready{false}, stop{false}, clone_err{false};
          std::thread cloner([&]() {
            ready.store(true, std::memory_order_release);
            while (!stop.load(std::memory_order_acquire)) {
              struct stat st{};
              if (lstat(a_h.c_str(), &st) != 0) {
                clone_err.store(true, std::memory_order_relaxed);
                break;
              }
              int pfd = -1;
              char target[path::kMax] = {};
              auto pin_backing = [&]() -> bool {
                for (int attempt = 0; attempt < 6; ++attempt) {
                  if (attempt > 0 && !path::hardlink_alias(a_h.c_str(), target)) return false;
                  int tfd = open(target, O_RDONLY | O_CLOEXEC | O_NOFOLLOW);
                  if (tfd < 0) {
                    if (errno == ENOENT || errno == ELOOP) continue;
                    return false;
                  }
                  if (fstat(tfd, &st) == 0 && S_ISREG(st.st_mode)) {
                    pfd = tfd;
                    return true;
                  }
                  close(tfd);
                }
                return false;
              };
              if (S_ISLNK(st.st_mode) && path::hardlink_alias(a_h.c_str(), target)) {
                if (!pin_backing()) clone_err.store(true, std::memory_order_relaxed);
              } else if (S_ISREG(st.st_mode)) {
                int tfd = open(a_h.c_str(), O_RDONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK);
                if (tfd >= 0) {
                  if (fstat(tfd, &st) == 0 && S_ISREG(st.st_mode)) {
                    pfd = tfd;
                  } else {
                    close(tfd);
                    clone_err.store(true, std::memory_order_relaxed);
                  }
                } else if ((errno == ENOENT || errno == ELOOP) &&
                           path::hardlink_alias(a_h.c_str(), target)) {
                  if (!pin_backing()) clone_err.store(true, std::memory_order_relaxed);
                } else {
                  clone_err.store(true, std::memory_order_relaxed);
                }
              } else {
                clone_err.store(true, std::memory_order_relaxed);
              }
              if (pfd >= 0) {
                char buf[8] = {};
                if (st.st_ino != sorig.st_ino || pread(pfd, buf, 5, 0) != 5 ||
                    memcmp(buf, "clone", 5) != 0)
                  clone_err.store(true, std::memory_order_relaxed);
                close(pfd);
              }
              if (clone_err.load(std::memory_order_relaxed)) break;
            }
          });
          while (!ready.load(std::memory_order_acquire)) {}
          ok_f = ok_f && path::link_fallback(a_h.c_str(), b_h.c_str(), EACCES) == 0;
          stop.store(true, std::memory_order_release);
          cloner.join();
          ok_f = ok_f && !clone_err.load(std::memory_order_relaxed) &&
                 path::unlink_file(a_h.c_str()) == 0 && path::unlink_file(b_h.c_str()) == 0;
        }
      }

      // (r) O_SYMLINK O_PATH descriptor check distinguishes converted internal hard-link
      // aliases (must retry against backing file) from ordinary guest symlinks.
      {
        std::string a_h = host_of(app1 + "/Documents/osym_a.bin");
        std::string b_h = host_of(app1 + "/tmp/osym_b.bin");
        std::string gsym_h = host_of(app1 + "/Documents/osym_guest_link");
        int fd = open(a_h.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (fd >= 0) { (void)write(fd, "osym", 4); close(fd); }
        ok_f = ok_f && path::link_fallback(a_h.c_str(), b_h.c_str(), EACCES) == 0 &&
               symlink("osym_a.bin", gsym_h.c_str()) == 0;
        int afd = open(a_h.c_str(), O_PATH | O_NOFOLLOW | O_CLOEXEC);
        int gfd = open(gsym_h.c_str(), O_PATH | O_NOFOLLOW | O_CLOEXEC);
        struct stat afst{}, gfst{};
        char ac[path::kMax] = {};
        ok_f = ok_f && afd >= 0 && gfd >= 0 && fstat(afd, &afst) == 0 && S_ISLNK(afst.st_mode) &&
               path::hardlink_alias(a_h.c_str(), ac) && fstat(gfd, &gfst) == 0 &&
               S_ISLNK(gfst.st_mode) && !path::hardlink_alias(gsym_h.c_str(), ac);
        if (afd >= 0) close(afd);
        if (gfd >= 0) close(gfd);
        ok_f = ok_f && unlink(gsym_h.c_str()) == 0 && path::unlink_file(a_h.c_str()) == 0 &&
               path::unlink_file(b_h.c_str()) == 0;
      }

      // (s) Corrupt/unreadable target backing metadata preserves forwarding symlinks in
      // .idroid-links/ and refuses moving the old container instead of unlinking them.
      {
        std::string app_bad = "/private/var/mobile/Containers/Data/Application/APP_BADMETA";
        std::string app_bad2 = "/private/var/mobile/Containers/Data/Application/APP_BADMETA2";
        std::string hb = host_of(app_bad), hb2 = host_of(app_bad2);
        ok_f = ok_f && mkdir(hb.c_str(), 0755) == 0;
        std::string f1 = hb + "/f1.bin", g1 = host_of(grp1 + "/Media/badmeta_g1.bin");
        int fd = open(f1.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (fd >= 0) { (void)write(fd, "bm", 2); close(fd); }
        char nb[path::kMax] = {};
        struct stat snb{};
        ok_f = ok_f && path::link_fallback(f1.c_str(), g1.c_str(), EACCES) == 0 &&
               path::hardlink_alias(g1.c_str(), nb) && lstat(nb, &snb) == 0 &&
               path::unlink_file(f1.c_str()) == 0;
        // Save valid metadata, install forwarding symlink, then corrupt backing metadata.
        uint8_t saved_meta[4096];
        const ssize_t saved_len = lgetxattr(nb, darwin::kHardLinks, saved_meta, sizeof saved_meta);
        std::string old_links = hb + "/.idroid-links";
        std::string fwd = old_links + "/" + std::to_string(snb.st_ino);
        std::string nb_guest = grp1 + "/.idroid-links/" + std::to_string(snb.st_ino);
        const char bad_bytes[4] = {'B', 'A', 'D', '!'};
        struct stat fwd_st{};
        ok_f = ok_f && saved_len > 0 && (mkdir(old_links.c_str(), 0700) == 0 || errno == EEXIST) &&
               symlink(nb_guest.c_str(), fwd.c_str()) == 0 &&
               lsetxattr(nb, darwin::kHardLinks, bad_bytes, sizeof bad_bytes, 0) == 0;
        // reconcile_container_hardlinks must preserve `fwd`, and rename_file must refuse with EIO.
        path::reconcile_container_hardlinks(hb.c_str());
        ok_f = ok_f && lstat(fwd.c_str(), &fwd_st) == 0 && S_ISLNK(fwd_st.st_mode) &&
               path::rename_file(hb.c_str(), hb2.c_str(), 0) == -1 && errno == EIO &&
               lstat(fwd.c_str(), &fwd_st) == 0 && S_ISLNK(fwd_st.st_mode);
        // Restore valid metadata so normal reclamation and cleanup proceed.
        ok_f = ok_f &&
               lsetxattr(nb, darwin::kHardLinks, saved_meta, static_cast<size_t>(saved_len), 0) == 0 &&
               path::rename_file(hb.c_str(), hb2.c_str(), 0) == 0 &&
               gone(hb2 + "/.idroid-links/" + std::to_string(snb.st_ino)) &&
               rmdir(hb2.c_str()) == 0 && path::unlink_file(g1.c_str()) == 0 && gone(nb);
      }

      if (!ok_f) {
        fprintf(stderr, "FAIL container hardlink follow-up recovery/promotion/lock checks\n");
        ok_c = false;
      }
    }

    if (!ok_c) {
      fprintf(stderr, "FAIL container single-inode link_fallback\n");
      ++failures;
    } else {
      printf("ok container single-inode link_fallback\n");
    }

    for (const char* d : {
             "/private/var/mobile/Containers/Shared/AppGroup/GRP1/Media",
             "/private/var/mobile/Containers/Shared/AppGroup/GRP1",
             "/private/var/mobile/Containers/Shared/AppGroup",
             "/private/var/mobile/Containers/Shared",
             "/private/var/mobile/Containers/Data/Application/APP2",
             "/private/var/mobile/Containers/Data/Application/APP1/Documents",
             "/private/var/mobile/Containers/Data/Application/APP1/tmp",
             "/private/var/mobile/Containers/Data/Application/APP1",
             "/private/var/mobile/Containers/Data/Application",
             "/private/var/mobile/Containers/Data",
             "/private/var/mobile/Containers",
             "/private/var/mobile",
             "/private/var",
             "/private",
         }) {
      at(d, p);
      if (rmdir(p) != 0) {
        fprintf(stderr, "FAIL container cleanup rmdir %s: %s\n", d, strerror(errno));
        ++failures;
      }
    }
  }

  // Rootless /private/var/jb SELinux hardlink fallback (EACCES -> atomic copy preserving mode & owner).
  {
    char jb1[path::kMax], jb2[path::kMax], jbsym[path::kMax], jbsym2[path::kMax];
    at("/private", jb1); mkdir(jb1, 0755);
    at("/private/var", jb1); mkdir(jb1, 0755);
    at("/private/var/jb", jb1); mkdir(jb1, 0755);
    at("/private/var/jb/status", jb1);
    at("/private/var/jb/status-old", jb2);
    int sfd = open(jb1, O_WRONLY | O_CREAT | O_TRUNC, 0600);
    if (sfd >= 0) {
      (void)write(sfd, "Package: dpkg\n", 14);
      close(sfd);
    }
    (void)darwin::set_guest_mode(jb1, -1, 04755);
    (void)darwin::set_owner(jb1, -1, 501, 501);
    int r1 = path::link_fallback(jb1, jb2, EACCES);
    int r_dup = path::link_fallback(jb1, jb2, EACCES);
    struct stat st2{};
    bool ok_jb = (r1 == 0 && r_dup == EEXIST && stat(jb2, &st2) == 0);
    if (ok_jb) {
      darwin::apply_guest_mode(st2, jb2, -1);
      ok_jb = ((st2.st_mode & 07777) == 04755 && st2.st_uid == 501 && st2.st_gid == 501 && st2.st_size == 14);
    }
    at("/private/var/jb/sym", jbsym);
    at("/private/var/jb/sym-copy", jbsym2);
    (void)symlink("status", jbsym);
    int r_sym = path::link_fallback(jbsym, jbsym2, EACCES);
    struct stat lsym{};
    ok_jb = ok_jb && (r_sym == 0 && lstat(jbsym2, &lsym) == 0 && S_ISLNK(lsym.st_mode));
    if (!ok_jb) {
      fprintf(stderr, "FAIL /private/var/jb link_fallback (r1=%d r_dup=%d r_sym=%d)\n", r1, r_dup, r_sym);
      ++failures;
    } else {
      printf("ok /private/var/jb link_fallback\n");
    }
    unlink(jbsym2); unlink(jbsym); unlink(jb2); unlink(jb1);
    at("/private/var/jb", jb1); rmdir(jb1);
    at("/private/var", jb1); rmdir(jb1);
    at("/private", jb1); rmdir(jb1);
  }

  {
    char stripped[path::kMax] = {};
    char sibling[path::kMax] = {};
    snprintf(sibling, sizeof sibling, "%s-sibling/file", root);
    bool ok_strip = path::strip_root(root, stripped) && strcmp(stripped, "/") == 0;
    snprintf(p, sizeof p, "%s/dir/file", root);
    ok_strip = ok_strip && path::strip_root(p, stripped) && strcmp(stripped, "/dir/file") == 0;
    ok_strip = ok_strip && !path::strip_root(sibling, stripped);
    if (!ok_strip) {
      fprintf(stderr, "FAIL path::strip_root root-boundary check\n");
      ++failures;
    } else {
      printf("ok path::strip_root root-boundary check\n");
    }
  }

  // Clean up.
  at("/dir/file", p); unlink(p);
  at("/dir/sub", p); rmdir(p);
  at("/dir", p); rmdir(p);
  at("/link", p); unlink(p);
  at("/other", p); rmdir(p);
  at("/.ikernel-shm/hardlinks.lock", p); unlink(p);
  at("/.ikernel-shm", p); rmdir(p);
  {
    std::string lock_file = std::string(root) + ".idroid-hardlinks.lock";
    unlink(lock_file.c_str());
  }
  if (rmdir(root) != 0) {
    fprintf(stderr, "FAIL rmdir root %s: %s\n", root, strerror(errno));
    ++failures;
  }

  if (failures) {
    fprintf(stderr, "pathtest: %d failed\n", failures);
    return 1;
  }
  printf("pathtest: all ok\n");
  return 0;
}
