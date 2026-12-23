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
#include <sys/stat.h>
#include <thread>
#include <unistd.h>
#include <vector>

#include "../../kernel/darwin.h"
#include "../../kernel/open_guard.h"
#include "../../kernel/path.h"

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

    // 4. Concurrent link_fallback race from one unmaterialized source file.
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
        char resolved_src[path::kMax];
        if (path::resolve((app1 + "/tmp/race.bin").c_str(), true, resolved_src) != 0 ||
            path::link_fallback(resolved_src, dst.c_str(), EACCES) != 0)
          race_err.fetch_add(1, std::memory_order_relaxed);
      });
    }
    for (auto& w : racers) w.join();
    ok_c = ok_c && race_err.load() == 0 &&
           stat_guest(app1 + "/tmp/race.bin", &s1) &&
           s1.st_ino == race_orig.st_ino && s1.st_nlink == 1 + kRaceThreads;
    for (int t = 0; t < kRaceThreads; ++t) {
      std::string dst = host_of(app1 + "/Documents/race-" + std::to_string(t));
      if (path::unlink_file(dst.c_str()) != 0) ok_c = false;
    }
    ok_c = ok_c && path::unlink_file(race_src.c_str()) == 0 &&
           access(host_of(app1 + "/.idroid-links").c_str(), F_OK) != 0;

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
  rmdir(root);

  if (failures) {
    fprintf(stderr, "pathtest: %d failed\n", failures);
    return 1;
  }
  printf("pathtest: all ok\n");
  return 0;
}
