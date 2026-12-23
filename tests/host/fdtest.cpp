// SPDX-License-Identifier: GPL-3.0-or-later

// Host tests of the Safari download handoff and getdirentries64 (kernel/bsd_fd.cpp).
// The entries come back as Darwin's struct dirent (64-bit inode), and basep is
// the offset the block starts at. XNU's
// getdirentries_common returns loff, the offset before the read
// (getdirentries(2): "the position of the block read"), and libc fixes its telldir
// cookies up from it (_fixtelldir); returning the offset after the read instead made a
// seek back to basep skip the block just read.
//   scripts/test-host.sh
#include <dirent.h>
#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>

#include <cstdarg>
#include <cstdio>
#include <cstdlib>
#include <cstring>

#include "../../kernel/bsd_fd.h"
#include "../../kernel/darwin.h"
#include "../../kernel/download.h"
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
  fputc(10, stderr);
  abort();
}
}  // namespace idroid

using namespace idroid;

static int failures;

static void check(bool ok, const char* what) {
  if (!ok) {
    fprintf(stderr, "FAIL %s\n", what);
    ++failures;
  } else {
    printf("ok %s\n", what);
  }
}

// One Darwin struct dirent (64-bit inode) in a returned block.
struct Entry {
  uint64_t ino, seekoff;
  uint16_t reclen, namlen;
  uint8_t type;
  const char* name;
};

static Entry entry(const uint8_t* p) {
  Entry e{};
  memcpy(&e.ino, p, 8);
  memcpy(&e.seekoff, p + 8, 8);
  memcpy(&e.reclen, p + 16, 2);
  memcpy(&e.namlen, p + 18, 2);
  e.type = p[20];
  e.name = reinterpret_cast<const char*>(p + 21);
  return e;
}

// Calls getdirentries64 on fd; returns the byte count (-1 on error).
static int64_t getdents(int fd, uint8_t* buf, size_t cap, int64_t* base, int* err) {
  *base = -1;
  *err = 0;
  return bsd_fd::getdirentries64(fd, buf, cap, base, err);
}

// Reproduce the handoff without depending on which process runs first.
static void download_snapshot(const char* root) {
  const char* web = "/com.apple.WebKit.Networking";
  const char* importer = "/com.apple.DocumentManagerCore.Downloads";
  const char* src = "/Library/Safari/Downloads/id/file";
  int flags = O_WRONLY | O_CREAT | O_EXCL;
  check(download::writer(web, src, flags) && download::importing(importer, src), "Safari handoff");
  check(!download::writer(web, src, O_WRONLY) && !download::writer(importer, src, flags) &&
        !download::writer(web, "/Downloads/file", flags) &&
        !download::importing(web, src) && !download::importing(importer, "/Downloads/file"),
        "ordinary opens and clones stay independent");

  char file[600];
  snprintf(file, sizeof file, "%s/staging", root);
  int out = open(file, flags, 0600);
  int in = open(file, O_RDONLY);
  check(flock(in, LOCK_SH | LOCK_NB) == 0 && download::lock_writer(out, file) == EWOULDBLOCK,
        "writer reports lock contention");
  int retry = open(file, flags, 0600);
  check(retry >= 0, "exclusive creation can retry after a failed lock");
  check(download::lock_writer(out, file) == EWOULDBLOCK && access(file, F_OK) == 0,
        "a replacement at the staging name survives cleanup");
  close(out);
  close(in);
  out = retry;
  in = open(file, O_RDONLY);
  check(download::lock_writer(out, file) == 0, "lock the new staging file");
  unlink(file);
  struct stat st{};
  check(write(out, "a", 1) == 1 &&
        fstat(in, &st) == 0 && st.st_size == 1, "first block in staging");
  int tail = dup(out);
  close(out);
  check(download::snapshot(in, st) == ETIMEDOUT, "no snapshot while a writer is still open");
  check(write(tail, "b", 1) == 1, "append last block");
  close(tail);
  check(download::snapshot(in, st) == 0 && st.st_size == 2, "snapshot includes last block after close");
  close(in);
}

int main() {
  const char* tmp = getenv("TMPDIR");
  if (!tmp || !*tmp) tmp = access("/data/local/tmp", W_OK) == 0 ? "/data/local/tmp" : "/tmp";
  char root[512];
  snprintf(root, sizeof root, "%s/fdtest.XXXXXX", tmp);
  if (!mkdtemp(root)) {
    perror("mkdtemp");
    return 2;
  }
  const char* names[] = {"a", "bb", "ccc"};
  for (const char* name : names) {
    char p[600];
    snprintf(p, sizeof p, "%s/%s", root, name);
    int f = open(p, O_CREAT | O_WRONLY, 0644);
    if (f < 0) {
      perror("open");
      return 2;
    }
    close(f);
  }
  int fd = open(root, O_RDONLY | O_DIRECTORY);
  if (fd < 0) {
    perror("open dir");
    return 2;
  }

  // The first block starts at 0: that is basep, not where the read ended.
  uint8_t buf[4096] = {}, buf2[4096] = {};
  int64_t base = -1;
  int e = 0;
  int64_t n = getdents(fd, buf, sizeof buf, &base, &e);
  check(n > 0, "the first block is not empty");
  check(e == 0, "the first block has no error");
  check(base == 0, "basep of the first block is 0");

  // Every record is Darwin's dirent: 8-aligned, long enough for its name, the name
  // terminated, and for the files the inode the file system has.
  bool names_seen[3] = {};
  bool records_ok = true;
  for (int64_t i = 0; i < n;) {
    Entry en = entry(buf + i);
    if (en.reclen == 0 || en.reclen % 8 || en.reclen < 22 + en.namlen ||
        en.namlen != strlen(en.name) || i + en.reclen > n) {
      records_ok = false;
      break;
    }
    for (int k = 0; k < 3; ++k) {
      if (!strcmp(en.name, names[k])) {
        char p[600];
        snprintf(p, sizeof p, "%s/%s", root, names[k]);
        struct stat st;
        if (stat(p, &st) != 0 || st.st_ino != en.ino) records_ok = false;
        names_seen[k] = true;
      }
    }
    i += en.reclen;
  }
  check(records_ok, "the records are Darwin's dirent");
  check(names_seen[0] && names_seen[1] && names_seen[2], "the files are in the block");

  // Seeking back to basep re-reads the same block - what libc's telldir does. With
  // the offset after the read, the second read started past the block and was empty.
  check(lseek(fd, base, SEEK_SET) == base, "seek to basep");
  int64_t base2 = -1;
  int64_t n2 = getdents(fd, buf2, sizeof buf2, &base2, &e);
  check(n2 == n, "the block from basep has the same size");
  check(n2 == n && memcmp(buf, buf2, static_cast<size_t>(n)) == 0,
        "the block from basep is the same");
  check(base2 == base, "the block from basep starts at basep");

  // The entries are read back the way the kernel reads them for openbyid_np: the same
  // records, one at a time, and the folder's own "." and ".." recognized as such. The
  // block has to be a complete one: a file system may answer the folder's own entries
  // first, so a later block does not hold them, and what is checked here is the whole
  // first block, before buf2 is read into again.
  {
    size_t at = 0;
    bsd_fd::Listed e;
    int seen = 0;
    bool dot = false, dotdot = false;
    bool names_ok[3] = {};
    bool bounded = true;
    while (bsd_fd::listed_at(buf2, static_cast<size_t>(n2), &at, &e)) {
      ++seen;
      // The name is the record's own: its length is the record's, not the block's.
      if (e.namlen == 0 || e.namlen >= 255) bounded = false;
      if (bsd_fd::listed_is_dot(e)) {
        // "." and ".." are the folder's own entries, and the lengths say which is which.
        if (e.namlen == 1) dot = true;
        else if (e.namlen == 2) dotdot = true;
        continue;
      }
      for (int k = 0; k < 3; ++k)
        if (e.namlen == strlen(names[k]) && !memcmp(e.name, names[k], e.namlen)) names_ok[k] = true;
    }
    check(seen == 5, "every record of a block is walked");
    check(dot && dotdot, "the folder's own entries are the ones listed_is_dot names");
    check(names_ok[0] && names_ok[1] && names_ok[2], "a name is the record's own, whatever its order");
    check(bounded, "a name is bounded by its record");
    size_t bad = static_cast<size_t>(n2) - 1;
    bsd_fd::Listed junk;
    check(!bsd_fd::listed_at(buf2, static_cast<size_t>(n2), &bad, &junk),
          "a record past the block's end is not read");
  }

  // A block cut short by the buffer: basep still marks its start, and the next block
  // starts where this one stopped.
  check(lseek(fd, 0, SEEK_SET) == 0, "rewind");
  uint8_t small[64] = {};
  int64_t sbase = -1;
  int64_t sn = getdents(fd, small, sizeof small, &sbase, &e);
  check(sn > 0 && sn <= static_cast<int64_t>(sizeof small), "a short block fits the buffer");
  check(sbase == 0, "basep of the short block is 0");
  off_t after = lseek(fd, 0, SEEK_CUR);
  check(after > 0, "the short block moved the offset");
  int64_t nbase = -1;
  int64_t nn = getdents(fd, buf, sizeof buf, &nbase, &e);
  check(nn > 0, "the next block is not empty");
  check(nbase == after, "the next block starts where the short one ended");
  check(lseek(fd, nbase, SEEK_SET) == nbase, "seek to the next block");
  int64_t rbase = -1;
  int64_t rn = getdents(fd, buf2, sizeof buf2, &rbase, &e);
  check(rn == nn && rn > 0 && memcmp(buf, buf2, static_cast<size_t>(rn)) == 0,
        "the next block is at its basep");

  // A closed descriptor is EBADF, and basep is not written.
  int64_t badbase = -1;
  int64_t bad = getdents(-1, buf, sizeof buf, &badbase, &e);
  check(bad == -1 && e == darwin::EBADF_, "a bad descriptor is EBADF");
  check(badbase == -1, "basep is not written on error");

  // A caller buffer smaller than the next Darwin dirent (for example cap=24 when the next
  // 4-char filename fits in a 24-byte Linux dirent64 but needs a 32-byte Darwin dirent)
  // must return EINVAL without losing the directory position, rather than fake EOF (0).
  {
    char short_dir[512];
    snprintf(short_dir, sizeof short_dir, "%s/shortbuf.XXXXXX", tmp);
    if (!mkdtemp(short_dir)) {
      perror("mkdtemp short_dir");
      return 2;
    }
    char dp[600];
    snprintf(dp, sizeof dp, "%s/dddd", short_dir);
    int f = open(dp, O_CREAT | O_WRONLY, 0644);
    if (f < 0) {
      perror("open dddd");
      return 2;
    }
    close(f);
    int dfd = open(short_dir, O_RDONLY | O_DIRECTORY);
    if (dfd < 0) {
      perror("open short_dir");
      return 2;
    }
    uint8_t tiny[24] = {};
    int64_t tb = -1;
    int te = 0;
    int64_t tn = 0;
    off_t before_fail = 0;
    for (int step = 0; step < 16; ++step) {
      before_fail = lseek(dfd, 0, SEEK_CUR);
      tn = getdents(dfd, tiny, sizeof tiny, &tb, &te);
      if (tn <= 0) break;
    }
    check(tn == -1 && te == darwin::EINVAL_ && tb == -1,
          "buffer smaller than next Darwin dirent returns EINVAL instead of EOF");
    check(lseek(dfd, 0, SEEK_CUR) == before_fail,
          "failing short-buffer getdirentries64 preserves directory offset");
    bool saw_dddd = false;
    while (true) {
      int64_t rb = -1;
      int re = 0;
      int64_t rn = getdents(dfd, buf, sizeof buf, &rb, &re);
      check(rn >= 0 && re == 0, "subsequent full-buffer read after EINVAL succeeds");
      if (rn <= 0) break;
      for (int64_t k = 0; k < rn;) {
        Entry en = entry(buf + k);
        if (!strcmp(en.name, "dddd")) saw_dddd = true;
        k += en.reclen;
      }
    }
    check(saw_dddd, "entry skipped by short buffer is still read afterwards");

    // Trailing alignment padding bytes after NUL in every Darwin dirent are zeroed.
    check(lseek(dfd, 0, SEEK_SET) == 0, "rewind short_dir");
    memset(buf, 0xaa, sizeof buf);
    int64_t pb = -1;
    int pe = 0;
    int64_t pn = getdents(dfd, buf, sizeof buf, &pb, &pe);
    bool pad_zero = pn > 0 && pe == 0;
    for (int64_t k = 0; k < pn && pad_zero;) {
      Entry en = entry(buf + k);
      for (uint16_t z = static_cast<uint16_t>(21 + en.namlen + 1); z < en.reclen; ++z) {
        if (buf[k + z] != 0) pad_zero = false;
      }
      k += en.reclen;
    }
    check(pad_zero, "trailing alignment padding bytes in packed dirents are zeroed");

    close(dfd);
    unlink(dp);
    rmdir(short_dir);
  }

  // Container hard-link fallback entries look like DT_REG with the backing inode,
  // ordinary guest symlinks stay DT_LNK, and .idroid-links is hidden from the root.
  {
    char croot[600];
    snprintf(croot, sizeof croot, "%s/croot", root);
    mkdir(croot, 0755);
    path::set_root(croot);
    auto mk = [&](const char* rel) {
      char d[1024];
      snprintf(d, sizeof d, "%s%s", croot, rel);
      mkdir(d, 0755);
    };
    mk("/private");
    mk("/private/var");
    mk("/private/var/mobile");
    mk("/private/var/mobile/Containers");
    mk("/private/var/mobile/Containers/Data");
    mk("/private/var/mobile/Containers/Data/Application");
    mk("/private/var/mobile/Containers/Data/Application/APP");

    char appdir[1024], src[1200], dst[1200], gsym[1200], forged[1200];
    snprintf(appdir, sizeof appdir, "%s/private/var/mobile/Containers/Data/Application/APP", croot);
    snprintf(src, sizeof src, "%s/a.jpg", appdir);
    snprintf(dst, sizeof dst, "%s/b.jpg", appdir);
    snprintf(gsym, sizeof gsym, "%s/link.jpg", appdir);
    snprintf(forged, sizeof forged, "%s/forged.jpg", appdir);
    int f = open(src, O_CREAT | O_WRONLY | O_TRUNC, 0600);
    if (f >= 0) {
      (void)write(f, "img", 3);
      close(f);
    }
    struct stat orig{};
    check(lstat(src, &orig) == 0, "container dirent test file created");
    check(path::link_fallback(src, dst, EACCES) == 0, "container link_fallback succeeds");
    check(symlink("a.jpg", gsym) == 0, "container guest symlink created");
    char body[path::kMax] = {};
    check(path::hardlink_alias(src, body) && symlink(body + path::root_len(), forged) == 0,
          "container forged symlink created");

    int cfd = open(appdir, O_RDONLY | O_DIRECTORY);
    check(cfd >= 0, "open container root");
    bool saw_a = false, saw_b = false, saw_sym = false, saw_forged = false, saw_hidden = false;
    uint64_t ino_a = 0, ino_b = 0;
    uint8_t type_a = 0, type_b = 0, type_sym = 0, type_forged = 0;
    while (cfd >= 0) {
      int64_t cb = -1;
      int ce = 0;
      int64_t cn = getdents(cfd, buf, sizeof buf, &cb, &ce);
      check(cn >= 0 && ce == 0, "read container dirents");
      if (cn <= 0) break;
      for (int64_t k = 0; k < cn;) {
        Entry en = entry(buf + k);
        if (!strcmp(en.name, "a.jpg")) { saw_a = true; ino_a = en.ino; type_a = en.type; }
        else if (!strcmp(en.name, "b.jpg")) { saw_b = true; ino_b = en.ino; type_b = en.type; }
        else if (!strcmp(en.name, "link.jpg")) { saw_sym = true; type_sym = en.type; }
        else if (!strcmp(en.name, "forged.jpg")) { saw_forged = true; type_forged = en.type; }
        else if (!strcmp(en.name, ".idroid-links")) { saw_hidden = true; }
        k += en.reclen;
      }
    }
    if (cfd >= 0) close(cfd);
    check(!saw_hidden, ".idroid-links is hidden in container root getdirentries64");
    check(saw_a && saw_b && type_a == DT_REG && type_b == DT_REG,
          "container hard-link aliases report DT_REG");
    check(ino_a == static_cast<uint64_t>(orig.st_ino) && ino_b == static_cast<uint64_t>(orig.st_ino),
          "container hard-link aliases share the backing inode in getdirentries64");
    check(saw_sym && type_sym == DT_LNK, "ordinary guest symlink stays DT_LNK");
    check(saw_forged && type_forged == DT_LNK, "forged guest symlink to .idroid-links stays DT_LNK");

    unlink(forged);
    unlink(gsym);
    check(path::unlink_file(src) == 0 && path::unlink_file(dst) == 0, "cleanup container aliases");
    char lockf[1024];
    snprintf(lockf, sizeof lockf, "%s/hardlinks.lock", path::shm_dir());
    unlink(lockf);
    rmdir(path::shm_dir());
    for (const char* rel : {
             "/private/var/mobile/Containers/Data/Application/APP",
             "/private/var/mobile/Containers/Data/Application",
             "/private/var/mobile/Containers/Data",
             "/private/var/mobile/Containers",
             "/private/var/mobile",
             "/private/var",
             "/private",
             "",
         }) {
      char d[1024];
      snprintf(d, sizeof d, "%s%s", croot, rel);
      rmdir(d);
    }
  }

  // Clean up.
  close(fd);
  for (const char* name : names) {
    char p[600];
    snprintf(p, sizeof p, "%s/%s", root, name);
    unlink(p);
  }
  download_snapshot(root);
  check(rmdir(root) == 0, "cleanup fdtest root");

  if (failures) {
    fprintf(stderr, "fdtest: %d failed\n", failures);
    return 1;
  }
  printf("fdtest: all ok\n");
  return 0;
}
