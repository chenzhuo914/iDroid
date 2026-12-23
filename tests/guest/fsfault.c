// SPDX-License-Identifier: GPL-3.0-or-later

// Filesystem, poll/select, and advisory-lock calls in kernel/bsd_fs.cpp and kernel/bsd_lock.cpp
// given unmapped (PROT_NONE) or read-only (PROT_READ) guest pointers answer EFAULT, as XNU's
// copyin/copyout do, without faulting the kernel. Valid pointers keep their normal behavior.
#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/attr.h>
#include <sys/mman.h>
#include <sys/mount.h>
#include <sys/select.h>
#include <sys/time.h>
#include <unistd.h>

// Origin of these BSD system call numbers: kernel/gen/trap_names.inc (generated from
// XNU's system call table by tools/gen_trap_names.py). Calling them via syscall(2) avoids
// libc wrappers standing between the invalid pointer and the kernel's EFAULT.
#define BSD_chdir 12
#define BSD_chmod 15
#define BSD_chown 16
#define BSD_getlogin 49
#define BSD_symlink 57
#define BSD_fcntl 92
#define BSD_select 93
#define BSD_mkfifo 132
#define BSD_rmdir 137
#define BSD_utimes 138
#define BSD_futimes 139
#define BSD_unmount 159
#define BSD_mount 167
#define BSD_truncate 200
#define BSD_getattrlist 220
#define BSD_fgetattrlist 228
#define BSD_poll 230
#define BSD_getxattr 234
#define BSD_fgetxattr 235
#define BSD_setxattr 236
#define BSD_fsetxattr 237
#define BSD_removexattr 238
#define BSD_fremovexattr 239
#define BSD_shm_open 266
#define BSD_shm_unlink 267
#define BSD_sem_open 268
#define BSD_sem_unlink 270
#define BSD_statfs64 345
#define BSD_fstatfs64 346
#define BSD_getfsstat64 347
#define BSD___pthread_chdir 348
#define BSD_lchown 364
#define BSD_pselect 394
#define BSD_fchmodat 467
#define BSD_fchownat 468
#define BSD_symlinkat 474
#define BSD_getattrlistat 476

#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
static long bsd(int number, long a, long b, long c, long d, long e, long f) {
  return syscall(number, a, b, c, d, e, f);
}
#pragma clang diagnostic pop

static void check_statfs(void* bad, void* ro) {
  struct statfs sfs;
  assert(bsd(BSD_statfs64, (long)"/", (long)&sfs, 0, 0, 0, 0) == 0);
  errno = 0;
  assert(bsd(BSD_statfs64, (long)"/", (long)bad, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_statfs64, (long)"/", (long)ro, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_statfs64, (long)bad, 0, 0, 0, 0, 0) == -1 && errno == EFAULT);

  int fd = open("/", O_RDONLY);
  assert(fd >= 0);
  assert(bsd(BSD_fstatfs64, fd, (long)&sfs, 0, 0, 0, 0) == 0);
  errno = 0;
  assert(bsd(BSD_fstatfs64, fd, (long)bad, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_fstatfs64, fd, (long)ro, 0, 0, 0, 0) == -1 && errno == EFAULT);
  close(fd);

  long n = bsd(BSD_getfsstat64, 0, 0, MNT_NOWAIT, 0, 0, 0);
  assert(n > 0);
  assert(bsd(BSD_getfsstat64, (long)&sfs, sizeof sfs, MNT_NOWAIT, 0, 0, 0) == 1);
  errno = 0;
  assert(bsd(BSD_getfsstat64, (long)bad, sizeof sfs, MNT_NOWAIT, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_getfsstat64, (long)ro, sizeof sfs, MNT_NOWAIT, 0, 0, 0) == -1 && errno == EFAULT);
}

static void check_utimes_and_locks(void* bad, void* ro) {
  char path[] = "/tmp/idroid-fsfault-XXXXXX";
  int fd = mkstemp(path);
  assert(fd >= 0);

  struct timeval tv[2] = {{1700000000, 0}, {1700000000, 0}};
  assert(bsd(BSD_utimes, (long)path, (long)tv, 0, 0, 0, 0) == 0);
  errno = 0;
  assert(bsd(BSD_utimes, (long)path, (long)bad, 0, 0, 0, 0) == -1 && errno == EFAULT);

  assert(bsd(BSD_futimes, fd, (long)tv, 0, 0, 0, 0) == 0);
  errno = 0;
  assert(bsd(BSD_futimes, fd, (long)bad, 0, 0, 0, 0) == -1 && errno == EFAULT);

  struct flock fl;
  memset(&fl, 0, sizeof fl);
  fl.l_type = F_WRLCK;
  fl.l_whence = SEEK_SET;
  assert(bsd(BSD_fcntl, fd, F_GETLK, (long)&fl, 0, 0, 0) == 0);
  errno = 0;
  assert(bsd(BSD_fcntl, fd, F_GETLK, (long)bad, 0, 0, 0) == -1 && errno == EFAULT);
  // Seed a valid flock into a page before making it read-only so F_GETLK passes
  // l_type validation and exercises the EFAULT path on copyout.
  void* ro_fl = mmap(NULL, (size_t)getpagesize(), PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
  assert(ro_fl != MAP_FAILED);
  memcpy(ro_fl, &fl, sizeof fl);
  assert(mprotect(ro_fl, (size_t)getpagesize(), PROT_READ) == 0);
  errno = 0;
  assert(bsd(BSD_fcntl, fd, F_GETLK, (long)ro_fl, 0, 0, 0) == -1 && errno == EFAULT);
  assert(munmap(ro_fl, (size_t)getpagesize()) == 0);
  (void)ro;
  errno = 0;
  assert(bsd(BSD_fcntl, fd, F_SETLK, (long)bad, 0, 0, 0) == -1 && errno == EFAULT);

  close(fd);
  unlink(path);
}

static void check_poll_and_select(void* bad, void* ro) {
  assert(bsd(BSD_poll, 0, 0, 0, 0, 0, 0) == 0);

  int pfd[2];
  assert(pipe(pfd) == 0);

  struct pollfd p = {pfd[1], POLLOUT, 0};
  assert(bsd(BSD_poll, (long)&p, 1, 0, 0, 0, 0) == 1);
  errno = 0;
  assert(bsd(BSD_poll, (long)bad, 1, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_poll, (long)ro, 1, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_poll, 0, 1, 0, 0, 0, 0) == -1 && errno == EFAULT);

  fd_set rfds;
  FD_ZERO(&rfds);
  FD_SET(pfd[0], &rfds);
  struct timeval tv = {0, 0};
  assert(bsd(BSD_select, pfd[0] + 1, (long)&rfds, 0, 0, (long)&tv, 0) == 0);
  errno = 0;
  assert(bsd(BSD_select, pfd[0] + 1, (long)bad, 0, 0, (long)&tv, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_select, pfd[0] + 1, (long)ro, 0, 0, (long)&tv, 0) == -1 && errno == EFAULT);
  FD_ZERO(&rfds);
  FD_SET(pfd[0], &rfds);
  errno = 0;
  assert(bsd(BSD_select, pfd[0] + 1, (long)&rfds, 0, 0, (long)bad, 0) == -1 && errno == EFAULT);

  struct timespec ts = {0, 0};
  FD_ZERO(&rfds);
  FD_SET(pfd[0], &rfds);
  assert(bsd(BSD_pselect, pfd[0] + 1, (long)&rfds, 0, 0, (long)&ts, 0) == 0);
  errno = 0;
  assert(bsd(BSD_pselect, pfd[0] + 1, (long)bad, 0, 0, (long)&ts, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_pselect, pfd[0] + 1, (long)ro, 0, 0, (long)&ts, 0) == -1 && errno == EFAULT);
  FD_ZERO(&rfds);
  FD_SET(pfd[0], &rfds);
  errno = 0;
  assert(bsd(BSD_pselect, pfd[0] + 1, (long)&rfds, 0, 0, (long)bad, 0) == -1 && errno == EFAULT);

  close(pfd[0]);
  close(pfd[1]);
}

static void check_getlogin(void* bad, void* ro) {
  char name[64] = {0};
  assert(bsd(BSD_getlogin, (long)name, sizeof name, 0, 0, 0, 0) == 0);
  assert(name[0] != '\0');
  errno = 0;
  assert(bsd(BSD_getlogin, (long)bad, 32, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_getlogin, (long)ro, 32, 0, 0, 0, 0) == -1 && errno == EFAULT);
}

static void check_getattrlistbulk_partial(void) {
  char dir[] = "/tmp/idroid-fsfault-dir-XXXXXX";
  assert(mkdtemp(dir) != NULL);
  for (int i = 0; i < 6; ++i) {
    char p[256];
    snprintf(p, sizeof p, "%s/file_%02d_longname", dir, i);
    int f = open(p, O_CREAT | O_RDWR, 0600);
    assert(f >= 0);
    close(f);
  }
  size_t page = (size_t)getpagesize();
  char* mem = mmap(NULL, 2 * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
  assert(mem != MAP_FAILED);
  assert(mprotect(mem + page, page, PROT_NONE) == 0);
  int dfd = open(dir, O_RDONLY);
  assert(dfd >= 0);
  struct attrlist al;
  memset(&al, 0, sizeof al);
  al.bitmapcount = ATTR_BIT_MAP_COUNT;
  al.commonattr = ATTR_CMN_RETURNED_ATTRS | ATTR_CMN_NAME;

  char* buf = mem + page - 80;
  errno = 0;
  int r1 = getattrlistbulk(dfd, &al, buf, 4096, 0);
  assert(r1 >= 1 && r1 < 6);
  char okbuf[4096];
  int r2 = getattrlistbulk(dfd, &al, okbuf, sizeof okbuf, 0);
  assert(r1 + r2 == 6);

  close(dfd);
  munmap(mem, 2 * page);
  for (int i = 0; i < 6; ++i) {
    char p[256];
    snprintf(p, sizeof p, "%s/file_%02d_longname", dir, i);
    unlink(p);
  }
  rmdir(dir);
}

static void check_getattrlist(void* bad, void* ro) {
  char path[] = "/tmp/idroid-fsfault-attr-XXXXXX";
  int fd = mkstemp(path);
  assert(fd >= 0);

  struct attrlist al;
  memset(&al, 0, sizeof al);
  al.bitmapcount = ATTR_BIT_MAP_COUNT;
  al.commonattr = ATTR_CMN_NAME | ATTR_CMN_OBJTYPE;

  uint8_t out[256];
  uint32_t total = 0;
  assert(bsd(BSD_getattrlist, (long)path, (long)&al, (long)out, sizeof out, 0, 0) == 0);
  memcpy(&total, out, 4);
  assert(total > 4 && total <= sizeof out);

  // Fullsize query with a 4-byte output buffer works on writable memory and faults on RO.
  uint32_t needed = 0;
  assert(bsd(BSD_getattrlist, (long)path, (long)&al, (long)&needed, sizeof needed, FSOPT_REPORT_FULLSIZE, 0) == 0);
  assert(needed == total);
  errno = 0;
  assert(bsd(BSD_getattrlist, (long)path, (long)&al, (long)ro, 4, FSOPT_REPORT_FULLSIZE, 0) == -1 && errno == EFAULT);

  errno = 0;
  assert(bsd(BSD_getattrlist, (long)bad, (long)&al, (long)out, sizeof out, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_getattrlist, (long)path, (long)bad, (long)out, sizeof out, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_getattrlist, (long)path, (long)&al, (long)bad, sizeof out, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_getattrlist, (long)path, (long)&al, (long)ro, sizeof out, 0, 0) == -1 && errno == EFAULT);

  assert(bsd(BSD_fgetattrlist, fd, (long)&al, (long)out, sizeof out, 0, 0) == 0);
  errno = 0;
  assert(bsd(BSD_fgetattrlist, fd, (long)bad, (long)out, sizeof out, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_fgetattrlist, fd, (long)&al, (long)bad, sizeof out, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_fgetattrlist, fd, (long)&al, (long)ro, sizeof out, 0, 0) == -1 && errno == EFAULT);

  assert(bsd(BSD_getattrlistat, AT_FDCWD, (long)path, (long)&al, (long)out, sizeof out, 0) == 0);
  errno = 0;
  assert(bsd(BSD_getattrlistat, AT_FDCWD, (long)bad, (long)&al, (long)out, sizeof out, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_getattrlistat, AT_FDCWD, (long)path, (long)&al, (long)bad, sizeof out, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_getattrlistat, AT_FDCWD, (long)path, (long)&al, (long)ro, sizeof out, 0) == -1 && errno == EFAULT);

  // Page-boundary checks: a valid path ending right before PROT_NONE succeeds, an
  // unterminated path crossing into PROT_NONE faults, and an output buffer crossing into
  // PROT_NONE faults without crashing ikernel.
  size_t page = (size_t)getpagesize();
  char* mem = mmap(NULL, 2 * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
  assert(mem != MAP_FAILED);
  assert(mprotect(mem + page, page, PROT_NONE) == 0);
  size_t plen = strlen(path) + 1;
  char* edge_path = mem + page - plen;
  memcpy(edge_path, path, plen);
  assert(bsd(BSD_getattrlist, (long)edge_path, (long)&al, (long)out, sizeof out, 0, 0) == 0);
  assert(bsd(BSD_chmod, (long)edge_path, 0600, 0, 0, 0, 0) == 0);

  char* unterminated = mem + page - 4;
  memcpy(unterminated, "/tmp", 4);
  errno = 0;
  assert(bsd(BSD_getattrlist, (long)unterminated, (long)&al, (long)out, sizeof out, 0, 0) == -1 && errno == EFAULT);

  errno = 0;
  assert(bsd(BSD_getattrlist, (long)path, (long)&al, (long)(mem + page - 8), sizeof out, 0, 0) == -1 &&
         errno == EFAULT);

  assert(munmap(mem, 2 * page) == 0);
  close(fd);
  unlink(path);
}

static void check_xattr(void* bad, void* ro) {
  char path[] = "/tmp/idroid-fsfault-xattr-XXXXXX";
  int fd = mkstemp(path);
  assert(fd >= 0);

  const char* name = "org.idroid.fsfault";
  const char payload[4] = {'t', 'e', 's', 't'};
  char buf[16] = {0};

  assert(bsd(BSD_setxattr, (long)path, (long)name, (long)payload, sizeof payload, 0, 0) == 0);
  assert(bsd(BSD_getxattr, (long)path, (long)name, (long)buf, sizeof buf, 0, 0) == (long)sizeof payload);
  assert(memcmp(buf, payload, sizeof payload) == 0);
  memset(buf, 0, sizeof buf);
  assert(bsd(BSD_fgetxattr, fd, (long)name, (long)buf, sizeof buf, 0, 0) == (long)sizeof payload);
  assert(memcmp(buf, payload, sizeof payload) == 0);

  errno = 0;
  assert(bsd(BSD_getxattr, (long)bad, (long)name, (long)buf, sizeof buf, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_getxattr, (long)path, (long)bad, (long)buf, sizeof buf, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_getxattr, (long)path, (long)name, (long)bad, sizeof buf, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_getxattr, (long)path, (long)name, (long)ro, sizeof buf, 0, 0) == -1 && errno == EFAULT);

  errno = 0;
  assert(bsd(BSD_fgetxattr, fd, (long)bad, (long)buf, sizeof buf, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_fgetxattr, fd, (long)name, (long)bad, sizeof buf, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_fgetxattr, fd, (long)name, (long)ro, sizeof buf, 0, 0) == -1 && errno == EFAULT);

  errno = 0;
  assert(bsd(BSD_setxattr, (long)bad, (long)name, (long)payload, sizeof payload, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_setxattr, (long)path, (long)bad, (long)payload, sizeof payload, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_setxattr, (long)path, (long)name, (long)bad, sizeof payload, 0, 0) == -1 && errno == EFAULT);

  errno = 0;
  assert(bsd(BSD_fsetxattr, fd, (long)bad, (long)payload, sizeof payload, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_fsetxattr, fd, (long)name, (long)bad, sizeof payload, 0, 0) == -1 && errno == EFAULT);

  errno = 0;
  assert(bsd(BSD_removexattr, (long)bad, (long)name, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_removexattr, (long)path, (long)bad, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_fremovexattr, fd, (long)bad, 0, 0, 0, 0) == -1 && errno == EFAULT);

  assert(bsd(BSD_removexattr, (long)path, (long)name, 0, 0, 0, 0) == 0);
  close(fd);
  unlink(path);
}

static void check_path_faults(void* bad) {
  errno = 0;
  assert(bsd(BSD_chmod, (long)bad, 0600, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_fchmodat, AT_FDCWD, (long)bad, 0600, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_chown, (long)bad, -1, -1, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_lchown, (long)bad, -1, -1, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_fchownat, AT_FDCWD, (long)bad, -1, -1, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_utimes, (long)bad, 0, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_truncate, (long)bad, 0, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_rmdir, (long)bad, 0, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_symlink, (long)bad, (long)"/tmp/idroid-fsfault-nosym", 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_symlink, (long)"/tmp", (long)bad, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_symlinkat, (long)bad, AT_FDCWD, (long)"/tmp/idroid-fsfault-nosym", 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_symlinkat, (long)"/tmp", AT_FDCWD, (long)bad, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_chdir, (long)bad, 0, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD___pthread_chdir, (long)bad, 0, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_mkfifo, (long)bad, 0600, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_shm_open, (long)bad, O_RDONLY, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_shm_unlink, (long)bad, 0, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_sem_open, (long)bad, 0, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_sem_unlink, (long)bad, 0, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_mount, (long)bad, (long)"/tmp", 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_mount, (long)"apfs", (long)bad, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_unmount, (long)bad, 0, 0, 0, 0, 0) == -1 && errno == EFAULT);
}

int main(void) {
  size_t page = (size_t)getpagesize();
  void* bad = mmap(NULL, page, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0);
  void* ro = mmap(NULL, page, PROT_READ, MAP_PRIVATE | MAP_ANON, -1, 0);
  assert(bad != MAP_FAILED && ro != MAP_FAILED);

  check_statfs(bad, ro);
  check_utimes_and_locks(bad, ro);
  check_poll_and_select(bad, ro);
  check_getlogin(bad, ro);
  check_getattrlistbulk_partial();
  check_getattrlist(bad, ro);
  check_xattr(bad, ro);
  check_path_faults(bad);

  assert(munmap(bad, page) == 0);
  assert(munmap(ro, page) == 0);
  puts("done");
}
