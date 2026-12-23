// SPDX-License-Identifier: GPL-3.0-or-later

// BSD calls in kernel/bsd.cpp given unmapped (PROT_NONE) or read-only (PROT_READ) guest
// pointers answer EFAULT, as XNU's copyin/copyout do, without faulting the kernel or
// mutating descriptor flags. Valid pointers continue to return their normal results.
#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/mount.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <termios.h>
#include <unistd.h>

// Origin of these BSD system call numbers: kernel/gen/trap_names.inc (generated from
// XNU's system call table by tools/gen_trap_names.py). Calling them via syscall(2) avoids
// libc wrappers standing between the invalid pointer and the kernel's EFAULT.
#define BSD_open 5
#define BSD_access 33
#define BSD_ioctl 54
#define BSD_readlink 58
#define BSD_fcntl 92
#define BSD_gettimeofday 116
#define BSD_readv 120
#define BSD_getrlimit 194
#define BSD_setrlimit 195
#define BSD_access_extended 284
#define BSD_shared_region_check_np 294
#define BSD_stat64 338
#define BSD_fstat64 339
#define BSD_lstat64 340
#define BSD_stat64_extended 341
#define BSD_fstat64_extended 343
#define BSD_getdirentries64 344
#define BSD_mac_syscall 381
#define BSD_fsgetpath 427
#define BSD_change_fdguard_np 444
#define BSD_openat 463
#define BSD_faccessat 466
#define BSD_fstatat64 470
#define BSD_readlinkat 473
#define BSD_openbyid_np 479
#define BSD_ulock_wait 515
#define BSD_preadv 540

#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
static long bsd(int number, long a, long b, long c, long d, long e, long f) {
  return syscall(number, a, b, c, d, e, f);
}
#pragma clang diagnostic pop

struct accessx_desc {
  uint32_t name_offset;
  int32_t flags;
  uint32_t pad[2];
};

static void check_gettimeofday(void* bad, void* ro) {
  struct timeval tv;
  uint64_t mach_time = 0;
  assert(bsd(BSD_gettimeofday, (long)&tv, 0, (long)&mach_time, 0, 0, 0) == 0);
  errno = 0;
  assert(bsd(BSD_gettimeofday, (long)bad, 0, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_gettimeofday, (long)ro, 0, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_gettimeofday, (long)&tv, 0, (long)bad, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_gettimeofday, (long)&tv, 0, (long)ro, 0, 0, 0) == -1 && errno == EFAULT);
}

static void check_rlimit(void* bad, void* ro) {
  struct rlimit rl;
  assert(bsd(BSD_getrlimit, RLIMIT_NOFILE, (long)&rl, 0, 0, 0, 0) == 0);
  errno = 0;
  assert(bsd(BSD_getrlimit, RLIMIT_NOFILE, (long)bad, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_getrlimit, RLIMIT_NOFILE, (long)ro, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_getrlimit, RLIMIT_NOFILE, 0, 0, 0, 0, 0) == -1 && errno == EFAULT);

  errno = 0;
  assert(bsd(BSD_setrlimit, RLIMIT_NOFILE, (long)bad, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_setrlimit, RLIMIT_NOFILE, 0, 0, 0, 0, 0) == -1 && errno == EFAULT);
  assert(bsd(BSD_setrlimit, RLIMIT_NOFILE, (long)&rl, 0, 0, 0, 0) == 0);
}

static void check_pipe_and_pty_ioctls(void* bad, void* ro) {
  int pfd[2];
  assert(pipe(pfd) == 0);

  int on = 1;
  assert(bsd(BSD_ioctl, pfd[0], (long)FIONBIO, (long)&on, 0, 0, 0) == 0);
  errno = 0;
  assert(bsd(BSD_ioctl, pfd[0], (long)FIONBIO, (long)bad, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_ioctl, pfd[0], (long)FIONBIO, 0, 0, 0, 0) == -1 && errno == EFAULT);

  int avail = -1;
  assert(bsd(BSD_ioctl, pfd[0], (long)FIONREAD, (long)&avail, 0, 0, 0) == 0 && avail == 0);
  errno = 0;
  assert(bsd(BSD_ioctl, pfd[0], (long)FIONREAD, (long)bad, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_ioctl, pfd[0], (long)FIONREAD, (long)ro, 0, 0, 0) == -1 && errno == EFAULT);

  close(pfd[0]);
  close(pfd[1]);

  int master = posix_openpt(O_RDWR | O_NOCTTY);
  assert(master >= 0);
  assert(grantpt(master) == 0);
  assert(unlockpt(master) == 0);

  char pty[128] = {0};
  assert(bsd(BSD_ioctl, master, (long)TIOCPTYGNAME, (long)pty, 0, 0, 0) == 0);
  assert(strncmp(pty, "/dev/ttys", 9) == 0);
  errno = 0;
  assert(bsd(BSD_ioctl, master, (long)TIOCPTYGNAME, (long)bad, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_ioctl, master, (long)TIOCPTYGNAME, (long)ro, 0, 0, 0) == -1 && errno == EFAULT);

  int slave = open(pty, O_RDWR | O_NOCTTY);
  assert(slave >= 0);

  struct termios t;
  assert(bsd(BSD_ioctl, slave, (long)TIOCGETA, (long)&t, 0, 0, 0) == 0);
  errno = 0;
  assert(bsd(BSD_ioctl, slave, (long)TIOCGETA, (long)bad, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_ioctl, slave, (long)TIOCGETA, (long)ro, 0, 0, 0) == -1 && errno == EFAULT);

  struct winsize ws;
  assert(bsd(BSD_ioctl, slave, (long)TIOCGWINSZ, (long)&ws, 0, 0, 0) == 0);
  errno = 0;
  assert(bsd(BSD_ioctl, slave, (long)TIOCGWINSZ, (long)bad, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_ioctl, slave, (long)TIOCGWINSZ, (long)ro, 0, 0, 0) == -1 && errno == EFAULT);
  ws.ws_row = 24;
  ws.ws_col = 80;
  assert(bsd(BSD_ioctl, slave, (long)TIOCSWINSZ, (long)&ws, 0, 0, 0) == 0);
  errno = 0;
  assert(bsd(BSD_ioctl, slave, (long)TIOCSWINSZ, (long)bad, 0, 0, 0) == -1 && errno == EFAULT);

  close(slave);
  /* XNU copies in IOC_IN (TIOCSWINSZ) before fd lookup, returning EFAULT;
     IOC_OUT (TIOCGWINSZ) and valid TIOCSWINSZ return EBADF. */
  errno = 0;
  assert(bsd(BSD_ioctl, slave, (long)TIOCSWINSZ, (long)bad, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_ioctl, slave, (long)TIOCGWINSZ, (long)bad, 0, 0, 0) == -1 && errno == EBADF);
  errno = 0;
  assert(bsd(BSD_ioctl, slave, (long)TIOCSWINSZ, (long)&ws, 0, 0, 0) == -1 && errno == EBADF);
  close(master);
}

static void check_stat_extended(void* bad, void* ro) {
  struct stat st;
  uint8_t xsec[1024] = {0};
  size_t xsec_size = sizeof xsec;
  assert(bsd(BSD_stat64_extended, (long)"/", (long)&st, (long)xsec, (long)&xsec_size, 0, 0) == 0);
  errno = 0;
  assert(bsd(BSD_stat64_extended, (long)"/", (long)&st, (long)xsec, (long)bad, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_stat64_extended, (long)"/", (long)&st, (long)xsec, (long)ro, 0, 0) == -1 && errno == EFAULT);

  int fd = open("/", O_RDONLY);
  assert(fd >= 0);
  xsec_size = sizeof xsec;
  assert(bsd(BSD_fstat64_extended, fd, (long)&st, (long)xsec, (long)&xsec_size, 0, 0) == 0);
  errno = 0;
  assert(bsd(BSD_fstat64_extended, fd, (long)&st, (long)xsec, (long)bad, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_fstat64_extended, fd, (long)&st, (long)xsec, (long)ro, 0, 0) == -1 && errno == EFAULT);
  close(fd);
}

static void check_shared_region(void* bad, void* ro) {
  uint64_t addr = 0;
  assert(bsd(BSD_shared_region_check_np, (long)&addr, 0, 0, 0, 0, 0) == 0);
  assert(addr != 0);
  errno = 0;
  assert(bsd(BSD_shared_region_check_np, (long)bad, 0, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_shared_region_check_np, (long)ro, 0, 0, 0, 0, 0) == -1 && errno == EFAULT);
}

static void check_access_extended(void* bad, void* ro) {
  uint8_t buf[32] = {0};
  struct accessx_desc desc = {16, F_OK, {0, 0}};
  memcpy(buf, &desc, sizeof desc);
  buf[16] = '/';
  buf[17] = '\0';
  int res = -1;
  assert(bsd(BSD_access_extended, (long)buf, 18, (long)&res, geteuid(), 0, 0) == 0);
  assert(res == 0);

  errno = 0;
  assert(bsd(BSD_access_extended, (long)bad, 18, (long)&res, geteuid(), 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_access_extended, (long)buf, 18, (long)bad, geteuid(), 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_access_extended, (long)buf, 18, (long)ro, geteuid(), 0, 0) == -1 && errno == EFAULT);

  // Out-of-bounds name offset must fail cleanly with EINVAL.
  struct accessx_desc bad_off = {128, F_OK, {0, 0}};
  memcpy(buf, &bad_off, sizeof bad_off);
  errno = 0;
  assert(bsd(BSD_access_extended, (long)buf, 18, (long)&res, geteuid(), 0, 0) == -1 && errno == EINVAL);
}

static void check_change_fdguard(void* bad, void* ro) {
  int pfd[2];
  assert(pipe(pfd) == 0);
  assert(fcntl(pfd[0], F_SETFD, FD_CLOEXEC) == 0);
  int orig = fcntl(pfd[0], F_GETFD);
  assert(orig == FD_CLOEXEC);

  errno = 0;
  assert(bsd(BSD_change_fdguard_np, pfd[0], 0, 0, 0, 0, (long)bad) == -1 && errno == EFAULT);
  assert(fcntl(pfd[0], F_GETFD) == orig);

  errno = 0;
  assert(bsd(BSD_change_fdguard_np, pfd[0], 0, 0, 0, 0, (long)ro) == -1 && errno == EFAULT);
  assert(fcntl(pfd[0], F_GETFD) == orig);

  close(pfd[0]);
  close(pfd[1]);
}

static void check_mac_syscall_amfi(void* bad, void* ro) {
  uint64_t out = 0;
  struct {
    uint64_t in;
    uint64_t out_ptr;
  } args = {0, (uint64_t)&out};
  assert(bsd(BSD_mac_syscall, (long)"AMFI", 90, (long)&args, 0, 0, 0) == 0);

  errno = 0;
  assert(bsd(BSD_mac_syscall, (long)"AMFI", 90, (long)bad, 0, 0, 0) == -1 && errno == EFAULT);

  args.out_ptr = (uint64_t)bad;
  errno = 0;
  assert(bsd(BSD_mac_syscall, (long)"AMFI", 90, (long)&args, 0, 0, 0) == -1 && errno == EFAULT);

  args.out_ptr = (uint64_t)ro;
  errno = 0;
  assert(bsd(BSD_mac_syscall, (long)"AMFI", 90, (long)&args, 0, 0, 0) == -1 && errno == EFAULT);

  // Bad or NULL policy name pointer.
  errno = 0;
  assert(bsd(BSD_mac_syscall, (long)bad, 90, (long)&args, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_mac_syscall, 0, 90, (long)&args, 0, 0, 0) == -1 && errno == EFAULT);

  // Sandbox rootless_set_storage_class (0x105) with bad args struct or bad string pointer.
  errno = 0;
  assert(bsd(BSD_mac_syscall, (long)"Sandbox", 0x105, (long)bad, 0, 0, 0) == -1 && errno == EFAULT);
  uint64_t rl_args[2] = {0, (uint64_t)bad};
  errno = 0;
  assert(bsd(BSD_mac_syscall, (long)"Sandbox", 0x105, (long)rl_args, 0, 0, 0) == -1 && errno == EFAULT);
}

static void check_stat_open_access_readlink(void* bad, void* ro) {
  struct stat st;
  // stat64 / lstat64 / fstat64 / fstatat64
  assert(bsd(BSD_stat64, (long)"/", (long)&st, 0, 0, 0, 0) == 0);
  errno = 0;
  assert(bsd(BSD_stat64, (long)bad, (long)&st, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_stat64, 0, (long)&st, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_stat64, (long)"/", (long)bad, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_stat64, (long)"/", (long)ro, 0, 0, 0, 0) == -1 && errno == EFAULT);

  errno = 0;
  assert(bsd(BSD_lstat64, (long)bad, (long)&st, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_lstat64, (long)"/", (long)bad, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_lstat64, (long)"/", (long)ro, 0, 0, 0, 0) == -1 && errno == EFAULT);

  int fd = open("/", O_RDONLY);
  assert(fd >= 0);
  assert(bsd(BSD_fstat64, fd, (long)&st, 0, 0, 0, 0) == 0);
  errno = 0;
  assert(bsd(BSD_fstat64, fd, (long)bad, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_fstat64, fd, (long)ro, 0, 0, 0, 0) == -1 && errno == EFAULT);

  errno = 0;
  assert(bsd(BSD_fstatat64, AT_FDCWD, (long)bad, (long)&st, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_fstatat64, AT_FDCWD, (long)"/", (long)bad, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_fstatat64, AT_FDCWD, (long)"/", (long)ro, 0, 0, 0) == -1 && errno == EFAULT);
  // AT_FDONLY (0x400) allows NULL path while still checking the output stat buffer.
  assert(bsd(BSD_fstatat64, fd, 0, (long)&st, 0x400, 0, 0) == 0);
  errno = 0;
  assert(bsd(BSD_fstatat64, fd, 0, (long)ro, 0x400, 0, 0) == -1 && errno == EFAULT);

  // open / openat / access / faccessat
  errno = 0;
  assert(bsd(BSD_open, (long)bad, O_RDONLY, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_openat, AT_FDCWD, (long)bad, O_RDONLY, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_access, (long)bad, F_OK, 0, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_faccessat, AT_FDCWD, (long)bad, F_OK, 0, 0, 0) == -1 && errno == EFAULT);
  assert(bsd(BSD_faccessat, AT_FDCWD, (long)"/", F_OK, 0, 0, 0) == 0);

  // readlink / readlinkat
  char sym[128];
  snprintf(sym, sizeof sym, "/tmp/bsdfault-sym-%d", (int)getpid());
  unlink(sym);
  assert(symlink("target-name", sym) == 0);
  char linkbuf[64] = {0};
  long rl = bsd(BSD_readlink, (long)sym, (long)linkbuf, sizeof linkbuf, 0, 0, 0);
  assert(rl == 11 && memcmp(linkbuf, "target-name", 11) == 0);
  errno = 0;
  assert(bsd(BSD_readlink, (long)bad, (long)linkbuf, sizeof linkbuf, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_readlink, (long)sym, (long)bad, 16, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_readlink, (long)sym, (long)ro, 16, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_readlinkat, AT_FDCWD, (long)bad, (long)linkbuf, sizeof linkbuf, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_readlinkat, AT_FDCWD, (long)sym, (long)ro, 16, 0, 0) == -1 && errno == EFAULT);
  unlink(sym);

  // F_ADDFILESIGS_RETURN (97) with bad/RO fsignatures_t*
  errno = 0;
  assert(bsd(BSD_fcntl, fd, 97, (long)bad, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_fcntl, fd, 97, (long)ro, 0, 0, 0) == -1 && errno == EFAULT);

  close(fd);
  errno = 0;
  assert(bsd(BSD_fstat64, fd, (long)bad, 0, 0, 0, 0) == -1 && errno == EBADF);
}

static void check_getdirentries_and_ids(void* bad, void* ro) {
  int dfd = open("/", O_RDONLY | O_DIRECTORY);
  assert(dfd >= 0);
  char buf[4096];
  int64_t base = -1;
  errno = 0;
  assert(bsd(BSD_getdirentries64, dfd, (long)bad, sizeof buf, (long)&base, 0, 0) == -1 && errno == EFAULT);
  assert(lseek(dfd, 0, SEEK_CUR) == 0);
  errno = 0;
  assert(bsd(BSD_getdirentries64, dfd, (long)ro, sizeof buf, (long)&base, 0, 0) == -1 && errno == EFAULT);
  assert(lseek(dfd, 0, SEEK_CUR) == 0);
  errno = 0;
  assert(bsd(BSD_getdirentries64, dfd, (long)buf, sizeof buf, (long)bad, 0, 0) == -1 && errno == EFAULT);
  assert(lseek(dfd, 0, SEEK_CUR) == 0);
  errno = 0;
  assert(bsd(BSD_getdirentries64, dfd, (long)buf, sizeof buf, (long)ro, 0, 0) == -1 && errno == EFAULT);
  assert(lseek(dfd, 0, SEEK_CUR) == 0);
  long n = bsd(BSD_getdirentries64, dfd, (long)buf, sizeof buf, (long)&base, 0, 0);
  assert(n > 0 && base == 0);
  close(dfd);

  // openbyid_np and fsgetpath
  struct statfs sfs;
  assert(statfs("/", &sfs) == 0);
  uint64_t ino = 2;
  errno = 0;
  assert(bsd(BSD_openbyid_np, (long)bad, (long)&ino, O_RDONLY, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_openbyid_np, (long)&sfs.f_fsid, (long)bad, O_RDONLY, 0, 0, 0) == -1 && errno == EFAULT);

  char pathbuf[256] = {0};
  errno = 0;
  assert(bsd(BSD_fsgetpath, (long)pathbuf, sizeof pathbuf, (long)bad, 2, 0, 0) == -1 && errno == EFAULT);
  long plen = bsd(BSD_fsgetpath, (long)pathbuf, sizeof pathbuf, (long)&sfs.f_fsid, 2, 0, 0);
  assert(plen > 0 && strcmp(pathbuf, "/") == 0);
  errno = 0;
  assert(bsd(BSD_fsgetpath, (long)bad, sizeof pathbuf, (long)&sfs.f_fsid, 2, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_fsgetpath, (long)ro, sizeof pathbuf, (long)&sfs.f_fsid, 2, 0, 0) == -1 && errno == EFAULT);
}

static void check_iov_and_ulock(void* bad) {
  char fpath[] = "/tmp/bsdfault-iov-XXXXXX";
  int fd = mkstemp(fpath);
  assert(fd >= 0);
  assert(write(fd, "abc", 3) == 3);
  assert(lseek(fd, 0, SEEK_SET) == 0);
  errno = 0;
  assert(bsd(BSD_readv, fd, (long)bad, 1, 0, 0, 0) == -1 && errno == EFAULT);
  errno = 0;
  assert(bsd(BSD_preadv, fd, (long)bad, 1, 0, 0, 0) == -1 && errno == EFAULT);
  close(fd);
  unlink(fpath);

  // UL_COMPARE_AND_WAIT64 (5) with bad 64-bit wait address.
  errno = 0;
  assert(bsd(BSD_ulock_wait, 5, (long)bad, 0, 1000, 0, 0) == -1 && errno == EFAULT);
}

int main(void) {
  size_t page = (size_t)getpagesize();
  void* bad = mmap(NULL, page, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0);
  void* ro = mmap(NULL, page, PROT_READ, MAP_PRIVATE | MAP_ANON, -1, 0);
  assert(bad != MAP_FAILED && ro != MAP_FAILED);

  check_gettimeofday(bad, ro);
  check_rlimit(bad, ro);
  check_pipe_and_pty_ioctls(bad, ro);
  check_stat_extended(bad, ro);
  check_shared_region(bad, ro);
  check_access_extended(bad, ro);
  check_change_fdguard(bad, ro);
  check_mac_syscall_amfi(bad, ro);
  check_stat_open_access_readlink(bad, ro);
  check_getdirentries_and_ids(bad, ro);
  check_iov_and_ulock(bad);

  assert(munmap(bad, page) == 0);
  assert(munmap(ro, page) == 0);
  puts("done");
}
