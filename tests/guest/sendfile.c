// SPDX-License-Identifier: GPL-3.0-or-later

// sendfile sends from a regular file to a connected stream socket. Its errors come in XNU's
// order and *len is written back on every return. As a limit, *len counts the headers and not
// the trailers; what is written back counts both. The file's offset stays. A target that is no
// socket is ENOTSOCK, on which callers that try it between files (libuv) fall back to read and
// write. A signal ends a wait for room, also a signal that comes once, and so does the socket's
// send timeout; a dup2 onto the socket from another thread ends the call with nothing sent to the
// new target.
#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <sys/types.h>
#include <sys/uio.h>
#include <unistd.h>

enum { kSmall = 1000, kBig = 1 << 20 };
static char data[kBig], got[kBig];

static void fails(int fd, int s, off_t offset, off_t* len, struct sf_hdtr* hdtr, int flags, int err) {
  if (len) *len = 100;
  errno = 0;
  assert(sendfile(fd, s, offset, len, hdtr, flags) == -1 && errno == err);
  if (len) assert(*len == 0);
}

static void receive(int s, void* to, size_t n) {
  for (size_t done = 0; done < n;) {
    ssize_t r = read(s, (char*)to + done, n - done);
    assert(r > 0);
    done += (size_t)r;
  }
}

// Nothing more is there to read.
static void drained(int s) {
  char c;
  errno = 0;
  assert(recv(s, &c, 1, MSG_DONTWAIT) == -1 && errno == EAGAIN);
}

static void stream_pair(int sv[2]) {
  int size = 16 * 1024;
  assert(socketpair(AF_UNIX, SOCK_STREAM, 0, sv) == 0);
  assert(setsockopt(sv[0], SOL_SOCKET, SO_SNDBUF, &size, sizeof size) == 0);
}

static void check_errors(int file, const char* path, int sv[2]) {
  int writer = open(path, O_WRONLY), dir = open("/tmp", O_RDONLY), pipes[2], datagram[2];
  int lone = socket(AF_UNIX, SOCK_STREAM, 0);
  off_t len;
  assert(writer >= 0 && dir >= 0 && lone >= 0 && pipe(pipes) == 0);
  assert(socketpair(AF_UNIX, SOCK_DGRAM, 0, datagram) == 0);

  // The file, before the socket.
  fails(999, 999, -1, &len, NULL, 1, EBADF);
  fails(sv[0], 999, 0, &len, NULL, 0, ENOTSUP);
  fails(pipes[0], 999, 0, &len, NULL, 0, ENOTSUP);
  fails(writer, 999, 0, &len, NULL, 0, EBADF);
  fails(dir, 999, 0, &len, NULL, 0, ENOTSUP);
  // The socket, before the other arguments.
  fails(file, 999, -1, &len, NULL, 1, EBADF);
  fails(file, writer, -1, &len, NULL, 1, ENOTSOCK);  // file to file
  fails(file, pipes[1], 0, &len, NULL, 0, ENOTSOCK);
  fails(file, datagram[0], -1, &len, NULL, 1, EINVAL);
  fails(file, lone, -1, &len, NULL, 1, ENOTCONN);
  // The other arguments, before anything is read through a pointer.
  fails(file, sv[0], -1, &len, NULL, 0, EINVAL);
  fails(file, sv[0], 0, NULL, NULL, 0, EINVAL);
  fails(file, sv[0], 0, &len, NULL, 1, EINVAL);
  errno = 0;
  assert(sendfile(file, sv[0], 0, (off_t*)1, NULL, 1) == -1 && errno == EINVAL);
  errno = 0;
  assert(sendfile(file, sv[0], 0, (off_t*)1, NULL, 0) == -1 && errno == EFAULT);
  fails(file, sv[0], 0, &len, (struct sf_hdtr*)1, 0, EFAULT);
  struct sf_hdtr bad = {.headers = (struct iovec*)1, .hdr_cnt = 1};
  fails(file, sv[0], 0, &len, &bad, 0, EFAULT);
  struct iovec iov = {(void*)"x", 1};
  struct sf_hdtr none = {.headers = &iov, .hdr_cnt = 0};
  fails(file, sv[0], 0, &len, &none, 0, EINVAL);
  struct iovec bad_hdr_iov[2] = {{(void*)"x", 1}, {(void*)1, 1}};
  struct sf_hdtr bad_hdr = {.headers = bad_hdr_iov, .hdr_cnt = 2};
  fails(file, sv[0], 0, &len, &bad_hdr, 0, EFAULT);
  drained(sv[1]);

  struct iovec bad_trl_iov = {(void*)1, 1};
  struct sf_hdtr bad_trl = {.trailers = &bad_trl_iov, .trl_cnt = 1};
  len = 1;
  errno = 0;
  assert(sendfile(file, sv[0], 0, &len, &bad_trl, 0) == -1 && errno == EFAULT && len == 1);
  receive(sv[1], got, 1);
  assert(got[0] == data[0]);
  drained(sv[1]);

  assert(close(writer) == 0 && close(dir) == 0 && close(lone) == 0);
  assert(close(pipes[0]) == 0 && close(pipes[1]) == 0);
  assert(close(datagram[0]) == 0 && close(datagram[1]) == 0);
}

static void check_send(int file, int sv[2]) {
  off_t len = 0;
  assert(sendfile(file, sv[0], 0, &len, NULL, 0) == 0 && len == kSmall);  // to the end
  receive(sv[1], got, kSmall);
  assert(!memcmp(got, data, kSmall));
  len = 10;
  assert(sendfile(file, sv[0], 100, &len, NULL, 0) == 0 && len == 10);
  receive(sv[1], got, 10);
  assert(!memcmp(got, data + 100, 10));
  len = 100;
  assert(sendfile(file, sv[0], kSmall - 5, &len, NULL, 0) == 0 && len == 5);
  receive(sv[1], got, 5);
  assert(!memcmp(got, data + kSmall - 5, 5));
  len = 0;
  assert(sendfile(file, sv[0], kSmall + 5, &len, NULL, 0) == 0 && len == 0);
  drained(sv[1]);

  struct iovec head[2] = {{(void*)"he", 2}, {(void*)"ad", 2}}, tail = {(void*)"tail", 4};
  struct sf_hdtr hdtr = {head, 2, &tail, 1};
  len = 0;
  assert(sendfile(file, sv[0], 0, &len, &hdtr, 0) == 0 && len == kSmall + 8);
  receive(sv[1], got, kSmall + 8);
  assert(!memcmp(got, "head", 4) && !memcmp(got + 4, data, kSmall) && !memcmp(got + 4 + kSmall, "tail", 4));
  len = 6;
  assert(sendfile(file, sv[0], 0, &len, &hdtr, 0) == 0 && len == 10);
  receive(sv[1], got, 10);
  assert(!memcmp(got, "head", 4) && !memcmp(got + 4, data, 2) && !memcmp(got + 6, "tail", 4));
  len = 2;  // less than the headers: all of them, and no file data
  assert(sendfile(file, sv[0], 0, &len, &hdtr, 0) == 0 && len == 8);
  receive(sv[1], got, 8);
  assert(!memcmp(got, "headtail", 8));
  drained(sv[1]);
}

struct reader {
  int s;
  size_t n;
};

static void* read_all(void* arg) {
  struct reader* r = arg;
  receive(r->s, got, r->n);
  return NULL;
}

static void on_alarm(int sig) { (void)sig; }

// Nothing here may hang the run, also not a wait that no signal ends. SIGALRM stays blocked
// on this thread, so that the timer's below goes to the thread that sends.
static void* watchdog(void* arg) {
  (void)arg;
  sleep(60);
  _exit(1);
}

static void start_watchdog(void) {
  sigset_t set;
  pthread_t thread;
  sigemptyset(&set);
  sigaddset(&set, SIGALRM);
  assert(pthread_sigmask(SIG_BLOCK, &set, NULL) == 0);
  assert(pthread_create(&thread, NULL, watchdog, NULL) == 0);
  assert(pthread_sigmask(SIG_UNBLOCK, &set, NULL) == 0);
}

// One timer signal, on a socket nobody reads: it must end the call's wait, whenever it comes.
static void interrupted(int file, int s, off_t* len, struct sf_hdtr* hdtr) {
  struct sigaction act = {.sa_handler = on_alarm}, old;
  assert(sigaction(SIGALRM, &act, &old) == 0);
  struct itimerval once = {{0, 0}, {0, 500000}};
  assert(setitimer(ITIMER_REAL, &once, NULL) == 0);
  errno = 0;
  int result = sendfile(file, s, 0, len, hdtr, 0), error = errno;
  assert(sigaction(SIGALRM, &old, NULL) == 0);
  assert(result == -1 && error == EINTR);
}

// Nor may the headers' wait miss it, with no room for a byte of them.
static void check_full_headers(int file) {
  int sv[2];
  stream_pair(sv);
  assert(fcntl(sv[0], F_SETFL, O_NONBLOCK) == 0);
  while (write(sv[0], data, 1024) > 0) {}
  while (write(sv[0], data, 1) == 1) {}
  assert(errno == EAGAIN);

  // Invalid header and trailer iovecs must fail with EFAULT before socket I/O,
  // rather than returning EAGAIN because the nonblocking socket is full.
  struct iovec bad_iov[2] = {{(void*)"x", 1}, {(void*)1, 1}};
  struct sf_hdtr bad_hdr = {.headers = bad_iov, .hdr_cnt = 2};
  off_t len = 0;
  fails(file, sv[0], 0, &len, &bad_hdr, 0, EFAULT);
  struct sf_hdtr bad_trl = {.trailers = bad_iov, .trl_cnt = 2};
  fails(file, sv[0], kBig, &len, &bad_trl, 0, EFAULT);

  assert(fcntl(sv[0], F_SETFL, 0) == 0);
  struct iovec iov = {(void*)"x", 1};
  struct sf_hdtr hdtr = {&iov, 1, NULL, 0};
  len = 0;
  interrupted(file, sv[0], &len, &hdtr);
  assert(len == 0);
  assert(close(sv[0]) == 0 && close(sv[1]) == 0);
}

// Nobody reads: the socket's send timeout ends the wait, and *len says what went.
static void check_timeout(int file) {
  int sv[2];
  stream_pair(sv);
  struct timeval limit = {0, 300000};
  assert(setsockopt(sv[0], SOL_SOCKET, SO_SNDTIMEO, &limit, sizeof limit) == 0);
  off_t len = 0;
  errno = 0;
  assert(sendfile(file, sv[0], 0, &len, NULL, 0) == -1 && errno == EAGAIN);
  assert(len > 0 && len < kBig);
  receive(sv[1], got, (size_t)len);
  assert(!memcmp(got, data, (size_t)len));
  drained(sv[1]);
  assert(close(sv[0]) == 0 && close(sv[1]) == 0);
}

struct replacement {
  int peer, from, to;
};

// Once the transfer has begun, puts another socket on its number.
static void* replace(void* arg) {
  struct replacement* r = arg;
  struct pollfd there = {r->peer, POLLIN, 0};
  assert(poll(&there, 1, -1) == 1);
  usleep(100000);
  assert(dup2(r->from, r->to) == r->to);
  return NULL;
}

// The other socket gets nothing; the call ends, and *len is what the first one got.
static void check_replaced(int file) {
  int sv[2], other[2];
  stream_pair(sv);
  stream_pair(other);
  struct replacement r = {sv[1], other[0], sv[0]};
  pthread_t thread;
  assert(pthread_create(&thread, NULL, replace, &r) == 0);
  off_t len = 0;
  errno = 0;
  assert(sendfile(file, sv[0], 0, &len, NULL, 0) == -1 && errno == EBADF);
  assert(pthread_join(thread, NULL) == 0);
  assert(len > 0 && len < kBig);
  receive(sv[1], got, (size_t)len);
  char c;
  assert(!memcmp(got, data, (size_t)len) && read(sv[1], &c, 1) == 0);
  drained(other[1]);
  assert(close(sv[0]) == 0 && close(sv[1]) == 0);
  assert(close(other[0]) == 0 && close(other[1]) == 0);
}

// A disk is no regular file. Only where the program may open one.
static void check_disk(int s) {
  int disk = open("/dev/rdisk0s1", O_RDONLY);
  if (disk < 0) return;
  off_t len;
  fails(disk, s, 0, &len, NULL, 0, ENOTSUP);
  assert(close(disk) == 0);
}

static void check_big(int file, const char* small_path) {
  int sv[2];
  off_t len = 0;

  // A blocking socket takes it all, as fast as the other end reads.
  stream_pair(sv);
  struct reader r = {sv[1], kBig};
  pthread_t thread;
  assert(pthread_create(&thread, NULL, read_all, &r) == 0);
  assert(sendfile(file, sv[0], 0, &len, NULL, 0) == 0 && len == kBig);
  assert(pthread_join(thread, NULL) == 0 && !memcmp(got, data, kBig));

  // Headers larger than the socket's buffer go out whole, too.
  struct iovec head = {data, kBig - kSmall};
  struct sf_hdtr hdtr = {&head, 1, NULL, 0};
  int small = open(small_path, O_RDONLY);
  assert(small >= 0 && pthread_create(&thread, NULL, read_all, &r) == 0);
  len = 0;
  assert(sendfile(small, sv[0], 0, &len, &hdtr, 0) == 0 && len == kBig);
  assert(pthread_join(thread, NULL) == 0);
  assert(!memcmp(got, data, kBig - kSmall) && !memcmp(got + kBig - kSmall, data, kSmall));
  assert(close(small) == 0);

  // Nobody reads: a signal ends the wait, and *len says what went. It comes only once.
  len = 0;
  interrupted(file, sv[0], &len, NULL);
  assert(len > 0 && len < kBig);
  receive(sv[1], got, (size_t)len);
  assert(!memcmp(got, data, (size_t)len));
  drained(sv[1]);
  check_full_headers(file);

  // A non-blocking one that fills up.
  assert(fcntl(sv[0], F_SETFL, O_NONBLOCK) == 0);
  len = 0;
  errno = 0;
  assert(sendfile(file, sv[0], 0, &len, NULL, 0) == -1 && errno == EAGAIN);
  assert(len > 0 && len < kBig);
  receive(sv[1], got, (size_t)len);
  assert(!memcmp(got, data, (size_t)len));
  drained(sv[1]);

  assert(shutdown(sv[0], SHUT_WR) == 0);
  len = 0;
  errno = 0;
  assert(sendfile(file, sv[0], 0, &len, NULL, 0) == -1 && errno == EPIPE && len == 0);
  assert(close(sv[0]) == 0 && close(sv[1]) == 0);
}

int main(void) {
  start_watchdog();
  signal(SIGPIPE, SIG_IGN);
  for (size_t i = 0; i < kBig; i++) data[i] = (char)(i % 251);
  char path[] = "/tmp/sendfile.XXXXXX", big_path[] = "/tmp/sendfile.XXXXXX";
  int file = mkstemp(path), big = mkstemp(big_path), sv[2];
  assert(file >= 0 && big >= 0);
  assert(write(file, data, kSmall) == kSmall && write(big, data, kBig) == kBig);
  assert(lseek(file, 7, SEEK_SET) == 7 && lseek(big, 9, SEEK_SET) == 9);
  stream_pair(sv);

  check_errors(file, path, sv);
  check_send(file, sv);
  check_big(big, path);
  check_timeout(big);
  check_replaced(big);
  check_disk(sv[0]);
  assert(lseek(file, 0, SEEK_CUR) == 7 && lseek(big, 0, SEEK_CUR) == 9);

  assert(unlink(path) == 0 && unlink(big_path) == 0);
  assert(close(file) == 0 && close(big) == 0 && close(sv[0]) == 0 && close(sv[1]) == 0);
  puts("done");
}
