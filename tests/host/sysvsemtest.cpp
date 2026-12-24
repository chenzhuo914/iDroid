// SPDX-License-Identifier: GPL-3.0-or-later

// Host test of System V semaphores (kernel/sysv_sem.cpp): creation, permissions,
// IPC_STAT/IPC_SET/GET*/SET*, multi-op atomicity, SEM_UNDO + release(), EFAULT
// handling, blocking waiters with GETNCNT/GETZCNT, EIDRM on removal, and EINTR.
//   scripts/test-host.sh
#include <atomic>
#include <chrono>
#include <cstdarg>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <thread>

#include "../../kernel/darwin.h"
#include "../../kernel/proc.h"
#include "../../kernel/shm.h"
#include "../../kernel/sysv_sem.h"

namespace idroid {
static proc::Cred g_cred{1000, 1000, 1000, 1000, 1000, 1000};
static int32_t g_pid = 100;
static bool g_proc_ending = false;
static bool g_thread_ending = false;
static bool g_fail_copy_in = false;
static bool g_fail_copy_out = false;
static std::atomic<bool> g_sig_pending{false};

bool thread_ending() { return g_thread_ending; }
ThreadHost* current_thread() { return nullptr; }
bool guest_signal_has_pending(ThreadHost*) { return g_sig_pending.load(std::memory_order_relaxed); }

namespace proc {
Cred& cred() { return g_cred; }
int32_t self_pid() { return g_pid; }
bool ending() { return g_proc_ending; }
}  // namespace proc

namespace trap {
bool copy_in(void* dst, uint64_t src, size_t n) {
  if (g_fail_copy_in || !src) return false;
  memcpy(dst, reinterpret_cast<const void*>(src), n);
  return true;
}
bool copy_out(uint64_t dst, const void* src, size_t n) {
  if (g_fail_copy_out || !dst) return false;
  memcpy(reinterpret_cast<void*>(dst), src, n);
  return true;
}
}  // namespace trap

void logf(const char* fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  vfprintf(stderr, fmt, ap);
  va_end(ap);
  fputc('\n', stderr);
}
[[noreturn]] void fatal(const char* fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  vfprintf(stderr, fmt, ap);
  va_end(ap);
  fputc('\n', stderr);
  abort();
}
}  // namespace idroid

using namespace idroid;
namespace d = darwin;
namespace sv = sysv_sem;

namespace {

constexpr int kCreate = 01000, kExclusive = 02000, kNowait = 04000, kUndo = 010000;
constexpr int kRemoved = 90, kTooBig = 7, kBadIndex = 27;
enum Command { Remove, Set, Stat, GetNcnt, GetPid, GetVal, GetAll, GetZcnt, SetVal, SetAll };

struct Op {
  uint16_t index;
  int16_t delta, flags;
};

#pragma pack(push, 4)
struct Info {
  uint32_t uid, gid, creator, group;
  uint16_t mode, seq;
  int32_t key, reserved;
  uint16_t count;
  int64_t operation;
  int32_t pad;
  int64_t change;
  int32_t unused[5];
};
#pragma pack(pop)
static_assert(sizeof(Op) == 6 && sizeof(Info) == 72);

int g_failures = 0;

void check(bool ok, const char* what) {
  if (!ok) {
    fprintf(stderr, "FAIL %s\n", what);
    ++g_failures;
  } else {
    printf("ok %s\n", what);
  }
}

void reset_identity(uint32_t uid = 1000, uint32_t gid = 1000, int32_t pid = 100) {
  g_cred = {uid, uid, uid, gid, gid, gid};
  g_pid = pid;
  g_proc_ending = false;
  g_thread_ending = false;
  g_fail_copy_in = false;
  g_fail_copy_out = false;
  g_sig_pending.store(false, std::memory_order_relaxed);
}

void test_get_and_permissions() {
  reset_identity(1000, 1000, 101);
  auto missing = sv::get(0x1111, 1, 0600);
  check(missing.err == d::ENOENT_, "get missing key returns ENOENT");

  check(sv::get(0x1112, 0, kCreate | 0600).err == d::EINVAL_, "get count=0 returns EINVAL");
  check(sv::get(0x1112, 65, kCreate | 0600).err == d::EINVAL_, "get count>64 returns EINVAL");

  auto priv1 = sv::get(0, 2, 0600);
  auto priv2 = sv::get(0, 2, 0600);
  check(!priv1.err && !priv2.err && priv1.v0 != priv2.v0, "IPC_PRIVATE creates distinct sets");

  auto r = sv::get(0x2001, 3, kCreate | kExclusive | 0640);
  check(!r.err, "get creates keyed set");
  int id = static_cast<int>(r.v0);

  check(sv::get(0x2001, 3, kCreate | kExclusive | 0600).err == d::EEXIST_, "IPC_CREAT|IPC_EXCL fails with EEXIST");
  check(sv::get(0x2001, 4, 0600).err == d::EINVAL_, "get larger count than existing returns EINVAL");
  check(sv::get(0x2001, 0, 0600).v0 == static_cast<uint64_t>(id), "get count=0 opens existing set");

  // Group member can read (0400) but cannot write (0200).
  reset_identity(2000, 1000, 102);
  check(!sv::get(0x2001, 3, 0400).err, "group member can open read-only");
  check(sv::get(0x2001, 3, 0600).err == d::EACCES_, "group member denied write access");
  check(sv::control(id, 0, GetVal, 0).err == 0, "group member allowed GETVAL");
  check(sv::control(id, 0, SetVal, 1).err == d::EACCES_, "group member denied SETVAL");
  check(sv::control(id, 0, Remove, 0).err == d::EPERM_, "non-owner denied IPC_RMID");

  // Root bypasses mode checks.
  reset_identity(0, 0, 1);
  check(!sv::control(id, 0, SetVal, 5).err, "root allowed SETVAL");
  check(sv::control(id, 0, GetVal, 0).v0 == 5, "root GETVAL sees 5");

  // Clean up.
  reset_identity(1000, 1000, 101);
  check(!sv::control(id, 0, Remove, 0).err, "owner removes set");
  check(!sv::control(static_cast<int>(priv1.v0), 0, Remove, 0).err, "remove priv1");
  check(!sv::control(static_cast<int>(priv2.v0), 0, Remove, 0).err, "remove priv2");
  check(sv::control(id, 0, GetVal, 0).err == d::EINVAL_, "stale id after remove returns EINVAL");
}

void test_control_and_faults() {
  reset_identity(1000, 1000, 200);
  auto r = sv::get(0x2002, 4, kCreate | 0600);
  check(!r.err, "create set for control tests");
  int id = static_cast<int>(r.v0);

  Info st{};
  check(!sv::control(id, 0, Stat, reinterpret_cast<uint64_t>(&st)).err, "IPC_STAT succeeds");
  check(st.count == 4 && st.key == 0x2002 && st.mode == 0600 && st.uid == 1000, "IPC_STAT fields match");

  st.mode = 0666;
  st.gid = 1234;
  check(!sv::control(id, 0, Set, reinterpret_cast<uint64_t>(&st)).err, "IPC_SET succeeds");
  Info st2{};
  check(!sv::control(id, 0, Stat, reinterpret_cast<uint64_t>(&st2)).err &&
            st2.mode == 0666 && st2.gid == 1234,
        "IPC_SET updates mode and gid");

  check(sv::control(id, 0, SetVal, 32768).err == d::ERANGE_, "SETVAL above max returns ERANGE");
  check(sv::control(id, 4, GetVal, 0).err == d::EINVAL_, "GETVAL out of range returns EINVAL");
  check(sv::control(id, -1, GetPid, 0).err == d::EINVAL_, "GETPID negative index returns EINVAL");
  check(sv::control(id, 0, 99, 0).err == d::EINVAL_, "unknown command returns EINVAL");

  uint16_t init_vals[4] = {1, 2, 3, 4};
  check(!sv::control(id, 0, SetAll, reinterpret_cast<uint64_t>(init_vals)).err, "SETALL succeeds");
  uint16_t got_vals[4] = {};
  check(!sv::control(id, 0, GetAll, reinterpret_cast<uint64_t>(got_vals)).err &&
            memcmp(init_vals, got_vals, sizeof got_vals) == 0,
        "GETALL round-trips SETALL");
  check(sv::control(id, 2, GetPid, 0).v0 == 200, "SETALL records last pid");

  uint16_t bad_vals[4] = {1, 40000, 0, 0};
  check(sv::control(id, 0, SetAll, reinterpret_cast<uint64_t>(bad_vals)).err == d::ERANGE_,
        "SETALL rejects value > 32767");

  // EFAULT on failed copy_in / copy_out.
  g_fail_copy_in = true;
  check(sv::control(id, 0, Set, reinterpret_cast<uint64_t>(&st)).err == d::EFAULT_, "IPC_SET EFAULT");
  check(sv::control(id, 0, SetAll, reinterpret_cast<uint64_t>(init_vals)).err == d::EFAULT_, "SETALL EFAULT");
  g_fail_copy_in = false;
  g_fail_copy_out = true;
  check(sv::control(id, 0, Stat, reinterpret_cast<uint64_t>(&st)).err == d::EFAULT_, "IPC_STAT EFAULT");
  check(sv::control(id, 0, GetAll, reinterpret_cast<uint64_t>(got_vals)).err == d::EFAULT_, "GETALL EFAULT");
  g_fail_copy_out = false;

  check(!sv::control(id, 0, Remove, 0).err, "remove control test set");
}

void test_operate_atomicity_and_undo() {
  reset_identity(1000, 1000, 300);
  auto r = sv::get(0x2003, 2, kCreate | 0600);
  check(!r.err, "create set for operate tests");
  int id = static_cast<int>(r.v0);

  check(sv::operate(id, 0, -1).err == kTooBig, "negative op count returns EFBIG");
  check(sv::operate(id, 0, 33).err == kTooBig, "op count > 32 returns EFBIG");
  check(sv::operate(id, 0, 1).err == d::EFAULT_, "null ops pointer returns EFAULT");

  uint16_t init_vals[2] = {3, 0};
  sv::control(id, 0, SetAll, reinterpret_cast<uint64_t>(init_vals));

  // Second op cannot proceed with IPC_NOWAIT: first op must NOT commit.
  Op atomic_fail[2] = {{0, -2, kUndo}, {1, -1, kNowait}};
  check(sv::operate(id, reinterpret_cast<uint64_t>(atomic_fail), 2).err == d::EAGAIN_,
        "multi-op NOWAIT returns EAGAIN");
  check(sv::control(id, 0, GetVal, 0).v0 == 3, "failed multi-op rolls back earlier delta");

  Op bad_idx[1] = {{2, 1, 0}};
  check(sv::operate(id, reinterpret_cast<uint64_t>(bad_idx), 1).err == kBadIndex,
        "out-of-range op index returns EFBIG(27)");

  // Out-of-range index in a later op must fail with EFBIG immediately,
  // before blocking or failing with EAGAIN on an earlier op.
  Op block_then_bad[2] = {{1, -1, 0}, {2, 1, 0}};
  check(sv::operate(id, reinterpret_cast<uint64_t>(block_then_bad), 2).err == kBadIndex,
        "blocking op followed by out-of-range index returns EFBIG without blocking");
  check(sv::control(id, 1, GetNcnt, 0).v0 == 0,
        "failed out-of-range batch leaves no GETNCNT waiter");

  Op nowait_then_bad[2] = {{1, -1, kNowait}, {2, 1, 0}};
  check(sv::operate(id, reinterpret_cast<uint64_t>(nowait_then_bad), 2).err == kBadIndex,
        "NOWAIT op followed by out-of-range index returns EFBIG instead of EAGAIN");

  Op zero_block_then_bad[2] = {{0, 0, 0}, {2, 1, 0}};
  check(sv::operate(id, reinterpret_cast<uint64_t>(zero_block_then_bad), 2).err == kBadIndex,
        "zero-wait op followed by out-of-range index returns EFBIG without blocking");
  check(sv::control(id, 0, GetZcnt, 0).v0 == 0,
        "failed zero-wait out-of-range batch leaves no GETZCNT waiter");

  Op overflow[1] = {{0, 32767, 0}};
  check(sv::operate(id, reinterpret_cast<uint64_t>(overflow), 1).err == d::ERANGE_,
        "op overflow > 32767 returns ERANGE");

  // SEM_UNDO restored on release(pid).
  Op undo_ops[2] = {{0, -2, kUndo}, {1, 4, kUndo}};
  check(!sv::operate(id, reinterpret_cast<uint64_t>(undo_ops), 2).err, "SEM_UNDO operate succeeds");
  check(sv::control(id, 0, GetVal, 0).v0 == 1 && sv::control(id, 1, GetVal, 0).v0 == 4,
        "values updated before release");
  sv::release(300);
  check(sv::control(id, 0, GetVal, 0).v0 == 3 && sv::control(id, 1, GetVal, 0).v0 == 0,
        "release restores SEM_UNDO deltas");

  // SETVAL clears pending undo for that semaphore only.
  Op undo_both[2] = {{0, -1, kUndo}, {1, 2, kUndo}};
  sv::operate(id, reinterpret_cast<uint64_t>(undo_both), 2);
  sv::control(id, 0, SetVal, 10);
  sv::release(300);
  check(sv::control(id, 0, GetVal, 0).v0 == 10 && sv::control(id, 1, GetVal, 0).v0 == 0,
        "SETVAL clears undo only on target index");

  sv::control(id, 0, Remove, 0);
}

void test_blocking_waiters() {
  reset_identity(1000, 1000, 400);
  auto r = sv::get(0x2004, 1, kCreate | 0600);
  int id = static_cast<int>(r.v0);

  // Wait for increment (+value).
  std::atomic<int> err1{-1};
  std::thread t1([&] {
    Op wait_pos[1] = {{0, -2, 0}};
    err1.store(sv::operate(id, reinterpret_cast<uint64_t>(wait_pos), 1).err);
  });
  for (int i = 0; i < 50 && sv::control(id, 0, GetNcnt, 0).v0 == 0; ++i)
    std::this_thread::sleep_for(std::chrono::milliseconds(5));
  check(sv::control(id, 0, GetNcnt, 0).v0 == 1, "GETNCNT reports blocked waiter");
  sv::control(id, 0, SetVal, 2);
  t1.join();
  check(err1.load() == 0 && sv::control(id, 0, GetVal, 0).v0 == 0,
        "SETVAL wakes blocked waiter and decrements");

  // Wait for zero.
  sv::control(id, 0, SetVal, 1);
  std::atomic<int> err2{-1};
  std::thread t2([&] {
    Op wait_zero[1] = {{0, 0, 0}};
    err2.store(sv::operate(id, reinterpret_cast<uint64_t>(wait_zero), 1).err);
  });
  for (int i = 0; i < 50 && sv::control(id, 0, GetZcnt, 0).v0 == 0; ++i)
    std::this_thread::sleep_for(std::chrono::milliseconds(5));
  check(sv::control(id, 0, GetZcnt, 0).v0 == 1, "GETZCNT reports blocked zero-waiter");
  sv::control(id, 0, SetVal, 0);
  t2.join();
  check(err2.load() == 0, "SETVAL(0) wakes zero-waiter");

  // Removing set wakes waiter with EIDRM (90).
  std::atomic<int> err3{-1};
  std::thread t3([&] {
    Op wait_rm[1] = {{0, -1, 0}};
    err3.store(sv::operate(id, reinterpret_cast<uint64_t>(wait_rm), 1).err);
  });
  for (int i = 0; i < 50 && sv::control(id, 0, GetNcnt, 0).v0 == 0; ++i)
    std::this_thread::sleep_for(std::chrono::milliseconds(5));
  sv::control(id, 0, Remove, 0);
  t3.join();
  check(err3.load() == kRemoved, "IPC_RMID wakes waiter with EIDRM");

  // Ending process returns EINTR.
  auto r2 = sv::get(0x2005, 1, kCreate | 0600);
  g_proc_ending = true;
  check(sv::get(0x2006, 1, kCreate | 0600).err == d::EINTR_, "get while ending returns EINTR");
  check(sv::control(static_cast<int>(r2.v0), 0, GetVal, 0).err == d::EINTR_,
        "control while ending returns EINTR");
  check(sv::operate(static_cast<int>(r2.v0), 0, 0).err == d::EINTR_,
        "operate while ending returns EINTR");
  g_proc_ending = false;
  sv::control(static_cast<int>(r2.v0), 0, Remove, 0);
}

void test_table_capacity() {
  reset_identity(1000, 1000, 500);
  int ids[128];
  int created = 0;
  for (; created < 128; ++created) {
    auto r = sv::get(0, 1, 0600);
    if (r.err) break;
    ids[created] = static_cast<int>(r.v0);
  }
  check(created == 128, "table holds 128 semaphore sets");
  check(sv::get(0, 1, 0600).err == d::ENOSPC_, "129th set returns ENOSPC");
  int old_id = ids[0];
  sv::control(old_id, 0, Remove, 0);
  auto reused = sv::get(0, 1, 0600);
  check(!reused.err && static_cast<int>(reused.v0) != old_id,
        "reused slot bumps sequence number");
  sv::control(static_cast<int>(reused.v0), 0, Remove, 0);
  for (int i = 1; i < created; ++i) sv::control(ids[i], 0, Remove, 0);
}

}  // namespace

int main() {
  shm::init();
  sv::init();
  test_get_and_permissions();
  test_control_and_faults();
  test_operate_atomicity_and_undo();
  test_blocking_waiters();
  test_table_capacity();
  if (g_failures) {
    fprintf(stderr, "%d failure(s)\n", g_failures);
    return 1;
  }
  puts("all sysvsem tests passed");
  return 0;
}
