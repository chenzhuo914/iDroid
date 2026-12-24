// SPDX-License-Identifier: GPL-3.0-or-later
// System V semaphore sets live in the guest arena; never use the host IPC namespace.
// ABI numbers and wire layouts: Darwin bsd/sys/{ipc,sem,errno}.h (64-bit UNIX03).
#include "sysv_sem.h"

#include <algorithm>
#include <array>
#include <ctime>

#include "darwin.h"
#include "proc.h"
#include "shm.h"
#include "signals.h"

namespace idroid::sysv_sem {
namespace {
namespace d = darwin;
using trap::Sys;
constexpr int kSets = 128, kSems = 64, kOps = 32, kMax = 32767;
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
static_assert(sizeof(Op) == 6 && sizeof(Info) == 72 && offsetof(Info, operation) == 32);

using Values = std::array<uint16_t, kSems>;
struct SemSet {
  Info info;
  Values values;
  int32_t last[kSems];
  std::atomic<uint32_t> changed;
};
struct Adjustment {
  int32_t pid, id, index, delta;
};
// Track owners so a dead process cannot leave a permanent GETNCNT/GETZCNT.
struct Waiter {
  int32_t pid, id, index;
  bool zero;
};
struct Table {
  shm::Lock lock;
  SemSet sets[kSets];
  Adjustment undo[1024];
  Waiter waiters[1024];
};
Table* table;

int identifier(const SemSet& s) {
  return (s.info.seq << 16) | static_cast<int>(&s - table->sets);
}

SemSet* lookup(int id) {
  int slot = id & 0xffff;
  if (slot >= kSets) return nullptr;
  SemSet& s = table->sets[slot];
  return s.info.count && id == identifier(s) ? &s : nullptr;
}

bool permitted(const Info& i, const proc::Cred& c, int mask) {
  if (!c.euid) return true;
  int shift = c.euid == i.uid || c.euid == i.creator ? 6 : c.egid == i.gid || c.egid == i.group ? 3 : 0;
  return ((i.mode >> shift) & mask) == mask;
}

void clear_undo(int id, int index = -1) {
  for (auto& u : table->undo)
    if (u.pid && u.id == id && (index < 0 || index == u.index)) u = {};
}

// Reserve all undo entries before committing any of the batch.
int adjust(int32_t pid, int id, const std::array<int, kSems>& deltas) {
  int free = 0, need = 0;
  auto next = deltas;
  for (const auto& u : table->undo) {
    if (!u.pid) ++free;
    if (u.pid == pid && u.id == id) {
      next[u.index] += u.delta;
      if (next[u.index] < -kMax || next[u.index] > kMax) return d::ERANGE_;
      ++free;
    }
  }
  for (int delta : next) {
    if (delta < -kMax || delta > kMax) return d::ERANGE_;
    if (delta) ++need;
  }
  if (free < need) return d::ENOSPC_;
  for (auto& u : table->undo) if (u.pid == pid && u.id == id) u = {};
  int pos = 0;
  for (int i = 0; i < kSems; ++i) {
    if (!next[i]) continue;
    while (table->undo[pos].pid) ++pos;
    table->undo[pos++] = {pid, id, i, next[i]};
  }
  return 0;
}
}  // namespace

void init() { table = shm::make<Table>(); }

void release(int32_t pid) {
  if (!table || pid <= 0) return;
  shm::Hold h(table->lock);
  for (auto& w : table->waiters) if (w.pid == pid) w = {};
  for (auto& u : table->undo) {
    if (u.pid != pid) continue;
    if (auto* s = lookup(u.id)) {
      auto& v = s->values[u.index];
      v = std::clamp(v + u.delta, 0, kMax);
      shm::wake_all(&s->changed);
    }
    u = {};
  }
}

Sys get(int32_t key, int count, int flags) {
  const auto cred = proc::cred();
  shm::Hold h(table->lock);
  if (proc::ending()) return Sys::fail(d::EINTR_);
  SemSet* empty = nullptr;
  for (auto& s : table->sets) {
    if (!s.info.count) {
      if (!empty) empty = &s;
      continue;
    }
    if (!key || s.info.key != key) continue;
    if (!permitted(s.info, cred, (flags >> 6) & 6)) return Sys::fail(d::EACCES_);
    if (count < 0 || count > s.info.count) return Sys::fail(d::EINVAL_);
    if ((flags & kCreate) && (flags & kExclusive)) return Sys::fail(d::EEXIST_);
    return Sys::ok(identifier(s));
  }
  if (key && !(flags & kCreate)) return Sys::fail(d::ENOENT_);
  if (count < 1 || count > kSems) return Sys::fail(d::EINVAL_);
  if (!empty) return Sys::fail(d::ENOSPC_);
  auto& i = empty->info;
  auto seq = (i.seq + 1) & 0x7fff;
  i = {};
  i.seq = seq;
  i.uid = i.creator = cred.euid;
  i.gid = i.group = cred.egid;
  i.key = key;
  i.mode = flags & 0777;
  i.count = count;
  i.change = time(nullptr);
  empty->values.fill(0);
  std::fill_n(empty->last, count, 0);
  return Sys::ok(identifier(*empty));
}

Sys control(int id, int index, int command, uint64_t arg) {
  const auto cred = proc::cred();
  const int32_t pid = proc::self_pid();
  shm::Hold h(table->lock);
  if (proc::ending()) return Sys::fail(d::EINTR_);
  auto* s = lookup(id);
  if (!s) return Sys::fail(d::EINVAL_);
  auto& i = s->info;
  if (command == Remove || command == Set) {
    if (cred.euid && cred.euid != i.uid && cred.euid != i.creator) return Sys::fail(d::EPERM_);
  } else if (!permitted(i, cred, command == SetVal || command == SetAll ? 2 : 4)) {
    return Sys::fail(d::EACCES_);
  }
  if (command >= GetNcnt && command != GetAll && command != SetAll &&
      (index < 0 || index >= i.count)) return Sys::fail(d::EINVAL_);
  const size_t bytes = i.count * sizeof(uint16_t);
  switch (command) {
    case Remove:
      clear_undo(id);
      i.count = 0;
      break;
    case Set: {
      Info next{};
      if (!trap::copy_in(&next, arg, sizeof next)) return Sys::fail(d::EFAULT_);
      i.uid = next.uid;
      i.gid = next.gid;
      i.mode = next.mode & 0777;
      break;
    }
    case Stat: return trap::copy_out(arg, &i, sizeof i) ? Sys::ok() : Sys::fail(d::EFAULT_);
    case GetNcnt: case GetZcnt: {
      int count = 0;
      for (const auto& w : table->waiters)
        if (w.pid && w.id == id && w.index == index && w.zero == (command == GetZcnt)) ++count;
      return Sys::ok(count);
    }
    case GetPid: return Sys::ok(s->last[index]);
    case GetVal: return Sys::ok(s->values[index]);
    case GetAll: return trap::copy_out(arg, s->values.data(), bytes) ? Sys::ok() : Sys::fail(d::EFAULT_);
    case SetVal:
      if (static_cast<uint32_t>(arg) > kMax) return Sys::fail(d::ERANGE_);
      s->values[index] = static_cast<uint16_t>(arg);
      s->last[index] = pid;
      clear_undo(id, index);
      break;
    case SetAll: {
      Values v{};
      if (!trap::copy_in(v.data(), arg, bytes)) return Sys::fail(d::EFAULT_);
      for (auto value : v) if (value > kMax) return Sys::fail(d::ERANGE_);
      s->values = v;
      std::fill_n(s->last, i.count, pid);
      clear_undo(id);
      break;
    }
    default: return Sys::fail(d::EINVAL_);
  }
  i.change = time(nullptr);
  shm::wake_all(&s->changed);
  return Sys::ok();
}

Sys operate(int id, uint64_t addr, int count) {
  if (count < 0 || count > kOps) return Sys::fail(kTooBig);
  Op ops[kOps];
  if (count && !trap::copy_in(ops, addr, count * sizeof(Op))) return Sys::fail(d::EFAULT_);
  const auto cred = proc::cred();
  const int32_t pid = proc::self_pid();
  ThreadHost* th = current_thread();
  Waiter* waiter = nullptr;
  bool interrupted = false;
  for (;;) {
    SemSet* s;
    uint32_t seq;
    {
      shm::Hold h(table->lock);
      // A survivor can release our undo and waiter records after exit_ready
      // but before quiescence. Check under the same lock, before touching a
      // possibly reused waiter slot or consuming the restored value.
      if (proc::ending()) return Sys::fail(d::EINTR_);
      s = lookup(id);
      if (waiter) *waiter = {};
      if (!s) return Sys::fail(waiter ? kRemoved : d::EINVAL_);
      if (!permitted(s->info, cred, 2)) return Sys::fail(d::EACCES_);
      if (interrupted || thread_ending()) return Sys::fail(d::EINTR_);
      waiter = nullptr;
      for (int n = 0; n < count; ++n) {
        if (ops[n].index >= s->info.count) return Sys::fail(kBadIndex);
      }
      auto values = s->values;
      std::array<int, kSems> undo{};
      bool has_undo = false;
      for (int n = 0; n < count; ++n) {
        const auto [index, delta, flags] = ops[n];
        int next = values[index] + delta;
        if (next > kMax) return Sys::fail(d::ERANGE_);
        if (next < 0 || (!delta && next)) {
          if (flags & kNowait) return Sys::fail(d::EAGAIN_);
          for (auto& w : table->waiters) {
            if (w.pid) continue;
            w = {pid, id, index, delta == 0};
            waiter = &w;
            break;
          }
          if (!waiter) return Sys::fail(d::ENOSPC_);
          break;
        }
        values[index] = next;
        if (delta && (flags & kUndo)) {
          has_undo = true;
          undo[index] -= delta;
        }
      }
      if (!waiter) {
        if (has_undo) {
          if (int e = adjust(pid, id, undo)) return Sys::fail(e);
        }
        for (int n = 0; n < count; ++n) s->last[ops[n].index] = pid;
        s->info.operation = time(nullptr);
        if (values != s->values) {
          s->values = values;
          shm::wake_all(&s->changed);
        }
        return Sys::ok();
      }
      seq = s->changed.load();
    }
    // The set slots are permanent. Publish the wait word before checking
    // pending signals so a signal in the check-to-sleep gap changes seq.
    if (th) __atomic_store_n(&th->location_wait, &s->changed, __ATOMIC_RELEASE);
    interrupted = thread_ending() || (th && guest_signal_has_pending(th));
    if (!interrupted) shm::wait(&s->changed, seq, -1, &interrupted);
    if (th) __atomic_store_n(&th->location_wait, nullptr, __ATOMIC_RELEASE);
    if (th && guest_signal_has_pending(th)) interrupted = true;
  }
}
}  // namespace idroid::sysv_sem
