// SPDX-License-Identifier: GPL-3.0-or-later

// Host test of sysctl.name2oid reply handling (kernel/sysctl_reply.h): verifies size
// probing (oldp == 0), NULL oldlenp handling, ENOMEM on undersized buffers, EFAULT on
// invalid guest pointers, and valid 1-word / 2-word / 5-word OID copies.
// Also exercises the production KERN_PROCARGS2 reply with exact-byte (the path padded to a
// word, then the exec's arguments or, where none were kept, the path again), capacity,
// access-control and invalid-pointer checks.
// And the piece-by-piece answers of sysctl.name and sysctl.oidfmt (write_pieces), against
// XNU's lengths for every short buffer.
// And copy_in / copy_out themselves: every size at every alignment, and an access that
// cannot be made, at each place in the copy.
//   scripts/test-host.sh
#include <signal.h>
#include <sys/mman.h>
#include <ucontext.h>

#include <cstdint>
#include <cstdio>
#include <cstring>
#include <initializer_list>

#include "../../kernel/bsd_sysctl.cpp"

// Isolate the process lookup while retaining the real reply and copyin/copyout.
namespace idroid::proc {
static Cred caller{};
static Info target{};
static char executable[path::kMax];
static bool have_path = true;
Cred& cred() { return caller; }
bool info_of_pid(int32_t pid, Info* out) {
  if (pid != 42) return false;
  *out = target;
  return true;
}
bool path_of(int32_t, char* out, size_t cap) {
  if (!have_path) return false;
  snprintf(out, cap, "%s", executable);
  return true;
}
static char kept_args[1024];
static size_t kept_len;
static uint32_t kept_argc;
bool exec_of(int32_t pid, char* path, size_t path_cap, uint32_t* argc, char* out, size_t cap,
             size_t* len) {
  if (!path_of(pid, path, path_cap)) return false;
  const size_t n = kept_len <= cap ? kept_len : 0;
  memcpy(out, kept_args, n);
  *len = n;
  *argc = n ? kept_argc : 0;
  return true;
}
bool start_time_of(int32_t, int64_t*, int32_t*) { return false; }
}  // namespace idroid::proc

// copy_in and copy_out copy in place on a guest's thread only.
namespace idroid {
static bool guest_thread = true;
ThreadHost* self_thread() {
  alignas(ThreadHost) static uint8_t block[sizeof(ThreadHost)];
  return guest_thread ? reinterpret_cast<ThreadHost*>(block) : nullptr;
}
}  // namespace idroid

namespace {

namespace d = idroid::darwin;
using idroid::trap::sysctl_detail::write_oid_reply;

int failures = 0;

void check(bool ok, const char* what) {
  if (!ok) {
    fprintf(stderr, "FAIL %s\n", what);
    ++failures;
  } else {
    printf("ok %s\n", what);
  }
}

struct GuestMem {
  int oid_buf[8]{};
  uint64_t len_buf = 0;
  bool fail_copy_in = false;
  bool fail_copy_out_len = false;
  bool fail_copy_out_oid = false;
};

constexpr uint64_t kOidAddr = 0x10000;
constexpr uint64_t kLenAddr = 0x20000;

void check_procargs() {
  using namespace idroid;
  using trap::kern_procargs2;
  // Let the real copy_in/copy_out copy these test buffers, rather than
  // reserving a guest address range in this standalone host test.
  const uint64_t old_hi = vm::g_guest_hi;
  vm::g_guest_hi = UINT64_MAX;
  char expected[4 + path::kMax + 8 + path::kMax + 1], out[sizeof expected + 16];
  auto query = [&](int pid, uint64_t cap) {
    return kern_procargs2(pid, reinterpret_cast<uint64_t>(out), reinterpret_cast<uint64_t>(&cap), 0);
  };
  static const char kArgs[] = "prog\0-f\0two words";  // three arguments, each NUL-ended
  for (int with_args = 0; with_args < 2; ++with_args) {
    for (size_t length : {size_t{0}, size_t{1}, size_t{7}, size_t{8}, size_t{63}, size_t{511}, path::kMax - 1}) {
      memset(proc::executable, 'x', length);
      proc::executable[length] = 0;
      proc::kept_len = with_args ? sizeof kArgs : 0;
      proc::kept_argc = with_args ? 3 : 0;
      memcpy(proc::kept_args, kArgs, sizeof kArgs);
      memset(expected, 0, sizeof expected);
      const int32_t argc = with_args ? 3 : 1;
      memcpy(expected, &argc, sizeof argc);
      const size_t len = length + 1, at = 4 + ((len + 7) & ~size_t{7});
      memcpy(expected + 4, proc::executable, len);
      const size_t args = with_args ? sizeof kArgs : len;
      memcpy(expected + at, with_args ? kArgs : proc::executable, args);
      const size_t need = at + args + 1;
      uint64_t size = 0;
      auto r = kern_procargs2(42, 0, reinterpret_cast<uint64_t>(&size), 0);
      check(!r.err && size == need, "procargs exact size probe");
      for (size_t cap : {size_t{5}, need - 1, need, need + 16}) {
        memset(out, 0xa5, sizeof out);
        size = cap;
        r = kern_procargs2(42, reinterpret_cast<uint64_t>(out), reinterpret_cast<uint64_t>(&size), 0);
        size_t copied = cap < need ? cap : need;
        bool tail_unchanged = true;
        for (size_t i = copied; i < sizeof out; ++i)
          if (static_cast<unsigned char>(out[i]) != 0xa5) tail_unchanged = false;
        check(!r.err && size == copied && !memcmp(out, expected, copied) && tail_unchanged,
              "procargs exact bytes, truncation and untouched tail");
      }
    }
  }
  for (uint64_t cap : {uint64_t{0}, uint64_t{4}, uint64_t{1048581}})
    check(query(42, cap).err == d::EINVAL_, "procargs invalid capacity");
  for (int pid : {-1, 0, 43})
    check(query(pid, sizeof out).err == d::EINVAL_, "procargs missing process");
  proc::target.exited = true;
  check(query(42, sizeof out).err == d::EINVAL_, "procargs exited process");
  proc::target.exited = false;
  proc::have_path = false;
  check(query(42, sizeof out).err == d::EINVAL_, "procargs path lookup race");
  proc::have_path = true;
  proc::caller.euid = 501;
  check(query(42, sizeof out).err == d::EINVAL_, "procargs foreign uid");
  proc::target.cred.euid = 501;
  check(!query(42, sizeof out).err, "procargs same uid");
  proc::caller.euid = 0;
  check(!query(42, sizeof out).err, "procargs root caller");
  uint64_t size = sizeof out, dest = reinterpret_cast<uint64_t>(out), len = reinterpret_cast<uint64_t>(&size);
  check(kern_procargs2(42, dest, len, 1).err == d::EPERM_, "procargs read only");
  check(!kern_procargs2(42, 0, 0, 0).err, "procargs null reply");
  check(kern_procargs2(42, dest, 0, 0).err == d::EFAULT_, "procargs missing length");
  check(kern_procargs2(42, dest, 1, 0).err == d::EFAULT_, "procargs invalid length read");
  check(kern_procargs2(42, 0, 1, 0).err == d::EFAULT_, "procargs invalid length write");
  check(kern_procargs2(42, 1, len, 0).err == d::EFAULT_ && size == sizeof out,
        "procargs invalid data preserves length");
  vm::g_guest_hi = old_hi;
}

}  // namespace

// sysctl.name ({0, 1, oid}) and sysctl.oidfmt ({0, 4, oid}) answers (sysctl_reply.h
// name_pieces, write_pieces), for hw.ncpu, against what XNU answers (macOS 27.3): each
// piece (a name's component, dot and NUL; a format's kind, then its string with its NUL)
// is written whole or not at all, the first that does not fit is ENOMEM, and the length
// given back is that of what was written.
void check_name_and_format() {
  using idroid::trap::sysctl_detail::Piece;
  using idroid::trap::sysctl_detail::name_pieces;
  using idroid::trap::sysctl_detail::write_pieces;
  auto copy_in = [](void* dst, uint64_t src, size_t n) { memcpy(dst, reinterpret_cast<const void*>(src), n); return true; };
  auto copy_out = [](uint64_t dst, const void* src, size_t n) { memcpy(reinterpret_cast<void*>(dst), src, n); return true; };
  Piece name[25];
  const size_t name_count = name_pieces("hw.ncpu", name, 25);
  check(name_count == 4 && name[0].size == 2 && name[1].size == 1 && name[2].size == 4 && name[3].size == 1,
        "hw.ncpu is the pieces hw . ncpu NUL");
  check(name_pieces("hw.ncpu", name, 3) == 0, "a name with more pieces than room is none");
  const uint32_t kind = 0x80000002u;
  const Piece format[2] = {{&kind, 4}, {"I", 2}};
  struct Want { size_t cap; int err; uint64_t len; };
  const Want name_wants[] = {{1, d::ENOMEM_, 0}, {2, d::ENOMEM_, 2}, {3, d::ENOMEM_, 3}, {4, d::ENOMEM_, 3},
                             {6, d::ENOMEM_, 3}, {7, d::ENOMEM_, 7}, {8, 0, 8}, {9, 0, 8}};
  const Want format_wants[] = {{1, d::ENOMEM_, 0}, {3, d::ENOMEM_, 0}, {4, d::ENOMEM_, 4},
                               {5, d::ENOMEM_, 4}, {6, 0, 6}, {9, 0, 6}};
  for (int which : {1, 4}) {
    const Piece* pieces = which == 1 ? name : format;
    const size_t count = which == 1 ? name_count : 2;
    const Want* wants = which == 1 ? name_wants : format_wants;
    const size_t nwants = which == 1 ? sizeof name_wants / sizeof *name_wants : sizeof format_wants / sizeof *format_wants;
    const char* what_of = which == 1 ? "name" : "format";
    for (size_t i = 0; i < nwants; ++i) {
      char buf[16];
      memset(buf, '#', sizeof buf);
      uint64_t len = wants[i].cap;
      int e = write_pieces(reinterpret_cast<uint64_t>(buf), reinterpret_cast<uint64_t>(&len), pieces, count, copy_in,
                           copy_out);
      char what[96];
      snprintf(what, sizeof what, "%s of hw.ncpu into %zu bytes: errno %d, length %llu", what_of, wants[i].cap,
               wants[i].err, (unsigned long long)wants[i].len);
      bool ok = e == wants[i].err && len == wants[i].len && buf[wants[i].len] == '#';
      if (which == 1) ok = ok && !memcmp(buf, "hw.ncpu", wants[i].len < 7 ? wants[i].len : 7);
      check(ok, what);
    }
    uint64_t len = 0;
    char what[96];
    snprintf(what, sizeof what, "%s of hw.ncpu: the size asked", what_of);
    check(write_pieces(0, reinterpret_cast<uint64_t>(&len), pieces, count, copy_in, copy_out) == 0 &&
              len == (which == 1 ? 8u : 6u), what);
    char buf[16];
    snprintf(what, sizeof what, "%s of hw.ncpu: a buffer without a length is ENOMEM", what_of);
    check(write_pieces(reinterpret_cast<uint64_t>(buf), 0, pieces, count, copy_in, copy_out) == d::ENOMEM_, what);
  }
}

// Hold the guest counter at 1.75 seconds to exercise subsecond subtraction.
uint64_t idroid::commpage::absolute_time() { return kFrequency * 7 / 4; }

static int64_t wall_us() {
  timespec ts{};
  clock_gettime(CLOCK_REALTIME, &ts);
  return ts.tv_sec * 1000000LL + ts.tv_nsec / 1000;
}

static void test_boot_time() {
  using namespace idroid::trap;
  const int64_t before = wall_us();
  init_boot_session();
  const int64_t after = wall_us();
  const auto boot = g_boottime;
  const int64_t wall = boot.sec * 1000000 + boot.usec + 1750000;
  check(boot.usec >= 0 && boot.usec < 1000000 && before <= wall && wall <= after,
        "kern.boottime plus guest uptime matches wall time at boot");
  init_boot_session();
  check(boot.sec == g_boottime.sec && boot.usec == g_boottime.usec,
        "boot session initialization preserves the original timestamp");
}

// As kernel/signals.cpp: what the guest's own access would have had made ready is made ready
// (here one page, once), and any other fault in the copy ends it.
static uint8_t* g_late_page;
static void fault_handler(int sig, siginfo_t* si, void* ctx) {
  auto* uc = static_cast<ucontext_t*>(ctx);
  const uint64_t pc = uc->uc_mcontext.pc;
  const auto addr = reinterpret_cast<uint64_t>(si->si_addr), late = reinterpret_cast<uint64_t>(g_late_page);
  if (late && addr >= late && addr < late + static_cast<uint64_t>(getpagesize())) {
    mprotect(g_late_page, static_cast<size_t>(getpagesize()), PROT_READ | PROT_WRITE);
    g_late_page = nullptr;
    return;
  }
  if (pc >= reinterpret_cast<uint64_t>(idroid_guest_word_fault_lo) &&
      pc < reinterpret_cast<uint64_t>(idroid_guest_word_fault_hi)) {
    uc->uc_mcontext.pc = reinterpret_cast<uint64_t>(idroid_guest_word_recover);
    return;
  }
  signal(sig, SIG_DFL);
}

static void check_guest_copy() {
  using namespace idroid;
  const uint64_t old_hi = vm::g_guest_hi;
  vm::g_guest_hi = UINT64_MAX;
  const auto page = static_cast<size_t>(getpagesize());
  // One page that can be written, one that can only be read, one that is not there.
  auto* mem = static_cast<uint8_t*>(
      mmap(nullptr, 3 * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0));
  uint8_t local[80], back[80];
  for (size_t i = 0; i < sizeof local; ++i) local[i] = static_cast<uint8_t>(i * 7 + 1);
  bool exact = true;
  for (size_t at = 0; at < 9; ++at) {
    for (size_t n = 0; n <= 64; ++n) {
      memset(mem, 0xa5, 128);
      memset(back, 0xa5, sizeof back);
      const auto guest = reinterpret_cast<uint64_t>(mem + 8 + at);
      exact &= trap::copy_out(guest, local, n) && !memcmp(mem + 8 + at, local, n) && mem[7 + at] == 0xa5 &&
               mem[8 + at + n] == 0xa5;
      exact &= trap::copy_in(back + 1, guest, n) && !memcmp(back + 1, local, n) && back[0] == 0xa5 &&
               back[1 + n] == 0xa5;
    }
  }
  check(exact, "copy_in and copy_out move exactly the bytes asked for");

  memset(mem + page, 0x5a, page);
  mprotect(mem + page, page, PROT_READ);
  mprotect(mem + 2 * page, page, PROT_NONE);
  bool refused = true;
  for (size_t n = 1; n <= 40; ++n) {
    for (size_t inside = 0; inside < n; ++inside) {
      const auto ro = reinterpret_cast<uint64_t>(mem + page - inside);
      const auto none = reinterpret_cast<uint64_t>(mem + 2 * page - inside);
      refused &= !trap::copy_out(ro, local, n) && !trap::copy_in(back, none, n);
      refused &= trap::copy_in(back, ro, n);
    }
  }
  check(refused, "a copy that reaches a page it may not touch fails");
  check(mem[page] == 0x5a && mem[2 * page - 1] == 0x5a, "a read-only page keeps its bytes");

  // The page is made ready by the fault, as a cross-task mapping not touched yet is.
  const auto edge = reinterpret_cast<uint64_t>(mem + 2 * page - 5);
  mprotect(mem + page, page, PROT_READ | PROT_WRITE);
  g_late_page = mem + 2 * page;
  check(trap::copy_out(edge, local, 21) && !g_late_page && !memcmp(mem + 2 * page - 5, local, 21),
        "copy_out goes on where the fault handler makes the page ready");
  mprotect(mem + 2 * page, page, PROT_NONE);
  g_late_page = mem + 2 * page;
  check(trap::copy_in(back, edge, 21) && !g_late_page && !memcmp(back, local, 21),
        "copy_in goes on where the fault handler makes the page ready");

  // ikernel's own threads have no signal stack to take a fault on: none may be raised.
  guest_thread = false;
  mprotect(mem + 2 * page, page, PROT_NONE);
  g_late_page = mem + 2 * page;
  memset(back, 0, sizeof back);
  check(trap::copy_out(edge, local, 5) && trap::copy_in(back, edge, 5) && !memcmp(back, local, 5) &&
            !trap::copy_out(edge, local, 21) && !trap::copy_in(back, edge, 21) && g_late_page,
        "a thread without a guest copies, or fails, without a fault");
  g_late_page = nullptr;
  guest_thread = true;

  vm::g_guest_hi = reinterpret_cast<uint64_t>(mem) + 16;
  check(!trap::copy_in(back, reinterpret_cast<uint64_t>(mem) + 9, 8) &&
            !trap::copy_out(reinterpret_cast<uint64_t>(mem) + 9, local, 8) &&
            !trap::copy_in(back, vm::kGuestLo - 1, 1),
        "a range past the guest's is refused");
  munmap(mem, 3 * page);
  vm::g_guest_hi = old_hi;
}

static void test_hw_optional_features() {
  using namespace idroid::trap;
  const uint64_t old_hi = idroid::vm::g_guest_hi;
  idroid::vm::g_guest_hi = UINT64_MAX;
  struct Case {
    const char* name;
    int32_t expected;
  };
  const Case cases[] = {
      {"hw.optional.AdvSIMD", 1},
      {"hw.optional.AdvSIMD_HPFPCvt", hwcap(HWCAP_ASIMDHP)},
      {"hw.optional.arm.FEAT_FP", 1},
      {"hw.optional.arm.FEAT_AdvSIMD", 1},
      {"hw.optional.arm.FEAT_AES", hwcap(HWCAP_AES)},
      {"hw.optional.arm.FEAT_PMULL", hwcap(HWCAP_PMULL)},
      {"hw.optional.arm.FEAT_SHA1", hwcap(HWCAP_SHA1)},
      {"hw.optional.arm.FEAT_SHA256", hwcap(HWCAP_SHA2)},
      {"hw.optional.arm.FEAT_CRC32", hwcap(HWCAP_CRC32)},
      {"hw.optional.arm.FEAT_RDM", hwcap(HWCAP_ASIMDRDM)},
  };
  // Exercise an 8-byte int64_t buffer (as .NET's cpufeatures.c passes to sysctlbyname)
  // as well as a 4-byte int32_t buffer, and verify the returned length is 4 bytes.
  for (const auto& tc : cases) {
    const Entry* e = by_hw_optional_name(tc.name, strlen(tc.name));
    char what[96];
    snprintf(what, sizeof what, "%s exists and matches host HWCAP", tc.name);
    if (!e) {
      check(false, what);
      continue;
    }
    int64_t v64 = 0;
    uint64_t len = sizeof v64;
    auto r1 = read_value(*e, reinterpret_cast<uint64_t>(&v64), reinterpret_cast<uint64_t>(&len));
    int32_t v32 = -1;
    uint64_t len32 = sizeof v32;
    auto r2 = read_value(*e, reinterpret_cast<uint64_t>(&v32), reinterpret_cast<uint64_t>(&len32));
    check(!r1.err && len == 4 && v64 == tc.expected &&
              !r2.err && len32 == 4 && v32 == tc.expected,
          what);
  }
  idroid::vm::g_guest_hi = old_hi;
}

int main() {
  struct sigaction sa{};
  sa.sa_sigaction = fault_handler;
  sa.sa_flags = SA_SIGINFO | SA_NODEFER;
  sigaction(SIGSEGV, &sa, nullptr);
  sigaction(SIGBUS, &sa, nullptr);
  test_boot_time();
  test_hw_optional_features();
  auto make_copy_in = [](GuestMem* m) {
    return [m](void* dst, uint64_t src, size_t n) -> bool {
      if (m->fail_copy_in || src != kLenAddr || n != sizeof(uint64_t)) return false;
      memcpy(dst, &m->len_buf, n);
      return true;
    };
  };
  auto make_copy_out = [](GuestMem* m) {
    return [m](uint64_t dst, const void* src, size_t n) -> bool {
      if (dst == kLenAddr && n == sizeof(uint64_t)) {
        if (m->fail_copy_out_len) return false;
        memcpy(&m->len_buf, src, n);
        return true;
      }
      if (dst == kOidAddr && n <= sizeof(m->oid_buf)) {
        if (m->fail_copy_out_oid) return false;
        memcpy(m->oid_buf, src, n);
        return true;
      }
      return false;
    };
  };

  // 1. Both oldp and oldlenp NULL -> 0 (no crash).
  {
    GuestMem m;
    check(write_oid_reply(0, 0, m.oid_buf, 4, make_copy_in(&m), make_copy_out(&m)) == 0,
          "oldp=0 oldlenp=0 returns 0");
  }

  // 2. oldp non-NULL with oldlenp == 0 -> EFAULT.
  {
    GuestMem m;
    int oid = 42;
    check(write_oid_reply(kOidAddr, 0, &oid, sizeof oid, make_copy_in(&m), make_copy_out(&m)) == d::EFAULT_,
          "oldp!=0 oldlenp=0 returns EFAULT");
  }

  // 3. Size probe (oldp == 0, oldlenp != 0) writes required size without touching oldp.
  {
    GuestMem m;
    m.len_buf = 999;
    int oid[2] = {1, 21};
    int e = write_oid_reply(0, kLenAddr, oid, sizeof oid, make_copy_in(&m), make_copy_out(&m));
    check(e == 0, "size probe returns 0");
    check(m.len_buf == sizeof oid, "size probe writes required byte size");
  }

  // 4. Undersized buffer (cap < size) updates *oldlenp and returns ENOMEM without writing oid.
  {
    GuestMem m;
    m.len_buf = 4;
    m.oid_buf[0] = 0x55555555;
    int oid[2] = {1, 21};
    int e = write_oid_reply(kOidAddr, kLenAddr, oid, sizeof oid, make_copy_in(&m), make_copy_out(&m));
    check(e == d::ENOMEM_, "undersized buffer returns ENOMEM");
    check(m.len_buf == sizeof oid, "undersized buffer updates *oldlenp to needed size");
    check(m.oid_buf[0] == 0x55555555, "undersized buffer leaves oldp untouched");
  }

  // 5. Invalid guest pointers return EFAULT.
  {
    GuestMem m;
    m.len_buf = 8;
    int oid = 7;
    m.fail_copy_in = true;
    check(write_oid_reply(kOidAddr, kLenAddr, &oid, sizeof oid, make_copy_in(&m), make_copy_out(&m)) == d::EFAULT_,
          "bad oldlenp read returns EFAULT");

    m.fail_copy_in = false;
    m.fail_copy_out_len = true;
    check(write_oid_reply(kOidAddr, kLenAddr, &oid, sizeof oid, make_copy_in(&m), make_copy_out(&m)) == d::EFAULT_,
          "bad oldlenp write returns EFAULT");

    m.fail_copy_out_len = false;
    m.fail_copy_out_oid = true;
    check(write_oid_reply(kOidAddr, kLenAddr, &oid, sizeof oid, make_copy_in(&m), make_copy_out(&m)) == d::EFAULT_,
          "bad oldp write returns EFAULT");
  }

  // 6. Valid 5-word OID (e.g., kIfCountOid) copies exact bytes and updates *oldlenp.
  {
    GuestMem m;
    m.len_buf = sizeof(m.oid_buf);
    const int oid[5] = {4, 18, 0, 1, 1};
    int e = write_oid_reply(kOidAddr, kLenAddr, oid, sizeof oid, make_copy_in(&m), make_copy_out(&m));
    check(e == 0, "valid 5-word OID returns 0");
    check(m.len_buf == sizeof oid, "valid 5-word OID updates *oldlenp");
    check(memcmp(m.oid_buf, oid, sizeof oid) == 0, "valid 5-word OID bytes match");
  }

  check_guest_copy();
  check_procargs();
  check_name_and_format();
  if (failures) return 1;
  printf("all sysctltest checks passed\n");
  return 0;
}
