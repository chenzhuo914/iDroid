// SPDX-License-Identifier: GPL-3.0-or-later

// Host test of Mach thread_info (MIG_thread_info = 3612, kernel/mig.cpp + kernel/signals.cpp):
// verifies THREAD_BASIC_INFO (3), THREAD_IDENTIFIER_INFO (4), and THREAD_EXTENDED_INFO (5)
// on both the calling thread (RUSAGE_THREAD fast path) and a peer thread (/proc/self/task/<tid>),
// plus short-buffer, unknown-flavor, retired-thread, and invalid-kobject error handling.
//   scripts/test-host.sh
#include <pthread.h>
#include <signal.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <sys/uio.h>
#include <unistd.h>

#include <atomic>
#include <cerrno>
#include <cstdarg>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>

#include "../../kernel/ipc.h"
#include "../../kernel/iokit.h"
#include "../../kernel/memobj.h"
#include "../../kernel/mig.h"
#include "../../kernel/proc.h"
#include "../../kernel/signals.h"
#include "../../kernel/threads.h"
#include "../../kernel/vm.h"

namespace idroid {

uint32_t g_log_mask = 0;
char g_exe_path[1024] = "threadinfotest";

static int g_get_state_logs = 0;
static char g_last_get_state_log[128] = {};

void logf(const char* fmt, ...) {
  char buf[256];
  va_list ap;
  va_start(ap, fmt);
  vsnprintf(buf, sizeof buf, fmt, ap);
  va_end(ap);
  if (strncmp(buf, "ikernel: thread_get_state:", 26) == 0) {
    ++g_get_state_logs;
    snprintf(g_last_get_state_log, sizeof g_last_get_state_log, "%s", buf);
  }
  fprintf(stderr, "%s\n", buf);
}

[[noreturn]] void fatal(const char* fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  vfprintf(stderr, fmt, ap);
  va_end(ap);
  fputc('\n', stderr);
  abort();
}

// Stubs for unused subsystems referenced by other switch arms in mig.cpp / signals.cpp.
namespace vm {
int map_anon(uint64_t*, uint64_t, uint64_t, uint32_t, int) { return 1; }
int protect(uint64_t, uint64_t, int) { return 0; }
int deallocate(uint64_t, uint64_t) { return 0; }
bool write_held(uint64_t) { return false; }
uint64_t mapped_bytes() { return 0; }
int reclaim_allocate(uint32_t, uint32_t, uint64_t*, uint64_t*) { return 4; }
int reclaim_flush(uint32_t, uint64_t*, uint64_t*) { return 4; }
int reclaim_resize(uint32_t, uint64_t*, uint64_t*) { return 4; }
int reclaim_query(uint64_t*, uint64_t*) { return 4; }
}  // namespace vm

namespace ipc {
int current_task() { return 0; }
int32_t pid_of_task(int t) { return t == 3 ? 4242 : (t == 0 ? getpid() : -1); }
uint32_t task_port_name(int, int32_t) { return 0; }
int host_special_get(int, uint32_t*) { return 4; }
uint32_t io_main_port() { return 0; }
int host_special_set(int, uint32_t) { return 0; }
int special_port_get(int, int, uint32_t*) { return 4; }
int special_port_set(int, int, uint32_t) { return 0; }
uint32_t semaphore_create(int32_t) { return 0; }
uint64_t semaphore_destroy(uint32_t) { return 0; }
void eventlink_create(uint32_t[2]) {}
uint64_t eventlink_destroy(uint32_t) { return 0; }
uint64_t eventlink_associate(uint32_t, uint8_t) { return 0; }
int registered_get(int, int, uint32_t*) { return 4; }
int registered_set(int, int, uint32_t) { return 0; }
static int exc_calls = 0;
static ExcTarget exc_last_target = ExcTarget::kHost;
static uint64_t exc_last_tid = 0;
static int32_t exc_last_pid = -1;
static uint32_t exc_last_mask = 0, exc_last_port = 0;
static int32_t exc_last_beh = 0, exc_last_flv = 0, exc_rc = 0;
static ExceptionPorts exc_reply{};
int exception_ports_get(ExcTarget target, uint64_t tid, int32_t pid, uint32_t mask, ExceptionPorts* out) {
  ++exc_calls;
  exc_last_target = target;
  exc_last_tid = tid;
  exc_last_pid = pid;
  exc_last_mask = mask;
  if (exc_rc) return exc_rc;
  *out = exc_reply;
  return 0;
}
int exception_ports_set(ExcTarget target, uint64_t tid, int32_t pid, uint32_t mask, uint32_t port,
                        int32_t beh, int32_t flv) {
  ++exc_calls;
  exc_last_target = target;
  exc_last_tid = tid;
  exc_last_pid = pid;
  exc_last_mask = mask;
  exc_last_port = port;
  exc_last_beh = beh;
  exc_last_flv = flv;
  return exc_rc;
}
int exception_ports_swap(ExcTarget target, uint64_t tid, int32_t pid, uint32_t mask, uint32_t port,
                         int32_t beh, int32_t flv, ExceptionPorts* out) {
  ++exc_calls;
  exc_last_target = target;
  exc_last_tid = tid;
  exc_last_pid = pid;
  exc_last_mask = mask;
  exc_last_port = port;
  exc_last_beh = beh;
  exc_last_flv = flv;
  if (exc_rc) return exc_rc;
  *out = exc_reply;
  return 0;
}
int port_deallocate(uint32_t) { return 0; }
static int port_destroy_calls = 0;
static int port_destroy_task = -1;
static uint32_t port_destroy_name = 0;
static int32_t port_destroy_pid = -1;
static int port_destroy_rc = 0;
int port_destroy(int task, uint32_t name, int32_t expected_pid) {
  ++port_destroy_calls;
  port_destroy_task = task;
  port_destroy_name = name;
  port_destroy_pid = expected_pid;
  return port_destroy_rc;
}
int port_get_refs(int, uint32_t, uint32_t, uint32_t*) { return 4; }
int port_get_context(uint32_t, uint64_t*) { return 4; }
int port_set_context(uint32_t, uint64_t) { return 0; }
int port_peek(int, int32_t, uint32_t, uint32_t, uint32_t*, uint32_t*, int32_t*, uint8_t*, uint32_t*) { return 5; }
static int set_attr_calls = 0;
static uint32_t set_attr_name = 0, set_attr_cnt = 0;
static int32_t set_attr_flavor = 0, set_attr_val = 0, set_attr_rc = 0;
int port_set_attributes(uint32_t name, int32_t flavor, const int32_t* info, uint32_t count) {
  ++set_attr_calls;
  set_attr_name = name;
  set_attr_flavor = flavor;
  set_attr_cnt = count;
  set_attr_val = (info && count > 0) ? info[0] : -1;
  return set_attr_rc;
}
static int extract_calls = 0;
static int extract_task = -1;
static int32_t extract_pid = -1;
static uint32_t extract_name = 0, extract_disp = 0;
static int extract_rc = 0;
int port_extract_right(int task, int32_t expected_pid, uint32_t name, uint32_t disposition,
                       uint32_t* out_name, uint32_t* out_disposition) {
  ++extract_calls;
  extract_task = task;
  extract_pid = expected_pid;
  extract_name = name;
  extract_disp = disposition;
  if (extract_rc) return extract_rc;
  if (task == 0) {  // current_task(): checked only, the reply takes the right as it stands
    *out_name = name;
    *out_disposition = disposition;
    return 0;
  }
  *out_name = 0x7703;
  *out_disposition = 16;  // MOVE_RECEIVE
  return 0;
}
static uint32_t test_kobj_port = 0;
static mig::Kobj test_kobj_kind = mig::Kobj::kNone;
static uint64_t test_kobj_data = 0;
mig::Kobj kobject_of(uint32_t name, uint64_t* data) {
  if (test_kobj_port && name == test_kobj_port) {
    if (data) *data = test_kobj_data;
    return test_kobj_kind;
  }
  return mig::Kobj::kNone;
}
uint32_t kobject_port(mig::Kobj, uint64_t) { return 0; }
void kobject_destroy(uint32_t) {}
void kobject_destroy_key(uint64_t) {}
static uint32_t owned_thread;
static uint32_t owned_self;
// A thread's port as copyout_send hands it out again after the thread dropped its own right:
// another name for the same port, which has the same key.
static uint32_t remap_from, remap_to;
uint64_t kobject_key(uint32_t name, mig::Kobj kind) {
  if (!name || kind != mig::Kobj::kThread) return 0;
  if (remap_to && name == remap_to) return (1ull << 32) | remap_from;
  return name == owned_thread || name == owned_self ? (1ull << 32) | name : 0;
}
uint32_t kobject_copyout_send(uint64_t key, mig::Kobj kind) {
  if (!key || kind != mig::Kobj::kThread) return 0;
  uint32_t name = static_cast<uint32_t>(key);
  return remap_to && name == remap_from ? remap_to : name;
}
void processor_set_counts(uint32_t& tasks, uint32_t& threads) { tasks = 1; threads = 1; }
bool port_space_basic_info(int, uint32_t& table_size, uint32_t& inuse) { table_size = 0; inuse = 0; return false; }
void set_reclaim_buffer(uint64_t, uint64_t) {}
bool get_reclaim_buffer(int, uint64_t*, uint64_t*) { return false; }
}  // namespace ipc

namespace threads {
int spawn_state(const GuestState&, uint32_t) { return EAGAIN; }
}  // namespace threads

namespace proc {
int32_t self_pid() { return getpid(); }
void stay_if_ending() {}
int32_t asid_of_pid(int32_t) { return 100000; }
bool cred_of_pid(int32_t, Cred*) { return false; }
bool dyld_info_of_pid(int32_t, uint64_t*, uint64_t*) { return false; }
Cred& cred() { static Cred c{}; return c; }
int32_t host_pid_of(int32_t p) { return p == getpid() ? getpid() : -1; }
int task_of_pid(int32_t) { return -1; }
static MemoryPressure pressure{80, false};
static int host_reads;
static constexpr uint64_t kFreeBytes = 4096;
MemoryPressure memory_pressure() { return pressure; }
bool host_mem_available_bytes(uint64_t* out) {
  ++host_reads;
  *out = kFreeBytes;
  return true;
}
int task_suspend_resume(int, bool) { return 0; }
static TaskSuppressionPolicy g_sup{};
static bool g_sup_ok = false;
bool task_role_of_pid(int32_t pid, int32_t* role) {
  if (!g_sup_ok || pid != 42) return false;
  if (role) *role = 0;
  return true;
}
bool set_task_role_of_pid(int32_t, int32_t) { return false; }
bool task_suppression_of_pid(int32_t pid, TaskSuppressionPolicy* out) {
  if (!g_sup_ok || pid != 42) return false;
  *out = g_sup;
  return true;
}
bool set_task_suppression_of_pid(int32_t pid, const TaskSuppressionPolicy& policy) {
  if (!g_sup_ok || pid != 42) return false;
  g_sup = policy;
  return true;
}
bool crash_report(int, int, uint64_t, uint64_t, uint64_t, uint64_t) { return false; }
int darwin_signal_to_linux(int s) { return s; }
void note_exit(int) {}
}  // namespace proc

namespace memobj {
int make_entry(uint64_t*, uint64_t, uint32_t, uint32_t, uint32_t*) { return 4; }
int map_entry(uint64_t, uint64_t*, uint64_t, uint64_t, uint32_t, uint64_t, bool, int) { return 4; }
int map_entry_remote(int, uint64_t, uint64_t*, uint64_t, uint64_t, uint32_t, uint64_t, bool, int) {
  return 4;
}
static int remap_calls = 0;
static int remap_remote_calls = 0;
static int remap_last_target = -1;
static bool remap_last_inout = false;
static int remap_last_in_cur = 0, remap_last_in_max = 0;
static uint32_t remap_last_flags = 0;
int remap_remote(int t, uint64_t* addr, uint64_t, uint64_t, uint32_t flags, uint64_t, bool,
                 int* cur, int* max, bool prot_inout) {
  ++remap_remote_calls;
  remap_last_target = t;
  remap_last_flags = flags;
  remap_last_inout = prot_inout;
  remap_last_in_cur = *cur;
  remap_last_in_max = *max;
  *addr += 0x1000;
  return 0;
}
int remap(uint64_t* addr, uint64_t, uint64_t, uint32_t flags, uint64_t, bool, int* cur, int* max,
          bool prot_inout) {
  ++remap_calls;
  remap_last_flags = flags;
  remap_last_inout = prot_inout;
  remap_last_in_cur = *cur;
  remap_last_in_max = *max;
  *addr += 0x2000;
  return 0;
}
int vm_copy(uint64_t, uint64_t, uint64_t) { return 4; }
Ledger ledger_of(uint64_t) { return Ledger::kNone; }
int logical_prot(uint64_t, int p) { return p; }
bool cow_fault(uint64_t) { return false; }
bool prepare_write(uint64_t, uint64_t) { return false; }
static Region test_region{};
bool region(uint64_t addr, Region* out) {
  if (!test_region.hi || addr >= test_region.hi) return false;
  *out = test_region;
  return true;
}
bool region_from_maps_fd(int, uint64_t, Region*) { return false; }
}  // namespace memobj

namespace identity {
static bool g_mac = false;
bool ios() { return !g_mac; }
bool mac() { return g_mac; }
}  // namespace identity

namespace iokit {
static int direct_count;
// Exercise the real MIG writer with both the legacy and the direct IOKit path.
bool serve(mig::Kobj, const mig::Request& rq, mig::ReplySpec& out) {
  if (rq.id != 2865 && rq.id != 2866) return false;
  const uint8_t bytes[] = {9, 0, 1};
  const uint64_t scalar = 0x1122334455667788ull;
  if (rq.remote == 1) {
    out.inband(bytes, sizeof bytes);
    out.u32(1);
    out.u64(scalar);
    out.u64(0);
  } else {
    out.method_output(bytes, sizeof bytes, &scalar, 1, 0);
    if (out.method.written) ++direct_count;
  }
  return true;
}
}  // namespace iokit

namespace kevent {
void dump_state() {}
}  // namespace kevent

namespace trap {
void dispatch(Ctx&, int) {}
void task_counters(int, uint8_t (&)[96], bool) {}
bool copy_out(uint64_t dst, const void* src, size_t n) {
  if (!vm::range_in_guest(dst, n)) return false;
  iovec local{const_cast<void*>(src), n}, remote{reinterpret_cast<void*>(dst), n};
  return process_vm_writev(getpid(), &local, 1, &remote, 1, 0) == static_cast<ssize_t>(n);
}
int translate_signal(int s) { return s; }
bool deliver_signal(int, const siginfo_t*, ucontext_t*) { return false; }
AuditIdentity audit_identity_of_pid(int32_t pid) { return {proc::asid_of_pid(pid), -1}; }
bool entitlement(const char*, const char*, char*, size_t) { return false; }
}  // namespace trap

namespace loader {
struct CrashInfo { uint64_t addr; const char* name; };
int crash_infos(CrashInfo*, int) { return 0; }
bool image_at(uint64_t, char*, size_t, uint64_t*) { return false; }
}  // namespace loader

namespace isa {
bool emulate(ucontext_t*, uint32_t) { return false; }
}  // namespace isa

namespace isa_compat {
void note_copy(uint64_t, uint64_t, uint64_t) {}
}  // namespace isa_compat

namespace commpage {
uint64_t absolute_time() { return 0; }
}  // namespace commpage

namespace threads {
static int policy_calls = 0;
static uint32_t policy_port = 0;
static qos_nice::PolicyAction policy_last{};
bool qos_nice_apply_policy(uint32_t port, qos_nice::PolicyAction act) {
  ++policy_calls;
  policy_port = port;
  policy_last = act;
  return true;
}
}  // namespace threads

}  // namespace idroid

using namespace idroid;

static int failures = 0;

static void check(bool ok, const char* what) {
  if (!ok) {
    printf("FAIL %s\n", what);
    ++failures;
  } else {
    printf("ok   %s\n", what);
  }
}

static constexpr uint32_t kMigThreadInfo = 3612;
static constexpr int32_t kKernSuccess = 0;
static constexpr int32_t kKernInvalidArgument = 4;
static constexpr int32_t kKernFailure = 5;

struct ReplyView {
  uint32_t id = 0;
  int32_t ret = -1;
  uint32_t count = 0;
  uint32_t words[128] = {};
};

static bool call_thread_info(uint32_t port, mig::Kobj kind, int32_t flavor, uint32_t count,
                             uint32_t payload_bytes, ReplyView* out, uint32_t id = kMigThreadInfo) {
  uint8_t body[16] = {};
  static const uint8_t kNdr[8] = {0, 0, 0, 0, 1, 0, 0, 0};
  memcpy(body, kNdr, 8);
  memcpy(body + 8, &flavor, 4);
  memcpy(body + 12, &count, 4);

  mig::Request rq{};
  rq.size = 24 + 8 + payload_bytes;
  rq.remote = port;
  rq.local = 0x2003;
  rq.id = id;
  rq.body = body;
  if (!mig::parse(rq)) return false;

  trap::Ctx ctx{};
  uint8_t reply[1024] = {};
  uint32_t rsize = 0;
  uint64_t notifier = 0;
  mig::serve(ctx, kind, rq, reply, sizeof reply, &rsize, &notifier);
  if (rsize < 36) return false;
  memcpy(&out->id, reply + 20, 4);
  memcpy(&out->ret, reply + 32, 4);
  if (out->ret == kKernSuccess) {
    if (rsize < 40) return false;
    memcpy(&out->count, reply + 36, 4);
    if (out->count > 128 || rsize < 40 + 4 * out->count) return false;
    memcpy(out->words, reply + 40, 4 * out->count);
  }
  return true;
}

struct PeerState {
  static constexpr uint32_t kPort = 0x5103;
  static constexpr uint64_t kTsd = 0x16f056780ull;
  std::atomic<bool> ready{false};
  std::atomic<bool> stop{false};
  std::atomic<ThreadHost*> th{nullptr};
  std::atomic<int32_t> tid{0};
};

static void* peer_main(void* arg) {
  auto* p = static_cast<PeerState*>(arg);
  prctl(PR_SET_NAME, "peer ) worker", 0, 0, 0);
  ThreadHost* th = thread_prepare();
  th->tsd = PeerState::kTsd;
  __atomic_store_n(&th->thread_port, PeerState::kPort, __ATOMIC_RELEASE);
  p->tid.store(th->host_tid, std::memory_order_release);
  p->th.store(th, std::memory_order_release);
  p->ready.store(true, std::memory_order_release);
  while (!p->stop.load(std::memory_order_acquire)) usleep(1000);
  thread_retire();
  return nullptr;
}

static void check_method_replies() {
  for (uint32_t id : {2865u, 2866u}) {
    for (unsigned cap = 0; cap <= 80; ++cap) {
      uint8_t reply[2][80];
      memset(reply, 0xa5, sizeof reply);
      uint32_t sizes[2]{};
      iokit::direct_count = 0;
      for (int i = 0; i < 2; ++i) {
        mig::Request rq{};
        rq.id = id;
        rq.local = 0x2003;
        rq.remote = i + 1;
        trap::Ctx ctx{};
        uint64_t notifier = 0;
        mig::serve(ctx, mig::Kobj::kIoConnect, rq, reply[i], cap, &sizes[i], &notifier);
      }
      if (sizes[0] != 64 || sizes[1] != sizes[0] || memcmp(reply[0], reply[1], 80) ||
          iokit::direct_count != (cap >= 64)) {
        check(false, "IOConnect reply and trailer");
        return;
      }
    }
  }
  check(true, "IOConnect reply and trailer");
}

// Both os_proc_available_memory and TASK_VM_INFO use the same RSS budget.
// A missing MemAvailable must not publish zero or skip the host cap.
static void check_budget(long available, int expected_level, bool capped) {
  proc::pressure = proc::pressure.sample(10000, available);
  check(proc::memorystatus_level() == expected_level, "guest pressure reading");
  proc::host_reads = 0;
  const uint64_t self = mig::self_limit_bytes_remaining();
  check(capped ? self == proc::kFreeBytes : self > proc::kFreeBytes, "self memory budget");
  check(proc::host_reads == (capped ? 1 : 0), "self fallback count");

  ReplyView reply{};
  proc::host_reads = 0;
  constexpr uint32_t kTaskPort = 0x4003, kTaskInfo = 3405;
  check(call_thread_info(kTaskPort, mig::Kobj::kTask, 22, 93, 8, &reply, kTaskInfo) &&
            reply.id == kTaskInfo + 100 && reply.ret == kKernSuccess && reply.count == 93,
        "TASK_VM_INFO reply");
  uint64_t remaining = 0;
  memcpy(&remaining, reply.words + 336 / 4, sizeof remaining);
  check(capped ? remaining == proc::kFreeBytes : remaining > proc::kFreeBytes, "task memory budget");
  check(proc::host_reads == (capped ? 1 : 0), "task fallback count");
}

static void check_resident_pages() {
  constexpr size_t page = 16384;
  void* storage = mmap(nullptr, 3 * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (storage == MAP_FAILED) {
    check(false, "allocate test region");
    return;
  }
  const uint64_t base = (reinterpret_cast<uint64_t>(storage) + page - 1) & ~(page - 1);
  auto* bytes = reinterpret_cast<volatile unsigned char*>(base);
  bytes[4096] = 1;
  bytes[8192] = 2;  // same guest page
  bytes[2 * page - 1] = 3;
  auto query = [&](bool shared, uint32_t count) {
    memobj::test_region = {base, base + 2 * page, 0, 3, shared};
    uint32_t body[] = {0, 1, 0, 0, 12, count};
    memcpy(body + 2, &base, 8);
    mig::Request rq{};
    rq.id = 4816;
    rq.size = 24 + sizeof body;
    rq.remote = 0x4003;
    rq.local = 0x2003;
    rq.body = reinterpret_cast<uint8_t*>(body);
    if (!mig::parse(rq)) return false;
    trap::Ctx ctx{};
    uint32_t reply[32] = {}, size = 0;
    uint64_t notifier = 0;
    mig::serve(ctx, mig::Kobj::kTask, rq, reinterpret_cast<uint8_t*>(reply), sizeof reply, &size, &notifier);
    if (count < 5) return size == 36 && reply[8] == kKernInvalidArgument;
    return size == 88 && reply[6] == 1 && reply[7] == 0 && reply[16] == 5 &&
           reply[19] == (shared ? 0u : 2u) && reply[20] == (shared ? 2u : 0u) &&
           reply[21] == (shared ? 4u : 2u);
  };
  check(query(false, 5) && query(true, 16) && query(false, 4), "VM_REGION_TOP_INFO guest resident pages");
  memobj::test_region = {};
  munmap(storage, 3 * page);
}

// Exercise the complete wire reply, including the exact 15-word shape Office
// uses. Legacy caller capacities select an XNU struct revision, not an
// arbitrary truncation of either vm_statistics layout.
static void check_host_vm_info() {
  constexpr uint32_t kHostPort = 0x103, kHostStatistics = 216, kHostInfo = 200;
  constexpr int32_t kVmInfo = 2;
  struct { uint32_t capacity, count; } specs[] = {{11, 0}, {12, 12}, {13, 12}, {14, 14}, {15, 15}, {128, 15}};
  for (const auto& spec : specs) {
    ReplyView reply{};
    check(call_thread_info(kHostPort, mig::Kobj::kHost, kVmInfo, spec.capacity, 8, &reply, kHostStatistics) &&
              reply.id == kHostStatistics + 100 &&
              reply.ret == (spec.count ? kKernSuccess : kKernFailure) && reply.count == spec.count,
          "host_statistics HOST_VM_INFO wire layout");
    if (spec.count)
      check(uint64_t{reply.words[0]} + reply.words[1] + reply.words[2] + reply.words[3] > 0,
            "host_statistics HOST_VM_INFO has real page counts");
  }
  ReplyView reply{};
  check(call_thread_info(kHostPort, mig::Kobj::kHost, kVmInfo, 15, 8, &reply, kHostInfo) &&
            reply.id == kHostInfo + 100 &&
            reply.ret == kKernInvalidArgument,
        "host_info flavor 2 is not HOST_VM_INFO");

  constexpr uint32_t kHostStatistics64 = 219;
  constexpr int32_t kVmInfo64 = 4;
  const struct { uint32_t capacity, count; } specs64[] = {
      {23, 0}, {24, 24}, {25, 24}, {37, 24}, {38, 38}, {39, 38}, {40, 40}, {128, 40}};
  for (const auto& spec : specs64) {
    reply = {};
    check(call_thread_info(kHostPort, mig::Kobj::kHost, kVmInfo64, spec.capacity, 8, &reply, kHostStatistics64) &&
              reply.id == kHostStatistics64 + 100 &&
              reply.ret == (spec.count ? kKernSuccess : kKernFailure) && reply.count == spec.count,
          "host_statistics64 HOST_VM_INFO64 wire layout");
    if (spec.count)
      check(uint64_t{reply.words[0]} + reply.words[1] + reply.words[2] + reply.words[3] > 0,
            "host_statistics64 HOST_VM_INFO64 has real page counts");
  }
  reply = {};
  check(call_thread_info(kHostPort, mig::Kobj::kHost, kVmInfo64, 40, 8, &reply, kHostStatistics) &&
            reply.ret == kKernInvalidArgument,
        "host_statistics cannot return HOST_VM_INFO64");
  reply = {};
  check(call_thread_info(kHostPort, mig::Kobj::kHost, kVmInfo, 15, 8, &reply, kHostStatistics64) &&
            reply.ret == kKernSuccess && reply.count == 15,
        "host_statistics64 returns legacy HOST_VM_INFO as 32-bit words");
}

int main() {
  check_method_replies();
  check_resident_pages();
  check_host_vm_info();
  constexpr uint32_t kSelfPort = 0x5003;
  constexpr uint64_t kSelfTsd = 0x16f012340ull;
  prctl(PR_SET_NAME, "twoyi-test", 0, 0, 0);
  ThreadHost* self = thread_prepare();
  self->tsd = kSelfTsd;
  __atomic_store_n(&self->thread_port, kSelfPort, __ATOMIC_RELEASE);

  check_budget(6000, 60, false);
  check_budget(-1, 60, true);  // MemTotal only
  check_budget(-1, 60, true);
  check_budget(2500, 25, false);
  check_budget(2499, 24, true);
  check_budget(7000, 70, false);

  // 1. Self THREAD_BASIC_INFO (flavor 3, count 10), including larger input count.
  ReplyView r1{};
  check(call_thread_info(kSelfPort, mig::Kobj::kThread, 3, 10, 8, &r1), "self basic reply parsed");
  check(r1.id == kMigThreadInfo + 100, "self basic reply id");
  check(r1.ret == kKernSuccess && r1.count == 10, "self basic KERN_SUCCESS count 10");
  int32_t b1[10];
  memcpy(b1, r1.words, sizeof b1);
  check(b1[0] >= 0 && b1[1] >= 0 && b1[1] < 1000000, "self basic user_time range");
  check(b1[2] >= 0 && b1[3] >= 0 && b1[3] < 1000000, "self basic system_time range");
  check(b1[5] == 1 && b1[6] == 1 && b1[8] == 0, "self basic policy=TIMESHARE state=RUNNING susp=0");

  // Burn some user CPU and verify CPU sample stays valid and monotonic.
  volatile uint64_t sink = 0;
  for (uint64_t i = 0; i < 2000000; ++i) sink = sink + i;
  (void)sink;

  ReplyView r2{};
  check(call_thread_info(kSelfPort, mig::Kobj::kThread, 3, 32, 8, &r2), "self basic oversized count parsed");
  check(r2.ret == kKernSuccess && r2.count == 10, "self basic oversized count clamped to 10");
  int32_t b2[10];
  memcpy(b2, r2.words, sizeof b2);
  uint64_t t1 = static_cast<uint64_t>(b1[0]) * 1000000ull + static_cast<uint64_t>(b1[1]) +
                static_cast<uint64_t>(b1[2]) * 1000000ull + static_cast<uint64_t>(b1[3]);
  uint64_t t2 = static_cast<uint64_t>(b2[0]) * 1000000ull + static_cast<uint64_t>(b2[1]) +
                static_cast<uint64_t>(b2[2]) * 1000000ull + static_cast<uint64_t>(b2[3]);
  check(t2 >= t1, "self basic CPU time monotonic");

  // 2. Self THREAD_IDENTIFIER_INFO (flavor 4, count 6; oversized count preserved like XNU).
  ReplyView rid{};
  check(call_thread_info(kSelfPort, mig::Kobj::kThread, 4, 6, 8, &rid), "self identifier parsed");
  check(rid.ret == kKernSuccess && rid.count == 6, "self identifier KERN_SUCCESS count 6");
  uint64_t ids[3];
  memcpy(ids, rid.words, sizeof ids);
  check(ids[0] == static_cast<uint64_t>(gettid()), "self identifier thread_id == host tid");
  check(ids[1] == kSelfTsd && ids[2] == 0, "self identifier thread_handle == tsd");

  ReplyView rid_big{};
  check(call_thread_info(kSelfPort, mig::Kobj::kThread, 4, 32, 8, &rid_big),
        "self identifier oversized parsed");
  check(rid_big.ret == kKernSuccess && rid_big.count == 32,
        "self identifier oversized count preserved (matches XNU)");

  // 3. Self THREAD_EXTENDED_INFO (flavor 5, count 28).
  ReplyView rext{};
  check(call_thread_info(kSelfPort, mig::Kobj::kThread, 5, 28, 8, &rext), "self extended parsed");
  check(rext.ret == kKernSuccess && rext.count == 28, "self extended KERN_SUCCESS count 28");
  const uint8_t* eb = reinterpret_cast<const uint8_t*>(rext.words);
  uint64_t ext_ns[2];
  memcpy(ext_ns, eb, sizeof ext_ns);
  check(ext_ns[0] + ext_ns[1] >= t2 * 1000ull, "self extended CPU time in nanoseconds >= basic");
  int32_t ext_meta[8];
  memcpy(ext_meta, eb + 16, sizeof ext_meta);
  check(ext_meta[1] == 1 && ext_meta[2] == 1 && ext_meta[5] == 31 && ext_meta[7] == 63,
        "self extended policy/state/pri");
  check(strcmp(reinterpret_cast<const char*>(eb + 48), "twoyi-test") == 0, "self extended name");

  // 4. Peer thread (/proc/self/task/<tid>/stat + comm + suspended state + retired).
  PeerState peer{};
  pthread_t pt{};
  int prc = create_host_thread(&pt, nullptr, peer_main, &peer);
  check(prc == 0, "peer thread created");
  if (prc != 0) fatal("create_host_thread failed: %d", prc);
  while (!peer.ready.load(std::memory_order_acquire)) usleep(500);

  ReplyView pb{};
  check(call_thread_info(PeerState::kPort, mig::Kobj::kThread, 3, 10, 8, &pb), "peer basic parsed");
  check(pb.ret == kKernSuccess && pb.count == 10, "peer basic KERN_SUCCESS count 10");
  int32_t pbi[10];
  memcpy(pbi, pb.words, sizeof pbi);
  check(pbi[0] >= 0 && pbi[1] >= 0 && pbi[1] < 1000000 && pbi[2] >= 0 && pbi[3] >= 0 && pbi[3] < 1000000,
        "peer basic CPU time range");
  check(pbi[5] == 1 && (pbi[6] == 1 || pbi[6] == 3) && pbi[8] == 0, "peer basic running/waiting");

  ReplyView sched{};
  check(call_thread_info(PeerState::kPort, mig::Kobj::kThread, 10, 5, 8, &sched) &&
        sched.ret == kKernInvalidArgument, "timeshare requires a live local send right");
  ipc::owned_thread = PeerState::kPort;
  check(call_thread_info(PeerState::kPort, mig::Kobj::kThread, 10, 32, 8, &sched) &&
        sched.ret == kKernSuccess && sched.count == 5 && sched.words[0] == 63 && sched.words[1] == 31 &&
        sched.words[2] == 31 && !sched.words[3] && sched.words[4] == ~0u, "peer timeshare defaults");
  check(call_thread_info(PeerState::kPort, mig::Kobj::kThread, 10, 4, 8, &sched) &&
        sched.ret == kKernInvalidArgument, "timeshare short count rejected");

  ReplyView pidr{};
  check(call_thread_info(PeerState::kPort, mig::Kobj::kThread, 4, 6, 8, &pidr), "peer identifier parsed");
  check(pidr.ret == kKernSuccess && pidr.count == 6, "peer identifier KERN_SUCCESS count 6");
  uint64_t pids[3];
  memcpy(pids, pidr.words, sizeof pids);
  check(pids[0] == static_cast<uint64_t>(peer.tid.load()) && pids[1] == PeerState::kTsd,
        "peer identifier matches tid/tsd");

  ReplyView pext{};
  check(call_thread_info(PeerState::kPort, mig::Kobj::kThread, 5, 28, 8, &pext), "peer extended parsed");
  check(pext.ret == kKernSuccess && pext.count == 28, "peer extended KERN_SUCCESS count 28");
  uint64_t pext_ns[2];
  memcpy(pext_ns, pext.words, sizeof pext_ns);
  uint64_t pt1 = static_cast<uint64_t>(pbi[0]) * 1000000ull + static_cast<uint64_t>(pbi[1]) +
                 static_cast<uint64_t>(pbi[2]) * 1000000ull + static_cast<uint64_t>(pbi[3]);
  check(pext_ns[0] + pext_ns[1] >= pt1 * 1000ull, "peer extended CPU time in nanoseconds >= basic");
  check(strcmp(reinterpret_cast<const char*>(pext.words) + 48, "peer ) worker") == 0, "peer extended name");

  // Unrecoverable procfs sampling failure (EMFILE) on a live peer must return KERN_FAILURE,
  // not fabricated zero CPU times / running state.
  struct rlimit orig_nofile{};
  if (getrlimit(RLIMIT_NOFILE, &orig_nofile) == 0) {
    struct rlimit zero_nofile = orig_nofile;
    zero_nofile.rlim_cur = 0;
    if (setrlimit(RLIMIT_NOFILE, &zero_nofile) == 0) {
      ReplyView pfail{};
      bool parsed = call_thread_info(PeerState::kPort, mig::Kobj::kThread, 3, 10, 8, &pfail);
      (void)setrlimit(RLIMIT_NOFILE, &orig_nofile);
      check(parsed && pfail.ret == kKernFailure, "live peer stat EMFILE returns KERN_FAILURE");
    }
  }

  // Suspended thread reports TH_STATE_STOPPED (2) and suspend_count == 1.
  ThreadHost* pth = peer.th.load(std::memory_order_acquire);
  __atomic_store_n(&pth->suspend_count, 1, __ATOMIC_SEQ_CST);
  ReplyView psusp{};
  check(call_thread_info(PeerState::kPort, mig::Kobj::kThread, 3, 10, 8, &psusp), "peer suspended parsed");
  int32_t psbi[10];
  memcpy(psbi, psusp.words, sizeof psbi);
  check(psusp.ret == kKernSuccess && psbi[6] == 2 && psbi[8] == 1, "peer suspended state=STOPPED susp=1");
  __atomic_store_n(&pth->suspend_count, 0, __ATOMIC_SEQ_CST);

  // 4a. task_threads (MIG 3402): an OOL array of send rights, one per live thread of this task.
  {
    ipc::owned_self = kSelfPort;
    auto task_threads = [&](mig::Kobj kind, uint64_t task, uint32_t* count, uint32_t out[8], uint8_t* dtype,
                            uint8_t* ddisp, uint32_t* ret) {
      uint8_t body[8] = {0, 0, 0, 0, 1, 0, 0, 0};
      mig::Request rq{};
      rq.size = 24 + 8;
      rq.remote = 0x2003;
      rq.local = 0x2003;
      rq.id = 3402;
      rq.body = body;
      if (!mig::parse(rq)) return false;
      rq.kobj_data = task;
      trap::Ctx ctx{};
      uint8_t reply[256] = {};
      uint32_t rsize = 0;
      uint64_t notifier = 0;
      mig::serve(ctx, kind, rq, reply, sizeof reply, &rsize, &notifier);
      uint32_t bits;
      memcpy(&bits, reply, 4);
      if (!(bits & 0x80000000u)) {
        if (rsize < 36) return false;
        memcpy(ret, reply + 32, 4);
        *count = 0;
        return true;
      }
      uint32_t ndesc, dcount, cnt2;
      uint64_t addr;
      memcpy(&ndesc, reply + 24, 4);
      memcpy(&addr, reply + 28, 8);
      *ddisp = reply[38];
      *dtype = reply[39];
      memcpy(&dcount, reply + 40, 4);
      if (rsize < 56) return false;
      memcpy(&cnt2, reply + 52, 4);
      *ret = (ndesc == 1 && dcount == cnt2) ? 0 : 0xffffffffu;
      *count = dcount;
      for (uint32_t i = 0; i < dcount && i < 8; ++i) out[i] = reinterpret_cast<const uint32_t*>(addr)[i];
      return true;
    };
    auto has = [](const uint32_t* a, uint32_t n, uint32_t v) {
      for (uint32_t i = 0; i < n; ++i)
        if (a[i] == v) return true;
      return false;
    };
    uint32_t names[8] = {}, cnt = 0, ret = 99;
    uint8_t dtype = 0, ddisp = 0;
    check(task_threads(mig::Kobj::kTask, 0, &cnt, names, &dtype, &ddisp, &ret) && ret == 0,
          "task_threads complex reply parsed");
    check(dtype == 2 && ddisp == 17, "task_threads descriptor is OOL ports, MOVE_SEND");
    check(cnt == 2 && has(names, cnt, kSelfPort) && has(names, cnt, PeerState::kPort),
          "task_threads lists exactly the self and peer thread ports");
    printf("     task_threads count %u names %#x %#x\n", cnt, names[0], names[1]);
    uint32_t c2 = 7, r2v = 0;
    check(task_threads(mig::Kobj::kTask, 1, &c2, names, &dtype, &ddisp, &r2v) && r2v == kKernInvalidArgument,
          "task_threads of another task is KERN_INVALID_ARGUMENT");
    check(task_threads(mig::Kobj::kThread, 0, &c2, names, &dtype, &ddisp, &r2v) && r2v == kKernInvalidArgument,
          "task_threads on a non-task port is KERN_INVALID_ARGUMENT");

    // live_threads keeps a key a thread already has and only derives one for a thread without.
    {
      const uint64_t kKept = (1ull << 32) | 0x7777, kDerived = (1ull << 32) | PeerState::kPort;
      uint64_t self_saved = __atomic_load_n(&self->thread_port_key, __ATOMIC_ACQUIRE);
      __atomic_store_n(&self->thread_port_key, kKept, __ATOMIC_RELEASE);
      __atomic_store_n(&pth->thread_port_key, 0, __ATOMIC_RELEASE);
      LiveThread lt[8];
      uint32_t ln = live_threads(lt, 8);
      uint64_t self_key = 0, peer_key = 0;
      for (uint32_t i = 0; i < ln; ++i) {
        if (lt[i].port == kSelfPort) self_key = lt[i].key;
        if (lt[i].port == PeerState::kPort) peer_key = lt[i].key;
      }
      check(self_key == kKept && __atomic_load_n(&self->thread_port_key, __ATOMIC_ACQUIRE) == kKept,
            "live_threads keeps a thread's existing port key");
      check(peer_key == kDerived && __atomic_load_n(&pth->thread_port_key, __ATOMIC_ACQUIRE) == kDerived,
            "live_threads derives and caches a key for a thread without one");
      __atomic_store_n(&self->thread_port_key, self_saved, __ATOMIC_RELEASE);
    }

    // The peer dropped its own right: copyout_send makes another name for the same port, and
    // thread_info must resolve it through the port's key.
    ipc::owned_thread = 0;
    ipc::remap_from = PeerState::kPort;
    ipc::remap_to = 0x5999;
    cnt = 0;
    check(task_threads(mig::Kobj::kTask, 0, &cnt, names, &dtype, &ddisp, &ret) && ret == 0 && cnt == 2,
          "task_threads after the peer dropped its right parsed");
    check(has(names, cnt, 0x5999) && !has(names, cnt, PeerState::kPort),
          "task_threads gives the dropped-right peer a different name");
    ReplyView viaNew{};
    check(call_thread_info(0x5999, mig::Kobj::kThread, 3, 10, 8, &viaNew) && viaNew.ret == kKernSuccess &&
              viaNew.count == 10,
          "thread_info resolves the returned name of a dropped-right thread");
    ReplyView viaOld{};
    check(call_thread_info(0x5998, mig::Kobj::kThread, 3, 10, 8, &viaOld) && viaOld.ret == kKernInvalidArgument,
          "thread_info still rejects an unrelated name");

    // thread_with_port resolves self, peer, and remapped port via thread_port_key; rejects foreign/unknown.
    auto find_with_port = [](uint32_t port) -> ThreadHost* {
      ThreadHost* hit = nullptr;
      bool ok = thread_with_port(port, [](ThreadHost* th, void* ctx) { *static_cast<ThreadHost**>(ctx) = th; }, &hit);
      return ok ? hit : nullptr;
    };
    check(find_with_port(kSelfPort) == self && find_with_port(0x5999) == pth && !find_with_port(0x5998),
          "thread_with_port resolves self and remapped thread_port_key, rejects unowned port");

    // MIG_thread_policy_set (3617) wire parsing, flavor dispatch, and rejection paths.
    auto call_policy_set = [](uint32_t port, mig::Kobj kind, uint32_t bits, uint32_t flavor, uint32_t count,
                              const int32_t* words, uint32_t payload_bytes, int32_t* ret_out) {
      uint8_t body[80] = {0, 0, 0, 0, 1, 0, 0, 0};
      memcpy(body + 8, &flavor, 4);
      memcpy(body + 12, &count, 4);
      if (words && count && count <= 16) memcpy(body + 16, words, 4 * count);
      mig::Request rq{};
      rq.bits = bits;
      rq.size = 24 + 8 + payload_bytes;
      rq.remote = port;
      rq.local = 0x2003;
      rq.id = 3617;  // MIG_thread_policy_set
      rq.body = body;
      if (!mig::parse(rq)) return false;
      trap::Ctx ctx{};
      uint8_t reply[128] = {};
      uint32_t rsize = 0;
      uint64_t notifier = 0;
      mig::serve(ctx, kind, rq, reply, sizeof reply, &rsize, &notifier);
      if (rsize < 36) return false;
      memcpy(ret_out, reply + 32, 4);
      return true;
    };
    int32_t pret = -1;
    const int32_t tc_words[4] = {0, 120000, 240000, 1}, qos_words[2] = {6, 0};
    threads::policy_calls = 0;
    check(call_policy_set(0x5999, mig::Kobj::kThread, 0, 2, 4, tc_words, 24, &pret) && pret == kKernSuccess &&
              threads::policy_calls == 1 && threads::policy_port == 0x5999 &&
              threads::policy_last.op == qos_nice::PolicyOp::kSetRealtime,
          "MIG_thread_policy_set dispatches THREAD_TIME_CONSTRAINT_POLICY");
    check(call_policy_set(0x5999, mig::Kobj::kThread, 0, 1, 0, nullptr, 8, &pret) && pret == kKernSuccess &&
              threads::policy_calls == 2 && threads::policy_last.op == qos_nice::PolicyOp::kResetStandard,
          "MIG_thread_policy_set dispatches THREAD_STANDARD_POLICY");
    check(call_policy_set(kSelfPort, mig::Kobj::kThread, 0, 9, 2, qos_words, 16, &pret) && pret == kKernSuccess &&
              threads::policy_calls == 3 && threads::policy_port == kSelfPort &&
              threads::policy_last.op == qos_nice::PolicyOp::kSetQos && threads::policy_last.value == 6,
          "MIG_thread_policy_set dispatches THREAD_QOS_POLICY");
    check(call_policy_set(kSelfPort, mig::Kobj::kThread, 0, 2, 4, tc_words, 16, &pret) &&
              pret == kKernInvalidArgument &&
              call_policy_set(kSelfPort, mig::Kobj::kTask, 0, 1, 0, nullptr, 8, &pret) &&
              pret == kKernInvalidArgument && threads::policy_calls == 3,
          "MIG_thread_policy_set rejects truncated payload and non-thread kobject");
    const int32_t prec_words[1] = {32};
    check(call_policy_set(0x5999, mig::Kobj::kThread, 0, 3, 1, prec_words, 12, &pret) && pret == kKernSuccess &&
              threads::policy_calls == 4 && threads::policy_port == 0x5999 &&
              threads::policy_last.op == qos_nice::PolicyOp::kSetPrecedence &&
              threads::policy_last.importance == 32 &&
              call_policy_set(0x5999, mig::Kobj::kThread, 0, 3, 0, nullptr, 8, &pret) &&
              pret == kKernInvalidArgument && threads::policy_calls == 4,
          "MIG_thread_policy_set dispatches THREAD_PRECEDENCE_POLICY and rejects empty payload");

    // MIG_thread_policy (3616, pthread_setschedparam) and MIG_thread_set_policy (3624) wire parsing.
    auto call_thread_policy = [](uint32_t port, mig::Kobj kind, uint32_t bits, int32_t policy, uint32_t count,
                                 const int32_t* base, int32_t set_limit, uint32_t payload_bytes, int32_t* ret_out) {
      uint8_t body[80] = {0, 0, 0, 0, 1, 0, 0, 0};
      memcpy(body + 8, &policy, 4);
      memcpy(body + 12, &count, 4);
      if (base && count && count <= 5) memcpy(body + 16, base, 4 * count);
      if (count <= 5) memcpy(body + 16 + 4 * count, &set_limit, 4);
      mig::Request rq{};
      rq.bits = bits;
      rq.size = 24 + 8 + payload_bytes;
      rq.remote = port;
      rq.local = 0x2003;
      rq.id = 3616;  // MIG_thread_policy
      rq.body = body;
      if (!mig::parse(rq)) return false;
      trap::Ctx ctx{};
      uint8_t reply[128] = {};
      uint32_t rsize = 0;
      uint64_t notifier = 0;
      mig::serve(ctx, kind, rq, reply, sizeof reply, &rsize, &notifier);
      if (rsize < 36) return false;
      memcpy(ret_out, reply + 32, 4);
      return true;
    };
    const int32_t rr63[2] = {63, 10}, ts47[1] = {47}, fifo15[1] = {15};
    check(call_thread_policy(0x5999, mig::Kobj::kThread, 0, 2, 2, rr63, 1, 20, &pret) && pret == kKernSuccess &&
              threads::policy_calls == 5 && threads::policy_port == 0x5999 &&
              threads::policy_last.op == qos_nice::PolicyOp::kSetLegacyPolicy &&
              threads::policy_last.importance == 32,
          "MIG_thread_policy dispatches POLICY_RR priority 63");
    check(call_thread_policy(kSelfPort, mig::Kobj::kThread, 0, 1, 1, ts47, 1, 16, &pret) && pret == kKernSuccess &&
              threads::policy_calls == 6 && threads::policy_port == kSelfPort &&
              threads::policy_last.op == qos_nice::PolicyOp::kSetLegacyPolicy &&
              threads::policy_last.importance == 16 &&
              call_thread_policy(kSelfPort, mig::Kobj::kThread, 0, 4, 1, fifo15, 1, 16, &pret) &&
              pret == kKernSuccess && threads::policy_calls == 7 && threads::policy_last.importance == -16,
          "MIG_thread_policy dispatches POLICY_TIMESHARE and POLICY_FIFO");
    check(call_thread_policy(kSelfPort, mig::Kobj::kThread, 0, 99, 1, ts47, 1, 16, &pret) &&
              pret == qos_nice::kKernInvalidPolicy &&
              call_thread_policy(kSelfPort, mig::Kobj::kThread, 0, 2, 2, rr63, 1, 16, &pret) &&
              pret == kKernInvalidArgument &&
              call_thread_policy(kSelfPort, mig::Kobj::kTask, 0, 1, 1, ts47, 1, 16, &pret) &&
              pret == kKernInvalidArgument && threads::policy_calls == 7,
          "MIG_thread_policy rejects invalid policy, truncated payload, and non-thread kobject");

    auto call_thread_set_policy = [](uint32_t port, mig::Kobj kind, uint32_t pset, int32_t policy, uint32_t base_cnt,
                                     const int32_t* base, uint32_t lim_cnt, const int32_t* lim,
                                     uint32_t payload_bytes, int32_t* ret_out) {
      uint8_t body[96] = {};
      uint32_t dcnt = 1;
      memcpy(body, &dcnt, 4);
      memcpy(body + 4, &pset, 4);  // mach_msg_port_descriptor_t (12 bytes, type 0)
      body[16 + 4] = 1;            // NDR at offset 16 (4 + 12): {0,0,0,0,1,0,0,0}
      uint8_t* data = body + 24;
      memcpy(data, &policy, 4);
      memcpy(data + 4, &base_cnt, 4);
      if (base && base_cnt && base_cnt <= 5) memcpy(data + 8, base, 4 * base_cnt);
      const uint32_t loff = 8 + 4 * (base_cnt <= 5 ? base_cnt : 0);
      memcpy(data + loff, &lim_cnt, 4);
      if (lim && lim_cnt && lim_cnt <= 1) memcpy(data + loff + 4, lim, 4 * lim_cnt);
      mig::Request rq{};
      rq.bits = 0x80000000u;  // MACH_MSGH_BITS_COMPLEX
      rq.size = 24 + 16 + 8 + payload_bytes;
      rq.remote = port;
      rq.local = 0x2003;
      rq.id = 3624;  // MIG_thread_set_policy
      rq.body = body;
      if (!mig::parse(rq)) return false;
      trap::Ctx ctx{};
      uint8_t reply[128] = {};
      uint32_t rsize = 0;
      uint64_t notifier = 0;
      mig::serve(ctx, kind, rq, reply, sizeof reply, &rsize, &notifier);
      if (rsize < 36) return false;
      memcpy(ret_out, reply + 32, 4);
      return true;
    };
    const int32_t lim63[1] = {63}, lim_bad[1] = {128};
    check(call_thread_set_policy(0x5999, mig::Kobj::kThread, 0x3003, 2, 2, rr63, 1, lim63, 24, &pret) &&
              pret == kKernSuccess && threads::policy_calls == 8 && threads::policy_port == 0x5999 &&
              threads::policy_last.op == qos_nice::PolicyOp::kSetLegacyPolicy &&
              threads::policy_last.importance == 32 &&
              call_thread_set_policy(kSelfPort, mig::Kobj::kThread, 0x3003, 4, 1, fifo15, 1, lim63, 20, &pret) &&
              pret == kKernSuccess && threads::policy_calls == 9 && threads::policy_last.importance == -16,
          "MIG_thread_set_policy dispatches complex POLICY_RR and POLICY_FIFO requests");
    check(call_thread_set_policy(kSelfPort, mig::Kobj::kThread, 0, 2, 2, rr63, 1, lim63, 24, &pret) &&
              pret == kKernInvalidArgument &&
              call_thread_set_policy(kSelfPort, mig::Kobj::kThread, 0x3003, 2, 2, rr63, 1, lim63, 20, &pret) &&
              pret == kKernInvalidArgument &&
              call_thread_set_policy(kSelfPort, mig::Kobj::kThread, 0x3003, 1, 1, ts47, 1, lim_bad, 20, &pret) &&
              pret == kKernInvalidArgument &&
              call_thread_set_policy(kSelfPort, mig::Kobj::kTask, 0x3003, 1, 1, ts47, 1, lim63, 20, &pret) &&
              pret == kKernInvalidArgument && threads::policy_calls == 9,
          "MIG_thread_set_policy rejects null pset, truncated limit, out-of-range limit, and non-thread kobject");

    ipc::remap_from = ipc::remap_to = 0;
    ipc::owned_self = 0;
    ipc::owned_thread = PeerState::kPort;
  }

  // thread_terminate finds its thread by the port's key, never by a thread's own name: the
  // peer's own name (kPort) is stale here, a name that now stands for this thread's port. Taking
  // the peer would send it kTerminateSignal, which this test has no handler for; this thread is
  // only marked (it would end as its call returned).
  {
    const uint64_t kSelfKey = (1ull << 32) | kSelfPort, kPeerKey = (1ull << 32) | PeerState::kPort;
    const uint64_t self_saved = __atomic_load_n(&self->thread_port_key, __ATOMIC_ACQUIRE);
    const uint64_t peer_saved = __atomic_load_n(&pth->thread_port_key, __ATOMIC_ACQUIRE);
    __atomic_store_n(&self->thread_port_key, kSelfKey, __ATOMIC_RELEASE);
    __atomic_store_n(&pth->thread_port_key, kPeerKey, __ATOMIC_RELEASE);
    ipc::owned_thread = 0;
    ipc::remap_from = kSelfPort;
    ipc::remap_to = PeerState::kPort;
    const int32_t self_count = __atomic_load_n(&self->suspend_count, __ATOMIC_SEQ_CST);
    check(thread_terminate_port(PeerState::kPort) == 0 && __atomic_load_n(&self->terminating, __ATOMIC_SEQ_CST) == 1 &&
              __atomic_load_n(&pth->terminating, __ATOMIC_SEQ_CST) == 0,
          "thread_terminate takes the thread whose port a stale own name now names, by its key");
    check(thread_terminate_port(PeerState::kPort) == 37, "a second thread_terminate is KERN_TERMINATED");
    __atomic_store_n(&self->terminating, 0, __ATOMIC_SEQ_CST);
    __atomic_store_n(&self->suspend_count, self_count, __ATOMIC_SEQ_CST);
    // A pthread's thread (bsdthread_create's, a workqueue thread's) is refused, as XNU does.
    ipc::remap_from = ipc::remap_to = 0;
    ipc::owned_thread = PeerState::kPort;
    __atomic_store_n(&pth->pthread_made, 1, __ATOMIC_SEQ_CST);
    check(thread_terminate_port(PeerState::kPort) == 53 && __atomic_load_n(&pth->terminating, __ATOMIC_SEQ_CST) == 0 &&
              __atomic_load_n(&pth->suspend_count, __ATOMIC_SEQ_CST) == 0,
          "thread_terminate refuses a pthread's thread with KERN_DENIED and marks nothing");
    __atomic_store_n(&pth->pthread_made, 0, __ATOMIC_SEQ_CST);
    check(thread_terminate_port(0x5998) == 4, "thread_terminate of a name that is no thread is KERN_INVALID_ARGUMENT");
    __atomic_store_n(&self->thread_port_key, self_saved, __ATOMIC_RELEASE);
    __atomic_store_n(&pth->thread_port_key, peer_saved, __ATOMIC_RELEASE);
  }

  peer.stop.store(true, std::memory_order_release);
  pthread_join(pt, nullptr);

  check(!thread_with_port(PeerState::kPort, [](ThreadHost*, void*) {}, nullptr),
        "thread_with_port rejects retired peer");

  ReplyView pgone{};
  check(call_thread_info(PeerState::kPort, mig::Kobj::kThread, 3, 10, 8, &pgone), "retired peer reply parsed");
  check(pgone.ret == kKernInvalidArgument, "retired peer returns KERN_INVALID_ARGUMENT");
  check(call_thread_info(PeerState::kPort, mig::Kobj::kThread, 10, 5, 8, &sched) &&
        sched.ret == kKernInvalidArgument, "retired peer timeshare rejected");

  // 4b. mach_port_destroy (MIG 3205) wire validation, kobject checks, and argument forwarding.
  {
    auto call_port_destroy = [](mig::Kobj kind, uint64_t kdata, int32_t kpid, uint32_t bits,
                                uint32_t name, uint32_t payload_bytes, uint32_t* rsize_out,
                                uint32_t* rid_out, int32_t* ret_out) {
      uint8_t body[24] = {0, 0, 0, 0, 1, 0, 0, 0};
      uint32_t hdr_len = 8;
      if (bits & 0x80000000u) {
        memset(body, 0, sizeof body);
        static const uint8_t kNdr[8] = {0, 0, 0, 0, 1, 0, 0, 0};
        memcpy(body + 4, kNdr, 8);  // 0 descriptors + NDR
        memcpy(body + 12, &name, 4);
        hdr_len = 12;
      } else {
        memcpy(body + 8, &name, 4);
      }
      mig::Request rq{};
      rq.bits = bits;
      rq.size = 24 + hdr_len + payload_bytes;
      rq.remote = 0x103;
      rq.local = 0x2003;
      rq.id = 3205;  // MIG_mach_port_destroy
      rq.body = body;
      rq.kobj_data = kdata;
      rq.kobj_pid = kpid;
      if (!mig::parse(rq)) return false;
      trap::Ctx ctx{};
      uint8_t reply[128] = {};
      uint32_t rsize = 0;
      uint64_t notifier = 0;
      mig::serve(ctx, kind, rq, reply, sizeof reply, &rsize, &notifier);
      if (rsize < 36) return false;
      *rsize_out = rsize;
      memcpy(rid_out, reply + 20, 4);
      memcpy(ret_out, reply + 32, 4);
      return true;
    };

    uint32_t rsize = 0, rid = 0;
    int32_t ret = -1;
    ipc::port_destroy_calls = 0;
    ipc::port_destroy_rc = 0;
    check(call_port_destroy(mig::Kobj::kTask, 3, 4242, 0, 0x1503, 4, &rsize, &rid, &ret) &&
              rsize == 36 && rid == 3305 && ret == kKernSuccess &&
              ipc::port_destroy_calls == 1 && ipc::port_destroy_task == 3 &&
              ipc::port_destroy_name == 0x1503 && ipc::port_destroy_pid == 4242,
          "mach_port_destroy forwards task, name, and pid and returns 36-byte reply");

    ipc::port_destroy_rc = 15;  // KERN_INVALID_NAME
    check(call_port_destroy(mig::Kobj::kTask, 3, 4242, 0, 0x9903, 4, &rsize, &rid, &ret) &&
              rsize == 36 && rid == 3305 && ret == 15 && ipc::port_destroy_calls == 2,
          "mach_port_destroy propagates KERN_INVALID_NAME");

    ipc::port_destroy_rc = 0;
    int before = ipc::port_destroy_calls;
    check(call_port_destroy(mig::Kobj::kTask, 3, 4242, 0x80000000u, 0x1503, 4, &rsize, &rid, &ret) &&
              ret == -304 && ipc::port_destroy_calls == before,
          "mach_port_destroy rejects complex request with MIG_BAD_ARGUMENTS");
    check(call_port_destroy(mig::Kobj::kTask, 3, 4242, 0, 0x1503, 0, &rsize, &rid, &ret) &&
              ret == -304 && ipc::port_destroy_calls == before,
          "mach_port_destroy rejects truncated request with MIG_BAD_ARGUMENTS");
    check(call_port_destroy(mig::Kobj::kTask, 3, 4242, 0, 0x1503, 8, &rsize, &rid, &ret) &&
              ret == -304 && ipc::port_destroy_calls == before,
          "mach_port_destroy rejects oversized request with MIG_BAD_ARGUMENTS");
    check(call_port_destroy(mig::Kobj::kHost, 0, -1, 0, 0x1503, 4, &rsize, &rid, &ret) &&
              ret == 16 && ipc::port_destroy_calls == before,
          "mach_port_destroy rejects non-task kobject with KERN_INVALID_TASK");
    check(call_port_destroy(mig::Kobj::kTaskName, 3, 4242, 0, 0x1503, 4, &rsize, &rid, &ret) &&
              ret == kKernInvalidArgument && ipc::port_destroy_calls == before,
          "mach_port_destroy rejects task_name port via MIG kobject filter");
    check(call_port_destroy(mig::Kobj::kTaskInfo, 3, 4242, 0, 0x1503, 4, &rsize, &rid, &ret) &&
              ret == -303 && ipc::port_destroy_calls == before,
          "mach_port_destroy rejects task_info port via MIG kobject filter");
  }

  // 4b2. mach_port_set_attributes (MIG 3218) wire validation, task filter, and argument forwarding.
  {
    auto call_set_attr = [](mig::Kobj kind, uint64_t kdata, uint32_t bits, uint32_t name, int32_t flavor,
                            uint32_t cnt, int32_t val, uint32_t body_bytes, uint32_t* rsize, uint32_t* rid,
                            int32_t* ret) {
      uint8_t body[64] = {0, 0, 0, 0, 1, 0, 0, 0};  // NDR
      memcpy(body + 8, &name, 4);
      memcpy(body + 12, &flavor, 4);
      memcpy(body + 16, &cnt, 4);
      memcpy(body + 20, &val, 4);
      mig::Request rq{};
      rq.bits = bits;
      rq.size = 24 + body_bytes;
      rq.remote = 0x103;
      rq.local = 0x2003;
      rq.id = 3218;  // MIG_mach_port_set_attributes
      rq.body = body;
      rq.kobj_data = kdata;
      if (!mig::parse(rq)) return false;
      uint8_t reply[256] = {};
      uint64_t notifier = 0;
      trap::Ctx ctx{};
      mig::serve(ctx, kind, rq, reply, sizeof reply, rsize, &notifier);
      if (*rsize < 36) return false;
      memcpy(rid, reply + 20, 4);
      memcpy(ret, reply + 32, 4);
      return true;
    };
    uint32_t rsize = 0, rid = 0;
    int32_t ret = -1;
    ipc::set_attr_calls = 0;
    ipc::set_attr_rc = 0;
    check(call_set_attr(mig::Kobj::kTask, 0, 0, 0x1903, 1, 1, 7, 24, &rsize, &rid, &ret) &&
              rsize == 36 && rid == 3318 && ret == 0 && ipc::set_attr_calls == 1 &&
              ipc::set_attr_name == 0x1903 && ipc::set_attr_flavor == 1 && ipc::set_attr_cnt == 1 &&
              ipc::set_attr_val == 7,
          "mach_port_set_attributes forwards name, flavor, count, and info");
    ipc::set_attr_rc = 18;  // KERN_INVALID_VALUE
    check(call_set_attr(mig::Kobj::kTask, 0, 0, 0x1903, 1, 1, 9999, 24, &rsize, &rid, &ret) &&
              ret == 18 && ipc::set_attr_calls == 2,
          "mach_port_set_attributes propagates KERN_INVALID_VALUE");
    int before = ipc::set_attr_calls;
    check(call_set_attr(mig::Kobj::kTask, 0, 0, 0x1903, 1, 1, 1, 20, &rsize, &rid, &ret) &&
              ret == -304 && ipc::set_attr_calls == before,
          "mach_port_set_attributes rejects truncated payload with MIG_BAD_ARGUMENTS");
    check(call_set_attr(mig::Kobj::kTask, 2, 0, 0x1903, 1, 1, 1, 24, &rsize, &rid, &ret) &&
              ret == 4 && ipc::set_attr_calls == before,
          "mach_port_set_attributes rejects remote task with KERN_INVALID_ARGUMENT");
    check(call_set_attr(mig::Kobj::kHost, 0, 0, 0x1903, 1, 1, 1, 24, &rsize, &rid, &ret) &&
              ret == 16 && ipc::set_attr_calls == before,
          "mach_port_set_attributes rejects non-task kobject with KERN_INVALID_TASK");
  }

  // 4b3. *_get/set/swap_exception_ports MIG wire encoding & target validation.
  {
    auto call_exc_get = [](mig::Kobj kind, uint64_t kdata, int32_t kpid, uint32_t remote, uint32_t id,
                           uint32_t mask, uint32_t bits, uint32_t body_bytes, uint8_t* reply,
                           uint32_t cap, uint32_t* rsize) {
      uint8_t body[32] = {0, 0, 0, 0, 1, 0, 0, 0};  // NDR
      memcpy(body + 8, &mask, 4);
      mig::Request rq{};
      rq.bits = bits;
      rq.size = 24 + body_bytes;
      rq.remote = remote;
      rq.local = 0x2003;
      rq.id = id;
      rq.body = body;
      rq.kobj_data = kdata;
      rq.kobj_pid = kpid;
      if (!mig::parse(rq)) return false;
      trap::Ctx ctx{};
      uint64_t notifier = 0;
      mig::serve(ctx, kind, rq, reply, cap, rsize, &notifier);
      return true;
    };
    auto call_exc_set_swap = [](mig::Kobj kind, uint64_t kdata, int32_t kpid, uint32_t remote, uint32_t id,
                                uint32_t bits, uint32_t new_port, uint32_t mask, int32_t beh, int32_t flv,
                                uint32_t body_bytes, uint8_t* reply, uint32_t cap, uint32_t* rsize) {
      uint8_t body[64] = {};
      uint32_t one = 1;
      memcpy(body, &one, 4);  // descriptor count
      memcpy(body + 4, &new_port, 4);
      body[15] = 0;  // MACH_MSG_PORT_DESCRIPTOR
      uint8_t ndr[8] = {0, 0, 0, 0, 1, 0, 0, 0};
      memcpy(body + 16, ndr, 8);
      memcpy(body + 24, &mask, 4);
      memcpy(body + 28, &beh, 4);
      memcpy(body + 32, &flv, 4);
      mig::Request rq{};
      rq.bits = bits;
      rq.size = 24 + body_bytes;
      rq.remote = remote;
      rq.local = 0x2003;
      rq.id = id;
      rq.body = body;
      rq.kobj_data = kdata;
      rq.kobj_pid = kpid;
      if (!mig::parse(rq)) return false;
      trap::Ctx ctx{};
      uint64_t notifier = 0;
      mig::serve(ctx, kind, rq, reply, cap, rsize, &notifier);
      return true;
    };

    uint8_t reply[2048] = {};
    uint32_t rsize = 0;
    ipc::exc_calls = 0;
    ipc::exc_rc = 0;
    ipc::exc_reply = {};
    ipc::exc_reply.count = 2;
    ipc::exc_reply.masks[0] = 0x2;
    ipc::exc_reply.ports[0] = 0x4103;
    ipc::exc_reply.behaviors[0] = static_cast<int32_t>(0x80000001u);
    ipc::exc_reply.flavors[0] = 6;
    ipc::exc_reply.masks[1] = 0x400;
    ipc::exc_reply.ports[1] = 0x4203;
    ipc::exc_reply.behaviors[1] = 3;
    ipc::exc_reply.flavors[1] = 1;

    check(call_exc_set_swap(mig::Kobj::kTask, 5, 4242, 0x103, 3415 /*task_swap_exception_ports*/,
                            0x80000000u, 0x5503, 0x402, 0x80000001u, 6, 36, reply, sizeof reply, &rsize),
          "task_swap_exception_ports served");
    // Reply: 24 header + 4 desc_cnt + 32*12 descs + 8 NDR + 4 masksCnt + 2*4 masks + 2*4 beh + 2*4 flv = 448 bytes.
    uint32_t rbits = 0, rid = 0, dcnt = 0, p0 = 0, p1 = 0, p2 = 0, mcnt = 0;
    uint32_t rm[2] = {};
    int32_t rb[2] = {}, rf[2] = {};
    memcpy(&rbits, reply, 4);
    memcpy(&rid, reply + 20, 4);
    memcpy(&dcnt, reply + 24, 4);
    memcpy(&p0, reply + 28, 4);
    memcpy(&p1, reply + 28 + 12, 4);
    memcpy(&p2, reply + 28 + 24, 4);
    const uint32_t pay = 24 + 4 + 32 * 12 + 8;  // after header, 32 port descriptors, and NDR
    memcpy(&mcnt, reply + pay, 4);
    memcpy(rm, reply + pay + 4, 8);
    memcpy(rb, reply + pay + 12, 8);
    memcpy(rf, reply + pay + 20, 8);
    check(rsize == 448 && (rbits & 0x80000000u) && rid == 3515 && dcnt == 32 &&
              p0 == 0x4103 && p1 == 0x4203 && p2 == 0 && mcnt == 2 &&
              rm[0] == 0x2 && rm[1] == 0x400 &&
              rb[0] == static_cast<int32_t>(0x80000001u) && rb[1] == 3 &&
              rf[0] == 6 && rf[1] == 1 &&
              ipc::exc_calls == 1 && ipc::exc_last_target == ipc::ExcTarget::kTask &&
              ipc::exc_last_tid == 5 && ipc::exc_last_pid == 4242 &&
              ipc::exc_last_mask == 0x402 && ipc::exc_last_port == 0x5503,
          "task_swap_exception_ports returns 32 descriptors, PID, and SameCount arrays");

    ipc::exc_reply = {};
    check(call_exc_get(mig::Kobj::kThread, 0, -1, 0x9903, 3614 /*thread_get_exception_ports_from_user*/,
                       0x2, 0, 12, reply, sizeof reply, &rsize),
          "thread_get_exception_ports served");
    memcpy(&rid, reply + 20, 4);
    memcpy(&mcnt, reply + pay, 4);
    check(rsize == pay + 4 && rid == 3714 && mcnt == 0 &&
              ipc::exc_last_target == ipc::ExcTarget::kThread && ipc::exc_last_tid == 0x9903,
          "thread_get_exception_ports forwards rq.remote and returns 424-byte empty reply");

    // Privileged caller (euid == 0) accesses host exception ports via kHost and kHostPriv.
    proc::cred().euid = 0;
    check(call_exc_set_swap(mig::Kobj::kHost, 0, -1, 0x203, 416 /*host_swap_exception_ports*/,
                            0x80000000u, 0, 0x400, 1, 0, 36, reply, sizeof reply, &rsize) &&
              ipc::exc_last_target == ipc::ExcTarget::kHost && ipc::exc_last_port == 0,
          "host_swap_exception_ports forwards kHost when euid==0");
    check(call_exc_set_swap(mig::Kobj::kHostPriv, 0, -1, 0x303, 416 /*host_swap_exception_ports*/,
                            0x80000000u, 0, 0x400, 1, 0, 36, reply, sizeof reply, &rsize) &&
              ipc::exc_last_target == ipc::ExcTarget::kHost && ipc::exc_last_port == 0,
          "host_swap_exception_ports forwards kHostPriv when euid==0");

    // Unprivileged caller (euid != 0) is rejected on host_get/set/swap across kHost and kHostPriv.
    proc::cred().euid = 501;
    int32_t err = 0;
    int before_priv = ipc::exc_calls;
    for (auto hk : {mig::Kobj::kHost, mig::Kobj::kHostPriv}) {
      uint32_t hrem = hk == mig::Kobj::kHost ? 0x203u : 0x303u;
      check(call_exc_get(hk, 0, -1, hrem, 415 /*host_get_exception_ports*/, 0x2, 0, 12,
                         reply, sizeof reply, &rsize),
            "unprivileged host_get_exception_ports served");
      memcpy(&err, reply + 32, 4);
      check(err == 4 /*KERN_INVALID_ARGUMENT*/ && ipc::exc_calls == before_priv,
            "unprivileged host_get_exception_ports returns KERN_INVALID_ARGUMENT");

      check(call_exc_set_swap(hk, 0, -1, hrem, 414 /*host_set_exception_ports*/,
                              0x80000000u, 0x5503, 0x2, 1, 0, 36, reply, sizeof reply, &rsize),
            "unprivileged host_set_exception_ports served");
      memcpy(&err, reply + 32, 4);
      check(err == 4 && ipc::exc_calls == before_priv,
            "unprivileged host_set_exception_ports returns KERN_INVALID_ARGUMENT");

      check(call_exc_set_swap(hk, 0, -1, hrem, 416 /*host_swap_exception_ports*/,
                              0x80000000u, 0x5503, 0x2, 1, 0, 36, reply, sizeof reply, &rsize),
            "unprivileged host_swap_exception_ports served");
      memcpy(&err, reply + 32, 4);
      check(err == 4 && ipc::exc_calls == before_priv,
            "unprivileged host_swap_exception_ports returns KERN_INVALID_ARGUMENT");
    }
    proc::cred().euid = 0;

    check(call_exc_set_swap(mig::Kobj::kHost, 0, -1, 0x203, 3413 /*task_set_exception_ports*/,
                            0x80000000u, 0, 0x2, 1, 0, 36, reply, sizeof reply, &rsize),
          "task_set_exception_ports rejects kHost");
    memcpy(&err, reply + 32, 4);
    check(err == 16 /*KERN_INVALID_TASK*/, "task_set_exception_ports on kHost returns KERN_INVALID_TASK");

    check(call_exc_set_swap(mig::Kobj::kTask, 0, 4242, 0x103, 3615 /*thread_swap_exception_ports*/,
                            0x80000000u, 0, 0x2, 1, 0, 36, reply, sizeof reply, &rsize),
          "thread_swap_exception_ports rejects kTask");
    memcpy(&err, reply + 32, 4);
    check(err == 4 /*KERN_INVALID_ARGUMENT*/, "thread_swap_exception_ports on kTask returns KERN_INVALID_ARGUMENT");

    int before_exc = ipc::exc_calls;
    check(call_exc_set_swap(mig::Kobj::kTask, 0, 4242, 0x103, 3415, 0, 0, 0x2, 1, 0, 36, reply, sizeof reply, &rsize),
          "task_swap_exception_ports rejects non-complex request");
    memcpy(&err, reply + 32, 4);
    check(err == -304 && ipc::exc_calls == before_exc,
          "task_swap_exception_ports non-complex request returns MIG_BAD_ARGUMENTS");

    // Malformed complex request with an extra OOL descriptor (dcnt=2, 76 bytes, nports=1, data_size=12).
    for (uint32_t bad_id : {3413u /*task_set_exception_ports*/, 3415u /*task_swap_exception_ports*/}) {
      uint8_t bad_body[52] = {};
      uint32_t dcnt_two = 2, nport = 0x5503, bmask = 0x2;
      int32_t bbeh = 1, bflv = 6;
      memcpy(bad_body, &dcnt_two, 4);
      memcpy(bad_body + 4, &nport, 4);
      bad_body[15] = 0;   // MACH_MSG_PORT_DESCRIPTOR (12 bytes)
      bad_body[27] = 1;   // MACH_MSG_OOL_DESCRIPTOR (16 bytes)
      uint8_t ndr[8] = {0, 0, 0, 0, 1, 0, 0, 0};
      memcpy(bad_body + 32, ndr, 8);
      memcpy(bad_body + 40, &bmask, 4);
      memcpy(bad_body + 44, &bbeh, 4);
      memcpy(bad_body + 48, &bflv, 4);
      mig::Request brq{};
      brq.bits = 0x80000000u;
      brq.size = 24 + sizeof bad_body;  // 76 bytes
      brq.remote = 0x103;
      brq.local = 0x2003;
      brq.id = bad_id;
      brq.body = bad_body;
      brq.kobj_data = 5;
      brq.kobj_pid = 4242;
      check(mig::parse(brq), "malformed extra-descriptor request parses");
      trap::Ctx ctx{};
      uint64_t notifier = 0;
      mig::serve(ctx, mig::Kobj::kTask, brq, reply, sizeof reply, &rsize, &notifier);
      memcpy(&err, reply + 32, 4);
      check(err == -304 && ipc::exc_calls == before_exc,
            "extra-descriptor exception set/swap request returns MIG_BAD_ARGUMENTS without IPC call");
    }
  }

  // 4c. mach_port_extract_right (MIG 3215): another task's goes to ipc with the pid captured
  // with its task port (rq.kobj_pid), which ipc checks the slot against under its lock.
  {
    struct Extracted { int32_t ret; uint32_t name, disp; bool complex; };
    auto call_extract = [](mig::Kobj kind, uint64_t kdata, int32_t kpid, uint32_t name, uint32_t disp,
                           Extracted* out) {
      uint8_t body[16] = {0, 0, 0, 0, 1, 0, 0, 0};
      memcpy(body + 8, &name, 4);
      memcpy(body + 12, &disp, 4);
      mig::Request rq{};
      rq.size = 24 + sizeof body;
      rq.remote = 0x103;
      rq.local = 0x2003;
      rq.id = 3215;  // MIG_mach_port_extract_right
      rq.body = body;
      rq.kobj_data = kdata;
      rq.kobj_pid = kpid;
      if (!mig::parse(rq)) return false;
      trap::Ctx ctx{};
      uint8_t reply[128] = {};
      uint32_t rsize = 0, bits = 0;
      uint64_t notifier = 0;
      mig::serve(ctx, kind, rq, reply, sizeof reply, &rsize, &notifier);
      if (rsize < 36) return false;
      memcpy(&bits, reply, 4);
      out->complex = (bits & 0x80000000u) != 0;
      if (out->complex) {  // header, descriptor count, port descriptor
        uint32_t dbits = 0;
        out->ret = 0;
        memcpy(&out->name, reply + 28, 4);
        memcpy(&dbits, reply + 36, 4);
        out->disp = (dbits >> 16) & 0xFF;
      } else {
        memcpy(&out->ret, reply + 32, 4);
      }
      return true;
    };

    Extracted x{};
    ipc::extract_calls = 0;
    ipc::extract_rc = 0;
    check(call_extract(mig::Kobj::kTask, 3, 4242, 0x1503, 16, &x) && x.complex && x.name == 0x7703 &&
              x.disp == 16 && ipc::extract_calls == 1 && ipc::extract_task == 3 &&
              ipc::extract_pid == 4242 && ipc::extract_name == 0x1503 && ipc::extract_disp == 16,
          "mach_port_extract_right forwards another task's slot, pid, name and disposition");

    ipc::extract_rc = 16;  // KERN_INVALID_TASK: the slot is another task's by now
    check(call_extract(mig::Kobj::kTask, 3, 4242, 0x1503, 16, &x) && !x.complex && x.ret == 16 &&
              ipc::extract_calls == 2,
          "mach_port_extract_right propagates KERN_INVALID_TASK");
    ipc::extract_rc = 0;

    check(call_extract(mig::Kobj::kTask, 0 /* current_task() */, 4242, 0x1503, 20, &x) && x.complex &&
              x.name == 0x1503 && x.disp == 20 && ipc::extract_calls == 3 && ipc::extract_task == 0,
          "mach_port_extract_right on this task's port is checked, then hands the right back by its own name");
    ipc::extract_rc = 18;  // KERN_INVALID_VALUE: no right's disposition
    check(call_extract(mig::Kobj::kTask, 0, 4242, 0x1503, 5, &x) && !x.complex && x.ret == 18 &&
              ipc::extract_calls == 4,
          "mach_port_extract_right on this task's port propagates the check's error");
    ipc::extract_rc = 0;
    check(call_extract(mig::Kobj::kThread, 0, 4242, 0x1503, 20, &x) && !x.complex && x.ret == 16 &&
              ipc::extract_calls == 4,
          "mach_port_extract_right on a thread port is KERN_INVALID_TASK");
  }

  // 5. Error paths: short buffers, unknown flavor, invalid kobject, unknown port, short request.
  ReplyView err{};
  check(call_thread_info(kSelfPort, mig::Kobj::kThread, 3, 9, 8, &err) && err.ret == kKernInvalidArgument,
        "basic short count rejected");
  check(call_thread_info(kSelfPort, mig::Kobj::kThread, 4, 5, 8, &err) && err.ret == kKernInvalidArgument,
        "identifier short count rejected");
  check(call_thread_info(kSelfPort, mig::Kobj::kThread, 5, 27, 8, &err) && err.ret == kKernInvalidArgument,
        "extended short count rejected");
  check(call_thread_info(kSelfPort, mig::Kobj::kThread, 99, 32, 8, &err) && err.ret == kKernInvalidArgument,
        "unknown flavor rejected");
  check(call_thread_info(kSelfPort, mig::Kobj::kTask, 3, 10, 8, &err) && err.ret == kKernInvalidArgument,
        "non-thread kobject rejected");
  check(call_thread_info(0x9999, mig::Kobj::kThread, 3, 10, 8, &err) && err.ret == kKernInvalidArgument,
        "unknown port rejected");
  check(call_thread_info(kSelfPort, mig::Kobj::kThread, 3, 10, 4, &err) && err.ret == kKernInvalidArgument,
        "truncated request rejected");

  // 6. THREAD_IDENTIFIER_INFO reports tsd + dispatchqueue_offset once bsdthread_register sets it,
  // guest_signals_on_exec resets it, and POLICY_RR_INFO (11) / POLICY_FIFO_INFO (12) return
  // KERN_INVALID_POLICY (28) on timeshare threads after validating buffer count.
  {
    const uint64_t saved_tsd = self->tsd;
    self->tsd = 0x16fe00000ull;
    set_dispatchqueue_offset(0xa0ull);
    ReplyView rdq{};
    check(call_thread_info(kSelfPort, mig::Kobj::kThread, 4, 6, 8, &rdq) && rdq.ret == kKernSuccess,
          "THREAD_IDENTIFIER_INFO with dispatchqueue_offset succeeds");
    uint64_t id_words[3] = {};
    memcpy(id_words, rdq.words, sizeof id_words);
    check(id_words[1] == 0x16fe00000ull && id_words[2] == 0x16fe000a0ull,
          "THREAD_IDENTIFIER_INFO populates dispatch_qaddr = tsd + dispatchqueue_offset");
    guest_signals_on_exec(nullptr);
    ReplyView rdq0{};
    check(call_thread_info(kSelfPort, mig::Kobj::kThread, 4, 6, 8, &rdq0) && rdq0.ret == kKernSuccess,
          "THREAD_IDENTIFIER_INFO after guest_signals_on_exec succeeds");
    memcpy(id_words, rdq0.words, sizeof id_words);
    check(id_words[2] == 0, "guest_signals_on_exec resets dispatchqueue_offset to 0");
    self->tsd = saved_tsd;

    ReplyView rrr_short{}, rrr{}, rfifo_short{}, rfifo{};
    check(call_thread_info(kSelfPort, mig::Kobj::kThread, 11, 4, 8, &rrr_short) &&
              rrr_short.ret == kKernInvalidArgument,
          "POLICY_RR_INFO short buffer returns KERN_INVALID_ARGUMENT");
    check(call_thread_info(kSelfPort, mig::Kobj::kThread, 11, 5, 8, &rrr) && rrr.ret == 28,
          "POLICY_RR_INFO on timeshare thread returns KERN_INVALID_POLICY");
    check(call_thread_info(kSelfPort, mig::Kobj::kThread, 12, 3, 8, &rfifo_short) &&
              rfifo_short.ret == kKernInvalidArgument,
          "POLICY_FIFO_INFO short buffer returns KERN_INVALID_ARGUMENT");
    check(call_thread_info(kSelfPort, mig::Kobj::kThread, 12, 4, 8, &rfifo) && rfifo.ret == 28,
          "POLICY_FIFO_INFO on timeshare thread returns KERN_INVALID_POLICY");

    uint32_t exc[4] = {1, 2, 3, 4}, exc_cnt = 4;
    check(thread_get_state_port(kSelfPort, 7, exc, &exc_cnt) == 0 && exc_cnt == 4 &&
              exc[0] == 0 && exc[1] == 0 && exc[2] == 0 && exc[3] == 0,
          "ARM_EXCEPTION_STATE64 answers 4 zero words");

    // ARM_DEBUG_STATE64 (15, 130 words): no thread has debug state, so every word is zero.
    // A larger buffer comes back as 130 words, a smaller one is refused; neither success logs.
    uint32_t dbg[132];
    const int before = g_get_state_logs;
    memset(dbg, 0xa5, sizeof dbg);
    uint32_t cnt = 130;
    const int d1 = thread_get_state_port(kSelfPort, 15, dbg, &cnt);
    bool dbg_zero = true;
    for (uint32_t i = 0; i < 130; ++i) dbg_zero = dbg_zero && dbg[i] == 0;
    check(d1 == 0 && cnt == 130 && dbg_zero && dbg[130] == 0xa5a5a5a5u,
          "ARM_DEBUG_STATE64 answers 130 zero words");
    memset(dbg, 0xa5, sizeof dbg);
    cnt = 132;
    const int d2 = thread_get_state_port(kSelfPort, 15, dbg, &cnt);
    dbg_zero = true;
    for (uint32_t i = 0; i < 130; ++i) dbg_zero = dbg_zero && dbg[i] == 0;
    check(d2 == 0 && cnt == 130 && dbg_zero && dbg[130] == 0xa5a5a5a5u,
          "ARM_DEBUG_STATE64 with a larger buffer answers 130 zero words");
    check(g_get_state_logs == before, "answered thread_get_state (15, 130) logs nothing");
    cnt = 129;
    const int d3 = thread_get_state_port(kSelfPort, 15, dbg, &cnt);
    cnt = 129;
    const int d4 = thread_get_state_port(kSelfPort, 15, dbg, &cnt);
    check(d3 == 4 && d4 == 4 && g_get_state_logs == before + 1 &&
              strcmp(g_last_get_state_log, "ikernel: thread_get_state: flavor 15 count 129") == 0,
          "short-buffer thread_get_state (15, 129) returns KERN_INVALID_ARGUMENT and logs once");
    cnt = 130;
    cnt = 130;
    check(thread_get_state_port(0x5eed, 15, dbg, &cnt) == 4,
          "ARM_DEBUG_STATE64 on a port that names no thread returns KERN_INVALID_ARGUMENT");
    {
      // Through MIG (3603): the reply carries old_stateCnt and the 130 words.
      uint32_t body[4] = {0, 1, 15, 130};
      mig::Request rq{};
      rq.id = 3603;
      rq.size = 24 + sizeof body;
      rq.remote = kSelfPort;
      rq.local = 0x2003;
      rq.body = reinterpret_cast<uint8_t*>(body);
      trap::Ctx ctx{};
      uint32_t reply[256], size = 0;
      memset(reply, 0xa5, sizeof reply);
      uint64_t notifier = 0;
      bool ok = mig::parse(rq);
      if (ok) mig::serve(ctx, mig::Kobj::kThread, rq, reinterpret_cast<uint8_t*>(reply), sizeof reply, &size, &notifier);
      ok = ok && size == 40 + 4 * 130 && reply[5] == 3603 + 100 && reply[8] == 0 && reply[9] == 130;
      for (uint32_t i = 0; ok && i < 130; ++i) ok = reply[10 + i] == 0;
      check(ok, "thread_get_state ARM_DEBUG_STATE64 MIG reply carries 130 zero words");
    }

    // Repeated unsupported or short-buffer thread_get_state calls log once per (flavor, count).
    // ARM_DEBUG_STATE32 (14, 66 words) stays refused: XNU has none for a 64-bit thread.
    const int logged = g_get_state_logs;
    cnt = 66;
    const int r1 = thread_get_state_port(kSelfPort, 14, dbg, &cnt);
    cnt = 66;
    const int r2 = thread_get_state_port(kSelfPort, 14, dbg, &cnt);
    check(r1 == 4 && r2 == 4 && g_get_state_logs == logged + 1 &&
              strcmp(g_last_get_state_log, "ikernel: thread_get_state: flavor 14 count 66") == 0,
          "repeated thread_get_state (14, 66) logs once");
    cnt = 67;
    const int r3 = thread_get_state_port(kSelfPort, 14, dbg, &cnt);
    cnt = 67;
    const int r4 = thread_get_state_port(kSelfPort, 14, dbg, &cnt);
    check(r3 == 4 && r4 == 4 && g_get_state_logs == logged + 2 &&
              strcmp(g_last_get_state_log, "ikernel: thread_get_state: flavor 14 count 67") == 0,
          "adjacent thread_get_state (14, 67) logs separately and once");
    cnt = 0;
    const int r5 = thread_get_state_port(kSelfPort, 0, dbg, &cnt);
    cnt = 0;
    const int r6 = thread_get_state_port(kSelfPort, 0, dbg, &cnt);
    check(r5 == 4 && r6 == 4 && g_get_state_logs == logged + 3 &&
              strcmp(g_last_get_state_log, "ikernel: thread_get_state: flavor 0 count 0") == 0,
          "thread_get_state (0, 0) logs once without colliding with empty slots");
    cnt = 1;
    const int r7 = thread_get_state_port(kSelfPort, 6, dbg, &cnt);
    cnt = 1;
    const int r8 = thread_get_state_port(kSelfPort, 6, dbg, &cnt);
    check(r7 == 4 && r8 == 4 && g_get_state_logs == logged + 4 &&
              strcmp(g_last_get_state_log, "ikernel: thread_get_state: flavor 6 count 1") == 0,
          "short-buffer thread_get_state (6, 1) logs once");

    // Forked children reset deduplication state and log their own first occurrence.
    guest_signals_on_fork(nullptr);
    cnt = 66;
    const int f1 = thread_get_state_port(kSelfPort, 14, dbg, &cnt);
    cnt = 66;
    const int f2 = thread_get_state_port(kSelfPort, 14, dbg, &cnt);
    check(f1 == 4 && f2 == 4 && g_get_state_logs == logged + 5 &&
              strcmp(g_last_get_state_log, "ikernel: thread_get_state: flavor 14 count 66") == 0,
          "fork reset allows thread_get_state (14, 66) to log once again");
    cnt = 0;
    const int f3 = thread_get_state_port(kSelfPort, 0, dbg, &cnt);
    cnt = 0;
    const int f4 = thread_get_state_port(kSelfPort, 0, dbg, &cnt);
    check(f3 == 4 && f4 == 4 && g_get_state_logs == logged + 6 &&
              strcmp(g_last_get_state_log, "ikernel: thread_get_state: flavor 0 count 0") == 0,
          "fork reset allows thread_get_state (0, 0) to log once again");
  }

  // 7. task_info (MIG 3405) exact and short capacities for flavors 7, 14, 19, 24, 28.
  {
    auto call_task_info = [](int32_t fl, uint32_t cnt, int32_t* ret_out, uint32_t* cnt_out, uint32_t* first_word) {
      uint8_t body[16] = {0, 0, 0, 0, 1, 0, 0, 0};
      memcpy(body + 8, &fl, 4);
      memcpy(body + 12, &cnt, 4);
      mig::Request rq{};
      rq.size = 40;
      rq.remote = 0x103;
      rq.local = 0x2003;
      rq.id = 3405;  // MIG_task_info_from_user
      rq.kobj_pid = getpid();
      rq.body = body;
      if (!mig::parse(rq)) return false;
      trap::Ctx ctx{};
      uint8_t reply[512] = {};
      uint32_t rsize = 0;
      uint64_t notifier = 0;
      mig::serve(ctx, mig::Kobj::kTask, rq, reply, sizeof reply, &rsize, &notifier);
      memcpy(ret_out, reply + 32, 4);
      if (*ret_out == 0) {
        memcpy(cnt_out, reply + 36, 4);
        if (first_word) memcpy(first_word, reply + 40, 4);
      }
      return true;
    };
    int32_t tret = -1;
    uint32_t tcnt = 0, tw0 = 0;
    check(call_task_info(7, 7, &tret, &tcnt, nullptr) && tret == kKernInvalidArgument,
          "TASK_KERNELMEMORY_INFO (7) rejects short 7-word buffer");
    check(call_task_info(7, 8, &tret, &tcnt, nullptr) && tret == kKernSuccess && tcnt == 8,
          "TASK_KERNELMEMORY_INFO (7) returns 8 words");
    check(call_task_info(14, 16, &tret, &tcnt, nullptr) && tret == kKernInvalidArgument,
          "obsolete TASK_SCHED_INFO (14) returns KERN_INVALID_ARGUMENT");
    check(call_task_info(19, 15, &tret, &tcnt, nullptr) && tret == kKernInvalidArgument,
          "TASK_EXTMOD_INFO (19) rejects short 15-word buffer");
    check(call_task_info(19, 16, &tret, &tcnt, nullptr) && tret == kKernSuccess && tcnt == 16,
          "TASK_EXTMOD_INFO (19) returns 16 words");
    check(call_task_info(24, 16, &tret, &tcnt, nullptr) && tret == 46 /*KERN_NOT_SUPPORTED*/,
          "obsolete TASK_TRACE_MEMORY_INFO (24) returns KERN_NOT_SUPPORTED");
    check(call_task_info(28, 1, &tret, &tcnt, &tw0) && tret == kKernSuccess && tcnt == 1 && tw0 == 0x3u,
          "TASK_FLAGS_INFO (28) returns TF_LP64 | TF_64B_DATA");
  }

  // 8. Staged mach_vm_read_overwrite (4808) / vm_read_overwrite (3809) and verified x18 TSD fault recovery.
  {
#ifndef MAP_FIXED_NOREPLACE
#define MAP_FIXED_NOREPLACE 0x100000
#endif
    uint64_t gbase = 0;
    for (int step = 0; step < 256; ++step) {
      uint64_t cand = vm::kGuestLo + static_cast<uint64_t>(step) * 0x8000ull;
      void* mp = mmap(reinterpret_cast<void*>(cand), 0x8000, PROT_READ | PROT_WRITE,
                      MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
      if (mp == reinterpret_cast<void*>(cand)) {
        // Leave the second 16 KiB page unmapped to test cross-page partial reads deterministically.
        munmap(reinterpret_cast<void*>(cand + 0x4000), 0x4000);
        gbase = cand;
        break;
      }
      if (mp != MAP_FAILED) munmap(mp, 0x8000);
    }
    check(gbase != 0, "reserve guest page pair for mach_vm_read_overwrite and TSD tests");
    if (gbase != 0) {
      auto run_read_overwrite = [](uint32_t mig_id, uint64_t src_addr, uint64_t sz, uint64_t dst_addr,
                                   int32_t* ret_out, uint64_t* outsize_out) {
        uint8_t body[32] = {0, 0, 0, 0, 1, 0, 0, 0};
        memcpy(body + 8, &src_addr, 8);
        memcpy(body + 16, &sz, 8);
        memcpy(body + 24, &dst_addr, 8);
        mig::Request rq{};
        rq.size = 24 + sizeof body;
        rq.remote = 0x103;
        rq.local = 0x2003;
        rq.id = mig_id;
        rq.body = body;
        if (!mig::parse(rq)) return false;
        trap::Ctx ctx{};
        uint8_t reply[128] = {};
        uint32_t rsize = 0;
        uint64_t notifier = 0;
        mig::serve(ctx, mig::Kobj::kTask, rq, reply, sizeof reply, &rsize, &notifier);
        memcpy(ret_out, reply + 32, 4);
        if (*ret_out == 0 && outsize_out) memcpy(outsize_out, reply + 36, 8);
        return true;
      };

      const char kSrcText[16] = "vm_read_ok_1234";
      memcpy(reinterpret_cast<void*>(gbase + 128), kSrcText, sizeof kSrcText);
      int32_t ret = -1;
      uint64_t outsize = 0;
      check(run_read_overwrite(4808, gbase + 128, sizeof kSrcText, gbase + 256, &ret, &outsize) &&
                ret == kKernSuccess && outsize == sizeof kSrcText &&
                memcmp(reinterpret_cast<void*>(gbase + 256), kSrcText, sizeof kSrcText) == 0,
            "mach_vm_read_overwrite copies guest bytes into guest buffer");

      // Source addresses outside [kGuestLo, guest_hi()) must never read host/ikernel memory.
      check(!vm::range_in_guest(reinterpret_cast<uint64_t>(kSrcText), sizeof kSrcText),
            "host stack buffer lies outside guest range");
      memset(reinterpret_cast<void*>(gbase + 256), 0x5a, sizeof kSrcText);
      check(run_read_overwrite(4808, reinterpret_cast<uint64_t>(kSrcText), sizeof kSrcText, gbase + 256, &ret,
                               nullptr) &&
                ret == 1 /*KERN_INVALID_ADDRESS*/ &&
                memcmp(reinterpret_cast<void*>(gbase + 256), "\x5a\x5a\x5a\x5a\x5a\x5a\x5a\x5a\x5a\x5a\x5a\x5a\x5a\x5a\x5a\x5a",
                       sizeof kSrcText) == 0,
            "mach_vm_read_overwrite rejects host stack source and leaves dst untouched");
      check(run_read_overwrite(4808, vm::kGuestLo - 8, 16, gbase + 256, &ret, nullptr) &&
                ret == 1 /*KERN_INVALID_ADDRESS*/,
            "mach_vm_read_overwrite rejects source straddling kGuestLo");
      check(run_read_overwrite(4808, vm::guest_hi() - 8, 16, gbase + 256, &ret, nullptr) &&
                ret == 1 /*KERN_INVALID_ADDRESS*/,
            "mach_vm_read_overwrite rejects source straddling guest_hi");
      check(run_read_overwrite(4808, UINT64_MAX - 8, 16, gbase + 256, &ret, nullptr) &&
                ret == 1 /*KERN_INVALID_ADDRESS*/,
            "mach_vm_read_overwrite rejects wrapping source range");
      check(run_read_overwrite(4808, 0, 0, 0, &ret, &outsize) && ret == kKernSuccess && outsize == 0,
            "zero-length mach_vm_read_overwrite succeeds with outsize 0");

      auto run_vm_read = [](mig::Kobj kind, uint64_t src_addr, uint64_t sz, uint32_t body_len,
                            uint8_t* reply_out, uint32_t cap, uint32_t* rsize_out) {
        uint8_t body[24] = {0, 0, 0, 0, 1, 0, 0, 0};
        memcpy(body + 8, &src_addr, 8);
        memcpy(body + 16, &sz, 8);
        mig::Request rq{};
        rq.size = 24 + body_len;
        rq.remote = 0x103;
        rq.local = 0x2003;
        rq.id = 4804;  // MIG_mach_vm_read
        rq.body = body;
        if (!mig::parse(rq)) return false;
        trap::Ctx ctx{};
        uint64_t notifier = 0;
        mig::serve(ctx, kind, rq, reply_out, cap, rsize_out, &notifier);
        return true;
      };
      uint8_t rbuf[128] = {};
      uint32_t rsize = 0;
      uint32_t rbits = 0, ool_len = 0, rcnt = 0;
      uint64_t ool_ptr = 0;
      check(run_vm_read(mig::Kobj::kTask, gbase + 128, sizeof kSrcText, 24, rbuf, sizeof rbuf, &rsize),
            "mach_vm_read parses valid guest request");
      memcpy(&rbits, rbuf, 4);
      memcpy(&ool_ptr, rbuf + 28, 8);
      memcpy(&ool_len, rbuf + 40, 4);
      memcpy(&rcnt, rbuf + 52, 4);
      check((rbits & 0x80000000u) != 0 && rbuf[39] == 1 && ool_ptr != 0 &&
                ool_len == sizeof kSrcText && rcnt == sizeof kSrcText &&
                memcmp(reinterpret_cast<const void*>(ool_ptr), kSrcText, sizeof kSrcText) == 0,
            "mach_vm_read returns guest bytes in OOL descriptor");

      auto vm_read_err = [&](mig::Kobj kind, uint64_t src_addr, uint64_t sz, uint32_t body_len) -> int32_t {
        uint8_t reply[128] = {};
        uint32_t sz_out = 0;
        if (!run_vm_read(kind, src_addr, sz, body_len, reply, sizeof reply, &sz_out)) return -1;
        uint32_t bits = 0;
        memcpy(&bits, reply, 4);
        if (bits & 0x80000000u) return 0;
        int32_t kr = -1;
        memcpy(&kr, reply + 32, 4);
        return kr;
      };
      check(vm_read_err(mig::Kobj::kTask, reinterpret_cast<uint64_t>(kSrcText), sizeof kSrcText, 24) ==
                1 /*KERN_INVALID_ADDRESS*/,
            "mach_vm_read rejects host stack source");
      check(vm_read_err(mig::Kobj::kTask, vm::kGuestLo - 8, 16, 24) == 1 /*KERN_INVALID_ADDRESS*/,
            "mach_vm_read rejects source straddling kGuestLo");
      check(vm_read_err(mig::Kobj::kTask, vm::guest_hi() - 8, 16, 24) == 1 /*KERN_INVALID_ADDRESS*/,
            "mach_vm_read rejects source straddling guest_hi");
      check(vm_read_err(mig::Kobj::kTask, UINT64_MAX - 8, 16, 24) == 1 /*KERN_INVALID_ADDRESS*/,
            "mach_vm_read rejects wrapping source range");
      check(vm_read_err(mig::Kobj::kThread, gbase + 128, sizeof kSrcText, 24) ==
                4 /*KERN_INVALID_ARGUMENT*/,
            "mach_vm_read rejects non-task kobject port");
      check(vm_read_err(mig::Kobj::kTask, gbase + 128, sizeof kSrcText, 16) ==
                4 /*KERN_INVALID_ARGUMENT*/,
            "mach_vm_read rejects truncated payload");
      check(vm_read_err(mig::Kobj::kTask, gbase + 128, 0, 24) == 4 /*KERN_INVALID_ARGUMENT*/,
            "mach_vm_read rejects zero-length read");

      // Overlapping same-task range: dst = src + 4 must copy the original pre-write bytes cleanly.
      memcpy(reinterpret_cast<void*>(gbase + 512), "0123456789abcdef", 16);
      check(run_read_overwrite(3809, gbase + 512, 16, gbase + 516, &ret, &outsize) &&
                ret == kKernSuccess && outsize == 16 &&
                memcmp(reinterpret_cast<void*>(gbase + 516), "0123456789abcdef", 16) == 0,
            "vm_read_overwrite stages overlapping same-task range without aliasing");

      // Source spanning [mapped tail, unmapped next page) must fail without modifying sentinel dst.
      memcpy(reinterpret_cast<void*>(gbase + 0x4000 - 8), "TAILBYTE", 8);
      memset(reinterpret_cast<void*>(gbase + 1024), 0xa5, 32);
      check(run_read_overwrite(4808, gbase + 0x4000 - 8, 16, gbase + 1024, &ret, nullptr) &&
                ret == 1 /*KERN_INVALID_ADDRESS*/,
            "mach_vm_read_overwrite across unmapped boundary returns KERN_INVALID_ADDRESS");
      bool untouched = true;
      for (int i = 0; i < 32; ++i)
        if (reinterpret_cast<const uint8_t*>(gbase + 1024)[i] != 0xa5) untouched = false;
      check(untouched, "failed partial mach_vm_read_overwrite leaves destination sentinel untouched");

      // Verified TSD fault recovery vs unrelated null store with x18 == 0.
      auto* code = reinterpret_cast<uint32_t*>(gbase + 2048);
      code[0] = 0xAA1203E8u;  // mov x8, x18 (rewritten mrs x8, tpidrro_el0)
      code[1] = 0x927DF108u;  // and x8, x8, #-8
      code[2] = 0xF9401D00u;  // ldr x0, [x8, #0x38]
      ucontext_t uc{};
      uc.uc_mcontext.pc = gbase + 2048 + 8;
      uc.uc_mcontext.regs[18] = 0;
      uc.uc_mcontext.regs[8] = 0;
      check(try_heal_zero_x18_tsd_fault(&uc, 0x38, 0x16fe00003ull) &&
                uc.uc_mcontext.regs[18] == 0x16fe00003ull &&
                uc.uc_mcontext.regs[8] == 0x16fe00000ull,
            "try_heal_zero_x18_tsd_fault heals verified rewritten TPIDRRO_EL0 sequence");

      code[4] = 0xD2800000u;  // movz x0, #0
      code[5] = 0xF9000001u;  // str x1, [x0]
      ucontext_t uc_null{};
      uc_null.uc_mcontext.pc = gbase + 2048 + 20;
      uc_null.uc_mcontext.regs[18] = 0;
      uc_null.uc_mcontext.regs[0] = 0;
      check(!try_heal_zero_x18_tsd_fault(&uc_null, 0, 0x16fe00003ull) &&
                uc_null.uc_mcontext.regs[18] == 0 && uc_null.uc_mcontext.regs[0] == 0,
            "try_heal_zero_x18_tsd_fault rejects unrelated null store when x18 is cleared");

      munmap(reinterpret_cast<void*>(gbase), 0x4000);
    }

    // 8. MIG_mach_vm_remap_new (4821) and MIG_vm_remap_new (3832) wire layout and validation
    // (XNU osfmk/mach/mach_vm.defs, vm_map.defs, vm_statistics.h VM_FLAGS_USER_REMAP).
    {
      auto call_remap_new = [](mig::Kobj kind, uint64_t kdata, int32_t kpid, uint32_t id,
                               uint32_t bits, uint32_t dcnt, uint32_t extra_bytes,
                               uint32_t src_port, uint64_t addr, uint64_t size, uint64_t mask,
                               uint32_t flags, uint64_t src, int32_t copy, int32_t cur,
                               int32_t max, uint32_t inherit, uint8_t* reply, uint32_t cap,
                               uint32_t* rsize) {
        uint8_t body[128] = {};
        memcpy(body, &dcnt, 4);
        memcpy(body + 4, &src_port, 4);
        body[15] = 0;  // MACH_MSG_PORT_DESCRIPTOR
        uint32_t off = 16;
        if (extra_bytes) {
          body[off + 11] = 1;  // extra OOL descriptor
          off += extra_bytes;
        }
        uint8_t ndr[8] = {0, 0, 0, 0, 1, 0, 0, 0};
        memcpy(body + off, ndr, 8);
        off += 8;
        memcpy(body + off + 0, &addr, 8);
        memcpy(body + off + 8, &size, 8);
        memcpy(body + off + 16, &mask, 8);
        memcpy(body + off + 24, &flags, 4);
        memcpy(body + off + 28, &src, 8);
        memcpy(body + off + 36, &copy, 4);
        memcpy(body + off + 40, &cur, 4);
        memcpy(body + off + 44, &max, 4);
        memcpy(body + off + 48, &inherit, 4);
        mig::Request rq{};
        rq.bits = bits;
        rq.size = 24 + off + 52;
        rq.remote = 0x103;
        rq.local = 0x2003;
        rq.id = id;
        rq.body = body;
        rq.kobj_data = kdata;
        rq.kobj_pid = kpid;
        if (!mig::parse(rq)) return false;
        trap::Ctx ctx{};
        uint64_t notifier = 0;
        mig::serve(ctx, kind, rq, reply, cap, rsize, &notifier);
        return true;
      };

      const int32_t self_pid = ipc::pid_of_task(0);
      uint8_t reply[128] = {};
      uint32_t rsize = 0;
      uint32_t rid = 0;
      int32_t rc = 0, rcur = 0, rmax = 0;
      uint64_t raddr = 0;

      // Self task request via MIG_mach_vm_remap_new (4821).
      ipc::test_kobj_port = 0x5103;
      ipc::test_kobj_kind = mig::Kobj::kTask;
      ipc::test_kobj_data = 0;
      memobj::remap_calls = 0;
      memobj::remap_remote_calls = 0;
      check(call_remap_new(mig::Kobj::kTask, 0, self_pid, 4821, 0x80000000u, 1, 0, 0x5103,
                           0x200000000ull, 0x4000, 0, 0x100001 /*ANYWHERE|RETURN_DATA_ADDR*/,
                           0x210000000ull, 1, 1, 3, 1, reply, sizeof reply, &rsize),
            "mach_vm_remap_new self request served");
      memcpy(&rid, reply + 20, 4);
      memcpy(&rc, reply + 32, 4);
      memcpy(&raddr, reply + 36, 8);
      memcpy(&rcur, reply + 44, 4);
      memcpy(&rmax, reply + 48, 4);
      check(rsize == 52 && rid == 4921 && rc == 0 && raddr == 0x200002000ull &&
                rcur == 1 && rmax == 3 && memobj::remap_calls == 1 &&
                memobj::remap_last_inout && memobj::remap_last_flags == 0x100001,
            "mach_vm_remap_new self forwards prot_inout=true and returns 52-byte reply");

      // Alias MIG_vm_remap_new (3832) with remote target task and kTaskInfo src (allowed for copy=1).
      ipc::test_kobj_kind = mig::Kobj::kTaskInfo;
      ipc::test_kobj_data = (static_cast<uint64_t>(static_cast<uint32_t>(self_pid)) << 32) | 0u;
      check(call_remap_new(mig::Kobj::kTask, 3, 4242, 3832, 0x80000000u, 1, 0, 0x5103,
                           0x220000000ull, 0x4000, 0, 1, 0x210000000ull, 1, 1, 3, 1,
                           reply, sizeof reply, &rsize),
            "vm_remap_new remote request with kTaskInfo read src served");
      memcpy(&rid, reply + 20, 4);
      memcpy(&rc, reply + 32, 4);
      memcpy(&raddr, reply + 36, 8);
      check(rsize == 52 && rid == 3932 && rc == 0 && raddr == 0x220001000ull &&
                memobj::remap_remote_calls == 1 && memobj::remap_last_target == 3 &&
                memobj::remap_last_inout,
            "vm_remap_new forwards remote task and returns updated target address");

      // Validation errors must not invoke memobj.
      const int c0 = memobj::remap_calls, r0 = memobj::remap_remote_calls;
      auto check_err = [&](const char* label, int32_t want_err, mig::Kobj kind, uint64_t kdata,
                           int32_t kpid, uint32_t bits, uint32_t dcnt, uint32_t extra,
                           uint32_t sport, uint32_t flags, int32_t copy, int32_t cur,
                           int32_t max, uint32_t inh) {
        check(call_remap_new(kind, kdata, kpid, 4821, bits, dcnt, extra, sport,
                             0x200000000ull, 0x4000, 0, flags, 0x210000000ull, copy,
                             cur, max, inh, reply, sizeof reply, &rsize),
              label);
        memcpy(&rc, reply + 32, 4);
        check(rc == want_err && memobj::remap_calls == c0 && memobj::remap_remote_calls == r0,
              label);
      };

      // kTaskInfo with !copy and max=RW rejected.
      check_err("remap_new rejects kTaskInfo src for shared RW", 4, mig::Kobj::kTask, 0, self_pid,
                0x80000000u, 1, 0, 0x5103, 1, 0, 1, 3, 1);
      // Null / foreign src port rejected.
      check_err("remap_new rejects null src port", 4, mig::Kobj::kTask, 0, self_pid,
                0x80000000u, 1, 0, 0, 1, 1, 1, 3, 1);
      ipc::test_kobj_kind = mig::Kobj::kTask;
      ipc::test_kobj_data = 3;
      check_err("remap_new rejects foreign src task port", 4, mig::Kobj::kTask, 0, self_pid,
                0x80000000u, 1, 0, 0x5103, 1, 1, 1, 3, 1);
      ipc::test_kobj_data = 0;

      // Stale target pid and non-task target rejected.
      check_err("remap_new rejects stale target kobj_pid", 16, mig::Kobj::kTask, 3, 9999,
                0x80000000u, 1, 0, 0x5103, 1, 1, 1, 3, 1);
      check_err("remap_new rejects non-task target kobject", 16, mig::Kobj::kThread, 0, self_pid,
                0x80000000u, 1, 0, 0x5103, 1, 1, 1, 3, 1);

      // Protections, inherit, flags, and malformed MIG layouts.
      check_err("remap_new rejects W^X max_prot with KERN_PROTECTION_FAILURE", 2, mig::Kobj::kTask,
                0, self_pid, 0x80000000u, 1, 0, 0x5103, 1, 1, 1, 7, 1);
      check_err("remap_new rejects cur > max", 4, mig::Kobj::kTask, 0, self_pid,
                0x80000000u, 1, 0, 0x5103, 1, 1, 3, 1, 1);
      check_err("remap_new rejects invalid prot bits", 4, mig::Kobj::kTask, 0, self_pid,
                0x80000000u, 1, 0, 0x5103, 1, 1, 0x10, 0x10, 1);
      check_err("remap_new rejects invalid inherit", 4, mig::Kobj::kTask, 0, self_pid,
                0x80000000u, 1, 0, 0x5103, 1, 1, 1, 3, 3);
      check_err("remap_new rejects disallowed VM_FLAGS_ALIAS_MASK flag", 4, mig::Kobj::kTask, 0,
                self_pid, 0x80000000u, 1, 0, 0x5103, 1 | (1u << 24), 1, 1, 3, 1);
      check_err("remap_new rejects non-complex request", -304, mig::Kobj::kTask, 0, self_pid,
                0, 1, 0, 0x5103, 1, 1, 1, 3, 1);
      check_err("remap_new rejects extra OOL descriptor (dcnt=2, 116 bytes)", -304, mig::Kobj::kTask,
                0, self_pid, 0x80000000u, 2, 16, 0x5103, 1, 1, 1, 3, 1);

      // 92-byte legacy-sized payload for mach_vm_remap_new must fail MIG_BAD_ARGUMENTS.
      {
        uint8_t legacy_body[68] = {};
        uint32_t one = 1, sport = 0x5103;
        memcpy(legacy_body, &one, 4);
        memcpy(legacy_body + 4, &sport, 4);
        uint8_t ndr[8] = {0, 0, 0, 0, 1, 0, 0, 0};
        memcpy(legacy_body + 16, ndr, 8);
        mig::Request lrq{};
        lrq.bits = 0x80000000u;
        lrq.size = 24 + sizeof legacy_body;  // 92 bytes (44-byte data_size)
        lrq.remote = 0x103;
        lrq.local = 0x2003;
        lrq.id = 4821;
        lrq.body = legacy_body;
        lrq.kobj_data = 0;
        lrq.kobj_pid = self_pid;
        check(mig::parse(lrq), "legacy-sized mach_vm_remap_new parses");
        trap::Ctx ctx{};
        uint64_t notifier = 0;
        mig::serve(ctx, mig::Kobj::kTask, lrq, reply, sizeof reply, &rsize, &notifier);
        memcpy(&rc, reply + 32, 4);
        check(rc == -304 && memobj::remap_calls == c0,
              "mach_vm_remap_new rejects 92-byte legacy layout with MIG_BAD_ARGUMENTS");
      }

      ipc::test_kobj_port = 0;
    }
  }

  // task_policy_get / task_policy_set for TASK_SUPPRESSION_POLICY (flavor 3)
  {
    proc::g_sup_ok = true;
    proc::g_sup = {};
    uint8_t ndr[8] = {0, 0, 0, 0, 1, 0, 0, 0};
    auto call_get = [&](mig::Kobj kind, uint32_t flavor, uint32_t want, uint32_t get_default,
                        uint32_t* out_rc, uint32_t* out_cnt, uint32_t out_info[16],
                        uint32_t* out_def) {
      uint8_t body[20] = {};
      memcpy(body, ndr, 8);
      memcpy(body + 8, &flavor, 4);
      memcpy(body + 12, &want, 4);
      memcpy(body + 16, &get_default, 4);
      mig::Request rq{};
      rq.size = 24 + sizeof body;
      rq.remote = 0x103;
      rq.local = 0x2003;
      rq.id = 3421;  // task_policy_get
      rq.body = body;
      rq.kobj_pid = 42;
      check(mig::parse(rq), "task_policy_get parses");
      uint8_t reply[256] = {};
      uint32_t rsize = 0;
      uint64_t notifier = 0;
      trap::Ctx ctx{};
      mig::serve(ctx, kind, rq, reply, sizeof reply, &rsize, &notifier);
      memcpy(out_rc, reply + 32, 4);
      if (*out_rc == 0 && out_cnt && out_info && out_def) {
        memcpy(out_cnt, reply + 36, 4);
        memcpy(out_info, reply + 40, 4 * (*out_cnt));
        memcpy(out_def, reply + 40 + 4 * (*out_cnt), 4);
      }
    };
    auto call_set = [&](mig::Kobj kind, uint32_t flavor, uint32_t cnt, const uint32_t* info,
                        uint32_t* out_rc) {
      uint8_t body[16 + 64] = {};
      memcpy(body, ndr, 8);
      memcpy(body + 8, &flavor, 4);
      memcpy(body + 12, &cnt, 4);
      if (cnt) memcpy(body + 16, info, 4 * cnt);
      mig::Request rq{};
      rq.size = 24 + 16 + 4 * cnt;
      rq.remote = 0x103;
      rq.local = 0x2003;
      rq.id = 3420;  // task_policy_set
      rq.body = body;
      rq.kobj_pid = 42;
      check(mig::parse(rq), "task_policy_set parses");
      uint8_t reply[128] = {};
      uint32_t rsize = 0;
      uint64_t notifier = 0;
      trap::Ctx ctx{};
      mig::serve(ctx, kind, rq, reply, sizeof reply, &rsize, &notifier);
      memcpy(out_rc, reply + 32, 4);
    };

    uint32_t rc = 0, cnt = 0, def = 1, info[16] = {};
    call_get(mig::Kobj::kTask, 3, 16, 0, &rc, &cnt, info, &def);
    check(rc == 0 && cnt == 16 && def == 0 && info[0] == 0,
          "task_policy_get TASK_SUPPRESSION_POLICY initial zeros");

    call_get(mig::Kobj::kTask, 3, 15, 0, &rc, nullptr, nullptr, nullptr);
    check(rc == 4, "task_policy_get TASK_SUPPRESSION_POLICY rejects short count");

    uint32_t set_info[16] = {1, 2, 0x00FF0003u, 1, 0, 0, 0x00FE0002u, 1, 3};
    identity::g_mac = false;
    call_set(mig::Kobj::kTask, 3, 16, set_info, &rc);
    check(rc == 4, "task_policy_set TASK_SUPPRESSION_POLICY rejects non-macOS");

    identity::g_mac = true;
    call_set(mig::Kobj::kTask, 3, 16, set_info, &rc);
    check(rc == 0, "task_policy_set TASK_SUPPRESSION_POLICY succeeds on macOS");
    call_get(mig::Kobj::kTask, 3, 16, 0, &rc, &cnt, info, &def);
    check(rc == 0 && cnt == 16 && info[0] == 1 && info[1] == 1 && info[2] == 0x00FF0003u &&
              info[3] == 1 && info[6] == 0x00FE0002u && info[7] == 1 && info[8] == 1,
          "task_policy_get TASK_SUPPRESSION_POLICY round-trips normalized fields");
    call_get(mig::Kobj::kTask, 3, 16, 1, &rc, &cnt, info, &def);
    check(rc == 0 && cnt == 16 && def == 1 && info[0] == 0 && info[2] == 0 && info[6] == 0,
          "task_policy_get TASK_SUPPRESSION_POLICY get_default returns zeros");
    uint32_t bad_lat[16] = {1, 0, 0x12345678u};
    call_set(mig::Kobj::kTask, 3, 16, bad_lat, &rc);
    check(rc == 4, "task_policy_set TASK_SUPPRESSION_POLICY rejects invalid latency QoS");
    uint32_t bad_tp[16] = {1, 0, 0, 0, 0, 0, 0x12345678u};
    call_set(mig::Kobj::kTask, 3, 16, bad_tp, &rc);
    check(rc == 4, "task_policy_set TASK_SUPPRESSION_POLICY rejects invalid throughput QoS");
    call_set(mig::Kobj::kTask, 3, 15, set_info, &rc);
    check(rc == 4, "task_policy_set TASK_SUPPRESSION_POLICY rejects short count");
    call_set(mig::Kobj::kTaskName, 3, 16, set_info, &rc);
    check(rc == 4, "task_policy_set TASK_SUPPRESSION_POLICY rejects kTaskName");
    identity::g_mac = false;
    proc::g_sup_ok = false;
  }

  printf(failures ? "FAILED\n" : "done\n");
  return failures != 0;
}
