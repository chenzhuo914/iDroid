// SPDX-License-Identifier: GPL-3.0-or-later

// Host test of kernel/wifi.cpp and the Wi-Fi host link in kernel/hostlink.cpp
// (built for Android, run on the device or arm64 Linux via scripts/test-host.sh):
// 1. Unix socket report ingestion and validation (including security bounds).
// 2. Apple80211 ioctls: STATE, ASSOCIATE_RESULT, RSSI dBm unit, RSSI_BOUNDS,
//    channel-filtered SCAN_REQ/SCAN_RESULT, and Open/Unknown vs WPA2/WPA3 security.
// 3. PF_SYSTEM SYSPROTO_EVENT delivery: host power transitions, 0x21c-byte ASSOC_DONE,
//    data-link "en" unit 0, effective en0 IPv4 transitions (VPN/handover), and Wi-Fi
//    loss with cellular active.
#include <arpa/inet.h>
#include <poll.h>
#include <pthread.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/uio.h>
#include <sys/un.h>
#include <unistd.h>

#include <atomic>
#include <cerrno>
#include <chrono>
#include <cstdarg>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <thread>
#include <vector>

#include "../../kernel/battery.h"
#include "../../kernel/darwin.h"
#include "../../kernel/hostlink.h"
#include "../../kernel/network_route.h"
#include "../../kernel/shm.h"
#include "../../kernel/torch.h"
#include "../../kernel/trap.h"
#include "../../kernel/vm.h"
#include "../../kernel/wifi.h"

namespace idroid {
namespace identity { bool mac() { return false; } bool phone() { return true; } }
bool g_carplay = false;
char g_exe_path[1024]{};

uint32_t g_log_mask = 0;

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

int create_host_thread(pthread_t* t, const pthread_attr_t* attr, void* (*fn)(void*), void* arg) {
  return pthread_create(t, attr, fn, arg);
}

namespace battery {
void report(const Report&) {}
}  // namespace battery

namespace torch {
void set_bridge_enabled() {}
void report(const Status&) {}
bool desired(uint32_t*, float*, uint32_t*, int32_t*) { return false; }
void clear_owner_if(int32_t) {}
void wait_desired_change(uint32_t, int) {}
}  // namespace torch

static std::atomic<uint32_t> g_mock_en0_addr{0};
static std::atomic<uint32_t> g_mock_en0_mask{0};

namespace trap {
// Stand in for bsd_net's descriptor table. socktest exercises its lookup.
static int surviving_alias = -1;
int carplay_socket_alias(int closing, dev_t dev, ino_t ino) {
  struct stat st{};
  if (surviving_alias >= 0 && surviving_alias != closing && !fstat(surviving_alias, &st) &&
      st.st_dev == dev && st.st_ino == ino) return surviving_alias;
  return -1;
}
static NetworkRoute route;
NetworkRoute network_route() { return route; }
bool net_en0_ipv4(uint32_t* addr, uint32_t* mask) {
  uint32_t a = g_mock_en0_addr.load(std::memory_order_acquire);
  uint32_t m = g_mock_en0_mask.load(std::memory_order_acquire);
  if (addr) *addr = a;
  if (mask) *mask = m;
  return a != 0;
}
// Mirror kernel/bsd_sysctl.cpp so PROT_NONE / PROT_READ pages inside the guest mapping
// return false instead of faulting the test process.
bool copy_in(void* dst, uint64_t src, size_t n) {
  if (!vm::range_in_guest(src, n)) return false;
  iovec local{dst, n}, remote{reinterpret_cast<void*>(src), n};
  return process_vm_readv(getpid(), &local, 1, &remote, 1, 0) == static_cast<ssize_t>(n);
}
bool copy_out(uint64_t dst, const void* src, size_t n) {
  if (!vm::range_in_guest(dst, n)) return false;
  iovec local{const_cast<void*>(src), n}, remote{reinterpret_cast<void*>(dst), n};
  return process_vm_writev(getpid(), &local, 1, &remote, 1, 0) == static_cast<ssize_t>(n);
}
}  // namespace trap

}  // namespace idroid

using namespace idroid;

namespace {

int g_failures = 0;

void check(bool cond, const char* msg) {
  if (!cond) {
    fprintf(stderr, "FAIL: %s\n", msg);
    ++g_failures;
  }
}

struct A80211Req {
  char ifname[16];
  uint32_t req_type;
  int32_t req_val;
  uint32_t req_len;
  uint32_t pad;
  uint64_t req_data;
};
static_assert(sizeof(A80211Req) == 40);

struct A80211Channel {
  uint32_t version;
  uint32_t channel;
  uint32_t flags;
};
static_assert(sizeof(A80211Channel) == 12);

struct KevFilter {
  uint32_t vendor;
  uint32_t kev_class;
  uint32_t kev_subclass;
};

struct KevMsg {
  uint32_t total_size;
  uint32_t vendor_code;
  uint32_t kev_class;
  uint32_t kev_subclass;
  uint32_t id;
  uint32_t event_code;
  uint8_t data[600];
};

constexpr uint32_t kSiocGA80211 = 0xc02869c9u;
constexpr uint32_t kSiocSA80211 = 0x802869c8u;

uint8_t* g_guest_mem = nullptr;

uint8_t* init_guest_mem() {
  const uint64_t hints[] = {vm::kGuestLo, vm::kGuestLo + (1ull << 32), vm::kGuestLo + (1ull << 33)};
  for (uint64_t hint : hints) {
    void* p = mmap(reinterpret_cast<void*>(hint), 1 << 20, PROT_READ | PROT_WRITE,
                   MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p != MAP_FAILED && vm::range_in_guest(reinterpret_cast<uint64_t>(p), 1 << 20))
      return static_cast<uint8_t*>(p);
    if (p != MAP_FAILED) munmap(p, 1 << 20);
  }
  fprintf(stderr, "wifitest: mmap guest memory failed\n");
  exit(1);
}

trap::Sys a80211_get(uint32_t type, void* buf, uint32_t len, int32_t* out_val = nullptr) {
  auto* req = reinterpret_cast<A80211Req*>(g_guest_mem);
  uint8_t* gbuf = g_guest_mem + 256;
  memset(req, 0, sizeof *req);
  memcpy(req->ifname, "en0", 4);
  req->req_type = type;
  req->req_len = len;
  req->req_data = buf ? reinterpret_cast<uint64_t>(gbuf) : 0;
  if (buf && len) memcpy(gbuf, buf, len);
  trap::Sys res{};
  bool handled = wifi::handle_ioctl(0, kSiocGA80211, reinterpret_cast<uint64_t>(req), &res);
  check(handled, "SIOCGA80211 handled");
  if (buf && len) memcpy(buf, gbuf, len);
  if (out_val) *out_val = req->req_val;
  return res;
}

trap::Sys a80211_set(uint32_t type, void* buf, uint32_t len) {
  auto* req = reinterpret_cast<A80211Req*>(g_guest_mem);
  uint8_t* gbuf = g_guest_mem + 256;
  memset(req, 0, sizeof *req);
  memcpy(req->ifname, "en0", 4);
  req->req_type = type;
  req->req_len = len;
  req->req_data = buf ? reinterpret_cast<uint64_t>(gbuf) : 0;
  if (buf && len) memcpy(gbuf, buf, len);
  trap::Sys res{};
  bool handled = wifi::handle_ioctl(0, kSiocSA80211, reinterpret_cast<uint64_t>(req), &res);
  check(handled, "SIOCSA80211 handled");
  return res;
}

// A SIOCSA80211 whose payload is at an address of the caller's choosing.
trap::Sys a80211_set_at(uint32_t type, uint64_t data, uint32_t len) {
  auto* req = reinterpret_cast<A80211Req*>(g_guest_mem);
  memset(req, 0, sizeof *req);
  memcpy(req->ifname, "en0", 4);
  req->req_type = type;
  req->req_len = len;
  req->req_data = data;
  trap::Sys res{};
  bool handled = wifi::handle_ioctl(0, kSiocSA80211, reinterpret_cast<uint64_t>(req), &res);
  check(handled, "SIOCSA80211 handled");
  return res;
}

bool has_ie(const uint8_t* ies, size_t len, uint8_t target_id, uint8_t* out_akm = nullptr) {
  size_t pos = 0;
  while (pos + 2 <= len) {
    uint8_t id = ies[pos];
    uint8_t elen = ies[pos + 1];
    if (pos + 2 + elen > len) break;
    if (id == target_id) {
      if (out_akm && id == 48 && elen >= 18) *out_akm = ies[pos + 2 + 17];
      return true;
    }
    pos += 2 + elen;
  }
  return false;
}

int open_filtered_kev(uint32_t kev_class, uint32_t kev_subclass) {
  int fd = wifi::open_kev_socket();
  check(fd >= 0, "open_kev_socket succeeded");
  auto* f = reinterpret_cast<KevFilter*>(g_guest_mem + 128);
  *f = KevFilter{1, kev_class, kev_subclass};
  trap::Sys res{};
  check(wifi::set_kev_filter(fd, reinterpret_cast<uint64_t>(f), &res) && !res.err,
        "set_kev_filter succeeded");
  return fd;
}

bool recv_kev(int fd, KevMsg* out, int timeout_ms = 500) {
  pollfd pfd{fd, POLLIN, 0};
  if (poll(&pfd, 1, timeout_ms) <= 0) return false;
  memset(out, 0, sizeof *out);
  ssize_t n = recv(fd, out, sizeof *out, 0);
  return n >= 24;
}

wifi::Report make_report(const char* ssid, uint8_t sec, uint32_t freq, uint32_t wifi_ip) {
  wifi::Report r{};
  r.powered = 1;
  r.associated = 1;
  r.rssi = -42;
  r.frequency = freq;
  r.link_speed = 866;
  r.ipv4_addr = wifi_ip;
  r.ipv4_mask = htonl(0xffffff00u);
  r.ipv4_gw = htonl(0xc0a80101u);
  r.ssid_len = static_cast<uint32_t>(strlen(ssid));
  memcpy(r.ssid, ssid, r.ssid_len);
  static constexpr uint8_t kBssid[6] = {0x02, 0xd2, 0x7a, 0x11, 0x22, 0x33};
  memcpy(r.bssid, kBssid, 6);
  r.security = sec;
  return r;
}

bool send_framed_report(int fd, const wifi::Report& r) {
  uint8_t pkt[4 + sizeof(wifi::Report)];
  uint32_t magic = wifi::kReportMagic;
  memcpy(pkt, &magic, 4);
  memcpy(pkt + 4, &r, sizeof r);
  return send(fd, pkt, sizeof pkt, 0) == static_cast<ssize_t>(sizeof pkt);
}

bool send_framed_scans(int fd, uint32_t seq, const std::vector<wifi::ScanEntry>& entries) {
  std::vector<uint8_t> pkt(12 + entries.size() * sizeof(wifi::ScanEntry), 0);
  uint32_t magic = wifi::kScanMagic;
  uint32_t count = static_cast<uint32_t>(entries.size());
  memcpy(pkt.data() + 0, &magic, 4);
  memcpy(pkt.data() + 4, &seq, 4);
  memcpy(pkt.data() + 8, &count, 4);
  if (!entries.empty())
    memcpy(pkt.data() + 12, entries.data(), entries.size() * sizeof(wifi::ScanEntry));
  size_t off = 0;
  while (off < pkt.size()) {
    ssize_t n = send(fd, pkt.data() + off, pkt.size() - off, 0);
    if (n <= 0) return false;
    off += static_cast<size_t>(n);
  }
  return true;
}

bool recv_command(int fd, wifi::Command* out, int timeout_ms = 1000) {
  uint8_t* p = reinterpret_cast<uint8_t*>(out);
  size_t off = 0;
  while (off < sizeof(*out)) {
    pollfd pfd{fd, POLLIN, 0};
    if (poll(&pfd, 1, timeout_ms) <= 0) return false;
    ssize_t n = recv(fd, p + off, sizeof(*out) - off, 0);
    if (n <= 0) return false;
    off += static_cast<size_t>(n);
  }
  return true;
}

void test_socket_and_security() {
  int pair[2];
  check(socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, pair) == 0,
        "wifi client socketpair");
  std::thread reader([fd = pair[0]]() {
    hostlink::serve_wifi_client(fd);
    close(fd);
  });

  const uint32_t eff_ip = htonl(0x0a000002u);
  g_mock_en0_addr.store(eff_ip, std::memory_order_release);
  g_mock_en0_mask.store(htonl(0xffffff00u), std::memory_order_release);

  wifi::Report wpa2 = make_report("CorpWiFi", wifi::kSecWpa2Psk, 5240, htonl(0xc0a80132u));
  check(send_framed_report(pair[1], wpa2), "send WPA2 report over socket");
  check(wifi::wait_for_report(), "wait_for_report woke up");

  // Reject out-of-range security without overwriting the current report.
  wifi::Report bad = wpa2;
  bad.security = 99;
  bad.rssi = -99;
  check(send_framed_report(pair[1], bad), "send invalid security report");
  close(pair[1]);
  reader.join();

  wifi::Report cur{};
  wifi::current(&cur);
  check(cur.rssi == -42 && cur.security == wifi::kSecWpa2Psk,
        "invalid security report ignored");

  // STATE (13), ASSOCIATE_RESULT (21), RSSI (16) dBm unit, RSSI_BOUNDS (106).
  int32_t st_data[2] = {};
  int32_t st_val = 0;
  check(!a80211_get(13, st_data, sizeof st_data, &st_val).err &&
            st_val == 4 && st_data[0] == 1 && st_data[1] == 4,
        "STATE returns req_val=4 and {1, 4}");

  int32_t assoc_res = 0;
  check(!a80211_get(21, nullptr, 0, &assoc_res).err && assoc_res == 1,
        "ASSOCIATE_RESULT returns 1 on success");

  uint32_t rssi_buf[13] = {};
  check(!a80211_get(16, rssi_buf, sizeof rssi_buf).err &&
            rssi_buf[2] == 0 && static_cast<int32_t>(rssi_buf[3]) == -42,
        "RSSI uses APPLE80211_UNIT_DBM (0) and real value");

  int32_t bounds[4] = {};
  check(!a80211_get(106, bounds, sizeof bounds).err &&
            bounds[0] == 1 && bounds[1] == -100 && bounds[2] == -20 && bounds[3] == -80,
        "RSSI_BOUNDS returns {1, -100, -20, -80}");

  // WPA2-PSK: AUTH_TYPE upper == 8, Privacy bit set, RSN IE with AKM PSK (2).
  uint32_t auth[4] = {};
  check(!a80211_get(2, auth, sizeof auth).err && auth[1] == 1 && auth[2] == 8,
        "WPA2-PSK AUTH_TYPE upper is 8");
  std::vector<uint8_t> scan(2280, 0);
  check(!a80211_get(103, scan.data(), static_cast<uint32_t>(scan.size())).err,
        "CURRENT_NETWORK succeeds for WPA2");
  uint16_t cap = 0, ie_len = 0;
  uint8_t akm = 0;
  memcpy(&cap, scan.data() + 0x1a, 2);
  memcpy(&ie_len, scan.data() + 0x8a, 2);
  check((cap & 0x0010) != 0 && has_ie(scan.data() + 0x8c, ie_len, 48, &akm) && akm == 2,
        "WPA2 scan sets Privacy bit and PSK RSN IE");

  // Open network: NO Privacy bit, NO RSN IE, AUTH_TYPE upper == 0.
  wifi::report(make_report("CafeOpen", wifi::kSecOpen, 5240, htonl(0xc0a80132u)));
  memset(auth, 0, sizeof auth);
  check(!a80211_get(2, auth, sizeof auth).err && auth[1] == 1 && auth[2] == 0,
        "Open AUTH_TYPE upper is 0");
  std::fill(scan.begin(), scan.end(), 0);
  check(!a80211_get(103, scan.data(), static_cast<uint32_t>(scan.size())).err,
        "CURRENT_NETWORK succeeds for Open");
  memcpy(&cap, scan.data() + 0x1a, 2);
  memcpy(&ie_len, scan.data() + 0x8a, 2);
  check((cap & 0x0010) == 0 && !has_ie(scan.data() + 0x8c, ie_len, 48),
        "Open scan clears Privacy bit and omits RSN IE");

  // Unknown security must not claim WPA2 either.
  wifi::report(make_report("UnknownNet", wifi::kSecUnknown, 5240, htonl(0xc0a80132u)));
  memset(auth, 0, sizeof auth);
  check(!a80211_get(2, auth, sizeof auth).err && auth[2] == 0,
        "Unknown security AUTH_TYPE upper is 0");
  std::fill(scan.begin(), scan.end(), 0);
  check(!a80211_get(103, scan.data(), static_cast<uint32_t>(scan.size())).err,
        "CURRENT_NETWORK succeeds for Unknown");
  memcpy(&cap, scan.data() + 0x1a, 2);
  memcpy(&ie_len, scan.data() + 0x8a, 2);
  check((cap & 0x0010) == 0 && !has_ie(scan.data() + 0x8c, ie_len, 48),
        "Unknown security clears Privacy bit and omits RSN IE");

  // WPA3-SAE: Privacy bit set, RSN IE with AKM SAE (8), AUTH_TYPE upper == 64.
  wifi::report(make_report("HomeWPA3", wifi::kSecWpa3Sae, 5240, htonl(0xc0a80132u)));
  memset(auth, 0, sizeof auth);
  check(!a80211_get(2, auth, sizeof auth).err && auth[2] == 64,
        "WPA3-SAE AUTH_TYPE upper is 64");
  std::fill(scan.begin(), scan.end(), 0);
  check(!a80211_get(103, scan.data(), static_cast<uint32_t>(scan.size())).err,
        "CURRENT_NETWORK succeeds for WPA3");
  memcpy(&cap, scan.data() + 0x1a, 2);
  memcpy(&ie_len, scan.data() + 0x8a, 2);
  akm = 0;
  check((cap & 0x0010) != 0 && has_ie(scan.data() + 0x8c, ie_len, 48, &akm) && akm == 8,
        "WPA3 scan sets Privacy bit and SAE RSN IE");

  // Channel-filtered SCAN_REQ (10): current freq 5240 MHz = channel 48.
  std::vector<uint8_t> scan_req(0x48 + 2 * sizeof(A80211Channel), 0);
  uint32_t ch_n = 2;
  memcpy(scan_req.data() + 0x44, &ch_n, 4);
  A80211Channel miss_chs[2] = {{1, 1, 0x0a}, {1, 6, 0x0a}};
  memcpy(scan_req.data() + 0x48, miss_chs, sizeof miss_chs);
  check(!a80211_set(10, scan_req.data(), static_cast<uint32_t>(scan_req.size())).err,
        "SCAN_REQ with non-matching channels accepted");
  check(a80211_get(11, scan.data(), static_cast<uint32_t>(scan.size())).err == darwin::EIO_,
        "SCAN_RESULT returns EIO when channel does not match");

  A80211Channel hit_chs[2] = {{1, 36, 0x12}, {1, 48, 0x12}};
  memcpy(scan_req.data() + 0x48, hit_chs, sizeof hit_chs);
  check(!a80211_set(10, scan_req.data(), static_cast<uint32_t>(scan_req.size())).err,
        "SCAN_REQ with matching channel accepted");
  check(!a80211_get(11, scan.data(), static_cast<uint32_t>(scan.size())).err,
        "SCAN_RESULT yields entry on matching channel");
  check(a80211_get(11, scan.data(), static_cast<uint32_t>(scan.size())).err == darwin::EIO_,
        "SCAN_RESULT returns EIO after first entry");
}

void test_events_and_handover() {
  int fd_80211 = open_filtered_kev(6, 1);
  int fd_dl = open_filtered_kev(1, 2);
  int fd_inet = open_filtered_kev(1, 1);

  // Drain initial LINK_CHANGED sent by set_kev_filter when already associated.
  KevMsg msg{};
  check(recv_kev(fd_80211, &msg) && msg.event_code == 4,
        "initial 802.11 LINK_CHANGED delivered on filter setup");

  // The guest's POWER request is kept for the guest: Android's radio is not its to switch.
  // A request for the state it already sees makes no event, as wifid reasserts power on
  // POWER_CHANGED and an echo of each write made it loop.
  int scan_done = 0;
  auto drain = [&](int* power_events, bool* down, bool* assoc_done) {
    *power_events = 0;
    *down = *assoc_done = false;
    while (recv_kev(fd_80211, &msg, 100)) {
      if (msg.event_code == 1) ++*power_events;
      if (msg.event_code == 10) ++scan_done;
      if (msg.event_code == 9) *assoc_done = true;
      if (msg.event_code == 4) {
        uint32_t d = 0;
        memcpy(&d, msg.data + 16, 4);
        if (d == 1) *down = true;
      }
    }
  };
  int guest_power = 0;
  bool guest_down = false, guest_assoc = false;
  uint32_t power[6] = {1, 1, 1};  // version, radio count, state[4]
  check(!a80211_set(19, power, sizeof power).err, "POWER on acknowledged");
  drain(&guest_power, &guest_down, &guest_assoc);
  check(guest_power == 0 && !guest_down, "POWER on while on makes no event");

  power[2] = 0;
  check(!a80211_set(19, power, sizeof power).err, "POWER off acknowledged");
  uint32_t seen[6] = {};
  check(!a80211_get(19, seen, sizeof seen).err && seen[2] == 0, "POWER reads off after the guest's off");
  check(!wifi::powered() && !wifi::associated(), "the guest sees no Wi-Fi after its off");
  drain(&guest_power, &guest_down, &guest_assoc);
  check(guest_power == 1, "one POWER_CHANGED for the guest's off");
  check(guest_down, "802.11 LINK_CHANGED down for the guest's off");
  // en0 keeps its address (this hides Wi-Fi, it does not cut the network), so no link-off.
  check(!recv_kev(fd_dl, &msg, 100), "no KEV_DL_LINK_OFF for the guest's off while en0 has an address");

  check(!a80211_set(19, power, sizeof power).err, "POWER off again acknowledged");
  drain(&guest_power, &guest_down, &guest_assoc);
  check(guest_power == 0 && !guest_down, "POWER off while off makes no event");

  // Android's reports keep coming and stay out of the guest's sight while it is off.
  wifi::report(make_report("Elsewhere", wifi::kSecWpa2Psk, 2437, htonl(0xc0a80132u)));
  check(!a80211_get(19, seen, sizeof seen).err && seen[2] == 0, "POWER stays off across Android's report");
  drain(&guest_power, &guest_down, &guest_assoc);
  check(guest_power == 0 && !guest_assoc, "Android's report makes no 802.11 event while the guest is off");
  check(a80211_set(10, nullptr, 0).err == darwin::ENXIO_, "no scan while the guest is off");
  // Android scans on its own account too: the results are kept, the guest is not told.
  wifi::ScanEntry heard{};
  heard.rssi = -50;
  heard.frequency = 2437;
  heard.security = wifi::kSecWpa2Psk;
  heard.ssid_len = 9;
  memcpy(heard.ssid, "Elsewhere", 9);
  scan_done = 0;
  wifi::report_scans(1, &heard, 1);
  drain(&guest_power, &guest_down, &guest_assoc);
  check(scan_done == 0, "Android's scan makes no SCAN_DONE while the guest is off");
  wifi::report_scans(2, nullptr, 0);  // the scan tests below start with no table

  // A payload that cannot hold a state, or is not the guest's, changes nothing.
  uint32_t on_state[6] = {1, 1, 1};
  check(a80211_set(19, on_state, 8).err == darwin::EINVAL_, "POWER with a short payload is EINVAL");
  check(a80211_set_at(19, 0x1000, sizeof on_state).err == darwin::EFAULT_,
        "POWER with a payload that is not the guest's is EFAULT");
  check(!wifi::powered(), "and neither turned Wi-Fi on");
  drain(&guest_power, &guest_down, &guest_assoc);
  check(guest_power == 0, "nor made an event");

  // en0 gets another address that Android has not reported yet: it is report()'s to
  // publish, and the guest's switch neither announces it nor takes it for the old one.
  const uint32_t reported_en0 = g_mock_en0_addr.load(std::memory_order_acquire);
  const uint32_t unreported_en0 = htonl(0x0a000003u);
  check(unreported_en0 != reported_en0, "the unreported address differs from the reported one");
  g_mock_en0_addr.store(unreported_en0, std::memory_order_release);

  // On shows Android's latest state at once.
  power[2] = 1;
  check(!a80211_set(19, power, sizeof power).err, "POWER on acknowledged after off");
  check(!a80211_get(19, seen, sizeof seen).err && seen[2] == 1, "POWER reads on after the guest's on");
  check(wifi::powered() && wifi::associated(), "the guest sees Android's Wi-Fi again");
  wifi::Report back{};
  wifi::current(&back);
  check(back.ssid_len == 9 && !memcmp(back.ssid, "Elsewhere", 9),
        "and the network Android reported while it was off");
  drain(&guest_power, &guest_down, &guest_assoc);
  check(guest_power == 1 && guest_assoc && !guest_down,
        "one POWER_CHANGED and an ASSOC_DONE for the guest's on");
  check(recv_kev(fd_dl, &msg, 100) && msg.event_code == 13, "KEV_DL_LINK_ON for the guest's on");
  check(!recv_kev(fd_inet, &msg, 100), "no address event for an address Android has not reported");
  g_mock_en0_addr.store(reported_en0, std::memory_order_release);

  // On is Android's to give: with its radio off, the guest's on leaves Wi-Fi off.
  power[2] = 0;
  check(!a80211_set(19, power, sizeof power).err, "POWER off before Android's radio goes off");
  wifi::Report radio_off = make_report("Elsewhere", wifi::kSecWpa2Psk, 2437, htonl(0xc0a80132u));
  radio_off.powered = 0;
  radio_off.associated = 0;
  wifi::report(radio_off);
  drain(&guest_power, &guest_down, &guest_assoc);
  power[2] = 1;
  check(!a80211_set(19, power, sizeof power).err, "POWER on with Android's radio off acknowledged");
  check(!a80211_get(19, seen, sizeof seen).err && seen[2] == 0 && !wifi::powered(),
        "POWER stays off while Android's radio is off");
  drain(&guest_power, &guest_down, &guest_assoc);
  check(guest_power == 0, "and makes no POWER_CHANGED");
  wifi::report(make_report("Elsewhere", wifi::kSecWpa2Psk, 2437, htonl(0xc0a80132u)));
  check(wifi::powered(), "Android's radio coming back shows, the guest having asked for on");
  drain(&guest_power, &guest_down, &guest_assoc);
  check(guest_power == 1, "with one POWER_CHANGED");
  while (recv_kev(fd_dl, &msg, 100)) {
  }

  // A request without a payload carries the state in req_val: off and on again.
  check(!a80211_set(19, nullptr, 0).err && !wifi::powered(), "POWER with no payload and req_val 0 is off");
  check(!a80211_set(19, power, sizeof power).err && wifi::powered(), "and on again");
  drain(&guest_power, &guest_down, &guest_assoc);
  check(guest_power == 2, "a POWER_CHANGED for each of the two");
  wifi::report(make_report("HomeWPA3", wifi::kSecWpa3Sae, 5240, htonl(0xc0a80132u)));
  drain(&guest_power, &guest_down, &guest_assoc);
  while (recv_kev(fd_dl, &msg, 100)) {
  }
  check(!recv_kev(fd_inet, &msg, 100), "the guest's POWER requests leave en0's address alone");

  // VPN changes effective en0 IP while underlying Wi-Fi IP stays unchanged.
  const uint32_t old_eff = g_mock_en0_addr.load(std::memory_order_acquire);
  const uint32_t vpn_eff = htonl(0xc6120005u);  // 198.18.0.5
  g_mock_en0_addr.store(vpn_eff, std::memory_order_release);
  g_mock_en0_mask.store(htonl(0xffff0000u), std::memory_order_release);
  wifi::report(make_report("HomeWPA3", wifi::kSecWpa3Sae, 5240, htonl(0xc0a80132u)));

  KevMsg del_msg{}, add_msg{};
  check(recv_kev(fd_inet, &del_msg) && del_msg.event_code == 3 &&
            del_msg.total_size == 24 + 52,
        "KEV_INET_ADDR_DELETED delivered with 52-byte payload");
  uint32_t del_unit = 99, del_ip = 0;
  memcpy(&del_unit, del_msg.data + 4, 4);
  memcpy(&del_ip, del_msg.data + 24, 4);
  check(strcmp(reinterpret_cast<const char*>(del_msg.data + 8), "en") == 0 &&
            del_unit == 0 && del_ip == old_eff,
        "KEV_INET_ADDR_DELETED names en unit 0 with previous effective IP");

  check(recv_kev(fd_inet, &add_msg) && add_msg.event_code == 1 &&
            add_msg.total_size == 24 + 52,
        "KEV_INET_NEW_ADDR delivered with 52-byte payload");
  uint32_t add_ip = 0;
  memcpy(&add_ip, add_msg.data + 24, 4);
  check(add_ip == vpn_eff, "KEV_INET_NEW_ADDR announces effective VPN IP, not raw Wi-Fi IP");

  // Wi-Fi turns off while cellular keeps en0 effective IP alive:
  // 802.11 LINK_CHANGED down fires, but KEV_DL_LINK_OFF must NOT tear down en0.
  const uint32_t cell_ip = htonl(0x0a6b0109u);
  g_mock_en0_addr.store(cell_ip, std::memory_order_release);
  wifi::Report wifi_off{};
  wifi_off.powered = 0;
  wifi_off.associated = 0;
  wifi::report(wifi_off);
  wifi::report(wifi_off);

  int power_events = 0;
  bool saw_80211_down = false;
  while (recv_kev(fd_80211, &msg, 100)) {
    if (msg.event_code == 1) ++power_events;
    if (msg.event_code == 4) {
      uint32_t down = 0;
      memcpy(&down, msg.data + 16, 4);
      if (down == 1) saw_80211_down = true;
    }
  }
  check(power_events == 1, "one POWER_CHANGED for Android turning Wi-Fi off");
  check(saw_80211_down, "802.11 LINK_CHANGED down emitted when Wi-Fi turns off");
  check(!recv_kev(fd_dl, &msg, 100),
        "no KEV_DL_LINK_OFF while cellular keeps en0 active");

  // Re-associating to Wi-Fi emits 0x21c-byte ASSOC_DONE and KEV_DL_LINK_ON on "en" unit 0.
  wifi::report(make_report("Rejoined", wifi::kSecWpa2Psk, 5240, htonl(0xc0a80132u)));
  power_events = 0;
  bool saw_assoc_done = false;
  while (recv_kev(fd_80211, &msg, 150)) {
    if (msg.event_code == 1) ++power_events;
    if (msg.event_code == 9 && msg.total_size == 24 + 16 + 0x21c) {
      int32_t res = 0;
      uint32_t given = 0;
      memcpy(&res, msg.data + 16 + 0x214, 4);
      memcpy(&given, msg.data + 16 + 0x218, 4);
      if (strcmp(reinterpret_cast<const char*>(msg.data), "en0") == 0 && res == 1 && given == 1)
        saw_assoc_done = true;
    }
  }
  check(power_events == 1, "one POWER_CHANGED for Android turning Wi-Fi on");
  check(saw_assoc_done, "ASSOC_DONE carries 0x21c payload with result=1 and given=1");

  check(recv_kev(fd_dl, &msg, 150) && msg.event_code == 13,
        "KEV_DL_LINK_ON delivered on re-association");
  uint32_t dl_unit = 99;
  memcpy(&dl_unit, msg.data + 4, 4);
  check(strcmp(reinterpret_cast<const char*>(msg.data + 8), "en") == 0 && dl_unit == 0,
        "KEV_DL_LINK_ON carries name \"en\" and unit 0");

  wifi::on_fd_closed(fd_80211);
  wifi::on_fd_closed(fd_dl);
  wifi::on_fd_closed(fd_inet);
  close(fd_80211);
  close(fd_dl);
  close(fd_inet);
}

void test_scans_and_commands() {
  int pair[2];
  check(socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, pair) == 0,
        "wifi full-duplex client socketpair");
  std::thread session([fd = pair[0]]() {
    hostlink::serve_wifi_client(fd);
    close(fd);
  });

  // Send initial associated report so the session is live and client_connected is set.
  wifi::Report init_r = make_report("HomeNet", wifi::kSecWpa2Psk, 5240, htonl(0xc0a80132u));
  check(send_framed_report(pair[1], init_r), "send initial report on full-duplex link");
  std::this_thread::sleep_for(std::chrono::milliseconds(40));

  int fd_80211 = open_filtered_kev(6, 1);
  KevMsg msg{};
  check(recv_kev(fd_80211, &msg) && msg.event_code == 4,
        "initial LINK_CHANGED delivered for scan/command test");

  // 1. SCAN_REQ completes immediately even before Android supplies scan results (so denied
  //    scan permission never stalls the guest) and debounces kCmdScan within 4s.
  check(!a80211_set(10, nullptr, 0).err, "SCAN_REQ succeeds");
  check(recv_kev(fd_80211, &msg, 200) && msg.event_code == 10,
        "SCAN_DONE delivered immediately when no scan table exists yet");
  wifi::Command cmd{};
  check(recv_command(pair[1], &cmd) && cmd.magic == wifi::kCommandMagic &&
            cmd.op == wifi::kCmdScan && cmd.seq > 0,
        "host receives kCmdScan over full-duplex socket");
  // Fallback yields associated network when no scan table exists; empty IDWS batches during
  // fallback enumeration must not reset scan_index before terminating EIO.
  std::vector<uint8_t> fallback_scan(2280, 0);
  check(!a80211_get(11, fallback_scan.data(), static_cast<uint32_t>(fallback_scan.size())).err &&
            fallback_scan[0x60] == 7 && memcmp(fallback_scan.data() + 0x61, "HomeNet", 7) == 0,
        "SCAN_RESULT falls back to associated network before scan table arrives");
  check(send_framed_scans(pair[1], 10, {}), "send empty IDWS batch before fallback EIO");
  std::this_thread::sleep_for(std::chrono::milliseconds(40));
  check(!recv_kev(fd_80211, &msg, 60), "no extra SCAN_DONE on empty IDWS during fallback");
  check(a80211_get(11, fallback_scan.data(), static_cast<uint32_t>(fallback_scan.size())).err ==
            darwin::EIO_,
        "fallback SCAN_RESULT returns EIO despite empty IDWS before EIO");
  check(!a80211_set(10, nullptr, 0).err, "follow-up SCAN_REQ without scan table succeeds");
  check(recv_kev(fd_80211, &msg, 200) && msg.event_code == 10,
        "follow-up SCAN_REQ still emits SCAN_DONE without scan table");
  check(!recv_command(pair[1], &cmd, 80),
        "kCmdScan debounced within 4s even when scan table is still empty");
  check(!a80211_get(11, fallback_scan.data(), static_cast<uint32_t>(fallback_scan.size())).err,
        "follow-up fallback SCAN_RESULT yields associated network");
  check(a80211_get(11, fallback_scan.data(), static_cast<uint32_t>(fallback_scan.size())).err ==
            darwin::EIO_,
        "follow-up fallback SCAN_RESULT drains to EIO");

  // 2. Host replies with multi-AP 'IDWS' batch carrying raw HT (45) + RSN (48) IEs (no IE 0).
  wifi::ScanEntry ap1{};
  ap1.rssi = -45;
  ap1.frequency = 5240;  // ch 48
  ap1.security = wifi::kSecWpa2Psk;
  ap1.ssid_len = 7;
  memcpy(ap1.ssid, "HomeNet", 7);
  uint8_t b1[6] = {0x02, 0xd2, 0x7a, 0x11, 0x22, 0x33};
  memcpy(ap1.bssid, b1, 6);
  // Raw IEs: HT Capabilities (ID 45, 4 bytes) + RSN (ID 48, 20 bytes, AKM PSK=2 + 2B RSN caps).
  static constexpr uint8_t kRawIes[] = {
      45, 4, 0xef, 0x01, 0x17, 0xff,
      48, 20, 0x01, 0x00, 0x00, 0x0f, 0xac, 0x04,
      0x01, 0x00, 0x00, 0x0f, 0xac, 0x04,
      0x01, 0x00, 0x00, 0x0f, 0xac, 0x02,
      0x00, 0x00,
  };
  ap1.ie_len = sizeof kRawIes;
  memcpy(ap1.ies, kRawIes, sizeof kRawIes);

  wifi::ScanEntry ap2{};
  ap2.rssi = -62;
  ap2.frequency = 2437;  // ch 6
  ap2.security = wifi::kSecOpen;
  ap2.ssid_len = 8;
  memcpy(ap2.ssid, "GuestAP2", 8);
  uint8_t b2[6] = {0x02, 0xd2, 0x7a, 0x44, 0x55, 0x66};
  memcpy(ap2.bssid, b2, 6);

  // The first real batch can race the associated-network fallback. Finish the
  // fallback before notifying the guest, without requiring another SCAN_REQ.
  check(!a80211_set(10, nullptr, 0).err, "start fallback while waiting for first batch");
  check(recv_kev(fd_80211, &msg, 200) && msg.event_code == 10, "fallback scan done");
  check(!a80211_get(11, fallback_scan.data(), fallback_scan.size()).err, "read fallback AP");
  wifi::report_scans(11, &ap1, 1);
  check(!recv_kev(fd_80211, &msg, 60), "first batch waits for fallback EIO");
  check(a80211_get(11, fallback_scan.data(), fallback_scan.size()).err == darwin::EIO_,
        "first batch does not extend fallback");
  check(recv_kev(fd_80211, &msg, 200) && msg.event_code == 10, "announce deferred first batch");
  check(!a80211_get(11, fallback_scan.data(), fallback_scan.size()).err &&
            memcmp(fallback_scan.data() + 0x61, ap1.ssid, ap1.ssid_len) == 0,
        "read first batch without another request");
  check(a80211_get(11, fallback_scan.data(), fallback_scan.size()).err == darwin::EIO_,
        "deferred batch drains normally");

  check(send_framed_scans(pair[1], 1, {ap1, ap2}), "send 2-AP IDWS scan batch");
  bool saw_scan_done = false;
  while (recv_kev(fd_80211, &msg, 300)) {
    if (msg.event_code == 10) saw_scan_done = true;
  }
  check(saw_scan_done, "SCAN_DONE delivered after IDWS batch");

  std::vector<uint8_t> scan(2280, 0);
  check(!a80211_get(11, scan.data(), static_cast<uint32_t>(scan.size())).err,
        "SCAN_RESULT yields first AP from IDWS table");
  uint16_t ie_len = 0;
  uint8_t akm = 0;
  memcpy(&ie_len, scan.data() + 0x8a, 2);
  const uint8_t* ie_ptr = scan.data() + 0x8c;
  check(scan[0x60] == 7 && memcmp(scan.data() + 0x61, "HomeNet", 7) == 0 &&
            ie_len == 2 + 7 + sizeof kRawIes &&
            ie_ptr[0] == 0 && ie_ptr[1] == 7 && memcmp(ie_ptr + 2, "HomeNet", 7) == 0 &&
            memcmp(ie_ptr + 9, kRawIes, sizeof kRawIes) == 0 &&
            has_ie(ie_ptr, ie_len, 45) &&
            has_ie(ie_ptr, ie_len, 48, &akm) && akm == 2,
        "first AP prepends missing SSID IE before exact raw HT+RSN IEs");

  // 3. An IDWS update arriving mid-iteration must not reset scan_index or corrupt AP2.
  wifi::ScanEntry ap3{};
  ap3.rssi = -50;
  ap3.frequency = 5180;
  ap3.security = wifi::kSecOpen;
  ap3.ssid_len = 7;
  memcpy(ap3.ssid, "LaterAP", 7);
  uint8_t b3[6] = {0x02, 0xd2, 0x7a, 0x77, 0x88, 0x99};
  memcpy(ap3.bssid, b3, 6);
  check(send_framed_scans(pair[1], 2, {ap3}), "send mid-iteration IDWS update");
  std::this_thread::sleep_for(std::chrono::milliseconds(40));
  check(!recv_kev(fd_80211, &msg, 60), "no extra SCAN_DONE emitted mid-iteration");

  std::fill(scan.begin(), scan.end(), 0);
  check(!a80211_get(11, scan.data(), static_cast<uint32_t>(scan.size())).err,
        "SCAN_RESULT still yields second AP from active snapshot");
  check(scan[0x60] == 8 && memcmp(scan.data() + 0x61, "GuestAP2", 8) == 0,
        "second AP matches GuestAP2 despite mid-iteration IDWS update");
  check(a80211_get(11, scan.data(), static_cast<uint32_t>(scan.size())).err == darwin::EIO_,
        "SCAN_RESULT returns EIO after last AP");

  // 4. Next SCAN_REQ adopts the single-AP batch (ap3); IDWS updates arriving before the first
  //    SCAN_RESULT and between the last result and EIO must keep the snapshot pinned.
  check(!a80211_set(10, nullptr, 0).err, "next SCAN_REQ succeeds");
  check(recv_kev(fd_80211, &msg, 200) && msg.event_code == 10,
        "cached SCAN_DONE emitted immediately on next SCAN_REQ");
  check(!recv_command(pair[1], &cmd, 80), "kCmdScan debounced within 4s window");
  check(send_framed_scans(pair[1], 3, {ap1}), "send IDWS before first SCAN_RESULT");
  std::this_thread::sleep_for(std::chrono::milliseconds(40));
  check(!recv_kev(fd_80211, &msg, 60), "no duplicate SCAN_DONE when IDWS arrives before first result");
  std::fill(scan.begin(), scan.end(), 0);
  check(!a80211_get(11, scan.data(), static_cast<uint32_t>(scan.size())).err &&
            scan[0x60] == 7 && memcmp(scan.data() + 0x61, "LaterAP", 7) == 0,
        "single-AP snapshot stays pinned to LaterAP despite IDWS before first result");
  check(send_framed_scans(pair[1], 4, {ap2}), "send IDWS between last single-AP result and EIO");
  std::this_thread::sleep_for(std::chrono::milliseconds(40));
  check(!recv_kev(fd_80211, &msg, 60), "no duplicate SCAN_DONE when IDWS arrives before EIO");
  check(a80211_get(11, scan.data(), static_cast<uint32_t>(scan.size())).err == darwin::EIO_,
        "single-AP SCAN_RESULT still terminates with EIO despite IDWS before EIO");

  // 5. Following EIO, the next SCAN_REQ snapshots the newest cached batch (ap2).
  check(!a80211_set(10, nullptr, 0).err, "post-EIO SCAN_REQ succeeds");
  check(recv_kev(fd_80211, &msg, 200) && msg.event_code == 10,
        "post-EIO SCAN_REQ emits SCAN_DONE");
  std::fill(scan.begin(), scan.end(), 0);
  check(!a80211_get(11, scan.data(), static_cast<uint32_t>(scan.size())).err &&
            scan[0x60] == 8 && memcmp(scan.data() + 0x61, "GuestAP2", 8) == 0,
        "post-EIO SCAN_REQ enumerates latest GuestAP2 batch");
  check(a80211_get(11, scan.data(), static_cast<uint32_t>(scan.size())).err == darwin::EIO_,
        "post-EIO SCAN_RESULT drains cleanly to EIO");

  close(pair[1]);
  session.join();
  wifi::on_fd_closed(fd_80211);
  close(fd_80211);
}

// Android's end is a Unix listener in a private directory. Verify the
// descriptor identity, the five wire bytes and both reply outcomes.
void test_carplay_bind(const wifi::CarPlayLink& link) {
  const char* tmp = getenv("TMPDIR");
  if (!tmp || !*tmp) tmp = access("/data/local/tmp", W_OK) == 0 ? "/data/local/tmp" : "/tmp";
  char dir[sizeof(sockaddr_un::sun_path)];
  int length = snprintf(dir, sizeof dir, "%s/wifi.XXXXXX", tmp);
  if (length < 0 || size_t(length) + sizeof "/w.bind" > sizeof dir || !mkdtemp(dir)) {
    check(false, "temporary bind directory");
    return;
  }
  std::string path = std::string(dir) + "/w";
  wifi::set_bind_socket_path(path.c_str());
  sockaddr_un sun{};
  sun.sun_family = AF_UNIX;
  strcpy(sun.sun_path, (path + ".bind").c_str());
  int server = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0);
  int udp = socket(AF_INET, SOCK_DGRAM | SOCK_CLOEXEC, 0);
  if (udp < 0 || server < 0) {
    check(false, "private bind sockets");
  } else if (bind(server, reinterpret_cast<sockaddr*>(&sun), sizeof sun)) {
    // Android may forbid the shell from binding in /data/local/tmp.
    // The app UID can still exercise the full descriptor handoff.
    if (errno == EACCES || errno == EPERM)
      puts("CarPlay bind handoff: skipped (host denies pathname socket binds)");
    else
      check(false, "private bind socket path");
  } else if (listen(server, 1)) {
    check(false, "private bind listener");
  } else {
    for (char ack : {'0', '-', '1'}) {
      bool received = false;
      std::thread panel([&] {
        pollfd ready{server, POLLIN, 0};
        if (poll(&ready, 1, 1500) != 1) return;
        int client = accept(server, nullptr, nullptr);
        if (client < 0) return;
        uint8_t bytes[5]{};
        iovec io{bytes, sizeof bytes};
        alignas(cmsghdr) char control[CMSG_SPACE(sizeof(int))]{};
        msghdr msg{};
        msg.msg_iov = &io;
        msg.msg_iovlen = 1;
        msg.msg_control = control;
        msg.msg_controllen = sizeof control;
        auto n = recvmsg(client, &msg, MSG_WAITALL);
        auto* c = CMSG_FIRSTHDR(&msg);
        if (n == 5 && c && c->cmsg_level == SOL_SOCKET && c->cmsg_type == SCM_RIGHTS &&
            c->cmsg_len == CMSG_LEN(sizeof(int))) {
          int copy;
          memcpy(&copy, CMSG_DATA(c), sizeof copy);
          struct stat a{}, b{};
          received = bytes[0] == 'B' && !memcmp(bytes + 1, &link.session, 4) &&
                     !fstat(udp, &a) && !fstat(copy, &b) && a.st_dev == b.st_dev && a.st_ino == b.st_ino;
          close(copy);
        }
        if (ack != '-') send(client, &ack, 1, MSG_NOSIGNAL);  // drop one reply after receiving the fd
        close(client);
      });
      auto result = wifi::bind_carplay_socket(udp, link);
      panel.join();
      auto want = ack == '1' ? wifi::BindResult::kConfirmed : wifi::BindResult::kUnconfirmed;
      check(received && result == want, "private bind session, socket and acknowledgement");
    }
  }
  if (udp >= 0) {
    wifi::on_fd_closed(udp);
    close(udp);
  }
  if (server >= 0) close(server);
  unlink(sun.sun_path);
  rmdir(dir);
}

void test_carplay() {
  // Synthetic DHCP and negotiated peer are deliberately different. Never
  // select the peer from a route, SSID, gateway, or the subnet alone.
  auto r = make_report("Display", wifi::kSecWpa2Psk, 5180, htonl(0xc0a80132));
  r.carplay_peer = htonl(0xc0a80116);
  r.carplay_session = 0x12345678;
  wifi::set_client_connected(true);
  strcpy(g_exe_path, "/usr/libexec/airplayd");
  wifi::report(r);
  check(!wifi::carplay_link(), "CarPlay is opt-in");
  g_carplay = true;

  // The pending token must be cancellable before Android associates or
  // reports the first IPv4 address. A late callback survives neither an
  // off/on cycle nor a request first announced with guest Wi-Fi off.
  {
    auto pending = r;
    pending.carplay_peer = pending.ipv4_addr = pending.ipv4_mask = 0;
    pending.associated = 0;
    uint32_t cursor = wifi::latest_command_seq();
    auto expect = [&](uint32_t op, const char* message) {
      wifi::Command cmd{};
      uint32_t next;
      check(wifi::next_command(cursor, &cmd, &next) && cmd.op == op &&
            cmd.arg == pending.carplay_session, message);
      cursor = next;
    };
    wifi::report(pending);
    check(!wifi::carplay_link(), "pending handoff grants no route");
    expect(wifi::kCmdApproveCarPlay, "approve association only after learning its generation");
    wifi::report(pending);
    check(wifi::latest_command_seq() == cursor, "no duplicate approval");
    check(!a80211_set(19, nullptr, 0).err, "power off before IPv4");
    expect(wifi::kCmdLeaveCarPlay, "cancel pending request before DHCP");
    uint32_t power[] = {1, 1, 1};
    check(!a80211_set(19, power, sizeof power).err, "turn Wi-Fi back on");
    wifi::report(r);
    check(!wifi::carplay_link(), "late IPv4 after power cycle cannot restore a request");
    check(!a80211_set(19, nullptr, 0).err, "power off before pending report");
    pending.carplay_session = ++r.carplay_session;
    wifi::report(pending);
    expect(wifi::kCmdLeaveCarPlay, "deny a request announced while off");
    check(!a80211_set(19, power, sizeof power).err, "power on for a new selection");
    wifi::report(r);
    check(!wifi::carplay_link(), "late report after denial stays revoked");
    ++r.carplay_session;
  }
  wifi::report(r);
  strcpy(g_exe_path, "/usr/libexec/another");
  check(!wifi::carplay_link(), "unrelated processes keep Android's normal route");
  strcpy(g_exe_path, "/usr/libexec/airplayd");
  auto link = wifi::carplay_link();
  check(link.local == r.ipv4_addr && link.mask == r.ipv4_mask && link.peer == r.carplay_peer &&
        link.session == r.carplay_session, "session keeps real local address and negotiated peer");
  for (uint32_t ip : {0u, 0x7f000001u, 0xc0a80100u, 0xc0a801ffu, 0xc0a80132u, 0xc0a80216u, 0xe00000fbu}) {
    auto bad = r;
    bad.carplay_peer = htonl(ip);
    wifi::report(bad);
    check(!wifi::carplay_link(), "reject invalid or off-link CarPlay peer");
  }
  for (uint32_t mask : {0u, 0xff00ff00u, 0xffffffffu}) {
    auto bad = r;
    bad.ipv4_mask = htonl(mask);
    wifi::report(bad);
    check(!wifi::carplay_link(), "require a real on-link prefix");
  }
  auto idle = r;
  idle.associated = 0;
  wifi::report(idle);
  check(!wifi::carplay_link(), "disassociation revokes CarPlay");
  idle = r;
  idle.carplay_session = 0;
  wifi::report(idle);
  check(!wifi::carplay_link(), "peer without a session is not a binding");
  trap::route = {htonl(0x0a000002), htonl(0xffffffff), 0, 0x25, true};
  wifi::report(r);
  check(!wifi::carplay_link(), "published VPN path denies a physical network override");
  trap::route.flags = 0x2d;  // known cellular path
  ++r.carplay_session;  // the VPN invalidated the earlier request
  r.ipv4_gw = 0;
  wifi::report(r);
  auto current = wifi::carplay_link();
  check(current.peer == link.peer && current.local == link.local && current.epoch != link.epoch,
        "new association needs no default gateway and revokes older callbacks");
  link = current;
  uint32_t seq = wifi::latest_command_seq();
  check(!a80211_set(19, nullptr, 0).err && !wifi::carplay_link(), "guest off revokes display at once");
  wifi::Command command{};
  uint32_t cursor;
  check(wifi::next_command(seq, &command, &cursor) && command.op == wifi::kCmdLeaveCarPlay &&
        command.arg == current.session, "release only the session the guest turned off");
  uint32_t power[] = {1, 1, 1};
  check(!a80211_set(19, power, sizeof power).err, "power on again");
  wifi::report(r);
  check(!wifi::carplay_link(), "an old report cannot resurrect the released network");
  ++r.carplay_session;
  wifi::report(r);
  check(wifi::carplay_link().session == r.carplay_session, "fresh association allowed");
  check(wifi::bind_carplay_socket(-1, link) == wifi::BindResult::kNotSent, "old binding request rejected");
  test_carplay_bind(wifi::carplay_link());
  int pair[2];
  if (!socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, pair)) {
    check(wifi::watch_carplay_socket(pair[0], wifi::carplay_link()), "watch a private test socket");
    trap::surviving_alias = dup(pair[0]);
    check(trap::surviving_alias >= 0, "duplicate the watched socket");
    wifi::on_fd_closed(pair[0]);
    close(pair[0]);
    pollfd p{pair[1], POLLIN, 0};
    check(poll(&p, 1, 0) == 0, "closing one descriptor keeps its alias alive");
    wifi::set_client_connected(false);
    char byte;
    check(poll(&p, 1, 1000) > 0 && recv(pair[1], &byte, 1, MSG_DONTWAIT) == 0,
          "panel disconnect shuts down the remaining alias");
    wifi::on_fd_closed(trap::surviving_alias);
    close(trap::surviving_alias);
    trap::surviving_alias = -1;
    close(pair[1]);
  } else {
    check(false, "CarPlay test socketpair");
  }
  wifi::set_client_connected(true);
  check(!wifi::carplay_link(), "panel reconnect waits for a new report");
  wifi::set_client_connected(false);
  g_carplay = false;
  g_exe_path[0] = 0;
}

void test_bad_guest_pointers() {
  const size_t page = static_cast<size_t>(getpagesize());
  uint8_t* bad = g_guest_mem + 0x20000;
  uint8_t* ro = g_guest_mem + 0x30000;
  check(mprotect(bad, page, PROT_NONE) == 0, "mprotect PROT_NONE bad page");

  auto make_ro_req = [&](uint32_t type, uint64_t data, uint32_t len) {
    check(mprotect(ro, page, PROT_READ | PROT_WRITE) == 0, "unlock ro page");
    auto* r = reinterpret_cast<A80211Req*>(ro);
    memset(r, 0, sizeof *r);
    memcpy(r->ifname, "en0", 4);
    r->req_type = type;
    r->req_data = data;
    r->req_len = len;
    check(mprotect(ro, page, PROT_READ) == 0, "lock ro page");
    return reinterpret_cast<uint64_t>(r);
  };

  // Seed an associated Wi-Fi report so SSID (1) and CURRENT_NETWORK (103) reach copy_out.
  wifi::Report rep{};
  rep.powered = 1;
  rep.associated = 1;
  rep.rssi = -50;
  rep.frequency = 5180;
  rep.security = 2;
  rep.ssid_len = 4;
  memcpy(rep.ssid, "Test", 4);
  wifi::report(rep);

  trap::Sys res{};
  // Bad ioctl arg pointer.
  check(wifi::handle_ioctl(0, kSiocGA80211, reinterpret_cast<uint64_t>(bad), &res) &&
            res.err == darwin::EFAULT_,
        "SIOCGA80211 bad arg returns EFAULT");

  // Valid request placed on a read-only page: write-back of req_val/req_len fails with EFAULT.
  check(wifi::handle_ioctl(0, kSiocGA80211, make_ro_req(15, 0, 0), &res) &&
            res.err == darwin::EFAULT_,
        "SIOCGA80211 OP_MODE ro arg returns EFAULT");
  check(wifi::handle_ioctl(0, kSiocGA80211, make_ro_req(13, 0, 0), &res) &&
            res.err == darwin::EFAULT_,
        "SIOCGA80211 STATE ro arg returns EFAULT");
  check(wifi::handle_ioctl(0, kSiocGA80211, make_ro_req(1, reinterpret_cast<uint64_t>(g_guest_mem + 256), 32), &res) &&
            res.err == darwin::EFAULT_,
        "SIOCGA80211 SSID ro arg returns EFAULT");

  // req_data on PROT_NONE and PROT_READ pages for CARD_CAPABILITIES (12) and POWER (19).
  check(mprotect(ro, page, PROT_READ) == 0, "ro page read-only");
  auto call_get = [&](uint32_t type, void* data, uint32_t len) {
    auto* r = reinterpret_cast<A80211Req*>(g_guest_mem);
    memset(r, 0, sizeof *r);
    memcpy(r->ifname, "en0", 4);
    r->req_type = type;
    r->req_data = reinterpret_cast<uint64_t>(data);
    r->req_len = len;
    trap::Sys out{};
    check(wifi::handle_ioctl(0, kSiocGA80211, reinterpret_cast<uint64_t>(r), &out),
          "SIOCGA80211 handled for bad data");
    return out.err;
  };
  check(call_get(12, bad, 32) == darwin::EFAULT_, "CARD_CAPABILITIES bad req_data returns EFAULT");
  check(call_get(12, ro, 32) == darwin::EFAULT_, "CARD_CAPABILITIES ro req_data returns EFAULT");
  check(call_get(19, bad, 24) == darwin::EFAULT_, "POWER bad req_data returns EFAULT");
  check(call_get(19, ro, 24) == darwin::EFAULT_, "POWER ro req_data returns EFAULT");

  // CURRENT_NETWORK (103) exercises fill_scan_entry copy_in + give_guest copy_out.
  check(call_get(103, bad, 0x100) == darwin::EFAULT_, "CURRENT_NETWORK bad req_data returns EFAULT");
  check(call_get(103, ro, 0x100) == darwin::EFAULT_, "CURRENT_NETWORK ro req_data returns EFAULT");

  // SUPPORTED_CHANNELS (27) and SUPPORTED_CHANNELS_EXT (254) must reject huge/unmapped buffers
  // without allocating req_len bytes on the host heap, while still zero-padding valid oversized
  // guest buffers.
  for (uint32_t type : {27u, 254u}) {
    check(call_get(type, bad, 0xffffffffu) == darwin::EFAULT_,
          "SUPPORTED_CHANNELS huge req_len on bad page returns EFAULT");
    check(call_get(type, g_guest_mem + 256, 0xffffffffu) == darwin::EFAULT_,
          "SUPPORTED_CHANNELS huge req_len on guest page returns EFAULT");
    check(call_get(type, g_guest_mem + 256, 0x80000000u) == darwin::EFAULT_,
          "SUPPORTED_CHANNELS 2GiB req_len returns EFAULT");
    check(call_get(type, bad, 512) == darwin::EFAULT_,
          "SUPPORTED_CHANNELS bad req_data returns EFAULT");
    check(call_get(type, ro, 512) == darwin::EFAULT_,
          "SUPPORTED_CHANNELS ro req_data returns EFAULT");

    uint8_t chan_buf[1024];
    memset(chan_buf, 0xaa, sizeof chan_buf);
    trap::Sys ok_res = a80211_get(type, chan_buf, sizeof chan_buf);
    uint32_t ver = 0, count = 0;
    memcpy(&ver, chan_buf + 0, 4);
    memcpy(&count, chan_buf + 4, 4);
    size_t payload_end = 8 + static_cast<size_t>(count) * sizeof(A80211Channel);
    bool tail_zero = payload_end < sizeof chan_buf;
    for (size_t i = payload_end; tail_zero && i < sizeof chan_buf; ++i) {
      if (chan_buf[i] != 0) tail_zero = false;
    }
    check(!ok_res.err && ver == 1 && count > 0 && tail_zero,
          "SUPPORTED_CHANNELS fills channel list and zero-pads trailing bytes");
  }

  // SCAN_REQ (10) with unreadable req_data returns EFAULT.
  check(a80211_set_at(10, reinterpret_cast<uint64_t>(bad), 0x80).err == darwin::EFAULT_,
        "SCAN_REQ bad req_data returns EFAULT");

  // set_kev_filter with unreadable arg returns EFAULT.
  int fd = wifi::open_kev_socket();
  check(fd >= 0, "open_kev_socket for bad filter");
  check(wifi::set_kev_filter(fd, reinterpret_cast<uint64_t>(bad), &res) &&
            res.err == darwin::EFAULT_,
        "set_kev_filter bad arg returns EFAULT");
  wifi::on_fd_closed(fd);
  close(fd);

  check(mprotect(bad, page, PROT_READ | PROT_WRITE) == 0, "restore bad page");
  check(mprotect(ro, page, PROT_READ | PROT_WRITE) == 0, "restore ro page");
}

void test_kev_filter_and_concurrency() {
  wifi::Report rep = make_report("KevRaceNet", 2, 5180, 0x0a000002u);
  wifi::report(rep);

  auto set_filter = [](int fd, uint32_t vendor, uint32_t cls, uint32_t sub, size_t off) {
    auto* f = reinterpret_cast<KevFilter*>(g_guest_mem + off);
    *f = KevFilter{vendor, cls, sub};
    trap::Sys res{};
    return wifi::set_kev_filter(fd, reinterpret_cast<uint64_t>(f), &res) && !res.err;
  };

  // Non-matching vendor or subclass must not receive an initial 802.11 LINK_CHANGED.
  {
    int fd_bad_vendor = wifi::open_kev_socket();
    int fd_bad_sub = wifi::open_kev_socket();
    int fd_wild = wifi::open_kev_socket();
    check(fd_bad_vendor >= 0 && fd_bad_sub >= 0 && fd_wild >= 0, "open_kev_socket for filter checks");
    check(set_filter(fd_bad_vendor, 2, 6, 1, 256), "set non-matching vendor filter");
    check(set_filter(fd_bad_sub, 1, 6, 99, 288), "set non-matching subclass filter");
    check(set_filter(fd_wild, 0, 6, 0, 320), "set wildcard vendor/subclass 802.11 filter");
    KevMsg msg{};
    check(!recv_kev(fd_bad_vendor, &msg, 30), "non-matching vendor gets no initial LINK_CHANGED");
    check(!recv_kev(fd_bad_sub, &msg, 30), "non-matching subclass gets no initial LINK_CHANGED");
    check(recv_kev(fd_wild, &msg, 200) && msg.event_code == 4,
          "wildcard vendor/subclass 802.11 filter gets initial LINK_CHANGED");
    for (int fd : {fd_bad_vendor, fd_bad_sub, fd_wild}) {
      wifi::on_fd_closed(fd);
      close(fd);
    }
  }

  // Stress concurrent set_kev_filter, on_fd_closed, and wifi::report (deliver_event_to_local_sockets)
  // to catch races on g_kev_id_counter and write_fd lifetime.
  auto* filter_mem = reinterpret_cast<KevFilter*>(g_guest_mem + 512);
  *filter_mem = KevFilter{1, 6, 1};
  const uint64_t filter_addr = reinterpret_cast<uint64_t>(filter_mem);

  std::atomic<bool> stop{false};
  std::thread reporter([&] {
    int i = 0;
    while (!stop.load(std::memory_order_relaxed)) {
      wifi::Report r = make_report("KevRaceNet", 2, 5180, 0x0a000002u);
      r.rssi = (i++ & 1) ? -48 : -62;
      wifi::report(r);
      std::this_thread::yield();
    }
  });

  for (int iter = 0; iter < 200; ++iter) {
    int fd = wifi::open_kev_socket();
    check(fd >= 0, "open_kev_socket in concurrency stress");
    if (fd < 0) break;
    std::atomic<bool> go{false};
    std::thread closer([&] {
      while (!go.load(std::memory_order_acquire)) {}
      wifi::on_fd_closed(fd);
    });
    go.store(true, std::memory_order_release);
    trap::Sys res{};
    check(wifi::set_kev_filter(fd, filter_addr, &res) && !res.err,
          "set_kev_filter during concurrent close");
    closer.join();
    close(fd);
  }

  stop.store(true, std::memory_order_relaxed);
  reporter.join();
}

}  // namespace

int main() {
  g_guest_mem = init_guest_mem();
  shm::init();
  wifi::init();
  wifi::enable();

  test_socket_and_security();
  test_events_and_handover();
  test_scans_and_commands();
  test_carplay();
  test_bad_guest_pointers();
  test_kev_filter_and_concurrency();

  if (g_failures) {
    fprintf(stderr, "wifitest: %d failure(s)\n", g_failures);
    return 1;
  }
  printf("wifitest: ok\n");
  return 0;
}
