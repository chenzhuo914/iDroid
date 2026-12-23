// SPDX-License-Identifier: GPL-3.0-or-later

// File system calls beyond open/read/write: statfs and the mount table, directories and
// links, ownership and modes, times, extended attributes (host user.* attributes),
// getattrlist, pipes, process groups and credentials.
#include <climits>
#include <vector>
#include <poll.h>
#include <dirent.h>
#include <fcntl.h>
#include <linux/fs.h>
#include <sys/file.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/statfs.h>
#include <sys/time.h>
#include <sys/xattr.h>
#include <sys/syscall.h>
#include <unistd.h>

#include <algorithm>
#include <atomic>
#include <cerrno>
#include <cstdio>
#include <cstring>
#include <functional>
#include <string_view>
#include <unordered_set>

#include "cred.h"
#include "darwin.h"
#include "diskimage.h"
#include "download.h"
#include "loader.h"
#include "log.h"
#include "memobj.h"
#include "path.h"
#include "sandbox.h"
#include "trap.h"
#include "proc.h"
#include "sem.h"
#include "shm.h"
#include "signals.h"
#include "threads.h"
#include "vm.h"
#include "gen/trap_names.inc"

namespace idroid { extern char g_exe_path[1024]; }
namespace idroid::trap {
namespace {

using namespace idroid::gen;
namespace d = idroid::darwin;

template <typename T>
T* gp(uint64_t addr) { return reinterpret_cast<T*>(addr); }
const char* gstr(uint64_t addr) { return reinterpret_cast<const char*>(addr); }
Sys host(long r) { return r < 0 ? Sys::fail(d::err(errno)) : Sys::ok(static_cast<uint64_t>(r)); }

// ---- mounts ---------------------------------------------------------------------------

struct Mount {
  const char* on;
  const char* type;
  const char* from;
  uint32_t flags;
  int32_t fsid;
};
// MNT_RDONLY 0x1, NOSUID 0x8, NODEV 0x10, LOCAL 0x1000, ROOTFS 0x4000, DOVOLFS 0x8000,
// DONTBROWSE 0x100000, JOURNALED 0x800000, SNAPSHOT 0x40000000
const Mount kMounts[] = {
    {"/", "apfs", "com.apple.os.update-0000000000000000@/dev/disk0s1s1", 0x1 | 0x1000 | 0x4000 | 0x8000 | 0x800000 | 0x40000000, 0x1000001},
    {"/dev", "devfs", "devfs", 0x1000 | 0x100000, 0x2000002},
    {"/private/var", "apfs", "/dev/disk0s1s2", 0x8 | 0x10 | 0x1000 | 0x8000 | 0x800000, 0x1000002},
    {"/private/preboot", "apfs", "/dev/disk0s1s3", 0x8 | 0x10 | 0x1000 | 0x8000 | 0x800000, 0x1000003},
    {"/System/Cryptexes/OS", "apfs", "/dev/disk2s1", 0x1 | 0x8 | 0x10 | 0x1000 | 0x8000 | 0x100000, 0x1000004},
    {"/private/var/hardware", "apfs", "/dev/disk0s1s7", 0x8 | 0x10 | 0x1000 | 0x8000 | 0x100000 | 0x800000, 0x1000005},
};

// macOS auxiliary volumes carry MNT_DONTBROWSE (0x100000). The writable trees
// prepared by fwprep are on Data, including both a document and the temporary
// files used to replace it. revisiond rejects files on the System volume.
// Distinct fsid per mount (CarbonCore FileIDTree aborts on duplicate fsid). Every device
// named here is one the IOKit registry publishes: a guest that resolves each mount's device
// by its BSD Name (as it does when it scans the volumes) finds nothing for a device the
// registry does not have. The OS cryptex is a directory of the Preboot volume, so its mount
// names that volume's device, which fwprep publishes as disk1s3.
constexpr char kMacPreboot[] = "/System/Volumes/Preboot";
// Some Mac clients cache case sensitivity by fsid. This directory mount
// has a separate identity, but no second block device. Use its backing
// directory as the source. Reusing Data's disk name for both writable
// mounts makes CoreFoundation intermittently lose the volume while
// resolving nested file URLs (EIO in Launch Services).
char g_fold_mount[1024];
size_t g_fold_len;
constexpr Mount kMacData = {"/System/Volumes/Data", "apfs", "/dev/disk1s2",
                            0x8 | 0x10 | 0x1000 | 0x8000 | 0x100000 | 0x800000, 0x1000002};
const Mount kMacMounts[] = {
    {"/", "apfs", "/dev/disk1s1", 0x1000 | 0x4000 | 0x8000 | 0x800000, 0x1000001},
    {"/dev", "devfs", "devfs", 0x1000 | 0x100000, 0x2000002},
    kMacData,
    {kMacPreboot, "apfs", "/dev/disk1s3", 0x8 | 0x10 | 0x1000 | 0x8000 | 0x100000 | 0x800000, 0x1000003},
    {"/System/Cryptexes/OS", "apfs", "/dev/disk1s3", 0x1 | 0x8 | 0x10 | 0x1000 | 0x8000 | 0x100000, 0x1000004},
    // fwprep's iSC container publishes this as a separate, writable APFS volume.
    {"/System/Volumes/Hardware", "apfs", "/dev/disk2s3", 0x8 | 0x10 | 0x1000 | 0x8000 | 0x100000 | 0x800000, 0x1000005},
    // Last, omitted unless configured before the first guest process.
    {g_fold_mount, "apfs", g_fold_mount, kMacData.flags, 0x1000006},
};

// Volumes attached at run time (disk images, kernel/diskimage.cpp): shared by every
// process, after the fixed ones in the mount table.
constexpr int kMaxVolumes = 8;
struct Volume {
  // Slot zero is the ejector. The others cover opens, including a blocked
  // O_SHLOCK and the interval before a new executable is mapped.
  int32_t access_tid[65];
  uint64_t generation;
  bool used;
  bool pending;  // reserved by an attach still moving its folder in: read-only, not yet listed
  char on[diskimage::kMountPointMax], from[diskimage::kSourceMax], name[256];  // mount point, f_mntfromname, the volume's own name
  // The attach a pending slot is the work of (its process: pid and start time): a slot whose
  // process is gone (killed in the middle) is freed (stale_pending).
  char token[2 * diskimage::kTokenBytes + 1];  // its attachment's (kMarkAttr), "" for none
  int32_t owner_pid;
  uint64_t owner_start;
  char image[1024];                    // the image's guest path
  uint32_t flags;
  int32_t fsid;
  uint64_t image_dev, image_ino;  // the image file it came from
  uint64_t size, free;            // the volume's, as the image has it
};
struct Volumes {
  shm::Lock lock;
  std::atomic<uint32_t> gen;  // changes with every attach and detach
  std::atomic<int> count;
  // Reservations (pending slots): while there are any, active_mounts settles the stale ones
  // (an attach killed after placing its folder) before taking its copy.
  std::atomic<int> pending;
  shm::Lock places;  // trap::VolumePlaces
  // Hidden folders of /Volumes an attach or eject may have left (diskimage::in_hidden_folder):
  // one more while one makes and fills or deletes its folder, never fewer for one killed in
  // the middle. While there are any, a descriptor's file is looked at too (is_read_only_fd).
  std::atomic<int> hidden;
  uint64_t next_generation;
  Volume v[kMaxVolumes];
};
Volumes* g_volumes = nullptr;

// A thread's copy of the attached volumes, taken under the lock when the generation changes:
// the Mounts active_mounts hands out point into it, so a detach and another attach in that
// slot meanwhile change nothing a caller is reading.
struct VolumeCopy {
  char on[sizeof Volume::on], from[sizeof Volume::from], name[sizeof Volume::name];
  uint64_t size, free;
};
constexpr int kMaxMounts = 8 + kMaxVolumes;
thread_local Mount t_mounts[kMaxMounts];
thread_local VolumeCopy t_volumes[kMaxVolumes];
thread_local int t_nmounts = -1, t_nvolumes = 0;
thread_local uint32_t t_mounts_gen;
thread_local bool t_mounts_ssv;

void settle_stale_locked();  // below, with the volume table's other functions

const Mount* active_mounts(int* count) {
  const Mount* fixed = d::g_macos_ssv ? kMacMounts : kMounts;
  int nfixed = d::g_macos_ssv ? static_cast<int>(std::size(kMacMounts)) - (g_fold_len == 0)
                              : static_cast<int>(sizeof kMounts / sizeof kMounts[0]);
  if (!g_volumes || g_volumes->gen.load(std::memory_order_acquire) == 0) {
    t_nvolumes = 0;
    *count = nfixed;
    return fixed;
  }
  if (g_volumes->pending.load(std::memory_order_acquire) > 0) settle_stale_locked();
  uint32_t gen = g_volumes->gen.load(std::memory_order_acquire);
  if (t_nmounts < 0 || t_mounts_gen != gen || t_mounts_ssv != d::g_macos_ssv) {
    int n = 0, nv = 0;
    for (; n < nfixed; ++n) t_mounts[n] = fixed[n];
    shm::Hold h(g_volumes->lock);
    for (const Volume& v : g_volumes->v) {
      if (!v.used || v.pending || n >= kMaxMounts || nv >= kMaxVolumes) continue;
      VolumeCopy& c = t_volumes[nv++];
      memcpy(c.on, v.on, sizeof c.on);
      memcpy(c.from, v.from, sizeof c.from);
      memcpy(c.name, v.name, sizeof c.name);
      c.size = v.size;
      c.free = v.free;
      t_mounts[n++] = {c.on, "apfs", c.from, v.flags, v.fsid};
    }
    t_nmounts = n;
    t_nvolumes = nv;
    t_mounts_gen = g_volumes->gen.load(std::memory_order_acquire);
    t_mounts_ssv = d::g_macos_ssv;
  }
  *count = t_nmounts;
  return t_mounts;
}

// The attached volume mounted at m, or null for a fixed mount: from this thread's copy as
// active_mounts last took it (when m was looked up), not taken again in the middle of a call.
const VolumeCopy* attached_volume(const Mount& m) {
  for (int i = 0; i < t_nvolumes; ++i)
    if (strcmp(t_volumes[i].on, m.on) == 0) return &t_volumes[i];
  return nullptr;
}

const Mount& mount_of(const char* guest) {
  if (firmlink_mount(guest)) return kMacData;
  int n_mounts = 0;
  const Mount* ms = active_mounts(&n_mounts);
  const Mount* best = &ms[0];
  size_t best_len = 1;
  for (int i = 0; i < n_mounts; ++i) {
    const auto& m = ms[i];
    size_t n = strlen(m.on);
    if (n > best_len && strncmp(guest, m.on, n) == 0 && (guest[n] == 0 || guest[n] == '/')) {
      best = &m;
      best_len = n;
    }
  }
  return *best;
}

// The mount whose fsid a path reports as its device: stat's st_dev, getattrlist's
// ATTR_CMN_DEVID and ATTR_CMN_FSID, and the inode-path caches. macOS joins its System and
// Data volumes into one tree, and "/" and the firmlinked trees on Data (/Users, /Library,
// ...) report the same device there. /Users has its parent at that device's object 2, which
// is "/", and Finder walks up to it from the home folder. statfs, the volume attributes and
// ATTR_CMNEXT_REALDEVID/REALFSID still name the Data volume (mount_of).
const Mount& identity_mount(const char* guest) {
  if (firmlink_mount(guest)) return kMacMounts[0];  // "/"
  return mount_of(guest);
}

// Physical allocated bytes (st_blocks * 512) and entry count under a held directory
// descriptor (which this function takes ownership of and closes). Every subdirectory is
// opened relative to its open parent descriptor with O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC
// so concurrent symlink replacement cannot escape the tree, and hard links are deduplicated
// by (st_dev, st_ino). Any unreadable entry or subdirectory sets *incomplete_out.
uint64_t dir_tree_size_fd(int root_fd, uint64_t* count_out, bool* incomplete_out) {
  bool incomplete = false;
  DIR* root_dir = fdopendir(root_fd);
  if (!root_dir) {
    close(root_fd);
    if (count_out) *count_out = 0;
    if (incomplete_out) *incomplete_out = true;
    return 0;
  }
  std::vector<DIR*> stack;
  stack.push_back(root_dir);
  std::unordered_set<uint64_t> seen_hardlinks;
  uint64_t total = 0, count = 0;
  while (!stack.empty()) {
    DIR* dir = stack.back();
    int dfd = dirfd(dir);
    errno = 0;
    dirent* ent = readdir(dir);
    if (!ent) {
      if (errno != 0) incomplete = true;
      closedir(dir);
      stack.pop_back();
      continue;
    }
    if (strcmp(ent->d_name, ".") == 0 || strcmp(ent->d_name, "..") == 0) continue;
    struct stat st{};
    if (fstatat(dfd, ent->d_name, &st, AT_SYMLINK_NOFOLLOW) != 0) {
      incomplete = true;
      continue;
    }
    ++count;
    if (S_ISDIR(st.st_mode)) {
      total += static_cast<uint64_t>(st.st_blocks) * 512ull;
      int sub = openat(dfd, ent->d_name, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
      if (sub < 0) {
        incomplete = true;
        continue;
      }
      DIR* sub_dir = fdopendir(sub);
      if (!sub_dir) {
        close(sub);
        incomplete = true;
        continue;
      }
      stack.push_back(sub_dir);
    } else {
      if (st.st_nlink > 1) {
        uint64_t key = static_cast<uint64_t>(st.st_ino) ^
                       (static_cast<uint64_t>(st.st_dev) * 0x9e3779b97f4a7c15ull);
        if (!seen_hardlinks.insert(key).second) continue;
      }
      total += static_cast<uint64_t>(st.st_blocks) * 512ull;
    }
  }
  if (count_out) *count_out = count;
  if (incomplete_out) *incomplete_out = incomplete;
  return total;
}

void fill_statfs(const Mount& m, const char* host_path, uint8_t* out) {
  memset(out, 0, 2168);
  struct statfs hs{};
  statfs(host_path, &hs);
  uint32_t bsize = 4096;
  int32_t iosize = 1 << 20;
  uint64_t blocks = hs.f_blocks * hs.f_bsize / bsize, bfree = hs.f_bfree * hs.f_bsize / bsize,
           bavail = hs.f_bavail * hs.f_bsize / bsize, files = hs.f_files, ffree = hs.f_ffree;
  // On iOS, "/" is a read-only APFS System snapshot distinct from "/private/var" (Data).
  // Both back onto the same host partition here, so reporting host used space on "/" makes
  // lockdownd's com.apple.disk_usage double-count it as TotalSystemCapacity and underflow
  // TotalDataAvailable negative (TotalDataCapacity - TotalSystemCapacity < 0).
  if (!d::g_macos_ssv && strcmp(m.on, "/") == 0) {
    bfree = blocks;
  }
  if (const VolumeCopy* v = attached_volume(m); v && v->size) {
    // A disk image's volume: the image's size and free space, as a mounted one reports.
    blocks = v->size / bsize;
    bfree = bavail = v->free / bsize;
  }
  memcpy(out + 0, &bsize, 4);
  memcpy(out + 4, &iosize, 4);
  memcpy(out + 8, &blocks, 8);
  memcpy(out + 16, &bfree, 8);
  memcpy(out + 24, &bavail, 8);
  memcpy(out + 32, &files, 8);
  memcpy(out + 40, &ffree, 8);
  int32_t fsid[2] = {m.fsid, strcmp(m.type, "apfs") == 0 ? 0x1a : 0x13};
  memcpy(out + 48, fsid, 8);
  uint32_t type = static_cast<uint32_t>(fsid[1]), flags = m.flags;
  memcpy(out + 60, &type, 4);
  memcpy(out + 64, &flags, 4);
  strncpy(reinterpret_cast<char*>(out + 72), m.type, 15);
  strncpy(reinterpret_cast<char*>(out + 88), m.on, 1023);
  strncpy(reinterpret_cast<char*>(out + 1112), m.from, 1023);
}

using path::fd_guest_path;

// (dirfd, path) -> host path, guest path.
int at_path(int64_t dirfd, const char* g, bool follow, char* host_out, char* guest_out = nullptr,
            bool no_link_anywhere = false) {
  if (g[0] == '/' || static_cast<int32_t>(dirfd) == d::AT_FDCWD_)
    return path::resolve(g, follow, host_out, guest_out, nullptr, no_link_anywhere);
  char base[path::kMax];
  if (int e = fd_guest_path(static_cast<int>(dirfd), base)) return e;
  return path::resolve(g, follow, host_out, guest_out, base, no_link_anywhere);
}

int at(int64_t dirfd, uint64_t p, bool follow, char* host_out, char* guest_out = nullptr,
       bool no_link_anywhere = false) {
  const char* g = gstr(p);
  if (!g) return d::EFAULT_;
  return at_path(dirfd, g, follow, host_out, guest_out, no_link_anywhere);
}

// The xsecurity of a *_extended call: a kauth_filesec in the guest's memory (darwin.h,
// filesec_size), or none at 0. XNU's kauth_copyinfilesec reads it whole before the call does
// anything else: EFAULT where it cannot be read, EINVAL where it is not one. The ACL is not
// kept: no file here has one (open_extended, stat64_extended).
int copy_in_filesec(uint64_t addr) {
  if (!addr) return 0;
  uint8_t header[d::kFilesecHeader];
  if (!copy_in(header, addr, sizeof header)) return d::EFAULT_;
  uint32_t magic, count;
  memcpy(&magic, header, 4);
  memcpy(&count, header + 36, 4);
  const size_t whole = d::filesec_size(magic, count);
  if (!whole) return d::EINVAL_;
  uint8_t entry[d::kAclEntrySize];
  for (size_t off = d::kFilesecHeader; off < whole; off += sizeof entry)
    if (!copy_in(entry, addr + off, sizeof entry)) return d::EFAULT_;
  return 0;
}

// A path of the guest's as XNU's copyinstr takes it: EFAULT where it cannot be read,
// ENAMETOOLONG where it does not end within MAXPATHLEN (1024). `out` holds that many bytes.
constexpr size_t kDarwinPathMax = 1024;
int copy_in_path(uint64_t p, char* out) {
  size_t len = 0;
  while (len < kDarwinPathMax) {
    // Up to the end of a page at a time (4 KiB: no host page is smaller), so that a string
    // which ends before an unmapped page is read whole.
    size_t n = std::min<size_t>(kDarwinPathMax - len, 4096 - ((p + len) & 4095));
    if (!copy_in(out + len, p + len, n)) return d::EFAULT_;
    if (memchr(out + len, 0, n)) return 0;
    len += n;
  }
  return d::ENAMETOOLONG_;
}

// ---- getattrlist ------------------------------------------------------------------------

struct AttrOut {
  uint8_t* buf;
  uint32_t cap;
  uint32_t fixed;  // write position of fixed-size attributes
  uint32_t var;    // write position of variable data (after all fixed ones)
  bool overflow;
  void put(const void* p, uint32_t n) {
    if (fixed + n <= cap) memcpy(buf + fixed, p, n);
    else overflow = true;
    fixed += (n + 3) & ~3u;
  }
  void put32(uint32_t v) { put(&v, 4); }
  void put64(uint64_t v) { put(&v, 8); }
  void ref(const void* p, uint32_t n) {  // attrreference_t {offset from itself, length}
    int32_t off = static_cast<int32_t>(var - fixed);
    uint32_t len = n;
    uint32_t pair[2] = {static_cast<uint32_t>(off), len};
    put(pair, 8);
    if (var + n <= cap) memcpy(buf + var, p, n);
    else overflow = true;
    var += (n + 3) & ~3u;
  }
};

// Fixed sizes of the attributes in each group, by bit (0: variable, attrreference).
uint32_t cmn_size(int bit) {
  static const uint8_t k[32] = {8 /*NAME ref*/, 4, 8, 4, 4, 8, 8, 8, 4, 16, 16, 16, 16, 16, 32, 4,
                                4, 4, 4, 4, 4, 4, 8 /*EXT_SEC ref*/, 16, 16, 8, 8, 8 /*FULLPATH ref*/, 16, 4, 4, 20};
  return k[bit];
}

// The trap stack has 248 KiB. A parent needs none of these buffers while
// cloning its children, so even a nested bundle needs just one set.
struct CloneScratch {
  char target[path::kMax];
  char data[1 << 16];
  char names[4096], value[8192];
};

int clone_entry(char* src, char* dst, bool own, CloneScratch& scratch, int depth) {
  struct stat st;
  if (lstat(src, &st) != 0) return d::err(errno);
  struct ScopedFd {
    int fd = -1;
    ~ScopedFd() {
      if (fd >= 0) close(fd);
    }
  } pinned;
  const char* src_file = src;
  auto pin_alias = [&](int* err_out) -> bool {
    // Pin the regular backing inode via O_NOFOLLOW before copying, retrying if a
    // concurrent AppGroup promotion swaps old_body for a forwarding symlink. Never route
    // an internal hard-link alias through the guest-symlink cloning branch.
    int err = ENOENT;
    for (int attempt = 0; attempt < 6; ++attempt) {
      if (attempt > 0 && !path::hardlink_alias(src, scratch.target)) {
        err = ENOENT;
        break;
      }
      int fd = open(scratch.target, O_RDONLY | O_CLOEXEC | O_NOFOLLOW);
      if (fd < 0) {
        err = errno;
        if (err == ENOENT || err == ELOOP) continue;
        *err_out = err;
        return false;
      }
      if (fstat(fd, &st) != 0) {
        err = errno;
        close(fd);
        *err_out = err;
        return false;
      }
      if (!S_ISREG(st.st_mode)) {
        close(fd);
        err = ELOOP;
        continue;
      }
      pinned.fd = fd;
      src_file = scratch.target;
      *err_out = 0;
      return true;
    }
    *err_out = err;
    return false;
  };
  if (S_ISLNK(st.st_mode) && path::hardlink_alias(src, scratch.target)) {
    int err = 0;
    if (!pin_alias(&err)) return d::err(err);
  } else if (S_ISREG(st.st_mode)) {
    // Pin regular files up front via O_NOFOLLOW so a concurrent first-link conversion
    // (RENAME_EXCHANGE to an internal absolute guest symlink) retries against the backing
    // inode instead of failing with ENOENT or reading metadata from the alias symlink.
    int fd = open(src, O_RDONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK);
    if (fd >= 0) {
      if (fstat(fd, &st) != 0) {
        int err = errno;
        close(fd);
        return d::err(err);
      }
      if (S_ISREG(st.st_mode)) {
        pinned.fd = fd;
      } else {
        close(fd);
      }
    } else {
      int err = errno;
      if ((err == ENOENT || err == ELOOP) && path::hardlink_alias(src, scratch.target)) {
        if (!pin_alias(&err)) return d::err(err);
      } else {
        return d::err(err);
      }
    }
  }
  // A copy of a file of the sealed System volume keeps the times the source reports.
  d::sealed_volume_times(src_file, st);
  struct stat guest = st;
  d::apply_guest_mode(guest, src_file, pinned.fd, false);
  if (S_ISLNK(st.st_mode)) {
    if (path::is_hardlink_backing(src_file)) return d::ENOENT_;
    auto& target = scratch.target;
    ssize_t n = readlink(src_file, target, sizeof target - 1);
    if (n < 0) return d::err(errno);
    target[n] = 0;
    if (symlink(target, dst) != 0) return d::err(errno);
  } else if (S_ISDIR(st.st_mode)) {
    if (depth > 64) return d::ELOOP_;
    if (mkdir(dst, (st.st_mode & 07777) | 0700) != 0) return d::err(errno);
    DIR* dir = opendir(src);
    if (!dir) return d::err(errno);
    const bool hide_links = path::is_container_root(src);
    const size_t slen = strlen(src), dlen = strlen(dst);
    int e = 0;
    while (dirent* de = readdir(dir)) {
      if (!strcmp(de->d_name, ".") || !strcmp(de->d_name, "..")) continue;
      if (hide_links && !strcmp(de->d_name, ".idroid-links")) continue;
      const size_t n = strlen(de->d_name) + 1;
      if (slen + 1 + n > path::kMax || dlen + 1 + n > path::kMax) { e = d::ENAMETOOLONG_; break; }
      src[slen] = dst[dlen] = '/';
      memcpy(src + slen + 1, de->d_name, n);
      memcpy(dst + dlen + 1, de->d_name, n);
      e = clone_entry(src, dst, own, scratch, depth + 1);
      src[slen] = dst[dlen] = 0;  // Restore both parents for siblings and directory metadata.
      if (e) break;
    }
    closedir(dir);
    if (e) return e;
  } else if (S_ISFIFO(st.st_mode) || S_ISSOCK(st.st_mode) || S_ISCHR(st.st_mode) ||
             S_ISBLK(st.st_mode)) {
    // Not a file to read: the entry itself is what is copied. A folder that holds one - the
    // installer's FIFO sits in the guest's /dev, and an app's temporary folder holds sockets -
    // used to make the whole copy fail as "not supported", which is what a folder compressed
    // in the Files app then reported. A device node needs the host's permission to make;
    // without it the entry is left out rather than failing the copy of everything else.
    if (S_ISFIFO(st.st_mode) ? mkfifo(dst, (st.st_mode & 07777) | 0600)
                             : mknod(dst, (st.st_mode & (S_IFMT | 07777)) | 0600, st.st_rdev)) {
      if (errno != EPERM) return d::err(errno);
    }
  } else if (S_ISREG(st.st_mode)) {
    int in = pinned.fd >= 0 ? pinned.fd : open(src_file, O_RDONLY | O_CLOEXEC);
    if (in < 0) return d::err(errno);
    if (!depth && download::importing(g_exe_path, src_file)) {
      if (int error = download::snapshot(in, st)) {
        if (pinned.fd < 0) close(in);
        return d::err(error);
      }
    }
    int out = open(dst, O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, (st.st_mode & 07777) | 0600);
    if (out < 0) { int e = d::err(errno); if (pinned.fd < 0) close(in); return e; }
    int e = 0;
    static std::atomic<bool> g_ficlone_unsupported{false};
    bool cloned = false;
    if (!g_ficlone_unsupported.load(std::memory_order_relaxed)) {
      // Android SELinux denies FICLONE on app_data_file / shell data mounts with EACCES
      // (and seccomp filters may return EPERM), whereas bad fd modes return EBADF in VFS.
      if (ioctl(out, 0x40049409 /*FICLONE*/, in) == 0) cloned = true;
      else if (errno == EOPNOTSUPP || errno == ENOTTY || errno == EINVAL || errno == ENOSYS ||
               errno == EACCES || errno == EPERM)
        g_ficlone_unsupported.store(true, std::memory_order_relaxed);
    }
    if (!cloned) {
      off_t left = st.st_size;
      while (left > 0 && !e) {
        ssize_t k = syscall(SYS_copy_file_range, in, nullptr, out, nullptr, static_cast<size_t>(left), 0);
        if (k > 0) { left -= k; continue; }
        if (k == 0) break;
        if (errno == EINTR) continue;
        // (not across these file systems, or not this kernel): by hand
        auto& buf = scratch.data;
        ssize_t r;
        while (!e) {
          r = read(in, buf, sizeof buf);
          if (r < 0) {
            if (errno == EINTR) continue;
            e = d::err(errno);
            break;
          }
          if (r == 0) break;
          size_t off = 0;
          while (off < static_cast<size_t>(r)) {
            ssize_t w = write(out, buf + off, static_cast<size_t>(r) - off);
            if (w < 0) {
              if (errno == EINTR) continue;
              e = d::err(errno);
              break;
            }
            if (w == 0) {
              e = d::EIO_;
              break;
            }
            off += static_cast<size_t>(w);
          }
        }
        break;
      }
    }
    // APFS clones keep a regular file's access and modification times. Use the
    // snapshot from before the fallback copy read the source and wrote the clone.
    const timespec times[] = {st.st_atim, st.st_mtim};
    if (!e && futimens(out, times) != 0) e = d::err(errno);
    if (pinned.fd < 0) close(in);
    close(out);
    if (e) { unlink(dst); return e; }
  } else {
    return d::ENOTSUP_;
  }
  if (!S_ISLNK(st.st_mode)) {
    // The firmware's own attributes (not the ones the mode and owner are kept in).
    auto& names = scratch.names;
    auto& value = scratch.value;
    ssize_t n = pinned.fd >= 0 ? flistxattr(pinned.fd, names, sizeof names)
                               : llistxattr(src_file, names, sizeof names);
    for (ssize_t i = 0; i < n; i += static_cast<ssize_t>(strlen(names + i)) + 1) {
      if (strncmp(names + i, "user.", 5) != 0 || strncmp(names + i, "user.idroid.", 12) == 0) continue;
      ssize_t v = pinned.fd >= 0 ? fgetxattr(pinned.fd, names + i, value, sizeof value)
                                 : lgetxattr(src_file, names + i, value, sizeof value);
      if (v >= 0) lsetxattr(dst, names + i, value, static_cast<size_t>(v), 0);
    }
    // The creation time, which XNU's clone keeps (copyfile's COPYFILE_ALL does not;
    // tests/abi/setattrlist.c): the one recorded, else the change time the source reports
    // as its creation time.
    if (S_ISREG(st.st_mode) || S_ISDIR(st.st_mode)) {
      int64_t sec = st.st_ctim.tv_sec, nsec = st.st_ctim.tv_nsec;
      d::get_guest_crtime(src_file, pinned.fd, false, &sec, &nsec);  // leaves them where none is recorded
      d::set_guest_crtime(dst, -1, sec, nsec, false);
    }
    // The copy was made through the host, under the caller's umask; a clone keeps the
    // source's mode whatever the umask, so it is set, not compared with what was asked for.
    d::set_guest_mode(dst, -1, guest.st_mode & 07777, false);
    uint32_t fl = d::get_guest_flags(src_file, pinned.fd, false);
    if (d::g_macos_ssv) fl &= ~d::UF_TRACKED_;  // A copy has no claim on the source's versions.
    if (fl) d::set_guest_flags(dst, -1, fl, false);
  }
  if (own) d::set_owner(dst, -1, proc::cred().euid, proc::cred().egid, false, true);
  else d::set_owner(dst, -1, guest.st_uid, guest.st_gid, false, true);
  return 0;
}

uint32_t vnode_type(mode_t m) {
  if (S_ISREG(m)) return 1;
  if (S_ISDIR(m)) return 2;
  if (S_ISBLK(m)) return 3;
  if (S_ISCHR(m)) return 4;
  if (S_ISLNK(m)) return 5;
  if (S_ISSOCK(m)) return 6;
  if (S_ISFIFO(m)) return 7;
  return 0;
}

// Shared (fsid, inode) -> guest path cache in shm, populated by getattrlist and
// directory listings so fsgetpath / openbyid_np can resolve NSURL bookmarks and
// cross-process file-reference URLs (e.g. Files/FileProvider -> Books) back to paths.
constexpr size_t kInoCacheSize = 2048;
constexpr size_t kInoCacheStripes = 64;
struct InoPath {
  uint64_t ino = 0;
  int32_t fsid = 0;
  char path[512]{};
  bool matches(int32_t f, uint64_t i) const { return ino == i && fsid == f; }
};
// A listing can fill every slot. Keep its hints apart from paths learned
// for individual objects, and update both under the stripe lock so a
// renamed object cannot leave an obsolete hint behind.
struct InoCacheSlot {
  InoPath object, listed;
};
struct InoCacheStripe {
  shm::Lock lock;
  uint8_t pad[60];
};
struct PrebootIndex;
struct InoCache {
  InoCacheStripe stripes[kInoCacheStripes];
  InoCacheSlot slots[kInoCacheSize];
  shm::Lock preboot_lock;
  std::atomic<PrebootIndex*> preboot;
};
InoCache* g_ino_cache = nullptr;

// Serialize read-modify-write operations on one inode across processes:
// lowering the creation time must keep the earliest time, and a flag
// compare-and-swap must see other writers, including chflags.
constexpr size_t kAttrStripes = 64, kNameStripes = 512;
struct AttrStripe {
  shm::Lock lock;
  uint8_t pad[60];
};
AttrStripe* g_attr_stripes = nullptr;
class AttrHold {
 public:
  explicit AttrHold(const struct stat& st, const struct stat* other = nullptr) {
    auto stripe = [](const struct stat& s) {
      return (s.st_ino ^ (static_cast<uint64_t>(s.st_dev) * 0x9e3779b97f4a7c15ull)) % kAttrStripes;
    };
    size_t a = stripe(st);
    lock(a, other ? stripe(*other) : a);
  }
  // The second set protects names during replacement. Always acquire
  // these before inode locks so independent directories remain concurrent.
  AttrHold(const char* from, const char* to) {
    auto stripe = [](const char* name) {
      return kAttrStripes + std::hash<std::string_view>{}(name) % kNameStripes;
    };
    if (from) lock(stripe(from), stripe(to));
  }
  ~AttrHold() {
    if (second_) second_->unlock();
    if (first_) first_->unlock();
  }
  AttrHold(const AttrHold&) = delete;
  AttrHold& operator=(const AttrHold&) = delete;

 private:
  void lock(size_t a, size_t b) {
    if (!g_attr_stripes) return;
    // Renames can exchange any two names, in either order.
    first_ = &g_attr_stripes[std::min(a, b)].lock;
    if (a != b) second_ = &g_attr_stripes[std::max(a, b)].lock;
    first_->lock();
    if (second_) second_->lock();
  }
  shm::Lock *first_ = nullptr, *second_ = nullptr;
};

size_t ino_slot(int32_t fsid, uint64_t ino) {
  return static_cast<size_t>((static_cast<uint64_t>(static_cast<uint32_t>(fsid)) ^ ino) % kInoCacheSize);
}

// Bounded process-local fallback cache mirroring InoCacheSlot's object/listed
// split, so unrelated processes evicting shm slots cannot drop this process's
// active bookmarks or directory-listed hints.
constexpr size_t kLocalInoCacheSize = 512;
struct LocalInoSlot {
  std::atomic<uint32_t> seq{0};  // even = stable, odd = writing
  InoPath object, listed;
};
LocalInoSlot g_local_ino_cache[kLocalInoCacheSize];

size_t local_ino_slot(int32_t fsid, uint64_t ino) {
  return static_cast<size_t>((static_cast<uint64_t>(static_cast<uint32_t>(fsid)) ^ ino) % kLocalInoCacheSize);
}

constexpr uint64_t kFsoptNoFollow = 0x1, kFsoptCmnExtended = 0x20, kFsoptUtimesNull = 0x400, kFsoptNoFollowAny = 0x800,
                   kFsoptResolveBeneath = 0x1000;
// Darwin bsd/sys/attr.h: ATTR_CMNEXT_* share the fork bitmap.
constexpr uint32_t kCmnExtRelPath = 0x4, kCmnExtLinkId = 0x10, kCmnExtNoFirmlinkPath = 0x20,
                   kCmnExtRealDev = 0x40, kCmnExtRealFsid = 0x80;
constexpr uint32_t kCmnExtKnown = kCmnExtRelPath | kCmnExtLinkId | kCmnExtNoFirmlinkPath |
                                  kCmnExtRealDev | kCmnExtRealFsid;
constexpr uint32_t kCmnExtValidMask = 0x1FFC, kForkValidMask = 0x3;

// Keep metadata tied to the resolved parent even if the caller replaces
// its directory descriptor after getdents. Only sealed parents can cache it.
struct BulkDirectory {
  const uint32_t* attrs;  // checked once before the first directory read
  const char* sealed_parent;
  uint64_t ino = 0;
};

// The caller holds the inode stripe. Older Data trees may already have
// UF_TRACKED set without an ID. Allocate once, even on the first lookup.
int document_flags(int fd, uint32_t* flags, uint32_t* id, bool finish = false, bool* readable = nullptr) {
  if (int e = d::read_guest_flags(nullptr, fd, true, flags, id, finish, readable)) return e;
  if (!(*flags & d::UF_TRACKED_) || *id) return 0;
  char file[32];
  path::format_proc_self_fd(file, sizeof file, fd);
  if (int e = d::set_guest_flags(file, -1, *flags)) return e;
  if (int e = d::read_guest_flags(nullptr, fd, true, flags, id)) return e;
  return *id ? 0 : d::EIO_;
}

// Linux casefold is per directory, even on a single Mac Data volume. Report
// the lookup rules of the queried directory, or the parent for a file. Keep
// the case-sensitive default on filesystems without FS_IOC_GETFLAGS.
bool folds_names(const char* host_path, int fd, const struct stat& st, bool* known = nullptr) {
  if (known) *known = false;
  if (!d::g_macos_ssv || (!S_ISDIR(st.st_mode) && !S_ISREG(st.st_mode))) return false;
  constexpr int mode = O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC;
  int dir;
  if (S_ISDIR(st.st_mode)) {
    dir = fd >= 0 ? openat(fd, ".", mode) : open(host_path, mode);
  } else {
    char parent[path::kMax];
    if (fd >= 0) {
      char file[32];
      path::format_proc_self_fd(file, sizeof file, fd);
      ssize_t n = readlink(file, parent, sizeof parent);
      if (n <= 0 || static_cast<size_t>(n) >= sizeof parent) return false;
      parent[n] = 0;
    } else {
      if (!host_path || strlen(host_path) >= sizeof parent) return false;
      strcpy(parent, host_path);
    }
    char* slash = strrchr(parent, '/');
    const size_t root = path::root_len();
    if (!slash || !root || strncmp(parent, path::root(), root) || parent[root] != '/') return false;
    *slash = 0;
    dir = open(parent, mode);
  }
  if (dir < 0) return false;
  int flags = 0;
  const bool ok = ioctl(dir, FS_IOC_GETFLAGS, &flags) == 0;
  close(dir);
  if (known) *known = ok;
  return ok && (flags & FS_CASEFOLD_FL);
}

Sys do_getattrlist(const char* host_path, const char* guest_path, uint64_t alist, uint64_t buf,
                   uint64_t size, uint64_t options, int fd = -1, bool dir_only = false,
                   BulkDirectory* bulk = nullptr) {
  if (!bulk && size && !vm::range_in_guest(buf, size)) return Sys::fail(d::EFAULT_);
  uint32_t single[6];  // bitmapcount|reserved, common, vol, dir, file, fork
  if (!bulk && !copy_in(single, alist, sizeof single)) return Sys::fail(d::EFAULT_);
  const uint32_t* al = bulk ? bulk->attrs : single;
  uint32_t common = al[1], vol = al[2], dir = al[3], file = al[4], fork = al[5];
  const bool use_fork = (options & kFsoptCmnExtended) != 0;
  const uint32_t ext = use_fork ? fork & kCmnExtKnown : 0;
  if ((!use_fork && (fork & kCmnExtValidMask)) || (use_fork && (fork & kForkValidMask)))
    return Sys::fail(d::EINVAL_);
  ILOG(kTrap, "  getattrlist %s common %#x vol %#x dir %#x file %#x fork %#x opts %#llx size %llu", guest_path, common,
       vol, dir, file, fork, (unsigned long long)options, (unsigned long long)size);
  const bool nofollow = !dir_only && (options & (kFsoptNoFollow | kFsoptNoFollowAny)) != 0;
  char alias_buf[path::kMax];
  if (fd < 0 && nofollow && path::hardlink_alias(host_path, alias_buf)) {
    host_path = alias_buf;
  }
  // A name can be replaced between stat and the document ID query. Pin
  // the same inode for both, including no-follow bulk directory entries.
  struct Pin {
    int fd = -1;
    ~Pin() { if (fd >= 0) close(fd); }
  } pin;
  const char* locked_path = fd < 0 && d::g_macos_ssv && (common & 0x100000) ? host_path : nullptr;
  AttrHold order(locked_path, locked_path);
  if (locked_path) {
    pin.fd = open(host_path, O_PATH | O_CLOEXEC | (nofollow ? O_NOFOLLOW : 0));
    if (pin.fd < 0) return Sys::fail(d::err(errno));
    fd = pin.fd;
  }
  struct stat st;
  const char* name = strrchr(guest_path, '/');
  name = name && name[1] ? name + 1 : guest_path;
  int r;
  if (fd >= 0) r = fstat(fd, &st);
  else r = nofollow ? lstat(host_path, &st) : stat(host_path, &st);
  if (r != 0) return Sys::fail(d::err(errno));
  if (dir_only && !S_ISDIR(st.st_mode)) return Sys::fail(d::ENOTDIR_);
  bool need_owner = (common & (0x8000u | 0x10000u)) != 0;
  bool need_mode = (common & 0x20000u) != 0;
  if (pin.fd >= 0 && !S_ISLNK(st.st_mode) && (need_owner || need_mode)) {
    // O_PATH cannot use fgetxattr. Keep owner and mode on this same inode.
    char proc[32];
    path::format_proc_self_fd(proc, sizeof proc, fd);
    d::apply_guest_mode(st, proc, -1, true, need_owner, need_mode);
  } else {
    d::apply_guest_mode(st, host_path, fd, !nofollow, need_owner, need_mode);
  }
  bool returned = common & 0x80000000u;
  const uint32_t kCmnKnown = 0x7FFFFFFFu, kDirKnown = 0x3F, kFileKnown = 0x37FF & ~0x800u;
  uint32_t vol_known = 0x80000000u | 0x1 | 0x2 | 0x4 | 0x8 | 0x10 | 0x20 | 0x40 | 0x80 | 0x100 |
                       0x200 | 0x400 | 0x800 | 0x1000 | 0x2000 | 0x4000 | 0x8000 | 0x10000 | 0x20000 | 0x40000 |
                       0x80000 | 0x100000 | 0x200000 | 0x400000 | 0x800000 | 0x10000000 | 0x20000000 | 0x40000000;
  if (!returned && ((common & ~kCmnKnown) || (dir & ~kDirKnown) || (file & ~kFileKnown) ||
                    (vol & ~vol_known) || (use_fork && (fork & ~kCmnExtKnown)))) {
    ILOG(kMissing, "getattrlist %s: unsupported attrs common %#x vol %#x dir %#x file %#x fork %#x", guest_path,
         common & ~kCmnKnown, vol & ~vol_known, dir & ~kDirKnown, file & ~kFileKnown,
         use_fork ? fork & ~kCmnExtKnown : 0);
    return Sys::fail(d::EINVAL_);
  }
  bool is_dir = S_ISDIR(st.st_mode);
  uint32_t rc = common & kCmnKnown, rv = vol & vol_known, rd = is_dir ? dir & kDirKnown : 0,
           rf = is_dir ? 0 : file & kFileKnown;
  // Size of the fixed part, to place variable data after it.
  uint32_t fixed = 4 + (returned ? 20 : 0);
  for (int b = 0; b < 31; ++b)
    if (rc & (1u << b)) fixed += (cmn_size(b) + 3) & ~3u;
  // (FSTYPE .. MAXOBJCOUNT, MOUNTPOINT, NAME, MOUNTFLAGS, MOUNTEDDEVICE, ENCODINGSUSED,
  // CAPABILITIES, UUID, MOUNTEXTFLAGS, FSTYPENAME, FSSUBTYPE, OWNER, SPACEUSED, 24..27
  // unused, QUOTA_SIZE, RESERVED_SIZE, ATTRIBUTES)
  static const uint8_t kVol[31] = {4, 4, 8, 8, 8, 8, 8, 4, 4, 4, 4, 4, 8, 8, 4, 8, 8, 32, 16, 4, 8, 4, 4, 8,
                                   0, 0, 0, 0, 8, 8, 40};
  for (int b = 0; b < 31; ++b)
    if (rv & (1u << b)) fixed += kVol[b];
  static const uint8_t kDir[6] = {4, 4, 4, 8, 4, 8};
  for (int b = 0; b < 6; ++b)
    if (rd & (1u << b)) fixed += kDir[b];
  static const uint8_t kFile[14] = {4, 8, 8, 4, 4, 4, 4, 4, 8, 8, 8, 0, 8, 8};
  for (int b = 0; b < 14; ++b)
    if (rf & (1u << b)) fixed += kFile[b];
  if (ext & kCmnExtRelPath) fixed += 8;
  if (ext & kCmnExtLinkId) fixed += 8;
  if (ext & kCmnExtNoFirmlinkPath) fixed += 8;
  if (ext & kCmnExtRealDev) fixed += 4;
  if (ext & kCmnExtRealFsid) fixed += 8;

  AttrOut o{gp<uint8_t>(buf), static_cast<uint32_t>(size), 4, fixed, false};
  // ATTR_CMN_ERROR comes right after the returned set, out of bit order, and only when
  // the caller cannot tell from the returned set what is there (no returned set asked
  // for, or FSOPT_PACK_INVAL_ATTRS): otherwise it is neither packed nor reported, though
  // its four bytes stay counted in the fixed part (XNU's attr_pack_common).
  const bool error_packed = (rc & 0x20000000u) && (!returned || (options & 0x8 /*FSOPT_PACK_INVAL_ATTRS*/));
  if (returned) {
    uint32_t set[5] = {(error_packed ? rc : rc & ~0x20000000u) | 0x80000000u, rv, rd, rf, ext};
    o.put(set, 20);
  }
  if (error_packed) o.put32(0);
  const bool listed = bulk != nullptr;
  Mount mnt = mount_of(guest_path);
  const int32_t devid = firmlink_mount(guest_path) ? kMacMounts[0].fsid : mnt.fsid;  // one mount snapshot
  bool sealed_sys = strcmp(mnt.on, "/") == 0 && d::is_macos_sealed_guest_path(guest_path);
  if (sealed_sys) {
    mnt.flags |= 0x1u | 0x40000000u;  // MNT_RDONLY | MNT_SNAPSHOT
    d::whole_second_times(st);         // as stat reports them (darwin.h)
  }
  uint32_t flags = 0, document = 0;
  if (d::g_macos_ssv && (rc & 0x100000)) {
    AttrHold hold(st);
    if (int e = document_flags(fd, &flags, &document)) return Sys::fail(e);
  } else if (rc & 0x40000) {
    flags = d::get_guest_flags(fd >= 0 ? nullptr : host_path, fd, !nofollow);
  }
  // Translate the root ID only after taking locks on the real inode.
  bool vol_root = strcmp(guest_path, mnt.on) == 0 || (!guest_path[0] && !mnt.on[1]);
  if (vol_root)
    st.st_ino = 2;
  else
    record_inode_path(devid, st.st_ino, guest_path, listed);
  uint64_t parent_ino = vol_root ? 1 : 2;
  if (!vol_root && (rc & (0x80u | 0x4000000u))) {
    const char* slash = strrchr(guest_path, '/');
    if (slash && slash > guest_path) {
      char pg[path::kMax], ph[path::kMax];
      size_t plen = static_cast<size_t>(slash - guest_path);
      if (plen < sizeof pg) {
        memcpy(pg, guest_path, plen);
        pg[plen] = 0;
        if (strcmp(pg, mnt.on) == 0) {
          parent_ino = 2;
        } else if (bulk && bulk->sealed_parent) {
          if (!bulk->ino) {
            struct stat pst;
            if (stat(bulk->sealed_parent, &pst) == 0) bulk->ino = pst.st_ino;
          }
          if (bulk->ino) {
            parent_ino = bulk->ino;
            record_inode_path(devid, parent_ino, pg, true);
          }
        } else if (path::resolve(pg, true, ph) == 0) {
          struct stat pst{};
          if (stat(ph, &pst) == 0) {
            parent_ino = pst.st_ino;
            record_inode_path(devid, parent_ino, pg, listed);
          }
        }
      }
    }
  }
  auto ts = [&](const struct timespec& t) { int64_t v[2] = {t.tv_sec, t.tv_nsec}; o.put(v, 16); };
  for (int b = 0; b < 31; ++b) {
    if (!(rc & (1u << b))) continue;
    switch (1u << b) {
      case 0x1: o.ref(name, static_cast<uint32_t>(strlen(name) + 1)); break;
      case 0x2: o.put32(static_cast<uint32_t>(devid)); break;  // DEVID: the fsid's first word
      case 0x4: { int32_t f[2] = {devid, 0x1a}; o.put(f, 8); break; }
      case 0x8: o.put32(vnode_type(st.st_mode)); break;
      case 0x10: o.put32(29 /*VT_APFS*/); break;
      case 0x20: case 0x40: o.put64(st.st_ino); break;
      case 0x80: o.put64(parent_ino); break;
      case 0x100: o.put32(0); break;
      case 0x200: {  // CRTIME: the recorded one (setattrlist), else the change time
        int64_t v[2];
        // Only regular files and directories keep one (darwin.h set_guest_crtime).
        if ((S_ISREG(st.st_mode) || S_ISDIR(st.st_mode)) &&
            d::get_guest_crtime(host_path, fd, !nofollow, &v[0], &v[1]))
          o.put(v, 16);
        else ts(st.st_ctim);
        break;
      }
      case 0x400: ts(st.st_mtim); break;
      case 0x800: ts(st.st_ctim); break;
      case 0x1000: ts(st.st_atim); break;
      case 0x2000: { struct timespec z{}; ts(z); break; }
      case 0x4000: { uint8_t z[32] = {}; o.put(z, 32); break; }
      case 0x8000: o.put32(st.st_uid); break;   // owner
      case 0x10000: o.put32(st.st_gid); break;  // group
      case 0x20000: o.put32(st.st_mode & 0177777); break;  // ACCESSMASK: va_mode, type bits included
      case 0x40000: o.put32(flags); break;
      case 0x80000: o.put32(0); break;
      case 0x100000: o.put32(document); break;
      case 0x200000: o.put32(7); break;  // user access: R|W|X
      case 0x400000: o.ref("", 0); break;
      case 0x800000: case 0x1000000: { uint8_t z[16] = {}; o.put(z, 16); break; }
      case 0x2000000: o.put64(st.st_ino); break;
      case 0x4000000: o.put64(parent_ino); break;
      case 0x8000000: o.ref(guest_path, static_cast<uint32_t>(strlen(guest_path) + 1)); break;
      case 0x10000000: ts(st.st_ctim); break;
      case 0x20000000: break;  // placed first, above
      // DATA_PROTECT_FLAGS: class D (no protection), what F_GETPROTECTIONCLASS answers.
      // Nothing here is encrypted per class; a file whose class reads as unset (0) fails
      // the checks of those that keep their files readable while locked (PosterBoard
      // takes its data store as broken and shows no wallpaper).
      case 0x40000000: o.put32(4); break;
    }
  }
  if (rv) {
    struct statfs hs{};
    statfs(host_path, &hs);
    uint64_t total = hs.f_blocks * hs.f_bsize, freeb = hs.f_bfree * hs.f_bsize, avail = hs.f_bavail * hs.f_bsize;
    if (!d::g_macos_ssv && strcmp(mnt.on, "/") == 0) {
      freeb = total;
    }
    if (const VolumeCopy* v = attached_volume(mnt); v && v->size) total = v->size, freeb = avail = v->free;
    // Not in the order of their bits: SPACEUSED follows SPACEAVAIL, the three of the top
    // come before FSTYPENAME, and OWNER before FSSUBTYPE (tests/abi/volattr.c finds XNU's
    // order from pairs of them).
    static const uint8_t kVolOrder[] = {0, 1, 2, 3, 4, 23, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
                                        18, 19, 28, 29, 30, 20, 22, 21};
    for (int b : kVolOrder) {
      if (!(rv & (1u << b))) continue;
      switch (1u << b) {
        case 0x1: o.put32(0x1a); break;
        case 0x2: o.put32(0x4244); break;
        case 0x4: o.put64(total); break;
        case 0x8: o.put64(freeb); break;
        case 0x10: o.put64(avail); break;
        case 0x20: case 0x40: o.put64(4096); break;
        case 0x80: o.put32(1 << 20); break;
        case 0x100: case 0x200: case 0x400: case 0x800: o.put32(0); break;
        case 0x1000: o.ref(mnt.on, static_cast<uint32_t>(strlen(mnt.on) + 1)); break;
        case 0x2000: {
          const char* vn = (d::g_macos_ssv && mnt.fsid == 0x1000001) ? "Macintosh HD" : "Data";
          if (strcmp(mnt.on, "/System/Volumes/Hardware") == 0) vn = "Hardware";
          if (mnt.on == g_fold_mount) vn = strrchr(g_fold_mount, '/') + 1;
          if (const VolumeCopy* v = attached_volume(mnt)) vn = v->name;  // an image's volume: its own name
          o.ref(vn, static_cast<uint32_t>(strlen(vn) + 1));
          break;
        }
        case 0x4000: o.put32(mnt.flags); break;
        case 0x8000: o.ref(mnt.from, static_cast<uint32_t>(strlen(mnt.from) + 1)); break;
        case 0x10000: o.put64(0); break;
        case 0x20000: {
          // capabilities: format, interfaces (valid masks then values)
          // As APFS on iOS: persistent ids, symlinks, hard links, sparse, zero runs, case
          // sensitive and preserving, fast statfs, 2TB, hidden files, decmpfs, 64-bit ids.
          // Use the real file IDs on the Mac's Preboot volume. Carbon's fallback
          // FileIDTree can lose track of the App cryptex's nested bundle paths.
          // Leave the firmlinked Mac system/data tree on path-based bookmarks.
          const bool path_from_id = !d::g_macos_ssv || !strcmp(mnt.on, kMacPreboot);
          // VOL_CAP_FMT_CASE_SENSITIVE (Darwin sys/attr.h). Preserve case either way.
          const uint32_t sensitive = folds_names(host_path, fd, st) ? 0u : 0x100u;
          const uint32_t fmt_caps = 0x1 | 0x2 | 0x4 | 0x40 | 0x80 | sensitive | 0x200 | 0x400 | 0x800 |
                                    0x2000 | (path_from_id ? 0x4000u : 0u) | 0x10000 | 0x20000 |
                                    // VOL_CAP_FMT_CLONE_MAPPING (Darwin <sys/attr.h>)
                                    0x04000000u |
                                    (sealed_sys ? 0x02000000u /*VOL_CAP_FMT_SEALED*/ : 0u);
          uint32_t caps[8] = {fmt_caps,
                              0x2 | 0x8 | 0x80 | 0x100 | 0x200 | 0x400 | 0x800 | 0x4000 | 0x10000 | 0x40000 |
                                  0x80000,
                              0, 0, 0xffffffffu, 0xffffffffu, 0, 0};
          o.put(caps, 32);
          break;
        }
        case 0x40000: { uint8_t u[16] = {static_cast<uint8_t>(mnt.fsid)}; o.put(u, 16); break; }
        case 0x80000: o.put32(0); break;                 // MOUNTEXTFLAGS
        case 0x100000: o.ref("apfs", 5); break;          // FSTYPENAME
        case 0x200000: o.put32(0); break;                // FSSUBTYPE
        case 0x400000: o.put32(0); break;                // OWNER: root
        case 0x800000: {  // SPACEUSED
          // spaceattributiond sums ATTR_VOL_SPACEUSED across "/", "/private/preboot",
          // "/private/var/hardware", and "/private/xarts" to compute the iOS system volume
          // size. Select the accounting policy from the resolved mount (never the queried
          // path) and size Preboot/Hardware from their mount root so all paths on the same
          // volume agree and host disk usage is not multiplied across volumes.
          uint64_t used = total - freeb;
          if (!d::g_macos_ssv) {
            if (strcmp(mnt.on, "/") == 0) {
              used = 0;
            } else if (strcmp(mnt.on, "/private/preboot") == 0 ||
                       strcmp(mnt.on, "/private/var/hardware") == 0) {
              char mnt_host[path::kMax];
              if (path::resolve(mnt.on, true, mnt_host) == 0) {
                int mfd = open(mnt_host, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
                used = mfd >= 0 ? dir_tree_size_fd(mfd, nullptr, nullptr) : 0;
              } else {
                used = 0;
              }
            }
          }
          o.put64(used);
          break;
        }
        case 0x10000000: case 0x20000000: o.put64(0); break;  // QUOTA_SIZE, RESERVED_SIZE
        case 0x40000000: {
          // ATTRIBUTES: valid then native attribute sets (common, vol, dir, file, fork)
          uint32_t sets[10] = {kCmnKnown, vol_known, kDirKnown, kFileKnown, 0,
                               kCmnKnown, vol_known, kDirKnown, kFileKnown, 0};
          o.put(sets, 40);
          break;
        }
      }
    }
  }
  if (rd) {
    for (int b = 0; b < 6; ++b) {
      if (!(rd & (1u << b))) continue;
      switch (1u << b) {
        case 0x1: o.put32(static_cast<uint32_t>(st.st_nlink)); break;
        case 0x2: {
          uint32_t n = 0;
          if (DIR* dd = opendir(host_path)) {
            while (dirent* e = readdir(dd))
              if (strcmp(e->d_name, ".") && strcmp(e->d_name, "..")) ++n;
            closedir(dd);
          }
          o.put32(n);
          break;
        }
        case 0x4: o.put32(vol_root ? 1 : 0); break;
        case 0x8: o.put64(static_cast<uint64_t>(st.st_blocks) * 512); break;
        case 0x10: o.put32(4096); break;
        case 0x20: o.put64(static_cast<uint64_t>(st.st_size)); break;
      }
    }
  }
  if (rf) {
    for (int b = 0; b < 14; ++b) {
      if (!(rf & (1u << b))) continue;
      switch (1u << b) {
        case 0x1: o.put32(static_cast<uint32_t>(st.st_nlink)); break;
        case 0x2: case 0x200: o.put64(static_cast<uint64_t>(st.st_size)); break;
        case 0x4: case 0x400: o.put64(static_cast<uint64_t>(st.st_blocks) * 512); break;
        case 0x8: case 0x10: o.put32(4096); break;
        case 0x20:  // ATTR_FILE_DEVTYPE
          o.put32(static_cast<uint32_t>(d::dev_from_linux(st.st_rdev)));
          break;
        case 0x40: o.put32(0); break;
        case 0x80: o.put32(1); break;
        case 0x100: o.ref("", 0); break;
        case 0x1000: case 0x2000: o.put64(0); break;
      }
    }
  }
  if (ext & kCmnExtRelPath) {
    // revisiond uses the leading slash even on a non-root volume. Object 2
    // names the mount itself, whose relative path is always "/".
    const bool strip = mnt.on[1] && !firmlink_mount(guest_path);
    const char* rel = vol_root ? "/" : guest_path + (strip ? strlen(mnt.on) : 0);
    size_t len = strlen(rel) + 1;
    if (len > path::kMax) return Sys::fail(d::ENAMETOOLONG_);
    o.ref(rel, static_cast<uint32_t>(len));
  }
  if (ext & kCmnExtLinkId) o.put64(st.st_ino);
  if (ext & kCmnExtNoFirmlinkPath) {
    const char* prefix = firmlink_mount(guest_path);
    // A valid guest path can grow past MAXPATHLEN when expanded.
    char full[path::kMax + sizeof "/System/Volumes/Data"];
    int n = snprintf(full, sizeof full, "%s%s", prefix ? prefix : "", guest_path);
    if (n < 0 || static_cast<size_t>(n) >= sizeof full) return Sys::fail(d::ENAMETOOLONG_);
    o.ref(full, n + 1);
  }
  if (ext & kCmnExtRealDev) o.put32(mnt.fsid);
  if (ext & kCmnExtRealFsid) {
    int32_t fs[2] = {mnt.fsid, !strcmp(mnt.type, "apfs") ? 0x1a : 0x13};
    o.put(fs, sizeof fs);
  }
  uint32_t total = o.var;
  if (o.overflow && !(options & 0x4 /*FSOPT_REPORT_FULLSIZE*/)) total = static_cast<uint32_t>(size);
  if (size >= 4) memcpy(gp<uint8_t>(buf), &total, 4);
  return Sys::ok();
}

int xattr_name(const char* darwin_name, char* out, size_t cap) {
  const size_t nlen = strlen(darwin_name);
  if (5 + nlen >= cap) return d::ENAMETOOLONG_;
  memcpy(out, "user.", 5);
  memcpy(out + 5, darwin_name, nlen + 1);
  return 0;
}

// ---- setattrlist ------------------------------------------------------------------------

// The attributes that can be set, the rest being read-only (XNU bsd/sys/attr.h:
// ATTR_CMN_SETMASK, ATTR_CMN_VOLSETMASK for a volume, ATTR_VOL_SETMASK, ATTR_FILE_SETMASK;
// a directory and a fork have none), the largest buffer taken (ATTR_MAX_BUFFER), and the
// options (FSOPT_*).
constexpr uint32_t kCmnSet = 0x51C7FF00u, kCmnVolSet = 0x00006700u, kVolSet = 0x80002000u, kFileSet = 0x20u;
constexpr uint64_t kAttrMaxBuffer = 8192;
// Not following a link, which FSOPT_NOFOLLOW and FSOPT_NOFOLLOW_ANY ask for, is done below.
// The other restriction a lookup can carry - nothing outside the starting directory,
// FSOPT_RESOLVE_BENEATH - is not one ikernel can keep: a path is resolved to a host path
// here (path::resolve) and the host then looks that up again for each operation, so what
// was checked is not held until the file is changed. A call that asks for it is refused
// before anything is looked at, not answered as if the restriction held.
constexpr uint64_t kFsoptRestrictedLookup = kFsoptResolveBeneath;

// Whether the caller may write the file, by the guest's owner and mode of it (the host's
// say nothing: every guest user is the one host user).
// The file a descriptor refers to, held by a descriptor of its own: an O_PATH one, opened
// through /proc/self/fd/N. Not a duplicate (F_DUPFD): closing any ordinary descriptor of a
// file releases the process's POSIX record locks on it (fileport.cpp queue_file), and the
// guest's are the host's (bsd_lock.cpp). -1 where fd is no descriptor.
int hold_file(int fd) {
  if (fd < 0) return -1;
  char proc[32];
  path::format_proc_self_fd(proc, sizeof proc, fd);
  return open(proc, O_PATH | O_CLOEXEC);
}

bool guest_may_write(const struct stat& st, const proc::Cred& cr) {
  if (cr.euid == 0) return true;
  if (st.st_uid == cr.euid) return (st.st_mode & 0200) != 0;
  if (proc::in_group(cr, st.st_gid, cr.egid)) return (st.st_mode & 0020) != 0;
  return (st.st_mode & 0002) != 0;
}

// Darwin bsd/sys/fsctl.h, FSIOC_CAS_BSDFLAGS (_IOWR('A', 20, ...)).
// Foundation atomically sets UF_TRACKED this way before saving a version.
constexpr uint32_t kCasBsdFlags = 0xc00c4114;
struct CasBsdFlags { uint32_t expected, desired, actual; };

Sys change_flags(int held, uint64_t arg, bool cas) {
  if (d::is_read_only_fd(held)) return Sys::fail(d::EROFS_);
  struct stat st;
  if (fstat(held, &st) != 0) return Sys::fail(d::err(errno));
  char file[32];
  path::format_proc_self_fd(file, sizeof file, held);
  CasBsdFlags flags{};
  if (cas) {
    if (!copy_in(&flags, arg, sizeof flags)) return Sys::fail(d::EFAULT_);
    if (!S_ISREG(st.st_mode) && !S_ISDIR(st.st_mode)) return Sys::fail(d::ENOTSUP_);
    d::apply_guest_mode(st, file, -1, true, true, false);
  } else {
    flags.desired = static_cast<uint32_t>(arg);
  }
  {
    AttrHold hold(st);
    int e = cas ? d::compare_guest_flags(file, proc::cred().euid, st.st_uid,
                                         flags.expected, flags.desired, &flags.actual)
                : d::set_guest_flags(file, -1, flags.desired);
    if (e) return Sys::fail(e);
  }
  // Report the previous flags on both a match and a mismatch.
  if (cas && !copy_out(arg, &flags, sizeof flags)) return Sys::fail(d::EFAULT_);
  return Sys::ok();
}

}  // namespace

// clonefile: dst becomes a copy of src, a file, a symbolic link or a whole directory tree,
// with the guest's modes, extended attributes and (unless the caller is to own the copy)
// owners. APFS shares the blocks; here a reflink is tried and otherwise the data is
// copied. Returns a Darwin errno. Keep the scratch space off unrelated fs_call paths.
__attribute__((noinline)) int clone_tree(char (&src)[path::kMax], char (&dst)[path::kMax], bool own) {
  // Between entries only directory descriptors are open, which do not make
  // a volume busy. Keep the source reserved across the entire recursive copy.
  VolumeAccess source(src);
  if (!source) return d::EBUSY_;
  CloneScratch scratch;
  return clone_entry(src, dst, own, scratch, 0);
}

// Unlink must not let a new inode take a name between staging and rename.
// Finish interrupted saves first while the original name is still visible
// through /proc/self/fd, including when another process keeps the file open.
Sys unlink_file(const char* name) {
  if (!d::g_macos_ssv) return host(path::unlink_file(name));
  AttrHold order(name, name);
  int fd = open(name, O_PATH | O_NOFOLLOW | O_CLOEXEC);
  if (fd < 0) return Sys::fail(d::err(errno));
  struct stat st;
  int e = fstat(fd, &st) ? d::err(errno) : 0;
  if (!e && S_ISREG(st.st_mode)) {
    AttrHold hold(st);
    uint32_t flags;
    e = d::read_guest_flags(nullptr, fd, true, &flags, nullptr, true);
  }
  close(fd);
  if (e) return Sys::fail(e);
  return host(path::unlink_file(name));
}

// The configured mount is tied to its pathname. Keep that name and its
// parents stable until shutdown, including both sides of an exchange.
bool holds_fold_mount(const char* host) {
  if (!g_fold_len) return false;
  const size_t root = path::root_len();
  if (strncmp(host, path::root(), root)) return false;
  const char* guest = host + root;
  size_t n = strlen(guest);
  while (n && guest[n - 1] == '/') --n;
  return n <= g_fold_len && !strncmp(guest, g_fold_mount, n) &&
         (n == g_fold_len || g_fold_mount[n] == '/');
}

bool crosses_fold_mount(const char* from, const char* to) {
  if (!g_fold_len) return false;
  const int32_t dev = kMacMounts[std::size(kMacMounts) - 1].fsid;
  return (volume_dev(from) == dev) != (volume_dev(to) == dev);
}

// A document ID follows an ordinary move. A safe save instead replaces
// the contents behind an existing name: NSData uses rename, NSFileVersion
// swaps a temporary file with the document. Keep the ID at that name.
Sys rename_files(const char* from, const char* to, unsigned flags) {
  if (holds_fold_mount(from) || holds_fold_mount(to)) return Sys::fail(d::EBUSY_);
  if (crosses_fold_mount(from, to)) return Sys::fail(d::EXDEV_);
  auto perform = [&] {
    return host(path::rename_file(from, to, flags));
  };
  const bool swap = flags & 2u;  // RENAME_EXCHANGE
  if (!d::g_macos_ssv) return perform();
  // A second save to the same name must pin the new target, not the
  // previous one. The inode locks alone cannot serialize that lookup.
  AttrHold order(from, to);
  // Pin both objects: a second rename must not transfer a document ID to
  // an unrelated replacement. O_PATH also leaves guest record locks alone.
  struct File {
    int fd;
    char proc[32];
    struct stat st;
    uint32_t flags = 0, id = 0;
    bool readable = false;
    explicit File(const char* path) : fd(open(path, O_PATH | O_NOFOLLOW | O_CLOEXEC)) {
      if (fd >= 0) path::format_proc_self_fd(proc, sizeof proc, fd);
    }
    ~File() { if (fd >= 0) close(fd); }
    bool regular() const { return fd >= 0 && S_ISREG(st.st_mode) && st.st_nlink == 1; }
    bool at(const char* path) const {
      struct stat now;
      return !lstat(path, &now) && now.st_ino == st.st_ino && now.st_dev == st.st_dev;
    }
    int read() { return document_flags(fd, &flags, &id, true, &readable); }
    int stage(uint32_t next) const { return d::stage_guest_flags(proc, flags, id, next); }
    void finish() {
      // Compaction is optional once the syscall decided which pair is
      // visible. A failed cleanup is retried before the next move.
      d::read_guest_flags(nullptr, fd, true, &flags, &id, true);
    }
  };
  File src(from);
  if (src.fd < 0) return Sys::fail(d::err(errno));
  File dst(to);
  if (dst.fd < 0 && errno != ENOENT) return Sys::fail(d::err(errno));
  if (fstat(src.fd, &src.st) || (dst.fd >= 0 && fstat(dst.fd, &dst.st))) return Sys::fail(d::err(errno));
  const bool source = src.regular(), target = dst.regular();
  if (!source && !(target && swap)) return perform();
  AttrHold hold(source ? src.st : dst.st, source && target ? &dst.st : nullptr);
  // Reconcile any earlier interrupted save before changing a name, even
  // when the new name does not exist or is on another guest volume.
  if (source) {
    if (int e = src.read()) return Sys::fail(e);
  }
  if (target && (source || swap)) {
    if (int e = dst.read()) return Sys::fail(e);
  }
  if (!source || !target || (flags & 1u) || src.st.st_ino == dst.st.st_ino ||
      volume_dev(from) != volume_dev(to) || (!dst.id && !swap) || src.id == dst.id) return perform();
  if (!src.at(from) || !dst.at(to)) return Sys::fail(d::EAGAIN_);
  // Both sides must be able to recover a staged record, even if the second write fails.
  if (!src.readable || !dst.readable) return Sys::fail(d::EACCES_);

  if (int e = src.stage(dst.id)) return Sys::fail(e);
  int e = dst.stage(swap ? src.id : 0);
  Sys result = e ? Sys::fail(e) : perform();
  src.finish();
  if (!e) dst.finish();
  return result;
}

namespace {

// setattrlist, fsetattrlist and setattrlistat, in the order of XNU's setattrlist_internal:
// the file is found first, then the list is validated and the buffer unpacked, the caller
// is authorized for all of it (vnode_authattr's rules), and only then is anything changed.
//
// The file comes as `held`, a descriptor of the file itself that the caller took once and
// nobody else has: of a path's file one opened with O_PATH, of a descriptor's a duplicate.
// The file is read, authorized and changed through /proc/self/fd/N, so that neither a name
// given to another file meanwhile nor a descriptor closed and opened again by another
// thread can have that file changed with the permission of this one. (A descriptor of a
// link, which is what O_SYMLINK opens, is the link: nothing here follows, and what Linux
// refuses such a descriptor directly it does through its name.)
//
// Kept: the owner, the group, the mode, the flags, the access, modification and creation
// time (the last in an xattr, darwin.h set_guest_crtime). The other attributes that can be
// set (change and backup time, Finder info, an ACL, the protection class, ...) have no place
// on the host: they are validated, unpacked and dropped, which is what XNU's vnode_setattr
// does on a file system that has none.
Sys do_setattrlist(int held, uint64_t alist, uint64_t buf, uint64_t size, uint64_t options) {
  char host_path[32];
  path::format_proc_self_fd(host_path, sizeof host_path, held);
  const int fd = -1;         // the helpers take the name
  const bool follow = true;  // of host_path, which is the file itself
  struct stat st;
  if (fstat(held, &st) != 0) return Sys::fail(d::err(errno));

  uint32_t al[6];  // bitmapcount|reserved, common, vol, dir, file, fork
  if (!copy_in(al, alist, sizeof al)) return Sys::fail(d::EFAULT_);
  if ((al[0] & 0xffffu) != 5) return Sys::fail(d::EINVAL_);
  const uint32_t common = al[1], vol = al[2], dir = al[3], file = al[4], fork = al[5];
  if (vol ? (vol & ~kVolSet) || (common & ~kCmnVolSet) || file || fork
          : (common & ~kCmnSet) || dir || (file & ~kFileSet) || fork)
    return Sys::fail(d::EINVAL_);
  if (!common && !(vol & ~0x80000000u /*ATTR_VOL_INFO*/) && !dir && !file && !fork) return Sys::ok();
  if (size > kAttrMaxBuffer) return Sys::fail(d::ENOMEM_);
  uint8_t data[kAttrMaxBuffer];
  if (size && !copy_in(data, buf, size)) return Sys::fail(d::EFAULT_);

  // Unpack: the attributes in the order of their bits, each rounded up to 4 bytes.
  uint64_t off = 0;
  bool has_times = false, has_uid = false, has_gid = false, has_mode = false, has_flags = false;
  bool mode_given = false, owner_given = false;
  struct timespec ts[2] = {{0, UTIME_OMIT}, {0, UTIME_OMIT}};  // access, modification
  struct timespec crtime{};
  bool has_crtime = false;
  uint32_t new_uid = 0, new_gid = 0, new_mode = 0, new_flags = 0, dropped = 0;
  for (int b = 0; b < 31; ++b) {
    if (!(common & (1u << b))) continue;
    uint32_t sz = (cmn_size(b) + 3) & ~3u;
    if (off + sz > size) return Sys::fail(d::EINVAL_);
    const uint8_t* p = data + off;
    off += sz;
    auto read_time = [&](struct timespec& out) {
      // Nanoseconds out of range are not refused: XNU carries them into the seconds
      // (tests/abi/setattrlist.c). Linux would refuse them, and gives two of them a
      // meaning of its own (UTIME_NOW, UTIME_OMIT), so they are carried here.
      int64_t v[2];
      memcpy(v, p, 16);
      int64_t carry = v[1] / 1000000000, nsec = v[1] % 1000000000, sec;
      if (nsec < 0) { nsec += 1000000000; --carry; }
      // Seconds the carry would take out of range stay where they are.
      if (__builtin_add_overflow(v[0], carry, &sec)) { sec = v[0]; nsec = carry > 0 ? 999999999 : 0; }
      out = {static_cast<time_t>(sec), static_cast<long>(nsec)};
    };
    switch (1u << b) {
      case 0x400:  // ATTR_CMN_MODTIME
        read_time(ts[1]);
        has_times = true;
        break;
      case 0x1000:  // ATTR_CMN_ACCTIME
        read_time(ts[0]);
        has_times = true;
        break;
      case 0x200:  // ATTR_CMN_CRTIME: kept in an xattr (darwin.h set_guest_crtime)
        read_time(crtime);
        has_times = has_crtime = true;
        break;
      case 0x800: case 0x2000: case 0x10000000:  // CHGTIME, BKUPTIME, ADDEDTIME
        has_times = true;
        dropped |= 1u << b;
        break;
      case 0x8000: memcpy(&new_uid, p, 4); has_uid = owner_given = true; break;     // ATTR_CMN_OWNERID
      case 0x10000: memcpy(&new_gid, p, 4); has_gid = owner_given = true; break;    // ATTR_CMN_GRPID
      case 0x20000: memcpy(&new_mode, p, 4); has_mode = mode_given = true; break;  // ATTR_CMN_ACCESSMASK
      case 0x40000: memcpy(&new_flags, p, 4); has_flags = true; break;  // ATTR_CMN_FLAGS
      case 0x400000: {  // ATTR_CMN_EXTENDED_SECURITY
        // A reference to a kauth_filesec (darwin.h, filesec_size): the reference's length is
        // that of the whole, a length up to the count is refused (tests/abi/setattrlist.c).
        // XNU takes none that is not whole, and neither does this, though the ACL itself is
        // not kept.
        int32_t ref_off;
        uint32_t ref_len, magic, count;
        memcpy(&ref_off, p, 4);
        memcpy(&ref_len, p + 4, 4);
        // The data is after its reference: an offset back is refused, wherever it leads.
        int64_t start = static_cast<int64_t>(p - data) + ref_off;
        if (ref_off < 0 || start + static_cast<int64_t>(d::kFilesecHeader) > static_cast<int64_t>(size)) return Sys::fail(d::EINVAL_);
        memcpy(&magic, data + start, 4);
        memcpy(&count, data + start + 36, 4);
        const uint64_t whole = d::filesec_size(magic, count);
        if (!whole || whole != ref_len || static_cast<uint64_t>(start) + whole > size)
          return Sys::fail(d::EINVAL_);
        dropped |= 1u << b;
        break;
      }
      default: dropped |= 1u << b; break;
    }
  }
  if (vol & 0x2000u /*ATTR_VOL_NAME*/) {
    if (off + 8 > size) return Sys::fail(d::EINVAL_);
    ILOG(kMissing, "setattrlist: a volume's name is not kept");
    return Sys::fail(d::ENOTSUP_);
  }
  if (file & kFileSet) return Sys::fail(d::EINVAL_);  // ATTR_FILE_DEVTYPE: XNU refuses it as well
  if (dropped) ILOG(kMissing, "setattrlist: common attributes %#x are not kept", dropped);

  // Authorize, against the file as it is. A symbolic link's owner and flags cannot be
  // recorded on the host (darwin.h set_owner), so a link counts as the caller's and keeps
  // neither.
  const proc::Cred& cr = proc::cred();
  d::apply_guest_mode(st, host_path, fd, follow);
  const bool is_link = S_ISLNK(st.st_mode);
  const bool root = cr.euid == 0;
  const bool owner = root || is_link || st.st_uid == cr.euid;
  // Any time for the owner; for the others only the current one (utimes(NULL), which
  // libsystem marks with FSOPT_UTIMES_NULL), and only on a file they may write.
  if (has_times && !owner && (!(options & kFsoptUtimesNull) || !guest_may_write(st, cr)))
    return Sys::fail(d::EACCES_);
  new_mode &= 07777u;
  if (has_mode && new_mode == (st.st_mode & 07777u)) has_mode = false;
  if (has_mode && !owner) return Sys::fail(d::EACCES_);  // not EPERM: tests/abi/setattrlist.c
  AttrHold attr_hold(st);
  if (is_link) has_flags = false;
  const uint32_t old_flags = is_link ? 0 : d::get_guest_flags(host_path, fd, follow);
  if (has_flags) {
    if (new_flags == old_flags) has_flags = false;
    // The upper half (SF_*) is the superuser's.
    else if (!owner || (!root && ((new_flags ^ old_flags) & 0xffff0000u))) return Sys::fail(d::EPERM_);
  }
  // The owner is the superuser's to change; the group the owner's, to one of its own.
  if (has_uid && new_uid == st.st_uid) has_uid = false;
  if (has_gid && new_gid == st.st_gid) has_gid = false;
  if (has_uid && !root) return Sys::fail(d::EPERM_);
  if (has_gid && !root && (!owner || new_gid != cr.egid)) return Sys::fail(d::EPERM_);
  // The set-id bits (vnode_authattr): only the superuser makes a file set-user-id for
  // another user, or set-group-id for a group the caller is not in; and an owner or a
  // group in the request, the one the file has or another, takes both bits away, unless
  // the same call gives the mode.
  if (has_mode && !root &&
      (((new_mode & S_ISUID) && (has_uid ? new_uid : st.st_uid) != cr.euid) ||
       ((new_mode & S_ISGID) && (has_gid ? new_gid : st.st_gid) != cr.egid)))
    return Sys::fail(d::EPERM_);
  if (owner_given && !mode_given && (st.st_mode & (S_ISUID | S_ISGID)) && !is_link) {
    new_mode = st.st_mode & 07777u & ~static_cast<uint32_t>(S_ISUID | S_ISGID);
    has_mode = true;
  }
  // A file that is immutable or append-only (UF_IMMUTABLE, UF_APPEND, SF_IMMUTABLE,
  // SF_APPEND) has nothing else changed, the superuser's or not, except by the call that
  // changes one of those flags. The host knows nothing of them: they are checked here.
  constexpr uint32_t kNoChange = 0x2u | 0x4u | 0x20000u | 0x40000u;
  if ((old_flags & kNoChange) && !(has_flags && ((new_flags ^ old_flags) & kNoChange)) &&
      (has_times || has_mode || has_uid || has_gid || has_flags))
    return Sys::fail(d::EPERM_);

  if ((has_uid || has_gid) && !is_link) {
    if (int e = d::set_owner(host_path, fd, has_uid ? new_uid : st.st_uid, has_gid ? new_gid : st.st_gid, follow))
      return Sys::fail(e);
  }
  if (has_mode) {
    if (int e = d::set_guest_mode(host_path, fd, new_mode, follow)) return Sys::fail(e);
  }
  if (has_flags) {
    if (int e = d::set_guest_flags(host_path, fd, new_flags, follow)) return Sys::fail(e);
  }
  // The times and the creation time, under the file's attribute stripe; the change time from
  // before is read under it as well.
  struct stat before;
  if (fstat(held, &before) != 0) before = st;
  if (ts[0].tv_nsec != UTIME_OMIT || ts[1].tv_nsec != UTIME_OMIT) {
    if (utimensat(AT_FDCWD, host_path, ts, 0) != 0) return Sys::fail(d::err(errno));
  }
  // A symbolic link keeps no creation time here: Linux has no user.* xattrs on one, where
  // XNU keeps the link's own (tests/abi/deviations.txt). Its creation time stays the change
  // time, and setting one is accepted and has no effect.
  if (has_crtime && !is_link) {
    if (int e = d::set_guest_crtime(host_path, fd, crtime.tv_sec, crtime.tv_nsec, follow)) return Sys::fail(e);
  } else if (ts[1].tv_nsec != UTIME_OMIT && !is_link) {
    // A modification time before the creation time takes the creation time back with it,
    // unless the same call gives the creation time (tests/abi/setattrlist.c).
    d::lower_guest_crtime(host_path, fd, before.st_ctim, follow);
  }
  return Sys::ok();
}

// Observed with NSURLQuarantinePropertiesKey and libquarantine on macOS 26B131.
// Calls 80/81 take a path, 82/83 a descriptor. Reads pass a pointer to the
// buffer size, writes the size itself. Only the wire form has "q/" and a NUL.
struct QuarantineFileArgs { uint64_t file, size, data; };

Sys quarantine_attr(int held, bool write, const QuarantineFileArgs& a) {
  char file[32], hp[path::kMax];
  path::format_proc_self_fd(file, sizeof file, held);
  ssize_t len = readlink(file, hp, sizeof hp - 1);
  if (len < 0) return Sys::fail(d::err(errno));
  hp[len] = 0;
  size_t root = path::root_len();
  if (!root || strncmp(hp, path::root(), root) || (hp[root] && hp[root] != '/'))
    return Sys::fail(d::EBADF_);
  struct stat st;
  if (fstat(held, &st) != 0) return Sys::fail(d::err(errno));
  if (!S_ISREG(st.st_mode) && !S_ISDIR(st.st_mode)) return Sys::fail(d::ENOTSUP_);
  constexpr char name[] = "user.com.apple.quarantine";
  char buf[384] = "q/";
  if (write) {
    if (d::is_read_only_host_path(hp)) return Sys::fail(d::EROFS_);
    if (a.size <= 3 || a.size > sizeof buf) return Sys::fail(d::EINVAL_);
    if (!copy_in(buf, a.data, a.size)) return Sys::fail(d::EFAULT_);
    if (memcmp(buf, "q/", 2) || memchr(buf, 0, a.size) != buf + a.size - 1)
      return Sys::fail(d::EINVAL_);
    d::apply_guest_mode(st, file, -1);
    const auto& cr = proc::cred();
    if (cr.euid != st.st_uid && !guest_may_write(st, cr)) return Sys::fail(d::EACCES_);
    return host(setxattr(file, name, buf + 2, a.size - 3, 0));
  }
  uint64_t cap;
  if (!copy_in(&cap, a.size, sizeof cap)) return Sys::fail(d::EFAULT_);
  ssize_t n = getxattr(file, name, buf + 2, sizeof buf - 3);
  if (n < 0 && (errno == ENODATA || errno == ENOTSUP)) return Sys::fail(d::ENOATTR_);
  if (n < 0) return Sys::fail(d::err(errno));
  // Raw setxattr callers can write data that has no wire representation.
  if (n == 0 || memchr(buf + 2, 0, n)) return Sys::fail(d::EINVAL_);
  uint64_t used = n + 3;
  if (cap < used) return Sys::fail(d::ERANGE_);
  if (!copy_out(a.data, buf, used) || !copy_out(a.size, &used, sizeof used)) return Sys::fail(d::EFAULT_);
  return Sys::ok();
}

}  // namespace

Sys quarantine_file(uint32_t call, uint64_t arg) {
  QuarantineFileArgs args;
  if (!copy_in(&args, arg, sizeof args)) return Sys::fail(d::EFAULT_);
  const bool write = (call & 1) != 0;
  int held;
  if (call >= 82) {
    if (args.file > INT32_MAX) return Sys::fail(d::EBADF_);
    held = hold_file(static_cast<int>(args.file));
    if (held < 0) return Sys::fail(d::EBADF_);
  } else {
    char gpath[kDarwinPathMax], hp[path::kMax], canon_guest[path::kMax];
    if (int e = copy_in_path(args.file, gpath)) return Sys::fail(e);
    const size_t len = strlen(gpath);
    const bool dir_only = len && gpath[len - 1] == '/';
    if (int e = path::resolve(gpath, true, hp, canon_guest)) return Sys::fail(e);
    if (sandbox::guest_path_denied(canon_guest, write)) return Sys::fail(d::EPERM_);
    held = open(hp, O_PATH | O_NOFOLLOW | O_CLOEXEC | (dir_only ? O_DIRECTORY : 0));
    if (held < 0) return Sys::fail(d::err(errno));
  }
  Sys r = quarantine_attr(held, write, args);
  close(held);
  return r;
}

bool set_casefold_volume(const char* guest) {
  // Require a canonical directory on the Mac user's writable tree. Don't
  // change host flags, follow links or create directories on a failed boot.
  constexpr char home[] = "/Users/darwin/";
  if (!d::g_macos_ssv || g_fold_len || strncmp(guest, home, sizeof home - 1) ||
      !guest[sizeof home - 1] || strlen(guest) >= sizeof g_fold_mount) return false;
  char hp[path::kMax], canonical[path::kMax];
  struct stat st;
  if (path::resolve(guest, false, hp, canonical, nullptr, true) || strcmp(guest, canonical) ||
      lstat(hp, &st) || !S_ISDIR(st.st_mode) || !folds_names(hp, -1, st)) return false;
  // A casefold ancestor would let a different spelling of this prefix
  // name the same mount without matching its bytewise mount-table entry.
  for (char* slash = strrchr(hp, '/'); slash && slash >= hp + path::root_len(); slash = strrchr(hp, '/')) {
    *slash = 0;
    bool known;
    if (lstat(hp, &st) || !S_ISDIR(st.st_mode) || folds_names(hp, -1, st, &known) || !known) return false;
  }
  strcpy(g_fold_mount, guest);
  g_fold_len = strlen(guest);
  return true;
}

void init_ino_cache() {
  if (!g_ino_cache) g_ino_cache = shm::make<InoCache>();
  if (!g_attr_stripes) g_attr_stripes = shm::make<AttrStripe>(kAttrStripes + kNameStripes);
  if (!g_volumes) g_volumes = new (shm::alloc(sizeof(Volumes))) Volumes();
  d::g_read_only_folders = read_only_folders;
  d::g_on_attached_volume = on_attached_volume;
}

namespace {
// Whether process pid is there (1, its start time, /proc/PID/stat field 22, in *start: with
// its pid, which process it is, a pid can be reused), gone (0: no such process, or one that
// ended and is not reaped yet, a zombie) or cannot be told (-1: /proc could not be read, out
// of descriptors: taken as there). errno is kept: this runs inside other calls, under the
// volumes' lock, maybe on the signal stack (a small frame, out of line).
[[gnu::noinline]] int process_start(int pid, uint64_t* start) {
  int saved = errno;
  char p[40], buf[512];
  snprintf(p, sizeof p, "/proc/%d/stat", pid);
  int fd;
  do fd = open(p, O_RDONLY | O_CLOEXEC);
  while (fd < 0 && errno == EINTR);
  int r = -1;
  if (fd < 0) {
    if (errno == ENOENT || errno == ESRCH) r = 0;
  } else {
    ssize_t n;
    do n = read(fd, buf, sizeof buf - 1);
    while (n < 0 && errno == EINTR);
    if (n < 0 && errno == ESRCH) r = 0;
    close(fd);
    const char* c = nullptr;
    if (n > 0) {
      buf[n] = 0;
      c = strrchr(buf, ')');  // the name can hold spaces and parentheses
    }
    // Field 3 (the state) follows ") ": a zombie (Z) or a dead task (X) is gone.
    if (c && c[1] == ' ' && (c[2] == 'Z' || c[2] == 'X')) {
      r = 0;
    } else if (c) {
      int field = 2;  // the start time is field 22
      for (; *c && field < 22; ++c)
        if (*c == ' ') ++field;
      char* e = nullptr;
      uint64_t t = *c ? strtoull(c, &e, 10) : 0;
      if (e && e != c) {
        *start = t;
        r = 1;
      }
    }
  }
  errno = saved;
  return r;
}

// This process's start time, 0 when it could not be read (asked again next time).
uint64_t self_start() {
  static uint64_t start = 0;
  static int pid = 0;
  int now = getpid();
  if (pid != now) {  // taken again in a forked child
    uint64_t t;
    if (process_start(now, &t) != 1) return 0;
    start = t;
    pid = now;
  }
  return start;
}

// A pending slot left by an attach whose process is gone (killed between reserving and
// publishing or cancelling it). One whose process cannot be told about is kept: freeing a
// live attach's reservation would let a write into its place. Under the lock.
bool stale_pending(const Volume& v) {
  if (!v.used || !v.pending || v.owner_pid <= 0) return false;
  uint64_t start = 0;
  if (v.owner_pid == getpid()) {
    start = self_start();
  } else {
    int r = process_start(v.owner_pid, &start);
    if (r == 0) return true;
    if (r < 0) return false;
  }
  // Its pid taken by another process since (an owner_start of 0: not known, taken as the same).
  return start && v.owner_start && start != v.owner_start;
}

void free_slot(Volume& v) {
  if (v.pending) g_volumes->pending.fetch_sub(1, std::memory_order_acq_rel);
  v.used = false;
  g_volumes->count.fetch_sub(1, std::memory_order_acq_rel);
  g_volumes->gen.fetch_add(1, std::memory_order_acq_rel);
}

// A reservation made a volume: mounted, seen by every query.
void unpend(Volume& v) {
  v.pending = false;
  v.owner_pid = 0;
  g_volumes->pending.fetch_sub(1, std::memory_order_acq_rel);
  g_volumes->gen.fetch_add(1, std::memory_order_acq_rel);
}

// Whether a stale reservation's folder is in place, at its mount point carrying its token: 1
// yes, 0 no (nothing there, a folder without the mark or with another token), -1 cannot be
// told (the mark could not be read: EIO, ENOMEM...; asked again at the next check). Out of
// line (a path on the stack), errno kept.
[[gnu::noinline]] int placed(const Volume& v) {
  if (!v.token[0]) return 0;
  int saved = errno;
  char host[path::kMax], mark[2 * diskimage::kTokenBytes + 2];
  int r = 0;
  size_t rl = path::root_len();
  while (rl > 1 && path::root()[rl - 1] == '/') --rl;
  if (rl + strlen(v.on) < sizeof host) {
    snprintf(host, sizeof host, "%.*s%s", static_cast<int>(rl), path::root(), v.on);
    ssize_t n;
    do n = lgetxattr(host, diskimage::kMarkAttr, mark, sizeof mark - 1);
    while (n < 0 && errno == EINTR);
    if (n >= 0) {
      mark[n] = 0;
      r = strcmp(mark, v.token) == 0 ? 1 : 0;
    } else if (errno == ERANGE) {
      r = 0;  // longer than a token: not this attachment's mark
    } else if (errno != ENOENT && errno != ENOTDIR && errno != ENODATA) {
      r = -1;
    }
  }
  errno = saved;
  return r;
}

// A stale reservation (stale_pending): its attach was killed. Before its folder moved into
// place, nothing is left of it: freed. After, the volume is there (and listed, for the next
// boot to remove): published, so it is mounted and read-only, and an eject takes it away, as
// if the attach had ended. One whose mark cannot be read stays reserved (read-only, unseen)
// until a later check can tell. Under the lock.
void settle(Volume& v) {
  int r = placed(v);
  if (r > 0) unpend(v);
  else if (r == 0) free_slot(v);
}

// Every stale reservation settled, before a query: one whose attach was killed after placing
// its folder is listed and found as the volume it is. Under the lock.
void settle_stale() {
  for (Volume& v : g_volumes->v)
    if (stale_pending(v)) settle(v);
}

void settle_stale_locked() {
  shm::Hold h(g_volumes->lock);
  settle_stale();
}
}  // namespace

int add_volume(const char* on, const char* from, const char* name, uint32_t flags, const char* image,
               uint64_t image_dev, uint64_t image_ino, uint64_t size, uint64_t free, bool pending,
               const char* token) {
  if (!g_volumes || strlen(on) >= sizeof Volume::on || strlen(from) >= sizeof Volume::from) return -1;
  int32_t fsid = -1;
  {
    shm::Hold h(g_volumes->lock);
    for (Volume& v : g_volumes->v) {
      if (stale_pending(v)) settle(v);
      // One volume or reservation per mount point: remove_volume finds it alone.
      if (v.used && strcmp(v.on, on) == 0) return -2;
    }
    for (int i = 0; i < kMaxVolumes; ++i) {
      Volume& v = g_volumes->v[i];
      if (v.used) continue;
      v = {};
      v.generation = ++g_volumes->next_generation;
      snprintf(v.on, sizeof v.on, "%s", on);
      snprintf(v.from, sizeof v.from, "%s", from);
      snprintf(v.name, sizeof v.name, "%s", name);
      snprintf(v.image, sizeof v.image, "%s", image);
      v.size = size;
      v.free = free;
      v.flags = flags;
      // An fsid of its own (CarbonCore's FileIDTree aborts on a duplicate), past the fixed ones'.
      v.fsid = 0x1000010 + i;
      v.image_dev = image_dev;
      v.image_ino = image_ino;
      v.pending = pending;
      if (token) snprintf(v.token, sizeof v.token, "%s", token);
      if (pending) {
        v.owner_pid = getpid();
        v.owner_start = self_start();
        g_volumes->pending.fetch_add(1, std::memory_order_acq_rel);
      }
      v.used = true;
      g_volumes->count.fetch_add(1, std::memory_order_acq_rel);
      fsid = v.fsid;
      break;
    }
    if (fsid >= 0) g_volumes->gen.fetch_add(1, std::memory_order_acq_rel);
  }
  return fsid;
}

bool publish_volume(int32_t fsid) {
  if (!g_volumes) return false;
  shm::Hold h(g_volumes->lock);
  for (Volume& v : g_volumes->v) {
    if (!v.used || !v.pending || v.fsid != fsid || v.owner_pid != getpid()) continue;
    unpend(v);
    return true;
  }
  return false;
}

bool cancel_volume(int32_t fsid) {
  if (!g_volumes) return false;
  shm::Hold h(g_volumes->lock);
  for (Volume& v : g_volumes->v) {
    if (!v.used || !v.pending || v.fsid != fsid || v.owner_pid != getpid()) continue;
    free_slot(v);
    return true;
  }
  return false;
}

bool remove_volume(const char* on) {
  if (!g_volumes) return false;
  shm::Hold h(g_volumes->lock);
  for (Volume& v : g_volumes->v) {
    if (!v.used || strcmp(v.on, on) != 0) continue;
    free_slot(v);
    return true;
  }
  return false;
}

bool under_volumes(const char* host_path) {
  if (!host_path) return false;
  size_t rl = path::root_len();
  while (rl > 1 && path::root()[rl - 1] == '/') --rl;
  return strncmp(host_path, path::root(), rl) == 0 && strncmp(host_path + rl, "/Volumes/", 9) == 0 &&
         host_path[rl + 9] != 0;
}

// Taken once per thread: an attach started inside a call that holds it (DiskImageMounter's
// open of an image, do_open: diskimage::opening) is already covered by it.
thread_local int t_places_depth = 0;

VolumePlaces::VolumePlaces(const char* host_path) {
  if (g_volumes && under_volumes(host_path)) {
    if (t_places_depth++ == 0) g_volumes->places.lock();
    held_ = true;
  }
}

VolumePlaces::VolumePlaces(const char* a, const char* b) {
  if (g_volumes && (under_volumes(a) || under_volumes(b))) {
    if (t_places_depth++ == 0) g_volumes->places.lock();
    held_ = true;
  }
}

int pin_volume_path(const char* host_path, char* out, size_t cap, int* err) {
  if (!g_volumes || !under_volumes(host_path)) return -1;
  VolumePlaces places(host_path);
  if (d::is_read_only_host_path(host_path)) {
    *err = EROFS;
    return -2;
  }
  const char* slash = strrchr(host_path, '/');  // under /Volumes/: never the first
  char parent[path::kMax];
  int plen = snprintf(parent, sizeof parent, "%.*s", static_cast<int>(slash - host_path), host_path);
  if (plen < 0 || static_cast<size_t>(plen) >= sizeof parent) {
    *err = ENAMETOOLONG;
    return -2;
  }
  int dir = open(parent, O_PATH | O_DIRECTORY | O_CLOEXEC);
  if (dir < 0) {
    *err = errno;
    return -2;
  }
  // Out of the guest's descriptor numbers (a spawn's file actions place descriptors by number).
  int high = fcntl(dir, F_DUPFD_CLOEXEC, 2000 /* fileport::kPrivate */);
  close(dir);
  if (high < 0) {
    *err = errno;
    return -2;
  }
  int olen = snprintf(out, cap, "/proc/self/fd/%d/%s", high, slash + 1);
  if (olen < 0 || static_cast<size_t>(olen) >= cap) {
    close(high);
    *err = ENAMETOOLONG;
    return -2;
  }
  return high;
}

VolumePlaces::VolumePlaces() {
  if (g_volumes) {
    if (t_places_depth++ == 0) g_volumes->places.lock();
    held_ = true;
  }
}

VolumePlaces::~VolumePlaces() {
  if (held_ && --t_places_depth == 0) g_volumes->places.unlock();
}

void hidden_folder_made() {
  if (g_volumes) g_volumes->hidden.fetch_add(1, std::memory_order_acq_rel);
}

void hidden_folder_gone() {
  if (g_volumes) g_volumes->hidden.fetch_sub(1, std::memory_order_acq_rel);
}

bool volume_of_image(uint64_t image_dev, uint64_t image_ino, char* on, size_t cap) {
  if (!g_volumes) return false;
  shm::Hold h(g_volumes->lock);
  settle_stale();
  for (const Volume& v : g_volumes->v) {
    if (!v.used || v.pending || v.image_dev != image_dev || v.image_ino != image_ino) continue;
    snprintf(on, cap, "%s", v.on);
    return true;
  }
  return false;
}

VolumeAccess::VolumeAccess(const char* host_path, Kind kind) {
  if (!g_volumes || !under_volumes(host_path)) return;
  const char* guest = host_path + path::root_len();
  if (guest[-1] == '/') --guest;
  shm::Hold h(g_volumes->lock);
  for (int i = 0; i < kMaxVolumes; ++i) {
    Volume& v = g_volumes->v[i];
    if (!v.used) continue;
    size_t len = strlen(v.on);
    if (strncmp(guest, v.on, len) || (guest[len] && guest[len] != '/')) continue;
    // A killed thread cannot release its reservation. Reclaim only confirmed
    // deaths, never a /proc error. Check readers only on eject or saturation.
    auto live = [](int32_t& tid) {
      uint64_t start;
      if (tid && process_start(tid, &start) == 0) tid = 0;
      return tid != 0;
    };
    allowed_ = false;
    if (live(v.access_tid[0])) return;
    int slot = 0;
    if (kind == Kind::Eject) {
      for (auto& tid : v.access_tid)
        if (live(tid)) return;
    } else {
      const int end = static_cast<int>(std::size(v.access_tid));
      for (slot = 1; slot < end && v.access_tid[slot]; ++slot) {}
      if (slot == end) {
        for (slot = 1; slot < end && live(v.access_tid[slot]); ++slot) {}
        if (slot == end) return;
      }
    }
    v.access_tid[slot] = gettid();
    volume_ = i;
    slot_ = slot;
    generation_ = v.generation;
    allowed_ = true;
    return;
  }
}

VolumeAccess::~VolumeAccess() {
  if (volume_ < 0) return;
  shm::Hold h(g_volumes->lock);
  Volume& v = g_volumes->v[volume_];
  // A forced eject may already have reused this mount slot.
  if (v.used && v.generation == generation_) v.access_tid[slot_] = 0;
}

bool is_volume(const char* on) {
  if (!g_volumes) return false;
  shm::Hold h(g_volumes->lock);
  settle_stale();
  for (const Volume& v : g_volumes->v)
    if (v.used && !v.pending && strcmp(v.on, on) == 0) return true;
  return false;
}

int list_volumes(AttachedVolume* out, int cap) {
  if (!g_volumes) return 0;
  int n = 0;
  shm::Hold h(g_volumes->lock);
  settle_stale();
  for (const Volume& v : g_volumes->v) {
    if (!v.used || v.pending || n >= cap) continue;
    AttachedVolume& a = out[n++];
    snprintf(a.on, sizeof a.on, "%s", v.on);
    snprintf(a.image, sizeof a.image, "%s", v.image);
    a.fsid = v.fsid;
    a.size = v.size;
  }
  return n;
}

bool volumes_attached() { return g_volumes && g_volumes->count.load(std::memory_order_acquire) > 0; }

bool read_only_folders() {
  return g_volumes && (g_volumes->count.load(std::memory_order_acquire) > 0 ||
                       g_volumes->hidden.load(std::memory_order_acquire) > 0);
}

bool on_attached_volume(const char* host_path) {
  if (!host_path) return false;
  // The volumes' files are under the guest's root, at their mount points. Looked up in the
  // table itself (not this thread's copy, which a caller in the middle of a call may hold).
  size_t rl = path::root_len();
  while (rl > 1 && path::root()[rl - 1] == '/') --rl;
  if (strncmp(host_path, path::root(), rl) != 0 || host_path[rl] != '/') return false;
  const char* guest = host_path + rl;
  // An attach's or eject's hidden folder, whether its process still works on it or not.
  if (diskimage::in_hidden_folder(guest)) return true;
  if (!volumes_attached()) return false;
  shm::Hold h(g_volumes->lock);
  auto under = [guest](const char* on) {
    size_t len = strlen(on);
    return len > 0 && strncmp(guest, on, len) == 0 && (guest[len] == 0 || guest[len] == '/');
  };
  for (Volume& v : g_volumes->v) {
    if (!v.used || !under(v.on)) continue;
    // A reservation whose attach was cut short: freed, protecting nothing any more, or (its
    // folder in place) mounted, read-only.
    if (stale_pending(v)) {
      settle(v);
      if (!v.used) continue;
    }
    return true;
  }
  return false;
}

void record_inode_path(int32_t fsid, uint64_t ino, const char* guest_path, bool listed) {
  if (!g_ino_cache || !guest_path || guest_path[0] != '/' || ino <= 2) return;
  size_t len = strlen(guest_path);
  if (len >= sizeof(InoPath::path)) return;
  {
    size_t slot = ino_slot(fsid, ino);
    shm::Hold h(g_ino_cache->stripes[slot % kInoCacheStripes].lock);
    InoCacheSlot& s = g_ino_cache->slots[slot];
    auto remember = [&](InoPath& entry) {
      entry.ino = ino;
      entry.fsid = fsid;
      memcpy(entry.path, guest_path, len + 1);
    };
    if (!listed || s.object.matches(fsid, ino)) remember(s.object);
    if (listed || s.listed.matches(fsid, ino)) remember(s.listed);
  }
  LocalInoSlot& ls = g_local_ino_cache[local_ino_slot(fsid, ino)];
  uint32_t v = ls.seq.load(std::memory_order_relaxed);
  if (!(v & 1) && ls.seq.compare_exchange_strong(v, v + 1, std::memory_order_acquire)) {
    auto remember_local = [&](InoPath& entry) {
      entry.ino = ino;
      entry.fsid = fsid;
      memcpy(entry.path, guest_path, len + 1);
    };
    if (!listed || ls.object.matches(fsid, ino)) remember_local(ls.object);
    if (listed || ls.listed.matches(fsid, ino)) remember_local(ls.listed);
    ls.seq.store(v + 2, std::memory_order_release);
  }
}

// The cache above, for the calls that learn of a file without asking for its attributes:
// a directory read returns the inodes of a whole folder, and openbyid_np is what asks for
// one of them by number afterwards (Foundation replaces a file in place that way, and the
// Files app's zip of a folder is written that way).
void note_inode_path(int32_t fsid, uint64_t ino, const char* guest_path) {
  record_inode_path(fsid, ino, guest_path, true);
}

// A last resort for fsgetpath: walk the volume's tree for the inode. The file it is asked
// about is nearly always one an app is working in, so the walk starts at the containers and
// the user's own folder rather than at the root of a volume that holds the whole system -
// and it stops at a depth: a path that is deeper than this is not one a caller is naming.
const char* mount_point(int32_t fsid);

namespace {
constexpr int kInodeWalkDepth = 8;
enum class Walk { Tree, Apps, Bundle, Contents, Executables };

// The Mac's Preboot tree is sealed for the duration of a boot. Its two
// cryptexes have ~11k entries, too many for the rotating inode hints. Index
// their names once, only on a cold lookup. Share the index across processes
// and store each component once (about 1 MiB, no file data or symlink walks).
struct PrebootIndex {
  static constexpr uint32_t kSlots = 32768;
  struct Entry {
    uint64_t ino;
    uint32_t parent, name;
  } entries[kSlots];
  char names[512 * 1024];
  uint32_t count, used;

  // Zero denotes the volume root. Leave at least a quarter of the table free.
  uint32_t slot(uint64_t ino) const {
    uint32_t i = static_cast<uint32_t>(ino % (kSlots - 1)) + 1;
    while (entries[i].ino && entries[i].ino != ino) {
      if (++i == kSlots) i = 1;
    }
    return i;
  }

  bool scan(int fd, uint32_t parent, unsigned depth) {
    DIR* dir = fdopendir(fd);
    if (!dir) { close(fd); return false; }
    bool ok = true;
    while (ok) {
      errno = 0;
      dirent* de = readdir(dir);
      if (!de) { ok = !errno; break; }
      if (!strcmp(de->d_name, ".") || !strcmp(de->d_name, "..") || !de->d_ino) continue;
      const size_t len = strlen(de->d_name) + 1;
      if (count >= kSlots * 3 / 4 || len > sizeof names - used) break;
      const uint32_t i = slot(de->d_ino);
      if (entries[i].ino) continue;
      entries[i] = {de->d_ino, parent, used};
      memcpy(names + used, de->d_name, len);
      used += static_cast<uint32_t>(len);
      ++count;
      if (depth < 32 && (de->d_type == DT_DIR || de->d_type == DT_UNKNOWN)) {
        int sub = openat(dirfd(dir), de->d_name, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
        if (sub >= 0) ok = scan(sub, i, depth + 1);
        else if (de->d_type == DT_DIR || (errno != ENOTDIR && errno != ELOOP)) ok = false;
      }
    }
    closedir(dir);
    return ok;
  }
};

bool preboot_path(int32_t fsid, uint64_t ino, char* out, size_t cap) {
  if (!g_ino_cache) return false;
  char host[path::kMax];
  auto* index = g_ino_cache->preboot.load(std::memory_order_acquire);
  if (!index) {
    shm::Hold h(g_ino_cache->preboot_lock);
    index = g_ino_cache->preboot.load(std::memory_order_relaxed);
    if (!index) {
      if (path::resolve(kMacPreboot, true, host) || volume_dev(host) != fsid) return false;
      int fd = open(host, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
      if (fd < 0) return false;
      index = shm::make<PrebootIndex>();
      // A process short of descriptors must not publish a partial scan for
      // the rest of the boot.
      if (!index->scan(fd, 0, 0)) {
        shm::free(index);
        return false;
      }
      g_ino_cache->preboot.store(index, std::memory_order_release);
    }
  }
  uint32_t i = index->slot(ino);
  if (!index->entries[i].ino) return false;
  char buf[path::kMax];
  size_t pos = sizeof buf - 1;
  buf[pos] = 0;
  for (; i; i = index->entries[i].parent) {
    const char* part = index->names + index->entries[i].name;
    size_t len = strlen(part);
    if (pos <= len) return false;
    pos -= len;
    memcpy(buf + pos, part, len);
    buf[--pos] = '/';
  }
  if (pos < sizeof kMacPreboot - 1) return false;
  pos -= sizeof kMacPreboot - 1;
  if (sizeof buf - pos > cap) return false;
  char* guest = buf + pos;
  memcpy(guest, kMacPreboot, sizeof kMacPreboot - 1);
  struct stat st;
  if (path::resolve(guest, false, host) || volume_dev(host) != fsid ||
      lstat(host, &st) || static_cast<uint64_t>(st.st_ino) != ino) return false;
  record_inode_path(fsid, ino, guest);
  memcpy(out, guest, sizeof buf - pos);
  return true;
}

bool find_inode_at(const char* host_dir, const char* guest_dir, int32_t fsid, uint64_t ino,
                   char* out, size_t cap, int depth, int* budget,
                   const char* const* skip_roots, size_t n_skip, Walk walk = Walk::Tree) {
  if (depth > kInodeWalkDepth || *budget <= 0) return false;
  // One volume's tree only: an object number names a file within the volume it was given for,
  // and the same number names another file on another volume. A mount met below a root is
  // another volume's, and neither what is found in it nor what is kept from it may be named
  // with this fsid.
  if (!identity_matches(fsid, host_dir)) return false;
  DIR* d = opendir(host_dir);
  if (!d) return false;
  bool found = false;
  char h[path::kMax], g[path::kMax];
  const size_t hlen = strlen(host_dir);
  const size_t glen = (guest_dir[0] == '/' && guest_dir[1] == '\0') ? 0 : strlen(guest_dir);
  if (hlen + 2 < sizeof h && glen + 2 < sizeof g) {
    memcpy(h, host_dir, hlen);
    h[hlen] = '/';
    const size_t hbase = hlen + 1;
    if (glen) memcpy(g, guest_dir, glen);
    g[glen] = '/';
    const size_t gbase = glen + 1;
    const bool hide_links_dir = path::is_container_root(host_dir);
    const bool dir_in_container = path::in_container(host_dir);
    while (dirent* de = readdir(d)) {
      // The budget is what the walk may look at, and a folder is looked into for each of its
      // entries: taken once per folder it was counting folders, and a wide one went past it.
      if (--*budget <= 0) break;
      if (!strcmp(de->d_name, ".") || !strcmp(de->d_name, "..")) continue;
      if (hide_links_dir && !strcmp(de->d_name, ".idroid-links")) continue;
      // readdir already supplied the id of this non-directory. Still lstat
      // every candidate, unknown type, directory, and container symlink (which may be a
      // hard-link alias whose backing inode matches `ino`) before using its path.
      if (de->d_ino && de->d_ino != ino && de->d_type != DT_DIR && de->d_type != DT_UNKNOWN &&
          !(dir_in_container && de->d_type == DT_LNK))
        continue;
      const size_t nlen = strlen(de->d_name);
      if (hbase + nlen >= sizeof h || gbase + nlen >= sizeof g) continue;
      memcpy(h + hbase, de->d_name, nlen + 1);
      memcpy(g + gbase, de->d_name, nlen + 1);
      struct stat st;
      if (lstat(h, &st) != 0) continue;
      const char* check_host = h;
      char alias_body[path::kMax];
      if (dir_in_container && S_ISLNK(st.st_mode) && path::hardlink_alias(h, alias_body)) {
        if (lstat(alias_body, &st) != 0) continue;
        check_host = alias_body;
      }
      if (static_cast<uint64_t>(st.st_ino) == ino && identity_matches(fsid, check_host)) {
        // A single miss can visit thousands of entries and evict cached paths,
        // including the rest of a bookmark's path. Keep only the hit.
        record_inode_path(volume_dev(check_host), st.st_ino, g);  // under the device it reports
        const size_t out_len = gbase + nlen;
        if (out_len > 0 && out_len < cap) {
          memcpy(out, g, out_len + 1);
          found = true;
        }
        break;
      }
      if (S_ISDIR(st.st_mode) && depth < kInodeWalkDepth) {
        // Stay on the .app/Contents/MacOS path. A single Resources or
        // Frameworks directory could exhaust the entire search budget.
        Walk next = walk;
        switch (walk) {
          case Walk::Apps:
            if (nlen <= 4 || strcmp(de->d_name + nlen - 4, ".app")) continue;
            next = Walk::Bundle;
            break;
          case Walk::Bundle:
            if (strcmp(de->d_name, "Contents")) continue;
            next = Walk::Contents;
            break;
          case Walk::Contents:
            if (strcmp(de->d_name, "MacOS")) continue;
            next = Walk::Executables;
            break;
          case Walk::Executables: continue;
          case Walk::Tree: break;
        }
        bool skipped = false;
        for (size_t i = 0; i < n_skip; ++i) {
          if (strcmp(g, skip_roots[i]) == 0) {
            skipped = true;
            break;
          }
        }
        if (!skipped && find_inode_at(h, g, fsid, ino, out, cap, depth + 1, budget, skip_roots, n_skip, next)) {
          found = true;
          break;
        }
      }
    }
  }
  closedir(d);
  return found;
}
}  // namespace

bool find_inode_path(int32_t fsid, uint64_t ino, char* out, size_t cap, const char* stale) {
  // A caller names the volume with the fsid it was given, and only that volume's tree is
  // searched: an answer from another volume is a path to a different file that happens to
  // carry the same number, which is worse than no answer at all. A number that names no mount
  // here names nothing to search - and cannot be one a caller was given, since every call that
  // answers with an fsid (stat's st_dev, getattrlist's ATTR_CMN_FSID, statfs's f_fsid) answers
  // with one of the mounts below.
  if (!out || cap == 0 || ino <= 2) return false;
  const char* mount = mount_point(fsid);
  if (!mount) return false;

  // A rename can leave a valid object outside the fixed search roots or beyond their
  // depth limit. Look only at its former siblings before the ordinary fallback. Copy
  // the parent first: the caller may use the cached path as both the hint and output.
  const char* slash = stale && stale[0] == '/' ? strrchr(stale, '/') : nullptr;
  size_t len = slash ? static_cast<size_t>(slash - stale) : 0;
  if (slash == stale && slash) len = 1;
  if (len && len < path::kMax) {
    char parent[path::kMax], host[path::kMax];
    memcpy(parent, stale, len);
    parent[len] = 0;
    int budget = 4096;
    if (path::resolve(parent, true, host) == 0 &&
        find_inode_at(host, parent, fsid, ino, out, cap, kInodeWalkDepth, &budget, nullptr, 0))
      return true;
  }

  auto try_root = [&](const char* r, int start_depth, int* budget,
                      const char* const* skip, size_t n_skip, Walk walk = Walk::Tree) -> bool {
    char h[path::kMax];
    if (path::resolve(r, true, h) != 0) return false;
    struct stat st;
    if (lstat(h, &st) == 0 && identity_matches(fsid, h) && static_cast<uint64_t>(st.st_ino) == ino) {
      record_inode_path(volume_dev(h), st.st_ino, r);
      int n = snprintf(out, cap, "%s", r);
      return n > 0 && static_cast<size_t>(n) < cap;
    }
    return find_inode_at(h, r, fsid, ino, out, cap, start_depth, budget, skip, n_skip, walk);
  };

  if (d::g_macos_ssv) {
    if (!strcmp(mount, kMacPreboot)) return preboot_path(fsid, ino, out, cap);
    if (mount == g_fold_mount) {
      int budget = 4096;
      return try_root(mount, 0, &budget, nullptr, 0);
    }
    // fwprep provisions this home on the Mac. Do not walk ~/Library or
    // /System recursively just to recover a bookmark after a restart.
    for (const char* r : {"/Users/darwin/Downloads", "/Users/darwin/Documents", "/Users/darwin/Desktop"}) {
      if (identity_mount(r).fsid != firmlink_alias(fsid)) continue;
      int budget = 1024;
      if (try_root(r, 3, &budget, nullptr, 0)) return true;
    }
    for (const char* r : {"/Applications", "/System/Applications", "/System/Applications/Utilities"}) {
      if (identity_mount(r).fsid != firmlink_alias(fsid)) continue;
      int budget = 2048;
      if (try_root(r, 0, &budget, nullptr, 0, Walk::Apps)) return true;
    }
  }

  // Prioritize app group and app data containers with dedicated, bounded budgets so
  // neither a crowded Library/Media tree nor one large container can starve another
  // container or the original fallback roots. Start each at its real depth below
  // /private/var/mobile (3) so deep caches beyond the base depth limit cannot consume
  // its budget, and only skip a priority subtree during the base walk if it finished
  // within its budget.
  static const char* const kPriorityRoots[] = {
      "/private/var/mobile/Containers/Shared/AppGroup",
      "/private/var/mobile/Containers/Data/Application",
  };
  constexpr int kPriorityDepth = 3;
  constexpr int kPriorityBudget = 2048;
  const char* completed[sizeof kPriorityRoots / sizeof kPriorityRoots[0]];
  size_t n_completed = 0;
  for (const char* r : kPriorityRoots) {
    int budget = kPriorityBudget;
    if (try_root(r, kPriorityDepth, &budget, nullptr, 0)) return true;
    if (budget > 0) completed[n_completed++] = r;
  }

  // The places a caller's own files are: an app's containers, the user's folder. (Not
  // /System, whose files no one replaces.) Keep the full original 4096-entry budget.
  static const char* const kRoots[] = {"/private/var/mobile", "/private/var/containers",
                                       "/private/var/db", "/private/var/tmp", "/private/tmp"};
  int budget = 4096;  // entries looked at, so that a miss is not a stall
  for (const char* r : kRoots) {
    if (try_root(r, 0, &budget, completed, n_completed)) return true;
    if (budget <= 0) break;
  }
  return false;
}

// unmount(2) of an attached disk image's volume: true, with the result in *out, when guest
// is one. Apart from fs_call, whose one frame every call's locals share: a trap runs on the
// signal stack, which clonefile's recursion (clone_tree) already uses most of.
[[gnu::noinline]] bool unmount_attached(const char* guest, uint64_t flags, Sys* out) {
  if (!guest || !volumes_attached()) return false;
  char host[path::kMax], on[path::kMax];
  if (path::resolve(guest, true, host, on) != 0 || !is_volume(on)) return false;
  int e = diskimage::detach(on, (flags & 0x80000) != 0);  // MNT_FORCE
  *out = e ? Sys::fail(e) : Sys::ok();
  return true;
}

// Returns true if n is one of the calls here, with its result in *out.
// The mount point of the volume with this fsid (nullptr: none).
const char* mount_point(int32_t fsid) {
  int n_mounts = 0;
  const Mount* ms = active_mounts(&n_mounts);
  for (int i = 0; i < n_mounts; ++i)
    if (ms[i].fsid == fsid) return ms[i].on;
  return nullptr;
}

const char* firmlink_mount(const char* guest) {
  // tools/fwprep/macos.go represents these firmlinks with links pointing
  // from Data to the visible names. Match only a complete first component.
  if (!d::g_macos_ssv || !guest || guest[0] != '/') return nullptr;
  if (g_fold_len && !strncmp(guest, g_fold_mount, g_fold_len) &&
      (!guest[g_fold_len] || guest[g_fold_len] == '/')) return nullptr;
  for (const char* root : {"/Users", "/private", "/Applications", "/Library", "/opt"}) {
    if (guest[1] != root[1]) continue;
    size_t len = strlen(root);
    if (!strncmp(guest, root, len) && (!guest[len] || guest[len] == '/')) return kMacData.on;
  }
  return nullptr;
}

static bool lookup_local_exact(int32_t fsid, uint64_t ino, char* out, size_t cap) {
  if (!g_ino_cache || !out || cap == 0 || ino <= 2) return false;
  const LocalInoSlot& s = g_local_ino_cache[local_ino_slot(fsid, ino)];
  uint32_t v1 = s.seq.load(std::memory_order_acquire);
  if (v1 & 1) return false;
  InoPath obj, lst;
  memcpy(&obj, &s.object, sizeof obj);
  memcpy(&lst, &s.listed, sizeof lst);
  std::atomic_thread_fence(std::memory_order_acquire);
  if (s.seq.load(std::memory_order_relaxed) != v1) return false;
  const InoPath& entry = obj.matches(fsid, ino) ? obj : lst;
  if (!entry.matches(fsid, ino)) return false;
  size_t len = strnlen(entry.path, sizeof entry.path - 1);
  if (len == 0 || len + 1 > cap) return false;
  memcpy(out, entry.path, len + 1);
  return true;
}

bool lookup_local_inode_path(int32_t fsid, uint64_t ino, char* out, size_t cap) {
  if (lookup_local_exact(fsid, ino, out, cap)) return true;
  // As lookup_inode_path: the Data volume's own fsid names a firmlinked file, whose entry is
  // under the device of "/".
  const int32_t alias = firmlink_alias(fsid);
  return alias != fsid && lookup_local_exact(alias, ino, out, cap) && firmlink_mount(out);
}

bool lookup_inode_path(int32_t fsid, uint64_t ino, char* out, size_t cap) {
  if (!g_ino_cache || !out || cap == 0 || ino <= 2) return false;
  {
    size_t slot = ino_slot(fsid, ino);
    shm::Hold h(g_ino_cache->stripes[slot % kInoCacheStripes].lock);
    const InoCacheSlot& s = g_ino_cache->slots[slot];
    const InoPath& entry = s.object.matches(fsid, ino) ? s.object : s.listed;
    if (entry.matches(fsid, ino)) {
      size_t len = strnlen(entry.path, sizeof entry.path - 1);
      if (len > 0 && len + 1 <= cap) {
        memcpy(out, entry.path, len + 1);
        return true;
      }
      return false;
    }
  }
  if (lookup_local_exact(fsid, ino, out, cap)) return true;
  // The Data volume's own fsid names a firmlinked file too: its entry is under the device of
  // "/", which it reports (identity_mount). The shared entry there comes before this process's
  // own (the recursion checks it first): another process may have recorded a move since.
  const int32_t alias = firmlink_alias(fsid);
  return alias != fsid && lookup_inode_path(alias, ino, out, cap) && firmlink_mount(out);
}

bool volume_root(const char* guest) {
  int count;
  const Mount* ms = active_mounts(&count);
  for (int i = 0; i < count; ++i)
    if (!strcmp(ms[i].on, guest)) return true;
  return false;
}

int32_t volume_dev(const char* host_path, bool* at_root) {
  if (at_root) *at_root = false;
  const size_t rl = path::root_len();
  if (strncmp(host_path, path::root(), rl) == 0 && (host_path[rl] == '/' || !host_path[rl])) {
    const char* guest = host_path[rl] ? host_path + rl : "/";
    const Mount& m = identity_mount(guest);
    if (at_root) *at_root = !strcmp(guest, m.on);
    return m.fsid;
  }
  if (strncmp(host_path, "/dev", 4) == 0 && (host_path[4] == '/' || !host_path[4])) return mount_of("/dev").fsid;
  return -1;
}

int32_t firmlink_alias(int32_t fsid) {
  return d::g_macos_ssv && fsid == kMacData.fsid ? kMacMounts[0].fsid : fsid;
}

bool identity_matches(int32_t fsid, const char* host_path) {
  const int32_t dev = volume_dev(host_path);
  if (dev == fsid) return true;
  if (firmlink_alias(fsid) == fsid || dev != firmlink_alias(fsid)) return false;
  const size_t rl = path::root_len();
  if (strncmp(host_path, path::root(), rl) != 0 || host_path[rl] != '/') return false;
  return firmlink_mount(host_path + rl) != nullptr;
}

int32_t volume_dev(int fd) {
  char proc[64], host_path[path::kMax];
  path::format_proc_self_fd(proc, sizeof proc, fd);
  ssize_t n = readlink(proc, host_path, sizeof host_path - 1);
  if (n <= 0) return -1;
  host_path[n] = 0;
  return volume_dev(host_path);
}

// fchmod_extended(fd, uid, gid, mode, xsecurity): the owner and the mode of a descriptor in
// one call, as chmod_extended() does for a path. An id or a mode of -1 leaves it alone, and
// ACLs are not kept. 0 or a Darwin errno.
int fchmod_extended(int fd, uint32_t uid, uint32_t gid, int32_t mode) {
  struct stat st;
  if (fstat(fd, &st) != 0) return d::err(errno);
  // Nothing asked for: no attribute is set and none is authorized, so this succeeds for
  // anyone with the descriptor.
  if (uid == 0xffffffffu && gid == 0xffffffffu && mode == -1) return 0;
  d::apply_guest_mode(st, nullptr, fd);
  const proc::Cred& cr = proc::cred();
  // As fchown()'s and setattrlist's: the owner is the superuser's to move, and the group is
  // the owner's to move, to one of its own.
  if (uid != 0xffffffffu && uid != st.st_uid && cr.euid != 0) return d::EPERM_;
  if (gid != 0xffffffffu && gid != st.st_gid && cr.euid != 0 &&
      (st.st_uid != cr.euid || gid != cr.egid))
    return d::EPERM_;
  int r = 0;
  if (uid != 0xffffffffu || gid != 0xffffffffu)
    r = d::set_owner(nullptr, fd, uid == 0xffffffffu ? st.st_uid : uid,
                     gid == 0xffffffffu ? st.st_gid : gid);
  if (!r && mode != -1) r = d::set_guest_mode(nullptr, fd, static_cast<uint32_t>(mode));
  return r;
}

namespace {
int sem_host_path(const char* nm, char* hp, size_t cap) {
  if (!nm) return d::EFAULT_;
  if (!*nm) return d::EINVAL_;
  char safe[256];
  size_t k = 0;
  for (const char* q = nm; *q; ++q) {
    if (k == sizeof safe - 1) return d::ENAMETOOLONG_;
    safe[k++] = *q == '/' ? '_' : *q;
  }
  safe[k] = 0;
  const int len = snprintf(hp, cap, "%s/sem-%s", path::shm_dir(), safe);
  if (len < 0 || static_cast<size_t>(len) >= cap) return d::ENAMETOOLONG_;
  return 0;
}
}  // namespace

Sys named_sem_open(const char* nm, int oflag, uint32_t value) {
  char hp[path::kMax];
  if (int e = sem_host_path(nm, hp, sizeof hp)) return Sys::fail(e);
  mkdir(path::shm_dir(), 0777);
  int lf = O_RDWR | O_CLOEXEC;
  if (oflag & d::O_CREAT_) lf |= O_CREAT;
  if (oflag & d::O_EXCL_) lf |= O_EXCL;
  // Created under a private name and linked when its value is in place, so nobody
  // opens a semaphore without one.
  int fd = open(hp, O_RDWR | O_CLOEXEC);
  if (fd >= 0 && (lf & O_EXCL) && (lf & O_CREAT)) { close(fd); return Sys::fail(d::EEXIST_); }
  if (fd < 0 && (lf & O_CREAT)) {
    static std::atomic<uint64_t> g_sem_tmp_seq{0};
    char tmp[path::kMax + 64];
    for (int attempt = 0; attempt < 256; ++attempt) {
      int tlen = snprintf(tmp, sizeof tmp, "%s.%d.%llu", hp, static_cast<int>(getpid()),
                          static_cast<unsigned long long>(g_sem_tmp_seq.fetch_add(1, std::memory_order_relaxed)));
      if (tlen < 0 || static_cast<size_t>(tlen) >= sizeof tmp) return Sys::fail(d::ENAMETOOLONG_);
      fd = open(tmp, O_RDWR | O_CREAT | O_EXCL | O_CLOEXEC, 0666);
      if (fd >= 0 || errno != EEXIST) break;
    }
    if (fd < 0 && errno == EEXIST) errno = EIO;
    if (fd >= 0) {
      bool ok = pwrite(fd, &value, 4, 0) == 4 && ftruncate(fd, 4096) == 0;
      int err = ok ? 0 : errno;
      // (Not link(): Android's policy forbids hard links here.)
      if (ok && syscall(SYS_renameat2, AT_FDCWD, tmp, AT_FDCWD, hp, 1 /*RENAME_NOREPLACE*/) != 0) {
        err = errno;
        ok = false;
      }
      if (!ok) {
        close(fd);  // lost a race or failed: clean up staging file
        unlink(tmp);
        if (err == EEXIST && !(lf & O_EXCL)) {
          fd = open(hp, O_RDWR | O_CLOEXEC);
        } else {
          fd = -1;
          errno = err;
        }
      }
    }
  }
  return host(fd);
}

Sys named_sem_unlink(const char* nm) {
  char hp[path::kMax];
  if (int e = sem_host_path(nm, hp, sizeof hp)) return Sys::fail(e);
  return host(unlink(hp));
}

bool fs_call(Ctx& c, int n, const uint64_t* a, Sys* out) {
  char hp[path::kMax], hp2[path::kMax], gpath[path::kMax];
  int e;
  switch (n) {
    case B_statfs64: case B_fstatfs64: {
      if (n == B_statfs64) {
        char raw[kDarwinPathMax];
        if ((e = copy_in_path(a[0], raw))) { *out = Sys::fail(e); return true; }
        if ((e = path::resolve(raw, true, hp, gpath))) { *out = Sys::fail(e); return true; }
        if (sandbox::guest_path_denied(gpath, false)) { *out = Sys::fail(d::EPERM_); return true; }
      } else {
        if ((e = fd_guest_path(static_cast<int>(a[0]), gpath))) { *out = Sys::fail(e); return true; }
        path::resolve(gpath, true, hp);
      }
      Mount m = mount_of(gpath);
      if (strcmp(m.on, "/") == 0 && d::is_macos_sealed_guest_path(gpath))
        m.flags |= 0x1u | 0x40000000u;  // MNT_RDONLY | MNT_SNAPSHOT
      uint8_t buf[2168];
      fill_statfs(m, hp, buf);
      *out = copy_out(a[1], buf, sizeof buf) ? Sys::ok() : Sys::fail(d::EFAULT_);
      return true;
    }
    case B_getfsstat64: {
      int n_mounts = 0;
      const Mount* ms = active_mounts(&n_mounts);
      if (!a[0]) { *out = Sys::ok(static_cast<uint64_t>(n_mounts)); return true; }
      if (static_cast<int64_t>(a[1]) < 0) { *out = Sys::fail(d::EINVAL_); return true; }
      uint64_t cap = a[1] / 2168;
      int max = cap > static_cast<uint64_t>(n_mounts) ? n_mounts : static_cast<int>(cap);
      int k = 0;
      for (; k < n_mounts && k < max; ++k) {
        path::resolve(ms[k].on, true, hp);
        uint8_t buf[2168];
        fill_statfs(ms[k], hp, buf);
        if (static_cast<uint64_t>(k) > (UINT64_MAX - a[0]) / 2168 ||
            !copy_out(a[0] + static_cast<uint64_t>(k) * 2168ull, buf, sizeof buf)) {
          *out = Sys::fail(d::EFAULT_);
          return true;
        }
      }
      *out = Sys::ok(static_cast<uint64_t>(k));
      return true;
    }
    case B_mkdir: case B_mkdirat: case B_mkdir_extended: {
      // mkdir_extended(path, uid, gid, mode, xsecurity), Finder's (mkdirx_np) for each folder
      // it copies: XNU only audits uid and gid, as a new directory is its creator's, and
      // takes the ACL xsecurity carries, which is checked here and not kept: a mkdir.
      bool isat = n == B_mkdirat;
      if (n == B_mkdir_extended && (e = copy_in_filesec(a[4]))) { *out = Sys::fail(e); return true; }
      if ((e = at(isat ? static_cast<int64_t>(a[0]) : d::AT_FDCWD_, a[isat ? 1 : 0], false, hp))) { *out = Sys::fail(e); return true; }
      if (sandbox::host_path_denied(hp, true)) { *out = Sys::fail(d::EPERM_); return true; }
      VolumePlaces places(hp);  // checked and made with no attach placing a volume between
      if (d::is_read_only_host_path(hp)) { *out = Sys::fail(d::EROFS_); return true; }
      uint32_t want = static_cast<uint32_t>(a[isat ? 2 : n == B_mkdir_extended ? 3 : 1]) & 07777;
      if (mkdir(hp, want | 0700) != 0) { *out = Sys::fail(d::err(errno)); return true; }
      if ((want & 0700) != 0700) d::set_guest_mode(hp, -1, want);
      d::set_owner(hp, -1, proc::cred().euid, proc::cred().egid, true, true);
      *out = Sys::ok();
      return true;
    }
    case B_clonefileat: case B_fclonefileat: {
      // clonefileat(src_dirfd, src, dst_dirfd, dst, flags); fclonefileat(srcfd, dst_dirfd,
      // dst, flags). Flags: CLONE_NOFOLLOW 1, CLONE_NOOWNERCOPY 2, CLONE_ACL 4.
      bool byfd = n == B_fclonefileat;
      uint32_t fl = static_cast<uint32_t>(a[byfd ? 3 : 4]);
      if (byfd) {
        const int src_fd = static_cast<int>(a[0]);
        struct stat fd_st{};
        if (fstat(src_fd, &fd_st) != 0) { *out = Sys::fail(d::err(errno)); return true; }
        char g[path::kMax];
        if ((e = fd_guest_path(src_fd, g)) || (e = path::resolve(g, true, hp))) { *out = Sys::fail(e); return true; }
        struct stat hp_st{};
        if (lstat(hp, &hp_st) != 0 || hp_st.st_dev != fd_st.st_dev || hp_st.st_ino != fd_st.st_ino) {
          *out = Sys::fail(d::ENOENT_);
          return true;
        }
      } else if ((e = at(static_cast<int64_t>(a[0]), a[1], !(fl & 1), hp, gpath))) {
        *out = Sys::fail(e);
        return true;
      }
      if (!byfd && !(fl & 1) && path::is_hardlink_backing(hp) && gpath[0] == '/') {
        // Pass the guest alias host path to clone_tree so clone_entry pins the backing
        // inode with promotion-race retry instead of lstat'ing a stale backing path.
        const size_t rlen = path::root_len();
        const bool root_slash = rlen == 1 && path::root()[0] == '/';
        int nlen = root_slash ? snprintf(hp, sizeof hp, "%s", gpath)
                              : snprintf(hp, sizeof hp, "%s%s", path::root(), gpath);
        if (nlen <= 0 || static_cast<size_t>(nlen) >= sizeof hp) {
          *out = Sys::fail(d::ENAMETOOLONG_);
          return true;
        }
      }
      if ((e = at(static_cast<int64_t>(a[byfd ? 1 : 2]), a[byfd ? 2 : 3], false, hp2))) { *out = Sys::fail(e); return true; }
      if ((!byfd && sandbox::guest_path_denied(gpath, false)) || sandbox::host_path_denied(hp2, true)) {
        *out = Sys::fail(d::EPERM_);
        return true;
      }
      VolumePlaces places(hp2);
      if (d::is_read_only_host_path(hp2)) { *out = Sys::fail(d::EROFS_); return true; }
      struct stat st;
      if (lstat(hp2, &st) == 0) { *out = Sys::fail(d::EEXIST_); return true; }
      // Only root keeps the source's owners; anyone else owns the copy.
      e = clone_tree(hp, hp2, (fl & 2) || proc::cred().euid != 0);
      ILOG(kLoad, "clonefile %s -> %s flags %#x: %d", hp, hp2, fl, e);
      *out = e ? Sys::fail(e) : Sys::ok();
      return true;
    }
    case B_rmdir:
      if ((e = path::resolve(gstr(a[0]), false, hp))) { *out = Sys::fail(e); return true; }
      if (sandbox::host_path_denied(hp, true)) { *out = Sys::fail(d::EPERM_); return true; }
      if (d::is_read_only_host_path(hp)) { *out = Sys::fail(d::EROFS_); return true; }
      if ((e = d::app_bundle_denies(hp, proc::cred().euid, proc::cred().egid, true))) { *out = Sys::fail(e); return true; }
      ILOG(kLoad, "rmdir %s by pid %d", hp, proc::self_pid());
      if (holds_fold_mount(hp)) {
        *out = Sys::fail(d::EBUSY_);
      } else {
        int r = rmdir(hp);
        if (r != 0 && errno == ENOTEMPTY && path::is_container_root(hp)) {
          path::reconcile_container_hardlinks(hp);
          r = rmdir(hp);
        }
        *out = host(r);
      }
      return true;
    case B_unlink: case B_unlinkat: {
      bool isat = n == B_unlinkat;
      const bool no_links = isat && (a[2] & d::AT_SYMLINK_NOFOLLOW_ANY_);
      if ((e = at(isat ? static_cast<int64_t>(a[0]) : d::AT_FDCWD_, a[isat ? 1 : 0], false, hp, nullptr, no_links))) {
        *out = Sys::fail(e);
        return true;
      }
      if (sandbox::host_path_denied(hp, true)) { *out = Sys::fail(d::EPERM_); return true; }
      if (d::is_read_only_host_path(hp)) { *out = Sys::fail(d::EROFS_); return true; }
      if ((e = d::app_bundle_denies(hp, proc::cred().euid, proc::cred().egid, true))) { *out = Sys::fail(e); return true; }
      bool rmd = isat && (a[2] & (d::AT_REMOVEDIR_ | d::AT_REMOVEDIR_DATALESS_));
      if (rmd) ILOG(kLoad, "rmdir %s by pid %d", hp, proc::self_pid());
      if (holds_fold_mount(hp)) { *out = Sys::fail(d::EBUSY_); return true; }
      if (rmd) {
        int r = rmdir(hp);
        if (r != 0 && errno == ENOTEMPTY && path::is_container_root(hp)) {
          path::reconcile_container_hardlinks(hp);
          r = rmdir(hp);
        }
        *out = host(r);
      } else {
        *out = unlink_file(hp);
      }
      // A directory is not unlinked: XNU says EPERM of it, where Linux says EISDIR.
      if (!rmd && out->err == d::EISDIR_) *out = Sys::fail(d::EPERM_);
      return true;
    }
    case B_rename: case B_renameat: case B_renameatx_np: {
      bool isat = n != B_rename;
      int64_t fd1 = isat ? static_cast<int64_t>(a[0]) : d::AT_FDCWD_, fd2 = isat ? static_cast<int64_t>(a[2]) : d::AT_FDCWD_;
      uint32_t fl = n == B_renameatx_np ? static_cast<uint32_t>(a[4]) : 0;
      // RENAME_NOFOLLOW_ANY 0x10, as FSOPT_NOFOLLOW_ANY answers above: the resolver stops at
      // the first link in the middle of either path.
      const bool no_links = (fl & 0x10) != 0;
      // A flag renameatx_np does not have is EINVAL before either path is looked at:
      // RENAME_SECLUDE 0x1, RENAME_SWAP 0x2, RENAME_EXCL 0x4, RENAME_NOFOLLOW_ANY 0x10 and
      // RENAME_RESOLVE_BENEATH 0x20 are all there are (0x8 is reserved, and refused).
      if (fl & ~0x37u) { *out = Sys::fail(d::EINVAL_); return true; }
      if ((e = at(fd1, a[isat ? 1 : 0], false, hp, nullptr, no_links)) ||
          (e = at(fd2, a[isat ? 3 : 1], false, hp2, nullptr, no_links))) { *out = Sys::fail(e); return true; }
      if (sandbox::host_path_denied(hp, true) || sandbox::host_path_denied(hp2, true)) {
        *out = Sys::fail(d::EPERM_);
        return true;
      }
      VolumePlaces places(hp, hp2);  // the destination's entry made; with RENAME_SWAP the source's too
      if (d::is_read_only_host_path(hp) || d::is_read_only_host_path(hp2)) { *out = Sys::fail(d::EROFS_); return true; }
      if ((e = d::app_bundle_denies_rename(hp, hp2, proc::cred().euid, proc::cred().egid))) { *out = Sys::fail(e); return true; }
      // RENAME_SWAP 0x2 / RENAME_EXCL 0x4 -> Linux RENAME_EXCHANGE / RENAME_NOREPLACE
      unsigned lf = (fl & 0x2 ? 2u : 0u) | (fl & 0x4 ? 1u : 0u);
      if (fl & ~(0x6u | 0x10u)) ILOG(kMissing, "renameatx_np flags %#x", fl);
      *out = rename_files(hp, hp2, lf);
      return true;
    }
    case B_symlink: case B_symlinkat: {
      uint64_t target = a[0], lp = n == B_symlink ? a[1] : a[2];
      int64_t fd = n == B_symlink ? d::AT_FDCWD_ : static_cast<int64_t>(a[1]);
      if ((e = at(fd, lp, false, hp))) { *out = Sys::fail(e); return true; }
      if (sandbox::host_path_denied(hp, true)) { *out = Sys::fail(d::EPERM_); return true; }
      VolumePlaces places(hp);
      if (d::is_read_only_host_path(hp)) { *out = Sys::fail(d::EROFS_); return true; }
      *out = host(symlink(gstr(target), hp));
      return true;
    }
    case B_link: case B_linkat: {
      bool isat = n == B_linkat;
      // link follows a last link of its first path; linkat only with AT_SYMLINK_FOLLOW, and
      // otherwise links the link itself (Linux's link does not follow it either).
      const uint32_t fl = isat ? static_cast<uint32_t>(a[4]) : 0;
      const bool follow = !isat || (fl & d::AT_SYMLINK_FOLLOW_);
      const bool no_links = fl & d::AT_SYMLINK_NOFOLLOW_ANY_;
      char gsrc[path::kMax] = {};
      if ((e = at(isat ? static_cast<int64_t>(a[0]) : d::AT_FDCWD_, a[isat ? 1 : 0], follow, hp, gsrc, no_links)) ||
          (e = at(isat ? static_cast<int64_t>(a[2]) : d::AT_FDCWD_, a[isat ? 3 : 1], false, hp2, nullptr, no_links))) {
        *out = Sys::fail(e);
        return true;
      }
      // Retain the requested source alias path (in its guest container) so cross-app
      // Data/Application -> Data/Application links stay refused even after AppGroup promotion.
      char fallback_src[path::kMax];
      snprintf(fallback_src, sizeof fallback_src, "%s", hp);
      // Where Android denied a hard link, link_fallback made aliases to one backing file
      // (WebKit cache blobs or container hard links). Such a link stands for the file the
      // hard link would have named, so the body is linked again, whatever AT_SYMLINK_FOLLOW says.
      char alias[path::kMax];
      if (!follow && path::blob_alias(hp, alias)) {
        snprintf(hp, sizeof hp, "%s", alias);
        snprintf(fallback_src, sizeof fallback_src, "%s", alias);
      } else if (!follow && path::hardlink_alias(hp, alias)) {
        snprintf(hp, sizeof hp, "%s", alias);
      } else if (follow && path::is_hardlink_backing(hp) && gsrc[0] == '/') {
        const size_t rlen = path::root_len();
        const bool root_slash = rlen == 1 && path::root()[0] == '/';
        int nlen = root_slash ? snprintf(fallback_src, sizeof fallback_src, "%s", gsrc)
                              : snprintf(fallback_src, sizeof fallback_src, "%s%s", path::root(), gsrc);
        if (nlen <= 0 || static_cast<size_t>(nlen) >= sizeof fallback_src)
          snprintf(fallback_src, sizeof fallback_src, "%s", hp);
      }
      if (sandbox::guest_path_denied(gsrc, true) || sandbox::host_path_denied(hp2, true)) {
        *out = Sys::fail(d::EPERM_);
        return true;
      }
      VolumePlaces places(hp2);
      if (d::is_read_only_host_path(hp2)) { *out = Sys::fail(d::EROFS_); return true; }
      if (d::is_read_only_host_path(hp)) { *out = Sys::fail(d::EXDEV_); return true; }
      if (crosses_fold_mount(hp, hp2)) { *out = Sys::fail(d::EXDEV_); return true; }
      if (!path::is_hardlink_backing(hp) && link(hp, hp2) == 0) *out = Sys::ok();
      else {
        e = path::link_fallback(fallback_src, hp2, path::is_hardlink_backing(hp) ? EACCES : errno);
        *out = e ? Sys::fail(d::err(e)) : Sys::ok();
      }
      return true;
    }
    case B_chmod_extended: {
      // (path, uid, gid, mode, xsecurity): -1 leaves an id or the mode alone; ACLs are
      // not kept.
      if ((e = at(d::AT_FDCWD_, a[0], true, hp, gpath))) { *out = Sys::fail(e); return true; }
      if (sandbox::guest_path_denied(gpath, true)) { *out = Sys::fail(d::EPERM_); return true; }
      if (d::is_read_only_host_path(hp)) { *out = Sys::fail(d::EROFS_); return true; }
      int r = 0;
      if (static_cast<int32_t>(a[3]) != -1) r = d::set_guest_mode(hp, -1, static_cast<uint32_t>(a[3]));
      *out = r ? Sys::fail(r) : Sys::ok();
      return true;
    }
    case B_chmod: case B_fchmodat: {
      bool isat = n == B_fchmodat;
      const uint32_t fl = isat ? static_cast<uint32_t>(a[3]) : 0;
      if (fl & ~d::AT_ATTR_FLAGS_) { *out = Sys::fail(d::EINVAL_); return true; }
      // A last link itself (AT_SYMLINK_NOFOLLOW, _ANY) is left as it is: its mode is not kept.
      // A name ending in a slash is the folder a last link names (path::names_directory).
      const bool as_dir = path::names_directory(gstr(a[isat ? 1 : 0]));
      const bool follow = as_dir || !(fl & (d::AT_SYMLINK_NOFOLLOW_ | d::AT_SYMLINK_NOFOLLOW_ANY_));
      const bool no_links = fl & d::AT_SYMLINK_NOFOLLOW_ANY_;
      if ((e = at(isat ? static_cast<int64_t>(a[0]) : d::AT_FDCWD_, a[isat ? 1 : 0], follow, hp, gpath, no_links))) {
        *out = Sys::fail(e);
        return true;
      }
      if (!follow) {
        char alias[path::kMax];
        if (path::hardlink_alias(hp, alias)) snprintf(hp, sizeof hp, "%s", alias);
      }
      struct stat dst;
      if (as_dir && stat(hp, &dst) == 0 && !S_ISDIR(dst.st_mode)) { *out = Sys::fail(d::ENOTDIR_); return true; }
      if (sandbox::guest_path_denied(gpath, true)) { *out = Sys::fail(d::EPERM_); return true; }
      int r = d::set_guest_mode(hp, -1, static_cast<uint32_t>(a[isat ? 2 : 1]), follow);
      *out = r ? Sys::fail(r) : Sys::ok();
      return true;
    }
    case B_fchmod: {
      int r = d::set_guest_mode(nullptr, static_cast<int>(a[0]), static_cast<uint32_t>(a[1]));
      *out = r ? Sys::fail(r) : Sys::ok();
      return true;
    }
    case B_fchmod_extended: {
      // (fd, uid, gid, mode, xsecurity): chmod_extended() on a descriptor.
      int r = fchmod_extended(static_cast<int>(a[0]), static_cast<uint32_t>(a[1]),
                              static_cast<uint32_t>(a[2]), static_cast<int32_t>(a[3]));
      *out = r ? Sys::fail(r) : Sys::ok();
      return true;
    }
    case B_chown: case B_lchown: case B_fchown: case B_fchownat: {
      // (path|fd, uid, gid) / fchownat(dirfd, path, uid, gid, flag); -1 keeps a value
      struct stat st;
      if (n == B_fchownat && (static_cast<uint32_t>(a[4]) & ~d::AT_ATTR_FLAGS_)) { *out = Sys::fail(d::EINVAL_); return true; }
      const bool no_links = n == B_fchownat && (a[4] & d::AT_SYMLINK_NOFOLLOW_ANY_);
      int fd = n == B_fchown ? static_cast<int>(a[0]) : -1;
      // A name ending in a slash is the folder a last link names (path::names_directory).
      const bool as_dir = fd < 0 && path::names_directory(gstr(a[n == B_fchownat ? 1 : 0]));
      bool follow = as_dir || (n != B_lchown &&
                               !(n == B_fchownat && (a[4] & (d::AT_SYMLINK_NOFOLLOW_ | d::AT_SYMLINK_NOFOLLOW_ANY_))));
      if (fd < 0) {
        e = n == B_fchownat ? at(static_cast<int64_t>(a[0]), a[1], follow, hp, gpath, no_links)
                            : path::resolve(gstr(a[0]), follow, hp, gpath);
        if (e) { *out = Sys::fail(e); return true; }
        if (!follow) {
          char alias[path::kMax];
          if (path::hardlink_alias(hp, alias)) snprintf(hp, sizeof hp, "%s", alias);
        }
        struct stat dst;
        if (as_dir && stat(hp, &dst) == 0 && !S_ISDIR(dst.st_mode)) { *out = Sys::fail(d::ENOTDIR_); return true; }
        if (sandbox::guest_path_denied(gpath, true)) { *out = Sys::fail(d::EPERM_); return true; }
      }
      int r = fd >= 0 ? fstat(fd, &st) : follow ? stat(hp, &st) : lstat(hp, &st);
      if (r != 0) { *out = Sys::fail(d::err(errno)); return true; }
      d::apply_guest_mode(st, fd >= 0 ? nullptr : hp, fd, follow);
      int k = n == B_fchownat ? 2 : 1;
      uint32_t uid = static_cast<uint32_t>(a[k]), gid = static_cast<uint32_t>(a[k + 1]);
      if (proc::cred().euid != 0 && ((uid != 0xffffffffu && uid != st.st_uid) || st.st_uid != proc::cred().euid)) {
        *out = Sys::fail(d::EPERM_);
        return true;
      }
      int err_own = d::set_owner(fd >= 0 ? nullptr : hp, fd, uid == 0xffffffffu ? st.st_uid : uid,
                                 gid == 0xffffffffu ? st.st_gid : gid, follow);
      *out = err_own ? Sys::fail(err_own) : Sys::ok();
      return true;
    }
    case B_chflags: case B_fchflags: case B_fsctl: case B_ffsctl: {
      const bool ctl = n == B_fsctl || n == B_ffsctl;
      const uint32_t req = static_cast<uint32_t>(a[1]);
      if (ctl && req != kCasBsdFlags) {
        if (apfs_fsctl(n == B_ffsctl ? static_cast<int>(a[0]) : -1, a[0], req, a[2], a[3], out)) return true;
        // Unhandled file-system private requests: no snapshot, sealed state or device status.
        uint32_t len = (req >> 16) & 0x1FFF;
        ILOG(kMissing, "%s request %#x ('%c' %u, %u bytes): zeroes", bsd_name(n), req,
             static_cast<char>((req >> 8) & 0xFF), req & 0xFF, len);
        static constexpr uint8_t kZeros[8192]{};
        if ((req & 0x40000000u) && a[2] && len && !copy_out(a[2], kZeros, len)) {
          *out = Sys::fail(d::EFAULT_);
          return true;
        }
        *out = Sys::ok();
        return true;
      }
      int held;
      if (n == B_fchflags || n == B_ffsctl) {
        held = hold_file(static_cast<int>(a[0]));
        if (held < 0) { *out = Sys::fail(d::EBADF_); return true; }
      } else {
        char name[kDarwinPathMax];
        if ((e = copy_in_path(a[0], name))) { *out = Sys::fail(e); return true; }
        const bool no_links = ctl && (a[3] & kFsoptNoFollowAny);
        const bool dir_only = name[0] && name[strlen(name) - 1] == '/';
        const bool follow = dir_only || !ctl || !(a[3] & (kFsoptNoFollow | kFsoptNoFollowAny));
        if ((e = path::resolve(name, follow, hp, gpath, nullptr, no_links))) { *out = Sys::fail(e); return true; }
        if (sandbox::guest_path_denied(gpath, true)) { *out = Sys::fail(d::EPERM_); return true; }
        held = open(hp, O_PATH | O_CLOEXEC | O_NOFOLLOW | (dir_only ? O_DIRECTORY : 0));
        if (held < 0) { *out = Sys::fail(d::err(errno)); return true; }
      }
      *out = change_flags(held, a[ctl ? 2 : 1], ctl);
      close(held);
      return true;
    }
    case B_utimes: case B_futimes: {
      struct timeval tv[2], *tp = nullptr;
      if (a[1]) {
        // Darwin struct timeval has 64-bit tv_sec and 32-bit tv_usec followed by 4 bytes of padding.
        struct { int64_t sec; int32_t usec; int32_t pad; } dtv[2];
        if (!copy_in(dtv, a[1], sizeof dtv)) { *out = Sys::fail(d::EFAULT_); return true; }
        tv[0] = {dtv[0].sec, dtv[0].usec};
        tv[1] = {dtv[1].sec, dtv[1].usec};
        tp = tv;
      }
      // A modification time before the creation time takes the creation time back with it
      // (darwin.h lower_guest_crtime). The file is held from the first look to the last
      // change, as setattrlist holds it, opened with O_PATH (hold_file) and changed through
      // its /proc/self/fd/N name.
      int held;
      if (n == B_futimes) {
        int fd = static_cast<int>(a[0]);
        if (d::is_read_only_fd(fd)) { *out = Sys::fail(d::EROFS_); return true; }
        held = hold_file(fd);
        if (held < 0) { *out = Sys::fail(d::EBADF_); return true; }
      } else {
        if ((e = path::resolve(gstr(a[0]), true, hp, gpath))) { *out = Sys::fail(e); return true; }
        if (sandbox::guest_path_denied(gpath, true)) { *out = Sys::fail(d::EPERM_); return true; }
        if (d::is_read_only_host_path(hp)) { *out = Sys::fail(d::EROFS_); return true; }
        held = open(hp, O_PATH | O_CLOEXEC);
        if (held < 0) { *out = Sys::fail(d::err(errno)); return true; }
      }
      char name[32];
      path::format_proc_self_fd(name, sizeof name, held);
      struct stat before;
      if (fstat(held, &before) != 0) {
        *out = Sys::fail(d::err(errno));
      } else {
        AttrHold attr_hold(before);
        fstat(held, &before);
        *out = host(utimes(name, tp));
        if (!out->err) d::lower_guest_crtime(name, -1, before.st_ctim);
      }
      close(held);
      return true;
    }
    case B_truncate:
      if ((e = path::resolve(gstr(a[0]), true, hp, gpath))) { *out = Sys::fail(e); return true; }
      if (sandbox::guest_path_denied(gpath, true)) { *out = Sys::fail(d::EPERM_); return true; }
      if (d::is_read_only_host_path(hp)) { *out = Sys::fail(d::EROFS_); return true; }
      *out = checked_truncate(hp, static_cast<off_t>(a[1]));
      return true;
    case B_ftruncate:
      if (d::is_read_only_fd(static_cast<int>(a[0]))) { *out = Sys::fail(d::EROFS_); return true; }
      if (is_log_file(static_cast<int>(a[0]))) {
        logf("ikernel: pid %d (%s) truncates the kernel log (fd %d): refused", proc::self_pid(), g_exe_path,
             static_cast<int>(a[0]));
        *out = Sys::ok();
        return true;
      }
      *out = host(ftruncate(static_cast<int>(a[0]), static_cast<off_t>(a[1])));
      return true;
    // Same strategy as F_FULLFSYNC / F_BARRIERFSYNC in do_fcntl: keep SQLite and app
    // installs from stalling on host block-device flushes during boot.
    // A descriptor that is no file's (a pipe, a socket) has nothing to write out: EINVAL.
    // fdatasync asks for less than fsync and is answered the same way.
    case B_fsync: case B_fsync_nocancel: case B_fdatasync: {
      struct stat st;
      if (fstat(static_cast<int>(a[0]), &st)) *out = Sys::fail(d::EBADF_);
      else if (S_ISSOCK(st.st_mode) || (S_ISFIFO(st.st_mode) && is_anonymous_pipe(static_cast<int>(a[0])))) *out = Sys::fail(d::EINVAL_);
      else *out = Sys::ok();
      return true;
    }
    case B_sync: *out = Sys::ok(); return true;
    case B_chdir:
      if ((e = path::resolve(gstr(a[0]), true, hp))) { *out = Sys::fail(e); return true; }
      if (sandbox::host_path_denied(hp, false)) { *out = Sys::fail(d::EPERM_); return true; }
      e = path::chdir(gstr(a[0]));
      if (!e) proc::set_cwd(path::process_cwd());
      *out = e ? Sys::fail(e) : Sys::ok();
      return true;
    case B_fchdir:
      e = path::chdir_fd(static_cast<int>(a[0]));
      if (!e) proc::set_cwd(path::process_cwd());
      *out = e ? Sys::fail(e) : Sys::ok();
      return true;
    // The calling thread's own working directory; fd -1 gives it the process's again.
    case B___pthread_chdir:
      if ((e = path::resolve(gstr(a[0]), true, hp))) { *out = Sys::fail(e); return true; }
      if (sandbox::host_path_denied(hp, false)) { *out = Sys::fail(d::EPERM_); return true; }
      *out = (e = path::chdir(gstr(a[0]), true)) ? Sys::fail(e) : Sys::ok();
      return true;
    case B___pthread_fchdir:
      if (static_cast<int>(a[0]) == -1) { path::thread_cwd_clear(); *out = Sys::ok(); return true; }
      *out = (e = path::chdir_fd(static_cast<int>(a[0]), true)) ? Sys::fail(e) : Sys::ok();
      return true;
    case B_pipe: {
      int fds[2];
      if (pipe(fds) != 0) { *out = Sys::fail(d::err(errno)); return true; }
      *out = Sys::ok(static_cast<uint64_t>(fds[0]), static_cast<uint64_t>(fds[1]));
      return true;
    }
    case B_pipe2: {
      // Darwin's pipe2(fildes, flags) passes flags in a[1] and returns the pair in x0/x1
      // just like pipe(2); libsystem_kernel stores them into fildes in user space.
      int flags = static_cast<int>(a[1]);
      if (flags & ~(d::O_NONBLOCK_ | d::O_CLOEXEC_ | d::O_CLOFORK_)) {
        *out = Sys::fail(d::EINVAL_);
        return true;
      }
      int lflags = ((flags & d::O_NONBLOCK_) ? O_NONBLOCK : 0) |
                   ((flags & d::O_CLOEXEC_) ? O_CLOEXEC : 0);
      int fds[2];
      if (guest_pipe2(fds, lflags) != 0) { *out = Sys::fail(d::err(errno)); return true; }
      *out = Sys::ok(static_cast<uint64_t>(fds[0]), static_cast<uint64_t>(fds[1]));
      return true;
    }
    case B_poll: case B_poll_nocancel: {
      // (struct pollfd*, nfds, timeout ms): the layout and the low event bits are Linux's.
      uint32_t nfds = static_cast<uint32_t>(a[1]);
      if (nfds > 4096) { *out = Sys::fail(d::EINVAL_); return true; }
      struct pollfd stack_fds[64];
      short stack_events[64];
      std::vector<struct pollfd> heap_fds;
      std::vector<short> heap_events;
      struct pollfd* fds = stack_fds;
      short* orig_events = stack_events;
      if (nfds > 64) {
        heap_fds.resize(nfds);
        heap_events.resize(nfds);
        fds = heap_fds.data();
        orig_events = heap_events.data();
      }
      const size_t bytes = static_cast<size_t>(nfds) * sizeof(struct pollfd);
      if (nfds > 0 && !copy_in(fds, a[0], bytes)) { *out = Sys::fail(d::EFAULT_); return true; }
      for (uint32_t i = 0; i < nfds; ++i) {
        orig_events[i] = fds[i].events;
        fds[i].events = static_cast<short>((fds[i].events & 0x3f) | ((fds[i].events & 0xc0) ? POLLIN : 0));
      }
      const int timeout = static_cast<int>(a[2]);
      int r;
      {
        threads::BlockingGuard bg(timeout != 0);
        r = poll(fds, nfds, timeout);
      }
      if (r < 0) { *out = Sys::fail(d::err(errno)); return true; }
      for (uint32_t i = 0; i < nfds; ++i) {
        short ev = fds[i].revents & 0x3f;
        if ((ev & POLLERR) && (orig_events[i] & (POLLIN | 0x40)) && icmp_poll_err_is_readable(fds[i].fd)) {
          ev = static_cast<short>((ev & ~POLLERR) | POLLIN);
        }
        if ((ev & POLLIN) && (orig_events[i] & 0x40)) ev |= 0x40;  // POLLRDNORM
        fds[i].events = orig_events[i];
        fds[i].revents = ev;
      }
      if (nfds > 0 && !copy_out(a[0], fds, bytes)) { *out = Sys::fail(d::EFAULT_); return true; }
      *out = Sys::ok(static_cast<uint64_t>(r));
      return true;
    }
    case B_select: case B_select_nocancel: case B_pselect: case B_pselect_nocancel: {
      // (nd, fd_set* in, ou, ex, timeout): timeval for select, timespec (and a signal
      // mask) for pselect. The sets are bit arrays in both systems.
      int nd = static_cast<int>(a[0]);
      if (nd < 0 || nd > 4096) { *out = Sys::fail(d::EINVAL_); return true; }
      bool ps = n == B_pselect || n == B_pselect_nocancel;
      const size_t set_bytes = nd > 0 ? (static_cast<size_t>(nd) + 31) / 32 * 4 : 0;
      uint8_t set_buf[3][512];
      uint8_t* sets[3] = {nullptr, nullptr, nullptr};
      if (set_bytes > 0) {
        for (int k = 0; k < 3; ++k) {
          if (a[1 + k]) {
            if (!copy_in(set_buf[k], a[1 + k], set_bytes)) { *out = Sys::fail(d::EFAULT_); return true; }
            sets[k] = set_buf[k];
          }
        }
      }
      int timeout = -1;
      if (a[4]) {
        int64_t sec;
        if (!copy_in(&sec, a[4], 8)) { *out = Sys::fail(d::EFAULT_); return true; }
        int64_t sub = 0;
        if (ps) {
          if (!copy_in(&sub, a[4] + 8, 8)) { *out = Sys::fail(d::EFAULT_); return true; }
        } else {
          int32_t us;
          if (!copy_in(&us, a[4] + 8, 4)) { *out = Sys::fail(d::EFAULT_); return true; }
          sub = int64_t{us} * 1000;
        }
        if (sec < 0 || sub < 0 || sub >= 1000000000ll) { *out = Sys::fail(d::EINVAL_); return true; }
        if (sec > INT32_MAX / 1000) {
          timeout = INT32_MAX;
        } else {
          int64_t ms = sec * 1000 + (sub + 999999) / 1000000;
          timeout = ms > INT32_MAX ? INT32_MAX : static_cast<int>(ms);
        }
      }
      static const short kEv[3] = {POLLIN, POLLOUT, POLLPRI};
      struct pollfd stack_fds[64];
      std::vector<struct pollfd> heap_fds;
      uint32_t nfds = 0;
      auto push_fd = [&](int fd, short ev) {
        if (nfds < 64 && heap_fds.empty()) {
          stack_fds[nfds++] = {fd, ev, 0};
        } else {
          if (heap_fds.empty()) heap_fds.assign(stack_fds, stack_fds + nfds);
          heap_fds.push_back({fd, ev, 0});
          ++nfds;
        }
      };
      for (int fd = 0; fd < nd; ++fd) {
        short ev = 0;
        for (int k = 0; k < 3; ++k)
          if (sets[k] && (sets[k][fd / 8] >> (fd % 8) & 1)) ev |= kEv[k];
        if (ev) push_fd(fd, ev);
      }
      struct pollfd* fds = heap_fds.empty() ? stack_fds : heap_fds.data();
      int r;
      if (ps && a[5]) {
        uint32_t mask;
        if (!copy_in(&mask, a[5], sizeof mask)) { *out = Sys::fail(d::EFAULT_); return true; }
        r = guest_masked_poll(c.th, mask, fds, nfds, timeout);
      } else {
        threads::BlockingGuard bg(timeout != 0);
        r = poll(fds, nfds, timeout);
      }
      if (r < 0) { *out = Sys::fail(d::err(errno)); return true; }
      for (uint32_t i = 0; i < nfds; ++i) {
        if (fds[i].revents & POLLNVAL) { *out = Sys::fail(d::EBADF_); return true; }
      }
      for (int k = 0; k < 3; ++k)
        if (sets[k]) memset(sets[k], 0, set_bytes);
      int ready = 0;
      for (uint32_t i = 0; i < nfds; ++i) {
        auto& f = fds[i];
        for (int k = 0; k < 3; ++k) {
          // An error or hangup makes the descriptor readable and writable, as select reports it.
          short hit = k == 2 ? POLLPRI : static_cast<short>(kEv[k] | POLLERR | POLLHUP);
          if (sets[k] && (f.events & kEv[k]) && (f.revents & hit)) {
            sets[k][f.fd / 8] |= static_cast<uint8_t>(1u << (f.fd % 8));
            ++ready;
          }
        }
      }
      for (int k = 0; k < 3; ++k) {
        if (sets[k] && !copy_out(a[1 + k], sets[k], set_bytes)) {
          *out = Sys::fail(d::EFAULT_);
          return true;
        }
      }
      *out = Sys::ok(static_cast<uint64_t>(ready));
      return true;
    }
    case B_flock: {
      // XNU reads the operation a bit at a time where Linux wants exactly one of them:
      // LOCK_UN wins over the locks, LOCK_EX over LOCK_SH, other bits are ignored, and an
      // operation that names none of the three is EBADF. Only a file can be locked: a pipe
      // or a socket is ENOTSUP. (A named pipe is left to the host, which locks it: open's
      // O_SHLOCK and O_EXLOCK take the same lock of one here.) The bits themselves are the
      // same on both.
      const int fd = static_cast<int>(a[0]), op = static_cast<int>(a[1]);
      const int lock = (op & LOCK_UN) ? LOCK_UN : (op & LOCK_EX) ? LOCK_EX : (op & LOCK_SH) ? LOCK_SH : 0;
      struct stat st;
      if (fstat(fd, &st)) { *out = Sys::fail(d::EBADF_); return true; }
      if (S_ISSOCK(st.st_mode) || (S_ISFIFO(st.st_mode) && is_anonymous_pipe(fd))) { *out = Sys::fail(d::ENOTSUP_); return true; }
      if (!lock) { *out = Sys::fail(d::EBADF_); return true; }
      threads::BlockingGuard bg(lock != LOCK_UN && !(op & LOCK_NB));
      *out = host(flock(fd, lock | (op & LOCK_NB)));
      return true;
    }
    case B_getdtablesize: *out = Sys::ok(1000); return true;
    // umask_extended(newmask, xsecurity): XNU sets the mask and does not look at xsecurity, so
    // not even a filesec of another magic fails it. mkfifo_extended(path, uid, gid, mode,
    // xsecurity): as mkdir_extended, the ACL is checked and not kept, uid and gid only audited.
    case B_umask: case B_umask_extended:
      *out = Sys::ok(umask(static_cast<mode_t>(a[0])));
      return true;
    case B_mkfifo: case B_mkfifo_extended: {
      if (n == B_mkfifo_extended && (e = copy_in_filesec(a[4]))) { *out = Sys::fail(e); return true; }
      if ((e = path::resolve(gstr(a[0]), false, hp))) { *out = Sys::fail(e); return true; }
      if (sandbox::host_path_denied(hp, true)) { *out = Sys::fail(d::EPERM_); return true; }
      VolumePlaces places(hp);
      if (d::is_read_only_host_path(hp)) { *out = Sys::fail(d::EROFS_); return true; }
      *out = host(mkfifo(hp, static_cast<mode_t>(a[n == B_mkfifo_extended ? 3 : 1])));
      return true;
    }
    case B_pathconf: case B_fpathconf: {
      struct stat st{};
      if (n == B_pathconf) {
        char raw[kDarwinPathMax];
        if ((e = copy_in_path(a[0], raw)) || (e = path::resolve(raw, true, hp, gpath))) {
          *out = Sys::fail(e);
          return true;
        }
        if (sandbox::guest_path_denied(gpath, false)) { *out = Sys::fail(d::EPERM_); return true; }
        if (stat(hp, &st)) {
          int error = errno;
          if (error != ENOENT || !synthetic_device(hp)) {
            *out = Sys::fail(d::err(error));
            return true;
          }
        }
      } else if (fstat(static_cast<int>(a[0]), &st)) {
        *out = Sys::fail(d::err(errno));
        return true;
      }
      // Darwin unistd.h selector order. APFS values observed with pathconf
      // on macOS. _PC_CASE_SENSITIVE (11) depends on the host directory.
      static constexpr int limits[] = {
          -1, 32767, -1, -1, 255, 1024, 512, 200112, 200112, -1,  // through _PC_VDISABLE
          255, 1, 1, 1, 0, 1, 1, 1, 56, 0,  // _PC_NAME_CHARS_MAX through _PC_PRIO_IO
          4096, 65536, 4096, 4096, 255, 0, 56, 4096,  // through _PC_MIN_HOLE_SIZE
      };
      unsigned name = static_cast<unsigned>(a[1]);
      // Pipes and sockets only have an atomic write limit (_PC_PIPE_BUF).
      if (name >= std::size(limits) || limits[name] < 0 ||
          (n == B_fpathconf && name != 6 &&
           (S_ISSOCK(st.st_mode) || (S_ISFIFO(st.st_mode) && is_anonymous_pipe(static_cast<int>(a[0]))))))
        *out = Sys::fail(d::EINVAL_);
      else if (name == 11 && folds_names(n == B_pathconf ? hp : nullptr,
                                          n == B_fpathconf ? static_cast<int>(a[0]) : -1, st))
        *out = Sys::ok(0);
      else
        *out = Sys::ok(static_cast<uint64_t>(limits[name]));
      return true;
    }
    case B_getattrlist: case B_getattrlistat: case B_fgetattrlist: {
      if (n == B_fgetattrlist) {
        if ((e = fd_guest_path(static_cast<int>(a[0]), gpath))) { *out = Sys::fail(e); return true; }
        path::resolve(gpath, true, hp);
        *out = do_getattrlist(hp, gpath, a[1], a[2], a[3], a[4], static_cast<int>(a[0]));
        return true;
      }
      bool isat = n == B_getattrlistat;
      uint64_t opts = isat ? a[5] : a[4];
      const char* gpth = gstr(a[isat ? 1 : 0]);
      if (!gpth) { *out = Sys::fail(d::EFAULT_); return true; }
      size_t len = strlen(gpth);
      // A path that ends in a slash names a directory: a link there must be followed (and
      // fails with ELOOP under "/.nofollow/" or FSOPT_NOFOLLOW_ANY).
      const bool dir_only = len > 0 && gpth[len - 1] == '/';
      const bool follow = dir_only || !(opts & (kFsoptNoFollow | kFsoptNoFollowAny));
      const bool no_links = (opts & kFsoptNoFollowAny) != 0;
      if ((e = at_path(isat ? static_cast<int64_t>(a[0]) : d::AT_FDCWD_, gpth, follow, hp,
                       gpath, no_links))) { *out = Sys::fail(e); return true; }
      if (!follow) {
        char alias[path::kMax];
        if (path::hardlink_alias(hp, alias)) snprintf(hp, sizeof hp, "%s", alias);
      }
      if (sandbox::guest_path_denied(gpath, false)) { *out = Sys::fail(d::EPERM_); return true; }
      *out = do_getattrlist(hp, gpath, a[isat ? 2 : 1], a[isat ? 3 : 2], a[isat ? 4 : 3], opts, -1, dir_only);
      return true;
    }
    case B_setattrlist: case B_setattrlistat: case B_fsetattrlist: {
      if (n == B_fsetattrlist) {
        int fd = static_cast<int>(a[0]);
        // The file as it is now, whatever becomes of the number meanwhile.
        int held = hold_file(fd);
        if (held < 0) { *out = Sys::fail(d::EBADF_); return true; }
        // Of a file: XNU refuses what is no vnode (a socket, a pipe, a kqueue) before it reads
        // the list. Those have no path on the host either: /proc names them "kind:[...]".
        char link[32], target[8];
        path::format_proc_self_fd(link, sizeof link, held);
        if (readlink(link, target, sizeof target) > 0 && target[0] != '/') *out = Sys::fail(d::EINVAL_);
        else if (d::is_read_only_fd(held)) *out = Sys::fail(d::EROFS_);
        else *out = do_setattrlist(held, a[1], a[2], a[3], a[4]);
        close(held);
        return true;
      }
      bool isat = n == B_setattrlistat;
      int64_t dirfd = isat ? static_cast<int64_t>(a[0]) : d::AT_FDCWD_;
      uint64_t opts = isat ? a[5] : a[4];
      if (opts & kFsoptRestrictedLookup) {
        ILOG(kMissing, "%s: lookup options %#llx are not kept", bsd_name(n),
             static_cast<unsigned long long>(opts & kFsoptRestrictedLookup));
        *out = Sys::fail(d::ENOTSUP_);
        return true;
      }
      char name[kDarwinPathMax];
      if ((e = copy_in_path(a[isat ? 1 : 0], name))) { *out = Sys::fail(e); return true; }
      // A path that ends in a slash names a directory: a link there is followed, and
      // anything else is ENOTDIR (the resolver drops the slash).
      size_t len = strlen(name);
      const bool dir_only = len > 0 && name[len - 1] == '/';
      bool follow = dir_only || !(opts & (kFsoptNoFollow | kFsoptNoFollowAny));
      // A relative path starts from a directory: a descriptor of anything else is ENOTDIR,
      // before ".." could make a sibling's name of the file's own.
      if (name[0] != '/' && static_cast<int32_t>(dirfd) != d::AT_FDCWD_) {
        struct stat ds;
        if (fstat(static_cast<int>(dirfd), &ds) != 0) { *out = Sys::fail(d::EBADF_); return true; }
        if (!S_ISDIR(ds.st_mode)) { *out = Sys::fail(d::ENOTDIR_); return true; }
      }
      // FSOPT_NOFOLLOW_ANY refuses a link anywhere in the path, not only in the last
      // component: the resolver answers ELOOP for one in the middle.
      const bool no_links = (opts & kFsoptNoFollowAny) != 0;
      if ((e = at_path(dirfd, name, follow, hp, gpath, no_links))) { *out = Sys::fail(e); return true; }
      if (!follow) {
        char alias[path::kMax];
        if (path::hardlink_alias(hp, alias)) snprintf(hp, sizeof hp, "%s", alias);
      }
      if (sandbox::guest_path_denied(gpath, true)) { *out = Sys::fail(d::EPERM_); return true; }
      if (d::is_read_only_host_path(hp)) { *out = Sys::fail(d::EROFS_); return true; }
      // The file itself, held from here to the last change (do_setattrlist).
      int held = open(hp, O_PATH | O_CLOEXEC | (follow ? 0 : O_NOFOLLOW) | (dir_only ? O_DIRECTORY : 0));
      if (held < 0) { *out = Sys::fail(d::err(errno)); return true; }
      *out = do_setattrlist(held, a[isat ? 2 : 1], a[isat ? 3 : 2], a[isat ? 4 : 3], opts);
      close(held);
      return true;
    }
    case B_shm_open: case B_shm_unlink: {
      // POSIX names share a boot directory, not a namespace, with private UDP
      // listeners and other kernel objects. Open and unlink use the same prefix.
      const char* nm = gstr(a[0]);
      if (!nm) { *out = Sys::fail(d::EFAULT_); return true; }
      if (!*nm) { *out = Sys::fail(d::EINVAL_); return true; }
      char safe[NAME_MAX + 1] = "shm-";
      size_t k = strlen(safe);
      for (const char* q = nm; *q; ++q) {
        if (k == sizeof safe - 1) { *out = Sys::fail(d::ENAMETOOLONG_); return true; }
        safe[k++] = *q == '/' ? '_' : *q;
      }
      safe[k] = 0;
      const char* hdir = path::shm_dir();
      int len = snprintf(hp, sizeof hp, "%s/%s", hdir, safe);
      if (len < 0 || static_cast<size_t>(len) >= sizeof hp) { *out = Sys::fail(d::ENAMETOOLONG_); return true; }
      mkdir(hdir, 0777);
      if (n == B_shm_unlink) { *out = host(unlink(hp)); return true; }
      *out = host(open(hp, d::open_flags_to_linux(static_cast<int>(a[1])) | O_CLOEXEC, static_cast<mode_t>(a[2])));
      return true;
    }
    case B_sem_open:
      *out = named_sem_open(gstr(a[0]), static_cast<int>(a[1]), static_cast<uint32_t>(a[3]));
      return true;
    case B_sem_unlink:
      *out = named_sem_unlink(gstr(a[0]));
      return true;
    case B_sem_close: *out = host(close_guest_slot(static_cast<int>(a[0]))); return true;
    case B_sem_wait: case B_sem_wait_nocancel: case B_sem_trywait: case B_sem_post: {
      void* m = mmap(nullptr, 4096, PROT_READ | PROT_WRITE, MAP_SHARED, static_cast<int>(a[0]), 0);
      if (m == MAP_FAILED) { *out = Sys::fail(d::EINVAL_); return true; }
      auto* w = static_cast<std::atomic<uint32_t>*>(m);
      if (n == B_sem_post) {
        sem::post(w);
        *out = Sys::ok();
      } else {
        int e = n == B_sem_trywait ? sem::trywait(w) : sem::wait(w);
        *out = e ? Sys::fail(e) : Sys::ok();
      }
      munmap(m, 4096);
      return true;
    }
    case B_getattrlistbulk: {
      // (dirfd, alist, buf, size, options): one packed record per entry, each starting
      // with its u32 length; the directory offset moves past the entries returned.
      int dfd = static_cast<int>(a[0]);
      char dir_guest[path::kMax], dir_host[path::kMax];
      if ((e = fd_guest_path(dfd, dir_guest, dir_host))) { *out = Sys::fail(e); return true; }
      if (sandbox::profile_vault_denied(nullptr, dfd)) { *out = Sys::fail(d::EPERM_); return true; }
      if (a[4] & 0x40) {  // FSOPT_LIST_SNAPSHOT (fs_snapshot_list): volumes here have none
        *out = Sys::ok(0);
        return true;
      }
      // XNU accepts bulk listings only with the required attributes and no volume
      // group; check the whole attrlist before reading entries, whose offset moves.
      uint32_t al[6];
      if (!copy_in(al, a[1], sizeof al)) {
        *out = Sys::fail(d::EFAULT_);
        return true;
      }
      if (a[3] && !vm::range_in_guest(a[2], a[3])) {
        *out = Sys::fail(d::EFAULT_);
        return true;
      }
      constexpr uint32_t kRequired = 0x1u /*ATTR_CMN_NAME*/ | 0x80000000u /*RETURNED_ATTRS*/;
      if (al[2] || (al[1] & kRequired) != kRequired || (al[5] & kForkValidMask)) {
        *out = Sys::fail(d::EINVAL_);
        return true;
      }
      const bool sealed = dir_host[0] != 0;
      if (!sealed && (e = path::resolve(dir_guest, true, dir_host))) { *out = Sys::fail(e); return true; }
      char ch[path::kMax], cg[path::kMax];
      BulkDirectory bulk{al, sealed ? dir_host : nullptr};
      const size_t hlen = strlen(dir_host);
      const size_t glen = (dir_guest[0] == '/' && dir_guest[1] == '\0') ? 0 : strlen(dir_guest);
      if (hlen + 1 < sizeof ch) {
        memcpy(ch, dir_host, hlen);
        ch[hlen] = '/';
      }
      if (glen + 1 < sizeof cg) {
        if (glen) memcpy(cg, dir_guest, glen);
        cg[glen] = '/';
      }
      const size_t hbase = hlen + 1, gbase = glen + 1;
      const bool hide_links_dir = path::is_container_root(dir_host);
      uint64_t used = 0, count = 0;
      uint8_t dbuf[4096];
      while (true) {
        off_t pos = lseek(dfd, 0, SEEK_CUR);
        long nb = syscall(SYS_getdents64, dfd, dbuf, sizeof dbuf);
        if (nb <= 0) break;
        bool full = false;
        for (long i = 0; i < nb;) {
          auto* de = reinterpret_cast<struct dirent64*>(dbuf + i);
          i += de->d_reclen;
          if (!strcmp(de->d_name, ".") || !strcmp(de->d_name, "..")) { pos = de->d_off; continue; }
          if (hide_links_dir && !strcmp(de->d_name, ".idroid-links")) { pos = de->d_off; continue; }
          const size_t bytes = strlen(de->d_name) + 1;
          if (hbase + bytes > sizeof ch || gbase + bytes > sizeof cg) {
            pos = de->d_off;  // Never use a truncated name to look up another entry.
            continue;
          }
          memcpy(ch + hbase, de->d_name, bytes);
          memcpy(cg + gbase, de->d_name, bytes);
          // Built aside: an entry is returned whole or not at all (getattrlist itself
          // truncates what does not fit, and a cut-off record would end the buffer).
          uint64_t left = a[3] - used;
          alignas(8) uint8_t rec[8192];
          Sys r = do_getattrlist(ch, cg, a[1], reinterpret_cast<uint64_t>(rec), sizeof rec - 8,
                                 kFsoptNoFollow | kFsoptCmnExtended | (a[4] & 0x8 /*FSOPT_PACK_INVAL_ATTRS*/), -1, false,
                                 &bulk);
          if (r.err) {
            // A failed document lookup must not silently hide a Mac file.
            // Return completed records first, then retry from this entry.
            if (d::g_macos_ssv && (al[1] & 0x100000) && r.err != d::ENOENT_) {
              lseek(dfd, pos, SEEK_SET);
              *out = count ? Sys::ok(count) : r;
              return true;
            }
            pos = de->d_off;
            continue;
          }
          uint32_t len = 0;
          memcpy(&len, rec, 4);
          // Records are 8-byte aligned and their length includes the padding (fts walks
          // them by length).
          uint64_t adv = (len + 7) & ~7ull;
          if (len < 4 || len > sizeof rec - 8) { pos = de->d_off; continue; }  // gone meanwhile
          if (adv > left) { full = true; break; }
          memset(rec + len, 0, adv - len);
          uint32_t l32 = static_cast<uint32_t>(adv);
          memcpy(rec, &l32, 4);
          if (adv > UINT64_MAX - used || a[2] > UINT64_MAX - used || !copy_out(a[2] + used, rec, adv)) {
            lseek(dfd, pos, SEEK_SET);
            *out = count ? Sys::ok(count) : Sys::fail(d::EFAULT_);
            return true;
          }
          used += adv;
          ++count;
          pos = de->d_off;
        }
        lseek(dfd, pos, SEEK_SET);
        if (full) break;
      }
      *out = Sys::ok(count);
      return true;
    }
    case B_getxattr: case B_fgetxattr: {
      // (path|fd, name, value, size, position, options)
      if (a[2] && a[3] && !vm::range_in_guest(a[2], a[3])) { *out = Sys::fail(d::EFAULT_); return true; }
      char nm[256];
      if ((e = xattr_name(gstr(a[1]), nm, sizeof nm))) { *out = Sys::fail(e); return true; }
      ssize_t r;
      if (n == B_fgetxattr) r = fgetxattr(static_cast<int>(a[0]), nm, gp<void>(a[2]), a[3]);
      else {
        if ((e = path::resolve(gstr(a[0]), !(a[5] & 1), hp, gpath))) { *out = Sys::fail(e); return true; }
        if (a[5] & 1) {
          char alias[path::kMax];
          if (path::hardlink_alias(hp, alias)) snprintf(hp, sizeof hp, "%s", alias);
        }
        if (sandbox::guest_path_denied(gpath, false)) { *out = Sys::fail(d::EPERM_); return true; }
        r = (a[5] & 1) ? lgetxattr(hp, nm, gp<void>(a[2]), a[3]) : getxattr(hp, nm, gp<void>(a[2]), a[3]);
      }
      if (r < 0 && (errno == ENODATA || errno == ENOTSUP || errno == EOPNOTSUPP)) { *out = Sys::fail(d::ENOATTR_); return true; }
      *out = host(r);
      return true;
    }
    case B_setxattr: case B_fsetxattr: {
      if (a[2] && a[3] && !vm::range_in_guest(a[2], a[3])) { *out = Sys::fail(d::EFAULT_); return true; }
      char nm[256];
      if ((e = xattr_name(gstr(a[1]), nm, sizeof nm))) { *out = Sys::fail(e); return true; }
      // decmpfs's attribute, as on a file system without it (XNU: ENOTSUP): nothing here
      // decompresses a read. AppleFSCompression writes it first, before it truncates the file
      // and sets UF_COMPRESSED, so a refusal here leaves the file whole (pkgbuild's BOM).
      if (!strcmp(gstr(a[1]), "com.apple.decmpfs")) { *out = Sys::fail(d::ENOTSUP_); return true; }
      // Darwin sys/xattr.h: CREATE and REPLACE are 2 and 4. Let the
      // host check existence in the same operation that writes the value.
      if ((a[5] & 6) == 6) { *out = Sys::fail(d::EINVAL_); return true; }
      int flags = (a[5] & 2) ? XATTR_CREATE : (a[5] & 4) ? XATTR_REPLACE : 0;
      int r;
      if (n == B_fsetxattr) {
        if (d::is_read_only_fd(static_cast<int>(a[0]))) { *out = Sys::fail(d::EROFS_); return true; }
        r = fsetxattr(static_cast<int>(a[0]), nm, gp<void>(a[2]), a[3], flags);
      } else {
        if ((e = path::resolve(gstr(a[0]), !(a[5] & 1), hp, gpath))) { *out = Sys::fail(e); return true; }
        if (a[5] & 1) {
          char alias[path::kMax];
          if (path::hardlink_alias(hp, alias)) snprintf(hp, sizeof hp, "%s", alias);
        }
        if (sandbox::guest_path_denied(gpath, true)) { *out = Sys::fail(d::EPERM_); return true; }
        if (d::is_read_only_host_path(hp)) { *out = Sys::fail(d::EROFS_); return true; }
        r = (a[5] & 1) ? lsetxattr(hp, nm, gp<void>(a[2]), a[3], flags)
                       : setxattr(hp, nm, gp<void>(a[2]), a[3], flags);
      }
      if (r < 0 && errno == ENODATA) *out = Sys::fail(d::ENOATTR_);
      else if (r < 0 && !flags && (errno == ENOTSUP || errno == EOPNOTSUPP)) *out = Sys::ok();
      else *out = host(r);
      return true;
    }
    case B_removexattr: case B_fremovexattr: {
      char nm[256];
      if ((e = xattr_name(gstr(a[1]), nm, sizeof nm))) { *out = Sys::fail(e); return true; }
      int r;
      if (n == B_fremovexattr) {
        if (d::is_read_only_fd(static_cast<int>(a[0]))) { *out = Sys::fail(d::EROFS_); return true; }
        r = fremovexattr(static_cast<int>(a[0]), nm);
      } else {
        // (path, name, options): XATTR_NOFOLLOW 0x1 asks for the link itself.
        if ((e = path::resolve(gstr(a[0]), !(a[2] & 1), hp, gpath))) { *out = Sys::fail(e); return true; }
        if (a[2] & 1) {
          char alias[path::kMax];
          if (path::hardlink_alias(hp, alias)) snprintf(hp, sizeof hp, "%s", alias);
        }
        if (sandbox::guest_path_denied(gpath, true)) { *out = Sys::fail(d::EPERM_); return true; }
        if (d::is_read_only_host_path(hp)) { *out = Sys::fail(d::EROFS_); return true; }
        r = (a[2] & 1) ? lremovexattr(hp, nm) : removexattr(hp, nm);
      }
      if (r < 0 && (errno == ENODATA || errno == ENOTSUP || errno == EOPNOTSUPP)) { *out = Sys::fail(d::ENOATTR_); return true; }
      // Linux keeps user.* attributes off symbolic links: removing one from a link fails with
      // EPERM, or with EBADF through the O_PATH descriptor O_SYMLINK opens a link with. ikernel
      // can put none there, so there is none to remove, which XNU answers with ENOATTR (Squirrel's
      // ShipIt clears the quarantine attribute from every item of an update, links included, and
      // gives up on the install at any other answer).
      if (r < 0 && (n == B_fremovexattr ? errno == EBADF : (errno == EPERM && (a[2] & 1)))) {
        int saved = errno;
        struct stat st;
        int s = n == B_fremovexattr ? fstat(static_cast<int>(a[0]), &st) : lstat(hp, &st);
        if (s == 0 && S_ISLNK(st.st_mode)) { *out = Sys::fail(d::ENOATTR_); return true; }
        errno = saved;
      }
      *out = host(r);
      return true;
    }
    case B_listxattr: case B_flistxattr: {
      // Darwin sys/xattr.h: XATTR_NOFOLLOW, XATTR_NOFOLLOW_ANY and
      // XATTR_RESOLVE_BENEATH. As for getattrlist, don't weaken a restricted lookup.
      bool no_links = a[3] & 0x40;
      bool follow = !no_links && !(a[3] & 1);
      if (n == B_listxattr && (a[3] & 0x80)) { *out = Sys::fail(d::ENOTSUP_); return true; }
      if (n == B_listxattr) {
        char raw[kDarwinPathMax];
        if ((e = copy_in_path(a[0], raw)) ||
            (e = path::resolve(raw, follow, hp, gpath, nullptr, no_links))) {
          *out = Sys::fail(e);
          return true;
        }
        if (!follow) {
          char alias[path::kMax];
          if (path::hardlink_alias(hp, alias)) snprintf(hp, sizeof hp, "%s", alias);
        }
        if (sandbox::guest_path_denied(gpath, false)) {
          *out = Sys::fail(d::EPERM_);
          return true;
        }
      }
      auto list = [&](char* buf, size_t size) {
        if (n == B_flistxattr) {
          int fd = static_cast<int>(a[0]);
          ssize_t result = flistxattr(fd, buf, size);
          if (result >= 0 || errno != EBADF) return result;
          // O_SYMLINK uses O_PATH. Follow the proc magic link directly
          // to the held inode, never resolve the original pathname.
          int flags = fcntl(fd, F_GETFL);
          if (flags < 0 || !(flags & O_PATH)) return result;
          char proc[64];
          path::format_proc_self_fd(proc, sizeof proc, fd);
          return listxattr(proc, buf, size);
        }
        return follow ? listxattr(hp, buf, size) : llistxattr(hp, buf, size);
      };
      // Fetch the host list even for size queries: only guest attributes
      // count. Retry at the Linux list limit if the common case doesn't fit.
      char small[512];
      char* names = small;
      std::vector<char> large;
      ssize_t bytes = list(names, sizeof small);
      if (bytes < 0 && errno == ERANGE) {
        large.resize(65536);
        names = large.data();
        bytes = list(names, large.size());
      }
      if (bytes < 0) { *out = Sys::fail(d::err(errno)); return true; }
      size_t used = 0;
      for (char* cur = names; cur < names + bytes;) {
        size_t len = strlen(cur) + 1;
        // Match the clone path: omit host namespaces and private iDroid metadata.
        if (!strncmp(cur, "user.", 5) && strncmp(cur, "user.idroid.", 12)) {
          memmove(names + used, cur + 5, len - 5);
          used += len - 5;
        }
        cur += len;
      }
      if (a[1] && a[2] && used > a[2]) *out = Sys::fail(d::ERANGE_);
      else if (a[1] && a[2] && used && !copy_out(a[1], names, used)) *out = Sys::fail(d::EFAULT_);
      else *out = Sys::ok(used);
      return true;
    }
    case B_setsid: *out = proc::setsid(); return true;
    case B_getsid: *out = proc::getsid(static_cast<int32_t>(a[0])); return true;
    case B_setpgid: *out = proc::setpgid(static_cast<int32_t>(a[0]), static_cast<int32_t>(a[1])); return true;
    case B_getpgid: *out = proc::getpgid(static_cast<int32_t>(a[0])); return true;
    case B_getpgrp: *out = proc::getpgid(0); return true;
    case B_setuid: case B_seteuid: case B_setgid: case B_setegid:
    case B_setreuid: case B_setregid: {
      // XNU's rules (cred.h): the superuser sets any id (setuid/setgid set all three);
      // another process only moves between the ids it has, and setreuid/setregid make the
      // saved id the new effective one when neither id asked for is it.
      proc::Cred cr;
      bool gid = n == B_setgid || n == B_setegid || n == B_setregid;
      cred::Which which = cred::kSet;
      if (n == B_seteuid || n == B_setegid) which = cred::kSetEffective;
      else if (n == B_setreuid || n == B_setregid) which = cred::kSetBoth;
      if (!proc::set_ids(gid, which, static_cast<uint32_t>(a[0]), static_cast<uint32_t>(a[1]), &cr)) {
        *out = Sys::fail(d::EPERM_);
        return true;
      }
      ILOG(kTrap, "  cred uid %u/%u/%u gid %u/%u/%u", cr.ruid, cr.euid, cr.svuid, cr.rgid, cr.egid, cr.svgid);
      *out = Sys::ok();
      return true;
    }
    case B_settid: case B_settid_with_pid: {
      // pthread_setugid_np: the calling thread acts as another user until it goes back
      // (installd works as _installd this way). settid_with_pid takes the ids of a process.
      uint32_t uid = static_cast<uint32_t>(a[0]), gid = static_cast<uint32_t>(a[1]);
      if (n == B_settid_with_pid) {
        proc::Cred other;
        if (!a[1]) uid = gid = proc::kAuthIdNone;
        else if (!proc::cred_of_pid(static_cast<int32_t>(a[0]), &other)) { *out = Sys::fail(d::ESRCH_); return true; }
        else uid = other.euid, gid = other.egid;
      }
      int e = proc::assume_identity(uid, gid);
      ILOG(kTrap, "  thread cred uid %u gid %u: %d", proc::cred().euid, proc::cred().egid, e);
      *out = e ? Sys::fail(e) : Sys::ok();
      return true;
    }
    case B_setgroups: case B_initgroups: {
      // (ngroups, gidset[, gmuid]): root's, as XNU's; anyone else's is answered and kept out,
      // as before. At most 16 (NGROUPS), each kept once.
      const uint32_t n = static_cast<uint32_t>(a[0]);
      if (n > 16) { *out = Sys::fail(d::EINVAL_); return true; }
      uint32_t g[16] = {};
      if (n && !copy_in(g, a[1], n * 4)) { *out = Sys::fail(d::EFAULT_); return true; }
      if (proc::cred().euid == 0) proc::set_groups(g, n);
      *out = Sys::ok();
      return true;
    }
    case B_setlogin:
      *out = Sys::ok();
      return true;
    case B_getgroups: {
      // (gidsetsize, gidset): proc::group_list, the groups membership counts; with a size of
      // 0, only how many.
      uint32_t g[16];
      const uint32_t n = proc::group_list(proc::cred(), g);
      if (a[0] == 0) { *out = Sys::ok(n); return true; }
      if (a[0] < n) { *out = Sys::fail(d::EINVAL_); return true; }
      if (!copy_out(a[1], g, n * 4)) { *out = Sys::fail(d::EFAULT_); return true; }
      *out = Sys::ok(n);
      return true;
    }
    case B_getlogin:
      if (a[0] && a[1] >= 5 && !copy_out(a[0], "root", 5)) { *out = Sys::fail(d::EFAULT_); return true; }
      *out = Sys::ok();
      return true;
    case B_getpriority:
      *out = a[0] == 6 ? proc::get_darwin_role(static_cast<int32_t>(a[1])) : Sys::ok(0);
      return true;
    case B_setpriority:
      // (PRIO_DARWIN_THREAD, 0, PRIO_DARWIN_BG or 0): the calling thread's background state,
      // as the host's niceness (threads.h). Anything else is accepted and does nothing.
      if (a[0] == 6) {  // PRIO_DARWIN_ROLE
        *out = proc::set_darwin_role(static_cast<int32_t>(a[1]), static_cast<int32_t>(a[2]));
        return true;
      }
      if (a[0] == 3 && a[1] == 0) threads::qos_nice_background(a[2] & 0x1000);
      *out = Sys::ok();
      return true;
    case B_mount: case B_unmount: case B_fmount: case B_funmount:
      // unmount(2) of an attached disk image's volume (Finder's eject, umount, diskutil):
      // it goes, and its files with it (kernel/diskimage.cpp).
      if (n == B_unmount && unmount_attached(gstr(a[0]), a[1], out)) return true;
      // diskarbitrationd's automount of the internal disk's other APFS volumes (VM, Recovery,
      // Update, xART...) under /Volumes: nothing would be there but an empty folder in Finder.
      if (n == B_mount && d::g_macos_ssv && !strncmp(gstr(a[1]), "/Volumes/", 9)) {
        ILOG(kMissing, "mount %s %s: refused", gstr(a[0]), gstr(a[1]));
        *out = Sys::fail(d::EPERM_);
        return true;
      }
      if (n == B_mount || n == B_unmount)
        ILOG(kMissing, "%s %s: pretended", bsd_name(n), n == B_mount ? gstr(a[1]) : gstr(a[0]));
      else
        ILOG(kMissing, "%s fd %lld: pretended", bsd_name(n), (long long)a[n == B_fmount ? 1 : 0]);
      *out = Sys::ok();
      return true;
    default:
      return false;
  }
}

// APFS fsctl ('J' group) requests used by iOS spaceattributiond during
// Settings > General > iPhone Storage sizing.
// Interface provenance (CONTRIBUTING.md):
// - Volume role values (0x0001 System, 0x0010 Preboot, 0x0040 Data, 0x0140 Hardware)
//   match public APFS role flags (see also tools/fwprep/registry.go roleValues and
//   kernel/iokit.cpp AppleAPFSContainer selector 9).
// - Request numbers (0x40024a6c GET_VOLUME_ROLE, 0xc1104a71 DIR_STATS_OP, and the
//   unsupported APFS requests below) and the 272-byte DIR_STATS_OP op/response field
//   offsets (+0x00 op, +0x08 flags, +0x10 attributes, +0x20 inode key, +0x38 count,
//   +0x40 physical size, +0x48 clone size, +0x50 purgeable size) were established from
//   guest fsctl/ffsctl calls observed while running spaceattributiond.
bool apfs_fsctl(int fd, uint64_t path_addr, uint32_t req, uint64_t data, uint64_t options, Sys* out) {
  char hp[path::kMax], gpath[path::kMax];
  int e = 0;
  if (req == 0x40024a6cu /*APFSIOC_GET_VOLUME_ROLE*/) {
    if (fd < 0) {
      char name[kDarwinPathMax];
      if ((e = copy_in_path(path_addr, name))) { *out = Sys::fail(e); return true; }
      const bool no_links = (options & kFsoptNoFollowAny) != 0;
      const bool follow = !(options & (kFsoptNoFollow | kFsoptNoFollowAny));
      if ((e = path::resolve(name, follow, hp, gpath, nullptr, no_links))) { *out = Sys::fail(e); return true; }
      if (sandbox::guest_path_denied(gpath, false)) { *out = Sys::fail(d::EPERM_); return true; }
    } else {
      if ((e = fd_guest_path(fd, gpath))) { *out = Sys::fail(e); return true; }
    }
    const Mount& m = mount_of(gpath);
    uint16_t role = 0;
    if (strcmp(m.on, "/") == 0) role = 0x0001;  // APFS_VOL_ROLE_SYSTEM
    else if (strcmp(m.on, "/private/var") == 0 || strcmp(m.on, "/System/Volumes/Data") == 0)
      role = 0x0040;  // APFS_VOL_ROLE_DATA
    else if (strcmp(m.on, "/private/preboot") == 0 || strcmp(m.on, "/System/Volumes/Preboot") == 0)
      role = 0x0010;  // APFS_VOL_ROLE_PREBOOT
    else if (strcmp(m.on, "/private/var/hardware") == 0 || strcmp(m.on, "/System/Volumes/Hardware") == 0)
      role = 0x0140;  // APFS_VOL_ROLE_HARDWARE
    if (data && !copy_out(data, &role, sizeof role)) { *out = Sys::fail(d::EFAULT_); return true; }
    *out = Sys::ok();
    return true;
  }
  if (req == 0xc1104a71u /*APFSIOC_DIR_STATS_OP*/) {
    // op 3 queries/enables per-directory stats for the target path or descriptor;
    // other ops (e.g., op 1 origin-id lookup) are unsupported.
    if (!data) { *out = Sys::fail(d::EINVAL_); return true; }
    uint8_t resp[272];
    if (!copy_in(resp, data, sizeof resp)) { *out = Sys::fail(d::EFAULT_); return true; }
    uint32_t op = 0;
    memcpy(&op, resp, 4);
    if (op != 3) { *out = Sys::fail(d::ENOTSUP_); return true; }
    int root_fd = -1;
    if (fd < 0) {
      char name[kDarwinPathMax];
      if ((e = copy_in_path(path_addr, name))) { *out = Sys::fail(e); return true; }
      const bool no_links = (options & kFsoptNoFollowAny) != 0;
      const bool follow = !(options & (kFsoptNoFollow | kFsoptNoFollowAny));
      if ((e = path::resolve(name, follow, hp, gpath, nullptr, no_links))) { *out = Sys::fail(e); return true; }
      if (sandbox::guest_path_denied(gpath, false)) { *out = Sys::fail(d::EPERM_); return true; }
      root_fd = open(hp, O_RDONLY | O_DIRECTORY | O_CLOEXEC | (follow ? 0 : O_NOFOLLOW));
      if (root_fd < 0) { *out = Sys::fail(d::err(errno)); return true; }
    } else {
      // Open "." relative to the caller's descriptor so we keep its inode identity
      // and obtain an independent directory stream without pathname round-trips.
      root_fd = openat(fd, ".", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
      if (root_fd < 0) { *out = Sys::fail(d::err(errno)); return true; }
    }
    struct stat root_st{};
    if (fstat(root_fd, &root_st) != 0) {
      int err = d::err(errno);
      close(root_fd);
      *out = Sys::fail(err);
      return true;
    }
    uint64_t count = 0;
    bool incomplete = false;
    uint64_t bytes = dir_tree_size_fd(root_fd, &count, &incomplete);
    // Bit 2: SAF mode; bit 4: possibly inconsistent when traversal could not read all entries.
    uint64_t flags = 0x4ull | (incomplete ? 0x10ull : 0ull);
    uint32_t attrs = 0xbu;     // counts clones & purgeables (0x1 | 0x2 | 0x8)
    uint64_t key = static_cast<uint64_t>(root_st.st_ino);
    uint64_t zero = 0;
    memcpy(resp + 0x08, &flags, 8);
    memcpy(resp + 0x10, &attrs, 4);
    memcpy(resp + 0x20, &key, 8);
    memcpy(resp + 0x38, &count, 8);
    memcpy(resp + 0x40, &bytes, 8);
    memcpy(resp + 0x48, &zero, 8);
    memcpy(resp + 0x50, &zero, 8);
    if (!copy_out(data, resp, sizeof resp)) { *out = Sys::fail(d::EFAULT_); return true; }
    *out = Sys::ok();
    return true;
  }
  if (req == 0xc0684a87u /*APFSIOC_CLONEGROUP_ITERATE*/ ||
      req == 0xc0f84a7eu /*APFSIOC_SPEC_TELEM_OP*/ ||
      req == 0xc0044a75u /*APFSIOC_VOL_ATTRIBUTION_TAG*/ ||
      req == 0xc0184a76u /*APFSIOC_LIST_ATTRIBUTION_TAGS*/) {
    *out = Sys::fail(d::ENOTSUP_);
    return true;
  }
  return false;
}

Sys getattrlist_path(const char* guest_path, uint64_t alist, uint64_t buf, size_t size, uint64_t options) {
  char hp[path::kMax], gpath[path::kMax];
  const bool no_links = (options & kFsoptNoFollowAny) != 0;
  const bool dir_only = guest_path[0] && guest_path[strlen(guest_path) - 1] == '/';
  const bool follow = dir_only || !(options & (kFsoptNoFollow | kFsoptNoFollowAny));
  if (int e = path::resolve(guest_path, follow, hp, gpath, nullptr, no_links)) return Sys::fail(e);
  return do_getattrlist(hp, gpath, alist, buf, size, options, -1, dir_only);
}

}  // namespace idroid::trap
