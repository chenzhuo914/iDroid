// SPDX-License-Identifier: GPL-3.0-or-later

// getdirentries64: Linux getdents64 entries repacked as Darwin's struct dirent (8-byte
// records, 64-bit inode), and the directory offset bookkeeping of XNU's
// getdirentries_common.
#include "bsd_fd.h"

#include <dirent.h>
#include <fcntl.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>

#include <cerrno>
#include <cstring>

#include "darwin.h"
#include "path.h"

namespace idroid::bsd_fd {
namespace d = idroid::darwin;

bool listed_at(const uint8_t* block, size_t used, size_t* at, Listed* out) {
  // Darwin's record: d_ino, d_seekoff, d_reclen, d_namlen, d_type, d_name, 8-aligned.
  if (*at > used || used - *at < 21) return false;
  uint16_t reclen, namlen;
  memcpy(&reclen, block + *at + 16, 2);
  memcpy(&namlen, block + *at + 18, 2);
  // The name is terminated inside the record: 21 bytes of header, then the name and its NUL,
  // rounded up to eight. A record shorter than that is not one this module wrote.
  if (reclen < 22 || reclen > used - *at || reclen < 22 + namlen) return false;
  memcpy(&out->ino, block + *at, 8);
  out->namlen = namlen;
  out->name = reinterpret_cast<const char*>(block + *at + 21);
  *at += reclen;
  return true;
}

bool listed_is_dot(const Listed& e) {
  return (e.namlen == 1 && e.name[0] == '.') || (e.namlen == 2 && e.name[0] == '.' && e.name[1] == '.');
}

int64_t getdirentries64(int fd, uint8_t* out, size_t cap, int64_t* base, int* err) {
  // Where the block starts: XNU's getdirentries_common returns loff, the offset before
  // the read, in basep (getdirentries(2): "the position of the block read").
  off_t start = lseek(fd, 0, SEEK_CUR);
  if (start < 0) {
    *err = d::err(errno);
    return -1;
  }
  char buf[8192];
  size_t used = 0;
  char dir_host[path::kMax];
  bool have_dir = false, dir_in_container = false, dir_is_container_root = false;
  size_t dir_len = 0;
  auto ensure_dir = [&]() {
    if (have_dir) return;
    have_dir = true;
    char proc[64];
    path::format_proc_self_fd(proc, sizeof proc, fd);
    ssize_t dn = readlink(proc, dir_host, sizeof dir_host - 1);
    if (dn <= 0) return;
    dir_host[dn] = '\0';
    dir_len = static_cast<size_t>(dn);
    dir_in_container = path::in_container(dir_host);
    dir_is_container_root = path::is_container_root(dir_host);
  };
  while (true) {
    off_t pos = lseek(fd, 0, SEEK_CUR);
    long n = syscall(SYS_getdents64, fd, buf, sizeof buf < cap ? sizeof buf : cap);
    if (n < 0) {
      *err = d::err(errno);
      return -1;
    }
    if (n == 0) break;
    long i = 0;
    bool full = false;
    while (i < n) {
      if (n - i < 20) {
        *err = d::EIO_;
        return -1;
      }
      auto* e = reinterpret_cast<struct dirent64*>(buf + i);
      if (e->d_reclen < 20 || e->d_reclen > n - i) {
        *err = d::EIO_;
        return -1;
      }
      const size_t name_cap = static_cast<size_t>(e->d_reclen - 19);
      size_t namlen = strnlen(e->d_name, name_cap);
      if (namlen >= name_cap) {
        *err = d::EIO_;
        return -1;
      }
      if ((e->d_type == DT_DIR || e->d_type == DT_UNKNOWN) && namlen == 13 &&
          memcmp(e->d_name, ".idroid-links", 13) == 0) {
        ensure_dir();
        if (dir_is_container_root) {
          pos = e->d_off;
          i += e->d_reclen;
          continue;
        }
      }
      // Darwin's record: d_ino, d_seekoff, d_reclen, d_namlen, d_type, d_name, 8-aligned.
      size_t rec = (8 + 8 + 2 + 2 + 1 + namlen + 1 + 7) & ~size_t{7};
      if (rec > cap - used) {
        lseek(fd, pos, SEEK_SET);  // resume at this entry next time
        full = true;
        break;
      }
      uint64_t ino = e->d_ino, seek = static_cast<uint64_t>(e->d_off);
      uint8_t dtype = e->d_type;
      if (dtype == DT_LNK || dtype == DT_UNKNOWN) {
        ensure_dir();
        if (dir_in_container && dir_len + 1 + namlen + 1 <= path::kMax) {
          char entry[path::kMax], body[path::kMax];
          memcpy(entry, dir_host, dir_len);
          entry[dir_len] = '/';
          memcpy(entry + dir_len + 1, e->d_name, namlen + 1);
          struct stat bst;
          if (path::hardlink_alias(entry, body) && lstat(body, &bst) == 0) {
            ino = bst.st_ino;
            dtype = DT_REG;
          }
        }
      }
      uint8_t* r = out + used;
      uint16_t reclen = static_cast<uint16_t>(rec), nl = static_cast<uint16_t>(namlen);
      memcpy(r, &ino, 8);
      memcpy(r + 8, &seek, 8);
      memcpy(r + 16, &reclen, 2);
      memcpy(r + 18, &nl, 2);
      r[20] = dtype;
      memcpy(r + 21, e->d_name, namlen + 1);
      if (rec > 21 + namlen + 1) memset(r + 21 + namlen + 1, 0, rec - (21 + namlen + 1));
      used += rec;
      pos = e->d_off;
      i += e->d_reclen;
    }
    if (full && used == 0) {
      *err = d::EINVAL_;
      return -1;
    }
    if (full || used) {
      if (!full) lseek(fd, pos, SEEK_SET);
      break;
    }
  }
  if (base) *base = start;
  return static_cast<int64_t>(used);
}

}  // namespace idroid::bsd_fd
