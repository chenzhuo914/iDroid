// SPDX-License-Identifier: GPL-3.0-or-later

package main

import (
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"
)

// After an unexpected reboot or kernel panic during an earlier boot (#1200, #2492),
// host filesystems can leave containermanagerd's SQLite database (references.sqlite3)
// with its allocated size intact but every byte zeroed. SQLite rejects a non-empty
// all-zero file with SQLITE_NOTADB (err = 26), causing containermanagerd to abort in
// an infinite loop on every subsequent boot.
//
// quarantineZeroedContainerDBs (`fwprep job`, before every boot) checks only
// MobileContainerManager's database directories and moves strictly zero-filled,
// non-empty SQLite files (along with any sibling -wal/-shm/-journal sidecars) aside
// as .corrupt (or .corrupt.2, ...) so containermanagerd can initialize a fresh
// database on boot. Valid databases, 0-byte files, symlinks, and non-zero damaged
// files are left untouched.
var containerManagerDBDirs = []string{
	"private/var/mobile/Library/MobileContainerManager",
	"private/var/containers/Library/MobileContainerManager",
	"private/var/root/Library/MobileContainerManager",
	"private/var/db/MobileContainerManager",
}

var sqliteSidecarSuffixes = []string{"-wal", "-shm", "-journal"}

func isSQLiteDBName(name string) bool {
	return strings.HasSuffix(name, ".sqlite3") ||
		strings.HasSuffix(name, ".sqlite") ||
		strings.HasSuffix(name, ".db")
}

func isZeroFilledRegularFile(path string) (bool, error) {
	info, err := os.Lstat(path)
	if err != nil {
		if os.IsNotExist(err) {
			return false, nil
		}
		return false, err
	}
	if !info.Mode().IsRegular() || info.Size() == 0 {
		return false, nil
	}
	f, err := os.Open(path)
	if err != nil {
		return false, err
	}
	defer f.Close()
	finfo, err := f.Stat()
	if err != nil {
		return false, err
	}
	if !os.SameFile(info, finfo) || !finfo.Mode().IsRegular() {
		return false, nil
	}
	buf := make([]byte, 32*1024)
	var total int64
	for {
		n, rerr := f.Read(buf)
		if n > 0 {
			total += int64(n)
			if !allZero(buf[:n]) {
				return false, nil
			}
		}
		if errors.Is(rerr, io.EOF) {
			return total > 0, nil
		}
		if rerr != nil {
			return false, rerr
		}
	}
}

func pickCorruptSuffix(paths []string) (string, error) {
	for n := 1; ; n++ {
		suffix := ".corrupt"
		if n > 1 {
			suffix = fmt.Sprintf(".corrupt.%d", n)
		}
		taken := false
		for _, p := range paths {
			if _, err := os.Lstat(p + suffix); err == nil {
				taken = true
				break
			} else if !os.IsNotExist(err) {
				return "", err
			}
		}
		if !taken {
			return suffix, nil
		}
	}
}

func quarantineZeroedContainerDB(root, relDir, name string) error {
	path := filepath.Join(root, filepath.FromSlash(relDir), name)
	zeroed, err := isZeroFilledRegularFile(path)
	if err != nil || !zeroed {
		return err
	}
	targets := []string{path}
	for _, s := range sqliteSidecarSuffixes {
		sidecar := path + s
		info, err := os.Lstat(sidecar)
		if err != nil {
			if os.IsNotExist(err) {
				continue
			}
			return err
		}
		if info.Mode().IsRegular() {
			targets = append(targets, sidecar)
		}
	}
	suffix, err := pickCorruptSuffix(targets)
	if err != nil {
		return err
	}
	if err := os.Rename(path, path+suffix); err != nil {
		return err
	}
	fmt.Fprintf(os.Stderr, "fwprep: %s was zero-filled; kept as %s\n",
		relDir+"/"+name, name+suffix)
	var failed []error
	for _, sidecar := range targets[1:] {
		if err := os.Rename(sidecar, sidecar+suffix); err != nil && !os.IsNotExist(err) {
			failed = append(failed, err)
		}
	}
	return errors.Join(failed...)
}

// realDirWithin checks that relDir exists under root without crossing any symlink.
func realDirWithin(root, relDir string) (string, bool, error) {
	cur := root
	for _, part := range strings.Split(relDir, "/") {
		if part == "" {
			continue
		}
		cur = filepath.Join(cur, part)
		info, err := os.Lstat(cur)
		if err != nil {
			if os.IsNotExist(err) {
				return "", false, nil
			}
			return "", false, err
		}
		if !info.IsDir() {
			return "", false, nil
		}
	}
	return cur, true, nil
}

func quarantineZeroedContainerDBs(root string) error {
	var failed []error
	for _, relDir := range containerManagerDBDirs {
		dir, ok, err := realDirWithin(root, relDir)
		if err != nil {
			failed = append(failed, err)
			continue
		}
		if !ok {
			continue
		}
		entries, err := os.ReadDir(dir)
		if err != nil {
			failed = append(failed, err)
			continue
		}
		for _, ent := range entries {
			if !isSQLiteDBName(ent.Name()) {
				continue
			}
			if err := quarantineZeroedContainerDB(root, relDir, ent.Name()); err != nil {
				failed = append(failed, err)
			}
		}
	}
	return errors.Join(failed...)
}
