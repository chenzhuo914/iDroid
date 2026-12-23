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
// non-empty SQLite files (along with any non-recoverable -wal/-shm/-journal sidecars)
// aside as .corrupt (or .corrupt.2, ...) so containermanagerd can initialize a fresh
// database on boot. Valid databases, 0-byte files, symlinks, non-zero damaged files,
// and any database accompanied by a non-zero -wal or -journal (which may hold
// recoverable committed SQLite transactions) are left untouched.
var containerManagerDBDirs = []string{
	"private/var/mobile/Library/MobileContainerManager",
	"private/var/containers/Library/MobileContainerManager",
	"private/var/root/Library/MobileContainerManager",
	"private/var/db/MobileContainerManager",
}

var sqliteSidecarSuffixes = []string{"-wal", "-shm", "-journal"}
var sqliteRecoverySidecars = []string{"-wal", "-journal"}

func isSQLiteDBName(name string) bool {
	return strings.HasSuffix(name, ".sqlite3") ||
		strings.HasSuffix(name, ".sqlite") ||
		strings.HasSuffix(name, ".db")
}

// inspectRegularFile checks a path without following symlinks. It reports whether the
// file is a regular file, its byte count, and whether every byte read was zero.
func inspectRegularFile(path string) (regular bool, size int64, zeroOnly bool, err error) {
	info, err := os.Lstat(path)
	if err != nil {
		if os.IsNotExist(err) {
			return false, 0, true, nil
		}
		return false, 0, false, err
	}
	if !info.Mode().IsRegular() {
		return false, 0, false, nil
	}
	if info.Size() == 0 {
		return true, 0, true, nil
	}
	f, err := os.Open(path)
	if err != nil {
		return false, 0, false, err
	}
	defer f.Close()
	finfo, err := f.Stat()
	if err != nil {
		return false, 0, false, err
	}
	if !os.SameFile(info, finfo) || !finfo.Mode().IsRegular() {
		return false, 0, false, nil
	}
	buf := make([]byte, 32*1024)
	var total int64
	for {
		n, rerr := f.Read(buf)
		if n > 0 {
			total += int64(n)
			if !allZero(buf[:n]) {
				return true, total, false, nil
			}
		}
		if errors.Is(rerr, io.EOF) {
			return true, total, true, nil
		}
		if rerr != nil {
			return false, 0, false, rerr
		}
	}
}

func isZeroFilledRegularFile(path string) (bool, error) {
	regular, size, zeroOnly, err := inspectRegularFile(path)
	if err != nil {
		return false, err
	}
	return regular && size > 0 && zeroOnly, nil
}

// hasRecoverableTransactionSidecar reports whether a database has a -wal or -journal
// file that could allow SQLite to recover committed pages (e.g. a valid WAL holding
// page 1 after an interrupted checkpoint, or a hot rollback journal). Any existing
// non-zero or non-regular -wal/-journal fails closed and preserves the database.
func hasRecoverableTransactionSidecar(dbPath string) (bool, error) {
	for _, s := range sqliteRecoverySidecars {
		sidecar := dbPath + s
		info, err := os.Lstat(sidecar)
		if err != nil {
			if os.IsNotExist(err) {
				continue
			}
			return true, err
		}
		if !info.Mode().IsRegular() {
			return true, nil
		}
		if info.Size() == 0 {
			continue
		}
		regular, _, zeroOnly, err := inspectRegularFile(sidecar)
		if err != nil {
			return true, err
		}
		if !regular || !zeroOnly {
			return true, nil
		}
	}
	return false, nil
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
	recoverable, err := hasRecoverableTransactionSidecar(path)
	if err != nil || recoverable {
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

	// Move sidecars BEFORE committing the main-file rename. If fwprep is interrupted
	// between renames, the zero-filled main file stays at its live path so the next
	// boot retries and completes the quarantine without stranding live sidecars.
	movedSidecars := make([]string, 0, len(targets)-1)
	rollback := func() {
		for i := len(movedSidecars) - 1; i >= 0; i-- {
			s := movedSidecars[i]
			_ = os.Rename(s+suffix, s)
		}
	}
	for _, sidecar := range targets[1:] {
		if err := os.Rename(sidecar, sidecar+suffix); err != nil {
			if os.IsNotExist(err) {
				continue
			}
			rollback()
			return err
		}
		movedSidecars = append(movedSidecars, sidecar)
	}
	if err := os.Rename(path, path+suffix); err != nil {
		rollback()
		return err
	}
	fmt.Fprintf(os.Stderr, "fwprep: %s was zero-filled; kept as %s\n",
		relDir+"/"+name, name+suffix)
	return nil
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
