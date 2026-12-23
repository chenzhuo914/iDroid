// SPDX-License-Identifier: GPL-3.0-or-later

package main

import (
	"bytes"
	"os"
	"path/filepath"
	"testing"
)

func TestQuarantineZeroedContainerDBs(t *testing.T) {
	root := t.TempDir()
	mobileDir := filepath.Join(root, "private/var/mobile/Library/MobileContainerManager")
	sysDir := filepath.Join(root, "private/var/containers/Library/MobileContainerManager")
	for _, d := range []string{mobileDir, sysDir} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatal(err)
		}
	}

	// Zero-filled main DB (larger than one 32 KiB chunk) plus WAL/SHM/journal sidecars.
	zeroDB := filepath.Join(mobileDir, "references.sqlite3")
	zeroData := make([]byte, 96*1024)
	if err := os.WriteFile(zeroDB, zeroData, 0o644); err != nil {
		t.Fatal(err)
	}
	for _, s := range sqliteSidecarSuffixes {
		if err := os.WriteFile(zeroDB+s, []byte("sidecar"+s), 0o644); err != nil {
			t.Fatal(err)
		}
	}

	// Valid SQLite DB must remain untouched.
	validDB := filepath.Join(sysDir, "references.sqlite3")
	validData := append([]byte("SQLite format 3\x00"), make([]byte, 4080)...)
	if err := os.WriteFile(validDB, validData, 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(validDB+"-wal", []byte("live-wal"), 0o644); err != nil {
		t.Fatal(err)
	}

	// Non-zero damaged/truncated DB and 0-byte DB must remain untouched.
	nonZeroDB := filepath.Join(mobileDir, "partial.sqlite3")
	partialData := make([]byte, 4096)
	partialData[4095] = 1
	if err := os.WriteFile(nonZeroDB, partialData, 0o644); err != nil {
		t.Fatal(err)
	}
	emptyDB := filepath.Join(mobileDir, "empty.sqlite3")
	if err := os.WriteFile(emptyDB, nil, 0o644); err != nil {
		t.Fatal(err)
	}

	// Twice: second run is a no-op and does not touch .corrupt backups.
	for i := 0; i < 2; i++ {
		if err := quarantineZeroedContainerDBs(root); err != nil {
			t.Fatalf("run %d: %v", i, err)
		}
	}

	if _, err := os.Lstat(zeroDB); !os.IsNotExist(err) {
		t.Fatalf("zero-filled DB still at original path: %v", err)
	}
	kept, err := os.ReadFile(zeroDB + ".corrupt")
	if err != nil {
		t.Fatalf("zero-filled DB backup missing: %v", err)
	}
	if !bytes.Equal(kept, zeroData) {
		t.Fatalf("zero-filled DB backup length = %d, want %d", len(kept), len(zeroData))
	}
	for _, s := range sqliteSidecarSuffixes {
		if _, err := os.Lstat(zeroDB + s); !os.IsNotExist(err) {
			t.Fatalf("sidecar %s still at original path: %v", s, err)
		}
		got, err := os.ReadFile(zeroDB + s + ".corrupt")
		if err != nil || string(got) != "sidecar"+s {
			t.Fatalf("sidecar %s backup = %q, %v", s, got, err)
		}
	}

	// Valid, non-zero partial, and 0-byte files are untouched.
	if got, err := os.ReadFile(validDB); err != nil || !bytes.Equal(got, validData) {
		t.Fatalf("valid DB was altered: %v", err)
	}
	if got, err := os.ReadFile(validDB + "-wal"); err != nil || string(got) != "live-wal" {
		t.Fatalf("valid DB WAL was altered: %q, %v", got, err)
	}
	if got, err := os.ReadFile(nonZeroDB); err != nil || !bytes.Equal(got, partialData) {
		t.Fatalf("non-zero damaged DB was altered: %v", err)
	}
	if got, err := os.ReadFile(emptyDB); err != nil || len(got) != 0 {
		t.Fatalf("empty DB was altered: %d, %v", len(got), err)
	}
}

func TestQuarantineZeroedContainerDBsKeepsEarlierBackupsAndSkipsSymlinks(t *testing.T) {
	root := t.TempDir()
	dir := filepath.Join(root, "private/var/mobile/Library/MobileContainerManager")
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatal(err)
	}

	db := filepath.Join(dir, "references.sqlite3")
	if err := os.WriteFile(db, make([]byte, 4096), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(db+"-wal", []byte("wal1"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := quarantineZeroedContainerDBs(root); err != nil {
		t.Fatal(err)
	}

	// Second zero-filled DB gets .corrupt.2 without overwriting .corrupt.
	if err := os.WriteFile(db, make([]byte, 8192), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(db+"-wal", []byte("wal2"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := quarantineZeroedContainerDBs(root); err != nil {
		t.Fatal(err)
	}
	if info, err := os.Stat(db + ".corrupt"); err != nil || info.Size() != 4096 {
		t.Fatalf("first backup lost or overwritten: %v", err)
	}
	if info, err := os.Stat(db + ".corrupt.2"); err != nil || info.Size() != 8192 {
		t.Fatalf("second backup missing: %v", err)
	}
	if got, err := os.ReadFile(db + "-wal.corrupt"); err != nil || string(got) != "wal1" {
		t.Fatalf("first WAL backup = %q, %v", got, err)
	}
	if got, err := os.ReadFile(db + "-wal.corrupt.2"); err != nil || string(got) != "wal2" {
		t.Fatalf("second WAL backup = %q, %v", got, err)
	}

	// Symlinked DB file and symlinked directory are never followed or moved.
	outside := filepath.Join(t.TempDir(), "outside.sqlite3")
	if err := os.WriteFile(outside, make([]byte, 4096), 0o644); err != nil {
		t.Fatal(err)
	}
	linkDB := filepath.Join(dir, "linked.sqlite3")
	if err := os.Symlink(outside, linkDB); err != nil {
		t.Fatal(err)
	}
	sysParent := filepath.Join(root, "private/var/containers/Library")
	if err := os.MkdirAll(sysParent, 0o755); err != nil {
		t.Fatal(err)
	}
	outsideDir := t.TempDir()
	outsideDirDB := filepath.Join(outsideDir, "references.sqlite3")
	if err := os.WriteFile(outsideDirDB, make([]byte, 4096), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(outsideDir, filepath.Join(sysParent, "MobileContainerManager")); err != nil {
		t.Fatal(err)
	}

	if err := quarantineZeroedContainerDBs(root); err != nil {
		t.Fatal(err)
	}
	if _, err := os.Lstat(linkDB); err != nil {
		t.Fatalf("symlinked DB was removed: %v", err)
	}
	if _, err := os.Stat(outside); err != nil {
		t.Fatalf("symlink target was touched: %v", err)
	}
	if _, err := os.Stat(outsideDirDB); err != nil {
		t.Fatalf("DB inside symlinked directory was touched: %v", err)
	}
}

func TestJobCmdQuarantinesZeroedContainerDB(t *testing.T) {
	root := t.TempDir()
	cache := filepath.Join(root, "System/Library/xpc/launchd.plist")
	if err := os.MkdirAll(filepath.Dir(cache), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := writePlist(cache, map[string]any{"LaunchDaemons": map[string]any{}}); err != nil {
		t.Fatal(err)
	}
	db := filepath.Join(root, "private/var/mobile/Library/MobileContainerManager/references.sqlite3")
	if err := os.MkdirAll(filepath.Dir(db), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(db, make([]byte, 4096), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(db+"-shm", make([]byte, 4096), 0o644); err != nil {
		t.Fatal(err)
	}

	if err := jobCmd([]string{"-root", root}); err != nil {
		t.Fatalf("jobCmd: %v", err)
	}
	if _, err := os.Lstat(db); !os.IsNotExist(err) {
		t.Fatalf("jobCmd left zero-filled references.sqlite3 in place: %v", err)
	}
	if _, err := os.Stat(db + ".corrupt"); err != nil {
		t.Fatalf("jobCmd did not keep references.sqlite3.corrupt: %v", err)
	}
	if _, err := os.Lstat(db + "-shm"); !os.IsNotExist(err) {
		t.Fatalf("jobCmd left references.sqlite3-shm in place: %v", err)
	}
	if _, err := os.Stat(db + "-shm.corrupt"); err != nil {
		t.Fatalf("jobCmd did not keep references.sqlite3-shm.corrupt: %v", err)
	}
}

func TestQuarantineZeroedContainerDBsContinuesAfterError(t *testing.T) {
	root := t.TempDir()
	mobileDir := filepath.Join(root, "private/var/mobile/Library/MobileContainerManager")
	sysDir := filepath.Join(root, "private/var/containers/Library/MobileContainerManager")
	for _, d := range []string{mobileDir, sysDir} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatal(err)
		}
	}
	// Trigger an error in the first directory via an unreadable file (skip if running as root).
	unreadable := filepath.Join(mobileDir, "a_unreadable.sqlite3")
	if err := os.WriteFile(unreadable, make([]byte, 4096), 0o000); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = os.Chmod(unreadable, 0o644) })
	zeroDB := filepath.Join(sysDir, "references.sqlite3")
	if err := os.WriteFile(zeroDB, make([]byte, 4096), 0o644); err != nil {
		t.Fatal(err)
	}

	err := quarantineZeroedContainerDBs(root)
	if os.Geteuid() != 0 && err == nil {
		t.Error("expected error from unreadable DB to be reported")
	}
	if _, statErr := os.Lstat(zeroDB); !os.IsNotExist(statErr) {
		t.Fatalf("zero-filled DB after failing entry was not quarantined: %v", statErr)
	}
	if _, statErr := os.Stat(zeroDB + ".corrupt"); statErr != nil {
		t.Fatalf("zero-filled DB backup missing: %v", statErr)
	}
}
