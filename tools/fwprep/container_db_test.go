// SPDX-License-Identifier: GPL-3.0-or-later

package main

import (
	"bytes"
	"encoding/binary"
	"os"
	"path/filepath"
	"testing"
)

// buildMinimalSQLiteWAL returns a synthetic SQLite WAL containing a 32-byte WAL
// header and a committed page-1 frame (starting with "SQLite format 3\x00"),
// representing a database recoverable from its WAL even if the main file is zeroed.
func buildMinimalSQLiteWAL() []byte {
	const pageSize = 4096
	wal := make([]byte, 32+24+pageSize)
	// WAL header: big-endian magic 0x377f0682, format version 3007000, page size 4096.
	binary.BigEndian.PutUint32(wal[0:4], 0x377f0682)
	binary.BigEndian.PutUint32(wal[4:8], 3007000)
	binary.BigEndian.PutUint32(wal[8:12], pageSize)
	binary.BigEndian.PutUint32(wal[12:16], 1)
	// Frame 1 header: page number 1, db size after commit = 1 page.
	binary.BigEndian.PutUint32(wal[32:36], 1)
	binary.BigEndian.PutUint32(wal[36:40], 1)
	// Page 1 payload starts with SQLite's 16-byte header magic.
	copy(wal[56:72], "SQLite format 3\x00")
	binary.BigEndian.PutUint16(wal[72:74], pageSize)
	return wal
}

// buildMinimalHotRollbackJournal returns a synthetic SQLite hot rollback journal
// header and page-1 payload.
func buildMinimalHotRollbackJournal() []byte {
	j := make([]byte, 512+4+4096+4)
	// SQLite rollback journal header magic: 0xd9d505f920a163d7.
	copy(j[0:8], []byte{0xd9, 0xd5, 0x05, 0xf9, 0x20, 0xa1, 0x63, 0xd7})
	binary.BigEndian.PutUint32(j[8:12], 1)    // page count
	binary.BigEndian.PutUint32(j[16:20], 1)   // initial db size in pages
	binary.BigEndian.PutUint32(j[20:24], 512) // sector size
	binary.BigEndian.PutUint32(j[24:28], 4096)
	binary.BigEndian.PutUint32(j[512:516], 1) // page 1
	copy(j[516:532], "SQLite format 3\x00")
	return j
}

func TestQuarantineZeroedContainerDBs(t *testing.T) {
	root := t.TempDir()
	mobileDir := filepath.Join(root, "private/var/mobile/Library/MobileContainerManager")
	sysDir := filepath.Join(root, "private/var/containers/Library/MobileContainerManager")
	for _, d := range []string{mobileDir, sysDir} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatal(err)
		}
	}

	// Zero-filled main DB (larger than one 32 KiB chunk) with zeroed WAL, empty
	// journal, and SHM sidecar (none carry recoverable transactions).
	zeroDB := filepath.Join(mobileDir, "references.sqlite3")
	zeroData := make([]byte, 96*1024)
	if err := os.WriteFile(zeroDB, zeroData, 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(zeroDB+"-wal", make([]byte, 4096), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(zeroDB+"-journal", nil, 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(zeroDB+"-shm", []byte("shm-index"), 0o644); err != nil {
		t.Fatal(err)
	}

	// Valid SQLite DB must remain untouched.
	validDB := filepath.Join(sysDir, "references.sqlite3")
	validData := append([]byte("SQLite format 3\x00"), make([]byte, 4080)...)
	if err := os.WriteFile(validDB, validData, 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(validDB+"-wal", buildMinimalSQLiteWAL(), 0o644); err != nil {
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
		if _, err := os.Stat(zeroDB + s + ".corrupt"); err != nil {
			t.Fatalf("sidecar %s backup missing: %v", s, err)
		}
	}

	// Valid, non-zero partial, and 0-byte files are untouched.
	if got, err := os.ReadFile(validDB); err != nil || !bytes.Equal(got, validData) {
		t.Fatalf("valid DB was altered: %v", err)
	}
	if _, err := os.Stat(validDB + "-wal"); err != nil {
		t.Fatalf("valid DB WAL was altered: %v", err)
	}
	if got, err := os.ReadFile(nonZeroDB); err != nil || !bytes.Equal(got, partialData) {
		t.Fatalf("non-zero damaged DB was altered: %v", err)
	}
	if got, err := os.ReadFile(emptyDB); err != nil || len(got) != 0 {
		t.Fatalf("empty DB was altered: %d, %v", len(got), err)
	}
}

func TestQuarantinePreservesRecoverableWALAndJournal(t *testing.T) {
	root := t.TempDir()
	mobileDir := filepath.Join(root, "private/var/mobile/Library/MobileContainerManager")
	sysDir := filepath.Join(root, "private/var/containers/Library/MobileContainerManager")
	for _, d := range []string{mobileDir, sysDir} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatal(err)
		}
	}

	// Zero-filled main DB with a committed WAL containing page 1 must NOT be quarantined.
	walDB := filepath.Join(mobileDir, "references.sqlite3")
	walData := buildMinimalSQLiteWAL()
	if err := os.WriteFile(walDB, make([]byte, 4096), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(walDB+"-wal", walData, 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(walDB+"-shm", make([]byte, 32768), 0o644); err != nil {
		t.Fatal(err)
	}

	// Zero-filled main DB with a hot rollback journal must NOT be quarantined.
	journalDB := filepath.Join(sysDir, "references.sqlite3")
	journalData := buildMinimalHotRollbackJournal()
	if err := os.WriteFile(journalDB, make([]byte, 4096), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(journalDB+"-journal", journalData, 0o644); err != nil {
		t.Fatal(err)
	}

	if err := quarantineZeroedContainerDBs(root); err != nil {
		t.Fatalf("quarantineZeroedContainerDBs: %v", err)
	}
	if _, err := os.Stat(walDB); err != nil {
		t.Fatalf("DB with recoverable WAL was moved: %v", err)
	}
	if got, err := os.ReadFile(walDB + "-wal"); err != nil || !bytes.Equal(got, walData) {
		t.Fatalf("recoverable WAL was altered: %v", err)
	}
	if _, err := os.Stat(walDB + ".corrupt"); !os.IsNotExist(err) {
		t.Fatalf("unexpected backup created for WAL-recoverable DB: %v", err)
	}
	if _, err := os.Stat(journalDB); err != nil {
		t.Fatalf("DB with hot rollback journal was moved: %v", err)
	}
	if got, err := os.ReadFile(journalDB + "-journal"); err != nil || !bytes.Equal(got, journalData) {
		t.Fatalf("hot rollback journal was altered: %v", err)
	}
	if _, err := os.Stat(journalDB + ".corrupt"); !os.IsNotExist(err) {
		t.Fatalf("unexpected backup created for journal-recoverable DB: %v", err)
	}
}

func TestQuarantineZeroedContainerDBsInterruptedSidecarMoveResumes(t *testing.T) {
	root := t.TempDir()
	dir := filepath.Join(root, "private/var/mobile/Library/MobileContainerManager")
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	db := filepath.Join(dir, "references.sqlite3")
	if err := os.WriteFile(db, make([]byte, 4096), 0o644); err != nil {
		t.Fatal(err)
	}
	// Simulate an interruption after -wal was moved to -wal.corrupt while -shm and
	// the main zero-filled DB are still at their live paths.
	if err := os.WriteFile(db+"-wal.corrupt", make([]byte, 4096), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(db+"-shm", make([]byte, 4096), 0o644); err != nil {
		t.Fatal(err)
	}

	if err := quarantineZeroedContainerDBs(root); err != nil {
		t.Fatalf("resumed quarantine failed: %v", err)
	}
	if _, err := os.Lstat(db); !os.IsNotExist(err) {
		t.Fatalf("main DB still at live path after resumed quarantine: %v", err)
	}
	if _, err := os.Lstat(db + "-shm"); !os.IsNotExist(err) {
		t.Fatalf("remaining -shm sidecar still at live path after resumed quarantine: %v", err)
	}
	if _, err := os.Stat(db + ".corrupt"); err != nil {
		t.Fatalf("main DB backup missing: %v", err)
	}
	if _, err := os.Stat(db + "-shm.corrupt"); err != nil {
		t.Fatalf("-shm backup missing: %v", err)
	}
	if _, err := os.Stat(db + "-wal.corrupt"); err != nil {
		t.Fatalf("earlier -wal.corrupt backup lost: %v", err)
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
	if err := os.WriteFile(db+"-shm", []byte("shm1"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := quarantineZeroedContainerDBs(root); err != nil {
		t.Fatal(err)
	}

	// Second zero-filled DB gets .corrupt.2 without overwriting .corrupt.
	if err := os.WriteFile(db, make([]byte, 8192), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(db+"-shm", []byte("shm2"), 0o644); err != nil {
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
	if got, err := os.ReadFile(db + "-shm.corrupt"); err != nil || string(got) != "shm1" {
		t.Fatalf("first SHM backup = %q, %v", got, err)
	}
	if got, err := os.ReadFile(db + "-shm.corrupt.2"); err != nil || string(got) != "shm2" {
		t.Fatalf("second SHM backup = %q, %v", got, err)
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

func TestJobCmdQuarantinesZeroedContainerDBAndIgnoresUnreadableScanError(t *testing.T) {
	root := t.TempDir()
	cache := filepath.Join(root, "System/Library/xpc/launchd.plist")
	if err := os.MkdirAll(filepath.Dir(cache), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := writePlist(cache, map[string]any{"LaunchDaemons": map[string]any{}}); err != nil {
		t.Fatal(err)
	}
	mobileDir := filepath.Join(root, "private/var/mobile/Library/MobileContainerManager")
	sysDir := filepath.Join(root, "private/var/containers/Library/MobileContainerManager")
	for _, d := range []string{mobileDir, sysDir} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatal(err)
		}
	}
	unreadable := filepath.Join(mobileDir, "a_unreadable.sqlite3")
	if err := os.WriteFile(unreadable, make([]byte, 4096), 0o000); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = os.Chmod(unreadable, 0o644) })
	db := filepath.Join(sysDir, "references.sqlite3")
	if err := os.WriteFile(db, make([]byte, 4096), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(db+"-shm", make([]byte, 4096), 0o644); err != nil {
		t.Fatal(err)
	}

	// Best-effort DB scan errors must not cause jobCmd to return non-nil (which
	// disables CarPlay in GuestFiles.java), while still quarantining other zeroed DBs.
	if err := jobCmd([]string{"-root", root}); err != nil {
		t.Fatalf("jobCmd failed on best-effort container DB scan error: %v", err)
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
