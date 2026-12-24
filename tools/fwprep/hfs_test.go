// SPDX-License-Identifier: GPL-3.0-or-later

package main

import (
	"bytes"
	"compress/zlib"
	"encoding/binary"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
	"unicode/utf16"

	apfs "github.com/blacktop/go-apfs"
	"github.com/blacktop/go-apfs/types"
	"github.com/blacktop/lzfse-cgo"
	"golang.org/x/sys/unix"
)

func decmpfsAttr(kind uint32, size int, data []byte) []byte {
	h := make([]byte, 16)
	binary.LittleEndian.PutUint32(h, decmpfsMagic)
	binary.LittleEndian.PutUint32(h[4:], kind)
	binary.LittleEndian.PutUint64(h[8:], uint64(size))
	return append(h, data...)
}

// A resource fork of the offset-table layout (types 8, 10, 12, 14).
func tableFork(chunks [][]byte) []byte {
	table := make([]byte, 4*(len(chunks)+1))
	off := uint32(len(table))
	var body []byte
	for i, c := range chunks {
		binary.LittleEndian.PutUint32(table[4*i:], off)
		off += uint32(len(c))
		body = append(body, c...)
	}
	binary.LittleEndian.PutUint32(table[4*len(chunks):], off)
	return append(table, body...)
}

// A type 4 resource fork: a resource header, then the data's length, the chunk count and
// the chunks' (offset, length) from after the length.
func zlibFork(chunks [][]byte) []byte {
	tableLen := 4 + 8*len(chunks)
	var body []byte
	table := make([]byte, tableLen)
	binary.LittleEndian.PutUint32(table, uint32(len(chunks)))
	off := uint32(tableLen)
	for i, c := range chunks {
		binary.LittleEndian.PutUint32(table[4+8*i:], off)
		binary.LittleEndian.PutUint32(table[8+8*i:], uint32(len(c)))
		off += uint32(len(c))
		body = append(body, c...)
	}
	data := binary.BigEndian.AppendUint32(nil, uint32(tableLen+len(body)))
	data = append(data, table...)
	data = append(data, body...)
	head := make([]byte, 256)
	binary.BigEndian.PutUint32(head[0:], 256)
	binary.BigEndian.PutUint32(head[4:], uint32(256+len(data)))
	binary.BigEndian.PutUint32(head[8:], uint32(len(data)))
	return append(head, data...)
}

func zlibBytes(b []byte) []byte {
	var out bytes.Buffer
	w := zlib.NewWriter(&out)
	w.Write(b)
	w.Close()
	return out.Bytes()
}

func lzvnBytes(t *testing.T, b []byte) []byte {
	out := make([]byte, len(b)+4096)
	n := lzfse.EncodeLZVNBuffer(b, out)
	if n == 0 {
		t.Fatal("LZVN encode failed")
	}
	return out[:n]
}

// Every decmpfs type that keeps its data inline or in the resource fork decodes, including
// chunks stored uncompressed behind their marker.
func TestDecmpfsTypes(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	text := bytes.Repeat([]byte("compressible decmpfs text "), 7000) // three chunks
	noise := make([]byte, decmpfsChunk)
	rng.Read(noise)
	content := append(append([]byte(nil), text...), noise...) // the last chunks do not compress
	small := []byte("a small file, kept in its attribute")

	chunks := func(enc func([]byte) []byte, stored byte) [][]byte {
		var out [][]byte
		for off := 0; off < len(content); off += decmpfsChunk {
			c := content[off:min(off+decmpfsChunk, len(content))]
			if e := enc(c); len(e) < len(c) {
				out = append(out, e)
			} else {
				out = append(out, append([]byte{stored}, c...))
			}
		}
		return out
	}
	lzvn := func(b []byte) []byte { return lzvnBytes(t, b) }
	cases := []struct {
		name string
		attr []byte
		rsrc []byte
		want []byte
	}{
		{"type 1", decmpfsAttr(1, len(small), small), nil, small},
		{"type 9", decmpfsAttr(9, len(small), append([]byte{0xcc}, small...)), nil, small},
		{"zlib inline", decmpfsAttr(3, len(small), zlibBytes(small)), nil, small},
		{"zlib inline stored", decmpfsAttr(3, len(small), append([]byte{0xff}, small...)), nil, small},
		{"LZVN inline", decmpfsAttr(7, 2000, lzvnBytes(t, text[:2000])), nil, text[:2000]},
		{"LZVN inline stored", decmpfsAttr(7, len(small), append([]byte{0x06}, small...)), nil, small},
		{"LZFSE inline", decmpfsAttr(11, len(text), lzfse.EncodeBuffer(text)), nil, text},
		{"LZFSE inline stored", decmpfsAttr(11, len(small), append([]byte{0xff}, small...)), nil, small},
		{"zlib fork", decmpfsAttr(4, len(content), nil), zlibFork(chunks(zlibBytes, 0xff)), content},
		{"LZVN fork", decmpfsAttr(8, len(content), nil), tableFork(chunks(lzvn, 0x06)), content},
		{"LZFSE fork", decmpfsAttr(12, len(content), nil), tableFork(chunks(lzfse.EncodeBuffer, 0x06)), content},
		// No encoder for these here: their stored forms.
		{"uncompressed fork", decmpfsAttr(10, len(content), nil), tableFork(chunks(func(b []byte) []byte { return b }, 0x06)), content},
		{"LZBITMAP inline stored", decmpfsAttr(13, len(small), append([]byte{0xff}, small...)), nil, small},
		{"LZBITMAP fork stored", decmpfsAttr(14, len(content), nil), tableFork(chunks(func(b []byte) []byte { return b }, 0xff)), content},
	}
	for _, c := range cases {
		var out bytes.Buffer
		err := decmpfsWrite(&out, c.attr, bytes.NewReader(c.rsrc), int64(len(c.rsrc)))
		if err != nil {
			t.Errorf("%s: %v", c.name, err)
			continue
		}
		if !bytes.Equal(out.Bytes(), c.want) {
			t.Errorf("%s: %d bytes decoded, want %d", c.name, out.Len(), len(c.want))
		}
	}
	// A broken table is an error, not a short file.
	bad := tableFork(chunks(lzvn, 0x06))
	binary.LittleEndian.PutUint32(bad[4:], 1<<30)
	if err := decmpfsWrite(&bytes.Buffer{}, decmpfsAttr(8, len(content), nil), bytes.NewReader(bad), int64(len(bad))); err == nil {
		t.Error("a bad resource table decoded")
	}
}

// The space check counts what extraction may write: a folder hard link's folder once more for
// each link (it is copied), a file hard link's file for each link (the host may refuse links).
func TestHFSNeedCountsLinks(t *testing.T) {
	data := func(size int64) []byte {
		b := make([]byte, 80)
		binary.BigEndian.PutUint64(b, uint64(size))
		return b
	}
	big := &hfsEntry{id: 20, parent: 10, name: "big", data: data(1 << 20), rsrc: make([]byte, 80)}
	inode := &hfsEntry{id: 30, parent: 3, name: "iNode7", data: data(8192), rsrc: make([]byte, 80)}
	u := &hfsUnpack{
		children: map[uint32][]*hfsEntry{
			hfsRootID: {
				{id: 11, parent: hfsRootID, name: "link1", kind: "fdrpMACS", special: 5},
				{id: 12, parent: hfsRootID, name: "link2", kind: "fdrpMACS", special: 5},
				{id: 13, parent: hfsRootID, name: "h1", kind: "hlnkhfs+", special: 7},
				{id: 14, parent: hfsRootID, name: "h2", kind: "hlnkhfs+", special: 7},
			},
			10: {big},
		},
		dirs:   map[uint32]*hfsEntry{5: {id: 10, folder: true, name: "dir_5"}},
		inodes: map[uint32]*hfsEntry{7: inode},
	}
	want := int64(4*4096 + 2*(4096+1<<20) + 2*8192)
	if got := u.need(nil); got != want {
		t.Errorf("need %d, want %d", got, want)
	}
}

// An APFS file's every name counts its contents on the host (extract's linkOrCopy copies the
// file where Android refuses the hard link), but only once in the volume's own space.
func TestAPFSNeedCountsLinks(t *testing.T) {
	reg := func(name string, id uint64) apfs.Entry {
		return apfs.Entry{Name: name, ID: id, Type: uint16(types.DT_REG)}
	}
	v := testVolume{
		dirs: map[uint64][]apfs.Entry{
			2:  {reg("big", 20), reg("link1", 20), {Name: "dir", ID: 10, Type: uint16(types.DT_DIR)}},
			10: {reg("link2", 20), reg("small", 21)},
		},
		files: map[uint64]*apfs.File{20: {Size: 1 << 20}, 21: {Size: 100}},
	}
	// On the host: every name a copy. In the volume (its free space, for the guest): once.
	wantNeed, wantUsed := int64(5*4096+3*(1<<20)+4096), int64(5*4096+(1<<20)+4096)
	if need, used, err := apfsNeed(v, 2); err != nil || need != wantNeed || used != wantUsed {
		t.Errorf("need %d, used %d, %v; want %d, %d", need, used, err, wantNeed, wantUsed)
	}
}

// A sparse bundle's band that is there but cannot be read is an error, not zeros.
func TestSparseBundleUnreadableBand(t *testing.T) {
	if os.Geteuid() == 0 {
		t.Skip("root reads anything")
	}
	dir := t.TempDir()
	os.MkdirAll(filepath.Join(dir, "bands"), 0o755)
	os.WriteFile(filepath.Join(dir, "Info.plist"), []byte(`<?xml version="1.0" encoding="UTF-8"?>
<plist version="1.0"><dict>
<key>diskimage-bundle-type</key><string>com.apple.diskimage.sparsebundle</string>
<key>band-size</key><integer>4096</integer>
<key>size</key><integer>16384</integer>
</dict></plist>`), 0o644)
	os.WriteFile(filepath.Join(dir, "bands", "0"), bytes.Repeat([]byte{1}, 4096), 0o644)
	os.WriteFile(filepath.Join(dir, "bands", "1"), bytes.Repeat([]byte{2}, 4096), 0o000)
	b, err := openSparseBundle(dir)
	if err != nil {
		t.Fatal(err)
	}
	defer b.Close()
	p := make([]byte, 4096)
	if _, err := b.ReadAt(p, 0); err != nil || p[0] != 1 {
		t.Fatalf("band 0: %v %d", err, p[0])
	}
	if _, err := b.ReadAt(p, 2*4096); err != nil || p[0] != 0 {
		t.Fatalf("missing band 2: %v %d", err, p[0])
	}
	if _, err := b.ReadAt(p, 4096); err == nil {
		t.Fatal("unreadable band 1 read")
	}
}

func TestFinderInfoHiddenFields(t *testing.T) {
	fi := make([]byte, 32)
	binary.BigEndian.PutUint32(fi[20:], 12345) // date added only
	if finderInfo(fi) != nil {
		t.Error("Finder info with only hidden fields kept")
	}
	// An unpositioned file's location {-1,-1} is not Finder state either (see hfs.go).
	fi = make([]byte, 32)
	copy(fi[10:14], []byte{0xff, 0xff, 0xff, 0xff})
	if finderInfo(fi) != nil {
		t.Error("Finder info with only the unset location kept")
	}
	fi = make([]byte, 32)
	copy(fi[10:14], []byte{0, 0, 0, 1})
	fi[8] = 0x40 // has custom icon: a real flag keeps the attribute
	got := finderInfo(fi)
	if got == nil || got[8] != 0x40 || !bytes.Equal(got[10:14], []byte{0, 0, 0, 1}) {
		t.Errorf("Finder info %x", got)
	}
	fi = make([]byte, 32)
	copy(fi, "APPLMOZZ")
	got = finderInfo(fi)
	if got == nil || string(got[:8]) != "APPLMOZZ" || binary.BigEndian.Uint32(got[20:]) != 0 {
		t.Errorf("Finder info %x", got)
	}
}

// A volume made by hdiutil (HFS+ and APFS, compressed by ditto) unpacks as the mounted volume
// reads: contents, hard links, extended attributes, resource forks and modes. Only on a Mac.
func TestDMGVolumes(t *testing.T) {
	if runtime.GOOS != "darwin" {
		t.Skip("needs hdiutil")
	}
	if _, err := exec.LookPath("hdiutil"); err != nil {
		t.Skip("no hdiutil")
	}
	for _, fs := range []string{"HFS+", "APFS"} {
		t.Run(fs, func(t *testing.T) {
			dir := t.TempDir()
			src := filepath.Join(dir, "src")
			files := map[string]string{
				"text.txt":               strings.Repeat("compressible text\n", 50000),
				"App.app/Contents/small": "tiny",
				"App.app/Contents/empty": "",
			}
			for name, data := range files {
				p := filepath.Join(src, name)
				os.MkdirAll(filepath.Dir(p), 0o755)
				if err := os.WriteFile(p, []byte(data), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			unix.Setxattr(filepath.Join(src, "text.txt"), "com.example.attr", []byte("value"), 0)
			os.WriteFile(filepath.Join(src, "text.txt/..namedfork/rsrc"), []byte("fork"), 0o644)
			os.Chmod(filepath.Join(src, "App.app/Contents/small"), 0o755)
			os.Link(filepath.Join(src, "text.txt"), filepath.Join(src, "App.app/link"))
			os.Symlink("/Applications", filepath.Join(src, "Applications"))
			rw := filepath.Join(dir, "rw.dmg")
			mnt := filepath.Join(dir, "mnt")
			run := func(name string, args ...string) {
				if out, err := exec.Command(name, args...).CombinedOutput(); err != nil {
					t.Fatalf("%s %v: %v\n%s", name, args, err, out)
				}
			}
			run("hdiutil", "create", "-quiet", "-size", "20m", "-fs", fs, "-volname", "Test Volume", rw)
			run("hdiutil", "attach", "-quiet", "-nobrowse", "-mountpoint", mnt, rw)
			run("ditto", "--hfsCompression", src, mnt)
			run("hdiutil", "detach", "-quiet", mnt)
			img := filepath.Join(dir, "img.dmg")
			run("hdiutil", "convert", "-quiet", rw, "-format", "ULFO", "-o", img)

			unpack := func(img, out string) {
				cmd := exec.Command(os.Args[0], "-test.run=TestHelperDMG", "--", img, out)
				cmd.Env = append(os.Environ(), "FWPREP_DMG_HELPER=1")
				got, err := cmd.CombinedOutput()
				if err != nil || !strings.Contains(string(got), "volume Test Volume\n") {
					t.Fatalf("fwprep dmg %s: %v\n%s", filepath.Base(img), err, got)
				}
			}
			// The sparse formats hold the same disk.
			for _, f := range []string{"UDSP:img.sparseimage", "UDSB:img.sparsebundle"} {
				format, name, _ := strings.Cut(f, ":")
				run("hdiutil", "convert", "-quiet", rw, "-format", format, "-o", filepath.Join(dir, name))
				out := filepath.Join(dir, "out-"+format)
				unpack(filepath.Join(dir, name), out)
				if b, _ := os.ReadFile(filepath.Join(out, "text.txt")); string(b) != files["text.txt"] {
					t.Errorf("%s: text.txt of %d bytes", format, len(b))
				}
			}
			out := filepath.Join(dir, "out")
			q := []byte("0081;65f01234;Browser;download")
			if err := unix.Setxattr(img, quarantineAttr, q, 0); err != nil {
				t.Fatal(err)
			}
			unpack(img, out)
			for _, entry := range []string{".", "App.app", "App.app/Contents", "App.app/Contents/small", "App.app/link"} {
				var buf [128]byte
				n, err := unix.Getxattr(filepath.Join(out, entry), quarantineAttr, buf[:])
				if err != nil || string(buf[:n]) != string(q) {
					t.Fatalf("quarantine lost on %s: %v", entry, err)
				}
			}
			for name, data := range files {
				b, err := os.ReadFile(filepath.Join(out, name))
				if err != nil || string(b) != data {
					t.Errorf("%s: %d bytes, %v; want %d", name, len(b), err, len(data))
				}
			}
			a, _ := os.Stat(filepath.Join(out, "text.txt"))
			b, _ := os.Stat(filepath.Join(out, "App.app/link"))
			if a == nil || b == nil || !os.SameFile(a, b) {
				t.Error("hard link not kept")
			}
			if target, _ := os.Readlink(filepath.Join(out, "Applications")); target != "/Applications" {
				t.Errorf("symbolic link to %q", target)
			}
			v := make([]byte, 64)
			if n, err := unix.Getxattr(filepath.Join(out, "text.txt"), "user.com.example.attr", v); err != nil || string(v[:n]) != "value" {
				t.Errorf("xattr: %q %v", v[:max(n, 0)], err)
			}
			if n, err := unix.Getxattr(filepath.Join(out, "text.txt"), "user.com.apple.ResourceFork", v); err != nil || string(v[:n]) != "fork" {
				t.Errorf("resource fork: %q %v", v[:max(n, 0)], err)
			}
			if n, _ := unix.Getxattr(filepath.Join(out, "text.txt"), "user.com.apple.decmpfs", v); n > 0 {
				t.Error("com.apple.decmpfs kept")
			}
			if fi, _ := os.Stat(filepath.Join(out, "App.app/Contents/small")); fi == nil || fi.Mode().Perm() != 0o755 {
				t.Errorf("mode %v", fi)
			}
		})
	}
}

// TestHelperDMG runs "fwprep dmg" in a process of its own (it sets the umask).
func TestHelperDMG(t *testing.T) {
	if os.Getenv("FWPREP_DMG_HELPER") != "1" {
		t.Skip("helper")
	}
	args := os.Args
	for i, a := range args {
		if a == "--" {
			args = args[i+1:]
			break
		}
	}
	if err := dmgCmd(args); err != nil {
		t.Fatal(err)
	}
}

func TestHFSWalkLeavesRejectsMalformedNodes(t *testing.T) {
	makeTree := func(node []byte) *hfsFork {
		buf := make([]byte, 2*512)
		binary.BigEndian.PutUint32(buf[24:], 1)   // firstLeafNode
		binary.BigEndian.PutUint16(buf[32:], 512) // nodeSize
		binary.BigEndian.PutUint32(buf[36:], 2)   // totalNodes
		copy(buf[512:], node)
		return &hfsFork{
			v:       &hfsVolume{disk: bytes.NewReader(buf), size: int64(len(buf)), blockSize: 512},
			size:    int64(len(buf)),
			extents: []hfsExtent{{start: 0, count: 2}},
		}
	}
	noop := func(key, data []byte) error { return nil }

	// count overflows node buffer.
	node := make([]byte, 512)
	node[8] = 0xff
	binary.BigEndian.PutUint16(node[10:], 0x7fff)
	if err := hfsWalkLeaves(makeTree(node), noop); err == nil {
		t.Error("expected error for oversized record count")
	}

	// record offset inside 14-byte node descriptor.
	node = make([]byte, 512)
	node[8] = 0xff
	binary.BigEndian.PutUint16(node[10:], 1)
	binary.BigEndian.PutUint16(node[510:], 4)
	if err := hfsWalkLeaves(makeTree(node), noop); err == nil {
		t.Error("expected error for record offset inside descriptor")
	}

	// Verify at + 2 + klen == end with odd total is not rejected only when aligned fits;
	// instead force odd klen where dataAt = at + 2 + klen + 1 > end (using at = 501, klen = 4 -> 507 is even-aligned to 508 == end;
	// key extending 1 byte past end is rejected cleanly).
	node = make([]byte, 512)
	node[8] = 0xff
	binary.BigEndian.PutUint16(node[10:], 1)
	binary.BigEndian.PutUint16(node[510:], 501)
	binary.BigEndian.PutUint16(node[501:], 6) // 501 + 2 + 6 = 509 > end (508)
	if err := hfsWalkLeaves(makeTree(node), noop); err == nil {
		t.Error("expected error for key extending past end")
	}

	// non-power-of-two nodeSize rejected.
	bad := make([]byte, 1024)
	binary.BigEndian.PutUint16(bad[32:], 600)
	fk := &hfsFork{
		v:       &hfsVolume{disk: bytes.NewReader(bad), size: int64(len(bad)), blockSize: 512},
		size:    int64(len(bad)),
		extents: []hfsExtent{{start: 0, count: 2}},
	}
	if err := hfsWalkLeaves(fk, noop); err == nil {
		t.Error("expected error for non-power-of-two node size")
	}

	// Self-looping leaf chain with untrusted totalNodes = 0xffffffff must fail immediately.
	loopBuf := make([]byte, 2*512)
	binary.BigEndian.PutUint32(loopBuf[24:], 1)          // firstLeafNode
	binary.BigEndian.PutUint16(loopBuf[32:], 512)        // nodeSize
	binary.BigEndian.PutUint32(loopBuf[36:], 0xffffffff) // forged totalNodes
	binary.BigEndian.PutUint32(loopBuf[512:], 1)         // fLink -> self
	loopBuf[512+8] = 0xff                                // leaf
	loopFork := &hfsFork{
		v:       &hfsVolume{disk: bytes.NewReader(loopBuf), size: int64(len(loopBuf)), blockSize: 512},
		size:    int64(len(loopBuf)),
		extents: []hfsExtent{{start: 0, count: 2}},
	}
	if err := hfsWalkLeaves(loopFork, noop); err == nil || !strings.Contains(err.Error(), "loops") {
		t.Errorf("expected loop error for self-looping leaf with forged totalNodes, got %v", err)
	}

	// Two-node leaf cycle (1 -> 2 -> 1) with forged totalNodes = 0xffffffff must fail immediately.
	cycleBuf := make([]byte, 3*512)
	binary.BigEndian.PutUint32(cycleBuf[24:], 1)
	binary.BigEndian.PutUint16(cycleBuf[32:], 512)
	binary.BigEndian.PutUint32(cycleBuf[36:], 0xffffffff)
	binary.BigEndian.PutUint32(cycleBuf[512:], 2)   // node 1 -> 2
	cycleBuf[512+8] = 0xff                          // leaf
	binary.BigEndian.PutUint32(cycleBuf[1024:], 1)  // node 2 -> 1
	cycleBuf[1024+8] = 0xff                         // leaf
	cycleFork := &hfsFork{
		v:       &hfsVolume{disk: bytes.NewReader(cycleBuf), size: int64(len(cycleBuf)), blockSize: 512},
		size:    int64(len(cycleBuf)),
		extents: []hfsExtent{{start: 0, count: 3}},
	}
	if err := hfsWalkLeaves(cycleFork, noop); err == nil || !strings.Contains(err.Error(), "loops") {
		t.Errorf("expected loop error for 2-node leaf cycle with forged totalNodes, got %v", err)
	}
}

func TestHFSRejectsNegativeForkSizeAndBadBlockSize(t *testing.T) {
	// Huge power-of-two blockSize with an otherwise valid catalog size.
	img := make([]byte, 2048)
	binary.BigEndian.PutUint32(img[1024+40:], 0x80000000)
	binary.BigEndian.PutUint64(img[1024+272:], 4096)
	if _, err := openHFS(bytes.NewReader(img), int64(len(img))); err == nil || !strings.Contains(err.Error(), "bad block size") {
		t.Errorf("expected bad block size error, got %v", err)
	}

	// Negative catalog logical size (MSB set).
	img = make([]byte, 2048)
	binary.BigEndian.PutUint32(img[1024+40:], 512)
	binary.BigEndian.PutUint64(img[1024+272:], 1<<63)
	if _, err := openHFS(bytes.NewReader(img), int64(len(img))); err == nil {
		t.Error("expected error for negative catalog size")
	}

	// Negative attr fork size does not panic.
	attr := &hfsAttr{name: "bad", fork: &hfsFork{size: -1}}
	if _, err := attr.attrValue(); err == nil {
		t.Error("expected error for negative attr fork size")
	}

	// Negative fork ReadAt returns error.
	fk := &hfsFork{size: -5}
	var buf [8]byte
	if _, err := fk.ReadAt(buf[:], 0); err == nil {
		t.Error("expected error for negative fork ReadAt")
	}

	// checkSpace rejects negative or overflowing need values.
	if err := checkSpace(filepath.Join(t.TempDir(), "out"), -1); err == nil {
		t.Error("expected error for negative need")
	}
	if err := checkSpace(filepath.Join(t.TempDir(), "out"), (1<<63)-1); err == nil {
		t.Error("expected error for overflowing need")
	}
}

func TestHFSExtractPreventsCyclesAndSymlinkEscapes(t *testing.T) {
	be := binary.BigEndian
	const bs = 512
	const nodeSize = 2048

	// Collect catalog records to write into leaf nodes.
	type catRec struct {
		key  []byte
		data []byte
	}
	makeKey := func(parent uint32, name string) []byte {
		u := utf16.Encode([]rune(name))
		k := make([]byte, 8+2*len(u))
		be.PutUint16(k[0:], uint16(len(k)-2))
		be.PutUint32(k[2:], parent)
		be.PutUint16(k[6:], uint16(len(u)))
		for i, c := range u {
			be.PutUint16(k[8+2*i:], c)
		}
		return k
	}
	makeFolder := func(id uint32) []byte {
		d := make([]byte, 88)
		be.PutUint16(d[0:], 1)
		be.PutUint32(d[8:], id)
		be.PutUint16(d[42:], 0o040755)
		return d
	}
	makeFile := func(id uint32, kind string, block uint32, size uint64) []byte {
		d := make([]byte, 248)
		be.PutUint16(d[0:], 2)
		be.PutUint32(d[8:], id)
		be.PutUint16(d[42:], 0o100644)
		copy(d[48:56], kind)
		be.PutUint64(d[88:], size)
		if size > 0 {
			blocks := uint32((size + bs - 1) / bs)
			be.PutUint32(d[88+12:], blocks)
			be.PutUint32(d[88+16:], block)
			be.PutUint32(d[88+20:], blocks)
		}
		return d
	}

	outside := t.TempDir()
	outsideFile := filepath.Join(t.TempDir(), "target.txt")
	if err := os.WriteFile(outsideFile, []byte("original"), 0o644); err != nil {
		t.Fatal(err)
	}

	// Build a raw disk with 512-byte blocks:
	// - blocks 2..3: volume header at offset 1024
	// - blocks 4..15: catalog B-tree (header node 0, leaf node 1, leaf node 2; 3 * 2048 = 12 blocks)
	// - block 16: symlink target (outside dir)
	// - block 17: symlink target (outside file)
	// - block 18: "hello" payload
	// - block 19: "pwned" payload
	disk := make([]byte, 24*bs)
	putBlock := func(blk int, s string) { copy(disk[blk*bs:], []byte(s)) }
	putBlock(16, outside)
	putBlock(17, outsideFile)
	putBlock(18, "hello")
	putBlock(19, "pwned")

	recs1 := []catRec{
		{makeKey(hfsRootID, "dirA"), makeFolder(20)},
		{makeKey(20, "dirB"), makeFolder(21)},
		{makeKey(21, "dirA"), makeFolder(20)}, // cycle back to dirA (id 20)
		{makeKey(hfsRootID, "ok.txt"), makeFile(30, "", 18, 5)},
	}
	recs2 := []catRec{
		{makeKey(hfsRootID, "escape"), makeFile(31, "slnkrhap", 16, uint64(len(outside)))},
		{makeKey(hfsRootID, "escape"), makeFolder(33)}, // colliding duplicate sibling targeting outside dir
		{makeKey(hfsRootID, "filelink"), makeFile(32, "slnkrhap", 17, uint64(len(outsideFile)))},
		{makeKey(33, "pwned.txt"), makeFile(34, "", 19, 5)},
	}
	writeLeaf := func(buf []byte, next uint32, recs []catRec) {
		be.PutUint32(buf[0:], next)
		buf[8] = 0xff
		be.PutUint16(buf[10:], uint16(len(recs)))
		off := 14
		for i, r := range recs {
			be.PutUint16(buf[nodeSize-2*(i+1):], uint16(off))
			copy(buf[off:], r.key)
			off += len(r.key)
			if off&1 != 0 {
				off++
			}
			copy(buf[off:], r.data)
			off += len(r.data)
		}
		be.PutUint16(buf[nodeSize-2*(len(recs)+1):], uint16(off))
	}

	// Catalog B-tree: node 0 = header, node 1 = leaf 1, node 2 = leaf 2.
	cat := make([]byte, 3*nodeSize)
	be.PutUint32(cat[24:], 1)
	be.PutUint16(cat[32:], nodeSize)
	be.PutUint32(cat[36:], 3)
	writeLeaf(cat[nodeSize:2*nodeSize], 2, recs1)
	writeLeaf(cat[2*nodeSize:3*nodeSize], 0, recs2)
	copy(disk[4*bs:], cat)

	// Volume header at offset 1024 (block 2).
	hdr := disk[1024 : 1024+512]
	copy(hdr[0:2], "H+")
	be.PutUint32(hdr[40:], bs)
	be.PutUint32(hdr[44:], uint32(len(disk)/bs))
	// Catalog fork spans blocks 4..15 (12 blocks).
	be.PutUint64(hdr[272:], uint64(len(cat)))
	be.PutUint32(hdr[272+12:], uint32(len(cat)/bs))
	be.PutUint32(hdr[272+16:], 4)
	be.PutUint32(hdr[272+20:], uint32(len(cat)/bs))

	v, err := openHFS(bytes.NewReader(disk), int64(len(disk)))
	if err != nil {
		t.Fatalf("openHFS: %v", err)
	}
	dest := filepath.Join(t.TempDir(), "out")
	if err := v.extract(dest, nil); err != nil {
		t.Fatalf("extract: %v", err)
	}
	if b, err := os.ReadFile(filepath.Join(dest, "ok.txt")); err != nil || string(b) != "hello" {
		t.Fatalf("ok.txt = %q, %v; want hello", b, err)
	}

	// Verify colliding symlink + folder and colliding symlink + regular file cannot escape.
	u := &hfsUnpack{
		v:        v,
		children: map[uint32][]*hfsEntry{},
		inodes:   map[uint32]*hfsEntry{},
		dirs:     map[uint32]*hfsEntry{},
	}
	// Duplicate sibling name "escape" (symlink followed by folder) should be ignored,
	// and writeFile with O_NOFOLLOW must refuse writing through an existing symlink.
	if err := os.MkdirAll(dest, 0o755); err != nil {
		t.Fatal(err)
	}
	colFile := filepath.Join(dest, "filelink")
	if err := u.writeFile(&hfsEntry{id: 34, name: "filelink", data: makeFile(34, "", 9, 5)[88:168]}, colFile); err == nil {
		t.Fatalf("expected O_NOFOLLOW error when writing over symlink %s", colFile)
	}
	if got, err := os.ReadFile(outsideFile); err != nil || string(got) != "original" {
		t.Fatalf("outsideFile was modified: %q, %v", got, err)
	}
	if _, err := os.Stat(filepath.Join(outside, "pwned.txt")); err == nil {
		t.Fatal("escape symlink allowed creating pwned.txt outside dest")
	}

	// Independently verify Lstat directory-symlink rejection when a symlink already exists
	// on disk for a non-colliding catalog folder (dirA).
	dest2 := filepath.Join(t.TempDir(), "out2")
	if err := os.MkdirAll(dest2, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(outside, filepath.Join(dest2, "dirA")); err != nil {
		t.Fatal(err)
	}
	if err := v.extract(dest2, nil); err == nil || !strings.Contains(err.Error(), "not a directory") {
		t.Fatalf("expected not a directory error for symlinked dirA, got %v", err)
	}
	// Verify cyclic need() terminates cleanly (3 entries * 4096 = 12288, stopping before re-entering dirA).
	u.children[hfsRootID] = []*hfsEntry{{id: 20, parent: hfsRootID, name: "dirA", folder: true}}
	u.children[20] = []*hfsEntry{{id: 21, parent: 20, name: "dirB", folder: true}}
	u.children[21] = []*hfsEntry{{id: 20, parent: 21, name: "dirA", folder: true}}
	if got := u.need(map[string]bool{}); got != 12288 {
		t.Fatalf("cyclic need() = %d; want 12288", got)
	}
}
