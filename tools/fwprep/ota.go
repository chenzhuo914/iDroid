// SPDX-License-Identifier: GPL-3.0-or-later

package main

// Install from an OTA update, for a model Apple publishes no IPSW of (the Apple TV): the
// update is an AEA archive of one Apple Archive stream (aar.go), cut into "extract" segments.
// What install reads of it: the device tree under AssetData/boot, and the System volume's
// files, in AssetData/payloadv2's payload.NNN (each a pbz stream of an archive of files)
// with its hard links in links.txt ("=" names a file, "+" another name of it).

import (
	"bytes"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path"
	"path/filepath"
	"regexp"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
)

var otaPayload = regexp.MustCompile(`^AssetData/payloadv2/payload\.[0-9]{3}$`)

const (
	otaDeviceTreeDir = "AssetData/boot/Firmware/all_flash/"
	otaLinks         = "AssetData/payloadv2/links.txt"
)

// otaSegments reads the inner stream: the data of the outer archive's extract segments.
type otaSegments struct {
	outer *aaReader
	cur   io.Reader
}

func (s *otaSegments) Read(p []byte) (int, error) {
	for {
		if s.cur != nil {
			n, err := s.cur.Read(p)
			if err == io.EOF {
				s.cur = nil
				if n > 0 {
					return n, nil
				}
				continue
			}
			return n, err
		}
		e, err := s.outer.Next()
		if err != nil {
			return 0, err // io.EOF after the last segment
		}
		if e.op != 'E' || e.size("DAT") == 0 {
			continue
		}
		r, _, err := s.outer.Blob("DAT")
		if err != nil {
			return 0, err
		}
		s.cur = r
	}
}

// extractOTA writes the System volume of the OTA into dest, and its device tree of this name,
// unless "", to treePath.
func extractOTA(im *image, treeName, treePath, dest string, opts otaOptions, progress func(files, bytes int64)) error {
	if err := os.MkdirAll(dest, 0o755); err != nil {
		return err
	}
	oldMask := syscall.Umask(extractMask)
	defer syscall.Umask(oldMask)

	w := &otaWriter{otaOptions: opts, dest: dest, sem: make(chan struct{}, workers)}
	done := make(chan struct{})
	var reporter sync.WaitGroup
	if progress != nil {
		reporter.Go(func() {
			for {
				select {
				case <-done:
					return
				case <-tick():
					progress(w.files.Load(), w.bytes.Load())
				}
			}
		})
	}
	defer func() {
		close(done)
		if progress != nil {
			reporter.Wait()
			progress(w.files.Load(), w.bytes.Load())
		}
	}()
	defer w.wg.Wait()

	inner := newAAReader(&otaSegments{outer: newAAReader(io.NewSectionReader(im.source, 0, im.size))})
	var links []byte
	gotTree, payloads := false, 0
	for {
		e, err := inner.Next()
		if err == io.EOF {
			break
		}
		if err != nil {
			return fmt.Errorf("%s: %w", im.path, err)
		}
		if e.typ != 'F' {
			continue
		}
		switch {
		case treeName != "" && e.path == otaDeviceTreeDir+treeName:
			r, _, err := inner.Blob("DAT")
			if err != nil {
				return err
			}
			if err := writeFileFrom(treePath, r); err != nil {
				return err
			}
			gotTree = true
		case e.path == otaLinks:
			r, _, err := inner.Blob("DAT")
			if err != nil {
				return err
			}
			if links, err = io.ReadAll(r); err != nil {
				return err
			}
		case otaPayload.MatchString(e.path):
			r, _, err := inner.Blob("DAT")
			if err != nil {
				return err
			}
			if err := w.payload(r); err != nil {
				return fmt.Errorf("%s: %w", path.Base(e.path), err)
			}
			payloads++
		}
	}
	if err := w.wait(); err != nil {
		return err
	}
	if treeName != "" && !gotTree {
		return fmt.Errorf("%s: no %s", im.path, treeName)
	}
	if payloads == 0 || links == nil {
		return fmt.Errorf("%s: no System volume payload", im.path)
	}
	if err := w.links(links); err != nil {
		return err
	}
	return w.finish()
}

func writeFileFrom(name string, r io.Reader) error {
	f, err := os.OpenFile(name, os.O_WRONLY|os.O_CREATE|os.O_TRUNC, 0o600)
	if err != nil {
		return err
	}
	if _, err := io.Copy(f, r); err != nil {
		f.Close()
		return err
	}
	return f.Close()
}

type otaOptions struct {
	skip       func(rel string) bool   // not to be written
	afterWrite func(path string) error // once the file is complete, before its other names
}

type otaWriter struct {
	otaOptions
	dest  string
	dirs  []dirMode
	sem   chan struct{}
	wg    sync.WaitGroup
	fail  atomic.Pointer[error]
	files atomic.Int64
	bytes atomic.Int64
	buf   [1 << 20]byte
}

func (w *otaWriter) payload(r io.Reader) error {
	p, err := newPBZReader(r, decodeBlock, 2*workers)
	if err != nil {
		return err
	}
	defer p.Close()
	a := newAAReader(p)
	for {
		e, err := a.Next()
		if err == io.EOF {
			return nil
		}
		if err != nil {
			return err
		}
		if err := w.entry(a, e); err != nil {
			return err
		}
		if errp := w.fail.Load(); errp != nil {
			return *errp
		}
	}
}

// safeRel is the archive path as a relative path that stays in the root.
func safeRel(p string) (string, error) {
	if p == "" {
		return "", nil
	}
	clean := path.Clean(p)
	if path.IsAbs(p) || clean != p || clean == "." || clean == ".." || strings.HasPrefix(clean, "../") || strings.ContainsRune(p, 0) {
		return "", fmt.Errorf("unsafe path %q", p)
	}
	return clean, nil
}

func rejectSymlinkParents(root, rel string) error {
	cur := root
	parts := strings.Split(rel, "/")
	for i := 0; i < len(parts)-1; i++ {
		cur = filepath.Join(cur, parts[i])
		fi, err := os.Lstat(cur)
		if err != nil {
			if os.IsNotExist(err) {
				return nil
			}
			return err
		}
		if fi.Mode()&os.ModeSymlink != 0 {
			return fmt.Errorf("%s: symlink parent %q", rel, parts[i])
		}
	}
	return nil
}

// entryMode is the entry's mode, set-ID bits and all, as unixMode is an APFS file's.
func entryMode(e *aaEntry, def uint32) fs.FileMode {
	m := def
	if e.hasMode {
		m = e.mode
	}
	mode := fs.FileMode(m & 0o777)
	for bit, special := range map[uint32]fs.FileMode{0o4000: fs.ModeSetuid, 0o2000: fs.ModeSetgid, 0o1000: fs.ModeSticky} {
		if m&bit != 0 {
			mode |= special
		}
	}
	return mode
}

func (w *otaWriter) entry(a *aaReader, e *aaEntry) error {
	rel, err := safeRel(e.path)
	if err != nil {
		return err
	}
	if rel == "" || (w.skip != nil && w.skip(rel)) {
		return nil
	}
	if err := rejectSymlinkParents(w.dest, rel); err != nil {
		return err
	}
	p := filepath.Join(w.dest, rel)
	switch e.typ {
	case 'D':
		mode := entryMode(e, 0o755) | 0o700
		err := os.Mkdir(p, mode)
		if err != nil {
			if os.IsExist(err) {
				fi, lerr := os.Lstat(p)
				if lerr != nil || !fi.IsDir() {
					return fmt.Errorf("%s: existing entry is not a directory", rel)
				}
			} else {
				return err
			}
		}
		if err != nil || mode&extractMask != 0 {
			w.dirs = append(w.dirs, dirMode{path: p, mode: mode})
		}
	case 'L':
		os.Remove(p)
		return os.Symlink(e.link, p)
	case 'F':
		mode := entryMode(e, 0o644) | 0o600
		out, err := os.OpenFile(p, os.O_WRONLY|os.O_CREATE|os.O_TRUNC|syscall.O_NOFOLLOW, mode)
		if err != nil {
			return err
		}
		if n := e.size("DAT"); n > 0 {
			r, _, err := a.Blob("DAT")
			if err == nil {
				_, err = io.CopyBuffer(out, r, w.buf[:])
			}
			if err != nil {
				out.Close()
				return fmt.Errorf("%s: %w", rel, err)
			}
			w.bytes.Add(int64(n))
		}
		if err := out.Chmod(mode); err != nil {
			out.Close()
			return err
		}
		if err := out.Close(); err != nil {
			return err
		}
		w.files.Add(1)
		if w.afterWrite != nil {
			w.sem <- struct{}{}
			w.wg.Go(func() {
				defer func() { <-w.sem }()
				if err := w.afterWrite(p); err != nil {
					err = fmt.Errorf("%s: %w", rel, err)
					w.fail.CompareAndSwap(nil, &err)
				}
			})
		}
	default:
		// Devices, sockets, pipes: none belong in a root that is a host directory.
	}
	return nil
}

func (w *otaWriter) wait() error {
	w.wg.Wait()
	if errp := w.fail.Load(); errp != nil {
		return *errp
	}
	return nil
}

func (w *otaWriter) links(list []byte) error {
	var from string
	for line := range bytes.SplitSeq(list, []byte{'\n'}) {
		if len(line) < 2 {
			continue
		}
		rel, err := safeRel(string(line[1:]))
		if err != nil {
			return fmt.Errorf("links.txt: %w", err)
		}
		switch line[0] {
		case '=':
			from = rel
		case '+':
			if from == "" || (w.skip != nil && (w.skip(rel) || w.skip(from))) {
				continue
			}
			if err := rejectSymlinkParents(w.dest, from); err != nil {
				return fmt.Errorf("links.txt: %w", err)
			}
			if err := rejectSymlinkParents(w.dest, rel); err != nil {
				return fmt.Errorf("links.txt: %w", err)
			}
			if err := linkOrCopy(filepath.Join(w.dest, from), filepath.Join(w.dest, rel)); err != nil {
				return fmt.Errorf("links.txt: %s: %w", rel, err)
			}
		default:
			return fmt.Errorf("links.txt: unknown line %q", line)
		}
	}
	return nil
}

func (w *otaWriter) finish() error {
	for i := len(w.dirs) - 1; i >= 0; i-- {
		if err := os.Chmod(w.dirs[i].path, w.dirs[i].mode); err != nil {
			return err
		}
	}
	return nil
}

// otaInstallOptions are installOptions' for an OTA: the cache files rebased as they come.
func otaInstallOptions(dest string) otaOptions {
	host := HostOptions()
	prefix := iosCacheDir + "/"
	return otaOptions{
		skip: func(rel string) bool {
			if rel == ".file" {
				return true
			}
			name, ok := strings.CutPrefix(rel, prefix)
			return ok && !strings.Contains(name, "/") && discardCacheFile(name)
		},
		afterWrite: func(p string) error {
			name, ok := strings.CutPrefix(p, filepath.Join(dest, iosCacheDir)+"/")
			if ok && cacheFileName.MatchString(name) {
				return prepareCacheFile(p, host, false)
			}
			return nil
		},
	}
}

// otaCmd looks into an OTA: its System volume to a directory, and the device tree of this
// name, when given, beside it.
func otaCmd(args []string) error {
	if len(args) < 2 || len(args) > 3 {
		usage()
	}
	tree, treePath := "", ""
	if len(args) == 3 {
		tree, treePath = args[2], filepath.Join(filepath.Dir(filepath.Clean(args[1])), args[2])
	}
	im, err := openImage(args[0])
	if err != nil {
		return err
	}
	defer im.Close()
	return extractOTA(im, tree, treePath, args[1], otaOptions{}, progressBytes)
}
