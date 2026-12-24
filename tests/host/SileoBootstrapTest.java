// SPDX-License-Identifier: GPL-3.0-or-later

package dev.idroid.panel;

import java.io.ByteArrayOutputStream;
import java.io.File;
import java.io.FileOutputStream;
import java.io.IOException;
import java.io.OutputStream;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.LinkOption;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.Comparator;
import java.util.HashMap;
import java.util.Map;
import java.io.ByteArrayInputStream;
import java.io.FilterInputStream;
import java.security.MessageDigest;
import java.util.Arrays;
import java.util.List;
import java.util.Locale;
import java.util.concurrent.atomic.AtomicBoolean;

public final class SileoBootstrapTest {
    private static void check(boolean ok, String msg) {
        if (!ok) throw new AssertionError(msg);
    }

    private static void writeOctal(byte[] hdr, int off, int len, long val) {
        String oct = Long.toOctalString(val);
        int pad = len - 1 - oct.length();
        for (int i = 0; i < pad; i++) hdr[off + i] = '0';
        for (int i = 0; i < oct.length(); i++) hdr[off + pad + i] = (byte) oct.charAt(i);
        hdr[off + len - 1] = 0;
    }

    private static void writeTarEntry(OutputStream out, String name, int mode, byte type,
                                      String link, byte[] data) throws IOException {
        byte[] hdr = new byte[512];
        byte[] nb = name.getBytes(StandardCharsets.UTF_8);
        System.arraycopy(nb, 0, hdr, 0, Math.min(nb.length, 100));
        writeOctal(hdr, 100, 8, mode);
        writeOctal(hdr, 108, 8, 0);
        writeOctal(hdr, 116, 8, 0);
        writeOctal(hdr, 124, 12, data == null ? 0 : data.length);
        writeOctal(hdr, 136, 12, 1700000000L);
        for (int i = 148; i < 156; i++) hdr[i] = ' ';
        hdr[156] = type;
        if (link != null) {
            byte[] lb = link.getBytes(StandardCharsets.UTF_8);
            System.arraycopy(lb, 0, hdr, 157, Math.min(lb.length, 100));
        }
        System.arraycopy("ustar\0".getBytes(StandardCharsets.US_ASCII), 0, hdr, 257, 6);
        System.arraycopy("00".getBytes(StandardCharsets.US_ASCII), 0, hdr, 263, 2);
        long sum = 0;
        for (byte b : hdr) sum += (b & 0xff);
        writeOctal(hdr, 148, 7, sum);
        hdr[155] = ' ';
        out.write(hdr);
        if (data != null && data.length > 0) {
            out.write(data);
            int pad = (512 - (data.length % 512)) % 512;
            if (pad > 0) out.write(new byte[pad]);
        }
    }

    private static byte[] pax(String field) {
        String suffix = " " + field + "\n";
        int n = suffix.getBytes(StandardCharsets.UTF_8).length;
        int size = n + 1;
        while (size != n + Integer.toString(size).length()) size = n + Integer.toString(size).length();
        return (size + suffix).getBytes(StandardCharsets.UTF_8);
    }

    private static final String LONG = "资源/" + String.join("", java.util.Collections.nCopies(40, "abc"));

    private static byte[] buildSampleTar(String markerPayload) throws IOException {
        ByteArrayOutputStream raw = new ByteArrayOutputStream();
        try (OutputStream gz = raw) {
            writeTarEntry(gz, "bin/sh", 0755, (byte) '0', null, "#!/bin/sh\n".getBytes(StandardCharsets.UTF_8));
            writeTarEntry(gz, "etc/readonly.conf", 0440, (byte) '0', null, "cfg=1\n".getBytes(StandardCharsets.UTF_8));
            writeTarEntry(gz, "etc/apt/sources.list.d/sileo.sources", 0644, (byte) '0', null,
                    "Types: deb\nURIs: https://repo.chariz.com/\n".getBytes(StandardCharsets.UTF_8));
            writeTarEntry(gz, "usr/bin/bundled-tool", 0755, (byte) '0', null,
                    markerPayload.getBytes(StandardCharsets.UTF_8));
            // Deliberately lack trailing blank line before virtual package append to test repair.
            writeTarEntry(gz, "Library/dpkg/status", 0644, (byte) '0', null,
                    ("Package: launchctl\nStatus: install ok installed\nVersion: 1.0\n"
                     + "Package: dpkg\nStatus: install ok installed\nVersion: 1.22.0")
                            .getBytes(StandardCharsets.UTF_8));
            writeTarEntry(gz, "Applications/Sileo.app/Sileo", 0755, (byte) '0', null,
                    "sileo-main".getBytes(StandardCharsets.UTF_8));
            writeTarEntry(gz, "../escape.txt", 0644, (byte) '0', null,
                    "bad".getBytes(StandardCharsets.UTF_8));
            writeTarEntry(gz, "Pax", 0644, (byte) 'x', null, pax("path=" + LONG));
            writeTarEntry(gz, "short", 0644, (byte) '0', null, new byte[]{1});
            writeTarEntry(gz, "Pax", 0644, (byte) 'x', null, pax("linkpath=" + LONG));
            writeTarEntry(gz, "alias", 0777, (byte) '2', "short", null);
            gz.write(new byte[1024]);
        }
        return raw.toByteArray();
    }

    private static SileoBootstrap.Archive archive(byte[] tar) {
        return () -> new ByteArrayInputStream(tar);
    }

    private static String sha256(byte[] data) throws Exception {
        StringBuilder hex = new StringBuilder();
        for (byte b : MessageDigest.getInstance("SHA-256").digest(data)) hex.append(String.format("%02x", b & 0xff));
        return hex.toString();
    }

    /** The downloads are kept only as the files fwprep names, and are whole before `ready`. */
    private static void download(Path tmp) throws Exception {
        byte[] a = "bootstrap".getBytes(StandardCharsets.UTF_8), b = "package".getBytes(StandardCharsets.UTF_8);
        List<SileoDownload.Item> items = SileoDownload.parse(
                "a.tar.zst\t" + a.length + "\t" + sha256(a).toUpperCase(Locale.ROOT) + "\thttps://one.invalid/a\n"
                + "b.deb\t" + b.length + "\t" + sha256(b) + "\thttps://two.invalid/b\n");
        check(items.size() == 2 && items.get(1).url.equals("https://two.invalid/b"), "listing parsed");
        String notHex = String.join("", java.util.Collections.nCopies(64, "z"));
        for (String bad : new String[] {"", "x\t1\t" + sha256(a) + "\thttp://plain.invalid/x\n",
                "../x\t1\t" + sha256(a) + "\thttps://one.invalid/x\n", "x\tmany\t" + sha256(a) + "\thttps://one.invalid/x\n",
                "x\t-1\t" + sha256(a) + "\thttps://one.invalid/x\n", "\t1\t" + sha256(a) + "\thttps://one.invalid/x\n",
                "x\t1\t" + notHex + "\thttps://one.invalid/x\n"}) {
            try {
                SileoDownload.parse(bad);
                throw new AssertionError("accepted listing: " + bad);
            } catch (IOException expected) { }
        }

        File dir = SileoDownload.dir(tmp.toFile());
        AtomicBoolean cancelled = new AtomicBoolean();
        long[] last = new long[2];
        SileoDownload.Progress progress = (done, total) -> { last[0] = done; last[1] = total; };
        check(SileoDownload.archive(new File("fwprep"), dir) == null, "no archive before a download");

        // Another file under the same URL is not kept, and nothing is ready.
        try {
            SileoDownload.fetch(items, dir, url -> new ByteArrayInputStream(
                    url.endsWith("/a") ? a : "PACKAGE".getBytes(StandardCharsets.UTF_8)), progress, cancelled);
            throw new AssertionError("changed package accepted");
        } catch (IOException expected) { }
        check(new File(dir, "a.tar.zst").isFile(), "checked file kept");
        check(!new File(dir, "b.deb").exists() && !new File(dir, "b.deb.part").exists(), "changed package discarded");
        check(!SileoDownload.ready(dir), "not ready after a failed check");
        for (byte[] wrongSize : new byte[][] {"pack".getBytes(StandardCharsets.UTF_8), "package+".getBytes(StandardCharsets.UTF_8)}) {
            try {
                SileoDownload.fetch(items, dir, url -> new ByteArrayInputStream(url.endsWith("/a") ? a : wrongSize),
                        progress, cancelled);
                throw new AssertionError("wrong size accepted");
            } catch (IOException expected) { }
        }

        // What is already there and checked is not fetched again.
        int[] opened = {0};
        SileoDownload.fetch(items, dir, url -> {
            opened[0]++;
            check(url.endsWith("/b"), "only the missing file is fetched");
            return new ByteArrayInputStream(b);
        }, progress, cancelled);
        check(opened[0] == 1 && SileoDownload.ready(dir), "ready after both are checked");
        check(last[0] == a.length + b.length && last[1] == last[0], "progress reaches the total");
        check(Arrays.equals(b, SileoBootstrap.readAll(new File(dir, "b.deb"))), "package stored");

        // Downloads fwprep refused are fetched again from Settings, only the file that is wrong.
        Files.write(new File(dir, "b.deb").toPath(), "changed".getBytes(StandardCharsets.UTF_8));
        SileoDownload.reject(dir);
        check(!SileoDownload.ready(dir) && SileoDownload.archive(new File("fwprep"), dir) == null,
                "rejected downloads are not ready");
        opened[0] = 0;
        SileoDownload.fetch(items, dir, url -> {
            opened[0]++;
            check(url.endsWith("/b"), "only the changed file is fetched again");
            return new ByteArrayInputStream(b);
        }, progress, cancelled);
        check(opened[0] == 1 && SileoDownload.ready(dir), "ready again after the retry");
        check(Arrays.equals(b, SileoBootstrap.readAll(new File(dir, "b.deb"))), "changed package replaced");

        cancelled.set(true);
        check(new File(dir, "b.deb").delete(), "remove package");
        try {
            SileoDownload.fetch(items, dir, url -> new ByteArrayInputStream(b), progress, cancelled);
            throw new AssertionError("cancelled download completed");
        } catch (java.io.InterruptedIOException expected) { }
        check(!SileoDownload.ready(dir), "not ready after a cancelled download");
        SileoDownload.clear(dir);
        check(!dir.exists(), "downloads removed");
    }

    private static void deleteTree(Path root) throws IOException {
        if (!Files.exists(root, LinkOption.NOFOLLOW_LINKS)) return;
        Files.walk(root).sorted(Comparator.reverseOrder()).forEach(p -> {
            try { Files.deleteIfExists(p); } catch (IOException ignored) { }
        });
    }

    public static void main(String[] args) throws Exception {
        Path tmp = Files.createTempDirectory("sileo-bootstrap-test");
        try {
            // A header cut short is not a zero-filled terminator.
            try {
                SileoBootstrap.extractTar(new ByteArrayInputStream(new byte[100]),
                        tmp.resolve("truncated-tar").toFile(), SileoBootstrap::setPosixMode);
                throw new AssertionError("truncated tar header accepted");
            } catch (java.io.EOFException expected) { }
            // An unresolved hard-link source doesn't prevent the next regular file from unpacking.
            Path hardLinkRoot = Files.createDirectory(tmp.resolve("hard-link-root"));
            Files.createSymbolicLink(hardLinkRoot.resolve("source"), hardLinkRoot.resolve("missing"));
            Path existing = Files.write(hardLinkRoot.resolve("alias"), new byte[]{7});
            ByteArrayOutputStream hardLinkTar = new ByteArrayOutputStream();
            writeTarEntry(hardLinkTar, "alias", 0644, (byte) '1', "source", null);
            writeTarEntry(hardLinkTar, "later", 0644, (byte) '0', null, new byte[]{9});
            hardLinkTar.write(new byte[1024]);
            SileoBootstrap.extractTar(new ByteArrayInputStream(hardLinkTar.toByteArray()),
                    hardLinkRoot.toFile(), SileoBootstrap::setPosixMode);
            check(Arrays.equals(Files.readAllBytes(existing), new byte[]{7}), "unresolved link preserves destination");
            check(Arrays.equals(Files.readAllBytes(hardLinkRoot.resolve("later")), new byte[]{9}),
                    "later regular file extracted");

            // Symlink at .new temp path must not redirect writes outside destRoot.
            Path outsideFile = Files.write(tmp.resolve("outside.txt"), "original".getBytes(StandardCharsets.UTF_8));
            Path symTempRoot = Files.createDirectory(tmp.resolve("sym-temp-root"));
            ByteArrayOutputStream symTempTar = new ByteArrayOutputStream();
            writeTarEntry(symTempTar, "evil.new", 0777, (byte) '2', "../outside.txt", null);
            writeTarEntry(symTempTar, "evil", 0644, (byte) '0', null, "safe".getBytes(StandardCharsets.UTF_8));
            symTempTar.write(new byte[1024]);
            SileoBootstrap.extractTar(new ByteArrayInputStream(symTempTar.toByteArray()),
                    symTempRoot.toFile(), SileoBootstrap::setPosixMode);
            check("original".equals(new String(Files.readAllBytes(outsideFile), StandardCharsets.UTF_8)),
                    "symlink .new temp file must not overwrite target");
            check("safe".equals(new String(Files.readAllBytes(symTempRoot.resolve("evil")), StandardCharsets.UTF_8)),
                    "regular file written cleanly inside root");

            // Existing empty directory at .new temp path must fail instead of being silently deleted.
            Path dirTempRoot = Files.createDirectory(tmp.resolve("dir-temp-root"));
            ByteArrayOutputStream dirTempTar = new ByteArrayOutputStream();
            writeTarEntry(dirTempTar, "keep.new/", 0755, (byte) '5', null, null);
            writeTarEntry(dirTempTar, "keep", 0644, (byte) '0', null, "data".getBytes(StandardCharsets.UTF_8));
            dirTempTar.write(new byte[1024]);
            try {
                SileoBootstrap.extractTar(new ByteArrayInputStream(dirTempTar.toByteArray()),
                        dirTempRoot.toFile(), SileoBootstrap::setPosixMode);
                throw new AssertionError("existing directory at .new temp path was overwritten");
            } catch (IOException expected) { }
            check(Files.isDirectory(dirTempRoot.resolve("keep.new"), LinkOption.NOFOLLOW_LINKS),
                    "existing directory at .new temp path survived");

            // Negative GNU base-256 entry size must throw IOException.
            byte[] negHdr = new byte[512];
            System.arraycopy("neg".getBytes(StandardCharsets.UTF_8), 0, negHdr, 0, 3);
            for (int i = 124; i < 136; i++) negHdr[i] = (byte) 0xff;
            negHdr[156] = '0';
            ByteArrayOutputStream negTar = new ByteArrayOutputStream();
            negTar.write(negHdr);
            negTar.write(new byte[1024]);
            try {
                SileoBootstrap.extractTar(new ByteArrayInputStream(negTar.toByteArray()),
                        Files.createDirectory(tmp.resolve("neg-tar-root")).toFile(),
                        SileoBootstrap::setPosixMode);
                throw new AssertionError("negative tar entry size accepted");
            } catch (IOException expected) { }

            // Entry with NUL byte in PAX path is skipped cleanly.
            Path nulRoot = Files.createDirectory(tmp.resolve("nul-tar-root"));
            ByteArrayOutputStream nulTar = new ByteArrayOutputStream();
            writeTarEntry(nulTar, "Pax", 0644, (byte) 'x', null, pax("path=bad\0name"));
            writeTarEntry(nulTar, "ignored", 0644, (byte) '0', null, new byte[]{1});
            writeTarEntry(nulTar, "good", 0644, (byte) '0', null, new byte[]{5});
            nulTar.write(new byte[1024]);
            SileoBootstrap.extractTar(new ByteArrayInputStream(nulTar.toByteArray()),
                    nulRoot.toFile(), SileoBootstrap::setPosixMode);
            check(!Files.exists(nulRoot.resolve("ignored")), "NUL entry skipped");
            check(Arrays.equals(Files.readAllBytes(nulRoot.resolve("good")), new byte[]{5}),
                    "entry after NUL path extracted");

            // Rejected hard links (traversal, symlink outside root, NUL linkpath) and NUL symlinks
            // must preserve existing destinations, avoid creating parent dirs, and keep unpacking.
            Path badLinkRoot = Files.createDirectory(tmp.resolve("bad-link-root"));
            Path outsideTarget = Files.write(tmp.resolve("outside-hardlink.txt"),
                    "secret".getBytes(StandardCharsets.UTF_8));
            Files.createSymbolicLink(badLinkRoot.resolve("ext-sym"), outsideTarget);
            Path keepTrav = Files.write(badLinkRoot.resolve("keep-trav"), new byte[]{11});
            Path keepExt = Files.write(badLinkRoot.resolve("keep-ext"), new byte[]{12});
            Path keepNulHard = Files.write(badLinkRoot.resolve("keep-nul-hard"), new byte[]{13});
            Path keepNulSym = Files.write(badLinkRoot.resolve("keep-nul-sym"), new byte[]{14});
            ByteArrayOutputStream badLinkTar = new ByteArrayOutputStream();
            writeTarEntry(badLinkTar, "keep-trav", 0644, (byte) '1', "../outside-hardlink.txt", null);
            writeTarEntry(badLinkTar, "keep-ext", 0644, (byte) '1', "ext-sym", null);
            writeTarEntry(badLinkTar, "ghost-dir/nope", 0644, (byte) '1', "ext-sym", null);
            writeTarEntry(badLinkTar, "Pax", 0644, (byte) 'x', null, pax("linkpath=bad\0target"));
            writeTarEntry(badLinkTar, "keep-nul-hard", 0644, (byte) '1', "x", null);
            writeTarEntry(badLinkTar, "Pax", 0644, (byte) 'x', null, pax("linkpath=bad\0sym"));
            writeTarEntry(badLinkTar, "keep-nul-sym", 0777, (byte) '2', "x", null);
            writeTarEntry(badLinkTar, "after-bad-links", 0644, (byte) '0', null, new byte[]{15});
            badLinkTar.write(new byte[1024]);
            SileoBootstrap.extractTar(new ByteArrayInputStream(badLinkTar.toByteArray()),
                    badLinkRoot.toFile(), SileoBootstrap::setPosixMode);
            check(Arrays.equals(Files.readAllBytes(keepTrav), new byte[]{11}),
                    "traversal hard link preserves existing destination");
            check(Arrays.equals(Files.readAllBytes(keepExt), new byte[]{12}),
                    "outside-symlink hard link preserves existing destination");
            check(!Files.exists(badLinkRoot.resolve("ghost-dir"), LinkOption.NOFOLLOW_LINKS),
                    "rejected hard link does not create parent directory");
            check(Arrays.equals(Files.readAllBytes(keepNulHard), new byte[]{13}),
                    "NUL hard linkpath preserves existing destination");
            check(Arrays.equals(Files.readAllBytes(keepNulSym), new byte[]{14}),
                    "NUL symlink target preserves existing destination");
            check(Arrays.equals(Files.readAllBytes(badLinkRoot.resolve("after-bad-links")), new byte[]{15}),
                    "entry after rejected links extracted");

            // GNU base-256 12-byte sizes: reject 64-bit overflow, high-bit negatives whose lower
            // 8 bytes look positive, and sizes whose 512-byte padding overflows long; accept valid ones.
            byte[][] badBase256 = {
                // 2^64 (previously truncated to 0)
                {(byte) 0x80, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0},
                // negative base-256 with positive low 8 bytes (previously truncated to 5)
                {(byte) 0xc0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5},
                // Long.MAX_VALUE (512-byte padding overflows long)
                {(byte) 0x80, 0, 0, 0, 0x7f, (byte) 0xff, (byte) 0xff, (byte) 0xff,
                 (byte) 0xff, (byte) 0xff, (byte) 0xff, (byte) 0xff},
            };
            for (int idx = 0; idx < badBase256.length; idx++) {
                byte[] bHdr = new byte[512];
                System.arraycopy("big".getBytes(StandardCharsets.UTF_8), 0, bHdr, 0, 3);
                System.arraycopy(badBase256[idx], 0, bHdr, 124, 12);
                bHdr[156] = '0';
                ByteArrayOutputStream bTar = new ByteArrayOutputStream();
                bTar.write(bHdr);
                bTar.write(new byte[1024]);
                try {
                    SileoBootstrap.extractTar(new ByteArrayInputStream(bTar.toByteArray()),
                            Files.createDirectory(tmp.resolve("b256-bad-" + idx)).toFile(),
                            SileoBootstrap::setPosixMode);
                    throw new AssertionError("invalid base-256 size accepted: case " + idx);
                } catch (IOException expected) { }
            }
            Path validB256Root = Files.createDirectory(tmp.resolve("b256-ok"));
            byte[] okHdr = new byte[512];
            System.arraycopy("ok".getBytes(StandardCharsets.UTF_8), 0, okHdr, 0, 2);
            okHdr[124] = (byte) 0x80;
            okHdr[135] = 4;
            okHdr[156] = '0';
            ByteArrayOutputStream okB256Tar = new ByteArrayOutputStream();
            okB256Tar.write(okHdr);
            byte[] payloadBlock = new byte[512];
            System.arraycopy("test".getBytes(StandardCharsets.UTF_8), 0, payloadBlock, 0, 4);
            okB256Tar.write(payloadBlock);
            okB256Tar.write(new byte[1024]);
            SileoBootstrap.extractTar(new ByteArrayInputStream(okB256Tar.toByteArray()),
                    validB256Root.toFile(), SileoBootstrap::setPosixMode);
            check("test".equals(new String(Files.readAllBytes(validB256Root.resolve("ok")),
                    StandardCharsets.UTF_8)), "valid GNU base-256 size extracted");

            File root = tmp.resolve("root").toFile();
            SileoBootstrap.Archive apk1 = archive(buildSampleTar("v1"));
            SileoBootstrap.Archive apk2 = archive(buildSampleTar("v2-upgraded"));
            download(tmp);

            // 1. Disabled by default: stock guest environment keeps zero /private/var/jb or /bin/sh.
            SileoBootstrap.installOrRefresh(apk1, root, false);
            check(!new File(root, "private/var/jb").exists(), "stock root has no /private/var/jb");
            check(!Files.exists(new File(root, "bin/sh").toPath(), LinkOption.NOFOLLOW_LINKS),
                    "stock root has no /bin/sh symlink");

            // 2. First opt-in extraction records 0440 restrictive modes, blocks ../ traversal, repairs
            //    dpkg/status blank-line separation, and stages idroid-pkgclient shims.
            File libexec = new File(root, "usr/libexec");
            check(libexec.mkdirs(), "create usr/libexec");
            Files.write(new File(libexec, "idroid-pkgclient").toPath(),
                    "pkgclient-v1".getBytes(StandardCharsets.UTF_8));

            Map<String, Integer> recordedModes = new HashMap<>();
            SileoBootstrap.ModeSetter recorder = (f, mode, dir) -> {
                SileoBootstrap.setPosixMode(f, mode, dir);
                String pth = f.getCanonicalPath();
                if (pth.endsWith(".new")) pth = pth.substring(0, pth.length() - 4);
                recordedModes.put(pth, mode);
            };
            try {
                SileoBootstrap.installOrRefresh(apk1, root, true, (file, mode, dir) -> {
                    if (file.getName().equals("Applications")) throw new IOException("interrupted");
                    recorder.setMode(file, mode, dir);
                });
                throw new AssertionError("expected interruption after dpkg/status");
            } catch (IOException expected) {
                if (!"interrupted".equals(expected.getMessage())) throw expected;
            }
            check(new File(root, "private/var/jb/Library/dpkg/status").isFile(), "partial status");
            check(!SileoBootstrap.isInstalled(root), "partial bootstrap is not ready");
            SileoBootstrap.installOrRefresh(apk1, root, false, recorder);
            check(!SileoBootstrap.isInstalled(root), "disabled boot must not complete extraction");
            SileoBootstrap.installOrRefresh(apk1, root, true, recorder);
            check(new File(root, "private/var/jb/Applications/Sileo.app/Sileo").isFile(), "retried extraction");

            // An archive fwprep did not write whole (close fails) leaves nothing installed.
            File cut = tmp.resolve("cut/root").toFile();
            try {
                SileoBootstrap.installOrRefresh(() -> new FilterInputStream(new ByteArrayInputStream(buildSampleTar("cut"))) {
                    @Override public void close() throws IOException {
                        throw new IOException("fwprep failed");
                    }
                }, cut, true, recorder);
                throw new AssertionError("expected the archive's failure");
            } catch (IOException expected) {
                if (!"fwprep failed".equals(expected.getMessage())) throw expected;
            }
            check(!SileoBootstrap.isInstalled(cut), "failed archive is not an installation");
            SileoBootstrap.installOrRefresh(null, tmp.resolve("none/root").toFile(), true, recorder);
            check(!tmp.resolve("none/root").toFile().exists(), "nothing downloaded, nothing installed");

            File jb = new File(root, "private/var/jb");
            check(SileoBootstrap.isInstalled(root), "bootstrap marked installed");
            SileoBootstrap.installOrRefresh(null, root, true, recorder);
            check(SileoBootstrap.isInstalled(root), "existing install needs no archive");
            check(new File(jb, LONG).isFile(), "UTF-8 PAX path");
            check(LONG.equals(Files.readSymbolicLink(new File(jb, "alias").toPath()).toString()), "PAX linkpath");
            check(!new File(root, "private/var/escape.txt").exists(), "tar traversal blocked");
            File roConf = new File(jb, "etc/readonly.conf");
            check(Integer.valueOf(0440).equals(recordedModes.get(roConf.getCanonicalPath())),
                    "readonly.conf preserves 0440 guest mode");
            check(roConf.canWrite(), "host readonly.conf remains owner-writable for xattrs");

            String status = new String(SileoBootstrap.readAll(new File(jb, "Library/dpkg/status")),
                    StandardCharsets.UTF_8);
            check(status.contains("Version: 99:1.2.0-idroid\n\nPackage: dpkg\n"),
                    "missing blank line between launchctl and dpkg repaired");
            check(status.contains("\n\nPackage: libkrw0-plugin\n"),
                    "virtual package stanzas blank-line separated");
            check("pkgclient-v1".equals(new String(
                    SileoBootstrap.readAll(new File(jb, "Applications/Sileo.app/giveMeRoot")),
                    StandardCharsets.UTF_8)), "giveMeRoot staged");

            // An IPA installed independently with Sileo's bundle ID remains owned by the
            // IPA installer. Bootstrap repair must not rewrite any file in its container.
            File unmanaged = new File(root,
                    "private/var/containers/Bundle/Application/Unmanaged/Sileo.app");
            check(unmanaged.mkdirs(), "create unmanaged Sileo container");
            Files.write(new File(unmanaged, "Info.plist").toPath(),
                    "org.coolstar.SileoStore".getBytes(StandardCharsets.UTF_8));
            Files.write(new File(unmanaged, "giveMeRoot").toPath(),
                    "ipa-owned-helper".getBytes(StandardCharsets.UTF_8));
            SileoBootstrap.installOrRefresh(apk1, root, true, recorder);
            check("ipa-owned-helper".equals(new String(
                    SileoBootstrap.readAll(new File(unmanaged, "giveMeRoot")),
                    StandardCharsets.UTF_8)), "unmanaged Sileo helper preserved on enabled boot");

            // 3. Upgrade preservation: remove Sileo.app, sileo.sources, and bundled-tool, update
            //    idroid-pkgclient and the archive, and verify removed items stay removed while
            //    managed shims (sbreload/ldrestart/launchctl/reboot) update to v2.
            deleteTree(new File(jb, "Applications/Sileo.app").toPath());
            check(new File(jb, "etc/apt/sources.list.d/sileo.sources").delete(), "delete repo");
            check(new File(jb, "usr/bin/bundled-tool").delete(), "delete bundled tool");
            Files.write(new File(libexec, "idroid-pkgclient").toPath(),
                    "pkgclient-v2".getBytes(StandardCharsets.UTF_8));

            SileoBootstrap.installOrRefresh(apk2, root, true, recorder);
            check("ipa-owned-helper".equals(new String(
                    SileoBootstrap.readAll(new File(unmanaged, "giveMeRoot")),
                    StandardCharsets.UTF_8)), "unmanaged Sileo helper preserved on bootstrap refresh");
            check(!new File(jb, "Applications/Sileo.app").exists(),
                    "removed Sileo.app is not restored on upgrade");
            check(!new File(jb, "etc/apt/sources.list.d/sileo.sources").exists(),
                    "removed APT source list is not restored on upgrade");
            check(!new File(jb, "usr/bin/bundled-tool").exists(),
                    "removed package binary is not restored on upgrade");
            check("pkgclient-v2".equals(new String(
                    SileoBootstrap.readAll(new File(jb, "usr/bin/sbreload")),
                    StandardCharsets.UTF_8)), "managed sbreload shim updated to v2");

            // A migration interrupted after moving some plugins resumes without losing them.
            File ti = new File(jb, "usr/lib/TweakInject");
            File dl = new File(jb, "Library/MobileSubstrate/DynamicLibraries");
            check(ti.mkdirs() && dl.mkdirs(), "create split tweak directories");
            Files.write(new File(ti, "AlreadyMoved.dylib").toPath(), "a".getBytes(StandardCharsets.UTF_8));
            Files.write(new File(dl, "Remaining.dylib").toPath(), "b".getBytes(StandardCharsets.UTF_8));
            SileoBootstrap.normalizeTweakInjectLayout(jb, SileoBootstrap::setPosixMode);
            check(Files.isSymbolicLink(dl.toPath()), "DynamicLibraries converted to symlink");
            check(Paths.get("/var/jb/usr/lib/TweakInject").equals(Files.readSymbolicLink(dl.toPath())),
                    "DynamicLibraries points to TweakInject");
            check(new File(ti, "AlreadyMoved.dylib").isFile()
                    && new File(ti, "Remaining.dylib").isFile(), "tweak files retained");

            // 4. Tar extraction refuses entries whose parent resolves through a symlink outside destRoot,
            //    rejects dangling parent symlinks, replaces symlinked directory targets, and never chmods outside.
            File outside = Files.createTempDirectory(tmp, "outside").toFile();
            File tarDest = Files.createTempDirectory(tmp, "tardest").toFile();
            String outsideCanon = outside.getCanonicalPath();
            boolean[] chmodOutside = { false };
            ByteArrayOutputStream evilTar = new ByteArrayOutputStream();
            writeTarEntry(evilTar, "Pax", 0644, (byte) 'x', null, pax("linkpath=" + outside.getAbsolutePath()));
            writeTarEntry(evilTar, "escape", 0777, (byte) '2', "x", null);
            writeTarEntry(evilTar, "escape/pwned", 0644, (byte) '0', null,
                    "bad".getBytes(StandardCharsets.UTF_8));
            writeTarEntry(evilTar, "dangling", 0777, (byte) '2', "/nonexistent-sileo-target", null);
            writeTarEntry(evilTar, "dangling/pwned", 0644, (byte) '0', null,
                    "bad".getBytes(StandardCharsets.UTF_8));
            writeTarEntry(evilTar, "escape", 0755, (byte) '5', null, null);
            writeTarEntry(evilTar, "ok/good", 0644, (byte) '0', null,
                    "ok".getBytes(StandardCharsets.UTF_8));
            evilTar.write(new byte[1024]);
            SileoBootstrap.extractTar(new ByteArrayInputStream(evilTar.toByteArray()), tarDest,
                    (f, m, d) -> {
                        String c = f.getCanonicalPath();
                        if (c.equals(outsideCanon) || c.startsWith(outsideCanon + File.separator)) {
                            chmodOutside[0] = true;
                        }
                    });
            check(!new File(outside, "pwned").exists(),
                    "tar extraction blocks symlink-parent escape outside destRoot");
            check(!chmodOutside[0],
                    "tar extraction never sets permissions outside destRoot");
            check(Files.isDirectory(new File(tarDest, "escape").toPath(), LinkOption.NOFOLLOW_LINKS)
                    && !Files.isSymbolicLink(new File(tarDest, "escape").toPath()),
                    "directory entry replaces symlink rather than following it");
            check(new File(tarDest, "ok/good").isFile(),
                    "tar extraction still writes safe entries after blocked escape");

        } finally {
            deleteTree(tmp);
        }
    }
}
