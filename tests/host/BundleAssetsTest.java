// SPDX-License-Identifier: GPL-3.0-or-later
package dev.idroid.panel;

import java.io.File;
import java.io.FileOutputStream;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.LinkOption;
import java.nio.file.Path;
import java.nio.file.attribute.PosixFilePermission;
import java.security.MessageDigest;
import java.util.Comparator;
import java.util.EnumSet;
import java.util.Set;
import java.util.zip.ZipEntry;
import java.util.zip.ZipOutputStream;

public final class BundleAssetsTest {
    private static void check(boolean ok) {
        if (!ok) throw new AssertionError();
    }

    private static final byte[] MACHO_64 = new byte[]{
            (byte) 0xcf, (byte) 0xfa, (byte) 0xed, (byte) 0xfe, 0, 0, 0, 0
    };

    private static void addEntry(ZipOutputStream zos, String name, byte[] data) throws IOException {
        zos.putNextEntry(new ZipEntry(name));
        zos.write(data);
        zos.closeEntry();
    }

    private static Set<PosixFilePermission> perms(File f) throws IOException {
        return Files.getPosixFilePermissions(f.toPath());
    }

    private static void chmod(File f, Set<PosixFilePermission> mode) throws IOException {
        Files.setPosixFilePermissions(f.toPath(), mode);
    }

    private static void deleteTree(Path root) throws IOException {
        if (!Files.exists(root)) return;
        Files.walk(root).sorted(Comparator.reverseOrder()).forEach(p -> {
            try { Files.deleteIfExists(p); } catch (IOException ignored) { }
        });
    }

    public static void main(String[] args) throws Exception {
        Path tmp = Files.createTempDirectory("bundle-assets-test");
        try {
            File apk = tmp.resolve("test.apk").toFile();
            byte[] plist = "<plist/>".getBytes(StandardCharsets.UTF_8);
            byte[] script = "#!/bin/sh\n".getBytes(StandardCharsets.UTF_8);

            try (ZipOutputStream zos = new ZipOutputStream(new FileOutputStream(apk))) {
                addEntry(zos, "assets/reims-graphics.bundle/Info.plist", plist);
                addEntry(zos, "assets/reims-graphics.bundle/reims-graphics", MACHO_64);
                addEntry(zos, "assets/reims-graphics.bundle/../../escape.txt", plist);
                addEntry(zos, "assets/reims-graphics-macos.bundle/Contents/Info.plist", plist);
                addEntry(zos, "assets/reims-graphics-macos.bundle/Contents/MacOS/reims-graphics", MACHO_64);
                addEntry(zos, "assets/clip/Clip.app/Clip", script);
            }

            // 1. Fresh iOS bundle install: dirs 0755-accessible, plist readable, Mach-O readable+exec.
            File iosBundle = tmp.resolve("ios/System/Library/Extensions/reims-graphics.bundle").toFile();
            check(BundleAssets.install(apk, "assets/reims-graphics.bundle/", iosBundle, false) == 2);
            check(!tmp.resolve("ios/System/Library/escape.txt").toFile().exists());
            check(perms(iosBundle).contains(PosixFilePermission.OTHERS_READ));
            check(perms(iosBundle).contains(PosixFilePermission.OTHERS_EXECUTE));
            File iosPlist = new File(iosBundle, "Info.plist");
            File iosBin = new File(iosBundle, "reims-graphics");
            check(perms(iosPlist).contains(PosixFilePermission.OTHERS_READ));
            check(!perms(iosPlist).contains(PosixFilePermission.OTHERS_EXECUTE));
            check(perms(iosBin).contains(PosixFilePermission.OTHERS_READ));
            check(perms(iosBin).contains(PosixFilePermission.OTHERS_EXECUTE));

            // 2. Upgrade repair from Android 0700/0600 with identical file bytes.
            Set<PosixFilePermission> dir0700 = EnumSet.of(
                    PosixFilePermission.OWNER_READ, PosixFilePermission.OWNER_WRITE, PosixFilePermission.OWNER_EXECUTE);
            Set<PosixFilePermission> file0600 = EnumSet.of(
                    PosixFilePermission.OWNER_READ, PosixFilePermission.OWNER_WRITE);
            chmod(iosPlist, file0600);
            chmod(iosBin, file0600);
            chmod(iosBundle, dir0700);
            check(BundleAssets.install(apk, "assets/reims-graphics.bundle/", iosBundle, false) == 2);
            check(perms(iosBundle).contains(PosixFilePermission.OTHERS_READ));
            check(perms(iosBundle).contains(PosixFilePermission.OTHERS_EXECUTE));
            check(perms(iosPlist).contains(PosixFilePermission.OTHERS_READ));
            check(perms(iosBin).contains(PosixFilePermission.OTHERS_READ));
            check(perms(iosBin).contains(PosixFilePermission.OTHERS_EXECUTE));

            // 3. macOS bundle layout with nested Contents/MacOS directory.
            File macBundle = tmp.resolve("mac/System/Library/Extensions/reims-graphics.bundle").toFile();
            check(BundleAssets.install(apk, "assets/reims-graphics-macos.bundle/", macBundle, false) == 2);
            File macMacOS = new File(macBundle, "Contents/MacOS");
            File macBin = new File(macMacOS, "reims-graphics");
            check(perms(macBundle).contains(PosixFilePermission.OTHERS_EXECUTE));
            check(perms(macMacOS).contains(PosixFilePermission.OTHERS_READ));
            check(perms(macMacOS).contains(PosixFilePermission.OTHERS_EXECUTE));
            check(perms(macBin).contains(PosixFilePermission.OTHERS_READ));
            check(perms(macBin).contains(PosixFilePermission.OTHERS_EXECUTE));

            // 4. Executable asset copy (GuestFiles.copy semantics).
            File clipDir = tmp.resolve("clip").toFile();
            check(BundleAssets.install(apk, "assets/clip/", clipDir, true) == 1);
            File clipBin = new File(clipDir, "Clip.app/Clip");
            check(perms(clipBin).contains(PosixFilePermission.OTHERS_READ));
            check(perms(clipBin).contains(PosixFilePermission.OTHERS_EXECUTE));

            // 5. Missing prefix returns 0 without creating target.
            File missing = tmp.resolve("missing/bundle").toFile();
            check(BundleAssets.install(apk, "assets/does-not-exist/", missing, false) == 0);
            check(!missing.exists());

            // 6. Stamp fast-skip avoids opening the archive when fingerprint and file metadata match,
            //    while still repairing 0700/0600 permissions.
            File cleanApk = tmp.resolve("clean.apk").toFile();
            try (ZipOutputStream zos = new ZipOutputStream(new FileOutputStream(cleanApk))) {
                addEntry(zos, "assets/reims-graphics.bundle/Info.plist", plist);
                addEntry(zos, "assets/reims-graphics.bundle/reims-graphics", MACHO_64);
            }
            File stampDir = tmp.resolve("stamps").toFile();
            File stampedBundle = tmp.resolve("stamped/reims-graphics.bundle").toFile();
            File stamp = BundleAssets.stampFile(stampDir, "assets/reims-graphics.bundle/", stampedBundle);
            check(BundleAssets.install(cleanApk, "assets/reims-graphics.bundle/", stampedBundle, false,
                    BundleAssetsTest::setPosix, stamp) == 2);
            check(stamp.isFile());

            File fakeApk = tmp.resolve("fake.apk").toFile();
            byte[] realApkBytes = Files.readAllBytes(cleanApk.toPath());
            long apkMtime = cleanApk.lastModified();
            Files.write(fakeApk.toPath(), realApkBytes);
            check(fakeApk.setLastModified(apkMtime));
            File stampedFakeBundle = tmp.resolve("stamped-fake/reims-graphics.bundle").toFile();
            File fakeStamp = BundleAssets.stampFile(stampDir, "assets/reims-graphics.bundle/", stampedFakeBundle);
            check(BundleAssets.install(fakeApk, "assets/reims-graphics.bundle/", stampedFakeBundle, false,
                    BundleAssetsTest::setPosix, fakeStamp) == 2);

            // Corrupt fakeApk with non-ZIP bytes of identical length and mtime: fast-skip must succeed
            // without opening ZipFile, and still repair downgraded permissions.
            byte[] garbage = new byte[realApkBytes.length];
            Files.write(fakeApk.toPath(), garbage);
            check(fakeApk.setLastModified(apkMtime));
            File fakePlist = new File(stampedFakeBundle, "Info.plist");
            File fakeBin = new File(stampedFakeBundle, "reims-graphics");
            chmod(fakePlist, file0600);
            chmod(fakeBin, file0600);
            chmod(stampedFakeBundle, dir0700);
            check(BundleAssets.install(fakeApk, "assets/reims-graphics.bundle/", stampedFakeBundle, false,
                    BundleAssetsTest::setPosix, fakeStamp) == 2);
            check(perms(stampedFakeBundle).contains(PosixFilePermission.OTHERS_EXECUTE));
            check(perms(fakePlist).contains(PosixFilePermission.OTHERS_READ));
            check(perms(fakeBin).contains(PosixFilePermission.OTHERS_EXECUTE));

            // 7. Missing or modified target file falls back to full archive unpack and self-heals.
            File stampedPlist = new File(stampedBundle, "Info.plist");
            check(stampedPlist.delete());
            check(BundleAssets.install(cleanApk, "assets/reims-graphics.bundle/", stampedBundle, false,
                    BundleAssetsTest::setPosix, stamp) == 2);
            check(stampedPlist.isFile());
            Files.write(stampedPlist.toPath(), "tampered-plist".getBytes(StandardCharsets.UTF_8));
            check(BundleAssets.install(cleanApk, "assets/reims-graphics.bundle/", stampedBundle, false,
                    BundleAssetsTest::setPosix, stamp) == 2);
            check(java.util.Arrays.equals(plist, Files.readAllBytes(stampedPlist.toPath())));

            // 8. Truncated stamp at a record boundary is rejected and restores an omitted file.
            java.util.List<String> stampLines = Files.readAllLines(stamp.toPath(), StandardCharsets.UTF_8);
            check(stampLines.size() == 4);
            Files.write(stamp.toPath(), (stampLines.get(0) + "\n" + stampLines.get(1) + "\n")
                    .getBytes(StandardCharsets.UTF_8));
            File stampedBin = new File(stampedBundle, "reims-graphics");
            check(stampedBin.delete());
            check(BundleAssets.install(cleanApk, "assets/reims-graphics.bundle/", stampedBundle, false,
                    BundleAssetsTest::setPosix, stamp) == 2);
            check(stampedBin.isFile());

            // 9. Partial installation (an entry skipped due to escaping symlink) does not publish a stamp;
            //    removing the symlink restores the previously skipped file on the next install.
            File partialBundle = tmp.resolve("partial/reims-graphics.bundle").toFile();
            check(partialBundle.mkdirs());
            File outsideTarget = tmp.resolve("outside-bin").toFile();
            Files.write(outsideTarget.toPath(), new byte[0]);
            Path escapeLink = partialBundle.toPath().resolve("reims-graphics");
            Files.createSymbolicLink(escapeLink, outsideTarget.toPath());
            File partialStamp = BundleAssets.stampFile(stampDir, "assets/reims-graphics.bundle/", partialBundle);
            check(BundleAssets.install(cleanApk, "assets/reims-graphics.bundle/", partialBundle, false,
                    BundleAssetsTest::setPosix, partialStamp) == 1);
            check(!partialStamp.exists());
            Files.delete(escapeLink);
            check(BundleAssets.install(cleanApk, "assets/reims-graphics.bundle/", partialBundle, false,
                    BundleAssetsTest::setPosix, partialStamp) == 2);
            check(new File(partialBundle, "reims-graphics").isFile());
            check(partialStamp.isFile());

            // A dangling leaf is replaced without preventing later entries from installing.
            Path danglingBundle = Files.createDirectory(tmp.resolve("dangling-leaf"));
            Path missingTarget = danglingBundle.resolve("missing");
            Path danglingPlist = Files.createSymbolicLink(danglingBundle.resolve("Info.plist"), missingTarget);
            check(BundleAssets.install(cleanApk, "assets/reims-graphics.bundle/", danglingBundle.toFile(),
                    false) == 2);
            check(!Files.isSymbolicLink(danglingPlist));
            check(!Files.exists(missingTarget));
            check(java.util.Arrays.equals(plist, Files.readAllBytes(danglingPlist)));
            check(java.util.Arrays.equals(MACHO_64, Files.readAllBytes(danglingBundle.resolve("reims-graphics"))));

            // An unresolved parent skips only its own entry and prevents a partial stamp.
            File nestedApk = tmp.resolve("nested.apk").toFile();
            try (ZipOutputStream zos = new ZipOutputStream(new FileOutputStream(nestedApk))) {
                addEntry(zos, "assets/test/Contents/Info.plist", plist);
                addEntry(zos, "assets/test/reims-graphics", MACHO_64);
            }
            Path partialNested = Files.createDirectory(tmp.resolve("dangling-parent"));
            Path danglingParent = Files.createSymbolicLink(partialNested.resolve("Contents"),
                    partialNested.resolve("missing"));
            File nestedStamp = BundleAssets.stampFile(stampDir, "assets/test/", partialNested.toFile());
            check(BundleAssets.install(nestedApk, "assets/test/", partialNested.toFile(), false,
                    BundleAssetsTest::setPosix, nestedStamp) == 1);
            check(Files.isSymbolicLink(danglingParent));
            check(java.util.Arrays.equals(MACHO_64, Files.readAllBytes(partialNested.resolve("reims-graphics"))));
            check(!nestedStamp.exists());

            // 10. Updated archive triggers re-extraction and refreshes the stamp.
            byte[] plistV2 = "<plist version=\"2\"/>".getBytes(StandardCharsets.UTF_8);
            try (ZipOutputStream zos = new ZipOutputStream(new FileOutputStream(cleanApk))) {
                addEntry(zos, "assets/reims-graphics.bundle/Info.plist", plistV2);
                addEntry(zos, "assets/reims-graphics.bundle/reims-graphics", MACHO_64);
            }
            check(BundleAssets.install(cleanApk, "assets/reims-graphics.bundle/", stampedBundle, false,
                    BundleAssetsTest::setPosix, stamp) == 2);
            check(java.util.Arrays.equals(plistV2, Files.readAllBytes(stampedPlist.toPath())));

            // 11. Empty and multi-read entries; a difference in only the last byte still needs replacement.
            byte[] payload = new byte[65537];
            new java.util.Random(75).nextBytes(payload);
            File blocks = tmp.resolve("blocks").toFile();
            try (ZipOutputStream zos = new ZipOutputStream(new FileOutputStream(cleanApk))) {
                ZipEntry empty = new ZipEntry("assets/test/empty");
                empty.setMethod(ZipEntry.STORED);
                empty.setSize(0);
                empty.setCrc(0);
                zos.putNextEntry(empty);
                zos.closeEntry();
                addEntry(zos, "assets/test/data", payload);
            }
            check(BundleAssets.install(cleanApk, "assets/test/", blocks, false) == 2);
            check(Files.size(blocks.toPath().resolve("empty")) == 0);
            Path data = blocks.toPath().resolve("data");
            byte[] changed = Files.readAllBytes(data);
            check(java.util.Arrays.equals(payload, changed));
            changed[changed.length - 1] ^= 1;
            Files.write(data, changed);
            check(BundleAssets.install(cleanApk, "assets/test/", blocks, false) == 2);
            check(java.util.Arrays.equals(payload, Files.readAllBytes(data)));

            // 12. A failed replacement leaves both the installed file and its .new sibling alone.
            Files.write(data, changed);
            Path sibling = Files.write(blocks.toPath().resolve("data.new"), plist);
            IOException failure = new IOException("chmod");
            try {
                BundleAssets.install(cleanApk, "assets/test/", blocks, false, (file, mode) -> {
                    if (file.isFile() && file.length() == payload.length) throw failure;
                });
                throw new AssertionError();
            } catch (IOException e) {
                check(e == failure);
            }
            check(java.util.Arrays.equals(changed, Files.readAllBytes(data)));
            check(java.util.Arrays.equals(plist, Files.readAllBytes(sibling)));
            check(blocks.list().length == 3);
            check(BundleAssets.install(cleanApk, "assets/test/", blocks, false) == 2);
            check(java.util.Arrays.equals(payload, Files.readAllBytes(data)));
            check(java.util.Arrays.equals(plist, Files.readAllBytes(sibling)));
            check(blocks.list().length == 3);

            // 13. An in-root symlink with matching bytes/mtime must be replaced with a regular file
            //     rather than preserved or having its target chmod'd (both cold install and fast-skip).
            File symlinkApk = tmp.resolve("symlink-test.apk").toFile();
            try (ZipOutputStream zos = new ZipOutputStream(new FileOutputStream(symlinkApk))) {
                addEntry(zos, "assets/sym/Info.plist", plist);
            }
            Path symBundle = Files.createDirectory(tmp.resolve("in-root-symlink"));
            File symStamp = BundleAssets.stampFile(stampDir, "assets/sym/", symBundle.toFile());
            check(BundleAssets.install(symlinkApk, "assets/sym/", symBundle.toFile(), false,
                    BundleAssetsTest::setPosix, symStamp) == 1);
            Path symPlist = symBundle.resolve("Info.plist");
            long origMtime = symPlist.toFile().lastModified();
            Path sharedTarget = symBundle.resolve("shared.plist");
            Files.write(sharedTarget, plist);
            check(sharedTarget.toFile().setLastModified(origMtime));
            chmod(sharedTarget.toFile(), file0600);
            Files.delete(symPlist);
            Files.createSymbolicLink(symPlist, sharedTarget.getFileName());
            // Fast-skip path must reject the symlink and fall back to replacing it.
            check(BundleAssets.install(symlinkApk, "assets/sym/", symBundle.toFile(), false,
                    BundleAssetsTest::setPosix, symStamp) == 1);
            check(!Files.isSymbolicLink(symPlist));
            check(Files.isRegularFile(symPlist, LinkOption.NOFOLLOW_LINKS));
            check(perms(symPlist.toFile()).contains(PosixFilePermission.OTHERS_READ));
            check(!perms(sharedTarget.toFile()).contains(PosixFilePermission.OTHERS_READ));
            // Cold install path (no stamp) must also replace an identical-content in-root symlink.
            Files.delete(symPlist);
            Files.createSymbolicLink(symPlist, sharedTarget.getFileName());
            check(BundleAssets.install(symlinkApk, "assets/sym/", symBundle.toFile(), false,
                    BundleAssetsTest::setPosix, null) == 1);
            check(!Files.isSymbolicLink(symPlist));
            check(Files.isRegularFile(symPlist, LinkOption.NOFOLLOW_LINKS));
            check(!perms(sharedTarget.toFile()).contains(PosixFilePermission.OTHERS_READ));

            // Nested symlink escape: parent resolves outside the bundle while its leaf symlink
            // resolves back inside with matching content. Must skip the entry without writing into
            // the external directory or changing the internal target's permissions, and suppress stamp.
            File nestedSymApk = tmp.resolve("nested-sym.apk").toFile();
            try (ZipOutputStream zos = new ZipOutputStream(new FileOutputStream(nestedSymApk))) {
                addEntry(zos, "assets/nsym/ext/Info.plist", plist);
                addEntry(zos, "assets/nsym/ok.txt", plist);
            }
            Path outsideDir = Files.createDirectory(tmp.resolve("outside-parent-dir"));
            Path nestedBundle = Files.createDirectory(tmp.resolve("nested-parent-escape"));
            Path insideTarget = nestedBundle.resolve("inside.plist");
            Files.write(insideTarget, plist);
            chmod(insideTarget.toFile(), file0600);
            Path outsideLeafLink = Files.createSymbolicLink(outsideDir.resolve("Info.plist"), insideTarget);
            Files.createSymbolicLink(nestedBundle.resolve("ext"), outsideDir);
            File nestedSymStamp = BundleAssets.stampFile(stampDir, "assets/nsym/", nestedBundle.toFile());
            check(BundleAssets.install(nestedSymApk, "assets/nsym/", nestedBundle.toFile(), false,
                    BundleAssetsTest::setPosix, nestedSymStamp) == 1);
            check(Files.isRegularFile(nestedBundle.resolve("ok.txt"), LinkOption.NOFOLLOW_LINKS));
            check(Files.isSymbolicLink(outsideLeafLink));
            check(outsideDir.toFile().list().length == 1);
            check(!perms(insideTarget.toFile()).contains(PosixFilePermission.OTHERS_READ));
            check(!nestedSymStamp.exists());

            // 14. NUL bytes in ZIP entry names are skipped without throwing InvalidPathException,
            //     and NUL bytes in a stamp manifest fall back cleanly to full unpack.
            File nulApk = tmp.resolve("nul-entry.apk").toFile();
            try (ZipOutputStream zos = new ZipOutputStream(new FileOutputStream(nulApk))) {
                addEntry(zos, "assets/nul/bad\0name", plist);
                addEntry(zos, "assets/nul/good.txt", plist);
            }
            Path nulBundle = tmp.resolve("nul-bundle");
            File nulStamp = BundleAssets.stampFile(stampDir, "assets/nul/", nulBundle.toFile());
            check(BundleAssets.install(nulApk, "assets/nul/", nulBundle.toFile(), false,
                    BundleAssetsTest::setPosix, nulStamp) == 1);
            check(Files.isRegularFile(nulBundle.resolve("good.txt"), LinkOption.NOFOLLOW_LINKS));
            check(!nulStamp.exists());

            // Crafted valid-checksum stamp containing a NUL byte in rel falls back to unpack.
            java.util.List<String> symLines = Files.readAllLines(symStamp.toPath(), StandardCharsets.UTF_8);
            check(symLines.size() == 3);
            String nulBody = symLines.get(0) + "\n644\t" + plist.length + "\t" + origMtime
                    + "\tbad\0rel\n";
            byte[] digest = MessageDigest.getInstance("SHA-256")
                    .digest(nulBody.getBytes(StandardCharsets.UTF_8));
            StringBuilder hex = new StringBuilder(digest.length * 2);
            for (byte b : digest) {
                hex.append(Character.forDigit((b >>> 4) & 0xf, 16));
                hex.append(Character.forDigit(b & 0xf, 16));
            }
            Files.write(symStamp.toPath(), (nulBody + "sha256\t" + hex + "\n")
                    .getBytes(StandardCharsets.UTF_8));
            Files.delete(symPlist);
            check(BundleAssets.install(symlinkApk, "assets/sym/", symBundle.toFile(), false,
                    BundleAssetsTest::setPosix, symStamp) == 1);
            check(Files.isRegularFile(symPlist, LinkOption.NOFOLLOW_LINKS));

            System.out.println("BundleAssetsTest passed: fresh, upgrade 0700/0600 repair, macOS layout, clip exec, traversal, stamp fast-skip");
        } finally {
            deleteTree(tmp);
        }
    }

    private static void setPosix(File f, int mode) throws IOException {
        Set<PosixFilePermission> perms = EnumSet.of(
                PosixFilePermission.OWNER_READ,
                PosixFilePermission.OWNER_WRITE,
                PosixFilePermission.GROUP_READ,
                PosixFilePermission.OTHERS_READ);
        if ((mode & 0111) != 0) {
            perms.add(PosixFilePermission.OWNER_EXECUTE);
            perms.add(PosixFilePermission.GROUP_EXECUTE);
            perms.add(PosixFilePermission.OTHERS_EXECUTE);
        }
        Files.setPosixFilePermissions(f.toPath(), perms);
    }
}
