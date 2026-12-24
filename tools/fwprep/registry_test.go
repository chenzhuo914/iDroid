// SPDX-License-Identifier: GPL-3.0-or-later

package main

import (
	"bytes"
	"os"
	"path/filepath"
	"slices"
	"testing"
)

// A device tree of one node: its name.
func tinyTree() []byte {
	b := u32(1)
	b = append(b, u32(0)...)
	name := make([]byte, 32)
	copy(name, "name")
	b = append(b, name...)
	b = append(b, u32(12)...)
	return append(b, []byte("device-tree\x00")...)
}

func TestParseDTRejectsTruncatedPropertyPadding(t *testing.T) {
	b := u32(1)
	b = append(b, u32(0)...)
	name := make([]byte, 32)
	copy(name, "name")
	b = append(b, name...)
	const value = "device-tree" // 11 bytes, needs one byte of alignment padding
	b = append(b, u32(uint32(len(value)))...)
	b = append(b, value...)
	if dt, err := parseDT(b); err == nil || dt != nil {
		t.Fatalf("truncated property padding accepted: %#v, %v", dt, err)
	}
	b = append(b, 0)
	if dt, err := parseDT(b); err != nil || dt == nil {
		t.Fatalf("valid padded property rejected: %v", err)
	}
}

func TestRefreshRegistry(t *testing.T) {
	root := t.TempDir()
	dir := filepath.Join(root, registryDir)
	tree := filepath.Join(t.TempDir(), "DeviceTree.d27ap.im4p")
	if err := os.WriteFile(tree, tinyTree(), 0o644); err != nil {
		t.Fatal(err)
	}

	// A root without a device tree or an existing registry cannot be refreshed.
	if _, err := refreshRegistry(root, ""); err == nil {
		t.Fatal("refresh without a device tree succeeded")
	}

	// A root made before the stamp: made again from the tree given, which it keeps.
	if made, err := refreshRegistry(root, tree); err != nil || !made {
		t.Fatalf("first refresh: made %v, err %v", made, err)
	}
	for _, f := range []string{registryFile, registryStamp, registryTree} {
		if _, err := os.Stat(filepath.Join(dir, f)); err != nil {
			t.Fatalf("%s: %v", f, err)
		}
	}

	// Up to date: nothing to do.
	if made, err := refreshRegistry(root, ""); err != nil || made {
		t.Fatalf("second refresh: made %v, err %v", made, err)
	}

	// An older version's: made again from the kept tree.
	if err := os.WriteFile(filepath.Join(dir, registryStamp), []byte("0\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if made, err := refreshRegistry(root, ""); err != nil || !made {
		t.Fatalf("stale refresh: made %v, err %v", made, err)
	}
	if b, _ := os.ReadFile(filepath.Join(dir, registryStamp)); string(b) != registryVersion {
		t.Fatalf("stamp %q", b)
	}
}

// Versions 9 and 10 already had a mouse. With or without the original device tree, the
// upgraded registry should match a fresh one, except for retained service IDs.
func TestRefreshMouseRegistry(t *testing.T) {
	for _, source := range []string{"retained tree", "registry only"} {
		t.Run(source, func(t *testing.T) {
			root := t.TempDir()
			dir := filepath.Join(root, registryDir)
			if err := os.MkdirAll(dir, 0o755); err != nil {
				t.Fatal(err)
			}
			dt, err := parseDT(tinyTree())
			if err != nil {
				t.Fatal(err)
			}
			reg := buildRegistry(dt, false)
			services := reg.children[0].children
			i := slices.IndexFunc(services, func(n *regNode) bool { return n.name == "mouse" })
			if i < 0 {
				t.Fatal("missing mouse template")
			}
			mouse := services[i]
			if source == "retained tree" {
				if err := os.WriteFile(filepath.Join(dir, registryTree), tinyTree(), 0o644); err != nil {
					t.Fatal(err)
				}
			} else {
				mouse.id = maxRegistryID(nodeValue(reg)) + 1
			}
			want := serializeRegistry(nodeValue(reg))
			for _, stamp := range []string{"9\n", "10\n"} {
				if stamp == "9\n" {
					services[i] = hidService(&ids{mouse.id}, "mouse", "Mouse", 1, 2, vDict{
						{"Built-In", vBool(false)}, {"Transport", vStr("USB")},
						{"PointerAccelerationType", vStr("HIDMouseAcceleration")}})
				} else {
					services[i] = mouse
					mouse.props.set("HIDPointerButtonCount", vU32(5))
					pointer, _ := mouse.props.get("RelativePointer")
					collection := pointer.(vDict)
					elements, _ := collection.get("Elements")
					collection.set("Elements", elements.(vArray)[:7]) // X, Y and five buttons
				}
				if err := writeRegistryAndStamp(dir, nodeValue(reg), stamp); err != nil {
					t.Fatal(err)
				}
				if made, err := refreshRegistry(root, ""); err != nil || !made {
					t.Fatalf("refresh from %q: made %v, err %v", stamp, made, err)
				}
				if got, err := os.ReadFile(filepath.Join(dir, registryFile)); err != nil || !bytes.Equal(got, want) {
					t.Fatalf("upgrade from %q differs from fresh registry: %v", stamp, err)
				}
			}
			if made, err := refreshRegistry(root, ""); err != nil || made {
				t.Fatalf("current refresh: made %v, err %v", made, err)
			}
		})
	}
}

func TestMouseService(t *testing.T) {
	props := mouseService(&ids{}).props
	for _, pair := range (vDict{
		{"PrimaryUsagePage", vNum(1)}, {"PrimaryUsage", vNum(2)},
		{"HIDPointerAccelerationType", vStr("HIDMouseAcceleration")},
		{"HIDScrollAccelerationType", vStr("HIDMouseScrollAcceleration")},
		{"HIDPointerButtonCount", vU32(8)},
	}) {
		if got, _ := props.get(pair.k); got != pair.v {
			t.Errorf("%s = %v, want %v", pair.k, got, pair.v)
		}
	}
	if _, i := props.get("PointerAccelerationType"); i >= 0 {
		t.Error("obsolete acceleration key")
	}
	check := func(key string, want [][2]vNum) {
		t.Helper()
		v, _ := props.get(key)
		prefix := "Device"
		if key != "DeviceUsagePairs" {
			prefix = ""
			d, _ := v.(vDict)
			v, _ = d.get("Elements")
		}
		var got [][2]vNum
		items, _ := v.(vArray)
		for _, item := range items {
			page, _ := item.(vDict).get(prefix + "UsagePage")
			usage, _ := item.(vDict).get(prefix + "Usage")
			got = append(got, [2]vNum{page.(vNum), usage.(vNum)})
		}
		if !slices.Equal(got, want) {
			t.Errorf("%s = %v, want %v", key, got, want)
		}
	}
	check("DeviceUsagePairs", [][2]vNum{{1, 2}, {1, 1}})
	check("RelativePointer", [][2]vNum{{1, 0x30}, {1, 0x31}, {9, 1}, {9, 2}, {9, 3}, {9, 4}, {9, 5}, {9, 6}, {9, 7}, {9, 8}})
	check("Scroll", [][2]vNum{{1, 0x38}, {0x0C, 0x238}})
}

func TestRefreshWithTruncatedRetainedTree(t *testing.T) {
	root := t.TempDir()
	dir := filepath.Join(root, registryDir)
	tree := filepath.Join(t.TempDir(), "DeviceTree.d27ap.im4p")
	original := tinyTree()
	if err := os.WriteFile(tree, original, 0o644); err != nil {
		t.Fatal(err)
	}
	if err := installRegistry(root, tree); err != nil {
		t.Fatal(err)
	}
	stamp := filepath.Join(dir, registryStamp)
	if err := os.WriteFile(stamp, []byte("2\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	kept := filepath.Join(dir, registryTree)
	if err := os.WriteFile(kept, original[:10], 0o644); err != nil {
		t.Fatal(err)
	}
	if _, err := refreshRegistry(root, ""); err == nil {
		t.Fatal("refresh accepted a truncated retained tree")
	}
	if b, err := os.ReadFile(stamp); err != nil || string(b) != "2\n" {
		t.Fatalf("failed refresh changed the stamp: %q, %v", b, err)
	}
	if made, err := refreshRegistry(root, tree); !made || err != nil {
		t.Fatalf("fallback refresh: made %v, err %v", made, err)
	}
	if b, err := os.ReadFile(kept); err != nil || !bytes.Equal(b, original) {
		t.Fatalf("retained tree was not repaired: %v", err)
	}
	if b, err := os.ReadFile(stamp); err != nil || string(b) != registryVersion {
		t.Fatalf("stamp after fallback: %q, %v", b, err)
	}
}

func TestMigrateLegacyBatteryRegistry(t *testing.T) {
	for _, tc := range []struct {
		name, stamp string
		hasBattery  bool
		motion      []string // the motion services it has
	}{
		{name: "local IPSW without a version"},
		{name: "version 2 without a retained tree", stamp: "2\n", hasBattery: true},
		{name: "version 3 without a retained tree", stamp: "3\n", hasBattery: true},
		{name: "version 4 without a retained tree", stamp: "4\n", hasBattery: true, motion: []string{"accel", "gyro", "compass"}},
		{name: "version 7 without a retained tree", stamp: "7\n", hasBattery: true,
			motion: []string{"accel", "gyro", "compass", "devicemotion", "orientation"}},
		{name: "version 13 without a retained tree", stamp: "13\n", hasBattery: true,
			motion: []string{"accel", "gyro", "compass", "devicemotion", "orientation"}},
		{name: "version 6 without a retained tree", stamp: "6\n", hasBattery: true,
			motion: []string{"accel", "gyro", "compass", "devicemotion", "orientation"}},
		{name: "version 19 without stylus pressure limit", stamp: "19\n", hasBattery: true},
		{name: "version 7 without gamepad keys", stamp: "7\n", hasBattery: true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			root := t.TempDir()
			dir := filepath.Join(root, registryDir)
			if err := os.MkdirAll(dir, 0o755); err != nil {
				t.Fatal(err)
			}
			dt, err := parseDT(tinyTree())
			if err != nil {
				t.Fatal(err)
			}
			legacy := buildRegistry(dt, false)
			platform := legacy.children[0]
			// Registries before version 4 have no motion sensors, version 4 no device motion
			// or orientation, and none before version 14 an ambient light sensor.
			kept := platform.children[:0]
			for _, service := range platform.children {
				if service.name == "mouse" || (service.name == "gamepad" && tc.stamp != "7\n") {
					continue
				}
				if service.name == "stylus" {
					if tc.stamp != "19\n" {
						continue
					}
					service.props = slices.DeleteFunc(service.props, func(e kv) bool { return e.k == "AccurateMaxDigitizerPressureValue" })
				}
				if service.name == "gamepad" {
					service.props.set("Keyboard", vDict{})
				}
				motion := slices.ContainsFunc(motionServices(&ids{}), func(m *regNode) bool { return m.name == service.name })
				if service.name == "als" {
					continue
				}
				if !motion || slices.Contains(tc.motion, service.name) {
					kept = append(kept, service)
				}
			}
			platform.children = kept
			var batteryID uint64
			for i, service := range platform.children {
				if service.class != "AppleSmartBattery" {
					continue
				}
				if tc.hasBattery {
					batteryID = service.id
					service.props.set("Serial", vStr("legacy-serial"))
				} else {
					platform.children = append(platform.children[:i], platform.children[i+1:]...)
				}
				break
			}
			path := filepath.Join(dir, registryFile)
			if err := os.WriteFile(path, serializeRegistry(nodeValue(legacy)), 0o644); err != nil {
				t.Fatal(err)
			}
			if tc.stamp != "" {
				if err := os.WriteFile(filepath.Join(dir, registryStamp), []byte(tc.stamp), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			if made, err := refreshRegistry(root, ""); err != nil || !made {
				t.Fatalf("migration: made %v, err %v", made, err)
			}

			b, err := os.ReadFile(path)
			if err != nil {
				t.Fatal(err)
			}
			r := registryReader{data: b[4:]}
			migrated, err := r.value(0)
			if err != nil {
				t.Fatal(err)
			}
			_, children, _ := registryNodes(migrated)
			if !bytes.Equal(serializeRegistry(children[1]), serializeRegistry(nodeValue(legacy.children[1]))) {
				t.Fatal("migration changed the device tree")
			}
			_, services, _ := registryNodes(children[0])
			found := 0
			motion := map[value]int{}
			for _, service := range services {
				node, _, _ := registryNodes(service)
				class, _ := node.get("class")
				name, _ := node.get("name")
				motion[name]++
				if name == vStr("stylus") {
					props, _ := node.get("props")
					if max, _ := props.(vDict).get("AccurateMaxDigitizerPressureValue"); max != vNum(500) {
						t.Errorf("stylus maximum pressure = %v, want 500", max)
					}
				}
				if name == vStr("gamepad") {
					props, _ := node.get("props")
					keys, _ := props.(vDict).get("Keyboard")
					elements, _ := keys.(vDict).get("Elements")
					want := map[value]bool{vNum(0x223): true, vNum(0x204): true, vNum(0x209): true, vNum(0xb2): true}
					for _, element := range elements.(vArray) {
						page, _ := element.(vDict).get("UsagePage")
						usage, _ := element.(vDict).get("Usage")
						if page != vNum(0x0c) || !want[usage] {
							t.Fatalf("unexpected gamepad key: %v", element)
						}
						delete(want, usage)
					}
					if len(want) != 0 {
						t.Fatalf("missing gamepad consumer usages: %v", want)
					}
				}
				if class != vStr("AppleSmartBattery") {
					continue
				}
				found++
				id, _ := node.get("id")
				props, _ := node.get("props")
				serial, _ := props.(vDict).get("Serial")
				if serial != vStr("IDROIDBATTERY001") || (tc.hasBattery && id != vNum(batteryID)) {
					t.Fatalf("unexpected battery identity: id %v, serial %v", id, serial)
				}
			}
			if found != 1 {
				t.Fatalf("found %d battery services", found)
			}
			for _, name := range []string{"accel", "gyro", "compass", "devicemotion", "compassmotion", "compassmotionaccessory", "orientation", "stylus", "mouse", "gamepad", "keyboard", "als"} {
				if motion[vStr(name)] != 1 {
					t.Fatalf("found %d %s services", motion[vStr(name)], name)
				}
			}
			if made, err := refreshRegistry(root, ""); err != nil || made {
				t.Fatalf("second refresh: made %v, err %v", made, err)
			}
		})
	}
}

// The fuse state that lets a phone's firmware skip its activation is the phone's alone: a
// watch's tree keeps what its template has.
func TestFuseStateIsThePhonesAlone(t *testing.T) {
	tree := func(model string) *dtNode {
		return &dtNode{
			props: []dtProp{{name: "model", value: []byte(model + "\x00")}},
			children: []*dtNode{{props: []dtProp{
				{name: "name", value: []byte("chosen\x00")},
				{name: "effective-production-status-ap", value: u32(1)},
			}}},
		}
	}
	var find func(n *regNode) *regNode
	find = func(n *regNode) *regNode {
		if n.name == "chosen" {
			return n
		}
		for _, c := range n.children {
			if f := find(c); f != nil {
				return f
			}
		}
		return nil
	}
	chosen := func(model string) vDict {
		n := find(buildRegistry(tree(model), false))
		if n == nil {
			t.Fatalf("%s: no chosen", model)
		}
		return n.props
	}
	get := func(d vDict, k string) (value, bool) {
		v, i := d.get(k)
		return v, i >= 0
	}
	phone, watch := chosen("iPhone14,7"), chosen("Watch7,1")
	if v, ok := get(phone, "effective-production-status-ap"); !ok || !bytes.Equal([]byte(v.(vData)), u32(0)) {
		t.Errorf("phone: effective-production-status-ap = %v, want the demoted state", v)
	}
	if _, ok := get(phone, "certificate-production-status"); !ok {
		t.Error("phone: no certificate-production-status")
	}
	if v, ok := get(watch, "effective-production-status-ap"); !ok || !bytes.Equal([]byte(v.(vData)), u32(1)) {
		t.Errorf("watch: effective-production-status-ap = %v, want the template's", v)
	}
	if _, ok := get(watch, "certificate-production-status"); ok {
		t.Error("watch: certificate-production-status was added")
	}
	if v, ok := get(watch, "display-scale"); !ok || !bytes.Equal([]byte(v.(vData)), u32(2)) {
		t.Errorf("watch: display-scale = %v, want 2", v)
	}
	// An iPad has the phone's fuse state (SpringBoard, and an activation to be past) at @2x.
	pad := chosen("iPad14,1")
	if v, ok := get(pad, "effective-production-status-ap"); !ok || !bytes.Equal([]byte(v.(vData)), u32(0)) {
		t.Errorf("iPad: effective-production-status-ap = %v, want the demoted state", v)
	}
	if v, ok := get(pad, "display-scale"); !ok || !bytes.Equal([]byte(v.(vData)), u32(2)) {
		t.Errorf("iPad: display-scale = %v, want 2", v)
	}
	if v, ok := get(chosen("iPhone14,7"), "display-scale"); !ok || !bytes.Equal([]byte(v.(vData)), u32(3)) {
		t.Errorf("phone, after an iPad's registry: display-scale = %v, want 3", v)
	}
}

// The motion sensors' services are the phone's: nothing feeds a watch's.
func TestMotionServicesAreThePhonesAlone(t *testing.T) {
	tree := func(model string) *dtNode {
		return &dtNode{props: []dtProp{{name: "model", value: []byte(model + "\x00")}}}
	}
	var count func(n *regNode) int
	count = func(n *regNode) int {
		c := 0
		for _, m := range motionServices(&ids{}) {
			if n.name == m.name && n.class == m.class {
				c++
			}
		}
		for _, child := range n.children {
			c += count(child)
		}
		return c
	}
	want := len(motionServices(&ids{}))
	if n := count(buildRegistry(tree("iPhone14,7"), false)); n != want {
		t.Errorf("phone: %d motion services, want %d", n, want)
	}
	if n := count(buildRegistry(tree("Watch7,1"), false)); n != 0 {
		t.Errorf("watch: %d motion services, want none", n)
	}
	if n := count(buildRegistry(tree("iPad14,1"), false)); n != want {
		t.Errorf("iPad: %d motion services, want %d", n, want)
	}
}

// Both the LCD driver and the phone's virtual slider use the product's range.
func TestBacklightControl(t *testing.T) {
	tree := func(model string, lit bool) *dtNode {
		light := &dtNode{props: []dtProp{{name: "name", value: []byte("backlight\x00")},
			{name: "LmaxProduct", value: u32(500 << 16)}, {name: "LmidProduct", value: u32(140 << 16)},
			{name: "LminProduct", value: u32(2 << 16)}}}
		if lit {
			light.props = append(light.props, dtProp{name: "milliAmps2DACTablePart1", value: make([]byte, 512)})
		}
		return &dtNode{props: []dtProp{{name: "model", value: []byte(model + "\x00")}}, children: []*dtNode{light}}
	}
	var find func(n *regNode) *regNode
	find = func(n *regNode) *regNode {
		for _, c := range n.children {
			if c.class == "AppleARMBacklight" {
				if n.name != "backlight" {
					t.Errorf("the driver is under %q, want the tree's backlight node", n.name)
				}
				return c
			}
			if f := find(c); f != nil {
				return f
			}
		}
		return nil
	}
	if d := find(buildRegistry(tree("iPhone14,7", false), false)); d == nil {
		t.Error("phone: missing virtual brightness control")
	}
	if d := find(buildRegistry(tree("Watch6,1", false), false)); d != nil {
		t.Error("watch: unexpected brightness control")
	}
	d := find(buildRegistry(tree("iPad14,1", true), false))
	if d == nil {
		t.Fatal("iPad: no backlight driver")
	}
	if v, _ := d.props.get("backlight-control"); v != vBool(true) {
		t.Errorf("backlight-control = %v", v)
	}
	params, _ := d.props.get("IODisplayParameters")
	nits, _ := params.(vDict).get("BrightnessMilliNits")
	for k, want := range map[string]uint64{"min": 2000, "max": 500000, "value": 140000} {
		if v, _ := nits.(vDict).get(k); v != vNum(want) {
			t.Errorf("BrightnessMilliNits %s = %v, want %d", k, v, want)
		}
	}
	cal, _ := d.props.get("backlight-calibration-parameters")
	if v, _ := cal.(vDict).get("lMaxPanel"); v != vNum(500<<16) {
		t.Errorf("lMaxPanel = %v, want 500 nits in 16.16", v)
	}
}

// buildMacRegistry seeds housing-color and an empty syscfg-v2-data header on /chosen so
// libMobileGestalt does not wait 5 seconds per AppKit launch for AppleDiagnosticDataAccessReadOnly.
func TestMacChosenSysCfgAndHousingColor(t *testing.T) {
	chosenNode := &dtNode{props: []dtProp{{name: "name", value: []byte("chosen\x00")}}}
	dt := &dtNode{
		props: []dtProp{
			{name: "name", value: []byte("device-tree\x00")},
			{name: "model", value: []byte("MacBookAir10,1\x00")},
		},
		children: []*dtNode{chosenNode},
	}
	reg := buildMacRegistry(dt)
	var find func(n *regNode, name string) *regNode
	find = func(n *regNode, name string) *regNode {
		if n.name == name {
			return n
		}
		for _, c := range n.children {
			if f := find(c, name); f != nil {
				return f
			}
		}
		return nil
	}
	chosen := find(reg, "chosen")
	if chosen == nil {
		t.Fatal("chosen node missing from macOS registry")
	}
	wantHousing := []byte{1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0}
	if v, idx := chosen.props.get("housing-color"); idx < 0 || !bytes.Equal([]byte(v.(vData)), wantHousing) {
		t.Errorf("housing-color = %v, want %x", v, wantHousing)
	}
	wantSysCfg := []byte{
		'g', 'f', 'C', 'S',
		24, 0, 0, 0,
		24, 0, 0, 0,
		2, 0, 2, 0,
		0, 0, 0, 0,
		0, 0, 0, 0,
	}
	if v, idx := chosen.props.get("syscfg-v2-data"); idx < 0 || !bytes.Equal([]byte(v.(vData)), wantSysCfg) {
		t.Errorf("syscfg-v2-data = %v, want %x", v, wantSysCfg)
	}
	if got := stampFor(dt); got != macRegistryVersion {
		t.Errorf("stampFor(Mac) = %q, want %q", got, macRegistryVersion)
	}
}

func TestMacTouchRegistry(t *testing.T) {
	dt, err := parseDT(tinyMacTree())
	if err != nil {
		t.Fatal(err)
	}
	var touch, framebuffer, pointer *regNode
	var visit func(*regNode)
	visit = func(n *regNode) {
		if n.class == "IOMobileFramebufferShim" {
			framebuffer = n
		} else if slices.Contains(n.chain, "IOHIDEventService") {
			switch n.name {
			case "touchscreen":
				touch = n
			case "pointer":
				pointer = n
			}
		}
		for _, child := range n.children {
			visit(child)
		}
	}
	visit(buildMacRegistry(dt))
	if touch == nil || framebuffer == nil || pointer == nil {
		t.Fatal("macOS requires a touchscreen and pointer alongside the framebuffer")
	}
	display, _ := framebuffer.props.get("IOMFBUUID")
	if display == nil {
		t.Fatal("framebuffer is missing its display UUID")
	}
	for _, want := range (vDict{{"displayUUID", display}, {"DisplayIntegrated", vBool(true)},
		{"PrimaryUsagePage", vNum(0x0D)}, {"PrimaryUsage", vNum(0x04)}}) {
		if got, _ := touch.props.get(want.k); got != want.v {
			t.Errorf("touchscreen %s = %v, want %v", want.k, got, want.v)
		}
	}
	for _, want := range (vDict{
		{"Built-In", vBool(true)},
		{"PrimaryUsagePage", vNum(0x01)},
		{"PrimaryUsage", vNum(0x02)},
		{"SupportedHIDEventMask", vNum(1<<17 | 1<<6)},
		{"HIDPointerButtonCount", vU32(5)},
		{"HIDPointerAccelerationType", vStr("HIDTrackpadAcceleration")},
		{"HIDScrollAccelerationType", vStr("HIDTrackpadScrollAcceleration")},
		{"HIDPointerResolution", vU32(400 << 16)},
		{"HIDScrollResolution", vU32(9 << 16)},
	}) {
		if got, _ := pointer.props.get(want.k); got != want.v {
			t.Errorf("pointer %s = %v, want %v", want.k, got, want.v)
		}
	}
	if _, idx := pointer.props.get("RelativePointer"); idx < 0 {
		t.Error("pointer is missing RelativePointer elements")
	}
	if _, idx := pointer.props.get("Scroll"); idx < 0 {
		t.Error("pointer is missing Scroll elements")
	}
}

func tinyMacTree() []byte {
	prop := func(k string, v []byte) []byte {
		var p []byte
		name := make([]byte, 32)
		copy(name, k)
		p = append(p, name...)
		p = append(p, u32(uint32(len(v)))...)
		p = append(p, v...)
		for len(p)%4 != 0 {
			p = append(p, 0)
		}
		return p
	}
	// Root node: 2 props (name, model), 2 children (chosen and disp0).
	var b []byte
	b = append(b, u32(2)...)
	b = append(b, u32(2)...)
	b = append(b, prop("name", []byte("device-tree\x00"))...)
	b = append(b, prop("model", []byte("MacBookAir10,1\x00"))...)
	for _, name := range []string{"chosen", "disp0"} {
		b = append(b, u32(1)...)
		b = append(b, u32(0)...)
		b = append(b, prop("name", []byte(name+"\x00"))...)
	}
	return b
}

func TestRefreshMacRegistryUpgrades(t *testing.T) {
	root := t.TempDir()
	dir := filepath.Join(root, registryDir)
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, registryTree), tinyMacTree(), 0o644); err != nil {
		t.Fatal(err)
	}
	for _, old := range []struct {
		version  string
		registry []byte
	}{
		{"mac-1", []byte("old-mac-1-registry")},
		{"mac-2", []byte("old-mac-2-registry")},
		// A valid registry with the previous stamp still needs upgrading.
		{"mac-3", serializeRegistry(nodeValue(&regNode{name: "old-mac-3"}))},
	} {
		t.Run(old.version, func(t *testing.T) {
			if err := os.WriteFile(filepath.Join(dir, registryStamp), []byte(old.version+"\n"), 0o644); err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(filepath.Join(dir, registryFile), old.registry, 0o644); err != nil {
				t.Fatal(err)
			}
			if made, err := refreshRegistry(root, ""); err != nil || !made {
				t.Fatalf("upgrade from retained device tree: made=%v, err=%v", made, err)
			}
			if b, err := os.ReadFile(filepath.Join(dir, registryStamp)); err != nil || string(b) != macRegistryVersion {
				t.Fatalf("stamp = %q (%v), want %q", b, err, macRegistryVersion)
			}
			rebuilt, err := os.ReadFile(filepath.Join(dir, registryFile))
			if err != nil {
				t.Fatal(err)
			}
			for _, want := range []string{"housing-color", "syscfg-v2-data", "AppleSmartBattery", "IOPMPowerSource", "displayUUID"} {
				if !bytes.Contains(rebuilt, []byte(want)) {
					t.Errorf("rebuilt macOS registry missing %q", want)
				}
			}
		})
	}

	// Second refresh with matching stamp and a valid registry.bin must be a no-op
	// and leave registry.bin untouched.
	sentinel := serializeRegistry(nodeValue(&regNode{name: "keep-current-mac-registry"}))
	if err := os.WriteFile(filepath.Join(dir, registryFile), sentinel, 0o644); err != nil {
		t.Fatal(err)
	}
	if made, err := refreshRegistry(root, ""); err != nil || made {
		t.Fatalf("second refresh: made=%v, err=%v (want no-op)", made, err)
	}
	if got, err := os.ReadFile(filepath.Join(dir, registryFile)); err != nil || !bytes.Equal(got, sentinel) {
		t.Fatalf("second refresh modified registry.bin: %q (%v)", got, err)
	}
}

func TestRefreshRegistryRebuildsCorruptOrMissing(t *testing.T) {
	root := t.TempDir()
	tree := filepath.Join(t.TempDir(), "DeviceTree")
	if err := os.WriteFile(tree, tinyTree(), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := installRegistry(root, tree); err != nil {
		t.Fatal(err)
	}
	regPath := filepath.Join(root, registryDir, registryFile)

	// Zero-filled registry.bin with matching registry.version must rebuild from kept DeviceTree.
	if err := os.WriteFile(regPath, make([]byte, 4096), 0o644); err != nil {
		t.Fatal(err)
	}
	if made, err := refreshRegistry(root, ""); err != nil || !made {
		t.Fatalf("zeroed registry.bin: made=%v, err=%v (want rebuild)", made, err)
	}
	if _, err := readRegistry(regPath); err != nil {
		t.Fatalf("rebuilt registry.bin invalid: %v", err)
	}

	// Missing registry.bin with matching registry.version must also rebuild from kept DeviceTree.
	if err := os.Remove(regPath); err != nil {
		t.Fatal(err)
	}
	if made, err := refreshRegistry(root, ""); err != nil || !made {
		t.Fatalf("missing registry.bin: made=%v, err=%v (want rebuild)", made, err)
	}
	if _, err := readRegistry(regPath); err != nil {
		t.Fatalf("rebuilt missing registry.bin invalid: %v", err)
	}
}

// The framebuffer service says it has one full-frame layer, in a registry made now and in one
// an older fwprep made without it, which the migration gives it.
func TestFramebufferHasOneLayer(t *testing.T) {
	want := serializeRegistry(framebufferLayers())
	// The framebuffer services under v, with their properties.
	var shims func(v value) []vDict
	shims = func(v value) []vDict {
		node, children, _ := registryNodes(v)
		var found []vDict
		if class, _ := node.get("class"); class == vStr("IOMobileFramebufferShim") {
			props, _ := node.get("props")
			found = append(found, props.(vDict))
		}
		for _, c := range children {
			found = append(found, shims(c)...)
		}
		return found
	}
	check := func(what string, v value) {
		t.Helper()
		found := shims(v)
		if len(found) != 1 {
			t.Fatalf("%s: %d framebuffer services", what, len(found))
		}
		got, _ := found[0].get("IOMFBNumLayers")
		if got == nil || !bytes.Equal(serializeRegistry(got), want) {
			t.Fatalf("%s: framebuffer layers %v", what, got)
		}
		if class, _ := found[0].get("IOClass"); class != vStr("IOMobileFramebufferShim") {
			t.Fatalf("%s: the framebuffer's other properties are gone: %v", what, found[0])
		}
	}

	// A tree with a display pipe, disp0, under its root.
	dt := &dtNode{props: []dtProp{{name: "name", value: []byte("device-tree\x00")}},
		children: []*dtNode{{props: []dtProp{{name: "name", value: []byte("disp0\x00")}}}}}
	reg := buildRegistry(dt, false)
	check("made", nodeValue(reg))

	// An older registry: the same, with the framebuffer's layers taken away.
	var strip func(n *regNode)
	strip = func(n *regNode) {
		if n.class == "IOMobileFramebufferShim" {
			n.props.del("IOMFBNumLayers")
		}
		for _, c := range n.children {
			strip(c)
		}
	}
	strip(reg)
	old, err := readRegistryBytes(serializeRegistry(nodeValue(reg)))
	if err != nil {
		t.Fatal(err)
	}
	if found := shims(old); len(found) != 1 {
		t.Fatalf("old: %d framebuffer services", len(found))
	} else if v, _ := found[0].get("IOMFBNumLayers"); v != nil {
		t.Fatal("old registry still has the framebuffer's layers")
	}
	singleFramebufferLayer(old)
	check("migrated", old)
}

func readRegistryBytes(b []byte) (value, error) {
	r := registryReader{data: b[4:]}
	return r.value(0)
}

func encodeDT(n *dtNode) []byte {
	var b []byte
	b = append(b, u32(uint32(len(n.props)))...)
	b = append(b, u32(uint32(len(n.children)))...)
	for _, p := range n.props {
		name := make([]byte, 32)
		copy(name, p.name)
		b = append(b, name...)
		b = append(b, u32(uint32(len(p.value)))...)
		b = append(b, p.value...)
		for len(b)%4 != 0 {
			b = append(b, 0)
		}
	}
	for _, c := range n.children {
		b = append(b, encodeDT(c)...)
	}
	return b
}

func TestMigrateBacklightControl(t *testing.T) {
	node := nodeValue(&regNode{name: "backlight", props: vDict{{"LmaxProduct", vData(u32(500 << 16))}}})
	next := &ids{42}
	addBacklightControl(node, next)
	addBacklightControl(node, next)
	_, children, _ := registryNodes(node)
	if len(children) != 1 {
		t.Fatalf("got %d controls", len(children))
	}
	driver, _, _ := registryNodes(children[0])
	if id, _ := driver.get("id"); id != vNum(42) {
		t.Errorf("driver ID %v", id)
	}
}

func TestClampBacklightEDRHeadroom(t *testing.T) {
	dt := &dtNode{
		props: []dtProp{
			{name: "name", value: []byte("device-tree\x00")},
			{name: "model", value: []byte("iPhone14,7\x00")},
		},
		children: []*dtNode{{
			props: []dtProp{
				{name: "name", value: []byte("backlight\x00")},
				{name: "LmaxProduct", value: u32(1200 << 16)},
				{name: "LmidProduct", value: u32(155 << 16)},
				{name: "LminProduct", value: u32(2 << 16)},
				{name: "EDRPotentialHeadroom", value: u32(8 << 16)},
				{name: "EDRReferenceHeadroom", value: u32(12 << 16)},
			},
		}},
	}
	reg := buildRegistry(dt, false)
	var findBacklight func(n *regNode) *regNode
	findBacklight = func(n *regNode) *regNode {
		if n.name == "backlight" {
			return n
		}
		for _, c := range n.children {
			if f := findBacklight(c); f != nil {
				return f
			}
		}
		return nil
	}
	bl := findBacklight(reg)
	if bl == nil {
		t.Fatal("missing backlight node")
	}
	for _, key := range []string{"EDRPotentialHeadroom", "EDRReferenceHeadroom"} {
		v, _ := bl.props.get(key)
		d, ok := v.(vData)
		if !ok || len(d) != 4 {
			t.Fatalf("%s = %#v, want 4-byte vData", key, v)
		}
		if got := le.Uint32(d); got != 1<<16 {
			t.Errorf("%s = %#x, want 0x10000 (1.0)", key, got)
		}
	}
	// Panel calibration remains intact so the brightness slider still maps the full range.
	if v, _ := bl.props.get("LmaxProduct"); le.Uint32(v.(vData)) != 1200<<16 {
		t.Errorf("LmaxProduct changed: %#v", v)
	}

	// Legacy migration without a retained DeviceTree clamps existing backlight properties too.
	dir := t.TempDir()
	legacy := buildRegistry(dt, false)
	legacyBL := findBacklight(legacy)
	legacyBL.props.set("EDRPotentialHeadroom", vData(u32(8<<16)))
	legacyBL.props.set("EDRReferenceHeadroom", vData(u32(12<<16)))
	regDir := filepath.Join(dir, registryDir)
	if err := os.MkdirAll(regDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := writeRegistryAndStamp(regDir, nodeValue(legacy), "18\n"); err != nil {
		t.Fatal(err)
	}
	changed, err := refreshRegistry(dir, "")
	if err != nil || !changed {
		t.Fatalf("refreshRegistry(18) = (%v, %v), want (true, nil)", changed, err)
	}
	if b, err := os.ReadFile(filepath.Join(regDir, registryStamp)); err != nil || string(b) != registryVersion {
		t.Fatalf("migrated stamp = %q (%v), want %q", b, err, registryVersion)
	}
	migrated, err := readRegistry(filepath.Join(regDir, registryFile))
	if err != nil {
		t.Fatal(err)
	}
	var findMigrated func(v value) vDict
	findMigrated = func(v value) vDict {
		node, children, ok := registryNodes(v)
		if !ok {
			return nil
		}
		if name, _ := node.get("name"); name == vStr("backlight") {
			props, _ := node.get("props")
			d, _ := props.(vDict)
			return d
		}
		for _, c := range children {
			if d := findMigrated(c); d != nil {
				return d
			}
		}
		return nil
	}
	props := findMigrated(migrated)
	if props == nil {
		t.Fatal("migrated registry missing backlight node")
	}
	for _, key := range []string{"EDRPotentialHeadroom", "EDRReferenceHeadroom"} {
		v, _ := props.get(key)
		d, ok := v.(vData)
		if !ok || len(d) != 4 || le.Uint32(d) != 1<<16 {
			t.Errorf("migrated %s = %#v, want 0x10000 (1.0)", key, v)
		}
	}

	// Retained DeviceTree refresh upgrades phone (18 -> 19) and iPad (pad-9 -> pad-10)
	// and rebuilds with clamped headroom.
	for _, tc := range []struct {
		model, oldStamp, wantStamp string
	}{
		{"iPhone14,7", "18\n", registryVersion},
		{"iPad14,1", "pad-9\n", padRegistryVersion},
	} {
		root := t.TempDir()
		rdir := filepath.Join(root, registryDir)
		if err := os.MkdirAll(rdir, 0o755); err != nil {
			t.Fatal(err)
		}
		modelDT := &dtNode{
			props: []dtProp{
				{name: "name", value: []byte("device-tree\x00")},
				{name: "model", value: []byte(tc.model + "\x00")},
			},
			children: dt.children,
		}
		if err := os.WriteFile(filepath.Join(rdir, registryTree), encodeDT(modelDT), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := writeRegistryAndStamp(rdir, nodeValue(legacy), tc.oldStamp); err != nil {
			t.Fatal(err)
		}
		rebuilt, err := refreshRegistry(root, "")
		if err != nil || !rebuilt {
			t.Fatalf("%s refreshRegistry(%q) = (%v, %v), want (true, nil)", tc.model, tc.oldStamp, rebuilt, err)
		}
		if b, err := os.ReadFile(filepath.Join(rdir, registryStamp)); err != nil || string(b) != tc.wantStamp {
			t.Fatalf("%s stamp = %q (%v), want %q", tc.model, b, err, tc.wantStamp)
		}
		refreshed, err := readRegistry(filepath.Join(rdir, registryFile))
		if err != nil {
			t.Fatal(err)
		}
		rp := findMigrated(refreshed)
		if rp == nil {
			t.Fatalf("%s refreshed registry missing backlight node", tc.model)
		}
		for _, key := range []string{"EDRPotentialHeadroom", "EDRReferenceHeadroom"} {
			v, _ := rp.get(key)
			if d, ok := v.(vData); !ok || len(d) != 4 || le.Uint32(d) != 1<<16 {
				t.Errorf("%s refreshed %s = %#v, want 0x10000 (1.0)", tc.model, key, v)
			}
		}
	}

	// Values already <= 1.0 and missing keys are left untouched.
	untouched := vDict{{"EDRPotentialHeadroom", vData(u32(0x8000))}}
	clampBacklightEDRHeadroom(&untouched)
	if got := le.Uint32(untouched[0].v.(vData)); got != 0x8000 {
		t.Errorf("sub-1.0 headroom mutated: %#x", got)
	}
	if _, i := untouched.get("EDRReferenceHeadroom"); i >= 0 {
		t.Errorf("missing EDRReferenceHeadroom was synthesized")
	}
	exact := vDict{{"EDRPotentialHeadroom", vData(u32(1 << 16))}}
	clampBacklightEDRHeadroom(&exact)
	if got := le.Uint32(exact[0].v.(vData)); got != 1<<16 {
		t.Errorf("exact 1.0 headroom mutated: %#x", got)
	}
}

func TestOmitANEDeviceTreeNode(t *testing.T) {
	aneTree := func(model string) *dtNode {
		return &dtNode{
			props: []dtProp{
				{name: "name", value: []byte("device-tree\x00")},
				{name: "model", value: []byte(model + "\x00")},
			},
			children: []*dtNode{{
				props: []dtProp{{name: "name", value: []byte("arm-io\x00")}},
				children: []*dtNode{
					{props: []dtProp{
						{name: "name", value: []byte("ane\x00")},
						{name: "ane-type", value: u32(112)},
					}},
					{props: []dtProp{{name: "name", value: []byte("isp\x00")}}},
				},
			}},
		}
	}
	var hasNode func(v value, name string) bool
	hasNode = func(v value, name string) bool {
		node, children, ok := registryNodes(v)
		if !ok {
			return false
		}
		if n, _ := node.get("name"); n == vStr(name) {
			return true
		}
		for _, c := range children {
			if hasNode(c, name) {
				return true
			}
		}
		return false
	}

	// Fresh registries for phone, iPad, watch, and Mac omit ane while keeping its siblings.
	for _, tc := range []struct {
		model string
		mac   bool
	}{
		{"iPhone14,7", false},
		{"iPad14,1", false},
		{"Watch7,1", false},
		{"MacBookAir10,1", true},
	} {
		var reg *regNode
		if tc.mac {
			reg = buildMacRegistry(aneTree(tc.model))
		} else {
			reg = buildRegistry(aneTree(tc.model), false)
		}
		v := nodeValue(reg)
		if hasNode(v, "ane") {
			t.Errorf("%s: ane node was not omitted from IODeviceTree", tc.model)
		}
		if !hasNode(v, "arm-io") || !hasNode(v, "isp") {
			t.Errorf("%s: unrelated arm-io/isp nodes missing", tc.model)
		}
	}

	// Existing phone (v14) and iPad (pad-5) roots with a retained DeviceTree rebuild and
	// drop ane on refresh.
	attachANE := func(reg *regNode) {
		next := &ids{maxRegistryID(nodeValue(reg)) + 1}
		reg.children[1].children = append(reg.children[1].children, &regNode{
			name:   "arm-io",
			class:  "IOService",
			chain:  base,
			planes: 2,
			id:     next.take(),
			children: []*regNode{
				{
					name:   "ane",
					class:  "IOService",
					chain:  base,
					planes: 2,
					id:     next.take(),
					props:  vDict{{"ane-type", vData(u32(112))}},
				},
				{
					name:   "isp",
					class:  "IOService",
					chain:  base,
					planes: 2,
					id:     next.take(),
				},
			},
		})
	}
	for _, tc := range []struct {
		model, oldStamp, wantStamp string
	}{
		{"iPhone14,7", "14\n", registryVersion},
		{"iPad14,1", "pad-5\n", padRegistryVersion},
	} {
		root := t.TempDir()
		dir := filepath.Join(root, registryDir)
		if err := os.MkdirAll(dir, 0o755); err != nil {
			t.Fatal(err)
		}
		treeNode := aneTree(tc.model)
		if err := os.WriteFile(filepath.Join(dir, registryTree), encodeDT(treeNode), 0o644); err != nil {
			t.Fatal(err)
		}
		// Seed a prior-version registry that still carries the ane node.
		prior := buildRegistry(&dtNode{props: treeNode.props}, false)
		attachANE(prior)
		if err := writeRegistryAndStamp(dir, nodeValue(prior), tc.oldStamp); err != nil {
			t.Fatal(err)
		}
		if made, err := refreshRegistry(root, ""); err != nil || !made {
			t.Fatalf("%s refresh from %q: made=%v, err=%v", tc.model, tc.oldStamp, made, err)
		}
		if b, err := os.ReadFile(filepath.Join(dir, registryStamp)); err != nil || string(b) != tc.wantStamp {
			t.Fatalf("%s stamp = %q (%v), want %q", tc.model, b, err, tc.wantStamp)
		}
		rebuilt, err := readRegistry(filepath.Join(dir, registryFile))
		if err != nil {
			t.Fatal(err)
		}
		if hasNode(rebuilt, "ane") {
			t.Fatalf("%s rebuilt registry still contains ane node", tc.model)
		}
		if !hasNode(rebuilt, "arm-io") || !hasNode(rebuilt, "isp") {
			t.Fatalf("%s rebuilt registry lost arm-io/isp siblings", tc.model)
		}
		if made, err := refreshRegistry(root, ""); err != nil || made {
			t.Fatalf("%s second refresh: made=%v, err=%v (want no-op)", tc.model, made, err)
		}
	}

	// Legacy phone roots without a retained DeviceTree migrate from version 14 and drop
	// DeviceTree ane nodes in place without disturbing IOService entries.
	root := t.TempDir()
	dir := filepath.Join(root, registryDir)
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	dt, err := parseDT(tinyTree())
	if err != nil {
		t.Fatal(err)
	}
	legacy := buildRegistry(dt, false)
	attachANE(legacy)
	if err := writeRegistryAndStamp(dir, nodeValue(legacy), "14\n"); err != nil {
		t.Fatal(err)
	}
	if made, err := refreshRegistry(root, ""); err != nil || !made {
		t.Fatalf("migrate from v14: made=%v, err=%v", made, err)
	}
	if b, err := os.ReadFile(filepath.Join(dir, registryStamp)); err != nil || string(b) != registryVersion {
		t.Fatalf("stamp = %q (%v), want %q", b, err, registryVersion)
	}
	migrated, err := readRegistry(filepath.Join(dir, registryFile))
	if err != nil {
		t.Fatal(err)
	}
	if hasNode(migrated, "ane") {
		t.Fatal("migrated legacy registry still contains ane node")
	}
	if !hasNode(migrated, "arm-io") || !hasNode(migrated, "isp") {
		t.Fatal("migrated legacy registry lost arm-io/isp siblings")
	}
}

func padTree() []byte {
	prop := func(k, v string) []byte {
		name := make([]byte, 32)
		copy(name, k)
		val := append([]byte(v), 0)
		pad := (4 - len(val)%4) % 4
		b := append(name, u32(uint32(len(val)))...)
		b = append(b, val...)
		return append(b, make([]byte, pad)...)
	}
	b := u32(2)
	b = append(b, u32(0)...)
	b = append(b, prop("name", "device-tree")...)
	b = append(b, prop("model", "iPad14,1")...)
	return b
}

func TestRefreshPadRegistryAddsCompassMotion(t *testing.T) {
	root := t.TempDir()
	dir := filepath.Join(root, registryDir)
	tree := filepath.Join(t.TempDir(), "DeviceTree.j517ap.im4p")
	if err := os.WriteFile(tree, padTree(), 0o644); err != nil {
		t.Fatal(err)
	}
	if made, err := refreshRegistry(root, tree); err != nil || !made {
		t.Fatalf("initial pad refresh: made %v, err %v", made, err)
	}
	if err := os.WriteFile(filepath.Join(dir, registryStamp), []byte("pad-6\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if made, err := refreshRegistry(root, ""); err != nil || !made {
		t.Fatalf("pad upgrade refresh: made %v, err %v", made, err)
	}
	if b, err := os.ReadFile(filepath.Join(dir, registryStamp)); err != nil || string(b) != padRegistryVersion {
		t.Fatalf("pad stamp = %q, err = %v", b, err)
	}
	reg, err := readRegistry(filepath.Join(dir, registryFile))
	if err != nil {
		t.Fatal(err)
	}
	var count int
	var walk func(v value)
	walk = func(v value) {
		props, children, ok := registryNodes(v)
		if !ok {
			return
		}
		if name, _ := props.get("name"); name == vStr("compassmotion") || name == vStr("compassmotionaccessory") {
			count++
		}
		for _, c := range children {
			walk(c)
		}
	}
	walk(reg)
	if count != 2 {
		t.Fatalf("compassmotion service count in refreshed iPad registry = %d, want 2", count)
	}
}

func TestBuildRegistryDiskHasBlockStorageParent(t *testing.T) {
	dt := &dtNode{props: []dtProp{{name: "name", value: []byte("device-tree\x00")}}}
	reg := buildRegistry(dt, false)
	var findParent func(n, parent *regNode) *regNode
	findParent = func(n, parent *regNode) *regNode {
		if n.class == "IOMedia" && n.name == "APPLE SSD" {
			return parent
		}
		for _, c := range n.children {
			if p := findParent(c, n); p != nil {
				return p
			}
		}
		return nil
	}
	par := findParent(reg, nil)
	if par == nil || par.class != "IOBlockStorageDevice" {
		t.Fatalf("APPLE SSD parent = %#v, want IOBlockStorageDevice", par)
	}
}

func TestMigrateWrapBlockStorageDevice(t *testing.T) {
	// Legacy registry with APPLE SSD directly under AppleARMPE.
	disk := &regNode{
		name:   "APPLE SSD",
		class:  "IOMedia",
		chain:  []string{"IOMedia", "IOStorage", "IOService", "IORegistryEntry", "OSObject"},
		planes: 1,
		id:     10,
		props:  vDict{{"BSD Name", vStr("disk0")}, {"Whole", vBool(true)}, {"Size", vNum(128 << 30)}},
	}
	root := nodeValue(&regNode{
		name:     "root",
		class:    "IORegistryEntry",
		planes:   1,
		id:       1,
		children: []*regNode{{name: "AppleARMPE", class: "AppleARMPE", planes: 1, id: 2, children: []*regNode{disk}}},
	})
	next := &ids{50}
	wrapBlockStorageDevice(root, next)
	// Second call must be idempotent.
	wrapBlockStorageDevice(root, next)

	_, topKids, _ := registryNodes(root)
	_, peKids, _ := registryNodes(topKids[0])
	if len(peKids) != 1 {
		t.Fatalf("got %d AppleARMPE children, want 1", len(peKids))
	}
	blk, blkKids, _ := registryNodes(peKids[0])
	if cls, _ := blk.get("class"); cls != vStr("IOBlockStorageDevice") {
		t.Fatalf("wrapper class = %v, want IOBlockStorageDevice", cls)
	}
	if id, _ := blk.get("id"); id != vNum(50) {
		t.Fatalf("wrapper id = %v, want 50", id)
	}
	if len(blkKids) != 1 {
		t.Fatalf("got %d IOBlockStorageDevice children, want 1", len(blkKids))
	}
	child, _, _ := registryNodes(blkKids[0])
	if name, _ := child.get("name"); name != vStr("APPLE SSD") {
		t.Fatalf("child name = %v, want APPLE SSD", name)
	}

	// End-to-end refreshRegistry migration from version 16 without a retained device tree.
	tmpRoot := t.TempDir()
	dir := filepath.Join(tmpRoot, registryDir)
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	dt, err := parseDT(tinyTree())
	if err != nil {
		t.Fatal(err)
	}
	v16 := buildRegistry(dt, false)
	// Strip the IOBlockStorageDevice wrapper to simulate a version 16 registry.
	platform := v16.children[0]
	unwrapped := false
	for i, child := range platform.children {
		if child.class == "IOBlockStorageDevice" && len(child.children) == 1 {
			platform.children[i] = child.children[0]
			unwrapped = true
			break
		}
	}
	if !unwrapped {
		t.Fatal("buildRegistry did not wrap APPLE SSD under IOBlockStorageDevice")
	}
	regPath := filepath.Join(dir, registryFile)
	if err := os.WriteFile(regPath, serializeRegistry(nodeValue(v16)), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, registryStamp), []byte("16\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if made, err := refreshRegistry(tmpRoot, ""); err != nil || !made {
		t.Fatalf("refreshRegistry v16 -> v17: made=%v, err=%v", made, err)
	}
	stamp, err := os.ReadFile(filepath.Join(dir, registryStamp))
	if err != nil || string(stamp) != registryVersion {
		t.Fatalf("stamp = %q (%v), want %q", stamp, err, registryVersion)
	}
	migrated, err := readRegistry(regPath)
	if err != nil {
		t.Fatal(err)
	}
	_, mTopKids, _ := registryNodes(migrated)
	_, mPeKids, _ := registryNodes(mTopKids[0])
	foundWrapper := false
	for _, svc := range mPeKids {
		n, kids, _ := registryNodes(svc)
		if cls, _ := n.get("class"); cls == vStr("IOBlockStorageDevice") && len(kids) == 1 {
			c, _, _ := registryNodes(kids[0])
			if nm, _ := c.get("name"); nm == vStr("APPLE SSD") {
				foundWrapper = true
				break
			}
		}
	}
	if !foundWrapper {
		t.Fatal("migrated v16 registry missing IOBlockStorageDevice wrapper around APPLE SSD")
	}
	if made, err := refreshRegistry(tmpRoot, ""); err != nil || made {
		t.Fatalf("second refreshRegistry after v17 migration: made=%v, err=%v (want no-op)", made, err)
	}
}

func TestRefreshRegistryClearsMobileGestaltCache(t *testing.T) {
	writeFile := func(path string, data []byte) {
		t.Helper()
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, data, 0o644); err != nil {
			t.Fatal(err)
		}
	}
	assertGone := func(path string) {
		t.Helper()
		if _, err := os.Lstat(path); !os.IsNotExist(err) {
			t.Fatalf("expected %s to be removed, err=%v", path, err)
		}
	}
	assertExists := func(path string) {
		t.Helper()
		if _, err := os.Lstat(path); err != nil {
			t.Fatalf("expected %s to exist, err=%v", path, err)
		}
	}

	mobileRel := filepath.Join("private", "var", "mobile", "Library", "Caches", "com.apple.MobileGestalt.plist")
	groupRel := filepath.Join("private", "var", "containers", "Shared", "SystemGroup",
		"systemgroup.com.apple.mobilegestaltcache", "Library", "Caches", "com.apple.MobileGestalt.plist")

	// Rebuild from retained DeviceTree for phone (20 -> 21) and iPad (pad-11 -> pad-12).
	for _, tc := range []struct {
		name, oldStamp, wantStamp string
		tree                      []byte
	}{
		{"phone", "20\n", registryVersion, tinyTree()},
		{"ipad", "pad-11\n", padRegistryVersion, padTree()},
	} {
		t.Run(tc.name, func(t *testing.T) {
			root := t.TempDir()
			tree := filepath.Join(t.TempDir(), "DeviceTree")
			writeFile(tree, tc.tree)
			if err := installRegistry(root, tree); err != nil {
				t.Fatal(err)
			}
			writeFile(filepath.Join(root, registryDir, registryStamp), []byte(tc.oldStamp))
			mobileCache := filepath.Join(root, mobileRel)
			groupCache := filepath.Join(root, groupRel)
			writeFile(mobileCache, []byte("stale-mobile"))
			writeFile(groupCache, []byte("stale-group"))

			if made, err := refreshRegistry(root, ""); err != nil || !made {
				t.Fatalf("refresh from %q: made=%v, err=%v", tc.oldStamp, made, err)
			}
			if b, err := os.ReadFile(filepath.Join(root, registryDir, registryStamp)); err != nil || string(b) != tc.wantStamp {
				t.Fatalf("stamp = %q (%v), want %q", b, err, tc.wantStamp)
			}
			assertGone(mobileCache)
			assertGone(groupCache)

			// A second no-op refresh must leave freshly regenerated cache files untouched.
			writeFile(mobileCache, []byte("fresh-mobile"))
			writeFile(groupCache, []byte("fresh-group"))
			if made, err := refreshRegistry(root, ""); err != nil || made {
				t.Fatalf("second refresh: made=%v, err=%v (want no-op)", made, err)
			}
			assertExists(mobileCache)
			assertExists(groupCache)
		})
	}

	// Legacy migration from 18\n without a retained DeviceTree clears both cache files.
	t.Run("legacy-v18", func(t *testing.T) {
		root := t.TempDir()
		dir := filepath.Join(root, registryDir)
		dt, err := parseDT(tinyTree())
		if err != nil {
			t.Fatal(err)
		}
		if err := os.MkdirAll(dir, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := writeRegistryAndStamp(dir, nodeValue(buildRegistry(dt, false)), "18\n"); err != nil {
			t.Fatal(err)
		}
		mobileCache := filepath.Join(root, mobileRel)
		groupCache := filepath.Join(root, groupRel)
		writeFile(mobileCache, []byte("stale-mobile"))
		writeFile(groupCache, []byte("stale-group"))

		if made, err := refreshRegistry(root, ""); err != nil || !made {
			t.Fatalf("migrate from 18: made=%v, err=%v", made, err)
		}
		if b, err := os.ReadFile(filepath.Join(dir, registryStamp)); err != nil || string(b) != registryVersion {
			t.Fatalf("stamp = %q (%v), want %q", b, err, registryVersion)
		}
		assertGone(mobileCache)
		assertGone(groupCache)
	})

	// Symlinked directories or cache files pointing outside root are never followed.
	t.Run("symlinks-skipped", func(t *testing.T) {
		root := t.TempDir()
		outside := t.TempDir()
		outsideMobile := filepath.Join(outside, "mobile.plist")
		outsideGroupDir := filepath.Join(outside, "group")
		outsideGroup := filepath.Join(outsideGroupDir, "Library", "Caches", "com.apple.MobileGestalt.plist")
		writeFile(outsideMobile, []byte("keep-outside-mobile"))
		writeFile(outsideGroup, []byte("keep-outside-group"))

		mobileCache := filepath.Join(root, mobileRel)
		if err := os.MkdirAll(filepath.Dir(mobileCache), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.Symlink(outsideMobile, mobileCache); err != nil {
			t.Fatal(err)
		}
		sgDir := filepath.Join(root, "private", "var", "containers", "Shared", "SystemGroup")
		if err := os.MkdirAll(sgDir, 0o755); err != nil {
			t.Fatal(err)
		}
		linkGroup := filepath.Join(sgDir, "linked-group")
		if err := os.Symlink(outsideGroupDir, linkGroup); err != nil {
			t.Fatal(err)
		}

		clearMobileGestaltCache(root)
		assertExists(outsideMobile)
		assertExists(outsideGroup)
		assertExists(mobileCache)
		assertExists(linkGroup)
	})
}

func TestFillZeroDeviceTreeProperties(t *testing.T) {
	var encodeDT func(n *dtNode) []byte
	encodeDT = func(n *dtNode) []byte {
		var b []byte
		b = append(b, u32(uint32(len(n.props)))...)
		b = append(b, u32(uint32(len(n.children)))...)
		for _, p := range n.props {
			name := make([]byte, 32)
			copy(name, p.name)
			b = append(b, name...)
			length := uint32(len(p.value))
			if p.placeholder {
				length |= 0x80000000
			}
			b = append(b, u32(length)...)
			b = append(b, p.value...)
			for len(b)%4 != 0 {
				b = append(b, 0)
			}
		}
		for _, c := range n.children {
			b = append(b, encodeDT(c)...)
		}
		return b
	}

	makeTree := func(model string, chipID []byte) *dtNode {
		return &dtNode{
			props: []dtProp{
				{name: "name", value: []byte("device-tree\x00")},
				{name: "model", value: []byte(model + "\x00")},
			},
			children: []*dtNode{{
				props: []dtProp{
					{name: "name", value: []byte("chosen\x00")},
					{name: "chip-id", value: chipID},
					{name: "board-id", value: make([]byte, 4)},
					{name: "unique-chip-id", value: make([]byte, 8)},
					{name: "dram-vendor-id", value: make([]byte, 4)},
					{name: "region-info", value: []byte{}},
				},
			}},
		}
	}

	findValNode := func(root value, target string) (vDict, bool) {
		var walk func(value) (vDict, bool)
		walk = func(cur value) (vDict, bool) {
			n, kids, ok := registryNodes(cur)
			if !ok {
				return nil, false
			}
			if nm, _ := n.get("name"); nm == vStr(target) {
				props, _ := n.get("props")
				d, ok := props.(vDict)
				return d, ok
			}
			for _, k := range kids {
				if d, ok := walk(k); ok {
					return d, true
				}
			}
			return nil, false
		}
		return walk(root)
	}

	assertBytes := func(t *testing.T, props vDict, key string, want []byte) {
		t.Helper()
		v, idx := props.get(key)
		if idx < 0 {
			t.Fatalf("missing %s", key)
		}
		got, ok := v.(vData)
		if !ok || !bytes.Equal([]byte(got), want) {
			t.Fatalf("%s = %x (ok=%v), want %x", key, got, ok, want)
		}
	}

	for _, tc := range []struct {
		model     string
		mac       bool
		oldStamp  string
		wantStamp string
		wantChip  []byte
		wantBoard []byte
		useECID   bool
	}{
		{"iPhone14,7", false, "20\n", registryVersion, u32(0x8110), u32(0x0E), true},
		{"iPad14,1", false, "pad-11\n", padRegistryVersion, u32(0x8110), u32(0x04), true},
		{"Watch7,1", false, "3.6\n", watchRegistryVersion, u32(0x8310), u32(0x08), false},
		{"MacBookAir10,1", true, "mac-10\n", macRegistryVersion, u32(0x8103), u32(0x22), true},
	} {
		t.Run(tc.model, func(t *testing.T) {
			root := t.TempDir()
			dir := filepath.Join(root, registryDir)
			if err := os.MkdirAll(dir, 0o755); err != nil {
				t.Fatal(err)
			}
			var devID *deviceIdentity
			if tc.useECID {
				var err error
				devID, err = ensureDeviceIdentity(root)
				if err != nil {
					t.Fatal(err)
				}
			}

			// Direct build fills all-zero non-placeholder fields and keeps unrelated/empty ones.
			dt := makeTree(tc.model, make([]byte, 4))
			var reg *regNode
			if tc.mac {
				reg = buildMacRegistryWithIdentity(dt, devID)
			} else {
				reg = buildRegistryWithIdentity(dt, false, devID)
			}
			chosen := findRegNode(reg, "chosen")
			if chosen == nil {
				t.Fatal("missing chosen")
			}
			assertBytes(t, chosen.props, "chip-id", tc.wantChip)
			assertBytes(t, chosen.props, "board-id", tc.wantBoard)
			wantECID := fills["unique-chip-id"]
			if tc.useECID {
				wantECID = u64(devID.ECID)
			}
			assertBytes(t, chosen.props, "unique-chip-id", wantECID)
			assertBytes(t, chosen.props, "dram-vendor-id", make([]byte, 4))
			assertBytes(t, chosen.props, "region-info", []byte{})

			// Non-zero non-placeholder values must never be overwritten.
			customDT := makeTree(tc.model, u32(0x9999))
			var customReg *regNode
			if tc.mac {
				customReg = buildMacRegistryWithIdentity(customDT, devID)
			} else {
				customReg = buildRegistryWithIdentity(customDT, false, devID)
			}
			assertBytes(t, findRegNode(customReg, "chosen").props, "chip-id", u32(0x9999))

			// Refresh from previous stamp with retained DeviceTree rebuilds and fills.
			if err := os.WriteFile(filepath.Join(dir, registryTree), encodeDT(dt), 0o644); err != nil {
				t.Fatal(err)
			}
			// Seed an old-stamp valid registry with genuinely zeroed identity properties.
			chosen.props.set("chip-id", vData(make([]byte, 4)))
			chosen.props.set("board-id", vData(make([]byte, 4)))
			chosen.props.set("unique-chip-id", vData(make([]byte, 8)))
			assertBytes(t, chosen.props, "chip-id", make([]byte, 4))
			assertBytes(t, chosen.props, "board-id", make([]byte, 4))
			assertBytes(t, chosen.props, "unique-chip-id", make([]byte, 8))
			if err := writeRegistryAndStamp(dir, nodeValue(reg), tc.oldStamp); err != nil {
				t.Fatal(err)
			}
			if made, err := refreshRegistry(root, ""); err != nil || !made {
				t.Fatalf("refresh from %q: made=%v err=%v", tc.oldStamp, made, err)
			}
			if b, err := os.ReadFile(filepath.Join(dir, registryStamp)); err != nil || string(b) != tc.wantStamp {
				t.Fatalf("stamp = %q (%v), want %q", b, err, tc.wantStamp)
			}
			rebuilt, err := readRegistry(filepath.Join(dir, registryFile))
			if err != nil {
				t.Fatal(err)
			}
			rc, ok := findValNode(rebuilt, "chosen")
			if !ok {
				t.Fatal("rebuilt registry missing chosen")
			}
			assertBytes(t, rc, "chip-id", tc.wantChip)
			assertBytes(t, rc, "board-id", tc.wantBoard)
			assertBytes(t, rc, "unique-chip-id", wantECID)
			if made, err := refreshRegistry(root, ""); err != nil || made {
				t.Fatalf("second refresh: made=%v err=%v (want no-op)", made, err)
			}
		})
	}

	// Legacy phone roots stamped "17\n" or "18\n" without a retained DeviceTree migrate in place.
	for _, tc := range []struct{ name, oldStamp string }{
		{"legacy-v17-without-devicetree", "17\n"},
		{"legacy-v18-without-devicetree", "18\n"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			oldStamp := tc.oldStamp
			root := t.TempDir()
			dir := filepath.Join(root, registryDir)
			if err := os.MkdirAll(dir, 0o755); err != nil {
				t.Fatal(err)
			}
			devID, err := ensureDeviceIdentity(root)
			if err != nil {
				t.Fatal(err)
			}
			dt, err := parseDT(tinyTree())
			if err != nil {
				t.Fatal(err)
			}
			legacy := buildRegistry(dt, false)
			legacy.children[1].children = append(legacy.children[1].children, &regNode{
				name:   "chosen",
				class:  "IOService",
				chain:  base,
				planes: 2,
				id:     maxRegistryID(nodeValue(legacy)) + 1,
				props: vDict{
					{"chip-id", vData(make([]byte, 4))},
					{"board-id", vData(make([]byte, 4))},
					{"unique-chip-id", vData(make([]byte, 8))},
					{"dram-vendor-id", vData(make([]byte, 4))},
					{"region-info", vData([]byte("LL/A\x00"))},
				},
			})
			if err := writeRegistryAndStamp(dir, nodeValue(legacy), oldStamp); err != nil {
				t.Fatal(err)
			}
			if made, err := refreshRegistry(root, ""); err != nil || !made {
				t.Fatalf("migrate %q: made=%v err=%v", oldStamp, made, err)
			}
			migrated, err := readRegistry(filepath.Join(dir, registryFile))
			if err != nil {
				t.Fatal(err)
			}
			mc, ok := findValNode(migrated, "chosen")
			if !ok {
				t.Fatal("migrated registry missing chosen")
			}
			assertBytes(t, mc, "chip-id", u32(0x8110))
			assertBytes(t, mc, "board-id", u32(0x0E))
			assertBytes(t, mc, "unique-chip-id", u64(devID.ECID))
			assertBytes(t, mc, "dram-vendor-id", make([]byte, 4))
			assertBytes(t, mc, "region-info", []byte("LL/A\x00"))
			if made, err := refreshRegistry(root, ""); err != nil || made {
				t.Fatalf("second refresh after %q migration: made=%v err=%v", oldStamp, made, err)
			}
		})
	}
}
