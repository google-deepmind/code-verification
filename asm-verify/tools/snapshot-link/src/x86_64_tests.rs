// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Unit and integration tests for x86-64 support in `snapshot-link` (`[TEST ONLY]`).

use crate::llvm_driver;
use crate::stock_std::check_native_object_for_arch;
use crate::{Cli, link, stock, trimmed, verify};
use clap::Parser;
use object::elf;
use object::write::{Object as WriteObject, Relocation, StandardSection, Symbol, SymbolSection};
use object::{
    Architecture, BinaryFormat, Endianness, Object, ObjectKind, RelocationFlags, SymbolFlags,
    SymbolKind, SymbolScope,
};
use elf2lean::trusted_common::Arch;
use elf2lean::trusted_extractor::parse_object;
use elf2lean::untrusted_driver::{self, LlvmToolchain};
use std::path::{Path, PathBuf};
use std::process::Command;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn have_x86_64_zig_tools(test_name: &str) -> bool {
    let have_zig = untrusted_driver::find_zig_binary("snapshot-link").is_ok();
    let have_lld = link::tool("LLD", "ld.lld").is_ok();
    let have_objcopy = link::tool("LLVM_OBJCOPY", "llvm-objcopy").is_ok();
    if !(have_zig && have_lld && have_objcopy) {
        let required = std::env::var("REQUIRE_SNAPSHOT_LINK_TOOLS")
            .is_ok_and(|v| v == "1" || v.eq_ignore_ascii_case("true"));
        assert!(
            !required,
            "REQUIRE_SNAPSHOT_LINK_TOOLS=1 but zig/ld.lld/llvm-objcopy is missing for {test_name}"
        );
        eprintln!("skipping {test_name}: zig/ld.lld/llvm-objcopy unavailable");
        return false;
    }
    true
}

/// Build a minimal valid static `ET_EXEC` ELF64 image for `e_machine` with one executable `PT_LOAD`
/// segment at `vaddr` and entry point `entry`, plus an optional extra program header.
fn minimal_static_elf64(
    e_machine: u16,
    vaddr: u64,
    entry: u64,
    extra_phdr: Option<(u32, u32, u64, u64, u64, u64)>,
) -> Vec<u8> {
    let phnum: u16 = if extra_phdr.is_some() { 2 } else { 1 };
    let phoff: u64 = 64;
    let phentsize: u16 = 56;
    let file_size = 0x2000usize;
    let mut buf = vec![0u8; file_size];

    // ELF64 header
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2; // ELFCLASS64
    buf[5] = 1; // ELFDATA2LSB
    buf[6] = 1; // EV_CURRENT
    buf[16..18].copy_from_slice(&elf::ET_EXEC.0.to_le_bytes());
    buf[18..20].copy_from_slice(&e_machine.to_le_bytes());
    buf[20..24].copy_from_slice(&1u32.to_le_bytes()); // e_version
    buf[24..32].copy_from_slice(&entry.to_le_bytes());
    buf[32..40].copy_from_slice(&phoff.to_le_bytes());
    buf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    buf[54..56].copy_from_slice(&phentsize.to_le_bytes());
    buf[56..58].copy_from_slice(&phnum.to_le_bytes());

    let write_phdr = |buf: &mut [u8],
                      idx: usize,
                      p_type: u32,
                      p_flags: u32,
                      p_offset: u64,
                      p_vaddr: u64,
                      p_filesz: u64,
                      p_memsz: u64| {
        let base = 64 + idx * 56;
        buf[base..base + 4].copy_from_slice(&p_type.to_le_bytes());
        buf[base + 4..base + 8].copy_from_slice(&p_flags.to_le_bytes());
        buf[base + 8..base + 16].copy_from_slice(&p_offset.to_le_bytes());
        buf[base + 16..base + 24].copy_from_slice(&p_vaddr.to_le_bytes());
        buf[base + 24..base + 32].copy_from_slice(&p_vaddr.to_le_bytes());
        buf[base + 32..base + 40].copy_from_slice(&p_filesz.to_le_bytes());
        buf[base + 40..base + 48].copy_from_slice(&p_memsz.to_le_bytes());
        buf[base + 48..base + 56].copy_from_slice(&0x1000u64.to_le_bytes());
    };

    // Single R-X PT_LOAD mapped at `vaddr` with file offset 0x1000 (4 KiB page-congruent).
    write_phdr(
        &mut buf,
        0,
        elf::PT_LOAD.0,
        (elf::PF_R | elf::PF_X).0,
        0x1000,
        vaddr,
        0x1000,
        0x1000,
    );
    if let Some((pt, pf, off, va, fsz, msz)) = extra_phdr {
        write_phdr(&mut buf, 1, pt, pf, off, va, fsz, msz);
    }
    buf
}

fn minimal_reloc_obj(arch: Architecture) -> Vec<u8> {
    let mut obj = WriteObject::new(BinaryFormat::Elf, arch, Endianness::Little);
    let text = obj.section_id(StandardSection::Text);
    obj.append_section_data(text, &[0xc3, 0x90, 0x90, 0x90], 1);
    obj.add_symbol(Symbol {
        name: b"helper_shim".to_vec(),
        value: 0,
        size: 4,
        kind: SymbolKind::Text,
        scope: SymbolScope::Linkage,
        weak: false,
        section: SymbolSection::Section(text),
        flags: SymbolFlags::None,
    });
    obj.write().unwrap()
}

#[test]
fn cli_parses_arch_flag_and_rejects_unknown() {
    let cli = Cli::try_parse_from([
        "snapshot-link",
        "--stock",
        "--arch",
        "x86_64",
        "--config",
        "translation.toml",
        "--out-dir",
        "out",
    ])
    .unwrap();
    assert_eq!(cli.arch, Some(Arch::X86_64));

    let cli_alias = Cli::try_parse_from([
        "snapshot-link",
        "--stock",
        "--arch",
        "x86-64",
        "--config",
        "translation.toml",
        "--out-dir",
        "out",
    ])
    .unwrap();
    assert_eq!(cli_alias.arch, Some(Arch::X86_64));

    let cli_arm = Cli::try_parse_from([
        "snapshot-link",
        "--stock",
        "--arch",
        "aarch64",
        "--config",
        "translation.toml",
        "--out-dir",
        "out",
    ])
    .unwrap();
    assert_eq!(cli_arm.arch, Some(Arch::AArch64));

    let cli_default = Cli::try_parse_from([
        "snapshot-link",
        "--stock",
        "--config",
        "translation.toml",
        "--out-dir",
        "out",
    ])
    .unwrap();
    assert_eq!(cli_default.arch, None);

    let err = Cli::try_parse_from([
        "snapshot-link",
        "--stock",
        "--arch",
        "riscv64",
        "--config",
        "translation.toml",
        "--out-dir",
        "out",
    ])
    .unwrap_err();
    assert!(err.to_string().contains("invalid `--arch` value `riscv64`"));
}

#[test]
fn verify_std_elf_for_arch_enforces_x86_64_invariants() {
    // Valid x86-64 ELF with non-4-byte-aligned entry point (allowed on x86-64, forbidden on AArch64).
    let x86_elf = minimal_static_elf64(elf::EM_X86_64.0, 0x20_1000, 0x20_1003, None);
    verify::check_std_elf_for_arch(&x86_elf, Arch::X86_64)
        .expect("valid x86-64 static ET_EXEC with 1-byte-aligned entry must pass");

    // Cross-architecture rejection in both directions.
    let err_wrong_arm = verify::check_std_elf_for_arch(&x86_elf, Arch::AArch64).unwrap_err();
    assert!(format!("{err_wrong_arm:#}").contains("expected EM_AARCH64"));

    let arm_elf = minimal_static_elf64(elf::EM_AARCH64.0, 0x20_1000, 0x20_1000, None);
    verify::check_std_elf_for_arch(&arm_elf, Arch::AArch64).unwrap();
    let err_wrong_x86 = verify::check_std_elf_for_arch(&arm_elf, Arch::X86_64).unwrap_err();
    assert!(format!("{err_wrong_x86:#}").contains("expected EM_X86_64"));

    // 47-bit user VA ceiling (`X86_USER_VA_LIMIT = 0x7fff_ffff_f000`) enforced on x86-64.
    let high_va_elf = minimal_static_elf64(elf::EM_X86_64.0, 0x8000_0000_0000, 0x8000_0000_0000, None);
    let err_va = verify::check_std_elf_for_arch(&high_va_elf, Arch::X86_64).unwrap_err();
    assert!(
        format!("{err_va:#}").contains("47-bit user address space"),
        "unexpected error: {err_va:#}"
    );

    // PT_AARCH64_MEMTAG_MTE is accepted on AArch64 but rejected on x86-64.
    let x86_mte = minimal_static_elf64(
        elf::EM_X86_64.0,
        0x20_1000,
        0x20_1000,
        Some((0x7000_0002, 0, 0, 0, 0, 0)),
    );
    let err_mte = verify::check_std_elf_for_arch(&x86_mte, Arch::X86_64).unwrap_err();
    assert!(
        format!("{err_mte:#}").contains("unsupported program header type 0x70000002"),
        "unexpected error: {err_mte:#}"
    );
}

#[test]
fn check_native_object_for_arch_accepts_x86_64_and_rejects_mismatch() {
    let x86_obj = minimal_reloc_obj(Architecture::X86_64);
    let arm_obj = minimal_reloc_obj(Architecture::Aarch64);

    check_native_object_for_arch(&x86_obj, Arch::X86_64).unwrap();
    check_native_object_for_arch(&arm_obj, Arch::AArch64).unwrap();

    let e1 = check_native_object_for_arch(&arm_obj, Arch::X86_64).unwrap_err();
    assert!(format!("{e1:#}").contains("not a little-endian x86_64 ELF64 object"));

    let e2 = check_native_object_for_arch(&x86_obj, Arch::AArch64).unwrap_err();
    assert!(format!("{e2:#}").contains("not a little-endian AArch64 ELF64 object"));
}

#[test]
fn trimmed_emit_roundtrips_x86_64_object_and_relocations() {
    let mut wobj = WriteObject::new(BinaryFormat::Elf, Architecture::X86_64, Endianness::Little);
    let text = wobj.section_id(StandardSection::Text);
    // `e8 00 00 00 00 c3`: `call ext_fn; ret`
    wobj.append_section_data(text, &[0xe8, 0x00, 0x00, 0x00, 0x00, 0xc3], 16);
    wobj.add_symbol(Symbol {
        name: b"entry_fn".to_vec(),
        value: 0,
        size: 6,
        kind: SymbolKind::Text,
        scope: SymbolScope::Linkage,
        weak: false,
        section: SymbolSection::Section(text),
        flags: SymbolFlags::None,
    });
    let ext_sym = wobj.add_symbol(Symbol {
        name: b"ext_fn".to_vec(),
        value: 0,
        size: 0,
        kind: SymbolKind::Text,
        scope: SymbolScope::Linkage,
        weak: false,
        section: SymbolSection::Undefined,
        flags: SymbolFlags::None,
    });
    wobj.add_relocation(
        text,
        Relocation {
            offset: 1,
            symbol: ext_sym,
            addend: -4,
            flags: RelocationFlags::Elf {
                r_type: elf::R_X86_64_PLT32,
            },
        },
    )
    .unwrap();
    let raw = wobj.write().unwrap();

    let parsed = parse_object("x86_trim_test", raw).unwrap();
    assert_eq!(parsed.arch, Arch::X86_64);
    let emitted = trimmed::emit(&parsed).unwrap();
    let reparsed = parse_object("x86_trim_test", emitted.clone()).unwrap();
    assert_eq!(reparsed.arch, Arch::X86_64);
    trimmed::check_round_trip(&parsed, &emitted).unwrap();
}

#[test]
fn llvm_compile_args_for_x86_64_use_x86_target_and_zero_aarch64_flags() {
    let llvm = LlvmToolchain {
        clang: PathBuf::from("/usr/bin/clang"),
        clangxx: PathBuf::from("/usr/bin/clang++"),
        lld: Some(PathBuf::from("/usr/bin/ld.lld")),
        llvm_ar: None,
        llvm_ranlib: None,
        llvm_objcopy: Some(PathBuf::from("/usr/bin/llvm-objcopy")),
        sysroot: None,
        version: "clang 21.1.8".into(),
    };
    let (cc, args) = llvm_driver::build_compile_args_for_arch(&llvm, Arch::X86_64, false, "m.c", "m.o");
    assert_eq!(cc, PathBuf::from("/usr/bin/clang"));
    assert!(args.windows(2).any(|w| w == ["-target", "x86_64-linux-musl"]));
    assert!(args.iter().any(|a| a == "-march=x86-64"));
    assert!(
        args.iter().all(|a| !a.contains("aarch64")),
        "x86_64 compile args must not contain aarch64 flags: {args:?}"
    );
}

#[test]
fn non_stock_link_rejects_explicit_x86_64_arch() {
    let cli = Cli::try_parse_from([
        "snapshot-link",
        "--arch",
        "x86_64",
        "--config",
        "translation.toml",
        "--out-dir",
        "out",
    ])
    .unwrap();
    let err = link::run(cli).unwrap_err();
    assert!(
        format!("{err:#}").contains("requires `--stock`"),
        "unexpected error: {err:#}"
    );
}

/// End-to-end `snapshot-link --stock` test for x86-64:
/// 1. Auto-detects `x86_64` from `arch = "x86_64"` in `translation.toml` (with `[[native_objects]]`).
/// 2. Produces a deterministic static non-PIE `EM_X86_64` `ET_EXEC` ELF passing `check_std_elf_for_arch`.
/// 3. Records `"-m", "elf_x86_64"` (and zero AArch64 flags) in `stock-link.json`, classifies all
///    x86-64 relocations with zero unmatched sites in `census.json`, and runs natively on x86-64.
/// 4. Auto-detects `x86_64` from prebuilt `EM_X86_64` `.a` archives (no `arch` in TOML, no `--arch`)
///    combined with a `--stock-native-object` x86-64 `.o` shim.
/// 5. Explicit `--arch x86_64 --native-driver llvm --stock-self-contained-dir <dir>` links with
///    `clang` + `ld.lld` against staged x86-64 musl `crt1.o` + `libc.a`.
#[test]
fn stock_x86_64_end_to_end_auto_detect_explicit_llvm_and_native_run() {
    if !have_x86_64_zig_tools("stock_x86_64_end_to_end_auto_detect_explicit_llvm_and_native_run") {
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();

    // Shared library C source (exercises PC32/PLT32 calls, global data/rodata, and external shim).
    std::fs::write(
        root.join("calc.c"),
        r#"
#include <stddef.h>
static const char kPrefix[] = "sum=";
static int g_bias = 7;

int add_with_bias(int a, int b) {
    return a + b + g_bias;
}

const char *get_prefix(void) {
    return kPrefix;
}
"#,
    )
    .unwrap();

    std::fs::write(
        root.join("main.c"),
        r#"
#include <stdio.h>
int add_with_bias(int a, int b);
const char *get_prefix(void);

int main(void) {
    int v = add_with_bias(15, 20);
    printf("%s%d\n", get_prefix(), v);
    return (v == 42) ? 0 : 1;
}
"#,
    )
    .unwrap();

    // Case 1: `arch = "x86_64"` in `translation.toml`, no `--arch` on CLI.
    std::fs::write(
        root.join("translation_x86.toml"),
        r#"
obj_name = "calc"
arch = "x86_64"
title = "x86_64 stock link fixture"

[native_compiler]
zig_version = "0.17.1"

[[native_objects]]
name = "calc"
source = "calc.c"

[atoms]
prefix = "calc"
"#,
    )
    .unwrap();

    let out1 = root.join("out1");
    let cli1 = Cli::try_parse_from([
        "snapshot-link",
        "--stock",
        "--repo-root",
        root.to_str().unwrap(),
        "--config",
        "translation_x86.toml",
        "--main-c",
        "main.c",
        "--out-dir",
        out1.to_str().unwrap(),
        "--name",
        "calc_x86_64.elf",
    ])
    .unwrap();
    stock::run(&cli1).expect("stock x86_64 link (auto-detected from config) must succeed");

    let elf_path = out1.join("calc_x86_64.elf");
    let elf_bytes = std::fs::read(&elf_path).unwrap();
    let parsed = object::File::parse(elf_bytes.as_slice()).unwrap();
    assert_eq!(parsed.format(), BinaryFormat::Elf);
    assert_eq!(parsed.kind(), ObjectKind::Executable);
    assert_eq!(parsed.architecture(), Architecture::X86_64);
    verify::check_std_elf_for_arch(&elf_bytes, Arch::X86_64).unwrap();

    let manifest: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(out1.join("stock-link.json")).unwrap())
            .unwrap();
    assert_eq!(manifest["arch"], "x86_64");
    assert_eq!(manifest["parserCheck"], "ok");
    let lld_args: Vec<&str> = manifest["lld"]["args"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(
        lld_args.windows(2).any(|w| w == ["-m", "elf_x86_64"]),
        "x86_64 stock link must pass `-m elf_x86_64`: {lld_args:?}"
    );
    assert!(
        lld_args.iter().all(|a| !a.contains("aarch64")),
        "x86_64 stock link must pass zero aarch64 flags: {lld_args:?}"
    );

    let census: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(out1.join("census.json")).unwrap()).unwrap();
    assert_eq!(
        census["images"][0]["unmatchedSamples"]
            .as_array()
            .unwrap()
            .len(),
        0,
        "x86_64 census must have 0 unmatched relocation sites: {census:#}"
    );
    assert_eq!(
        census["images"][0]["nonRelocByteMismatchSamples"]
            .as_array()
            .unwrap()
            .len(),
        0,
        "x86_64 census must have 0 non-reloc byte mismatches: {census:#}"
    );

    // Determinism check: linking again with explicit `--arch x86_64` produces identical ELF bytes.
    let out2 = root.join("out2");
    let cli2 = Cli::try_parse_from([
        "snapshot-link",
        "--stock",
        "--arch",
        "x86_64",
        "--repo-root",
        root.to_str().unwrap(),
        "--config",
        "translation_x86.toml",
        "--main-c",
        "main.c",
        "--out-dir",
        out2.to_str().unwrap(),
        "--name",
        "calc_x86_64.elf",
    ])
    .unwrap();
    stock::run(&cli2).expect("stock x86_64 link (explicit --arch) must succeed");
    assert_eq!(
        std::fs::read(out2.join("calc_x86_64.elf")).unwrap(),
        elf_bytes,
        "x86_64 stock link must be byte-for-byte deterministic"
    );

    // Native execution check on x86-64 Linux hosts.
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let run_out = Command::new(&elf_path)
            .output()
            .expect("x86_64 static ELF must execute natively");
        assert!(
            run_out.status.success(),
            "x86_64 ELF exited with {}: {}",
            run_out.status,
            String::from_utf8_lossy(&run_out.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&run_out.stdout), "sum=42\n");
    }

    // Case 2: Auto-detect `x86_64` purely from prebuilt `EM_X86_64` `.a` archive (no `arch` in TOML,
    // no `--arch` on CLI) plus a `--stock-native-object` x86-64 `.o` shim!
    let zig = untrusted_driver::find_zig_binary("snapshot-link").unwrap();
    let calc_o = root.join("prebuilt_calc.o");
    let calc_a = root.join("libprebuilt_calc.a");
    let shim_c = root.join("shim.c");
    let shim_o = root.join("shim.o");
    std::fs::write(&shim_c, "int shim_extra(void) { return 100; }\n").unwrap();
    std::fs::write(
        root.join("main_shim.c"),
        r#"
#include <stdio.h>
int add_with_bias(int a, int b);
int shim_extra(void);
int main(void) {
    int v = add_with_bias(15, 20) + shim_extra();
    printf("%d\n", v);
    return (v == 142) ? 0 : 1;
}
"#,
    )
    .unwrap();
    for (src, dst) in [(root.join("calc.c"), &calc_o), (shim_c, &shim_o)] {
        let st = Command::new(&zig)
            .args([
                "cc",
                "-target",
                "x86_64-linux-musl",
                "-mcpu=x86_64",
                "-O2",
                "-g0",
                "-fno-pic",
                "-fno-pie",
                "-c",
            ])
            .arg(&src)
            .arg("-o")
            .arg(dst)
            .status()
            .unwrap();
        assert!(st.success());
    }
    let st = Command::new(&zig)
        .args(["ar", "rcs"])
        .arg(&calc_a)
        .arg(&calc_o)
        .status()
        .unwrap();
    assert!(st.success());

    // Note: NO `arch = ...` key in this TOML!
    std::fs::write(
        root.join("translation_auto.toml"),
        r#"
obj_name = "prebuilt_calc"
title = "Auto-detected x86_64 archive"
c_archives = ["libprebuilt_calc.a"]

[atoms]
prefix = "prebuiltCalc"
"#,
    )
    .unwrap();

    let out3 = root.join("out3");
    let cli3 = Cli::try_parse_from([
        "snapshot-link",
        "--stock",
        "--repo-root",
        root.to_str().unwrap(),
        "--config",
        "translation_auto.toml",
        "--main-c",
        "main_shim.c",
        "--stock-native-object",
        "shim.o",
        "--out-dir",
        out3.to_str().unwrap(),
        "--name",
        "auto_x86_64.elf",
    ])
    .unwrap();
    stock::run(&cli3).expect("auto-detected EM_X86_64 archive + native object must link cleanly");
    let elf3_path = out3.join("auto_x86_64.elf");
    let elf3_bytes = std::fs::read(&elf3_path).unwrap();
    verify::check_std_elf_for_arch(&elf3_bytes, Arch::X86_64).unwrap();
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let run_out = Command::new(&elf3_path).output().unwrap();
        assert!(run_out.status.success());
        assert_eq!(String::from_utf8_lossy(&run_out.stdout), "142\n");
    }

    // Reject an AArch64 `--stock-native-object` when linking x86-64.
    let bad_arm_shim = root.join("bad_arm_shim.o");
    std::fs::write(&bad_arm_shim, minimal_reloc_obj(Architecture::Aarch64)).unwrap();
    let out_bad = root.join("out_bad");
    let cli_bad = Cli::try_parse_from([
        "snapshot-link",
        "--stock",
        "--repo-root",
        root.to_str().unwrap(),
        "--config",
        "translation_auto.toml",
        "--main-c",
        "main.c",
        "--stock-native-object",
        "bad_arm_shim.o",
        "--out-dir",
        out_bad.to_str().unwrap(),
        "--name",
        "bad.elf",
    ])
    .unwrap();
    let err = stock::run(&cli_bad).unwrap_err();
    assert!(
        format!("{err:#}").contains("not a little-endian x86_64 ELF64 object"),
        "expected x86_64 native object mismatch error, got: {err:#}"
    );

    // Case 3: LLVM driver (`--native-driver llvm`) on x86-64 using `--stock-self-contained-dir`
    // populated from the staged x86-64 musl runtime (`crt1.o`, `libc.a`, `libzigc.a`,
    // `libcompiler_rt.a`) — tests `clang -target x86_64-linux-musl -march=x86-64` + `ld.lld`.
    if untrusted_driver::resolve_llvm(None, None, "snapshot-link").is_ok() {
        let sc_dir = out1.join("work/runtime");
        let out_llvm = root.join("out_llvm");
        let cli_llvm = Cli::try_parse_from([
            "snapshot-link",
            "--stock",
            "--arch",
            "x86_64",
            "--native-driver",
            "llvm",
            "--stock-self-contained-dir",
            sc_dir.to_str().unwrap(),
            "--repo-root",
            root.to_str().unwrap(),
            "--config",
            "translation_auto.toml",
            "--main-c",
            "main.c",
            "--out-dir",
            out_llvm.to_str().unwrap(),
            "--name",
            "llvm_x86_64.elf",
        ])
        .unwrap();
        stock::run(&cli_llvm).expect("x86_64 LLVM driver + self-contained musl link must succeed");
        let llvm_elf = out_llvm.join("llvm_x86_64.elf");
        let llvm_bytes = std::fs::read(&llvm_elf).unwrap();
        verify::check_std_elf_for_arch(&llvm_bytes, Arch::X86_64).unwrap();
        let llvm_manifest: serde_json::Value = serde_json::from_str(
            &std::fs::read_to_string(out_llvm.join("stock-link.json")).unwrap(),
        )
        .unwrap();
        assert_eq!(llvm_manifest["arch"], "x86_64");
        assert_eq!(llvm_manifest["driver"], "llvm");
        if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
            let run_out = Command::new(&llvm_elf).output().unwrap();
            assert!(run_out.status.success());
            assert_eq!(String::from_utf8_lossy(&run_out.stdout), "sum=42\n");
        }
    }

    // Ensure repo_root() helper compiles cleanly and points to a valid directory.
    assert!(repo_root().join("tools/snapshot-link/Cargo.toml").is_file());
}

#[test]
fn stock_x86_64_tls_gd_ld_dtpoff32_census_zero_unmatched() {
    if !have_x86_64_zig_tools("stock_x86_64_tls_gd_ld_dtpoff32_census_zero_unmatched") {
        return;
    }

    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let cfg_dir = root.join("proj");
    std::fs::create_dir_all(&cfg_dir).unwrap();

    std::fs::write(
        cfg_dir.join("tls_lib.c"),
        r#"
__attribute__((tls_model("global-dynamic"))) __thread int gd_val = 20;
__attribute__((tls_model("local-dynamic"))) static __thread int ld_arr[2] = { 10, 12 };

__attribute__((noinline)) int tls_sum(int x) {
    ld_arr[0] += x;
    return gd_val + ld_arr[0] + ld_arr[1];
}
"#,
    )
    .unwrap();
    std::fs::write(
        cfg_dir.join("main.c"),
        r#"
#include <stdio.h>
extern int tls_sum(int x);
int main(void) {
    printf("tls=%d\n", tls_sum(0));
    return 0;
}
"#,
    )
    .unwrap();
    std::fs::write(
        cfg_dir.join("translation.toml"),
        r#"
obj_name = "tls_x86"
arch = "x86_64"
title = "x86_64 TLSGD/TLSLD/DTPOFF32 stock link fixture"

[native_compiler]
zig_version = "0.17.1"

[[native_objects]]
name = "tls_lib"
source = "tls_lib.c"
c_flags = ["-O2", "-fPIC", "-ffunction-sections", "-fdata-sections"]

[atoms]
prefix = "tlsX86"
"#,
    )
    .unwrap();

    let out_dir = root.join("out");
    let cli = Cli::try_parse_from([
        "snapshot-link",
        "--stock",
        "--repo-root",
        root.to_str().unwrap(),
        "--config",
        "proj/translation.toml",
        "--main-c",
        "proj/main.c",
        "--out-dir",
        out_dir.to_str().unwrap(),
        "--name",
        "tls_x86_64.elf",
    ])
    .unwrap();
    stock::run(&cli).expect("stock x86_64 TLSGD/TLSLD/DTPOFF32 link must succeed");

    let elf_path = out_dir.join("tls_x86_64.elf");
    let elf_bytes = std::fs::read(&elf_path).unwrap();
    verify::check_std_elf_for_arch(&elf_bytes, Arch::X86_64).unwrap();

    let census: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(out_dir.join("census.json")).unwrap())
            .unwrap();
    let sites = &census["sites"]["text"];
    assert_eq!(
        sites["unmatched"].as_u64().unwrap_or(0),
        0,
        "x86_64 TLS census must have 0 unmatched sites: {census:#}"
    );
    assert_eq!(
        sites["unresolved"].as_u64().unwrap_or(0),
        0,
        "x86_64 TLS census must have 0 unresolved sites: {census:#}"
    );
    assert_eq!(
        sites["unsupported"].as_u64().unwrap_or(0),
        0,
        "x86_64 TLS census must have 0 unsupported sites: {census:#}"
    );
    assert_eq!(
        census["sections"]["nonRelocByteMismatches"]
            .as_u64()
            .unwrap_or(0),
        0,
        "x86_64 TLS census must have 0 non-reloc byte mismatches: {census:#}"
    );

    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let out = Command::new(&elf_path).output().unwrap();
        assert!(out.status.success(), "TLS ELF failed: {out:?}");
        assert_eq!(String::from_utf8_lossy(&out.stdout), "tls=42\n");
    }
}
