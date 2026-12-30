// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` End-to-end tests for `vdec_x86::emit_cert` and `x86-decompile --emit-certs`
//! targeting `ProofLib.X86.Lowering.Cert`.
//!
//! Covers:
//! 1. Cyclic x86-64 loops (`sum_loop` and constant-time `ct_upper_loop` modeled on `upper_buf`)
//!    in monolithic, sharded (`--shards 2`), and `--leak-model both` modes.
//! 2. Combined `R_X86_64_PLT32` direct `call rel32` + `R_X86_64_PC32` RIP-relative `lea` inside
//!    a real `EM_X86_64` relocatable `.o` ELF built with `object::write` and invoked through both
//!    the library API and the `x86-decompile --emit-certs` CLI.
//! 3. Real `CaseStudies/UpperCli/Generated/UpperCliMainX86Atoms.lean` (`mainAtom` with
//!    `R_X86_64_PLT32` tail call to `upper_cli_run`) and `UpperCliX86Atoms.lean` (`include_bytes%`
//!    companion `.bin` parsing).
//! 4. SSE2 `movdqu` + DIT-safe `pxor` (`rawPxor` table entry in `L2Hints`).
//! 5. Lean 4.35 `module` hygiene invariants across every emitted certificate file.

use object::write::{Object as WriteObject, Relocation as WriteRelocation, Symbol, SymbolSection};
use object::{
    Architecture, BinaryFormat, Endianness, RelocationFlags, SectionKind, SymbolFlags, SymbolKind,
    SymbolScope, elf,
};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;
use vdec_x86::emit_cert::{
    X86AtomInput, X86AtomReloc, X86CertCc, X86CertEmitConfig, X86CertLeakMode, X86DataRefKind,
    X86RelocKindLean, X86TargetRef, build_x86_atom_cert, emit_x86_atom_certs_lean,
    emit_x86_atom_certs_lean_sharded, extract_x86_elf_atoms_from_bytes, parse_x86_atoms_lean,
};

/// Cyclic `sum_loop(rdi = acc, rsi = n) -> rax` (18 bytes, 3 blocks).
const SUM_LOOP_BYTES: &[u8] = &[
    0x48, 0x85, 0xF6, // test rsi, rsi
    0x74, 0x09, // je +9 -> 0x0E
    0x48, 0x01, 0xF7, // add rdi, rsi
    0x48, 0x83, 0xEE, 0x01, // sub rsi, 1
    0xEB, 0xF2, // jmp -14 -> 0x00
    0x48, 0x89, 0xF8, // mov rax, rdi
    0xC3, // ret
];

/// Cyclic branchless ASCII uppercase buffer loop `ct_upper_loop(rdi = buf, rsi = len) -> rax = len`
/// (40 bytes, 4 blocks; uses `xor`, `cmp`, `jae`, `movzx r32, byte [rdi]`, `mov`, `sub`, `cmp`,
/// `lea`, `cmovb`, `mov [rdi], al`, `inc`, `jmp`, `mov`, `ret`).
const CT_UPPER_LOOP_BYTES: &[u8] = &[
    0x31, 0xC9, // 0x00: xor ecx, ecx
    0x48, 0x39, 0xF1, // 0x02: cmp rcx, rsi
    0x73, 0x1D, // 0x05: jae +0x1D -> 0x24
    0x0F, 0xB6, 0x07, // 0x07: movzx eax, byte [rdi]
    0x89, 0xC2, // 0x0A: mov edx, eax
    0x83, 0xEA, 0x61, // 0x0C: sub edx, 0x61
    0x83, 0xFA, 0x1A, // 0x0F: cmp edx, 0x1A
    0x44, 0x8D, 0x40, 0xE0, // 0x12: lea r8d, [rax - 0x20]
    0x41, 0x0F, 0x42, 0xC0, // 0x16: cmovb eax, r8d
    0x88, 0x07, // 0x1A: mov byte [rdi], al
    0x48, 0xFF, 0xC7, // 0x1C: inc rdi
    0x48, 0xFF, 0xC1, // 0x1F: inc rcx
    0xEB, 0xDE, // 0x22: jmp -0x22 -> 0x02
    0x48, 0x89, 0xC8, // 0x24: mov rax, rcx
    0xC3, // 0x27: ret
];

/// Combined `R_X86_64_PC32` RIP-relative `lea` + `R_X86_64_PLT32` direct `call rel32` function:
/// - `0x00`: `55`                     (`push rbp` — aligns stack by 8 for `call`)
/// - `0x01`: `48 8D 3D 00 00 00 00`   (`lea rdi, [rip + global_buf]` with `R_X86_64_PC32` at +4)
/// - `0x08`: `E8 00 00 00 00`         (`call helper_fn` with `R_X86_64_PLT32` at +9)
/// - `0x0D`: `48 83 C0 01`            (`add rax, 1`)
/// - `0x11`: `5D`                     (`pop rbp`)
/// - `0x12`: `C3`                     (`ret`)
const CALL_AND_LEA_BYTES: &[u8] = &[
    0x55, // 0x00: push rbp
    0x48, 0x8D, 0x3D, 0x00, 0x00, 0x00, 0x00, // 0x01: lea rdi, [rip + disp32]
    0xE8, 0x00, 0x00, 0x00, 0x00, // 0x08: call rel32
    0x48, 0x83, 0xC0, 0x01, // 0x0D: add rax, 1
    0x5D, // 0x11: pop rbp
    0xC3, // 0x12: ret
];

/// SSE2 `movdqu` load + DIT-safe `pxor` + `movdqu` store + `xor eax, eax; ret`.
const SSE_PXOR_BYTES: &[u8] = &[
    0xF3, 0x0F, 0x6F, 0x07, // movdqu xmm0, [rdi]
    0x66, 0x0F, 0xEF, 0xC0, // pxor xmm0, xmm0
    0xF3, 0x0F, 0x7F, 0x07, // movdqu [rdi], xmm0
    0x31, 0xC0, // xor eax, eax
    0xC3, // ret
];

fn assert_lean_cert_hygiene(src: &str, label: &str) {
    assert!(
        src.contains("Apache License, Version 2.0"),
        "{label}: missing Apache 2.0 header"
    );
    assert!(
        src.contains("\nmodule\n"),
        "{label}: missing Lean 4.35 `module` header"
    );
    assert!(
        src.contains("public import ProofLib.X86.Lowering.Cert"),
        "{label}: missing `public import ProofLib.X86.Lowering.Cert`"
    );
    assert!(
        !src.contains("import all "),
        "{label}: forbidden `import all`"
    );
    assert!(
        !src.contains("public section"),
        "{label}: forbidden blanket `public section`"
    );
    assert!(!src.contains("sorry"), "{label}: unexpected `sorry`");
    assert!(!src.contains("Arm64"), "{label}: unexpected `Arm64` leakage");

    let mut paren: i32 = 0;
    let mut bracket: i32 = 0;
    let mut brace: i32 = 0;
    let mut in_block_comment = false;
    let mut in_str = false;
    for line in src.lines() {
        let bytes = line.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            if in_block_comment {
                if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                    in_block_comment = false;
                    i += 2;
                    continue;
                }
                i += 1;
                continue;
            }
            if !in_str && i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                in_block_comment = true;
                i += 2;
                continue;
            }
            if !in_str && i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
                break;
            }
            if bytes[i] == b'"' && (i == 0 || bytes[i - 1] != b'\\') {
                in_str = !in_str;
                i += 1;
                continue;
            }
            if !in_str {
                match bytes[i] {
                    b'(' => paren += 1,
                    b')' => paren -= 1,
                    b'[' => bracket += 1,
                    b']' => bracket -= 1,
                    b'{' => brace += 1,
                    b'}' => brace -= 1,
                    _ => {}
                }
                assert!(paren >= 0, "{label}: unmatched `)` on line: {line}");
                assert!(bracket >= 0, "{label}: unmatched `]` on line: {line}");
                assert!(brace >= 0, "{label}: unmatched `}}` on line: {line}");
            }
            i += 1;
        }
    }
    assert_eq!(paren, 0, "{label}: unbalanced parentheses");
    assert_eq!(bracket, 0, "{label}: unbalanced brackets");
    assert_eq!(brace, 0, "{label}: unbalanced braces");
}

fn build_synthetic_x86_obj() -> Vec<u8> {
    let mut obj = WriteObject::new(BinaryFormat::Elf, Architecture::X86_64, Endianness::Little);

    let text_sec = obj.add_section(Vec::new(), b".text".to_vec(), SectionKind::Text);
    let global_buf_sym = obj.add_symbol(Symbol {
        name: b"global_buf".to_vec(),
        value: 0,
        size: 0,
        kind: SymbolKind::Data,
        scope: SymbolScope::Dynamic,
        weak: false,
        section: SymbolSection::Undefined,
        flags: SymbolFlags::None,
    });
    let helper_sym = obj.add_symbol(Symbol {
        name: b"helper_fn".to_vec(),
        value: 0,
        size: 0,
        kind: SymbolKind::Text,
        scope: SymbolScope::Dynamic,
        weak: false,
        section: SymbolSection::Undefined,
        flags: SymbolFlags::None,
    });

    // 1. `ct_upper_loop` at offset 0
    let upper_off = obj.append_section_data(text_sec, CT_UPPER_LOOP_BYTES, 16);
    obj.add_symbol(Symbol {
        name: b"ct_upper_loop".to_vec(),
        value: upper_off,
        size: CT_UPPER_LOOP_BYTES.len() as u64,
        kind: SymbolKind::Text,
        scope: SymbolScope::Linkage,
        weak: false,
        section: SymbolSection::Section(text_sec),
        flags: SymbolFlags::None,
    });

    // 2. `call_and_lea` with R_X86_64_PC32 (`global_buf` - 4) and R_X86_64_PLT32 (`helper_fn` - 4)
    let call_off = obj.append_section_data(text_sec, CALL_AND_LEA_BYTES, 16);
    obj.add_symbol(Symbol {
        name: b"call_and_lea".to_vec(),
        value: call_off,
        size: CALL_AND_LEA_BYTES.len() as u64,
        kind: SymbolKind::Text,
        scope: SymbolScope::Linkage,
        weak: false,
        section: SymbolSection::Section(text_sec),
        flags: SymbolFlags::None,
    });
    obj.add_relocation(
        text_sec,
        WriteRelocation {
            offset: call_off + 4,
            symbol: global_buf_sym,
            addend: -4,
            flags: RelocationFlags::Elf {
                r_type: elf::R_X86_64_PC32,
            },
        },
    )
    .expect("add PC32 reloc");
    obj.add_relocation(
        text_sec,
        WriteRelocation {
            offset: call_off + 9,
            symbol: helper_sym,
            addend: -4,
            flags: RelocationFlags::Elf {
                r_type: elf::R_X86_64_PLT32,
            },
        },
    )
    .expect("add PLT32 reloc");

    obj.write().expect("serialize synthetic EM_X86_64 object")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .expect("canonicalize repo root")
}

#[test]
fn emit_cyclic_sum_loop_monolithic_and_sharded() {
    let input = X86AtomInput {
        ident: "sumLoop".to_string(),
        atom_expr: None,
        atoms_ns: None,
        unit_name: "test.o".to_string(),
        atom_idx: 10,
        debug_name: "sum_loop".to_string(),
        export_names: vec!["sum_loop".to_string()],
        align: 16,
        bytes: SUM_LOOP_BYTES.to_vec(),
        relocs: vec![],
        switch_tables: BTreeMap::new(),
    };

    let cfg_mono = X86CertEmitConfig {
        module_name: "Test.SumLoopMono".to_string(),
        leak_mode: X86CertLeakMode::Both,
        shards: 1,
        entry_cc: X86CertCc::Sysv2,
        ..X86CertEmitConfig::default()
    };
    let built = build_x86_atom_cert(&input, &cfg_mono).expect("build sum_loop cert");
    assert_eq!(built.blocks.len(), 3);
    assert_eq!(built.frame_size, 0);
    assert_eq!(built.stack_need, 0);
    assert!(built.callees.is_empty());
    assert!(built.data_refs.is_empty());

    let mono_src = emit_x86_atom_certs_lean(std::slice::from_ref(&built), &cfg_mono);
    assert_lean_cert_hygiene(&mono_src, "sumLoop.mono");
    assert!(mono_src.contains("public theorem sumLoopCert_ok (lm : LeakModel) :"));
    assert!(mono_src.contains("cases lm <;> decide +kernel"));
    assert!(mono_src.contains("x86LowerCert_of_check"));

    let cfg_sharded = X86CertEmitConfig {
        module_name: "Test.SumLoopSharded".to_string(),
        leak_mode: X86CertLeakMode::Both,
        shards: 2,
        entry_cc: X86CertCc::Sysv2,
        ..X86CertEmitConfig::default()
    };
    let sharded_src = emit_x86_atom_certs_lean(&[built], &cfg_sharded);
    assert_lean_cert_hygiene(&sharded_src, "sumLoop.sharded");
    assert!(sharded_src.contains("checkX86AtomCertHeader sumLoopCert lm = true"));
    assert!(sharded_src.contains("checkX86AtomCertShard sumLoopCert lm 0 "));
    assert!(sharded_src.contains("ListForall2.append_zipIdx"));
    assert!(sharded_src.contains("x86LowerCert_of_shards"));
}

#[test]
fn emit_cyclic_ct_upper_loop_and_relocated_call_lea_from_elf_obj() {
    let obj_bytes = build_synthetic_x86_obj();
    let atoms =
        extract_x86_elf_atoms_from_bytes(&obj_bytes, "synth.o").expect("extract synthetic .o");
    assert_eq!(atoms.len(), 2);

    let cfg = X86CertEmitConfig {
        module_name: "Test.SynthObjCerts".to_string(),
        leak_mode: X86CertLeakMode::Both,
        shards: 2,
        entry_cc: X86CertCc::Sysv6,
        callee_cc_overrides: BTreeMap::new(),
        ..X86CertEmitConfig::default()
    };

    let mut built = Vec::new();
    for a in &atoms {
        built.push(build_x86_atom_cert(a, &cfg).expect("build cert for synthetic atom"));
    }

    let upper = built
        .iter()
        .find(|c| c.input.ident == "ct_upper_loop")
        .expect("ct_upper_loop");
    assert_eq!(upper.blocks.len(), 4);
    assert_eq!(upper.frame_size, 0);
    assert!(upper.callees.is_empty());
    assert!(upper.data_refs.is_empty());

    let call_lea = built
        .iter()
        .find(|c| c.input.ident == "call_and_lea")
        .expect("call_and_lea");
    assert_eq!(call_lea.blocks.len(), 1);
    assert_eq!(call_lea.frame_size, 8);
    assert_eq!(call_lea.stack_need, 16);
    assert_eq!(call_lea.data_refs.len(), 1);
    assert_eq!(call_lea.data_refs[0].insn_off, 1);
    assert_eq!(call_lea.data_refs[0].reloc_off, 4);
    assert_eq!(call_lea.data_refs[0].next_off, 8);
    assert_eq!(
        call_lea.data_refs[0].target,
        X86TargetRef::Sym {
            name: "global_buf".to_string(),
            weak: false
        }
    );
    assert_eq!(call_lea.data_refs[0].addend, -4);
    assert!(!call_lea.data_refs[0].is_got);

    assert_eq!(call_lea.callees.len(), 1);
    assert_eq!(call_lea.callees[0].insn_off, 8);
    assert_eq!(call_lea.callees[0].reloc_off, 9);
    assert_eq!(call_lea.callees[0].next_off, 13);
    assert_eq!(
        call_lea.callees[0].target,
        X86TargetRef::Sym {
            name: "helper_fn".to_string(),
            weak: false
        }
    );
    assert_eq!(call_lea.callees[0].addend, -4);
    assert!(!call_lea.callees[0].is_tail);

    let lean_src = emit_x86_atom_certs_lean(&built, &cfg);
    assert_lean_cert_hygiene(&lean_src, "synth_obj");
    assert!(lean_src.contains("def ct_upper_loopCert : X86AtomCert where"));
    assert!(lean_src.contains("def call_and_leaCert : X86AtomCert where"));
    assert!(lean_src.contains("movzxR32Mem8Ops"));
    assert!(lean_src.contains("store8Ops"));
    assert!(lean_src.contains(".pure (.symAddr 1 0) []"));
    assert!(lean_src.contains(".call 2 ccSysv6"));
}

#[test]
fn emit_sse_pxor_includes_raw_table_entry() {
    let input = X86AtomInput {
        ident: "zeroBuf16".to_string(),
        atom_expr: None,
        atoms_ns: None,
        unit_name: "sse.o".to_string(),
        atom_idx: 0,
        debug_name: "zero_buf16".to_string(),
        export_names: vec!["zero_buf16".to_string()],
        align: 16,
        bytes: SSE_PXOR_BYTES.to_vec(),
        relocs: vec![],
        switch_tables: BTreeMap::new(),
    };
    let cfg = X86CertEmitConfig {
        module_name: "Test.SsePxor".to_string(),
        leak_mode: X86CertLeakMode::Both,
        entry_cc: X86CertCc::Sysv2,
        ..X86CertEmitConfig::default()
    };
    let built = build_x86_atom_cert(&input, &cfg).expect("build sse pxor cert");
    assert!(built.uses_raw_pxor);
    let lean_src = emit_x86_atom_certs_lean(&[built], &cfg);
    assert_lean_cert_hygiene(&lean_src, "sse_pxor");
    assert!(lean_src.contains("id := rawPxor, eff := .pureDet, timing := .ditSafe, retTys := [.v128]"));
}

#[test]
fn parse_and_emit_real_upper_cli_main_x86_atoms() {
    let root = repo_root();
    let main_atoms_path = root.join("CaseStudies/UpperCli/Generated/UpperCliMainX86Atoms.lean");
    if !main_atoms_path.exists() {
        return;
    }

    let atoms = parse_x86_atoms_lean(&main_atoms_path, None, None)
        .expect("parse UpperCliMainX86Atoms.lean");
    assert_eq!(atoms.len(), 1);
    assert_eq!(atoms[0].ident, "main");
    assert_eq!(atoms[0].bytes.len(), 10);
    assert_eq!(atoms[0].relocs.len(), 1);
    assert_eq!(atoms[0].relocs[0].kind, X86RelocKindLean::Plt32);
    assert_eq!(
        atoms[0].relocs[0].target,
        X86TargetRef::Sym {
            name: "upper_cli_run".to_string(),
            weak: false
        }
    );

    let cfg = X86CertEmitConfig {
        module_name: "CaseStudies.UpperCli.Generated.MainCerts".to_string(),
        atoms_module: Some("CaseStudies.UpperCli.Generated.UpperCliMainX86Atoms".to_string()),
        atoms_ns: Some("CaseStudies.UpperCli.X86".to_string()),
        leak_mode: X86CertLeakMode::Both,
        shards: 1,
        entry_cc: X86CertCc::Sysv6,
        ..X86CertEmitConfig::default()
    };
    let built = build_x86_atom_cert(&atoms[0], &cfg).expect("build cert for real mainAtom");
    assert_eq!(built.callees.len(), 1);
    assert!(built.callees[0].is_tail);
    assert_eq!(built.frame_size, 8);

    let lean_src = emit_x86_atom_certs_lean(&[built], &cfg);
    assert_lean_cert_hygiene(&lean_src, "UpperCliMainX86Atoms");
    assert!(lean_src.contains("public import CaseStudies.UpperCli.Generated.UpperCliMainX86Atoms"));
    assert!(lean_src.contains("atom := CaseStudies.UpperCli.X86.mainAtom"));
    assert!(lean_src.contains(".tailCall 1 ccSysv6 [5, 4, 3, 2, 1, 0]"));
}

#[test]
fn parse_real_upper_cli_x86_atoms_with_include_bytes_bin() {
    let root = repo_root();
    let atoms_path = root.join("CaseStudies/UpperCli/Generated/UpperCliX86Atoms.lean");
    if !atoms_path.exists() {
        return;
    }

    let atoms = parse_x86_atoms_lean(&atoms_path, None, None)
        .expect("parse UpperCliX86Atoms.lean + UpperCliX86Atoms.bin");
    assert_eq!(atoms.len(), 2);

    let upper_buf = atoms
        .iter()
        .find(|a| a.ident == "upper_buf")
        .expect("upper_buf atom");
    assert_eq!(upper_buf.bytes.len(), 0x6f);
    assert!(upper_buf.relocs.is_empty());

    let upper_cli_run = atoms
        .iter()
        .find(|a| a.ident == "upper_cli_run")
        .expect("upper_cli_run atom");
    assert_eq!(upper_cli_run.bytes.len(), 0xb5);
    assert_eq!(upper_cli_run.relocs.len(), 4);
    assert!(
        upper_cli_run
            .relocs
            .iter()
            .all(|r| r.kind == X86RelocKindLean::Plt32)
    );
}

#[test]
fn emit_real_upper_cli_upper_buf_and_upper_cli_run_certs() {
    let root = repo_root();
    let atoms_path = root.join("CaseStudies/UpperCli/Generated/UpperCliX86Atoms.lean");
    if !atoms_path.exists() {
        return;
    }

    let atoms = parse_x86_atoms_lean(&atoms_path, None, None)
        .expect("parse UpperCliX86Atoms.lean + UpperCliX86Atoms.bin");

    let cfg = X86CertEmitConfig {
        module_name: "Test.UpperCliFullCerts".to_string(),
        atoms_module: Some("CaseStudies.UpperCli.Generated.UpperCliX86Atoms".to_string()),
        atoms_ns: Some("CaseStudies.UpperCli.X86".to_string()),
        leak_mode: X86CertLeakMode::Both,
        shards: 1,
        entry_cc: X86CertCc::Sysv6,
        ..X86CertEmitConfig::default()
    };

    let upper_buf_in = atoms
        .iter()
        .find(|a| a.ident == "upper_buf")
        .expect("upper_buf atom");
    let upper_cli_run_in = atoms
        .iter()
        .find(|a| a.ident == "upper_cli_run")
        .expect("upper_cli_run atom");

    let upper_buf = build_x86_atom_cert(upper_buf_in, &cfg).expect("build cert for upper_buf");
    assert_eq!(upper_buf.frame_size, 8);
    assert_eq!(upper_buf.alloca_size, 0);
    assert!(upper_buf.callees.is_empty());
    assert!(upper_buf.data_refs.is_empty());

    let upper_cli_run =
        build_x86_atom_cert(upper_cli_run_in, &cfg).expect("build cert for upper_cli_run");
    assert_eq!(upper_cli_run.frame_size, 296);
    assert_eq!(upper_cli_run.alloca_size, 256);
    assert_eq!(upper_cli_run.stack_need, 304);
    assert_eq!(upper_cli_run.callees.len(), 4);
    assert!(upper_cli_run.data_refs.is_empty());

    let lean_src = emit_x86_atom_certs_lean(&[upper_buf, upper_cli_run], &cfg);
    assert_lean_cert_hygiene(&lean_src, "UpperCliX86Atoms");
    assert!(lean_src.contains("public import CaseStudies.UpperCli.Generated.UpperCliX86Atoms"));
    assert!(lean_src.contains("atom := CaseStudies.UpperCli.X86.upper_bufAtom"));
    assert!(lean_src.contains("atom := CaseStudies.UpperCli.X86.upper_cli_runAtom"));
    assert!(lean_src.contains("allocas := [{ size := 256, align := 8 }]"));
    assert!(lean_src.contains(".allocaAddr 0 288"));
    assert!(lean_src.contains(".undef (.int .w64)"));
    assert!(lean_src.contains("cmpReg8ImmOps"));
    assert!(lean_src.contains("alu8ImmArithOps"));
    assert!(lean_src.contains("testReg8ImmOps"));
}

#[test]
fn cli_emit_certs_end_to_end_from_elf_object() {
    let tmp_dir = std::env::temp_dir().join("vdec_x86_emit_cert_cli_test");
    std::fs::create_dir_all(&tmp_dir).expect("mkdir tmp");
    let obj_path = tmp_dir.join("synth_x86.o");
    let out_lean = tmp_dir.join("SynthCerts.lean");
    std::fs::write(&obj_path, build_synthetic_x86_obj()).expect("write synth_x86.o");

    let exe = env!("CARGO_BIN_EXE_x86-decompile");
    let output = Command::new(exe)
        .args([
            "--emit-certs",
            "--elf",
            obj_path.to_str().unwrap(),
            "--out",
            out_lean.to_str().unwrap(),
            "--module",
            "Test.CliSynthCerts",
            "--fn",
            "ct_upper_loop",
            "--fn",
            "call_and_lea",
            "--leak-model",
            "both",
            "--shards",
            "2",
        ])
        .output()
        .expect("run x86-decompile --emit-certs");

    assert!(
        output.status.success(),
        "x86-decompile failed: stdout={}\nstderr={}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    let lean_src = std::fs::read_to_string(&out_lean).expect("read generated SynthCerts.lean");
    assert_lean_cert_hygiene(&lean_src, "cli_synth_certs");
    assert!(lean_src.contains("namespace Test.CliSynthCerts"));
    assert!(lean_src.contains("public theorem ct_upper_loopCert_header_ok (lm : LeakModel) :"));
    assert!(lean_src.contains("public theorem ct_upper_loopCert_shard_0 (lm : LeakModel) :"));
    assert!(lean_src.contains("public theorem ct_upper_loopLowerCert"));
    assert!(lean_src.contains("public theorem call_and_leaCert_ok (lm : LeakModel) :"));
    assert!(lean_src.contains("public theorem call_and_leaLowerCert"));

    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[test]
fn emit_inline_call_and_lea_direct_input() {
    let input = X86AtomInput {
        ident: "callAndLea".to_string(),
        atom_expr: None,
        atoms_ns: None,
        unit_name: "reloc.o".to_string(),
        atom_idx: 7,
        debug_name: "call_and_lea".to_string(),
        export_names: vec!["call_and_lea".to_string()],
        align: 16,
        bytes: CALL_AND_LEA_BYTES.to_vec(),
        relocs: vec![
            X86AtomReloc {
                offset: 4,
                kind: X86RelocKindLean::Pc32,
                target: X86TargetRef::Sym {
                    name: "global_buf".to_string(),
                    weak: false,
                },
                addend: -4,
            },
            X86AtomReloc {
                offset: 9,
                kind: X86RelocKindLean::Plt32,
                target: X86TargetRef::Sym {
                    name: "helper_fn".to_string(),
                    weak: false,
                },
                addend: -4,
            },
        ],
        switch_tables: BTreeMap::new(),
    };
    let cfg = X86CertEmitConfig {
        module_name: "Test.CallAndLea".to_string(),
        leak_mode: X86CertLeakMode::Erased,
        shards: 1,
        entry_cc: X86CertCc::Sysv6,
        ..X86CertEmitConfig::default()
    };
    let built = build_x86_atom_cert(&input, &cfg).expect("build callAndLea cert");
    let lean_src = emit_x86_atom_certs_lean(&[built], &cfg);
    assert_lean_cert_hygiene(&lean_src, "callAndLea");
    assert!(lean_src.contains("checkX86AtomCert callAndLeaCert .erased = true := by"));
}

#[test]
fn cli_config_toml_and_manifest_out_end_to_end() {
    let tmp_root = std::env::temp_dir().join(format!(
        "vdec_x86_config_e2e_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp_root);
    let build_dir = tmp_root.join("Proofs/Build");
    let gen_dir = tmp_root.join("Generated");
    std::fs::create_dir_all(&build_dir).expect("mkdir Proofs/Build");
    std::fs::create_dir_all(&gen_dir).expect("mkdir Generated");

    // 1. Write a synthetic EM_X86_64 `.o` file under `Generated/`.
    let obj_path = gen_dir.join("synth_x86.o");
    std::fs::write(&obj_path, build_synthetic_x86_obj()).expect("write synth_x86.o");

    // 2. Write a synthetic `*Atoms.lean` + companion `.bin` under `Generated/` to test
    //    `atoms = "../../Generated/..."` + `atoms_bin` + `atoms_module` + `atoms_ns`.
    let atoms_bin_path = gen_dir.join("FooX86Atoms.bin");
    std::fs::write(&atoms_bin_path, SUM_LOOP_BYTES).expect("write FooX86Atoms.bin");
    let atoms_lean_path = gen_dir.join("FooX86Atoms.lean");
    let atoms_lean_src = format!(
        r#"namespace CaseStudies.Foo.X86

def sum_loopAtomId : X86.ObjLink.AtomId := {{ unit := "foo.o", idx := 0 }}

def sum_loopAtom : X86.ObjLink.CodeAtom := {{
  id := sum_loopAtomId
  debugName := "sum_loop"
  align := 16
  bytes := include_bytes% "FooX86Atoms.bin" 0 {}
  relocs := []
}}

end CaseStudies.Foo.X86
"#,
        SUM_LOOP_BYTES.len()
    );
    std::fs::write(&atoms_lean_path, atoms_lean_src).expect("write FooX86Atoms.lean");

    // 3. Write `Proofs/Build/decompile_x86.toml` with two `[[target]]` stanzas exercising
    //    all schema fields (multi-line `fns`, `leak_model`, `shards`, `cc`, `stack_need`,
    //    inline `callee_cc = { ... }`, `atoms_bin`, and an `elf` target).
    let toml_path = build_dir.join("decompile_x86.toml");
    let toml_src = r#"# Synthetic x86-64 decompilation config
[[target]]
atoms = "../../Generated/FooX86Atoms.lean"
atoms_bin = "../../Generated/FooX86Atoms.bin"
atoms_module = "CaseStudies.Foo.Generated.FooX86Atoms"
atoms_ns = "CaseStudies.Foo.X86"
module = "CaseStudies.Foo.Generated.FooX86Certs"
out = "../../Generated/FooX86Certs.lean"
fns = [
  "sum_loop", # single function from *Atoms.lean
]
leak_model = "both"
shards = 2
cc = "sysv2"
stack_need = 16

[[target]]
elf = "../../Generated/synth_x86.o"
module = "CaseStudies.Foo.Generated.SynthX86Certs"
out = "../../Generated/SynthX86Certs.lean"
fns = ["ct_upper_loop", "call_and_lea"]
leak_model = "erased"
shards = 1
cc = "sysv6"
callee_cc = { helper_fn = "sysv2" }
"#;
    std::fs::write(&toml_path, toml_src).expect("write decompile_x86.toml");

    let manifest_with_base = gen_dir.join(".rustExports.decompile_x86.outputs");
    let exe = env!("CARGO_BIN_EXE_x86-decompile");

    // Run with `--base-dir` (matching `scripts/LakeExports.lean` `ensureX86Decompiles`).
    let output = Command::new(exe)
        .args([
            "--config",
            toml_path.to_str().unwrap(),
            "--base-dir",
            tmp_root.to_str().unwrap(),
            "--manifest-out",
            manifest_with_base.to_str().unwrap(),
            "--quiet",
        ])
        .output()
        .expect("run x86-decompile --config");
    assert!(
        output.status.success(),
        "x86-decompile --config failed: stdout={}\nstderr={}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    let foo_out = gen_dir.join("FooX86Certs.lean");
    let synth_out = gen_dir.join("SynthX86Certs.lean");
    let foo_src = std::fs::read_to_string(&foo_out).expect("read FooX86Certs.lean");
    let synth_src = std::fs::read_to_string(&synth_out).expect("read SynthX86Certs.lean");

    assert_lean_cert_hygiene(&foo_src, "config.FooX86Certs");
    assert!(foo_src.contains("public import CaseStudies.Foo.Generated.FooX86Atoms"));
    assert!(foo_src.contains("namespace CaseStudies.Foo.Generated.FooX86Certs"));
    assert!(foo_src.contains("atom := CaseStudies.Foo.X86.sum_loopAtom"));
    assert!(foo_src.contains("public theorem sum_loopCert_header_ok (lm : LeakModel) :"));
    assert!(foo_src.contains("stackNeed := 16"));

    assert_lean_cert_hygiene(&synth_src, "config.SynthX86Certs");
    assert!(synth_src.contains("namespace CaseStudies.Foo.Generated.SynthX86Certs"));
    assert!(synth_src.contains("public theorem ct_upper_loopLowerCert"));
    assert!(synth_src.contains("public theorem call_and_leaLowerCert"));
    assert!(synth_src.contains("ccId := ccSysv2"));

    let manifest_body =
        std::fs::read_to_string(&manifest_with_base).expect("read manifest with base-dir");
    assert_eq!(
        manifest_body,
        "Generated/FooX86Certs.lean\nGenerated/SynthX86Certs.lean\n"
    );

    // Record mtime and re-run to confirm write-only-if-changed preserves mtimes.
    let foo_mtime_before = std::fs::metadata(&foo_out)
        .expect("stat FooX86Certs.lean")
        .modified()
        .expect("mtime before");
    let synth_mtime_before = std::fs::metadata(&synth_out)
        .expect("stat SynthX86Certs.lean")
        .modified()
        .expect("mtime before");
    std::thread::sleep(std::time::Duration::from_millis(20));

    // Re-run WITHOUT `--base-dir`: manifest paths should be relative to the TOML directory.
    let manifest_no_base = gen_dir.join(".no_base.outputs");
    let output2 = Command::new(exe)
        .args([
            "--config",
            toml_path.to_str().unwrap(),
            "--manifest-out",
            manifest_no_base.to_str().unwrap(),
            "--quiet",
        ])
        .output()
        .expect("re-run x86-decompile --config");
    assert!(
        output2.status.success(),
        "second x86-decompile --config failed: stderr={}",
        String::from_utf8_lossy(&output2.stderr)
    );
    assert_eq!(
        std::fs::metadata(&foo_out)
            .expect("stat FooX86Certs.lean after")
            .modified()
            .expect("mtime after"),
        foo_mtime_before,
        "unchanged FooX86Certs.lean mtime must be preserved"
    );
    assert_eq!(
        std::fs::metadata(&synth_out)
            .expect("stat SynthX86Certs.lean after")
            .modified()
            .expect("mtime after"),
        synth_mtime_before,
        "unchanged SynthX86Certs.lean mtime must be preserved"
    );

    let manifest_no_base_body =
        std::fs::read_to_string(&manifest_no_base).expect("read manifest without base-dir");
    assert_eq!(
        manifest_no_base_body,
        "../../Generated/FooX86Certs.lean\n../../Generated/SynthX86Certs.lean\n"
    );

    // Verify unknown keys fail with a clear diagnostic.
    let bad_toml = build_dir.join("bad.toml");
    std::fs::write(&bad_toml, "[[target]]\nbogus_key = \"x\"\n").expect("write bad.toml");
    let bad_out = Command::new(exe)
        .args(["--config", bad_toml.to_str().unwrap()])
        .output()
        .expect("run x86-decompile on bad.toml");
    assert!(!bad_out.status.success(), "bad.toml must fail");
    let bad_stderr = String::from_utf8_lossy(&bad_out.stderr);
    assert!(
        bad_stderr.contains("unknown `[[target]]` key `bogus_key`"),
        "unexpected stderr for bad.toml: {bad_stderr}"
    );

    let _ = std::fs::remove_dir_all(&tmp_root);
}

#[test]
fn emit_wave2_alu_shifts_mul_bitops_and_mem_cmp() {
    // Exercises unary ALU, shifts/rotates, 128-bit `mul`, `bsr`, mem-dst `cmpb`, and unbound `setcc`.
    let bytes: Vec<u8> = vec![
        0x80, 0x3C, 0x37, 0x0A, // cmp byte ptr [rdi + rsi], 0x0a
        0x41, 0x0F, 0x94, 0xC2, // sete r10b (r10 unbound -> emits .undef)
        0x48, 0xFF, 0xC6, // inc rsi
        0x48, 0xF7, 0xDE, // neg rsi
        0x48, 0xC1, 0xE6, 0x03, // shl rsi, 3
        0x48, 0x89, 0xF0, // mov rax, rsi
        0x48, 0xF7, 0xE2, // mul rdx (128-bit rdx:rax := rax * rdx)
        0x48, 0x0F, 0xBD, 0xC0, // bsr rax, rax
        0x49, 0x0F, 0xB6, 0xCA, // movzx rcx, r10b
        0x48, 0x01, 0xC8, // add rax, rcx
        0xC3, // ret
    ];
    let input = X86AtomInput {
        ident: "wave2AluMix".to_string(),
        atom_expr: None,
        atoms_ns: None,
        unit_name: "wave2.o".to_string(),
        atom_idx: 1,
        debug_name: "wave2_alu_mix".to_string(),
        export_names: vec!["wave2_alu_mix".to_string()],
        align: 16,
        bytes,
        relocs: vec![],
        switch_tables: BTreeMap::new(),
    };
    let cfg = X86CertEmitConfig {
        module_name: "Test.Wave2AluMix".to_string(),
        leak_mode: X86CertLeakMode::Erased,
        shards: 1,
        entry_cc: X86CertCc::Sysv6,
        ..X86CertEmitConfig::default()
    };
    let built = build_x86_atom_cert(&input, &cfg).expect("build wave2AluMix cert");
    let lean_src = emit_x86_atom_certs_lean(&[built], &cfg);
    assert_lean_cert_hygiene(&lean_src, "wave2AluMix");
    assert!(lean_src.contains(".undef (.int .w64)"));
    assert!(lean_src.contains("bsrReg64Ops"));
    assert!(lean_src.contains(".bin .mulhU .w64"));
}

#[test]
fn emit_wave2_xmm_gpr_and_extended_cc_got_call() {
    // `sysv-float1-ret2` (`xmm0`, `rdi` -> `rax`, `rdx`) with scratch `push rax`,
    // `movq rax, xmm0`, GOT indirect `call *[rip + disp32]`, and `add rsp, 8; ret`.
    let bytes: Vec<u8> = vec![
        0x50, // push rax (scratch 8-byte alignment)
        0x66, 0x48, 0x0F, 0x7E, 0xC7, // movq rdi, xmm0
        0xFF, 0x15, 0x00, 0x00, 0x00, 0x00, // call [rip + disp32]@GOTPCREL
        0x48, 0x89, 0xC2, // mov rdx, rax
        0x48, 0x83, 0xC4, 0x08, // add rsp, 8
        0xC3, // ret
    ];
    let input = X86AtomInput {
        ident: "wave2FloatGot".to_string(),
        atom_expr: None,
        atoms_ns: None,
        unit_name: "wave2.o".to_string(),
        atom_idx: 2,
        debug_name: "wave2_float_got".to_string(),
        export_names: vec!["wave2_float_got".to_string()],
        align: 16,
        bytes,
        relocs: vec![X86AtomReloc {
            offset: 8,
            kind: X86RelocKindLean::RexGotPcRelX,
            target: X86TargetRef::Sym {
                name: "helper_fn".to_string(),
                weak: false,
            },
            addend: -4,
        }],
        switch_tables: BTreeMap::new(),
    };
    let mut callee_ccs = BTreeMap::new();
    callee_ccs.insert("helper_fn".to_string(), X86CertCc::Sysv6);
    let cfg = X86CertEmitConfig {
        module_name: "Test.Wave2FloatGot".to_string(),
        leak_mode: X86CertLeakMode::Erased,
        shards: 1,
        entry_cc: X86CertCc::SysvFloat1Ret2,
        callee_cc_overrides: callee_ccs,
        ..X86CertEmitConfig::default()
    };
    let built = build_x86_atom_cert(&input, &cfg).expect("build wave2FloatGot cert");
    assert_eq!(built.frame_size, 8);
    assert_eq!(built.callees.len(), 1);
    assert!(built.callees[0].is_got);
    let lean_src = emit_x86_atom_certs_lean(&[built], &cfg);
    assert_lean_cert_hygiene(&lean_src, "wave2FloatGot");
    assert!(lean_src.contains("isGot := true"));
    assert!(lean_src.contains("x86CertCallConvTable.lookup"));
    assert!(lean_src.contains("X86AtomEnvExtOk"));
    assert!(lean_src.contains("x86LowerCert_of_check_ext"));
}

#[test]
fn emit_wave2_reloc_abs32_and_pc32_load() {
    // Exercises `.abs32MovImm`, `.abs32sDisp`, and `.pc32Load` data-reference relocations.
    let bytes: Vec<u8> = vec![
        0xB8, 0x00, 0x00, 0x00, 0x00, // mov eax, imm32 (R_X86_64_32)
        0x48, 0x8B, 0x0C, 0xFD, 0x00, 0x00, 0x00, 0x00, // mov rcx, [rdi*8 + disp32] (R_X86_64_32S)
        0x48, 0x8B, 0x15, 0x00, 0x00, 0x00, 0x00, // mov rdx, [rip + disp32] (R_X86_64_PC32)
        0x48, 0x01, 0xC8, // add rax, rcx
        0x48, 0x01, 0xD0, // add rax, rdx
        0xC3, // ret
    ];
    let input = X86AtomInput {
        ident: "wave2DataRefs".to_string(),
        atom_expr: None,
        atoms_ns: None,
        unit_name: "wave2.o".to_string(),
        atom_idx: 3,
        debug_name: "wave2_data_refs".to_string(),
        export_names: vec!["wave2_data_refs".to_string()],
        align: 16,
        bytes,
        relocs: vec![
            X86AtomReloc {
                offset: 1,
                kind: X86RelocKindLean::Abs32,
                target: X86TargetRef::Sym {
                    name: "tbl_a".to_string(),
                    weak: false,
                },
                addend: 0,
            },
            X86AtomReloc {
                offset: 9,
                kind: X86RelocKindLean::Abs32s,
                target: X86TargetRef::Sym {
                    name: "tbl_b".to_string(),
                    weak: false,
                },
                addend: 16,
            },
            X86AtomReloc {
                offset: 16,
                kind: X86RelocKindLean::Pc32,
                target: X86TargetRef::Sym {
                    name: "const_c".to_string(),
                    weak: false,
                },
                addend: -4,
            },
        ],
        switch_tables: BTreeMap::new(),
    };
    let cfg = X86CertEmitConfig {
        module_name: "Test.Wave2DataRefs".to_string(),
        leak_mode: X86CertLeakMode::Erased,
        shards: 1,
        entry_cc: X86CertCc::Sysv6,
        ..X86CertEmitConfig::default()
    };
    let built = build_x86_atom_cert(&input, &cfg).expect("build wave2DataRefs cert");
    assert_eq!(built.data_refs.len(), 3);
    assert_eq!(built.data_refs[0].kind, X86DataRefKind::Abs32MovImm);
    assert_eq!(built.data_refs[1].kind, X86DataRefKind::Abs32sDisp);
    assert_eq!(built.data_refs[2].kind, X86DataRefKind::Pc32Load);
    let lean_src = emit_x86_atom_certs_lean(&[built], &cfg);
    assert_lean_cert_hygiene(&lean_src, "wave2DataRefs");
    assert!(lean_src.contains("kind := .abs32MovImm"));
    assert!(lean_src.contains("kind := .abs32sDisp"));
    assert!(lean_src.contains("kind := .pc32Load"));
}

#[test]
fn emit_wave2_cold_trap_blocks_unreachable() {
    // 0: test rdi, rdi (48 85 ff)
    // 3: jz +4 (74 04) -> 9 (ud2 trap block)
    // 5: mov rax, rdi (48 89 f8)
    // 8: ret (c3)
    // 9: ud2 (0f 0b)
    let bytes: Vec<u8> = vec![
        0x48, 0x85, 0xFF, // test rdi, rdi
        0x74, 0x04, // jz +4 -> 9
        0x48, 0x89, 0xF8, // mov rax, rdi
        0xC3, // ret
        0x0F, 0x0B, // ud2
    ];
    let input = X86AtomInput {
        ident: "wave2ColdTrap".to_string(),
        atom_expr: None,
        atoms_ns: None,
        unit_name: "trap.o".to_string(),
        atom_idx: 4,
        debug_name: "wave2_cold_trap".to_string(),
        export_names: vec!["wave2_cold_trap".to_string()],
        align: 16,
        bytes,
        relocs: vec![],
        switch_tables: BTreeMap::new(),
    };
    let cfg = X86CertEmitConfig {
        module_name: "Test.Wave2ColdTrap".to_string(),
        leak_mode: X86CertLeakMode::Erased,
        shards: 1,
        entry_cc: X86CertCc::Sysv6,
        ..X86CertEmitConfig::default()
    };
    let built = build_x86_atom_cert(&input, &cfg).expect("build wave2ColdTrap cert");
    let lean_src = emit_x86_atom_certs_lean(&[built], &cfg);
    assert_lean_cert_hygiene(&lean_src, "wave2ColdTrap");
    assert!(lean_src.contains(".unreachable"));
}

#[test]
fn emit_wave3_rmw_mem_alu_atomics_xchg_and_high8() {
    // RMW mem-dst ALU + LockAlu + LockCmpxchg + XchgMem + high-8-bit store + mem-dst Inc.
    let bytes: Vec<u8> = vec![
        0x01, 0x37, // add dword ptr [rdi], esi
        0x80, 0x4F, 0x08, 0x03, // or byte ptr [rdi + 8], 3
        0xF0, 0x21, 0x57, 0x10, // lock and dword ptr [rdi + 16], edx
        0x48, 0x89, 0xF0, // mov rax, rsi
        0xF0, 0x48, 0x0F, 0xB1, 0x57, 0x18, // lock cmpxchg qword ptr [rdi + 24], rdx
        0x87, 0x4F, 0x20, // xchg dword ptr [rdi + 32], ecx
        0x88, 0x67, 0x28, // mov byte ptr [rdi + 40], ah
        0xFF, 0x47, 0x2C, // inc dword ptr [rdi + 44]
        0xC3, // ret
    ];
    let input = X86AtomInput {
        ident: "wave3MemAluAtomics".to_string(),
        atom_expr: None,
        atoms_ns: None,
        unit_name: "wave3.o".to_string(),
        atom_idx: 10,
        debug_name: "wave3_mem_alu_atomics".to_string(),
        export_names: vec!["wave3_mem_alu_atomics".to_string()],
        align: 16,
        bytes,
        relocs: vec![],
        switch_tables: BTreeMap::new(),
    };
    let cfg = X86CertEmitConfig {
        module_name: "Test.Wave3MemAlu".to_string(),
        leak_mode: X86CertLeakMode::Erased,
        shards: 1,
        entry_cc: X86CertCc::Sysv6,
        ..X86CertEmitConfig::default()
    };
    let built = build_x86_atom_cert(&input, &cfg).expect("build wave3MemAluAtomics cert");
    let lean_src = emit_x86_atom_certs_lean(&[built], &cfg);
    assert_lean_cert_hygiene(&lean_src, "wave3MemAluAtomics");
    assert!(lean_src.contains(".rmwAtm .add .w32 .seqCst"));
    assert!(lean_src.contains(".rmwAtm .or .w8 .seqCst"));
    assert!(lean_src.contains(".rmwAtm .and .w32 .seqCst"));
    assert!(lean_src.contains(".casAtm .w64 .seqCst .seqCst"));
    assert!(lean_src.contains(".rmwAtm .xchg .w32 .seqCst"));
}

#[test]
fn emit_wave3_sse2_packed_w16_and_bittest_d32() {
    // SSE2 packed-byte pipeline + 16-bit ops + D32 bt/bts/btr/btc.
    let bytes: Vec<u8> = vec![
        0x66, 0x0F, 0x6E, 0xC7, // movd xmm0, edi
        0x66, 0x0F, 0x60, 0xC0, // punpcklbw xmm0, xmm0
        0xF2, 0x0F, 0x70, 0xC0, 0x00, // pshuflw xmm0, xmm0, 0
        0x66, 0x0F, 0x70, 0xC0, 0x00, // pshufd xmm0, xmm0, 0
        0x66, 0x0F, 0x76, 0xC9, // pcmpeqd xmm1, xmm1
        0x66, 0x0F, 0x74, 0xC1, // pcmpeqb xmm0, xmm1
        0x66, 0x0F, 0x64, 0xC1, // pcmpgtb xmm0, xmm1
        0x66, 0x0F, 0xD7, 0xC0, // pmovmskb eax, xmm0
        0x66, 0x21, 0xF0, // and ax, si
        0x66, 0x39, 0xD0, // cmp ax, dx
        0x66, 0x0F, 0xBD, 0xC0, // bsr ax, ax
        0x0F, 0xBA, 0xE0, 0x05, // bt eax, 5
        0x0F, 0xAB, 0xF0, // bts eax, esi
        0xC3, // ret
    ];
    let input = X86AtomInput {
        ident: "wave3SseBitTest".to_string(),
        atom_expr: None,
        atoms_ns: None,
        unit_name: "wave3.o".to_string(),
        atom_idx: 11,
        debug_name: "wave3_sse_bittest".to_string(),
        export_names: vec!["wave3_sse_bittest".to_string()],
        align: 16,
        bytes,
        relocs: vec![],
        switch_tables: BTreeMap::new(),
    };
    let cfg = X86CertEmitConfig {
        module_name: "Test.Wave3SseBitTest".to_string(),
        leak_mode: X86CertLeakMode::Erased,
        shards: 1,
        entry_cc: X86CertCc::Sysv6,
        ..X86CertEmitConfig::default()
    };
    let built = build_x86_atom_cert(&input, &cfg).expect("build wave3SseBitTest cert");
    let lean_src = emit_x86_atom_certs_lean(&[built], &cfg);
    assert_lean_cert_hygiene(&lean_src, "wave3SseBitTest");
    assert!(lean_src.contains("rawSsePmovmskb"));
    assert!(lean_src.contains("rawSsePunpcklbw"));
    assert!(lean_src.contains("rawSsePcmpeqb"));
    assert!(lean_src.contains("rawSsePcmpgtb"));
}

#[test]
fn emit_wave3_call_ind_reg_mem_and_scratch_pop() {
    // Scratch `push rax; ...; call r10; call [rax]; pop rcx; ret`.
    let bytes: Vec<u8> = vec![
        0x50, // push rax (scratch alignment)
        0x49, 0x89, 0xFA, // mov r10, rdi
        0x41, 0xFF, 0xD2, // call r10
        0xFF, 0x10, // call qword ptr [rax]
        0x59, // pop rcx (scratch pop!)
        0xC3, // ret
    ];
    let input = X86AtomInput {
        ident: "wave3CallInd".to_string(),
        atom_expr: None,
        atoms_ns: None,
        unit_name: "wave3.o".to_string(),
        atom_idx: 12,
        debug_name: "wave3_call_ind".to_string(),
        export_names: vec!["wave3_call_ind".to_string()],
        align: 16,
        bytes,
        relocs: vec![],
        switch_tables: BTreeMap::new(),
    };
    let cfg = X86CertEmitConfig {
        module_name: "Test.Wave3CallInd".to_string(),
        leak_mode: X86CertLeakMode::Erased,
        shards: 1,
        entry_cc: X86CertCc::Sysv6,
        ..X86CertEmitConfig::default()
    };
    let built = build_x86_atom_cert(&input, &cfg).expect("build wave3CallInd cert");
    assert!(built.has_call_ind);
    assert_eq!(built.frame_size, 8);
    let lean_src = emit_x86_atom_certs_lean(&[built], &cfg);
    assert_lean_cert_hygiene(&lean_src, "wave3CallInd");
    assert!(lean_src.contains("hasCallInd := true"));
    assert!(lean_src.contains(".callInd "));
}

#[test]
fn emit_wave3_rip_rel_got_abs32s_and_noreturn() {
    // RIP-rel mov store + movdqu load + GOTPCREL load + Abs32sMovMemImm + SIB reloc ALU + noreturn call.
    let bytes: Vec<u8> = vec![
        0x50, // 0: push rax (align stack for call)
        0x89, 0x3D, 0x00, 0x00, 0x00, 0x00, // 1: mov [rip+disp32], edi (reloc @3)
        0xF3, 0x0F, 0x6F, 0x05, 0x00, 0x00, 0x00, 0x00, // 7: movdqu xmm0, [rip+disp32] (reloc @11)
        0x48, 0x8B, 0x0D, 0x00, 0x00, 0x00, 0x00, // 15: mov rcx, [rip+disp32]@GOTPCREL (reloc @18)
        0x48, 0xC7, 0x07, 0x00, 0x00, 0x00, 0x00, // 22: mov qword ptr [rdi], imm32s (reloc @25)
        0x03, 0x14, 0xB5, 0x00, 0x00, 0x00, 0x00, // 29: add edx, dword ptr [rsi*4 + disp32] (reloc @32)
        0x89, 0xD0, // 36: mov eax, edx
        0x48, 0x85, 0xF6, // 38: test rsi, rsi
        0x74, 0x05, // 41: jz +5 -> 48 (noreturn call)
        0x48, 0x83, 0xC4, 0x08, // 43: add rsp, 8
        0xC3, // 47: ret
        0xE8, 0x00, 0x00, 0x00, 0x00, // 48: call noreturn_abort (reloc @49, no fallthrough!)
    ];
    let input = X86AtomInput {
        ident: "wave3RelocNoreturn".to_string(),
        atom_expr: None,
        atoms_ns: None,
        unit_name: "wave3.o".to_string(),
        atom_idx: 13,
        debug_name: "wave3_reloc_noreturn".to_string(),
        export_names: vec!["wave3_reloc_noreturn".to_string()],
        align: 16,
        bytes,
        relocs: vec![
            X86AtomReloc {
                offset: 3,
                kind: X86RelocKindLean::Pc32,
                target: X86TargetRef::Sym {
                    name: "g_counter".to_string(),
                    weak: false,
                },
                addend: -4,
            },
            X86AtomReloc {
                offset: 11,
                kind: X86RelocKindLean::Pc32,
                target: X86TargetRef::Sym {
                    name: "g_vec16".to_string(),
                    weak: false,
                },
                addend: -4,
            },
            X86AtomReloc {
                offset: 18,
                kind: X86RelocKindLean::RexGotPcRelX,
                target: X86TargetRef::Sym {
                    name: "g_ext_ptr".to_string(),
                    weak: false,
                },
                addend: -4,
            },
            X86AtomReloc {
                offset: 25,
                kind: X86RelocKindLean::Abs32s,
                target: X86TargetRef::Sym {
                    name: "g_tag_sym".to_string(),
                    weak: false,
                },
                addend: 0,
            },
            X86AtomReloc {
                offset: 32,
                kind: X86RelocKindLean::Abs32s,
                target: X86TargetRef::Sym {
                    name: "g_u32_tbl".to_string(),
                    weak: false,
                },
                addend: 0,
            },
            X86AtomReloc {
                offset: 49,
                kind: X86RelocKindLean::Plt32,
                target: X86TargetRef::Sym {
                    name: "noreturn_abort".to_string(),
                    weak: false,
                },
                addend: -4,
            },
        ],
        switch_tables: BTreeMap::new(),
    };
    let cfg = X86CertEmitConfig {
        module_name: "Test.Wave3Reloc".to_string(),
        leak_mode: X86CertLeakMode::Erased,
        shards: 1,
        entry_cc: X86CertCc::Sysv6,
        ..X86CertEmitConfig::default()
    };
    let built = build_x86_atom_cert(&input, &cfg).expect("build wave3RelocNoreturn cert");
    assert_eq!(built.data_refs.len(), 5);
    assert!(built.data_refs.iter().any(|d| d.is_got));
    assert!(
        built
            .data_refs
            .iter()
            .any(|d| d.kind == X86DataRefKind::Abs32sMovMemImm)
    );
    let lean_src = emit_x86_atom_certs_lean(&[built], &cfg);
    assert_lean_cert_hygiene(&lean_src, "wave3RelocNoreturn");
    assert!(lean_src.contains("isGot := true"));
    assert!(lean_src.contains("kind := .abs32sMovMemImm"));
    assert!(lean_src.contains(".unreachable"));
}

#[test]
fn emit_wave3_redzone_stackarg_push_and_switch_table() {
    // 1. Leaf red-zone frame (`push rbp; mov rbp, rsp; mov [rbp-8], rdi; mov rax, [rbp-8]; pop rbp; ret`).
    let redzone_bytes: Vec<u8> = vec![
        0x55, // push rbp
        0x48, 0x89, 0xE5, // mov rbp, rsp
        0x48, 0x89, 0x7D, 0xF8, // mov [rbp - 8], rdi
        0x48, 0x8B, 0x45, 0xF8, // mov rax, [rbp - 8]
        0x5D, // pop rbp
        0xC3, // ret
    ];
    let redzone_in = X86AtomInput {
        ident: "wave3Redzone".to_string(),
        atom_expr: None,
        atoms_ns: None,
        unit_name: "wave3.o".to_string(),
        atom_idx: 14,
        debug_name: "wave3_redzone".to_string(),
        export_names: vec!["wave3_redzone".to_string()],
        align: 16,
        bytes: redzone_bytes,
        relocs: vec![],
        switch_tables: BTreeMap::new(),
    };
    let cfg = X86CertEmitConfig {
        module_name: "Test.Wave3Frames".to_string(),
        leak_mode: X86CertLeakMode::Erased,
        shards: 1,
        entry_cc: X86CertCc::Sysv6,
        ..X86CertEmitConfig::default()
    };
    let built_rz = build_x86_atom_cert(&redzone_in, &cfg).expect("build wave3Redzone cert");
    assert_eq!(built_rz.frame_size, 136);

    // 2. Stack-arg pushes (`push rbp; mov rbp, rsp; mov eax, 7; push rax; push rdi; call fn7; add rsp, 16; pop rbp; ret`).
    let stackarg_bytes: Vec<u8> = vec![
        0x55, // 0: push rbp
        0x48, 0x89, 0xE5, // 1: mov rbp, rsp
        0xB8, 0x07, 0x00, 0x00, 0x00, // 4: mov eax, 7
        0x50, // 9: push rax
        0x57, // 10: push rdi
        0xE8, 0x00, 0x00, 0x00, 0x00, // 11: call fn7 (reloc @12)
        0x48, 0x83, 0xC4, 0x10, // 16: add rsp, 16
        0x5D, // 20: pop rbp
        0xC3, // 21: ret
    ];
    let stackarg_in = X86AtomInput {
        ident: "wave3StackArgPush".to_string(),
        atom_expr: None,
        atoms_ns: None,
        unit_name: "wave3.o".to_string(),
        atom_idx: 15,
        debug_name: "wave3_stackarg_push".to_string(),
        export_names: vec!["wave3_stackarg_push".to_string()],
        align: 16,
        bytes: stackarg_bytes,
        relocs: vec![X86AtomReloc {
            offset: 12,
            kind: X86RelocKindLean::Plt32,
            target: X86TargetRef::Sym {
                name: "fn7".to_string(),
                weak: false,
            },
            addend: -4,
        }],
        switch_tables: BTreeMap::new(),
    };
    let built_sa = build_x86_atom_cert(&stackarg_in, &cfg).expect("build wave3StackArgPush cert");
    assert_eq!(built_sa.frame_size, 24);

    // 3. Switch jump table (`cmp rdi, 2; jae arm1; jmp [rdi*8 + jtbl@32S]; arm0: mov eax, 1; ret; arm1: mov eax, 2; ret`).
    let sw_bytes: Vec<u8> = vec![
        0x48, 0x83, 0xFF, 0x02, // 0: cmp rdi, 2
        0x73, 0x0D, // 4: jae +13 -> 19 (arm1)
        0xFF, 0x24, 0xFD, 0x00, 0x00, 0x00, 0x00, // 6: jmp [rdi*8 + disp32] (reloc @9)
        0xB8, 0x01, 0x00, 0x00, 0x00, // 13: mov eax, 1 (arm0)
        0xC3, // 18: ret
        0xB8, 0x02, 0x00, 0x00, 0x00, // 19: mov eax, 2 (arm1)
        0xC3, // 24: ret
    ];
    let jtbl_tgt = X86TargetRef::Sym {
        name: "LJTI0_0".to_string(),
        weak: false,
    };
    let mut sw_tables = BTreeMap::new();
    sw_tables.insert((jtbl_tgt.clone(), 0), vec![13, 19]);
    let sw_in = X86AtomInput {
        ident: "wave3Switch".to_string(),
        atom_expr: None,
        atoms_ns: None,
        unit_name: "wave3.o".to_string(),
        atom_idx: 16,
        debug_name: "wave3_switch".to_string(),
        export_names: vec!["wave3_switch".to_string()],
        align: 16,
        bytes: sw_bytes,
        relocs: vec![X86AtomReloc {
            offset: 9,
            kind: X86RelocKindLean::Abs32s,
            target: jtbl_tgt,
            addend: 0,
        }],
        switch_tables: sw_tables,
    };
    let built_sw = build_x86_atom_cert(&sw_in, &cfg).expect("build wave3Switch cert");
    assert_eq!(built_sw.switch_sites.len(), 1);
    let lean_src = emit_x86_atom_certs_lean(&[built_rz, built_sa, built_sw], &cfg);
    assert_lean_cert_hygiene(&lean_src, "wave3Frames");
    assert!(lean_src.contains("switchSites :="));
    assert!(lean_src.contains(".switch "));
}

#[test]
fn emit_bittest64_push_counts_and_ghost_tail_guard() {
    // 1. `bt rsi, rdx; jae +5; mov eax, 1; ret; mov rax, rdi; ret`
    // Entry `ccSysv6` binds `rdi` at VarId 5 (`depth = 6`).
    // `bt rsi, rdx` pushes 10 values (`bitTestReg64PushCount .bt = 10`), shifting `rdi` to 15.
    // `jae` (`CondCode::Ae`) emits 1 `boolNot` op, shifting `rdi` to 16 (and `depth = 17`).
    let bt_bytes: Vec<u8> = vec![
        0x48, 0x0F, 0xA3, 0xD6, // 0: bt rsi, rdx
        0x73, 0x06, // 4: jae +6 -> 12
        0xB8, 0x01, 0x00, 0x00, 0x00, // 6: mov eax, 1
        0xC3, // 11: ret
        0x48, 0x89, 0xF8, // 12: mov rax, rdi
        0xC3, // 15: ret
    ];
    let bt_in = X86AtomInput {
        ident: "wave3cBt64".to_string(),
        atom_expr: None,
        atoms_ns: None,
        unit_name: "wave3c.o".to_string(),
        atom_idx: 17,
        debug_name: "wave3c_bt64".to_string(),
        export_names: vec!["wave3c_bt64".to_string()],
        align: 16,
        bytes: bt_bytes,
        relocs: vec![],
        switch_tables: BTreeMap::new(),
    };
    let cfg = X86CertEmitConfig {
        module_name: "Test.Wave3cBt64".to_string(),
        leak_mode: X86CertLeakMode::Erased,
        shards: 1,
        entry_cc: X86CertCc::Sysv6,
        ..X86CertEmitConfig::default()
    };
    let built_bt = build_x86_atom_cert(&bt_in, &cfg).expect("build wave3cBt64 cert");
    assert_eq!(built_bt.blocks[0].op_count, 11); // 10 (bt64) + 1 (boolNot for jae)
    assert!(
        built_bt.blocks[0].term_lean.contains("[16]"),
        "expected rdi VarId 16 after 10+1 pushes, got: {}",
        built_bt.blocks[0].term_lean
    );

    // 2. Ghost-tail guard: function with both a tail call and a `[rsp+8]` spill must fail cleanly
    // at emit time instead of silently emitting an out-of-bounds ghost-tail `rsp` VarId.
    let tail_spill_bytes: Vec<u8> = vec![
        0x48, 0x83, 0xEC, 0x18, // 0: sub rsp, 0x18
        0x48, 0x85, 0xFF, // 4: test rdi, rdi
        0x75, 0x09, // 7: jne +9 -> 18
        0x48, 0x83, 0xC4, 0x18, // 9: add rsp, 0x18
        0xE9, 0x00, 0x00, 0x00, 0x00, // 13: jmp tail_fn (reloc @14)
        0x48, 0x89, 0x74, 0x24, 0x08, // 18: mov [rsp+8], rsi
        0x48, 0x8B, 0x44, 0x24, 0x08, // 23: mov rax, [rsp+8]
        0x48, 0x83, 0xC4, 0x18, // 28: add rsp, 0x18
        0xC3, // 32: ret
    ];
    let tail_spill_in = X86AtomInput {
        ident: "wave3cTailSpill".to_string(),
        atom_expr: None,
        atoms_ns: None,
        unit_name: "wave3c.o".to_string(),
        atom_idx: 18,
        debug_name: "wave3c_tail_spill".to_string(),
        export_names: vec!["wave3c_tail_spill".to_string()],
        align: 16,
        bytes: tail_spill_bytes,
        relocs: vec![X86AtomReloc {
            offset: 14,
            kind: X86RelocKindLean::Plt32,
            target: X86TargetRef::Sym {
                name: "tail_fn".to_string(),
                weak: false,
            },
            addend: -4,
        }],
        switch_tables: BTreeMap::new(),
    };
    let tail_spill_cert = build_x86_atom_cert(&tail_spill_in, &cfg)
        .expect("tail call + [rsp+8] spill should emit a tailAlloca certificate");
    assert_eq!(tail_spill_cert.alloca_size, 24);
    assert!(tail_spill_cert.tail_alloca);
    let tail_spill_lean = emit_x86_atom_certs_lean(&[tail_spill_cert], &cfg);
    assert!(tail_spill_lean.contains("tailAlloca := true"));
    assert!(tail_spill_lean.contains("checkX86AtomCertTailAlloca"));
    assert!(tail_spill_lean.contains("X86AtomEnvTailAllocaOk"));
    assert!(tail_spill_lean.contains("LowerCertTailAlloca"));
    assert!(tail_spill_lean.contains("x86LowerCert_of_check_tailAlloca"));
}

#[test]
fn emit_wave4_alloca_push_partial_mov_edge_undef_mem_shift_self_call() {
    let cfg = X86CertEmitConfig::default();

    // 1. Unbound scratch `push rax` with stack alloca (`push rbp; push rax; sub rsp, 8; mov [rsp], rdi`)
    //    plus unbound `mov al, 1` (`B0 01`), `shr byte ptr [rcx], 1` (`D0 29`),
    //    and non-relocated self `call 0` (`E8 <disp32>`).
    // 0:  55                push rbp          (total=8)
    // 1:  50                push rax          (alloca scratch push, unbound rax, total=16)
    // 2:  48 83 ec 08       sub rsp, 8        (total=24 -> 24%16=8 for call!)
    // 6:  48 89 3c 24       mov [rsp], rdi    (triggers alloca_size=16)
    // 10: b0 01             mov al, 1         (unbound B8 partial mov -> .undef + movReg8ImmOps)
    // 12: d0 29             shr byte ptr [rcx], 1 (mem shift -> .load + .casAtm + .assert)
    // 14: 48 85 ff          test rdi, rdi
    // 17: 74 0a             je +10 -> 29
    // 19: 48 83 ef 01       sub rdi, 1
    // 23: e8 e4 ff ff ff    call -28 -> 0     (self call to offset 0, next=28, disp=-28)
    // 28: 90                nop
    // 29: 48 83 c4 10       add rsp, 16
    // 33: 5d                pop rbp
    // 34: c3                ret
    let bytes: Vec<u8> = vec![
        0x55, // 0: push rbp
        0x50, // 1: push rax
        0x48, 0x83, 0xEC, 0x08, // 2: sub rsp, 8
        0x48, 0x89, 0x3C, 0x24, // 6: mov [rsp], rdi
        0xB0, 0x01, // 10: mov al, 1
        0xD0, 0x29, // 12: shr byte ptr [rcx], 1
        0x48, 0x85, 0xFF, // 14: test rdi, rdi
        0x74, 0x0A, // 17: je +10 -> 29
        0x48, 0x83, 0xEF, 0x01, // 19: sub rdi, 1
        0xE8, 0xE4, 0xFF, 0xFF, 0xFF, // 23: call 0 (next=28, disp=-28)
        0x90, // 28: nop
        0x48, 0x83, 0xC4, 0x10, // 29: add rsp, 16
        0x5D, // 33: pop rbp
        0xC3, // 34: ret
    ];
    let inp = X86AtomInput {
        ident: "wave4Combined".to_string(),
        atom_expr: None,
        atoms_ns: None,
        unit_name: "wave4.o".to_string(),
        atom_idx: 20,
        debug_name: "wave4_combined".to_string(),
        export_names: vec!["wave4_combined".to_string()],
        align: 16,
        bytes,
        relocs: vec![],
        switch_tables: BTreeMap::new(),
    };
    let cert = build_x86_atom_cert(&inp, &cfg).expect("wave4 combined cert should build");
    assert_eq!(cert.alloca_size, 16);
    assert_eq!(cert.callees.len(), 1);
    assert_eq!(cert.callees[0].insn_off, 23);
    assert_eq!(cert.callees[0].addend, -4);
    let lean = emit_x86_atom_certs_lean(&[cert], &cfg);
    assert!(lean.contains(".undef (.int .w64)"));
    assert!(lean.contains("movReg8ImmOps 0 0x01#8"));
    assert!(lean.contains(".casAtm .w8 .seqCst .seqCst"));
    assert!(lean.contains(".atom wave4CombinedAtom.id 0"));

    // 2. Guarded-path live reg (`r10` defined only on one branch, read at merge):
    // 0:  48 85 ff          test rdi, rdi
    // 3:  74 05             je +5 -> 10
    // 5:  49 89 f2          mov r10, rsi
    // 8:  eb 00             jmp +0 -> 10
    // 10: 4c 89 d0          mov rax, r10
    // 13: c3                ret
    let edge_bytes: Vec<u8> = vec![
        0x48, 0x85, 0xFF, // 0: test rdi, rdi
        0x74, 0x05, // 3: je +5 -> 10
        0x49, 0x89, 0xF2, // 5: mov r10, rsi
        0xEB, 0x00, // 8: jmp +0 -> 10
        0x4C, 0x89, 0xD0, // 10: mov rax, r10
        0xC3, // 13: ret
    ];
    let edge_in = X86AtomInput {
        ident: "wave4EdgeUndef".to_string(),
        atom_expr: None,
        atoms_ns: None,
        unit_name: "wave4.o".to_string(),
        atom_idx: 21,
        debug_name: "wave4_edge_undef".to_string(),
        export_names: vec!["wave4_edge_undef".to_string()],
        align: 16,
        bytes: edge_bytes,
        relocs: vec![],
        switch_tables: BTreeMap::new(),
    };
    let edge_cert = build_x86_atom_cert(&edge_in, &cfg)
        .expect("guarded-path live reg should materialize .undef on non-defining edge");
    let edge_lean = emit_x86_atom_certs_lean(&[edge_cert], &cfg);
    assert!(edge_lean.contains(".undef (.int .w64)"));
}

#[test]
fn emit_shard_dir_bundle_and_config_cli_e2e() {
    // 1. Library API (`emit_x86_atom_certs_lean_sharded`) on 4-block `ct_upper_loop` with 3 shards
    //    and `leak_mode = Both`.
    let inp = X86AtomInput {
        ident: "ct_upper_loop".to_string(),
        atom_expr: None,
        atoms_ns: None,
        unit_name: "upper.o".to_string(),
        atom_idx: 0,
        debug_name: "ct_upper_loop".to_string(),
        export_names: vec!["ct_upper_loop".to_string()],
        align: 16,
        bytes: CT_UPPER_LOOP_BYTES.to_vec(),
        relocs: vec![],
        switch_tables: BTreeMap::new(),
    };
    let cfg = X86CertEmitConfig {
        module_name: "CaseStudies.Foo.Generated.X86.UpperCerts".to_string(),
        leak_mode: X86CertLeakMode::Both,
        shards: 3,
        shard_dir: true,
        entry_cc: X86CertCc::Sysv6,
        ..X86CertEmitConfig::default()
    };
    let built = build_x86_atom_cert(&inp, &cfg).expect("build ct_upper_loop cert");
    assert_eq!(built.blocks.len(), 4);

    let bundle = emit_x86_atom_certs_lean_sharded(&[built], &cfg);
    assert_eq!(bundle.shards.len(), 3, "expected 3 shards for 4-block fn");

    assert_lean_cert_hygiene(&bundle.defs, "shard_dir.Defs");
    assert!(bundle.defs.contains("@[expose] public def ct_upper_loopCert : X86AtomCert where"));
    assert!(bundle.defs.contains("@[expose] public def ct_upper_loopL1Fn : V4Fn where"));
    assert!(bundle.defs.contains("@[expose] public def ct_upper_loopL2Fn : V4Fn :="));
    assert!(!bundle.defs.contains("decide +kernel"), "Defs.lean must not run decide +kernel");
    assert!(!bundle.defs.contains("LowerCert"), "Defs.lean must not contain LowerCert");

    for (si, sh) in bundle.shards.iter().enumerate() {
        assert_lean_cert_hygiene(sh, &format!("shard_dir.S{si}"));
        assert!(sh.contains("public import CaseStudies.Foo.Generated.X86.UpperCerts.Defs"));
        assert!(sh.contains(&format!("public theorem ct_upper_loopCert_shard_{si} (lm : LeakModel) :")));
        assert!(sh.contains("checkX86AtomCertShard ct_upper_loopCert lm"));
        assert!(sh.contains("cases lm <;> decide +kernel"));
        assert!(!sh.contains("LowerCert"));
        for other in 0..3 {
            if other != si {
                assert!(
                    !sh.contains(&format!("ct_upper_loopCert_shard_{other}")),
                    "S{si}.lean must not contain shard {other}"
                );
            }
        }
    }

    assert_lean_cert_hygiene(&bundle.top, "shard_dir.Top");
    assert!(bundle.top.contains("public import CaseStudies.Foo.Generated.X86.UpperCerts.Defs"));
    for si in 0..3 {
        assert!(bundle.top.contains(&format!("\nimport CaseStudies.Foo.Generated.X86.UpperCerts.S{si}\n")));
        assert!(!bundle.top.contains(&format!("public import CaseStudies.Foo.Generated.X86.UpperCerts.S{si}")));
    }
    assert!(bundle.top.contains("public theorem ct_upper_loopCert_header_ok (lm : LeakModel) :"));
    assert!(bundle.top.contains("public theorem ct_upper_loopLowerCert"));
    assert!(bundle.top.contains("x86LowerCert_of_shards"));
    assert!(!bundle.top.contains("public theorem ct_upper_loopCert_shard_"));

    // 2. CLI `--config` e2e with `shard_dir = true`, manifest tracking, shrinking shard count,
    //    and switching back to single-file (`shard_dir = false`).
    let tmp_root = std::env::temp_dir().join(format!(
        "vdec_x86_shard_dir_test_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let gen_dir = tmp_root.join("Generated").join("X86");
    let build_dir = tmp_root.join("Proofs").join("Build");
    std::fs::create_dir_all(&gen_dir).expect("create gen_dir");
    std::fs::create_dir_all(&build_dir).expect("create build_dir");

    let obj_path = tmp_root.join("Generated").join("synth_x86.o");
    std::fs::write(&obj_path, build_synthetic_x86_obj()).expect("write synth_x86.o");

    let toml_path = build_dir.join("decompile_x86.toml");
    let manifest_path = tmp_root
        .join("Generated")
        .join(".rustExports.decompile_x86.outputs");
    let exe = env!("CARGO_BIN_EXE_x86-decompile");

    let write_cfg = |shards: usize, shard_dir: bool| {
        let cfg_src = format!(
            r#"[[target]]
elf = "../../Generated/synth_x86.o"
module = "CaseStudies.Foo.Generated.X86.UpperCerts"
out = "../../Generated/X86/UpperCerts.lean"
fns = ["ct_upper_loop"]
leak_model = "erased"
shards = {shards}
shard_dir = {shard_dir}
cc = "sysv6"
"#
        );
        std::fs::write(&toml_path, cfg_src).expect("write decompile_x86.toml");
    };

    // 2a. Emit 3 shards in directory mode.
    write_cfg(3, true);
    let out = Command::new(exe)
        .args([
            "--config",
            toml_path.to_str().unwrap(),
            "--base-dir",
            tmp_root.to_str().unwrap(),
            "--manifest-out",
            manifest_path.to_str().unwrap(),
            "--quiet",
        ])
        .output()
        .expect("run x86-decompile --config (shard_dir=true, shards=3)");
    assert!(
        out.status.success(),
        "x86-decompile failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let sdir = gen_dir.join("UpperCerts");
    assert!(sdir.join("Defs.lean").is_file());
    assert!(sdir.join("S0.lean").is_file());
    assert!(sdir.join("S1.lean").is_file());
    assert!(sdir.join("S2.lean").is_file());
    assert!(gen_dir.join("UpperCerts.lean").is_file());
    let manifest = std::fs::read_to_string(&manifest_path).expect("read manifest");
    assert_eq!(
        manifest,
        concat!(
            "Generated/X86/UpperCerts.lean\n",
            "Generated/X86/UpperCerts/Defs.lean\n",
            "Generated/X86/UpperCerts/S0.lean\n",
            "Generated/X86/UpperCerts/S1.lean\n",
            "Generated/X86/UpperCerts/S2.lean\n",
        )
    );

    // 2b. Shrink to 2 shards: `S2.lean` must be cleaned up automatically.
    write_cfg(2, true);
    let out2 = Command::new(exe)
        .args([
            "--config",
            toml_path.to_str().unwrap(),
            "--base-dir",
            tmp_root.to_str().unwrap(),
            "--manifest-out",
            manifest_path.to_str().unwrap(),
            "--quiet",
        ])
        .output()
        .expect("run x86-decompile --config (shard_dir=true, shards=2)");
    assert!(
        out2.status.success(),
        "x86-decompile shrink failed: {}",
        String::from_utf8_lossy(&out2.stderr)
    );
    assert!(sdir.join("Defs.lean").is_file());
    assert!(sdir.join("S0.lean").is_file());
    assert!(sdir.join("S1.lean").is_file());
    assert!(!sdir.join("S2.lean").exists(), "stale S2.lean should be removed");
    let manifest2 = std::fs::read_to_string(&manifest_path).expect("read manifest 2");
    assert_eq!(
        manifest2,
        concat!(
            "Generated/X86/UpperCerts.lean\n",
            "Generated/X86/UpperCerts/Defs.lean\n",
            "Generated/X86/UpperCerts/S0.lean\n",
            "Generated/X86/UpperCerts/S1.lean\n",
        )
    );

    // 2c. Switch back to `shard_dir = false`: cleans up shard dir and emits single-file shards.
    write_cfg(2, false);
    let out3 = Command::new(exe)
        .args([
            "--config",
            toml_path.to_str().unwrap(),
            "--base-dir",
            tmp_root.to_str().unwrap(),
            "--manifest-out",
            manifest_path.to_str().unwrap(),
            "--quiet",
        ])
        .output()
        .expect("run x86-decompile --config (shard_dir=false)");
    assert!(
        out3.status.success(),
        "x86-decompile single-file fallback failed: {}",
        String::from_utf8_lossy(&out3.stderr)
    );
    assert!(!sdir.exists(), "stale UpperCerts/ shard directory should be removed");
    let single_src = std::fs::read_to_string(gen_dir.join("UpperCerts.lean")).unwrap();
    assert!(single_src.contains("public theorem ct_upper_loopCert_shard_0 :"));
    assert!(single_src.contains("public theorem ct_upper_loopCert_shard_1 :"));
    let manifest3 = std::fs::read_to_string(&manifest_path).expect("read manifest 3");
    assert_eq!(manifest3, "Generated/X86/UpperCerts.lean\n");

    // 3. Direct CLI `--emit-certs --shards 2 --shard-dir --out ...`.
    let cli_out = gen_dir.join("DirectCliCerts.lean");
    let out4 = Command::new(exe)
        .args([
            "--emit-certs",
            "--elf",
            obj_path.to_str().unwrap(),
            "--fn",
            "ct_upper_loop",
            "--module",
            "CaseStudies.Foo.Generated.X86.DirectCliCerts",
            "--shards",
            "2",
            "--shard-dir",
            "--out",
            cli_out.to_str().unwrap(),
        ])
        .output()
        .expect("run x86-decompile --emit-certs --shard-dir");
    assert!(
        out4.status.success(),
        "direct CLI --shard-dir failed: {}",
        String::from_utf8_lossy(&out4.stderr)
    );
    assert!(gen_dir.join("DirectCliCerts/Defs.lean").is_file());
    assert!(gen_dir.join("DirectCliCerts/S0.lean").is_file());
    assert!(gen_dir.join("DirectCliCerts/S1.lean").is_file());
    assert!(cli_out.is_file());

    // 4. Direct CLI `--emit-certs --shards 2 --shard-dir --shard-dir-sibling --out ...`
    //    places shards in `<Stem>Shards/` and removes the old `<Stem>/` directory.
    let out5 = Command::new(exe)
        .args([
            "--emit-certs",
            "--elf",
            obj_path.to_str().unwrap(),
            "--fn",
            "ct_upper_loop",
            "--module",
            "CaseStudies.Foo.Generated.X86.DirectCliCerts",
            "--shards",
            "2",
            "--shard-dir",
            "--shard-dir-sibling",
            "--out",
            cli_out.to_str().unwrap(),
        ])
        .output()
        .expect("run x86-decompile --emit-certs --shard-dir --shard-dir-sibling");
    assert!(
        out5.status.success(),
        "direct CLI --shard-dir-sibling failed: {}",
        String::from_utf8_lossy(&out5.stderr)
    );
    assert!(
        !gen_dir.join("DirectCliCerts").exists(),
        "old prefix DirectCliCerts/ dir should be cleaned up on sibling switch"
    );
    assert!(gen_dir.join("DirectCliCertsShards/Defs.lean").is_file());
    assert!(gen_dir.join("DirectCliCertsShards/S0.lean").is_file());
    assert!(gen_dir.join("DirectCliCertsShards/S1.lean").is_file());
    let sib_top = std::fs::read_to_string(&cli_out).unwrap();
    assert!(sib_top.contains("public import CaseStudies.Foo.Generated.X86.DirectCliCertsShards.Defs"));
    assert!(sib_top.contains("import CaseStudies.Foo.Generated.X86.DirectCliCertsShards.S0"));
    assert!(sib_top.contains("namespace CaseStudies.Foo.Generated.X86.DirectCliCerts"));

    let _ = std::fs::remove_dir_all(&tmp_root);
}

#[test]
fn emit_reloc_call_ind_abs32s_and_pc32() {
    // 1. `push rbx; mov rax, rdi; shl rax, 4; call qword ptr [rax + disp_tbl + 8]; pop rbx; ret`
    let abs_bytes: Vec<u8> = vec![
        0x53, // push rbx
        0x48, 0x89, 0xF8, // mov rax, rdi
        0x48, 0xC1, 0xE0, 0x04, // shl rax, 4
        0xFF, 0x90, 0x00, 0x00, 0x00, 0x00, // call qword [rax + disp32] (reloc at +10)
        0x5B, // pop rbx
        0xC3, // ret
    ];
    let abs_in = X86AtomInput {
        ident: "call_ind_abs32s".to_string(),
        atom_expr: None,
        atoms_ns: None,
        unit_name: "dispatch.o".to_string(),
        atom_idx: 30,
        debug_name: "call_ind_abs32s".to_string(),
        export_names: vec!["call_ind_abs32s".to_string()],
        align: 16,
        bytes: abs_bytes,
        relocs: vec![X86AtomReloc {
            offset: 10,
            kind: X86RelocKindLean::Abs32s,
            target: X86TargetRef::Sym {
                name: "dispatch_table".to_string(),
                weak: false,
            },
            addend: 8,
        }],
        switch_tables: BTreeMap::new(),
    };
    let cfg = X86CertEmitConfig {
        module_name: "Test.RelocCallInd".to_string(),
        leak_mode: X86CertLeakMode::Erased,
        entry_cc: X86CertCc::Sysv6,
        ..X86CertEmitConfig::default()
    };
    let abs_cert = build_x86_atom_cert(&abs_in, &cfg)
        .expect("Abs32s indirect call `call qword [rax + sym + 8]` should build");
    assert!(abs_cert.has_call_ind);
    assert_eq!(abs_cert.data_refs.len(), 1);
    assert_eq!(abs_cert.data_refs[0].kind, X86DataRefKind::Abs32sCallInd);
    assert_eq!(abs_cert.data_refs[0].reloc_off, 10);
    assert_eq!(abs_cert.data_refs[0].addend, 8);
    let abs_lean = emit_x86_atom_certs_lean(&[abs_cert], &cfg);
    assert_lean_cert_hygiene(&abs_lean, "call_ind_abs32s");
    assert!(abs_lean.contains("kind := .abs32sCallInd"));
    assert!(abs_lean.contains("hasCallInd := true"));
    assert!(abs_lean.contains(".callInd "));

    // 2. `push rbx; call qword ptr [rip + fn_slot]; pop rbx; ret` (PC32 non-GOT)
    let pc_bytes: Vec<u8> = vec![
        0x53, // push rbx
        0xFF, 0x15, 0x00, 0x00, 0x00, 0x00, // call qword [rip + disp32] (reloc at +3)
        0x5B, // pop rbx
        0xC3, // ret
    ];
    let pc_in = X86AtomInput {
        ident: "call_ind_pc32".to_string(),
        atom_expr: None,
        atoms_ns: None,
        unit_name: "dispatch.o".to_string(),
        atom_idx: 31,
        debug_name: "call_ind_pc32".to_string(),
        export_names: vec!["call_ind_pc32".to_string()],
        align: 16,
        bytes: pc_bytes,
        relocs: vec![X86AtomReloc {
            offset: 3,
            kind: X86RelocKindLean::Pc32,
            target: X86TargetRef::Sym {
                name: "fn_slot".to_string(),
                weak: false,
            },
            addend: -4,
        }],
        switch_tables: BTreeMap::new(),
    };
    let pc_cert = build_x86_atom_cert(&pc_in, &cfg)
        .expect("PC32 indirect call `call qword [rip + sym]` should build");
    assert!(pc_cert.has_call_ind);
    assert_eq!(pc_cert.data_refs.len(), 1);
    assert_eq!(pc_cert.data_refs[0].kind, X86DataRefKind::Pc32CallInd);
    let pc_lean = emit_x86_atom_certs_lean(&[pc_cert], &cfg);
    assert_lean_cert_hygiene(&pc_lean, "call_ind_pc32");
    assert!(pc_lean.contains("kind := .pc32CallInd"));
}

#[test]
fn emit_ssse3_and_avx2_certs_with_req_cpu_and_ymm_hi() {
    use vdec_x86::X86CpuReq;

    let cfg = X86CertEmitConfig {
        module_name: "Test.SimdCpuReq".to_string(),
        leak_mode: X86CertLeakMode::Erased,
        entry_cc: X86CertCc::Sysv6,
        ..X86CertEmitConfig::default()
    };

    // 1. Baseline SSE2-only (`pmulhuw`, `pmullw`, `psubusb`, `pmaddwd`) omits `reqCpu`.
    let sse2_in = X86AtomInput {
        ident: "sse2_ext_baseline".to_string(),
        atom_expr: None,
        atoms_ns: None,
        unit_name: "simd.o".to_string(),
        atom_idx: 40,
        debug_name: "sse2_ext_baseline".to_string(),
        export_names: vec!["sse2_ext_baseline".to_string()],
        align: 16,
        bytes: vec![
            0x66, 0x0F, 0x6F, 0x07, // movdqa xmm0, [rdi]
            0x66, 0x0F, 0x6F, 0x4F, 0x10, // movdqa xmm1, [rdi+16]
            0x66, 0x0F, 0xE4, 0xC1, // pmulhuw xmm0, xmm1
            0x66, 0x0F, 0xD5, 0xC1, // pmullw xmm0, xmm1
            0x66, 0x0F, 0xD8, 0xC1, // psubusb xmm0, xmm1
            0x66, 0x0F, 0xF5, 0xC1, // pmaddwd xmm0, xmm1
            0xF3, 0x0F, 0x7F, 0x06, // movdqu [rsi], xmm0
            0x31, 0xC0, // xor eax, eax
            0xC3, // ret
        ],
        relocs: vec![],
        switch_tables: BTreeMap::new(),
    };
    let sse2_cert = build_x86_atom_cert(&sse2_in, &cfg).expect("SSE2 ext cert should build");
    assert_eq!(sse2_cert.req_cpu, X86CpuReq::Baseline);
    let sse2_lean = emit_x86_atom_certs_lean(&[sse2_cert], &cfg);
    assert!(!sse2_lean.contains("reqCpu :="));
    assert!(sse2_lean.contains("rawSsePmulhuw"));
    assert!(sse2_lean.contains("rawSsePmullw"));
    assert!(sse2_lean.contains("rawSsePsubusb"));
    assert!(sse2_lean.contains("rawSsePmaddwd"));

    // 2. SSSE3 (`pshufb [rip+sym], xmm0` + `pmaddubsw`) emits `reqCpu := .ssse3`.
    let ssse3_in = X86AtomInput {
        ident: "ssse3_reloc_kernel".to_string(),
        atom_expr: None,
        atoms_ns: None,
        unit_name: "simd.o".to_string(),
        atom_idx: 41,
        debug_name: "ssse3_reloc_kernel".to_string(),
        export_names: vec!["ssse3_reloc_kernel".to_string()],
        align: 16,
        bytes: vec![
            0xF3, 0x0F, 0x6F, 0x07, // movdqu xmm0, [rdi]
            0x66, 0x0F, 0x38, 0x00, 0x05, 0x00, 0x00, 0x00, 0x00, // pshufb xmm0, [rip+tbl] (reloc at +9)
            0x66, 0x0F, 0x38, 0x04, 0xC0, // pmaddubsw xmm0, xmm0
            0xF3, 0x0F, 0x7F, 0x06, // movdqu [rsi], xmm0
            0x31, 0xC0, // xor eax, eax
            0xC3, // ret
        ],
        relocs: vec![X86AtomReloc {
            offset: 9,
            kind: X86RelocKindLean::Pc32,
            target: X86TargetRef::Sym {
                name: "shuf_lut".to_string(),
                weak: false,
            },
            addend: -4,
        }],
        switch_tables: BTreeMap::new(),
    };
    let ssse3_cert = build_x86_atom_cert(&ssse3_in, &cfg).expect("SSSE3 cert should build");
    assert_eq!(ssse3_cert.req_cpu, X86CpuReq::Ssse3);
    let ssse3_lean = emit_x86_atom_certs_lean(&[ssse3_cert], &cfg);
    assert!(ssse3_lean.contains("reqCpu := .ssse3"));
    assert!(ssse3_lean.contains("rawSsePshufb"));
    assert!(ssse3_lean.contains("rawSsePmaddubsw"));
    assert!(ssse3_lean.contains("kind := .pc32DispExt"));

    // 3. AVX-only (`vmovdqu` + `vzeroupper`) emits `reqCpu := .avx`.
    let avx_in = X86AtomInput {
        ident: "avx_copy_kernel".to_string(),
        atom_expr: None,
        atoms_ns: None,
        unit_name: "simd.o".to_string(),
        atom_idx: 42,
        debug_name: "avx_copy_kernel".to_string(),
        export_names: vec!["avx_copy_kernel".to_string()],
        align: 16,
        bytes: vec![
            0xC5, 0xFE, 0x6F, 0x07, // vmovdqu ymm0, [rdi]
            0xC5, 0xFE, 0x7F, 0x06, // vmovdqu [rsi], ymm0
            0xC5, 0xF8, 0x77, // vzeroupper
            0x31, 0xC0, // xor eax, eax
            0xC3, // ret
        ],
        relocs: vec![],
        switch_tables: BTreeMap::new(),
    };
    let avx_cert = build_x86_atom_cert(&avx_in, &cfg).expect("AVX cert should build");
    assert_eq!(avx_cert.req_cpu, X86CpuReq::Avx);
    let avx_lean = emit_x86_atom_certs_lean(&[avx_cert], &cfg);
    assert!(avx_lean.contains("reqCpu := .avx\n"));

    // 4. AVX2 loop with live YMM across backedge (exercises `.ymmHi .xmm*` in `blkParamLocs`),
    //    relocated `vpbroadcastd [rip+c]` + `vpblendd` + `vpermd` + `vptest` + `vzeroupper`.
    let avx2_in = X86AtomInput {
        ident: "avx2_loop_kernel".to_string(),
        atom_expr: None,
        atoms_ns: None,
        unit_name: "simd.o".to_string(),
        atom_idx: 43,
        debug_name: "avx2_loop_kernel".to_string(),
        export_names: vec!["avx2_loop_kernel".to_string()],
        align: 16,
        bytes: vec![
            0xC4, 0xE2, 0x7D, 0x58, 0x05, 0x00, 0x00, 0x00, 0x00, // 0x00: vpbroadcastd ymm0, [rip+c] (reloc at +5)
            0xC5, 0xE9, 0xEF, 0xD2, // 0x09: vpxor xmm2, xmm2, xmm2
            // loop (0x0d):
            0xC5, 0xFD, 0x6F, 0x0F, // 0x0d: vmovdqa ymm1, [rdi]
            0xC4, 0xE3, 0x75, 0x02, 0xCA, 0xC0, // 0x11: vpblendd ymm1, ymm1, ymm2, 0xC0
            0xC4, 0xE2, 0x7D, 0x36, 0xC9, // 0x17: vpermd ymm1, ymm0, ymm1
            0xC4, 0xE2, 0x7D, 0x17, 0xC8, // 0x1c: vptest ymm1, ymm0
            0xC5, 0xFE, 0x7F, 0x0E, // 0x21: vmovdqu [rsi], ymm1
            0x75, 0xE6, // 0x25: jne 0x0d (-26 = 0xE6)
            0xC5, 0xF8, 0x77, // 0x27: vzeroupper
            0x31, 0xC0, // 0x2a: xor eax, eax
            0xC3, // 0x2c: ret
        ],
        relocs: vec![X86AtomReloc {
            offset: 5,
            kind: X86RelocKindLean::Pc32,
            target: X86TargetRef::Sym {
                name: "bcast_const".to_string(),
                weak: false,
            },
            addend: -4,
        }],
        switch_tables: BTreeMap::new(),
    };
    let avx2_cert = build_x86_atom_cert(&avx2_in, &cfg).expect("AVX2 loop cert should build");
    assert_eq!(avx2_cert.req_cpu, X86CpuReq::Avx2);
    let avx2_lean = emit_x86_atom_certs_lean(&[avx2_cert], &cfg);
    assert!(avx2_lean.contains("reqCpu := .avx2"));
    assert!(avx2_lean.contains(".ymmHi .xmm0"));
    assert!(avx2_lean.contains("rawBroadcastD"));
    assert!(avx2_lean.contains("rawSsePblendd"));
    assert!(avx2_lean.contains("rawAvxVpermd"));
    assert!(avx2_lean.contains("rawAvxVptest256"));
    assert!(avx2_lean.contains("retTys := [.v128, .v128]"));
    assert!(avx2_lean.contains("retTys := [.bool, .bool]"));
    // Check `vpblendd` splits `0xC0` into lo=`0x0#64` and hi=`0xc#64`.
    assert!(avx2_lean.contains(".pure (.const .w64 0x0#64) []"));
    assert!(avx2_lean.contains(".pure (.const .w64 0xc#64) []"));
    // Check `vmovdqa ymm1, [rdi]` emits 32-byte alignment check (`31#64`).
    assert!(avx2_lean.contains(".pure (.const .w64 31#64) []"));
}
