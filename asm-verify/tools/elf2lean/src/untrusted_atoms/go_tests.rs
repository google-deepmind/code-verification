// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Unit and end-to-end tests for Go `elf2lean` extensions (E1–E6) (`[TEST ONLY]`).

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use crate::trusted_common::{Arch, RelocKind};
use crate::untrusted_atoms::aarch64_reloc::{
    adrp_word, branch_word, lo12_word,
};
use crate::untrusted_atoms::elf_placement::{ElfPlacementOptions, match_elf_placement};
use crate::untrusted_atoms::extract_elf::{
    ExtractElfOptions, extract_atoms_from_elf, verify_extracted_atoms_against_elf,
};
use crate::untrusted_atoms::go_data::{gcprog_encoded_len, parse_go_moduledata};
use crate::untrusted_atoms::go_placement::{
    GoPlacementOptions, emit_go_elf_placement_module, place_go_elf,
};
use crate::untrusted_atoms::gopclntab::abi::{
    GoAbiKind, MorestackGuardKind, analyze_go_abi_metadata,
};
use crate::untrusted_atoms::gopclntab::emit::{EmitLeanOptions, emit_lean_module_with_abi};
use crate::untrusted_atoms::gopclntab::{self, ParseOptions};
use crate::untrusted_atoms::{
    AtomIdIr, DataAtomIr, DataKindIr, ExportDefIr, RelocSiteIr, TargetRefIr,
};
use crate::untrusted_driver::config::{load_config, load_configs};
use crate::untrusted_driver::go_driver::{generate_go_binary_config, strip_sw_from_ldflags};

fn encode_u64(v: u64) -> [u8; 8] {
    v.to_le_bytes()
}

fn encode_u32(v: u32) -> [u8; 4] {
    v.to_le_bytes()
}

fn encode_u16(v: u16) -> [u8; 2] {
    v.to_le_bytes()
}

fn push_u32(buf: &mut Vec<u8>, v: u32) {
    buf.extend_from_slice(&v.to_le_bytes());
}

/// Build a realistic self-consistent synthetic AArch64 Go 1.28 static `ET_EXEC` ELF64 binary with:
/// - `.text` containing 5 functions: `main.main` (calls `main.helper`, `runtime.morestack_noctxt`,
///   `runtime.gcWriteBarrier1`, `runtime.gopanic`; references `go:funcdesc:main.helper`,
///   `go:type:Alpha`, `go:itab:Alpha|Iface`, and `main.globalCounter`), `main.helper` (leaf),
///   `main.deadUnused` (unreachable from `main.main`), `runtime.morestack_noctxt` (ABI0),
///   `runtime.gcWriteBarrier1`, `runtime.gopanic`, and `main.init`.
/// - `.rodata` with `runtime.gcdata` and `runtime.gcbss` GC programs.
/// - `.gopclntab` (Go 1.20+ `0xfffffff1`) + `runtime.findfunctab` + `pcsp` + `unsafePoint` tables.
/// - `.go.type` with `abi.Type` descriptors (`Alpha`, `Iface`) and `abi.ITab` (`Alpha|Iface`).
/// - `.go.func` with function descriptor for `main.helper`.
/// - `.go.module` (`runtime.firstmoduledata`, 568B Go 1.27–1.28 layout).
/// - `.noptrdata` with `main..inittask` and `go:main.inittasks`.
/// - `.data` with `main.globalPtr` (pointing to `main.helper`).
/// - `.bss` with `main.globalCounter` (8B).
/// - Optional `.symtab` + `.strtab` (omitted when `stripped = true`).
fn build_synthetic_go_elf(text_shift: u64, data_shift: u64, stripped: bool) -> Vec<u8> {
    let rx_vaddr: u64 = 0x10000 + text_shift;
    let text_vaddr: u64 = rx_vaddr + 0x1000;

    let ro_vaddr: u64 = 0x30000 + data_shift;
    let rodata_vaddr: u64 = ro_vaddr;
    let pcln_vaddr: u64 = ro_vaddr + 0x1000;
    let gotype_vaddr: u64 = ro_vaddr + 0x3000;
    let gofunc_vaddr: u64 = ro_vaddr + 0x4000;

    let rw_vaddr: u64 = 0x50000 + data_shift;
    let gomodule_vaddr: u64 = rw_vaddr;
    let noptrdata_vaddr: u64 = rw_vaddr + 0x400;
    let data_vaddr: u64 = rw_vaddr + 0x800;
    let bss_vaddr: u64 = rw_vaddr + 0x1000;

    // Function addresses in `.text`:
    let fn_main = text_vaddr;
    let fn_helper = text_vaddr + 0x80;
    let fn_dead = text_vaddr + 0x100;
    let fn_morestack = text_vaddr + 0x140;
    let fn_wb1 = text_vaddr + 0x160;
    let fn_gopanic = text_vaddr + 0x180;
    let fn_init = text_vaddr + 0x1a0;
    let text_size: u64 = 0x1c0;
    let text_end = text_vaddr + text_size;

    // Data addresses:
    let gcdata_vaddr = rodata_vaddr;
    let gcdata_bytes: Vec<u8> = vec![0x02, 0x01, 0x00]; // 2 literal bits + terminator = 3 bytes
    let gcbss_vaddr = rodata_vaddr + 0x10;
    let gcbss_bytes: Vec<u8> = vec![0x01, 0x01, 0x81, 0x02, 0x00]; // literal + repeat + end = 5 bytes

    // `.go.type` layout:
    // +0x000: `Alpha` abi.Type (48B, kind=25 struct, size=16)
    // +0x080: `Iface` abi.InterfaceType (80B, kind=20 iface, size=16, Methods.len=1 at +64)
    // +0x100: `Alpha|Iface` abi.ITab (32B: Inter=Iface, Type=Alpha, Hash, Fun[0]=fn_helper)
    // +0x200: `abi.Name` for "Alpha"
    // +0x220: `abi.Name` for "Iface"
    let type_alpha_va = gotype_vaddr;
    let type_iface_va = gotype_vaddr + 0x80;
    let itab_va = gotype_vaddr + 0x100;
    let mut gotype_sec = vec![0u8; 0x300];
    // Name "Alpha" at +0x200
    gotype_sec[0x200] = 0; // flags
    gotype_sec[0x201] = 5; // len
    gotype_sec[0x202..0x207].copy_from_slice(b"Alpha");
    // Name "Iface" at +0x220
    gotype_sec[0x220] = 0;
    gotype_sec[0x221] = 5;
    gotype_sec[0x222..0x227].copy_from_slice(b"Iface");
    // Alpha abi.Type at +0x000
    gotype_sec[0..8].copy_from_slice(&encode_u64(16)); // Size_
    gotype_sec[16..20].copy_from_slice(&encode_u32(0x1122_3344)); // Hash
    gotype_sec[23] = 25; // Kind = Struct
    gotype_sec[40..44].copy_from_slice(&encode_u32(0x200)); // Str offset
    // Iface abi.InterfaceType at +0x080
    gotype_sec[0x80..0x88].copy_from_slice(&encode_u64(16)); // Size_
    gotype_sec[0x90..0x94].copy_from_slice(&encode_u32(0x5566_7788)); // Hash
    gotype_sec[0x97] = 20; // Kind = Interface
    gotype_sec[0xa8..0xac].copy_from_slice(&encode_u32(0x220)); // Str offset
    gotype_sec[0x80 + 64..0x80 + 72].copy_from_slice(&encode_u64(1)); // Methods.len = 1
    // ITab at +0x100
    gotype_sec[0x100..0x108].copy_from_slice(&encode_u64(type_iface_va));
    gotype_sec[0x108..0x110].copy_from_slice(&encode_u64(type_alpha_va));
    gotype_sec[0x110..0x114].copy_from_slice(&encode_u32(0x99aa_bbcc));
    gotype_sec[0x118..0x120].copy_from_slice(&encode_u64(fn_helper));

    // `.go.func`: 8-byte funcval descriptor pointing to `fn_helper`
    let funcdesc_helper_va = gofunc_vaddr;
    let mut gofunc_sec = vec![0u8; 0x10];
    gofunc_sec[0..8].copy_from_slice(&encode_u64(fn_helper));

    // `.noptrdata`: `main..inittask` (16B: state=0, nfns=1, fn[0]=fn_init) + `go:main.inittasks` (8B)
    let inittask_va = noptrdata_vaddr;
    let inittasks_slice_va = noptrdata_vaddr + 0x20;
    let mut noptrdata_sec = vec![0u8; 0x40];
    noptrdata_sec[0..4].copy_from_slice(&encode_u32(0)); // state
    noptrdata_sec[4..8].copy_from_slice(&encode_u32(1)); // nfns
    noptrdata_sec[8..16].copy_from_slice(&encode_u64(fn_init));
    noptrdata_sec[0x20..0x28].copy_from_slice(&encode_u64(inittask_va));

    // `.data`: `main.globalPtr` (8B pointing to `fn_helper`)
    let global_ptr_va = data_vaddr;
    let mut data_sec = vec![0u8; 0x20];
    data_sec[0..8].copy_from_slice(&encode_u64(fn_helper));

    // `.bss`: `main.globalCounter` (8B)
    let global_counter_va = bss_vaddr;
    let bss_size: u64 = 0x40;

    // Build `.text` instructions:
    let mut text_sec = vec![0u8; text_size as usize];
    let put_w = |buf: &mut [u8], va: u64, w: u32| {
        let off = (va - text_vaddr) as usize;
        buf[off..off + 4].copy_from_slice(&w.to_le_bytes());
    };
    // `main.main` at `fn_main` (0x80 bytes):
    // +0x00: LDR X16, [X28, #0x10] (stackguard0 read from g=X28)
    put_w(&mut text_sec, fn_main + 0x00, 0xf940_0b90);
    // +0x04: CMP SP, X16 (SmallFrame morestack guard)
    put_w(&mut text_sec, fn_main + 0x04, 0xeb30_63ff);
    // +0x08: B.LS +0x38 (-> fn_main + 0x40)
    put_w(&mut text_sec, fn_main + 0x08, 0x5400_01c9);
    // +0x0c: ADRP X0, funcdesc_helper_va; ADD X0, X0, :lo12:
    put_w(
        &mut text_sec,
        fn_main + 0x0c,
        adrp_word(0x9000_0000, fn_main + 0x0c, funcdesc_helper_va),
    );
    put_w(
        &mut text_sec,
        fn_main + 0x10,
        lo12_word(0, 0x9100_0000, funcdesc_helper_va),
    );
    // +0x14: ADRP X1, type_alpha_va; ADD X1, X1, :lo12:
    put_w(
        &mut text_sec,
        fn_main + 0x14,
        adrp_word(0x9000_0001, fn_main + 0x14, type_alpha_va),
    );
    put_w(
        &mut text_sec,
        fn_main + 0x18,
        lo12_word(0, 0x9100_0021, type_alpha_va),
    );
    // +0x1c: ADRP X2, itab_va; ADD X2, X2, :lo12:
    put_w(
        &mut text_sec,
        fn_main + 0x1c,
        adrp_word(0x9000_0002, fn_main + 0x1c, itab_va),
    );
    put_w(
        &mut text_sec,
        fn_main + 0x20,
        lo12_word(0, 0x9100_0042, itab_va),
    );
    // +0x24: ADRP X3, global_counter_va; LDR X4, [X3, :lo12:]
    put_w(
        &mut text_sec,
        fn_main + 0x24,
        adrp_word(0x9000_0003, fn_main + 0x24, global_counter_va),
    );
    put_w(
        &mut text_sec,
        fn_main + 0x28,
        lo12_word(3, 0xf940_0064, global_counter_va),
    );
    // +0x2c: BL main.helper
    put_w(
        &mut text_sec,
        fn_main + 0x2c,
        branch_word(0x9400_0000, fn_main + 0x2c, fn_helper),
    );
    // +0x30: BL runtime.gcWriteBarrier1
    put_w(
        &mut text_sec,
        fn_main + 0x30,
        branch_word(0x9400_0000, fn_main + 0x30, fn_wb1),
    );
    // +0x34: CBZ X0, +0x18 (-> fn_main + 0x4c panic path)
    put_w(&mut text_sec, fn_main + 0x34, 0xb400_00c0);
    // +0x38: RET
    put_w(&mut text_sec, fn_main + 0x38, 0xd65f_03c0);
    // +0x3c: NOP
    put_w(&mut text_sec, fn_main + 0x3c, 0xd503_201f);
    // +0x40: MOV X3, X30; BL runtime.morestack_noctxt; B fn_main
    put_w(&mut text_sec, fn_main + 0x40, 0xaa1e_03e3);
    put_w(
        &mut text_sec,
        fn_main + 0x44,
        branch_word(0x9400_0000, fn_main + 0x44, fn_morestack),
    );
    put_w(
        &mut text_sec,
        fn_main + 0x48,
        branch_word(0x1400_0000, fn_main + 0x48, fn_main),
    );
    // +0x4c: BL runtime.gopanic; RET
    put_w(
        &mut text_sec,
        fn_main + 0x4c,
        branch_word(0x9400_0000, fn_main + 0x4c, fn_gopanic),
    );
    put_w(&mut text_sec, fn_main + 0x50, 0xd65f_03c0);
    for off in (0x54..0x80).step_by(4) {
        put_w(&mut text_sec, fn_main + off, 0xd503_201f);
    }

    // `main.helper` (0x80B): reads global_ptr_va, returns
    put_w(
        &mut text_sec,
        fn_helper,
        adrp_word(0x9000_0000, fn_helper, global_ptr_va),
    );
    put_w(
        &mut text_sec,
        fn_helper + 4,
        lo12_word(3, 0xf940_0000, global_ptr_va),
    );
    put_w(&mut text_sec, fn_helper + 8, 0xd65f_03c0);
    for off in (0x0c..0x80).step_by(4) {
        put_w(&mut text_sec, fn_helper + off, 0xd503_201f);
    }

    // `main.deadUnused` (0x40B): never called
    put_w(&mut text_sec, fn_dead, 0xd280_0020); // MOV X0, #1
    put_w(&mut text_sec, fn_dead + 4, 0xd65f_03c0);
    for off in (0x08..0x40).step_by(4) {
        put_w(&mut text_sec, fn_dead + off, 0xd503_201f);
    }

    // `runtime.morestack_noctxt`, `runtime.gcWriteBarrier1`, `runtime.gopanic`, `main.init`:
    for &(fa, sz) in &[
        (fn_morestack, 0x20u64),
        (fn_wb1, 0x20),
        (fn_gopanic, 0x20),
        (fn_init, 0x20),
    ] {
        put_w(&mut text_sec, fa, 0xd65f_03c0);
        for off in (4..sz).step_by(4) {
            put_w(&mut text_sec, fa + off, 0xd503_201f);
        }
    }

    // Build `.gopclntab` (Go 1.20+ magic 0xfffffff1, 7 functions):
    let funcs_meta: Vec<(&str, u64, u64)> = vec![
        ("main.main", fn_main, 0x80),
        ("main.helper", fn_helper, 0x80),
        ("main.deadUnused", fn_dead, 0x40),
        ("runtime.morestack_noctxt", fn_morestack, 0x20),
        ("runtime.gcWriteBarrier1", fn_wb1, 0x20),
        ("runtime.gopanic", fn_gopanic, 0x20),
        ("main.init", fn_init, 0x20),
    ];
    let nfunc = funcs_meta.len();
    let funcname_off: usize = 0x80;
    let mut funcnames = Vec::new();
    let mut name_offs = Vec::new();
    for (name, _, _) in &funcs_meta {
        name_offs.push(funcnames.len() as i32);
        funcnames.extend_from_slice(name.as_bytes());
        funcnames.push(0);
    }
    let cu_off: usize = (funcname_off + funcnames.len()).next_multiple_of(8);
    let filetab_off: usize = cu_off + 8;
    let pctab_off: usize = filetab_off + 8;
    // pctab: byte 0 = 0 (empty), byte 1..: pcsp = +32 for [0, 0x80) (zigzag(32)=64=0x40, pc_delta=0x80/4=32=0x20, 0)
    // and unsafePoint = -2 for [0, 0x80) (zigzag(-2)=3? Wait: uvdelta(-2 - (-1)) = zigzag(-1) = 1 -> val=-2, delta=0x20, 0)
    let mut pctab = vec![0u8];
    let pcsp_main_off = pctab.len() as u32;
    // delta_val = 32 - (-1) = 33 -> zigzag(33) = 66 = 0x42; delta_pc = 0x80 / 4 = 32 = 0x20; end = 0
    pctab.extend_from_slice(&[0x42, 0x20, 0x00]);
    let unsafe_main_off = pctab.len() as u32;
    // delta_val = -2 - (-1) = -1 -> zigzag(-1) = 1; delta_pc = 0x80 / 4 = 32 = 0x20; end = 0
    pctab.extend_from_slice(&[0x01, 0x20, 0x00]);

    let pcln_off: usize = (pctab_off + pctab.len()).next_multiple_of(8);
    // ftab has (nfunc + 1) * 8 bytes, followed by `_func` records (44 + 4*2 = 52 bytes each for main.main, 44 bytes others)
    let ftab_bytes = (nfunc + 1) * 8;
    let mut func_blobs = Vec::new();
    let mut func_rel_offs = Vec::new();
    for (i, (_, fa, _)) in funcs_meta.iter().enumerate() {
        let rel = ftab_bytes + func_blobs.len();
        func_rel_offs.push(rel as u32);
        let entry_off = (fa - text_vaddr) as u32;
        let is_main = i == 0;
        let npcdata: u32 = if is_main { 1 } else { 0 };
        push_u32(&mut func_blobs, entry_off); // +0 entryOff
        push_u32(&mut func_blobs, name_offs[i] as u32); // +4 nameOff
        push_u32(&mut func_blobs, 0); // +8 args
        push_u32(&mut func_blobs, 0); // +12 deferreturn
        push_u32(&mut func_blobs, if is_main { pcsp_main_off } else { 0 }); // +16 pcsp
        push_u32(&mut func_blobs, 0); // +20 pcfile
        push_u32(&mut func_blobs, 0); // +24 pcln
        push_u32(&mut func_blobs, npcdata); // +28 npcdata
        push_u32(&mut func_blobs, 0); // +32 cuOffset
        push_u32(&mut func_blobs, 0); // +36 startLine
        func_blobs.push(0); // +40 funcID
        func_blobs.push(0); // +41 flag
        func_blobs.push(0); // +42 pad
        func_blobs.push(0); // +43 nfuncdata
        if is_main {
            push_u32(&mut func_blobs, unsafe_main_off); // pcdata[0] = PCDATA_UnsafePoint
        }
    }
    let findfunctab_rel = (pcln_off + ftab_bytes + func_blobs.len()).next_multiple_of(8);
    let findfunctab_vaddr = pcln_vaddr + findfunctab_rel as u64;
    let findfunctab_size: usize = 32;
    let pcln_total = findfunctab_rel + findfunctab_size;
    let mut pcln_sec = vec![0u8; pcln_total];
    // pcHeader (72B)
    pcln_sec[0..4].copy_from_slice(&encode_u32(0xffff_fff1));
    pcln_sec[6] = 4; // minLC
    pcln_sec[7] = 8; // ptrSize
    pcln_sec[8..16].copy_from_slice(&encode_u64(nfunc as u64));
    pcln_sec[16..24].copy_from_slice(&encode_u64(1)); // nfiles
    pcln_sec[24..32].copy_from_slice(&encode_u64(text_vaddr));
    pcln_sec[32..40].copy_from_slice(&encode_u64(funcname_off as u64));
    pcln_sec[40..48].copy_from_slice(&encode_u64(cu_off as u64));
    pcln_sec[48..56].copy_from_slice(&encode_u64(filetab_off as u64));
    pcln_sec[56..64].copy_from_slice(&encode_u64(pctab_off as u64));
    pcln_sec[64..72].copy_from_slice(&encode_u64(pcln_off as u64));
    pcln_sec[funcname_off..funcname_off + funcnames.len()].copy_from_slice(&funcnames);
    pcln_sec[pctab_off..pctab_off + pctab.len()].copy_from_slice(&pctab);
    for (i, (_, fa, _)) in funcs_meta.iter().enumerate() {
        let pos = pcln_off + i * 8;
        pcln_sec[pos..pos + 4].copy_from_slice(&encode_u32((fa - text_vaddr) as u32));
        pcln_sec[pos + 4..pos + 8].copy_from_slice(&encode_u32(func_rel_offs[i]));
    }
    let sentinel_pos = pcln_off + nfunc * 8;
    pcln_sec[sentinel_pos..sentinel_pos + 4]
        .copy_from_slice(&encode_u32((text_end - text_vaddr) as u32));
    pcln_sec[pcln_off + ftab_bytes..pcln_off + ftab_bytes + func_blobs.len()]
        .copy_from_slice(&func_blobs);
    for b in &mut pcln_sec[findfunctab_rel..findfunctab_rel + findfunctab_size] {
        *b = 0xaa;
    }

    // `.rodata` (0x100 bytes)
    let mut rodata_sec = vec![0u8; 0x100];
    rodata_sec[0..gcdata_bytes.len()].copy_from_slice(&gcdata_bytes);
    rodata_sec[0x10..0x10 + gcbss_bytes.len()].copy_from_slice(&gcbss_bytes);

    // `.go.module` (`runtime.firstmoduledata`, 568B Go 1.27–1.28 layout)
    let mut gomodule_sec = vec![0u8; 568];
    let put_md = |buf: &mut [u8], off: usize, v: u64| {
        buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
    };
    let epclntab = pcln_vaddr + pcln_total as u64;
    put_md(&mut gomodule_sec, 0x000, pcln_vaddr); // pcHeader
    put_md(&mut gomodule_sec, 0x008, pcln_vaddr + funcname_off as u64);
    put_md(&mut gomodule_sec, 0x010, funcnames.len() as u64);
    put_md(&mut gomodule_sec, 0x018, funcnames.len() as u64);
    put_md(&mut gomodule_sec, 0x050, pcln_vaddr + pctab_off as u64);
    put_md(&mut gomodule_sec, 0x058, pctab.len() as u64);
    put_md(&mut gomodule_sec, 0x060, pctab.len() as u64);
    put_md(&mut gomodule_sec, 0x080, pcln_vaddr + pcln_off as u64); // ftab.ptr
    put_md(&mut gomodule_sec, 0x088, (nfunc + 1) as u64); // ftab.len
    put_md(&mut gomodule_sec, 0x090, (nfunc + 1) as u64); // ftab.cap
    put_md(&mut gomodule_sec, 0x098, findfunctab_vaddr);
    put_md(&mut gomodule_sec, 0x0a0, text_vaddr); // minpc
    put_md(&mut gomodule_sec, 0x0a8, text_end); // maxpc
    put_md(&mut gomodule_sec, 0x0b0, text_vaddr); // text
    put_md(&mut gomodule_sec, 0x0b8, text_end); // etext
    put_md(&mut gomodule_sec, 0x0c0, noptrdata_vaddr);
    put_md(&mut gomodule_sec, 0x0c8, noptrdata_vaddr + noptrdata_sec.len() as u64);
    put_md(&mut gomodule_sec, 0x0d0, data_vaddr);
    put_md(&mut gomodule_sec, 0x0d8, data_vaddr + data_sec.len() as u64);
    put_md(&mut gomodule_sec, 0x0e0, bss_vaddr);
    put_md(&mut gomodule_sec, 0x0e8, bss_vaddr + bss_size);
    put_md(&mut gomodule_sec, 0x0f0, bss_vaddr + bss_size);
    put_md(&mut gomodule_sec, 0x0f8, bss_vaddr + bss_size);
    put_md(&mut gomodule_sec, 0x118, gcdata_vaddr);
    put_md(&mut gomodule_sec, 0x120, gcbss_vaddr);
    put_md(&mut gomodule_sec, 0x128, gotype_vaddr);
    put_md(&mut gomodule_sec, 0x138, gotype_vaddr + gotype_sec.len() as u64);
    put_md(&mut gomodule_sec, 0x150, rodata_vaddr);
    put_md(&mut gomodule_sec, 0x158, gofunc_vaddr);
    put_md(&mut gomodule_sec, 0x160, epclntab);
    put_md(&mut gomodule_sec, 0x1c0, inittasks_slice_va); // inittasks.ptr
    put_md(&mut gomodule_sec, 0x1c8, 1); // inittasks.len
    put_md(&mut gomodule_sec, 0x1d0, 1); // inittasks.cap
    gomodule_sec[0x200] = 1; // hasmain

    // File layout:
    // 0x0000: ELF64 header (64B) + 4 PHDRs (224B)
    // 0x1000: `.text` (RX PT_LOAD: off=0x0, vaddr=rx_vaddr, filesz=0x1000+text_size)
    // 0x2000: RO PT_LOAD: `.rodata` (+0), `.gopclntab` (+0x1000), `.go.type` (+0x3000), `.go.func` (+0x4000)
    // 0x7000: RW PT_LOAD: `.go.module` (+0), `.noptrdata` (+0x400), `.data` (+0x800), `.bss` (NOBITS at vaddr+0x1000)
    // 0x8000: optional `.symtab`, `.strtab`, `.shstrtab`, section headers
    let ro_file_off: usize = 0x2000;
    let ro_filesz: usize = 0x4000 + gofunc_sec.len();
    let rw_file_off: usize = 0x7000;
    let rw_filesz: usize = 0x800 + data_sec.len();
    let rw_memsz: usize = 0x1000 + bss_size as usize;

    let mut img = vec![0u8; 0x8000];
    img[0x1000..0x1000 + text_sec.len()].copy_from_slice(&text_sec);
    img[ro_file_off..ro_file_off + rodata_sec.len()].copy_from_slice(&rodata_sec);
    img[ro_file_off + 0x1000..ro_file_off + 0x1000 + pcln_sec.len()].copy_from_slice(&pcln_sec);
    img[ro_file_off + 0x3000..ro_file_off + 0x3000 + gotype_sec.len()].copy_from_slice(&gotype_sec);
    img[ro_file_off + 0x4000..ro_file_off + 0x4000 + gofunc_sec.len()].copy_from_slice(&gofunc_sec);
    img[rw_file_off..rw_file_off + gomodule_sec.len()].copy_from_slice(&gomodule_sec);
    img[rw_file_off + 0x400..rw_file_off + 0x400 + noptrdata_sec.len()]
        .copy_from_slice(&noptrdata_sec);
    img[rw_file_off + 0x800..rw_file_off + 0x800 + data_sec.len()].copy_from_slice(&data_sec);

    // Section string table
    let mut shstrtab = vec![0u8];
    let mut add_shstr = |s: &str| -> u32 {
        let off = shstrtab.len() as u32;
        shstrtab.extend_from_slice(s.as_bytes());
        shstrtab.push(0);
        off
    };
    let sh_text = add_shstr(".text");
    let sh_rodata = add_shstr(".rodata");
    let sh_pcln = add_shstr(".gopclntab");
    let sh_gotype = add_shstr(".go.type");
    let sh_gofunc = add_shstr(".go.func");
    let sh_gomod = add_shstr(".go.module");
    let sh_noptr = add_shstr(".noptrdata");
    let sh_data = add_shstr(".data");
    let sh_bss = add_shstr(".bss");
    let sh_symtab_name = add_shstr(".symtab");
    let sh_strtab_name = add_shstr(".strtab");
    let sh_shstrtab_name = add_shstr(".shstrtab");

    let mut symtab_bytes = Vec::new();
    let mut strtab_bytes = vec![0u8];
    if !stripped {
        // Null symbol 0
        symtab_bytes.extend_from_slice(&[0u8; 24]);
        let mut add_sym = |name: &str, bind: u8, st_type: u8, shndx: u16, val: u64, sz: u64| {
            let noff = strtab_bytes.len() as u32;
            strtab_bytes.extend_from_slice(name.as_bytes());
            strtab_bytes.push(0);
            symtab_bytes.extend_from_slice(&encode_u32(noff));
            symtab_bytes.push((bind << 4) | (st_type & 0xf));
            symtab_bytes.push(0);
            symtab_bytes.extend_from_slice(&encode_u16(shndx));
            symtab_bytes.extend_from_slice(&encode_u64(val));
            symtab_bytes.extend_from_slice(&encode_u64(sz));
        };
        for &(name, fa, sz) in &funcs_meta {
            add_sym(name, 1, 2, 1, fa, sz); // STB_GLOBAL, STT_FUNC, sec 1=.text
        }
        add_sym("runtime.gcdata", 1, 1, 2, gcdata_vaddr, gcdata_bytes.len() as u64);
        add_sym("runtime.gcbss", 1, 1, 2, gcbss_vaddr, gcbss_bytes.len() as u64);
        add_sym("runtime.firstmoduledata", 1, 1, 6, gomodule_vaddr, 568);
        add_sym("main..inittask", 1, 1, 7, inittask_va, 16);
        add_sym("go:main.inittasks", 1, 1, 7, inittasks_slice_va, 8);
        add_sym("main.globalPtr", 1, 1, 8, global_ptr_va, 8);
        add_sym("main.globalCounter", 1, 1, 9, global_counter_va, 8);
    }

    let symtab_off = img.len();
    if !stripped {
        img.extend_from_slice(&symtab_bytes);
    }
    let strtab_off = img.len();
    if !stripped {
        img.extend_from_slice(&strtab_bytes);
    }
    let shstrtab_off = img.len();
    img.extend_from_slice(&shstrtab);
    while img.len() % 8 != 0 {
        img.push(0);
    }
    let shoff = img.len() as u64;

    // Build section headers
    let mut shdrs: Vec<[u8; 64]> = Vec::new();
    let mk_shdr = |name: u32,
                   sh_type: u32,
                   flags: u64,
                   addr: u64,
                   off: u64,
                   size: u64,
                   link: u32,
                   info: u32,
                   align: u64,
                   entsize: u64|
     -> [u8; 64] {
        let mut h = [0u8; 64];
        h[0..4].copy_from_slice(&encode_u32(name));
        h[4..8].copy_from_slice(&encode_u32(sh_type));
        h[8..16].copy_from_slice(&encode_u64(flags));
        h[16..24].copy_from_slice(&encode_u64(addr));
        h[24..32].copy_from_slice(&encode_u64(off));
        h[32..40].copy_from_slice(&encode_u64(size));
        h[40..44].copy_from_slice(&encode_u32(link));
        h[44..48].copy_from_slice(&encode_u32(info));
        h[48..56].copy_from_slice(&encode_u64(align));
        h[56..64].copy_from_slice(&encode_u64(entsize));
        h
    };
    shdrs.push([0u8; 64]); // 0: NULL
    shdrs.push(mk_shdr(sh_text, 1, 6, text_vaddr, 0x1000, text_size, 0, 0, 16, 0)); // 1
    shdrs.push(mk_shdr(sh_rodata, 1, 2, rodata_vaddr, ro_file_off as u64, rodata_sec.len() as u64, 0, 0, 16, 0)); // 2
    shdrs.push(mk_shdr(sh_pcln, 1, 2, pcln_vaddr, (ro_file_off + 0x1000) as u64, pcln_sec.len() as u64, 0, 0, 8, 0)); // 3
    shdrs.push(mk_shdr(sh_gotype, 1, 2, gotype_vaddr, (ro_file_off + 0x3000) as u64, gotype_sec.len() as u64, 0, 0, 16, 0)); // 4
    shdrs.push(mk_shdr(sh_gofunc, 1, 2, gofunc_vaddr, (ro_file_off + 0x4000) as u64, gofunc_sec.len() as u64, 0, 0, 8, 0)); // 5
    shdrs.push(mk_shdr(sh_gomod, 1, 3, gomodule_vaddr, rw_file_off as u64, gomodule_sec.len() as u64, 0, 0, 8, 0)); // 6
    shdrs.push(mk_shdr(sh_noptr, 1, 3, noptrdata_vaddr, (rw_file_off + 0x400) as u64, noptrdata_sec.len() as u64, 0, 0, 8, 0)); // 7
    shdrs.push(mk_shdr(sh_data, 1, 3, data_vaddr, (rw_file_off + 0x800) as u64, data_sec.len() as u64, 0, 0, 8, 0)); // 8
    shdrs.push(mk_shdr(sh_bss, 8, 3, bss_vaddr, (rw_file_off + 0x1000) as u64, bss_size, 0, 0, 8, 0)); // 9
    let shstrndx: u16;
    if !stripped {
        let str_idx = (shdrs.len() + 1) as u32;
        shdrs.push(mk_shdr(sh_symtab_name, 2, 0, 0, symtab_off as u64, symtab_bytes.len() as u64, str_idx, 1, 8, 24));
        shdrs.push(mk_shdr(sh_strtab_name, 3, 0, 0, strtab_off as u64, strtab_bytes.len() as u64, 0, 0, 1, 0));
        shstrndx = shdrs.len() as u16;
        shdrs.push(mk_shdr(sh_shstrtab_name, 3, 0, 0, shstrtab_off as u64, shstrtab.len() as u64, 0, 0, 1, 0));
    } else {
        shstrndx = shdrs.len() as u16;
        shdrs.push(mk_shdr(sh_shstrtab_name, 3, 0, 0, shstrtab_off as u64, shstrtab.len() as u64, 0, 0, 1, 0));
    }
    for s in &shdrs {
        img.extend_from_slice(s);
    }

    // ELF64 header
    let e_phnum: u16 = 4;
    img[0..4].copy_from_slice(&[0x7f, b'E', b'L', b'F']);
    img[4] = 2; // ELFCLASS64
    img[5] = 1; // ELFDATA2LSB
    img[6] = 1; // EV_CURRENT
    img[16..18].copy_from_slice(&encode_u16(2)); // ET_EXEC
    img[18..20].copy_from_slice(&encode_u16(183)); // EM_AARCH64
    img[20..24].copy_from_slice(&encode_u32(1));
    img[24..32].copy_from_slice(&encode_u64(fn_main)); // e_entry
    img[32..40].copy_from_slice(&encode_u64(64)); // e_phoff
    img[40..48].copy_from_slice(&encode_u64(shoff));
    img[52..54].copy_from_slice(&encode_u16(64)); // e_ehsize
    img[54..56].copy_from_slice(&encode_u16(56)); // e_phentsize
    img[56..58].copy_from_slice(&encode_u16(e_phnum));
    img[58..60].copy_from_slice(&encode_u16(64)); // e_shentsize
    img[60..62].copy_from_slice(&encode_u16(shdrs.len() as u16));
    img[62..64].copy_from_slice(&encode_u16(shstrndx));

    // Program headers (4): PT_PHDR + RX PT_LOAD + RO PT_LOAD + RW PT_LOAD
    let mut put_phdr = |idx: usize, p_type: u32, flags: u32, off: u64, va: u64, fsz: u64, msz: u64| {
        let b = 64 + idx * 56;
        img[b..b + 4].copy_from_slice(&encode_u32(p_type));
        img[b + 4..b + 8].copy_from_slice(&encode_u32(flags));
        img[b + 8..b + 16].copy_from_slice(&encode_u64(off));
        img[b + 16..b + 24].copy_from_slice(&encode_u64(va));
        img[b + 24..b + 32].copy_from_slice(&encode_u64(va));
        img[b + 32..b + 40].copy_from_slice(&encode_u64(fsz));
        img[b + 40..b + 48].copy_from_slice(&encode_u64(msz));
        img[b + 48..b + 56].copy_from_slice(&encode_u64(0x10000));
    };
    put_phdr(0, 6, 4, 64, rx_vaddr + 64, 56 * 4, 56 * 4); // PT_PHDR
    put_phdr(1, 1, 5, 0, rx_vaddr, 0x1000 + text_size, 0x1000 + text_size); // RX
    put_phdr(2, 1, 4, ro_file_off as u64, ro_vaddr, ro_filesz as u64, ro_filesz as u64); // RO
    put_phdr(3, 1, 6, rw_file_off as u64, rw_vaddr, rw_filesz as u64, rw_memsz as u64); // RW

    img
}

#[test]
fn e1_e2_extract_elf_stripped_cone_data_and_differential_verify() {
    let elf1_sym = build_synthetic_go_elf(0, 0, false);
    let elf1_stripped = build_synthetic_go_elf(0, 0, true);
    let elf2_shifted_stripped = build_synthetic_go_elf(0x20000, 0x30000, true);

    // 1. E1: Direct extraction from a 100% stripped Go ELF with zero `--sym-elf`.
    let rep_stripped = extract_atoms_from_elf(
        &elf1_stripped,
        &ExtractElfOptions {
            unit_name: "go_stripped".to_string(),
            prefixes: vec![],
            roots: vec!["main.main".to_string()],
            cone_only: false,
            bind_strong_exports: false,
            extract_data: true,
            extra_data_prefixes: vec![],
            sym_elf_bytes: None,
        },
    )
    .expect("stripped Go ELF extraction must succeed via unified gopclntab");

    assert!(rep_stripped.used_gopclntab_fallback);
    let code_names: Vec<&str> = rep_stripped
        .bundle
        .code
        .iter()
        .map(|c| c.debug_name.as_str())
        .collect();
    assert!(code_names.contains(&"main.main"));
    assert!(code_names.contains(&"main.helper"));
    assert!(code_names.contains(&"runtime.morestack_noctxt"));
    assert!(code_names.contains(&"runtime.gcWriteBarrier1"));
    assert!(code_names.contains(&"runtime.gopanic"));
    assert!(
        !code_names.contains(&"main.deadUnused"),
        "call-graph cone from main.main must exclude unreachable main.deadUnused"
    );
    assert_eq!(rep_stripped.self_matched, rep_stripped.selected_funcs);

    // 2. E2: Verify auto-extracted Go ObjDataAtoms (`firstmoduledata`, `gcdata`, `gcbss`,
    //    `inittask`, `funcdesc`, `itab`, `type`).
    assert_eq!(rep_stripped.data_category_counts.get("firstmoduledata"), Some(&1));
    assert_eq!(rep_stripped.data_category_counts.get("gcdata"), Some(&1));
    assert_eq!(rep_stripped.data_category_counts.get("gcbss"), Some(&1));
    assert_eq!(rep_stripped.data_category_counts.get("inittask"), Some(&2));
    assert_eq!(rep_stripped.data_category_counts.get("funcdesc"), Some(&1));
    assert_eq!(rep_stripped.data_category_counts.get("itab"), Some(&1));
    assert_eq!(rep_stripped.data_category_counts.get("type"), Some(&1));

    // 3. E1+E2 with `--sym-elf` also extracts `.data` and `.bss` symbols.
    let rep_with_sym = extract_atoms_from_elf(
        &elf1_stripped,
        &ExtractElfOptions {
            unit_name: "go_sym".to_string(),
            prefixes: vec!["main.".to_string()],
            roots: vec![],
            cone_only: false,
            bind_strong_exports: false,
            extract_data: true,
            extra_data_prefixes: vec![],
            sym_elf_bytes: Some(elf1_sym.clone()),
        },
    )
    .expect("stripped Go ELF extraction with --sym-elf must succeed");
    assert_eq!(rep_with_sym.data_category_counts.get("bss"), Some(&1));
    assert_eq!(rep_with_sym.data_category_counts.get("data"), Some(&1));

    // 4. 2-ELF differential verification against a shifted stripped ELF2.
    let diff = verify_extracted_atoms_against_elf(&rep_with_sym, &elf2_shifted_stripped)
        .expect("differential verify against shifted stripped ELF2");
    assert_eq!(diff.mismatched, 0, "mismatches: {:?}", diff.mismatches);
    assert_eq!(diff.matched, rep_with_sym.selected_funcs);
}

#[test]
fn e2_gcprog_encoded_len_and_moduledata_parsing() {
    assert_eq!(gcprog_encoded_len(&[0x00]), Some(1));
    assert_eq!(gcprog_encoded_len(&[0x02, 0x01, 0x00]), Some(3));
    assert_eq!(gcprog_encoded_len(&[0x09, 0xaa, 0x01, 0x00]), Some(4));
    assert_eq!(gcprog_encoded_len(&[0x81, 0x04, 0x00]), Some(3));
    // Long varint repeat (`op = 0x80`, `n = 0x80 0x01`, `c = 0x05`, `0x00`).
    assert_eq!(gcprog_encoded_len(&[0x80, 0x80, 0x01, 0x05, 0x00]), Some(5));
    // Truncated stream fails closed.
    assert_eq!(gcprog_encoded_len(&[0x02, 0x01]), None);

    let stripped = build_synthetic_go_elf(0, 0, true);
    let md = parse_go_moduledata(&stripped, None).expect("parse moduledata from stripped ELF");
    assert_eq!(md.size, 568);
    assert_eq!(md.gcdata_size, 3);
    assert_eq!(md.gcbss_size, 5);
    assert_eq!(md.findfunctab_size, 32);
    assert_eq!(md.inittasks.len(), 1);
    assert_eq!(md.inittasks[0].symbol_name, "main..inittask");
    assert_eq!(md.inittasks[0].fn_names, vec!["main.init".to_string()]);
}

#[test]
fn e3_place_go_elf_emits_static_config_and_go_metadata() {
    let elf1_sym = build_synthetic_go_elf(0, 0, false);
    let elf2_stripped = build_synthetic_go_elf(0x10000, 0x20000, true);

    let rep = extract_atoms_from_elf(
        &elf1_sym,
        &ExtractElfOptions {
            unit_name: "app".to_string(),
            prefixes: vec!["main.".to_string()],
            extract_data: true,
            ..ExtractElfOptions::default()
        },
    )
    .expect("extract atoms");

    // Place onto a DIFFERENT shifted stripped Go ELF without `--sym-elf`!
    let go_opts = GoPlacementOptions::default();
    let placed = place_go_elf(&rep.bundle, &[], &elf2_stripped, None, &[], &go_opts)
        .expect("place_go_elf onto shifted stripped ELF");

    assert!(placed.module_data.is_some());
    assert!(
        placed
            .carved_go_slices
            .iter()
            .any(|s| s == "runtime.findfunctab"),
        "findfunctab should be auto-carved as rawRoSlice: {:?}",
        placed.carved_go_slices
    );

    let lean = emit_go_elf_placement_module(
        &ElfPlacementOptions {
            license_header: crate::untrusted_atoms::emit::default_apache_header_lines(),
            title: "Synthetic Go Placement".to_string(),
            provenance: vec![],
            atoms_imports: vec!["MyApp.Atoms".to_string()],
            atom_qualifiers: BTreeMap::new(),
            namespace: Some("MyApp".to_string()),
            prefix: "myApp".to_string(),
            elf_rel_path: Some("bin/app.elf".to_string()),
        },
        &rep.bundle,
        &placed,
        &go_opts,
    )
    .expect("emit placement module");

    assert!(lean.contains("def myAppStaticConfig : AtomSep.ObjLink.StaticElfConfig"));
    assert!(lean.contains("def myAppGoMdFirstModuleDataVaddr : BitVec 64 :="));
    assert!(lean.contains("def myAppGoMdGcDataSize : Nat := 0x3"));
    assert!(lean.contains("def myAppGoMdGcBssSize : Nat := 0x5"));
    assert!(lean.contains("def myAppGoInitTasks : List"));
    assert!(lean.contains("\"main..inittask\""));
    assert!(lean.contains("\"main.init\""));
}

#[test]
fn e4_go_abi_metadata_and_lean_emission() {
    let stripped = build_synthetic_go_elf(0, 0, true);
    let report = gopclntab::parse_gopclntab(
        &stripped,
        &ParseOptions {
            func_filter: None,
            emit_raw: false,
        },
    )
    .expect("parse gopclntab");
    let abi = analyze_go_abi_metadata(&report, &stripped, None);
    let main_abi = abi
        .iter()
        .find(|a| a.func_name == "main.main")
        .expect("main.main abi");
    assert_eq!(main_abi.abi_kind, GoAbiKind::AbiInternal);
    assert_eq!(main_abi.frame_size, 32);
    assert!(!main_abi.is_frameless);
    assert!(!main_abi.is_nosplit);
    assert!(main_abi.uses_g_reg);
    assert_eq!(main_abi.morestack_kind, MorestackGuardKind::SmallFrame);
    assert_eq!(main_abi.morestack_sites.len(), 1);
    assert_eq!(
        main_abi.morestack_sites[0].target_name,
        "runtime.morestack_noctxt"
    );
    assert_eq!(main_abi.write_barrier_sites.len(), 1);
    assert_eq!(main_abi.write_barrier_sites[0].slots, 1);
    assert!(main_abi.write_barrier_sites[0].in_unsafe_region);
    assert_eq!(main_abi.panic_call_sites.len(), 1);
    assert_eq!(main_abi.panic_call_sites[0].target_name, "runtime.gopanic");

    let ms_abi = abi
        .iter()
        .find(|a| a.func_name == "runtime.morestack_noctxt")
        .expect("morestack abi");
    assert_eq!(ms_abi.abi_kind, GoAbiKind::Abi0);
    assert!(ms_abi.is_frameless);
    assert!(ms_abi.is_nosplit);

    let lean = emit_lean_module_with_abi(
        &report,
        &[],
        Some(&abi),
        &EmitLeanOptions {
            namespace: "MyApp.GoPcln".to_string(),
            emit_raw: false,
            source_label: Some("app.elf".to_string()),
        },
    );
    assert!(lean.contains("structure GoFuncAbiSummary where"));
    assert!(lean.contains("@[expose] def main_main_abi : GoFuncAbiSummary where"));
    assert!(lean.contains("morestackKind := .smallFrame"));
    assert!(lean.contains("runtime.gcWriteBarrier1"));
}

#[test]
fn e6_go_binary_toml_parsing_and_ldflags_helper() {
    assert_eq!(
        strip_sw_from_ldflags("-s -w -X runtime.godebugDefault=asyncpreemptoff=1"),
        "-X runtime.godebugDefault=asyncpreemptoff=1"
    );
    assert_eq!(strip_sw_from_ldflags("-s -w"), "");

    let tmp = tempfile::Builder::new()
        .prefix("elf2lean_go_toml_")
        .tempdir()
        .unwrap();
    let cfg_path = tmp.path().join("translation.toml");
    fs::write(
        &cfg_path,
        r#"
obj_name = "my_go_app"
namespace_prefix = "CaseStudies.MyGoApp"

[go_binary]
package = "./my_go_app"
go_version = "go1.28rc1"
ldflags = "-s -w -X runtime.godebugDefault=asyncpreemptoff=1"

[atoms]
shared_bundles = ["VerifiedLibraries/Alpha", "VerifiedLibraries/Beta"]
extract_prefixes = ["main."]
placement_file = "Generated/MyGoAppPlacement.lean"
gopclntab_file = "Generated/MyGoAppPcln.lean"
layout_file = "Generated/MyGoAppLayout.lean"
emit_inittask_witness = true
"#,
    )
    .unwrap();
    let cfg = load_config(&cfg_path, tmp.path(), Some(tmp.path())).expect("load [go_binary] toml");
    let go = cfg.go_binary.as_ref().expect("go_binary parsed");
    assert_eq!(go.package, "./my_go_app");
    assert_eq!(go.go_version.as_deref(), Some("go1.28rc1"));
    assert_eq!(cfg.atoms.extract_prefixes, vec!["main.".to_string()]);
    assert!(cfg.atoms.extract_data);
    assert!(cfg.atoms.emit_inittask_witness);
    assert!(cfg.atoms.gopclntab_file.is_some());
    assert!(cfg.atoms.layout_file.is_some());

    // Mixing `[go_binary]` with Rust `crates` must fail closed.
    let bad_path = tmp.path().join("bad.toml");
    fs::write(
        &bad_path,
        r#"
obj_name = "bad_mix"
crates = ["foo"]
[go_binary]
package = "."
"#,
    )
    .unwrap();
    assert!(load_config(&bad_path, tmp.path(), Some(tmp.path())).is_err());
}

#[test]
fn e6_go_binary_driver_end_to_end_when_go_installed() {
    // Only run if a `go` toolchain is available in `$HOME/.local/opt/go-1.28rc1` or `PATH`.
    let opt_go = std::env::var("HOME")
        .ok()
        .map(|h| Path::new(&h).join(".local/opt/go-1.28rc1/bin/go"))
        .filter(|p| p.is_file());
    let has_go = opt_go.is_some() || which::which("go").is_ok();
    if !has_go {
        return;
    }

    let tmp = tempfile::Builder::new()
        .prefix("elf2lean_go_e2e_")
        .tempdir()
        .unwrap();
    let src_dir = tmp.path().join("src");
    fs::create_dir_all(&src_dir).unwrap();
    fs::write(src_dir.join("go.mod"), "module example.com/miniapp\n\ngo 1.22\n").unwrap();
    fs::write(
        src_dir.join("main.go"),
        r#"package main

type Pair struct {
	A uint64
	B uint64
}

//go:noinline
func addPair(p Pair) uint64 {
	return p.A + p.B
}

func main() {
	if addPair(Pair{A: 3, B: 4}) != 7 {
		panic("bad")
	}
}
"#,
    )
    .unwrap();

    let go_bin_line = match opt_go {
        Some(ref p) => format!("go_bin = {:?}\n", p.display().to_string()),
        None => String::new(),
    };
    let cfg_path = tmp.path().join("translation.toml");
    fs::write(
        &cfg_path,
        format!(
            r#"
obj_name = "mini_go_app"
namespace_prefix = "MiniGoApp"

[go_binary]
package = "."
module_dir = "src"
{go_bin_line}ldflags = "-s -w"
elf_out = "bin/mini.elf"

[atoms]
extract_prefixes = ["main."]
atoms_file = "Generated/MiniAtoms.lean"
placement_file = "Generated/MiniPlacement.lean"
gopclntab_file = "Generated/MiniPcln.lean"
layout_file = "Generated/MiniLayout.lean"
layout_filter = "main.Pair"
emit_inittask_witness = true
"#
        ),
    )
    .unwrap();

    let cfg = load_config(&cfg_path, tmp.path(), Some(tmp.path())).expect("load e2e go config");
    let files = generate_go_binary_config(&cfg).expect("generate_go_binary_config end-to-end");
    let names: Vec<String> = files
        .iter()
        .map(|f| f.path.file_name().unwrap().to_string_lossy().into_owned())
        .collect();
    assert!(names.contains(&"mini.elf".to_string()));
    assert!(names.contains(&"MiniAtoms.lean".to_string()));
    assert!(names.contains(&"MiniPlacement.lean".to_string()));
    assert!(names.contains(&"MiniPcln.lean".to_string()));
    assert!(names.contains(&"MiniLayout.lean".to_string()));

    let layout_file = files
        .iter()
        .find(|f| f.path.file_name().unwrap() == "MiniLayout.lean")
        .unwrap();
    let layout_str = String::from_utf8_lossy(&layout_file.contents);
    assert!(layout_str.contains("offA"));
    assert!(layout_str.contains("offB"));

    let pcln_file = files
        .iter()
        .find(|f| f.path.file_name().unwrap() == "MiniPcln.lean")
        .unwrap();
    let pcln_str = String::from_utf8_lossy(&pcln_file.contents);
    assert!(pcln_str.contains("main_addPair_abi"));
    assert!(pcln_str.contains("main_main_abi"));
}

#[test]
fn e3_phase4a_infers_deferred_data_only_abs64_reloc_in_stripped_elf() {
    // `build_synthetic_go_elf` puts `main.globalPtr` at `rw_vaddr + 0x800` (`0x50800`) containing
    // an 8-byte pointer to `main.helper` (`0x11100`). Extract only `main.helper` (which has no
    // references to the synthetic data target) and attach a `DataAtomIr` whose `Abs64` relocation
    // points to a stripped-only data symbol absent from `.symtab` and code relocations.
    let stripped = build_synthetic_go_elf(0, 0, true);
    let helper_va = 0x11080u64;
    let global_ptr_va = 0x50800u64;
    let mut bundle = extract_atoms_from_elf(
        &stripped,
        &ExtractElfOptions {
            unit_name: "data_infer".into(),
            prefixes: vec!["main.helper".into()],
            roots: Vec::new(),
            cone_only: false,
            bind_strong_exports: false,
            extract_data: false,
            extra_data_prefixes: Vec::new(),
            sym_elf_bytes: None,
        },
    )
    .expect("extract main.helper")
    .bundle;

    // Anchor the `DataAtomIr` at `runtime.firstmoduledata` (`0x50000`, which is seeded on stripped
    // ELFs and whose first 8 bytes hold the `.gopclntab` pointer `0x31000`).
    let md_vaddr = 0x50000u64;
    let pcln_vaddr = 0x31000u64;
    let data_id = AtomIdIr {
        unit: "data_infer".into(),
        idx: 100,
    };
    bundle.data.push(DataAtomIr {
        id: data_id.clone(),
        ident: "runtime_firstmoduledata".into(),
        debug_name: "runtime.firstmoduledata".into(),
        kind: DataKindIr::WritableData,
        align: 8,
        size: 8,
        bytes: vec![0u8; 8],
        relocs: vec![RelocSiteIr {
            offset: 0,
            kind: RelocKind::Abs64,
            target: TargetRefIr::Sym {
                name: "go:anon:data_only_target".into(),
                weak: false,
            },
            addend: 0,
        }],
    });
    bundle.exports.push(ExportDefIr {
        name: "runtime.firstmoduledata".into(),
        ident: "runtime_firstmoduledata".into(),
        atom: data_id,
        offset: 0,
        weak: false,
    });
    let _ = global_ptr_va;
    assert_eq!(bundle.arch, Arch::AArch64);

    let witness = match_elf_placement(&bundle, &[], &stripped, &["main.helper".into()])
        .expect("Phase 4a should infer deferred Abs64 target from DataAtomIr");
    assert_eq!(
        witness.sym_addr.get("runtime.firstmoduledata").copied(),
        Some(md_vaddr)
    );
    assert_eq!(
        witness.sym_addr.get("go:anon:data_only_target").copied(),
        Some(pcln_vaddr)
    );
    assert_eq!(witness.sym_addr.get("main.helper").copied(), Some(helper_va));
}

#[test]
fn e3_stripped_gopclntab_explicit_abi0_not_corrupted() {
    // Build a stripped synthetic Go ELF and patch `.gopclntab` funcname `main.deadUnused` to
    // `main.helper.abi0` (same length, 15 vs 16 bytes — replace `runtime.gopanic` [15B] or
    // `main.deadUnused` [15B] -> `main.init.abi0\0` [15B]) so both `main.init` and
    // `main.init.abi0` exist explicitly at distinct addresses in `.gopclntab`.
    let mut stripped = build_synthetic_go_elf(0, 0, true);
    let needle = b"main.deadUnused\0";
    let replacement = b"main.init.abi0\0\0";
    let pos = stripped
        .windows(needle.len())
        .position(|w| w == needle)
        .expect("needle `main.deadUnused` must exist in synthetic ELF");
    stripped[pos..pos + needle.len()].copy_from_slice(replacement);

    let rep = extract_atoms_from_elf(
        &stripped,
        &ExtractElfOptions {
            unit_name: "abi0_test".into(),
            prefixes: vec!["main.init".into()],
            roots: Vec::new(),
            cone_only: false,
            bind_strong_exports: false,
            extract_data: false,
            extra_data_prefixes: Vec::new(),
            sym_elf_bytes: None,
        },
    )
    .expect("extract main.init and main.init.abi0");
    assert_eq!(rep.bundle.code.len(), 2);

    let witness = match_elf_placement(
        &rep.bundle,
        &[],
        &stripped,
        &["main.init".into(), "main.init.abi0".into()],
    )
    .expect("explicit main.init + main.init.abi0 should place cleanly without alias collision");
    let init_va = witness.sym_addr.get("main.init").copied().unwrap();
    let abi0_va = witness.sym_addr.get("main.init.abi0").copied().unwrap();
    assert_ne!(init_va, abi0_va, "distinct entries must keep distinct vaddrs");
    assert!(
        !witness.sym_addr.contains_key("main.init.abi0.abi0"),
        "must not synthesize bogus .abi0.abi0 alias"
    );
}

#[test]
fn e4_abi_metadata_deduplicates_colliding_atom_idents() {
    let elf = build_synthetic_go_elf(0, 0, false);
    let mut report = gopclntab::parse_gopclntab(
        &elf,
        &ParseOptions {
            func_filter: None,
            emit_raw: false,
        },
    )
    .expect("parse synthetic gopclntab");
    // Clone `main.helper` with a name that sanitizes to the same Lean stem (`main/helper`).
    let mut dup = report
        .functions
        .iter()
        .find(|f| f.meta.name == "main.helper")
        .unwrap()
        .clone();
    dup.meta.name = "main/helper".into();
    dup.meta.entry_addr += 0x10;
    report.functions.push(dup);

    let abi_entries = analyze_go_abi_metadata(&report, &elf, None);
    let helper_idents: Vec<&str> = abi_entries
        .iter()
        .filter(|m| m.func_name == "main.helper" || m.func_name == "main/helper")
        .map(|m| m.atom_ident.as_str())
        .collect();
    assert_eq!(helper_idents, vec!["main_helper", "main_helper_2"]);

    let lean = emit_lean_module_with_abi(
        &report,
        &[],
        Some(&abi_entries),
        &EmitLeanOptions {
            namespace: "DupAbiTest".into(),
            source_label: Some("dup_test".into()),
            emit_raw: false,
        },
    );
    assert!(lean.contains("def main_helper_abi : GoFuncAbiSummary"));
    assert!(lean.contains("def main_helper_2_abi : GoFuncAbiSummary"));
    assert!(lean.contains("atomIdent := \"main_helper_2\""));
}

#[test]
fn e6_load_configs_rejects_go_binary_output_collisions() {
    let tmp = tempfile::Builder::new()
        .prefix("elf2lean_go_collision_")
        .tempdir()
        .unwrap();
    let cfg_a = tmp.path().join("a.toml");
    let cfg_b = tmp.path().join("b.toml");
    fs::write(
        &cfg_a,
        r#"
obj_name = "go_a"
[go_binary]
package = "./a"
[atoms]
atoms_file = "Generated/GoAAtoms.lean"
placement_file = "Generated/SharedPlacement.lean"
gopclntab_file = "Generated/GoAPcln.lean"
"#,
    )
    .unwrap();
    fs::write(
        &cfg_b,
        r#"
obj_name = "go_b"
[go_binary]
package = "./b"
[atoms]
atoms_file = "Generated/GoBAtoms.lean"
placement_file = "Generated/SharedPlacement.lean"
gopclntab_file = "Generated/GoBPcln.lean"
"#,
    )
    .unwrap();
    let err = load_configs(&[cfg_a.clone(), cfg_b.clone()], tmp.path(), Some(tmp.path()))
        .expect_err("colliding placement_file on [go_binary] configs should be rejected");
    assert!(
        err.to_string().contains("SharedPlacement.lean"),
        "unexpected error: {err:#}"
    );

    // Now make placement_file distinct, but collide on gopclntab_file.
    fs::write(
        &cfg_b,
        r#"
obj_name = "go_b"
[go_binary]
package = "./b"
[atoms]
atoms_file = "Generated/GoBAtoms.lean"
placement_file = "Generated/GoBPlacement.lean"
gopclntab_file = "Generated/GoAPcln.lean"
"#,
    )
    .unwrap();
    let err2 = load_configs(&[cfg_a, cfg_b], tmp.path(), Some(tmp.path()))
        .expect_err("colliding gopclntab_file on [go_binary] configs should be rejected");
    assert!(
        err2.to_string().contains("GoAPcln.lean"),
        "unexpected error: {err2:#}"
    );
}
