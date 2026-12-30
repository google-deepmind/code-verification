// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` Unit tests for x86-64 ELF relocation range lookup (`[ins.off, next_off)`),
//! PC-relative addend adjustment (`r_addend + (next_off - r_offset)`), `LowerCtx` site tracking
//! (`callee_sites`, `sym_sites`, `data_ref_sites`, `ind_call_sites`), `dead_offsets` elision,
//! jump-table `Term::Switch` recovery, and frame-chunk / `BlockCert1Hint` analysis.

use std::collections::{BTreeMap, BTreeSet};
use vdec_core::call_conv::CallConvRegistry;
use vdec_core::ir::{CorePureOp, MemW, Op, Term};
use vdec_core::isa::{FrameChunkSpec, RelocInfo, RelocKind, V4LiftConfig};
use vdec_x86::{
    X86Frontend, X86IndirectSigs, X86Loc, X86SwitchTable, lift_x86_v4, lift_x86_v4_with_frontend,
    sysv_c_abi,
};

#[test]
fn call_rel32_plt32_records_callee_site_and_handles_tail_call_and_noreturn() {
    let cc_reg = CallConvRegistry::new();

    // 1. Direct `call rel32` (`E8 00 00 00 00`) with ELF `R_X86_64_PLT32` at `ins.off + 1`,
    //    `r_addend = -4` (since `next_off - r_offset = 5 - 1 = 4`, effective sym addend = `0`).
    //    0x00: E8 00 00 00 00  call helper_fn
    //    0x05: C3              ret
    let call_bytes: &[u8] = &[0xE8, 0x00, 0x00, 0x00, 0x00, 0xC3];
    let call_relocs = [RelocInfo {
        offset: 0x01,
        sym_name: "helper_fn".to_string(),
        addend: -4,
        is_local_atom: true,
        kind: RelocKind::Plt32,
    }];
    let out = lift_x86_v4(
        "direct_call_plt32",
        call_bytes,
        0,
        &call_relocs,
        Some(sysv_c_abi("cc_1_1", 1, 1, 0, 0)),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift direct call plt32");

    assert_eq!(out.l1_fn.sym_table.len(), 1);
    assert_eq!(out.l1_fn.sym_table[0].name, "helper_fn");
    assert!(
        out.l1_fn.blocks[0]
            .stmts
            .iter()
            .any(|s| matches!(s.op, Op::Call { sym: 0, .. })),
        "expected Op::Call targeting interned sym 0 (`helper_fn`)"
    );
    assert_eq!(out.callee_sites.len(), 1);
    let site = &out.callee_sites[0];
    assert_eq!(site.sym, 0);
    assert_eq!(site.sym_name, "helper_fn");
    assert_eq!(site.reloc_offset, 0x01);
    assert_eq!(site.addend, 0);
    assert!(!site.is_tail);

    // 2. Direct tail `jmp rel32` (`E9 00 00 00 00`) with `R_X86_64_PLT32` at `ins.off + 1`,
    //    `r_addend = -4` -> `Term::TailCall` + `callee_sites` (`is_tail = true`), single exit block.
    let tail_bytes: &[u8] = &[
        0x48, 0x83, 0xC7, 0x01, // 0x00: add rdi, 1
        0xE9, 0x00, 0x00, 0x00, 0x00, // 0x04: jmp tail_target
    ];
    let tail_relocs = [RelocInfo {
        offset: 0x05,
        sym_name: "strlen".to_string(),
        addend: -4,
        is_local_atom: false,
        kind: RelocKind::Plt32,
    }];
    let tail_out = lift_x86_v4(
        "tail_jmp_plt32",
        tail_bytes,
        0,
        &tail_relocs,
        Some(sysv_c_abi("cc_1_1", 1, 1, 0, 0)),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift tail jmp plt32");

    assert_eq!(tail_out.mach_cfg.blocks.len(), 1);
    assert!(tail_out.mach_cfg.blocks[0].is_exit);
    assert!(matches!(
        &tail_out.l1_fn.blocks[0].term,
        Term::TailCall { sym: 0, args, .. } if args.len() == 1
    ));
    assert_eq!(tail_out.callee_sites.len(), 1);
    assert_eq!(tail_out.callee_sites[0].sym_name, "strlen");
    assert_eq!(tail_out.callee_sites[0].reloc_offset, 0x05);
    assert_eq!(tail_out.callee_sites[0].addend, 0);
    assert!(tail_out.callee_sites[0].is_tail);

    // 3. Noreturn `call abort` with `R_X86_64_PLT32` at `ins.off + 1`, `addend = -4` must still
    //    split the CFG as a cold noreturn block and record the callee site.
    let nr_bytes: &[u8] = &[
        0x48, 0x85, 0xFF, // 0x00: test rdi, rdi
        0x75, 0x05, // 0x03: jne 0x0a
        0xE8, 0x00, 0x00, 0x00, 0x00, // 0x05: call abort
        0x48, 0x89, 0xF8, // 0x0a: mov rax, rdi
        0xC3, // 0x0d: ret
    ];
    let nr_relocs = [RelocInfo {
        offset: 0x06,
        sym_name: "abort".to_string(),
        addend: -4,
        is_local_atom: false,
        kind: RelocKind::Plt32,
    }];
    let nr_out = lift_x86_v4(
        "noreturn_plt32",
        nr_bytes,
        0,
        &nr_relocs,
        Some(sysv_c_abi("cc_1_1", 1, 1, 0, 0)),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift noreturn plt32");

    assert_eq!(nr_out.mach_cfg.blocks.len(), 3);
    assert!(nr_out.mach_cfg.blocks[1].is_cold);
    assert!(matches!(nr_out.l1_fn.blocks[1].term, Term::Unreachable));
    assert_eq!(nr_out.callee_sites.len(), 1);
    assert_eq!(nr_out.callee_sites[0].sym_name, "abort");
    assert_eq!(nr_out.callee_sites[0].reloc_offset, 0x06);
    assert_eq!(nr_out.callee_sites[0].addend, 0);
    assert!(!nr_out.callee_sites[0].is_tail);
}

#[test]
fn lea_rip_rel_pc32_zero_and_nonzero_addend_and_gotpcrelx() {
    let cc_reg = CallConvRegistry::new();

    // 0x00: 48 8D 3D 00 00 00 00  lea rdi, [rip + 0]   [PC32 @ +0x03, addend = -4  -> sym + 0]
    // 0x07: 48 8D 35 00 00 00 00  lea rsi, [rip + 0]   [PC32 @ +0x0a, addend = +12 -> sym + 16]
    // 0x0e: 48 8D 05 00 00 00 00  lea rax, [rip + 0]   [GotPcRelX @ +0x11, addend = -4 -> sym + 0]
    // 0x15: 48 01 F8              add rax, rdi
    // 0x18: 48 01 F0              add rax, rsi
    // 0x1b: C3                    ret
    let bytes: &[u8] = &[
        0x48, 0x8D, 0x3D, 0x00, 0x00, 0x00, 0x00, // lea rdi, [rip + disp32]
        0x48, 0x8D, 0x35, 0x00, 0x00, 0x00, 0x00, // lea rsi, [rip + disp32]
        0x48, 0x8D, 0x05, 0x00, 0x00, 0x00, 0x00, // lea rax, [rip + disp32]
        0x48, 0x01, 0xF8, // add rax, rdi
        0x48, 0x01, 0xF0, // add rax, rsi
        0xC3, // ret
    ];
    let relocs = [
        RelocInfo {
            offset: 0x03,
            sym_name: "ro_table".to_string(),
            addend: -4,
            is_local_atom: true,
            kind: RelocKind::Pc32,
        },
        RelocInfo {
            offset: 0x0a,
            sym_name: "ro_table".to_string(),
            addend: 12,
            is_local_atom: true,
            kind: RelocKind::Pc32,
        },
        RelocInfo {
            offset: 0x11,
            sym_name: "relaxed_ext".to_string(),
            addend: -4,
            is_local_atom: false,
            kind: RelocKind::GotPcRelX,
        },
    ];

    let out = lift_x86_v4(
        "lea_rip_rel_cases",
        bytes,
        0,
        &relocs,
        Some(sysv_c_abi("cc_0_1", 0, 1, 0, 0)),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift lea rip-rel cases");

    let sym_addrs: Vec<(u32, i64)> = out.l1_fn.blocks[0]
        .stmts
        .iter()
        .filter_map(|s| match s.op {
            Op::Pure {
                op: CorePureOp::SymAddr { sym, addend },
                ..
            } => Some((sym, addend)),
            _ => None,
        })
        .collect();
    assert_eq!(sym_addrs, vec![(0, 0), (0, 16), (1, 0)]);
    assert_eq!(out.l1_fn.sym_table[0].name, "ro_table");
    assert_eq!(out.l1_fn.sym_table[1].name, "relaxed_ext");

    assert_eq!(out.sym_sites.len(), 3);
    assert_eq!(
        (
            out.sym_sites[0].sym,
            out.sym_sites[0].reloc_offset,
            out.sym_sites[0].addend
        ),
        (0, 0x03, 0)
    );
    assert_eq!(
        (
            out.sym_sites[1].sym,
            out.sym_sites[1].reloc_offset,
            out.sym_sites[1].addend
        ),
        (0, 0x0a, 16)
    );
    assert_eq!(
        (
            out.sym_sites[2].sym,
            out.sym_sites[2].reloc_offset,
            out.sym_sites[2].addend
        ),
        (1, 0x11, 0)
    );

    assert_eq!(out.data_ref_sites.len(), 3);
    assert_eq!(out.data_ref_sites[0].sym_addend, 0);
    assert_eq!(out.data_ref_sites[1].sym_addend, 16);
    assert_eq!(out.data_ref_sites[2].sym_addend, 0);
}

#[test]
fn mov_rip_rel_gotpcrel_and_pc32_loads_record_data_ref_sites() {
    let cc_reg = CallConvRegistry::new();

    // 0x00: 48 8B 05 00 00 00 00  mov rax, qword ptr [rip + 0] [GOTPCREL @ +0x03, addend = -4]
    // 0x07: 8B 0D 00 00 00 00     mov ecx, dword ptr [rip + 0] [PC32     @ +0x09, addend = +4 -> +8]
    // 0x0d: 48 01 C8              add rax, rcx
    // 0x10: C3                    ret
    let bytes: &[u8] = &[
        0x48, 0x8B, 0x05, 0x00, 0x00, 0x00, 0x00, // mov rax, [rip + disp32]
        0x8B, 0x0D, 0x00, 0x00, 0x00, 0x00, // mov ecx, [rip + disp32]
        0x48, 0x01, 0xC8, // add rax, rcx
        0xC3, // ret
    ];
    let relocs = [
        RelocInfo {
            offset: 0x03,
            sym_name: "ext_got_sym".to_string(),
            addend: -4,
            is_local_atom: false,
            kind: RelocKind::GotPcRel,
        },
        RelocInfo {
            offset: 0x09,
            sym_name: "ro_consts".to_string(),
            addend: 4,
            is_local_atom: true,
            kind: RelocKind::Pc32,
        },
    ];

    let out = lift_x86_v4(
        "mov_rip_rel_got_and_rodata",
        bytes,
        0,
        &relocs,
        Some(sysv_c_abi("cc_0_1", 0, 1, 0, 0)),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift mov rip-rel got and rodata");

    // Memory loads record `data_ref_sites` (not `sym_sites`) and emit `SymAddr` + `Load`.
    assert!(out.sym_sites.is_empty());
    assert_eq!(out.data_ref_sites.len(), 2);
    assert_eq!(out.data_ref_sites[0].sym_name, "ext_got_sym");
    assert_eq!(out.data_ref_sites[0].reloc_offset, 0x03);
    assert_eq!(out.data_ref_sites[0].addend, 0);
    assert_eq!(out.data_ref_sites[0].sym_addend, 0);

    assert_eq!(out.data_ref_sites[1].sym_name, "ro_consts");
    assert_eq!(out.data_ref_sites[1].reloc_offset, 0x09);
    assert_eq!(out.data_ref_sites[1].addend, 8);
    assert_eq!(out.data_ref_sites[1].sym_addend, 8);

    let stmts = &out.l1_fn.blocks[0].stmts;
    assert!(stmts.iter().any(|s| matches!(
        s.op,
        Op::Pure {
            op: CorePureOp::SymAddr { sym: 0, addend: 0 },
            ..
        }
    )));
    assert!(stmts.iter().any(|s| matches!(
        s.op,
        Op::Load {
            w: MemW::W64,
            ..
        }
    )));
    assert!(stmts.iter().any(|s| matches!(
        s.op,
        Op::Pure {
            op: CorePureOp::SymAddr { sym: 1, addend: 8 },
            ..
        }
    )));
    assert!(stmts.iter().any(|s| matches!(
        s.op,
        Op::Load {
            w: MemW::W32,
            ..
        }
    )));
}

#[test]
fn cmp_rip_rel_with_trailing_imm8_computes_exact_sym_addend() {
    let cc_reg = CallConvRegistry::new();

    // `cmp byte ptr [rip + disp32], 0x42` (`80 3D 00 00 00 00 42`):
    //   ins.off = 0, len = 7, next_off = 7, r_offset = 2 (`next_off - r_offset = 5`).
    //   ELF `R_X86_64_PC32` has `r_addend = -5` -> exact `SymAddr(sym, 0)`!
    // 0x00: 80 3D 00 00 00 00 42  cmp byte ptr [rip + 0], 0x42
    // 0x07: 0F 94 C0              sete al
    // 0x0a: 0F B6 C0              movzx eax, al
    // 0x0d: C3                    ret
    let bytes: &[u8] = &[
        0x80, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x42, // cmp byte ptr [rip + disp32], 0x42
        0x0F, 0x94, 0xC0, // sete al
        0x0F, 0xB6, 0xC0, // movzx eax, al
        0xC3, // ret
    ];
    let relocs = [RelocInfo {
        offset: 0x02,
        sym_name: "flag_byte".to_string(),
        addend: -5,
        is_local_atom: true,
        kind: RelocKind::Pc32,
    }];

    let out = lift_x86_v4(
        "cmp_rip_rel_imm8",
        bytes,
        0,
        &relocs,
        Some(sysv_c_abi("cc_0_1", 0, 1, 0, 0)),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift cmp rip-rel imm8");

    let sym_addrs: Vec<(u32, i64)> = out.l1_fn.blocks[0]
        .stmts
        .iter()
        .filter_map(|s| match s.op {
            Op::Pure {
                op: CorePureOp::SymAddr { sym, addend },
                ..
            } => Some((sym, addend)),
            _ => None,
        })
        .collect();
    assert_eq!(sym_addrs, vec![(0, 0)]);
    assert_eq!(out.data_ref_sites.len(), 1);
    assert_eq!(out.data_ref_sites[0].sym_name, "flag_byte");
    assert_eq!(out.data_ref_sites[0].reloc_offset, 0x02);
    assert_eq!(out.data_ref_sites[0].addend, 0);
    assert_eq!(out.data_ref_sites[0].sym_addend, 0);

    // Also verify `cmp qword ptr [rip + disp32], 5` (`48 83 3D 00 00 00 00 05`) with non-zero
    // target offset (`+8` -> ELF `r_addend = +3`, since `next_off - r_offset = 8 - 3 = 5`).
    let bytes64: &[u8] = &[
        0x48, 0x83, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x05, // cmp qword ptr [rip + disp32], 5
        0x0F, 0x94, 0xC0, // sete al
        0x0F, 0xB6, 0xC0, // movzx eax, al
        0xC3, // ret
    ];
    let relocs64 = [RelocInfo {
        offset: 0x03,
        sym_name: "state_struct".to_string(),
        addend: 3,
        is_local_atom: true,
        kind: RelocKind::Pc32,
    }];
    let out64 = lift_x86_v4(
        "cmp_qword_rip_rel_imm8",
        bytes64,
        0,
        &relocs64,
        Some(sysv_c_abi("cc_0_1", 0, 1, 0, 0)),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift cmp qword rip-rel imm8");

    assert!(out64.l1_fn.blocks[0].stmts.iter().any(|s| matches!(
        s.op,
        Op::Pure {
            op: CorePureOp::SymAddr { sym: 0, addend: 8 },
            ..
        }
    )));
    assert_eq!(out64.data_ref_sites[0].sym_addend, 8);
}

#[test]
fn indirect_call_and_tail_jmp_record_ind_call_sites() {
    let cc_reg = CallConvRegistry::new();

    // 0x00: FF 15 00 00 00 00  call qword ptr [rip + 0] [GOTPCREL @ +0x02, addend = -4]
    // 0x06: FF E0              jmp rax                  [indirect tail call]
    let bytes: &[u8] = &[
        0xFF, 0x15, 0x00, 0x00, 0x00, 0x00, // call [rip + disp32]
        0xFF, 0xE0, // jmp rax
    ];
    let relocs = [RelocInfo {
        offset: 0x02,
        sym_name: "got_callback".to_string(),
        addend: -4,
        is_local_atom: false,
        kind: RelocKind::GotPcRel,
    }];
    let mut sigs = X86IndirectSigs::default();
    sigs.call_ind_by_off.insert(0x00, (1, 1));
    sigs.tail_jmp_by_off.insert(0x06, 2);
    let fe = X86Frontend::new().with_indirect_sigs(sigs);

    let out = lift_x86_v4_with_frontend(
        &fe,
        "ind_call_and_tail",
        bytes,
        0,
        &relocs,
        Some(sysv_c_abi("cc_2_1", 2, 1, 0, 0)),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift indirect call and tail jmp");

    assert_eq!(out.data_ref_sites.len(), 1);
    assert_eq!(out.data_ref_sites[0].sym_name, "got_callback");
    assert_eq!(out.data_ref_sites[0].reloc_offset, 0x02);
    assert_eq!(out.data_ref_sites[0].sym_addend, 0);

    assert_eq!(out.ind_call_sites.len(), 2);
    assert_eq!(out.ind_call_sites[0].offset, 0x00);
    assert!(!out.ind_call_sites[0].is_tail);
    assert_eq!(out.ind_call_sites[1].offset, 0x06);
    assert!(out.ind_call_sites[1].is_tail);

    assert!(matches!(
        &out.l1_fn.blocks[0].term,
        Term::TailCallInd { args, .. } if args.len() == 2
    ));
}

#[test]
fn jump_table_switch_recovery_dead_offsets_and_frame_hints() {
    let cc_reg = CallConvRegistry::new();

    // 1. Jump-table `Term::Switch` recovery on `jmp rax` (`FF E0`):
    //    0x00: FF E0                    jmp rax    (switch idx = rdi, arms = [0x02, 0x08, 0x0e])
    //    0x02: B8 0A 00 00 00; C3       mov eax, 10; ret
    //    0x08: B8 14 00 00 00; C3       mov eax, 20; ret
    //    0x0e: B8 1E 00 00 00; C3       mov eax, 30; ret
    let sw_bytes: &[u8] = &[
        0xFF, 0xE0, // 0x00: jmp rax
        0xB8, 0x0A, 0x00, 0x00, 0x00, 0xC3, // 0x02: mov eax, 10; ret
        0xB8, 0x14, 0x00, 0x00, 0x00, 0xC3, // 0x08: mov eax, 20; ret
        0xB8, 0x1E, 0x00, 0x00, 0x00, 0xC3, // 0x0e: mov eax, 30; ret
    ];
    let mut jts = BTreeMap::new();
    jts.insert(
        0x00,
        X86SwitchTable {
            idx_loc: X86Loc::Rdi,
            arms: vec![0x02, 0x08, 0x0e],
        },
    );
    let sw_fe = X86Frontend::with_jump_tables(jts);
    let sw_out = lift_x86_v4_with_frontend(
        &sw_fe,
        "switch_dispatch",
        sw_bytes,
        0,
        &[],
        Some(sysv_c_abi("cc_1_1", 1, 1, 0, 0)),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift switch dispatch");

    assert_eq!(sw_out.mach_cfg.blocks.len(), 4);
    assert_eq!(sw_out.mach_cfg.blocks[0].succs, vec![1, 2, 3]);
    assert!(sw_out.ind_call_sites.is_empty());
    assert!(matches!(
        &sw_out.l1_fn.blocks[0].term,
        Term::Switch { arms, .. } if arms.len() == 3
    ));

    // 2. `dead_offsets` elision + frame chunks & per-block `BlockCert1Hint`:
    //    0x00: 55                       push rbp           (sp: -8, saved rbp @ -8)
    //    0x01: 48 89 E5                 mov rbp, rsp       (fp = -8)
    //    0x04: 53                       push rbx           (sp: -16, saved rbx @ -16)
    //    0x05: 48 83 EC 20              sub rsp, 32        (sp: -48)
    //    0x09: 48 89 7C 24 08           mov [rsp + 8], rdi (uses local [-48, -16))
    //    0x0e: 48 85 FF                 test rdi, rdi
    //    0x11: 74 0E                    jz 0x21            (cold dead panic block!)
    //    0x13: 48 8B 44 24 08           mov rax, [rsp + 8]
    //    0x18: 48 83 C4 20              add rsp, 32        (sp: -16)
    //    0x1c: 5B                       pop rbx            (sp: -8)
    //    0x1d: 5D                       pop rbp            (sp: 0)
    //    0x1e: C3                       ret
    //    0x1f: 90 90                    nop; nop           (unreachable padding, pruned!)
    //    0x21: 0F 0B                    ud2                (marked in `dead_offsets`)
    let frame_bytes: &[u8] = &[
        0x55, // 0x00: push rbp
        0x48, 0x89, 0xE5, // 0x01: mov rbp, rsp
        0x53, // 0x04: push rbx
        0x48, 0x83, 0xEC, 0x20, // 0x05: sub rsp, 32
        0x48, 0x89, 0x7C, 0x24, 0x08, // 0x09: mov [rsp + 8], rdi
        0x48, 0x85, 0xFF, // 0x0e: test rdi, rdi
        0x74, 0x0E, // 0x11: jz 0x21
        0x48, 0x8B, 0x44, 0x24, 0x08, // 0x13: mov rax, [rsp + 8]
        0x48, 0x83, 0xC4, 0x20, // 0x18: add rsp, 32
        0x5B, // 0x1c: pop rbx
        0x5D, // 0x1d: pop rbp
        0xC3, // 0x1e: ret
        0x90, 0x90, // 0x1f: unreachable padding
        0x0F, 0x0B, // 0x21: dead panic block
    ];
    let frame_fe = X86Frontend::new().with_dead_offsets(BTreeSet::from([0x21]));
    let frame_out = lift_x86_v4_with_frontend(
        &frame_fe,
        "frame_with_dead_panic",
        frame_bytes,
        0,
        &[],
        Some(sysv_c_abi("cc_1_1", 1, 1, 0, 0)),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift frame with dead panic");

    // 3 reachable blocks: 0x00 (entry), 0x13 (epilogue), 0x21 (elided dead block).
    assert_eq!(frame_out.mach_cfg.blocks.len(), 3);
    assert_eq!(frame_out.mach_cfg.blocks[2].start_off, 0x21);
    assert!(frame_out.mach_cfg.blocks[2].insns.is_empty());
    assert!(frame_out.mach_cfg.blocks[2].is_cold);
    assert!(matches!(frame_out.l1_fn.blocks[2].term, Term::Unreachable));

    // Frame layout: 48 bytes = [LocalAlloca(0, 32), Saved(rbx), Saved(rbp)].
    assert_eq!(frame_out.frame_size, 48);
    assert_eq!(
        frame_out.frame_chunks,
        vec![
            FrameChunkSpec::LocalAlloca { slot: 0, size: 32 },
            FrameChunkSpec::Saved,
            FrameChunkSpec::Saved,
        ]
    );
    assert_eq!(frame_out.l1_fn.allocas.len(), 1);
    assert_eq!(frame_out.l1_fn.allocas[0].size, 32);

    // Per-block `BlockCert1Hint`s:
    assert_eq!(frame_out.block_cert1_hints.len(), 3);
    // Entry block: sp_offset = 0, no saved spills yet, both saved slots free, not dead.
    let h0 = &frame_out.block_cert1_hints[0];
    assert_eq!(h0.sp_offset, 0);
    assert!(h0.saved_spills.is_empty());
    assert_eq!(h0.free_slots, vec![-16, -8]);
    assert_eq!(h0.ret_spilled, Some(0));
    assert!(!h0.dead);

    // Epilogue block (0x13): sp_offset = -48, both rbx (-16) and rbp (-8) spilled, no free slots.
    let h1 = &frame_out.block_cert1_hints[1];
    assert_eq!(h1.sp_offset, -48);
    assert!(h1.saved_spills.contains(&(X86Loc::Rbx.lean_name(), -16)));
    assert!(h1.saved_spills.contains(&(X86Loc::Rbp.lean_name(), -8)));
    assert!(h1.free_slots.is_empty());
    assert!(!h1.dead);

    // Dead panic block (0x21): marked dead = true with entry frame state preserved.
    let h2 = &frame_out.block_cert1_hints[2];
    assert_eq!(h2.sp_offset, -48);
    assert!(h2.dead);
}
