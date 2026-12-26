// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! End-to-end tests for Go 1.27.4 AArch64 `ABIInternal` lifting and `Arm64AtomBridge` emission
//! across real compiled Go instruction sequences (frameless leaves, closures, SP-above-entry
//! spills, Small/Medium/Large `-8(sp)` red-zone frames, automatic `morestack` / `gcWriteBarrier`
//! cold-block pruning, and interface indirect calls).

use std::collections::{BTreeMap, BTreeSet};
use vdec_arm64::{
    AbiFlavor, Arm64IndirectSigs, Arm64Loc, emit_arm64_v4_atom_bridge, go_internal_call_conv,
    go_internal_from_locs, lift_arm64_v4_atom_bridge_with_abi,
};
use vdec_core::call_conv::{CallConvRegistry, CallConvSource, InferredCallConv};
use vdec_core::emit_v4::AtomBridgeEmitConfig;
use vdec_core::ir::{CorePureOp, Op, Term};
use vdec_core::isa::{FrameChunkSpec, RelocInfo, RelocKind, V4LiftConfig};

fn words_to_bytes(words: &[u32]) -> Vec<u8> {
    let mut out = Vec::with_capacity(words.len() * 4);
    for &w in words {
        out.extend_from_slice(&w.to_le_bytes());
    }
    out
}

fn go_emit_cfg(fn_ident: &str, shards: usize) -> AtomBridgeEmitConfig {
    AtomBridgeEmitConfig {
        namespace: "Test.GoAbi".to_string(),
        fn_ident: fn_ident.to_string(),
        atom_import: "Test.GoAtoms".to_string(),
        atom_expr: format!("{fn_ident}Atom"),
        shards,
        module_prefix: format!("Test.GoAbi.{fn_ident}Shards"),
        no_tpidr: true,
        emit_with: true,
        abi_flavor: AbiFlavor::GoInternal,
        ..AtomBridgeEmitConfig::default()
    }
}

fn assert_no_undef_ops(l1_fn: &vdec_core::ir::V4Fn) {
    for blk in &l1_fn.blocks {
        for stmt in &blk.stmts {
            assert!(
                !matches!(stmt.op, Op::Undef(_)),
                "unexpected Op::Undef in block {} of `{}`: {:?}",
                blk.id,
                l1_fn.name,
                stmt
            );
        }
    }
}

#[test]
fn go_internal_call_conv_preserves_x28_x29_sp_and_clamps_to_16() {
    let cc = go_internal_call_conv("my_go_fn", 10, 3, 18, 9, true, true, true);
    assert_eq!(cc.arg_locs.len(), 10 + 16 + 3);
    assert_eq!(cc.arg_locs[9], Arm64Loc::X(9));
    assert_eq!(cc.arg_locs[10], Arm64Loc::V(0));
    assert_eq!(cc.arg_locs[25], Arm64Loc::V(15));
    assert_eq!(cc.arg_locs[26], Arm64Loc::X(28));
    assert_eq!(cc.arg_locs[27], Arm64Loc::X(26));
    assert_eq!(cc.arg_locs[28], Arm64Loc::Sp);
    assert_eq!(cc.ret_locs.len(), 3 + 9);
    assert_eq!(
        cc.preserved_locs,
        vec![Arm64Loc::X(28), Arm64Loc::X(29), Arm64Loc::Sp]
    );
    assert_eq!(cc.sret_loc, None);

    let custom = go_internal_from_locs(
        "custom_go",
        vec![Arm64Loc::X(0), Arm64Loc::X(26), Arm64Loc::X(28)],
        vec![Arm64Loc::X(0), Arm64Loc::X(1)],
    );
    assert_eq!(custom.preserved_locs, Arm64Loc::go_internal_preserved());
}

#[test]
fn go_frameless_many_args_and_closure() {
    let cc_reg = CallConvRegistry::new();

    // 1. `manyArgs(a0..a9 int64) (int64, int64, int64)`: 10 GPR args (x0..x9), 3 GPR rets (x0..x2).
    let many_args_bytes = words_to_bytes(&[
        0x8b00_0100, // 0x00: add x0, x8, x0
        0x8b01_0121, // 0x04: add x1, x9, x1
        0x8b02_0063, // 0x08: add x3, x3, x2
        0x8b03_0083, // 0x0c: add x3, x4, x3
        0x8b03_00a3, // 0x10: add x3, x5, x3
        0x8b03_00c3, // 0x14: add x3, x6, x3
        0x8b03_00e2, // 0x18: add x2, x7, x3
        0xd65f_03c0, // 0x1c: ret
    ]);
    let lifted = lift_arm64_v4_atom_bridge_with_abi(
        "manyArgs",
        &many_args_bytes,
        0,
        &[],
        Some(go_internal_call_conv(
            "manyArgs_cc",
            10,
            3,
            0,
            0,
            false,
            false,
            false,
        )),
        &cc_reg,
        None,
        BTreeMap::new(),
        64,
        BTreeSet::new(),
        Arm64IndirectSigs::default(),
        false,
        AbiFlavor::GoInternal,
        Some(true),
        &V4LiftConfig::default(),
    )
    .expect("lift manyArgs");
    assert_no_undef_ops(&lifted.l1_fn);
    assert!(!lifted.go_fp_red_zone);
    assert!(!lifted.uses_sp_above_entry);
    assert_eq!(lifted.frame_size, 0);

    let lean = emit_arm64_v4_atom_bridge(&lifted, &go_emit_cfg("manyArgs", 1))
        .single
        .expect("single-file Lean");
    assert!(lean.contains("Arm64Loc.goInternalPreserved"));
    assert!(lean.contains(".goInternal"));
    assert!(lean.contains("arm64AtomBridge_abiLowerSoundTermNoTpidrWith_goInternal"));
    assert!(!lean.contains("goFpRedZone := true"));

    // 2. `makeClosure.func1`: reads closure context via `x26`.
    let closure_bytes = words_to_bytes(&[
        0xf940_0741, // 0x00: ldr x1, [x26, #8]
        0x8b01_0000, // 0x04: add x0, x0, x1
        0xd65f_03c0, // 0x08: ret
    ]);
    let lifted_cl = lift_arm64_v4_atom_bridge_with_abi(
        "makeClosure_func1",
        &closure_bytes,
        0,
        &[],
        Some(go_internal_call_conv(
            "closure_cc",
            1,
            1,
            0,
            0,
            false,
            true,
            false,
        )),
        &cc_reg,
        None,
        BTreeMap::new(),
        64,
        BTreeSet::new(),
        Arm64IndirectSigs::default(),
        false,
        AbiFlavor::GoInternal,
        Some(true),
        &V4LiftConfig::default(),
    )
    .expect("lift makeClosure.func1");
    assert_no_undef_ops(&lifted_cl.l1_fn);
    assert!(!lifted_cl.go_fp_red_zone);
    assert!(!lifted_cl.uses_sp_above_entry);
    let lean_cl = emit_arm64_v4_atom_bridge(&lifted_cl, &go_emit_cfg("makeClosure_func1", 1))
        .single
        .expect("single-file Lean");
    assert!(lean_cl.contains("argLocs := [Arm64Loc.x0, Arm64Loc.x26]"));
    assert!(lean_cl.contains("Arm64Loc.goInternalPreserved"));
}

#[test]
fn go_frameless_sp_above_entry_sum_slice_and_str_prefix_eq() {
    let cc_reg = CallConvRegistry::new();

    // 1. `sumSlice(s []int64) int64`: frameless loop that spills `x0` to `[sp, #8]` (`ea_off = +8`).
    let sum_slice_bytes = words_to_bytes(&[
        0xf900_07e0, // 0x00: str x0, [sp, #8]
        0xaa1f_03e2, // 0x04: mov x2, xzr
        0xaa1f_03e3, // 0x08: mov x3, xzr
        0x1400_0004, // 0x0c: b +0x10 (0x1c)
        0xf863_7804, // 0x10: ldr x4, [x0, x3, lsl #3]
        0x8b04_0042, // 0x14: add x2, x2, x4
        0x9100_0463, // 0x18: add x3, x3, #1
        0xeb03_003f, // 0x1c: cmp x1, x3
        0x54ff_ff8c, // 0x20: b.gt -0x10 (0x10)
        0xaa02_03e0, // 0x24: mov x0, x2
        0xd65f_03c0, // 0x28: ret
    ]);
    let lifted_sum = lift_arm64_v4_atom_bridge_with_abi(
        "sumSlice",
        &sum_slice_bytes,
        0,
        &[],
        Some(go_internal_call_conv(
            "sumSlice_cc",
            3,
            1,
            0,
            0,
            false,
            false,
            false,
        )),
        &cc_reg,
        None,
        BTreeMap::new(),
        64,
        BTreeSet::new(),
        Arm64IndirectSigs::default(),
        false,
        AbiFlavor::GoInternal,
        Some(true),
        &V4LiftConfig::default(),
    )
    .expect("lift sumSlice");
    assert_no_undef_ops(&lifted_sum.l1_fn);
    assert!(!lifted_sum.go_fp_red_zone);
    assert!(lifted_sum.uses_sp_above_entry);
    assert_eq!(lifted_sum.frame_size, 0);
    assert!(
        lifted_sum.l1_fn.blocks[0].stmts.iter().any(|s| matches!(
            s.op,
            Op::Pure {
                op: CorePureOp::AllocaAddr { slot: 0, off: 8 },
                ..
            }
        )),
        "expected `str x0, [sp, #8]` to lower to `AllocaAddr {{ slot: 0, off: 8 }}`"
    );

    let lean_sum = emit_arm64_v4_atom_bridge(&lifted_sum, &go_emit_cfg("sumSlice", 1))
        .single
        .expect("single-file Lean");
    assert!(lean_sum.contains("arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp_goInternal"));
    assert!(lean_sum.contains("FrameChunksAbLayoutAt"));
    assert!(lean_sum.contains("Arm64Loc.goInternalPreserved"));

    // 2. `strPrefixEq(a, b string) bool`: frameless loop spilling `x0` to `[sp, #8]` and `x2` to `[sp, #24]`.
    let str_prefix_bytes = words_to_bytes(&[
        0xf900_07e0, // 0x00: str x0, [sp, #8]
        0xf900_0fe2, // 0x04: str x2, [sp, #24]
        0xeb01_007f, // 0x08: cmp x3, x1
        0x5400_006c, // 0x0c: b.gt +0x0c (0x18)
        0xaa1f_03e1, // 0x10: mov x1, xzr
        0x1400_0004, // 0x14: b +0x10 (0x24)
        0xaa1f_03e0, // 0x18: mov x0, xzr
        0xd65f_03c0, // 0x1c: ret
        0x9100_0421, // 0x20: add x1, x1, #1
        0xeb01_007f, // 0x24: cmp x3, x1
        0x5400_00ed, // 0x28: b.le +0x1c (0x44)
        0x3861_6804, // 0x2c: ldrb w4, [x0, x1]
        0x3861_6845, // 0x30: ldrb w5, [x2, x1]
        0x6b05_009f, // 0x34: cmp w4, w5
        0x54ff_ff40, // 0x38: b.eq -0x18 (0x20)
        0xaa1f_03e0, // 0x3c: mov x0, xzr
        0xd65f_03c0, // 0x40: ret
        0xb240_03e0, // 0x44: orr x0, xzr, #1
        0xd65f_03c0, // 0x48: ret
    ]);
    let lifted_str = lift_arm64_v4_atom_bridge_with_abi(
        "strPrefixEq",
        &str_prefix_bytes,
        0,
        &[],
        Some(go_internal_call_conv(
            "strPrefixEq_cc",
            4,
            1,
            0,
            0,
            false,
            false,
            false,
        )),
        &cc_reg,
        None,
        BTreeMap::new(),
        64,
        BTreeSet::new(),
        Arm64IndirectSigs::default(),
        false,
        AbiFlavor::GoInternal,
        Some(true),
        &V4LiftConfig::default(),
    )
    .expect("lift strPrefixEq");
    assert_no_undef_ops(&lifted_str.l1_fn);
    assert!(!lifted_str.go_fp_red_zone);
    assert!(lifted_str.uses_sp_above_entry);
    assert_eq!(lifted_str.frame_size, 0);
}

#[test]
fn go_small_frame_fib_auto_prunes_morestack_and_handles_sp_above_entry() {
    let cc_reg = CallConvRegistry::new();
    let fib_bytes = words_to_bytes(&[
        0xf940_0b90, // 0x00: ldr x16, [x28, #16]
        0xeb30_63ff, // 0x04: cmp sp, x16
        0x5400_02a9, // 0x08: b.ls +0x54 (0x5c)
        0xf81e_0ffe, // 0x0c: str x30, [sp, #-32]!
        0xf81f_83fd, // 0x10: stur x29, [sp, #-8]
        0xd100_23fd, // 0x14: sub x29, sp, #8
        0xf100_041f, // 0x18: cmp x0, #1
        0x5400_008c, // 0x1c: b.gt +0x10 (0x2c)
        0xf85f_83fd, // 0x20: ldur x29, [sp, #-8]
        0xf842_07fe, // 0x24: ldr x30, [sp], #32
        0xd65f_03c0, // 0x28: ret
        0xf900_17e0, // 0x2c: str x0, [sp, #40]   (ea_off = +8)
        0xd100_0400, // 0x30: sub x0, x0, #1
        0x97ff_fff3, // 0x34: bl 0x00 (self-call)
        0xf900_0be0, // 0x38: str x0, [sp, #16]   (ea_off = -16)
        0xf940_17e1, // 0x3c: ldr x1, [sp, #40]   (ea_off = +8)
        0xd100_0820, // 0x40: sub x0, x1, #2
        0x97ff_ffef, // 0x44: bl 0x00 (self-call)
        0xf940_0be1, // 0x48: ldr x1, [sp, #16]   (ea_off = -16)
        0x8b00_0020, // 0x4c: add x0, x1, x0
        0xf85f_83fd, // 0x50: ldur x29, [sp, #-8]
        0xf842_07fe, // 0x54: ldr x30, [sp], #32
        0xd65f_03c0, // 0x58: ret
        0xf900_07e0, // 0x5c: str x0, [sp, #8]    (morestack cold block)
        0xaa1e_03e3, // 0x60: mov x3, x30
        0x97ff_f027, // 0x64: bl runtime.morestack_noctxt.abi0
        0xf940_07e0, // 0x68: ldr x0, [sp, #8]
        0x17ff_ffe5, // 0x6c: b 0x00
    ]);
    let relocs = vec![RelocInfo {
        offset: 0x64,
        sym_name: "runtime.morestack_noctxt.abi0".to_string(),
        addend: 0,
        is_local_atom: false,
        kind: RelocKind::CallOrJump,
    }];
    let lifted = lift_arm64_v4_atom_bridge_with_abi(
        "fib",
        &fib_bytes,
        0,
        &relocs,
        Some(go_internal_call_conv(
            "fib_cc", 1, 1, 0, 0, true, false, false,
        )),
        &cc_reg,
        None,
        BTreeMap::new(),
        64,
        BTreeSet::new(), // ZERO manual dead_offsets!
        Arm64IndirectSigs::default(),
        false,
        AbiFlavor::GoInternal,
        Some(true),
        &V4LiftConfig::default(),
    )
    .expect("lift fib");
    assert_no_undef_ops(&lifted.l1_fn);
    assert!(lifted.go_fp_red_zone);
    assert!(lifted.uses_sp_above_entry);
    assert_eq!(lifted.frame_size, 32);
    assert_eq!(
        lifted.frame_chunks,
        vec![
            FrameChunkSpec::Saved,
            FrameChunkSpec::Saved,
            FrameChunkSpec::LocalAlloca { slot: 0, size: 16 },
        ]
    );

    // Verify morestack block at 0x5c was automatically pruned to `dead = true`, `Term::Unreachable`.
    let ms_idx = lifted
        .mach_cfg
        .blocks
        .iter()
        .position(|b| b.start_off == 0x5c)
        .expect("morestack block at 0x5c");
    assert!(lifted.block_cert1_hints[ms_idx].dead);
    assert_eq!(lifted.l1_fn.blocks[ms_idx].term, Term::Unreachable);
    // Entry block 0 must have zero back-edge predecessors.
    assert!(
        lifted.cfg_graph.succs.iter().all(|s| !s.contains(&0)),
        "morestack retry branch must not create a back-edge into entry block 0"
    );
    // No `morestack` callee should remain in `callee_sites`.
    assert!(
        lifted
            .callee_sites
            .iter()
            .all(|c| !c.sym_name.contains("morestack"))
    );

    let lean = emit_arm64_v4_atom_bridge(&lifted, &go_emit_cfg("fib", 1))
        .single
        .expect("single-file Lean");
    assert!(lean.contains("goFpRedZone := true"));
    assert!(lean.contains("checkArm64AtomGo"));
    assert!(lean.contains("Arm64Loc.goInternalPreserved"));
    assert!(lean.contains("Arm64GoAbiLowerSoundTermNoTpidr onExit"));
    assert!(lean.contains("Arm64GoAbiLowerSoundTermNoTpidrWith onExit"));
    assert!(lean.contains("Arm64GoAbiLowerSoundTermNoTpidrWithAtSp onExit"));
    assert!(lean.contains("GoAbiCallOk onExit"));
    assert!(lean.contains("V4CallSpec.toAbiSpec calleeCc"));
    assert!(lean.contains("V4CallSpec.toAbiSpecAtSp calleeCc"));
    assert!(lean.contains("arm64AtomBridge_goLowerSoundTermNoTpidrWith_liveVeneers"));
    assert!(lean.contains("arm64AtomBridge_goLowerSoundTermNoTpidrAtSp_liveVeneers"));
    assert!(lean.contains("GoFrameChunksAbLayoutAt"));
    assert!(
        !lean.contains("Arm64AbiLowerSoundTerm"),
        "go_fp_red_zone=true must emit Arm64GoAbiLowerSoundTerm* carriers, not Arm64AbiLowerSoundTerm*"
    );
    assert!(
        !lean.contains("hTailTop"),
        "go_fp_red_zone=true must use hGoTailZero, not hTailTop"
    );

    // Also verify L2 `.of_refines` + Tpidr emission for Design A Go red-zone carriers.
    let mut l2_cfg = go_emit_cfg("fib", 1);
    l2_cfg.emit_l2 = true;
    let lean_l2 = emit_arm64_v4_atom_bridge(&lifted, &l2_cfg)
        .single
        .expect("single-file L2 Lean");
    assert!(lean_l2.contains("Arm64GoAbiLowerSoundTermNoTpidr.of_refines"));
    assert!(lean_l2.contains("Arm64GoAbiLowerSoundTermNoTpidrWith.of_refines"));
    assert!(lean_l2.contains("Arm64GoAbiLowerSoundTermNoTpidrWithAtSp.of_refines"));

    let mut tpidr_cfg = go_emit_cfg("fib", 1);
    tpidr_cfg.no_tpidr = false;
    tpidr_cfg.emit_l2 = true;
    let lean_tpidr = emit_arm64_v4_atom_bridge(&lifted, &tpidr_cfg)
        .single
        .expect("single-file Tpidr Lean");
    assert!(lean_tpidr.contains("Arm64GoAbiLowerSoundTermTpidr onExit"));
    assert!(lean_tpidr.contains("Arm64GoAbiLowerSoundTermTpidrWith onExit"));
    assert!(lean_tpidr.contains("Arm64GoAbiLowerSoundTermTpidr.of_refines"));
    assert!(lean_tpidr.contains("Arm64GoAbiLowerSoundTermTpidrWith.of_refines"));
}

#[test]
fn go_set_next_auto_prunes_write_barrier_and_morestack() {
    let cc_reg = CallConvRegistry::new();
    let set_next_bytes = words_to_bytes(&[
        0xf940_0b90, // 0x00: ldr x16, [x28, #16]
        0xeb30_63ff, // 0x04: cmp sp, x16
        0x5400_01e9, // 0x08: b.ls +0x3c (0x44)
        0xf81f_0ffe, // 0x0c: str x30, [sp, #-16]!
        0xf81f_83fd, // 0x10: stur x29, [sp, #-8]
        0xd100_23fd, // 0x14: sub x29, sp, #8
        0x3980_001b, // 0x18: ldrsb x27, [x0]
        0xb000_06bb, // 0x1c: adrp x27, runtime.writeBarrier
        0xb94d_6362, // 0x20: ldr w2, [x27, #3424]
        0x3400_0082, // 0x24: cbz w2, +0x10 (0x34)
        0xf940_0402, // 0x28: ldr x2, [x0, #8]        (gcWriteBarrier2 slow path)
        0x97ff_f79d, // 0x2c: bl runtime.gcWriteBarrier2
        0xa900_0b21, // 0x30: stp x1, x2, [x25]
        0xf900_0401, // 0x34: str x1, [x0, #8]
        0xf85f_83fd, // 0x38: ldur x29, [sp, #-8]
        0xf841_07fe, // 0x3c: ldr x30, [sp], #16
        0xd65f_03c0, // 0x40: ret
        0xa900_87e0, // 0x44: stp x0, x1, [sp, #8]    (morestack cold block)
        0xaa1e_03e3, // 0x48: mov x3, x30
        0x97ff_f011, // 0x4c: bl runtime.morestack_noctxt.abi0
        0xa940_87e0, // 0x50: ldp x0, x1, [sp, #8]
        0x17ff_ffeb, // 0x54: b 0x00
    ]);
    let relocs = vec![
        RelocInfo {
            offset: 0x1c,
            sym_name: "runtime.writeBarrier".to_string(),
            addend: 0,
            is_local_atom: false,
            kind: RelocKind::PageHi,
        },
        RelocInfo {
            offset: 0x20,
            sym_name: "runtime.writeBarrier".to_string(),
            addend: 0,
            is_local_atom: false,
            kind: RelocKind::PageLoMem,
        },
        RelocInfo {
            offset: 0x2c,
            sym_name: "runtime.gcWriteBarrier2".to_string(),
            addend: 0,
            is_local_atom: false,
            kind: RelocKind::CallOrJump,
        },
        RelocInfo {
            offset: 0x4c,
            sym_name: "runtime.morestack_noctxt.abi0".to_string(),
            addend: 0,
            is_local_atom: false,
            kind: RelocKind::CallOrJump,
        },
    ];
    let lifted = lift_arm64_v4_atom_bridge_with_abi(
        "setNext",
        &set_next_bytes,
        0,
        &relocs,
        Some(go_internal_call_conv(
            "setNext_cc",
            2,
            0,
            0,
            0,
            true,
            false,
            false,
        )),
        &cc_reg,
        None,
        BTreeMap::new(),
        64,
        BTreeSet::new(), // ZERO manual dead_offsets!
        Arm64IndirectSigs::default(),
        false,
        AbiFlavor::GoInternal,
        Some(true),
        &V4LiftConfig::default(),
    )
    .expect("lift setNext");
    assert_no_undef_ops(&lifted.l1_fn);
    assert!(lifted.go_fp_red_zone);
    assert_eq!(lifted.frame_size, 16);
    let lean_set_next = emit_arm64_v4_atom_bridge(&lifted, &go_emit_cfg("setNext", 1))
        .single
        .expect("single-file Lean");
    assert!(lean_set_next.contains("chunks := [.saved, .saved]"));
    assert!(lean_set_next.contains("goFpRedZone := true"));
    assert!(lean_set_next.contains("checkArm64AtomGo"));
    assert!(
        lifted.callee_sites.is_empty(),
        "both gcWriteBarrier2 and morestack must be pruned"
    );
    let wb_idx = lifted
        .mach_cfg
        .blocks
        .iter()
        .position(|b| b.start_off == 0x28)
        .expect("write barrier block at 0x28");
    let ms_idx = lifted
        .mach_cfg
        .blocks
        .iter()
        .position(|b| b.start_off == 0x44)
        .expect("morestack block at 0x44");
    assert!(lifted.block_cert1_hints[wb_idx].dead);
    assert_eq!(lifted.l1_fn.blocks[wb_idx].term, Term::Unreachable);
    assert!(lifted.block_cert1_hints[ms_idx].dead);
    assert_eq!(lifted.l1_fn.blocks[ms_idx].term, Term::Unreachable);

    // With `go_wb_cold = Some(false)`, `gcWriteBarrier2` stays live while `morestack` is still pruned.
    let mut wb_cc_reg = CallConvRegistry::new();
    wb_cc_reg.register(
        "runtime.gcWriteBarrier2",
        InferredCallConv {
            cc: go_internal_from_locs(
                "gcwb2_cc",
                vec![Arm64Loc::X(0), Arm64Loc::X(1), Arm64Loc::X(2)],
                vec![Arm64Loc::X(25), Arm64Loc::X(0), Arm64Loc::X(1), Arm64Loc::X(2)],
            ),
            source: CallConvSource::Explicit,
            is_noreturn: false,
        },
    );
    let lifted_wb_live = lift_arm64_v4_atom_bridge_with_abi(
        "setNext_wb_live",
        &set_next_bytes,
        0,
        &relocs,
        Some(go_internal_call_conv(
            "setNext_cc",
            2,
            0,
            0,
            0,
            true,
            false,
            false,
        )),
        &wb_cc_reg,
        None,
        BTreeMap::new(),
        64,
        BTreeSet::new(),
        Arm64IndirectSigs::default(),
        false,
        AbiFlavor::GoInternal,
        Some(false),
        &V4LiftConfig::default(),
    )
    .expect("lift setNext with go_wb_cold=false");
    let wb_idx_live = lifted_wb_live
        .mach_cfg
        .blocks
        .iter()
        .position(|b| b.start_off == 0x28)
        .expect("write barrier block");
    assert!(!lifted_wb_live.block_cert1_hints[wb_idx_live].dead);
    let ms_idx_live = lifted_wb_live
        .mach_cfg
        .blocks
        .iter()
        .position(|b| b.start_off == 0x44)
        .expect("morestack block");
    assert!(lifted_wb_live.block_cert1_hints[ms_idx_live].dead);
}

#[test]
fn go_call_iface_indirect_call_and_go_flavor() {
    let cc_reg = CallConvRegistry::new();
    let call_iface_bytes = words_to_bytes(&[
        0xf940_0b90, // 0x00: ldr x16, [x28, #16]
        0xeb30_63ff, // 0x04: cmp sp, x16
        0x5400_01a9, // 0x08: b.ls +0x34 (0x3c)
        0xf81e_0ffe, // 0x0c: str x30, [sp, #-32]!
        0xf81f_83fd, // 0x10: stur x29, [sp, #-8]
        0xd100_23fd, // 0x14: sub x29, sp, #8
        0xf900_17e0, // 0x18: str x0, [sp, #40]
        0xf900_1be1, // 0x1c: str x1, [sp, #48]
        0xf940_0c03, // 0x20: ldr x3, [x0, #24]
        0xaa01_03e0, // 0x24: mov x0, x1
        0xaa02_03e1, // 0x28: mov x1, x2
        0xd63f_0060, // 0x2c: blr x3
        0xf85f_83fd, // 0x30: ldur x29, [sp, #-8]
        0xf842_07fe, // 0x34: ldr x30, [sp], #32
        0xd65f_03c0, // 0x38: ret
        0xa900_87e0, // 0x3c: stp x0, x1, [sp, #8]    (morestack)
        0xf900_0fe2, // 0x40: str x2, [sp, #24]
        0xaa1e_03e3, // 0x44: mov x3, x30
        0x97ff_efe2, // 0x48: bl runtime.morestack_noctxt.abi0
        0xa940_87e0, // 0x4c: ldp x0, x1, [sp, #8]
        0xf940_0fe2, // 0x50: ldr x2, [sp, #24]
        0x17ff_ffeb, // 0x54: b 0x00
    ]);
    let relocs = vec![RelocInfo {
        offset: 0x48,
        sym_name: "runtime.morestack_noctxt.abi0".to_string(),
        addend: 0,
        is_local_atom: false,
        kind: RelocKind::CallOrJump,
    }];
    let mut ind_sigs = Arm64IndirectSigs::default();
    ind_sigs.blr_by_off.insert(0x2c, (2, 1));
    let lifted = lift_arm64_v4_atom_bridge_with_abi(
        "callIface",
        &call_iface_bytes,
        0,
        &relocs,
        Some(go_internal_call_conv(
            "callIface_cc",
            3,
            1,
            0,
            0,
            true,
            false,
            false,
        )),
        &cc_reg,
        None,
        BTreeMap::new(),
        64,
        BTreeSet::new(),
        ind_sigs,
        false,
        AbiFlavor::GoInternal,
        Some(true),
        &V4LiftConfig::default(),
    )
    .expect("lift callIface");
    assert_no_undef_ops(&lifted.l1_fn);
    assert!(lifted.go_fp_red_zone);
    assert!(lifted.uses_sp_above_entry);
    assert_eq!(lifted.frame_size, 32);
    assert_eq!(lifted.ind_call_sites.len(), 1);

    let lean = emit_arm64_v4_atom_bridge(&lifted, &go_emit_cfg("callIface", 1))
        .single
        .expect("single-file Lean");
    assert!(lean.contains("goFpRedZone := true"));
    assert!(lean.contains("flavor := .goInternal"));
    assert!(lean.contains("checkArm64AtomGo"));
    assert!(lean.contains("Arm64GoAbiLowerSoundTermNoTpidrWithAtSp onExit"));
    assert!(lean.contains("GoAbiCallOk onExit targetPc ctx (V4CallSpec.toAbiSpec calleeCc indStack spec)"));
    assert!(lean.contains("V4CallSpec.toAbiSpecAtSp calleeCc indStack"));
    assert!(lean.contains("(fun _ _ _ h => nomatch h)"));
    assert!(lean.contains("(fun _ _ _ _ _ _ h => nomatch h)"));
    assert!(!lean.contains("hTailTop"));
}

#[test]
fn go_medium_and_large_frames_lift_and_emit_single_and_sharded() {
    let mut cc_reg = CallConvRegistry::new();
    cc_reg.register(
        "main.usePtr",
        InferredCallConv {
            cc: go_internal_call_conv("usePtr_cc", 1, 1, 0, 0, false, false, false),
            source: CallConvSource::Explicit,
            is_noreturn: false,
        },
    );

    // 1. `medFrame`: 352-byte medium Go frame (`SUB x20, sp, #352; STP x29, x30, [x20, #-8]; MOV sp, x20; SUB x29, sp, #8`).
    let med_frame_bytes = words_to_bytes(&[
        0xf940_0b90, // 0x00: ldr x16, [x28, #16]
        0xd103_83f1, // 0x04: sub x17, sp, #224
        0xeb10_023f, // 0x08: cmp x17, x16
        0x5400_0349, // 0x0c: b.ls +0x68 (0x74)
        0xd105_83f4, // 0x10: sub x20, sp, #352
        0xa93f_fa9d, // 0x14: stp x29, x30, [x20, #-8]
        0x9100_029f, // 0x18: mov sp, x20
        0xd100_23fd, // 0x1c: sub x29, sp, #8
        0x9100_43e1, // 0x20: add x1, sp, #16
        0xd280_00a2, // 0x24: mov x2, #5
        0xa881_7c3f, // 0x28: stp xzr, xzr, [x1], #16
        0xa881_7c3f, // 0x2c: stp xzr, xzr, [x1], #16
        0xa881_7c3f, // 0x30: stp xzr, xzr, [x1], #16
        0xa881_7c3f, // 0x34: stp xzr, xzr, [x1], #16
        0xd100_0442, // 0x38: sub x2, x2, #1
        0xb5ff_ff62, // 0x3c: cbnz x2, -0x14 (0x28)
        0xf900_0be0, // 0x40: str x0, [sp, #16]
        0x9100_0401, // 0x44: add x1, x0, #1
        0xf900_a7e1, // 0x48: str x1, [sp, #328]
        0x9100_43e0, // 0x4c: add x0, sp, #16
        0x97ff_ffe8, // 0x50: bl main.usePtr
        0xf900_abe0, // 0x54: str x0, [sp, #336]
        0x9105_23e0, // 0x58: add x0, sp, #328
        0x97ff_ffe5, // 0x5c: bl main.usePtr
        0xf940_abe1, // 0x60: ldr x1, [sp, #336]
        0x8b00_0020, // 0x64: add x0, x1, x0
        0xa97f_fbfd, // 0x68: ldp x29, x30, [sp, #-8]
        0x9105_83ff, // 0x6c: add sp, sp, #352
        0xd65f_03c0, // 0x70: ret
        0xf900_07e0, // 0x74: str x0, [sp, #8]        (morestack)
        0xaa1e_03e3, // 0x78: mov x3, x30
        0x97ff_f041, // 0x7c: bl runtime.morestack_noctxt.abi0
        0xf940_07e0, // 0x80: ldr x0, [sp, #8]
        0x17ff_ffdf, // 0x84: b 0x00
    ]);
    let med_relocs = vec![
        RelocInfo {
            offset: 0x50,
            sym_name: "main.usePtr".to_string(),
            addend: 0,
            is_local_atom: true,
            kind: RelocKind::CallOrJump,
        },
        RelocInfo {
            offset: 0x5c,
            sym_name: "main.usePtr".to_string(),
            addend: 0,
            is_local_atom: true,
            kind: RelocKind::CallOrJump,
        },
        RelocInfo {
            offset: 0x7c,
            sym_name: "runtime.morestack_noctxt.abi0".to_string(),
            addend: 0,
            is_local_atom: false,
            kind: RelocKind::CallOrJump,
        },
    ];
    let lifted_med = lift_arm64_v4_atom_bridge_with_abi(
        "medFrame",
        &med_frame_bytes,
        0,
        &med_relocs,
        Some(go_internal_call_conv(
            "medFrame_cc",
            1,
            1,
            0,
            0,
            true,
            false,
            false,
        )),
        &cc_reg,
        None,
        BTreeMap::new(),
        64,
        BTreeSet::new(),
        Arm64IndirectSigs::default(),
        false,
        AbiFlavor::GoInternal,
        Some(true),
        &V4LiftConfig::default(),
    )
    .expect("lift medFrame");
    assert_no_undef_ops(&lifted_med.l1_fn);
    assert!(lifted_med.go_fp_red_zone);
    assert_eq!(lifted_med.frame_size, 352);
    assert_eq!(
        lifted_med.frame_chunks,
        vec![
            FrameChunkSpec::Saved,
            FrameChunkSpec::Saved,
            FrameChunkSpec::LocalAlloca { slot: 0, size: 336 },
        ]
    );
    let ms_med = lifted_med
        .mach_cfg
        .blocks
        .iter()
        .position(|b| b.start_off == 0x74)
        .expect("morestack block at 0x74");
    assert!(lifted_med.block_cert1_hints[ms_med].dead);
    assert_eq!(lifted_med.l1_fn.blocks[ms_med].term, Term::Unreachable);

    let lean_med = emit_arm64_v4_atom_bridge(&lifted_med, &go_emit_cfg("medFrame", 1))
        .single
        .expect("single-file Lean");
    assert!(lean_med.contains("goFpRedZone := true"));
    assert!(lean_med.contains("checkArm64AtomGo"));
    assert!(lean_med.contains("arm64AtomBridge_goLowerSoundTermNoTpidrWith_liveVeneers"));

    // 2. `largeFrameReal`: 4192-byte large Go frame (`MOVZ x27, #4192; SUB x20, sp, x27; STP x29, x30, [x20, #-8]; MOV sp, x20; SUB x29, sp, #8` + `SUBS x17, sp, #4064`).
    let large_frame_bytes = words_to_bytes(&[
        0xf940_0b90, // 0x00: ldr x16, [x28, #16]
        0xf13f_83f1, // 0x04: subs x17, sp, #4064
        0x5400_03e3, // 0x08: b.cc +0x7c (0x84)
        0xeb10_023f, // 0x0c: cmp x17, x16
        0x5400_03a9, // 0x10: b.ls +0x74 (0x84)
        0xd282_0c1b, // 0x14: movz x27, #4192
        0xcb3b_63f4, // 0x18: sub x20, sp, x27
        0xa93f_fa9d, // 0x1c: stp x29, x30, [x20, #-8]
        0x9100_029f, // 0x20: mov sp, x20
        0xd100_23fd, // 0x24: sub x29, sp, #8
        0x9100_43e1, // 0x28: add x1, sp, #16
        0xd280_0822, // 0x2c: mov x2, #65
        0xa881_7c3f, // 0x30: stp xzr, xzr, [x1], #16
        0xa881_7c3f, // 0x34: stp xzr, xzr, [x1], #16
        0xa881_7c3f, // 0x38: stp xzr, xzr, [x1], #16
        0xa881_7c3f, // 0x3c: stp xzr, xzr, [x1], #16
        0xd100_0442, // 0x40: sub x2, x2, #1
        0xb5ff_ff62, // 0x44: cbnz x2, -0x14 (0x30)
        0xf900_0be0, // 0x48: str x0, [sp, #16]
        0x9100_0401, // 0x4c: add x1, x0, #1
        0xf908_27e1, // 0x50: str x1, [sp, #4168]
        0x9100_43e0, // 0x54: add x0, sp, #16
        0x97ff_ffc2, // 0x58: bl main.usePtr
        0xf908_2be0, // 0x5c: str x0, [sp, #4176]
        0x9140_07e0, // 0x60: add x0, sp, #1, lsl #12
        0x9101_2000, // 0x64: add x0, x0, #72
        0x97ff_ffbe, // 0x68: bl main.usePtr
        0xf948_2be1, // 0x6c: ldr x1, [sp, #4176]
        0x8b00_0020, // 0x70: add x0, x1, x0
        0xa97f_fbfd, // 0x74: ldp x29, x30, [sp, #-8]
        0xd282_0c1b, // 0x78: movz x27, #4192
        0x8b3b_63ff, // 0x7c: add sp, sp, x27
        0xd65f_03c0, // 0x80: ret
        0xf900_07e0, // 0x84: str x0, [sp, #8]        (morestack)
        0xaa1e_03e3, // 0x88: mov x3, x30
        0x97ff_f019, // 0x8c: bl runtime.morestack_noctxt.abi0
        0xf940_07e0, // 0x90: ldr x0, [sp, #8]
        0x17ff_ffdb, // 0x94: b 0x00
    ]);
    let large_relocs = vec![
        RelocInfo {
            offset: 0x58,
            sym_name: "main.usePtr".to_string(),
            addend: 0,
            is_local_atom: true,
            kind: RelocKind::CallOrJump,
        },
        RelocInfo {
            offset: 0x68,
            sym_name: "main.usePtr".to_string(),
            addend: 0,
            is_local_atom: true,
            kind: RelocKind::CallOrJump,
        },
        RelocInfo {
            offset: 0x8c,
            sym_name: "runtime.morestack_noctxt.abi0".to_string(),
            addend: 0,
            is_local_atom: false,
            kind: RelocKind::CallOrJump,
        },
    ];
    let lifted_large = lift_arm64_v4_atom_bridge_with_abi(
        "largeFrameReal",
        &large_frame_bytes,
        0,
        &large_relocs,
        Some(go_internal_call_conv(
            "largeFrameReal_cc",
            1,
            1,
            0,
            0,
            true,
            false,
            false,
        )),
        &cc_reg,
        None,
        BTreeMap::new(),
        64,
        BTreeSet::new(),
        Arm64IndirectSigs::default(),
        false,
        AbiFlavor::GoInternal,
        Some(true),
        &V4LiftConfig::default(),
    )
    .expect("lift largeFrameReal");
    assert_no_undef_ops(&lifted_large.l1_fn);
    assert!(lifted_large.go_fp_red_zone);
    assert_eq!(lifted_large.frame_size, 4192);
    assert_eq!(
        lifted_large.frame_chunks,
        vec![
            FrameChunkSpec::Saved,
            FrameChunkSpec::Saved,
            FrameChunkSpec::LocalAlloca {
                slot: 0,
                size: 4176
            },
        ]
    );
    let ms_large = lifted_large
        .mach_cfg
        .blocks
        .iter()
        .position(|b| b.start_off == 0x84)
        .expect("morestack block at 0x84");
    assert!(lifted_large.block_cert1_hints[ms_large].dead);
    assert_eq!(lifted_large.l1_fn.blocks[ms_large].term, Term::Unreachable);

    // Verify sharded Go Cert-1 emission too!
    let sharded = emit_arm64_v4_atom_bridge(&lifted_large, &go_emit_cfg("largeFrameReal", 2))
        .sharded
        .expect("sharded Lean bundle");
    assert!(sharded.meta.contains("goFpRedZone := true"));
    assert!(sharded.shards[0].contains("checkArm64AtomGoBlocksSlice"));
    assert!(sharded.top.contains("checkArm64AtomGoHeaderFor"));
    assert!(sharded.top.contains("checkArm64AtomGoBlocksSlice_append"));
    assert!(
        sharded
            .top
            .contains("checkArm64AtomGo_of_headerFor_and_blocksAux")
    );
    assert!(
        sharded
            .top
            .contains("arm64AtomBridge_goLowerSoundTermNoTpidrWith_liveVeneers")
    );
}
