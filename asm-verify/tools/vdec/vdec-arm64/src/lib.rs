// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` Thin ARM64 (AArch64) frontend crate (`vdec-arm64`) built on [`vdec_core`].
//!
//! Owns the bit-exact AArch64 decoder ([`decode`]), exploded-flag location model ([`loc`]),
//! data-driven AAPCS64 / outline-atomic / `.S` calling conventions ([`call_conv`]),
//! `FEAT_DIT`-tagged pure `Arm64Raw` island table ([`raw_islands`]), and the
//! [`frontend::Arm64Frontend`] implementation of [`vdec_core::isa::IsaFrontend`].

pub mod call_conv;
pub mod decode;
pub mod frontend;
pub mod loc;
pub mod raw_islands;

pub use call_conv::{
    aapcs64_call_conv, aapcs64_default, aapcs64_from_locs, go_internal_call_conv,
    go_internal_from_locs, outline_atomic_call_conv, scan_multi_sp_prologue,
};
pub use frontend::{
    Arm64CfgAnalysis, Arm64Frontend, Arm64IndirectSigs, Arm64SwitchTable, Arm64V4Insn,
    decode_v4_word,
};
pub use loc::Arm64Loc;
pub use raw_islands::{Arm64RawId, arm64_raw_island_table, classify_arm64_raw_word};
pub use vdec_core::call_conv::AbiFlavor;
pub use vdec_core::emit_v4::Arm64CpuProfileReq;

use anyhow::Result;
use std::collections::{BTreeMap, BTreeSet};
use vdec_core::call_conv::{CallConv, CallConvRegistry};
use vdec_core::emit_v4::{
    AtomBridgeEmitConfig, AtomBridgeEmitted, V4EmitConfig, V4EmittedCerts, emit_arm64_atom_bridge,
    emit_v4_certs,
};
use vdec_core::isa::{RelocInfo, V4LiftConfig, V4LiftOutput, lift_with_frontend};
use vdec_core::leak::LeakModel;
use vdec_core::passes::RodataLookup;

/// Construct a [`V4EmitConfig`] pre-populated for the landed `ProofLib.Arm64.V4` backend
/// (`arm64V4Arch`, `Arm64Loc`, `arm64RawTable`, `BitVec 32`, `PrologueShape.isValidArm64`).
pub fn arm64_v4_emit_config(
    namespace: impl Into<String>,
    fn_ident: impl Into<String>,
    leak_model: LeakModel,
    cert1_shards: usize,
    cert1_module_prefix: impl Into<String>,
) -> V4EmitConfig {
    V4EmitConfig {
        namespace: namespace.into(),
        fn_ident: fn_ident.into(),
        arch_module: "ProofLib.Arm64.V4".to_string(),
        arch_namespace: "ProofLib.Arm64.V4".to_string(),
        arch_instance: "arm64V4Arch".to_string(),
        prop_type: "AtomSep.SepProp".to_string(),
        loc_type: "Arm64Loc".to_string(),
        loc_prefix: "Arm64Loc.".to_string(),
        raw_table_expr: "arm64RawTable".to_string(),
        insn_type: "BitVec 32".to_string(),
        prologue_validator: Some("PrologueShape.isValidArm64".to_string()),
        cert1_shards,
        leak_model,
        cert1_module_prefix: cert1_module_prefix.into(),
        wf_from_shards: false,
        emit_arm64_cert1: true,
    }
}

/// Lift raw little-endian AArch64 machine bytes through the full V4 pipeline (`L0 -> L1 -> L2 + Origins`),
/// with optional recovered dense jump-table metadata and synthetic straight-line block splitting.
#[allow(clippy::too_many_arguments)]
pub fn lift_arm64_v4_with_options(
    fn_name: &str,
    bytes: &[u8],
    entry_off: u64,
    relocs: &[RelocInfo],
    entry_cc: Option<CallConv<Arm64Loc>>,
    cc_registry: &CallConvRegistry<Arm64Loc>,
    rodata: Option<&dyn RodataLookup>,
    jump_tables: BTreeMap<u64, Arm64SwitchTable>,
    max_block_insns: usize,
    config: &V4LiftConfig,
) -> Result<V4LiftOutput<Arm64V4Insn, Arm64Loc>> {
    let frontend = Arm64Frontend::with_jump_tables(jump_tables)
        .with_max_block_insns(max_block_insns);
    lift_with_frontend(
        &frontend,
        fn_name,
        bytes,
        entry_off,
        relocs,
        entry_cc,
        cc_registry,
        rodata,
        config,
    )
}

/// Lift raw little-endian AArch64 machine bytes through the full V4 pipeline (`L0 -> L1 -> L2 + Origins`),
/// with optional recovered dense jump-table metadata for `Term::Switch` dispatch.
#[allow(clippy::too_many_arguments)]
pub fn lift_arm64_v4_with_jump_tables(
    fn_name: &str,
    bytes: &[u8],
    entry_off: u64,
    relocs: &[RelocInfo],
    entry_cc: Option<CallConv<Arm64Loc>>,
    cc_registry: &CallConvRegistry<Arm64Loc>,
    rodata: Option<&dyn RodataLookup>,
    jump_tables: BTreeMap<u64, Arm64SwitchTable>,
    config: &V4LiftConfig,
) -> Result<V4LiftOutput<Arm64V4Insn, Arm64Loc>> {
    lift_arm64_v4_with_options(
        fn_name,
        bytes,
        entry_off,
        relocs,
        entry_cc,
        cc_registry,
        rodata,
        jump_tables,
        0,
        config,
    )
}

/// Lift raw little-endian AArch64 machine bytes through the full V4 pipeline (`L0 -> L1 -> L2 + Origins`).
#[allow(clippy::too_many_arguments)]
pub fn lift_arm64_v4(
    fn_name: &str,
    bytes: &[u8],
    entry_off: u64,
    relocs: &[RelocInfo],
    entry_cc: Option<CallConv<Arm64Loc>>,
    cc_registry: &CallConvRegistry<Arm64Loc>,
    rodata: Option<&dyn RodataLookup>,
    config: &V4LiftConfig,
) -> Result<V4LiftOutput<Arm64V4Insn, Arm64Loc>> {
    lift_arm64_v4_with_jump_tables(
        fn_name,
        bytes,
        entry_off,
        relocs,
        entry_cc,
        cc_registry,
        rodata,
        BTreeMap::new(),
        config,
    )
}

/// Lift raw little-endian AArch64 machine bytes in placement-generic `Arm64AtomBridge` mode
/// with explicit [`AbiFlavor`], Go write-barrier cold-block toggle, indirect call overrides,
/// and optional `.jump26` `tailAllocCallees` `SymId` splitting.
#[allow(clippy::too_many_arguments)]
pub fn lift_arm64_v4_atom_bridge_with_abi(
    fn_name: &str,
    bytes: &[u8],
    entry_off: u64,
    relocs: &[RelocInfo],
    entry_cc: Option<CallConv<Arm64Loc>>,
    cc_registry: &CallConvRegistry<Arm64Loc>,
    rodata: Option<&dyn RodataLookup>,
    jump_tables: BTreeMap<u64, Arm64SwitchTable>,
    max_block_insns: usize,
    dead_offsets: BTreeSet<u64>,
    indirect_sigs: Arm64IndirectSigs,
    tail_alloc_callees: bool,
    abi_flavor: AbiFlavor,
    go_wb_cold: Option<bool>,
    config: &V4LiftConfig,
) -> Result<V4LiftOutput<Arm64V4Insn, Arm64Loc>> {
    let mut frontend = Arm64Frontend::with_jump_tables(jump_tables)
        .with_max_block_insns(max_block_insns)
        .with_atom_bridge(true)
        .with_dead_offsets(dead_offsets)
        .with_indirect_sigs(indirect_sigs)
        .with_tail_alloc_callees(tail_alloc_callees)
        .with_abi_flavor(abi_flavor);
    if let Some(wb_cold) = go_wb_cold {
        frontend = frontend.with_go_wb_cold(wb_cold);
    }
    lift_with_frontend(
        &frontend,
        fn_name,
        bytes,
        entry_off,
        relocs,
        entry_cc,
        cc_registry,
        rodata,
        config,
    )
}

/// Lift raw little-endian AArch64 machine bytes in placement-generic `Arm64AtomBridge` mode
/// with optional per-offset/default indirect call (`BLR`/`BR`) arity overrides and optional
/// `.jump26` `tailAllocCallees` `SymId` splitting.
#[allow(clippy::too_many_arguments)]
pub fn lift_arm64_v4_atom_bridge_with_options(
    fn_name: &str,
    bytes: &[u8],
    entry_off: u64,
    relocs: &[RelocInfo],
    entry_cc: Option<CallConv<Arm64Loc>>,
    cc_registry: &CallConvRegistry<Arm64Loc>,
    rodata: Option<&dyn RodataLookup>,
    jump_tables: BTreeMap<u64, Arm64SwitchTable>,
    max_block_insns: usize,
    dead_offsets: BTreeSet<u64>,
    indirect_sigs: Arm64IndirectSigs,
    tail_alloc_callees: bool,
    config: &V4LiftConfig,
) -> Result<V4LiftOutput<Arm64V4Insn, Arm64Loc>> {
    lift_arm64_v4_atom_bridge_with_abi(
        fn_name,
        bytes,
        entry_off,
        relocs,
        entry_cc,
        cc_registry,
        rodata,
        jump_tables,
        max_block_insns,
        dead_offsets,
        indirect_sigs,
        tail_alloc_callees,
        AbiFlavor::Sysv,
        None,
        config,
    )
}

/// Lift raw little-endian AArch64 machine bytes in placement-generic `Arm64AtomBridge` mode
/// with optional per-offset/default indirect call (`BLR`/`BR`) arity overrides.
#[allow(clippy::too_many_arguments)]
pub fn lift_arm64_v4_atom_bridge_with_indirect_sigs(
    fn_name: &str,
    bytes: &[u8],
    entry_off: u64,
    relocs: &[RelocInfo],
    entry_cc: Option<CallConv<Arm64Loc>>,
    cc_registry: &CallConvRegistry<Arm64Loc>,
    rodata: Option<&dyn RodataLookup>,
    jump_tables: BTreeMap<u64, Arm64SwitchTable>,
    max_block_insns: usize,
    dead_offsets: BTreeSet<u64>,
    indirect_sigs: Arm64IndirectSigs,
    config: &V4LiftConfig,
) -> Result<V4LiftOutput<Arm64V4Insn, Arm64Loc>> {
    lift_arm64_v4_atom_bridge_with_options(
        fn_name,
        bytes,
        entry_off,
        relocs,
        entry_cc,
        cc_registry,
        rodata,
        jump_tables,
        max_block_insns,
        dead_offsets,
        indirect_sigs,
        false,
        config,
    )
}

/// Lift raw little-endian AArch64 machine bytes in placement-generic `Arm64AtomBridge` mode
/// (reachability-only CFG discovery, dead-block elision, single-slot `allocaAddr 0` normalization,
/// `ADRP+ADD` zero-addend `SymAddr`, and AAPCS64 `FnSpecAt` call-surviving register kills).
#[allow(clippy::too_many_arguments)]
pub fn lift_arm64_v4_atom_bridge(
    fn_name: &str,
    bytes: &[u8],
    entry_off: u64,
    relocs: &[RelocInfo],
    entry_cc: Option<CallConv<Arm64Loc>>,
    cc_registry: &CallConvRegistry<Arm64Loc>,
    rodata: Option<&dyn RodataLookup>,
    jump_tables: BTreeMap<u64, Arm64SwitchTable>,
    max_block_insns: usize,
    dead_offsets: BTreeSet<u64>,
    config: &V4LiftConfig,
) -> Result<V4LiftOutput<Arm64V4Insn, Arm64Loc>> {
    lift_arm64_v4_atom_bridge_with_indirect_sigs(
        fn_name,
        bytes,
        entry_off,
        relocs,
        entry_cc,
        cc_registry,
        rodata,
        jump_tables,
        max_block_insns,
        dead_offsets,
        Arm64IndirectSigs::default(),
        config,
    )
}

/// Emit frozen-contract V4 Cert 1 (`L0+L1` sharded) and Cert 2 (`L2` composed + origin hints)
/// Lean 4 modules for an AArch64 function.
pub fn emit_arm64_v4_certs(
    out: &V4LiftOutput<Arm64V4Insn, Arm64Loc>,
    emit_cfg: &V4EmitConfig,
) -> V4EmittedCerts {
    emit_v4_certs(out, emit_cfg)
}

/// Construct an [`AtomBridgeEmitConfig`] pre-populated for placement-generic
/// `ProofLib.Arm64.V4.Arm64AtomBridge` emission (`checkArm64Atom` + optional L2 `raiseFn`,
/// `NoTpidr`, and `With` / `FrameChunksAbLayout` theorems).
pub fn arm64_v4_atom_bridge_emit_config(
    namespace: impl Into<String>,
    fn_ident: impl Into<String>,
    atom_import: impl Into<String>,
    atom_expr: impl Into<String>,
    shards: usize,
    module_prefix: impl Into<String>,
) -> AtomBridgeEmitConfig {
    AtomBridgeEmitConfig {
        namespace: namespace.into(),
        fn_ident: fn_ident.into(),
        atom_import: atom_import.into(),
        atom_expr: atom_expr.into(),
        shards: shards.max(1),
        module_prefix: module_prefix.into(),
        ..AtomBridgeEmitConfig::default()
    }
}

/// Infer optional AArch64 ISA feature requirements (`Arm64CpuProfileReq`) for a single 32-bit
/// instruction word, matching `ProofLib.Arm64.BV.EvalPure.instrSupportedBy`.
pub fn infer_arm64_word_req_cpu(w: u32) -> Arm64CpuProfileReq {
    let mut req = Arm64CpuProfileReq::default();

    // `FEAT_AES`: AESE / AESD / AESMC / AESIMC (`01001110:00101000:010010..011110:Rn:Rd`)
    if (w & 0xffff_0c00) == 0x4e28_0800 {
        let op = (w >> 12) & 0xf;
        if (4..=7).contains(&op) {
            req.aes = true;
            return req;
        }
    }
    // `FEAT_PMULL` (64-bit `PMULL` / `PMULL2`: `0:Q:001110:11:1:Rm:111000:Rn:Rd`, implies `aes`)
    if (w & 0xbfe0_fc00) == 0x0ee0_e000 {
        req.aes = true;
        req.pmull = true;
        return req;
    }
    // `cryptoSha2Reg`: `01011110:00101000:0:opcode:10:Rn:Rd`
    if (w & 0xfffe_0c00) == 0x5e28_0800 {
        let opcode = (w >> 12) & 0x1f;
        if opcode == 0 || opcode == 1 {
            req.sha1 = true;
        } else if opcode == 2 {
            req.sha256 = true;
        }
        return req;
    }
    // `cryptoSha3Reg`: `01011110:000:Rm:0:opcode:00:Rn:Rd`
    if (w & 0xffe0_8c00) == 0x5e00_0000 {
        let opcode = (w >> 12) & 0x7;
        if opcode <= 3 {
            req.sha1 = true;
        } else if opcode <= 6 {
            req.sha256 = true;
        }
        return req;
    }
    // `cryptoSha512Reg2`: `SHA512SU0` (`11001110:11000000:100000:Rn:Rd`, implies `sha256`)
    if (w & 0xffff_fc00) == 0xcec0_8000 {
        req.sha256 = true;
        req.sha512 = true;
        return req;
    }
    // `cryptoSha512Reg3`: `11001110:011:Rm:1:000:opcode:Rn:Rd` (`opcode=3` is `RAX1` -> `sha3`)
    if (w & 0xffe0_f000) == 0xce60_8000 {
        let opcode = (w >> 10) & 0x3;
        if opcode == 3 {
            req.sha3 = true;
        } else {
            req.sha256 = true;
            req.sha512 = true;
        }
        return req;
    }
    // `cryptoSha3FourReg` (`EOR3`/`BCAX`: `11001110:00:op:Rm:0:Ra:Rn:Rd`) and `cryptoXar` (`XAR`)
    if (w & 0xff40_8000) == 0xce00_0000 || (w & 0xffe0_0000) == 0xce80_0000 {
        req.sha3 = true;
        return req;
    }
    // `FEAT_CRC32`: `CRC32{B,H,W,X}` / `CRC32C{B,H,W,X}` (`sf:00:11010110:Rm:010:c:sz:Rn:Rd`)
    if (w & 0x7fe0_e000) == 0x1ac0_4000 {
        let sf = (w >> 31) & 1;
        let sz = (w >> 10) & 3;
        if (sf == 0 && sz <= 2) || (sf == 1 && sz == 3) {
            req.crc32 = true;
            return req;
        }
    }
    // `FEAT_RDM`: `SQRDMLAH` / `SQRDMLSH` (three-same & indexed vector/scalar forms)
    if ((w & 0xbf20_f400) == 0x2e00_8400 || (w & 0xbf00_d000) == 0x2f00_d000)
        && (((w >> 22) & 3) == 1 || ((w >> 22) & 3) == 2)
    {
        req.rdm = true;
        return req;
    }
    // `FEAT_DotProd`: `SDOT` / `UDOT` (vector three-same `0:Q:U:01110:10:0:Rm:100101:Rn:Rd`
    // and indexed `0:Q:U:01111:10:L:M:Rm:1110:H:0:Rn:Rd`)
    if (w & 0x9fe0_fc00) == 0x0e80_9400 || (w & 0x9fc0_f400) == 0x0f80_e000 {
        req.dotprod = true;
        return req;
    }
    // `FEAT_LSE` (`CAS`, `CASP`, `LD<op>`, `ST<op>`, `SWP`) and `FEAT_LRCPC` (`LDAPR`)
    if (w & 0x3fa0_7c00) == 0x08a0_7c00 || (w & 0xbfa0_7c00) == 0x0820_7c00 {
        req.lse = true;
        return req;
    }
    if (w & 0x3f20_0c00) == 0x3820_0000 {
        let opc = (w >> 12) & 7;
        let a = (w >> 23) & 1;
        let r = (w >> 22) & 1;
        let rs = (w >> 16) & 0x1f;
        if (w & 0x3f20_8c00) == 0x3820_0000 && opc == 4 && a == 1 && r == 0 && rs == 31 {
            req.lrcpc = true;
        } else {
            req.lse = true;
        }
        return req;
    }
    // `FEAT_LRCPC2`: `LDAPUR*` / `STLUR*` (`sz:011001:0:opc:0:imm9:00:Rn:Rt`, implies `lrcpc`)
    if (w & 0x3fc0_0c00) == 0x1900_0000 {
        req.lrcpc = true;
        req.lrcpc2 = true;
        return req;
    }
    // `FEAT_DIT`: `MSR DIT, #imm` (`0xd503405f` mask `0xffff_f0ff`) or `MRS/MSR DIT` (`sysreg = 0x5a15`)
    if (w & 0xffff_f0ff) == 0xd503_405f || (w & 0xffdf_ffe0) == 0xd51b_42a0 {
        req.dit = true;
        return req;
    }

    req
}

/// Infer the minimal optional AArch64 `CpuProfile` requirements across all live blocks of a
/// lifted `Arm64AtomBridge` function.
pub fn infer_arm64_req_cpu(out: &V4LiftOutput<Arm64V4Insn, Arm64Loc>) -> Arm64CpuProfileReq {
    let mut req = Arm64CpuProfileReq::default();
    for (blk, hint) in out.mach_cfg.blocks.iter().zip(out.block_cert1_hints.iter()) {
        if hint.dead {
            continue;
        }
        for insn in &blk.insns {
            match insn {
                Arm64V4Insn::RawIsland { raw_id, .. } => match *raw_id {
                    0 | 1 | 2 | 3 => req.aes = true,
                    4 => {
                        req.aes = true;
                        req.pmull = true;
                    }
                    5 => req.sha256 = true,
                    _ => req.merge(infer_arm64_word_req_cpu(insn.word())),
                },
                Arm64V4Insn::Leaf { instr, word, .. } => {
                    match instr {
                        decode::Instr::SimdPmull { is64: true, .. } => {
                            req.aes = true;
                            req.pmull = true;
                        }
                        decode::Instr::Cas { .. } | decode::Instr::AtomicRmw { .. } => {
                            req.lse = true;
                        }
                        decode::Instr::Ldapr { .. } => {
                            req.lrcpc = true;
                        }
                        _ => req.merge(infer_arm64_word_req_cpu(*word)),
                    }
                }
                _ => req.merge(infer_arm64_word_req_cpu(insn.word())),
            }
        }
    }
    req
}

/// Emit placement-generic `ProofLib.Arm64.V4.Arm64AtomBridge` Lean 4 module(s) for an AArch64 atom.
pub fn emit_arm64_v4_atom_bridge(
    out: &V4LiftOutput<Arm64V4Insn, Arm64Loc>,
    emit_cfg: &AtomBridgeEmitConfig,
) -> AtomBridgeEmitted {
    let inferred = infer_arm64_req_cpu(out);
    if inferred.is_baseline() {
        emit_arm64_atom_bridge(out, emit_cfg)
    } else {
        let mut effective = emit_cfg.clone();
        effective.req_cpu.merge(inferred);
        emit_arm64_atom_bridge(out, &effective)
    }
}
