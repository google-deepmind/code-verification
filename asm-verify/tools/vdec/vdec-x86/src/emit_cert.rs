// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` Placement-generic Lean 4 certificate emitter targeting
//! `ProofLib.X86.Lowering.Cert` (`X86AtomCert`, `checkX86AtomCert`, `checkX86AtomCertShard`,
//! `x86LowerCert_of_check`, and `x86LowerCert_of_shards`).
//!
//! Accepts either:
//! - Extracted `X86.ObjLink.CodeAtom` modules (`*Atoms.lean` + optional companion `*Atoms.bin`), or
//! - `EM_X86_64` relocatable `.o` object files / linked ELF executables.
//!
//! For each selected function, lifts via [`crate::lift_x86_v4_with_frontend`] to construct the
//! decoded `MachCFG`, computes placement-generic `X86FrameState` per block, minimal valid
//! `blkParamLocs` (respecting `SymLocs.paramLocsValid` and the `rsp`/`df`/callee-saved ghost tail),
//! exact `X86CalleeSite` / `X86DataRefSite` relocation descriptors, and kernel-checkable L1 op
//! streams aligned 1-to-1 with `ProofLib.X86.Lowering.Cert.stepNormalInsn?`.

use crate::call_conv::sysv_c_abi;
use crate::decode::{
    AluOp, BitTestOp, CondCode, DecodedX86Insn, MemAddr, MulDivOp, OpSize, Operand, Reg64, Reg8,
    RmOperand, Scale, SegReg, ShiftCount, ShiftOp, SignExtOp, SseBitwiseOp, SseMoveKind,
    SsePackedIntOp, UnaryOp, VexBlendImmOp, VexBroadcastOp, VexPermOp, VexWidth, X86Instr, XmmReg,
    XmmRm, decode_x86_stream,
};
use crate::emit_cert_reloc::{
    Disp32ExtInfo, Disp32ExtOp, alu_op_to_rmw_lean, parse_abs32s_mov_mem_imm,
    parse_call_ind_disp32, parse_disp32_ext, parse_jmp_ind_table_pfx, raw_ret_tys_lean,
    sse_bit_raw_name, sse_packed_raw_name, sse_shift_raw_name, sse_shuffle_raw_name,
    vex_blend_raw_name, vex_broadcast_raw_name,
};
use crate::frontend::{X86Frontend, X86SwitchTable};
use crate::loc::X86Loc;
use anyhow::{Context, Result, anyhow, bail};
use object::elf;
use object::{
    Architecture, File, Object, ObjectSection, ObjectSymbol, RelocationFlags, RelocationTarget,
    SymbolKind,
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use vdec_core::call_conv::{CallConv, CallConvRegistry};
use vdec_core::ir::{BlockId, CallConvId, SymId, Ty, VarId, W};
use vdec_core::isa::{IsaFrontend, MachBlock, MachCfg, RelocInfo, RelocKind};
use vdec_core::leak::LeakModel;
use vdec_core::sharding::{
    auto_max_rec_depth_for_fn_ops, fold_forall2_zipidx_shards, partition_blocks_balanced,
};

const APACHE_LEAN_HEADER: &str = "\
/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the \"Apache 2.0\"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an \"AS IS\" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/
";

/// Leakage model mode for emitted `X86AtomCert` theorems.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum X86CertLeakMode {
    Erased,
    Traced,
    Both,
}

impl X86CertLeakMode {
    pub const fn lift_leak_model(self) -> LeakModel {
        match self {
            X86CertLeakMode::Erased => LeakModel::Erased,
            X86CertLeakMode::Traced | X86CertLeakMode::Both => LeakModel::Traced,
        }
    }

    pub const fn raise_lean_lm(self) -> &'static str {
        match self {
            X86CertLeakMode::Erased => ".erased",
            X86CertLeakMode::Traced | X86CertLeakMode::Both => ".traced",
        }
    }
}

/// Calling convention registered in `ProofLib.X86.Lowering.x86CertCallConvTable`
/// (`0..7` in `ProofLib.X86.V4.x86CallConvTable`, `8..11` extended in `Cert.lean`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum X86CertCc {
    /// `ccSysv6` (`0`): `rdi, rsi, rdx, rcx, r8, r9` → `rax`.
    Sysv6,
    /// `ccSysvSret` (`1`): `rdi` (sret) + `rsi..r9` → `rax`.
    SysvSret,
    /// `ccSysv2` (`2`): `rdi, rsi` → `rax`.
    Sysv2,
    /// `ccSysvVec1` (`3`): `rdi` → `xmm0`.
    SysvVec1,
    /// `ccRmwFlags` (`4`): `rdi, rax` → `rax, cf, of, zf, sf, pf`.
    RmwFlags,
    /// `ccFlagTriState` (`5`): `rdi, rcx, cf` → `cf, of, zf`.
    FlagTriState,
    /// `ccDiv128` (`6`): `rdx, rax, rcx` → `rax, rdx`.
    Div128,
    /// `ccRepMovsq` (`7`): `rdi, rsi, rcx` → `rax`.
    RepMovsq,
    /// `ccSysvFloat1` (`8`): `rdi, xmm0` → `rax`.
    SysvFloat1,
    /// `ccSysvFloat1Ret2` (`9`): `rdi, xmm0` → `rax, rdx`.
    SysvFloat1Ret2,
    /// `ccSysv6Ret2` (`10`): `rdi, rsi, rdx, rcx, r8, r9` → `rax, rdx`.
    Sysv6Ret2,
    /// `ccSysv6Xmm2` (`11`): `rdi, rsi, rdx, rcx, r8, r9, xmm0, xmm1` → `rax, rdx`.
    Sysv6Xmm2,
}

impl X86CertCc {
    pub fn parse(s: &str) -> Result<Self> {
        match s {
            "sysv6" | "ccSysv6" | "0" => Ok(X86CertCc::Sysv6),
            "sysv-sret" | "sysv_sret" | "ccSysvSret" | "1" => Ok(X86CertCc::SysvSret),
            "sysv2" | "ccSysv2" | "2" => Ok(X86CertCc::Sysv2),
            "sysv-vec1" | "sysv_vec1" | "ccSysvVec1" | "3" => Ok(X86CertCc::SysvVec1),
            "rmw-flags" | "ccRmwFlags" | "4" => Ok(X86CertCc::RmwFlags),
            "flag-tristate" | "ccFlagTriState" | "5" => Ok(X86CertCc::FlagTriState),
            "div128" | "ccDiv128" | "6" => Ok(X86CertCc::Div128),
            "rep-movsq" | "ccRepMovsq" | "7" => Ok(X86CertCc::RepMovsq),
            "sysv-float1" | "sysv_float1" | "ccSysvFloat1" | "8" => Ok(X86CertCc::SysvFloat1),
            "sysv-float1-ret2" | "sysv_float1_ret2" | "ccSysvFloat1Ret2" | "9" => {
                Ok(X86CertCc::SysvFloat1Ret2)
            }
            "sysv6-ret2" | "sysv6_ret2" | "ccSysv6Ret2" | "10" => Ok(X86CertCc::Sysv6Ret2),
            "sysv6-xmm2" | "sysv6_xmm2" | "ccSysv6Xmm2" | "11" => Ok(X86CertCc::Sysv6Xmm2),
            _ => bail!(
                "unknown calling convention `{s}` (expected one of: sysv6, sysv2, sysv-sret, sysv-vec1, rmw-flags, flag-tristate, div128, rep-movsq, sysv-float1, sysv-float1-ret2, sysv6-ret2, sysv6-xmm2)"
            ),
        }
    }

    pub const fn id(self) -> CallConvId {
        match self {
            X86CertCc::Sysv6 => 0,
            X86CertCc::SysvSret => 1,
            X86CertCc::Sysv2 => 2,
            X86CertCc::SysvVec1 => 3,
            X86CertCc::RmwFlags => 4,
            X86CertCc::FlagTriState => 5,
            X86CertCc::Div128 => 6,
            X86CertCc::RepMovsq => 7,
            X86CertCc::SysvFloat1 => 8,
            X86CertCc::SysvFloat1Ret2 => 9,
            X86CertCc::Sysv6Ret2 => 10,
            X86CertCc::Sysv6Xmm2 => 11,
        }
    }

    pub const fn lean_id_name(self) -> &'static str {
        match self {
            X86CertCc::Sysv6 => "ccSysv6",
            X86CertCc::SysvSret => "ccSysvSret",
            X86CertCc::Sysv2 => "ccSysv2",
            X86CertCc::SysvVec1 => "ccSysvVec1",
            X86CertCc::RmwFlags => "ccRmwFlags",
            X86CertCc::FlagTriState => "ccFlagTriState",
            X86CertCc::Div128 => "ccDiv128",
            X86CertCc::RepMovsq => "ccRepMovsq",
            X86CertCc::SysvFloat1 => "ccSysvFloat1",
            X86CertCc::SysvFloat1Ret2 => "ccSysvFloat1Ret2",
            X86CertCc::Sysv6Ret2 => "ccSysv6Ret2",
            X86CertCc::Sysv6Xmm2 => "ccSysv6Xmm2",
        }
    }

    /// Exact `CallConv X86Loc` Lean term definitionally equal to `x86CertCallConvs[self.id()]`.
    pub const fn lean_cc_expr(self) -> &'static str {
        match self {
            X86CertCc::Sysv6 | X86CertCc::SysvSret => {
                "mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9] [.gpr .rax] (List.replicate 6 (.int .w64)) [.int .w64]"
            }
            X86CertCc::Sysv2 => {
                "mkX86Cc [.gpr .rdi, .gpr .rsi] [.gpr .rax] [.int .w64, .int .w64] [.int .w64]"
            }
            X86CertCc::SysvVec1 => "mkX86Cc [.gpr .rdi] [.xmm .xmm0] [.int .w64] [.v128]",
            X86CertCc::RmwFlags => {
                "mkX86Cc [.gpr .rdi, .gpr .rax] [.gpr .rax, .flag .cf, .flag .of, .flag .zf, .flag .sf, .flag .pf] [.int .w64, .int .w64] [.int .w32, .bool, .bool, .bool, .bool, .bool]"
            }
            X86CertCc::FlagTriState => {
                "mkX86Cc [.gpr .rdi, .gpr .rcx, .flag .cf] [.flag .cf, .flag .of, .flag .zf] [.int .w64, .int .w64, .bool] [.bool, .bool, .bool]"
            }
            X86CertCc::Div128 => {
                "mkX86Cc [.gpr .rdx, .gpr .rax, .gpr .rcx] [.gpr .rax, .gpr .rdx] [.int .w64, .int .w64, .int .w64] [.int .w64, .int .w64]"
            }
            X86CertCc::RepMovsq => {
                "mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rcx] [.gpr .rax] [.int .w64, .int .w64, .int .w64] [.int .w64]"
            }
            X86CertCc::SysvFloat1 => {
                "mkX86Cc [.gpr .rdi, .xmm .xmm0] [.gpr .rax] [.int .w64, .v128] [.int .w64]"
            }
            X86CertCc::SysvFloat1Ret2 => {
                "mkX86Cc [.gpr .rdi, .xmm .xmm0] [.gpr .rax, .gpr .rdx] [.int .w64, .v128] [.int .w64, .int .w64]"
            }
            X86CertCc::Sysv6Ret2 => {
                "mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9] [.gpr .rax, .gpr .rdx] (List.replicate 6 (.int .w64)) [.int .w64, .int .w64]"
            }
            X86CertCc::Sysv6Xmm2 => {
                "mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9, .xmm .xmm0, .xmm .xmm1] [.gpr .rax, .gpr .rdx] [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .v128, .v128] [.int .w64, .int .w64]"
            }
        }
    }

    pub fn arg_locs(self) -> Vec<X86Loc> {
        match self {
            X86CertCc::Sysv6 | X86CertCc::SysvSret | X86CertCc::Sysv6Ret2 => vec![
                X86Loc::Rdi,
                X86Loc::Rsi,
                X86Loc::Rdx,
                X86Loc::Rcx,
                X86Loc::R8,
                X86Loc::R9,
            ],
            X86CertCc::Sysv2 => vec![X86Loc::Rdi, X86Loc::Rsi],
            X86CertCc::SysvVec1 => vec![X86Loc::Rdi],
            X86CertCc::RmwFlags => vec![X86Loc::Rdi, X86Loc::Rax],
            X86CertCc::FlagTriState => vec![X86Loc::Rdi, X86Loc::Rcx, X86Loc::Cf],
            X86CertCc::Div128 => vec![X86Loc::Rdx, X86Loc::Rax, X86Loc::Rcx],
            X86CertCc::RepMovsq => vec![X86Loc::Rdi, X86Loc::Rsi, X86Loc::Rcx],
            X86CertCc::SysvFloat1 | X86CertCc::SysvFloat1Ret2 => {
                vec![X86Loc::Rdi, X86Loc::Xmm0]
            }
            X86CertCc::Sysv6Xmm2 => vec![
                X86Loc::Rdi,
                X86Loc::Rsi,
                X86Loc::Rdx,
                X86Loc::Rcx,
                X86Loc::R8,
                X86Loc::R9,
                X86Loc::Xmm0,
                X86Loc::Xmm1,
            ],
        }
    }

    pub fn ret_locs(self) -> Vec<X86Loc> {
        match self {
            X86CertCc::Sysv6
            | X86CertCc::SysvSret
            | X86CertCc::Sysv2
            | X86CertCc::RepMovsq
            | X86CertCc::SysvFloat1 => {
                vec![X86Loc::Rax]
            }
            X86CertCc::SysvVec1 => vec![X86Loc::Xmm0],
            X86CertCc::RmwFlags => vec![
                X86Loc::Rax,
                X86Loc::Cf,
                X86Loc::Of,
                X86Loc::Zf,
                X86Loc::Sf,
                X86Loc::Pf,
            ],
            X86CertCc::FlagTriState => vec![X86Loc::Cf, X86Loc::Of, X86Loc::Zf],
            X86CertCc::Div128
            | X86CertCc::SysvFloat1Ret2
            | X86CertCc::Sysv6Ret2
            | X86CertCc::Sysv6Xmm2 => vec![X86Loc::Rax, X86Loc::Rdx],
        }
    }

    pub fn to_vdec_call_conv(self) -> CallConv<X86Loc> {
        match self {
            X86CertCc::Sysv6 => sysv_c_abi("sysv6", 6, 1, 0, 0),
            X86CertCc::SysvSret => sysv_c_abi("sysv_sret", 6, 1, 0, 0),
            X86CertCc::Sysv2 => sysv_c_abi("sysv2", 2, 1, 0, 0),
            X86CertCc::SysvVec1 => sysv_c_abi("sysv_vec1", 1, 0, 0, 1),
            X86CertCc::SysvFloat1 => sysv_c_abi("sysv_float1", 1, 1, 1, 0),
            X86CertCc::SysvFloat1Ret2 => sysv_c_abi("sysv_float1_ret2", 1, 2, 1, 0),
            X86CertCc::Sysv6Ret2 => sysv_c_abi("sysv6_ret2", 6, 2, 0, 0),
            X86CertCc::Sysv6Xmm2 => sysv_c_abi("sysv6_xmm2", 6, 2, 2, 0),
            _ => CallConv {
                name: self.lean_id_name().to_string(),
                arg_locs: self.arg_locs(),
                ret_locs: self.ret_locs(),
                preserved_locs: X86Loc::sysv_preserved(),
                sret_loc: None,
            },
        }
    }
}

/// Exact `X86.Obj.RelocKind` constructor matching `X86/Trusted/Object/Reloc.lean`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum X86RelocKindLean {
    Abs64,
    Pc32,
    Plt32,
    Abs32,
    Abs32s,
    Tpoff32,
    Dtpoff64,
    Tlsgd,
    Tlsld,
    Dtpoff32,
    GotPcRel,
    GotPcRelX,
    RexGotPcRelX,
}

impl X86RelocKindLean {
    pub fn from_lean_ctor(s: &str) -> Result<Self> {
        let trimmed = s.trim();
        let tail = trimmed.rsplit('.').next().unwrap_or(trimmed);
        match tail {
            "abs64" => Ok(Self::Abs64),
            "pc32" => Ok(Self::Pc32),
            "plt32" => Ok(Self::Plt32),
            "abs32" => Ok(Self::Abs32),
            "abs32s" => Ok(Self::Abs32s),
            "tpoff32" => Ok(Self::Tpoff32),
            "dtpoff64" => Ok(Self::Dtpoff64),
            "tlsgd" => Ok(Self::Tlsgd),
            "tlsld" => Ok(Self::Tlsld),
            "dtpoff32" => Ok(Self::Dtpoff32),
            "gotpcrel" => Ok(Self::GotPcRel),
            "gotpcrelx" => Ok(Self::GotPcRelX),
            "rexGotpcrelx" => Ok(Self::RexGotPcRelX),
            other => bail!("unsupported X86.Obj.RelocKind constructor `.{other}`"),
        }
    }

    pub fn from_elf_r_type(r_type: u32) -> Option<Self> {
        match elf::RelocationType(r_type) {
            elf::R_X86_64_64 => Some(Self::Abs64),
            elf::R_X86_64_PC32 => Some(Self::Pc32),
            elf::R_X86_64_PLT32 => Some(Self::Plt32),
            elf::R_X86_64_32 => Some(Self::Abs32),
            elf::R_X86_64_32S => Some(Self::Abs32s),
            elf::R_X86_64_TPOFF32 => Some(Self::Tpoff32),
            elf::R_X86_64_DTPOFF64 => Some(Self::Dtpoff64),
            elf::R_X86_64_TLSGD => Some(Self::Tlsgd),
            elf::R_X86_64_TLSLD => Some(Self::Tlsld),
            elf::R_X86_64_DTPOFF32 => Some(Self::Dtpoff32),
            elf::R_X86_64_GOTPCREL => Some(Self::GotPcRel),
            elf::R_X86_64_GOTPCRELX => Some(Self::GotPcRelX),
            elf::R_X86_64_REX_GOTPCRELX => Some(Self::RexGotPcRelX),
            _ => None,
        }
    }

    pub const fn lean_ctor(self) -> &'static str {
        match self {
            Self::Abs64 => ".abs64",
            Self::Pc32 => ".pc32",
            Self::Plt32 => ".plt32",
            Self::Abs32 => ".abs32",
            Self::Abs32s => ".abs32s",
            Self::Tpoff32 => ".tpoff32",
            Self::Dtpoff64 => ".dtpoff64",
            Self::Tlsgd => ".tlsgd",
            Self::Tlsld => ".tlsld",
            Self::Dtpoff32 => ".dtpoff32",
            Self::GotPcRel => ".gotpcrel",
            Self::GotPcRelX => ".gotpcrelx",
            Self::RexGotPcRelX => ".rexGotpcrelx",
        }
    }

    pub const fn to_vdec_reloc_kind(self) -> RelocKind {
        match self {
            Self::Pc32 => RelocKind::Pc32,
            Self::Plt32 => RelocKind::Plt32,
            Self::GotPcRel => RelocKind::GotPcRel,
            Self::GotPcRelX | Self::RexGotPcRelX => RelocKind::GotPcRelX,
            Self::Abs32 | Self::Abs32s => RelocKind::Abs32,
            Self::Abs64 => RelocKind::Abs64,
            _ => RelocKind::Generic,
        }
    }

    pub const fn is_got_pc_rel(self) -> bool {
        matches!(self, Self::GotPcRel | Self::GotPcRelX | Self::RexGotPcRelX)
    }

    pub const fn is_pc32_or_plt32(self) -> bool {
        matches!(self, Self::Pc32 | Self::Plt32)
    }
}

/// Exact `X86.ObjLink.TargetRef` representation.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum X86TargetRef {
    Sym { name: String, weak: bool },
    Atom { id_expr: String, sec_off: u64 },
}

impl X86TargetRef {
    pub fn to_lean(&self, atoms_ns: Option<&str>) -> String {
        match self {
            X86TargetRef::Sym { name, weak } => {
                format!(".sym {} {}", lean_string_lit(name), weak)
            }
            X86TargetRef::Atom { id_expr, sec_off } => {
                let expr = qualify_atom_id_expr(id_expr, atoms_ns);
                format!(".atom {expr} {sec_off}")
            }
        }
    }

    pub fn display_name(&self) -> String {
        match self {
            X86TargetRef::Sym { name, .. } => name.clone(),
            X86TargetRef::Atom { id_expr, sec_off } => {
                if *sec_off == 0 {
                    id_expr.clone()
                } else {
                    format!("{id_expr}+{sec_off}")
                }
            }
        }
    }

    pub fn is_local_atom(&self) -> bool {
        matches!(self, X86TargetRef::Atom { .. })
    }
}

/// Relocation site on an `X86AtomInput`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct X86AtomReloc {
    pub offset: u64,
    pub kind: X86RelocKindLean,
    pub target: X86TargetRef,
    pub addend: i64,
}

impl X86AtomReloc {
    pub fn to_vdec_reloc(&self) -> RelocInfo {
        RelocInfo {
            offset: self.offset,
            sym_name: self.target.display_name(),
            addend: self.addend,
            is_local_atom: self.target.is_local_atom(),
            kind: self.kind.to_vdec_reloc_kind(),
        }
    }
}

/// Input `CodeAtom` descriptor consumed by [`build_x86_atom_cert`].
#[derive(Debug, Clone)]
pub struct X86AtomInput {
    /// Clean Lean identifier prefix (e.g. `"main"`, `"process_buf"`, `"sumLoop"`).
    pub ident: String,
    /// Optional Lean expression referring to an imported `CodeAtom` (e.g. `"CaseStudies.Widget.X86.mainAtom"`).
    /// When `None`, the emitter defines `<ident>Atom : CodeAtom` inline.
    pub atom_expr: Option<String>,
    /// Optional namespace from the source `*Atoms.lean` (used to qualify `.atom <id>AtomId` refs).
    pub atoms_ns: Option<String>,
    /// Unit name for inline `AtomId`.
    pub unit_name: String,
    /// Atom index for inline `AtomId`.
    pub atom_idx: u64,
    /// Debug / symbol name.
    pub debug_name: String,
    /// Exported symbol aliases matching this atom (from `ExportDef`s).
    pub export_names: Vec<String>,
    /// Alignment (power of 2).
    pub align: u64,
    /// Raw machine-code bytes.
    pub bytes: Vec<u8>,
    /// Relocations inside `bytes`.
    pub relocs: Vec<X86AtomReloc>,
    /// Optional dense 8-byte jump-table arm offsets keyed by `(table_target, table_addend)`.
    pub switch_tables: BTreeMap<(X86TargetRef, i64), Vec<u64>>,
}

/// Configuration for `X86AtomCert` Lean emission.
#[derive(Debug, Clone)]
pub struct X86CertEmitConfig {
    /// Output Lean namespace / module name (e.g. `CaseStudies.Widget.Generated.WidgetCerts`).
    pub module_name: String,
    /// Optional imported `*Atoms.lean` module (e.g. `CaseStudies.Widget.Generated.WidgetMainX86Atoms`).
    pub atoms_module: Option<String>,
    /// Optional namespace inside `atoms_module` (auto-detected if omitted).
    pub atoms_ns: Option<String>,
    /// Leakage model mode (`Erased`, `Traced`, or `Both`).
    pub leak_mode: X86CertLeakMode,
    /// Number of Cert 1 block shards (`<= 1` emits monolithic `checkX86AtomCert`; `> 1` emits sharded `checkX86AtomCertShard`).
    pub shards: usize,
    /// When `true` and `shards > 1`, emit a multi-file shard directory (`<Stem>/Defs.lean`,
    /// `<Stem>/S0..S<k-1>.lean`, and top-level barrel `<Stem>.lean`) instead of placing all
    /// shard theorems in one `.lean` file.
    pub shard_dir: bool,
    /// When `true` (with `shard_dir = true`), place shard modules in the non-prefix sibling
    /// directory `<Stem>Shards/{Defs,S0..S<k-1>}.lean` so single-module `leanchecker <Mod>`
    /// does not prefix-match and replay all shards concurrently.
    pub shard_dir_sibling: bool,
    /// Entry calling convention in `x86CallConvTable` (default: `X86CertCc::Sysv6`).
    pub entry_cc: X86CertCc,
    /// Optional explicit `stackNeed` override (in bytes).
    pub stack_need_override: Option<usize>,
    /// Optional per-callee calling convention overrides keyed by target display name.
    pub callee_cc_overrides: BTreeMap<String, X86CertCc>,
}

impl Default for X86CertEmitConfig {
    fn default() -> Self {
        Self {
            module_name: "Generated.X86Certs".to_string(),
            atoms_module: None,
            atoms_ns: None,
            leak_mode: X86CertLeakMode::Erased,
            shards: 1,
            shard_dir: false,
            shard_dir_sibling: false,
            entry_cc: X86CertCc::Sysv6,
            stack_need_override: None,
            callee_cc_overrides: BTreeMap::new(),
        }
    }
}

/// Mirror of `ProofLib.X86.Lowering.X86FrameState`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct X86FrameState {
    pub pushed: Vec<Reg64>,
    pub frame_bytes: usize,
}

impl X86FrameState {
    pub fn total_off(&self) -> usize {
        8 * self.pushed.len() + self.frame_bytes
    }

    pub fn is_empty(&self) -> bool {
        self.pushed.is_empty() && self.frame_bytes == 0
    }

    pub fn to_lean(&self) -> String {
        if self.is_empty() {
            "{}".to_string()
        } else {
            let pushed_str = self
                .pushed
                .iter()
                .map(|r| reg64_lean(*r))
                .collect::<Vec<_>>()
                .join(", ");
            format!(
                "{{ pushed := [{}], frameBytes := {} }}",
                pushed_str, self.frame_bytes
            )
        }
    }
}

/// Mirror of `ProofLib.X86.Lowering.X86DataRefKind`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum X86DataRefKind {
    Pc32Lea,
    Abs32MovImm,
    Abs32sDisp,
    Pc32Load,
    Abs32sDispExt,
    Pc32DispExt,
    Abs32sMovMemImm,
    Abs32sCallInd,
    Pc32CallInd,
}

impl X86DataRefKind {
    pub const fn lean_ctor(self) -> &'static str {
        match self {
            X86DataRefKind::Pc32Lea => ".pc32Lea",
            X86DataRefKind::Abs32MovImm => ".abs32MovImm",
            X86DataRefKind::Abs32sDisp => ".abs32sDisp",
            X86DataRefKind::Pc32Load => ".pc32Load",
            X86DataRefKind::Abs32sDispExt => ".abs32sDispExt",
            X86DataRefKind::Pc32DispExt => ".pc32DispExt",
            X86DataRefKind::Abs32sMovMemImm => ".abs32sMovMemImm",
            X86DataRefKind::Abs32sCallInd => ".abs32sCallInd",
            X86DataRefKind::Pc32CallInd => ".pc32CallInd",
        }
    }
}

/// Mirror of `ProofLib.X86.Lowering.X86SwitchSite`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct X86SwitchSiteCert {
    pub insn_off: u64,
    pub reloc_off: u64,
    pub next_off: u64,
    pub target: X86TargetRef,
    pub addend: i64,
    pub arm_offs: Vec<u64>,
}

/// Mirror of `ProofLib.X86.Lowering.X86CalleeSite`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct X86CalleeSiteCert {
    pub insn_off: u64,
    pub reloc_off: u64,
    pub next_off: u64,
    pub target: X86TargetRef,
    pub addend: i64,
    pub sym_id: SymId,
    pub cc: X86CertCc,
    pub is_tail: bool,
    pub is_got: bool,
}

/// Mirror of `ProofLib.X86.Lowering.X86DataRefSite`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct X86DataRefSiteCert {
    pub insn_off: u64,
    pub reloc_off: u64,
    pub next_off: u64,
    pub target: X86TargetRef,
    pub addend: i64,
    pub sym_id: SymId,
    pub is_got: bool,
    pub kind: X86DataRefKind,
}

/// One lowered L1 block rendered as Lean expressions matching `ProofLib.X86.Lowering.Cert`.
#[derive(Debug, Clone)]
pub struct CertL1Block {
    pub id: BlockId,
    pub addr: u64,
    pub insns_bytes: Vec<Vec<u8>>,
    pub static_pcs: Vec<u64>,
    pub param_locs: Vec<X86Loc>,
    pub frame: X86FrameState,
    /// Ordered Lean `List Op` chunks (joined via `++`, or `[]` when empty).
    pub op_chunks: Vec<String>,
    /// Total L1 op count inside this block (used for balanced shard weighting & `maxRecDepth`).
    pub op_count: usize,
    /// Lean `Term` expression (e.g. `.ret [0]`, `.br 0 [16, 7]`, `.condBr ...`, `.tailCall ...`).
    pub term_lean: String,
}

/// Required architectural CPU feature level for an emitted `X86AtomCert`.
///
/// Mirrors `ProofLib.X86.Lowering.X86CpuReq`. When `Baseline`, `reqCpu` is omitted from emitted
/// Lean `X86AtomCert` definitions (using the default `.baseline`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub enum X86CpuReq {
    #[default]
    Baseline,
    Ssse3,
    Avx,
    Avx2,
}

impl X86CpuReq {
    pub const fn join(self, other: Self) -> Self {
        if (self as u8) >= (other as u8) {
            self
        } else {
            other
        }
    }

    pub const fn lean_ctor(self) -> &'static str {
        match self {
            X86CpuReq::Baseline => ".baseline",
            X86CpuReq::Ssse3 => ".ssse3",
            X86CpuReq::Avx => ".avx",
            X86CpuReq::Avx2 => ".avx2",
        }
    }
}

fn sse_packed_req_cpu(op: SsePackedIntOp) -> X86CpuReq {
    match op {
        SsePackedIntOp::Pshufb | SsePackedIntOp::Pmaddubsw => X86CpuReq::Ssse3,
        _ => X86CpuReq::Baseline,
    }
}

fn vex_width_int_req_cpu(w: VexWidth) -> X86CpuReq {
    match w {
        VexWidth::W128 => X86CpuReq::Avx,
        VexWidth::W256 => X86CpuReq::Avx2,
    }
}

fn disp32_ext_req_cpu(op: Disp32ExtOp) -> X86CpuReq {
    match op {
        Disp32ExtOp::SsePackedIntMem(pop) => sse_packed_req_cpu(pop),
        Disp32ExtOp::VexMoveLoad(_, _)
        | Disp32ExtOp::VexMoveStore(_, _)
        | Disp32ExtOp::VexTestMem(_) => X86CpuReq::Avx,
        Disp32ExtOp::VexBitwiseMem(w, _) | Disp32ExtOp::VexPackedIntMem(w, _) => {
            vex_width_int_req_cpu(w)
        }
        Disp32ExtOp::VexBlendImmMem(w, bop, _) => match bop {
            VexBlendImmOp::Vpblendd => X86CpuReq::Avx2,
            VexBlendImmOp::Vpblendw => vex_width_int_req_cpu(w),
        },
        Disp32ExtOp::VexBroadcastMem(_, _) | Disp32ExtOp::VexPermMem(_, _) => X86CpuReq::Avx2,
        _ => X86CpuReq::Baseline,
    }
}

fn instr_req_cpu(ins: &DecodedX86Insn) -> X86CpuReq {
    match &ins.instr {
        X86Instr::SsePackedInt { op, .. } => sse_packed_req_cpu(*op),
        X86Instr::Vzeroupper
        | X86Instr::VexMoveLoad { .. }
        | X86Instr::VexMoveStore { .. }
        | X86Instr::VexTest { .. } => X86CpuReq::Avx,
        X86Instr::VexBitwise { w, .. }
        | X86Instr::VexPackedInt { w, .. }
        | X86Instr::VexShiftImm { w, .. } => vex_width_int_req_cpu(*w),
        X86Instr::VexBlendImm { w, op, .. } => match op {
            VexBlendImmOp::Vpblendd => X86CpuReq::Avx2,
            VexBlendImmOp::Vpblendw => vex_width_int_req_cpu(*w),
        },
        X86Instr::VexBroadcast { .. } | X86Instr::VexPerm { .. } => X86CpuReq::Avx2,
        _ => X86CpuReq::Baseline,
    }
}

/// Complete lowered certificate bundle ready for Lean emission.
#[derive(Debug, Clone)]
pub struct BuiltX86AtomCert {
    pub input: X86AtomInput,
    pub entry: BlockId,
    pub cc: X86CertCc,
    pub blocks: Vec<CertL1Block>,
    pub callees: Vec<X86CalleeSiteCert>,
    pub data_refs: Vec<X86DataRefSiteCert>,
    pub switch_sites: Vec<X86SwitchSiteCert>,
    pub has_call_ind: bool,
    pub tail_alloca: bool,
    pub frame_size: usize,
    pub alloca_size: usize,
    pub stack_need: usize,
    pub uses_raw_pxor: bool,
    pub used_raw_ids: BTreeSet<&'static str>,
    pub req_cpu: X86CpuReq,
}

// ============================================================================
// Lean formatting helpers
// ============================================================================

fn lean_string_lit(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn qualify_atom_id_expr(id_expr: &str, atoms_ns: Option<&str>) -> String {
    let trimmed = id_expr.trim();
    if trimmed.starts_with('⟨') || trimmed.contains('.') {
        return trimmed.to_string();
    }
    match atoms_ns.filter(|s| !s.is_empty()) {
        Some(ns) => format!("{ns}.{trimmed}"),
        None => trimmed.to_string(),
    }
}

pub fn sanitize_lean_ident(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for (i, ch) in raw.chars().enumerate() {
        let ok = ch.is_ascii_alphanumeric() || ch == '_';
        if i == 0 && ch.is_ascii_digit() {
            out.push('_');
        }
        out.push(if ok { ch } else { '_' });
    }
    if out.is_empty() {
        "fn0".to_string()
    } else {
        out
    }
}

fn reg64_lean(r: Reg64) -> &'static str {
    match r {
        Reg64::Rax => ".rax",
        Reg64::Rcx => ".rcx",
        Reg64::Rdx => ".rdx",
        Reg64::Rbx => ".rbx",
        Reg64::Rsp => ".rsp",
        Reg64::Rbp => ".rbp",
        Reg64::Rsi => ".rsi",
        Reg64::Rdi => ".rdi",
        Reg64::R8 => ".r8",
        Reg64::R9 => ".r9",
        Reg64::R10 => ".r10",
        Reg64::R11 => ".r11",
        Reg64::R12 => ".r12",
        Reg64::R13 => ".r13",
        Reg64::R14 => ".r14",
        Reg64::R15 => ".r15",
    }
}

fn x86_loc_lean(loc: X86Loc) -> String {
    format!(".{}", loc.lean_name())
}

fn ty_lean(ty: Ty) -> &'static str {
    match ty {
        Ty::Bool => ".bool",
        Ty::V128 => ".v128",
        Ty::Int(W::W8) => ".int .w8",
        Ty::Int(W::W16) => ".int .w16",
        Ty::Int(W::W32) => ".int .w32",
        Ty::Int(W::W64) => ".int .w64",
    }
}

fn bv64_lean(v: u64) -> String {
    format!("0x{v:x}#64")
}

fn bv32_lean(v: u32) -> String {
    format!("0x{v:x}#32")
}

fn bv16_lean(v: u16) -> String {
    format!("0x{v:x}#16")
}

fn bv8_lean(v: u8) -> String {
    format!("0x{v:02x}#8")
}

fn render_byte_list_inline(bytes: &[u8]) -> String {
    let inner = bytes
        .iter()
        .map(|&b| bv8_lean(b))
        .collect::<Vec<_>>()
        .join(", ");
    format!("[{inner}]")
}

fn render_var_list(vars: &[VarId]) -> String {
    let inner = vars
        .iter()
        .map(|v| v.to_string())
        .collect::<Vec<_>>()
        .join(", ");
    format!("[{inner}]")
}

fn render_int_lit(z: i64) -> String {
    if z >= 0 {
        z.to_string()
    } else {
        format!("({z})")
    }
}

// ============================================================================
// `*X86Atoms.lean` parser (zero extra dependencies)
// ============================================================================

/// Parse an extracted `X86.ObjLink` `*Atoms.lean` file (plus companion `*Atoms.bin` if referenced
/// by `include_bytes%`) into [`X86AtomInput`] entries.
pub fn parse_x86_atoms_lean(
    lean_path: &Path,
    bin_override: Option<&Path>,
    ns_override: Option<&str>,
) -> Result<Vec<X86AtomInput>> {
    let src = fs::read_to_string(lean_path)
        .with_context(|| format!("failed to read atoms file `{}`", lean_path.display()))?;
    parse_x86_atoms_lean_str(&src, lean_path.parent(), bin_override, ns_override)
}

/// Parse `X86.ObjLink` `*Atoms.lean` source text into [`X86AtomInput`] entries.
pub fn parse_x86_atoms_lean_str(
    src: &str,
    base_dir: Option<&Path>,
    bin_override: Option<&Path>,
    ns_override: Option<&str>,
) -> Result<Vec<X86AtomInput>> {
    let mut detected_ns: Option<String> = None;
    for line in src.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("namespace ") {
            let ns = rest.trim().to_string();
            if !ns.is_empty() {
                detected_ns = Some(ns);
                break;
            }
        }
    }
    let effective_ns = ns_override
        .map(str::to_string)
        .or_else(|| detected_ns.clone());

    // Map `<ident>AtomId` -> `(unit_name, atom_idx)`
    let mut atom_ids: BTreeMap<String, (String, u64)> = BTreeMap::new();
    for line in src.lines() {
        let trimmed = line.trim();
        if let Some(rest) = strip_def_prefix(trimmed)
            && let Some((lhs, rhs)) = rest.split_once(":=")
            && lhs.contains("AtomId")
        {
            let name = lhs.split(':').next().unwrap_or("").trim().to_string();
            if name.ends_with("AtomId")
                && let Some((unit, idx)) = parse_atom_id_rhs(rhs.trim())
            {
                atom_ids.insert(name, (unit, idx));
            }
        }
    }

    // Parse `ExportDef`s to collect export symbol aliases per `<ident>AtomId`.
    let mut exports_by_atom_id: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let lines: Vec<&str> = src.lines().collect();
    let mut i = 0usize;
    while i < lines.len() {
        let trimmed = lines[i].trim();
        if let Some(rest) = strip_def_prefix(trimmed)
            && rest.contains("Export")
            && rest.contains("ExportDef")
        {
            let mut block = String::new();
            block.push_str(trimmed);
            block.push('\n');
            let mut j = i + 1;
            while j < lines.len() && !block.contains('}') {
                block.push_str(lines[j]);
                block.push('\n');
                j += 1;
            }
            if let (Some(exp_name), Some(atom_ref)) = (
                extract_quoted_field(&block, "name :="),
                extract_token_field(&block, "atom :="),
            ) {
                exports_by_atom_id
                    .entry(atom_ref)
                    .or_default()
                    .push(exp_name);
            }
            i = j;
            continue;
        }
        i += 1;
    }

    // Index `def <name> : List <ns>.RelocSite := ...` helper chunk definitions before parsing atoms.
    let reloc_chunks = index_reloc_chunks(src)?;

    // Parse all `ObjDataAtom` definitions to extract dense 8-byte `.abs64` jump tables.
    // Maps code target (`id_ref` or symbol name) -> `Vec<(data_id_ref, start_off, arm_offs)>`.
    let mut data_jump_tables_by_atom: BTreeMap<String, Vec<(String, u64, Vec<u64>)>> =
        BTreeMap::new();
    let mut data_jump_tables_by_sym: BTreeMap<String, Vec<(String, u64, Vec<u64>)>> =
        BTreeMap::new();
    let mut current_ns: Option<String> = None;
    i = 0;
    while i < lines.len() {
        let trimmed = lines[i].trim();
        if let Some(ns) = parse_namespace_open(trimmed) {
            current_ns = Some(ns.to_string());
            i += 1;
            continue;
        }
        if let Some(ns) = parse_namespace_end(trimmed)
            && current_ns.as_deref() == Some(ns)
        {
            current_ns = None;
            i += 1;
            continue;
        }
        let Some(rest) = strip_def_prefix(trimmed) else {
            i += 1;
            continue;
        };
        let Some((name_part, after_colon)) = rest.split_once(':') else {
            i += 1;
            continue;
        };
        let ty_part = after_colon.split(":=").next().unwrap_or(after_colon);
        if !ty_part.contains("ObjDataAtom") || ty_part.contains("RelocSite") {
            i += 1;
            continue;
        }
        let def_name = name_part.trim().to_string();
        let ident = def_name.strip_suffix("Atom").unwrap_or(&def_name).to_string();
        let mut block = String::new();
        let mut depth: i32 = 0;
        let mut saw_open = false;
        let mut j = i;
        while j < lines.len() {
            let l = lines[j];
            block.push_str(l);
            block.push('\n');
            for ch in l.chars() {
                if ch == '{' {
                    depth += 1;
                    saw_open = true;
                } else if ch == '}' {
                    depth -= 1;
                }
            }
            j += 1;
            if saw_open && depth <= 0 {
                break;
            }
        }
        i = j;

        let data_id_ref =
            extract_token_field(&block, "id :=").unwrap_or_else(|| format!("{ident}AtomId"));
        let mut relocs =
            parse_relocs_field(&block, &reloc_chunks, current_ns.as_deref(), true)
                .with_context(|| format!("failed to parse relocs for ObjDataAtom `{def_name}`"))?;
        relocs.retain(|r| r.kind == X86RelocKindLean::Abs64 && r.addend >= 0);
        relocs.sort_by_key(|r| r.offset);
        let mut k = 0usize;
        while k < relocs.len() {
            let start_off = relocs[k].offset;
            let base_target = &relocs[k].target;
            let mut arms = vec![relocs[k].addend as u64];
            let mut m = k + 1;
            while m < relocs.len()
                && relocs[m].offset == start_off + 8 * ((m - k) as u64)
                && relocs[m].target == *base_target
            {
                arms.push(relocs[m].addend as u64);
                m += 1;
            }
            if arms.len() >= 2 {
                match base_target {
                    X86TargetRef::Atom { id_expr, sec_off } if *sec_off == 0 => {
                        data_jump_tables_by_atom
                            .entry(id_expr.clone())
                            .or_default()
                            .push((data_id_ref.clone(), start_off, arms));
                    }
                    X86TargetRef::Sym { name, .. } => {
                        data_jump_tables_by_sym
                            .entry(name.clone())
                            .or_default()
                            .push((data_id_ref.clone(), start_off, arms));
                    }
                    _ => {}
                }
            }
            k = m;
        }
    }

    // Parse all `CodeAtom` definitions.
    let mut atoms = Vec::new();
    let mut bin_cache: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    current_ns = None;
    i = 0;
    while i < lines.len() {
        let trimmed = lines[i].trim();
        if let Some(ns) = parse_namespace_open(trimmed) {
            current_ns = Some(ns.to_string());
            i += 1;
            continue;
        }
        if let Some(ns) = parse_namespace_end(trimmed)
            && current_ns.as_deref() == Some(ns)
        {
            current_ns = None;
            i += 1;
            continue;
        }
        let Some(rest) = strip_def_prefix(trimmed) else {
            i += 1;
            continue;
        };
        let Some((name_part, after_colon)) = rest.split_once(':') else {
            i += 1;
            continue;
        };
        let ty_part = after_colon.split(":=").next().unwrap_or(after_colon);
        if !ty_part.contains("CodeAtom") || ty_part.contains("RelocSite") {
            i += 1;
            continue;
        }
        let def_name = name_part.trim().to_string();
        let ident = def_name.strip_suffix("Atom").unwrap_or(&def_name).to_string();

        // Collect lines until the closing top-level `}` of the `CodeAtom` record literal.
        let mut block = String::new();
        let mut depth: i32 = 0;
        let mut saw_open = false;
        let mut j = i;
        while j < lines.len() {
            let l = lines[j];
            block.push_str(l);
            block.push('\n');
            for ch in l.chars() {
                if ch == '{' {
                    depth += 1;
                    saw_open = true;
                } else if ch == '}' {
                    depth -= 1;
                }
            }
            j += 1;
            if saw_open && depth <= 0 {
                break;
            }
        }
        i = j;

        let id_ref = extract_token_field(&block, "id :=")
            .unwrap_or_else(|| format!("{ident}AtomId"));
        let (unit_name, atom_idx) = atom_ids
            .get(&id_ref)
            .cloned()
            .unwrap_or_else(|| ("atoms.o".to_string(), atoms.len() as u64));
        let debug_name = extract_quoted_field(&block, "debugName :=")
            .unwrap_or_else(|| ident.clone());
        let align = extract_token_field(&block, "align :=")
            .and_then(|s| parse_u64_lit(&s).ok())
            .unwrap_or(16);
        let bytes = parse_bytes_field(&block, base_dir, bin_override, &mut bin_cache)
            .with_context(|| format!("failed to parse bytes for CodeAtom `{def_name}`"))?;
        let relocs = parse_relocs_field(&block, &reloc_chunks, current_ns.as_deref(), false)
            .with_context(|| format!("failed to parse relocs for CodeAtom `{def_name}`"))?;
        let export_names = exports_by_atom_id.get(&id_ref).cloned().unwrap_or_default();

        let mut switch_tables: BTreeMap<(X86TargetRef, i64), Vec<u64>> = BTreeMap::new();
        let mut insert_tbl = |data_id_ref: &str, start_off: u64, arms: &[u64]| {
            switch_tables.insert(
                (
                    X86TargetRef::Atom {
                        id_expr: data_id_ref.to_string(),
                        sec_off: 0,
                    },
                    start_off as i64,
                ),
                arms.to_vec(),
            );
            switch_tables.insert(
                (
                    X86TargetRef::Atom {
                        id_expr: data_id_ref.to_string(),
                        sec_off: start_off,
                    },
                    0,
                ),
                arms.to_vec(),
            );
            if let Some(exps) = exports_by_atom_id.get(data_id_ref) {
                for exp in exps {
                    switch_tables.insert(
                        (
                            X86TargetRef::Sym {
                                name: exp.clone(),
                                weak: false,
                            },
                            start_off as i64,
                        ),
                        arms.to_vec(),
                    );
                }
            }
        };
        if let Some(tbls) = data_jump_tables_by_atom.get(&id_ref) {
            for (d_id, s_off, arms) in tbls {
                insert_tbl(d_id, *s_off, arms);
            }
        }
        for exp in &export_names {
            if let Some(tbls) = data_jump_tables_by_sym.get(exp) {
                for (d_id, s_off, arms) in tbls {
                    insert_tbl(d_id, *s_off, arms);
                }
            }
        }

        let atom_expr = match effective_ns.as_deref().filter(|s| !s.is_empty()) {
            Some(ns) => Some(format!("{ns}.{def_name}")),
            None => Some(def_name),
        };

        atoms.push(X86AtomInput {
            ident,
            atom_expr,
            atoms_ns: effective_ns.clone(),
            unit_name,
            atom_idx,
            debug_name,
            export_names,
            align,
            bytes,
            relocs,
            switch_tables,
        });
    }

    Ok(atoms)
}

fn strip_def_prefix(trimmed: &str) -> Option<&str> {
    let mut s = trimmed;
    loop {
        if let Some(rest) = s.strip_prefix("@[expose]") {
            s = rest.trim_start();
        } else if let Some(rest) = s.strip_prefix("public ") {
            s = rest.trim_start();
        } else if let Some(rest) = s.strip_prefix("private ") {
            s = rest.trim_start();
        } else {
            break;
        }
    }
    s.strip_prefix("def ")
}

fn parse_atom_id_rhs(rhs: &str) -> Option<(String, u64)> {
    let start = rhs.find('⟨')? + '⟨'.len_utf8();
    let end = rhs.rfind('⟩')?;
    let inner = &rhs[start..end];
    let q1 = inner.find('"')?;
    let rest = &inner[q1 + 1..];
    let (unit, after_quote) = parse_lean_string_rest(rest)?;
    let comma = after_quote.find(',')?;
    let idx_str = after_quote[comma + 1..].trim();
    let idx = parse_u64_lit(idx_str).ok()?;
    Some((unit, idx))
}

fn parse_lean_string_rest(s: &str) -> Option<(String, &str)> {
    let mut out = String::new();
    let mut chars = s.char_indices();
    while let Some((idx, ch)) = chars.next() {
        if ch == '\\' {
            let (_, esc) = chars.next()?;
            match esc {
                'n' => out.push('\n'),
                'r' => out.push('\r'),
                't' => out.push('\t'),
                '\\' => out.push('\\'),
                '"' => out.push('"'),
                c => out.push(c),
            }
        } else if ch == '"' {
            return Some((out, &s[idx + 1..]));
        } else {
            out.push(ch);
        }
    }
    None
}

fn extract_quoted_field(block: &str, key: &str) -> Option<String> {
    let pos = block.find(key)? + key.len();
    let rest = block[pos..].trim_start();
    let after = rest.strip_prefix('"')?;
    let (val, _) = parse_lean_string_rest(after)?;
    Some(val)
}

fn extract_token_field(block: &str, key: &str) -> Option<String> {
    let pos = block.find(key)? + key.len();
    let rest = block[pos..].trim_start();
    let end = rest
        .find(|c: char| c.is_whitespace() || c == ',' || c == '}' || c == ']')
        .unwrap_or(rest.len());
    Some(rest[..end].to_string())
}

fn parse_u64_lit(s: &str) -> Result<u64> {
    let t = s.trim();
    if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).with_context(|| format!("invalid hex literal `{t}`"))
    } else {
        t.parse::<u64>()
            .with_context(|| format!("invalid integer literal `{t}`"))
    }
}

fn parse_i64_lit(s: &str) -> Result<i64> {
    let t = s.trim().trim_start_matches('(').trim_end_matches(')').trim();
    if let Some(neg) = t.strip_prefix('-') {
        let abs = parse_u64_lit(neg)?;
        Ok(-(abs as i64))
    } else {
        Ok(parse_u64_lit(t)? as i64)
    }
}

fn parse_bytes_field(
    block: &str,
    base_dir: Option<&Path>,
    bin_override: Option<&Path>,
    bin_cache: &mut BTreeMap<String, Vec<u8>>,
) -> Result<Vec<u8>> {
    let pos = block
        .find("bytes :=")
        .ok_or_else(|| anyhow!("missing `bytes :=` field in CodeAtom"))?
        + "bytes :=".len();
    let rest = block[pos..].trim_start();

    if let Some(after_inc) = rest.strip_prefix("include_bytes%") {
        let after_inc = after_inc.trim_start();
        let after_q = after_inc
            .strip_prefix('"')
            .ok_or_else(|| anyhow!("expected quoted filename after `include_bytes%`"))?;
        let (bin_rel, tail) = parse_lean_string_rest(after_q)
            .ok_or_else(|| anyhow!("unterminated string in `include_bytes%`"))?;
        let mut nums = tail.split_whitespace();
        let off = parse_u64_lit(
            nums.next()
                .ok_or_else(|| anyhow!("missing offset in `include_bytes%`"))?,
        )? as usize;
        let len = parse_u64_lit(
            nums.next()
                .ok_or_else(|| anyhow!("missing length in `include_bytes%`"))?,
        )? as usize;

        let bin_path = if let Some(ov) = bin_override {
            ov.to_path_buf()
        } else if let Some(dir) = base_dir {
            dir.join(&bin_rel)
        } else {
            Path::new(&bin_rel).to_path_buf()
        };
        let cache_key = bin_path.to_string_lossy().to_string();
        if !bin_cache.contains_key(&cache_key) {
            let data = fs::read(&bin_path).with_context(|| {
                format!(
                    "failed to read companion binary `{}` referenced by `include_bytes%`",
                    bin_path.display()
                )
            })?;
            bin_cache.insert(cache_key.clone(), data);
        }
        let data = &bin_cache[&cache_key];
        let end = off.saturating_add(len);
        if end > data.len() {
            bail!(
                "include_bytes% slice {off}..{end} out of bounds for `{}` ({} bytes)",
                bin_path.display(),
                data.len()
            );
        }
        return Ok(data[off..end].to_vec());
    }

    if let Some(after_open) = rest.strip_prefix('[') {
        let close = after_open
            .find(']')
            .ok_or_else(|| anyhow!("unterminated inline byte list in CodeAtom"))?;
        let inner = after_open[..close].trim();
        if inner.is_empty() {
            return Ok(Vec::new());
        }
        let mut out = Vec::new();
        for tok in inner.split(',') {
            let t = tok.trim();
            if t.is_empty() {
                continue;
            }
            let num = t.split('#').next().unwrap_or(t).trim();
            let v = parse_u64_lit(num)?;
            if v > 0xff {
                bail!("byte literal `{t}` exceeds 0xff");
            }
            out.push(v as u8);
        }
        return Ok(out);
    }

    bail!("unrecognized `bytes :=` expression in CodeAtom");
}

const MAX_RELOC_FLATTEN_DEPTH: usize = 64;

fn reloc_snippet(s: &str) -> String {
    let trimmed = s.trim();
    let mut end = trimmed.len();
    for (idx, _) in trimmed.char_indices().take(48) {
        end = idx;
    }
    if trimmed.chars().count() > 48 {
        format!("{}...", &trimmed[..end])
    } else {
        trimmed.to_string()
    }
}

fn is_lean_ident_start(ch: char) -> bool {
    ch.is_ascii_alphabetic() || ch == '_'
}

fn is_lean_ident_char(ch: char) -> bool {
    ch.is_ascii_alphanumeric() || ch == '_' || ch == '\''
}

fn is_lean_path_char(ch: char) -> bool {
    is_lean_ident_char(ch) || ch == '.'
}

fn parse_namespace_open(trimmed: &str) -> Option<&str> {
    let rest = trimmed.strip_prefix("namespace")?.trim_start();
    if rest.is_empty() || rest.contains(char::is_whitespace) {
        None
    } else {
        Some(rest)
    }
}

fn parse_namespace_end(trimmed: &str) -> Option<&str> {
    let rest = trimmed.strip_prefix("end")?.trim_start();
    if rest.is_empty() || rest.contains(char::is_whitespace) {
        None
    } else {
        Some(rest)
    }
}

fn skip_lean_ws_and_comments(src: &str, mut pos: usize) -> usize {
    while pos < src.len() {
        let rest = &src[pos..];
        if let Some(ch) = rest.chars().next()
            && ch.is_whitespace()
        {
            pos += ch.len_utf8();
            continue;
        }
        if rest.starts_with("--") {
            match rest.find('\n') {
                Some(nl) => pos += nl + 1,
                None => pos = src.len(),
            }
            continue;
        }
        if rest.starts_with("/-") {
            let mut depth = 1usize;
            pos += 2;
            while pos < src.len() && depth > 0 {
                let r = &src[pos..];
                if r.starts_with("/-") {
                    depth += 1;
                    pos += 2;
                } else if r.starts_with("-/") {
                    depth -= 1;
                    pos += 2;
                } else if let Some(ch) = r.chars().next() {
                    pos += ch.len_utf8();
                } else {
                    break;
                }
            }
            continue;
        }
        break;
    }
    pos
}

fn skip_lean_string(src: &str, quote_pos: usize) -> Option<usize> {
    if src.as_bytes().get(quote_pos) != Some(&b'"') {
        return None;
    }
    let mut pos = quote_pos + 1;
    while pos < src.len() {
        let ch = src[pos..].chars().next()?;
        if ch == '\\' {
            pos += 1;
            if pos < src.len() {
                pos += src[pos..].chars().next()?.len_utf8();
            }
        } else if ch == '"' {
            return Some(pos + 1);
        } else {
            pos += ch.len_utf8();
        }
    }
    None
}

fn scan_balanced(src: &str, open_pos: usize, open: u8, close: u8) -> Option<usize> {
    if src.as_bytes().get(open_pos) != Some(&open) {
        return None;
    }
    let mut pos = open_pos + 1;
    let mut depth = 1usize;
    while pos < src.len() {
        let rest = &src[pos..];
        let b = rest.as_bytes()[0];
        if b == b'"' {
            pos = skip_lean_string(src, pos)?;
            continue;
        }
        if rest.starts_with("--") {
            pos += rest.find('\n')? + 1;
            continue;
        }
        if rest.starts_with("/-") {
            pos = skip_lean_ws_and_comments(src, pos);
            continue;
        }
        if b == open {
            depth += 1;
            pos += 1;
        } else if b == close {
            depth -= 1;
            if depth == 0 {
                return Some(pos);
            }
            pos += 1;
        } else {
            pos += rest.chars().next()?.len_utf8();
        }
    }
    None
}

fn scan_lean_path_end(src: &str, pos: usize) -> Option<usize> {
    let rest = &src[pos..];
    let first = rest.chars().next()?;
    if !is_lean_ident_start(first) {
        return None;
    }
    let mut end = pos + first.len_utf8();
    while end < src.len() {
        let ch = src[end..].chars().next()?;
        if is_lean_path_char(ch) {
            end += ch.len_utf8();
        } else {
            break;
        }
    }
    while end > pos && src.as_bytes()[end - 1] == b'.' {
        end -= 1;
    }
    (end > pos).then_some(end)
}

fn match_list_flatten_kw(rest: &str) -> Option<usize> {
    for kw in ["List.flatten", "_root_.List.flatten"] {
        if let Some(after) = rest.strip_prefix(kw) {
            let boundary = after
                .chars()
                .next()
                .is_none_or(|c| !is_lean_ident_char(c) && c != '.');
            if boundary {
                return Some(kw.len());
            }
        }
    }
    None
}

fn is_reloc_site_list_type(ty: &str) -> bool {
    let Some(after_list) = ty.trim().strip_prefix("List") else {
        return false;
    };
    if !after_list
        .chars()
        .next()
        .is_some_and(|c| c.is_whitespace() || c == '(')
    {
        return false;
    }
    let mut elem = after_list.trim();
    while let Some(inner) = elem.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
        elem = inner.trim();
    }
    (elem == "RelocSite" || elem.ends_with(".RelocSite"))
        && elem.chars().all(is_lean_path_char)
}

fn scan_reloc_expr_end(src: &str, start: usize) -> Result<usize> {
    let p = skip_lean_ws_and_comments(src, start);
    let rest = &src[p..];
    if rest.starts_with('(') {
        let close = scan_balanced(src, p, b'(', b')')
            .ok_or_else(|| anyhow!("unterminated `(` in relocation expression"))?;
        return Ok(close + 1);
    }
    if let Some(kw_len) = match_list_flatten_kw(rest) {
        let arg = skip_lean_ws_and_comments(src, p + kw_len);
        let arg_rest = &src[arg..];
        if arg_rest.starts_with('[') {
            let close = scan_balanced(src, arg, b'[', b']')
                .ok_or_else(|| anyhow!("unterminated `List.flatten [...]`"))?;
            return Ok(close + 1);
        }
        if arg_rest.starts_with('(') {
            let close = scan_balanced(src, arg, b'(', b')')
                .ok_or_else(|| anyhow!("unterminated `List.flatten (...)`"))?;
            return Ok(close + 1);
        }
        bail!(
            "expected `[` or `(` after `List.flatten`, found `{}`",
            reloc_snippet(arg_rest)
        );
    }
    if rest.starts_with('[') {
        let close = scan_balanced(src, p, b'[', b']')
            .ok_or_else(|| anyhow!("unterminated `[...]` relocation list"))?;
        return Ok(close + 1);
    }
    if let Some(end) = scan_lean_path_end(src, p) {
        return Ok(end);
    }
    bail!(
        "unrecognized relocation expression starting at `{}`",
        reloc_snippet(rest)
    )
}

struct RelocChunkIndex<'a> {
    scoped: BTreeMap<String, &'a str>,
    bare: BTreeMap<String, &'a str>,
}

impl<'a> RelocChunkIndex<'a> {
    fn get(&self, ident: &str, current_ns: Option<&str>) -> Option<&'a str> {
        if let Some(ns) = current_ns {
            let key = format!("{ns}.{ident}");
            if let Some(&rhs) = self.scoped.get(&key) {
                return Some(rhs);
            }
        }
        self.scoped
            .get(ident)
            .copied()
            .or_else(|| self.bare.get(ident).copied())
    }
}

fn index_reloc_chunks(src: &str) -> Result<RelocChunkIndex<'_>> {
    let mut scoped = BTreeMap::new();
    let mut bare = BTreeMap::new();
    let mut current_ns: Option<String> = None;
    let mut pos = 0usize;

    while pos < src.len() {
        let line_end = match src[pos..].find('\n') {
            Some(nl) => pos + nl + 1,
            None => src.len(),
        };
        let trimmed = src[pos..line_end].trim();

        if let Some(ns) = parse_namespace_open(trimmed) {
            current_ns = Some(ns.to_string());
            pos = line_end;
            continue;
        }
        if let Some(ns) = parse_namespace_end(trimmed)
            && current_ns.as_deref() == Some(ns)
        {
            current_ns = None;
            pos = line_end;
            continue;
        }

        if !trimmed.contains("RelocSite") || !trimmed.contains("def") {
            pos = line_end;
            continue;
        }
        let Some(rest) = strip_def_prefix(trimmed) else {
            pos = line_end;
            continue;
        };

        let (lhs, rhs_start) = if let Some((l, rhs_tail)) = rest.split_once(":=") {
            let rhs_off = rhs_tail.as_ptr() as usize - src.as_ptr() as usize;
            (l, rhs_off)
        } else {
            let next_pos = skip_lean_ws_and_comments(src, line_end);
            if !src[next_pos..].starts_with(":=") {
                pos = line_end;
                continue;
            }
            (rest, next_pos + 2)
        };

        let Some((name_part, ty_part)) = lhs.split_once(':') else {
            pos = line_end;
            continue;
        };
        let chunk_name = name_part.trim();
        let valid_name = !chunk_name.is_empty()
            && chunk_name.chars().next().is_some_and(is_lean_ident_start)
            && chunk_name.chars().all(is_lean_ident_char);
        if !valid_name || !is_reloc_site_list_type(ty_part) {
            pos = line_end;
            continue;
        }

        let rhs_end = scan_reloc_expr_end(src, rhs_start)
            .with_context(|| format!("failed to scan relocation chunk `{chunk_name}`"))?;
        let rhs_slice = &src[rhs_start..rhs_end];
        if let Some(ref ns) = current_ns {
            scoped.insert(format!("{ns}.{chunk_name}"), rhs_slice);
        }
        bare.insert(chunk_name.to_string(), rhs_slice);

        pos = match src[rhs_end..].find('\n') {
            Some(nl) => rhs_end + nl + 1,
            None => src.len(),
        };
    }

    Ok(RelocChunkIndex { scoped, bare })
}

fn find_relocs_field_rhs(block: &str) -> Option<usize> {
    let mut pos = 0usize;
    let mut prev_ident = false;
    while pos < block.len() {
        let rest = &block[pos..];
        let b = rest.as_bytes()[0];
        if b == b'"' {
            pos = skip_lean_string(block, pos)?;
            prev_ident = false;
            continue;
        }
        if rest.starts_with("--") {
            pos += rest.find('\n')? + 1;
            prev_ident = false;
            continue;
        }
        if rest.starts_with("/-") {
            pos = skip_lean_ws_and_comments(block, pos);
            prev_ident = false;
            continue;
        }
        if !prev_ident
            && let Some(after) = rest.strip_prefix("relocs")
            && after.chars().next().is_none_or(|c| !is_lean_ident_char(c))
        {
            let eq_pos = skip_lean_ws_and_comments(block, pos + "relocs".len());
            if block[eq_pos..].starts_with(":=") {
                return Some(eq_pos + 2);
            }
        }
        let ch = rest.chars().next()?;
        prev_ident = is_lean_ident_char(ch);
        pos += ch.len_utf8();
    }
    None
}

fn check_reloc_expr_trailer(block: &str, pos: usize) -> Result<()> {
    let next = skip_lean_ws_and_comments(block, pos);
    if next >= block.len() {
        return Ok(());
    }
    let rest = &block[next..];
    if rest.starts_with('}') || rest.starts_with(',') {
        return Ok(());
    }
    if let Some(ident_end) = scan_lean_path_end(block, next) {
        let after_ident = skip_lean_ws_and_comments(block, ident_end);
        if block[after_ident..].starts_with(":=") {
            return Ok(());
        }
    }
    bail!(
        "unexpected trailing tokens after `relocs :=` expression: `{}`",
        reloc_snippet(rest)
    )
}

fn parse_inline_relocs(inner: &str, ignore_unknown_kind: bool) -> Result<Vec<X86AtomReloc>> {
    let mut relocs = Vec::new();
    let mut pos = skip_lean_ws_and_comments(inner, 0);
    while pos < inner.len() {
        if inner.as_bytes()[pos] != b'{' {
            bail!(
                "expected `{{ ... }}` relocation record inside `[...]`, found `{}`",
                reloc_snippet(&inner[pos..])
            );
        }
        let close_b = scan_balanced(inner, pos, b'{', b'}')
            .ok_or_else(|| anyhow!("unterminated relocation record `{{...}}`"))?;
        let rec = &inner[pos + 1..close_b];
        let offset = parse_u64_lit(
            &extract_token_field(rec, "offset :=")
                .ok_or_else(|| anyhow!("reloc missing `offset :=`"))?,
        )?;
        let kind_str = extract_token_field(rec, "kind :=")
            .ok_or_else(|| anyhow!("reloc missing `kind :=`"))?;
        match X86RelocKindLean::from_lean_ctor(&kind_str) {
            Ok(kind) => {
                let target = parse_target_ref_field(rec)?;
                let addend_str = extract_addend_field(rec)
                    .ok_or_else(|| anyhow!("reloc missing `addend :=`"))?;
                let addend = parse_i64_lit(&addend_str)?;
                relocs.push(X86AtomReloc {
                    offset,
                    kind,
                    target,
                    addend,
                });
            }
            Err(_) if ignore_unknown_kind => {}
            Err(e) => return Err(e),
        }
        pos = skip_lean_ws_and_comments(inner, close_b + 1);
        if pos < inner.len() {
            if inner.as_bytes()[pos] == b',' {
                pos = skip_lean_ws_and_comments(inner, pos + 1);
            } else {
                bail!(
                    "expected `,` between relocation records, found `{}`",
                    reloc_snippet(&inner[pos..])
                );
            }
        }
    }
    Ok(relocs)
}

fn resolve_reloc_expr(
    src: &str,
    mut pos: usize,
    chunks: &RelocChunkIndex<'_>,
    current_ns: Option<&str>,
    ignore_unknown_kind: bool,
    out: &mut Vec<X86AtomReloc>,
    depth: usize,
) -> Result<usize> {
    if depth > MAX_RELOC_FLATTEN_DEPTH {
        bail!(
            "relocation `List.flatten` nesting exceeds maximum depth ({MAX_RELOC_FLATTEN_DEPTH})"
        );
    }
    pos = skip_lean_ws_and_comments(src, pos);
    let rest = &src[pos..];

    if rest.starts_with('(') {
        let close = scan_balanced(src, pos, b'(', b')')
            .ok_or_else(|| anyhow!("unterminated `(` in `relocs` expression"))?;
        let inner = &src[pos + 1..close];
        let end_in_inner = resolve_reloc_expr(
            inner,
            0,
            chunks,
            current_ns,
            ignore_unknown_kind,
            out,
            depth + 1,
        )?;
        let trailing = skip_lean_ws_and_comments(inner, end_in_inner);
        if trailing < inner.len() {
            bail!(
                "unexpected trailing tokens in parenthesized `relocs` expression: `{}`",
                reloc_snippet(&inner[trailing..])
            );
        }
        return Ok(close + 1);
    }

    if let Some(kw_len) = match_list_flatten_kw(rest) {
        let arg_pos = skip_lean_ws_and_comments(src, pos + kw_len);
        return resolve_flatten_arg(
            src,
            arg_pos,
            chunks,
            current_ns,
            ignore_unknown_kind,
            out,
            depth + 1,
        );
    }

    if rest.starts_with('[') {
        let close = scan_balanced(src, pos, b'[', b']')
            .ok_or_else(|| anyhow!("unterminated `relocs := [...]` list"))?;
        let inner = &src[pos + 1..close];
        out.extend(parse_inline_relocs(inner, ignore_unknown_kind)?);
        return Ok(close + 1);
    }

    if let Some(end) = scan_lean_path_end(src, pos) {
        let ident = &src[pos..end];
        let Some(chunk_rhs) = chunks.get(ident, current_ns) else {
            bail!("missing relocation chunk definition `{ident}` referenced in `relocs`");
        };
        let end_in_chunk = resolve_reloc_expr(
            chunk_rhs,
            0,
            chunks,
            current_ns,
            ignore_unknown_kind,
            out,
            depth + 1,
        )
        .with_context(|| format!("failed to parse relocation chunk `{ident}`"))?;
        let trailing = skip_lean_ws_and_comments(chunk_rhs, end_in_chunk);
        if trailing < chunk_rhs.len() {
            bail!(
                "unexpected trailing tokens in relocation chunk `{ident}`: `{}`",
                reloc_snippet(&chunk_rhs[trailing..])
            );
        }
        return Ok(end);
    }

    bail!(
        "unrecognized `relocs :=` expression starting at `{}`",
        reloc_snippet(rest)
    )
}

fn resolve_flatten_arg(
    src: &str,
    mut pos: usize,
    chunks: &RelocChunkIndex<'_>,
    current_ns: Option<&str>,
    ignore_unknown_kind: bool,
    out: &mut Vec<X86AtomReloc>,
    depth: usize,
) -> Result<usize> {
    if depth > MAX_RELOC_FLATTEN_DEPTH {
        bail!(
            "relocation `List.flatten` nesting exceeds maximum depth ({MAX_RELOC_FLATTEN_DEPTH})"
        );
    }
    pos = skip_lean_ws_and_comments(src, pos);
    let rest = &src[pos..];
    if rest.starts_with('(') {
        let close = scan_balanced(src, pos, b'(', b')')
            .ok_or_else(|| anyhow!("unterminated `(` in `List.flatten` argument"))?;
        let inner = &src[pos + 1..close];
        let end_in_inner = resolve_flatten_arg(
            inner,
            0,
            chunks,
            current_ns,
            ignore_unknown_kind,
            out,
            depth + 1,
        )?;
        let trailing = skip_lean_ws_and_comments(inner, end_in_inner);
        if trailing < inner.len() {
            bail!(
                "unexpected trailing tokens in `List.flatten` argument: `{}`",
                reloc_snippet(&inner[trailing..])
            );
        }
        return Ok(close + 1);
    }
    if !rest.starts_with('[') {
        bail!(
            "expected `[` after `List.flatten`, found `{}`",
            reloc_snippet(rest)
        );
    }
    let close = scan_balanced(src, pos, b'[', b']')
        .ok_or_else(|| anyhow!("unterminated `List.flatten [...]` list"))?;
    let mut cur = skip_lean_ws_and_comments(src, pos + 1);
    while cur < close {
        cur = resolve_reloc_expr(
            src,
            cur,
            chunks,
            current_ns,
            ignore_unknown_kind,
            out,
            depth + 1,
        )?;
        cur = skip_lean_ws_and_comments(src, cur);
        if cur >= close {
            break;
        }
        if src.as_bytes()[cur] == b',' {
            cur = skip_lean_ws_and_comments(src, cur + 1);
        } else {
            bail!(
                "expected `,` or `]` inside `List.flatten [...]`, found `{}`",
                reloc_snippet(&src[cur..close])
            );
        }
    }
    Ok(close + 1)
}

fn parse_relocs_field(
    block: &str,
    chunks: &RelocChunkIndex<'_>,
    current_ns: Option<&str>,
    ignore_unknown_kind: bool,
) -> Result<Vec<X86AtomReloc>> {
    let Some(rhs_pos) = find_relocs_field_rhs(block) else {
        return Ok(Vec::new());
    };
    let mut relocs = Vec::new();
    let end = resolve_reloc_expr(
        block,
        rhs_pos,
        chunks,
        current_ns,
        ignore_unknown_kind,
        &mut relocs,
        0,
    )?;
    check_reloc_expr_trailer(block, end)?;
    Ok(relocs)
}

fn parse_target_ref_field(rec: &str) -> Result<X86TargetRef> {
    let pos = rec
        .find("target :=")
        .ok_or_else(|| anyhow!("reloc missing `target :=`"))?
        + "target :=".len();
    let rest = rec[pos..].trim_start();
    if let Some(after) = rest
        .strip_prefix(".sym")
        .or_else(|| rest.strip_prefix("TargetRef.sym"))
    {
        let after = after.trim_start();
        let after_q = after
            .strip_prefix('"')
            .ok_or_else(|| anyhow!("expected quoted name after `.sym`"))?;
        let (name, tail) = parse_lean_string_rest(after_q)
            .ok_or_else(|| anyhow!("unterminated string in `.sym`"))?;
        let weak_tok = tail
            .trim_start()
            .split(|c: char| c.is_whitespace() || c == ',' || c == '}')
            .next()
            .unwrap_or("false");
        let weak = match weak_tok {
            "true" => true,
            "false" => false,
            other => bail!("expected `true`/`false` for `.sym` weak flag, got `{other}`"),
        };
        return Ok(X86TargetRef::Sym { name, weak });
    }
    if let Some(after) = rest
        .strip_prefix(".atom")
        .or_else(|| rest.strip_prefix("TargetRef.atom"))
    {
        let mut parts = after
            .split(',')
            .next()
            .unwrap_or(after)
            .split_whitespace();
        let id_expr = parts
            .next()
            .ok_or_else(|| anyhow!("missing atom id expr in `.atom` target"))?
            .to_string();
        let sec_off = match parts.next() {
            Some(tok) => parse_u64_lit(tok)?,
            None => 0,
        };
        return Ok(X86TargetRef::Atom { id_expr, sec_off });
    }
    bail!("unrecognized relocation target `{rest}`")
}

fn extract_addend_field(rec: &str) -> Option<String> {
    let pos = rec.find("addend :=")? + "addend :=".len();
    let rest = rec[pos..].trim_start();
    let end = rest.find([',', '}']).unwrap_or(rest.len());
    Some(rest[..end].trim().to_string())
}

// ============================================================================
// `EM_X86_64` ELF / `.o` extractor
// ============================================================================

/// Extract `STT_FUNC` functions and exact x86-64 relocations from an `EM_X86_64` `.o` or `.elf`
/// binary into [`X86AtomInput`] entries.
pub fn extract_x86_elf_atoms(elf_path: &Path) -> Result<Vec<X86AtomInput>> {
    let data = fs::read(elf_path)
        .with_context(|| format!("failed to read ELF/object `{}`", elf_path.display()))?;
    let unit_name = elf_path
        .file_name()
        .map(|s| s.to_string_lossy().to_string())
        .unwrap_or_else(|| "input.o".to_string());
    extract_x86_elf_atoms_from_bytes(&data, &unit_name)
}

/// Extract `STT_FUNC` functions from raw `EM_X86_64` ELF/object bytes.
pub fn extract_x86_elf_atoms_from_bytes(data: &[u8], unit_name: &str) -> Result<Vec<X86AtomInput>> {
    let file = File::parse(data).context("failed to parse ELF binary")?;
    if file.architecture() != Architecture::X86_64 {
        bail!(
            "expected EM_X86_64 ELF binary, got {:?}",
            file.architecture()
        );
    }

    let mut sec_relocs: BTreeMap<usize, Vec<(u64, X86AtomReloc)>> = BTreeMap::new();
    for sec in file.sections() {
        let mut list = Vec::new();
        for (r_off, rel) in sec.relocations() {
            let kind = match rel.flags() {
                RelocationFlags::Elf { r_type } => X86RelocKindLean::from_elf_r_type(r_type.0)
                    .ok_or_else(|| {
                        anyhow!(
                            "unsupported ELF x86-64 relocation type {r_type} at offset 0x{r_off:x}"
                        )
                    })?,
                other => bail!("unsupported non-ELF relocation flags {other:?}"),
            };
            let target = match rel.target() {
                RelocationTarget::Symbol(sym_idx) => match file.symbol_by_index(sym_idx) {
                    Ok(sym) => {
                        let name = sym
                            .name()
                            .ok()
                            .filter(|s| !s.is_empty())
                            .map(str::to_string)
                            .or_else(|| {
                                sym.section_index().and_then(|si| {
                                    file.section_by_index(si)
                                        .ok()
                                        .and_then(|s| s.name().ok().map(str::to_string))
                                })
                            })
                            .unwrap_or_else(|| format!("sym_{}", sym_idx.0));
                        X86TargetRef::Sym {
                            name,
                            weak: sym.is_weak(),
                        }
                    }
                    Err(_) => X86TargetRef::Sym {
                        name: format!("sym_{}", sym_idx.0),
                        weak: false,
                    },
                },
                RelocationTarget::Section(si) => {
                    let name = file
                        .section_by_index(si)
                        .ok()
                        .and_then(|s| s.name().ok().map(str::to_string))
                        .unwrap_or_else(|| format!("sec_{}", si.0));
                    X86TargetRef::Sym { name, weak: false }
                }
                _ => X86TargetRef::Sym {
                    name: "reloc".to_string(),
                    weak: false,
                },
            };
            list.push((
                r_off,
                X86AtomReloc {
                    offset: r_off,
                    kind,
                    target,
                    addend: rel.addend(),
                },
            ));
        }
        if !list.is_empty() {
            sec_relocs.insert(sec.index().0, list);
        }
    }

    type SpanKey = (usize, u64, u64);
    type SpanEntry = (bool, String, u64, Vec<u8>, Vec<X86AtomReloc>);
    let mut by_span: BTreeMap<SpanKey, SpanEntry> = BTreeMap::new();

    for sym in file.symbols() {
        if sym.kind() != SymbolKind::Text || sym.size() == 0 {
            continue;
        }
        let Some(sec_idx) = sym.section_index() else {
            continue;
        };
        let Ok(sec) = file.section_by_index(sec_idx) else {
            continue;
        };
        let Ok(sec_data) = sec.data() else {
            continue;
        };
        let sym_addr = sym.address();
        let sec_addr = sec.address();
        if sym_addr < sec_addr {
            continue;
        }
        let rel_off = sym_addr - sec_addr;
        let start = rel_off as usize;
        let end = start.saturating_add(sym.size() as usize);
        if end > sec_data.len() {
            continue;
        }
        let name = sym
            .name()
            .ok()
            .filter(|s| !s.is_empty())
            .map(str::to_string)
            .unwrap_or_else(|| format!("fn_0x{sym_addr:x}"));
        let is_global = sym.is_global();
        let key = (sec_idx.0, rel_off, sym.size());
        let should_insert = match by_span.get(&key) {
            None => true,
            Some((prev_global, prev_name, _, _, _)) => {
                (!*prev_global && is_global)
                    || (*prev_global == is_global && name.len() < prev_name.len())
            }
        };
        if !should_insert {
            continue;
        }

        let mut relocs = Vec::new();
        if let Some(list) = sec_relocs.get(&sec_idx.0) {
            let fn_end = rel_off.saturating_add(sym.size());
            for (r_off, r) in list {
                let adjusted = if *r_off >= rel_off && *r_off < fn_end {
                    Some(*r_off - rel_off)
                } else if *r_off >= sym_addr && *r_off < sym_addr.saturating_add(sym.size()) {
                    Some(*r_off - sym_addr)
                } else {
                    None
                };
                if let Some(local_off) = adjusted {
                    let mut r_local = r.clone();
                    r_local.offset = local_off;
                    relocs.push(r_local);
                }
            }
        }
        relocs.sort_by_key(|r| r.offset);
        let align = sec.align().max(1);
        by_span.insert(
            key,
            (is_global, name, align, sec_data[start..end].to_vec(), relocs),
        );
    }

    // Scan `.rodata*` sections for dense 8-byte `Abs64` jump tables.
    let mut rodata_syms: BTreeMap<(usize, u64), Vec<String>> = BTreeMap::new();
    for sym in file.symbols() {
        if let Some(si) = sym.section_index()
            && let Ok(sec) = file.section_by_index(si)
            && let Ok(name) = sym.name()
            && !name.is_empty()
            && sym.address() >= sec.address()
        {
            rodata_syms
                .entry((si.0, sym.address() - sec.address()))
                .or_default()
                .push(name.to_string());
        }
    }
    let mut elf_jump_tables_by_target: BTreeMap<String, Vec<(X86TargetRef, i64, Vec<u64>)>> =
        BTreeMap::new();
    for sec in file.sections() {
        let Ok(sec_name) = sec.name() else {
            continue;
        };
        if !sec_name.starts_with(".rodata") {
            continue;
        }
        let Some(list) = sec_relocs.get(&sec.index().0) else {
            continue;
        };
        let mut abs64: Vec<&X86AtomReloc> = list
            .iter()
            .map(|(_, r)| r)
            .filter(|r| r.kind == X86RelocKindLean::Abs64 && r.addend >= 0)
            .collect();
        abs64.sort_by_key(|r| r.offset);
        let mut k = 0usize;
        while k < abs64.len() {
            let start_off = abs64[k].offset;
            let base_target = &abs64[k].target;
            let mut arms = vec![abs64[k].addend as u64];
            let mut m = k + 1;
            while m < abs64.len()
                && abs64[m].offset == start_off + 8 * ((m - k) as u64)
                && abs64[m].target == *base_target
            {
                arms.push(abs64[m].addend as u64);
                m += 1;
            }
            if arms.len() >= 2
                && let X86TargetRef::Sym { name: tgt_name, .. } = base_target
            {
                let entry = elf_jump_tables_by_target.entry(tgt_name.clone()).or_default();
                entry.push((
                    X86TargetRef::Sym {
                        name: sec_name.to_string(),
                        weak: false,
                    },
                    start_off as i64,
                    arms.clone(),
                ));
                if let Some(sym_names) = rodata_syms.get(&(sec.index().0, start_off)) {
                    for sn in sym_names {
                        entry.push((
                            X86TargetRef::Sym {
                                name: sn.clone(),
                                weak: false,
                            },
                            0,
                            arms.clone(),
                        ));
                    }
                }
            }
            k = m;
        }
    }

    let mut out = Vec::with_capacity(by_span.len());
    for (idx, ((sec_idx_0, rel_off, _), (_, name, align, bytes, relocs))) in
        by_span.into_iter().enumerate()
    {
        let mut switch_tables: BTreeMap<(X86TargetRef, i64), Vec<u64>> = BTreeMap::new();
        if let Some(tbls) = elf_jump_tables_by_target.get(&name) {
            for (tref, add, arms) in tbls {
                switch_tables.insert((tref.clone(), *add), arms.clone());
            }
        }
        if let Some(sec_name) = file
            .section_by_index(object::SectionIndex(sec_idx_0))
            .ok()
            .and_then(|s| s.name().ok().map(str::to_string))
            && let Some(tbls) = elf_jump_tables_by_target.get(&sec_name)
        {
            for (tref, add, arms) in tbls {
                if arms.iter().all(|&a| a >= rel_off && a < rel_off + bytes.len() as u64) {
                    let adj: Vec<u64> = arms.iter().map(|&a| a - rel_off).collect();
                    switch_tables.insert((tref.clone(), *add), adj);
                }
            }
        }
        let ident = sanitize_lean_ident(&name);
        out.push(X86AtomInput {
            ident,
            atom_expr: None,
            atoms_ns: None,
            unit_name: unit_name.to_string(),
            atom_idx: idx as u64,
            debug_name: name.clone(),
            export_names: vec![name],
            align,
            bytes,
            relocs,
            switch_tables,
        });
    }
    Ok(out)
}

/// Filter `atoms` to those matching any requested `--fn <sym>` name (by `ident`, `debug_name`,
/// or any `ExportDef` name). When `fn_filters` is empty, returns all `atoms`.
pub fn filter_x86_atoms(
    atoms: Vec<X86AtomInput>,
    fn_filters: &[String],
) -> Result<Vec<X86AtomInput>> {
    if fn_filters.is_empty() {
        return Ok(atoms);
    }
    let mut selected = Vec::new();
    for want in fn_filters {
        let found = atoms.iter().find(|a| {
            a.ident == *want
                || a.debug_name == *want
                || a.debug_name.strip_prefix(".text.") == Some(want.as_str())
                || a.export_names.iter().any(|e| e == want)
        });
        match found {
            Some(a) => {
                if !selected.iter().any(|x: &X86AtomInput| x.ident == a.ident) {
                    selected.push(a.clone());
                }
            }
            None => {
                let avail: Vec<String> = atoms
                    .iter()
                    .map(|a| format!("{} ({})", a.ident, a.debug_name))
                    .collect();
                bail!(
                    "function `{want}` not found; available atoms: [{}]",
                    avail.join(", ")
                );
            }
        }
    }
    Ok(selected)
}

// ============================================================================
// Symbolic Mirror of `ProofLib.X86.Lowering.Cert`
// ============================================================================

fn callee_saved_idx(r: Reg64) -> Option<usize> {
    match r {
        Reg64::Rbx => Some(0),
        Reg64::Rbp => Some(1),
        Reg64::R12 => Some(2),
        Reg64::R13 => Some(3),
        Reg64::R14 => Some(4),
        Reg64::R15 => Some(5),
        _ => None,
    }
}

fn is_param_loc_valid(loc: X86Loc, fs: &X86FrameState) -> bool {
    match loc {
        X86Loc::Rsp | X86Loc::Df => false,
        X86Loc::Rbx => fs.pushed.contains(&Reg64::Rbx),
        X86Loc::Rbp => fs.pushed.contains(&Reg64::Rbp),
        X86Loc::R12 => fs.pushed.contains(&Reg64::R12),
        X86Loc::R13 => fs.pushed.contains(&Reg64::R13),
        X86Loc::R14 => fs.pushed.contains(&Reg64::R14),
        X86Loc::R15 => fs.pushed.contains(&Reg64::R15),
        _ => true,
    }
}

fn not_tls_paired(relocs: &[X86AtomReloc], r: &X86AtomReloc) -> bool {
    relocs.iter().all(|r1| {
        (r1.kind != X86RelocKindLean::Tlsgd || r.offset != r1.offset + 8)
            && (r1.kind != X86RelocKindLean::Tlsld
                || (r.offset != r1.offset + 5 && r.offset != r1.offset + 6))
    })
}

fn rip_rel_dst(rex: u8, modrm: u8) -> Option<Reg64> {
    if (rex == 0x48 || rex == 0x4C) && (modrm & 0xC7) == 0x05 {
        let dst = Reg64::from_rex_bits(rex == 0x4C, (modrm >> 3) & 0x07);
        if dst == Reg64::Rsp { None } else { Some(dst) }
    } else {
        None
    }
}

fn is_callee_saved_loc(loc: X86Loc) -> bool {
    matches!(
        loc,
        X86Loc::Rbx | X86Loc::Rbp | X86Loc::R12 | X86Loc::R13 | X86Loc::R14 | X86Loc::R15
    )
}

fn is_valid_sib_addr(addr: &MemAddr) -> bool {
    addr.seg == SegReg::None && !addr.rip_rel && !addr.addr32
}

fn mem_addr_reads(addr: &MemAddr, has_alloca: bool) -> Vec<X86Loc> {
    let mut out = Vec::new();
    if let Some(base) = addr.base
        && !(has_alloca && base == Reg64::Rsp)
    {
        out.push(base.to_loc());
    }
    if let Some((idx, _)) = addr.index {
        out.push(idx.to_loc());
    }
    out
}

fn is_plain_base_disp(addr: &MemAddr) -> Option<(Reg64, i64)> {
    if addr.seg == SegReg::None
        && addr.index.is_none()
        && !addr.rip_rel
        && !addr.addr32
        && let Some(base) = addr.base
    {
        Some((base, addr.disp))
    } else {
        None
    }
}

#[derive(Debug, Clone)]
struct SymLocs {
    map: BTreeMap<X86Loc, VarId>,
    depth: u32,
}

impl SymLocs {
    fn mk_block_entry(param_locs: &[X86Loc], fs: &X86FrameState) -> Self {
        let d = param_locs.len() as VarId;
        let mut map = BTreeMap::new();
        for (i, &loc) in param_locs.iter().enumerate() {
            map.insert(loc, d - 1 - (i as VarId));
        }
        map.insert(X86Loc::Rsp, d);
        map.insert(X86Loc::Df, d + 1);
        for (r, slot) in [
            (Reg64::Rbx, 2u32),
            (Reg64::Rbp, 3),
            (Reg64::R12, 4),
            (Reg64::R13, 5),
            (Reg64::R14, 6),
            (Reg64::R15, 7),
        ] {
            if !fs.pushed.contains(&r) {
                map.insert(r.to_loc(), d + slot);
            }
        }
        Self { map, depth: d }
    }

    fn lookup(&self, loc: X86Loc) -> Option<VarId> {
        self.map.get(&loc).copied()
    }

    fn depth(&self) -> u32 {
        self.depth
    }

    fn set(&mut self, loc: X86Loc, v: VarId) {
        self.map.insert(loc, v);
    }

    fn kill(&mut self, loc: X86Loc) {
        self.map.remove(&loc);
    }

    fn kill_var(&mut self, v: VarId) {
        self.map.retain(|_, val| *val != v);
    }

    fn shift(&mut self, n: u32) {
        for val in self.map.values_mut() {
            *val += n;
        }
        self.depth += n;
    }

    fn set_many(&mut self, updates: &[(X86Loc, VarId)]) {
        for &(l, v) in updates {
            self.set(l, v);
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn sym_alu_flags(
        &mut self,
        dst: Reg64,
        n: u32,
        v_res: VarId,
        v_cf: VarId,
        v_pf: VarId,
        v_zf: VarId,
        v_sf: VarId,
        v_of: VarId,
    ) {
        self.shift(n);
        self.kill(X86Loc::Af);
        self.set_many(&[
            (dst.to_loc(), v_res),
            (X86Loc::Cf, v_cf),
            (X86Loc::Pf, v_pf),
            (X86Loc::Zf, v_zf),
            (X86Loc::Sf, v_sf),
            (X86Loc::Of, v_of),
        ]);
    }

    fn sym_cmp_flags(&mut self, n: u32) {
        self.shift(n);
        self.kill(X86Loc::Af);
        self.set_many(&[
            (X86Loc::Cf, 5),
            (X86Loc::Zf, 4),
            (X86Loc::Sf, 3),
            (X86Loc::Of, 2),
            (X86Loc::Pf, 0),
        ]);
    }

    fn sym_cmp8_flags(&mut self, n: u32) {
        self.shift(n);
        self.kill(X86Loc::Af);
        self.set_many(&[
            (X86Loc::Cf, 4),
            (X86Loc::Zf, 3),
            (X86Loc::Sf, 2),
            (X86Loc::Of, 1),
            (X86Loc::Pf, 0),
        ]);
    }

    fn sym_test_flags(&mut self, n: u32) {
        self.shift(n);
        self.set_many(&[
            (X86Loc::Cf, 6),
            (X86Loc::Zf, 5),
            (X86Loc::Sf, 4),
            (X86Loc::Of, 3),
            (X86Loc::Pf, 1),
            (X86Loc::Af, 0),
        ]);
    }

    fn sym_test8_flags(&mut self, n: u32) {
        self.shift(n);
        self.set_many(&[
            (X86Loc::Cf, 5),
            (X86Loc::Zf, 4),
            (X86Loc::Sf, 3),
            (X86Loc::Of, 2),
            (X86Loc::Pf, 1),
            (X86Loc::Af, 0),
        ]);
    }
}

/// Mirror of `ProofLib.X86.Lowering.memAddrOps` returning `(op_chunks, n_push)`.
fn emit_mem_addr_ops(
    m: &SymLocs,
    rsp_alloca_off: Option<i64>,
    addr: &MemAddr,
    insn_off: u64,
) -> Result<(Vec<String>, u32)> {
    if !is_valid_sib_addr(addr) {
        bail!("0x{insn_off:x}: unsupported segment/RIP-rel/addr32 MemAddr `{addr:?}`");
    }
    let req = |r: Reg64| -> Result<VarId> {
        let v = m.lookup(r.to_loc()).ok_or_else(|| {
            anyhow!("0x{insn_off:x}: address register `{r:?}` is unbound for `{addr:?}`")
        })?;
        if v >= m.depth() {
            bail!(
                "0x{insn_off:x}: address register `{r:?}` maps to ghost-tail var {v} >= depth {} for `{addr:?}` (requires non-zero alloca or non-ghost binding)",
                m.depth()
            );
        }
        Ok(v)
    };
    let disp = bv64_lean(addr.disp as u64);
    match (addr.base, addr.index) {
        (Some(base), None) => {
            if base == Reg64::Rsp
                && let Some(off) = rsp_alloca_off
            {
                let off_s = render_int_lit(off);
                Ok((
                    vec![format!(
                        "[.pure (.allocaAddr 0 {off_s}) [], .pure (.const .w64 {disp}) [], .pure (.bin .add .w64) [1, 0]]"
                    )],
                    3,
                ))
            } else {
                let vb = req(base)?;
                Ok((vec![format!("baseDispOps {disp} {vb}")], 2))
            }
        }
        (Some(base), Some((idx, sc))) => {
            let vi = req(idx)?;
            let sh = sc.shift();
            if base == Reg64::Rsp
                && let Some(off) = rsp_alloca_off
            {
                let off_s = render_int_lit(off);
                if sh == 0 {
                    Ok((
                        vec![format!(
                            "[.pure (.allocaAddr 0 {off_s}) [], .pure (.bin .add .w64) [0, {}], .pure (.const .w64 {disp}) [], .pure (.bin .add .w64) [1, 0]]",
                            vi + 1
                        )],
                        4,
                    ))
                } else {
                    Ok((
                        vec![format!(
                            "[.pure (.allocaAddr 0 {off_s}) [], .pure (.const .w64 {}) [], .pure (.bin .shl .w64) [{}, 0], .pure (.bin .add .w64) [2, 0], .pure (.const .w64 {disp}) [], .pure (.bin .add .w64) [1, 0]]",
                            bv64_lean(sh as u64),
                            vi + 2
                        )],
                        6,
                    ))
                }
            } else {
                let vb = req(base)?;
                if sh == 0 {
                    Ok((
                        vec![format!(
                            "[.pure (.bin .add .w64) [{vb}, {vi}], .pure (.const .w64 {disp}) [], .pure (.bin .add .w64) [1, 0]]"
                        )],
                        3,
                    ))
                } else {
                    Ok((
                        vec![format!(
                            "[.pure (.const .w64 {}) [], .pure (.bin .shl .w64) [{}, 0], .pure (.bin .add .w64) [{}, 0], .pure (.const .w64 {disp}) [], .pure (.bin .add .w64) [1, 0]]",
                            bv64_lean(sh as u64),
                            vi + 1,
                            vb + 2
                        )],
                        5,
                    ))
                }
            }
        }
        (None, Some((idx, sc))) => {
            let vi = req(idx)?;
            let sh = sc.shift();
            if sh == 0 {
                Ok((
                    vec![format!(
                        "[.pure (.const .w64 {disp}) [], .pure (.bin .add .w64) [{}, 0]]",
                        vi + 1
                    )],
                    2,
                ))
            } else {
                Ok((
                    vec![format!(
                        "[.pure (.const .w64 {}) [], .pure (.bin .shl .w64) [{}, 0], .pure (.const .w64 {disp}) [], .pure (.bin .add .w64) [1, 0]]",
                        bv64_lean(sh as u64),
                        vi + 1
                    )],
                    4,
                ))
            }
        }
        (None, None) => Ok((vec![format!("[.pure (.const .w64 {disp}) []]")], 1)),
    }
}

/// Mirror of `ProofLib.X86.Lowering.consumeUndefLocs`: for each location in `locs`, if unbound
/// and valid under `fs`, emit `[.undef ty]` and bind it to VarId `0`.
fn materialize_undef_locs(
    m: &mut SymLocs,
    depth: &mut u32,
    fs: &X86FrameState,
    locs: &[X86Loc],
    op_chunks: &mut Vec<String>,
    op_count: &mut usize,
    site_desc: &str,
) -> Result<()> {
    for &loc in locs {
        match m.lookup(loc) {
            Some(v) if v < *depth => {}
            Some(v) => {
                if !is_param_loc_valid(loc, fs) {
                    bail!("{site_desc}: location `{loc:?}` maps to ghost-tail var {v} >= depth {}", *depth);
                }
                op_chunks.push(format!("[.undef ({})]", ty_lean(loc.ty())));
                *op_count += 1;
                m.shift(1);
                m.set(loc, 0);
                *depth += 1;
            }
            None => {
                if !is_param_loc_valid(loc, fs) {
                    bail!("{site_desc}: unbound location `{loc:?}` is not valid under frame {fs:?}");
                }
                op_chunks.push(format!("[.undef ({})]", ty_lean(loc.ty())));
                *op_count += 1;
                m.shift(1);
                m.set(loc, 0);
                *depth += 1;
            }
        }
    }
    Ok(())
}

/// Mirror of `ProofLib.X86.V4.condCodeEval` returning `(ops_lean, n_push, cond_var)`.
fn cond_code_eval(cc: CondCode, m: &SymLocs) -> Result<(Vec<String>, u32, VarId)> {
    let req = |loc: X86Loc| -> Result<VarId> {
        m.lookup(loc)
            .ok_or_else(|| anyhow!("condition code `{cc:?}` requires bound flag `{loc:?}`"))
    };
    let res = match cc {
        CondCode::O => (vec![], 0, req(X86Loc::Of)?),
        CondCode::No => (vec![format!(".pure .boolNot [{}]", req(X86Loc::Of)?)], 1, 0),
        CondCode::B => (vec![], 0, req(X86Loc::Cf)?),
        CondCode::Ae => (vec![format!(".pure .boolNot [{}]", req(X86Loc::Cf)?)], 1, 0),
        CondCode::E => (vec![], 0, req(X86Loc::Zf)?),
        CondCode::Ne => (vec![format!(".pure .boolNot [{}]", req(X86Loc::Zf)?)], 1, 0),
        CondCode::Be => {
            let cf = req(X86Loc::Cf)?;
            let zf = req(X86Loc::Zf)?;
            (vec![format!(".pure .boolOr [{cf}, {zf}]")], 1, 0)
        }
        CondCode::A => {
            let cf = req(X86Loc::Cf)?;
            let zf = req(X86Loc::Zf)?;
            (
                vec![
                    format!(".pure .boolOr [{cf}, {zf}]"),
                    ".pure .boolNot [0]".to_string(),
                ],
                2,
                0,
            )
        }
        CondCode::S => (vec![], 0, req(X86Loc::Sf)?),
        CondCode::Ns => (vec![format!(".pure .boolNot [{}]", req(X86Loc::Sf)?)], 1, 0),
        CondCode::P => (vec![], 0, req(X86Loc::Pf)?),
        CondCode::Np => (vec![format!(".pure .boolNot [{}]", req(X86Loc::Pf)?)], 1, 0),
        CondCode::L => {
            let sf = req(X86Loc::Sf)?;
            let of = req(X86Loc::Of)?;
            (vec![format!(".pure .boolXor [{sf}, {of}]")], 1, 0)
        }
        CondCode::Ge => {
            let sf = req(X86Loc::Sf)?;
            let of = req(X86Loc::Of)?;
            (
                vec![
                    format!(".pure .boolXor [{sf}, {of}]"),
                    ".pure .boolNot [0]".to_string(),
                ],
                2,
                0,
            )
        }
        CondCode::Le => {
            let zf = req(X86Loc::Zf)?;
            let sf = req(X86Loc::Sf)?;
            let of = req(X86Loc::Of)?;
            (
                vec![
                    format!(".pure .boolXor [{sf}, {of}]"),
                    format!(".pure .boolOr [{}, 0]", zf + 1),
                ],
                2,
                0,
            )
        }
        CondCode::G => {
            let zf = req(X86Loc::Zf)?;
            let sf = req(X86Loc::Sf)?;
            let of = req(X86Loc::Of)?;
            (
                vec![
                    format!(".pure .boolXor [{sf}, {of}]"),
                    format!(".pure .boolOr [{}, 0]", zf + 1),
                    ".pure .boolNot [0]".to_string(),
                ],
                3,
                0,
            )
        }
    };
    Ok(res)
}

fn cond_code_flag_reads(cc: CondCode) -> Vec<X86Loc> {
    match cc {
        CondCode::O | CondCode::No => vec![X86Loc::Of],
        CondCode::B | CondCode::Ae => vec![X86Loc::Cf],
        CondCode::E | CondCode::Ne => vec![X86Loc::Zf],
        CondCode::Be | CondCode::A => vec![X86Loc::Cf, X86Loc::Zf],
        CondCode::S | CondCode::Ns => vec![X86Loc::Sf],
        CondCode::P | CondCode::Np => vec![X86Loc::Pf],
        CondCode::L | CondCode::Ge => vec![X86Loc::Sf, X86Loc::Of],
        CondCode::Le | CondCode::G => vec![X86Loc::Zf, X86Loc::Sf, X86Loc::Of],
    }
}

/// Mirror of `ProofLib.X86.Lowering.Disp32MemOp`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Disp32MemOp {
    Mov64,
    Mov32,
    MovzxB8_32,
    MovzxB8_64,
    MovzxW16_32,
    MovzxW16_64,
    MovsxB8_32,
    MovsxB8_64,
    MovsxW16_32,
    MovsxW16_64,
    Movsxd64,
    Lea64,
    Lea32,
    SseMovapsLoad,
    SseMovupsLoad,
    Div32,
}

/// Mirror of `ProofLib.X86.Lowering.Disp32MemInfo`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Disp32MemInfo {
    op: Disp32MemOp,
    dst_gpr: Reg64,
    dst_xmm: XmmReg,
    base: Option<Reg64>,
    index: Option<(Reg64, Scale)>,
    rip_rel: bool,
}

/// Detected relocated data-reference site matching `Cert.lean.checkDataRefSite`.
#[derive(Debug, Clone)]
enum DetectedDataRef<'a> {
    Pc32Lea {
        reloc: &'a X86AtomReloc,
        dst: Reg64,
        is_got: bool,
    },
    Abs32MovImm {
        reloc: &'a X86AtomReloc,
        dst: Reg64,
    },
    Disp32Mem {
        reloc: &'a X86AtomReloc,
        kind: X86DataRefKind,
        info: Disp32MemInfo,
    },
    Disp32Ext {
        reloc: &'a X86AtomReloc,
        kind: X86DataRefKind,
        info: Disp32ExtInfo,
    },
    Abs32sMovMemImm {
        reloc: &'a X86AtomReloc,
        sz: OpSize,
        addr: MemAddr,
    },
    CallIndMem {
        reloc: &'a X86AtomReloc,
        kind: X86DataRefKind,
        base: Option<Reg64>,
        index: Option<(Reg64, Scale)>,
        is_rip_rel: bool,
    },
}

fn reloc_span_start_in_bytes(bytes: &[u8], r: &X86AtomReloc) -> u64 {
    if r.kind.is_got_pc_rel() {
        if r.offset >= 2 && bytes.get((r.offset - 2) as usize) == Some(&0xFF) {
            r.offset - 2
        } else {
            r.offset.saturating_sub(3)
        }
    } else {
        r.offset
    }
}

fn reloc_span_start(r: &X86AtomReloc) -> u64 {
    if r.kind.is_got_pc_rel() {
        r.offset.saturating_sub(2)
    } else {
        r.offset
    }
}

fn reloc_span_end(r: &X86AtomReloc) -> u64 {
    r.offset
        + if matches!(r.kind, X86RelocKindLean::Abs64 | X86RelocKindLean::Dtpoff64) {
            8
        } else {
            4
        }
}

fn slice_has_no_reloc(relocs: &[X86AtomReloc], off: u64, len: u64) -> bool {
    relocs
        .iter()
        .all(|r| off + len <= reloc_span_start(r) || reloc_span_end(r) <= off)
}

fn abs32_mov_imm_dst(bytes: &[u8]) -> Option<(Reg64, u64)> {
    if bytes.len() == 5 && (0xB8..=0xBF).contains(&bytes[0]) {
        let dst = Reg64::from_rex_bits(false, bytes[0] & 0x07);
        if dst == Reg64::Rsp {
            None
        } else {
            Some((dst, 1))
        }
    } else if bytes.len() == 6
        && (bytes[0] == 0x40 || bytes[0] == 0x41)
        && (0xB8..=0xBF).contains(&bytes[1])
    {
        let dst = Reg64::from_rex_bits(bytes[0] == 0x41, bytes[1] & 0x07);
        if dst == Reg64::Rsp {
            None
        } else {
            Some((dst, 2))
        }
    } else {
        None
    }
}

type ModrmSibTuple = (u8, Option<Reg64>, Option<(Reg64, Scale)>);

fn parse_disp32_modrm_sib(
    rex_x: bool,
    rex_b: bool,
    is_rip_rel: bool,
    tail: &[u8],
) -> Option<ModrmSibTuple> {
    match tail {
        [modrm] => {
            let mod_bits = (modrm >> 6) & 0x03;
            let reg_bits = (modrm >> 3) & 0x07;
            let rm_bits = modrm & 0x07;
            if is_rip_rel {
                if mod_bits == 0 && rm_bits == 5 {
                    Some((reg_bits, None, None))
                } else {
                    None
                }
            } else if mod_bits == 2 && rm_bits != 4 {
                Some((reg_bits, Some(Reg64::from_rex_bits(rex_b, rm_bits)), None))
            } else {
                None
            }
        }
        [modrm, sib] => {
            if is_rip_rel {
                return None;
            }
            let mod_bits = (modrm >> 6) & 0x03;
            let reg_bits = (modrm >> 3) & 0x07;
            let rm_bits = modrm & 0x07;
            let scale = Scale::from_bits2((sib >> 6) & 0x03);
            let idx_bits = (sib >> 3) & 0x07;
            let base_bits = sib & 0x07;
            let idx = if idx_bits == 4 && !rex_x {
                None
            } else {
                Some((Reg64::from_rex_bits(rex_x, idx_bits), scale))
            };
            if rm_bits == 4 && mod_bits == 0 && base_bits == 5 {
                Some((reg_bits, None, idx))
            } else if rm_bits == 4 && mod_bits == 2 {
                Some((reg_bits, Some(Reg64::from_rex_bits(rex_b, base_bits)), idx))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn parse_disp32_mem_pfx(pfx: &[u8], is_rip_rel: bool) -> Option<Disp32MemInfo> {
    let (rex_w, rex_r, rex_x, rex_b, rest) = match pfx {
        [b, bs @ ..] if (b & 0xF0) == 0x40 => (
            (b & 0x08) != 0,
            (b & 0x04) != 0,
            (b & 0x02) != 0,
            (b & 0x01) != 0,
            bs,
        ),
        _ => (false, false, false, false, pfx),
    };
    let mk_gpr = |op, dst_gpr, base, index, rip_rel| Disp32MemInfo {
        op,
        dst_gpr,
        dst_xmm: XmmReg(0),
        base,
        index,
        rip_rel,
    };
    match rest {
        [0x8B, tail @ ..] => {
            let (reg_bits, base, index) = parse_disp32_modrm_sib(rex_x, rex_b, is_rip_rel, tail)?;
            let dst = Reg64::from_rex_bits(rex_r, reg_bits);
            if dst == Reg64::Rsp {
                None
            } else {
                let op = if rex_w {
                    Disp32MemOp::Mov64
                } else {
                    Disp32MemOp::Mov32
                };
                Some(mk_gpr(op, dst, base, index, is_rip_rel))
            }
        }
        [0x8D, tail @ ..] => {
            if is_rip_rel {
                return None;
            }
            let (reg_bits, base, index) = parse_disp32_modrm_sib(rex_x, rex_b, false, tail)?;
            let dst = Reg64::from_rex_bits(rex_r, reg_bits);
            if dst == Reg64::Rsp {
                None
            } else {
                let op = if rex_w {
                    Disp32MemOp::Lea64
                } else {
                    Disp32MemOp::Lea32
                };
                Some(mk_gpr(op, dst, base, index, false))
            }
        }
        [0x63, tail @ ..] => {
            if !rex_w {
                return None;
            }
            let (reg_bits, base, index) = parse_disp32_modrm_sib(rex_x, rex_b, is_rip_rel, tail)?;
            let dst = Reg64::from_rex_bits(rex_r, reg_bits);
            if dst == Reg64::Rsp {
                None
            } else {
                Some(mk_gpr(Disp32MemOp::Movsxd64, dst, base, index, is_rip_rel))
            }
        }
        [0xF7, tail @ ..] => {
            if rex_w {
                return None;
            }
            let (reg_bits, base, index) = parse_disp32_modrm_sib(rex_x, rex_b, is_rip_rel, tail)?;
            if reg_bits == 6 {
                Some(mk_gpr(Disp32MemOp::Div32, Reg64::Rax, base, index, is_rip_rel))
            } else {
                None
            }
        }
        [0x0F, op2, tail @ ..] => {
            let (reg_bits, base, index) = parse_disp32_modrm_sib(rex_x, rex_b, is_rip_rel, tail)?;
            match *op2 {
                0x28 => Some(Disp32MemInfo {
                    op: Disp32MemOp::SseMovapsLoad,
                    dst_gpr: Reg64::Rax,
                    dst_xmm: XmmReg::from_rex_bits(rex_r, reg_bits),
                    base,
                    index,
                    rip_rel: is_rip_rel,
                }),
                0x10 => Some(Disp32MemInfo {
                    op: Disp32MemOp::SseMovupsLoad,
                    dst_gpr: Reg64::Rax,
                    dst_xmm: XmmReg::from_rex_bits(rex_r, reg_bits),
                    base,
                    index,
                    rip_rel: is_rip_rel,
                }),
                0xB6 | 0xB7 | 0xBE | 0xBF => {
                    let dst = Reg64::from_rex_bits(rex_r, reg_bits);
                    if dst == Reg64::Rsp {
                        return None;
                    }
                    let op = match (*op2, rex_w) {
                        (0xB6, true) => Disp32MemOp::MovzxB8_64,
                        (0xB6, false) => Disp32MemOp::MovzxB8_32,
                        (0xB7, true) => Disp32MemOp::MovzxW16_64,
                        (0xB7, false) => Disp32MemOp::MovzxW16_32,
                        (0xBE, true) => Disp32MemOp::MovsxB8_64,
                        (0xBE, false) => Disp32MemOp::MovsxB8_32,
                        (0xBF, true) => Disp32MemOp::MovsxW16_64,
                        (0xBF, false) => Disp32MemOp::MovsxW16_32,
                        _ => unreachable!(),
                    };
                    Some(mk_gpr(op, dst, base, index, is_rip_rel))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// Detect whether `ins` is a relocated callee site (`call rel32`, tail `jmp rel32`, or
/// 6-byte `FF 15 <disp32>` `GOTPCREL*` indirect call).
/// Returns `(reloc, is_tail, is_got)`.
fn detect_callee_reloc<'a>(
    ins: &DecodedX86Insn,
    relocs: &'a [X86AtomReloc],
) -> Option<(&'a X86AtomReloc, bool, bool)> {
    if ins.bytes.len() == 5 {
        let is_tail = match ins.bytes[0] {
            0xE8 => false,
            0xE9 => true,
            _ => return None,
        };
        let reloc_off = ins.off + 1;
        let r = relocs.iter().find(|r| {
            r.offset == reloc_off && r.kind.is_pc32_or_plt32() && not_tls_paired(relocs, r)
        })?;
        return Some((r, is_tail, false));
    }
    if ins.bytes.len() == 6 && ins.bytes[0] == 0xFF && ins.bytes[1] == 0x15 {
        let reloc_off = ins.off + 2;
        let r = relocs.iter().find(|r| {
            r.offset == reloc_off
                && r.kind.is_got_pc_rel()
                && r.addend == -4
                && not_tls_paired(relocs, r)
        })?;
        return Some((r, false, true));
    }
    None
}

/// Detect a non-relocated self-recursive `call rel32` (`E8 <disp32>`, 5 bytes, no overlapping relocs)
/// targeting entry offset `0` of the same atom. Returns `(reloc_off, addend)` (`addend = -4`).
fn detect_local_self_call(ins: &DecodedX86Insn, relocs: &[X86AtomReloc]) -> Option<(u64, i64)> {
    if ins.bytes.len() == 5
        && ins.bytes[0] == 0xE8
        && slice_has_no_reloc(relocs, ins.off, 5)
    {
        let disp =
            i32::from_le_bytes([ins.bytes[1], ins.bytes[2], ins.bytes[3], ins.bytes[4]]) as i64;
        let tgt_off = (ins.next_off() as i64).wrapping_add(disp);
        if tgt_off == 0 {
            return Some((ins.off + 1, -4));
        }
    }
    None
}

/// Detect whether `ins` is a relocated data-reference site (`pc32Lea`, `abs32MovImm`,
/// `abs32sDisp`, `pc32Load`, `abs32sDispExt`, `pc32DispExt`, or `abs32sMovMemImm`).
fn detect_data_ref_reloc<'a>(
    ins: &DecodedX86Insn,
    relocs: &'a [X86AtomReloc],
) -> Option<DetectedDataRef<'a>> {
    let next_off = ins.next_off();
    // 1. 7-byte RIP-relative `lea` (PC32) or GOT `mov` (GOTPCREL*)
    if ins.bytes.len() == 7
        && let Some(dst) = rip_rel_dst(ins.bytes[0], ins.bytes[2])
    {
        let reloc_off = ins.off + 3;
        match ins.bytes[1] {
            0x8D => {
                if slice_has_no_reloc(relocs, ins.off, 3)
                    && let Some(r) = relocs.iter().find(|r| {
                        r.offset == reloc_off
                            && r.kind.is_pc32_or_plt32()
                            && not_tls_paired(relocs, r)
                    })
                {
                    return Some(DetectedDataRef::Pc32Lea {
                        reloc: r,
                        dst,
                        is_got: false,
                    });
                }
            }
            0x8B => {
                if let Some(r) = relocs.iter().find(|r| {
                    r.offset == reloc_off
                        && r.kind.is_got_pc_rel()
                        && r.addend == -4
                        && not_tls_paired(relocs, r)
                }) && relocs.iter().all(|r2| {
                    r2.offset == reloc_off
                        || reloc_span_end(r2) <= ins.off
                        || next_off <= reloc_span_start(r2)
                }) {
                    return Some(DetectedDataRef::Pc32Lea {
                        reloc: r,
                        dst,
                        is_got: true,
                    });
                }
            }
            _ => {}
        }
    }

    // 2. 5/6-byte `mov r32, imm32` with `R_X86_64_32` (`abs32MovImm`)
    if let Some((dst, pfx_len)) = abs32_mov_imm_dst(&ins.bytes) {
        let reloc_off = ins.off + pfx_len;
        if slice_has_no_reloc(relocs, ins.off, pfx_len)
            && let Some(r) = relocs.iter().find(|r| {
                r.offset == reloc_off
                    && r.kind == X86RelocKindLean::Abs32
                    && not_tls_paired(relocs, r)
            })
        {
            return Some(DetectedDataRef::Abs32MovImm { reloc: r, dst });
        }
    }

    // 3. Trailing-`disp32` memory instruction with `R_X86_64_32S` (`abs32sDisp`) or
    //    `R_X86_64_PC32`/`PLT32` (`pc32Load`), plus Wave 3 `abs32sMovMemImm` & `abs32sDispExt`
    if ins.bytes.len() >= 5 && ins.bytes.len() <= 15 {
        let pfx_len = ins.bytes.len() - 4;
        let reloc_off = ins.off + (pfx_len as u64);
        if slice_has_no_reloc(relocs, ins.off, pfx_len as u64)
            && let Some(r) = relocs.iter().find(|r| {
                r.offset == reloc_off
                    && (r.kind == X86RelocKindLean::Abs32s || r.kind.is_pc32_or_plt32())
                    && not_tls_paired(relocs, r)
            })
        {
            let is_rip_rel = r.kind != X86RelocKindLean::Abs32s;
            if let Some(info) = parse_disp32_mem_pfx(&ins.bytes[..pfx_len], is_rip_rel) {
                let kind = if is_rip_rel {
                    X86DataRefKind::Pc32Load
                } else {
                    X86DataRefKind::Abs32sDisp
                };
                return Some(DetectedDataRef::Disp32Mem {
                    reloc: r,
                    kind,
                    info,
                });
            }
            if !is_rip_rel {
                if let Some((sz, addr)) = parse_abs32s_mov_mem_imm(&ins.bytes[..pfx_len]) {
                    return Some(DetectedDataRef::Abs32sMovMemImm { reloc: r, sz, addr });
                }
                if let Some(info) = parse_disp32_ext(&ins.bytes[..pfx_len], &[], false) {
                    return Some(DetectedDataRef::Disp32Ext {
                        reloc: r,
                        kind: X86DataRefKind::Abs32sDispExt,
                        info,
                    });
                }
            }
            if let Some((base, index)) = parse_call_ind_disp32(&ins.bytes[..pfx_len], is_rip_rel) {
                let kind = if is_rip_rel {
                    X86DataRefKind::Pc32CallInd
                } else {
                    X86DataRefKind::Abs32sCallInd
                };
                return Some(DetectedDataRef::CallIndMem {
                    reloc: r,
                    kind,
                    base,
                    index,
                    is_rip_rel,
                });
            }
        }

        // 4. General RIP-relative `disp32` (+ optional trailing immediate) with PC32/PLT32 (`pc32DispExt`)
        for r in relocs {
            if r.kind.is_pc32_or_plt32()
                && r.offset > ins.off
                && r.offset + 4 <= next_off
                && not_tls_paired(relocs, r)
            {
                let pfx_len = (r.offset - ins.off) as usize;
                let suf_start = pfx_len + 4;
                let suf_len = next_off - (r.offset + 4);
                if slice_has_no_reloc(relocs, ins.off, pfx_len as u64)
                    && slice_has_no_reloc(relocs, r.offset + 4, suf_len)
                    && let Some(info) =
                        parse_disp32_ext(&ins.bytes[..pfx_len], &ins.bytes[suf_start..], true)
                {
                    return Some(DetectedDataRef::Disp32Ext {
                        reloc: r,
                        kind: X86DataRefKind::Pc32DispExt,
                        info,
                    });
                }
            }
        }
    }

    None
}

/// Detect whether `ins` is a dense switch jump-table dispatch (`jmp qword [idx*8 + tbl_sym]`)
/// backed by a known jump table in `switch_tables`.
fn detect_switch_site<'a>(
    ins: &DecodedX86Insn,
    relocs: &'a [X86AtomReloc],
    switch_tables: &BTreeMap<(X86TargetRef, i64), Vec<u64>>,
) -> Option<(&'a X86AtomReloc, Reg64, Vec<u64>)> {
    if ins.bytes.len() < 5 || ins.bytes.len() > 15 {
        return None;
    }
    let pfx_len = ins.bytes.len() - 4;
    let reloc_off = ins.off + (pfx_len as u64);
    if !slice_has_no_reloc(relocs, ins.off, pfx_len as u64) {
        return None;
    }
    let idx_reg = parse_jmp_ind_table_pfx(&ins.bytes[..pfx_len])?;
    let r = relocs.iter().find(|r| {
        r.offset == reloc_off && r.kind == X86RelocKindLean::Abs32s && not_tls_paired(relocs, r)
    })?;
    let arms = switch_tables
        .get(&(r.target.clone(), r.addend))
        .or_else(|| match &r.target {
            X86TargetRef::Atom { id_expr, sec_off } if *sec_off == 0 && r.addend >= 0 => {
                switch_tables.get(&(
                    X86TargetRef::Atom {
                        id_expr: id_expr.clone(),
                        sec_off: r.addend as u64,
                    },
                    0,
                ))
            }
            X86TargetRef::Atom { id_expr, sec_off } if *sec_off > 0 && r.addend == 0 => {
                switch_tables.get(&(
                    X86TargetRef::Atom {
                        id_expr: id_expr.clone(),
                        sec_off: 0,
                    },
                    *sec_off as i64,
                ))
            }
            _ => None,
        })?;
    Some((r, idx_reg, arms.clone()))
}

fn is_trap_block(blk: &MachBlock<DecodedX86Insn>) -> bool {
    blk.insns
        .last()
        .is_some_and(|ins| matches!(ins.instr, X86Instr::Trap))
}

/// Forward dataflow over CFG to compute exact entry `X86FrameState` for every reachable block
/// (`None` for unreachable blocks such as dead alignment padding) and `frameSize`.
fn compute_block_frames(
    cfg: &MachCfg<DecodedX86Insn, X86Loc>,
    relocs: &[X86AtomReloc],
    switch_tables: &BTreeMap<(X86TargetRef, i64), Vec<u64>>,
    off_to_blk: &BTreeMap<u64, BlockId>,
) -> Result<(Vec<Option<X86FrameState>>, usize)> {
    let n = cfg.blocks.len();
    let mut entry_frames: Vec<Option<X86FrameState>> = vec![None; n];
    let entry_idx = cfg.entry as usize;
    entry_frames[entry_idx] = Some(X86FrameState::default());

    let mut queue = VecDeque::new();
    queue.push_back(entry_idx);
    let mut max_frame_size = 0usize;

    while let Some(bi) = queue.pop_front() {
        let mut fs = entry_frames[bi].clone().unwrap_or_default();
        max_frame_size = max_frame_size.max(fs.total_off());
        let blk = &cfg.blocks[bi];
        if is_trap_block(blk) {
            continue;
        }

        for ins in &blk.insns {
            if detect_callee_reloc(ins, relocs).is_some()
                || detect_local_self_call(ins, relocs).is_some()
                || detect_data_ref_reloc(ins, relocs).is_some()
                || detect_switch_site(ins, relocs, switch_tables).is_some()
            {
                continue;
            }
            match &ins.instr {
                X86Instr::Push {
                    sz: OpSize::Q64,
                    src: Operand::Rm(RmOperand::Reg64(r)),
                } => {
                    if fs.frame_bytes == 0 {
                        if callee_saved_idx(*r).is_none() {
                            // Caller-saved scratch `push r` (8-byte stack alignment).
                            fs.frame_bytes = 8;
                            max_frame_size = max_frame_size.max(fs.total_off());
                        } else {
                            if fs.pushed.contains(r) {
                                bail!(
                                    "0x{:x}: duplicate `push {:?}` is unsupported by Cert.lean",
                                    ins.off,
                                    r
                                );
                            }
                            fs.pushed.insert(0, *r);
                            max_frame_size = max_frame_size.max(fs.total_off());
                        }
                    } else {
                        // Stack-argument `push r` inside active local frame (`allocSz > 0`).
                        fs.frame_bytes += 8;
                        max_frame_size = max_frame_size.max(fs.total_off());
                    }
                }
                X86Instr::Pop {
                    sz: OpSize::Q64,
                    dst: RmOperand::Reg64(r),
                } => {
                    if callee_saved_idx(*r).is_some() {
                        if fs.frame_bytes != 0 {
                            bail!(
                                "0x{:x}: `pop {:?}` while frameBytes={} != 0",
                                ins.off,
                                r,
                                fs.frame_bytes
                            );
                        }
                        match fs.pushed.first().copied() {
                            Some(top) if top == *r => {
                                fs.pushed.remove(0);
                            }
                            other => bail!(
                                "0x{:x}: `pop {:?}` does not match LIFO pushed top `{:?}`",
                                ins.off,
                                r,
                                other
                            ),
                        }
                    } else if fs.frame_bytes >= 8 && *r != Reg64::Rsp {
                        // Caller-saved scratch / alloca 8-byte `pop r` (`push rax; ...; pop rcx; ret`).
                        fs.frame_bytes -= 8;
                    } else {
                        bail!(
                            "0x{:x}: unsupported scratch `pop {:?}` while frameBytes={}",
                            ins.off,
                            r,
                            fs.frame_bytes
                        );
                    }
                }
                X86Instr::Alu {
                    op: AluOp::Sub,
                    sz: OpSize::Q64,
                    dst: RmOperand::Reg64(Reg64::Rsp),
                    src: Operand::Imm(imm),
                } => {
                    let imm_sz = *imm as usize;
                    fs.frame_bytes = fs.frame_bytes.saturating_add(imm_sz);
                    max_frame_size = max_frame_size.max(fs.total_off());
                }
                X86Instr::Alu {
                    op: AluOp::Add,
                    sz: OpSize::Q64,
                    dst: RmOperand::Reg64(Reg64::Rsp),
                    src: Operand::Imm(imm),
                } => {
                    let imm_sz = *imm as usize;
                    if imm_sz > fs.frame_bytes {
                        bail!(
                            "0x{:x}: `add rsp, 0x{imm:x}` exceeds active frameBytes={}",
                            ins.off,
                            fs.frame_bytes
                        );
                    }
                    fs.frame_bytes -= imm_sz;
                }
                _ => {}
            }
        }

        // Propagate `fs` to successor blocks.
        let succs = block_successors(blk, relocs, switch_tables, off_to_blk);
        for succ in succs {
            let si = succ as usize;
            match &entry_frames[si] {
                None => {
                    entry_frames[si] = Some(fs.clone());
                    queue.push_back(si);
                }
                Some(prev) => {
                    if prev != &fs {
                        bail!(
                            "inconsistent stack frame state entering block {si} (0x{:x}): {:?} vs {:?}",
                            cfg.blocks[si].start_off,
                            prev,
                            fs
                        );
                    }
                }
            }
        }
    }

    Ok((entry_frames, max_frame_size))
}

/// Prune unreachable blocks (such as dead alignment-padding `nop` blocks after unconditional
/// `jmp`/`ret`) from `cfg` using reachability from `compute_block_frames`, remapping block IDs
/// densely (`0..reachable.len()`).
fn prune_unreachable_blocks(
    cfg: &MachCfg<DecodedX86Insn, X86Loc>,
    entry_frames: Vec<Option<X86FrameState>>,
) -> (
    MachCfg<DecodedX86Insn, X86Loc>,
    Vec<X86FrameState>,
    BTreeMap<u64, BlockId>,
) {
    let mut new_blocks = Vec::new();
    let mut new_frames = Vec::new();
    let mut new_off_to_blk = BTreeMap::new();
    let mut new_entry: BlockId = 0;

    for (old_bi, (mb, frame_opt)) in cfg.blocks.iter().zip(entry_frames).enumerate() {
        let Some(fs) = frame_opt else {
            continue;
        };
        let new_id = new_blocks.len() as BlockId;
        if old_bi == cfg.entry as usize {
            new_entry = new_id;
        }
        let mut cloned = mb.clone();
        cloned.id = new_id;
        new_off_to_blk.insert(cloned.start_off, new_id);
        new_blocks.push(cloned);
        new_frames.push(fs);
    }

    let pruned_cfg = MachCfg {
        entry: new_entry,
        blocks: new_blocks,
        ..cfg.clone()
    };
    (pruned_cfg, new_frames, new_off_to_blk)
}

/// Detect whether the function's local stack frame (or SysV 128-byte leaf red zone) should be
/// exposed as a singleton V4 `allocaId 0` (matching `ProofLib.X86.Lowering.Cert.certAllocaSize`
/// and `frameStateOk`). Returns `(alloca_size, effective_frame_size)`.
fn detect_alloca_size(
    cfg: &MachCfg<DecodedX86Insn, X86Loc>,
    relocs: &[X86AtomReloc],
    switch_tables: &BTreeMap<(X86TargetRef, i64), Vec<u64>>,
    frames: &[X86FrameState],
    frame_size: usize,
) -> (usize, usize) {
    let mut takes_rsp_addr = false;
    let mut uses_neg_frame_addr = false;
    let mut uses_red_zone_below_rsp = false;
    let mut rbp_from_rsp0: Option<usize> = None;
    let mut has_tail = false;
    let mut has_any_call = false;
    let mut has_scratch_pop = false;
    let mut has_scratch_push_at_zero = false;
    let mut has_stack_arg_or_nested_sub = false;
    let mut calls_at_full_frame = true;
    let mut max_frame_bytes = 0usize;
    let mut active_pushed_counts: BTreeSet<usize> = BTreeSet::new();

    for (bi, blk) in cfg.blocks.iter().enumerate() {
        let mut fs = frames[bi].clone();
        max_frame_bytes = max_frame_bytes.max(fs.frame_bytes);
        if fs.frame_bytes > 0 {
            active_pushed_counts.insert(fs.pushed.len());
        }
        for ins in &blk.insns {
            if let Some((_, is_tail, _)) = detect_callee_reloc(ins, relocs) {
                has_any_call = true;
                if is_tail {
                    has_tail = true;
                } else if fs.total_off() != frame_size {
                    calls_at_full_frame = false;
                }
                continue;
            }
            if detect_local_self_call(ins, relocs).is_some() {
                has_any_call = true;
                if fs.total_off() != frame_size {
                    calls_at_full_frame = false;
                }
                continue;
            }
            if let Some(dref) = detect_data_ref_reloc(ins, relocs) {
                match dref {
                    DetectedDataRef::Disp32Mem { info, .. }
                        if !info.rip_rel && info.base == Some(Reg64::Rsp) =>
                    {
                        takes_rsp_addr = true;
                    }
                    DetectedDataRef::Disp32Ext { info, .. }
                        if !info.rip_rel && info.base == Some(Reg64::Rsp) =>
                    {
                        takes_rsp_addr = true;
                    }
                    DetectedDataRef::Abs32sMovMemImm { addr, .. }
                        if addr.base == Some(Reg64::Rsp) =>
                    {
                        takes_rsp_addr = true;
                    }
                    DetectedDataRef::CallIndMem {
                        base, is_rip_rel, ..
                    } => {
                        has_any_call = true;
                        if fs.total_off() != frame_size {
                            calls_at_full_frame = false;
                        }
                        if !is_rip_rel && base == Some(Reg64::Rsp) {
                            takes_rsp_addr = true;
                        }
                    }
                    _ => {}
                }
                continue;
            }
            if detect_switch_site(ins, relocs, switch_tables).is_some() {
                continue;
            }
            match &ins.instr {
                X86Instr::CallInd { target } => {
                    has_any_call = true;
                    if fs.total_off() != frame_size {
                        calls_at_full_frame = false;
                    }
                    if let RmOperand::Mem(addr) = target
                        && addr.base == Some(Reg64::Rsp)
                    {
                        takes_rsp_addr = true;
                    }
                }
                X86Instr::Push {
                    sz: OpSize::Q64,
                    src: Operand::Rm(RmOperand::Reg64(r)),
                } => {
                    if fs.frame_bytes == 0 {
                        if callee_saved_idx(*r).is_none() {
                            has_scratch_push_at_zero = true;
                            active_pushed_counts.insert(fs.pushed.len());
                            fs.frame_bytes = 8;
                            max_frame_bytes = max_frame_bytes.max(fs.frame_bytes);
                        } else {
                            fs.pushed.insert(0, *r);
                        }
                    } else {
                        has_stack_arg_or_nested_sub = true;
                        active_pushed_counts.insert(fs.pushed.len());
                        fs.frame_bytes += 8;
                        max_frame_bytes = max_frame_bytes.max(fs.frame_bytes);
                    }
                }
                X86Instr::Pop {
                    sz: OpSize::Q64,
                    dst: RmOperand::Reg64(r),
                } => {
                    if callee_saved_idx(*r).is_some() {
                        if !fs.pushed.is_empty() {
                            fs.pushed.remove(0);
                        }
                    } else {
                        has_scratch_pop = true;
                        fs.frame_bytes = fs.frame_bytes.saturating_sub(8);
                    }
                }
                X86Instr::Alu {
                    op: AluOp::Sub,
                    sz: OpSize::Q64,
                    dst: RmOperand::Reg64(Reg64::Rsp),
                    src: Operand::Imm(imm),
                } => {
                    let sz = *imm as usize;
                    if fs.frame_bytes > 0 {
                        has_stack_arg_or_nested_sub = true;
                    }
                    active_pushed_counts.insert(fs.pushed.len());
                    fs.frame_bytes = fs.frame_bytes.saturating_add(sz);
                    max_frame_bytes = max_frame_bytes.max(fs.frame_bytes);
                }
                X86Instr::Alu {
                    op: AluOp::Add,
                    sz: OpSize::Q64,
                    dst: RmOperand::Reg64(Reg64::Rsp),
                    src: Operand::Imm(imm),
                } => {
                    let sz = *imm as usize;
                    if sz < fs.frame_bytes {
                        has_stack_arg_or_nested_sub = true;
                    }
                    fs.frame_bytes = fs.frame_bytes.saturating_sub(sz);
                }
                X86Instr::Mov {
                    sz: OpSize::Q64,
                    dst: RmOperand::Reg64(r),
                    src: Operand::Rm(RmOperand::Reg64(Reg64::Rsp)),
                } => {
                    takes_rsp_addr = true;
                    if *r == Reg64::Rbp {
                        rbp_from_rsp0 = Some(fs.total_off());
                    }
                }
                X86Instr::Lea { addr, .. }
                | X86Instr::Mov {
                    src: Operand::Rm(RmOperand::Mem(addr)),
                    ..
                }
                | X86Instr::Mov {
                    dst: RmOperand::Mem(addr),
                    ..
                }
                | X86Instr::Movzx {
                    src: RmOperand::Mem(addr),
                    ..
                }
                | X86Instr::Movsx {
                    src: RmOperand::Mem(addr),
                    ..
                }
                | X86Instr::Alu {
                    dst: RmOperand::Mem(addr),
                    ..
                }
                | X86Instr::Alu {
                    src: Operand::Rm(RmOperand::Mem(addr)),
                    ..
                }
                | X86Instr::LockAlu { addr, .. }
                | X86Instr::LockIncDec { addr, .. }
                | X86Instr::Unary {
                    dst: RmOperand::Mem(addr),
                    ..
                }
                | X86Instr::Shift {
                    dst: RmOperand::Mem(addr),
                    ..
                }
                | X86Instr::Cmpxchg {
                    dst: RmOperand::Mem(addr),
                    ..
                }
                | X86Instr::XchgMem { addr, .. }
                | X86Instr::Test {
                    lhs: RmOperand::Mem(addr),
                    ..
                }
                | X86Instr::Imul2 {
                    src: RmOperand::Mem(addr),
                    ..
                }
                | X86Instr::Imul3 {
                    src: RmOperand::Mem(addr),
                    ..
                }
                | X86Instr::MulDiv {
                    src: RmOperand::Mem(addr),
                    ..
                }
                | X86Instr::Cmovcc {
                    src: RmOperand::Mem(addr),
                    ..
                }
                | X86Instr::Setcc {
                    dst: RmOperand::Mem(addr),
                    ..
                }
                | X86Instr::SseMove128 {
                    dst: XmmRm::Mem(addr),
                    ..
                }
                | X86Instr::SseMove128 {
                    src: XmmRm::Mem(addr),
                    ..
                }
                | X86Instr::MovdToXmm {
                    src: RmOperand::Mem(addr),
                    ..
                }
                | X86Instr::MovqToXmm {
                    src: RmOperand::Mem(addr),
                    ..
                }
                | X86Instr::MovqXmm {
                    dst: XmmRm::Mem(addr),
                    ..
                }
                | X86Instr::MovqXmm {
                    src: XmmRm::Mem(addr),
                    ..
                }
                | X86Instr::SseBitwise {
                    src: XmmRm::Mem(addr),
                    ..
                }
                | X86Instr::SsePackedInt {
                    src: XmmRm::Mem(addr),
                    ..
                }
                | X86Instr::SseShuffle {
                    src: XmmRm::Mem(addr),
                    ..
                }
                | X86Instr::VexMoveLoad {
                    src: XmmRm::Mem(addr),
                    ..
                }
                | X86Instr::VexMoveStore { addr, .. }
                | X86Instr::VexBitwise {
                    src2: XmmRm::Mem(addr),
                    ..
                }
                | X86Instr::VexPackedInt {
                    src2: XmmRm::Mem(addr),
                    ..
                }
                | X86Instr::VexBlendImm {
                    src2: XmmRm::Mem(addr),
                    ..
                }
                | X86Instr::VexBroadcast {
                    src: XmmRm::Mem(addr),
                    ..
                }
                | X86Instr::VexPerm {
                    src2: XmmRm::Mem(addr),
                    ..
                }
                | X86Instr::VexTest {
                    src: XmmRm::Mem(addr),
                    ..
                } => {
                    if addr.base == Some(Reg64::Rsp) {
                        takes_rsp_addr = true;
                        if addr.disp < 0 {
                            uses_neg_frame_addr = true;
                            uses_red_zone_below_rsp = true;
                        }
                    } else if addr.base == Some(Reg64::Rbp) && addr.disp < 0 {
                        uses_neg_frame_addr = true;
                        if let Some(rbp_off) = rbp_from_rsp0 {
                            let abs_disp = addr.disp.unsigned_abs() as usize;
                            if rbp_off.saturating_add(abs_disp) > frame_size {
                                uses_red_zone_below_rsp = true;
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    // SysV ABI 128-byte leaf red-zone frame (`push rbp; mov rbp, rsp; ... [rbp - k] ...; pop rbp; ret`).
    if max_frame_bytes == 0 {
        if !has_any_call
            && !has_scratch_pop
            && !has_scratch_push_at_zero
            && takes_rsp_addr
            && uses_neg_frame_addr
        {
            return (128, frame_size + 128);
        }
        return (0, frame_size);
    }

    if !(takes_rsp_addr || has_stack_arg_or_nested_sub)
        || !calls_at_full_frame
        || max_frame_bytes > frame_size
    {
        let _ = has_tail;
        return (0, frame_size);
    }

    let saved_cap = frame_size - max_frame_bytes;
    for &cnt in &active_pushed_counts {
        if 8 * cnt != saved_cap {
            return (0, frame_size);
        }
    }
    for fs in frames {
        if 8 * fs.pushed.len() > saved_cap {
            return (0, frame_size);
        }
        if fs.frame_bytes != 0
            && !(fs.frame_bytes <= max_frame_bytes && 8 * fs.pushed.len() == saved_cap)
        {
            return (0, frame_size);
        }
    }
    // Leaf function with both an explicit `sub rsp, imm` frame AND 128-byte SysV red-zone accesses
    // below `%rsp`: extend both `alloca_size` and `frame_size` by 128 bytes (`saved_cap` unchanged).
    if !has_any_call
        && !has_scratch_pop
        && !has_scratch_push_at_zero
        && uses_red_zone_below_rsp
    {
        return (max_frame_bytes + 128, frame_size + 128);
    }
    (max_frame_bytes, frame_size)
}

fn block_successors(
    blk: &MachBlock<DecodedX86Insn>,
    relocs: &[X86AtomReloc],
    switch_tables: &BTreeMap<(X86TargetRef, i64), Vec<u64>>,
    off_to_blk: &BTreeMap<u64, BlockId>,
) -> Vec<BlockId> {
    let Some(last) = blk.insns.last() else {
        return Vec::new();
    };
    let next_off = last.next_off();
    if let Some((_, is_tail, _)) = detect_callee_reloc(last, relocs) {
        if is_tail {
            return Vec::new();
        }
        return off_to_blk.get(&next_off).copied().into_iter().collect();
    }
    if detect_local_self_call(last, relocs).is_some() {
        return off_to_blk.get(&next_off).copied().into_iter().collect();
    }
    if let Some((_, _, arms)) = detect_switch_site(last, relocs, switch_tables) {
        let mut out = Vec::new();
        for arm in arms {
            if let Some(&tb) = off_to_blk.get(&arm)
                && !out.contains(&tb)
            {
                out.push(tb);
            }
        }
        return out;
    }
    match &last.instr {
        X86Instr::Ret { imm16: 0 } | X86Instr::Trap => Vec::new(),
        X86Instr::JmpRel { disp } => {
            let tgt = (next_off as i64).wrapping_add(*disp) as u64;
            off_to_blk.get(&tgt).copied().into_iter().collect()
        }
        X86Instr::JccRel { disp, .. } => {
            let tgt = (next_off as i64).wrapping_add(*disp) as u64;
            let mut out = Vec::new();
            if let Some(&tb) = off_to_blk.get(&tgt) {
                out.push(tb);
            }
            if let Some(&fb) = off_to_blk.get(&next_off)
                && !out.contains(&fb)
            {
                out.push(fb);
            }
            out
        }
        _ => off_to_blk.get(&next_off).copied().into_iter().collect(),
    }
}

/// Choose the `X86CertCc` for a callee site given overrides and `entry_cc`.
/// Since `Cert.lean.consumeUndefLocs` materializes any unbound argument registers as `.undef`,
/// we keep `entry_cc` (unless explicitly overridden) instead of downgrading arity and losing
/// live arguments (e.g. 3-arg calls after a prior call clobbered `rcx`/`r8`/`r9`).
fn choose_callee_cc(
    target: &X86TargetRef,
    _is_tail: bool,
    entry_cc: X86CertCc,
    _available: Option<&BTreeSet<X86Loc>>,
    overrides: &BTreeMap<String, X86CertCc>,
) -> X86CertCc {
    let name = target.display_name();
    overrides.get(&name).copied().unwrap_or(entry_cc)
}

/// Per-instruction effect summary strictly matching `ProofLib.X86.Lowering.Cert.checkInsnStreamStep`.
struct CertInsnEffect {
    reads: Vec<X86Loc>,
    writes: Vec<X86Loc>,
    kills: Vec<X86Loc>,
    /// True if this instruction copies `rsp` (ghost-tail slot) into `dst` (e.g. `mov rbp, rsp`),
    /// meaning `dst` holds a ghost-tail VarId (`>= depth`) and cannot cross a block-param edge.
    writes_ghost_from_rsp: Option<X86Loc>,
    /// True if this is a non-tail `call` (resets non-ghost state to callee return locs).
    is_call_reset: bool,
}

fn cert_insn_effect(
    ins: &DecodedX86Insn,
    relocs: &[X86AtomReloc],
    switch_tables: &BTreeMap<(X86TargetRef, i64), Vec<u64>>,
    entry_cc: X86CertCc,
    callee_ccs: &BTreeMap<u64, X86CertCc>,
    has_alloca: bool,
    in_frame: bool,
) -> Result<CertInsnEffect> {
    let mut eff = CertInsnEffect {
        reads: Vec::new(),
        writes: Vec::new(),
        kills: Vec::new(),
        writes_ghost_from_rsp: None,
        is_call_reset: false,
    };

    if let Some((_, is_tail, _)) = detect_callee_reloc(ins, relocs) {
        let cc = callee_ccs.get(&ins.off).copied().unwrap_or(entry_cc);
        eff.reads.extend(cc.arg_locs());
        if !is_tail {
            eff.is_call_reset = true;
            eff.writes.extend(cc.ret_locs());
        }
        return Ok(eff);
    }
    if detect_local_self_call(ins, relocs).is_some() {
        let cc = callee_ccs.get(&ins.off).copied().unwrap_or(entry_cc);
        eff.reads.extend(cc.arg_locs());
        eff.is_call_reset = true;
        eff.writes.extend(cc.ret_locs());
        return Ok(eff);
    }

    let arith_flags = X86Loc::ARITH_FLAGS;
    let cmp_writes = [X86Loc::Cf, X86Loc::Pf, X86Loc::Zf, X86Loc::Sf, X86Loc::Of];

    if let Some(dref) = detect_data_ref_reloc(ins, relocs) {
        match dref {
            DetectedDataRef::Pc32Lea { dst, .. } => {
                // Both plain `lea dst, [rip+sym]` and GOT `mov dst, [rip+sym@GOTPCREL]` write `dst`.
                eff.writes.push(dst.to_loc());
            }
            DetectedDataRef::Abs32MovImm { dst, .. } => {
                eff.writes.push(dst.to_loc());
            }
            DetectedDataRef::Disp32Mem { info, .. } => {
                if !info.rip_rel {
                    if let Some(base) = info.base
                        && !(base == Reg64::Rsp && has_alloca)
                    {
                        eff.reads.push(base.to_loc());
                    }
                    if let Some((idx, _)) = info.index {
                        eff.reads.push(idx.to_loc());
                    }
                }
                match info.op {
                    Disp32MemOp::SseMovapsLoad | Disp32MemOp::SseMovupsLoad => {
                        eff.writes.push(info.dst_xmm.to_loc());
                    }
                    Disp32MemOp::Div32 => {
                        eff.reads.extend([X86Loc::Rdx, X86Loc::Rax]);
                        eff.writes.extend([X86Loc::Rax, X86Loc::Rdx]);
                        eff.kills.extend_from_slice(&X86Loc::ARITH_FLAGS);
                    }
                    _ => {
                        eff.writes.push(info.dst_gpr.to_loc());
                    }
                }
            }
            DetectedDataRef::Disp32Ext { info, .. } => {
                if !info.rip_rel {
                    if let Some(base) = info.base
                        && !(base == Reg64::Rsp && has_alloca)
                    {
                        eff.reads.push(base.to_loc());
                    }
                    if let Some((idx, _)) = info.index {
                        eff.reads.push(idx.to_loc());
                    }
                }
                match info.op {
                    Disp32ExtOp::MovStore64
                    | Disp32ExtOp::MovStore32
                    | Disp32ExtOp::MovStore16
                    | Disp32ExtOp::MovStore8 => {
                        eff.reads.push(info.reg_gpr.to_loc());
                    }
                    Disp32ExtOp::Mov8 | Disp32ExtOp::Mov16 => {
                        eff.reads.push(info.reg_gpr.to_loc());
                        eff.writes.push(info.reg_gpr.to_loc());
                    }
                    Disp32ExtOp::SseMovdquLoad
                    | Disp32ExtOp::SseMovdqaLoad
                    | Disp32ExtOp::SseMovqLoad => {
                        eff.writes.push(info.reg_xmm.to_loc());
                    }
                    Disp32ExtOp::SseMovdquStore
                    | Disp32ExtOp::SseMovdqaStore
                    | Disp32ExtOp::SseMovapsStore
                    | Disp32ExtOp::SseMovupsStore => {
                        eff.reads.push(info.reg_xmm.to_loc());
                    }
                    Disp32ExtOp::SseBitwiseMem(_) | Disp32ExtOp::SsePackedIntMem(_) => {
                        eff.reads.push(info.reg_xmm.to_loc());
                        eff.writes.push(info.reg_xmm.to_loc());
                    }
                    Disp32ExtOp::VexMoveLoad(_, _) | Disp32ExtOp::VexBroadcastMem(_, _) => {
                        eff.writes.push(info.reg_xmm.to_loc());
                        eff.writes.push(info.reg_xmm.to_ymm_hi_loc());
                    }
                    Disp32ExtOp::VexMoveStore(w, _) => {
                        eff.reads.push(info.reg_xmm.to_loc());
                        if w == VexWidth::W256 {
                            eff.reads.push(info.reg_xmm.to_ymm_hi_loc());
                        }
                    }
                    Disp32ExtOp::VexBitwiseMem(w, _)
                    | Disp32ExtOp::VexPackedIntMem(w, _)
                    | Disp32ExtOp::VexBlendImmMem(w, _, _) => {
                        eff.reads.push(info.src1_xmm.to_loc());
                        if w == VexWidth::W256 {
                            eff.reads.push(info.src1_xmm.to_ymm_hi_loc());
                        }
                        eff.writes.push(info.reg_xmm.to_loc());
                        eff.writes.push(info.reg_xmm.to_ymm_hi_loc());
                    }
                    Disp32ExtOp::VexPermMem(pop, _) => {
                        if pop == VexPermOp::Vpermd {
                            eff.reads.push(info.src1_xmm.to_loc());
                            eff.reads.push(info.src1_xmm.to_ymm_hi_loc());
                        }
                        eff.writes.push(info.reg_xmm.to_loc());
                        eff.writes.push(info.reg_xmm.to_ymm_hi_loc());
                    }
                    Disp32ExtOp::VexTestMem(w) => {
                        eff.reads.push(info.reg_xmm.to_loc());
                        if w == VexWidth::W256 {
                            eff.reads.push(info.reg_xmm.to_ymm_hi_loc());
                        }
                        eff.writes.extend_from_slice(&arith_flags);
                    }
                    Disp32ExtOp::AluRegMem(op, _) => {
                        eff.reads.push(info.reg_gpr.to_loc());
                        if matches!(op, AluOp::Adc | AluOp::Sbb) {
                            eff.reads.push(X86Loc::Cf);
                        }
                        if op != AluOp::Cmp {
                            eff.writes.push(info.reg_gpr.to_loc());
                        }
                        eff.writes.extend_from_slice(&cmp_writes);
                        eff.kills.push(X86Loc::Af);
                    }
                    Disp32ExtOp::AluMemReg(_, _, _) => {
                        eff.reads.push(info.reg_gpr.to_loc());
                        eff.writes.extend_from_slice(&cmp_writes);
                        eff.kills.push(X86Loc::Af);
                    }
                    Disp32ExtOp::CmpxchgMem(_, _) => {
                        eff.reads.extend([X86Loc::Rax, info.reg_gpr.to_loc()]);
                        eff.writes.push(X86Loc::Rax);
                        eff.writes.extend_from_slice(&cmp_writes);
                        eff.kills.push(X86Loc::Af);
                    }
                    Disp32ExtOp::MovMemImm(_, _) => {}
                    Disp32ExtOp::AluMemImm(_, _, _, _) => {
                        eff.writes.extend_from_slice(&cmp_writes);
                        eff.kills.push(X86Loc::Af);
                    }
                }
            }
            DetectedDataRef::Abs32sMovMemImm { addr, .. } => {
                eff.reads.extend(mem_addr_reads(&addr, has_alloca));
            }
            DetectedDataRef::CallIndMem {
                base,
                index,
                is_rip_rel,
                ..
            } => {
                if !is_rip_rel {
                    if let Some(b) = base
                        && !(b == Reg64::Rsp && has_alloca)
                    {
                        eff.reads.push(b.to_loc());
                    }
                    if let Some((idx, _)) = index {
                        eff.reads.push(idx.to_loc());
                    }
                }
                let cc = callee_ccs.get(&ins.off).copied().unwrap_or(entry_cc);
                eff.reads.extend(cc.arg_locs());
                eff.is_call_reset = true;
                eff.writes.extend(cc.ret_locs());
            }
        }
        return Ok(eff);
    }

    if let Some((_, idx_reg, _)) = detect_switch_site(ins, relocs, switch_tables) {
        eff.reads.push(idx_reg.to_loc());
        return Ok(eff);
    }

    match &ins.instr {
        X86Instr::Nop => {}
        X86Instr::Push {
            sz: OpSize::Q64,
            src: Operand::Rm(RmOperand::Reg64(r)),
        } => {
            if in_frame {
                // Stack-arg `push r` inside active alloca frame reads `r`.
                eff.reads.push(r.to_loc());
            } else if callee_saved_idx(*r).is_some() {
                eff.kills.push(r.to_loc());
            }
        }
        X86Instr::Pop {
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(r),
        } if *r != Reg64::Rsp => {
            if has_alloca && callee_saved_idx(*r).is_none() {
                eff.writes.push(r.to_loc());
            } else {
                // Callee-saved restore OR scratch 8-byte alignment pop both kill `r` in SSA map.
                eff.kills.push(r.to_loc());
            }
        }
        X86Instr::CallInd { target } => {
            match target {
                RmOperand::Reg64(r) if *r != Reg64::Rsp => eff.reads.push(r.to_loc()),
                RmOperand::Mem(addr) if is_valid_sib_addr(addr) => {
                    eff.reads.extend(mem_addr_reads(addr, has_alloca));
                }
                _ => bail!("0x{:x}: unsupported `callInd` target `{target:?}`", ins.off),
            }
            let cc = callee_ccs.get(&ins.off).copied().unwrap_or(entry_cc);
            eff.reads.extend(cc.arg_locs());
            eff.is_call_reset = true;
            eff.writes.extend(cc.ret_locs());
        }
        X86Instr::Alu {
            op: AluOp::Sub | AluOp::Add,
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(Reg64::Rsp),
            src: Operand::Imm(_),
        } => {
            eff.kills.extend_from_slice(&arith_flags);
        }
        X86Instr::Ret { imm16: 0 } => {
            eff.reads.extend(entry_cc.ret_locs());
        }
        X86Instr::Trap => {}
        X86Instr::JmpRel { .. } => {}
        X86Instr::JccRel { cc, .. } => {
            eff.reads.extend(cond_code_flag_reads(*cc));
        }

        // Standard body instructions matching `stepNormalInsn?`:
        // 32-bit self-xor zeroing idiom (does not read `d`).
        X86Instr::Alu {
            op: AluOp::Xor,
            sz: OpSize::D32,
            dst: RmOperand::Reg64(d),
            src: Operand::Rm(RmOperand::Reg64(s)),
        } if *d != Reg64::Rsp && d == s => {
            eff.writes.push(d.to_loc());
            eff.writes.extend_from_slice(&cmp_writes);
            eff.kills.push(X86Loc::Af);
        }
        // 64-bit and 32-bit reg-reg ALU
        X86Instr::Alu {
            op: AluOp::Add | AluOp::Sub | AluOp::And | AluOp::Or | AluOp::Xor,
            sz: OpSize::Q64 | OpSize::D32,
            dst: RmOperand::Reg64(d),
            src: Operand::Rm(RmOperand::Reg64(s)),
        } if *d != Reg64::Rsp => {
            eff.reads.extend([d.to_loc(), s.to_loc()]);
            eff.writes.push(d.to_loc());
            eff.writes.extend_from_slice(&cmp_writes);
            eff.kills.push(X86Loc::Af);
        }
        // 64-bit and 32-bit reg-imm ALU
        X86Instr::Alu {
            op: AluOp::Add | AluOp::Sub | AluOp::And | AluOp::Or | AluOp::Xor,
            sz: OpSize::Q64 | OpSize::D32,
            dst: RmOperand::Reg64(d),
            src: Operand::Imm(_),
        } if *d != Reg64::Rsp => {
            eff.reads.push(d.to_loc());
            eff.writes.push(d.to_loc());
            eff.writes.extend_from_slice(&cmp_writes);
            eff.kills.push(X86Loc::Af);
        }
        // 8-bit low-byte reg8-reg8 ALU
        X86Instr::Alu {
            op: AluOp::Add | AluOp::Sub | AluOp::And | AluOp::Or | AluOp::Xor,
            sz: OpSize::B8,
            dst: RmOperand::Reg8(Reg8::Low(d)),
            src: Operand::Rm(RmOperand::Reg8(Reg8::Low(s))),
        } if *d != Reg64::Rsp => {
            eff.reads.extend([d.to_loc(), s.to_loc()]);
            eff.writes.push(d.to_loc());
            eff.writes.extend_from_slice(&cmp_writes);
            eff.kills.push(X86Loc::Af);
        }
        // 8-bit low-byte reg8-imm ALU
        X86Instr::Alu {
            op: AluOp::Add | AluOp::Sub | AluOp::And | AluOp::Or | AluOp::Xor,
            sz: OpSize::B8,
            dst: RmOperand::Reg8(Reg8::Low(d)),
            src: Operand::Imm(_),
        } if *d != Reg64::Rsp => {
            eff.reads.push(d.to_loc());
            eff.writes.push(d.to_loc());
            eff.writes.extend_from_slice(&cmp_writes);
            eff.kills.push(X86Loc::Af);
        }
        // 64/32/16/8-bit `cmp`
        X86Instr::Alu {
            op: AluOp::Cmp,
            sz: OpSize::Q64 | OpSize::D32 | OpSize::W16,
            dst: RmOperand::Reg64(d),
            src: Operand::Rm(RmOperand::Reg64(s)),
        } => {
            eff.reads.extend([d.to_loc(), s.to_loc()]);
            eff.writes.extend_from_slice(&cmp_writes);
            eff.kills.push(X86Loc::Af);
        }
        X86Instr::Alu {
            op: AluOp::Cmp,
            sz: OpSize::Q64 | OpSize::D32 | OpSize::W16,
            dst: RmOperand::Reg64(d),
            src: Operand::Imm(_),
        } => {
            eff.reads.push(d.to_loc());
            eff.writes.extend_from_slice(&cmp_writes);
            eff.kills.push(X86Loc::Af);
        }
        X86Instr::Alu {
            op: AluOp::Cmp,
            sz: OpSize::B8,
            dst: RmOperand::Reg8(Reg8::Low(d)),
            src: Operand::Rm(RmOperand::Reg8(Reg8::Low(s))),
        } => {
            eff.reads.extend([d.to_loc(), s.to_loc()]);
            eff.writes.extend_from_slice(&cmp_writes);
            eff.kills.push(X86Loc::Af);
        }
        X86Instr::Alu {
            op: AluOp::Cmp,
            sz: OpSize::B8,
            dst: RmOperand::Reg8(Reg8::Low(d)),
            src: Operand::Imm(_),
        } => {
            eff.reads.push(d.to_loc());
            eff.writes.extend_from_slice(&cmp_writes);
            eff.kills.push(X86Loc::Af);
        }
        // 64/32/16/8-bit `test`
        X86Instr::Test {
            sz: OpSize::Q64 | OpSize::D32 | OpSize::W16,
            lhs: RmOperand::Reg64(l),
            rhs: Operand::Rm(RmOperand::Reg64(r)),
        } => {
            eff.reads.extend([l.to_loc(), r.to_loc()]);
            eff.writes.extend_from_slice(&arith_flags);
        }
        X86Instr::Test {
            sz: OpSize::Q64 | OpSize::D32 | OpSize::W16,
            lhs: RmOperand::Reg64(l),
            rhs: Operand::Imm(_),
        } => {
            eff.reads.push(l.to_loc());
            eff.writes.extend_from_slice(&arith_flags);
        }
        X86Instr::Test {
            sz: OpSize::B8,
            lhs: RmOperand::Reg8(Reg8::Low(l)),
            rhs: Operand::Rm(RmOperand::Reg8(Reg8::Low(r))),
        } => {
            eff.reads.extend([l.to_loc(), r.to_loc()]);
            eff.writes.extend_from_slice(&arith_flags);
        }
        X86Instr::Test {
            sz: OpSize::B8,
            lhs: RmOperand::Reg8(Reg8::Low(l)),
            rhs: Operand::Imm(_),
        } => {
            eff.reads.push(l.to_loc());
            eff.writes.extend_from_slice(&arith_flags);
        }
        X86Instr::Alu {
            op: AluOp::Adc | AluOp::Sbb,
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(d),
            src: Operand::Rm(RmOperand::Reg64(s)),
        } if *d != Reg64::Rsp => {
            eff.reads.extend([d.to_loc(), s.to_loc(), X86Loc::Cf]);
            eff.writes.push(d.to_loc());
            eff.writes.extend_from_slice(&cmp_writes);
            eff.kills.push(X86Loc::Af);
        }
        X86Instr::Unary {
            op: UnaryOp::Not,
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(d),
        } if *d != Reg64::Rsp => {
            eff.reads.push(d.to_loc());
            eff.writes.push(d.to_loc());
        }
        X86Instr::Unary {
            op: UnaryOp::Neg,
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(d),
        } if *d != Reg64::Rsp => {
            eff.reads.push(d.to_loc());
            eff.writes.push(d.to_loc());
            eff.writes.extend_from_slice(&cmp_writes);
            eff.kills.push(X86Loc::Af);
        }
        X86Instr::Unary {
            op: UnaryOp::Inc,
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(d),
        } if *d != Reg64::Rsp => {
            eff.reads.push(d.to_loc());
            eff.writes
                .extend([d.to_loc(), X86Loc::Zf, X86Loc::Sf, X86Loc::Of, X86Loc::Pf]);
            eff.kills.push(X86Loc::Af);
        }
        X86Instr::Imul2 {
            sz: OpSize::Q64,
            dst: d,
            src: RmOperand::Reg64(s),
        } if *d != Reg64::Rsp => {
            eff.reads.extend([d.to_loc(), s.to_loc()]);
            eff.writes.push(d.to_loc());
            eff.writes.extend_from_slice(&arith_flags);
        }
        // `mov` reg-reg / reg-imm
        X86Instr::Mov {
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(d),
            src: Operand::Rm(RmOperand::Reg64(s)),
        } if *d != Reg64::Rsp => {
            if *s == Reg64::Rsp {
                if has_alloca {
                    eff.writes.push(d.to_loc());
                } else {
                    eff.reads.push(s.to_loc());
                    eff.writes_ghost_from_rsp = Some(d.to_loc());
                }
            } else {
                eff.reads.push(s.to_loc());
                eff.writes.push(d.to_loc());
            }
        }
        X86Instr::Mov {
            sz: OpSize::D32,
            dst: RmOperand::Reg64(d),
            src: Operand::Rm(RmOperand::Reg64(s)),
        } if *d != Reg64::Rsp => {
            eff.reads.push(s.to_loc());
            eff.writes.push(d.to_loc());
        }
        X86Instr::Mov {
            sz: OpSize::W16,
            dst: RmOperand::Reg64(d),
            src: Operand::Rm(RmOperand::Reg64(s)),
        } if *d != Reg64::Rsp => {
            eff.reads.extend([d.to_loc(), s.to_loc()]);
            eff.writes.push(d.to_loc());
        }
        X86Instr::Mov {
            sz: OpSize::B8,
            dst: RmOperand::Reg8(Reg8::Low(d)),
            src: Operand::Rm(RmOperand::Reg8(Reg8::Low(s))),
        } if *d != Reg64::Rsp => {
            eff.reads.extend([d.to_loc(), s.to_loc()]);
            eff.writes.push(d.to_loc());
        }
        X86Instr::Mov {
            sz: OpSize::Q64 | OpSize::D32,
            dst: RmOperand::Reg64(d),
            src: Operand::Imm(_),
        } if *d != Reg64::Rsp => {
            eff.writes.push(d.to_loc());
        }
        X86Instr::Mov {
            sz: OpSize::W16,
            dst: RmOperand::Reg64(d),
            src: Operand::Imm(_),
        } if *d != Reg64::Rsp => {
            eff.reads.push(d.to_loc());
            eff.writes.push(d.to_loc());
        }
        X86Instr::Mov {
            sz: OpSize::B8,
            dst: RmOperand::Reg8(Reg8::Low(d)),
            src: Operand::Imm(_),
        } if *d != Reg64::Rsp => {
            eff.reads.push(d.to_loc());
            eff.writes.push(d.to_loc());
        }
        X86Instr::Movabs { dst: d, .. } if *d != Reg64::Rsp => {
            eff.writes.push(d.to_loc());
        }
        // `movzx` reg (including high-8-bit `ah`/`bh`/`ch`/`dh`) & general SIB mem
        X86Instr::Movzx {
            dst_sz: OpSize::D32 | OpSize::Q64,
            src_sz: OpSize::B8,
            dst: d,
            src: RmOperand::Reg8(s8),
        } if *d != Reg64::Rsp => {
            eff.reads.push(s8.parent().to_loc());
            eff.writes.push(d.to_loc());
        }
        X86Instr::Movzx {
            dst_sz: OpSize::D32 | OpSize::Q64,
            src_sz: OpSize::W16,
            dst: d,
            src: RmOperand::Reg64(s),
        } if *d != Reg64::Rsp => {
            eff.reads.push(s.to_loc());
            eff.writes.push(d.to_loc());
        }
        X86Instr::Movzx {
            dst_sz: OpSize::D32 | OpSize::Q64,
            src_sz: OpSize::B8 | OpSize::W16,
            dst: d,
            src: RmOperand::Mem(addr),
        } if *d != Reg64::Rsp && is_valid_sib_addr(addr) => {
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.writes.push(d.to_loc());
        }
        // `movsx` / `movsxd` reg & general SIB mem
        X86Instr::Movsx {
            dst_sz: OpSize::Q64 | OpSize::D32,
            src_sz: OpSize::B8,
            dst: d,
            src: RmOperand::Reg8(Reg8::Low(s)),
        } if *d != Reg64::Rsp => {
            eff.reads.push(s.to_loc());
            eff.writes.push(d.to_loc());
        }
        X86Instr::Movsx {
            dst_sz: OpSize::Q64 | OpSize::D32,
            src_sz: OpSize::W16,
            dst: d,
            src: RmOperand::Reg64(s),
        } if *d != Reg64::Rsp => {
            eff.reads.push(s.to_loc());
            eff.writes.push(d.to_loc());
        }
        X86Instr::Movsx {
            dst_sz: OpSize::Q64,
            src_sz: OpSize::D32,
            dst: d,
            src: RmOperand::Reg64(s),
        } if *d != Reg64::Rsp => {
            eff.reads.push(s.to_loc());
            eff.writes.push(d.to_loc());
        }
        X86Instr::Movsx {
            dst_sz: OpSize::Q64 | OpSize::D32,
            src_sz: OpSize::B8 | OpSize::W16,
            dst: d,
            src: RmOperand::Mem(addr),
        } if *d != Reg64::Rsp && is_valid_sib_addr(addr) => {
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.writes.push(d.to_loc());
        }
        X86Instr::Movsx {
            dst_sz: OpSize::Q64,
            src_sz: OpSize::D32,
            dst: d,
            src: RmOperand::Mem(addr),
        } if *d != Reg64::Rsp && is_valid_sib_addr(addr) => {
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.writes.push(d.to_loc());
        }
        // General SIB `lea` (64-bit and 32-bit)
        X86Instr::Lea {
            sz: OpSize::Q64 | OpSize::D32,
            dst: d,
            addr,
        } if *d != Reg64::Rsp && is_valid_sib_addr(addr) => {
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.writes.push(d.to_loc());
        }
        X86Instr::Cmovcc {
            cc,
            sz: OpSize::Q64 | OpSize::D32,
            dst: d,
            src: RmOperand::Reg64(s),
        } if *d != Reg64::Rsp => {
            eff.reads.extend(cond_code_flag_reads(*cc));
            eff.reads.extend([d.to_loc(), s.to_loc()]);
            eff.writes.push(d.to_loc());
        }
        X86Instr::Setcc {
            cc,
            dst: RmOperand::Reg8(dst8),
        } if dst8.parent() != Reg64::Rsp => {
            eff.reads.extend(cond_code_flag_reads(*cc));
            eff.reads.push(dst8.to_loc());
            eff.writes.push(dst8.to_loc());
        }
        X86Instr::Shift {
            op: ShiftOp::Shr | ShiftOp::Sar,
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(d),
            cnt: ShiftCount::Imm(1..=63),
        } if *d != Reg64::Rsp => {
            eff.reads.push(d.to_loc());
            eff.writes.push(d.to_loc());
            eff.writes.extend_from_slice(&arith_flags);
        }
        // General SIB scalar memory loads & stores
        X86Instr::Mov {
            sz: OpSize::Q64 | OpSize::D32,
            dst: RmOperand::Reg64(d),
            src: Operand::Rm(RmOperand::Mem(addr)),
        } if *d != Reg64::Rsp && is_valid_sib_addr(addr) => {
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.writes.push(d.to_loc());
        }
        X86Instr::Mov {
            sz: OpSize::W16,
            dst: RmOperand::Reg64(d),
            src: Operand::Rm(RmOperand::Mem(addr)),
        } if *d != Reg64::Rsp && is_valid_sib_addr(addr) => {
            eff.reads.push(d.to_loc());
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.writes.push(d.to_loc());
        }
        X86Instr::Mov {
            sz: OpSize::B8,
            dst: RmOperand::Reg8(Reg8::Low(d)),
            src: Operand::Rm(RmOperand::Mem(addr)),
        } if *d != Reg64::Rsp && is_valid_sib_addr(addr) => {
            eff.reads.push(d.to_loc());
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.writes.push(d.to_loc());
        }
        X86Instr::Mov {
            sz: OpSize::Q64 | OpSize::D32 | OpSize::W16,
            dst: RmOperand::Mem(addr),
            src: Operand::Rm(RmOperand::Reg64(s)),
        } if is_valid_sib_addr(addr) => {
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.reads.push(s.to_loc());
        }
        X86Instr::Mov {
            sz: OpSize::B8,
            dst: RmOperand::Mem(addr),
            src: Operand::Rm(RmOperand::Reg8(s8)),
        } if is_valid_sib_addr(addr) => {
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.reads.push(s8.parent().to_loc());
        }
        X86Instr::Mov {
            sz: OpSize::Q64 | OpSize::D32 | OpSize::W16 | OpSize::B8,
            dst: RmOperand::Mem(addr),
            src: Operand::Imm(_),
        } if is_valid_sib_addr(addr) => {
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
        }
        X86Instr::SseMove128 {
            dst: XmmRm::Xmm(d),
            src: XmmRm::Xmm(s),
            ..
        } => {
            eff.reads.push(s.to_loc());
            eff.writes.push(d.to_loc());
        }
        X86Instr::SseMove128 {
            dst: XmmRm::Xmm(d),
            src: XmmRm::Mem(addr),
            ..
        } if is_valid_sib_addr(addr) => {
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.writes.push(d.to_loc());
        }
        X86Instr::SseMove128 {
            dst: XmmRm::Mem(addr),
            src: XmmRm::Xmm(s),
            ..
        } if is_valid_sib_addr(addr) => {
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.reads.push(s.to_loc());
        }
        X86Instr::SseBitwise {
            op: SseBitwiseOp::Pxor | SseBitwiseOp::Xorps | SseBitwiseOp::Xorpd,
            dst: d,
            src: XmmRm::Xmm(s),
        } => {
            if d != s {
                eff.reads.extend([d.to_loc(), s.to_loc()]);
            }
            eff.writes.push(d.to_loc());
        }
        X86Instr::MovdFromXmm {
            dst: RmOperand::Reg64(d),
            src,
        }
        | X86Instr::MovqFromXmm {
            dst: RmOperand::Reg64(d),
            src,
        } if *d != Reg64::Rsp => {
            eff.reads.push(src.to_loc());
            eff.writes.push(d.to_loc());
        }
        X86Instr::Bswap {
            sz: OpSize::Q64 | OpSize::D32,
            dst: d,
        } if *d != Reg64::Rsp => {
            eff.reads.push(d.to_loc());
            eff.writes.push(d.to_loc());
        }
        X86Instr::Xchg {
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(d),
            src: RmOperand::Reg64(s),
        } if *d != Reg64::Rsp && *s != Reg64::Rsp => {
            eff.reads.extend([d.to_loc(), s.to_loc()]);
            eff.writes.extend([d.to_loc(), s.to_loc()]);
        }
        // Wave 2: mem-dst `cmp` (read-only across Q64/D32/W16/B8)
        X86Instr::Alu {
            op: AluOp::Cmp,
            sz,
            dst: RmOperand::Mem(addr),
            src,
        } if is_valid_sib_addr(addr) && operand_supported_for_sz(*sz, src, false) => {
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            match src {
                Operand::Rm(RmOperand::Reg64(s)) => eff.reads.push(s.to_loc()),
                Operand::Rm(RmOperand::Reg8(Reg8::Low(s))) => eff.reads.push(s.to_loc()),
                _ => {}
            }
            eff.writes.extend_from_slice(&cmp_writes);
            eff.kills.push(X86Loc::Af);
        }
        // Wave 2: general reg-dst ALU (16-bit reg, adc/sbb all widths/imms, mem-src ALU)
        X86Instr::Alu { op, sz, dst, src }
            if rm_reg_of_size(*sz, dst).is_some_and(|d| *op == AluOp::Cmp || d != Reg64::Rsp)
                && operand_supported_for_sz(*sz, src, true) =>
        {
            let d = rm_reg_of_size(*sz, dst).unwrap();
            eff.reads.push(d.to_loc());
            if matches!(op, AluOp::Adc | AluOp::Sbb) {
                eff.reads.push(X86Loc::Cf);
            }
            match src {
                Operand::Rm(RmOperand::Reg64(s)) => eff.reads.push(s.to_loc()),
                Operand::Rm(RmOperand::Reg8(Reg8::Low(s))) => eff.reads.push(s.to_loc()),
                Operand::Rm(RmOperand::Mem(addr)) => {
                    eff.reads.extend(mem_addr_reads(addr, has_alloca));
                }
                _ => {}
            }
            if *op != AluOp::Cmp {
                eff.writes.push(d.to_loc());
            }
            eff.writes.extend_from_slice(&cmp_writes);
            eff.kills.push(X86Loc::Af);
        }
        // Wave 2: mem-lhs `test` across Q64/D32/W16/B8
        X86Instr::Test {
            sz,
            lhs: RmOperand::Mem(addr),
            rhs,
        } if is_valid_sib_addr(addr) && operand_supported_for_sz(*sz, rhs, false) => {
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            match rhs {
                Operand::Rm(RmOperand::Reg64(s)) => eff.reads.push(s.to_loc()),
                Operand::Rm(RmOperand::Reg8(Reg8::Low(s))) => eff.reads.push(s.to_loc()),
                _ => {}
            }
            eff.writes.extend_from_slice(&cmp_writes);
            eff.kills.push(X86Loc::Af);
        }
        // Wave 2: unary `not`/`neg`/`inc`/`dec` across all widths reg
        X86Instr::Unary { op, sz, dst }
            if rm_reg_of_size(*sz, dst).is_some_and(|d| d != Reg64::Rsp) =>
        {
            let d = rm_reg_of_size(*sz, dst).unwrap();
            eff.reads.push(d.to_loc());
            eff.writes.push(d.to_loc());
            match op {
                UnaryOp::Not => {}
                UnaryOp::Neg => {
                    eff.writes.extend_from_slice(&cmp_writes);
                    eff.kills.push(X86Loc::Af);
                }
                UnaryOp::Inc | UnaryOp::Dec => {
                    eff.writes
                        .extend([X86Loc::Pf, X86Loc::Zf, X86Loc::Sf, X86Loc::Of]);
                    eff.kills.push(X86Loc::Af);
                }
            }
        }
        // Wave 2: shifts & rotates (`shl`/`shr`/`sar`/`rol`/`ror`, imm/1/`cl`)
        X86Instr::Shift {
            op: ShiftOp::Shl | ShiftOp::Shr | ShiftOp::Sar | ShiftOp::Rol | ShiftOp::Ror,
            sz: OpSize::Q64 | OpSize::D32,
            dst: RmOperand::Reg64(d),
            cnt: ShiftCount::Cl,
        } if *d != Reg64::Rsp => {
            eff.reads.extend([d.to_loc(), X86Loc::Rcx]);
            eff.writes.push(d.to_loc());
            eff.kills.extend_from_slice(&arith_flags);
        }
        X86Instr::Shift {
            op: op @ (ShiftOp::Shl | ShiftOp::Shr | ShiftOp::Sar),
            sz,
            dst: RmOperand::Mem(addr),
            cnt: cnt @ (ShiftCount::One | ShiftCount::Imm(_)),
        } if is_valid_sib_addr(addr) && shift_imm_supported(*op, *sz, *cnt) => {
            let raw = match cnt {
                ShiftCount::One => 1usize,
                ShiftCount::Imm(k) => *k as usize,
                ShiftCount::Cl => unreachable!(),
            };
            let count = raw & if *sz == OpSize::Q64 { 63 } else { 31 };
            if count == 0 {
                bail!("0x{:x}: memory shift with count 0 is unsupported by Cert.lean", ins.off);
            }
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.writes
                .extend([X86Loc::Cf, X86Loc::Pf, X86Loc::Zf, X86Loc::Sf]);
            eff.kills.push(X86Loc::Af);
            if count == 1 {
                eff.writes.push(X86Loc::Of);
            } else {
                eff.kills.push(X86Loc::Of);
            }
        }
        X86Instr::Shift {
            op: op @ (ShiftOp::Shl | ShiftOp::Shr | ShiftOp::Sar | ShiftOp::Rol | ShiftOp::Ror),
            sz,
            dst,
            cnt: cnt @ (ShiftCount::One | ShiftCount::Imm(_)),
        } if rm_reg_of_size(*sz, dst).is_some_and(|d| d != Reg64::Rsp)
            && shift_imm_supported(*op, *sz, *cnt) =>
        {
            let d = rm_reg_of_size(*sz, dst).unwrap();
            let raw = match cnt {
                ShiftCount::One => 1usize,
                ShiftCount::Imm(k) => *k as usize,
                ShiftCount::Cl => unreachable!(),
            };
            let count = raw & if *sz == OpSize::Q64 { 63 } else { 31 };
            eff.reads.push(d.to_loc());
            if count == 0 {
                if *sz == OpSize::D32 {
                    eff.writes.push(d.to_loc());
                }
            } else {
                eff.writes.push(d.to_loc());
                match op {
                    ShiftOp::Shl | ShiftOp::Shr | ShiftOp::Sar => {
                        eff.writes
                            .extend([X86Loc::Cf, X86Loc::Pf, X86Loc::Zf, X86Loc::Sf]);
                        eff.kills.push(X86Loc::Af);
                        if count == 1 {
                            eff.writes.push(X86Loc::Of);
                        } else {
                            eff.kills.push(X86Loc::Of);
                        }
                    }
                    ShiftOp::Rol | ShiftOp::Ror => {
                        eff.writes.push(X86Loc::Cf);
                        eff.kills.push(X86Loc::Of);
                    }
                    _ => unreachable!(),
                }
            }
        }
        // Wave 2: `shld` / `shrd` (Q64 imm & Q64/D32 `cl`)
        X86Instr::Shld {
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(d),
            src: s,
            cnt: ShiftCount::Imm(imm),
        }
        | X86Instr::Shrd {
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(d),
            src: s,
            cnt: ShiftCount::Imm(imm),
        } if *d != Reg64::Rsp => {
            if (*imm & 63) != 0 {
                eff.reads.extend([d.to_loc(), s.to_loc()]);
                eff.writes.push(d.to_loc());
                eff.writes.extend_from_slice(&arith_flags);
            }
        }
        X86Instr::Shld {
            sz: OpSize::Q64 | OpSize::D32,
            dst: RmOperand::Reg64(d),
            src: s,
            cnt: ShiftCount::Cl,
        }
        | X86Instr::Shrd {
            sz: OpSize::Q64 | OpSize::D32,
            dst: RmOperand::Reg64(d),
            src: s,
            cnt: ShiftCount::Cl,
        } if *d != Reg64::Rsp => {
            eff.reads.extend([d.to_loc(), s.to_loc(), X86Loc::Rcx]);
            eff.writes.push(d.to_loc());
            eff.kills.extend_from_slice(&arith_flags);
        }
        // Wave 2: `imul2` (Q64 mem, D32 reg/mem), `imul3` (Q64/D32 reg/mem)
        X86Instr::Imul2 {
            sz: OpSize::Q64 | OpSize::D32,
            dst: d,
            src: RmOperand::Reg64(s),
        } if *d != Reg64::Rsp => {
            eff.reads.extend([d.to_loc(), s.to_loc()]);
            eff.writes.extend([d.to_loc(), X86Loc::Cf, X86Loc::Of]);
            eff.kills
                .extend([X86Loc::Sf, X86Loc::Zf, X86Loc::Af, X86Loc::Pf]);
        }
        X86Instr::Imul2 {
            sz: OpSize::Q64 | OpSize::D32,
            dst: d,
            src: RmOperand::Mem(addr),
        } if *d != Reg64::Rsp && is_valid_sib_addr(addr) => {
            eff.reads.push(d.to_loc());
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.writes.extend([d.to_loc(), X86Loc::Cf, X86Loc::Of]);
            eff.kills
                .extend([X86Loc::Sf, X86Loc::Zf, X86Loc::Af, X86Loc::Pf]);
        }
        X86Instr::Imul3 {
            sz: OpSize::Q64 | OpSize::D32,
            dst: d,
            src: RmOperand::Reg64(s),
            ..
        } if *d != Reg64::Rsp => {
            eff.reads.push(s.to_loc());
            eff.writes.extend([d.to_loc(), X86Loc::Cf, X86Loc::Of]);
            eff.kills
                .extend([X86Loc::Sf, X86Loc::Zf, X86Loc::Af, X86Loc::Pf]);
        }
        X86Instr::Imul3 {
            sz: OpSize::Q64 | OpSize::D32,
            dst: d,
            src: RmOperand::Mem(addr),
            ..
        } if *d != Reg64::Rsp && is_valid_sib_addr(addr) => {
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.writes.extend([d.to_loc(), X86Loc::Cf, X86Loc::Of]);
            eff.kills
                .extend([X86Loc::Sf, X86Loc::Zf, X86Loc::Af, X86Loc::Pf]);
        }
        // Wave 2: `mul`/`imul1` (Q64/D32 reg, `mul Q64` mem)
        X86Instr::MulDiv {
            op: MulDivOp::Mul | MulDivOp::Imul1,
            sz: OpSize::Q64 | OpSize::D32,
            src: RmOperand::Reg64(s),
        } => {
            eff.reads.extend([X86Loc::Rax, s.to_loc()]);
            eff.writes
                .extend([X86Loc::Rax, X86Loc::Rdx, X86Loc::Cf, X86Loc::Of]);
            eff.kills
                .extend([X86Loc::Sf, X86Loc::Zf, X86Loc::Af, X86Loc::Pf]);
        }
        X86Instr::MulDiv {
            op: MulDivOp::Mul,
            sz: OpSize::Q64,
            src: RmOperand::Mem(addr),
        } if is_valid_sib_addr(addr) => {
            eff.reads.push(X86Loc::Rax);
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.writes
                .extend([X86Loc::Rax, X86Loc::Rdx, X86Loc::Cf, X86Loc::Of]);
            eff.kills
                .extend([X86Loc::Sf, X86Loc::Zf, X86Loc::Af, X86Loc::Pf]);
        }
        // Wave 2: `div` (Q64 reg, D32 reg/mem)
        X86Instr::MulDiv {
            op: MulDivOp::Div,
            sz: OpSize::Q64,
            src: RmOperand::Reg64(s),
        } => {
            eff.reads.extend([X86Loc::Rdx, X86Loc::Rax, s.to_loc()]);
            eff.writes.extend([X86Loc::Rax, X86Loc::Rdx]);
            eff.writes.extend_from_slice(&arith_flags);
        }
        X86Instr::MulDiv {
            op: MulDivOp::Div,
            sz: OpSize::D32,
            src: RmOperand::Reg64(s),
        } => {
            eff.reads.extend([X86Loc::Rdx, X86Loc::Rax, s.to_loc()]);
            eff.writes.extend([X86Loc::Rax, X86Loc::Rdx]);
            eff.kills.extend_from_slice(&arith_flags);
        }
        X86Instr::MulDiv {
            op: MulDivOp::Div,
            sz: OpSize::D32,
            src: RmOperand::Mem(addr),
        } if is_valid_sib_addr(addr) => {
            eff.reads.extend([X86Loc::Rdx, X86Loc::Rax]);
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.writes.extend([X86Loc::Rax, X86Loc::Rdx]);
            eff.kills.extend_from_slice(&arith_flags);
        }
        // Wave 2: `cdqe`/`cdq`/`cqo`
        X86Instr::SignExt(SignExtOp::Cdqe) => {
            eff.reads.push(X86Loc::Rax);
            eff.writes.push(X86Loc::Rax);
        }
        X86Instr::SignExt(SignExtOp::Cdq | SignExtOp::Cqo) => {
            eff.reads.push(X86Loc::Rax);
            eff.writes.push(X86Loc::Rdx);
        }
        // Wave 2: `cmovcc` mem & `setcc` mem
        X86Instr::Cmovcc {
            cc,
            sz: OpSize::Q64 | OpSize::D32,
            dst: d,
            src: RmOperand::Mem(addr),
        } if *d != Reg64::Rsp && is_valid_sib_addr(addr) => {
            eff.reads.extend(cond_code_flag_reads(*cc));
            eff.reads.push(d.to_loc());
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.writes.push(d.to_loc());
        }
        X86Instr::Setcc {
            cc,
            dst: RmOperand::Mem(addr),
        } if is_valid_sib_addr(addr) => {
            eff.reads.extend(cond_code_flag_reads(*cc));
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
        }
        // Wave 2/3: `bsr`/`bsf` (Q64/D32/W16 reg) & `tzcnt`/`lzcnt`/`popcnt` (Q64/D32 reg)
        X86Instr::Bsr {
            sz: OpSize::Q64 | OpSize::D32 | OpSize::W16,
            dst: d,
            src: RmOperand::Reg64(s),
        }
        | X86Instr::Bsf {
            sz: OpSize::Q64 | OpSize::D32 | OpSize::W16,
            dst: d,
            src: RmOperand::Reg64(s),
        } if *d != Reg64::Rsp => {
            eff.reads.extend([d.to_loc(), s.to_loc()]);
            eff.writes.push(d.to_loc());
            eff.writes.extend_from_slice(&arith_flags);
        }
        X86Instr::Tzcnt {
            sz: OpSize::Q64 | OpSize::D32,
            dst: d,
            src: RmOperand::Reg64(s),
        } if *d != Reg64::Rsp => {
            eff.reads.push(s.to_loc());
            eff.writes.push(d.to_loc());
            eff.kills.extend_from_slice(&arith_flags);
        }
        // Wave 2/3: `bt`/`bts`/`btr`/`btc` (Q64/D32 reg, reg/imm)
        X86Instr::BitTest {
            op,
            sz: OpSize::Q64 | OpSize::D32,
            dst: RmOperand::Reg64(d),
            bit: Operand::Rm(RmOperand::Reg64(b)),
            lock: false,
        } if *op == BitTestOp::Bt || *d != Reg64::Rsp => {
            eff.reads.extend([d.to_loc(), b.to_loc()]);
            if *op != BitTestOp::Bt {
                eff.writes.push(d.to_loc());
            }
            eff.writes
                .extend([X86Loc::Cf, X86Loc::Of, X86Loc::Sf, X86Loc::Af, X86Loc::Pf]);
        }
        X86Instr::BitTest {
            op,
            sz: OpSize::Q64 | OpSize::D32,
            dst: RmOperand::Reg64(d),
            bit: Operand::Imm(_),
            lock: false,
        } if *op == BitTestOp::Bt || *d != Reg64::Rsp => {
            eff.reads.push(d.to_loc());
            if *op != BitTestOp::Bt {
                eff.writes.push(d.to_loc());
            }
            eff.writes
                .extend([X86Loc::Cf, X86Loc::Of, X86Loc::Sf, X86Loc::Af, X86Loc::Pf]);
        }
        // Wave 3: RMW memory-destination ALU & `lock` ALU (`Add|Sub|And|Or|Xor`)
        X86Instr::Alu {
            op,
            sz,
            dst: RmOperand::Mem(addr),
            src,
        }
        | X86Instr::LockAlu { op, sz, addr, src }
            if alu_op_to_rmw_lean(*op).is_some()
                && is_valid_sib_addr(addr)
                && operand_supported_for_sz(*sz, src, false) =>
        {
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            match src {
                Operand::Rm(RmOperand::Reg64(s)) => eff.reads.push(s.to_loc()),
                Operand::Rm(RmOperand::Reg8(Reg8::Low(s))) => eff.reads.push(s.to_loc()),
                _ => {}
            }
            eff.writes.extend_from_slice(&cmp_writes);
            eff.kills.push(X86Loc::Af);
        }
        // Wave 3: memory-destination `inc`/`dec` & `lock inc`/`dec`
        X86Instr::Unary {
            op: UnaryOp::Inc | UnaryOp::Dec,
            dst: RmOperand::Mem(addr),
            ..
        }
        | X86Instr::LockIncDec {
            op: UnaryOp::Inc | UnaryOp::Dec,
            addr,
            ..
        } if is_valid_sib_addr(addr) => {
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.writes
                .extend([X86Loc::Pf, X86Loc::Zf, X86Loc::Sf, X86Loc::Of]);
            eff.kills.push(X86Loc::Af);
        }
        // Wave 3: `[lock] cmpxchg [addr], src`
        X86Instr::Cmpxchg {
            sz,
            dst: RmOperand::Mem(addr),
            src,
            ..
        } if is_valid_sib_addr(addr) && rm_reg_of_size(*sz, src).is_some() => {
            let s = rm_reg_of_size(*sz, src).unwrap();
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.reads.extend([X86Loc::Rax, s.to_loc()]);
            eff.writes.push(X86Loc::Rax);
            eff.writes.extend_from_slice(&cmp_writes);
            eff.kills.push(X86Loc::Af);
        }
        // Wave 3 Bonus: `xchg [addr], reg`
        X86Instr::XchgMem { sz, addr, reg }
            if is_valid_sib_addr(addr)
                && rm_reg_of_size(*sz, reg).is_some_and(|r| r != Reg64::Rsp) =>
        {
            let r = rm_reg_of_size(*sz, reg).unwrap();
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.reads.push(r.to_loc());
            eff.writes.push(r.to_loc());
        }
        // Wave 3: SSE2 moves, bitwise, packed-int, shuffles, shifts, `pmovmskb`
        X86Instr::MovdToXmm { dst, src } | X86Instr::MovqToXmm { dst, src } => match src {
            RmOperand::Reg64(s) => {
                eff.reads.push(s.to_loc());
                eff.writes.push(dst.to_loc());
            }
            RmOperand::Mem(addr) if is_valid_sib_addr(addr) => {
                eff.reads.extend(mem_addr_reads(addr, has_alloca));
                eff.writes.push(dst.to_loc());
            }
            _ => bail!("0x{:x}: unsupported `movd/movq` to XMM operand `{src:?}`", ins.off),
        },
        X86Instr::MovqXmm {
            dst: XmmRm::Xmm(d),
            src: XmmRm::Xmm(s),
        } => {
            eff.reads.push(s.to_loc());
            eff.writes.push(d.to_loc());
        }
        X86Instr::MovqXmm {
            dst: XmmRm::Xmm(d),
            src: XmmRm::Mem(addr),
        } if is_valid_sib_addr(addr) => {
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.writes.push(d.to_loc());
        }
        X86Instr::MovqXmm {
            dst: XmmRm::Mem(addr),
            src: XmmRm::Xmm(s),
        } if is_valid_sib_addr(addr) => {
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.reads.push(s.to_loc());
        }
        X86Instr::SseBitwise {
            dst,
            src: XmmRm::Xmm(s),
            ..
        } => {
            eff.reads.extend([dst.to_loc(), s.to_loc()]);
            eff.writes.push(dst.to_loc());
        }
        X86Instr::SseBitwise {
            dst,
            src: XmmRm::Mem(addr),
            ..
        } if is_valid_sib_addr(addr) => {
            eff.reads.push(dst.to_loc());
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.writes.push(dst.to_loc());
        }
        X86Instr::SsePackedInt {
            op,
            dst,
            src: XmmRm::Xmm(s),
        } if sse_packed_raw_name(*op).is_some() => {
            if !(matches!(op, SsePackedIntOp::Pcmpeq(_)) && dst == s) {
                eff.reads.extend([dst.to_loc(), s.to_loc()]);
            }
            eff.writes.push(dst.to_loc());
        }
        X86Instr::SsePackedInt {
            op,
            dst,
            src: XmmRm::Mem(addr),
        } if sse_packed_raw_name(*op).is_some() && is_valid_sib_addr(addr) => {
            eff.reads.push(dst.to_loc());
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.writes.push(dst.to_loc());
        }
        X86Instr::SseShuffle {
            dst,
            src: XmmRm::Xmm(s),
            ..
        } => {
            eff.reads.push(s.to_loc());
            eff.writes.push(dst.to_loc());
        }
        X86Instr::SseShuffle {
            dst,
            src: XmmRm::Mem(addr),
            ..
        } if is_valid_sib_addr(addr) => {
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.writes.push(dst.to_loc());
        }
        X86Instr::SseShiftImm { op, dst, .. } if sse_shift_raw_name(*op).is_some() => {
            eff.reads.push(dst.to_loc());
            eff.writes.push(dst.to_loc());
        }
        X86Instr::Pmovmskb { dst, src } if *dst != Reg64::Rsp => {
            eff.reads.push(src.to_loc());
            eff.writes.push(dst.to_loc());
        }
        // Wave 4 / AVX2: VEX 128/256-bit moves, bitwise, packed-int, shifts, blends, broadcasts,
        // permutes, `vptest`, and `vzeroupper`
        X86Instr::Vzeroupper => {
            eff.writes.extend_from_slice(&X86Loc::ALL_YMM_HIS);
        }
        X86Instr::VexMoveLoad {
            w,
            dst,
            src: XmmRm::Xmm(s),
            ..
        } => {
            eff.reads.push(s.to_loc());
            if *w == VexWidth::W256 {
                eff.reads.push(s.to_ymm_hi_loc());
            }
            eff.writes.push(dst.to_loc());
            eff.writes.push(dst.to_ymm_hi_loc());
        }
        X86Instr::VexMoveLoad {
            dst,
            src: XmmRm::Mem(addr),
            ..
        } if is_valid_sib_addr(addr) => {
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.writes.push(dst.to_loc());
            eff.writes.push(dst.to_ymm_hi_loc());
        }
        X86Instr::VexMoveStore { w, addr, src, .. } if is_valid_sib_addr(addr) => {
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.reads.push(src.to_loc());
            if *w == VexWidth::W256 {
                eff.reads.push(src.to_ymm_hi_loc());
            }
        }
        X86Instr::VexBitwise {
            w,
            op,
            dst,
            src1,
            src2: XmmRm::Xmm(s2),
        } => {
            let is_zero = matches!(
                op,
                SseBitwiseOp::Pxor | SseBitwiseOp::Xorps | SseBitwiseOp::Xorpd
            ) && src1 == s2;
            if !is_zero {
                eff.reads.push(src1.to_loc());
                eff.reads.push(s2.to_loc());
                if *w == VexWidth::W256 {
                    eff.reads.push(src1.to_ymm_hi_loc());
                    eff.reads.push(s2.to_ymm_hi_loc());
                }
            }
            eff.writes.push(dst.to_loc());
            eff.writes.push(dst.to_ymm_hi_loc());
        }
        X86Instr::VexBitwise {
            w,
            dst,
            src1,
            src2: XmmRm::Mem(addr),
            ..
        } if is_valid_sib_addr(addr) => {
            eff.reads.push(src1.to_loc());
            if *w == VexWidth::W256 {
                eff.reads.push(src1.to_ymm_hi_loc());
            }
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.writes.push(dst.to_loc());
            eff.writes.push(dst.to_ymm_hi_loc());
        }
        X86Instr::VexPackedInt {
            w,
            op,
            dst,
            src1,
            src2: XmmRm::Xmm(s2),
        } if sse_packed_raw_name(*op).is_some() => {
            eff.reads.push(src1.to_loc());
            eff.reads.push(s2.to_loc());
            if *w == VexWidth::W256 {
                eff.reads.push(src1.to_ymm_hi_loc());
                eff.reads.push(s2.to_ymm_hi_loc());
            }
            eff.writes.push(dst.to_loc());
            eff.writes.push(dst.to_ymm_hi_loc());
        }
        X86Instr::VexPackedInt {
            w,
            op,
            dst,
            src1,
            src2: XmmRm::Mem(addr),
        } if sse_packed_raw_name(*op).is_some() && is_valid_sib_addr(addr) => {
            eff.reads.push(src1.to_loc());
            if *w == VexWidth::W256 {
                eff.reads.push(src1.to_ymm_hi_loc());
            }
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.writes.push(dst.to_loc());
            eff.writes.push(dst.to_ymm_hi_loc());
        }
        X86Instr::VexShiftImm { w, op, dst, src, .. } if sse_shift_raw_name(*op).is_some() => {
            eff.reads.push(src.to_loc());
            if *w == VexWidth::W256 {
                eff.reads.push(src.to_ymm_hi_loc());
            }
            eff.writes.push(dst.to_loc());
            eff.writes.push(dst.to_ymm_hi_loc());
        }
        X86Instr::VexBlendImm {
            w,
            dst,
            src1,
            src2: XmmRm::Xmm(s2),
            ..
        } => {
            eff.reads.push(src1.to_loc());
            eff.reads.push(s2.to_loc());
            if *w == VexWidth::W256 {
                eff.reads.push(src1.to_ymm_hi_loc());
                eff.reads.push(s2.to_ymm_hi_loc());
            }
            eff.writes.push(dst.to_loc());
            eff.writes.push(dst.to_ymm_hi_loc());
        }
        X86Instr::VexBlendImm {
            w,
            dst,
            src1,
            src2: XmmRm::Mem(addr),
            ..
        } if is_valid_sib_addr(addr) => {
            eff.reads.push(src1.to_loc());
            if *w == VexWidth::W256 {
                eff.reads.push(src1.to_ymm_hi_loc());
            }
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.writes.push(dst.to_loc());
            eff.writes.push(dst.to_ymm_hi_loc());
        }
        X86Instr::VexBroadcast {
            dst,
            src: XmmRm::Xmm(s),
            ..
        } => {
            eff.reads.push(s.to_loc());
            eff.writes.push(dst.to_loc());
            eff.writes.push(dst.to_ymm_hi_loc());
        }
        X86Instr::VexBroadcast {
            dst,
            src: XmmRm::Mem(addr),
            ..
        } if is_valid_sib_addr(addr) => {
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.writes.push(dst.to_loc());
            eff.writes.push(dst.to_ymm_hi_loc());
        }
        X86Instr::VexPerm {
            op,
            dst,
            src1,
            src2: XmmRm::Xmm(s2),
            ..
        } => {
            if *op == VexPermOp::Vpermd {
                eff.reads.push(src1.to_loc());
                eff.reads.push(src1.to_ymm_hi_loc());
            }
            eff.reads.push(s2.to_loc());
            eff.reads.push(s2.to_ymm_hi_loc());
            eff.writes.push(dst.to_loc());
            eff.writes.push(dst.to_ymm_hi_loc());
        }
        X86Instr::VexPerm {
            op,
            dst,
            src1,
            src2: XmmRm::Mem(addr),
            ..
        } if is_valid_sib_addr(addr) => {
            if *op == VexPermOp::Vpermd {
                eff.reads.push(src1.to_loc());
                eff.reads.push(src1.to_ymm_hi_loc());
            }
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.writes.push(dst.to_loc());
            eff.writes.push(dst.to_ymm_hi_loc());
        }
        X86Instr::VexTest {
            w,
            dst,
            src: XmmRm::Xmm(s),
        } => {
            eff.reads.push(dst.to_loc());
            eff.reads.push(s.to_loc());
            if *w == VexWidth::W256 {
                eff.reads.push(dst.to_ymm_hi_loc());
                eff.reads.push(s.to_ymm_hi_loc());
            }
            eff.writes.extend_from_slice(&arith_flags);
        }
        X86Instr::VexTest {
            w,
            dst,
            src: XmmRm::Mem(addr),
        } if is_valid_sib_addr(addr) => {
            eff.reads.push(dst.to_loc());
            if *w == VexWidth::W256 {
                eff.reads.push(dst.to_ymm_hi_loc());
            }
            eff.reads.extend(mem_addr_reads(addr, has_alloca));
            eff.writes.extend_from_slice(&arith_flags);
        }
        other => {
            bail!(
                "0x{:x} ({}): instruction `{other:?}` is not yet supported by `ProofLib.X86.Lowering.Cert.stepNormalInsn?`",
                ins.off,
                ins.bytes
                    .iter()
                    .map(|b| format!("{b:02x}"))
                    .collect::<Vec<_>>()
                    .join(" ")
            );
        }
    }
    Ok(eff)
}

type BlockParamsAndCallees = (Vec<Vec<X86Loc>>, BTreeMap<u64, X86CertCc>);

/// Compute per-instruction `in_frame` flags (`fs.frame_bytes > 0` before each instruction) for one block.
fn block_in_frame_flags(
    blk: &MachBlock<DecodedX86Insn>,
    relocs: &[X86AtomReloc],
    switch_tables: &BTreeMap<(X86TargetRef, i64), Vec<u64>>,
    entry_fs: &X86FrameState,
) -> Vec<bool> {
    let mut out = Vec::with_capacity(blk.insns.len());
    let mut fb = entry_fs.frame_bytes;
    for ins in &blk.insns {
        out.push(fb > 0);
        if detect_callee_reloc(ins, relocs).is_some()
            || detect_local_self_call(ins, relocs).is_some()
            || detect_data_ref_reloc(ins, relocs).is_some()
            || detect_switch_site(ins, relocs, switch_tables).is_some()
        {
            continue;
        }
        match &ins.instr {
            X86Instr::Push {
                sz: OpSize::Q64,
                src: Operand::Rm(RmOperand::Reg64(r)),
            } => {
                if fb > 0 || callee_saved_idx(*r).is_none() {
                    fb += 8;
                }
            }
            X86Instr::Pop {
                sz: OpSize::Q64,
                dst: RmOperand::Reg64(r),
            } if callee_saved_idx(*r).is_none() => {
                fb = fb.saturating_sub(8);
            }
            X86Instr::Alu {
                op: AluOp::Sub,
                sz: OpSize::Q64,
                dst: RmOperand::Reg64(Reg64::Rsp),
                src: Operand::Imm(imm),
            } => {
                fb = fb.saturating_add(*imm as usize);
            }
            X86Instr::Alu {
                op: AluOp::Add,
                sz: OpSize::Q64,
                dst: RmOperand::Reg64(Reg64::Rsp),
                src: Operand::Imm(imm),
            } => {
                fb = fb.saturating_sub(*imm as usize);
            }
            _ => {}
        }
    }
    out
}

/// Compute `blkParamLocs` and per-callsite `X86CertCc` assignments via forward definedness +
/// backward liveness over the Cert-supported instruction effects.
#[allow(clippy::too_many_arguments)]
fn compute_block_params_and_callee_ccs(
    cfg: &MachCfg<DecodedX86Insn, X86Loc>,
    relocs: &[X86AtomReloc],
    switch_tables: &BTreeMap<(X86TargetRef, i64), Vec<u64>>,
    frames: &[X86FrameState],
    off_to_blk: &BTreeMap<u64, BlockId>,
    entry_cc: X86CertCc,
    callee_overrides: &BTreeMap<String, X86CertCc>,
    has_alloca: bool,
) -> Result<BlockParamsAndCallees> {
    let n = cfg.blocks.len();
    let entry_idx = cfg.entry as usize;

    let blk_in_frame: Vec<Vec<bool>> = cfg
        .blocks
        .iter()
        .enumerate()
        .map(|(bi, blk)| block_in_frame_flags(blk, relocs, switch_tables, &frames[bi]))
        .collect();

    // Seed initial per-callsite calling conventions.
    let mut callee_ccs: BTreeMap<u64, X86CertCc> = BTreeMap::new();
    let mut overridden_call_offs: BTreeSet<u64> = BTreeSet::new();
    for blk in &cfg.blocks {
        if is_trap_block(blk) {
            continue;
        }
        for ins in &blk.insns {
            if let Some((r, is_tail, _)) = detect_callee_reloc(ins, relocs) {
                let name = r.target.display_name();
                if callee_overrides.contains_key(&name) {
                    overridden_call_offs.insert(ins.off);
                }
                let chosen = choose_callee_cc(&r.target, is_tail, entry_cc, None, callee_overrides);
                callee_ccs.insert(ins.off, chosen);
            } else if detect_local_self_call(ins, relocs).is_some() {
                callee_ccs.insert(ins.off, entry_cc);
                overridden_call_offs.insert(ins.off);
            } else if matches!(ins.instr, X86Instr::CallInd { .. }) {
                let chosen = callee_overrides
                    .get("*")
                    .copied()
                    .unwrap_or(entry_cc);
                if callee_overrides.contains_key("*") {
                    overridden_call_offs.insert(ins.off);
                }
                callee_ccs.insert(ins.off, chosen);
            }
        }
    }

    let mut def_in: Vec<Option<BTreeSet<X86Loc>>>;
    let mut live_in: Vec<BTreeSet<X86Loc>>;

    loop {
        // 1. Forward may-defined analysis (tracking locations that may hold VarId < depth on at least
        //    one predecessor path; non-defining predecessor edges materialize `.undef` via `consumeUndefLocs`).
        def_in = vec![None; n];
        let mut entry_def: BTreeSet<X86Loc> = entry_cc.arg_locs().into_iter().collect();
        entry_def.retain(|&l| is_param_loc_valid(l, &frames[entry_idx]));
        def_in[entry_idx] = Some(entry_def);

        let mut changed = true;
        while changed {
            changed = false;
            for bi in 0..n {
                let Some(mut cur_def) = def_in[bi].clone() else {
                    continue;
                };
                let blk = &cfg.blocks[bi];
                if is_trap_block(blk) {
                    continue;
                }
                for (ii, ins) in blk.insns.iter().enumerate() {
                    let eff = cert_insn_effect(
                        ins,
                        relocs,
                        switch_tables,
                        entry_cc,
                        &callee_ccs,
                        has_alloca,
                        blk_in_frame[bi][ii],
                    )?;
                    if eff.is_call_reset {
                        cur_def.retain(|l| is_callee_saved_loc(*l));
                        for w in eff.writes {
                            cur_def.insert(w);
                        }
                    } else {
                        for k in eff.kills {
                            cur_def.remove(&k);
                        }
                        if let Some(g) = eff.writes_ghost_from_rsp {
                            cur_def.remove(&g);
                        }
                        for w in eff.writes {
                            cur_def.insert(w);
                        }
                    }
                }
                for succ in block_successors(blk, relocs, switch_tables, off_to_blk) {
                    let si = succ as usize;
                    let mut filtered = cur_def.clone();
                    filtered.retain(|&l| is_param_loc_valid(l, &frames[si]));
                    match &mut def_in[si] {
                        None => {
                            def_in[si] = Some(filtered);
                            changed = true;
                        }
                        Some(prev) => {
                            let old_len = prev.len();
                            prev.extend(filtered);
                            if prev.len() != old_len {
                                changed = true;
                            }
                        }
                    }
                }
            }
        }

        // 2. Backward liveness over exact Cert instruction effects.
        live_in = vec![BTreeSet::new(); n];
        let mut upgraded_any = false;
        let mut live_changed = true;
        while live_changed {
            live_changed = false;
            for bi in (0..n).rev() {
                let blk = &cfg.blocks[bi];
                if is_trap_block(blk) {
                    continue;
                }
                let mut cur_live = BTreeSet::new();
                for succ in block_successors(blk, relocs, switch_tables, off_to_blk) {
                    cur_live.extend(live_in[succ as usize].iter().copied());
                }
                for (ii, ins) in blk.insns.iter().enumerate().rev() {
                    let eff = cert_insn_effect(
                        ins,
                        relocs,
                        switch_tables,
                        entry_cc,
                        &callee_ccs,
                        has_alloca,
                        blk_in_frame[bi][ii],
                    )?;
                    if eff.is_call_reset {
                        // Auto-upgrade non-overridden non-tail calls to 2-register return (`rax, rdx`)
                        // when `rdx` is live immediately after the call (common Rust ABI returns).
                        if cur_live.contains(&X86Loc::Rdx)
                            && !overridden_call_offs.contains(&ins.off)
                            && let Some(cur_cc) = callee_ccs.get(&ins.off).copied()
                        {
                            let upgraded = match cur_cc {
                                X86CertCc::Sysv6 | X86CertCc::SysvSret | X86CertCc::Sysv2 => {
                                    Some(X86CertCc::Sysv6Ret2)
                                }
                                X86CertCc::SysvFloat1 => Some(X86CertCc::SysvFloat1Ret2),
                                _ => None,
                            };
                            if let Some(new_cc) = upgraded {
                                callee_ccs.insert(ins.off, new_cc);
                                upgraded_any = true;
                            }
                        }
                        cur_live.retain(|l| is_callee_saved_loc(*l));
                        for w in &eff.writes {
                            cur_live.remove(w);
                        }
                    } else {
                        for w in &eff.writes {
                            cur_live.remove(w);
                        }
                        for k in &eff.kills {
                            cur_live.remove(k);
                        }
                        if let Some(g) = eff.writes_ghost_from_rsp {
                            cur_live.remove(&g);
                        }
                    }
                    for r in &eff.reads {
                        cur_live.insert(*r);
                    }
                }
                cur_live.retain(|&l| is_param_loc_valid(l, &frames[bi]));
                if cur_live != live_in[bi] {
                    live_in[bi] = cur_live;
                    live_changed = true;
                }
            }
        }

        if !upgraded_any {
            break;
        }
    }

    // 3. Build canonical ordered `blkParamLocs`:
    //    - entry block ALWAYS uses `entry_cc.arg_locs()` in exact ABI order;
    //    - other blocks use `live_in[b] ∩ def_in[b]` in deterministic `X86Loc` order.
    let mut blk_param_locs = Vec::with_capacity(n);
    for bi in 0..n {
        if bi == entry_idx {
            blk_param_locs.push(entry_cc.arg_locs());
        } else {
            let defs = def_in[bi].clone().unwrap_or_default();
            let mut locs: Vec<X86Loc> = live_in[bi]
                .iter()
                .copied()
                .filter(|l| defs.contains(l) && is_param_loc_valid(*l, &frames[bi]))
                .collect();
            locs.sort();
            blk_param_locs.push(locs);
        }
    }
    Ok((blk_param_locs, callee_ccs))
}

fn rm_reg_of_size(sz: OpSize, rm: &RmOperand) -> Option<Reg64> {
    match rm {
        RmOperand::Reg64(r) if sz != OpSize::B8 => Some(*r),
        RmOperand::Reg8(Reg8::Low(r)) if sz == OpSize::B8 => Some(*r),
        _ => None,
    }
}

fn operand_supported_for_sz(sz: OpSize, op: &Operand, allow_mem: bool) -> bool {
    match op {
        Operand::Imm(_) => true,
        Operand::Rm(RmOperand::Reg64(_)) => sz != OpSize::B8,
        Operand::Rm(RmOperand::Reg8(Reg8::Low(_))) => sz == OpSize::B8,
        Operand::Rm(RmOperand::Mem(addr)) => allow_mem && is_valid_sib_addr(addr),
        _ => false,
    }
}

fn shift_imm_supported(op: ShiftOp, sz: OpSize, cnt: ShiftCount) -> bool {
    let raw = match cnt {
        ShiftCount::One => 1usize,
        ShiftCount::Imm(k) => k as usize,
        ShiftCount::Cl => return false,
    };
    let count = raw & if sz == OpSize::Q64 { 63 } else { 31 };
    if count == 0 {
        return true;
    }
    match op {
        ShiftOp::Shl | ShiftOp::Shr | ShiftOp::Sar => count < (sz.bits() as usize),
        ShiftOp::Rol | ShiftOp::Ror => true,
        _ => false,
    }
}

fn op_size_w_lean(sz: OpSize) -> (&'static str, u32) {
    match sz {
        OpSize::B8 => (".w8", 8),
        OpSize::W16 => (".w16", 16),
        OpSize::D32 => (".w32", 32),
        OpSize::Q64 => (".w64", 64),
    }
}

fn bv_of_size_lean(sz: OpSize, val: u64) -> String {
    match sz {
        OpSize::B8 => bv8_lean(val as u8),
        OpSize::W16 => bv16_lean(val as u16),
        OpSize::D32 => bv32_lean(val as u32),
        OpSize::Q64 => bv64_lean(val),
    }
}

fn const_size_op_lean(sz: OpSize, imm: u64) -> String {
    let (w, _) = op_size_w_lean(sz);
    format!(".pure (.const {w} {}) []", bv_of_size_lean(sz, imm))
}

fn emit_trunc_gpr_size_ops(sz: OpSize, v: VarId) -> (Vec<String>, u32, VarId) {
    match sz {
        OpSize::Q64 => (vec![], 0, v),
        OpSize::D32 => (vec![format!(".pure (.trunc .w64 .w32) [{v}]")], 1, 0),
        OpSize::W16 => (vec![format!(".pure (.trunc .w64 .w16) [{v}]")], 1, 0),
        OpSize::B8 => (vec![format!(".pure (.trunc .w64 .w8) [{v}]")], 1, 0),
    }
}

fn emit_write_gpr_size_ops(sz: OpSize, v_dst_old: VarId, v_res: VarId) -> (Vec<String>, u32, VarId) {
    match sz {
        OpSize::Q64 => (vec![], 0, v_res),
        OpSize::D32 => (vec![format!(".pure (.zext .w32 .w64) [{v_res}]")], 1, 0),
        OpSize::W16 => (
            vec![
                format!(".pure (.zext .w16 .w64) [{v_res}]"),
                format!(".pure (.insertBits .w64 0 16) [{}, 0]", v_dst_old + 1),
            ],
            2,
            0,
        ),
        OpSize::B8 => (
            vec![
                format!(".pure (.zext .w8 .w64) [{v_res}]"),
                format!(".pure (.insertBits .w64 0 8) [{}, 0]", v_dst_old + 1),
            ],
            2,
            0,
        ),
    }
}

/// Mirror of `Cert.lean.aluCoreOps`. Returns `(ops, n_push, v_res, v_cf, v_pf, v_zf, v_sf, v_of)`.
#[allow(clippy::type_complexity)]
fn emit_alu_core_ops(
    op: AluOp,
    sz: OpSize,
    va: VarId,
    vb: VarId,
    v_cf: Option<VarId>,
) -> Result<(Vec<String>, u32, VarId, VarId, VarId, VarId, VarId, VarId)> {
    let (w, _) = op_size_w_lean(sz);
    let zero = bv_of_size_lean(sz, 0);
    match op {
        AluOp::Add | AluOp::Sub | AluOp::Cmp => {
            let (bop, uovf, sovf) = if op == AluOp::Add {
                (".add", ".addU", ".addS")
            } else {
                (".sub", ".subU", ".subS")
            };
            let mut ops = vec![
                format!(".pure (.bin {bop} {w}) [{va}, {vb}]"),
                format!(".pure (.const {w} {zero}) []"),
                format!(".pure (.cmp .eq {w}) [1, 0]"),
                format!(".pure (.cmp .slt {w}) [2, 1]"),
                format!(".pure (.ovf {uovf} {w}) [{}, {}]", va + 4, vb + 4),
                format!(".pure (.ovf {sovf} {w}) [{}, {}]", va + 5, vb + 5),
            ];
            if sz == OpSize::B8 {
                ops.push(".pure .parity8 [5]".to_string());
                Ok((ops, 7, 6, 2, 0, 4, 3, 1))
            } else {
                ops.push(format!(".pure (.trunc {w} .w8) [5]"));
                ops.push(".pure .parity8 [0]".to_string());
                Ok((ops, 8, 7, 3, 0, 5, 4, 2))
            }
        }
        AluOp::And | AluOp::Or | AluOp::Xor => {
            let bop = match op {
                AluOp::And => ".and",
                AluOp::Or => ".or",
                _ => ".xor",
            };
            let mut ops = vec![
                format!(".pure (.bin {bop} {w}) [{va}, {vb}]"),
                format!(".pure (.const {w} {zero}) []"),
                format!(".pure (.cmp .eq {w}) [1, 0]"),
                format!(".pure (.cmp .slt {w}) [2, 1]"),
                ".pure (.constBool false) []".to_string(),
            ];
            if sz == OpSize::B8 {
                ops.push(".pure .parity8 [4]".to_string());
                Ok((ops, 6, 5, 1, 0, 3, 2, 1))
            } else {
                ops.push(format!(".pure (.trunc {w} .w8) [4]"));
                ops.push(".pure .parity8 [0]".to_string());
                Ok((ops, 7, 6, 2, 0, 4, 3, 2))
            }
        }
        AluOp::Adc | AluOp::Sbb => {
            let vcf = v_cf.ok_or_else(|| anyhow!("`{op:?}` requires bound CF"))?;
            let is_sbb = op == AluOp::Sbb;
            let (val_op, c_op, o_op) = if is_sbb {
                (".sbb", ".sbbBorrow", ".sbbOvf")
            } else {
                (".adc", ".adcCarry", ".adcOvf")
            };
            let mut ops = vec![
                format!(".pure ({val_op} {w}) [{va}, {vb}, {vcf}]"),
                format!(".pure ({c_op} {w}) [{}, {}, {}]", va + 1, vb + 1, vcf + 1),
                format!(".pure ({o_op} {w}) [{}, {}, {}]", va + 2, vb + 2, vcf + 2),
                format!(".pure (.const {w} {zero}) []"),
                format!(".pure (.cmp .eq {w}) [3, 0]"),
                format!(".pure (.cmp .slt {w}) [4, 1]"),
            ];
            if sz == OpSize::B8 {
                ops.push(".pure .parity8 [5]".to_string());
                Ok((ops, 7, 6, 5, 0, 2, 1, 4))
            } else {
                ops.push(format!(".pure (.trunc {w} .w8) [5]"));
                ops.push(".pure .parity8 [0]".to_string());
                Ok((ops, 8, 7, 6, 0, 3, 2, 5))
            }
        }
    }
}

/// Mirror of `Cert.lean.shiftImmArithCoreOps`.
#[allow(clippy::type_complexity)]
fn emit_shift_imm_arith_core_ops(
    op: ShiftOp,
    sz: OpSize,
    va: VarId,
    count: usize,
) -> (Vec<String>, u32, VarId, VarId, VarId, VarId, VarId, Option<VarId>) {
    let (w, bits) = op_size_w_lean(sz);
    let bop = match op {
        ShiftOp::Shl => ".shl",
        ShiftOp::Shr => ".lshr",
        _ => ".ashr",
    };
    let cf_bit = if op == ShiftOp::Shl {
        (bits as usize) - count
    } else {
        count - 1
    };
    let mut ops = vec![
        format!(".pure (.const {w} {}) []", bv_of_size_lean(sz, count as u64)),
        format!(".pure (.bin {bop} {w}) [{}, 0]", va + 1),
        format!(".pure (.const {w} {}) []", bv_of_size_lean(sz, 0)),
        format!(".pure (.cmp .eq {w}) [1, 0]"),
        format!(".pure (.cmp .slt {w}) [2, 1]"),
        format!(".pure (.const {w} {}) []", bv_of_size_lean(sz, cf_bit as u64)),
        format!(".pure (.bin .lshr {w}) [{}, 0]", va + 6),
        format!(".pure (.const {w} {}) []", bv_of_size_lean(sz, 1)),
        format!(".pure (.bin .and {w}) [1, 0]"),
        format!(".pure (.cmp .ne {w}) [0, 6]"),
    ];
    let (np, v_res, v_cf, v_zf, v_sf, v_zero) = if sz == OpSize::B8 {
        ops.push(".pure .parity8 [8]".to_string());
        (11u32, 9u32, 1u32, 7u32, 6u32, 8u32)
    } else {
        ops.push(format!(".pure (.trunc {w} .w8) [8]"));
        ops.push(".pure .parity8 [0]".to_string());
        (12u32, 10u32, 2u32, 8u32, 7u32, 9u32)
    };
    if count == 1 {
        let of_op = match op {
            ShiftOp::Shl => format!(".pure .boolXor [{v_sf}, {v_cf}]"),
            ShiftOp::Shr => format!(".pure (.cmp .slt {w}) [{}, {v_zero}]", va + np),
            _ => ".pure (.constBool false) []".to_string(),
        };
        ops.push(of_op);
        (ops, np + 1, v_res + 1, v_cf + 1, 1, v_zf + 1, v_sf + 1, Some(0))
    } else {
        (ops, np, v_res, v_cf, 0, v_zf, v_sf, None)
    }
}

/// Mirror of `Cert.lean.rotateImmCoreOps`.
fn emit_rotate_imm_core_ops(
    is_left: bool,
    sz: OpSize,
    va: VarId,
    count: usize,
) -> (Vec<String>, u32, VarId, VarId) {
    let (w, _) = op_size_w_lean(sz);
    let bop = if is_left { ".rol" } else { ".ror" };
    if is_left {
        let ops = vec![
            format!(".pure (.const {w} {}) []", bv_of_size_lean(sz, count as u64)),
            format!(".pure (.bin {bop} {w}) [{}, 0]", va + 1),
            format!(".pure (.const {w} {}) []", bv_of_size_lean(sz, 1)),
            format!(".pure (.bin .and {w}) [1, 0]"),
            format!(".pure (.const {w} {}) []", bv_of_size_lean(sz, 0)),
            format!(".pure (.cmp .ne {w}) [1, 0]"),
        ];
        (ops, 6, 4, 0)
    } else {
        let ops = vec![
            format!(".pure (.const {w} {}) []", bv_of_size_lean(sz, count as u64)),
            format!(".pure (.bin {bop} {w}) [{}, 0]", va + 1),
            format!(".pure (.const {w} {}) []", bv_of_size_lean(sz, 0)),
            format!(".pure (.cmp .slt {w}) [1, 0]"),
        ];
        (ops, 4, 2, 0)
    }
}

/// Mirror of `Cert.lean.memAddrSymOps`.
fn emit_mem_addr_sym_ops(
    m: &SymLocs,
    rsp_alloca_off: Option<i64>,
    sym_id: SymId,
    base: Option<Reg64>,
    index: Option<(Reg64, Scale)>,
    insn_off: u64,
) -> Result<(Vec<String>, u32)> {
    let req = |r: Reg64| -> Result<VarId> {
        let v = m.lookup(r.to_loc()).ok_or_else(|| {
            anyhow!("0x{insn_off:x}: relocated address register `{r:?}` is unbound")
        })?;
        if v >= m.depth() {
            bail!(
                "0x{insn_off:x}: relocated address register `{r:?}` maps to ghost-tail var {v} >= depth {} (requires non-zero alloca or non-ghost binding)",
                m.depth()
            );
        }
        Ok(v)
    };
    match (base, index) {
        (Some(b), None) => {
            if b == Reg64::Rsp
                && let Some(off) = rsp_alloca_off
            {
                let off_s = render_int_lit(off);
                Ok((
                    vec![format!(
                        "[.pure (.allocaAddr 0 {off_s}) [], .pure (.symAddr {sym_id} 0) [], .pure (.bin .add .w64) [1, 0]]"
                    )],
                    3,
                ))
            } else {
                let vb = req(b)?;
                Ok((
                    vec![format!(
                        "[.pure (.symAddr {sym_id} 0) [], .pure (.bin .add .w64) [{}, 0]]",
                        vb + 1
                    )],
                    2,
                ))
            }
        }
        (Some(b), Some((idx, sc))) => {
            let vi = req(idx)?;
            let sh = sc.shift();
            if b == Reg64::Rsp
                && let Some(off) = rsp_alloca_off
            {
                let off_s = render_int_lit(off);
                if sh == 0 {
                    Ok((
                        vec![format!(
                            "[.pure (.allocaAddr 0 {off_s}) [], .pure (.bin .add .w64) [0, {}], .pure (.symAddr {sym_id} 0) [], .pure (.bin .add .w64) [1, 0]]",
                            vi + 1
                        )],
                        4,
                    ))
                } else {
                    Ok((
                        vec![format!(
                            "[.pure (.allocaAddr 0 {off_s}) [], .pure (.const .w64 {}) [], .pure (.bin .shl .w64) [{}, 0], .pure (.bin .add .w64) [2, 0], .pure (.symAddr {sym_id} 0) [], .pure (.bin .add .w64) [1, 0]]",
                            bv64_lean(sh as u64),
                            vi + 2
                        )],
                        6,
                    ))
                }
            } else {
                let vb = req(b)?;
                if sh == 0 {
                    Ok((
                        vec![format!(
                            "[.pure (.bin .add .w64) [{vb}, {vi}], .pure (.symAddr {sym_id} 0) [], .pure (.bin .add .w64) [1, 0]]"
                        )],
                        3,
                    ))
                } else {
                    Ok((
                        vec![format!(
                            "[.pure (.const .w64 {}) [], .pure (.bin .shl .w64) [{}, 0], .pure (.bin .add .w64) [{}, 0], .pure (.symAddr {sym_id} 0) [], .pure (.bin .add .w64) [1, 0]]",
                            bv64_lean(sh as u64),
                            vi + 1,
                            vb + 2
                        )],
                        5,
                    ))
                }
            }
        }
        (None, Some((idx, sc))) => {
            let vi = req(idx)?;
            let sh = sc.shift();
            if sh == 0 {
                Ok((
                    vec![format!(
                        "[.pure (.symAddr {sym_id} 0) [], .pure (.bin .add .w64) [{}, 0]]",
                        vi + 1
                    )],
                    2,
                ))
            } else {
                Ok((
                    vec![format!(
                        "[.pure (.const .w64 {}) [], .pure (.bin .shl .w64) [{}, 0], .pure (.symAddr {sym_id} 0) [], .pure (.bin .add .w64) [1, 0]]",
                        bv64_lean(sh as u64),
                        vi + 1
                    )],
                    4,
                ))
            }
        }
        (None, None) => Ok((vec![format!("[.pure (.symAddr {sym_id} 0) []]")], 1)),
    }
}

/// Mirror of `Cert.lean.stepRelocDisp32Insn?`.
fn emit_reloc_disp32_ops(
    m: &mut SymLocs,
    rsp_alloca_off: Option<i64>,
    sym_id: SymId,
    info: Disp32MemInfo,
    insn_off: u64,
) -> Result<(Vec<String>, u32)> {
    let (mut chunks, n_a) = if info.rip_rel {
        (vec![format!("[.pure (.symAddr {sym_id} 0) []]")], 1u32)
    } else {
        emit_mem_addr_sym_ops(m, rsp_alloca_off, sym_id, info.base, info.index, insn_off)?
    };
    match info.op {
        Disp32MemOp::Mov64 => {
            chunks.push("[.load .w64 0]".to_string());
            let n = n_a + 1;
            m.shift(n);
            m.set(info.dst_gpr.to_loc(), 0);
            Ok((chunks, n))
        }
        Disp32MemOp::Mov32 => {
            chunks.push("[.load .w32 0, .pure (.zext .w32 .w64) [0]]".to_string());
            let n = n_a + 2;
            m.shift(n);
            m.set(info.dst_gpr.to_loc(), 0);
            Ok((chunks, n))
        }
        Disp32MemOp::MovzxB8_32 | Disp32MemOp::MovzxB8_64 => {
            chunks.push("[.load .w8 0, .pure (.zext .w8 .w64) [0]]".to_string());
            let n = n_a + 2;
            m.shift(n);
            m.set(info.dst_gpr.to_loc(), 0);
            Ok((chunks, n))
        }
        Disp32MemOp::MovzxW16_32 | Disp32MemOp::MovzxW16_64 => {
            chunks.push("[.load .w16 0, .pure (.zext .w16 .w64) [0]]".to_string());
            let n = n_a + 2;
            m.shift(n);
            m.set(info.dst_gpr.to_loc(), 0);
            Ok((chunks, n))
        }
        Disp32MemOp::MovsxB8_64 => {
            chunks.push("[.load .w8 0, .pure (.sext .w8 .w64) [0]]".to_string());
            let n = n_a + 2;
            m.shift(n);
            m.set(info.dst_gpr.to_loc(), 0);
            Ok((chunks, n))
        }
        Disp32MemOp::MovsxW16_64 => {
            chunks.push("[.load .w16 0, .pure (.sext .w16 .w64) [0]]".to_string());
            let n = n_a + 2;
            m.shift(n);
            m.set(info.dst_gpr.to_loc(), 0);
            Ok((chunks, n))
        }
        Disp32MemOp::MovsxB8_32 => {
            chunks.push(
                "[.load .w8 0, .pure (.sext .w8 .w32) [0], .pure (.zext .w32 .w64) [0]]".to_string(),
            );
            let n = n_a + 3;
            m.shift(n);
            m.set(info.dst_gpr.to_loc(), 0);
            Ok((chunks, n))
        }
        Disp32MemOp::MovsxW16_32 => {
            chunks.push(
                "[.load .w16 0, .pure (.sext .w16 .w32) [0], .pure (.zext .w32 .w64) [0]]"
                    .to_string(),
            );
            let n = n_a + 3;
            m.shift(n);
            m.set(info.dst_gpr.to_loc(), 0);
            Ok((chunks, n))
        }
        Disp32MemOp::Movsxd64 => {
            chunks.push("[.load .w32 0, .pure (.sext .w32 .w64) [0]]".to_string());
            let n = n_a + 2;
            m.shift(n);
            m.set(info.dst_gpr.to_loc(), 0);
            Ok((chunks, n))
        }
        Disp32MemOp::Lea64 => {
            m.shift(n_a);
            m.set(info.dst_gpr.to_loc(), 0);
            Ok((chunks, n_a))
        }
        Disp32MemOp::Lea32 => {
            chunks.push(
                "[.pure (.trunc .w64 .w32) [0], .pure (.zext .w32 .w64) [0]]".to_string(),
            );
            let n = n_a + 2;
            m.shift(n);
            m.set(info.dst_gpr.to_loc(), 0);
            Ok((chunks, n))
        }
        Disp32MemOp::SseMovupsLoad => {
            chunks.push("[.load .w128 0]".to_string());
            let n = n_a + 1;
            m.shift(n);
            m.set(info.dst_xmm.to_loc(), 0);
            Ok((chunks, n))
        }
        Disp32MemOp::SseMovapsLoad => {
            chunks.push(
                "[.pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0, .load .w128 4]".to_string(),
            );
            let n = n_a + 5;
            m.shift(n);
            m.set(info.dst_xmm.to_loc(), 0);
            Ok((chunks, n))
        }
        Disp32MemOp::Div32 => {
            let vd = m
                .lookup(X86Loc::Rdx)
                .ok_or_else(|| anyhow!("0x{insn_off:x}: `div32` requires bound RDX"))?;
            let va = m
                .lookup(X86Loc::Rax)
                .ok_or_else(|| anyhow!("0x{insn_off:x}: `div32` requires bound RAX"))?;
            chunks.push("[.load .w32 0]".to_string());
            chunks.push(format!("div32CoreOps {} {} 0", vd + n_a + 1, va + n_a + 1));
            let n = n_a + 14;
            m.shift(n);
            for fl in X86Loc::ARITH_FLAGS {
                m.kill(fl);
            }
            m.set_many(&[(X86Loc::Rax, 1), (X86Loc::Rdx, 0)]);
            Ok((chunks, n))
        }
    }
}

/// Mirror of `Cert.lean.stepCmpxchgAddrOps?`.
fn emit_cmpxchg_addr_ops(
    m: &mut SymLocs,
    sz: OpSize,
    src_reg: Reg64,
    mut chunks: Vec<String>,
    n_a: u32,
    insn_off: u64,
) -> Result<(Vec<String>, u32)> {
    let v_rax = m
        .lookup(X86Loc::Rax)
        .ok_or_else(|| anyhow!("0x{insn_off:x}: `cmpxchg` requires bound RAX"))?;
    let v_src = m
        .lookup(src_reg.to_loc())
        .ok_or_else(|| anyhow!("0x{insn_off:x}: `cmpxchg` requires bound `{src_reg:?}`"))?;
    let (mw, _) = op_size_w_lean(sz);
    let (e_ops, n_e, v_exp) = emit_trunc_gpr_size_ops(sz, v_rax + n_a);
    let (d_ops, n_d, v_des) = emit_trunc_gpr_size_ops(sz, v_src + n_a + n_e);
    if !e_ops.is_empty() {
        chunks.push(format!("[{}]", e_ops.join(", ")));
    }
    if !d_ops.is_empty() {
        chunks.push(format!("[{}]", d_ops.join(", ")));
    }
    chunks.push(format!(
        "[.casAtm {mw} .seqCst .seqCst {} {} {v_des}]",
        n_e + n_d,
        v_exp + n_d
    ));
    let (c_ops, n_c, _, v_cf, v_pf, v_zf, v_sf, v_of) =
        emit_alu_core_ops(AluOp::Sub, sz, v_exp + n_d + 1, 0, None)?;
    chunks.push(format!("[{}]", c_ops.join(", ")));
    let (w_ops, n_w, v_new_rax64) =
        emit_write_gpr_size_ops(sz, v_rax + n_a + n_e + n_d + 1 + n_c, n_c);
    if !w_ops.is_empty() {
        chunks.push(format!("[{}]", w_ops.join(", ")));
    }
    chunks.push(format!(
        "[.pure (.select (.int .w64)) [{}, {}, {v_new_rax64}]]",
        v_zf + n_w,
        v_rax + n_a + n_e + n_d + 1 + n_c + n_w
    ));
    let n_tot = n_a + n_e + n_d + 1 + n_c + n_w + 1;
    m.shift(n_tot);
    m.kill(X86Loc::Af);
    m.set_many(&[
        (X86Loc::Rax, 0),
        (X86Loc::Cf, v_cf + n_w + 1),
        (X86Loc::Pf, v_pf + n_w + 1),
        (X86Loc::Zf, v_zf + n_w + 1),
        (X86Loc::Sf, v_sf + n_w + 1),
        (X86Loc::Of, v_of + n_w + 1),
    ]);
    Ok((chunks, n_tot))
}

/// Mirror of `Cert.lean.stepRelocDisp32ExtInsn?`.
fn emit_reloc_disp32_ext_ops(
    m: &mut SymLocs,
    rsp_alloca_off: Option<i64>,
    sym_id: SymId,
    info: Disp32ExtInfo,
    insn_off: u64,
    used_raws: &mut BTreeSet<&'static str>,
) -> Result<(Vec<String>, u32)> {
    let (mut chunks, n_a) = if info.rip_rel {
        (vec![format!("[.pure (.symAddr {sym_id} 0) []]")], 1u32)
    } else {
        emit_mem_addr_sym_ops(m, rsp_alloca_off, sym_id, info.base, info.index, insn_off)?
    };
    let req_gpr = |m: &SymLocs, r: Reg64| -> Result<VarId> {
        let v = m
            .lookup(r.to_loc())
            .ok_or_else(|| anyhow!("0x{insn_off:x}: relocated ext insn requires bound `{r:?}`"))?;
        if v >= m.depth() {
            bail!(
                "0x{insn_off:x}: relocated ext insn GPR `{r:?}` maps to ghost-tail var {v} >= depth {}",
                m.depth()
            );
        }
        Ok(v)
    };
    let req_xmm = |m: &SymLocs, x: XmmReg| -> Result<VarId> {
        m.lookup(x.to_loc())
            .ok_or_else(|| anyhow!("0x{insn_off:x}: relocated ext insn requires bound `xmm{}`", x.0))
    };
    let req_ymm_hi = |m: &SymLocs, x: XmmReg| -> Result<VarId> {
        m.lookup(x.to_ymm_hi_loc()).ok_or_else(|| {
            anyhow!(
                "0x{insn_off:x}: relocated ext insn requires bound `ymmHi{}`",
                x.0
            )
        })
    };
    match info.op {
        Disp32ExtOp::MovStore64 => {
            let vs = req_gpr(m, info.reg_gpr)?;
            chunks.push(format!("[.store .w64 0 {}]", vs + n_a));
            m.shift(n_a);
            Ok((chunks, n_a))
        }
        Disp32ExtOp::MovStore32 => {
            let vs = req_gpr(m, info.reg_gpr)?;
            chunks.push(format!(
                "[.pure (.trunc .w64 .w32) [{}], .store .w32 1 0]",
                vs + n_a
            ));
            m.shift(n_a + 1);
            Ok((chunks, n_a + 1))
        }
        Disp32ExtOp::MovStore16 => {
            let vs = req_gpr(m, info.reg_gpr)?;
            chunks.push(format!(
                "[.pure (.trunc .w64 .w16) [{}], .store .w16 1 0]",
                vs + n_a
            ));
            m.shift(n_a + 1);
            Ok((chunks, n_a + 1))
        }
        Disp32ExtOp::MovStore8 => {
            let vs = req_gpr(m, info.reg_gpr)?;
            chunks.push(format!(
                "[.pure (.trunc .w64 .w8) [{}], .store .w8 1 0]",
                vs + n_a
            ));
            m.shift(n_a + 1);
            Ok((chunks, n_a + 1))
        }
        Disp32ExtOp::Mov8 => {
            let vd = req_gpr(m, info.reg_gpr)?;
            let (w_ops, n_w, v_new) = emit_write_gpr_size_ops(OpSize::B8, vd + n_a + 1, 0);
            chunks.push("[.load .w8 0]".to_string());
            if !w_ops.is_empty() {
                chunks.push(format!("[{}]", w_ops.join(", ")));
            }
            let n = n_a + 1 + n_w;
            m.shift(n);
            m.set(info.reg_gpr.to_loc(), v_new);
            Ok((chunks, n))
        }
        Disp32ExtOp::Mov16 => {
            let vd = req_gpr(m, info.reg_gpr)?;
            let (w_ops, n_w, v_new) = emit_write_gpr_size_ops(OpSize::W16, vd + n_a + 1, 0);
            chunks.push("[.load .w16 0]".to_string());
            if !w_ops.is_empty() {
                chunks.push(format!("[{}]", w_ops.join(", ")));
            }
            let n = n_a + 1 + n_w;
            m.shift(n);
            m.set(info.reg_gpr.to_loc(), v_new);
            Ok((chunks, n))
        }
        Disp32ExtOp::SseMovdquLoad => {
            chunks.push("[.load .w128 0]".to_string());
            let n = n_a + 1;
            m.shift(n);
            m.set(info.reg_xmm.to_loc(), 0);
            Ok((chunks, n))
        }
        Disp32ExtOp::SseMovdqaLoad => {
            chunks.push(
                "[.pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0, .load .w128 4]".to_string(),
            );
            let n = n_a + 5;
            m.shift(n);
            m.set(info.reg_xmm.to_loc(), 0);
            Ok((chunks, n))
        }
        Disp32ExtOp::SseMovdquStore | Disp32ExtOp::SseMovupsStore => {
            let vs = req_xmm(m, info.reg_xmm)?;
            chunks.push(format!("[.store .w128 0 {}]", vs + n_a));
            m.shift(n_a);
            Ok((chunks, n_a))
        }
        Disp32ExtOp::SseMovdqaStore | Disp32ExtOp::SseMovapsStore => {
            let vs = req_xmm(m, info.reg_xmm)?;
            chunks.push(format!(
                "[.pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0, .store .w128 4 {}]",
                vs + n_a + 4
            ));
            let n = n_a + 4;
            m.shift(n);
            Ok((chunks, n))
        }
        Disp32ExtOp::SseMovqLoad => {
            used_raws.insert("rawZext64ToV128");
            chunks.push("[.load .w64 0, .isaRaw rawZext64ToV128 [0]]".to_string());
            let n = n_a + 2;
            m.shift(n);
            m.set(info.reg_xmm.to_loc(), 0);
            Ok((chunks, n))
        }
        Disp32ExtOp::SseBitwiseMem(sop) => {
            let vd = req_xmm(m, info.reg_xmm)?;
            let raw = sse_bit_raw_name(sop);
            used_raws.insert(raw);
            chunks.push(format!(
                "[.pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0, .load .w128 4, .isaRaw {raw} [{}, 0]]",
                vd + n_a + 5
            ));
            let n = n_a + 6;
            m.shift(n);
            m.set(info.reg_xmm.to_loc(), 0);
            Ok((chunks, n))
        }
        Disp32ExtOp::SsePackedIntMem(pop) => {
            let vd = req_xmm(m, info.reg_xmm)?;
            let raw = sse_packed_raw_name(pop).ok_or_else(|| {
                anyhow!("0x{insn_off:x}: unsupported relocated SSE packed op `{pop:?}`")
            })?;
            used_raws.insert(raw);
            chunks.push(format!(
                "[.pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0, .load .w128 4, .isaRaw {raw} [{}, 0]]",
                vd + n_a + 5
            ));
            let n = n_a + 6;
            m.shift(n);
            m.set(info.reg_xmm.to_loc(), 0);
            Ok((chunks, n))
        }
        Disp32ExtOp::VexMoveLoad(w, kind) => {
            let (ops_str, n_extra, lo_idx, hi_idx) = match (w, kind.requires_align()) {
                (VexWidth::W128, false) => (
                    "[.load .w128 0, .pure (.const128 0#128) []]",
                    2u32,
                    1u32,
                    0u32,
                ),
                (VexWidth::W128, true) => (
                    "[.pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0, .load .w128 4, .pure (.const128 0#128) []]",
                    6,
                    1,
                    0,
                ),
                (VexWidth::W256, false) => (
                    "[.load .w128 0, .pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [2, 0], .load .w128 0]",
                    4,
                    3,
                    0,
                ),
                (VexWidth::W256, true) => (
                    "[.pure (.const .w64 31#64) [], .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0, .load .w128 4, .pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [6, 0], .load .w128 0]",
                    8,
                    3,
                    0,
                ),
            };
            chunks.push(ops_str.to_string());
            let n = n_a + n_extra;
            m.shift(n);
            m.set(info.reg_xmm.to_loc(), lo_idx);
            m.set(info.reg_xmm.to_ymm_hi_loc(), hi_idx);
            Ok((chunks, n))
        }
        Disp32ExtOp::VexMoveStore(w, kind) => {
            let v_lo = req_xmm(m, info.reg_xmm)?;
            let n_extra = match (w, kind.requires_align()) {
                (VexWidth::W128, false) => {
                    chunks.push(format!("[.store .w128 0 {}]", v_lo + n_a));
                    0u32
                }
                (VexWidth::W128, true) => {
                    chunks.push(format!(
                        "[.pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0, .store .w128 4 {}]",
                        v_lo + n_a + 4
                    ));
                    4
                }
                (VexWidth::W256, false) => {
                    let v_hi = req_ymm_hi(m, info.reg_xmm)?;
                    chunks.push(format!(
                        "[.store .w128 0 {}, .pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [1, 0], .store .w128 0 {}]",
                        v_lo + n_a,
                        v_hi + n_a + 2
                    ));
                    2
                }
                (VexWidth::W256, true) => {
                    let v_hi = req_ymm_hi(m, info.reg_xmm)?;
                    chunks.push(format!(
                        "[.pure (.const .w64 31#64) [], .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0, .store .w128 4 {}, .pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [5, 0], .store .w128 0 {}]",
                        v_lo + n_a + 4,
                        v_hi + n_a + 6
                    ));
                    6
                }
            };
            let n = n_a + n_extra;
            m.shift(n);
            Ok((chunks, n))
        }
        Disp32ExtOp::VexBitwiseMem(w, sop) => {
            let raw = sse_bit_raw_name(sop);
            used_raws.insert(raw);
            let v1_lo = req_xmm(m, info.src1_xmm)?;
            let n_extra = match w {
                VexWidth::W128 => {
                    chunks.push(format!(
                        "[.load .w128 0, .isaRaw {raw} [{}, 0], .pure (.const128 0#128) []]",
                        v1_lo + n_a + 1
                    ));
                    3u32
                }
                VexWidth::W256 => {
                    let v1_hi = req_ymm_hi(m, info.src1_xmm)?;
                    chunks.push(format!(
                        "[.load .w128 0, .pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [2, 0], .load .w128 0, .isaRaw {raw} [{}, 3], .isaRaw {raw} [{}, 1]]",
                        v1_lo + n_a + 4,
                        v1_hi + n_a + 5
                    ));
                    6
                }
            };
            let n = n_a + n_extra;
            m.shift(n);
            m.set(info.reg_xmm.to_loc(), 1);
            m.set(info.reg_xmm.to_ymm_hi_loc(), 0);
            Ok((chunks, n))
        }
        Disp32ExtOp::VexPackedIntMem(w, pop) => {
            let raw = sse_packed_raw_name(pop).ok_or_else(|| {
                anyhow!("0x{insn_off:x}: unsupported relocated VEX packed op `{pop:?}`")
            })?;
            used_raws.insert(raw);
            let v1_lo = req_xmm(m, info.src1_xmm)?;
            let n_extra = match w {
                VexWidth::W128 => {
                    chunks.push(format!(
                        "[.load .w128 0, .isaRaw {raw} [{}, 0], .pure (.const128 0#128) []]",
                        v1_lo + n_a + 1
                    ));
                    3u32
                }
                VexWidth::W256 => {
                    let v1_hi = req_ymm_hi(m, info.src1_xmm)?;
                    chunks.push(format!(
                        "[.load .w128 0, .pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [2, 0], .load .w128 0, .isaRaw {raw} [{}, 3], .isaRaw {raw} [{}, 1]]",
                        v1_lo + n_a + 4,
                        v1_hi + n_a + 5
                    ));
                    6
                }
            };
            let n = n_a + n_extra;
            m.shift(n);
            m.set(info.reg_xmm.to_loc(), 1);
            m.set(info.reg_xmm.to_ymm_hi_loc(), 0);
            Ok((chunks, n))
        }
        Disp32ExtOp::VexBlendImmMem(w, bop, imm) => {
            let raw = vex_blend_raw_name(bop);
            used_raws.insert(raw);
            let (imm_lo, imm_hi) = match bop {
                VexBlendImmOp::Vpblendw => (imm as u64, imm as u64),
                VexBlendImmOp::Vpblendd => ((imm & 0x0F) as u64, ((imm >> 4) & 0x0F) as u64),
            };
            let v1_lo = req_xmm(m, info.src1_xmm)?;
            let (n_extra, lo_idx) = match w {
                VexWidth::W128 => {
                    chunks.push(format!(
                        "[.load .w128 0, .pure (.const .w64 {}) [], .isaRaw {raw} [{}, 1, 0], .pure (.const128 0#128) []]",
                        bv64_lean(imm_lo),
                        v1_lo + n_a + 2
                    ));
                    (4u32, 1u32)
                }
                VexWidth::W256 => {
                    let v1_hi = req_ymm_hi(m, info.src1_xmm)?;
                    chunks.push(format!(
                        "[.load .w128 0, .pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [2, 0], .load .w128 0, .pure (.const .w64 {}) [], .isaRaw {raw} [{}, 4, 0], .pure (.const .w64 {}) [], .isaRaw {raw} [{}, 3, 0]]",
                        bv64_lean(imm_lo),
                        v1_lo + n_a + 5,
                        bv64_lean(imm_hi),
                        v1_hi + n_a + 7
                    ));
                    (8, 2)
                }
            };
            let n = n_a + n_extra;
            m.shift(n);
            m.set(info.reg_xmm.to_loc(), lo_idx);
            m.set(info.reg_xmm.to_ymm_hi_loc(), 0);
            Ok((chunks, n))
        }
        Disp32ExtOp::VexBroadcastMem(w, bop) => {
            let raw = vex_broadcast_raw_name(bop);
            used_raws.insert(raw);
            let (mw, zext_w) = match bop {
                VexBroadcastOp::Vpbroadcastb => (".w8", ".w8"),
                VexBroadcastOp::Vpbroadcastw => (".w16", ".w16"),
                VexBroadcastOp::Vpbroadcastd => (".w32", ".w32"),
            };
            let (n_extra, lo_idx, hi_idx) = match w {
                VexWidth::W128 => {
                    chunks.push(format!(
                        "[.load {mw} 0, .pure (.zext {zext_w} .w64) [0], .isaRaw {raw} [0], .pure (.const128 0#128) []]"
                    ));
                    (4u32, 1u32, 0u32)
                }
                VexWidth::W256 => {
                    chunks.push(format!(
                        "[.load {mw} 0, .pure (.zext {zext_w} .w64) [0], .isaRaw {raw} [0]]"
                    ));
                    (3, 0, 0)
                }
            };
            let n = n_a + n_extra;
            m.shift(n);
            m.set(info.reg_xmm.to_loc(), lo_idx);
            m.set(info.reg_xmm.to_ymm_hi_loc(), hi_idx);
            Ok((chunks, n))
        }
        Disp32ExtOp::VexPermMem(pop, imm) => {
            let n_extra = match pop {
                VexPermOp::Vpermd => {
                    used_raws.insert("rawAvxVpermd");
                    let v1_lo = req_xmm(m, info.src1_xmm)?;
                    let v1_hi = req_ymm_hi(m, info.src1_xmm)?;
                    chunks.push(format!(
                        "[.load .w128 0, .pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [2, 0], .load .w128 0, .isaRaw rawAvxVpermd [{}, {}, 3, 0]]",
                        v1_lo + n_a + 4,
                        v1_hi + n_a + 4
                    ));
                    6u32
                }
                VexPermOp::Vpermq => {
                    used_raws.insert("rawAvxVpermq");
                    chunks.push(format!(
                        "[.load .w128 0, .pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [2, 0], .load .w128 0, .pure (.const .w64 {}) [], .isaRaw rawAvxVpermq [4, 1, 0]]",
                        bv64_lean(imm as u64)
                    ));
                    7
                }
            };
            let n = n_a + n_extra;
            m.shift(n);
            m.set(info.reg_xmm.to_loc(), 1);
            m.set(info.reg_xmm.to_ymm_hi_loc(), 0);
            Ok((chunks, n))
        }
        Disp32ExtOp::VexTestMem(w) => {
            used_raws.insert("rawAvxVptest256");
            let va_lo = req_xmm(m, info.reg_xmm)?;
            let n_extra = match w {
                VexWidth::W128 => {
                    chunks.push(format!(
                        "[.load .w128 0, .pure (.const128 0#128) [], .isaRaw rawAvxVptest256 [{}, 0, 1, 0], .pure (.constBool false) []]",
                        va_lo + n_a + 2
                    ));
                    5u32
                }
                VexWidth::W256 => {
                    let va_hi = req_ymm_hi(m, info.reg_xmm)?;
                    chunks.push(format!(
                        "[.load .w128 0, .pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [2, 0], .load .w128 0, .isaRaw rawAvxVptest256 [{}, {}, 3, 0], .pure (.constBool false) []]",
                        va_lo + n_a + 4,
                        va_hi + n_a + 4
                    ));
                    7
                }
            };
            let n = n_a + n_extra;
            m.shift(n);
            m.set_many(&[
                (X86Loc::Zf, 2),
                (X86Loc::Cf, 1),
                (X86Loc::Pf, 0),
                (X86Loc::Af, 0),
                (X86Loc::Sf, 0),
                (X86Loc::Of, 0),
            ]);
            Ok((chunks, n))
        }
        Disp32ExtOp::AluRegMem(op, sz) => {
            let vd = req_gpr(m, info.reg_gpr)?;
            let (mw, _) = op_size_w_lean(sz);
            let v_cin = if matches!(op, AluOp::Adc | AluOp::Sbb) {
                Some(
                    m.lookup(X86Loc::Cf)
                        .ok_or_else(|| anyhow!("0x{insn_off:x}: `{op:?}` requires bound CF"))?,
                )
            } else {
                None
            };
            chunks.push(format!("[.load {mw} 0]"));
            let (t_ops, n_t, v_a) = emit_trunc_gpr_size_ops(sz, vd + n_a + 1);
            if !t_ops.is_empty() {
                chunks.push(format!("[{}]", t_ops.join(", ")));
            }
            let v_cin_sh = v_cin.map(|v| v + n_a + 1 + n_t);
            let (c_ops, n_c, v_res, v_cf, v_pf, v_zf, v_sf, v_of) =
                emit_alu_core_ops(op, sz, v_a, n_t, v_cin_sh)?;
            chunks.push(format!("[{}]", c_ops.join(", ")));
            if op == AluOp::Cmp {
                let n_tot = n_a + 1 + n_t + n_c;
                m.shift(n_tot);
                m.kill(X86Loc::Af);
                m.set_many(&[
                    (X86Loc::Cf, v_cf),
                    (X86Loc::Pf, v_pf),
                    (X86Loc::Zf, v_zf),
                    (X86Loc::Sf, v_sf),
                    (X86Loc::Of, v_of),
                ]);
                Ok((chunks, n_tot))
            } else {
                let (w_ops, n_w, v_new) =
                    emit_write_gpr_size_ops(sz, vd + n_a + 1 + n_t + n_c, v_res);
                if !w_ops.is_empty() {
                    chunks.push(format!("[{}]", w_ops.join(", ")));
                }
                let n_tot = n_a + 1 + n_t + n_c + n_w;
                m.sym_alu_flags(
                    info.reg_gpr,
                    n_tot,
                    v_new,
                    v_cf + n_w,
                    v_pf + n_w,
                    v_zf + n_w,
                    v_sf + n_w,
                    v_of + n_w,
                );
                Ok((chunks, n_tot))
            }
        }
        Disp32ExtOp::AluMemReg(op, sz, _) => {
            let vs = req_gpr(m, info.reg_gpr)?;
            let (mw, _) = op_size_w_lean(sz);
            if op == AluOp::Cmp {
                chunks.push(format!("[.load {mw} 0]"));
                let (b_ops, n_b, vb) = emit_trunc_gpr_size_ops(sz, vs + n_a + 1);
                if !b_ops.is_empty() {
                    chunks.push(format!("[{}]", b_ops.join(", ")));
                }
                let (c_ops, n_c, _, v_cf, v_pf, v_zf, v_sf, v_of) =
                    emit_alu_core_ops(AluOp::Cmp, sz, n_b, vb, None)?;
                chunks.push(format!("[{}]", c_ops.join(", ")));
                let n_tot = n_a + 1 + n_b + n_c;
                m.shift(n_tot);
                m.kill(X86Loc::Af);
                m.set_many(&[
                    (X86Loc::Cf, v_cf),
                    (X86Loc::Pf, v_pf),
                    (X86Loc::Zf, v_zf),
                    (X86Loc::Sf, v_sf),
                    (X86Loc::Of, v_of),
                ]);
                Ok((chunks, n_tot))
            } else {
                let rop = alu_op_to_rmw_lean(op)
                    .ok_or_else(|| anyhow!("0x{insn_off:x}: unsupported RMW op `{op:?}`"))?;
                let (b_ops, n_b, vb) = emit_trunc_gpr_size_ops(sz, vs + n_a);
                if !b_ops.is_empty() {
                    chunks.push(format!("[{}]", b_ops.join(", ")));
                }
                chunks.push(format!("[.rmwAtm {rop} {mw} .seqCst {n_b} {vb}]"));
                let (c_ops, n_c, _, v_cf, v_pf, v_zf, v_sf, v_of) =
                    emit_alu_core_ops(op, sz, 0, vb + 1, None)?;
                chunks.push(format!("[{}]", c_ops.join(", ")));
                let n_tot = n_a + n_b + 1 + n_c;
                m.shift(n_tot);
                m.kill(X86Loc::Af);
                m.set_many(&[
                    (X86Loc::Cf, v_cf),
                    (X86Loc::Pf, v_pf),
                    (X86Loc::Zf, v_zf),
                    (X86Loc::Sf, v_sf),
                    (X86Loc::Of, v_of),
                ]);
                Ok((chunks, n_tot))
            }
        }
        Disp32ExtOp::CmpxchgMem(sz, _) => {
            emit_cmpxchg_addr_ops(m, sz, info.reg_gpr, chunks, n_a, insn_off)
        }
        Disp32ExtOp::MovMemImm(sz, imm) => {
            let (mw, _) = op_size_w_lean(sz);
            chunks.push(format!("[{}, .store {mw} 1 0]", const_size_op_lean(sz, imm)));
            m.shift(n_a + 1);
            Ok((chunks, n_a + 1))
        }
        Disp32ExtOp::AluMemImm(op, sz, imm, _) => {
            let (mw, _) = op_size_w_lean(sz);
            if op == AluOp::Cmp {
                chunks.push(format!(
                    "[.load {mw} 0, {}]",
                    const_size_op_lean(sz, imm)
                ));
                let (c_ops, n_c, _, v_cf, v_pf, v_zf, v_sf, v_of) =
                    emit_alu_core_ops(AluOp::Cmp, sz, 1, 0, None)?;
                chunks.push(format!("[{}]", c_ops.join(", ")));
                let n_tot = n_a + 2 + n_c;
                m.shift(n_tot);
                m.kill(X86Loc::Af);
                m.set_many(&[
                    (X86Loc::Cf, v_cf),
                    (X86Loc::Pf, v_pf),
                    (X86Loc::Zf, v_zf),
                    (X86Loc::Sf, v_sf),
                    (X86Loc::Of, v_of),
                ]);
                Ok((chunks, n_tot))
            } else {
                let rop = alu_op_to_rmw_lean(op)
                    .ok_or_else(|| anyhow!("0x{insn_off:x}: unsupported RMW imm op `{op:?}`"))?;
                chunks.push(format!(
                    "[{}, .rmwAtm {rop} {mw} .seqCst 1 0]",
                    const_size_op_lean(sz, imm)
                ));
                let (c_ops, n_c, _, v_cf, v_pf, v_zf, v_sf, v_of) =
                    emit_alu_core_ops(op, sz, 0, 1, None)?;
                chunks.push(format!("[{}]", c_ops.join(", ")));
                let n_tot = n_a + 2 + n_c;
                m.shift(n_tot);
                m.kill(X86Loc::Af);
                m.set_many(&[
                    (X86Loc::Cf, v_cf),
                    (X86Loc::Pf, v_pf),
                    (X86Loc::Zf, v_zf),
                    (X86Loc::Sf, v_sf),
                    (X86Loc::Of, v_of),
                ]);
                Ok((chunks, n_tot))
            }
        }
    }
}

/// Mirror of `Cert.lean.stepAbs32sMovMemImm?`.
fn emit_abs32s_mov_mem_imm_ops(
    m: &mut SymLocs,
    rsp_alloca_off: Option<i64>,
    sym_id: SymId,
    sz: OpSize,
    addr: &MemAddr,
    insn_off: u64,
) -> Result<(Vec<String>, u32)> {
    let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, insn_off)?;
    match sz {
        OpSize::Q64 => {
            chunks.push(format!("[.pure (.symAddr {sym_id} 0) [], .store .w64 1 0]"));
            m.shift(n_a + 1);
            Ok((chunks, n_a + 1))
        }
        OpSize::D32 => {
            chunks.push(format!(
                "[.pure (.symAddr {sym_id} 0) [], .pure (.trunc .w64 .w32) [0], .store .w32 2 0]"
            ));
            m.shift(n_a + 2);
            Ok((chunks, n_a + 2))
        }
        _ => bail!("0x{insn_off:x}: unsupported Abs32sMovMemImm size `{sz:?}`"),
    }
}

/// Emit one step of `stepNormalInsn?` matching `ProofLib/X86/Lowering/Cert.lean` bit-for-bit.
/// Returns `(op_chunks, n_push, uses_raw_pxor)` and records any Wave 3 raw op IDs into `used_raws`.
fn lower_normal_insn(
    ins: &DecodedX86Insn,
    m: &mut SymLocs,
    rsp_alloca_off: Option<i64>,
    used_raws: &mut BTreeSet<&'static str>,
) -> Result<(Vec<String>, u32, bool)> {
    let req_gpr = |m: &SymLocs, r: Reg64| -> Result<VarId> {
        let v = m.lookup(r.to_loc()).ok_or_else(|| {
            anyhow!(
                "0x{:x}: GPR `{r:?}` is not bound in symbolic state before `{:?}`",
                ins.off,
                ins.instr
            )
        })?;
        if v >= m.depth() {
            bail!(
                "0x{:x}: GPR `{r:?}` maps to ghost-tail var {v} >= depth {} before `{:?}` (requires non-zero alloca or non-ghost binding)",
                ins.off,
                m.depth(),
                ins.instr
            );
        }
        Ok(v)
    };
    let req_xmm = |m: &SymLocs, x: XmmReg| -> Result<VarId> {
        m.lookup(x.to_loc()).ok_or_else(|| {
            anyhow!(
                "0x{:x}: XMM `xmm{}` is not bound in symbolic state before `{:?}`",
                ins.off,
                x.0,
                ins.instr
            )
        })
    };
    let logic_op_lean = |op: AluOp| -> &'static str {
        match op {
            AluOp::And => ".and",
            AluOp::Or => ".or",
            AluOp::Xor => ".xor",
            _ => unreachable!(),
        }
    };
    let arith_ops_lean = |op: AluOp| -> (&'static str, &'static str, &'static str) {
        match op {
            AluOp::Add => (".add", ".addU", ".addS"),
            AluOp::Sub => (".sub", ".subU", ".subS"),
            _ => unreachable!(),
        }
    };
    let plain_non_alloca_base_disp = |addr: &MemAddr| -> Option<(Reg64, i64)> {
        let (base, disp) = is_plain_base_disp(addr)?;
        if base == Reg64::Rsp && rsp_alloca_off.is_some() {
            None
        } else {
            Some((base, disp))
        }
    };

    match &ins.instr {
        X86Instr::Nop => Ok((vec![], 0, false)),

        // 64-bit reg-reg ALU
        X86Instr::Alu {
            op: op @ (AluOp::Add | AluOp::Sub),
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(dst),
            src: Operand::Rm(RmOperand::Reg64(src)),
        } if *dst != Reg64::Rsp => {
            let (vd, vs) = (req_gpr(m, *dst)?, req_gpr(m, *src)?);
            let (b, u, s) = arith_ops_lean(*op);
            m.sym_alu_flags(*dst, 8, 7, 1, 2, 5, 4, 0);
            Ok((vec![format!("alu64ArithOps {b} {u} {s} {vd} {vs}")], 8, false))
        }
        X86Instr::Alu {
            op: op @ (AluOp::And | AluOp::Or | AluOp::Xor),
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(dst),
            src: Operand::Rm(RmOperand::Reg64(src)),
        } if *dst != Reg64::Rsp => {
            let (vd, vs) = (req_gpr(m, *dst)?, req_gpr(m, *src)?);
            m.sym_alu_flags(*dst, 7, 6, 0, 1, 4, 3, 0);
            Ok((
                vec![format!("alu64LogicOps {} {vd} {vs}", logic_op_lean(*op))],
                7,
                false,
            ))
        }

        // 64-bit reg-imm ALU
        X86Instr::Alu {
            op: op @ (AluOp::Add | AluOp::Sub),
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(dst),
            src: Operand::Imm(imm),
        } if *dst != Reg64::Rsp => {
            let vd = req_gpr(m, *dst)?;
            let (b, u, s) = arith_ops_lean(*op);
            m.sym_alu_flags(*dst, 9, 7, 1, 2, 5, 4, 0);
            Ok((
                vec![format!(
                    "alu64ImmArithOps {b} {u} {s} {vd} {}",
                    bv64_lean(*imm)
                )],
                9,
                false,
            ))
        }
        X86Instr::Alu {
            op: op @ (AluOp::And | AluOp::Or | AluOp::Xor),
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(dst),
            src: Operand::Imm(imm),
        } if *dst != Reg64::Rsp => {
            let vd = req_gpr(m, *dst)?;
            m.sym_alu_flags(*dst, 8, 6, 0, 1, 4, 3, 0);
            Ok((
                vec![format!(
                    "alu64ImmLogicOps {} {vd} {}",
                    logic_op_lean(*op),
                    bv64_lean(*imm)
                )],
                8,
                false,
            ))
        }

        // 32-bit reg-reg ALU (self-xor fast path + general)
        X86Instr::Alu {
            op: AluOp::Xor,
            sz: OpSize::D32,
            dst: RmOperand::Reg64(dst),
            src: Operand::Rm(RmOperand::Reg64(src)),
        } if *dst != Reg64::Rsp && dst == src => {
            m.sym_alu_flags(*dst, 3, 2, 1, 0, 0, 1, 1);
            Ok((vec!["xor32SelfOps".to_string()], 3, false))
        }
        X86Instr::Alu {
            op: op @ (AluOp::Add | AluOp::Sub),
            sz: OpSize::D32,
            dst: RmOperand::Reg64(dst),
            src: Operand::Rm(RmOperand::Reg64(src)),
        } if *dst != Reg64::Rsp => {
            let (vd, vs) = (req_gpr(m, *dst)?, req_gpr(m, *src)?);
            let (b, u, s) = arith_ops_lean(*op);
            m.sym_alu_flags(*dst, 11, 7, 1, 2, 5, 4, 0);
            Ok((
                vec![format!("alu32ArithOps {b} {u} {s} {vd} {vs}")],
                11,
                false,
            ))
        }
        X86Instr::Alu {
            op: op @ (AluOp::And | AluOp::Or | AluOp::Xor),
            sz: OpSize::D32,
            dst: RmOperand::Reg64(dst),
            src: Operand::Rm(RmOperand::Reg64(src)),
        } if *dst != Reg64::Rsp => {
            let (vd, vs) = (req_gpr(m, *dst)?, req_gpr(m, *src)?);
            m.sym_alu_flags(*dst, 10, 6, 0, 1, 4, 3, 0);
            Ok((
                vec![format!("alu32LogicOps {} {vd} {vs}", logic_op_lean(*op))],
                10,
                false,
            ))
        }

        // 32-bit reg-imm ALU
        X86Instr::Alu {
            op: op @ (AluOp::Add | AluOp::Sub),
            sz: OpSize::D32,
            dst: RmOperand::Reg64(dst),
            src: Operand::Imm(imm),
        } if *dst != Reg64::Rsp => {
            let vd = req_gpr(m, *dst)?;
            let (b, u, s) = arith_ops_lean(*op);
            m.sym_alu_flags(*dst, 11, 7, 1, 2, 5, 4, 0);
            Ok((
                vec![format!(
                    "alu32ImmArithOps {b} {u} {s} {vd} {}",
                    bv32_lean(*imm as u32)
                )],
                11,
                false,
            ))
        }
        X86Instr::Alu {
            op: op @ (AluOp::And | AluOp::Or | AluOp::Xor),
            sz: OpSize::D32,
            dst: RmOperand::Reg64(dst),
            src: Operand::Imm(imm),
        } if *dst != Reg64::Rsp => {
            let vd = req_gpr(m, *dst)?;
            m.sym_alu_flags(*dst, 10, 6, 0, 1, 4, 3, 0);
            Ok((
                vec![format!(
                    "alu32ImmLogicOps {} {vd} {}",
                    logic_op_lean(*op),
                    bv32_lean(*imm as u32)
                )],
                10,
                false,
            ))
        }

        // 8-bit low-byte reg8-reg8 and reg8-imm ALU
        X86Instr::Alu {
            op: op @ (AluOp::Add | AluOp::Sub),
            sz: OpSize::B8,
            dst: RmOperand::Reg8(Reg8::Low(dst)),
            src: Operand::Rm(RmOperand::Reg8(Reg8::Low(src))),
        } if *dst != Reg64::Rsp => {
            let (vd, vs) = (req_gpr(m, *dst)?, req_gpr(m, *src)?);
            let (b, u, s) = arith_ops_lean(*op);
            m.sym_alu_flags(*dst, 11, 6, 1, 2, 4, 3, 0);
            Ok((
                vec![format!("alu8ArithOps {b} {u} {s} {vd} {vs}")],
                11,
                false,
            ))
        }
        X86Instr::Alu {
            op: op @ (AluOp::And | AluOp::Or | AluOp::Xor),
            sz: OpSize::B8,
            dst: RmOperand::Reg8(Reg8::Low(dst)),
            src: Operand::Rm(RmOperand::Reg8(Reg8::Low(src))),
        } if *dst != Reg64::Rsp => {
            let (vd, vs) = (req_gpr(m, *dst)?, req_gpr(m, *src)?);
            m.sym_alu_flags(*dst, 10, 5, 0, 1, 3, 2, 0);
            Ok((
                vec![format!("alu8LogicOps {} {vd} {vs}", logic_op_lean(*op))],
                10,
                false,
            ))
        }
        X86Instr::Alu {
            op: op @ (AluOp::Add | AluOp::Sub),
            sz: OpSize::B8,
            dst: RmOperand::Reg8(Reg8::Low(dst)),
            src: Operand::Imm(imm),
        } if *dst != Reg64::Rsp => {
            let vd = req_gpr(m, *dst)?;
            let (b, u, s) = arith_ops_lean(*op);
            m.sym_alu_flags(*dst, 11, 6, 1, 2, 4, 3, 0);
            Ok((
                vec![format!(
                    "alu8ImmArithOps {b} {u} {s} {vd} {}",
                    bv8_lean(*imm as u8)
                )],
                11,
                false,
            ))
        }
        X86Instr::Alu {
            op: op @ (AluOp::And | AluOp::Or | AluOp::Xor),
            sz: OpSize::B8,
            dst: RmOperand::Reg8(Reg8::Low(dst)),
            src: Operand::Imm(imm),
        } if *dst != Reg64::Rsp => {
            let vd = req_gpr(m, *dst)?;
            m.sym_alu_flags(*dst, 10, 5, 0, 1, 3, 2, 0);
            Ok((
                vec![format!(
                    "alu8ImmLogicOps {} {vd} {}",
                    logic_op_lean(*op),
                    bv8_lean(*imm as u8)
                )],
                10,
                false,
            ))
        }

        // Carry / borrow & unary
        X86Instr::Alu {
            op: AluOp::Adc,
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(dst),
            src: Operand::Rm(RmOperand::Reg64(src)),
        } if *dst != Reg64::Rsp => {
            let (vd, vs) = (req_gpr(m, *dst)?, req_gpr(m, *src)?);
            let vcf = m
                .lookup(X86Loc::Cf)
                .ok_or_else(|| anyhow!("0x{:x}: `adc` requires bound CF", ins.off))?;
            m.sym_alu_flags(*dst, 8, 7, 6, 0, 3, 2, 5);
            Ok((vec![format!("adc64Ops {vd} {vs} {vcf}")], 8, false))
        }
        X86Instr::Alu {
            op: AluOp::Sbb,
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(dst),
            src: Operand::Rm(RmOperand::Reg64(src)),
        } if *dst != Reg64::Rsp => {
            let (vd, vs) = (req_gpr(m, *dst)?, req_gpr(m, *src)?);
            let vcf = m
                .lookup(X86Loc::Cf)
                .ok_or_else(|| anyhow!("0x{:x}: `sbb` requires bound CF", ins.off))?;
            m.sym_alu_flags(*dst, 8, 7, 6, 0, 3, 2, 5);
            Ok((vec![format!("sbb64Ops {vd} {vs} {vcf}")], 8, false))
        }
        X86Instr::Unary {
            op: UnaryOp::Not,
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(dst),
        } if *dst != Reg64::Rsp => {
            let vd = req_gpr(m, *dst)?;
            m.shift(1);
            m.set(dst.to_loc(), 0);
            Ok((vec![format!("[.pure (.un .not .w64) [{vd}]]")], 1, false))
        }
        X86Instr::Unary {
            op: UnaryOp::Neg,
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(dst),
        } if *dst != Reg64::Rsp => {
            let vd = req_gpr(m, *dst)?;
            m.sym_alu_flags(*dst, 8, 7, 1, 2, 5, 4, 0);
            Ok((vec![format!("neg64Ops {vd}")], 8, false))
        }
        X86Instr::Unary {
            op: UnaryOp::Inc,
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(dst),
        } if *dst != Reg64::Rsp => {
            let vd = req_gpr(m, *dst)?;
            m.shift(8);
            m.kill(X86Loc::Af);
            m.set_many(&[
                (dst.to_loc(), 6),
                (X86Loc::Zf, 4),
                (X86Loc::Sf, 3),
                (X86Loc::Of, 2),
                (X86Loc::Pf, 0),
            ]);
            Ok((vec![format!("incReg64Ops {vd}")], 8, false))
        }
        X86Instr::Imul2 {
            sz: OpSize::Q64,
            dst,
            src: RmOperand::Reg64(src),
        } if *dst != Reg64::Rsp => {
            let (vd, vs) = (req_gpr(m, *dst)?, req_gpr(m, *src)?);
            m.shift(6);
            m.set_many(&[
                (dst.to_loc(), 5),
                (X86Loc::Cf, 4),
                (X86Loc::Of, 4),
                (X86Loc::Sf, 3),
                (X86Loc::Zf, 2),
                (X86Loc::Af, 1),
                (X86Loc::Pf, 0),
            ]);
            Ok((vec![format!("imulReg64Ops {vd} {vs}")], 6, false))
        }

        // Register moves, immediates, extensions, general SIB LEA
        X86Instr::Mov {
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(dst),
            src: Operand::Rm(RmOperand::Reg64(src)),
        } if *dst != Reg64::Rsp => {
            if *src == Reg64::Rsp
                && let Some(off) = rsp_alloca_off
            {
                m.shift(1);
                m.set(dst.to_loc(), 0);
                Ok((
                    vec![format!("[.pure (.allocaAddr 0 {}) []]", render_int_lit(off))],
                    1,
                    false,
                ))
            } else {
                let vs = m.lookup(src.to_loc()).ok_or_else(|| {
                    anyhow!(
                        "0x{:x}: GPR `{src:?}` is not bound in symbolic state before `{:?}`",
                        ins.off,
                        ins.instr
                    )
                })?;
                m.set(dst.to_loc(), vs);
                Ok((vec![], 0, false))
            }
        }
        X86Instr::Mov {
            sz: OpSize::D32,
            dst: RmOperand::Reg64(dst),
            src: Operand::Rm(RmOperand::Reg64(src)),
        } if *dst != Reg64::Rsp => {
            let vs = req_gpr(m, *src)?;
            m.shift(2);
            m.set(dst.to_loc(), 0);
            Ok((
                vec![format!(
                    "[.pure (.trunc .w64 .w32) [{vs}], .pure (.zext .w32 .w64) [0]]"
                )],
                2,
                false,
            ))
        }
        X86Instr::Mov {
            sz: OpSize::W16,
            dst: RmOperand::Reg64(dst),
            src: Operand::Rm(RmOperand::Reg64(src)),
        } if *dst != Reg64::Rsp => {
            let vs = req_gpr(m, *src)?;
            if let Some(vd) = m.lookup(dst.to_loc()) {
                m.shift(3);
                m.set(dst.to_loc(), 0);
                Ok((vec![format!("mov16Ops {vd} {vs}")], 3, false))
            } else {
                m.shift(4);
                m.set(dst.to_loc(), 0);
                Ok((
                    vec![
                        "[.undef (.int .w64)]".to_string(),
                        format!("mov16Ops 0 {}", vs + 1),
                    ],
                    4,
                    false,
                ))
            }
        }
        X86Instr::Mov {
            sz: OpSize::B8,
            dst: RmOperand::Reg8(Reg8::Low(dst)),
            src: Operand::Rm(RmOperand::Reg8(Reg8::Low(src))),
        } if *dst != Reg64::Rsp => {
            let vs = req_gpr(m, *src)?;
            if let Some(vd) = m.lookup(dst.to_loc()) {
                m.shift(3);
                m.set(dst.to_loc(), 0);
                Ok((vec![format!("movReg8Reg8Ops {vd} {vs}")], 3, false))
            } else {
                m.shift(4);
                m.set(dst.to_loc(), 0);
                Ok((
                    vec![
                        "[.undef (.int .w64)]".to_string(),
                        format!("movReg8Reg8Ops 0 {}", vs + 1),
                    ],
                    4,
                    false,
                ))
            }
        }
        X86Instr::Mov {
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(dst),
            src: Operand::Imm(imm),
        } if *dst != Reg64::Rsp => {
            m.shift(1);
            m.set(dst.to_loc(), 0);
            Ok((
                vec![format!("[.pure (.const .w64 {}) []]", bv64_lean(*imm))],
                1,
                false,
            ))
        }
        X86Instr::Mov {
            sz: OpSize::D32,
            dst: RmOperand::Reg64(dst),
            src: Operand::Imm(imm),
        } if *dst != Reg64::Rsp => {
            m.shift(1);
            m.set(dst.to_loc(), 0);
            let zext_imm = (*imm as u32) as u64;
            Ok((
                vec![format!("[.pure (.const .w64 {}) []]", bv64_lean(zext_imm))],
                1,
                false,
            ))
        }
        X86Instr::Mov {
            sz: OpSize::W16,
            dst: RmOperand::Reg64(dst),
            src: Operand::Imm(imm),
        } if *dst != Reg64::Rsp => {
            if let Some(vd) = m.lookup(dst.to_loc()) {
                m.shift(2);
                m.set(dst.to_loc(), 0);
                Ok((
                    vec![format!("movReg16ImmOps {vd} {}", bv16_lean(*imm as u16))],
                    2,
                    false,
                ))
            } else {
                m.shift(3);
                m.set(dst.to_loc(), 0);
                Ok((
                    vec![
                        "[.undef (.int .w64)]".to_string(),
                        format!("movReg16ImmOps 0 {}", bv16_lean(*imm as u16)),
                    ],
                    3,
                    false,
                ))
            }
        }
        X86Instr::Mov {
            sz: OpSize::B8,
            dst: RmOperand::Reg8(Reg8::Low(dst)),
            src: Operand::Imm(imm),
        } if *dst != Reg64::Rsp => {
            if let Some(vd) = m.lookup(dst.to_loc()) {
                m.shift(2);
                m.set(dst.to_loc(), 0);
                Ok((
                    vec![format!("movReg8ImmOps {vd} {}", bv8_lean(*imm as u8))],
                    2,
                    false,
                ))
            } else {
                m.shift(3);
                m.set(dst.to_loc(), 0);
                Ok((
                    vec![
                        "[.undef (.int .w64)]".to_string(),
                        format!("movReg8ImmOps 0 {}", bv8_lean(*imm as u8)),
                    ],
                    3,
                    false,
                ))
            }
        }
        X86Instr::Movabs { dst, imm } if *dst != Reg64::Rsp => {
            m.shift(1);
            m.set(dst.to_loc(), 0);
            Ok((
                vec![format!("[.pure (.const .w64 {}) []]", bv64_lean(*imm))],
                1,
                false,
            ))
        }
        // `movzx` reg
        X86Instr::Movzx {
            dst_sz: OpSize::D32 | OpSize::Q64,
            src_sz: OpSize::B8,
            dst,
            src: RmOperand::Reg8(Reg8::Low(src)),
        } if *dst != Reg64::Rsp => {
            let vs = req_gpr(m, *src)?;
            m.shift(2);
            m.set(dst.to_loc(), 0);
            Ok((
                vec![format!(
                    "[.pure (.trunc .w64 .w8) [{vs}], .pure (.zext .w8 .w64) [0]]"
                )],
                2,
                false,
            ))
        }
        X86Instr::Movzx {
            dst_sz: OpSize::D32 | OpSize::Q64,
            src_sz: OpSize::W16,
            dst,
            src: RmOperand::Reg64(src),
        } if *dst != Reg64::Rsp => {
            let vs = req_gpr(m, *src)?;
            m.shift(2);
            m.set(dst.to_loc(), 0);
            Ok((
                vec![format!(
                    "[.pure (.trunc .w64 .w16) [{vs}], .pure (.zext .w16 .w64) [0]]"
                )],
                2,
                false,
            ))
        }
        // `movsx` / `movsxd` reg
        X86Instr::Movsx {
            dst_sz: OpSize::Q64,
            src_sz: OpSize::B8,
            dst,
            src: RmOperand::Reg8(Reg8::Low(src)),
        } if *dst != Reg64::Rsp => {
            let vs = req_gpr(m, *src)?;
            m.shift(2);
            m.set(dst.to_loc(), 0);
            Ok((
                vec![format!(
                    "[.pure (.trunc .w64 .w8) [{vs}], .pure (.sext .w8 .w64) [0]]"
                )],
                2,
                false,
            ))
        }
        X86Instr::Movsx {
            dst_sz: OpSize::Q64,
            src_sz: OpSize::W16,
            dst,
            src: RmOperand::Reg64(src),
        } if *dst != Reg64::Rsp => {
            let vs = req_gpr(m, *src)?;
            m.shift(2);
            m.set(dst.to_loc(), 0);
            Ok((
                vec![format!(
                    "[.pure (.trunc .w64 .w16) [{vs}], .pure (.sext .w16 .w64) [0]]"
                )],
                2,
                false,
            ))
        }
        X86Instr::Movsx {
            dst_sz: OpSize::D32,
            src_sz: OpSize::B8,
            dst,
            src: RmOperand::Reg8(Reg8::Low(src)),
        } if *dst != Reg64::Rsp => {
            let vs = req_gpr(m, *src)?;
            m.shift(3);
            m.set(dst.to_loc(), 0);
            Ok((
                vec![format!(
                    "[.pure (.trunc .w64 .w8) [{vs}], .pure (.sext .w8 .w32) [0], .pure (.zext .w32 .w64) [0]]"
                )],
                3,
                false,
            ))
        }
        X86Instr::Movsx {
            dst_sz: OpSize::D32,
            src_sz: OpSize::W16,
            dst,
            src: RmOperand::Reg64(src),
        } if *dst != Reg64::Rsp => {
            let vs = req_gpr(m, *src)?;
            m.shift(3);
            m.set(dst.to_loc(), 0);
            Ok((
                vec![format!(
                    "[.pure (.trunc .w64 .w16) [{vs}], .pure (.sext .w16 .w32) [0], .pure (.zext .w32 .w64) [0]]"
                )],
                3,
                false,
            ))
        }
        X86Instr::Movsx {
            dst_sz: OpSize::Q64,
            src_sz: OpSize::D32,
            dst,
            src: RmOperand::Reg64(src),
        } if *dst != Reg64::Rsp => {
            let vs = req_gpr(m, *src)?;
            m.shift(2);
            m.set(dst.to_loc(), 0);
            Ok((
                vec![format!(
                    "[.pure (.trunc .w64 .w32) [{vs}], .pure (.sext .w32 .w64) [0]]"
                )],
                2,
                false,
            ))
        }
        // General SIB `lea` (64-bit & 32-bit)
        X86Instr::Lea {
            sz: OpSize::Q64,
            dst,
            addr,
        } if *dst != Reg64::Rsp && is_valid_sib_addr(addr) => {
            let (chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            m.shift(n_a);
            m.set(dst.to_loc(), 0);
            Ok((chunks, n_a, false))
        }
        X86Instr::Lea {
            sz: OpSize::D32,
            dst,
            addr,
        } if *dst != Reg64::Rsp && is_valid_sib_addr(addr) => {
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            chunks.push(
                "[.pure (.trunc .w64 .w32) [0], .pure (.zext .w32 .w64) [0]]".to_string(),
            );
            let n = n_a + 2;
            m.shift(n);
            m.set(dst.to_loc(), 0);
            Ok((chunks, n, false))
        }

        // Compare (`cmp` 64/32/16/8-bit), `test` (64/32/16/8-bit), `cmovcc`, `setcc`, shifts
        X86Instr::Alu {
            op: AluOp::Cmp,
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(dst),
            src: Operand::Rm(RmOperand::Reg64(src)),
        } => {
            let (vd, vs) = (req_gpr(m, *dst)?, req_gpr(m, *src)?);
            m.sym_cmp_flags(8);
            Ok((vec![format!("cmpReg64Reg64Ops {vd} {vs}")], 8, false))
        }
        X86Instr::Alu {
            op: AluOp::Cmp,
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(dst),
            src: Operand::Imm(imm),
        } => {
            let vd = req_gpr(m, *dst)?;
            m.sym_cmp_flags(9);
            Ok((
                vec![format!("cmpReg64ImmOps {} {vd}", bv64_lean(*imm))],
                9,
                false,
            ))
        }
        X86Instr::Alu {
            op: AluOp::Cmp,
            sz: OpSize::D32,
            dst: RmOperand::Reg64(dst),
            src: Operand::Rm(RmOperand::Reg64(src)),
        } => {
            let (vd, vs) = (req_gpr(m, *dst)?, req_gpr(m, *src)?);
            m.sym_cmp_flags(10);
            Ok((vec![format!("cmpReg32Reg32Ops {vd} {vs}")], 10, false))
        }
        X86Instr::Alu {
            op: AluOp::Cmp,
            sz: OpSize::D32,
            dst: RmOperand::Reg64(dst),
            src: Operand::Imm(imm),
        } => {
            let vd = req_gpr(m, *dst)?;
            m.sym_cmp_flags(10);
            Ok((
                vec![format!("cmpReg32ImmOps {} {vd}", bv64_lean(*imm))],
                10,
                false,
            ))
        }
        X86Instr::Alu {
            op: AluOp::Cmp,
            sz: OpSize::W16,
            dst: RmOperand::Reg64(dst),
            src: Operand::Rm(RmOperand::Reg64(src)),
        } => {
            let (vd, vs) = (req_gpr(m, *dst)?, req_gpr(m, *src)?);
            m.sym_cmp_flags(10);
            Ok((vec![format!("cmpReg16Reg16Ops {vd} {vs}")], 10, false))
        }
        X86Instr::Alu {
            op: AluOp::Cmp,
            sz: OpSize::W16,
            dst: RmOperand::Reg64(dst),
            src: Operand::Imm(imm),
        } => {
            let vd = req_gpr(m, *dst)?;
            m.sym_cmp_flags(10);
            Ok((
                vec![format!("cmpReg16ImmOps {} {vd}", bv16_lean(*imm as u16))],
                10,
                false,
            ))
        }
        X86Instr::Alu {
            op: AluOp::Cmp,
            sz: OpSize::B8,
            dst: RmOperand::Reg8(Reg8::Low(dst)),
            src: Operand::Rm(RmOperand::Reg8(Reg8::Low(src))),
        } => {
            let (vd, vs) = (req_gpr(m, *dst)?, req_gpr(m, *src)?);
            m.sym_cmp8_flags(9);
            Ok((vec![format!("cmpReg8Reg8Ops {vd} {vs}")], 9, false))
        }
        X86Instr::Alu {
            op: AluOp::Cmp,
            sz: OpSize::B8,
            dst: RmOperand::Reg8(Reg8::Low(dst)),
            src: Operand::Imm(imm),
        } => {
            let vd = req_gpr(m, *dst)?;
            m.sym_cmp8_flags(9);
            Ok((
                vec![format!("cmpReg8ImmOps {} {vd}", bv8_lean(*imm as u8))],
                9,
                false,
            ))
        }
        X86Instr::Test {
            sz: OpSize::Q64,
            lhs: RmOperand::Reg64(lhs),
            rhs: Operand::Rm(RmOperand::Reg64(rhs)),
        } => {
            let (vl, vr) = (req_gpr(m, *lhs)?, req_gpr(m, *rhs)?);
            m.sym_test_flags(9);
            Ok((vec![format!("testReg64Reg64Ops {vl} {vr}")], 9, false))
        }
        X86Instr::Test {
            sz: OpSize::Q64,
            lhs: RmOperand::Reg64(lhs),
            rhs: Operand::Imm(imm),
        } => {
            let vl = req_gpr(m, *lhs)?;
            m.sym_test_flags(10);
            Ok((
                vec![format!("testReg64ImmOps {} {vl}", bv64_lean(*imm))],
                10,
                false,
            ))
        }
        X86Instr::Test {
            sz: OpSize::D32,
            lhs: RmOperand::Reg64(lhs),
            rhs: Operand::Rm(RmOperand::Reg64(rhs)),
        } => {
            let (vl, vr) = (req_gpr(m, *lhs)?, req_gpr(m, *rhs)?);
            m.sym_test_flags(11);
            Ok((vec![format!("testReg32Reg32Ops {vl} {vr}")], 11, false))
        }
        X86Instr::Test {
            sz: OpSize::D32,
            lhs: RmOperand::Reg64(lhs),
            rhs: Operand::Imm(imm),
        } => {
            let vl = req_gpr(m, *lhs)?;
            m.sym_test_flags(11);
            Ok((
                vec![format!("testReg32ImmOps {} {vl}", bv32_lean(*imm as u32))],
                11,
                false,
            ))
        }
        X86Instr::Test {
            sz: OpSize::W16,
            lhs: RmOperand::Reg64(lhs),
            rhs: Operand::Rm(RmOperand::Reg64(rhs)),
        } => {
            let (vl, vr) = (req_gpr(m, *lhs)?, req_gpr(m, *rhs)?);
            m.sym_test_flags(11);
            Ok((vec![format!("testReg16Reg16Ops {vl} {vr}")], 11, false))
        }
        X86Instr::Test {
            sz: OpSize::W16,
            lhs: RmOperand::Reg64(lhs),
            rhs: Operand::Imm(imm),
        } => {
            let vl = req_gpr(m, *lhs)?;
            m.sym_test_flags(11);
            Ok((
                vec![format!("testReg16ImmOps {} {vl}", bv16_lean(*imm as u16))],
                11,
                false,
            ))
        }
        X86Instr::Test {
            sz: OpSize::B8,
            lhs: RmOperand::Reg8(Reg8::Low(lhs)),
            rhs: Operand::Rm(RmOperand::Reg8(Reg8::Low(rhs))),
        } => {
            let (vl, vr) = (req_gpr(m, *lhs)?, req_gpr(m, *rhs)?);
            m.sym_test8_flags(10);
            Ok((vec![format!("testReg8Reg8Ops {vl} {vr}")], 10, false))
        }
        X86Instr::Test {
            sz: OpSize::B8,
            lhs: RmOperand::Reg8(Reg8::Low(lhs)),
            rhs: Operand::Imm(imm),
        } => {
            let vl = req_gpr(m, *lhs)?;
            m.sym_test8_flags(10);
            Ok((
                vec![format!("testReg8ImmOps {} {vl}", bv8_lean(*imm as u8))],
                10,
                false,
            ))
        }
        X86Instr::Cmovcc {
            cc,
            sz: OpSize::Q64,
            dst,
            src: RmOperand::Reg64(src),
        } if *dst != Reg64::Rsp => {
            let (vd, vs) = (req_gpr(m, *dst)?, req_gpr(m, *src)?);
            let (mut ops, cn, cvar) = cond_code_eval(*cc, m)?;
            ops.push(format!(
                ".pure (.select (.int .w64)) [{cvar}, {}, {}]",
                vs + cn,
                vd + cn
            ));
            let n = cn + 1;
            m.shift(n);
            m.set(dst.to_loc(), 0);
            Ok((vec![format!("[{}]", ops.join(", "))], n, false))
        }
        X86Instr::Cmovcc {
            cc,
            sz: OpSize::D32,
            dst,
            src: RmOperand::Reg64(src),
        } if *dst != Reg64::Rsp => {
            let (vd, vs) = (req_gpr(m, *dst)?, req_gpr(m, *src)?);
            let (mut ops, cn, cvar) = cond_code_eval(*cc, m)?;
            ops.push(format!(".pure (.trunc .w64 .w32) [{}]", vs + cn));
            ops.push(format!(".pure (.trunc .w64 .w32) [{}]", vd + cn + 1));
            ops.push(format!(".pure (.select (.int .w32)) [{}, 1, 0]", cvar + 2));
            ops.push(".pure (.zext .w32 .w64) [0]".to_string());
            let n = cn + 4;
            m.shift(n);
            m.set(dst.to_loc(), 0);
            Ok((vec![format!("[{}]", ops.join(", "))], n, false))
        }
        X86Instr::Setcc {
            cc,
            dst: RmOperand::Reg8(dst8),
        } if dst8.parent() != Reg64::Rsp => {
            let (mut ops, extra) = (Vec::new(), if m.lookup(dst8.parent().to_loc()).is_some() { 0u32 } else { 1u32 });
            let vb = if let Some(v) = m.lookup(dst8.parent().to_loc()) {
                v
            } else {
                ops.push(".undef (.int .w64)".to_string());
                m.shift(1);
                m.set(dst8.parent().to_loc(), 0);
                0
            };
            let (c_ops, cn, cvar) = cond_code_eval(*cc, m)?;
            ops.extend(c_ops);
            let lo = dst8.bit_offset();
            ops.push(".pure (.const .w64 1#64) []".to_string());
            ops.push(".pure (.const .w64 0#64) []".to_string());
            ops.push(format!(".pure (.select (.int .w64)) [{}, 1, 0]", cvar + 2));
            ops.push(format!(
                ".pure (.insertBits .w64 {lo} 8) [{}, 0]",
                vb + cn + 3
            ));
            let n = cn + 4;
            m.shift(n);
            m.set(dst8.to_loc(), 0);
            Ok((vec![format!("[{}]", ops.join(", "))], extra + n, false))
        }
        X86Instr::Shift {
            op: op @ (ShiftOp::Shr | ShiftOp::Sar),
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(dst),
            cnt: ShiftCount::Imm(imm @ 1..=63),
        } if *dst != Reg64::Rsp => {
            let vd = req_gpr(m, *dst)?;
            let helper = if *op == ShiftOp::Sar {
                "sar64ImmOps"
            } else {
                "shr64ImmOps"
            };
            m.shift(14);
            m.set_many(&[
                (dst.to_loc(), 12),
                (X86Loc::Cf, 6),
                (X86Loc::Zf, 5),
                (X86Loc::Sf, 4),
                (X86Loc::Of, 3),
                (X86Loc::Pf, 1),
                (X86Loc::Af, 0),
            ]);
            Ok((vec![format!("{helper} {} {vd}", bv8_lean(*imm))], 14, false))
        }

        // General SIB scalar memory loads & stores (preserving compact named helpers on plain base+disp)
        X86Instr::Mov {
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(dst),
            src: Operand::Rm(RmOperand::Mem(addr)),
        } if *dst != Reg64::Rsp && is_valid_sib_addr(addr) => {
            if let Some((base, disp)) = plain_non_alloca_base_disp(addr) {
                let vb = req_gpr(m, base)?;
                m.shift(3);
                m.set(dst.to_loc(), 0);
                Ok((
                    vec![format!("load64Ops {} {vb}", bv64_lean(disp as u64))],
                    3,
                    false,
                ))
            } else {
                let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
                chunks.push("[.load .w64 0]".to_string());
                let n = n_a + 1;
                m.shift(n);
                m.set(dst.to_loc(), 0);
                Ok((chunks, n, false))
            }
        }
        X86Instr::Mov {
            sz: OpSize::D32,
            dst: RmOperand::Reg64(dst),
            src: Operand::Rm(RmOperand::Mem(addr)),
        } if *dst != Reg64::Rsp && is_valid_sib_addr(addr) => {
            if let Some((base, disp)) = plain_non_alloca_base_disp(addr) {
                let vb = req_gpr(m, base)?;
                m.shift(4);
                m.set(dst.to_loc(), 0);
                Ok((
                    vec![format!("load32ZextOps {} {vb}", bv64_lean(disp as u64))],
                    4,
                    false,
                ))
            } else {
                let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
                chunks.push("[.load .w32 0, .pure (.zext .w32 .w64) [0]]".to_string());
                let n = n_a + 2;
                m.shift(n);
                m.set(dst.to_loc(), 0);
                Ok((chunks, n, false))
            }
        }
        X86Instr::Mov {
            sz: OpSize::W16,
            dst: RmOperand::Reg64(dst),
            src: Operand::Rm(RmOperand::Mem(addr)),
        } if *dst != Reg64::Rsp && is_valid_sib_addr(addr) => {
            if let Some(vd) = m.lookup(dst.to_loc()) {
                let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
                chunks.push(format!(
                    "[.load .w16 0, .pure (.zext .w16 .w64) [0], .pure (.insertBits .w64 0 16) [{}, 0]]",
                    vd + n_a + 2
                ));
                let n = n_a + 3;
                m.shift(n);
                m.set(dst.to_loc(), 0);
                Ok((chunks, n, false))
            } else {
                let mut m1 = m.clone();
                m1.shift(1);
                m1.set(dst.to_loc(), 0);
                let (a_chunks, n_a) = emit_mem_addr_ops(&m1, rsp_alloca_off, addr, ins.off)?;
                let mut chunks = vec!["[.undef (.int .w64)]".to_string()];
                chunks.extend(a_chunks);
                chunks.push(format!(
                    "[.load .w16 0, .pure (.zext .w16 .w64) [0], .pure (.insertBits .w64 0 16) [{}, 0]]",
                    n_a + 2
                ));
                let n = n_a + 4;
                m.shift(n);
                m.set(dst.to_loc(), 0);
                Ok((chunks, n, false))
            }
        }
        X86Instr::Mov {
            sz: OpSize::B8,
            dst: RmOperand::Reg8(Reg8::Low(dst)),
            src: Operand::Rm(RmOperand::Mem(addr)),
        } if *dst != Reg64::Rsp && is_valid_sib_addr(addr) => {
            if let Some(vd) = m.lookup(dst.to_loc()) {
                let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
                chunks.push(format!(
                    "[.load .w8 0, .pure (.zext .w8 .w64) [0], .pure (.insertBits .w64 0 8) [{}, 0]]",
                    vd + n_a + 2
                ));
                let n = n_a + 3;
                m.shift(n);
                m.set(dst.to_loc(), 0);
                Ok((chunks, n, false))
            } else {
                let mut m1 = m.clone();
                m1.shift(1);
                m1.set(dst.to_loc(), 0);
                let (a_chunks, n_a) = emit_mem_addr_ops(&m1, rsp_alloca_off, addr, ins.off)?;
                let mut chunks = vec!["[.undef (.int .w64)]".to_string()];
                chunks.extend(a_chunks);
                chunks.push(format!(
                    "[.load .w8 0, .pure (.zext .w8 .w64) [0], .pure (.insertBits .w64 0 8) [{}, 0]]",
                    n_a + 2
                ));
                let n = n_a + 4;
                m.shift(n);
                m.set(dst.to_loc(), 0);
                Ok((chunks, n, false))
            }
        }
        // `movzx` from general SIB mem
        X86Instr::Movzx {
            dst_sz: OpSize::D32 | OpSize::Q64,
            src_sz: OpSize::B8,
            dst,
            src: RmOperand::Mem(addr),
        } if *dst != Reg64::Rsp && is_valid_sib_addr(addr) => {
            if let Some((base, disp)) = plain_non_alloca_base_disp(addr) {
                let vb = req_gpr(m, base)?;
                m.shift(4);
                m.set(dst.to_loc(), 0);
                Ok((
                    vec![format!("movzxR32Mem8Ops {} {vb}", bv64_lean(disp as u64))],
                    4,
                    false,
                ))
            } else {
                let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
                chunks.push("[.load .w8 0, .pure (.zext .w8 .w64) [0]]".to_string());
                let n = n_a + 2;
                m.shift(n);
                m.set(dst.to_loc(), 0);
                Ok((chunks, n, false))
            }
        }
        X86Instr::Movzx {
            dst_sz: OpSize::D32 | OpSize::Q64,
            src_sz: OpSize::W16,
            dst,
            src: RmOperand::Mem(addr),
        } if *dst != Reg64::Rsp && is_valid_sib_addr(addr) => {
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            chunks.push("[.load .w16 0, .pure (.zext .w16 .w64) [0]]".to_string());
            let n = n_a + 2;
            m.shift(n);
            m.set(dst.to_loc(), 0);
            Ok((chunks, n, false))
        }
        // `movsx` / `movsxd` from general SIB mem
        X86Instr::Movsx {
            dst_sz: OpSize::Q64,
            src_sz: OpSize::B8,
            dst,
            src: RmOperand::Mem(addr),
        } if *dst != Reg64::Rsp && is_valid_sib_addr(addr) => {
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            chunks.push("[.load .w8 0, .pure (.sext .w8 .w64) [0]]".to_string());
            let n = n_a + 2;
            m.shift(n);
            m.set(dst.to_loc(), 0);
            Ok((chunks, n, false))
        }
        X86Instr::Movsx {
            dst_sz: OpSize::Q64,
            src_sz: OpSize::W16,
            dst,
            src: RmOperand::Mem(addr),
        } if *dst != Reg64::Rsp && is_valid_sib_addr(addr) => {
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            chunks.push("[.load .w16 0, .pure (.sext .w16 .w64) [0]]".to_string());
            let n = n_a + 2;
            m.shift(n);
            m.set(dst.to_loc(), 0);
            Ok((chunks, n, false))
        }
        X86Instr::Movsx {
            dst_sz: OpSize::D32,
            src_sz: OpSize::B8,
            dst,
            src: RmOperand::Mem(addr),
        } if *dst != Reg64::Rsp && is_valid_sib_addr(addr) => {
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            chunks.push(
                "[.load .w8 0, .pure (.sext .w8 .w32) [0], .pure (.zext .w32 .w64) [0]]".to_string(),
            );
            let n = n_a + 3;
            m.shift(n);
            m.set(dst.to_loc(), 0);
            Ok((chunks, n, false))
        }
        X86Instr::Movsx {
            dst_sz: OpSize::D32,
            src_sz: OpSize::W16,
            dst,
            src: RmOperand::Mem(addr),
        } if *dst != Reg64::Rsp && is_valid_sib_addr(addr) => {
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            chunks.push(
                "[.load .w16 0, .pure (.sext .w16 .w32) [0], .pure (.zext .w32 .w64) [0]]"
                    .to_string(),
            );
            let n = n_a + 3;
            m.shift(n);
            m.set(dst.to_loc(), 0);
            Ok((chunks, n, false))
        }
        X86Instr::Movsx {
            dst_sz: OpSize::Q64,
            src_sz: OpSize::D32,
            dst,
            src: RmOperand::Mem(addr),
        } if *dst != Reg64::Rsp && is_valid_sib_addr(addr) => {
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            chunks.push("[.load .w32 0, .pure (.sext .w32 .w64) [0]]".to_string());
            let n = n_a + 2;
            m.shift(n);
            m.set(dst.to_loc(), 0);
            Ok((chunks, n, false))
        }
        // General SIB memory stores (from reg or imm)
        X86Instr::Mov {
            sz: OpSize::Q64,
            dst: RmOperand::Mem(addr),
            src: Operand::Rm(RmOperand::Reg64(src)),
        } if is_valid_sib_addr(addr) => {
            if let Some((base, disp)) = plain_non_alloca_base_disp(addr) {
                let (vb, vs) = (req_gpr(m, base)?, req_gpr(m, *src)?);
                m.shift(2);
                Ok((
                    vec![format!("store64Ops {} {vb} {vs}", bv64_lean(disp as u64))],
                    2,
                    false,
                ))
            } else {
                let vs = req_gpr(m, *src)?;
                let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
                chunks.push(format!("[.store .w64 0 {}]", vs + n_a));
                m.shift(n_a);
                Ok((chunks, n_a, false))
            }
        }
        X86Instr::Mov {
            sz: OpSize::D32,
            dst: RmOperand::Mem(addr),
            src: Operand::Rm(RmOperand::Reg64(src)),
        } if is_valid_sib_addr(addr) => {
            if let Some((base, disp)) = plain_non_alloca_base_disp(addr) {
                let (vb, vs) = (req_gpr(m, base)?, req_gpr(m, *src)?);
                m.shift(3);
                Ok((
                    vec![format!("store32Ops {} {vb} {vs}", bv64_lean(disp as u64))],
                    3,
                    false,
                ))
            } else {
                let vs = req_gpr(m, *src)?;
                let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
                chunks.push(format!(
                    "[.pure (.trunc .w64 .w32) [{}], .store .w32 1 0]",
                    vs + n_a
                ));
                let n = n_a + 1;
                m.shift(n);
                Ok((chunks, n, false))
            }
        }
        X86Instr::Mov {
            sz: OpSize::W16,
            dst: RmOperand::Mem(addr),
            src: Operand::Rm(RmOperand::Reg64(src)),
        } if is_valid_sib_addr(addr) => {
            let vs = req_gpr(m, *src)?;
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            chunks.push(format!(
                "[.pure (.trunc .w64 .w16) [{}], .store .w16 1 0]",
                vs + n_a
            ));
            let n = n_a + 1;
            m.shift(n);
            Ok((chunks, n, false))
        }
        X86Instr::Mov {
            sz: OpSize::B8,
            dst: RmOperand::Mem(addr),
            src: Operand::Rm(RmOperand::Reg8(Reg8::Low(src))),
        } if is_valid_sib_addr(addr) => {
            if let Some((base, disp)) = plain_non_alloca_base_disp(addr) {
                let (vb, vs) = (req_gpr(m, base)?, req_gpr(m, *src)?);
                m.shift(3);
                Ok((
                    vec![format!("store8Ops {} {vb} {vs}", bv64_lean(disp as u64))],
                    3,
                    false,
                ))
            } else {
                let vs = req_gpr(m, *src)?;
                let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
                chunks.push(format!(
                    "[.pure (.trunc .w64 .w8) [{}], .store .w8 1 0]",
                    vs + n_a
                ));
                let n = n_a + 1;
                m.shift(n);
                Ok((chunks, n, false))
            }
        }
        X86Instr::Mov {
            sz: OpSize::Q64,
            dst: RmOperand::Mem(addr),
            src: Operand::Imm(imm),
        } if is_valid_sib_addr(addr) => {
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            chunks.push(format!(
                "[.pure (.const .w64 {}) [], .store .w64 1 0]",
                bv64_lean(*imm)
            ));
            let n = n_a + 1;
            m.shift(n);
            Ok((chunks, n, false))
        }
        X86Instr::Mov {
            sz: OpSize::D32,
            dst: RmOperand::Mem(addr),
            src: Operand::Imm(imm),
        } if is_valid_sib_addr(addr) => {
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            chunks.push(format!(
                "[.pure (.const .w32 {}) [], .store .w32 1 0]",
                bv32_lean(*imm as u32)
            ));
            let n = n_a + 1;
            m.shift(n);
            Ok((chunks, n, false))
        }
        X86Instr::Mov {
            sz: OpSize::W16,
            dst: RmOperand::Mem(addr),
            src: Operand::Imm(imm),
        } if is_valid_sib_addr(addr) => {
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            chunks.push(format!(
                "[.pure (.const .w16 {}) [], .store .w16 1 0]",
                bv16_lean(*imm as u16)
            ));
            let n = n_a + 1;
            m.shift(n);
            Ok((chunks, n, false))
        }
        X86Instr::Mov {
            sz: OpSize::B8,
            dst: RmOperand::Mem(addr),
            src: Operand::Imm(imm),
        } if is_valid_sib_addr(addr) => {
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            chunks.push(format!(
                "[.pure (.const .w8 {}) [], .store .w8 1 0]",
                bv8_lean(*imm as u8)
            ));
            let n = n_a + 1;
            m.shift(n);
            Ok((chunks, n, false))
        }
        X86Instr::SseMove128 {
            dst: XmmRm::Xmm(dst),
            src: XmmRm::Xmm(src),
            ..
        } => {
            let vs = req_xmm(m, *src)?;
            m.set(dst.to_loc(), vs);
            Ok((vec![], 0, false))
        }
        X86Instr::SseMove128 {
            kind,
            dst: XmmRm::Xmm(dst),
            src: XmmRm::Mem(addr),
        } if is_valid_sib_addr(addr) => {
            if let Some((base, disp)) = plain_non_alloca_base_disp(addr) {
                let vb = req_gpr(m, base)?;
                if matches!(kind, SseMoveKind::Movdqu | SseMoveKind::Movups) {
                    m.shift(3);
                    m.set(dst.to_loc(), 0);
                    Ok((
                        vec![format!(
                            "sseLoad128UnalignedOps {} {vb}",
                            bv64_lean(disp as u64)
                        )],
                        3,
                        false,
                    ))
                } else {
                    m.shift(7);
                    m.set(dst.to_loc(), 0);
                    Ok((
                        vec![
                            format!("sseAlignOps {} {vb}", bv64_lean(disp as u64)),
                            "[.load .w128 4]".to_string(),
                        ],
                        7,
                        false,
                    ))
                }
            } else {
                let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
                if matches!(kind, SseMoveKind::Movdqu | SseMoveKind::Movups) {
                    chunks.push("[.load .w128 0]".to_string());
                    let n = n_a + 1;
                    m.shift(n);
                    m.set(dst.to_loc(), 0);
                    Ok((chunks, n, false))
                } else {
                    chunks.push(
                        "[.pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0, .load .w128 4]".to_string(),
                    );
                    let n = n_a + 5;
                    m.shift(n);
                    m.set(dst.to_loc(), 0);
                    Ok((chunks, n, false))
                }
            }
        }
        X86Instr::SseMove128 {
            kind,
            dst: XmmRm::Mem(addr),
            src: XmmRm::Xmm(src),
        } if is_valid_sib_addr(addr) => {
            if let Some((base, disp)) = plain_non_alloca_base_disp(addr) {
                let (vb, vs) = (req_gpr(m, base)?, req_xmm(m, *src)?);
                if matches!(kind, SseMoveKind::Movdqu | SseMoveKind::Movups) {
                    m.shift(2);
                    Ok((
                        vec![format!(
                            "sseStore128UnalignedOps {} {vb} {vs}",
                            bv64_lean(disp as u64)
                        )],
                        2,
                        false,
                    ))
                } else {
                    m.shift(6);
                    Ok((
                        vec![
                            format!("sseAlignOps {} {vb}", bv64_lean(disp as u64)),
                            format!("[.store .w128 4 {}]", vs + 6),
                        ],
                        6,
                        false,
                    ))
                }
            } else {
                let vs = req_xmm(m, *src)?;
                let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
                if matches!(kind, SseMoveKind::Movdqu | SseMoveKind::Movups) {
                    chunks.push(format!("[.store .w128 0 {}]", vs + n_a));
                    m.shift(n_a);
                    Ok((chunks, n_a, false))
                } else {
                    chunks.push(format!(
                        "[.pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0, .store .w128 4 {}]",
                        vs + n_a + 4
                    ));
                    let n = n_a + 4;
                    m.shift(n);
                    Ok((chunks, n, false))
                }
            }
        }
        X86Instr::SseBitwise {
            op: SseBitwiseOp::Pxor,
            dst,
            src: XmmRm::Xmm(src),
        } => {
            if let (Some(vd), Some(vs)) = (m.lookup(dst.to_loc()), m.lookup(src.to_loc())) {
                m.shift(1);
                m.set(dst.to_loc(), 0);
                Ok((
                    vec![format!("[.isaRaw rawPxor [{vd}, {vs}]]")],
                    1,
                    true,
                ))
            } else if dst == src {
                m.shift(1);
                m.set(dst.to_loc(), 0);
                Ok((vec!["[.pure (.const128 0#128) []]".to_string()], 1, false))
            } else {
                bail!("0x{:x}: `pxor` requires bound operands", ins.off)
            }
        }
        X86Instr::SseBitwise {
            op: SseBitwiseOp::Xorps | SseBitwiseOp::Xorpd,
            dst,
            src: XmmRm::Xmm(src),
        } => {
            if dst == src {
                m.shift(1);
                m.set(dst.to_loc(), 0);
                Ok((vec!["[.pure (.const128 0#128) []]".to_string()], 1, false))
            } else {
                let (vd, vs) = (req_xmm(m, *dst)?, req_xmm(m, *src)?);
                m.shift(1);
                m.set(dst.to_loc(), 0);
                Ok((
                    vec![format!("[.isaRaw rawPxor [{vd}, {vs}]]")],
                    1,
                    true,
                ))
            }
        }
        X86Instr::MovdFromXmm {
            dst: RmOperand::Reg64(dst),
            src,
        } if *dst != Reg64::Rsp => {
            let vs = req_xmm(m, *src)?;
            m.shift(2);
            m.set(dst.to_loc(), 0);
            Ok((
                vec![format!(
                    "[.pure (.trunc .w64 .w32) [{vs}], .pure (.zext .w32 .w64) [0]]"
                )],
                2,
                false,
            ))
        }
        X86Instr::MovqFromXmm {
            dst: RmOperand::Reg64(dst),
            src,
        } if *dst != Reg64::Rsp => {
            let vs = req_xmm(m, *src)?;
            m.shift(1);
            m.set(dst.to_loc(), 0);
            Ok((vec![format!("[.pure (.trunc .w64 .w64) [{vs}]]")], 1, false))
        }
        X86Instr::Bswap {
            sz: OpSize::Q64,
            dst,
        } if *dst != Reg64::Rsp => {
            let vd = req_gpr(m, *dst)?;
            m.shift(1);
            m.set(dst.to_loc(), 0);
            Ok((vec![format!("[.pure (.un .bswap .w64) [{vd}]]")], 1, false))
        }
        X86Instr::Bswap {
            sz: OpSize::D32,
            dst,
        } if *dst != Reg64::Rsp => {
            let vd = req_gpr(m, *dst)?;
            m.shift(3);
            m.set(dst.to_loc(), 0);
            Ok((
                vec![format!(
                    "[.pure (.trunc .w64 .w32) [{vd}], .pure (.un .bswap .w32) [0], .pure (.zext .w32 .w64) [0]]"
                )],
                3,
                false,
            ))
        }
        X86Instr::Xchg {
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(d),
            src: RmOperand::Reg64(s),
        } if *d != Reg64::Rsp && *s != Reg64::Rsp => {
            let (vd, vs) = (req_gpr(m, *d)?, req_gpr(m, *s)?);
            m.set(d.to_loc(), vs);
            m.set(s.to_loc(), vd);
            Ok((vec![], 0, false))
        }

        // Wave 2: mem-dst `cmp` (read-only across Q64/D32/W16/B8)
        X86Instr::Alu {
            op: AluOp::Cmp,
            sz,
            dst: RmOperand::Mem(addr),
            src,
        } if is_valid_sib_addr(addr) && operand_supported_for_sz(*sz, src, false) => {
            let (mw, _) = op_size_w_lean(*sz);
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            chunks.push(format!("[.load {mw} 0]"));
            let (b_ops, n_b, vb) = match src {
                Operand::Imm(imm) => (vec![const_size_op_lean(*sz, *imm)], 1u32, 0u32),
                Operand::Rm(RmOperand::Reg64(s)) => {
                    let vs = req_gpr(m, *s)?;
                    emit_trunc_gpr_size_ops(*sz, vs + n_a + 1)
                }
                Operand::Rm(RmOperand::Reg8(Reg8::Low(s))) => {
                    let vs = req_gpr(m, *s)?;
                    emit_trunc_gpr_size_ops(OpSize::B8, vs + n_a + 1)
                }
                _ => unreachable!(),
            };
            if !b_ops.is_empty() {
                chunks.push(format!("[{}]", b_ops.join(", ")));
            }
            let (c_ops, n_c, _, v_cf, v_pf, v_zf, v_sf, v_of) =
                emit_alu_core_ops(AluOp::Cmp, *sz, n_b, vb, None)?;
            chunks.push(format!("[{}]", c_ops.join(", ")));
            let n_tot = n_a + 1 + n_b + n_c;
            m.shift(n_tot);
            m.kill(X86Loc::Af);
            m.set_many(&[
                (X86Loc::Cf, v_cf),
                (X86Loc::Pf, v_pf),
                (X86Loc::Zf, v_zf),
                (X86Loc::Sf, v_sf),
                (X86Loc::Of, v_of),
            ]);
            Ok((chunks, n_tot, false))
        }
        // Wave 2: general reg-dst ALU (16-bit reg, adc/sbb all widths/imms, mem-src ALU)
        X86Instr::Alu { op, sz, dst, src }
            if rm_reg_of_size(*sz, dst).is_some_and(|d| *op == AluOp::Cmp || d != Reg64::Rsp)
                && operand_supported_for_sz(*sz, src, true) =>
        {
            let d = rm_reg_of_size(*sz, dst).unwrap();
            let vd = req_gpr(m, d)?;
            let (mw, _) = op_size_w_lean(*sz);
            let (a_ops, n_a, va0) = emit_trunc_gpr_size_ops(*sz, vd);
            let mut chunks: Vec<String> = Vec::new();
            if !a_ops.is_empty() {
                chunks.push(format!("[{}]", a_ops.join(", ")));
            }
            let (b_chunks, n_b, vb) = match src {
                Operand::Imm(imm) => (vec![format!("[{}]", const_size_op_lean(*sz, *imm))], 1, 0),
                Operand::Rm(RmOperand::Reg64(s)) => {
                    let vs = req_gpr(m, *s)?;
                    let (ops, nb, vb) = emit_trunc_gpr_size_ops(*sz, vs + n_a);
                    let ch = if ops.is_empty() {
                        vec![]
                    } else {
                        vec![format!("[{}]", ops.join(", "))]
                    };
                    (ch, nb, vb)
                }
                Operand::Rm(RmOperand::Reg8(Reg8::Low(s))) => {
                    let vs = req_gpr(m, *s)?;
                    let (ops, nb, vb) = emit_trunc_gpr_size_ops(OpSize::B8, vs + n_a);
                    let ch = if ops.is_empty() {
                        vec![]
                    } else {
                        vec![format!("[{}]", ops.join(", "))]
                    };
                    (ch, nb, vb)
                }
                Operand::Rm(RmOperand::Mem(addr)) => {
                    let mut m_shifted = m.clone();
                    m_shifted.shift(n_a);
                    let (mut addr_chunks, n_addr) =
                        emit_mem_addr_ops(&m_shifted, rsp_alloca_off, addr, ins.off)?;
                    addr_chunks.push(format!("[.load {mw} 0]"));
                    (addr_chunks, n_addr + 1, 0)
                }
                _ => unreachable!(),
            };
            chunks.extend(b_chunks);
            let va = va0 + n_b;
            let v_cf_in = if matches!(op, AluOp::Adc | AluOp::Sbb) {
                Some(
                    m.lookup(X86Loc::Cf)
                        .ok_or_else(|| anyhow!("0x{:x}: `{op:?}` requires bound CF", ins.off))?
                        + n_a
                        + n_b,
                )
            } else {
                None
            };
            let (c_ops, n_c, v_res, v_cf, v_pf, v_zf, v_sf, v_of) =
                emit_alu_core_ops(*op, *sz, va, vb, v_cf_in)?;
            chunks.push(format!("[{}]", c_ops.join(", ")));
            if *op == AluOp::Cmp {
                let n_tot = n_a + n_b + n_c;
                m.shift(n_tot);
                m.kill(X86Loc::Af);
                m.set_many(&[
                    (X86Loc::Cf, v_cf),
                    (X86Loc::Pf, v_pf),
                    (X86Loc::Zf, v_zf),
                    (X86Loc::Sf, v_sf),
                    (X86Loc::Of, v_of),
                ]);
                Ok((chunks, n_tot, false))
            } else {
                let (w_ops, n_w, v_res64) =
                    emit_write_gpr_size_ops(*sz, vd + n_a + n_b + n_c, v_res);
                if !w_ops.is_empty() {
                    chunks.push(format!("[{}]", w_ops.join(", ")));
                }
                let n_tot = n_a + n_b + n_c + n_w;
                m.sym_alu_flags(d, n_tot, v_res64, v_cf + n_w, v_pf + n_w, v_zf + n_w, v_sf + n_w, v_of + n_w);
                Ok((chunks, n_tot, false))
            }
        }
        // Wave 2: mem-lhs `test`
        X86Instr::Test {
            sz,
            lhs: RmOperand::Mem(addr),
            rhs,
        } if is_valid_sib_addr(addr) && operand_supported_for_sz(*sz, rhs, false) => {
            let (mw, _) = op_size_w_lean(*sz);
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            chunks.push(format!("[.load {mw} 0]"));
            let (b_ops, n_b, vb) = match rhs {
                Operand::Imm(imm) => (vec![const_size_op_lean(*sz, *imm)], 1u32, 0u32),
                Operand::Rm(RmOperand::Reg64(s)) => {
                    let vs = req_gpr(m, *s)?;
                    emit_trunc_gpr_size_ops(*sz, vs + n_a + 1)
                }
                Operand::Rm(RmOperand::Reg8(Reg8::Low(s))) => {
                    let vs = req_gpr(m, *s)?;
                    emit_trunc_gpr_size_ops(OpSize::B8, vs + n_a + 1)
                }
                _ => unreachable!(),
            };
            if !b_ops.is_empty() {
                chunks.push(format!("[{}]", b_ops.join(", ")));
            }
            let (c_ops, n_c, _, v_cf, v_pf, v_zf, v_sf, v_of) =
                emit_alu_core_ops(AluOp::And, *sz, n_b, vb, None)?;
            chunks.push(format!("[{}]", c_ops.join(", ")));
            let n_tot = n_a + 1 + n_b + n_c;
            m.shift(n_tot);
            m.kill(X86Loc::Af);
            m.set_many(&[
                (X86Loc::Cf, v_cf),
                (X86Loc::Pf, v_pf),
                (X86Loc::Zf, v_zf),
                (X86Loc::Sf, v_sf),
                (X86Loc::Of, v_of),
            ]);
            Ok((chunks, n_tot, false))
        }
        // Wave 2: unary `not`/`neg`/`inc`/`dec` across all widths reg
        X86Instr::Unary { op, sz, dst }
            if rm_reg_of_size(*sz, dst).is_some_and(|d| d != Reg64::Rsp) =>
        {
            let d = rm_reg_of_size(*sz, dst).unwrap();
            let vd = req_gpr(m, d)?;
            let (w, _) = op_size_w_lean(*sz);
            let (t_ops, n_t, va) = emit_trunc_gpr_size_ops(*sz, vd);
            let mut chunks: Vec<String> = Vec::new();
            if !t_ops.is_empty() {
                chunks.push(format!("[{}]", t_ops.join(", ")));
            }
            match op {
                UnaryOp::Not => {
                    chunks.push(format!("[.pure (.un .not {w}) [{va}]]"));
                    let (w_ops, n_w, v_res64) = emit_write_gpr_size_ops(*sz, vd + n_t + 1, 0);
                    if !w_ops.is_empty() {
                        chunks.push(format!("[{}]", w_ops.join(", ")));
                    }
                    let n_tot = n_t + 1 + n_w;
                    m.shift(n_tot);
                    m.set(d.to_loc(), v_res64);
                    Ok((chunks, n_tot, false))
                }
                UnaryOp::Neg => {
                    chunks.push(format!("[{}]", const_size_op_lean(*sz, 0)));
                    let (c_ops, n_c, v_res, v_cf, v_pf, v_zf, v_sf, v_of) =
                        emit_alu_core_ops(AluOp::Sub, *sz, 0, va + 1, None)?;
                    chunks.push(format!("[{}]", c_ops.join(", ")));
                    let (w_ops, n_w, v_res64) =
                        emit_write_gpr_size_ops(*sz, vd + n_t + 1 + n_c, v_res);
                    if !w_ops.is_empty() {
                        chunks.push(format!("[{}]", w_ops.join(", ")));
                    }
                    let n_tot = n_t + 1 + n_c + n_w;
                    m.sym_alu_flags(
                        d,
                        n_tot,
                        v_res64,
                        v_cf + n_w,
                        v_pf + n_w,
                        v_zf + n_w,
                        v_sf + n_w,
                        v_of + n_w,
                    );
                    Ok((chunks, n_tot, false))
                }
                UnaryOp::Inc | UnaryOp::Dec => {
                    let a_op = if *op == UnaryOp::Inc {
                        AluOp::Add
                    } else {
                        AluOp::Sub
                    };
                    chunks.push(format!("[{}]", const_size_op_lean(*sz, 1)));
                    let (c_ops, n_c, v_res, _, v_pf, v_zf, v_sf, v_of) =
                        emit_alu_core_ops(a_op, *sz, va + 1, 0, None)?;
                    chunks.push(format!("[{}]", c_ops.join(", ")));
                    let (w_ops, n_w, v_res64) =
                        emit_write_gpr_size_ops(*sz, vd + n_t + 1 + n_c, v_res);
                    if !w_ops.is_empty() {
                        chunks.push(format!("[{}]", w_ops.join(", ")));
                    }
                    let n_tot = n_t + 1 + n_c + n_w;
                    m.shift(n_tot);
                    m.kill(X86Loc::Af);
                    m.set_many(&[
                        (d.to_loc(), v_res64),
                        (X86Loc::Pf, v_pf + n_w),
                        (X86Loc::Zf, v_zf + n_w),
                        (X86Loc::Sf, v_sf + n_w),
                        (X86Loc::Of, v_of + n_w),
                    ]);
                    Ok((chunks, n_tot, false))
                }
            }
        }
        // Wave 2: shifts & rotates (`cl` Q64/D32, and imm/1 across all widths + memory destinations)
        X86Instr::Shift {
            op: op @ (ShiftOp::Shl | ShiftOp::Shr | ShiftOp::Sar),
            sz,
            dst: RmOperand::Mem(addr),
            cnt: cnt @ (ShiftCount::One | ShiftCount::Imm(_)),
        } if is_valid_sib_addr(addr) && shift_imm_supported(*op, *sz, *cnt) => {
            let raw = match cnt {
                ShiftCount::One => 1usize,
                ShiftCount::Imm(k) => *k as usize,
                ShiftCount::Cl => unreachable!(),
            };
            let count = raw & if *sz == OpSize::Q64 { 63 } else { 31 };
            if count == 0 {
                bail!("0x{:x}: memory shift with count 0 is unsupported by Cert.lean", ins.off);
            }
            let (w, _) = op_size_w_lean(*sz);
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            chunks.push(format!("[.load {w} 0]"));
            let (s_ops, n_s, v_res, v_cf, v_pf, v_zf, v_sf, v_of) =
                emit_shift_imm_arith_core_ops(*op, *sz, 0, count);
            chunks.push(format!("[{}]", s_ops.join(", ")));
            chunks.push(format!(
                "[.casAtm {w} .seqCst .seqCst {} {} {v_res}, .pure (.cmp .eq {w}) [0, {}], .assert 0]",
                n_s + 1,
                n_s,
                n_s + 1
            ));
            let n_tot = n_a + 1 + n_s + 2;
            m.shift(n_tot);
            m.kill(X86Loc::Af);
            m.kill(X86Loc::Of);
            m.set_many(&[
                (X86Loc::Cf, v_cf + 2),
                (X86Loc::Pf, v_pf + 2),
                (X86Loc::Zf, v_zf + 2),
                (X86Loc::Sf, v_sf + 2),
            ]);
            if let Some(vo) = v_of {
                m.set(X86Loc::Of, vo + 2);
            }
            Ok((chunks, n_tot, false))
        }
        X86Instr::Shift {
            op: op @ (ShiftOp::Shl | ShiftOp::Shr | ShiftOp::Sar | ShiftOp::Rol | ShiftOp::Ror),
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(d),
            cnt: ShiftCount::Cl,
        } if *d != Reg64::Rsp => {
            let (vd, vc) = (req_gpr(m, *d)?, req_gpr(m, Reg64::Rcx)?);
            let bop = match op {
                ShiftOp::Shl => ".shl",
                ShiftOp::Shr => ".lshr",
                ShiftOp::Sar => ".ashr",
                ShiftOp::Rol => ".rol",
                _ => ".ror",
            };
            m.shift(1);
            for fl in X86Loc::ARITH_FLAGS {
                m.kill(fl);
            }
            m.set(d.to_loc(), 0);
            Ok((vec![format!("[.pure (.bin {bop} .w64) [{vd}, {vc}]]")], 1, false))
        }
        X86Instr::Shift {
            op: op @ (ShiftOp::Shl | ShiftOp::Shr | ShiftOp::Sar | ShiftOp::Rol | ShiftOp::Ror),
            sz: OpSize::D32,
            dst: RmOperand::Reg64(d),
            cnt: ShiftCount::Cl,
        } if *d != Reg64::Rsp => {
            let (vd, vc) = (req_gpr(m, *d)?, req_gpr(m, Reg64::Rcx)?);
            let bop = match op {
                ShiftOp::Shl => ".shl",
                ShiftOp::Shr => ".lshr",
                ShiftOp::Sar => ".ashr",
                ShiftOp::Rol => ".rol",
                _ => ".ror",
            };
            m.shift(4);
            for fl in X86Loc::ARITH_FLAGS {
                m.kill(fl);
            }
            m.set(d.to_loc(), 0);
            Ok((
                vec![format!(
                    "[.pure (.trunc .w64 .w32) [{vd}], .pure (.trunc .w64 .w32) [{}], .pure (.bin {bop} .w32) [1, 0], .pure (.zext .w32 .w64) [0]]",
                    vc + 1
                )],
                4,
                false,
            ))
        }
        X86Instr::Shift {
            op: op @ (ShiftOp::Shl | ShiftOp::Shr | ShiftOp::Sar | ShiftOp::Rol | ShiftOp::Ror),
            sz,
            dst,
            cnt: cnt @ (ShiftCount::One | ShiftCount::Imm(_)),
        } if rm_reg_of_size(*sz, dst).is_some_and(|d| d != Reg64::Rsp)
            && shift_imm_supported(*op, *sz, *cnt) =>
        {
            let d = rm_reg_of_size(*sz, dst).unwrap();
            let vd = req_gpr(m, d)?;
            let raw = match cnt {
                ShiftCount::One => 1usize,
                ShiftCount::Imm(k) => *k as usize,
                ShiftCount::Cl => unreachable!(),
            };
            let count = raw & if *sz == OpSize::Q64 { 63 } else { 31 };
            if count == 0 {
                if *sz == OpSize::D32 {
                    m.shift(2);
                    m.set(d.to_loc(), 0);
                    Ok((
                        vec![format!(
                            "[.pure (.trunc .w64 .w32) [{vd}], .pure (.zext .w32 .w64) [0]]"
                        )],
                        2,
                        false,
                    ))
                } else {
                    Ok((vec![], 0, false))
                }
            } else {
                let (t_ops, n_t, va) = emit_trunc_gpr_size_ops(*sz, vd);
                let mut chunks: Vec<String> = Vec::new();
                if !t_ops.is_empty() {
                    chunks.push(format!("[{}]", t_ops.join(", ")));
                }
                match op {
                    ShiftOp::Shl | ShiftOp::Shr | ShiftOp::Sar => {
                        let (s_ops, n_s, v_res, v_cf, v_pf, v_zf, v_sf, v_of) =
                            emit_shift_imm_arith_core_ops(*op, *sz, va, count);
                        chunks.push(format!("[{}]", s_ops.join(", ")));
                        let (w_ops, n_w, v_res64) =
                            emit_write_gpr_size_ops(*sz, vd + n_t + n_s, v_res);
                        if !w_ops.is_empty() {
                            chunks.push(format!("[{}]", w_ops.join(", ")));
                        }
                        let n_tot = n_t + n_s + n_w;
                        m.shift(n_tot);
                        m.kill(X86Loc::Af);
                        m.kill(X86Loc::Of);
                        m.set_many(&[
                            (d.to_loc(), v_res64),
                            (X86Loc::Cf, v_cf + n_w),
                            (X86Loc::Pf, v_pf + n_w),
                            (X86Loc::Zf, v_zf + n_w),
                            (X86Loc::Sf, v_sf + n_w),
                        ]);
                        if let Some(vo) = v_of {
                            m.set(X86Loc::Of, vo + n_w);
                        }
                        Ok((chunks, n_tot, false))
                    }
                    ShiftOp::Rol | ShiftOp::Ror => {
                        let (r_ops, n_r, v_res, v_cf) =
                            emit_rotate_imm_core_ops(*op == ShiftOp::Rol, *sz, va, count);
                        chunks.push(format!("[{}]", r_ops.join(", ")));
                        let (w_ops, n_w, v_res64) =
                            emit_write_gpr_size_ops(*sz, vd + n_t + n_r, v_res);
                        if !w_ops.is_empty() {
                            chunks.push(format!("[{}]", w_ops.join(", ")));
                        }
                        let n_tot = n_t + n_r + n_w;
                        m.shift(n_tot);
                        m.kill(X86Loc::Of);
                        m.set_many(&[(d.to_loc(), v_res64), (X86Loc::Cf, v_cf + n_w)]);
                        Ok((chunks, n_tot, false))
                    }
                    _ => unreachable!(),
                }
            }
        }
        // Wave 2: `shld` / `shrd`
        X86Instr::Shld {
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(d),
            src,
            cnt: ShiftCount::Imm(imm),
        }
        | X86Instr::Shrd {
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(d),
            src,
            cnt: ShiftCount::Imm(imm),
        } if *d != Reg64::Rsp => {
            let is_left = matches!(ins.instr, X86Instr::Shld { .. });
            if (*imm & 63) == 0 {
                Ok((vec![], 0, false))
            } else {
                let (vd, vs) = (req_gpr(m, *d)?, req_gpr(m, *src)?);
                m.shift(18);
                m.set_many(&[
                    (d.to_loc(), 13),
                    (X86Loc::Cf, 7),
                    (X86Loc::Zf, 6),
                    (X86Loc::Sf, 5),
                    (X86Loc::Of, 3),
                    (X86Loc::Pf, 1),
                    (X86Loc::Af, 0),
                ]);
                Ok((
                    vec![format!(
                        "shldShrd64ImmOps {is_left} {} {vd} {vs}",
                        bv8_lean(*imm)
                    )],
                    18,
                    false,
                ))
            }
        }
        X86Instr::Shld {
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(d),
            src,
            cnt: ShiftCount::Cl,
        }
        | X86Instr::Shrd {
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(d),
            src,
            cnt: ShiftCount::Cl,
        } if *d != Reg64::Rsp => {
            let is_left = matches!(ins.instr, X86Instr::Shld { .. });
            let (vd, vs, vc) = (req_gpr(m, *d)?, req_gpr(m, *src)?, req_gpr(m, Reg64::Rcx)?);
            let (op1, op2) = if is_left {
                (".shl", ".lshr")
            } else {
                (".lshr", ".shl")
            };
            m.shift(10);
            for fl in X86Loc::ARITH_FLAGS {
                m.kill(fl);
            }
            m.set(d.to_loc(), 0);
            Ok((
                vec![format!(
                    "[.pure (.const .w64 63#64) [], .pure (.bin .and .w64) [{}, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .pure (.const .w64 64#64) [], .pure (.bin .sub .w64) [0, 3], .pure (.bin {op1} .w64) [{}, 4], .pure (.bin {op2} .w64) [{}, 1], .pure (.bin .or .w64) [1, 0], .pure (.select (.int .w64)) [5, {}, 0]]",
                    vc + 1,
                    vd + 6,
                    vs + 7,
                    vd + 9
                )],
                10,
                false,
            ))
        }
        X86Instr::Shld {
            sz: OpSize::D32,
            dst: RmOperand::Reg64(d),
            src,
            cnt: ShiftCount::Cl,
        }
        | X86Instr::Shrd {
            sz: OpSize::D32,
            dst: RmOperand::Reg64(d),
            src,
            cnt: ShiftCount::Cl,
        } if *d != Reg64::Rsp => {
            let is_left = matches!(ins.instr, X86Instr::Shld { .. });
            let (vd, vs, vc) = (req_gpr(m, *d)?, req_gpr(m, *src)?, req_gpr(m, Reg64::Rcx)?);
            let (op1, op2) = if is_left {
                (".shl", ".lshr")
            } else {
                (".lshr", ".shl")
            };
            m.shift(14);
            for fl in X86Loc::ARITH_FLAGS {
                m.kill(fl);
            }
            m.set(d.to_loc(), 0);
            Ok((
                vec![format!(
                    "[.pure (.trunc .w64 .w32) [{vd}], .pure (.trunc .w64 .w32) [{}], .pure (.trunc .w64 .w32) [{}], .pure (.const .w32 31#32) [], .pure (.bin .and .w32) [1, 0], .pure (.const .w32 0#32) [], .pure (.cmp .eq .w32) [1, 0], .pure (.const .w32 32#32) [], .pure (.bin .sub .w32) [0, 3], .pure (.bin {op1} .w32) [8, 4], .pure (.bin {op2} .w32) [8, 1], .pure (.bin .or .w32) [1, 0], .pure (.select (.int .w32)) [5, 11, 0], .pure (.zext .w32 .w64) [0]]",
                    vs + 1,
                    vc + 2
                )],
                14,
                false,
            ))
        }
        // Wave 2: `imul2`, `imul3`, `mul`, `imul1`, `div`, `cdqe`/`cdq`/`cqo`
        X86Instr::Imul2 {
            sz: OpSize::Q64,
            dst,
            src: RmOperand::Mem(addr),
        } if *dst != Reg64::Rsp && is_valid_sib_addr(addr) => {
            let vd = req_gpr(m, *dst)?;
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            chunks.push(format!(
                "[.load .w64 0, .pure (.bin .mul .w64) [{}, 0], .pure (.ovf .mulS .w64) [{}, 1]]",
                vd + n_a + 1,
                vd + n_a + 2
            ));
            let n_tot = n_a + 3;
            m.shift(n_tot);
            for fl in [X86Loc::Sf, X86Loc::Zf, X86Loc::Af, X86Loc::Pf] {
                m.kill(fl);
            }
            m.set_many(&[(dst.to_loc(), 1), (X86Loc::Cf, 0), (X86Loc::Of, 0)]);
            Ok((chunks, n_tot, false))
        }
        X86Instr::Imul2 {
            sz: OpSize::D32,
            dst,
            src: RmOperand::Reg64(src),
        } if *dst != Reg64::Rsp => {
            let (vd, vs) = (req_gpr(m, *dst)?, req_gpr(m, *src)?);
            m.shift(5);
            for fl in [X86Loc::Sf, X86Loc::Zf, X86Loc::Af, X86Loc::Pf] {
                m.kill(fl);
            }
            m.set_many(&[(dst.to_loc(), 0), (X86Loc::Cf, 1), (X86Loc::Of, 1)]);
            Ok((
                vec![format!(
                    "[.pure (.trunc .w64 .w32) [{vd}], .pure (.trunc .w64 .w32) [{}], .pure (.bin .mul .w32) [1, 0], .pure (.ovf .mulS .w32) [2, 1], .pure (.zext .w32 .w64) [1]]",
                    vs + 1
                )],
                5,
                false,
            ))
        }
        X86Instr::Imul2 {
            sz: OpSize::D32,
            dst,
            src: RmOperand::Mem(addr),
        } if *dst != Reg64::Rsp && is_valid_sib_addr(addr) => {
            let vd = req_gpr(m, *dst)?;
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            chunks.push(format!(
                "[.load .w32 0, .pure (.trunc .w64 .w32) [{}], .pure (.bin .mul .w32) [0, 1], .pure (.ovf .mulS .w32) [1, 2], .pure (.zext .w32 .w64) [1]]",
                vd + n_a + 1
            ));
            let n_tot = n_a + 5;
            m.shift(n_tot);
            for fl in [X86Loc::Sf, X86Loc::Zf, X86Loc::Af, X86Loc::Pf] {
                m.kill(fl);
            }
            m.set_many(&[(dst.to_loc(), 0), (X86Loc::Cf, 1), (X86Loc::Of, 1)]);
            Ok((chunks, n_tot, false))
        }
        X86Instr::Imul3 {
            sz: OpSize::Q64,
            dst,
            src: RmOperand::Reg64(src),
            imm,
        } if *dst != Reg64::Rsp => {
            let vs = req_gpr(m, *src)?;
            m.shift(3);
            for fl in [X86Loc::Sf, X86Loc::Zf, X86Loc::Af, X86Loc::Pf] {
                m.kill(fl);
            }
            m.set_many(&[(dst.to_loc(), 1), (X86Loc::Cf, 0), (X86Loc::Of, 0)]);
            Ok((
                vec![format!(
                    "[.pure (.const .w64 {}) [], .pure (.bin .mul .w64) [{}, 0], .pure (.ovf .mulS .w64) [{}, 1]]",
                    bv64_lean(*imm as u64),
                    vs + 1,
                    vs + 2
                )],
                3,
                false,
            ))
        }
        X86Instr::Imul3 {
            sz: OpSize::Q64,
            dst,
            src: RmOperand::Mem(addr),
            imm,
        } if *dst != Reg64::Rsp && is_valid_sib_addr(addr) => {
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            chunks.push(format!(
                "[.load .w64 0, .pure (.const .w64 {}) [], .pure (.bin .mul .w64) [1, 0], .pure (.ovf .mulS .w64) [2, 1]]",
                bv64_lean(*imm as u64)
            ));
            let n_tot = n_a + 4;
            m.shift(n_tot);
            for fl in [X86Loc::Sf, X86Loc::Zf, X86Loc::Af, X86Loc::Pf] {
                m.kill(fl);
            }
            m.set_many(&[(dst.to_loc(), 1), (X86Loc::Cf, 0), (X86Loc::Of, 0)]);
            Ok((chunks, n_tot, false))
        }
        X86Instr::Imul3 {
            sz: OpSize::D32,
            dst,
            src: RmOperand::Reg64(src),
            imm,
        } if *dst != Reg64::Rsp => {
            let vs = req_gpr(m, *src)?;
            m.shift(5);
            for fl in [X86Loc::Sf, X86Loc::Zf, X86Loc::Af, X86Loc::Pf] {
                m.kill(fl);
            }
            m.set_many(&[(dst.to_loc(), 0), (X86Loc::Cf, 1), (X86Loc::Of, 1)]);
            Ok((
                vec![format!(
                    "[.pure (.trunc .w64 .w32) [{vs}], .pure (.const .w32 {}) [], .pure (.bin .mul .w32) [1, 0], .pure (.ovf .mulS .w32) [2, 1], .pure (.zext .w32 .w64) [1]]",
                    bv32_lean(*imm as u32)
                )],
                5,
                false,
            ))
        }
        X86Instr::Imul3 {
            sz: OpSize::D32,
            dst,
            src: RmOperand::Mem(addr),
            imm,
        } if *dst != Reg64::Rsp && is_valid_sib_addr(addr) => {
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            chunks.push(format!(
                "[.load .w32 0, .pure (.const .w32 {}) [], .pure (.bin .mul .w32) [1, 0], .pure (.ovf .mulS .w32) [2, 1], .pure (.zext .w32 .w64) [1]]",
                bv32_lean(*imm as u32)
            ));
            let n_tot = n_a + 5;
            m.shift(n_tot);
            for fl in [X86Loc::Sf, X86Loc::Zf, X86Loc::Af, X86Loc::Pf] {
                m.kill(fl);
            }
            m.set_many(&[(dst.to_loc(), 0), (X86Loc::Cf, 1), (X86Loc::Of, 1)]);
            Ok((chunks, n_tot, false))
        }
        X86Instr::MulDiv {
            op: MulDivOp::Mul,
            sz: OpSize::Q64,
            src: RmOperand::Reg64(src),
        } => {
            let (va, vs) = (req_gpr(m, Reg64::Rax)?, req_gpr(m, *src)?);
            m.shift(4);
            for fl in [X86Loc::Sf, X86Loc::Zf, X86Loc::Af, X86Loc::Pf] {
                m.kill(fl);
            }
            m.set_many(&[
                (X86Loc::Rax, 3),
                (X86Loc::Rdx, 2),
                (X86Loc::Cf, 0),
                (X86Loc::Of, 0),
            ]);
            Ok((
                vec![format!(
                    "[.pure (.bin .mul .w64) [{va}, {vs}], .pure (.bin .mulhU .w64) [{}, {}], .pure (.const .w64 0#64) [], .pure (.cmp .ne .w64) [1, 0]]",
                    va + 1,
                    vs + 1
                )],
                4,
                false,
            ))
        }
        X86Instr::MulDiv {
            op: MulDivOp::Mul,
            sz: OpSize::Q64,
            src: RmOperand::Mem(addr),
        } if is_valid_sib_addr(addr) => {
            let va = req_gpr(m, Reg64::Rax)?;
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            chunks.push(format!(
                "[.load .w64 0, .pure (.bin .mul .w64) [{}, 0], .pure (.bin .mulhU .w64) [{}, 1], .pure (.const .w64 0#64) [], .pure (.cmp .ne .w64) [1, 0]]",
                va + n_a + 1,
                va + n_a + 2
            ));
            let n_tot = n_a + 5;
            m.shift(n_tot);
            for fl in [X86Loc::Sf, X86Loc::Zf, X86Loc::Af, X86Loc::Pf] {
                m.kill(fl);
            }
            m.set_many(&[
                (X86Loc::Rax, 3),
                (X86Loc::Rdx, 2),
                (X86Loc::Cf, 0),
                (X86Loc::Of, 0),
            ]);
            Ok((chunks, n_tot, false))
        }
        X86Instr::MulDiv {
            op: MulDivOp::Mul,
            sz: OpSize::D32,
            src: RmOperand::Reg64(src),
        } => {
            let (va, vs) = (req_gpr(m, Reg64::Rax)?, req_gpr(m, *src)?);
            m.shift(8);
            for fl in [X86Loc::Sf, X86Loc::Zf, X86Loc::Af, X86Loc::Pf] {
                m.kill(fl);
            }
            m.set_many(&[
                (X86Loc::Rax, 1),
                (X86Loc::Rdx, 0),
                (X86Loc::Cf, 2),
                (X86Loc::Of, 2),
            ]);
            Ok((
                vec![format!(
                    "[.pure (.trunc .w64 .w32) [{va}], .pure (.trunc .w64 .w32) [{}], .pure (.bin .mul .w32) [1, 0], .pure (.bin .mulhU .w32) [2, 1], .pure (.const .w32 0#32) [], .pure (.cmp .ne .w32) [1, 0], .pure (.zext .w32 .w64) [3], .pure (.zext .w32 .w64) [3]]",
                    vs + 1
                )],
                8,
                false,
            ))
        }
        X86Instr::MulDiv {
            op: MulDivOp::Imul1,
            sz: OpSize::Q64,
            src: RmOperand::Reg64(src),
        } => {
            let (va, vs) = (req_gpr(m, Reg64::Rax)?, req_gpr(m, *src)?);
            m.shift(3);
            for fl in [X86Loc::Sf, X86Loc::Zf, X86Loc::Af, X86Loc::Pf] {
                m.kill(fl);
            }
            m.set_many(&[
                (X86Loc::Rax, 2),
                (X86Loc::Rdx, 1),
                (X86Loc::Cf, 0),
                (X86Loc::Of, 0),
            ]);
            Ok((
                vec![format!(
                    "[.pure (.bin .mul .w64) [{va}, {vs}], .pure (.bin .mulhS .w64) [{}, {}], .pure (.ovf .mulS .w64) [{}, {}]]",
                    va + 1,
                    vs + 1,
                    va + 2,
                    vs + 2
                )],
                3,
                false,
            ))
        }
        X86Instr::MulDiv {
            op: MulDivOp::Imul1,
            sz: OpSize::D32,
            src: RmOperand::Reg64(src),
        } => {
            let (va, vs) = (req_gpr(m, Reg64::Rax)?, req_gpr(m, *src)?);
            m.shift(7);
            for fl in [X86Loc::Sf, X86Loc::Zf, X86Loc::Af, X86Loc::Pf] {
                m.kill(fl);
            }
            m.set_many(&[
                (X86Loc::Rax, 1),
                (X86Loc::Rdx, 0),
                (X86Loc::Cf, 2),
                (X86Loc::Of, 2),
            ]);
            Ok((
                vec![format!(
                    "[.pure (.trunc .w64 .w32) [{va}], .pure (.trunc .w64 .w32) [{}], .pure (.bin .mul .w32) [1, 0], .pure (.bin .mulhS .w32) [2, 1], .pure (.ovf .mulS .w32) [3, 2], .pure (.zext .w32 .w64) [2], .pure (.zext .w32 .w64) [2]]",
                    vs + 1
                )],
                7,
                false,
            ))
        }
        X86Instr::MulDiv {
            op: MulDivOp::Div,
            sz: OpSize::Q64,
            src: RmOperand::Reg64(src),
        } => {
            let (vd, va, vs) = (
                req_gpr(m, Reg64::Rdx)?,
                req_gpr(m, Reg64::Rax)?,
                req_gpr(m, *src)?,
            );
            m.shift(12);
            m.set_many(&[
                (X86Loc::Rax, 7),
                (X86Loc::Rdx, 6),
                (X86Loc::Cf, 5),
                (X86Loc::Pf, 4),
                (X86Loc::Af, 3),
                (X86Loc::Zf, 2),
                (X86Loc::Sf, 1),
                (X86Loc::Of, 0),
            ]);
            Ok((vec![format!("divReg64Ops {vd} {va} {vs}")], 12, false))
        }
        X86Instr::MulDiv {
            op: MulDivOp::Div,
            sz: OpSize::D32,
            src: RmOperand::Reg64(src),
        } => {
            let (vd, va, vs) = (
                req_gpr(m, Reg64::Rdx)?,
                req_gpr(m, Reg64::Rax)?,
                req_gpr(m, *src)?,
            );
            m.shift(14);
            for fl in X86Loc::ARITH_FLAGS {
                m.kill(fl);
            }
            m.set_many(&[(X86Loc::Rax, 1), (X86Loc::Rdx, 0)]);
            Ok((
                vec![
                    format!("[.pure (.trunc .w64 .w32) [{vs}]]"),
                    format!("div32CoreOps {} {} 0", vd + 1, va + 1),
                ],
                14,
                false,
            ))
        }
        X86Instr::MulDiv {
            op: MulDivOp::Div,
            sz: OpSize::D32,
            src: RmOperand::Mem(addr),
        } if is_valid_sib_addr(addr) => {
            let (vd, va) = (req_gpr(m, Reg64::Rdx)?, req_gpr(m, Reg64::Rax)?);
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            chunks.push("[.load .w32 0]".to_string());
            chunks.push(format!("div32CoreOps {} {} 0", vd + n_a + 1, va + n_a + 1));
            let n_tot = n_a + 14;
            m.shift(n_tot);
            for fl in X86Loc::ARITH_FLAGS {
                m.kill(fl);
            }
            m.set_many(&[(X86Loc::Rax, 1), (X86Loc::Rdx, 0)]);
            Ok((chunks, n_tot, false))
        }
        X86Instr::SignExt(SignExtOp::Cdqe) => {
            let va = req_gpr(m, Reg64::Rax)?;
            m.shift(2);
            m.set(X86Loc::Rax, 0);
            Ok((
                vec![format!(
                    "[.pure (.trunc .w64 .w32) [{va}], .pure (.sext .w32 .w64) [0]]"
                )],
                2,
                false,
            ))
        }
        X86Instr::SignExt(SignExtOp::Cdq) => {
            let va = req_gpr(m, Reg64::Rax)?;
            m.shift(4);
            m.set(X86Loc::Rdx, 0);
            Ok((
                vec![format!(
                    "[.pure (.trunc .w64 .w32) [{va}], .pure (.const .w32 31#32) [], .pure (.bin .ashr .w32) [1, 0], .pure (.zext .w32 .w64) [0]]"
                )],
                4,
                false,
            ))
        }
        X86Instr::SignExt(SignExtOp::Cqo) => {
            let va = req_gpr(m, Reg64::Rax)?;
            m.shift(2);
            m.set(X86Loc::Rdx, 0);
            Ok((
                vec![format!(
                    "[.pure (.const .w64 63#64) [], .pure (.bin .ashr .w64) [{}, 0]]",
                    va + 1
                )],
                2,
                false,
            ))
        }
        // Wave 2: `cmovcc` mem & `setcc` mem
        X86Instr::Cmovcc {
            cc,
            sz: OpSize::Q64,
            dst,
            src: RmOperand::Mem(addr),
        } if *dst != Reg64::Rsp && is_valid_sib_addr(addr) => {
            let vd = req_gpr(m, *dst)?;
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            chunks.push("[.load .w64 0]".to_string());
            let mut m1 = m.clone();
            m1.shift(n_a + 1);
            let (mut c_ops, k, cvar) = cond_code_eval(*cc, &m1)?;
            c_ops.push(format!(
                ".pure (.select (.int .w64)) [{cvar}, {k}, {}]",
                vd + n_a + 1 + k
            ));
            chunks.push(format!("[{}]", c_ops.join(", ")));
            let n_tot = n_a + 1 + k + 1;
            m.shift(n_tot);
            m.set(dst.to_loc(), 0);
            Ok((chunks, n_tot, false))
        }
        X86Instr::Cmovcc {
            cc,
            sz: OpSize::D32,
            dst,
            src: RmOperand::Mem(addr),
        } if *dst != Reg64::Rsp && is_valid_sib_addr(addr) => {
            let vd = req_gpr(m, *dst)?;
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            chunks.push("[.load .w32 0]".to_string());
            let mut m1 = m.clone();
            m1.shift(n_a + 1);
            let (mut c_ops, k, cvar) = cond_code_eval(*cc, &m1)?;
            c_ops.push(format!(".pure (.trunc .w64 .w32) [{}]", vd + n_a + 1 + k));
            c_ops.push(format!(
                ".pure (.select (.int .w32)) [{}, {}, 0]",
                cvar + 1,
                k + 1
            ));
            c_ops.push(".pure (.zext .w32 .w64) [0]".to_string());
            chunks.push(format!("[{}]", c_ops.join(", ")));
            let n_tot = n_a + 1 + k + 3;
            m.shift(n_tot);
            m.set(dst.to_loc(), 0);
            Ok((chunks, n_tot, false))
        }
        X86Instr::Setcc {
            cc,
            dst: RmOperand::Mem(addr),
        } if is_valid_sib_addr(addr) => {
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            let mut m1 = m.clone();
            m1.shift(n_a);
            let (mut c_ops, k, cvar) = cond_code_eval(*cc, &m1)?;
            c_ops.push(".pure (.const .w8 1#8) []".to_string());
            c_ops.push(".pure (.const .w8 0#8) []".to_string());
            c_ops.push(format!(".pure (.select (.int .w8)) [{}, 1, 0]", cvar + 2));
            c_ops.push(format!(".store .w8 {} 0", k + 3));
            chunks.push(format!("[{}]", c_ops.join(", ")));
            let n_tot = n_a + k + 3;
            m.shift(n_tot);
            Ok((chunks, n_tot, false))
        }
        // Wave 2: `bsr`/`bsf`/`tzcnt`/`lzcnt`/`popcnt`
        X86Instr::Bsr {
            sz: OpSize::Q64,
            dst,
            src: RmOperand::Reg64(src),
        } if *dst != Reg64::Rsp => {
            let (vd, vs) = (req_gpr(m, *dst)?, req_gpr(m, *src)?);
            m.shift(11);
            m.set_many(&[
                (dst.to_loc(), 5),
                (X86Loc::Zf, 6),
                (X86Loc::Cf, 4),
                (X86Loc::Of, 3),
                (X86Loc::Sf, 2),
                (X86Loc::Af, 1),
                (X86Loc::Pf, 0),
            ]);
            Ok((vec![format!("bsrReg64Ops {vd} {vs}")], 11, false))
        }
        X86Instr::Bsf {
            sz: OpSize::Q64,
            dst,
            src: RmOperand::Reg64(src),
        } if *dst != Reg64::Rsp => {
            let (vd, vs) = (req_gpr(m, *dst)?, req_gpr(m, *src)?);
            m.shift(9);
            m.set_many(&[
                (dst.to_loc(), 5),
                (X86Loc::Zf, 6),
                (X86Loc::Cf, 4),
                (X86Loc::Of, 3),
                (X86Loc::Sf, 2),
                (X86Loc::Af, 1),
                (X86Loc::Pf, 0),
            ]);
            Ok((vec![format!("bsfReg64Ops {vd} {vs}")], 9, false))
        }
        X86Instr::Bsr {
            sz: OpSize::D32,
            dst,
            src: RmOperand::Reg64(src),
        } if *dst != Reg64::Rsp => {
            let (vd, vs) = (req_gpr(m, *dst)?, req_gpr(m, *src)?);
            m.shift(13);
            m.set_many(&[
                (dst.to_loc(), 5),
                (X86Loc::Zf, 6),
                (X86Loc::Cf, 4),
                (X86Loc::Of, 3),
                (X86Loc::Sf, 2),
                (X86Loc::Af, 1),
                (X86Loc::Pf, 0),
            ]);
            Ok((vec![format!("bsrReg32Ops {vd} {vs}")], 13, false))
        }
        X86Instr::Bsf {
            sz: OpSize::D32,
            dst,
            src: RmOperand::Reg64(src),
        } if *dst != Reg64::Rsp => {
            let (vd, vs) = (req_gpr(m, *dst)?, req_gpr(m, *src)?);
            m.shift(11);
            m.set_many(&[
                (dst.to_loc(), 5),
                (X86Loc::Zf, 6),
                (X86Loc::Cf, 4),
                (X86Loc::Of, 3),
                (X86Loc::Sf, 2),
                (X86Loc::Af, 1),
                (X86Loc::Pf, 0),
            ]);
            Ok((vec![format!("bsfReg32Ops {vd} {vs}")], 11, false))
        }
        // Profile-independent `F3 0F BC` (`tzcnt` / `rep bsf`): when `src != 0` and all 6
        // status flags are killed, `tzcnt` (BMI1) and `bsf` (baseline x86-64-v1) write the
        // exact same `ctz(src)` result to `dst`. (`lzcnt` and `popcnt` are CPUID-gated and
        // intentionally rejected here until CPUID profile gating is threaded into L1 certs.)
        X86Instr::Tzcnt {
            sz: OpSize::Q64,
            dst,
            src: RmOperand::Reg64(src),
        } if *dst != Reg64::Rsp => {
            let vs = req_gpr(m, *src)?;
            m.shift(3);
            for fl in X86Loc::ARITH_FLAGS {
                m.kill(fl);
            }
            m.set(dst.to_loc(), 0);
            Ok((
                vec![format!(
                    "[.pure (.const .w64 0#64) [], .pure (.cmp .ne .w64) [{}, 0], .assert 0, .pure (.un .ctz .w64) [{}]]",
                    vs + 1,
                    vs + 2
                )],
                3,
                false,
            ))
        }
        X86Instr::Tzcnt {
            sz: OpSize::D32,
            dst,
            src: RmOperand::Reg64(src),
        } if *dst != Reg64::Rsp => {
            let vs = req_gpr(m, *src)?;
            m.shift(5);
            for fl in X86Loc::ARITH_FLAGS {
                m.kill(fl);
            }
            m.set(dst.to_loc(), 0);
            Ok((
                vec![format!(
                    "[.pure (.trunc .w64 .w32) [{vs}], .pure (.const .w32 0#32) [], .pure (.cmp .ne .w32) [1, 0], .assert 0, .pure (.un .ctz .w32) [2], .pure (.zext .w32 .w64) [0]]"
                )],
                5,
                false,
            ))
        }
        // Wave 2: `bt`/`bts`/`btr`/`btc` Q64 reg, reg/imm
        X86Instr::BitTest {
            op,
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(dst),
            bit: Operand::Rm(RmOperand::Reg64(bit)),
            lock: false,
        } if *op == BitTestOp::Bt || *dst != Reg64::Rsp => {
            let (vd, vb) = (req_gpr(m, *dst)?, req_gpr(m, *bit)?);
            let (op_lean, n, cf_var) = match op {
                BitTestOp::Bt => (".bt", 10u32, 5u32),
                BitTestOp::Bts => (".bts", 11u32, 6u32),
                BitTestOp::Btr => (".btr", 12u32, 7u32),
                BitTestOp::Btc => (".btc", 11u32, 6u32),
            };
            m.shift(n);
            if *op != BitTestOp::Bt {
                m.set(dst.to_loc(), 4);
            }
            m.set_many(&[
                (X86Loc::Cf, cf_var),
                (X86Loc::Of, 3),
                (X86Loc::Sf, 2),
                (X86Loc::Af, 1),
                (X86Loc::Pf, 0),
            ]);
            Ok((vec![format!("bitTestReg64Ops {op_lean} {vd} {vb}")], n, false))
        }
        X86Instr::BitTest {
            op,
            sz: OpSize::Q64,
            dst: RmOperand::Reg64(dst),
            bit: Operand::Imm(imm),
            lock: false,
        } if *op == BitTestOp::Bt || *dst != Reg64::Rsp => {
            let vd = req_gpr(m, *dst)?;
            let (op_lean, n_core, cf_var) = match op {
                BitTestOp::Bt => (".bt", 10u32, 5u32),
                BitTestOp::Bts => (".bts", 11u32, 6u32),
                BitTestOp::Btr => (".btr", 12u32, 7u32),
                BitTestOp::Btc => (".btc", 11u32, 6u32),
            };
            let n = 1 + n_core;
            m.shift(n);
            if *op != BitTestOp::Bt {
                m.set(dst.to_loc(), 4);
            }
            m.set_many(&[
                (X86Loc::Cf, cf_var),
                (X86Loc::Of, 3),
                (X86Loc::Sf, 2),
                (X86Loc::Af, 1),
                (X86Loc::Pf, 0),
            ]);
            Ok((
                vec![format!(
                    "bitTestReg64ImmOps {op_lean} {} {vd}",
                    bv64_lean(*imm)
                )],
                n,
                false,
            ))
        }
        // Wave 3: high-8-bit `mov [mem], ah/bh/ch/dh` & `movzx dst, ah/bh/ch/dh`
        X86Instr::Mov {
            sz: OpSize::B8,
            dst: RmOperand::Mem(addr),
            src: Operand::Rm(RmOperand::Reg8(s8)),
        } if s8.bit_offset() == 8 && is_valid_sib_addr(addr) => {
            let vs = req_gpr(m, s8.parent())?;
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            chunks.push(format!("readHigh8Ops {}", vs + n_a));
            chunks.push("[.store .w8 3 0]".to_string());
            let n = n_a + 3;
            m.shift(n);
            Ok((chunks, n, false))
        }
        X86Instr::Movzx {
            dst_sz: OpSize::D32 | OpSize::Q64,
            src_sz: OpSize::B8,
            dst,
            src: RmOperand::Reg8(s8),
        } if *dst != Reg64::Rsp && s8.bit_offset() == 8 => {
            let vs = req_gpr(m, s8.parent())?;
            m.shift(4);
            m.set(dst.to_loc(), 0);
            Ok((
                vec![
                    format!("readHigh8Ops {vs}"),
                    "[.pure (.zext .w8 .w64) [0]]".to_string(),
                ],
                4,
                false,
            ))
        }
        // Wave 3: RMW memory-destination ALU & `lock` ALU (`Add|Sub|And|Or|Xor`)
        X86Instr::Alu {
            op,
            sz,
            dst: RmOperand::Mem(addr),
            src,
        }
        | X86Instr::LockAlu { op, sz, addr, src }
            if alu_op_to_rmw_lean(*op).is_some()
                && is_valid_sib_addr(addr)
                && operand_supported_for_sz(*sz, src, false) =>
        {
            let rop = alu_op_to_rmw_lean(*op).unwrap();
            let (mw, _) = op_size_w_lean(*sz);
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            let (b_ops, n_b, vb) = match src {
                Operand::Imm(imm) => (vec![const_size_op_lean(*sz, *imm)], 1u32, 0u32),
                Operand::Rm(RmOperand::Reg64(s)) => {
                    let vs = req_gpr(m, *s)?;
                    emit_trunc_gpr_size_ops(*sz, vs + n_a)
                }
                Operand::Rm(RmOperand::Reg8(Reg8::Low(s))) => {
                    let vs = req_gpr(m, *s)?;
                    emit_trunc_gpr_size_ops(OpSize::B8, vs + n_a)
                }
                _ => unreachable!(),
            };
            if !b_ops.is_empty() {
                chunks.push(format!("[{}]", b_ops.join(", ")));
            }
            chunks.push(format!("[.rmwAtm {rop} {mw} .seqCst {n_b} {vb}]"));
            let (c_ops, n_c, _, v_cf, v_pf, v_zf, v_sf, v_of) =
                emit_alu_core_ops(*op, *sz, 0, vb + 1, None)?;
            chunks.push(format!("[{}]", c_ops.join(", ")));
            let n_tot = n_a + n_b + 1 + n_c;
            m.shift(n_tot);
            m.kill(X86Loc::Af);
            m.set_many(&[
                (X86Loc::Cf, v_cf),
                (X86Loc::Pf, v_pf),
                (X86Loc::Zf, v_zf),
                (X86Loc::Sf, v_sf),
                (X86Loc::Of, v_of),
            ]);
            Ok((chunks, n_tot, false))
        }
        // Wave 3: memory-destination `inc`/`dec` & `lock inc`/`dec`
        X86Instr::Unary {
            op: op @ (UnaryOp::Inc | UnaryOp::Dec),
            sz,
            dst: RmOperand::Mem(addr),
        }
        | X86Instr::LockIncDec {
            op: op @ (UnaryOp::Inc | UnaryOp::Dec),
            sz,
            addr,
        } if is_valid_sib_addr(addr) => {
            let (mw, _) = op_size_w_lean(*sz);
            let (a_op, rop) = if *op == UnaryOp::Inc {
                (AluOp::Add, ".add")
            } else {
                (AluOp::Sub, ".sub")
            };
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            chunks.push(format!(
                "[{}, .rmwAtm {rop} {mw} .seqCst 1 0]",
                const_size_op_lean(*sz, 1)
            ));
            let (c_ops, n_c, _, _, v_pf, v_zf, v_sf, v_of) =
                emit_alu_core_ops(a_op, *sz, 0, 1, None)?;
            chunks.push(format!("[{}]", c_ops.join(", ")));
            let n_tot = n_a + 2 + n_c;
            m.shift(n_tot);
            m.kill(X86Loc::Af);
            m.set_many(&[
                (X86Loc::Pf, v_pf),
                (X86Loc::Zf, v_zf),
                (X86Loc::Sf, v_sf),
                (X86Loc::Of, v_of),
            ]);
            Ok((chunks, n_tot, false))
        }
        // Wave 3: `[lock] cmpxchg [addr], src`
        X86Instr::Cmpxchg {
            sz,
            dst: RmOperand::Mem(addr),
            src,
            ..
        } if is_valid_sib_addr(addr) && rm_reg_of_size(*sz, src).is_some() => {
            let s_reg = rm_reg_of_size(*sz, src).unwrap();
            let (a_chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            let (chunks, n_tot) = emit_cmpxchg_addr_ops(m, *sz, s_reg, a_chunks, n_a, ins.off)?;
            Ok((chunks, n_tot, false))
        }
        // Wave 3 Bonus: `xchg [addr], reg`
        X86Instr::XchgMem { sz, addr, reg }
            if is_valid_sib_addr(addr)
                && rm_reg_of_size(*sz, reg).is_some_and(|r| r != Reg64::Rsp) =>
        {
            let r_reg = rm_reg_of_size(*sz, reg).unwrap();
            let vr = req_gpr(m, r_reg)?;
            let (mw, _) = op_size_w_lean(*sz);
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            let (d_ops, n_d, v_d) = emit_trunc_gpr_size_ops(*sz, vr + n_a);
            if !d_ops.is_empty() {
                chunks.push(format!("[{}]", d_ops.join(", ")));
            }
            chunks.push(format!("[.rmwAtm .xchg {mw} .seqCst {n_d} {v_d}]"));
            let (w_ops, n_w, v_new) = emit_write_gpr_size_ops(*sz, vr + n_a + n_d + 1, 0);
            if !w_ops.is_empty() {
                chunks.push(format!("[{}]", w_ops.join(", ")));
            }
            let n_tot = n_a + n_d + 1 + n_w;
            m.shift(n_tot);
            m.set(r_reg.to_loc(), v_new);
            Ok((chunks, n_tot, false))
        }
        // Wave 3: 16-bit `bsr` / `bsf`
        X86Instr::Bsr {
            sz: OpSize::W16,
            dst,
            src: RmOperand::Reg64(src),
        } if *dst != Reg64::Rsp => {
            let (vd, vs) = (req_gpr(m, *dst)?, req_gpr(m, *src)?);
            m.shift(14);
            m.set_many(&[
                (dst.to_loc(), 5),
                (X86Loc::Zf, 6),
                (X86Loc::Cf, 4),
                (X86Loc::Of, 3),
                (X86Loc::Sf, 2),
                (X86Loc::Af, 1),
                (X86Loc::Pf, 0),
            ]);
            Ok((vec![format!("bsrReg16Ops {vd} {vs}")], 14, false))
        }
        X86Instr::Bsf {
            sz: OpSize::W16,
            dst,
            src: RmOperand::Reg64(src),
        } if *dst != Reg64::Rsp => {
            let (vd, vs) = (req_gpr(m, *dst)?, req_gpr(m, *src)?);
            m.shift(12);
            m.set_many(&[
                (dst.to_loc(), 5),
                (X86Loc::Zf, 6),
                (X86Loc::Cf, 4),
                (X86Loc::Of, 3),
                (X86Loc::Sf, 2),
                (X86Loc::Af, 1),
                (X86Loc::Pf, 0),
            ]);
            Ok((vec![format!("bsfReg16Ops {vd} {vs}")], 12, false))
        }
        // Wave 3: 32-bit `bt`/`bts`/`btr`/`btc` reg, reg/imm
        X86Instr::BitTest {
            op,
            sz: OpSize::D32,
            dst: RmOperand::Reg64(dst),
            bit: Operand::Rm(RmOperand::Reg64(bit)),
            lock: false,
        } if *op == BitTestOp::Bt || *dst != Reg64::Rsp => {
            let (vd, vb) = (req_gpr(m, *dst)?, req_gpr(m, *bit)?);
            let (op_lean, n, cf_var) = match op {
                BitTestOp::Bt => (".bt", 12u32, 5u32),
                BitTestOp::Bts => (".bts", 14u32, 7u32),
                BitTestOp::Btr => (".btr", 15u32, 8u32),
                BitTestOp::Btc => (".btc", 14u32, 7u32),
            };
            m.shift(n);
            if *op != BitTestOp::Bt {
                m.set(dst.to_loc(), 4);
            }
            m.set_many(&[
                (X86Loc::Cf, cf_var),
                (X86Loc::Of, 3),
                (X86Loc::Sf, 2),
                (X86Loc::Af, 1),
                (X86Loc::Pf, 0),
            ]);
            Ok((vec![format!("bitTestReg32Ops {op_lean} {vd} {vb}")], n, false))
        }
        X86Instr::BitTest {
            op,
            sz: OpSize::D32,
            dst: RmOperand::Reg64(dst),
            bit: Operand::Imm(imm),
            lock: false,
        } if *op == BitTestOp::Bt || *dst != Reg64::Rsp => {
            let vd = req_gpr(m, *dst)?;
            let (op_lean, n_core, cf_var) = match op {
                BitTestOp::Bt => (".bt", 12u32, 5u32),
                BitTestOp::Bts => (".bts", 14u32, 7u32),
                BitTestOp::Btr => (".btr", 15u32, 8u32),
                BitTestOp::Btc => (".btc", 14u32, 7u32),
            };
            let n = 1 + n_core;
            m.shift(n);
            if *op != BitTestOp::Bt {
                m.set(dst.to_loc(), 4);
            }
            m.set_many(&[
                (X86Loc::Cf, cf_var),
                (X86Loc::Of, 3),
                (X86Loc::Sf, 2),
                (X86Loc::Af, 1),
                (X86Loc::Pf, 0),
            ]);
            Ok((
                vec![format!(
                    "bitTestReg32ImmOps {op_lean} {} {vd}",
                    bv64_lean(*imm)
                )],
                n,
                false,
            ))
        }
        // Wave 3: SSE2 moves, bitwise, packed-int, shuffles, shifts, `pmovmskb`
        X86Instr::MovdToXmm {
            dst,
            src: RmOperand::Reg64(src),
        } => {
            let vs = req_gpr(m, *src)?;
            used_raws.insert("rawZext64ToV128");
            m.shift(3);
            m.set(dst.to_loc(), 0);
            Ok((
                vec![format!(
                    "[.pure (.trunc .w64 .w32) [{vs}], .pure (.zext .w32 .w64) [0], .isaRaw rawZext64ToV128 [0]]"
                )],
                3,
                false,
            ))
        }
        X86Instr::MovdToXmm {
            dst,
            src: RmOperand::Mem(addr),
        } if is_valid_sib_addr(addr) => {
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            used_raws.insert("rawZext64ToV128");
            chunks.push(
                "[.load .w32 0, .pure (.zext .w32 .w64) [0], .isaRaw rawZext64ToV128 [0]]"
                    .to_string(),
            );
            let n = n_a + 3;
            m.shift(n);
            m.set(dst.to_loc(), 0);
            Ok((chunks, n, false))
        }
        X86Instr::MovqToXmm {
            dst,
            src: RmOperand::Reg64(src),
        } => {
            let vs = req_gpr(m, *src)?;
            used_raws.insert("rawZext64ToV128");
            m.shift(1);
            m.set(dst.to_loc(), 0);
            Ok((vec![format!("[.isaRaw rawZext64ToV128 [{vs}]]")], 1, false))
        }
        X86Instr::MovqToXmm {
            dst,
            src: RmOperand::Mem(addr),
        } if is_valid_sib_addr(addr) => {
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            used_raws.insert("rawZext64ToV128");
            chunks.push("[.load .w64 0, .isaRaw rawZext64ToV128 [0]]".to_string());
            let n = n_a + 2;
            m.shift(n);
            m.set(dst.to_loc(), 0);
            Ok((chunks, n, false))
        }
        X86Instr::MovqXmm {
            dst: XmmRm::Xmm(dst),
            src: XmmRm::Xmm(src),
        } => {
            let vs = req_xmm(m, *src)?;
            used_raws.insert("rawTruncV128To64");
            used_raws.insert("rawZext64ToV128");
            m.shift(2);
            m.set(dst.to_loc(), 0);
            Ok((
                vec![format!(
                    "[.isaRaw rawTruncV128To64 [{vs}], .isaRaw rawZext64ToV128 [0]]"
                )],
                2,
                false,
            ))
        }
        X86Instr::MovqXmm {
            dst: XmmRm::Xmm(dst),
            src: XmmRm::Mem(addr),
        } if is_valid_sib_addr(addr) => {
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            used_raws.insert("rawZext64ToV128");
            chunks.push("[.load .w64 0, .isaRaw rawZext64ToV128 [0]]".to_string());
            let n = n_a + 2;
            m.shift(n);
            m.set(dst.to_loc(), 0);
            Ok((chunks, n, false))
        }
        X86Instr::MovqXmm {
            dst: XmmRm::Mem(addr),
            src: XmmRm::Xmm(src),
        } if is_valid_sib_addr(addr) => {
            let vs = req_xmm(m, *src)?;
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            used_raws.insert("rawTruncV128To64");
            chunks.push(format!(
                "[.isaRaw rawTruncV128To64 [{}], .store .w64 1 0]",
                vs + n_a
            ));
            let n = n_a + 1;
            m.shift(n);
            Ok((chunks, n, false))
        }
        X86Instr::SseBitwise {
            op,
            dst,
            src: XmmRm::Xmm(src),
        } => {
            let (vd, vs) = (req_xmm(m, *dst)?, req_xmm(m, *src)?);
            let raw = sse_bit_raw_name(*op);
            used_raws.insert(raw);
            m.shift(1);
            m.set(dst.to_loc(), 0);
            Ok((vec![format!("[.isaRaw {raw} [{vd}, {vs}]]")], 1, false))
        }
        X86Instr::SseBitwise {
            op,
            dst,
            src: XmmRm::Mem(addr),
        } if is_valid_sib_addr(addr) => {
            let vd = req_xmm(m, *dst)?;
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            let raw = sse_bit_raw_name(*op);
            used_raws.insert(raw);
            chunks.push(format!(
                "[.pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0, .load .w128 4, .isaRaw {raw} [{}, 0]]",
                vd + n_a + 5
            ));
            let n = n_a + 6;
            m.shift(n);
            m.set(dst.to_loc(), 0);
            Ok((chunks, n, false))
        }
        X86Instr::SsePackedInt {
            op,
            dst,
            src: XmmRm::Xmm(src),
        } if sse_packed_raw_name(*op).is_some() => {
            if matches!(op, SsePackedIntOp::Pcmpeq(_)) && dst == src {
                m.shift(1);
                m.set(dst.to_loc(), 0);
                Ok((
                    vec!["[.pure (.const128 (~~~0#128)) []]".to_string()],
                    1,
                    false,
                ))
            } else {
                let (vd, vs) = (req_xmm(m, *dst)?, req_xmm(m, *src)?);
                let raw = sse_packed_raw_name(*op).unwrap();
                used_raws.insert(raw);
                m.shift(1);
                m.set(dst.to_loc(), 0);
                Ok((vec![format!("[.isaRaw {raw} [{vd}, {vs}]]")], 1, false))
            }
        }
        X86Instr::SsePackedInt {
            op,
            dst,
            src: XmmRm::Mem(addr),
        } if sse_packed_raw_name(*op).is_some() && is_valid_sib_addr(addr) => {
            let vd = req_xmm(m, *dst)?;
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            let raw = sse_packed_raw_name(*op).unwrap();
            used_raws.insert(raw);
            chunks.push(format!(
                "[.pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0, .load .w128 4, .isaRaw {raw} [{}, 0]]",
                vd + n_a + 5
            ));
            let n = n_a + 6;
            m.shift(n);
            m.set(dst.to_loc(), 0);
            Ok((chunks, n, false))
        }
        X86Instr::SseShuffle {
            op,
            dst,
            src: XmmRm::Xmm(src),
            imm,
        } => {
            let vs = req_xmm(m, *src)?;
            let raw = sse_shuffle_raw_name(*op);
            used_raws.insert(raw);
            m.shift(2);
            m.set(dst.to_loc(), 0);
            Ok((
                vec![format!(
                    "[.pure (.const .w8 {}) [], .isaRaw {raw} [{}, 0]]",
                    bv8_lean(*imm),
                    vs + 1
                )],
                2,
                false,
            ))
        }
        X86Instr::SseShuffle {
            op,
            dst,
            src: XmmRm::Mem(addr),
            imm,
        } if is_valid_sib_addr(addr) => {
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            let raw = sse_shuffle_raw_name(*op);
            used_raws.insert(raw);
            chunks.push(format!(
                "[.pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0, .load .w128 4, .pure (.const .w8 {}) [], .isaRaw {raw} [1, 0]]",
                bv8_lean(*imm)
            ));
            let n = n_a + 7;
            m.shift(n);
            m.set(dst.to_loc(), 0);
            Ok((chunks, n, false))
        }
        X86Instr::SseShiftImm { op, dst, imm } if sse_shift_raw_name(*op).is_some() => {
            let vd = req_xmm(m, *dst)?;
            let raw = sse_shift_raw_name(*op).unwrap();
            used_raws.insert(raw);
            m.shift(2);
            m.set(dst.to_loc(), 0);
            Ok((
                vec![format!(
                    "[.pure (.const .w64 {}) [], .isaRaw {raw} [{}, 0]]",
                    bv64_lean(*imm as u64),
                    vd + 1
                )],
                2,
                false,
            ))
        }
        X86Instr::Pmovmskb { dst, src } if *dst != Reg64::Rsp => {
            let vs = req_xmm(m, *src)?;
            used_raws.insert("rawSsePmovmskb");
            m.shift(1);
            m.set(dst.to_loc(), 0);
            Ok((vec![format!("[.isaRaw rawSsePmovmskb [{vs}]]")], 1, false))
        }
        X86Instr::Vzeroupper => {
            m.shift(1);
            for loc in X86Loc::ALL_YMM_HIS {
                m.set(loc, 0);
            }
            Ok((vec!["[.pure (.const128 0#128) []]".to_string()], 1, false))
        }
        X86Instr::VexMoveLoad {
            w,
            dst,
            src: XmmRm::Xmm(src),
            ..
        } => match w {
            VexWidth::W128 => {
                let vs = req_xmm(m, *src)?;
                m.shift(1);
                m.set(dst.to_loc(), vs + 1);
                m.set(dst.to_ymm_hi_loc(), 0);
                Ok((vec!["[.pure (.const128 0#128) []]".to_string()], 1, false))
            }
            VexWidth::W256 => {
                let v_lo = req_xmm(m, *src)?;
                let v_hi = m.lookup(src.to_ymm_hi_loc()).ok_or_else(|| {
                    anyhow!("0x{:x}: `vmovdqa/u` requires bound `ymmHi{}`", ins.off, src.0)
                })?;
                m.set(dst.to_loc(), v_lo);
                m.set(dst.to_ymm_hi_loc(), v_hi);
                Ok((Vec::new(), 0, false))
            }
        },
        X86Instr::VexMoveLoad {
            w,
            kind,
            dst,
            src: XmmRm::Mem(addr),
        } if is_valid_sib_addr(addr) => {
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            let (ops_str, n_extra, lo_idx, hi_idx) = match (w, kind.requires_align()) {
                (VexWidth::W128, false) => (
                    "[.load .w128 0, .pure (.const128 0#128) []]",
                    2u32,
                    1u32,
                    0u32,
                ),
                (VexWidth::W128, true) => (
                    "[.pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0, .load .w128 4, .pure (.const128 0#128) []]",
                    6,
                    1,
                    0,
                ),
                (VexWidth::W256, false) => (
                    "[.load .w128 0, .pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [2, 0], .load .w128 0]",
                    4,
                    3,
                    0,
                ),
                (VexWidth::W256, true) => (
                    "[.pure (.const .w64 31#64) [], .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0, .load .w128 4, .pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [6, 0], .load .w128 0]",
                    8,
                    3,
                    0,
                ),
            };
            chunks.push(ops_str.to_string());
            let n = n_a + n_extra;
            m.shift(n);
            m.set(dst.to_loc(), lo_idx);
            m.set(dst.to_ymm_hi_loc(), hi_idx);
            Ok((chunks, n, false))
        }
        X86Instr::VexMoveStore { w, kind, addr, src } if is_valid_sib_addr(addr) => {
            let v_lo = req_xmm(m, *src)?;
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            let n_extra = match (w, kind.requires_align()) {
                (VexWidth::W128, false) => {
                    chunks.push(format!("[.store .w128 0 {}]", v_lo + n_a));
                    0u32
                }
                (VexWidth::W128, true) => {
                    chunks.push(format!(
                        "[.pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0, .store .w128 4 {}]",
                        v_lo + n_a + 4
                    ));
                    4
                }
                (VexWidth::W256, false) => {
                    let v_hi = m.lookup(src.to_ymm_hi_loc()).ok_or_else(|| {
                        anyhow!("0x{:x}: `vmovdqu` store requires bound `ymmHi{}`", ins.off, src.0)
                    })?;
                    chunks.push(format!(
                        "[.store .w128 0 {}, .pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [1, 0], .store .w128 0 {}]",
                        v_lo + n_a,
                        v_hi + n_a + 2
                    ));
                    2
                }
                (VexWidth::W256, true) => {
                    let v_hi = m.lookup(src.to_ymm_hi_loc()).ok_or_else(|| {
                        anyhow!("0x{:x}: `vmovdqa` store requires bound `ymmHi{}`", ins.off, src.0)
                    })?;
                    chunks.push(format!(
                        "[.pure (.const .w64 31#64) [], .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0, .store .w128 4 {}, .pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [5, 0], .store .w128 0 {}]",
                        v_lo + n_a + 4,
                        v_hi + n_a + 6
                    ));
                    6
                }
            };
            let n = n_a + n_extra;
            m.shift(n);
            Ok((chunks, n, false))
        }
        X86Instr::VexBitwise {
            w,
            op,
            dst,
            src1,
            src2: XmmRm::Xmm(src2),
        } => {
            let is_zero = matches!(
                op,
                SseBitwiseOp::Pxor | SseBitwiseOp::Xorps | SseBitwiseOp::Xorpd
            ) && src1 == src2;
            if is_zero {
                m.shift(1);
                m.set(dst.to_loc(), 0);
                m.set(dst.to_ymm_hi_loc(), 0);
                Ok((vec!["[.pure (.const128 0#128) []]".to_string()], 1, false))
            } else {
                let raw = sse_bit_raw_name(*op);
                used_raws.insert(raw);
                let is_pxor = raw == "rawPxor";
                let (v1_lo, v2_lo) = (req_xmm(m, *src1)?, req_xmm(m, *src2)?);
                let chunk = match w {
                    VexWidth::W128 => {
                        format!("[.isaRaw {raw} [{v1_lo}, {v2_lo}], .pure (.const128 0#128) []]")
                    }
                    VexWidth::W256 => {
                        let v1_hi = m.lookup(src1.to_ymm_hi_loc()).ok_or_else(|| {
                            anyhow!("0x{:x}: VEX bitwise requires bound `ymmHi{}`", ins.off, src1.0)
                        })?;
                        let v2_hi = m.lookup(src2.to_ymm_hi_loc()).ok_or_else(|| {
                            anyhow!("0x{:x}: VEX bitwise requires bound `ymmHi{}`", ins.off, src2.0)
                        })?;
                        format!(
                            "[.isaRaw {raw} [{v1_lo}, {v2_lo}], .isaRaw {raw} [{}, {}]]",
                            v1_hi + 1,
                            v2_hi + 1
                        )
                    }
                };
                m.shift(2);
                m.set(dst.to_loc(), 1);
                m.set(dst.to_ymm_hi_loc(), 0);
                Ok((vec![chunk], 2, is_pxor))
            }
        }
        X86Instr::VexBitwise {
            w,
            op,
            dst,
            src1,
            src2: XmmRm::Mem(addr),
        } if is_valid_sib_addr(addr) => {
            let raw = sse_bit_raw_name(*op);
            used_raws.insert(raw);
            let is_pxor = raw == "rawPxor";
            let v1_lo = req_xmm(m, *src1)?;
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            let n_extra = match w {
                VexWidth::W128 => {
                    chunks.push(format!(
                        "[.load .w128 0, .isaRaw {raw} [{}, 0], .pure (.const128 0#128) []]",
                        v1_lo + n_a + 1
                    ));
                    3u32
                }
                VexWidth::W256 => {
                    let v1_hi = m.lookup(src1.to_ymm_hi_loc()).ok_or_else(|| {
                        anyhow!("0x{:x}: VEX bitwise requires bound `ymmHi{}`", ins.off, src1.0)
                    })?;
                    chunks.push(format!(
                        "[.load .w128 0, .pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [2, 0], .load .w128 0, .isaRaw {raw} [{}, 3], .isaRaw {raw} [{}, 1]]",
                        v1_lo + n_a + 4,
                        v1_hi + n_a + 5
                    ));
                    6
                }
            };
            let n = n_a + n_extra;
            m.shift(n);
            m.set(dst.to_loc(), 1);
            m.set(dst.to_ymm_hi_loc(), 0);
            Ok((chunks, n, is_pxor))
        }
        X86Instr::VexPackedInt {
            w,
            op,
            dst,
            src1,
            src2: XmmRm::Xmm(src2),
        } if sse_packed_raw_name(*op).is_some() => {
            let raw = sse_packed_raw_name(*op).unwrap();
            used_raws.insert(raw);
            let (v1_lo, v2_lo) = (req_xmm(m, *src1)?, req_xmm(m, *src2)?);
            let chunk = match w {
                VexWidth::W128 => {
                    format!("[.isaRaw {raw} [{v1_lo}, {v2_lo}], .pure (.const128 0#128) []]")
                }
                VexWidth::W256 => {
                    let v1_hi = m.lookup(src1.to_ymm_hi_loc()).ok_or_else(|| {
                        anyhow!("0x{:x}: VEX packed int requires bound `ymmHi{}`", ins.off, src1.0)
                    })?;
                    let v2_hi = m.lookup(src2.to_ymm_hi_loc()).ok_or_else(|| {
                        anyhow!("0x{:x}: VEX packed int requires bound `ymmHi{}`", ins.off, src2.0)
                    })?;
                    format!(
                        "[.isaRaw {raw} [{v1_lo}, {v2_lo}], .isaRaw {raw} [{}, {}]]",
                        v1_hi + 1,
                        v2_hi + 1
                    )
                }
            };
            m.shift(2);
            m.set(dst.to_loc(), 1);
            m.set(dst.to_ymm_hi_loc(), 0);
            Ok((vec![chunk], 2, false))
        }
        X86Instr::VexPackedInt {
            w,
            op,
            dst,
            src1,
            src2: XmmRm::Mem(addr),
        } if sse_packed_raw_name(*op).is_some() && is_valid_sib_addr(addr) => {
            let raw = sse_packed_raw_name(*op).unwrap();
            used_raws.insert(raw);
            let v1_lo = req_xmm(m, *src1)?;
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            let n_extra = match w {
                VexWidth::W128 => {
                    chunks.push(format!(
                        "[.load .w128 0, .isaRaw {raw} [{}, 0], .pure (.const128 0#128) []]",
                        v1_lo + n_a + 1
                    ));
                    3u32
                }
                VexWidth::W256 => {
                    let v1_hi = m.lookup(src1.to_ymm_hi_loc()).ok_or_else(|| {
                        anyhow!("0x{:x}: VEX packed int requires bound `ymmHi{}`", ins.off, src1.0)
                    })?;
                    chunks.push(format!(
                        "[.load .w128 0, .pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [2, 0], .load .w128 0, .isaRaw {raw} [{}, 3], .isaRaw {raw} [{}, 1]]",
                        v1_lo + n_a + 4,
                        v1_hi + n_a + 5
                    ));
                    6
                }
            };
            let n = n_a + n_extra;
            m.shift(n);
            m.set(dst.to_loc(), 1);
            m.set(dst.to_ymm_hi_loc(), 0);
            Ok((chunks, n, false))
        }
        X86Instr::VexShiftImm {
            w,
            op,
            dst,
            src,
            imm,
        } if sse_shift_raw_name(*op).is_some() => {
            let raw = sse_shift_raw_name(*op).unwrap();
            used_raws.insert(raw);
            let v_lo = req_xmm(m, *src)?;
            let chunk = match w {
                VexWidth::W128 => format!(
                    "[.pure (.const .w64 {}) [], .isaRaw {raw} [{}, 0], .pure (.const128 0#128) []]",
                    bv64_lean(*imm as u64),
                    v_lo + 1
                ),
                VexWidth::W256 => {
                    let v_hi = m.lookup(src.to_ymm_hi_loc()).ok_or_else(|| {
                        anyhow!("0x{:x}: VEX shift requires bound `ymmHi{}`", ins.off, src.0)
                    })?;
                    format!(
                        "[.pure (.const .w64 {}) [], .isaRaw {raw} [{}, 0], .isaRaw {raw} [{}, 1]]",
                        bv64_lean(*imm as u64),
                        v_lo + 1,
                        v_hi + 2
                    )
                }
            };
            m.shift(3);
            m.set(dst.to_loc(), 1);
            m.set(dst.to_ymm_hi_loc(), 0);
            Ok((vec![chunk], 3, false))
        }
        X86Instr::VexBlendImm {
            w,
            op,
            dst,
            src1,
            src2: XmmRm::Xmm(src2),
            imm,
        } => {
            let raw = vex_blend_raw_name(*op);
            used_raws.insert(raw);
            let (imm_lo, imm_hi) = match op {
                VexBlendImmOp::Vpblendw => (*imm as u64, *imm as u64),
                VexBlendImmOp::Vpblendd => ((*imm & 0x0F) as u64, ((*imm >> 4) & 0x0F) as u64),
            };
            let (v1_lo, v2_lo) = (req_xmm(m, *src1)?, req_xmm(m, *src2)?);
            let (chunk, n, lo_idx) = match w {
                VexWidth::W128 => (
                    format!(
                        "[.pure (.const .w64 {}) [], .isaRaw {raw} [{}, {}, 0], .pure (.const128 0#128) []]",
                        bv64_lean(imm_lo),
                        v1_lo + 1,
                        v2_lo + 1
                    ),
                    3u32,
                    1u32,
                ),
                VexWidth::W256 => {
                    let v1_hi = m.lookup(src1.to_ymm_hi_loc()).ok_or_else(|| {
                        anyhow!("0x{:x}: VEX blend requires bound `ymmHi{}`", ins.off, src1.0)
                    })?;
                    let v2_hi = m.lookup(src2.to_ymm_hi_loc()).ok_or_else(|| {
                        anyhow!("0x{:x}: VEX blend requires bound `ymmHi{}`", ins.off, src2.0)
                    })?;
                    (
                        format!(
                            "[.pure (.const .w64 {}) [], .isaRaw {raw} [{}, {}, 0], .pure (.const .w64 {}) [], .isaRaw {raw} [{}, {}, 0]]",
                            bv64_lean(imm_lo),
                            v1_lo + 1,
                            v2_lo + 1,
                            bv64_lean(imm_hi),
                            v1_hi + 3,
                            v2_hi + 3
                        ),
                        4,
                        2,
                    )
                }
            };
            m.shift(n);
            m.set(dst.to_loc(), lo_idx);
            m.set(dst.to_ymm_hi_loc(), 0);
            Ok((vec![chunk], n, false))
        }
        X86Instr::VexBlendImm {
            w,
            op,
            dst,
            src1,
            src2: XmmRm::Mem(addr),
            imm,
        } if is_valid_sib_addr(addr) => {
            let raw = vex_blend_raw_name(*op);
            used_raws.insert(raw);
            let (imm_lo, imm_hi) = match op {
                VexBlendImmOp::Vpblendw => (*imm as u64, *imm as u64),
                VexBlendImmOp::Vpblendd => ((*imm & 0x0F) as u64, ((*imm >> 4) & 0x0F) as u64),
            };
            let v1_lo = req_xmm(m, *src1)?;
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            let (n_extra, lo_idx) = match w {
                VexWidth::W128 => {
                    chunks.push(format!(
                        "[.load .w128 0, .pure (.const .w64 {}) [], .isaRaw {raw} [{}, 1, 0], .pure (.const128 0#128) []]",
                        bv64_lean(imm_lo),
                        v1_lo + n_a + 2
                    ));
                    (4u32, 1u32)
                }
                VexWidth::W256 => {
                    let v1_hi = m.lookup(src1.to_ymm_hi_loc()).ok_or_else(|| {
                        anyhow!("0x{:x}: VEX blend requires bound `ymmHi{}`", ins.off, src1.0)
                    })?;
                    chunks.push(format!(
                        "[.load .w128 0, .pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [2, 0], .load .w128 0, .pure (.const .w64 {}) [], .isaRaw {raw} [{}, 4, 0], .pure (.const .w64 {}) [], .isaRaw {raw} [{}, 3, 0]]",
                        bv64_lean(imm_lo),
                        v1_lo + n_a + 5,
                        bv64_lean(imm_hi),
                        v1_hi + n_a + 7
                    ));
                    (8, 2)
                }
            };
            let n = n_a + n_extra;
            m.shift(n);
            m.set(dst.to_loc(), lo_idx);
            m.set(dst.to_ymm_hi_loc(), 0);
            Ok((chunks, n, false))
        }
        X86Instr::VexBroadcast {
            w,
            op,
            dst,
            src: XmmRm::Xmm(src),
        } => {
            let raw = vex_broadcast_raw_name(*op);
            used_raws.insert("rawTruncV128To64");
            used_raws.insert(raw);
            let vs = req_xmm(m, *src)?;
            let (chunk, n, lo_idx, hi_idx) = match w {
                VexWidth::W128 => (
                    format!(
                        "[.isaRaw rawTruncV128To64 [{vs}], .isaRaw {raw} [0], .pure (.const128 0#128) []]"
                    ),
                    3u32,
                    1u32,
                    0u32,
                ),
                VexWidth::W256 => (
                    format!("[.isaRaw rawTruncV128To64 [{vs}], .isaRaw {raw} [0]]"),
                    2,
                    0,
                    0,
                ),
            };
            m.shift(n);
            m.set(dst.to_loc(), lo_idx);
            m.set(dst.to_ymm_hi_loc(), hi_idx);
            Ok((vec![chunk], n, false))
        }
        X86Instr::VexBroadcast {
            w,
            op,
            dst,
            src: XmmRm::Mem(addr),
        } if is_valid_sib_addr(addr) => {
            let raw = vex_broadcast_raw_name(*op);
            used_raws.insert(raw);
            let (mw, zext_w) = match op {
                VexBroadcastOp::Vpbroadcastb => (".w8", ".w8"),
                VexBroadcastOp::Vpbroadcastw => (".w16", ".w16"),
                VexBroadcastOp::Vpbroadcastd => (".w32", ".w32"),
            };
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            let (n_extra, lo_idx, hi_idx) = match w {
                VexWidth::W128 => {
                    chunks.push(format!(
                        "[.load {mw} 0, .pure (.zext {zext_w} .w64) [0], .isaRaw {raw} [0], .pure (.const128 0#128) []]"
                    ));
                    (4u32, 1u32, 0u32)
                }
                VexWidth::W256 => {
                    chunks.push(format!(
                        "[.load {mw} 0, .pure (.zext {zext_w} .w64) [0], .isaRaw {raw} [0]]"
                    ));
                    (3, 0, 0)
                }
            };
            let n = n_a + n_extra;
            m.shift(n);
            m.set(dst.to_loc(), lo_idx);
            m.set(dst.to_ymm_hi_loc(), hi_idx);
            Ok((chunks, n, false))
        }
        X86Instr::VexPerm {
            op,
            dst,
            src1,
            src2: XmmRm::Xmm(src2),
            imm,
        } => {
            let v2_lo = req_xmm(m, *src2)?;
            let v2_hi = m.lookup(src2.to_ymm_hi_loc()).ok_or_else(|| {
                anyhow!("0x{:x}: VEX perm requires bound `ymmHi{}`", ins.off, src2.0)
            })?;
            let (chunk, n) = match op {
                VexPermOp::Vpermd => {
                    used_raws.insert("rawAvxVpermd");
                    let v1_lo = req_xmm(m, *src1)?;
                    let v1_hi = m.lookup(src1.to_ymm_hi_loc()).ok_or_else(|| {
                        anyhow!("0x{:x}: `vpermd` requires bound `ymmHi{}`", ins.off, src1.0)
                    })?;
                    (
                        format!("[.isaRaw rawAvxVpermd [{v1_lo}, {v1_hi}, {v2_lo}, {v2_hi}]]"),
                        2u32,
                    )
                }
                VexPermOp::Vpermq => {
                    used_raws.insert("rawAvxVpermq");
                    (
                        format!(
                            "[.pure (.const .w64 {}) [], .isaRaw rawAvxVpermq [{}, {}, 0]]",
                            bv64_lean(*imm as u64),
                            v2_lo + 1,
                            v2_hi + 1
                        ),
                        3,
                    )
                }
            };
            m.shift(n);
            m.set(dst.to_loc(), 1);
            m.set(dst.to_ymm_hi_loc(), 0);
            Ok((vec![chunk], n, false))
        }
        X86Instr::VexPerm {
            op,
            dst,
            src1,
            src2: XmmRm::Mem(addr),
            imm,
        } if is_valid_sib_addr(addr) => {
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            let n_extra = match op {
                VexPermOp::Vpermd => {
                    used_raws.insert("rawAvxVpermd");
                    let v1_lo = req_xmm(m, *src1)?;
                    let v1_hi = m.lookup(src1.to_ymm_hi_loc()).ok_or_else(|| {
                        anyhow!("0x{:x}: `vpermd` requires bound `ymmHi{}`", ins.off, src1.0)
                    })?;
                    chunks.push(format!(
                        "[.load .w128 0, .pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [2, 0], .load .w128 0, .isaRaw rawAvxVpermd [{}, {}, 3, 0]]",
                        v1_lo + n_a + 4,
                        v1_hi + n_a + 4
                    ));
                    6u32
                }
                VexPermOp::Vpermq => {
                    used_raws.insert("rawAvxVpermq");
                    chunks.push(format!(
                        "[.load .w128 0, .pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [2, 0], .load .w128 0, .pure (.const .w64 {}) [], .isaRaw rawAvxVpermq [4, 1, 0]]",
                        bv64_lean(*imm as u64)
                    ));
                    7
                }
            };
            let n = n_a + n_extra;
            m.shift(n);
            m.set(dst.to_loc(), 1);
            m.set(dst.to_ymm_hi_loc(), 0);
            Ok((chunks, n, false))
        }
        X86Instr::VexTest {
            w,
            dst,
            src: XmmRm::Xmm(src),
        } => {
            used_raws.insert("rawAvxVptest256");
            let (va_lo, vb_lo) = (req_xmm(m, *dst)?, req_xmm(m, *src)?);
            let (chunk, n) = match w {
                VexWidth::W128 => (
                    format!(
                        "[.pure (.const128 0#128) [], .isaRaw rawAvxVptest256 [{}, 0, {}, 0], .pure (.constBool false) []]",
                        va_lo + 1,
                        vb_lo + 1
                    ),
                    4u32,
                ),
                VexWidth::W256 => {
                    let va_hi = m.lookup(dst.to_ymm_hi_loc()).ok_or_else(|| {
                        anyhow!("0x{:x}: `vptest` requires bound `ymmHi{}`", ins.off, dst.0)
                    })?;
                    let vb_hi = m.lookup(src.to_ymm_hi_loc()).ok_or_else(|| {
                        anyhow!("0x{:x}: `vptest` requires bound `ymmHi{}`", ins.off, src.0)
                    })?;
                    (
                        format!(
                            "[.isaRaw rawAvxVptest256 [{va_lo}, {va_hi}, {vb_lo}, {vb_hi}], .pure (.constBool false) []]"
                        ),
                        3,
                    )
                }
            };
            m.shift(n);
            m.set_many(&[
                (X86Loc::Zf, 2),
                (X86Loc::Cf, 1),
                (X86Loc::Pf, 0),
                (X86Loc::Af, 0),
                (X86Loc::Sf, 0),
                (X86Loc::Of, 0),
            ]);
            Ok((vec![chunk], n, false))
        }
        X86Instr::VexTest {
            w,
            dst,
            src: XmmRm::Mem(addr),
        } if is_valid_sib_addr(addr) => {
            used_raws.insert("rawAvxVptest256");
            let va_lo = req_xmm(m, *dst)?;
            let (mut chunks, n_a) = emit_mem_addr_ops(m, rsp_alloca_off, addr, ins.off)?;
            let n_extra = match w {
                VexWidth::W128 => {
                    chunks.push(format!(
                        "[.load .w128 0, .pure (.const128 0#128) [], .isaRaw rawAvxVptest256 [{}, 0, 1, 0], .pure (.constBool false) []]",
                        va_lo + n_a + 2
                    ));
                    5u32
                }
                VexWidth::W256 => {
                    let va_hi = m.lookup(dst.to_ymm_hi_loc()).ok_or_else(|| {
                        anyhow!("0x{:x}: `vptest` requires bound `ymmHi{}`", ins.off, dst.0)
                    })?;
                    chunks.push(format!(
                        "[.load .w128 0, .pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [2, 0], .load .w128 0, .isaRaw rawAvxVptest256 [{}, {}, 3, 0], .pure (.constBool false) []]",
                        va_lo + n_a + 4,
                        va_hi + n_a + 4
                    ));
                    7
                }
            };
            let n = n_a + n_extra;
            m.shift(n);
            m.set_many(&[
                (X86Loc::Zf, 2),
                (X86Loc::Cf, 1),
                (X86Loc::Pf, 0),
                (X86Loc::Af, 0),
                (X86Loc::Sf, 0),
                (X86Loc::Of, 0),
            ]);
            Ok((chunks, n, false))
        }
        other => bail!(
            "0x{:x}: instruction `{other:?}` is not supported by `ProofLib.X86.Lowering.Cert.stepNormalInsn?`",
            ins.off
        ),
    }
}

/// Lift an [`X86AtomInput`] via [`lift_x86_v4_with_frontend`] and synthesize a complete,
/// kernel-checkable [`BuiltX86AtomCert`] targeting `ProofLib.X86.Lowering.Cert`.
pub fn build_x86_atom_cert(
    input: &X86AtomInput,
    cfg: &X86CertEmitConfig,
) -> Result<BuiltX86AtomCert> {
    if input.bytes.is_empty() {
        bail!("atom `{}` has empty bytes", input.ident);
    }

    // 1. Pre-scan switch jump tables and decode `MachCFG` via `X86Frontend`.
    let vdec_relocs: Vec<RelocInfo> = input.relocs.iter().map(X86AtomReloc::to_vdec_reloc).collect();
    let mut jump_tables: BTreeMap<u64, X86SwitchTable> = BTreeMap::new();
    if !input.switch_tables.is_empty()
        && let Ok(raw_insns) = decode_x86_stream(&input.bytes)
    {
        for ins in &raw_insns {
            if let Some((_, idx_reg, arms)) =
                detect_switch_site(ins, &input.relocs, &input.switch_tables)
            {
                jump_tables.insert(
                    ins.off,
                    X86SwitchTable {
                        idx_loc: idx_reg.to_loc(),
                        arms,
                    },
                );
            }
        }
    }
    let frontend = X86Frontend::with_jump_tables(jump_tables);
    let cc_registry = CallConvRegistry::default();
    let raw_mach_cfg_owned = frontend
        .decode_cfg_with_cc(
            &input.debug_name,
            &input.bytes,
            0,
            &vdec_relocs,
            &cc_registry,
        )
        .with_context(|| format!("x86-64 CFG decoding failed for `{}`", input.ident))?;

    let raw_mach_cfg = &raw_mach_cfg_owned;
    let raw_off_to_blk: BTreeMap<u64, BlockId> = raw_mach_cfg
        .blocks
        .iter()
        .map(|b| (b.start_off, b.id))
        .collect();

    // 2. Compute per-block entry `X86FrameState`, prune unreachable alignment-padding blocks,
    //    and detect optional local stack `alloca` (including leaf red-zone frames).
    let (raw_blk_frames, raw_frame_size) = compute_block_frames(
        raw_mach_cfg,
        &input.relocs,
        &input.switch_tables,
        &raw_off_to_blk,
    )
    .with_context(|| format!("frame analysis failed for `{}`", input.ident))?;
    let (pruned_cfg, blk_frames, off_to_blk) =
        prune_unreachable_blocks(raw_mach_cfg, raw_blk_frames);
    let mach_cfg = &pruned_cfg;
    let (alloca_size, frame_size) = detect_alloca_size(
        mach_cfg,
        &input.relocs,
        &input.switch_tables,
        &blk_frames,
        raw_frame_size,
    );
    let has_alloca = alloca_size > 0;

    // 3. Compute valid minimal `blkParamLocs` and per-callsite `X86CertCc`.
    let (blk_param_locs, callee_ccs) = compute_block_params_and_callee_ccs(
        mach_cfg,
        &input.relocs,
        &input.switch_tables,
        &blk_frames,
        &off_to_blk,
        cfg.entry_cc,
        &cfg.callee_cc_overrides,
        has_alloca,
    )
    .with_context(|| format!("liveness/parameter analysis failed for `{}`", input.ident))?;

    // 4. Lower every block symbolically, 1-to-1 with `Cert.lean.checkInsnStream`.
    // Key on `(target, eff_addend, is_tail_alloca)` so that in `tailAlloca` functions
    // a tail-call site (`is_tail = true`, which consumes `midAllocaRes`) receives a
    // distinct `SymId` from any non-tail call site to the same target.
    let mut sym_table: BTreeMap<(X86TargetRef, i64, bool), SymId> = BTreeMap::new();
    let mut next_sym_id: SymId = 1; // Reserve 0 for the current function in `MidProg`.
    let mut intern_sym = |target: &X86TargetRef, eff_addend: i64, is_tail_alloca: bool| -> SymId {
        let key = (target.clone(), eff_addend, is_tail_alloca);
        if let Some(&id) = sym_table.get(&key) {
            return id;
        }
        let id = next_sym_id;
        next_sym_id += 1;
        sym_table.insert(key, id);
        id
    };

    let mut callees: Vec<X86CalleeSiteCert> = Vec::new();
    let mut data_refs: Vec<X86DataRefSiteCert> = Vec::new();
    let mut switch_sites: Vec<X86SwitchSiteCert> = Vec::new();
    let mut has_call_ind = false;
    let mut blocks: Vec<CertL1Block> = Vec::with_capacity(mach_cfg.blocks.len());
    let mut uses_raw_pxor = false;
    let mut used_raw_ids: BTreeSet<&'static str> = BTreeSet::new();
    let mut req_cpu = X86CpuReq::Baseline;

    for (bi, mb) in mach_cfg.blocks.iter().enumerate() {
        let p_locs = &blk_param_locs[bi];
        let mut fs = blk_frames[bi].clone();
        let mut m = SymLocs::mk_block_entry(p_locs, &fs);
        let mut depth: u32 = p_locs.len() as u32;
        let mut op_chunks: Vec<String> = Vec::new();
        let mut op_count: usize = 0;
        let mut term_lean: Option<String> = None;

        let gather_edge_args = |m: &SymLocs, depth: u32, tgt: BlockId| -> Result<Vec<VarId>> {
            let tgt_locs = &blk_param_locs[tgt as usize];
            let mut args = Vec::with_capacity(tgt_locs.len());
            for &loc in tgt_locs {
                let v = m.lookup(loc).ok_or_else(|| {
                    anyhow!(
                        "block {bi} (0x{:x}): location `{loc:?}` required by successor block {tgt} is unbound",
                        mb.start_off
                    )
                })?;
                if v >= depth {
                    bail!(
                        "block {bi} (0x{:x}): location `{loc:?}` maps to ghost-tail var {v} >= depth {depth} on edge to block {tgt}",
                        mb.start_off
                    );
                }
                args.push(v);
            }
            Ok(args)
        };

        if is_trap_block(mb) {
            term_lean = Some(".unreachable".to_string());
        } else {
        for (ii, ins) in mb.insns.iter().enumerate() {
            let is_last = ii + 1 == mb.insns.len();
            let next_off = ins.next_off();

            // 1. Relocated callee site (`call rel32`, `call [rip+disp32]@GOTPCREL`, tail `jmp rel32`)
            //    or non-relocated local/self `call rel32` targeting offset 0 of this atom.
            let callee_site_opt: Option<(u64, X86TargetRef, i64, bool, bool)> =
                if let Some((r, is_tail, is_got)) = detect_callee_reloc(ins, &input.relocs) {
                    Some((r.offset, r.target.clone(), r.addend, is_tail, is_got))
                } else if detect_local_self_call(ins, &input.relocs).is_some() {
                    let self_id_expr = match &input.atom_expr {
                        Some(expr) => format!("{expr}.id"),
                        None => format!("{}Atom.id", input.ident),
                    };
                    Some((
                        ins.off + 1,
                        X86TargetRef::Atom {
                            id_expr: self_id_expr,
                            sec_off: 0,
                        },
                        -4,
                        false,
                        false,
                    ))
                } else {
                    None
                };
            if let Some((reloc_off, target, addend, is_tail, is_got)) = callee_site_opt {
                if is_tail && is_got {
                    bail!("0x{:x}: GOT indirect tail call is not supported by Cert.lean", ins.off);
                }
                let callee_cc = callee_ccs.get(&ins.off).copied().unwrap_or(cfg.entry_cc);
                let eff_addend = addend.wrapping_add((next_off as i64) - (reloc_off as i64));
                let sym_id = intern_sym(&target, eff_addend, has_alloca && is_tail);

                let arg_locs = callee_cc.arg_locs();
                let site_desc = format!(
                    "0x{:x}: callee `{}` ({})",
                    ins.off,
                    target.display_name(),
                    callee_cc.lean_id_name()
                );
                materialize_undef_locs(
                    &mut m,
                    &mut depth,
                    &fs,
                    &arg_locs,
                    &mut op_chunks,
                    &mut op_count,
                    &site_desc,
                )?;
                let mut arg_vars = Vec::with_capacity(arg_locs.len());
                for loc in &arg_locs {
                    let v = m.lookup(*loc).ok_or_else(|| {
                        anyhow!("{site_desc} requires bound arg `{loc:?}`")
                    })?;
                    if v >= depth {
                        bail!("{site_desc} arg `{loc:?}` maps to ghost-tail var {v} >= depth {depth}");
                    }
                    arg_vars.push(v);
                }

                callees.push(X86CalleeSiteCert {
                    insn_off: ins.off,
                    reloc_off,
                    next_off,
                    target: target.clone(),
                    addend,
                    sym_id,
                    cc: callee_cc,
                    is_tail,
                    is_got,
                });

                if is_tail {
                    if !is_last {
                        bail!("0x{:x}: tail call is not the final instruction in block {bi}", ins.off);
                    }
                    if !fs.is_empty() {
                        bail!(
                            "0x{:x}: tail call requires empty stack frame, got {:?}",
                            ins.off,
                            fs
                        );
                    }
                    if callee_cc.ret_locs() != cfg.entry_cc.ret_locs() {
                        bail!(
                            "0x{:x}: tail call return locs {:?} do not match entry {:?}",
                            ins.off,
                            callee_cc.ret_locs(),
                            cfg.entry_cc.ret_locs()
                        );
                    }
                    term_lean = Some(format!(
                        ".tailCall {sym_id} {} {}",
                        callee_cc.lean_id_name(),
                        render_var_list(&arg_vars)
                    ));
                    break;
                } else {
                    if fs.total_off() % 16 != 8 {
                        bail!(
                            "0x{:x}: non-tail `call {}` requires 16-byte stack alignment (fs.totalOff % 16 == 8), got totalOff={}",
                            ins.off,
                            target.display_name(),
                            fs.total_off()
                        );
                    }
                    op_chunks.push(format!(
                        "[.call {sym_id} {} {}]",
                        callee_cc.lean_id_name(),
                        render_var_list(&arg_vars)
                    ));
                    op_count += 1;

                    let ret_locs = callee_cc.ret_locs();
                    let n_ret = ret_locs.len() as u32;
                    let mut m_post = SymLocs {
                        map: BTreeMap::new(),
                        depth: depth + n_ret,
                    };
                    m_post.set(X86Loc::Rsp, depth + n_ret);
                    m_post.set(X86Loc::Df, depth + n_ret + 1);
                    for (reg, slot) in [
                        (Reg64::Rbx, 2u32),
                        (Reg64::Rbp, 3),
                        (Reg64::R12, 4),
                        (Reg64::R13, 5),
                        (Reg64::R14, 6),
                        (Reg64::R15, 7),
                    ] {
                        if fs.pushed.contains(&reg) {
                            if let Some(v) = m.lookup(reg.to_loc())
                                && v < depth
                            {
                                m_post.set(reg.to_loc(), v + n_ret);
                            }
                        } else {
                            m_post.set(reg.to_loc(), depth + n_ret + slot);
                        }
                    }
                    for (ri, &rl) in ret_locs.iter().enumerate() {
                        m_post.set(rl, n_ret - 1 - (ri as u32));
                    }
                    m = m_post;
                    depth += n_ret;
                    continue;
                }
            }

            // 2. Relocated data-ref site (`pc32Lea`, GOT `mov`, `abs32MovImm`, `abs32sDisp`,
            //    `pc32Load`, `pc32DispExt`/`abs32sDispExt`, `abs32sMovMemImm`)
            if let Some(dref) = detect_data_ref_reloc(ins, &input.relocs) {
                match dref {
                    DetectedDataRef::Pc32Lea {
                        reloc: r,
                        dst,
                        is_got,
                    } => {
                        let eff_addend = if is_got {
                            0
                        } else {
                            r.addend
                                .wrapping_add((next_off as i64) - (r.offset as i64))
                        };
                        let sym_id = intern_sym(&r.target, eff_addend, false);
                        data_refs.push(X86DataRefSiteCert {
                            insn_off: ins.off,
                            reloc_off: r.offset,
                            next_off,
                            target: r.target.clone(),
                            addend: r.addend,
                            sym_id,
                            is_got,
                            kind: X86DataRefKind::Pc32Lea,
                        });
                        op_chunks.push(format!("[.pure (.symAddr {sym_id} 0) []]"));
                        op_count += 1;
                        m.shift(1);
                        m.set(dst.to_loc(), 0);
                        depth += 1;
                        continue;
                    }
                    DetectedDataRef::Abs32MovImm { reloc: r, dst } => {
                        let eff_addend = r.addend;
                        let sym_id = intern_sym(&r.target, eff_addend, false);
                        data_refs.push(X86DataRefSiteCert {
                            insn_off: ins.off,
                            reloc_off: r.offset,
                            next_off,
                            target: r.target.clone(),
                            addend: r.addend,
                            sym_id,
                            is_got: false,
                            kind: X86DataRefKind::Abs32MovImm,
                        });
                        op_chunks.push(format!("[.pure (.symAddr {sym_id} 0) []]"));
                        op_count += 1;
                        m.shift(1);
                        m.set(dst.to_loc(), 0);
                        depth += 1;
                        continue;
                    }
                    DetectedDataRef::Disp32Mem {
                        reloc: r,
                        kind,
                        info,
                    } => {
                        let eff_addend = match kind {
                            X86DataRefKind::Pc32Load => r
                                .addend
                                .wrapping_add((next_off as i64) - (r.offset as i64)),
                            _ => r.addend,
                        };
                        let sym_id = intern_sym(&r.target, eff_addend, false);
                        data_refs.push(X86DataRefSiteCert {
                            insn_off: ins.off,
                            reloc_off: r.offset,
                            next_off,
                            target: r.target.clone(),
                            addend: r.addend,
                            sym_id,
                            is_got: false,
                            kind,
                        });
                        let rsp_alloca_off = if has_alloca && m.lookup(X86Loc::Rsp) == Some(depth) {
                            Some((frame_size - fs.total_off()) as i64)
                        } else {
                            None
                        };
                        let (chunks, n_push) =
                            emit_reloc_disp32_ops(&mut m, rsp_alloca_off, sym_id, info, ins.off)?;
                        op_chunks.extend(chunks);
                        op_count += n_push as usize;
                        depth += n_push;
                        continue;
                    }
                    DetectedDataRef::Disp32Ext {
                        reloc: r,
                        kind,
                        info,
                    } => {
                        let eff_addend = match kind {
                            X86DataRefKind::Pc32DispExt => r
                                .addend
                                .wrapping_add((next_off as i64) - (r.offset as i64)),
                            _ => r.addend,
                        };
                        let sym_id = intern_sym(&r.target, eff_addend, false);
                        data_refs.push(X86DataRefSiteCert {
                            insn_off: ins.off,
                            reloc_off: r.offset,
                            next_off,
                            target: r.target.clone(),
                            addend: r.addend,
                            sym_id,
                            is_got: false,
                            kind,
                        });
                        let rsp_alloca_off = if has_alloca && m.lookup(X86Loc::Rsp) == Some(depth) {
                            Some((frame_size - fs.total_off()) as i64)
                        } else {
                            None
                        };
                        let (chunks, n_push) = emit_reloc_disp32_ext_ops(
                            &mut m,
                            rsp_alloca_off,
                            sym_id,
                            info,
                            ins.off,
                            &mut used_raw_ids,
                        )?;
                        req_cpu = req_cpu.join(disp32_ext_req_cpu(info.op));
                        op_chunks.extend(chunks);
                        op_count += n_push as usize;
                        depth += n_push;
                        continue;
                    }
                    DetectedDataRef::Abs32sMovMemImm { reloc: r, sz, addr } => {
                        let eff_addend = r.addend;
                        let sym_id = intern_sym(&r.target, eff_addend, false);
                        data_refs.push(X86DataRefSiteCert {
                            insn_off: ins.off,
                            reloc_off: r.offset,
                            next_off,
                            target: r.target.clone(),
                            addend: r.addend,
                            sym_id,
                            is_got: false,
                            kind: X86DataRefKind::Abs32sMovMemImm,
                        });
                        let rsp_alloca_off = if has_alloca && m.lookup(X86Loc::Rsp) == Some(depth) {
                            Some((frame_size - fs.total_off()) as i64)
                        } else {
                            None
                        };
                        let (chunks, n_push) = emit_abs32s_mov_mem_imm_ops(
                            &mut m,
                            rsp_alloca_off,
                            sym_id,
                            sz,
                            &addr,
                            ins.off,
                        )?;
                        op_chunks.extend(chunks);
                        op_count += n_push as usize;
                        depth += n_push;
                        continue;
                    }
                    DetectedDataRef::CallIndMem {
                        reloc: r,
                        kind,
                        base,
                        index,
                        is_rip_rel,
                    } => {
                        has_call_ind = true;
                        if fs.total_off() % 16 != 8 {
                            bail!(
                                "0x{:x}: relocated indirect `call` requires 16-byte stack alignment (fs.totalOff % 16 == 8), got totalOff={}",
                                ins.off,
                                fs.total_off()
                            );
                        }
                        let eff_addend = if is_rip_rel {
                            r.addend
                                .wrapping_add((next_off as i64) - (r.offset as i64))
                        } else {
                            r.addend
                        };
                        let sym_id = intern_sym(&r.target, eff_addend, false);
                        data_refs.push(X86DataRefSiteCert {
                            insn_off: ins.off,
                            reloc_off: r.offset,
                            next_off,
                            target: r.target.clone(),
                            addend: r.addend,
                            sym_id,
                            is_got: false,
                            kind,
                        });
                        let rsp_alloca_off = if has_alloca && m.lookup(X86Loc::Rsp) == Some(depth) {
                            Some((frame_size - fs.total_off()) as i64)
                        } else {
                            None
                        };
                        let (mut a_chunks, n_a) = if is_rip_rel {
                            (vec![format!("[.pure (.symAddr {sym_id} 0) []]")], 1u32)
                        } else {
                            emit_mem_addr_sym_ops(
                                &m,
                                rsp_alloca_off,
                                sym_id,
                                base,
                                index,
                                ins.off,
                            )?
                        };
                        a_chunks.push("[.load .w64 0]".to_string());
                        let n_load = n_a + 1;
                        op_chunks.extend(a_chunks);
                        op_count += n_load as usize;
                        m.shift(n_load);
                        depth += n_load;
                        let depth1 = depth;
                        let callee_cc = callee_ccs.get(&ins.off).copied().unwrap_or(cfg.entry_cc);
                        let arg_locs = callee_cc.arg_locs();
                        let site_desc = format!(
                            "0x{:x}: relocated indirect call ({})",
                            ins.off,
                            callee_cc.lean_id_name()
                        );
                        materialize_undef_locs(
                            &mut m,
                            &mut depth,
                            &fs,
                            &arg_locs,
                            &mut op_chunks,
                            &mut op_count,
                            &site_desc,
                        )?;
                        let v_tgt = depth - depth1;
                        let mut arg_vars = Vec::with_capacity(arg_locs.len());
                        for loc in &arg_locs {
                            let v = m.lookup(*loc).ok_or_else(|| {
                                anyhow!("{site_desc} requires bound arg `{loc:?}`")
                            })?;
                            if v >= depth {
                                bail!(
                                    "{site_desc} arg `{loc:?}` maps to ghost-tail var {v} >= depth {depth}"
                                );
                            }
                            arg_vars.push(v);
                        }
                        op_chunks.push(format!(
                            "[.callInd {v_tgt} {} {}]",
                            callee_cc.lean_id_name(),
                            render_var_list(&arg_vars)
                        ));
                        op_count += 1;

                        let ret_locs = callee_cc.ret_locs();
                        let n_ret = ret_locs.len() as u32;
                        let mut m_post = SymLocs {
                            map: BTreeMap::new(),
                            depth: depth + n_ret,
                        };
                        m_post.set(X86Loc::Rsp, depth + n_ret);
                        m_post.set(X86Loc::Df, depth + n_ret + 1);
                        for (reg, slot) in [
                            (Reg64::Rbx, 2u32),
                            (Reg64::Rbp, 3),
                            (Reg64::R12, 4),
                            (Reg64::R13, 5),
                            (Reg64::R14, 6),
                            (Reg64::R15, 7),
                        ] {
                            if fs.pushed.contains(&reg) {
                                if let Some(v) = m.lookup(reg.to_loc())
                                    && v < depth
                                {
                                    m_post.set(reg.to_loc(), v + n_ret);
                                }
                            } else {
                                m_post.set(reg.to_loc(), depth + n_ret + slot);
                            }
                        }
                        for (ri, &rl) in ret_locs.iter().enumerate() {
                            m_post.set(rl, n_ret - 1 - (ri as u32));
                        }
                        m = m_post;
                        depth += n_ret;
                        continue;
                    }
                }
            }

            // 2b. Relocated switch jump table (`jmp qword [idx*8 + tbl_sym]`)
            if let Some((r, idx_reg, arm_offs)) =
                detect_switch_site(ins, &input.relocs, &input.switch_tables)
            {
                if !is_last {
                    bail!(
                        "0x{:x}: switch jump table is not the final instruction in block {bi}",
                        ins.off
                    );
                }
                let mut arm_blks = Vec::with_capacity(arm_offs.len());
                let mut arm_locs = Vec::new();
                for &arm_off in &arm_offs {
                    let tgt_blk = *off_to_blk.get(&arm_off).ok_or_else(|| {
                        anyhow!(
                            "0x{:x}: switch arm offset 0x{arm_off:x} has no target block",
                            ins.off
                        )
                    })?;
                    arm_blks.push(tgt_blk);
                    arm_locs.extend_from_slice(&blk_param_locs[tgt_blk as usize]);
                }
                let site_desc = format!("0x{:x}: switch jump table", ins.off);
                materialize_undef_locs(
                    &mut m,
                    &mut depth,
                    &fs,
                    &arm_locs,
                    &mut op_chunks,
                    &mut op_count,
                    &site_desc,
                )?;
                let v_idx = m.lookup(idx_reg.to_loc()).ok_or_else(|| {
                    anyhow!(
                        "0x{:x}: switch index `{idx_reg:?}` is not bound in symbolic state",
                        ins.off
                    )
                })?;
                if v_idx >= depth {
                    bail!(
                        "0x{:x}: switch index `{idx_reg:?}` maps to ghost-tail var {v_idx} >= depth {depth}",
                        ins.off
                    );
                }
                let mut arm_strs = Vec::with_capacity(arm_blks.len());
                for tgt_blk in arm_blks {
                    let tgt_args = gather_edge_args(&m, depth, tgt_blk)?;
                    arm_strs.push(format!("({tgt_blk}, {})", render_var_list(&tgt_args)));
                }
                switch_sites.push(X86SwitchSiteCert {
                    insn_off: ins.off,
                    reloc_off: r.offset,
                    next_off,
                    target: r.target.clone(),
                    addend: r.addend,
                    arm_offs,
                });
                term_lean = Some(format!(".switch {v_idx} [{}] none", arm_strs.join(", ")));
                break;
            }

            // Reject any instruction overlapping an unhandled relocation rather than emitting
            // a certificate whose `checkInsnSlice` would fail in the Lean kernel.
            if let Some(r) = input.relocs.iter().find(|r| {
                reloc_span_start_in_bytes(&input.bytes, r) < next_off && ins.off < reloc_span_end(r)
            }) {
                bail!(
                    "0x{:x}: instruction {:?} overlaps unhandled {:?} relocation at 0x{:x} ({})",
                    ins.off,
                    ins.instr,
                    r.kind,
                    r.offset,
                    r.target.display_name()
                );
            }

            // 3. Prologue / epilogue / indirect call / control flow / standard instructions
            match &ins.instr {
                X86Instr::Push {
                    sz: OpSize::Q64,
                    src: Operand::Rm(RmOperand::Reg64(r)),
                } => {
                    if fs.frame_bytes == 0
                        && let Some(slot) = callee_saved_idx(*r)
                        && !fs.pushed.contains(r)
                    {
                        if m.lookup(r.to_loc()) != Some(depth + 2 + slot as u32) {
                            bail!(
                                "0x{:x}: `push {:?}` expects unmodified callee-saved value in ghost tail",
                                ins.off,
                                r
                            );
                        }
                        fs.pushed.insert(0, *r);
                        m.kill_var(depth);
                        m.kill(r.to_loc());
                        m.set(X86Loc::Rsp, depth);
                    } else if !has_alloca && fs.frame_bytes == 0 && callee_saved_idx(*r).is_none() {
                        fs.frame_bytes = 8;
                        m.kill_var(depth);
                        m.set(X86Loc::Rsp, depth);
                    } else if has_alloca && fs.frame_bytes + 8 <= alloca_size {
                        let slot_off = (alloca_size - fs.frame_bytes - 8) as i64;
                        match m.lookup(r.to_loc()) {
                            Some(v_r) if v_r < depth => {
                                op_chunks.push(format!(
                                    "[.pure (.allocaAddr 0 {}) [], .store .w64 0 {}]",
                                    render_int_lit(slot_off),
                                    v_r + 1
                                ));
                                op_count += 2;
                                fs.frame_bytes += 8;
                                m.kill_var(depth);
                                m.shift(1);
                                m.set(X86Loc::Rsp, depth + 1);
                                depth += 1;
                            }
                            _ => {
                                op_chunks.push(format!(
                                    "[.undef (.int .w64), .pure (.allocaAddr 0 {}) [], .store .w64 0 1]",
                                    render_int_lit(slot_off),
                                ));
                                op_count += 3;
                                fs.frame_bytes += 8;
                                m.kill_var(depth);
                                m.shift(2);
                                m.set(X86Loc::Rsp, depth + 2);
                                depth += 2;
                            }
                        }
                    } else {
                        bail!(
                            "0x{:x}: unsupported `push {:?}` with frame_bytes={} has_alloca={has_alloca}",
                            ins.off,
                            r,
                            fs.frame_bytes
                        );
                    }
                }
                X86Instr::Pop {
                    sz: OpSize::Q64,
                    dst: RmOperand::Reg64(r),
                } => {
                    if let Some(slot) = callee_saved_idx(*r) {
                        fs.pushed.remove(0);
                        m.kill_var(depth);
                        m.set(r.to_loc(), depth + 2 + slot as u32);
                        m.set(X86Loc::Rsp, depth);
                    } else if !has_alloca && fs.frame_bytes == 8 && *r != Reg64::Rsp {
                        fs.frame_bytes = 0;
                        m.kill_var(depth);
                        m.kill(r.to_loc());
                        m.set(X86Loc::Rsp, depth);
                    } else if has_alloca && fs.frame_bytes >= 8 && *r != Reg64::Rsp {
                        let slot_off = (alloca_size - fs.frame_bytes) as i64;
                        op_chunks.push(format!(
                            "[.pure (.allocaAddr 0 {}) [], .load .w64 0]",
                            render_int_lit(slot_off)
                        ));
                        op_count += 2;
                        fs.frame_bytes -= 8;
                        m.kill_var(depth);
                        m.shift(2);
                        m.set(r.to_loc(), 0);
                        m.set(X86Loc::Rsp, depth + 2);
                        depth += 2;
                    } else {
                        bail!("0x{:x}: unsupported `pop {:?}`", ins.off, r);
                    }
                }
                X86Instr::Alu {
                    op: AluOp::Sub,
                    sz: OpSize::Q64,
                    dst: RmOperand::Reg64(Reg64::Rsp),
                    src: Operand::Imm(imm),
                } => {
                    fs.frame_bytes += *imm as usize;
                    m.kill_var(depth);
                    for fl in X86Loc::ARITH_FLAGS {
                        m.kill(fl);
                    }
                    m.set(X86Loc::Rsp, depth);
                }
                X86Instr::Alu {
                    op: AluOp::Add,
                    sz: OpSize::Q64,
                    dst: RmOperand::Reg64(Reg64::Rsp),
                    src: Operand::Imm(imm),
                } => {
                    let dec = *imm as usize;
                    fs.frame_bytes = fs.frame_bytes.checked_sub(dec).ok_or_else(|| {
                        anyhow!(
                            "0x{:x}: `add rsp, {dec}` underflows frame_bytes={}",
                            ins.off,
                            fs.frame_bytes
                        )
                    })?;
                    m.kill_var(depth);
                    for fl in X86Loc::ARITH_FLAGS {
                        m.kill(fl);
                    }
                    m.set(X86Loc::Rsp, depth);
                }
                X86Instr::CallInd { target } => {
                    has_call_ind = true;
                    if fs.total_off() % 16 != 8 {
                        bail!(
                            "0x{:x}: indirect `call` requires 16-byte stack alignment (fs.totalOff % 16 == 8), got totalOff={}",
                            ins.off,
                            fs.total_off()
                        );
                    }
                    let callee_cc = callee_ccs.get(&ins.off).copied().unwrap_or(cfg.entry_cc);
                    let arg_locs = callee_cc.arg_locs();
                    let site_desc = format!(
                        "0x{:x}: indirect call ({})",
                        ins.off,
                        callee_cc.lean_id_name()
                    );
                    let v_tgt: VarId = match target {
                        RmOperand::Reg64(r) => {
                            if *r == Reg64::Rsp {
                                bail!("0x{:x}: indirect `call rsp` is not supported", ins.off);
                            }
                            materialize_undef_locs(
                                &mut m,
                                &mut depth,
                                &fs,
                                &arg_locs,
                                &mut op_chunks,
                                &mut op_count,
                                &site_desc,
                            )?;
                            let v = m.lookup(r.to_loc()).ok_or_else(|| {
                                anyhow!("{site_desc} target `{r:?}` is unbound")
                            })?;
                            if v >= depth {
                                bail!(
                                    "{site_desc} target `{r:?}` maps to ghost-tail var {v} >= depth {depth}"
                                );
                            }
                            v
                        }
                        RmOperand::Mem(addr) => {
                            let rsp_alloca_off =
                                if has_alloca && m.lookup(X86Loc::Rsp) == Some(depth) {
                                    Some((frame_size - fs.total_off()) as i64)
                                } else {
                                    None
                                };
                            let (mut a_chunks, n_a) =
                                emit_mem_addr_ops(&m, rsp_alloca_off, addr, ins.off)?;
                            a_chunks.push("[.load .w64 0]".to_string());
                            let n_load = n_a + 1;
                            op_chunks.extend(a_chunks);
                            op_count += n_load as usize;
                            m.shift(n_load);
                            depth += n_load;
                            let depth1 = depth;
                            materialize_undef_locs(
                                &mut m,
                                &mut depth,
                                &fs,
                                &arg_locs,
                                &mut op_chunks,
                                &mut op_count,
                                &site_desc,
                            )?;
                            depth - depth1
                        }
                        RmOperand::Reg8(_) => {
                            bail!("0x{:x}: invalid 8-bit indirect call", ins.off)
                        }
                    };
                    let mut arg_vars = Vec::with_capacity(arg_locs.len());
                    for loc in &arg_locs {
                        let v = m.lookup(*loc).ok_or_else(|| {
                            anyhow!("{site_desc} requires bound arg `{loc:?}`")
                        })?;
                        if v >= depth {
                            bail!(
                                "{site_desc} arg `{loc:?}` maps to ghost-tail var {v} >= depth {depth}"
                            );
                        }
                        arg_vars.push(v);
                    }
                    op_chunks.push(format!(
                        "[.callInd {v_tgt} {} {}]",
                        callee_cc.lean_id_name(),
                        render_var_list(&arg_vars)
                    ));
                    op_count += 1;

                    let ret_locs = callee_cc.ret_locs();
                    let n_ret = ret_locs.len() as u32;
                    let mut m_post = SymLocs {
                        map: BTreeMap::new(),
                        depth: depth + n_ret,
                    };
                    m_post.set(X86Loc::Rsp, depth + n_ret);
                    m_post.set(X86Loc::Df, depth + n_ret + 1);
                    for (reg, slot) in [
                        (Reg64::Rbx, 2u32),
                        (Reg64::Rbp, 3),
                        (Reg64::R12, 4),
                        (Reg64::R13, 5),
                        (Reg64::R14, 6),
                        (Reg64::R15, 7),
                    ] {
                        if fs.pushed.contains(&reg) {
                            if let Some(v) = m.lookup(reg.to_loc())
                                && v < depth
                            {
                                m_post.set(reg.to_loc(), v + n_ret);
                            }
                        } else {
                            m_post.set(reg.to_loc(), depth + n_ret + slot);
                        }
                    }
                    for (ri, &rl) in ret_locs.iter().enumerate() {
                        m_post.set(rl, n_ret - 1 - (ri as u32));
                    }
                    m = m_post;
                    depth += n_ret;
                }
                X86Instr::Ret { imm16: 0 } => {
                    if !is_last {
                        bail!("0x{:x}: `ret` is not the final instruction in block {bi}", ins.off);
                    }
                    if !fs.is_empty() {
                        bail!("0x{:x}: `ret` requires empty stack frame, got {:?}", ins.off, fs);
                    }
                    let ret_locs = cfg.entry_cc.ret_locs();
                    let site_desc = format!("0x{:x}: `ret`", ins.off);
                    materialize_undef_locs(
                        &mut m,
                        &mut depth,
                        &fs,
                        &ret_locs,
                        &mut op_chunks,
                        &mut op_count,
                        &site_desc,
                    )?;
                    let mut ret_vars = Vec::with_capacity(ret_locs.len());
                    for loc in &ret_locs {
                        let v = m.lookup(*loc).ok_or_else(|| {
                            anyhow!("{site_desc} requires bound return location `{loc:?}`")
                        })?;
                        if v >= depth {
                            bail!(
                                "{site_desc} return location `{loc:?}` maps to ghost-tail var {v} >= depth {depth}"
                            );
                        }
                        ret_vars.push(v);
                    }
                    term_lean = Some(format!(".ret {}", render_var_list(&ret_vars)));
                    break;
                }
                X86Instr::JmpRel { disp } => {
                    if !is_last {
                        bail!("0x{:x}: `jmp` is not the final instruction in block {bi}", ins.off);
                    }
                    let tgt_off = (next_off as i64).wrapping_add(*disp) as u64;
                    let tgt_blk = *off_to_blk.get(&tgt_off).ok_or_else(|| {
                        anyhow!("0x{:x}: unresolved `jmp` target 0x{tgt_off:x}", ins.off)
                    })?;
                    let site_desc = format!("0x{:x}: `jmp` to block {tgt_blk}", ins.off);
                    materialize_undef_locs(
                        &mut m,
                        &mut depth,
                        &fs,
                        &blk_param_locs[tgt_blk as usize],
                        &mut op_chunks,
                        &mut op_count,
                        &site_desc,
                    )?;
                    let tgt_args = gather_edge_args(&m, depth, tgt_blk)?;
                    term_lean = Some(format!(".br {tgt_blk} {}", render_var_list(&tgt_args)));
                    break;
                }
                X86Instr::JccRel { cc, disp } => {
                    if !is_last {
                        bail!("0x{:x}: `jcc` is not the final instruction in block {bi}", ins.off);
                    }
                    let (cond_ops, cn, cvar) = cond_code_eval(*cc, &m)?;
                    if !cond_ops.is_empty() {
                        op_chunks.push(format!("[{}]", cond_ops.join(", ")));
                        op_count += cond_ops.len();
                    }
                    m.shift(cn);
                    depth += cn;

                    let then_off = (next_off as i64).wrapping_add(*disp) as u64;
                    let then_blk = *off_to_blk.get(&then_off).ok_or_else(|| {
                        anyhow!("0x{:x}: unresolved `jcc` target 0x{then_off:x}", ins.off)
                    })?;
                    let else_blk = *off_to_blk.get(&next_off).ok_or_else(|| {
                        anyhow!("0x{:x}: unresolved `jcc` fallthrough 0x{next_off:x}", ins.off)
                    })?;
                    let depth_before_undef = depth;
                    let mut edge_locs = blk_param_locs[then_blk as usize].clone();
                    edge_locs.extend_from_slice(&blk_param_locs[else_blk as usize]);
                    let site_desc =
                        format!("0x{:x}: `jcc` to blocks {then_blk}/{else_blk}", ins.off);
                    materialize_undef_locs(
                        &mut m,
                        &mut depth,
                        &fs,
                        &edge_locs,
                        &mut op_chunks,
                        &mut op_count,
                        &site_desc,
                    )?;
                    let cvar_shifted = cvar + (depth - depth_before_undef);
                    let then_args = gather_edge_args(&m, depth, then_blk)?;
                    let else_args = gather_edge_args(&m, depth, else_blk)?;
                    term_lean = Some(format!(
                        ".condBr {cvar_shifted} {then_blk} {} {else_blk} {}",
                        render_var_list(&then_args),
                        render_var_list(&else_args)
                    ));
                    break;
                }
                _ => {
                    let rsp_alloca_off = if has_alloca && m.lookup(X86Loc::Rsp) == Some(depth) {
                        Some((frame_size - fs.total_off()) as i64)
                    } else {
                        None
                    };
                    let (chunks, n_push, pxor) =
                        lower_normal_insn(ins, &mut m, rsp_alloca_off, &mut used_raw_ids)?;
                    req_cpu = req_cpu.join(instr_req_cpu(ins));
                    if pxor {
                        uses_raw_pxor = true;
                        used_raw_ids.insert("rawPxor");
                    }
                    op_chunks.extend(chunks);
                    op_count += n_push as usize;
                    depth += n_push;
                }
            }
        }
        }

        let term = if let Some(t) = term_lean {
            t
        } else if let Some(last) = mb.insns.last() {
            let fallthrough = last.next_off();
            if let Some(&tgt_blk) = off_to_blk.get(&fallthrough) {
                let site_desc =
                    format!("block {bi} (0x{:x}): fallthrough to block {tgt_blk}", mb.start_off);
                materialize_undef_locs(
                    &mut m,
                    &mut depth,
                    &fs,
                    &blk_param_locs[tgt_blk as usize],
                    &mut op_chunks,
                    &mut op_count,
                    &site_desc,
                )?;
                let tgt_args = gather_edge_args(&m, depth, tgt_blk)?;
                format!(".br {tgt_blk} {}", render_var_list(&tgt_args))
            } else if detect_callee_reloc(last, &input.relocs)
                .is_some_and(|(_, is_tail, _)| !is_tail)
                || detect_local_self_call(last, &input.relocs).is_some()
                || matches!(last.instr, X86Instr::CallInd { .. })
            {
                // Noreturn call at function end (`fallthrough` past end of bytes).
                ".unreachable".to_string()
            } else {
                bail!(
                    "block {bi} (0x{:x}): fallthrough 0x{fallthrough:x} has no target block",
                    mb.start_off
                );
            }
        } else {
            ".unreachable".to_string()
        };

        blocks.push(CertL1Block {
            id: mb.id,
            addr: mb.start_off,
            insns_bytes: mb.insns.iter().map(|d| d.bytes.clone()).collect(),
            static_pcs: mb.static_pcs.clone(),
            param_locs: p_locs.clone(),
            frame: blk_frames[bi].clone(),
            op_chunks,
            op_count,
            term_lean: term,
        });
    }

    let has_non_tail_call = callees.iter().any(|c| !c.is_tail);
    let tail_alloca = has_alloca && callees.iter().any(|c| c.is_tail);
    let min_stack_need = if has_non_tail_call || has_call_ind {
        frame_size + 8
    } else {
        frame_size
    };
    let stack_need = cfg
        .stack_need_override
        .unwrap_or(min_stack_need)
        .max(min_stack_need);

    Ok(BuiltX86AtomCert {
        input: input.clone(),
        entry: mach_cfg.entry,
        cc: cfg.entry_cc,
        blocks,
        callees,
        data_refs,
        switch_sites,
        has_call_ind,
        tail_alloca,
        frame_size,
        alloca_size,
        stack_need,
        uses_raw_pxor,
        used_raw_ids,
        req_cpu,
    })
}

// ============================================================================
// Lean 4 Module Emitter (`ProofLib.X86.Lowering.Cert`)
// ============================================================================

/// Multi-file sharded certificate output (`<Stem>/Defs.lean`, `<Stem>/S0..S<k-1>.lean`, and
/// top-level barrel `<Stem>.lean`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct X86ShardedCertBundle {
    /// `<Stem>/Defs.lean` — data definitions (`*Atom`, `*MachCfg`, `*L1Fn`, `*L2Hints`, `*L2Fn`, `*Cert`).
    pub defs: String,
    /// `<Stem>/S0.lean` .. `<Stem>/S<k-1>.lean` — independent per-shard `decide +kernel` modules.
    pub shards: Vec<String>,
    /// `<Stem>.lean` — top-level barrel combining header + all shard theorems into `*LowerCert`.
    pub top: String,
}

fn cert_leak_mode_label(mode: X86CertLeakMode) -> &'static str {
    match mode {
        X86CertLeakMode::Erased => "`.erased`",
        X86CertLeakMode::Traced => "`.traced`",
        X86CertLeakMode::Both => "`∀ lm : LeakModel` (`.erased` and `.traced`)",
    }
}

fn cert_rec_depth_line(certs: &[BuiltX86AtomCert]) -> String {
    let max_blocks = certs.iter().map(|c| c.blocks.len()).max().unwrap_or(0);
    let max_ops = certs
        .iter()
        .flat_map(|c| c.blocks.iter().map(|b| b.op_count))
        .max()
        .unwrap_or(0);
    let max_total_ops = certs
        .iter()
        .map(|c| c.blocks.iter().map(|b| b.op_count).sum())
        .max()
        .unwrap_or(0);
    auto_max_rec_depth_for_fn_ops(max_blocks, max_ops, max_total_ops)
}

/// Chunk size for splitting large block lists (`MachCfg.blocks`, `L1Fn.blocks`, `blkParamLocs`,
/// `blkFrames`) into helper `@[expose] public def`s so huge functions (300+ blocks) never hit
/// Lean's elaborator or LCNF code-generator recursion depth limits on deep `List.cons` spines.
const BLOCK_LIST_CHUNK_SIZE: usize = 32;
const BLOCK_LIST_CHUNK_THRESHOLD: usize = 64;

fn balanced_append_expr(names: &[String]) -> String {
    match names.len() {
        0 => "[]".to_string(),
        1 => names[0].clone(),
        n => {
            let mid = n / 2;
            format!(
                "({} ++ {})",
                balanced_append_expr(&names[..mid]),
                balanced_append_expr(&names[mid..])
            )
        }
    }
}

/// Zero-unfolding balanced slice-merge helper emitted in modules that compose sharded slices
/// over large (or chunked) `MachCfg`/`L1Fn` block lists.
const X86_SLICE_MERGE_HELPER: &str = "\
private theorem x86Slice_merge {α β : Type _} {R : α × Nat → β → Prop}
    {xs : List α} {ys : List β} {s a b : Nat}
    (ha : s + a ≤ xs.length)
    (h1 : ListForall2 R (((xs.drop s).take a).zipIdx s) ((ys.drop s).take a))
    (h2 : ListForall2 R (((xs.drop (s + a)).take b).zipIdx (s + a)) ((ys.drop (s + a)).take b)) :
    ListForall2 R (((xs.drop s).take (a + b)).zipIdx s) ((ys.drop s).take (a + b)) := by
  have hk : s + ((xs.drop s).take a).length = s + a := by
    simp only [List.length_take, List.length_drop]; omega
  have h := ListForall2.append_zipIdx (s + a) h1 h2 hk
  have hx : (xs.drop s).take a ++ (xs.drop (s + a)).take b = (xs.drop s).take (a + b) := by
    have hd : xs.drop (s + a) = (xs.drop s).drop a := by rw [List.drop_drop, Nat.add_comm]
    rw [hd, ← List.take_add]
  have hy : (ys.drop s).take a ++ (ys.drop (s + a)).take b = (ys.drop s).take (a + b) := by
    have hd : ys.drop (s + a) = (ys.drop s).drop a := by rw [List.drop_drop, Nat.add_comm]
    rw [hd, ← List.take_add]
  rwa [hx, hy] at h
";

fn fold_x86_slice_merge(items: &[(usize, usize, String)]) -> (usize, usize, String) {
    match items.len() {
        0 => unreachable!("fold_x86_slice_merge requires at least one shard"),
        1 => items[0].clone(),
        n => {
            let mid = n / 2;
            let (s_l, c_l, expr_l) = fold_x86_slice_merge(&items[..mid]);
            let (_s_r, c_r, expr_r) = fold_x86_slice_merge(&items[mid..]);
            (
                s_l,
                c_l + c_r,
                format!(
                    "(x86Slice_merge (s := {s_l}) (a := {c_l}) (b := {c_r}) (by rw [hMLen]; decide) {expr_l} {expr_r})"
                ),
            )
        }
    }
}

fn compute_cert_shards(cert: &BuiltX86AtomCert, requested_shards: usize) -> Vec<Vec<usize>> {
    if requested_shards <= 1 || cert.blocks.len() <= 1 {
        return Vec::new();
    }
    let weights: Vec<usize> = cert
        .blocks
        .iter()
        .map(|b| b.op_count.max(1) + b.insns_bytes.len())
        .collect();
    partition_blocks_balanced(&weights, requested_shards)
}

/// Emit one clean, hygienic Lean 4.35 `module` file containing placement-generic `X86AtomCert`
/// definitions, kernel-checked `decide +kernel` validity theorems (monolithic or sharded), and
/// `X86LowerCert` bridge theorems for all `certs`.
pub fn emit_x86_atom_certs_lean(
    certs: &[BuiltX86AtomCert],
    cfg: &X86CertEmitConfig,
) -> String {
    let mut s = String::new();
    let _ = writeln!(s, "{APACHE_LEAN_HEADER}\nmodule\n");
    let _ = writeln!(s, "public import ProofLib.X86.Lowering.Cert");
    if let Some(atoms_mod) = cfg.atoms_module.as_deref().filter(|m| !m.is_empty()) {
        let _ = writeln!(s, "public import {atoms_mod}");
    }

    let lm_label = cert_leak_mode_label(cfg.leak_mode);
    let names = certs
        .iter()
        .map(|c| format!("`{}`", c.input.debug_name))
        .collect::<Vec<_>>()
        .join(", ");
    let _ = writeln!(
        s,
        "\n/-!\n# Placement-Generic x86-64 Lowering Certificates (`{}`)\n\
         \n\
         Auto-generated deterministically by `x86-decompile --emit-certs`.\n\
         - **Target**: `ProofLib.X86.Lowering.Cert` (`X86AtomCert` → `X86LowerCert`).\n\
         - **Functions**: {names}.\n\
         - **LeakModel**: {lm_label}.\n\
         -/\n",
        cfg.module_name
    );

    let _ = writeln!(s, "set_option autoImplicit false");
    let rec_line = cert_rec_depth_line(certs);
    if !rec_line.is_empty() {
        let _ = write!(s, "{rec_line}");
    }

    let _ = writeln!(s, "\nnamespace {}\n", cfg.module_name);
    let _ = writeln!(
        s,
        "open _root_.X86.ObjLink (CodeAtom RelocSite TargetRef LinkPlacement)"
    );
    let _ = writeln!(
        s,
        "open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Core.V5"
    );
    let _ = writeln!(s, "open ProofLib.X86.V4 ProofLib.X86.Program ProofLib.X86.Lowering\n");

    let needs_slice_merge = certs
        .iter()
        .any(|c| cfg.shards > 1 && c.blocks.len() > BLOCK_LIST_CHUNK_THRESHOLD);
    if needs_slice_merge {
        let _ = writeln!(s, "{X86_SLICE_MERGE_HELPER}");
    }

    for cert in certs {
        emit_single_cert(&mut s, cert, cfg);
    }

    let _ = writeln!(s, "end {}", cfg.module_name);
    s
}

/// Emit a multi-file sharded Lean 4.35 certificate bundle (`<Stem>/Defs.lean`,
/// `<Stem>/S0..S<k-1>.lean`, and top-level barrel `<Stem>.lean`) with the same public API
/// (`*Cert`, `*L1Fn`, `*L2Fn`, `*MachCfg`, `*L2Hints`, `*Cert_header_ok`, `*LowerCert`) as
/// single-file mode so huge functions elaborate in parallel with bounded per-shard RSS.
pub fn emit_x86_atom_certs_lean_sharded(
    certs: &[BuiltX86AtomCert],
    cfg: &X86CertEmitConfig,
) -> X86ShardedCertBundle {
    let lm_label = cert_leak_mode_label(cfg.leak_mode);
    let names = certs
        .iter()
        .map(|c| format!("`{}`", c.input.debug_name))
        .collect::<Vec<_>>()
        .join(", ");
    let rec_line = cert_rec_depth_line(certs);

    let per_cert_shards: Vec<Vec<Vec<usize>>> = certs
        .iter()
        .map(|c| compute_cert_shards(c, cfg.shards))
        .collect();
    let max_shards = per_cert_shards.iter().map(Vec::len).max().unwrap_or(0);
    let shard_mod_prefix = if cfg.shard_dir_sibling {
        format!("{}Shards", cfg.module_name)
    } else {
        cfg.module_name.clone()
    };

    // 1. `<Stem>/Defs.lean` or `<Stem>Shards/Defs.lean` (`<shard_mod_prefix>.Defs`)
    let mut defs = String::new();
    let _ = writeln!(defs, "{APACHE_LEAN_HEADER}\nmodule\n");
    let _ = writeln!(defs, "public import ProofLib.X86.Lowering.Cert");
    if let Some(atoms_mod) = cfg.atoms_module.as_deref().filter(|m| !m.is_empty()) {
        let _ = writeln!(defs, "public import {atoms_mod}");
    }
    let _ = writeln!(
        defs,
        "\n/-!\n# Placement-Generic x86-64 Lowering Certificate Definitions (`{shard_mod_prefix}.Defs`)\n\
         \n\
         Auto-generated deterministically by `x86-decompile --emit-certs --shard-dir`.\n\
         - **Target**: `ProofLib.X86.Lowering.Cert` (`X86AtomCert` definitions).\n\
         - **Functions**: {names}.\n\
         - **LeakModel**: {lm_label}.\n\
         -/\n",
    );
    let _ = writeln!(defs, "set_option autoImplicit false");
    if !rec_line.is_empty() {
        let _ = write!(defs, "{rec_line}");
    }
    let _ = writeln!(defs, "\nnamespace {}\n", cfg.module_name);
    let _ = writeln!(
        defs,
        "open _root_.X86.ObjLink (CodeAtom RelocSite TargetRef LinkPlacement)"
    );
    let _ = writeln!(
        defs,
        "open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Core.V5"
    );
    let _ = writeln!(defs, "open ProofLib.X86.V4 ProofLib.X86.Program ProofLib.X86.Lowering\n");
    for cert in certs {
        let _ = writeln!(defs, "/-! ## `{}` (`{}`) -/\n", cert.input.debug_name, cert.input.ident);
        emit_cert_defs(&mut defs, cert, cfg);
    }
    let _ = writeln!(defs, "end {}", cfg.module_name);

    // 2. `S0.lean` .. `S<max_shards-1>.lean` (`<shard_mod_prefix>.S<i>`)
    let mut shard_files = Vec::with_capacity(max_shards);
    for si in 0..max_shards {
        let mut sh = String::new();
        let _ = writeln!(sh, "{APACHE_LEAN_HEADER}\nmodule\n");
        let _ = writeln!(sh, "public import ProofLib.X86.Lowering.Cert");
        let _ = writeln!(sh, "public import {shard_mod_prefix}.Defs");
        let _ = writeln!(
            sh,
            "\n/-!\n# Placement-Generic x86-64 Lowering Certificate Shard {si} (`{shard_mod_prefix}.S{si}`)\n\
             \n\
             Auto-generated deterministically by `x86-decompile --emit-certs --shard-dir`.\n\
             - **Functions**: {names}.\n\
             - **LeakModel**: {lm_label}.\n\
             -/\n",
        );
        let _ = writeln!(sh, "set_option autoImplicit false");
        if !rec_line.is_empty() {
            let _ = write!(sh, "{rec_line}");
        }
        let _ = writeln!(sh, "\nnamespace {}\n", cfg.module_name);
        let _ = writeln!(sh, "open ProofLib.V4 ProofLib.X86.Lowering\n");
        for (cert, shards) in certs.iter().zip(&per_cert_shards) {
            if let Some(shard_blks) = shards.get(si) {
                emit_cert_shard_theorem(&mut sh, cert, cfg, si, shard_blks);
            }
        }
        let _ = writeln!(sh, "end {}", cfg.module_name);
        shard_files.push(sh);
    }

    // 3. `<Stem>.lean` (`<Mod>`) — top-level barrel module
    let mut top = String::new();
    let _ = writeln!(top, "{APACHE_LEAN_HEADER}\nmodule\n");
    let _ = writeln!(top, "public import ProofLib.X86.Lowering.Cert");
    let _ = writeln!(top, "public import {shard_mod_prefix}.Defs");
    for si in 0..max_shards {
        let _ = writeln!(top, "import {shard_mod_prefix}.S{si}");
    }
    let _ = writeln!(
        top,
        "\n/-!\n# Placement-Generic x86-64 Lowering Certificates (`{}`)\n\
         \n\
         Auto-generated deterministically by `x86-decompile --emit-certs --shard-dir`.\n\
         - **Target**: `ProofLib.X86.Lowering.Cert` (`X86AtomCert` → `X86LowerCert`).\n\
         - **Functions**: {names}.\n\
         - **Shards**: {max_shards} parallel module(s) (`{shard_mod_prefix}.S0`..`S{}`).\n\
         - **LeakModel**: {lm_label}.\n\
         -/\n",
        cfg.module_name,
        max_shards.saturating_sub(1),
    );
    let _ = writeln!(top, "set_option autoImplicit false");
    if !rec_line.is_empty() {
        let _ = write!(top, "{rec_line}");
    }
    let _ = writeln!(top, "\nnamespace {}\n", cfg.module_name);
    let _ = writeln!(
        top,
        "open _root_.X86.ObjLink (CodeAtom RelocSite TargetRef LinkPlacement)"
    );
    let _ = writeln!(
        top,
        "open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Core.V5"
    );
    let _ = writeln!(top, "open ProofLib.X86.V4 ProofLib.X86.Program ProofLib.X86.Lowering\n");
    if max_shards > 0 {
        let _ = writeln!(top, "{X86_SLICE_MERGE_HELPER}");
    }
    for (cert, shards) in certs.iter().zip(&per_cert_shards) {
        let _ = writeln!(top, "/-! ## `{}` (`{}`) -/\n", cert.input.debug_name, cert.input.ident);
        emit_cert_theorems(&mut top, cert, cfg, shards, false, max_shards > 0);
    }
    let _ = writeln!(top, "end {}", cfg.module_name);

    X86ShardedCertBundle {
        defs,
        shards: shard_files,
        top,
    }
}

fn emit_single_cert(s: &mut String, cert: &BuiltX86AtomCert, cfg: &X86CertEmitConfig) {
    let ident = &cert.input.ident;
    let _ = writeln!(s, "/-! ## `{}` (`{ident}`) -/\n", cert.input.debug_name);
    emit_cert_defs(s, cert, cfg);
    let shards = compute_cert_shards(cert, cfg.shards);
    let use_slice_merge = !shards.is_empty() && cert.blocks.len() > BLOCK_LIST_CHUNK_THRESHOLD;
    emit_cert_theorems(s, cert, cfg, &shards, true, use_slice_merge);
}

fn emit_cert_defs(s: &mut String, cert: &BuiltX86AtomCert, cfg: &X86CertEmitConfig) {
    let ident = &cert.input.ident;
    let atoms_ns = cfg
        .atoms_ns
        .as_deref()
        .or(cert.input.atoms_ns.as_deref());

    // 1. Optional inline `CodeAtom` when input came from `--elf` without `--atoms-lean`.
    let atom_expr = if let Some(expr) = &cert.input.atom_expr {
        expr.clone()
    } else {
        let _ = writeln!(s, "@[expose] public def {ident}Atom : CodeAtom where");
        let _ = writeln!(
            s,
            "  id := ⟨{}, {}⟩",
            lean_string_lit(&cert.input.unit_name),
            cert.input.atom_idx
        );
        let _ = writeln!(s, "  debugName := {}", lean_string_lit(&cert.input.debug_name));
        let _ = writeln!(s, "  align := {}", cert.input.align);
        let _ = writeln!(s, "  bytes := {}", render_byte_list_inline(&cert.input.bytes));
        if cert.input.relocs.is_empty() {
            let _ = writeln!(s, "  relocs := []\n");
        } else {
            let _ = writeln!(s, "  relocs :=");
            for (i, r) in cert.input.relocs.iter().enumerate() {
                let prefix = if i == 0 { "    [ " } else { "    , " };
                let suffix = if i + 1 == cert.input.relocs.len() {
                    " ]"
                } else {
                    ""
                };
                let _ = writeln!(
                    s,
                    "{prefix}{{ offset := {}, kind := {}, target := {}, addend := {} }}{suffix}",
                    r.offset,
                    r.kind.lean_ctor(),
                    r.target.to_lean(atoms_ns),
                    render_int_lit(r.addend)
                );
            }
            s.push('\n');
        }
        format!("{ident}Atom")
    };

    let chunk_blocks = cert.blocks.len() > BLOCK_LIST_CHUNK_THRESHOLD;

    // 2. `MachCFG (List (BitVec 8))`
    let emit_mach_blocks = |out: &mut String, blks: &[CertL1Block]| {
        for (bi, b) in blks.iter().enumerate() {
            let prefix = if bi == 0 { "    [ " } else { "    , " };
            let insns_str = b
                .insns_bytes
                .iter()
                .map(|bs| render_byte_list_inline(bs))
                .collect::<Vec<_>>()
                .join(", ");
            let pcs_str = b
                .static_pcs
                .iter()
                .map(|&pc| bv64_lean(pc))
                .collect::<Vec<_>>()
                .join(", ");
            let close = if bi + 1 == blks.len() { " ]" } else { "" };
            let _ = writeln!(out, "{prefix}{{ addr := {}", bv64_lean(b.addr));
            let _ = writeln!(out, "        insns := [{insns_str}]");
            let _ = writeln!(out, "        staticPcs := [{pcs_str}] }}{close}");
        }
    };
    if !chunk_blocks {
        let _ = writeln!(
            s,
            "@[expose] public def {ident}MachCfg : MachCFG (List (BitVec 8)) where"
        );
        let _ = writeln!(s, "  entry := {}", cert.entry);
        let _ = writeln!(s, "  blocks :=");
        emit_mach_blocks(s, &cert.blocks);
        s.push('\n');
    } else {
        let mut chunk_names = Vec::new();
        for (ci, chunk) in cert.blocks.chunks(BLOCK_LIST_CHUNK_SIZE).enumerate() {
            let cname = format!("{ident}MachBlocks_{ci}");
            let _ = writeln!(
                s,
                "@[expose] public def {cname} : List (MachBlock (List (BitVec 8))) :="
            );
            emit_mach_blocks(s, chunk);
            s.push('\n');
            chunk_names.push(cname);
        }
        let _ = writeln!(
            s,
            "@[expose] public def {ident}MachCfg : MachCFG (List (BitVec 8)) where"
        );
        let _ = writeln!(s, "  entry := {}", cert.entry);
        let _ = writeln!(s, "  blocks := {}\n", balanced_append_expr(&chunk_names));
    }

    // 3. `L1Fn : V4Fn`
    let emit_l1_blocks = |out: &mut String, blks: &[CertL1Block]| {
        for (bi, b) in blks.iter().enumerate() {
            let prefix = if bi == 0 { "    [ " } else { "    , " };
            let params_str = b
                .param_locs
                .iter()
                .map(|l| ty_lean(l.ty()))
                .collect::<Vec<_>>()
                .join(", ");
            let ops_str = if b.op_chunks.is_empty() {
                "[]".to_string()
            } else {
                b.op_chunks.join(" ++ ")
            };
            let close = if bi + 1 == blks.len() { " ]" } else { "" };
            let _ = writeln!(out, "{prefix}{{ params := [{params_str}]");
            let _ = writeln!(out, "        ops := {ops_str}");
            let _ = writeln!(out, "        term := {} }}{close}", b.term_lean);
        }
    };
    if !chunk_blocks {
        let _ = writeln!(s, "@[expose] public def {ident}L1Fn : V4Fn where");
        let _ = writeln!(s, "  cc := {}", cert.cc.lean_id_name());
        if cert.alloca_size > 0 {
            let _ = writeln!(s, "  allocas := [{{ size := {}, align := 8 }}]", cert.alloca_size);
        }
        let _ = writeln!(s, "  entry := {}", cert.entry);
        let _ = writeln!(s, "  blocks :=");
        emit_l1_blocks(s, &cert.blocks);
        s.push('\n');
    } else {
        let mut chunk_names = Vec::new();
        for (ci, chunk) in cert.blocks.chunks(BLOCK_LIST_CHUNK_SIZE).enumerate() {
            let cname = format!("{ident}L1Blocks_{ci}");
            let _ = writeln!(s, "@[expose] public def {cname} : List V4Block :=");
            emit_l1_blocks(s, chunk);
            s.push('\n');
            chunk_names.push(cname);
        }
        let _ = writeln!(s, "@[expose] public def {ident}L1Fn : V4Fn where");
        let _ = writeln!(s, "  cc := {}", cert.cc.lean_id_name());
        if cert.alloca_size > 0 {
            let _ = writeln!(s, "  allocas := [{{ size := {}, align := 8 }}]", cert.alloca_size);
        }
        let _ = writeln!(s, "  entry := {}", cert.entry);
        let _ = writeln!(s, "  blocks := {}\n", balanced_append_expr(&chunk_names));
    }

    // 4. `L2Hints` and `L2Fn`
    let mut raw_ids = cert.used_raw_ids.clone();
    if cert.uses_raw_pxor {
        raw_ids.insert("rawPxor");
    }
    let raw_table_expr = if raw_ids.is_empty() {
        "[]".to_string()
    } else {
        let entries: Vec<String> = raw_ids
            .iter()
            .map(|id| {
                format!(
                    "{{ id := {id}, eff := .pureDet, timing := .ditSafe, retTys := {} }}",
                    raw_ret_tys_lean(id)
                )
            })
            .collect();
        format!("[{}]", entries.join(", "))
    };
    let _ = writeln!(s, "@[expose] public def {ident}L2Hints : L2Hints :=");
    if cfg.leak_mode == X86CertLeakMode::Erased && raw_ids.is_empty() {
        let _ = writeln!(s, "  {{}}\n");
    } else {
        let store_coalesce = matches!(cfg.leak_mode, X86CertLeakMode::Erased);
        let _ = writeln!(
            s,
            "  {{ rawTable := {raw_table_expr}, storeCoalesceEnabled := {store_coalesce} }}\n"
        );
    }
    let _ = writeln!(s, "@[expose] public def {ident}L2Fn : V4Fn :=");
    let _ = writeln!(
        s,
        "  raiseFn {} {ident}L1Fn {ident}L2Hints\n",
        cfg.leak_mode.raise_lean_lm()
    );

    // 5. `X86AtomCert`
    let (blk_param_locs_expr, blk_frames_expr) = if !chunk_blocks {
        let param_locs_str = cert
            .blocks
            .iter()
            .map(|b| {
                let inner = b
                    .param_locs
                    .iter()
                    .map(|l| x86_loc_lean(*l))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("[{inner}]")
            })
            .collect::<Vec<_>>()
            .join(", ");
        let frames_str = cert
            .blocks
            .iter()
            .map(|b| b.frame.to_lean())
            .collect::<Vec<_>>()
            .join(", ");
        (format!("[{param_locs_str}]"), format!("[{frames_str}]"))
    } else {
        let mut param_chunk_names = Vec::new();
        for (ci, chunk) in cert.blocks.chunks(BLOCK_LIST_CHUNK_SIZE).enumerate() {
            let cname = format!("{ident}BlkParamLocs_{ci}");
            let inner = chunk
                .iter()
                .map(|b| {
                    let row = b
                        .param_locs
                        .iter()
                        .map(|l| x86_loc_lean(*l))
                        .collect::<Vec<_>>()
                        .join(", ");
                    format!("[{row}]")
                })
                .collect::<Vec<_>>()
                .join(", ");
            let _ = writeln!(s, "@[expose] public def {cname} : List (List X86Loc) :=\n  [{inner}]\n");
            param_chunk_names.push(cname);
        }
        let mut frame_chunk_names = Vec::new();
        for (ci, chunk) in cert.blocks.chunks(BLOCK_LIST_CHUNK_SIZE).enumerate() {
            let cname = format!("{ident}BlkFrames_{ci}");
            let inner = chunk
                .iter()
                .map(|b| b.frame.to_lean())
                .collect::<Vec<_>>()
                .join(", ");
            let _ = writeln!(s, "@[expose] public def {cname} : List X86FrameState :=\n  [{inner}]\n");
            frame_chunk_names.push(cname);
        }
        (
            balanced_append_expr(&param_chunk_names),
            balanced_append_expr(&frame_chunk_names),
        )
    };
    let _ = writeln!(s, "@[expose] public def {ident}Cert : X86AtomCert where");
    let _ = writeln!(s, "  atom := {atom_expr}");
    let _ = writeln!(s, "  l1Fn := {ident}L1Fn");
    let _ = writeln!(s, "  l2Fn := {ident}L2Fn");
    let _ = writeln!(s, "  l2Hints := {ident}L2Hints");
    if cert.callees.is_empty() {
        let _ = writeln!(s, "  callees := []");
    } else {
        let _ = writeln!(s, "  callees :=");
        for (i, c) in cert.callees.iter().enumerate() {
            let prefix = if i == 0 { "    [ " } else { "    , " };
            let suffix = if i + 1 == cert.callees.len() { " ]" } else { "" };
            let got_field = if c.is_got { ", isGot := true" } else { "" };
            let _ = writeln!(
                s,
                "{prefix}{{ insnOff := {}, relocOff := {}, nextOff := {}, target := {}, addend := {}, symId := {}, ccId := {}, isTail := {}{got_field} }}{suffix}",
                c.insn_off,
                c.reloc_off,
                c.next_off,
                c.target.to_lean(atoms_ns),
                render_int_lit(c.addend),
                c.sym_id,
                c.cc.lean_id_name(),
                c.is_tail
            );
        }
    }
    if cert.data_refs.is_empty() {
        let _ = writeln!(s, "  dataRefs := []");
    } else {
        let _ = writeln!(s, "  dataRefs :=");
        for (i, d) in cert.data_refs.iter().enumerate() {
            let prefix = if i == 0 { "    [ " } else { "    , " };
            let suffix = if i + 1 == cert.data_refs.len() { " ]" } else { "" };
            let kind_field = if d.kind != X86DataRefKind::Pc32Lea {
                format!(", kind := {}", d.kind.lean_ctor())
            } else {
                String::new()
            };
            let _ = writeln!(
                s,
                "{prefix}{{ insnOff := {}, relocOff := {}, nextOff := {}, target := {}, addend := {}, symId := {}, isGot := {}{kind_field} }}{suffix}",
                d.insn_off,
                d.reloc_off,
                d.next_off,
                d.target.to_lean(atoms_ns),
                render_int_lit(d.addend),
                d.sym_id,
                d.is_got
            );
        }
    }
    let _ = writeln!(s, "  stackNeed := {}", cert.stack_need);
    let _ = writeln!(s, "  frameSize := {}", cert.frame_size);
    let _ = writeln!(s, "  ccId := {}", cert.cc.lean_id_name());
    let _ = writeln!(s, "  machCfg := {ident}MachCfg");
    let _ = writeln!(s, "  blkParamLocs := {blk_param_locs_expr}");
    let _ = writeln!(s, "  blkFrames := {blk_frames_expr}");
    if cert.has_call_ind {
        let _ = writeln!(s, "  hasCallInd := true");
    }
    if cert.tail_alloca {
        let _ = writeln!(s, "  tailAlloca := true");
    }
    if cert.req_cpu != X86CpuReq::Baseline {
        let _ = writeln!(s, "  reqCpu := {}", cert.req_cpu.lean_ctor());
    }
    if !cert.switch_sites.is_empty() {
        let _ = writeln!(s, "  switchSites :=");
        for (i, sw) in cert.switch_sites.iter().enumerate() {
            let prefix = if i == 0 { "    [ " } else { "    , " };
            let suffix = if i + 1 == cert.switch_sites.len() { " ]" } else { "" };
            let arms_str = sw
                .arm_offs
                .iter()
                .map(|o| o.to_string())
                .collect::<Vec<_>>()
                .join(", ");
            let _ = writeln!(
                s,
                "{prefix}{{ insnOff := {}, relocOff := {}, nextOff := {}, target := {}, addend := {}, armOffs := [{arms_str}] }}{suffix}",
                sw.insn_off,
                sw.reloc_off,
                sw.next_off,
                sw.target.to_lean(atoms_ns),
                render_int_lit(sw.addend),
            );
        }
    }
    s.push('\n');
}

fn leak_mode_lean_parts(mode: X86CertLeakMode) -> (&'static str, &'static str, &'static str) {
    match mode {
        X86CertLeakMode::Erased => ("", ".erased", "decide +kernel"),
        X86CertLeakMode::Traced => ("", ".traced", "decide +kernel"),
        X86CertLeakMode::Both => (" (lm : LeakModel)", "lm", "cases lm <;> decide +kernel"),
    }
}

fn emit_cert_shard_theorem(
    s: &mut String,
    cert: &BuiltX86AtomCert,
    cfg: &X86CertEmitConfig,
    si: usize,
    shard_blks: &[usize],
) {
    let ident = &cert.input.ident;
    let (lm_binder, lm_expr, decide_tactic) = leak_mode_lean_parts(cfg.leak_mode);
    let start = shard_blks[0];
    let count = shard_blks.len();
    let _ = writeln!(
        s,
        "/-- Kernel-checked block shard {si} (`[{start}, {})`) for `{ident}`. -/\n\
         public theorem {ident}Cert_shard_{si}{lm_binder} :\n\
         \x20   checkX86AtomCertShard {ident}Cert {lm_expr} {start} {count} = true := by\n\
         \x20 {decide_tactic}\n",
        start + count
    );
}

fn emit_cert_theorems(
    s: &mut String,
    cert: &BuiltX86AtomCert,
    cfg: &X86CertEmitConfig,
    shards: &[Vec<usize>],
    emit_inline_shards: bool,
    use_slice_merge: bool,
) {
    let ident = &cert.input.ident;
    let uses_ext = cert.tail_alloca
        || cert.cc.id() >= 8
        || cert.callees.iter().any(|c| c.is_got || c.cc.id() >= 8)
        || cert.data_refs.iter().any(|d| d.is_got)
        || cert.has_call_ind
        || !cert.switch_sites.is_empty();
    let cc_table_name = if uses_ext {
        "x86CertCallConvTable"
    } else {
        "x86CallConvTable"
    };
    let env_ok_name = if cert.tail_alloca {
        "X86AtomEnvTailAllocaOk"
    } else if uses_ext {
        "X86AtomEnvExtOk"
    } else {
        "X86AtomEnvOk"
    };
    let env_ctx_ty = if cert.tail_alloca {
        "(AllocaId → BitVec 64) → ProofLib.X86.V4.X86EnvCtx"
    } else {
        "ProofLib.X86.V4.X86EnvCtx"
    };
    let check_cert_fn = if cert.tail_alloca {
        "checkX86AtomCertTailAlloca"
    } else {
        "checkX86AtomCert"
    };
    let check_header_fn = if cert.tail_alloca {
        "checkX86AtomCertHeaderTailAlloca"
    } else {
        "checkX86AtomCertHeader"
    };
    let lower_check_thm = if cert.tail_alloca {
        "x86LowerCert_of_check_tailAlloca"
    } else if uses_ext {
        "x86LowerCert_of_check_ext"
    } else {
        "x86LowerCert_of_check"
    };
    let lower_shards_thm = if cert.tail_alloca {
        "x86LowerCert_of_shards_tailAlloca"
    } else if uses_ext {
        "x86LowerCert_of_shards_ext"
    } else {
        "x86LowerCert_of_shards"
    };

    // 6. Calling-convention lookup lemma (`rfl`)
    let cc_expr = cert.cc.lean_cc_expr();
    let _ = writeln!(
        s,
        "private theorem {ident}_lookup_cc :\n    {cc_table_name}.lookup {ident}Cert.ccId = some ({cc_expr}) := rfl\n"
    );

    // 7. Kernel-checked validity & lowering certificate theorems (monolithic or sharded).
    let (lm_binder, lm_expr, decide_tactic) = leak_mode_lean_parts(cfg.leak_mode);
    let lower_lm_binder = match cfg.leak_mode {
        X86CertLeakMode::Both => " {lm : LeakModel}",
        _ => "",
    };
    let lower_result_ty = if cert.tail_alloca {
        format!(
            "LowerCertTailAlloca runCfg (pl.atomAddr {ident}Cert.atom.id) ctx envCtx\n\
             \x20     ({cc_expr}) {ident}Cert.stackNeed {lm_expr} tls {ident}Cert.abPred {ident}Cert.l2Fn"
        )
    } else {
        format!(
            "X86LowerCert runCfg (pl.atomAddr {ident}Cert.atom.id) ctx envCtx\n\
             \x20     ({cc_expr}) {ident}Cert.stackNeed {lm_expr} tls {ident}Cert.toMidFn"
        )
    };

    if shards.is_empty() {
        let _ = writeln!(
            s,
            "/-- Kernel-checked placement-generic lowering certificate for `{ident}`. -/\n\
             public theorem {ident}Cert_ok{lm_binder} :\n\
             \x20   {check_cert_fn} {ident}Cert {lm_expr} = true := by\n\
             \x20 {decide_tactic}\n"
        );
        let ok_arg = match cfg.leak_mode {
            X86CertLeakMode::Both => format!("({ident}Cert_ok lm)"),
            _ => format!("{ident}Cert_ok"),
        };
        let _ = writeln!(
            s,
            "/-- Placement-generic lowering certificate for `{ident}`. -/\n\
             public theorem {ident}LowerCert\n\
             \x20   {{runCfg : X86.RunCfg}}{lower_lm_binder} {{tls : Option (BitVec 64)}}\n\
             \x20   {{ctx : X86.SepProp}} [X86.SepPersistent ctx] {{pl : LinkPlacement}}\n\
             \x20   {{envCtx : {env_ctx_ty}}} {{calleeStack : SymId → Nat}}\n\
             \x20   (hEnv : {env_ok_name} runCfg {lm_expr} tls ctx pl envCtx calleeStack {ident}Cert) :\n\
             \x20   {lower_result_ty} :=\n\
             \x20 {lower_check_thm} {ident}_lookup_cc {ok_arg} hEnv\n"
        );
    } else {
        if matches!(cfg.leak_mode, X86CertLeakMode::Erased | X86CertLeakMode::Traced) {
            let _ = writeln!(
                s,
                "/-- Kernel-checked header certificate for `{ident}`. -/\n\
                 public theorem {ident}Cert_header_ok :\n\
                 \x20   {check_header_fn} {ident}Cert {lm_expr} = true := by\n\
                 \x20 unfold {check_header_fn}\n\
                 \x20 rw [show checkRaise {lm_expr} {ident}Cert.l1Fn {ident}Cert.l2Hints {ident}Cert.l2Fn = true from\n\
                 \x20       (beqV4Fn_eq_true_iff _ _).mpr rfl]\n\
                 \x20 decide +kernel\n"
            );
        } else {
            let _ = writeln!(
                s,
                "/-- Kernel-checked header certificate for `{ident}`. -/\n\
                 public theorem {ident}Cert_header_ok{lm_binder} :\n\
                 \x20   {check_header_fn} {ident}Cert {lm_expr} = true := by\n\
                 \x20 {decide_tactic}\n"
            );
        }

        let mut shard_items: Vec<(usize, String)> = Vec::with_capacity(shards.len());
        for (si, shard_blks) in shards.iter().enumerate() {
            if emit_inline_shards {
                emit_cert_shard_theorem(s, cert, cfg, si, shard_blks);
            }
            shard_items.push((shard_blks[0], format!("hB{si}")));
        }

        let hdr_arg = match cfg.leak_mode {
            X86CertLeakMode::Both => format!("({ident}Cert_header_ok lm)"),
            _ => format!("{ident}Cert_header_ok"),
        };
        let _ = writeln!(
            s,
            "/-- Sharded placement-generic lowering certificate for `{ident}`. -/\n\
             public theorem {ident}LowerCert\n\
             \x20   {{runCfg : X86.RunCfg}}{lower_lm_binder} {{tls : Option (BitVec 64)}}\n\
             \x20   {{ctx : X86.SepProp}} [X86.SepPersistent ctx] {{pl : LinkPlacement}}\n\
             \x20   {{envCtx : {env_ctx_ty}}} {{calleeStack : SymId → Nat}}\n\
             \x20   (hEnv : {env_ok_name} runCfg {lm_expr} tls ctx pl envCtx calleeStack {ident}Cert) :\n\
             \x20   {lower_result_ty} := by"
        );
        for (si, shard_blks) in shards.iter().enumerate() {
            let start = shard_blks[0];
            let count = shard_blks.len();
            let sh_arg = match cfg.leak_mode {
                X86CertLeakMode::Both => format!("({ident}Cert_shard_{si} lm)"),
                _ => format!("{ident}Cert_shard_{si}"),
            };
            let _ = writeln!(
                s,
                "  have hB{si} := l0L1Slice_ok (x86AtomCheckData {ident}Cert {lm_expr}) {ident}MachCfg {ident}L1Fn {start} {count} {sh_arg}"
            );
        }
        let _ = writeln!(
            s,
            "  have hBlocks : L0L1BlocksOk (x86AtomCheckData {ident}Cert {lm_expr}) {ident}MachCfg {ident}L1Fn := by"
        );
        if use_slice_merge {
            let n_blocks = cert.blocks.len();
            let slice_items: Vec<(usize, usize, String)> = shards
                .iter()
                .enumerate()
                .map(|(si, blks)| (blks[0], blks.len(), format!("hB{si}")))
                .collect();
            let (_, _, merge_expr) = fold_x86_slice_merge(&slice_items);
            let _ = writeln!(
                s,
                "    have hMLen : {ident}MachCfg.blocks.length = {n_blocks} := by decide +kernel"
            );
            let _ = writeln!(
                s,
                "    have hFLen : {ident}L1Fn.blocks.length = {n_blocks} := by decide +kernel"
            );
            let _ = writeln!(s, "    have hCat := {merge_expr}");
            let _ = writeln!(
                s,
                "    have hMx : ({ident}MachCfg.blocks.drop 0).take {n_blocks} = {ident}MachCfg.blocks := by"
            );
            let _ = writeln!(
                s,
                "      rw [List.drop_zero, List.take_of_length_le (by rw [hMLen]; exact Nat.le_refl _)]"
            );
            let _ = writeln!(
                s,
                "    have hFx : ({ident}L1Fn.blocks.drop 0).take {n_blocks} = {ident}L1Fn.blocks := by"
            );
            let _ = writeln!(
                s,
                "      rw [List.drop_zero, List.take_of_length_le (by rw [hFLen]; exact Nat.le_refl _)]"
            );
            let _ = writeln!(s, "    unfold L0L1BlocksOk");
            let _ = writeln!(s, "    rwa [hMx, hFx] at hCat");
        } else {
            let fold_expr = fold_forall2_zipidx_shards(&shard_items);
            let _ = writeln!(s, "    have hCat := {fold_expr}");
            let _ = writeln!(s, "    unfold L0L1BlocksOk");
            let _ = writeln!(s, "    simpa [{ident}MachCfg, {ident}L1Fn] using hCat");
        }
        let _ = writeln!(
            s,
            "  exact {lower_shards_thm} {ident}_lookup_cc {hdr_arg} hBlocks hEnv\n"
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_x86_single_level_chunked_relocs_for_code_and_data() {
        let src = r#"
namespace Alpha.Generated.WidgetX86Atoms

@[expose] def widgetFnAtomId : X86.ObjLink.AtomId := ⟨"widget.o", 0⟩
@[expose] def widgetJtAtomId : X86.ObjLink.AtomId := ⟨"widget.o", 1⟩

@[expose] def _widgetFn_relocs_chunk_0 : List X86.ObjLink.RelocSite := [
  { offset := 0x1, kind := X86.Obj.RelocKind.plt32, target := .sym "helper_0" false, addend := (-4) },
  { offset := 0x6, kind := X86.Obj.RelocKind.pc32, target := .atom widgetJtAtomId 0, addend := (-4) }
]

private def _widgetFn_relocs_chunk_1 : List RelocSite := [
  { offset := 0xb, kind := X86.Obj.RelocKind.plt32, target := .sym "helper_1" true, addend := (-4) }
]

@[expose] def widgetFnAtom : X86.ObjLink.CodeAtom :=
  { id := widgetFnAtomId
    debugName := ".text.widgetFn"
    align := 16
    bytes := [0xc3#8]
    relocs := List.flatten [
      _widgetFn_relocs_chunk_0,
      _widgetFn_relocs_chunk_1
    ]
  }

def _widgetJt_relocs_chunk_0 : List X86.ObjLink.RelocSite := [
  { offset := 0x0, kind := X86.Obj.RelocKind.abs64, target := .atom widgetFnAtomId 0, addend := 16 },
  { offset := 0x8, kind := X86.Obj.RelocKind.abs64, target := .atom widgetFnAtomId 0, addend := 32 }
]

@[expose] public def _widgetJt_relocs_chunk_1 : List X86.ObjLink.RelocSite := [
  { offset := 0x10, kind := X86.Obj.RelocKind.abs64, target := .atom widgetFnAtomId 0, addend := 48 }
]

@[expose] def widgetJtAtom : X86.ObjLink.ObjDataAtom :=
  { id := widgetJtAtomId
    debugName := ".rodata.widgetJt"
    kind := .rodata
    align := 8
    size := 24
    bytes := [0x00#8]
    relocs := List.flatten [
      _widgetJt_relocs_chunk_0,
      _widgetJt_relocs_chunk_1
    ]
  }

end Alpha.Generated.WidgetX86Atoms
"#;
        let atoms = parse_x86_atoms_lean_str(src, None, None, None).unwrap();
        assert_eq!(atoms.len(), 1);
        let a = &atoms[0];
        assert_eq!(a.ident, "widgetFn");
        assert_eq!(a.relocs.len(), 3);
        assert_eq!(a.relocs[0].offset, 0x1);
        assert_eq!(a.relocs[0].kind, X86RelocKindLean::Plt32);
        assert_eq!(a.relocs[0].addend, -4);
        assert_eq!(a.relocs[1].offset, 0x6);
        assert_eq!(a.relocs[1].kind, X86RelocKindLean::Pc32);
        assert_eq!(
            a.relocs[2].target,
            X86TargetRef::Sym {
                name: "helper_1".into(),
                weak: true
            }
        );

        let key = (
            X86TargetRef::Atom {
                id_expr: "widgetJtAtomId".into(),
                sec_off: 0,
            },
            0i64,
        );
        assert_eq!(a.switch_tables.get(&key), Some(&vec![16u64, 32, 48]));
    }

    #[test]
    fn parses_x86_recursively_nested_list_flatten_and_256_chunk_boundary() {
        let mut src = String::from(
            "@[expose] def bigFnAtomId : X86.ObjLink.AtomId := ⟨\"alpha.o\", 0⟩\n",
        );
        // Emit 260 relocs in exact `elf2lean` format split across 3 chunks, combined with nested
        // `List.flatten` to test both the 256-entry chunk boundary and recursive nesting.
        let chunk_sizes = [256usize, 2, 2];
        let mut offset = 0usize;
        for (ci, &sz) in chunk_sizes.iter().enumerate() {
            src.push_str(&format!(
                "@[expose] def _bigFn_relocs_chunk_{ci} : List X86.ObjLink.RelocSite := [\n"
            ));
            for j in 0..sz {
                let idx = offset + j;
                let comma = if j + 1 < sz { "," } else { "" };
                src.push_str(&format!(
                    "  {{ offset := 0x{:x}, kind := X86.Obj.RelocKind.plt32, target := .sym \"fn_{idx}\" false, addend := (-4) }}{comma}\n",
                    idx * 5
                ));
            }
            src.push_str("]\n\n");
            offset += sz;
        }
        src.push_str(
            "@[expose] def bigFnAtom : X86.ObjLink.CodeAtom :=\n\
             \x20\x20{ id := bigFnAtomId\n\
             \x20\x20  debugName := \".text.bigFn\"\n\
             \x20\x20  align := 16\n\
             \x20\x20  bytes := [0xc3#8]\n\
             \x20\x20  relocs := List.flatten [\n\
             \x20\x20    List.flatten [_bigFn_relocs_chunk_0, _bigFn_relocs_chunk_1],\n\
             \x20\x20    List.flatten [_bigFn_relocs_chunk_2]\n\
             \x20\x20  ]\n\
             \x20\x20}\n",
        );

        let atoms = parse_x86_atoms_lean_str(&src, None, None, None).unwrap();
        assert_eq!(atoms.len(), 1);
        assert_eq!(atoms[0].relocs.len(), 260);
        assert_eq!(atoms[0].relocs[0].offset, 0);
        assert_eq!(atoms[0].relocs[255].offset, 255 * 5);
        assert_eq!(atoms[0].relocs[256].offset, 256 * 5);
        assert_eq!(atoms[0].relocs[259].offset, 259 * 5);
    }

    #[test]
    fn errors_on_missing_x86_reloc_chunk() {
        let src = r#"
@[expose] def alphaAtomId : X86.ObjLink.AtomId := ⟨"alpha.o", 0⟩
@[expose] def _alpha_relocs_chunk_0 : List X86.ObjLink.RelocSite := [
  { offset := 0x0, kind := X86.Obj.RelocKind.plt32, target := .sym "fn_0" false, addend := (-4) }
]
@[expose] def alphaAtom : X86.ObjLink.CodeAtom :=
  { id := alphaAtomId
    debugName := ".text.alpha"
    align := 16
    bytes := [0xc3#8]
    relocs := List.flatten [
      _alpha_relocs_chunk_0,
      _alpha_relocs_chunk_99
    ]
  }
"#;
        let err = parse_x86_atoms_lean_str(src, None, None, None).unwrap_err();
        let msg = format!("{err:#}");
        assert!(
            msg.contains("_alpha_relocs_chunk_99"),
            "expected missing chunk name in error, got: {msg}"
        );
    }
}
