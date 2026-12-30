// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` Thin x86-64 (AMD64) frontend crate (`vdec-x86`) built on [`vdec_core`].
//!
//! Owns the self-contained x86-64 decoder ([`decode`]), exploded-flag location model ([`loc`]),
//! data-driven System V AMD64 / `sret` / Linux `syscall` calling conventions ([`call_conv`]),
//! `.classicCt`-classified pure `X86RawId` island table ([`raw_islands`]), and the
//! [`frontend::X86Frontend`] implementation of [`vdec_core::isa::IsaFrontend`].

pub mod call_conv;
pub mod census;
pub mod decode;
pub mod emit_cert;
pub(crate) mod emit_cert_reloc;
pub mod frontend;
pub mod loc;
pub mod raw_islands;

pub use call_conv::{
    LINUX_SYSCALL_ARGS, SYSV_GPR_ARGS, SYSV_GPR_RETS, SYSV_XMM_ARGS, SYSV_XMM_RETS, X86CallConv,
    linux_syscall, scan_x86_prologue, sysv_c_abi, sysv_default, sysv_sret,
};
pub use decode::{DecodedX86Insn, X86Instr, decode_x86_insn, decode_x86_stream};
pub use emit_cert::{
    BuiltX86AtomCert, X86AtomInput, X86AtomReloc, X86CalleeSiteCert, X86CertCc, X86CertEmitConfig,
    X86CertLeakMode, X86CpuReq, X86DataRefSiteCert, X86FrameState, X86RelocKindLean,
    X86ShardedCertBundle, X86TargetRef, build_x86_atom_cert, emit_x86_atom_certs_lean,
    emit_x86_atom_certs_lean_sharded, extract_x86_elf_atoms, extract_x86_elf_atoms_from_bytes,
    filter_x86_atoms, parse_x86_atoms_lean, parse_x86_atoms_lean_str,
};
pub use frontend::{X86Frontend, X86IndirectSigs, X86SwitchTable};
pub use loc::X86Loc;
pub use raw_islands::{X86RawId, x86_raw_island_entries, x86_raw_island_table};

use anyhow::Result;
use vdec_core::call_conv::{CallConv, CallConvRegistry};
use vdec_core::emit_v4::{V4EmitConfig, V4EmittedCerts, emit_v4_certs};
use vdec_core::isa::{RelocInfo, V4LiftConfig, V4LiftOutput, lift_with_frontend};
use vdec_core::leak::LeakModel;
use vdec_core::passes::RodataLookup;

/// Construct a [`V4EmitConfig`] pre-populated for the landed `ProofLib.X86.V4.Arch` backend
/// (`x86V4Arch`, `X86.SepProp`, `X86Loc`, `x86RawTable`, `List (BitVec 8)`).
pub fn x86_v4_emit_config(
    namespace: impl Into<String>,
    fn_ident: impl Into<String>,
    leak_model: LeakModel,
    cert1_shards: usize,
    cert1_module_prefix: impl Into<String>,
) -> V4EmitConfig {
    V4EmitConfig {
        namespace: namespace.into(),
        fn_ident: fn_ident.into(),
        arch_module: "ProofLib.X86.V4.Arch".to_string(),
        arch_namespace: "ProofLib.X86.V4".to_string(),
        arch_instance: "x86V4Arch".to_string(),
        prop_type: "X86.SepProp".to_string(),
        loc_type: "X86Loc".to_string(),
        loc_prefix: "X86Loc.".to_string(),
        raw_table_expr: "x86RawTable".to_string(),
        insn_type: "List (BitVec 8)".to_string(),
        prologue_validator: None,
        cert1_shards,
        leak_model,
        cert1_module_prefix: cert1_module_prefix.into(),
        wf_from_shards: false,
        emit_arm64_cert1: false,
    }
}

/// Lift raw x86-64 machine bytes through the full V4 pipeline (`L0 -> L1 -> L2 + Origins`)
/// using a caller-configured [`X86Frontend`] (e.g. with jump tables, dead offsets, or indirect
/// call signatures).
#[allow(clippy::too_many_arguments)]
pub fn lift_x86_v4_with_frontend(
    frontend: &X86Frontend,
    fn_name: &str,
    bytes: &[u8],
    entry_off: u64,
    relocs: &[RelocInfo],
    entry_cc: Option<CallConv<X86Loc>>,
    cc_registry: &CallConvRegistry<X86Loc>,
    rodata: Option<&dyn RodataLookup>,
    config: &V4LiftConfig,
) -> Result<V4LiftOutput<DecodedX86Insn, X86Loc>> {
    let mut out = lift_with_frontend(
        frontend,
        fn_name,
        bytes,
        entry_off,
        relocs,
        entry_cc,
        cc_registry,
        rodata,
        config,
    )?;
    // System V AMD64 uses an implicit stack return-address slot at `[rsp]`.
    for cc in &mut out.l1_fn.call_convs {
        cc.caller_return_slot = true;
    }
    for cc in &mut out.l2_fn.call_convs {
        cc.caller_return_slot = true;
    }
    Ok(out)
}

/// Lift raw x86-64 machine bytes through the full V4 pipeline (`L0 -> L1 -> L2 + Origins`).
#[allow(clippy::too_many_arguments)]
pub fn lift_x86_v4(
    fn_name: &str,
    bytes: &[u8],
    entry_off: u64,
    relocs: &[RelocInfo],
    entry_cc: Option<CallConv<X86Loc>>,
    cc_registry: &CallConvRegistry<X86Loc>,
    rodata: Option<&dyn RodataLookup>,
    config: &V4LiftConfig,
) -> Result<V4LiftOutput<DecodedX86Insn, X86Loc>> {
    let frontend = X86Frontend::new();
    lift_x86_v4_with_frontend(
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

/// Emit frozen-contract V4 Cert 1 (`L0+L1` sharded) and Cert 2 (`L2` composed + origin hints)
/// Lean 4 modules for an x86-64 function.
pub fn emit_x86_v4_certs(
    out: &V4LiftOutput<DecodedX86Insn, X86Loc>,
    emit_cfg: &V4EmitConfig,
) -> V4EmittedCerts {
    emit_v4_certs(out, emit_cfg)
}
