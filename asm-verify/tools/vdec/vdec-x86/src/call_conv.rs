// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` Data-driven x86-64 `CallConv` profiles and multi-SP-adjust prologue scanner.
//!
//! Covers:
//! - System V AMD64 C ABI (`rdi, rsi, rdx, rcx, r8, r9` + `xmm0..xmm7`; returns `rax, rdx` /
//!   `xmm0, xmm1`; preserved `rbx, rbp, r12..r15, rsp`).
//! - System V AMD64 `sret` hidden struct-return convention (hidden pointer in `rdi`, returned in `rax`).
//! - Linux x86-64 `syscall` convention (`rax` nr, `rdi, rsi, rdx, r10, r8, r9` args, `rax` ret,
//!   kills `rcx` and `r11`).

use crate::decode::{AluOp, Operand, Reg64, RmOperand, X86Instr};
use crate::loc::X86Loc;
use vdec_core::call_conv::{CallConv, PrologueAdjust};

/// System V AMD64 integer argument registers in ABI order.
pub const SYSV_GPR_ARGS: [X86Loc; 6] = [
    X86Loc::Rdi,
    X86Loc::Rsi,
    X86Loc::Rdx,
    X86Loc::Rcx,
    X86Loc::R8,
    X86Loc::R9,
];

/// System V AMD64 integer return registers in ABI order.
pub const SYSV_GPR_RETS: [X86Loc; 2] = [X86Loc::Rax, X86Loc::Rdx];

/// System V AMD64 SSE/XMM argument registers in ABI order.
pub const SYSV_XMM_ARGS: [X86Loc; 8] = [
    X86Loc::Xmm0,
    X86Loc::Xmm1,
    X86Loc::Xmm2,
    X86Loc::Xmm3,
    X86Loc::Xmm4,
    X86Loc::Xmm5,
    X86Loc::Xmm6,
    X86Loc::Xmm7,
];

/// System V AMD64 SSE/XMM return registers in ABI order.
pub const SYSV_XMM_RETS: [X86Loc; 2] = [X86Loc::Xmm0, X86Loc::Xmm1];

/// Linux x86-64 `syscall` argument registers (`rdi, rsi, rdx, r10, r8, r9`).
pub const LINUX_SYSCALL_ARGS: [X86Loc; 6] = [
    X86Loc::Rdi,
    X86Loc::Rsi,
    X86Loc::Rdx,
    X86Loc::R10,
    X86Loc::R8,
    X86Loc::R9,
];

/// High-level x86-64 calling convention profile descriptor.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum X86CallConv {
    SysVC {
        gpr_args: usize,
        gpr_rets: usize,
        xmm_args: usize,
        xmm_rets: usize,
    },
    SysVSret {
        gpr_args: usize,
        xmm_args: usize,
    },
    LinuxSyscall,
}

impl X86CallConv {
    /// Materialize this profile as a `vdec_core::call_conv::CallConv<X86Loc>`.
    pub fn to_call_conv(self, name: impl Into<String>) -> CallConv<X86Loc> {
        match self {
            X86CallConv::SysVC {
                gpr_args,
                gpr_rets,
                xmm_args,
                xmm_rets,
            } => sysv_c_abi(name, gpr_args, gpr_rets, xmm_args, xmm_rets),
            X86CallConv::SysVSret { gpr_args, xmm_args } => sysv_sret(name, gpr_args, xmm_args),
            X86CallConv::LinuxSyscall => linux_syscall(),
        }
    }
}

/// Construct a System V AMD64 C ABI [`CallConv`] with the requested GPR/XMM arg and return counts.
pub fn sysv_c_abi(
    name: impl Into<String>,
    gpr_args: usize,
    gpr_rets: usize,
    xmm_args: usize,
    xmm_rets: usize,
) -> CallConv<X86Loc> {
    let mut arg_locs = Vec::with_capacity(gpr_args.min(6) + xmm_args.min(8));
    arg_locs.extend_from_slice(&SYSV_GPR_ARGS[..gpr_args.min(6)]);
    arg_locs.extend_from_slice(&SYSV_XMM_ARGS[..xmm_args.min(8)]);

    let mut ret_locs = Vec::with_capacity(gpr_rets.min(2) + xmm_rets.min(2));
    ret_locs.extend_from_slice(&SYSV_GPR_RETS[..gpr_rets.min(2)]);
    ret_locs.extend_from_slice(&SYSV_XMM_RETS[..xmm_rets.min(2)]);

    CallConv {
        name: name.into(),
        arg_locs,
        ret_locs,
        preserved_locs: X86Loc::sysv_preserved(),
        sret_loc: None,
    }
}

/// Construct a System V AMD64 `sret` [`CallConv`]: hidden struct-return pointer in `rdi`,
/// up to 5 additional integer args in `rsi..r9`, up to 8 XMM args, returning `rax`.
pub fn sysv_sret(
    name: impl Into<String>,
    extra_gpr_args: usize,
    xmm_args: usize,
) -> CallConv<X86Loc> {
    let mut arg_locs = Vec::with_capacity(1 + extra_gpr_args.min(5) + xmm_args.min(8));
    arg_locs.push(X86Loc::Rdi);
    arg_locs.extend_from_slice(&SYSV_GPR_ARGS[1..1 + extra_gpr_args.min(5)]);
    arg_locs.extend_from_slice(&SYSV_XMM_ARGS[..xmm_args.min(8)]);

    CallConv {
        name: name.into(),
        arg_locs,
        ret_locs: vec![X86Loc::Rax],
        preserved_locs: X86Loc::sysv_preserved(),
        sret_loc: Some(X86Loc::Rdi),
    }
}

/// Linux x86-64 `syscall` calling convention (`rdi, rsi, rdx, r10, r8, r9` -> `rax`; kills `rcx`, `r11`).
pub fn linux_syscall() -> CallConv<X86Loc> {
    CallConv {
        name: "linux_syscall".to_string(),
        arg_locs: LINUX_SYSCALL_ARGS.to_vec(),
        ret_locs: vec![X86Loc::Rax],
        preserved_locs: vec![
            X86Loc::Rbx,
            X86Loc::Rbp,
            X86Loc::Rsp,
            X86Loc::Rdi,
            X86Loc::Rsi,
            X86Loc::Rdx,
            X86Loc::R8,
            X86Loc::R9,
            X86Loc::R10,
            X86Loc::R12,
            X86Loc::R13,
            X86Loc::R14,
            X86Loc::R15,
        ],
        sret_loc: None,
    }
}

/// Default System V AMD64 calling convention (`rdi, rsi, rdx, rcx` -> `rax`).
pub fn sysv_default() -> CallConv<X86Loc> {
    sysv_c_abi("sysv_default", 4, 1, 0, 0)
}

/// Scan an entry block's leading instructions for fixed-SP x86-64 prologues
/// (chains of `push r64`, `mov rbp, rsp`, and `sub rsp, imm`).
pub fn scan_x86_prologue(entry_insns: &[X86Instr]) -> PrologueAdjust<X86Loc> {
    let mut adj = PrologueAdjust::default();
    let mut cur_sp_off: i64 = 0;

    for (idx, insn) in entry_insns.iter().enumerate() {
        match *insn {
            X86Instr::Push {
                src: Operand::Rm(RmOperand::Reg64(reg)),
                ..
            } => {
                adj.push_sp_adjust(idx, -8);
                cur_sp_off -= 8;
                adj.saved_locs.push((reg.to_loc(), cur_sp_off));
            }
            X86Instr::Mov {
                dst: RmOperand::Reg64(Reg64::Rbp),
                src: Operand::Rm(RmOperand::Reg64(Reg64::Rsp)),
                ..
            } => {
                adj.uses_frame_pointer = true;
            }
            X86Instr::Alu {
                op: AluOp::Sub,
                dst: RmOperand::Reg64(Reg64::Rsp),
                src: Operand::Imm(imm),
                ..
            } => {
                let amt = imm as i64;
                if amt > 0 {
                    adj.push_sp_adjust(idx, -amt);
                    cur_sp_off -= amt;
                } else {
                    break;
                }
            }
            X86Instr::Nop => {}
            _ => break,
        }
    }

    adj
}
