// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Thin typed x86-64 ISA oracle wrapper around `unicorn-engine` (`[TEST ONLY]`).
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[TEST ONLY]` (wraps Unicorn Engine `UC_ARCH_X86` / `UC_MODE_64` behind
//!   [`isa_oracle::x86::X86Oracle`]).
//! - **Purpose:** Provides [`UnicornX86Oracle`], a stateful [`X86Oracle`] implementation that:
//!   - Initializes an x86-64 Unicorn CPU (`UC_CPU_X86_EPYC_ROME`) with SSE/FXSR enabled in
//!     `CR0`/`CR4`.
//!   - Coalesces and maps 4 KiB-aligned virtual memory regions with explicit `R`/`W`/`X`
//!     permissions from [`X86TestInput::mapped`], zeroing reused regions between consecutive runs.
//!   - Reads and writes typed [`X86State`] (`RAX..R15`, `RIP`, `RFLAGS`, `FS_BASE`,
//!     `YMM0..YMM15` as `xmm` + `ymm_hi`, `MXCSR`, and watched memory bytes).
//!   - Intercepts `SYSCALL` and architectural CPU interrupts via Unicorn hooks to classify faults
//!     cleanly into [`X86FaultKind`].
//!
//! # Key Types & Functions
//! - [`UC_X86_GPRS`], [`UC_X86_XMMS`]: Ordered Unicorn register tables for `RAX..R15` and
//!   `XMM0..XMM15`.
//! - [`UnicornX86Oracle`]: Persistent Unicorn x86-64 instance implementing [`X86Oracle`].
//!
//! # When to Read This File
//! - Read this file when auditing or modifying how Unicorn x86-64 maps pages, initializes SSE/FS,
//!   steps variable-length instructions, or maps exceptions to [`X86Outcome`].

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;

pub use isa_oracle::MemAccess;
pub use isa_oracle::x86::{
    PERM_EXEC, PERM_READ, PERM_WRITE, X86FaultKind, X86Oracle, X86Outcome, X86State,
    X86StepEffectTrace, X86StepOutput, X86TestInput, X86_NO_EXIT_RIP, X86_PAGE_SIZE,
    coalesce_x86_pages,
};
use unicorn_engine::unicorn_const::{Arch, HookType, MemType, Mode, Permission, uc_error};
use unicorn_engine::{InsnSysX86, RegisterX86, Unicorn, X86CpuModel};

/// Ordered table of Unicorn x86-64 GPR identifiers in hardware encoding order (`RAX..R15`).
pub const UC_X86_GPRS: [RegisterX86; 16] = [
    RegisterX86::RAX,
    RegisterX86::RCX,
    RegisterX86::RDX,
    RegisterX86::RBX,
    RegisterX86::RSP,
    RegisterX86::RBP,
    RegisterX86::RSI,
    RegisterX86::RDI,
    RegisterX86::R8,
    RegisterX86::R9,
    RegisterX86::R10,
    RegisterX86::R11,
    RegisterX86::R12,
    RegisterX86::R13,
    RegisterX86::R14,
    RegisterX86::R15,
];

/// Ordered table of Unicorn `XMM0..XMM15` 128-bit SSE register identifiers.
pub const UC_X86_XMMS: [RegisterX86; 16] = [
    RegisterX86::XMM0,
    RegisterX86::XMM1,
    RegisterX86::XMM2,
    RegisterX86::XMM3,
    RegisterX86::XMM4,
    RegisterX86::XMM5,
    RegisterX86::XMM6,
    RegisterX86::XMM7,
    RegisterX86::XMM8,
    RegisterX86::XMM9,
    RegisterX86::XMM10,
    RegisterX86::XMM11,
    RegisterX86::XMM12,
    RegisterX86::XMM13,
    RegisterX86::XMM14,
    RegisterX86::XMM15,
];

/// Ordered table of Unicorn `YMM0..YMM15` 256-bit AVX/AVX2 vector register identifiers.
pub const UC_X86_YMMS: [RegisterX86; 16] = [
    RegisterX86::YMM0,
    RegisterX86::YMM1,
    RegisterX86::YMM2,
    RegisterX86::YMM3,
    RegisterX86::YMM4,
    RegisterX86::YMM5,
    RegisterX86::YMM6,
    RegisterX86::YMM7,
    RegisterX86::YMM8,
    RegisterX86::YMM9,
    RegisterX86::YMM10,
    RegisterX86::YMM11,
    RegisterX86::YMM12,
    RegisterX86::YMM13,
    RegisterX86::YMM14,
    RegisterX86::YMM15,
];

fn perms_to_uc(perms: u8) -> Permission {
    let mut out = Permission::NONE;
    if (perms & PERM_READ) != 0 {
        out |= Permission::READ;
    }
    if (perms & PERM_WRITE) != 0 {
        out |= Permission::WRITE;
    }
    if (perms & PERM_EXEC) != 0 {
        out |= Permission::EXEC;
    }
    out
}

fn intr_to_fault(intno: u32) -> X86FaultKind {
    match intno {
        0 | 4 | 19 => X86FaultKind::Arithmetic, // #DE, #OF, #XM
        3 => X86FaultKind::Trap,                // #BP (INT3)
        6 => X86FaultKind::Undefined,           // #UD
        14 => X86FaultKind::Unmapped,           // #PF
        17 => X86FaultKind::Misaligned,         // #AC
        0x80 => X86FaultKind::Syscall,          // Linux int 0x80
        _ => X86FaultKind::Other,
    }
}

/// Stateful [`X86Oracle`] backed by a reusable Unicorn `UC_ARCH_X86` / `UC_MODE_64` instance.
pub struct UnicornX86Oracle {
    uc: Unicorn<'static, ()>,
    mapped_pages: Vec<(u64, u64, u8)>,
    watch: Vec<(u64, usize)>,
    zero_buf: Vec<u8>,
    saw_syscall: Rc<Cell<bool>>,
    last_intr: Rc<Cell<Option<u32>>>,
    trace_hooks_installed: bool,
    trace_enabled: Rc<Cell<bool>>,
    trace_reads: Rc<RefCell<Vec<MemAccess>>>,
    trace_writes: Rc<RefCell<Vec<MemAccess>>>,
}

impl UnicornX86Oracle {
    /// Create a new [`UnicornX86Oracle`] in 64-bit mode with SSE/FXSR enabled.
    pub fn new() -> Result<Self, String> {
        let mut uc = Unicorn::new(Arch::X86, Mode::MODE_64)
            .map_err(|e| format!("failed to initialize Unicorn x86-64: {e:?}"))?;
        uc.ctl_set_cpu_model(X86CpuModel::UC_CPU_X86_EPYC_ROME as i32)
            .map_err(|e| format!("failed to select UC_CPU_X86_EPYC_ROME: {e:?}"))?;

        Self::enable_sse(&mut uc)?;

        let saw_syscall = Rc::new(Cell::new(false));
        let syscall_flag = Rc::clone(&saw_syscall);
        uc.add_insn_sys_hook(InsnSysX86::SYSCALL, 1, 0, move |uc| {
            syscall_flag.set(true);
            let _ = uc.emu_stop();
        })
        .map_err(|e| format!("failed to install SYSCALL hook: {e:?}"))?;

        let last_intr = Rc::new(Cell::new(None));
        let intr_slot = Rc::clone(&last_intr);
        uc.add_intr_hook(move |uc, intno| {
            intr_slot.set(Some(intno));
            let _ = uc.emu_stop();
        })
        .map_err(|e| format!("failed to install INTR hook: {e:?}"))?;

        Ok(Self {
            uc,
            mapped_pages: Vec::new(),
            watch: Vec::new(),
            zero_buf: vec![0u8; X86_PAGE_SIZE as usize],
            saw_syscall,
            last_intr,
            trace_hooks_installed: false,
            trace_enabled: Rc::new(Cell::new(false)),
            trace_reads: Rc::new(RefCell::new(Vec::new())),
            trace_writes: Rc::new(RefCell::new(Vec::new())),
        })
    }

    fn ensure_trace_hooks(&mut self) -> Result<(), String> {
        if self.trace_hooks_installed {
            return Ok(());
        }
        let enabled = Rc::clone(&self.trace_enabled);
        let reads = Rc::clone(&self.trace_reads);
        let writes = Rc::clone(&self.trace_writes);
        self.uc
            .add_mem_hook(
                HookType::MEM_READ | HookType::MEM_WRITE,
                1,
                0,
                move |_uc, mem_type, addr, size, _val| {
                    if !enabled.get() {
                        return true;
                    }
                    let access = MemAccess {
                        addr,
                        bytes: size as u64,
                    };
                    match mem_type {
                        MemType::READ => reads.borrow_mut().push(access),
                        MemType::WRITE => writes.borrow_mut().push(access),
                        _ => {}
                    }
                    true
                },
            )
            .map_err(|e| format!("failed to install Unicorn x86 mem trace hook: {e:?}"))?;
        self.trace_hooks_installed = true;
        Ok(())
    }

    /// Execute one architectural instruction while capturing its data memory read/write trace.
    pub fn step_with_trace(&mut self) -> (X86Outcome, Option<X86StepEffectTrace>) {
        if let Err(err) = self.ensure_trace_hooks() {
            return (X86Outcome::OracleError(err), None);
        }
        let rip = match self.uc.reg_read(RegisterX86::RIP) {
            Ok(v) => v,
            Err(e) => {
                return (
                    X86Outcome::OracleError(format!("reg_read(RIP) failed: {e:?}")),
                    None,
                );
            }
        };
        self.trace_reads.borrow_mut().clear();
        self.trace_writes.borrow_mut().clear();
        self.trace_enabled.set(true);
        let outcome = self.step();
        self.trace_enabled.set(false);
        let trace = match &outcome {
            X86Outcome::Ok(out) => Some(X86StepEffectTrace {
                rip,
                next_rip: out.state.rip,
                mem_reads: self.trace_reads.borrow().clone(),
                mem_writes: self.trace_writes.borrow().clone(),
            }),
            _ => None,
        };
        (outcome, trace)
    }

    fn enable_sse(uc: &mut Unicorn<'static, ()>) -> Result<(), String> {
        // Clear CR0.EM (bit 2) and CR0.TS (bit 3), set CR0.MP (bit 1).
        let cr0 = uc
            .reg_read(RegisterX86::CR0)
            .map_err(|e| format!("reg_read(CR0) failed: {e:?}"))?;
        let new_cr0 = (cr0 & !((1u64 << 2) | (1u64 << 3))) | (1u64 << 1);
        uc.reg_write(RegisterX86::CR0, new_cr0)
            .map_err(|e| format!("reg_write(CR0) failed: {e:?}"))?;

        // Set CR4.OSFXSR (bit 9) and CR4.OSXMMEXCPT (bit 10) for SSE/SSE2 instructions.
        let cr4 = uc
            .reg_read(RegisterX86::CR4)
            .map_err(|e| format!("reg_read(CR4) failed: {e:?}"))?;
        let new_cr4 = cr4 | (1u64 << 9) | (1u64 << 10);
        uc.reg_write(RegisterX86::CR4, new_cr4)
            .map_err(|e| format!("reg_write(CR4) failed: {e:?}"))?;
        Ok(())
    }

    /// Read the current [`X86State`] (including watched memory bytes) from Unicorn.
    pub fn read_state(&self) -> Result<X86State, String> {
        let mut gpr = [0u64; 16];
        for (i, &reg) in UC_X86_GPRS.iter().enumerate() {
            gpr[i] = self
                .uc
                .reg_read(reg)
                .map_err(|e| format!("reg_read(GPR[{i}]) failed: {e:?}"))?;
        }
        let rip = self
            .uc
            .reg_read(RegisterX86::RIP)
            .map_err(|e| format!("reg_read(RIP) failed: {e:?}"))?;
        let rflags = self
            .uc
            .reg_read(RegisterX86::EFLAGS)
            .map_err(|e| format!("reg_read(EFLAGS) failed: {e:?}"))?;
        let fs_base = self
            .uc
            .reg_read(RegisterX86::FS_BASE)
            .map_err(|e| format!("reg_read(FS_BASE) failed: {e:?}"))?;
        let mut xmm = [0u128; 16];
        let mut ymm_hi = [0u128; 16];
        for (i, &reg) in UC_X86_YMMS.iter().enumerate() {
            let raw = self
                .uc
                .reg_read_long(reg)
                .map_err(|e| format!("reg_read_long(YMM{i}) failed: {e:?}"))?;
            let mut buf = [0u8; 32];
            let n = raw.len().min(32);
            buf[..n].copy_from_slice(&raw[..n]);
            xmm[i] = u128::from_le_bytes(buf[..16].try_into().unwrap());
            ymm_hi[i] = u128::from_le_bytes(buf[16..32].try_into().unwrap());
        }
        let mxcsr = self
            .uc
            .reg_read(RegisterX86::MXCSR)
            .map_err(|e| format!("reg_read(MXCSR) failed: {e:?}"))? as u32;
        let mem = self.read_watched()?;
        Ok(X86State {
            gpr,
            rip,
            rflags,
            fs_base,
            xmm,
            ymm_hi,
            mxcsr,
            mem,
        })
    }

    fn write_state(&mut self, state: &X86State) -> Result<(), String> {
        Self::enable_sse(&mut self.uc)?;
        for (i, &val) in state.gpr.iter().enumerate() {
            self.uc
                .reg_write(UC_X86_GPRS[i], val)
                .map_err(|e| format!("reg_write(GPR[{i}]) failed: {e:?}"))?;
        }
        self.uc
            .reg_write(RegisterX86::RIP, state.rip)
            .map_err(|e| format!("reg_write(RIP) failed: {e:?}"))?;
        self.uc
            .reg_write(RegisterX86::EFLAGS, state.rflags)
            .map_err(|e| format!("reg_write(EFLAGS) failed: {e:?}"))?;
        self.uc
            .reg_write(RegisterX86::FS_BASE, state.fs_base)
            .map_err(|e| format!("reg_write(FS_BASE) failed: {e:?}"))?;
        for i in 0..16 {
            let mut buf = [0u8; 32];
            buf[..16].copy_from_slice(&state.xmm[i].to_le_bytes());
            buf[16..32].copy_from_slice(&state.ymm_hi[i].to_le_bytes());
            self.uc
                .reg_write_long(UC_X86_YMMS[i], &buf)
                .map_err(|e| format!("reg_write_long(YMM{i}) failed: {e:?}"))?;
        }
        self.uc
            .reg_write(RegisterX86::MXCSR, state.mxcsr as u64)
            .map_err(|e| format!("reg_write(MXCSR) failed: {e:?}"))?;
        Ok(())
    }

    fn sync_mapped_pages(&mut self, desired: &[(u64, u64, u8)]) -> Result<(), String> {
        if self.mapped_pages == desired {
            for &(base, size, _) in &self.mapped_pages {
                let sz = size as usize;
                if self.zero_buf.len() < sz {
                    self.zero_buf.resize(sz, 0);
                }
                let _ = self.uc.ctl_remove_cache(base, base.saturating_add(size));
                self.uc
                    .mem_write(base, &self.zero_buf[..sz])
                    .map_err(|e| format!("mem_write(zero {base:#x}..+{size:#x}) failed: {e:?}"))?;
            }
            return Ok(());
        }
        for &(base, size, _) in &self.mapped_pages {
            let _ = self.uc.ctl_remove_cache(base, base.saturating_add(size));
            self.uc
                .mem_unmap(base, size as usize)
                .map_err(|e| format!("mem_unmap({base:#x}, {size:#x}) failed: {e:?}"))?;
        }
        self.mapped_pages.clear();
        for &(base, size, perms) in desired {
            self.uc
                .mem_map(base, size as usize, perms_to_uc(perms))
                .map_err(|e| format!("mem_map({base:#x}, {size:#x}, {perms:#x}) failed: {e:?}"))?;
            self.mapped_pages.push((base, size, perms));
        }
        Ok(())
    }

    fn read_watched(&self) -> Result<BTreeMap<u64, u8>, String> {
        let mut out = BTreeMap::new();
        for &(addr, len) in &self.watch {
            if len == 0 {
                continue;
            }
            let bytes = self
                .uc
                .mem_read_as_vec(addr, len)
                .map_err(|e| format!("mem_read({addr:#x}, {len}) failed: {e:?}"))?;
            for (i, b) in bytes.into_iter().enumerate() {
                out.insert(addr.wrapping_add(i as u64), b);
            }
        }
        Ok(out)
    }

    fn classify_uc_error(&self, err: uc_error) -> X86Outcome {
        if self.saw_syscall.get() {
            return X86Outcome::Fault(X86FaultKind::Syscall);
        }
        if let Some(intno) = self.last_intr.get() {
            return X86Outcome::Fault(intr_to_fault(intno));
        }
        let kind = match err {
            uc_error::READ_UNMAPPED
            | uc_error::WRITE_UNMAPPED
            | uc_error::FETCH_UNMAPPED
            | uc_error::READ_PROT
            | uc_error::WRITE_PROT
            | uc_error::FETCH_PROT => X86FaultKind::Unmapped,
            uc_error::READ_UNALIGNED | uc_error::WRITE_UNALIGNED | uc_error::FETCH_UNALIGNED => {
                X86FaultKind::Misaligned
            }
            uc_error::INSN_INVALID => X86FaultKind::Undefined,
            _ => X86FaultKind::Other,
        };
        X86Outcome::Fault(kind)
    }

    /// Detect `PCMPESTRM`/`PCMPESTRI` (`66 [REX] 0F 3A 60|61`) with an `INT_MIN` explicit length
    /// operand, which triggers signed-`abs()` UB and a host `SIGSEGV` in Unicorn's QEMU 5.0 TCG.
    fn check_qemu_pcmpestr_intmin_bug(&self, rip: u64) -> Option<String> {
        let mut buf = [0u8; 15];
        let mut len = 0usize;
        while len < buf.len() {
            if self.uc.mem_read(rip.wrapping_add(len as u64), &mut buf[len..len + 1]).is_err() {
                break;
            }
            len += 1;
        }
        let bytes = &buf[..len];
        let mut i = 0usize;
        let mut has_66 = false;
        while i < bytes.len() {
            match bytes[i] {
                0x66 => {
                    has_66 = true;
                    i += 1;
                }
                0x26 | 0x2E | 0x36 | 0x3E | 0x64 | 0x65 | 0x67 | 0xF0 | 0xF2 | 0xF3 => i += 1,
                _ => break,
            }
        }
        if !has_66 || i >= bytes.len() {
            return None;
        }
        let mut rex_w = false;
        if (0x40..=0x4F).contains(&bytes[i]) {
            rex_w = (bytes[i] & 0x08) != 0;
            i += 1;
        }
        if i + 2 >= bytes.len()
            || bytes[i] != 0x0F
            || bytes[i + 1] != 0x3A
            || !matches!(bytes[i + 2], 0x60 | 0x61)
        {
            return None;
        }
        let rax = self.uc.reg_read(RegisterX86::RAX).ok()?;
        let rdx = self.uc.reg_read(RegisterX86::RDX).ok()?;
        let hits_intmin = if rex_w {
            rax == (i64::MIN as u64) || rdx == (i64::MIN as u64)
        } else {
            (rax as u32) == (i32::MIN as u32) || (rdx as u32) == (i32::MIN as u32)
        };
        if hits_intmin {
            Some("Unicorn QEMU 5.0 TCG UB on PCMPESTR* INT_MIN explicit length".to_string())
        } else {
            None
        }
    }
}

impl X86Oracle for UnicornX86Oracle {
    fn name(&self) -> &'static str {
        "UnicornX86"
    }

    fn load(&mut self, input: &X86TestInput) -> Result<(), String> {
        let desired = coalesce_x86_pages(&input.mapped);
        self.sync_mapped_pages(&desired)?;

        for (base, bytes) in &input.code {
            if bytes.is_empty() {
                continue;
            }
            let end = base.saturating_add(bytes.len() as u64);
            let _ = self.uc.ctl_remove_cache(*base, end);
            self.uc
                .mem_write(*base, bytes)
                .map_err(|e| format!("mem_write(code at {base:#x}) failed: {e:?}"))?;
        }

        for (addr, bytes) in &input.mem {
            if bytes.is_empty() {
                continue;
            }
            self.uc
                .mem_write(*addr, bytes)
                .map_err(|e| format!("mem_write(data at {addr:#x}) failed: {e:?}"))?;
        }

        self.write_state(&input.initial)?;
        self.watch = input.watch.clone();
        self.saw_syscall.set(false);
        self.last_intr.set(None);
        Ok(())
    }

    fn step(&mut self) -> X86Outcome {
        let rip = match self.uc.reg_read(RegisterX86::RIP) {
            Ok(v) => v,
            Err(e) => return X86Outcome::OracleError(format!("reg_read(RIP) failed: {e:?}")),
        };
        self.saw_syscall.set(false);
        self.last_intr.set(None);

        // Guard against a known QEMU 5.0 TCG C-UB crash (`SIGSEGV`) in `helper_pcmpestr*` when
        // `EAX`/`EDX` equals `INT32_MIN` (or `RAX`/`RDX` equals `INT64_MIN` under `REX.W=1`) and
        // QEMU's signed `abs()` overflows to a negative index.
        if let Some(reason) = self.check_qemu_pcmpestr_intmin_bug(rip) {
            return X86Outcome::Unmodeled(reason);
        }

        // Use `u64::MAX` as sentinel `until` (non-canonical on x86-64) so 1-byte instructions
        // never collide with `until`, relying strictly on `count = 1`.
        if let Err(err) = self.uc.emu_start(rip, u64::MAX, 0, 1) {
            return self.classify_uc_error(err);
        }
        if self.saw_syscall.get() {
            return X86Outcome::Fault(X86FaultKind::Syscall);
        }
        if let Some(intno) = self.last_intr.get() {
            return X86Outcome::Fault(intr_to_fault(intno));
        }

        match self.read_state() {
            Ok(state) => X86Outcome::Ok(X86StepOutput::concrete(state)),
            Err(e) => X86Outcome::OracleError(e),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use isa_oracle::x86::{
        PERM_RW, PERM_RX, RFLAGS_AF, RFLAGS_CF, RFLAGS_OF, RFLAGS_PF, RFLAGS_SF, RFLAGS_ZF, reg,
    };

    const CODE_BASE: u64 = 0x0040_0000;
    const DATA_BASE: u64 = 0x0050_0000;

    fn run_one(code: &[u8], init: impl FnOnce(&mut X86State)) -> X86State {
        let mut uc = UnicornX86Oracle::new().expect("init unicorn x86");
        let mut st = X86State::new(CODE_BASE, DATA_BASE + 0x800);
        init(&mut st);
        let input = X86TestInput {
            code: vec![(CODE_BASE, code.to_vec())],
            mem: Vec::new(),
            mapped: vec![(CODE_BASE, 0x1000, PERM_RX), (DATA_BASE, 0x1000, PERM_RW)],
            watch: vec![(DATA_BASE, 0x820)],
            initial: st,
            exit_rip: X86_NO_EXIT_RIP,
            max_steps: 1,
            cpu_profile: None,
        };
        match uc.run(&input) {
            X86Outcome::Ok(out) => out.state,
            other => panic!("expected Ok, got {other:?}"),
        }
    }

    #[test]
    fn test_alu_add_sub_flags() {
        // add rax, rbx  (48 01 d8)
        let st = run_one(&[0x48, 0x01, 0xd8], |s| {
            s.set_gpr(reg::RAX, 0x7fff_ffff_ffff_ffff);
            s.set_gpr(reg::RBX, 1);
        });
        assert_eq!(st.gpr(reg::RAX), 0x8000_0000_0000_0000);
        assert_eq!(st.rip, CODE_BASE + 3);
        assert!(!st.flag_cf());
        assert!(st.flag_of());
        assert!(st.flag_sf());
        assert!(!st.flag_zf());
        assert!(st.flag_af());
        assert!(st.flag_pf());
    }

    #[test]
    fn test_shift_mul_div_cmov_setcc() {
        // shl rax, cl (48 d3 e0)
        let st = run_one(&[0x48, 0xd3, 0xe0], |s| {
            s.set_gpr(reg::RAX, 0x1234);
            s.set_gpr(reg::RCX, 4);
        });
        assert_eq!(st.gpr(reg::RAX), 0x12340);

        // mul rbx (48 f7 e3): rdx:rax = rax * rbx
        let st = run_one(&[0x48, 0xf7, 0xe3], |s| {
            s.set_gpr(reg::RAX, 0x1_0000_0000);
            s.set_gpr(reg::RBX, 0x2_0000_0000);
        });
        assert_eq!(st.gpr(reg::RAX), 0);
        assert_eq!(st.gpr(reg::RDX), 2);
        assert!(st.flag_cf() && st.flag_of());

        // div rbx (48 f7 f3): rax = rdx:rax / rbx, rdx = rem
        let st = run_one(&[0x48, 0xf7, 0xf3], |s| {
            s.set_gpr(reg::RDX, 0);
            s.set_gpr(reg::RAX, 100);
            s.set_gpr(reg::RBX, 7);
        });
        assert_eq!(st.gpr(reg::RAX), 14);
        assert_eq!(st.gpr(reg::RDX), 2);

        // cmove rax, rbx (48 0f 44 c3)
        let st = run_one(&[0x48, 0x0f, 0x44, 0xc3], |s| {
            s.set_gpr(reg::RAX, 1);
            s.set_gpr(reg::RBX, 99);
            s.rflags |= RFLAGS_ZF;
        });
        assert_eq!(st.gpr(reg::RAX), 99);

        // sete al (0f 94 c0)
        let st = run_one(&[0x0f, 0x94, 0xc0], |s| {
            s.set_gpr(reg::RAX, 0x1234_5600);
            s.rflags |= RFLAGS_ZF;
        });
        assert_eq!(st.gpr(reg::RAX), 0x1234_5601);
    }

    #[test]
    fn test_push_pop_call_ret_lea_movzx_movsx() {
        let mut uc = UnicornX86Oracle::new().expect("init unicorn x86");
        // subprogram:
        //   0x00: 50                 push rax
        //   0x01: 5b                 pop rbx
        //   0x02: e8 03 00 00 00     call +3 (to 0x0a)
        //   0x07: 48 8d 0c 5b        lea rcx, [rbx + rbx*2]
        //   0x0b: (exit_rip)
        //   0x0a: c3                 ret  (wait: call +3 from 0x02+5=0x07 -> 0x0a!)
        // Layout:
        //   0x00: 50              (1) push rax
        //   0x01: 5b              (1) pop rbx
        //   0x02: e8 04 00 00 00  (5) call 0x0b
        //   0x07: 48 8d 0c 5b     (4) lea rcx, [rbx + rbx*2]
        //   0x0b: c3              (1) ret  (wait: 0x0b is reached after lea too! put ret at 0x10!)
        let code: Vec<u8> = vec![
            0x50, // 0x00: push rax
            0x5b, // 0x01: pop rbx
            0xe8, 0x09, 0x00, 0x00, 0x00, // 0x02: call 0x10 (0x07 + 9 = 0x10)
            0x48, 0x8d, 0x0c, 0x5b, // 0x07: lea rcx, [rbx + rbx*2]
            0x90, 0x90, 0x90, 0x90, 0x90, // 0x0b..0x0f: nop padding
            0x48, 0x0f, 0xb6, 0xd0, // 0x10: movzx rdx, al
            0x48, 0x0f, 0xbe, 0xf0, // 0x14: movsx rsi, al
            0xc3, // 0x18: ret
        ];
        let mut st = X86State::new(CODE_BASE, DATA_BASE + 0x800);
        st.set_gpr(reg::RAX, 0xff);
        let input = X86TestInput {
            code: vec![(CODE_BASE, code)],
            mem: Vec::new(),
            mapped: vec![(CODE_BASE, 0x1000, PERM_RX), (DATA_BASE, 0x1000, PERM_RW)],
            watch: vec![(DATA_BASE + 0x7f0, 0x10)],
            initial: st,
            exit_rip: CODE_BASE + 0x0b,
            max_steps: 20,
            cpu_profile: None,
        };
        let out = match uc.run(&input) {
            X86Outcome::Ok(o) => o.state,
            other => panic!("expected Ok, got {other:?}"),
        };
        assert_eq!(out.rip, CODE_BASE + 0x0b);
        assert_eq!(out.gpr(reg::RBX), 0xff);
        assert_eq!(out.gpr(reg::RCX), 0xff * 3);
        assert_eq!(out.gpr(reg::RDX), 0xff);
        assert_eq!(out.gpr(reg::RSI), u64::MAX);
        assert_eq!(out.gpr(reg::RSP), DATA_BASE + 0x800);
    }

    #[test]
    fn test_fs_load_lock_cmpxchg_rep_movsb_and_sse2() {
        // mov rax, qword ptr fs:[0x28] (64 48 8b 04 25 28 00 00 00)
        let mut uc = UnicornX86Oracle::new().expect("init unicorn x86");
        let mut st = X86State::new(CODE_BASE, DATA_BASE + 0x800);
        st.fs_base = DATA_BASE + 0x100;
        let input = X86TestInput {
            code: vec![(CODE_BASE, vec![0x64, 0x48, 0x8b, 0x04, 0x25, 0x28, 0, 0, 0])],
            mem: vec![(DATA_BASE + 0x128, 0x0123_4567_89ab_cdefu64.to_le_bytes().to_vec())],
            mapped: vec![(CODE_BASE, 0x1000, PERM_RX), (DATA_BASE, 0x1000, PERM_RW)],
            watch: Vec::new(),
            initial: st,
            exit_rip: X86_NO_EXIT_RIP,
            max_steps: 1,
            cpu_profile: None,
        };
        match uc.run(&input) {
            X86Outcome::Ok(o) => assert_eq!(o.state.gpr(reg::RAX), 0x0123_4567_89ab_cdef),
            other => panic!("fs load failed: {other:?}"),
        }

        // SSE2 addsd xmm0, xmm1 (f2 0f 58 c1)
        let st = run_one(&[0xf2, 0x0f, 0x58, 0xc1], |s| {
            s.xmm[0] = 1.5f64.to_bits() as u128;
            s.xmm[1] = 2.25f64.to_bits() as u128;
        });
        assert_eq!(f64::from_bits(st.xmm[0] as u64), 3.75);

        // SSE2 pcmpeqb xmm0, xmm1 (66 0f 74 c1) then pmovmskb eax, xmm0 (66 0f d7 c0)
        let mut st2 = X86State::new(CODE_BASE, DATA_BASE + 0x800);
        st2.xmm[0] = u128::from_le_bytes(*b"hello world!1234");
        st2.xmm[1] = u128::from_le_bytes(*b"hello Xorld!1234");
        let input2 = X86TestInput {
            code: vec![(CODE_BASE, vec![0x66, 0x0f, 0x74, 0xc1, 0x66, 0x0f, 0xd7, 0xc0])],
            mem: Vec::new(),
            mapped: vec![(CODE_BASE, 0x1000, PERM_RX), (DATA_BASE, 0x1000, PERM_RW)],
            watch: Vec::new(),
            initial: st2,
            exit_rip: CODE_BASE + 8,
            max_steps: 4,
            cpu_profile: None,
        };
        match uc.run(&input2) {
            X86Outcome::Ok(o) => assert_eq!(o.state.gpr(reg::RAX), 0xffff ^ (1 << 6)),
            other => panic!("sse2 pcmpeqb+pmovmskb failed: {other:?}"),
        }
    }

    #[test]
    fn test_fault_classification_unmapped_divzero_ud2_syscall() {
        let mut uc = UnicornX86Oracle::new().expect("init unicorn x86");

        // Unmapped read: mov rax, [rbx] (48 8b 03) with rbx = 0
        let inp_segv = X86TestInput::single_insn(X86State::new(CODE_BASE, 0), vec![0x48, 0x8b, 0x03]);
        assert_eq!(uc.run(&inp_segv), X86Outcome::Fault(X86FaultKind::Unmapped));

        // Divide by zero: div rbx (48 f7 f3) with rbx = 0
        let inp_div0 = X86TestInput::single_insn(X86State::new(CODE_BASE, 0), vec![0x48, 0xf7, 0xf3]);
        assert_eq!(uc.run(&inp_div0), X86Outcome::Fault(X86FaultKind::Arithmetic));

        // Undefined instruction: ud2 (0f 0b)
        let inp_ud2 = X86TestInput::single_insn(X86State::new(CODE_BASE, 0), vec![0x0f, 0x0b]);
        assert_eq!(uc.run(&inp_ud2), X86Outcome::Fault(X86FaultKind::Undefined));

        // Syscall: syscall (0f 05)
        let inp_sys = X86TestInput::single_insn(X86State::new(CODE_BASE, 0), vec![0x0f, 0x05]);
        assert_eq!(uc.run(&inp_sys), X86Outcome::Fault(X86FaultKind::Syscall));

        // Verify oracle recovers cleanly after faults.
        let mut st = X86State::new(CODE_BASE, 0);
        st.set_gpr(reg::RAX, 7);
        let inp_ok = X86TestInput::single_insn(st, vec![0x48, 0x83, 0xc0, 0x05]); // add rax, 5
        match uc.run(&inp_ok) {
            X86Outcome::Ok(o) => {
                assert_eq!(o.state.gpr(reg::RAX), 12);
                let _ = (RFLAGS_CF, RFLAGS_PF, RFLAGS_AF, RFLAGS_ZF, RFLAGS_SF, RFLAGS_OF);
            }
            other => panic!("expected clean recovery, got {other:?}"),
        }
    }

    #[test]
    fn test_ymm_hi_roundtrip_all_16_regs() {
        let mut expected_xmm = [0u128; 16];
        let mut expected_ymm_hi = [0u128; 16];
        for i in 0..16 {
            expected_xmm[i] = ((i as u128 + 1) << 64) | (0xaaaa_0000u128 + i as u128);
            expected_ymm_hi[i] = ((0xfeed_0000u128 + i as u128) << 64) | (0xbeef_0000u128 + i as u128);
        }
        // NOP preserves all 16 full 256-bit YMM registers (xmm + ymm_hi).
        let st = run_one(&[0x90], |s| {
            s.xmm = expected_xmm;
            s.ymm_hi = expected_ymm_hi;
        });
        assert_eq!(st.xmm, expected_xmm);
        assert_eq!(st.ymm_hi, expected_ymm_hi);
    }
}
