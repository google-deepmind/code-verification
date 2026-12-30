// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Safe Rust interface to the MIT-licensed `shina-lab/sail-x86` formal x86-64 ISA simulator
//! (`[TEST ONLY]`).
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[TEST ONLY]` (wraps the formal `shina-lab/sail-x86` C++ model behind
//!   [`isa_oracle::x86::X86Oracle`] for differential testing of `X86/Trusted/ISA/`).
//! - **Purpose:** Owns all C++ FFI (`csrc/sail_x86_ffi.cpp`) internally behind a safe,
//!   pointer-free Rust API:
//!   - [`SailX86Simulator`]: RAII handle to an isolated `x86::Model` instance with virtual
//!     4-level identity paging (`CPL=3`, `CR0.PG=1`, `EFER.NXE=1`) enforcing `R`/`W`/`X` page
//!     permissions and optional per-step memory access trace recording.
//!   - [`SailX86Oracle`]: Stateful [`X86Oracle`] implementation (plus [`SailX86Oracle::step_with_trace`])
//!     plugging into the uniform x86-64 differential testing harness alongside `UnicornX86Oracle`,
//!     `NativeX86Oracle`, and `LeanX86Oracle`.

use std::collections::BTreeMap;
use std::ffi::c_void;
use std::sync::{Mutex, MutexGuard};

static SAIL_X86_LOCK: Mutex<()> = Mutex::new(());

pub use isa_oracle::MemAccess;
pub use isa_oracle::x86::{
    MXCSR_DEFAULT, PERM_EXEC, PERM_READ, PERM_WRITE, RFLAGS_DEFAULT, X86FaultKind, X86Oracle,
    X86Outcome, X86State, X86StepEffectTrace, X86StepOutput, X86TestInput, X86_NO_EXIT_RIP,
    X86_PAGE_SIZE, coalesce_x86_pages,
};

// Step status codes returned by `sail_x86_step`.
const STEP_OK: i32 = 0;
const STEP_FAULT: i32 = 1;
const STEP_SYSCALL: i32 = 2;
const STEP_HALTED: i32 = 3;

unsafe extern "C" {
    fn sail_x86_new() -> *mut c_void;
    fn sail_x86_free(handle: *mut c_void);
    fn sail_x86_clear_mem(handle: *mut c_void);
    fn sail_x86_map_region(handle: *mut c_void, base: u64, size: u64, perms: u8) -> i32;
    fn sail_x86_finalize_page_tables(handle: *mut c_void) -> i32;
    fn sail_x86_write_mem(handle: *mut c_void, addr: u64, buf: *const u8, len: usize) -> i32;
    fn sail_x86_read_mem(handle: *mut c_void, addr: u64, buf: *mut u8, len: usize) -> i32;
    fn sail_x86_reset_state(
        handle: *mut c_void,
        gpr: *const u64,
        rip: u64,
        rflags: u64,
        fs_base: u64,
        xmm_lo: *const u64,
        xmm_hi: *const u64,
        mxcsr: u32,
    );
    fn sail_x86_read_state(
        handle: *mut c_void,
        gpr: *mut u64,
        rip: *mut u64,
        rflags: *mut u64,
        fs_base: *mut u64,
        xmm_lo: *mut u64,
        xmm_hi: *mut u64,
        mxcsr: *mut u32,
    );
    fn sail_x86_step(handle: *mut c_void, out_fault_vec: *mut i32, trace_enabled: i32) -> i32;
    fn sail_x86_trace_counts(handle: *mut c_void, n_reads: *mut usize, n_writes: *mut usize);
    fn sail_x86_trace_read(handle: *mut c_void, idx: usize, addr: *mut u64, bytes: *mut u64);
    fn sail_x86_trace_write(handle: *mut c_void, idx: usize, addr: *mut u64, bytes: *mut u64);
}

fn fault_vector_to_kind(vec: i32) -> X86FaultKind {
    match vec {
        0 | 4 | 19 => X86FaultKind::Arithmetic, // #DE, #OF, #XM
        3 => X86FaultKind::Trap,                // #BP (INT3)
        6 => X86FaultKind::Undefined,           // #UD
        14 => X86FaultKind::Unmapped,           // #PF
        17 => X86FaultKind::Misaligned,         // #AC
        _ => X86FaultKind::Other,               // #GP (13), #SS (12), etc.
    }
}

/// Safe RAII handle to an isolated `shina-lab/sail-x86` C++ `x86::Model` instance.
///
/// Serializes process-wide Sail C runtime initialization/teardown (`setup_rts`/`cleanup_rts`)
/// via an internal mutex, mirroring `tools/sail-aarch64`.
pub struct SailX86Simulator {
    handle: *mut c_void,
    _guard: MutexGuard<'static, ()>,
}

// `SailX86Simulator` holds the process-global Sail RTS lock for its lifetime.
unsafe impl Send for SailX86Simulator {}

impl SailX86Simulator {
    /// Allocate and initialize a fresh Sail x86-64 simulator instance.
    pub fn new() -> Result<Self, String> {
        let guard = SAIL_X86_LOCK
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        let handle = unsafe { sail_x86_new() };
        if handle.is_null() {
            return Err("sail_x86_new returned null".to_string());
        }
        Ok(Self {
            handle,
            _guard: guard,
        })
    }

    /// Clear all mapped pages and synthetic page tables.
    pub fn clear_mem(&mut self) {
        unsafe { sail_x86_clear_mem(self.handle) };
    }

    /// Map a 4 KiB-aligned virtual region `[base, base + size)` with permission mask `perms`.
    pub fn map_region(&mut self, base: u64, size: u64, perms: u8) -> Result<(), String> {
        let rc = unsafe { sail_x86_map_region(self.handle, base, size, perms) };
        if rc != 0 {
            return Err(format!(
                "sail_x86_map_region({base:#x}, {size:#x}, {perms:#x}) failed with rc={rc}"
            ));
        }
        Ok(())
    }

    /// Commit synthetic 4-level identity page tables for all mapped regions into `CR3`.
    pub fn finalize_page_tables(&mut self) -> Result<(), String> {
        let rc = unsafe { sail_x86_finalize_page_tables(self.handle) };
        if rc != 0 {
            return Err(format!("sail_x86_finalize_page_tables failed with rc={rc}"));
        }
        Ok(())
    }

    /// Write raw bytes into mapped guest memory (bypasses `PERM_WRITE` for test setup).
    pub fn write_mem(&mut self, addr: u64, data: &[u8]) -> Result<(), String> {
        if data.is_empty() {
            return Ok(());
        }
        let rc = unsafe { sail_x86_write_mem(self.handle, addr, data.as_ptr(), data.len()) };
        if rc != 0 {
            return Err(format!(
                "sail_x86_write_mem({addr:#x}, len={}) failed with rc={rc}",
                data.len()
            ));
        }
        Ok(())
    }

    /// Read raw bytes from mapped guest memory.
    pub fn read_mem(&self, addr: u64, len: usize) -> Result<Vec<u8>, String> {
        let mut buf = vec![0u8; len];
        if len == 0 {
            return Ok(buf);
        }
        let rc = unsafe { sail_x86_read_mem(self.handle, addr, buf.as_mut_ptr(), len) };
        if rc != 0 {
            return Err(format!(
                "sail_x86_read_mem({addr:#x}, len={len}) failed with rc={rc}"
            ));
        }
        Ok(buf)
    }

    /// Reset CPU registers to `state` in 64-bit CPL=3 long mode with SSE/FXSR/BMI1/LZCNT/POPCNT.
    pub fn reset_state(&mut self, state: &X86State) {
        let mut xmm_lo = [0u64; 16];
        let mut xmm_hi = [0u64; 16];
        for i in 0..16 {
            xmm_lo[i] = state.xmm[i] as u64;
            xmm_hi[i] = (state.xmm[i] >> 64) as u64;
        }
        unsafe {
            sail_x86_reset_state(
                self.handle,
                state.gpr.as_ptr(),
                state.rip,
                state.rflags,
                state.fs_base,
                xmm_lo.as_ptr(),
                xmm_hi.as_ptr(),
                state.mxcsr,
            );
        }
    }

    /// Read architectural register state (`mem` left empty; populate via watched spans).
    pub fn read_regs(&self) -> X86State {
        let mut gpr = [0u64; 16];
        let mut rip = 0u64;
        let mut rflags = 0u64;
        let mut fs_base = 0u64;
        let mut xmm_lo = [0u64; 16];
        let mut xmm_hi = [0u64; 16];
        let mut mxcsr = 0u32;
        unsafe {
            sail_x86_read_state(
                self.handle,
                gpr.as_mut_ptr(),
                &mut rip,
                &mut rflags,
                &mut fs_base,
                xmm_lo.as_mut_ptr(),
                xmm_hi.as_mut_ptr(),
                &mut mxcsr,
            );
        }
        let mut xmm = [0u128; 16];
        for i in 0..16 {
            xmm[i] = ((xmm_hi[i] as u128) << 64) | (xmm_lo[i] as u128);
        }
        X86State {
            gpr,
            rip,
            rflags,
            fs_base,
            xmm,
            ymm_hi: [0; 16],
            mxcsr,
            mem: BTreeMap::new(),
        }
    }

    /// Execute one architectural instruction, optionally capturing data memory accesses.
    pub fn step_raw(&mut self, trace_enabled: bool) -> (i32, i32) {
        let mut fault_vec = -1i32;
        let status = unsafe {
            sail_x86_step(
                self.handle,
                &mut fault_vec,
                if trace_enabled { 1 } else { 0 },
            )
        };
        (status, fault_vec)
    }

    /// Read the data memory read/write trace recorded during the last `step_raw(true)` call.
    pub fn take_mem_trace(&self) -> (Vec<MemAccess>, Vec<MemAccess>) {
        let mut n_reads = 0usize;
        let mut n_writes = 0usize;
        unsafe { sail_x86_trace_counts(self.handle, &mut n_reads, &mut n_writes) };
        let mut reads = Vec::with_capacity(n_reads);
        for i in 0..n_reads {
            let mut addr = 0u64;
            let mut bytes = 0u64;
            unsafe { sail_x86_trace_read(self.handle, i, &mut addr, &mut bytes) };
            reads.push(MemAccess { addr, bytes });
        }
        let mut writes = Vec::with_capacity(n_writes);
        for i in 0..n_writes {
            let mut addr = 0u64;
            let mut bytes = 0u64;
            unsafe { sail_x86_trace_write(self.handle, i, &mut addr, &mut bytes) };
            writes.push(MemAccess { addr, bytes });
        }
        (reads, writes)
    }
}

impl Drop for SailX86Simulator {
    fn drop(&mut self) {
        if !self.handle.is_null() {
            unsafe { sail_x86_free(self.handle) };
            self.handle = std::ptr::null_mut();
        }
    }
}

/// Stateful [`X86Oracle`] backed by the formal `shina-lab/sail-x86` model.
pub struct SailX86Oracle {
    sim: SailX86Simulator,
    watch: Vec<(u64, usize)>,
}

impl SailX86Oracle {
    /// Create a new [`SailX86Oracle`] instance.
    pub fn new() -> Result<Self, String> {
        Ok(Self {
            sim: SailX86Simulator::new()?,
            watch: Vec::new(),
        })
    }

    fn read_state_with_watch(&self) -> Result<X86State, String> {
        let mut st = self.sim.read_regs();
        for &(addr, len) in &self.watch {
            if len == 0 {
                continue;
            }
            let bytes = self.sim.read_mem(addr, len)?;
            for (i, b) in bytes.into_iter().enumerate() {
                st.mem.insert(addr.wrapping_add(i as u64), b);
            }
        }
        Ok(st)
    }

    /// Execute one architectural instruction while capturing its data memory read/write trace.
    pub fn step_with_trace(&mut self) -> (X86Outcome, Option<X86StepEffectTrace>) {
        let rip_before = self.sim.read_regs().rip;
        let (status, fault_vec) = self.sim.step_raw(true);
        let outcome = self.decode_step_status(status, fault_vec);
        let trace = match &outcome {
            X86Outcome::Ok(out) => {
                let (mem_reads, mem_writes) = self.sim.take_mem_trace();
                Some(X86StepEffectTrace {
                    rip: rip_before,
                    next_rip: out.state.rip,
                    mem_reads,
                    mem_writes,
                })
            }
            _ => None,
        };
        (outcome, trace)
    }

    fn decode_step_status(&self, status: i32, fault_vec: i32) -> X86Outcome {
        match status {
            STEP_OK => match self.read_state_with_watch() {
                Ok(st) => X86Outcome::Ok(X86StepOutput::concrete(st)),
                Err(e) => X86Outcome::OracleError(e),
            },
            STEP_FAULT => X86Outcome::Fault(fault_vector_to_kind(fault_vec)),
            STEP_SYSCALL => X86Outcome::Fault(X86FaultKind::Syscall),
            STEP_HALTED => X86Outcome::Fault(X86FaultKind::Other),
            other => X86Outcome::OracleError(format!("unexpected sail_x86_step status {other}")),
        }
    }
}

impl X86Oracle for SailX86Oracle {
    fn name(&self) -> &'static str {
        "SailX86"
    }

    fn load(&mut self, input: &X86TestInput) -> Result<(), String> {
        self.sim.clear_mem();
        let pages = coalesce_x86_pages(&input.mapped);
        for &(base, size, perms) in &pages {
            self.sim.map_region(base, size, perms)?;
        }
        self.sim.finalize_page_tables()?;

        for (base, bytes) in &input.code {
            self.sim.write_mem(*base, bytes)?;
        }
        for (addr, bytes) in &input.mem {
            self.sim.write_mem(*addr, bytes)?;
        }

        self.sim.reset_state(&input.initial);
        self.watch = input.watch.clone();
        Ok(())
    }

    fn step(&mut self) -> X86Outcome {
        let (status, fault_vec) = self.sim.step_raw(false);
        self.decode_step_status(status, fault_vec)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use isa_oracle::x86::{PERM_RW, PERM_RX, RFLAGS_CF, RFLAGS_OF, RFLAGS_ZF, reg};

    const CODE_BASE: u64 = 0x0040_0000;
    const DATA_BASE: u64 = 0x0050_0000;

    fn run_one(code: &[u8], init: impl FnOnce(&mut X86State)) -> X86Outcome {
        let mut oracle = SailX86Oracle::new().expect("init SailX86Oracle");
        let mut st = X86State::new(CODE_BASE, DATA_BASE + 0x800);
        init(&mut st);
        let input = X86TestInput {
            code: vec![(CODE_BASE, code.to_vec())],
            mem: Vec::new(),
            mapped: vec![(CODE_BASE, 0x1000, PERM_RX), (DATA_BASE, 0x1000, PERM_RW)],
            watch: vec![(DATA_BASE, 0x100), (DATA_BASE + 0x7e0, 0x40)],
            initial: st,
            exit_rip: X86_NO_EXIT_RIP,
            max_steps: 1,
            cpu_profile: None,
        };
        oracle.run(&input)
    }

    #[test]
    fn test_sail_x86_alu_flags_and_partial_regs() {
        // add rax, rbx (48 01 D8)
        let out = run_one(&[0x48, 0x01, 0xD8], |st| {
            st.set_gpr(reg::RAX, 0x7fff_ffff_ffff_ffff);
            st.set_gpr(reg::RBX, 1);
        });
        let st = match out {
            X86Outcome::Ok(o) => o.state,
            other => panic!("expected Ok, got {other:?}"),
        };
        assert_eq!(st.gpr(reg::RAX), 0x8000_0000_0000_0000);
        assert_eq!(st.rip, CODE_BASE + 3);
        assert!(st.flag_of());
        assert!(!st.flag_cf());

        // 32-bit mov eax, ebx (89 D8) zeroes upper 32 bits
        let out = run_one(&[0x89, 0xD8], |st| {
            st.set_gpr(reg::RAX, 0xdead_beef_1111_2222);
            st.set_gpr(reg::RBX, 0xffff_ffff_1234_5678);
        });
        let st = match out {
            X86Outcome::Ok(o) => o.state,
            other => panic!("expected Ok, got {other:?}"),
        };
        assert_eq!(st.gpr(reg::RAX), 0x0000_0000_1234_5678);
    }

    #[test]
    fn test_sail_x86_faults_and_mem_perms() {
        // #DE: div rcx with rcx = 0 (48 F7 F1)
        assert_eq!(
            run_one(&[0x48, 0xF7, 0xF1], |st| st.set_gpr(reg::RCX, 0)),
            X86Outcome::Fault(X86FaultKind::Arithmetic)
        );
        // #UD: ud2 (0F 0B)
        assert_eq!(
            run_one(&[0x0F, 0x0B], |_| {}),
            X86Outcome::Fault(X86FaultKind::Undefined)
        );
        // SYSCALL (0F 05)
        assert_eq!(
            run_one(&[0x0F, 0x05], |_| {}),
            X86Outcome::Fault(X86FaultKind::Syscall)
        );
        // #PF: unmapped load mov rax, [rax] with rax = 0x1000 (48 8B 00)
        assert_eq!(
            run_one(&[0x48, 0x8B, 0x00], |st| st.set_gpr(reg::RAX, 0x1000)),
            X86Outcome::Fault(X86FaultKind::Unmapped)
        );
        // #PF: write to RX code page mov [rax], rbx (48 89 18)
        assert_eq!(
            run_one(&[0x48, 0x89, 0x18], |st| st.set_gpr(reg::RAX, CODE_BASE + 0x100)),
            X86Outcome::Fault(X86FaultKind::Unmapped)
        );
        // #GP: unaligned movdqa xmm0, [rbx+1] (66 0F 6F 43 01)
        assert_eq!(
            run_one(&[0x66, 0x0F, 0x6F, 0x43, 0x01], |st| {
                st.set_gpr(reg::RBX, DATA_BASE);
            }),
            X86Outcome::Fault(X86FaultKind::Other)
        );
        // #GP: privileged HLT at CPL=3 (F4)
        assert_eq!(
            run_one(&[0xF4], |_| {}),
            X86Outcome::Fault(X86FaultKind::Other)
        );
    }

    #[test]
    fn test_sail_x86_sse_fs_and_trace() {
        // paddd xmm0, xmm1 (66 0F FE C1)
        let out = run_one(&[0x66, 0x0F, 0xFE, 0xC1], |st| {
            st.xmm[0] = 0x0000_0001_0000_0002_0000_0003_0000_0004;
            st.xmm[1] = 0x0000_0010_0000_0020_0000_0030_0000_0040;
        });
        let st = match out {
            X86Outcome::Ok(o) => o.state,
            other => panic!("expected Ok, got {other:?}"),
        };
        assert_eq!(st.xmm[0], 0x0000_0011_0000_0022_0000_0033_0000_0044);

        // FS: load `mov rax, fs:[0x10]` (64 48 8B 04 25 10 00 00 00) + trace check
        let mut oracle = SailX86Oracle::new().expect("init SailX86Oracle");
        let mut st = X86State::new(CODE_BASE, DATA_BASE + 0x800);
        st.fs_base = DATA_BASE;
        let input = X86TestInput {
            code: vec![(
                CODE_BASE,
                vec![0x64, 0x48, 0x8B, 0x04, 0x25, 0x10, 0x00, 0x00, 0x00],
            )],
            mem: vec![(DATA_BASE + 0x10, 0x1122_3344_5566_7788u64.to_le_bytes().to_vec())],
            mapped: vec![(CODE_BASE, 0x1000, PERM_RX), (DATA_BASE, 0x1000, PERM_RW)],
            watch: vec![(DATA_BASE, 0x20)],
            initial: st,
            exit_rip: X86_NO_EXIT_RIP,
            max_steps: 1,
            cpu_profile: None,
        };
        oracle.load(&input).unwrap();
        let (out, trace) = oracle.step_with_trace();
        match out {
            X86Outcome::Ok(o) => assert_eq!(o.state.gpr(reg::RAX), 0x1122_3344_5566_7788),
            other => panic!("expected Ok, got {other:?}"),
        }
        let tr = trace.expect("trace");
        assert_eq!(tr.rip, CODE_BASE);
        assert_eq!(tr.next_rip, CODE_BASE + 9);
        assert!(tr.mem_reads.iter().any(|a| a.addr == DATA_BASE + 0x10 && a.bytes == 8));
        let _ = (RFLAGS_ZF, RFLAGS_OF, RFLAGS_CF);
    }
}
