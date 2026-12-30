// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Reusable `qemu-x86_64 -cpu max` differential oracle for x86-64 extensions not present on host
//! silicon (such as `GFNI` and `AVX-512`) (`[TEST ONLY]`).
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[TEST ONLY]` (runs isolated x86-64 instruction snippets under user-mode
//!   `qemu-x86_64 -cpu max` without requiring an external C compiler or linker).
//! - **How It Works:** Synthesizes a minimal static x86-64 `ET_EXEC` ELF64 binary directly in
//!   memory with three `PT_LOAD` segments matching `x86_suite`'s fixed virtual memory map:
//!   - `0x3ff000..0x402000` (`PF_R | PF_X`): ELF64 headers, register-load/save trampoline, and the
//!     instruction bytes under test placed at exact [`X86_CODE_BASE`] (`0x400000`).
//!   - `0x500000..0x504000` (`PF_R | PF_W`): exact [`X86_DATA_BASE`]..`X86_DATA_BASE + X86_DATA_LEN`
//!     guest data page (leaving `0x504000` genuinely unmapped for boundary `#PF` checks).
//!   - `0x510000..0x511000` (`PF_R | PF_W`): runner scratch page holding initial `YMM0..YMM15`,
//!     `RAX..R15`, `MXCSR`, and the output dump buffer written to stdout via `SYS_write`.
//! - Supports clean fault classification (`SIGSEGV` -> [`X86FaultKind::Unmapped`], `SIGILL` ->
//!   [`X86FaultKind::Undefined`], `SIGFPE` -> [`X86FaultKind::DivideError`]) and full 256-bit
//!   `YMM0..YMM15` (`xmm` + `ymm_hi`), `RAX..R15`, `MXCSR`, and watched memory comparison.

use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, bail};
use isa_oracle::x86::{
    X86FaultKind, X86Outcome, X86State, X86StepOutput, X86TestInput,
};
use tempfile::TempDir;

use crate::x86_suite::{X86_CODE_BASE, X86_DATA_BASE, X86_DATA_LEN};

/// Base virtual address of the RX code/header segment (`PT_LOAD 0`).
const SEG0_VADDR: u64 = 0x0000_0000_003f_f000;
/// Size of `PT_LOAD 0` (`0x3ff000..0x402000`; covers ELF headers, trampoline, and `X86_CODE_BASE`).
const SEG0_SIZE: usize = 0x3000;
/// File offset of `PT_LOAD 1` (`X86_DATA_BASE`, 16 KiB).
const SEG1_OFF: usize = SEG0_SIZE;
/// Size of `PT_LOAD 1` (`X86_DATA_LEN` = 16 KiB).
const SEG1_SIZE: usize = X86_DATA_LEN as usize;
/// Base virtual address of `PT_LOAD 2` (runner scratch page, well separated from `X86_DATA_BASE`).
const SCRATCH_BASE: u64 = 0x0000_0000_0051_0000;
/// File offset of `PT_LOAD 2`.
const SEG2_OFF: usize = SEG1_OFF + SEG1_SIZE;
/// Size of `PT_LOAD 2` (4 KiB).
const SEG2_SIZE: usize = 0x1000;
/// Total synthesized static ELF64 file size (32 KiB).
const ELF_TOTAL_SIZE: usize = SEG2_OFF + SEG2_SIZE;

/// Virtual address of `_start` prologue inside `PT_LOAD 0`.
const ENTRY_VADDR: u64 = SEG0_VADDR + 0x200;
/// Virtual address of the post-test epilogue inside `PT_LOAD 0`.
const EPILOGUE_VADDR: u64 = SEG0_VADDR + 0x600;

// Offsets inside `SCRATCH_BASE` (`0x510000`):
const INIT_YMM_OFF: usize = 0x000; // 16 * 32 = 512 bytes (`0x000..0x200`)
const INIT_GPR_OFF: usize = 0x200; // 16 * 8  = 128 bytes (`0x200..0x280`)
const INIT_MXCSR_OFF: usize = 0x280; // 4 bytes (`0x280..0x284`)
const OUT_BUF_OFF: usize = 0x400;
const OUT_GPR_OFF: usize = OUT_BUF_OFF; // 16 * 8 = 128 bytes (`0x400..0x480`)
const OUT_MXCSR_OFF: usize = OUT_BUF_OFF + 0x80; // 4 bytes (`0x480..0x484`)
const OUT_YMM_OFF: usize = OUT_BUF_OFF + 0xa0; // 16 * 32 = 512 bytes (`0x4a0..0x6a0`)
/// Size of the register dump block written to stdout (`0x2a0` = 672 bytes).
const OUT_REG_LEN: usize = 0x2a0;
/// Total stdout bytes emitted on clean completion: register dump + full 16 KiB data region.
const OUT_TOTAL_LEN: usize = OUT_REG_LEN + SEG1_SIZE;

/// Reusable `qemu-x86_64 -cpu max` runner backed by in-memory static ELF64 synthesis.
pub struct QemuX86Runner {
    qemu_bin: PathBuf,
    cpu_model: String,
    tmp_dir: TempDir,
    case_counter: u64,
}

impl QemuX86Runner {
    /// Discover `qemu-x86_64` (checking `/usr/bin/qemu-x86_64`, then `PATH`) configured with
    /// `-cpu max`.
    pub fn discover() -> Result<Self> {
        Self::with_cpu("max")
    }

    /// Discover `qemu-x86_64` with an explicit `-cpu <model>` argument (e.g. `"max"`).
    pub fn with_cpu(cpu_model: impl Into<String>) -> Result<Self> {
        let qemu_bin = discover_qemu_x86_64()?;
        let tmp_dir = tempfile::tempdir().context("create tempdir for QemuX86Runner")?;
        Ok(Self {
            qemu_bin,
            cpu_model: cpu_model.into(),
            tmp_dir,
            case_counter: 0,
        })
    }

    /// Return the resolved path to `qemu-x86_64`.
    pub fn qemu_path(&self) -> &Path {
        &self.qemu_bin
    }

    /// Probe whether the configured `qemu-x86_64 -cpu <cpu_model>` TCG backend supports executing
    /// `probe_bytes` without raising `#UD` (`SIGILL` / [`X86FaultKind::Undefined`]).
    pub fn supports_instruction(&mut self, probe_bytes: &[u8]) -> bool {
        let inp = X86TestInput {
            code: vec![(X86_CODE_BASE, probe_bytes.to_vec())],
            mem: Vec::new(),
            mapped: Vec::new(),
            watch: Vec::new(),
            initial: X86State::default(),
            exit_rip: isa_oracle::x86::X86_NO_EXIT_RIP,
            max_steps: 1,
            cpu_profile: None,
        };
        matches!(self.run(&inp), X86Outcome::Ok(_))
    }

    /// Execute a single [`X86TestInput`] under `qemu-x86_64 -cpu <cpu_model>` and return an
    /// [`X86Outcome`] containing post-execution `gpr`, `xmm`, `ymm_hi`, `mxcsr`, `rip`, and
    /// watched memory bytes (or the mapped architectural fault on signal termination).
    pub fn run(&mut self, input: &X86TestInput) -> X86Outcome {
        let code_bytes = match input.code.first() {
            Some((base, bytes)) if *base == X86_CODE_BASE && !bytes.is_empty() => bytes.as_slice(),
            Some((base, _)) => {
                return X86Outcome::OracleError(format!(
                    "QemuX86Runner requires code at 0x{X86_CODE_BASE:x}, got 0x{base:x}"
                ));
            }
            None => return X86Outcome::OracleError("QemuX86Runner: empty code".to_string()),
        };

        let elf_bytes = match build_static_ymm_elf(code_bytes, input) {
            Ok(b) => b,
            Err(e) => return X86Outcome::OracleError(format!("synthesize ELF64: {e:#}")),
        };

        let id = self.case_counter;
        self.case_counter += 1;
        let elf_path = self.tmp_dir.path().join(format!("case_{id}.elf"));
        if let Err(e) = fs::write(&elf_path, &elf_bytes) {
            return X86Outcome::OracleError(format!("write temp ELF: {e}"));
        }
        if let Err(e) = fs::set_permissions(&elf_path, fs::Permissions::from_mode(0o700)) {
            return X86Outcome::OracleError(format!("chmod temp ELF: {e}"));
        }

        let output = match Command::new(&self.qemu_bin)
            .arg("-cpu")
            .arg(&self.cpu_model)
            .arg(&elf_path)
            .output()
        {
            Ok(o) => o,
            Err(e) => {
                let _ = fs::remove_file(&elf_path);
                return X86Outcome::OracleError(format!("spawn qemu-x86_64: {e}"));
            }
        };
        let _ = fs::remove_file(&elf_path);

        if let Some(sig) = output.status.signal() {
            return classify_signal(sig);
        }
        if !output.status.success() {
            // QEMU sometimes reports uncaught guest signals as exit code 128 + sig.
            if let Some(code) = output.status.code()
                && code > 128
            {
                return classify_signal(code - 128);
            }
            let stderr = String::from_utf8_lossy(&output.stderr);
            return X86Outcome::OracleError(format!(
                "qemu-x86_64 exited with {:?}: {}",
                output.status.code(),
                stderr.trim()
            ));
        }

        if output.stdout.len() != OUT_TOTAL_LEN {
            return X86Outcome::OracleError(format!(
                "qemu-x86_64 stdout length mismatch: expected {OUT_TOTAL_LEN}, got {}",
                output.stdout.len()
            ));
        }

        parse_qemu_dump(&output.stdout, code_bytes.len(), input)
    }
}

/// Discover `qemu-x86_64` on the host.
pub fn discover_qemu_x86_64() -> Result<PathBuf> {
    for candidate in ["/usr/bin/qemu-x86_64", "/usr/local/bin/qemu-x86_64"] {
        let p = PathBuf::from(candidate);
        if p.is_file() {
            return Ok(p);
        }
    }
    if let Ok(p) = which::which("qemu-x86_64") {
        return Ok(p);
    }
    bail!("unable to find `qemu-x86_64` in /usr/bin, /usr/local/bin, or PATH")
}

fn classify_signal(sig: i32) -> X86Outcome {
    match sig {
        11 => X86Outcome::Fault(X86FaultKind::Unmapped), // SIGSEGV (#PF or #GP)
        4 => X86Outcome::Fault(X86FaultKind::Undefined), // SIGILL (#UD)
        8 => X86Outcome::Fault(X86FaultKind::Arithmetic), // SIGFPE (#DE)
        7 => X86Outcome::Fault(X86FaultKind::Misaligned), // SIGBUS (#AC/#SS)
        5 => X86Outcome::Fault(X86FaultKind::Trap), // SIGTRAP (#BP)
        other => X86Outcome::OracleError(format!("qemu-x86_64 terminated by signal {other}")),
    }
}

fn parse_qemu_dump(buf: &[u8], code_len: usize, input: &X86TestInput) -> X86Outcome {
    let mut gpr = [0u64; 16];
    for (i, slot) in gpr.iter_mut().enumerate() {
        let off = i * 8;
        *slot = u64::from_le_bytes(buf[off..off + 8].try_into().unwrap());
    }
    let mxcsr = u32::from_le_bytes(buf[0x80..0x84].try_into().unwrap());
    let mut xmm = [0u128; 16];
    let mut ymm_hi = [0u128; 16];
    for i in 0..16 {
        let off = 0xa0 + i * 32;
        xmm[i] = u128::from_le_bytes(buf[off..off + 16].try_into().unwrap());
        ymm_hi[i] = u128::from_le_bytes(buf[off + 16..off + 32].try_into().unwrap());
    }
    let data_page = &buf[OUT_REG_LEN..OUT_TOTAL_LEN];
    let mut mem = BTreeMap::new();
    for &(addr, len) in &input.watch {
        for off in 0..len {
            let va = addr + off as u64;
            if va >= X86_DATA_BASE && va < X86_DATA_BASE + X86_DATA_LEN {
                mem.insert(va, data_page[(va - X86_DATA_BASE) as usize]);
            }
        }
    }

    let state = X86State {
        gpr,
        rip: X86_CODE_BASE + code_len as u64,
        rflags: input.initial.rflags,
        fs_base: input.initial.fs_base,
        xmm,
        ymm_hi,
        mxcsr,
        mem,
    };
    X86Outcome::Ok(X86StepOutput {
        state,
        undef_flags_mask: 0,
        undef_gpr_mask: 0,
        undef_gpr_hi32_mask: 0,
    })
}

fn write_u16(buf: &mut [u8], off: usize, v: u16) {
    buf[off..off + 2].copy_from_slice(&v.to_le_bytes());
}

fn write_u32(buf: &mut [u8], off: usize, v: u32) {
    buf[off..off + 4].copy_from_slice(&v.to_le_bytes());
}

fn write_u64(buf: &mut [u8], off: usize, v: u64) {
    buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

fn write_phdr(
    buf: &mut [u8],
    index: usize,
    flags: u32,
    p_offset: u64,
    p_vaddr: u64,
    p_size: u64,
) {
    let off = 64 + index * 56;
    write_u32(buf, off, 1); // p_type = PT_LOAD
    write_u32(buf, off + 4, flags); // p_flags
    write_u64(buf, off + 8, p_offset); // p_offset
    write_u64(buf, off + 16, p_vaddr); // p_vaddr
    write_u64(buf, off + 24, p_vaddr); // p_paddr
    write_u64(buf, off + 32, p_size); // p_filesz
    write_u64(buf, off + 40, p_size); // p_memsz
    write_u64(buf, off + 48, 0x1000); // p_align
}

/// Emit `mov r15, imm64` (`49 bf <imm64>`).
fn emit_mov_r15_imm64(out: &mut Vec<u8>, imm: u64) {
    out.extend_from_slice(&[0x49, 0xbf]);
    out.extend_from_slice(&imm.to_le_bytes());
}

/// Emit `vmovdqu ymm{reg}, ymmword ptr [r15 + disp32]` (always 9 bytes, `reg` in `0..16`).
fn emit_vmovdqu_load_r15(out: &mut Vec<u8>, reg: usize, disp: i32) {
    let b1 = if reg < 8 { 0xc1 } else { 0x41 };
    let modrm = 0x87 | (((reg & 7) as u8) << 3);
    out.extend_from_slice(&[0xc4, b1, 0x7e, 0x6f, modrm]);
    out.extend_from_slice(&disp.to_le_bytes());
}

/// Emit `vmovdqu ymmword ptr [r15 + disp32], ymm{reg}` (always 9 bytes, `reg` in `0..16`).
fn emit_vmovdqu_store_r15(out: &mut Vec<u8>, reg: usize, disp: i32) {
    let b1 = if reg < 8 { 0xc1 } else { 0x41 };
    let modrm = 0x87 | (((reg & 7) as u8) << 3);
    out.extend_from_slice(&[0xc4, b1, 0x7e, 0x7f, modrm]);
    out.extend_from_slice(&disp.to_le_bytes());
}

/// Emit RIP-relative `mov reg{i}, qword ptr [rip + disp32]` (always 7 bytes, `i` in `0..16`).
fn emit_mov_gpr_from_rip(out: &mut Vec<u8>, base_vaddr: u64, reg: usize, target_vaddr: u64) {
    let next_rip = base_vaddr + out.len() as u64 + 7;
    let disp = (target_vaddr as i64 - next_rip as i64) as i32;
    let rex = if reg < 8 { 0x48 } else { 0x4c };
    let modrm = 0x05 | (((reg & 7) as u8) << 3);
    out.extend_from_slice(&[rex, 0x8b, modrm]);
    out.extend_from_slice(&disp.to_le_bytes());
}

/// Emit RIP-relative `mov qword ptr [rip + disp32], reg{i}` (always 7 bytes, `i` in `0..16`).
fn emit_mov_rip_from_gpr(out: &mut Vec<u8>, base_vaddr: u64, reg: usize, target_vaddr: u64) {
    let next_rip = base_vaddr + out.len() as u64 + 7;
    let disp = (target_vaddr as i64 - next_rip as i64) as i32;
    let rex = if reg < 8 { 0x48 } else { 0x4c };
    let modrm = 0x05 | (((reg & 7) as u8) << 3);
    out.extend_from_slice(&[rex, 0x89, modrm]);
    out.extend_from_slice(&disp.to_le_bytes());
}

/// Emit `jmp rel32` (`e9 <rel32>`).
fn emit_jmp_rel32(out: &mut Vec<u8>, base_vaddr: u64, target_vaddr: u64) {
    let next_rip = base_vaddr + out.len() as u64 + 5;
    let rel = (target_vaddr as i64 - next_rip as i64) as i32;
    out.push(0xe9);
    out.extend_from_slice(&rel.to_le_bytes());
}

/// Synthesize a complete static x86-64 ELF64 binary for one test case.
fn build_static_ymm_elf(code_bytes: &[u8], input: &X86TestInput) -> Result<Vec<u8>> {
    if code_bytes.len() > 0x1000 - 16 {
        bail!("code_bytes too large ({} bytes)", code_bytes.len());
    }
    let mut elf = vec![0u8; ELF_TOTAL_SIZE];

    // 1. ELF64 header (64 bytes at offset 0).
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2; // EI_CLASS = ELFCLASS64
    elf[5] = 1; // EI_DATA = ELFDATA2LSB
    elf[6] = 1; // EI_VERSION = EV_CURRENT
    write_u16(&mut elf, 16, 2); // e_type = ET_EXEC
    write_u16(&mut elf, 18, 62); // e_machine = EM_X86_64
    write_u32(&mut elf, 20, 1); // e_version = EV_CURRENT
    write_u64(&mut elf, 24, ENTRY_VADDR); // e_entry
    write_u64(&mut elf, 32, 64); // e_phoff
    write_u16(&mut elf, 52, 64); // e_ehsize
    write_u16(&mut elf, 54, 56); // e_phentsize
    write_u16(&mut elf, 56, 3); // e_phnum

    // 2. Three PT_LOAD segments: RX code, RW guest data (`X86_DATA_BASE`), RW scratch (`SCRATCH_BASE`).
    const PF_X: u32 = 1;
    const PF_W: u32 = 2;
    const PF_R: u32 = 4;
    write_phdr(&mut elf, 0, PF_R | PF_X, 0, SEG0_VADDR, SEG0_SIZE as u64);
    write_phdr(
        &mut elf,
        1,
        PF_R | PF_W,
        SEG1_OFF as u64,
        X86_DATA_BASE,
        SEG1_SIZE as u64,
    );
    write_phdr(
        &mut elf,
        2,
        PF_R | PF_W,
        SEG2_OFF as u64,
        SCRATCH_BASE,
        SEG2_SIZE as u64,
    );

    // 3. Prologue at `ENTRY_VADDR` (`0x3ff200`, max 0x400 bytes).
    let mut prologue = Vec::with_capacity(0x200);
    emit_mov_r15_imm64(&mut prologue, SCRATCH_BASE);
    // ldmxcsr dword ptr [r15 + INIT_MXCSR_OFF]
    prologue.extend_from_slice(&[0x41, 0x0f, 0xae, 0x97]);
    prologue.extend_from_slice(&(INIT_MXCSR_OFF as i32).to_le_bytes());
    // Load YMM0..YMM15 from SCRATCH_BASE + INIT_YMM_OFF.
    for i in 0..16 {
        emit_vmovdqu_load_r15(&mut prologue, i, (INIT_YMM_OFF + i * 32) as i32);
    }
    // Load RAX..R15 via RIP-relative loads so zero registers are clobbered.
    for i in 0..16 {
        emit_mov_gpr_from_rip(
            &mut prologue,
            ENTRY_VADDR,
            i,
            SCRATCH_BASE + (INIT_GPR_OFF + i * 8) as u64,
        );
    }
    emit_jmp_rel32(&mut prologue, ENTRY_VADDR, X86_CODE_BASE);
    if prologue.len() > (EPILOGUE_VADDR - ENTRY_VADDR) as usize {
        bail!("prologue overflowed slot ({} bytes)", prologue.len());
    }
    let entry_off = (ENTRY_VADDR - SEG0_VADDR) as usize;
    elf[entry_off..entry_off + prologue.len()].copy_from_slice(&prologue);

    // 4. Test instruction bytes at `X86_CODE_BASE` (`0x400000`), followed by `jmp EPILOGUE_VADDR`.
    let code_off = (X86_CODE_BASE - SEG0_VADDR) as usize;
    let mut code_slot = Vec::with_capacity(code_bytes.len() + 5);
    code_slot.extend_from_slice(code_bytes);
    emit_jmp_rel32(&mut code_slot, X86_CODE_BASE, EPILOGUE_VADDR);
    elf[code_off..code_off + code_slot.len()].copy_from_slice(&code_slot);

    // 5. Epilogue at `EPILOGUE_VADDR` (`0x3ff600`, max 0xa00 bytes).
    let mut epilogue = Vec::with_capacity(0x300);
    // Save RAX..R15 via RIP-relative stores before clobbering any GPR.
    for i in 0..16 {
        emit_mov_rip_from_gpr(
            &mut epilogue,
            EPILOGUE_VADDR,
            i,
            SCRATCH_BASE + (OUT_GPR_OFF + i * 8) as u64,
        );
    }
    // Save MXCSR via RIP-relative `stmxcsr dword ptr [rip + disp32]`.
    {
        let next_rip = EPILOGUE_VADDR + epilogue.len() as u64 + 7;
        let disp = ((SCRATCH_BASE + OUT_MXCSR_OFF as u64) as i64 - next_rip as i64) as i32;
        epilogue.extend_from_slice(&[0x0f, 0xae, 0x1d]);
        epilogue.extend_from_slice(&disp.to_le_bytes());
    }
    // Save YMM0..YMM15 to SCRATCH_BASE + OUT_YMM_OFF.
    emit_mov_r15_imm64(&mut epilogue, SCRATCH_BASE + OUT_YMM_OFF as u64);
    for i in 0..16 {
        emit_vmovdqu_store_r15(&mut epilogue, i, (i * 32) as i32);
    }
    // write(1, SCRATCH_BASE + OUT_BUF_OFF, OUT_REG_LEN)
    epilogue.extend_from_slice(&[0xb8, 0x01, 0x00, 0x00, 0x00]); // mov eax, 1 (SYS_write)
    epilogue.extend_from_slice(&[0xbf, 0x01, 0x00, 0x00, 0x00]); // mov edi, 1 (stdout)
    epilogue.extend_from_slice(&[0x48, 0xbe]); // mov rsi, imm64
    epilogue.extend_from_slice(&(SCRATCH_BASE + OUT_BUF_OFF as u64).to_le_bytes());
    epilogue.push(0xba); // mov edx, imm32
    epilogue.extend_from_slice(&(OUT_REG_LEN as u32).to_le_bytes());
    epilogue.extend_from_slice(&[0x0f, 0x05]); // syscall
    // write(1, X86_DATA_BASE, SEG1_SIZE)
    epilogue.extend_from_slice(&[0xb8, 0x01, 0x00, 0x00, 0x00]); // mov eax, 1 (SYS_write)
    epilogue.extend_from_slice(&[0xbf, 0x01, 0x00, 0x00, 0x00]); // mov edi, 1 (stdout)
    epilogue.extend_from_slice(&[0x48, 0xbe]); // mov rsi, imm64
    epilogue.extend_from_slice(&X86_DATA_BASE.to_le_bytes());
    epilogue.push(0xba); // mov edx, imm32
    epilogue.extend_from_slice(&(SEG1_SIZE as u32).to_le_bytes());
    epilogue.extend_from_slice(&[0x0f, 0x05]); // syscall
    // exit_group(0)
    epilogue.extend_from_slice(&[0xb8, 0xe7, 0x00, 0x00, 0x00]); // mov eax, 231 (SYS_exit_group)
    epilogue.extend_from_slice(&[0x31, 0xff]); // xor edi, edi
    epilogue.extend_from_slice(&[0x0f, 0x05]); // syscall

    let epilogue_off = (EPILOGUE_VADDR - SEG0_VADDR) as usize;
    if epilogue_off + epilogue.len() > code_off {
        bail!("epilogue overflowed into X86_CODE_BASE ({} bytes)", epilogue.len());
    }
    elf[epilogue_off..epilogue_off + epilogue.len()].copy_from_slice(&epilogue);

    // 6. Populate guest data segment (`X86_DATA_BASE..X86_DATA_BASE + X86_DATA_LEN`).
    for &(addr, ref bytes) in &input.mem {
        if addr < X86_DATA_BASE || addr + bytes.len() as u64 > X86_DATA_BASE + X86_DATA_LEN {
            bail!(
                "mem region 0x{addr:x}+0x{:x} outside X86_DATA_BASE..+0x{X86_DATA_LEN:x}",
                bytes.len()
            );
        }
        let off = SEG1_OFF + (addr - X86_DATA_BASE) as usize;
        elf[off..off + bytes.len()].copy_from_slice(bytes);
    }

    // 7. Populate initial YMM, GPR, and MXCSR values in `SCRATCH_BASE`.
    for i in 0..16 {
        let off = SEG2_OFF + INIT_YMM_OFF + i * 32;
        elf[off..off + 16].copy_from_slice(&input.initial.xmm[i].to_le_bytes());
        elf[off + 16..off + 32].copy_from_slice(&input.initial.ymm_hi[i].to_le_bytes());
    }
    for i in 0..16 {
        write_u64(&mut elf, SEG2_OFF + INIT_GPR_OFF + i * 8, input.initial.gpr[i]);
    }
    write_u32(&mut elf, SEG2_OFF + INIT_MXCSR_OFF, input.initial.mxcsr);

    Ok(elf)
}
