// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Real physical x86-64 silicon single-step oracle via Linux `ptrace` (`[TEST ONLY]`).
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[TEST ONLY]` (executes variable-length x86-64 machine instructions directly
//!   on the host x86-64 CPU inside an isolated, sandboxed `ptrace` tracee process implementing
//!   [`isa_oracle::x86::X86Oracle`]).
//! - **Purpose:** Provides [`NativeX86Oracle`], a persistent single-step worker oracle requiring
//!   zero KVM or elevated privileges:
//!   - Forks a minimal tracee child (`PR_SET_PDEATHSIG`, `PR_SET_NO_NEW_PRIVS`, `PTRACE_TRACEME`,
//!     `PTRACE_O_EXITKILL | PTRACE_O_TRACESYSGOOD`) holding a 1-page `syscall; int3` trampoline.
//!   - Dynamically maps and unmaps arbitrary virtual memory regions from [`X86TestInput::mapped`]
//!     with exact `R`/`W`/`X` protections (`MAP_FIXED_NOREPLACE`) and reads/writes tracee memory
//!     via `/proc/<pid>/mem`.
//!   - Loads/reads `RAX..R15`, `RIP`, `RFLAGS`, and `FS_BASE` via `PTRACE_SETREGS`/`PTRACE_GETREGS`,
//!     and `XMM0..XMM15`, `YMM0..YMM15` upper 128 bits (`YMM_Hi128`), and `MXCSR` via
//!     `PTRACE_SETREGSET`/`PTRACE_GETREGSET` (`NT_X86_XSTATE`), falling back to
//!     `PTRACE_SETFPREGS`/`PTRACE_GETFPREGS` if `XSAVE` is unavailable.
//!   - Steps user test code via `PTRACE_SYSEMU_SINGLESTEP` so `SYSCALL`/`INT 0x80` instructions
//!     are intercepted before kernel execution and classified as [`X86FaultKind::Syscall`].
//!
//! # Key Types & Functions
//! - [`NativeX86Oracle`]: Persistent Linux x86-64 `ptrace` oracle implementing [`X86Oracle`].
//!
//! # When to Read This File
//! - Read this file when auditing or modifying how native x86-64 silicon differential testing
//!   manages child mappings, register state, `REP` string steps, or Linux signal classification.

pub use isa_oracle::x86::{
    MXCSR_MASK, PERM_EXEC, PERM_READ, PERM_WRITE, RFLAGS_DF, RFLAGS_STATUS_MASK, X86FaultKind,
    X86Oracle, X86Outcome, X86State, X86StepOutput, X86TestInput, X86_NO_EXIT_RIP, X86_PAGE_SIZE,
    coalesce_x86_pages,
};

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod imp {
    use std::collections::BTreeMap;
    use std::fs::{File, OpenOptions};
    use std::io;
    use std::os::unix::fs::FileExt;
    use std::ptr;

    use isa_oracle::x86::{
        MXCSR_MASK, PERM_EXEC, PERM_READ, PERM_WRITE, RFLAGS_DF, RFLAGS_STATUS_MASK, X86FaultKind,
        X86Oracle, X86Outcome, X86State, X86StepOutput, X86TestInput, X86_PAGE_SIZE,
        coalesce_x86_pages, reg,
    };

    /// User-modifiable RFLAGS bits transferred to/from the tracee (arithmetic status + DF).
    const USER_RFLAGS_MASK: u64 = RFLAGS_STATUS_MASK | RFLAGS_DF;

    /// `si_code` values delivered with `SIGTRAP` for software breakpoints (`INT3`).
    const SI_KERNEL: i32 = 0x80;
    const TRAP_BRKPT: i32 = 1;

    /// ELF note type for x86 extended state (`XSAVE` area) in `PTRACE_{GET,SET}REGSET`.
    const NT_X86_XSTATE: usize = 0x202;
    /// Maximum XSAVE buffer capacity probed via `PTRACE_GETREGSET` (covers AVX/AVX-512).
    const XSTATE_PROBE_CAP: usize = 4096;
    /// Byte offset of `MXCSR` in the legacy FXSAVE area (`0x18`).
    const XSTATE_MXCSR_OFF: usize = 24;
    /// Byte offset of `MXCSR_MASK` in the legacy FXSAVE area (`0x1c`).
    const XSTATE_MXCSR_MASK_OFF: usize = 28;
    /// Byte offset of `XMM0..XMM15` (16 × 16 bytes) in the legacy FXSAVE area (`0xa0`).
    const XSTATE_XMM_OFF: usize = 160;
    /// Byte offset of `xstate_bv` (u64) in the XSAVE header (`0x200`).
    const XSTATE_BV_OFF: usize = 512;
    /// Byte offset of `xcomp_bv` (u64) in the XSAVE header (`0x208`).
    const XSTATE_COMP_BV_OFF: usize = 520;
    /// Byte offset of `YMM_Hi128` (`YMM0..YMM15` bits `[255:128]`, 16 × 16 bytes) (`0x240`).
    const XSTATE_YMM_HI_OFF: usize = 576;
    /// Minimum XSAVE area size required to hold the full `YMM_Hi128` component (`576 + 256`).
    const XSTATE_MIN_AVX_LEN: usize = XSTATE_YMM_HI_OFF + 256;
    /// `xstate_bv` feature bit 1: SSE (`XMM0..XMM15`).
    const XFEATURE_SSE_BIT: u64 = 1 << 1;
    /// `xstate_bv` feature bit 2: AVX (`YMM_Hi128`).
    const XFEATURE_YMM_BIT: u64 = 1 << 2;

    fn perms_to_prot(perms: u8) -> i32 {
        let mut prot = 0;
        if (perms & PERM_READ) != 0 {
            prot |= libc::PROT_READ;
        }
        if (perms & PERM_WRITE) != 0 {
            prot |= libc::PROT_WRITE;
        }
        if (perms & PERM_EXEC) != 0 {
            prot |= libc::PROT_EXEC;
        }
        if prot == 0 {
            libc::PROT_NONE
        } else {
            prot
        }
    }

    fn last_errno() -> i32 {
        io::Error::last_os_error().raw_os_error().unwrap_or(-1)
    }

    fn waitpid_retry(pid: libc::pid_t) -> Result<libc::c_int, String> {
        let mut status: libc::c_int = 0;
        loop {
            let rc = unsafe { libc::waitpid(pid, &mut status, 0) };
            if rc < 0 {
                let err = io::Error::last_os_error();
                if err.kind() == io::ErrorKind::Interrupted {
                    continue;
                }
                return Err(format!("waitpid({pid}) failed: {err}"));
            }
            return Ok(status);
        }
    }

    fn ptrace_getregs(pid: libc::pid_t) -> Result<libc::user_regs_struct, String> {
        let mut regs: libc::user_regs_struct = unsafe { std::mem::zeroed() };
        let rc = unsafe {
            libc::ptrace(
                libc::PTRACE_GETREGS,
                pid,
                ptr::null_mut::<libc::c_void>(),
                &mut regs as *mut libc::user_regs_struct as *mut libc::c_void,
            )
        };
        if rc < 0 {
            return Err(format!(
                "PTRACE_GETREGS failed: {}",
                io::Error::last_os_error()
            ));
        }
        Ok(regs)
    }

    fn ptrace_setregs(pid: libc::pid_t, regs: &libc::user_regs_struct) -> Result<(), String> {
        let rc = unsafe {
            libc::ptrace(
                libc::PTRACE_SETREGS,
                pid,
                ptr::null_mut::<libc::c_void>(),
                regs as *const libc::user_regs_struct as *mut libc::c_void,
            )
        };
        if rc < 0 {
            return Err(format!(
                "PTRACE_SETREGS failed: {}",
                io::Error::last_os_error()
            ));
        }
        Ok(())
    }

    fn ptrace_getfpregs(pid: libc::pid_t) -> Result<libc::user_fpregs_struct, String> {
        let mut fpregs: libc::user_fpregs_struct = unsafe { std::mem::zeroed() };
        let rc = unsafe {
            libc::ptrace(
                libc::PTRACE_GETFPREGS,
                pid,
                ptr::null_mut::<libc::c_void>(),
                &mut fpregs as *mut libc::user_fpregs_struct as *mut libc::c_void,
            )
        };
        if rc < 0 {
            return Err(format!(
                "PTRACE_GETFPREGS failed: {}",
                io::Error::last_os_error()
            ));
        }
        Ok(fpregs)
    }

    fn ptrace_setfpregs(pid: libc::pid_t, fpregs: &libc::user_fpregs_struct) -> Result<(), String> {
        let rc = unsafe {
            libc::ptrace(
                libc::PTRACE_SETFPREGS,
                pid,
                ptr::null_mut::<libc::c_void>(),
                fpregs as *const libc::user_fpregs_struct as *mut libc::c_void,
            )
        };
        if rc < 0 {
            return Err(format!(
                "PTRACE_SETFPREGS failed: {}",
                io::Error::last_os_error()
            ));
        }
        Ok(())
    }

    fn ptrace_getxstate(pid: libc::pid_t, buf: &mut [u8]) -> Result<usize, String> {
        let mut iov = libc::iovec {
            iov_base: buf.as_mut_ptr() as *mut libc::c_void,
            iov_len: buf.len(),
        };
        let rc = unsafe {
            libc::ptrace(
                libc::PTRACE_GETREGSET,
                pid,
                NT_X86_XSTATE as *mut libc::c_void,
                &mut iov as *mut libc::iovec as *mut libc::c_void,
            )
        };
        if rc < 0 {
            return Err(format!(
                "PTRACE_GETREGSET(NT_X86_XSTATE) failed: {}",
                io::Error::last_os_error()
            ));
        }
        Ok(iov.iov_len)
    }

    fn ptrace_setxstate(pid: libc::pid_t, buf: &[u8]) -> Result<(), String> {
        let mut iov = libc::iovec {
            iov_base: buf.as_ptr() as *mut libc::c_void,
            iov_len: buf.len(),
        };
        let rc = unsafe {
            libc::ptrace(
                libc::PTRACE_SETREGSET,
                pid,
                NT_X86_XSTATE as *mut libc::c_void,
                &mut iov as *mut libc::iovec as *mut libc::c_void,
            )
        };
        if rc < 0 {
            return Err(format!(
                "PTRACE_SETREGSET(NT_X86_XSTATE) failed: {}",
                io::Error::last_os_error()
            ));
        }
        Ok(())
    }

    fn ptrace_getsiginfo(pid: libc::pid_t) -> Result<libc::siginfo_t, String> {
        let mut info: libc::siginfo_t = unsafe { std::mem::zeroed() };
        let rc = unsafe {
            libc::ptrace(
                libc::PTRACE_GETSIGINFO,
                pid,
                ptr::null_mut::<libc::c_void>(),
                &mut info as *mut libc::siginfo_t as *mut libc::c_void,
            )
        };
        if rc < 0 {
            return Err(format!(
                "PTRACE_GETSIGINFO failed: {}",
                io::Error::last_os_error()
            ));
        }
        Ok(info)
    }

    fn ptrace_step(pid: libc::pid_t, req: libc::c_uint) -> Result<libc::c_int, String> {
        let rc = unsafe {
            libc::ptrace(
                req,
                pid,
                ptr::null_mut::<libc::c_void>(),
                ptr::null_mut::<libc::c_void>(),
            )
        };
        if rc < 0 {
            return Err(format!(
                "ptrace(req={req}) failed: {}",
                io::Error::last_os_error()
            ));
        }
        waitpid_retry(pid)
    }

    /// Persistent Linux x86-64 `ptrace` silicon single-step oracle implementing [`X86Oracle`].
    pub struct NativeX86Oracle {
        pid: libc::pid_t,
        gadget_addr: u64,
        proc_mem: File,
        base_regs: libc::user_regs_struct,
        base_fpregs: libc::user_fpregs_struct,
        /// Exact `NT_X86_XSTATE` buffer size (`>= 832`) when host kernel & CPU support AVX XSAVE.
        xstate_len: Option<usize>,
        mapped_pages: Vec<(u64, u64, u8)>,
        watch: Vec<(u64, usize)>,
        zero_buf: Vec<u8>,
        alive: bool,
    }

    impl NativeX86Oracle {
        /// Spawn a sandboxed persistent x86-64 tracee process ready to execute test inputs.
        pub fn new() -> Result<Self, String> {
            let mut pipe_fds = [-1 as libc::c_int; 2];
            if unsafe { libc::pipe2(pipe_fds.as_mut_ptr(), libc::O_CLOEXEC) } < 0 {
                return Err(format!("pipe2 failed: {}", io::Error::last_os_error()));
            }
            let pipe_rd = pipe_fds[0];
            let pipe_wr = pipe_fds[1];

            let pid = unsafe { libc::fork() };
            if pid < 0 {
                let err = io::Error::last_os_error();
                unsafe {
                    libc::close(pipe_rd);
                    libc::close(pipe_wr);
                }
                return Err(format!("fork failed: {err}"));
            }

            if pid == 0 {
                // Child: ONLY raw async-signal-safe syscalls (safe under multi-threaded `cargo test`).
                unsafe {
                    libc::close(pipe_rd);
                    let _ = libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL, 0, 0, 0);
                    let _ = libc::prctl(libc::PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0);

                    let gadget = libc::mmap(
                        ptr::null_mut(),
                        X86_PAGE_SIZE as usize,
                        libc::PROT_READ | libc::PROT_WRITE,
                        libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
                        -1,
                        0,
                    );
                    if gadget == libc::MAP_FAILED {
                        libc::_exit(10);
                    }
                    // Write `syscall; int3` trampoline.
                    let code: [u8; 3] = [0x0f, 0x05, 0xcc];
                    ptr::copy_nonoverlapping(code.as_ptr(), gadget as *mut u8, code.len());
                    if libc::mprotect(
                        gadget,
                        X86_PAGE_SIZE as usize,
                        libc::PROT_READ | libc::PROT_EXEC,
                    ) < 0
                    {
                        libc::_exit(11);
                    }

                    let addr_bytes = (gadget as u64).to_ne_bytes();
                    let mut written = 0usize;
                    while written < addr_bytes.len() {
                        let n = libc::write(
                            pipe_wr,
                            addr_bytes.as_ptr().add(written) as *const libc::c_void,
                            addr_bytes.len() - written,
                        );
                        if n <= 0 {
                            libc::_exit(12);
                        }
                        written += n as usize;
                    }
                    libc::close(pipe_wr);

                    if libc::ptrace(
                        libc::PTRACE_TRACEME,
                        0,
                        ptr::null_mut::<libc::c_void>(),
                        ptr::null_mut::<libc::c_void>(),
                    ) < 0
                    {
                        libc::_exit(13);
                    }
                    libc::kill(libc::getpid(), libc::SIGSTOP);
                    libc::_exit(14);
                }
            }

            // Parent
            unsafe {
                libc::close(pipe_wr);
            }
            let mut addr_buf = [0u8; 8];
            let mut read_total = 0usize;
            while read_total < addr_buf.len() {
                let n = unsafe {
                    libc::read(
                        pipe_rd,
                        addr_buf.as_mut_ptr().add(read_total) as *mut libc::c_void,
                        addr_buf.len() - read_total,
                    )
                };
                if n < 0 {
                    let err = io::Error::last_os_error();
                    if err.kind() == io::ErrorKind::Interrupted {
                        continue;
                    }
                    unsafe {
                        libc::close(pipe_rd);
                        libc::kill(pid, libc::SIGKILL);
                        let _ = waitpid_retry(pid);
                    }
                    return Err(format!("read(gadget_addr) failed: {err}"));
                }
                if n == 0 {
                    unsafe {
                        libc::close(pipe_rd);
                        libc::kill(pid, libc::SIGKILL);
                        let _ = waitpid_retry(pid);
                    }
                    return Err("tracee child exited before reporting syscall gadget".to_string());
                }
                read_total += n as usize;
            }
            unsafe {
                libc::close(pipe_rd);
            }
            let gadget_addr = u64::from_ne_bytes(addr_buf);

            let status = waitpid_retry(pid)?;
            if !libc::WIFSTOPPED(status) || libc::WSTOPSIG(status) != libc::SIGSTOP {
                unsafe {
                    libc::kill(pid, libc::SIGKILL);
                    let _ = waitpid_retry(pid);
                }
                return Err(format!(
                    "expected initial SIGSTOP from tracee, got status {status:#x}"
                ));
            }

            let opts = (libc::PTRACE_O_TRACESYSGOOD | libc::PTRACE_O_EXITKILL) as libc::c_ulong;
            let rc = unsafe {
                libc::ptrace(
                    libc::PTRACE_SETOPTIONS,
                    pid,
                    ptr::null_mut::<libc::c_void>(),
                    opts as *mut libc::c_void,
                )
            };
            if rc < 0 {
                let errno = last_errno();
                unsafe {
                    libc::kill(pid, libc::SIGKILL);
                    let _ = waitpid_retry(pid);
                }
                return Err(format!("PTRACE_SETOPTIONS failed (errno={errno})"));
            }

            let base_regs = ptrace_getregs(pid)?;
            let base_fpregs = ptrace_getfpregs(pid)?;
            let mut probe_xstate = vec![0u8; XSTATE_PROBE_CAP];
            let xstate_len = match ptrace_getxstate(pid, &mut probe_xstate) {
                Ok(n) if n >= XSTATE_MIN_AVX_LEN => Some(n),
                _ => None,
            };
            let proc_mem = OpenOptions::new()
                .read(true)
                .write(true)
                .open(format!("/proc/{pid}/mem"))
                .map_err(|e| format!("failed to open /proc/{pid}/mem: {e}"))?;

            Ok(Self {
                pid,
                gadget_addr,
                proc_mem,
                base_regs,
                base_fpregs,
                xstate_len,
                mapped_pages: Vec::new(),
                watch: Vec::new(),
                zero_buf: vec![0u8; X86_PAGE_SIZE as usize],
                alive: true,
            })
        }

        /// Execute a raw Linux syscall inside the tracee via the `syscall; int3` trampoline.
        fn remote_syscall(
            &mut self,
            sysno: u64,
            a1: u64,
            a2: u64,
            a3: u64,
            a4: u64,
            a5: u64,
            a6: u64,
        ) -> Result<i64, String> {
            let mut regs = self.base_regs;
            regs.rip = self.gadget_addr;
            regs.rax = sysno;
            regs.rdi = a1;
            regs.rsi = a2;
            regs.rdx = a3;
            regs.r10 = a4;
            regs.r8 = a5;
            regs.r9 = a6;
            regs.orig_rax = u64::MAX;
            ptrace_setregs(self.pid, &regs)?;

            let status = ptrace_step(self.pid, libc::PTRACE_SINGLESTEP)?;
            if !libc::WIFSTOPPED(status) {
                self.alive = false;
                return Err(format!(
                    "tracee died during remote syscall {sysno} (status={status:#x})"
                ));
            }
            let sig = libc::WSTOPSIG(status);
            if sig != libc::SIGTRAP {
                return Err(format!(
                    "unexpected signal {sig} during remote syscall {sysno}"
                ));
            }
            let out = ptrace_getregs(self.pid)?;
            Ok(out.rax as i64)
        }

        fn sync_mapped_pages(&mut self, desired: &[(u64, u64, u8)]) -> Result<(), String> {
            if self.mapped_pages == desired {
                for &(base, size, _) in &self.mapped_pages {
                    let sz = size as usize;
                    if self.zero_buf.len() < sz {
                        self.zero_buf.resize(sz, 0);
                    }
                    self.proc_mem
                        .write_all_at(&self.zero_buf[..sz], base)
                        .map_err(|e| {
                            format!("zero /proc/pid/mem at {base:#x}..+{size:#x} failed: {e}")
                        })?;
                }
                return Ok(());
            }

            let old_pages = std::mem::take(&mut self.mapped_pages);
            for (base, size, _) in old_pages {
                let ret = self.remote_syscall(libc::SYS_munmap as u64, base, size, 0, 0, 0, 0)?;
                if ret < 0 {
                    return Err(format!(
                        "remote munmap({base:#x}, {size:#x}) failed: errno={}",
                        -ret
                    ));
                }
            }

            for &(base, size, perms) in desired {
                let prot = perms_to_prot(perms) as u64;
                let flags =
                    (libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_FIXED_NOREPLACE) as u64;
                let ret = self.remote_syscall(
                    libc::SYS_mmap as u64,
                    base,
                    size,
                    prot,
                    flags,
                    (-1i64) as u64,
                    0,
                )?;
                if ret < 0 && ret >= -4095 {
                    return Err(format!(
                        "remote mmap({base:#x}, {size:#x}, prot={prot:#x}) failed: errno={}",
                        -ret
                    ));
                }
                if (ret as u64) != base {
                    return Err(format!(
                        "remote mmap returned {:#x} instead of requested {base:#x}",
                        ret as u64
                    ));
                }
                self.mapped_pages.push((base, size, perms));
            }
            Ok(())
        }

        fn write_state(&self, state: &X86State) -> Result<(), String> {
            let mut regs = self.base_regs;
            regs.rax = state.gpr[reg::RAX];
            regs.rcx = state.gpr[reg::RCX];
            regs.rdx = state.gpr[reg::RDX];
            regs.rbx = state.gpr[reg::RBX];
            regs.rsp = state.gpr[reg::RSP];
            regs.rbp = state.gpr[reg::RBP];
            regs.rsi = state.gpr[reg::RSI];
            regs.rdi = state.gpr[reg::RDI];
            regs.r8 = state.gpr[reg::R8];
            regs.r9 = state.gpr[reg::R9];
            regs.r10 = state.gpr[reg::R10];
            regs.r11 = state.gpr[reg::R11];
            regs.r12 = state.gpr[reg::R12];
            regs.r13 = state.gpr[reg::R13];
            regs.r14 = state.gpr[reg::R14];
            regs.r15 = state.gpr[reg::R15];
            regs.rip = state.rip;
            regs.eflags =
                (self.base_regs.eflags & !USER_RFLAGS_MASK) | (state.rflags & USER_RFLAGS_MASK);
            regs.fs = 0;
            regs.fs_base = state.fs_base;
            regs.orig_rax = u64::MAX;
            ptrace_setregs(self.pid, &regs)?;

            if let Some(xlen) = self.xstate_len {
                let mut xbuf = vec![0u8; xlen];
                let got = ptrace_getxstate(self.pid, &mut xbuf)?;
                if got < XSTATE_MIN_AVX_LEN {
                    return Err(format!(
                        "PTRACE_GETREGSET(NT_X86_XSTATE) returned truncated size {got} (< {XSTATE_MIN_AVX_LEN})"
                    ));
                }
                let xbuf = &mut xbuf[..got];
                let raw_mask = u32::from_le_bytes(
                    xbuf[XSTATE_MXCSR_MASK_OFF..XSTATE_MXCSR_MASK_OFF + 4]
                        .try_into()
                        .unwrap(),
                );
                let mask = if raw_mask != 0 {
                    raw_mask & MXCSR_MASK
                } else if self.base_fpregs.mxcr_mask != 0 {
                    self.base_fpregs.mxcr_mask & MXCSR_MASK
                } else {
                    MXCSR_MASK
                };
                xbuf[XSTATE_MXCSR_OFF..XSTATE_MXCSR_OFF + 4]
                    .copy_from_slice(&(state.mxcsr & mask).to_le_bytes());

                for i in 0..16 {
                    let off = XSTATE_XMM_OFF + i * 16;
                    xbuf[off..off + 16].copy_from_slice(&state.xmm[i].to_le_bytes());
                }

                let mut xstate_bv = u64::from_le_bytes(
                    xbuf[XSTATE_BV_OFF..XSTATE_BV_OFF + 8].try_into().unwrap(),
                );
                xstate_bv |= XFEATURE_SSE_BIT;
                if state.ymm_hi.iter().any(|&v| v != 0) {
                    xstate_bv |= XFEATURE_YMM_BIT;
                    for i in 0..16 {
                        let off = XSTATE_YMM_HI_OFF + i * 16;
                        xbuf[off..off + 16].copy_from_slice(&state.ymm_hi[i].to_le_bytes());
                    }
                } else {
                    xstate_bv &= !XFEATURE_YMM_BIT;
                    xbuf[XSTATE_YMM_HI_OFF..XSTATE_MIN_AVX_LEN].fill(0);
                }
                xbuf[XSTATE_BV_OFF..XSTATE_BV_OFF + 8].copy_from_slice(&xstate_bv.to_le_bytes());
                // Standard (uncompacted) format required by Linux `PTRACE_SETREGSET(NT_X86_XSTATE)`.
                xbuf[XSTATE_COMP_BV_OFF..XSTATE_YMM_HI_OFF].fill(0);
                ptrace_setxstate(self.pid, xbuf)?;
            } else {
                if state.ymm_hi.iter().any(|&v| v != 0) {
                    return Err(
                        "non-zero ymm_hi requested but host kernel/CPU lacks AVX NT_X86_XSTATE"
                            .to_string(),
                    );
                }
                let mut fpregs = self.base_fpregs;
                let mask = if fpregs.mxcr_mask != 0 {
                    fpregs.mxcr_mask & MXCSR_MASK
                } else {
                    MXCSR_MASK
                };
                fpregs.mxcsr = state.mxcsr & mask;
                for i in 0..16 {
                    let bytes = state.xmm[i].to_le_bytes();
                    for lane in 0..4 {
                        fpregs.xmm_space[i * 4 + lane] = u32::from_le_bytes([
                            bytes[lane * 4],
                            bytes[lane * 4 + 1],
                            bytes[lane * 4 + 2],
                            bytes[lane * 4 + 3],
                        ]);
                    }
                }
                ptrace_setfpregs(self.pid, &fpregs)?;
            }
            Ok(())
        }

        /// Read the current [`X86State`] (including watched memory bytes) from the tracee.
        pub fn read_state(&self) -> Result<X86State, String> {
            let regs = ptrace_getregs(self.pid)?;

            let mut gpr = [0u64; 16];
            gpr[reg::RAX] = regs.rax;
            gpr[reg::RCX] = regs.rcx;
            gpr[reg::RDX] = regs.rdx;
            gpr[reg::RBX] = regs.rbx;
            gpr[reg::RSP] = regs.rsp;
            gpr[reg::RBP] = regs.rbp;
            gpr[reg::RSI] = regs.rsi;
            gpr[reg::RDI] = regs.rdi;
            gpr[reg::R8] = regs.r8;
            gpr[reg::R9] = regs.r9;
            gpr[reg::R10] = regs.r10;
            gpr[reg::R11] = regs.r11;
            gpr[reg::R12] = regs.r12;
            gpr[reg::R13] = regs.r13;
            gpr[reg::R14] = regs.r14;
            gpr[reg::R15] = regs.r15;

            let mut xmm = [0u128; 16];
            let mut ymm_hi = [0u128; 16];
            let mxcsr;
            if let Some(xlen) = self.xstate_len {
                let mut xbuf = vec![0u8; xlen];
                let got = ptrace_getxstate(self.pid, &mut xbuf)?;
                if got < XSTATE_MIN_AVX_LEN {
                    return Err(format!(
                        "PTRACE_GETREGSET(NT_X86_XSTATE) returned truncated size {got} (< {XSTATE_MIN_AVX_LEN})"
                    ));
                }
                let xstate_bv = u64::from_le_bytes(
                    xbuf[XSTATE_BV_OFF..XSTATE_BV_OFF + 8].try_into().unwrap(),
                );
                mxcsr = u32::from_le_bytes(
                    xbuf[XSTATE_MXCSR_OFF..XSTATE_MXCSR_OFF + 4]
                        .try_into()
                        .unwrap(),
                ) & MXCSR_MASK;
                if (xstate_bv & XFEATURE_SSE_BIT) != 0 {
                    for i in 0..16 {
                        let off = XSTATE_XMM_OFF + i * 16;
                        xmm[i] = u128::from_le_bytes(xbuf[off..off + 16].try_into().unwrap());
                    }
                }
                if (xstate_bv & XFEATURE_YMM_BIT) != 0 {
                    for i in 0..16 {
                        let off = XSTATE_YMM_HI_OFF + i * 16;
                        ymm_hi[i] = u128::from_le_bytes(xbuf[off..off + 16].try_into().unwrap());
                    }
                }
            } else {
                let fpregs = ptrace_getfpregs(self.pid)?;
                mxcsr = fpregs.mxcsr & MXCSR_MASK;
                for i in 0..16 {
                    let mut bytes = [0u8; 16];
                    for lane in 0..4 {
                        let word = fpregs.xmm_space[i * 4 + lane].to_le_bytes();
                        bytes[lane * 4..lane * 4 + 4].copy_from_slice(&word);
                    }
                    xmm[i] = u128::from_le_bytes(bytes);
                }
            }

            let mut mem = BTreeMap::new();
            for &(addr, len) in &self.watch {
                if len == 0 {
                    continue;
                }
                let mut buf = vec![0u8; len];
                self.proc_mem
                    .read_exact_at(&mut buf, addr)
                    .map_err(|e| format!("read /proc/pid/mem at {addr:#x} (+{len}) failed: {e}"))?;
                for (i, b) in buf.into_iter().enumerate() {
                    mem.insert(addr.wrapping_add(i as u64), b);
                }
            }

            Ok(X86State {
                gpr,
                rip: regs.rip,
                rflags: regs.eflags,
                fs_base: regs.fs_base,
                xmm,
                ymm_hi,
                mxcsr,
                mem,
            })
        }

        fn classify_stop(&mut self, status: libc::c_int) -> Result<Option<X86FaultKind>, String> {
            if !libc::WIFSTOPPED(status) {
                self.alive = false;
                return Err(format!("tracee terminated unexpectedly (status={status:#x})"));
            }
            let sig = libc::WSTOPSIG(status);
            if sig == (libc::SIGTRAP | 0x80) {
                return Ok(Some(X86FaultKind::Syscall));
            }
            match sig {
                libc::SIGTRAP => {
                    let info = ptrace_getsiginfo(self.pid)?;
                    if info.si_code == SI_KERNEL || info.si_code == TRAP_BRKPT {
                        Ok(Some(X86FaultKind::Trap))
                    } else {
                        Ok(None)
                    }
                }
                libc::SIGSEGV => Ok(Some(X86FaultKind::Unmapped)),
                libc::SIGBUS => Ok(Some(X86FaultKind::Misaligned)),
                libc::SIGILL => Ok(Some(X86FaultKind::Undefined)),
                libc::SIGFPE => Ok(Some(X86FaultKind::Arithmetic)),
                _ => Ok(Some(X86FaultKind::Other)),
            }
        }
    }

    impl Drop for NativeX86Oracle {
        fn drop(&mut self) {
            if self.pid > 0 {
                unsafe {
                    libc::kill(self.pid, libc::SIGKILL);
                    let _ = waitpid_retry(self.pid);
                }
            }
        }
    }

    impl X86Oracle for NativeX86Oracle {
        fn name(&self) -> &'static str {
            "NativeX86"
        }

        fn load(&mut self, input: &X86TestInput) -> Result<(), String> {
            if !self.alive {
                *self = Self::new()?;
            }
            let desired = coalesce_x86_pages(&input.mapped);
            self.sync_mapped_pages(&desired)?;

            for (base, bytes) in &input.code {
                if bytes.is_empty() {
                    continue;
                }
                self.proc_mem
                    .write_all_at(bytes, *base)
                    .map_err(|e| format!("write code at {base:#x} failed: {e}"))?;
            }
            for (addr, bytes) in &input.mem {
                if bytes.is_empty() {
                    continue;
                }
                self.proc_mem
                    .write_all_at(bytes, *addr)
                    .map_err(|e| format!("write data at {addr:#x} failed: {e}"))?;
            }

            self.write_state(&input.initial)?;
            self.watch = input.watch.clone();
            Ok(())
        }

        fn step(&mut self) -> X86Outcome {
            if !self.alive {
                return X86Outcome::OracleError("tracee is not alive".to_string());
            }

            let status = match ptrace_step(self.pid, libc::PTRACE_SYSEMU_SINGLESTEP) {
                Ok(s) => s,
                Err(e) => return X86Outcome::OracleError(e),
            };
            match self.classify_stop(status) {
                Ok(Some(fault)) => return X86Outcome::Fault(fault),
                Ok(None) => {}
                Err(e) => return X86Outcome::OracleError(e),
            }

            match self.read_state() {
                Ok(state) => X86Outcome::Ok(X86StepOutput::concrete(state)),
                Err(e) => X86Outcome::OracleError(e),
            }
        }
    }
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
mod imp {
    use isa_oracle::x86::{X86Oracle, X86Outcome, X86TestInput};

    /// Stub on non-Linux or non-x86-64 hosts.
    pub struct NativeX86Oracle;

    impl NativeX86Oracle {
        /// Always returns an error when not running on Linux x86-64.
        pub fn new() -> Result<Self, String> {
            Err("NativeX86Oracle requires Linux x86_64".to_string())
        }
    }

    impl X86Oracle for NativeX86Oracle {
        fn name(&self) -> &'static str {
            "NativeX86"
        }

        fn load(&mut self, _input: &X86TestInput) -> Result<(), String> {
            Err("NativeX86Oracle requires Linux x86_64".to_string())
        }

        fn step(&mut self) -> X86Outcome {
            X86Outcome::OracleError("NativeX86Oracle requires Linux x86_64".to_string())
        }
    }
}

pub use imp::NativeX86Oracle;

#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
mod tests {
    use super::*;
    use isa_oracle::x86::{
        PERM_RW, PERM_RX, RFLAGS_AF, RFLAGS_CF, RFLAGS_DF, RFLAGS_OF, RFLAGS_PF, RFLAGS_SF,
        RFLAGS_ZF, diff_x86, reg,
    };
    use unicorn_x86::UnicornX86Oracle;

    const CODE_BASE: u64 = 0x0040_0000;
    const DATA_BASE: u64 = 0x0050_0000;
    const STACK_TOP: u64 = DATA_BASE + 0x800;

    fn base_input(code: Vec<u8>, initial: X86State) -> X86TestInput {
        X86TestInput {
            code: vec![(CODE_BASE, code)],
            mem: Vec::new(),
            mapped: vec![(CODE_BASE, 0x1000, PERM_RX), (DATA_BASE, 0x1000, PERM_RW)],
            watch: vec![(DATA_BASE, 0x100), (STACK_TOP - 0x40, 0x40)],
            initial,
            exit_rip: X86_NO_EXIT_RIP,
            max_steps: 1,
            cpu_profile: None,
        }
    }

    fn cross_check(
        label: &str,
        native: &mut NativeX86Oracle,
        unicorn: &mut UnicornX86Oracle,
        input: &X86TestInput,
        undef_flags_mask: u64,
        undef_gpr_mask: u16,
    ) -> X86Outcome {
        let n_out = native.run(input);
        let u_out = unicorn.run(input);
        let diffs = diff_x86(&n_out, &u_out, undef_flags_mask, undef_gpr_mask);
        assert!(
            diffs.is_empty(),
            "[{label}] NativeX86 vs UnicornX86 mismatch:\n  native={n_out:?}\n  unicorn={u_out:?}\n  diffs={diffs:?}"
        );
        n_out
    }

    #[test]
    fn test_cross_check_alu_and_shifts() {
        let mut native = NativeX86Oracle::new().expect("spawn native oracle");
        let mut unicorn = UnicornX86Oracle::new().expect("init unicorn oracle");

        let cases: Vec<(&str, Vec<u8>, Box<dyn Fn(&mut X86State)>, u64)> = vec![
            // add rax, rbx
            (
                "add64_overflow",
                vec![0x48, 0x01, 0xd8],
                Box::new(|s| {
                    s.set_gpr(reg::RAX, 0x7fff_ffff_ffff_ffff);
                    s.set_gpr(reg::RBX, 1);
                }),
                0,
            ),
            // sub rax, rbx (borrow)
            (
                "sub64_borrow",
                vec![0x48, 0x29, 0xd8],
                Box::new(|s| {
                    s.set_gpr(reg::RAX, 10);
                    s.set_gpr(reg::RBX, 25);
                }),
                0,
            ),
            // xor eax, ebx (32-bit zero-extension + AF undefined)
            (
                "xor32_zext",
                vec![0x31, 0xd8],
                Box::new(|s| {
                    s.set_gpr(reg::RAX, 0xffff_ffff_1234_5678);
                    s.set_gpr(reg::RBX, 0xaaaa_bbbb_0f0f_f0f0);
                }),
                RFLAGS_AF,
            ),
            // and r8, r9 (AF undefined)
            (
                "and64_r8_r9",
                vec![0x4d, 0x21, 0xc8],
                Box::new(|s| {
                    s.set_gpr(reg::R8, 0xf0f0_0f0f_dead_beef);
                    s.set_gpr(reg::R9, 0x0f0f_0f0f_00ff_ff00);
                }),
                RFLAGS_AF,
            ),
            // or rax, -1 (48 83 c8 ff)
            (
                "or64_imm8",
                vec![0x48, 0x83, 0xc8, 0xff],
                Box::new(|s| s.set_gpr(reg::RAX, 0x1234)),
                RFLAGS_AF,
            ),
            // shl rax, 1 (48 d1 e0; AF undefined)
            (
                "shl64_1",
                vec![0x48, 0xd1, 0xe0],
                Box::new(|s| s.set_gpr(reg::RAX, 0xc000_0000_0000_0001)),
                RFLAGS_AF,
            ),
            // shr rax, cl (48 d3 e8; count=5 -> AF|OF undefined)
            (
                "shr64_cl5",
                vec![0x48, 0xd3, 0xe8],
                Box::new(|s| {
                    s.set_gpr(reg::RAX, 0x8000_0000_0000_0123);
                    s.set_gpr(reg::RCX, 5);
                }),
                RFLAGS_AF | RFLAGS_OF,
            ),
            // sar rax, cl (48 d3 f8; count=3 -> AF|OF undefined)
            (
                "sar64_cl3",
                vec![0x48, 0xd3, 0xf8],
                Box::new(|s| {
                    s.set_gpr(reg::RAX, (-123456i64) as u64);
                    s.set_gpr(reg::RCX, 3);
                }),
                RFLAGS_AF | RFLAGS_OF,
            ),
            // ror rax, 7 (48 c1 c8 07; OF undefined for count > 1)
            (
                "ror64_7",
                vec![0x48, 0xc1, 0xc8, 0x07],
                Box::new(|s| s.set_gpr(reg::RAX, 0x0123_4567_89ab_cdef)),
                RFLAGS_OF,
            ),
        ];

        for (label, code, init, undef_flags) in cases {
            let mut st = X86State::new(CODE_BASE, STACK_TOP);
            init(&mut st);
            let inp = base_input(code, st);
            let out = cross_check(label, &mut native, &mut unicorn, &inp, undef_flags, 0);
            assert!(matches!(out, X86Outcome::Ok(_)), "{label} failed: {out:?}");
        }
    }

    #[test]
    fn test_cross_check_mul_div_cmov_setcc_lea_movzx_movsx() {
        let mut native = NativeX86Oracle::new().expect("spawn native oracle");
        let mut unicorn = UnicornX86Oracle::new().expect("init unicorn oracle");

        // mul rbx (48 f7 e3) — SF, ZF, AF, PF undefined
        let mut st = X86State::new(CODE_BASE, STACK_TOP);
        st.set_gpr(reg::RAX, 0xfedc_ba98_7654_3210);
        st.set_gpr(reg::RBX, 0x0123_4567_89ab_cdef);
        let inp = base_input(vec![0x48, 0xf7, 0xe3], st);
        cross_check(
            "mul64",
            &mut native,
            &mut unicorn,
            &inp,
            RFLAGS_SF | RFLAGS_ZF | RFLAGS_AF | RFLAGS_PF,
            0,
        );

        // imul rax, rbx, -17 (48 6b c3 ef) — SF, ZF, AF, PF undefined
        let mut st = X86State::new(CODE_BASE, STACK_TOP);
        st.set_gpr(reg::RBX, 0x0000_1234_5678_9abc);
        let inp = base_input(vec![0x48, 0x6b, 0xc3, 0xef], st);
        cross_check(
            "imul64_imm8",
            &mut native,
            &mut unicorn,
            &inp,
            RFLAGS_SF | RFLAGS_ZF | RFLAGS_AF | RFLAGS_PF,
            0,
        );

        // idiv rbx (48 f7 fb) — all 6 status flags undefined
        let mut st = X86State::new(CODE_BASE, STACK_TOP);
        st.set_gpr(reg::RDX, u64::MAX);
        st.set_gpr(reg::RAX, (-1000i64) as u64);
        st.set_gpr(reg::RBX, 13);
        let inp = base_input(vec![0x48, 0xf7, 0xfb], st);
        let out = cross_check(
            "idiv64",
            &mut native,
            &mut unicorn,
            &inp,
            RFLAGS_STATUS_MASK,
            0,
        );
        if let X86Outcome::Ok(o) = out {
            assert_eq!(o.state.gpr(reg::RAX) as i64, -76);
            assert_eq!(o.state.gpr(reg::RDX) as i64, -12);
        }

        // cmovl rax, rcx (48 0f 4c c1) with SF != OF (taken) and SF == OF (not taken)
        for (flags, expected) in [(RFLAGS_SF, 0x7777), (RFLAGS_SF | RFLAGS_OF, 0x1111)] {
            let mut st = X86State::new(CODE_BASE, STACK_TOP);
            st.set_gpr(reg::RAX, 0x1111);
            st.set_gpr(reg::RCX, 0x7777);
            st.rflags |= flags;
            let inp = base_input(vec![0x48, 0x0f, 0x4c, 0xc1], st);
            let out = cross_check("cmovl", &mut native, &mut unicorn, &inp, 0, 0);
            if let X86Outcome::Ok(o) = out {
                assert_eq!(o.state.gpr(reg::RAX), expected);
            }
        }

        // setge dl (0f 9d c2)
        let mut st = X86State::new(CODE_BASE, STACK_TOP);
        st.set_gpr(reg::RDX, 0xaaaa_bbbb_cccc_dd00);
        st.rflags |= RFLAGS_SF | RFLAGS_OF;
        let inp = base_input(vec![0x0f, 0x9d, 0xc2], st);
        cross_check("setge", &mut native, &mut unicorn, &inp, 0, 0);

        // lea r10, [rdi + rsi*8 + 0x40] (4c 8d 54 f7 40)
        let mut st = X86State::new(CODE_BASE, STACK_TOP);
        st.set_gpr(reg::RDI, 0x1000);
        st.set_gpr(reg::RSI, 0x20);
        let inp = base_input(vec![0x4c, 0x8d, 0x54, 0xf7, 0x40], st);
        cross_check("lea_sib", &mut native, &mut unicorn, &inp, 0, 0);

        // movzx rax, word ptr [rbx] (48 0f b7 03)
        let mut st = X86State::new(CODE_BASE, STACK_TOP);
        st.set_gpr(reg::RBX, DATA_BASE + 0x10);
        let mut inp = base_input(vec![0x48, 0x0f, 0xb7, 0x03], st);
        inp.mem.push((DATA_BASE + 0x10, vec![0xfe, 0xca]));
        cross_check("movzx_m16", &mut native, &mut unicorn, &inp, 0, 0);

        // movsx rdx, byte ptr [rbx] (48 0f be 13)
        let mut st = X86State::new(CODE_BASE, STACK_TOP);
        st.set_gpr(reg::RBX, DATA_BASE + 0x10);
        let mut inp = base_input(vec![0x48, 0x0f, 0xbe, 0x13], st);
        inp.mem.push((DATA_BASE + 0x10, vec![0x80]));
        cross_check("movsx_m8", &mut native, &mut unicorn, &inp, 0, 0);
    }

    #[test]
    fn test_cross_check_branches_push_pop_call_ret() {
        let mut native = NativeX86Oracle::new().expect("spawn native oracle");
        let mut unicorn = UnicornX86Oracle::new().expect("init unicorn oracle");

        // Multi-step program exercising push, pop, call, ret, cmp, jcc, jmp:
        //   0x00: 50                 push rax
        //   0x01: 48 83 f8 05        cmp rax, 5
        //   0x05: 75 07              jne +7 (to 0x0e)
        //   0x07: e8 0c 00 00 00     call +12 (0x0c + 0x0c = 0x18)
        //   0x0c: eb 05              jmp +5 (to 0x13)
        //   0x0e: 48 83 c0 01        add rax, 1
        //   0x12: 90                 nop
        //   0x13: 5b                 pop rbx
        //   0x14: (exit_rip)
        //   0x14..0x17: 90 90 90 90
        //   0x18: 48 01 c0           add rax, rax
        //   0x1b: c3                 ret
        let code = vec![
            0x50, // 0x00: push rax
            0x48, 0x83, 0xf8, 0x05, // 0x01: cmp rax, 5
            0x75, 0x07, // 0x05: jne 0x0e
            0xe8, 0x0c, 0x00, 0x00, 0x00, // 0x07: call 0x18
            0xeb, 0x05, // 0x0c: jmp 0x13
            0x48, 0x83, 0xc0, 0x01, // 0x0e: add rax, 1
            0x90, // 0x12: nop
            0x5b, // 0x13: pop rbx
            0x90, 0x90, 0x90, 0x90, // 0x14..0x17
            0x48, 0x01, 0xc0, // 0x18: add rax, rax
            0xc3, // 0x1b: ret
        ];

        for init_rax in [5u64, 9u64] {
            let mut st = X86State::new(CODE_BASE, STACK_TOP);
            st.set_gpr(reg::RAX, init_rax);
            let mut inp = base_input(code.clone(), st);
            inp.exit_rip = CODE_BASE + 0x14;
            inp.max_steps = 20;
            let out = cross_check(
                &format!("branch_call_ret_{init_rax}"),
                &mut native,
                &mut unicorn,
                &inp,
                0,
                0,
            );
            if let X86Outcome::Ok(o) = out {
                assert_eq!(o.state.gpr(reg::RAX), 10);
                assert_eq!(o.state.gpr(reg::RBX), init_rax);
                assert_eq!(o.state.gpr(reg::RSP), STACK_TOP);
            }
        }
    }

    #[test]
    fn test_cross_check_rep_movsb_lock_cmpxchg_and_fs_load() {
        let mut native = NativeX86Oracle::new().expect("spawn native oracle");
        let mut unicorn = UnicornX86Oracle::new().expect("init unicorn oracle");

        // 1a. rep movsb (f3 a4) single hardware iteration (matches both TF=1 silicon and Unicorn)
        let mut st = X86State::new(CODE_BASE, STACK_TOP);
        st.set_gpr(reg::RSI, DATA_BASE + 0x10);
        st.set_gpr(reg::RDI, DATA_BASE + 0x40);
        st.set_gpr(reg::RCX, 12);
        let mut inp = base_input(vec![0xf3, 0xa4], st);
        inp.mem.push((DATA_BASE + 0x10, b"hello_x86_64".to_vec()));
        let out = cross_check("rep_movsb_step1", &mut native, &mut unicorn, &inp, 0, 0);
        if let X86Outcome::Ok(o) = out {
            assert_eq!(o.state.gpr(reg::RCX), 11);
            assert_eq!(o.state.rip, CODE_BASE);
            assert_eq!(o.state.mem.get(&(DATA_BASE + 0x40)), Some(&b'h'));
        }

        // 1b. rep movsb (f3 a4) full completion forward (DF=0)
        inp.exit_rip = CODE_BASE + 2;
        inp.max_steps = 32;
        let out = cross_check("rep_movsb_fwd", &mut native, &mut unicorn, &inp, 0, 0);
        if let X86Outcome::Ok(o) = out {
            assert_eq!(
                o.state.mem_bytes(DATA_BASE + 0x40, 12).as_deref(),
                Some(b"hello_x86_64".as_slice())
            );
            assert_eq!(o.state.gpr(reg::RCX), 0);
            assert_eq!(o.state.rip, CODE_BASE + 2);
        }

        // 2. rep movsb (f3 a4) full completion backward (DF=1)
        let mut st = X86State::new(CODE_BASE, STACK_TOP);
        st.set_gpr(reg::RSI, DATA_BASE + 0x13);
        st.set_gpr(reg::RDI, DATA_BASE + 0x43);
        st.set_gpr(reg::RCX, 4);
        st.rflags |= RFLAGS_DF;
        let mut inp = base_input(vec![0xf3, 0xa4], st);
        inp.mem.push((DATA_BASE + 0x10, vec![0x11, 0x22, 0x33, 0x44]));
        inp.exit_rip = CODE_BASE + 2;
        inp.max_steps = 16;
        let out = cross_check("rep_movsb_bwd", &mut native, &mut unicorn, &inp, 0, 0);
        if let X86Outcome::Ok(o) = out {
            assert_eq!(
                o.state.mem_bytes(DATA_BASE + 0x40, 4).as_deref(),
                Some([0x11, 0x22, 0x33, 0x44].as_slice())
            );
            assert_eq!(o.state.gpr(reg::RCX), 0);
        }

        // 2b. bsf rax, rbx (48 0f bc c3) with src==0 exercises undef_gpr_mask & undef_flags_mask
        let mut st = X86State::new(CODE_BASE, STACK_TOP);
        st.set_gpr(reg::RAX, 0x1234);
        st.set_gpr(reg::RBX, 0);
        let inp = base_input(vec![0x48, 0x0f, 0xbc, 0xc3], st);
        let out = cross_check(
            "bsf_zero_undef_dst",
            &mut native,
            &mut unicorn,
            &inp,
            RFLAGS_CF | RFLAGS_OF | RFLAGS_SF | RFLAGS_AF | RFLAGS_PF,
            1u16 << reg::RAX,
        );
        if let X86Outcome::Ok(o) = out {
            assert!(o.state.flag_zf());
        }

        // 3. lock cmpxchg [rdi], rsi (f0 48 0f b1 37): both match and mismatch cases
        for (mem_val, rax_val, expect_zf) in [(0x42u64, 0x42u64, true), (0x99u64, 0x42u64, false)] {
            let mut st = X86State::new(CODE_BASE, STACK_TOP);
            st.set_gpr(reg::RAX, rax_val);
            st.set_gpr(reg::RDI, DATA_BASE + 0x20);
            st.set_gpr(reg::RSI, 0xdead_beef_cafe_babe);
            let mut inp = base_input(vec![0xf0, 0x48, 0x0f, 0xb1, 0x37], st);
            inp.mem
                .push((DATA_BASE + 0x20, mem_val.to_le_bytes().to_vec()));
            let out = cross_check(
                &format!("lock_cmpxchg_{expect_zf}"),
                &mut native,
                &mut unicorn,
                &inp,
                0,
                0,
            );
            if let X86Outcome::Ok(o) = out {
                assert_eq!(o.state.flag_zf(), expect_zf);
            }
        }

        // 4. fs: load: mov rax, qword ptr fs:[0x28] (64 48 8b 04 25 28 00 00 00)
        let mut st = X86State::new(CODE_BASE, STACK_TOP);
        st.fs_base = DATA_BASE + 0x20;
        let mut inp = base_input(vec![0x64, 0x48, 0x8b, 0x04, 0x25, 0x28, 0, 0, 0], st);
        inp.mem.push((
            DATA_BASE + 0x48,
            0xfeed_face_caf0_1234u64.to_le_bytes().to_vec(),
        ));
        let out = cross_check("fs_load", &mut native, &mut unicorn, &inp, 0, 0);
        if let X86Outcome::Ok(o) = out {
            assert_eq!(o.state.gpr(reg::RAX), 0xfeed_face_caf0_1234);
        }
    }

    #[test]
    fn test_cross_check_sse2_suite() {
        let mut native = NativeX86Oracle::new().expect("spawn native oracle");
        let mut unicorn = UnicornX86Oracle::new().expect("init unicorn oracle");

        // 1. movups xmm0, [rdi] (0f 10 07) — unaligned address DATA_BASE + 3
        let mut st = X86State::new(CODE_BASE, STACK_TOP);
        st.set_gpr(reg::RDI, DATA_BASE + 3);
        let mut inp = base_input(vec![0x0f, 0x10, 0x07], st);
        inp.mem.push((
            DATA_BASE + 3,
            (0..16u8).map(|i| i.wrapping_mul(17)).collect(),
        ));
        cross_check("sse2_movups_load", &mut native, &mut unicorn, &inp, 0, 0);

        // 2. movups [rdi], xmm5 (0f 11 2f)
        let mut st = X86State::new(CODE_BASE, STACK_TOP);
        st.set_gpr(reg::RDI, DATA_BASE + 5);
        st.xmm[5] = 0x0123_4567_89ab_cdef_fedc_ba98_7654_3210;
        let inp = base_input(vec![0x0f, 0x11, 0x2f], st);
        cross_check("sse2_movups_store", &mut native, &mut unicorn, &inp, 0, 0);

        // 3. xorps xmm2, xmm14 (41 0f 57 d6)
        let mut st = X86State::new(CODE_BASE, STACK_TOP);
        st.xmm[2] = 0xaaaa_bbbb_cccc_dddd_1111_2222_3333_4444;
        st.xmm[14] = 0xffff_0000_ffff_0000_0f0f_f0f0_5555_aaaa;
        let inp = base_input(vec![0x41, 0x0f, 0x57, 0xd6], st);
        cross_check("sse2_xorps", &mut native, &mut unicorn, &inp, 0, 0);

        // 4. pcmpeqb xmm0, xmm1 (66 0f 74 c1)
        let mut st = X86State::new(CODE_BASE, STACK_TOP);
        st.xmm[0] = u128::from_le_bytes(*b"0123456789abcdef");
        st.xmm[1] = u128::from_le_bytes(*b"0123X567Y9abcdZf");
        let inp = base_input(vec![0x66, 0x0f, 0x74, 0xc1], st);
        cross_check("sse2_pcmpeqb", &mut native, &mut unicorn, &inp, 0, 0);

        // 5. pmovmskb eax, xmm0 (66 0f d7 c0)
        let mut st = X86State::new(CODE_BASE, STACK_TOP);
        st.xmm[0] = u128::from_le_bytes([
            0x80, 0x00, 0xff, 0x7f, 0x81, 0x01, 0xfe, 0x40, 0x90, 0x10, 0x00, 0x80, 0x7f, 0x80,
            0x00, 0xff,
        ]);
        let inp = base_input(vec![0x66, 0x0f, 0xd7, 0xc0], st);
        cross_check("sse2_pmovmskb", &mut native, &mut unicorn, &inp, 0, 0);

        // 6a. addsd xmm0, xmm1 (f2 0f 58 c1) — exact sum preserves upper 64 bits and MXCSR
        let mut st = X86State::new(CODE_BASE, STACK_TOP);
        st.xmm[0] = (0xdead_beef_cafe_babeu128 << 64) | (1.5f64.to_bits() as u128);
        st.xmm[1] = 2.25f64.to_bits() as u128;
        let inp = base_input(vec![0xf2, 0x0f, 0x58, 0xc1], st);
        let out = cross_check("sse2_addsd_exact", &mut native, &mut unicorn, &inp, 0, 0);
        if let X86Outcome::Ok(o) = out {
            assert_eq!(o.state.xmm[0] >> 64, 0xdead_beef_cafe_babe);
            assert_eq!(f64::from_bits(o.state.xmm[0] as u64), 3.75);
        }

        // 6b. addsd xmm0, xmm1 (1.0 + 0.1) — inexact: verify real silicon sets MXCSR.PE (0x20)
        // while XMM0 bits agree bit-for-bit with Unicorn (QEMU 5.0 omits sticky MXCSR[5:0]).
        let mut st = X86State::new(CODE_BASE, STACK_TOP);
        st.xmm[0] = (0x1122_3344_5566_7788u128 << 64) | (1.0f64.to_bits() as u128);
        st.xmm[1] = 0.1f64.to_bits() as u128;
        let inp = base_input(vec![0xf2, 0x0f, 0x58, 0xc1], st);
        let (n_inexact, u_inexact) = (native.run(&inp), unicorn.run(&inp));
        match (&n_inexact, &u_inexact) {
            (X86Outcome::Ok(no), X86Outcome::Ok(uo)) => {
                assert_eq!(no.state.xmm[0], uo.state.xmm[0]);
                assert_eq!(no.state.mxcsr, isa_oracle::x86::MXCSR_DEFAULT | 0x20);
            }
            _ => panic!("inexact addsd failed: native={n_inexact:?}, unicorn={u_inexact:?}"),
        }

        // 7. ucomisd xmm0, xmm1 (66 0f 2e c1) — lt, eq, gt, unordered (NaN)
        for (name, a, b) in [
            ("ucomisd_lt", -2.5f64, 3.0f64),
            ("ucomisd_eq", 42.0f64, 42.0f64),
            ("ucomisd_gt", 100.0f64, 1.0f64),
            ("ucomisd_nan", f64::NAN, 1.0f64),
        ] {
            let mut st = X86State::new(CODE_BASE, STACK_TOP);
            st.xmm[0] = a.to_bits() as u128;
            st.xmm[1] = b.to_bits() as u128;
            st.rflags |= RFLAGS_CF | RFLAGS_PF | RFLAGS_ZF | RFLAGS_OF | RFLAGS_SF | RFLAGS_AF;
            let inp = base_input(vec![0x66, 0x0f, 0x2e, 0xc1], st);
            cross_check(name, &mut native, &mut unicorn, &inp, 0, 0);
        }

        // 8a. cvttsd2si rax, xmm0 (f2 48 0f 2c c0) — exact integer floats match full MXCSR
        for (name, x, expected) in [
            ("cvttsd2si_exact_pos", 123.0f64, 123i64),
            ("cvttsd2si_exact_neg", -987.0f64, -987i64),
        ] {
            let mut st = X86State::new(CODE_BASE, STACK_TOP);
            st.xmm[0] = x.to_bits() as u128;
            let inp = base_input(vec![0xf2, 0x48, 0x0f, 0x2c, 0xc0], st);
            let out = cross_check(name, &mut native, &mut unicorn, &inp, 0, 0);
            if let X86Outcome::Ok(o) = out {
                assert_eq!(o.state.gpr(reg::RAX) as i64, expected);
            }
        }

        // 8b. cvttsd2si rax, xmm0 — fractional inputs truncate identically and set MXCSR.PE on silicon
        for (x, expected) in [(123.9f64, 123i64), (-987.6f64, -987i64)] {
            let mut st = X86State::new(CODE_BASE, STACK_TOP);
            st.xmm[0] = x.to_bits() as u128;
            let inp = base_input(vec![0xf2, 0x48, 0x0f, 0x2c, 0xc0], st);
            match (native.run(&inp), unicorn.run(&inp)) {
                (X86Outcome::Ok(no), X86Outcome::Ok(uo)) => {
                    assert_eq!(no.state.gpr(reg::RAX) as i64, expected);
                    assert_eq!(uo.state.gpr(reg::RAX) as i64, expected);
                    assert_eq!(no.state.mxcsr, isa_oracle::x86::MXCSR_DEFAULT | 0x20);
                }
                (n, u) => panic!("cvttsd2si({x}) failed: native={n:?}, unicorn={u:?}"),
            }
        }
    }

    #[test]
    fn test_cross_check_faults_and_recovery() {
        let mut native = NativeX86Oracle::new().expect("spawn native oracle");
        let mut unicorn = UnicornX86Oracle::new().expect("init unicorn oracle");

        // Unmapped load -> Fault(Unmapped)
        let inp_segv = X86TestInput::single_insn(X86State::new(CODE_BASE, 0), vec![0x48, 0x8b, 0x03]);
        assert_eq!(
            cross_check("fault_unmapped", &mut native, &mut unicorn, &inp_segv, 0, 0),
            X86Outcome::Fault(X86FaultKind::Unmapped)
        );

        // Divide by zero -> Fault(Arithmetic)
        let inp_div0 = X86TestInput::single_insn(X86State::new(CODE_BASE, 0), vec![0x48, 0xf7, 0xf3]);
        assert_eq!(
            cross_check("fault_div0", &mut native, &mut unicorn, &inp_div0, 0, 0),
            X86Outcome::Fault(X86FaultKind::Arithmetic)
        );

        // ud2 -> Fault(Undefined)
        let inp_ud2 = X86TestInput::single_insn(X86State::new(CODE_BASE, 0), vec![0x0f, 0x0b]);
        assert_eq!(
            cross_check("fault_ud2", &mut native, &mut unicorn, &inp_ud2, 0, 0),
            X86Outcome::Fault(X86FaultKind::Undefined)
        );

        // syscall -> Fault(Syscall) (never executed in kernel!)
        let inp_sys = X86TestInput::single_insn(X86State::new(CODE_BASE, 0), vec![0x0f, 0x05]);
        assert_eq!(
            cross_check("fault_syscall", &mut native, &mut unicorn, &inp_sys, 0, 0),
            X86Outcome::Fault(X86FaultKind::Syscall)
        );

        // Recover cleanly after syscall & remap different virtual pages!
        let mut st = X86State::new(CODE_BASE + 0x10_0000, STACK_TOP);
        st.set_gpr(reg::RAX, 40);
        let inp_recover = X86TestInput {
            code: vec![(CODE_BASE + 0x10_0000, vec![0x48, 0x83, 0xc0, 0x02])],
            mem: Vec::new(),
            mapped: vec![
                (CODE_BASE + 0x10_0000, 0x1000, PERM_RX),
                (DATA_BASE, 0x1000, PERM_RW),
            ],
            watch: Vec::new(),
            initial: st,
            exit_rip: X86_NO_EXIT_RIP,
            max_steps: 1,
            cpu_profile: None,
        };
        let out = cross_check(
            "recover_after_syscall_and_remap",
            &mut native,
            &mut unicorn,
            &inp_recover,
            0,
            0,
        );
        match out {
            X86Outcome::Ok(o) => assert_eq!(o.state.gpr(reg::RAX), 42),
            other => panic!("expected Ok after recovery, got {other:?}"),
        }
    }

    #[test]
    fn test_ymm_hi_xstate_roundtrip_and_avx2() {
        let mut native = NativeX86Oracle::new().expect("spawn native oracle");
        let mut unicorn = UnicornX86Oracle::new().expect("init unicorn oracle");

        // 1. Legacy SSE2 `paddd xmm0, xmm1` (`66 0f fe c1`) preserves ALL 16 `ymm_hi` registers
        // identically across real silicon and Unicorn!
        let mut st_sse = X86State::new(CODE_BASE, STACK_TOP);
        for i in 0..16 {
            st_sse.xmm[i] = ((i as u128 + 1) << 64) | (0x1000u128 + i as u128);
            st_sse.ymm_hi[i] = (0xdead_beef_0000_0000u128 + i as u128) << 64
                | (0xcafe_babe_1234_5600u128 + i as u128);
        }
        let inp_sse = base_input(vec![0x66, 0x0f, 0xfe, 0xc1], st_sse.clone());
        let out_sse = cross_check("sse2_preserves_ymm_hi", &mut native, &mut unicorn, &inp_sse, 0, 0);
        match out_sse {
            X86Outcome::Ok(o) => assert_eq!(o.state.ymm_hi, st_sse.ymm_hi),
            other => panic!("expected Ok, got {other:?}"),
        }

        // 2. Subsequent run with all-zero `ymm_hi` must NOT leak prior tracee `YMM_Hi128` state!
        let st_zero = X86State::new(CODE_BASE, STACK_TOP);
        let inp_nop = base_input(vec![0x90], st_zero);
        let out_nop = cross_check("zero_ymm_hi_no_leak", &mut native, &mut unicorn, &inp_nop, 0, 0);
        match out_nop {
            X86Outcome::Ok(o) => assert_eq!(o.state.ymm_hi, [0u128; 16]),
            other => panic!("expected Ok, got {other:?}"),
        }

        // 3. On AVX2-capable hosts, verify `vzeroupper`, `vzeroall`, 128-bit VEX zeroing of
        // `ymm_hi[dst]`, and 256-bit `vpaddd ymm0, ymm1, ymm2`.
        if std::is_x86_feature_detected!("avx2") {
            // vzeroupper (c5 f8 77)
            let inp_vu = base_input(vec![0xc5, 0xf8, 0x77], st_sse.clone());
            match native.run(&inp_vu) {
                X86Outcome::Ok(o) => {
                    assert_eq!(o.state.xmm, st_sse.xmm);
                    assert_eq!(o.state.ymm_hi, [0u128; 16]);
                }
                other => panic!("vzeroupper failed: {other:?}"),
            }

            // vzeroall (c5 fc 77)
            let inp_va = base_input(vec![0xc5, 0xfc, 0x77], st_sse.clone());
            match native.run(&inp_va) {
                X86Outcome::Ok(o) => {
                    assert_eq!(o.state.xmm, [0u128; 16]);
                    assert_eq!(o.state.ymm_hi, [0u128; 16]);
                }
                other => panic!("vzeroall failed: {other:?}"),
            }

            // 128-bit `vpaddd xmm0, xmm1, xmm2` (c5 f1 fe c2): zeroes ymm_hi[0], preserves ymm_hi[1..16]
            let inp_v128 = base_input(vec![0xc5, 0xf1, 0xfe, 0xc2], st_sse.clone());
            match native.run(&inp_v128) {
                X86Outcome::Ok(o) => {
                    assert_eq!(o.state.ymm_hi[0], 0);
                    for i in 1..16 {
                        assert_eq!(o.state.ymm_hi[i], st_sse.ymm_hi[i], "ymm_hi[{i}] clobbered");
                    }
                }
                other => panic!("128-bit vpaddd failed: {other:?}"),
            }

            // 256-bit `vpaddd ymm0, ymm1, ymm2` (c5 f5 fe c2): adds upper 128-bit dwords too!
            let mut st_256 = st_sse.clone();
            st_256.xmm[1] = 0x0000_0001_0000_0002_0000_0003_0000_0004;
            st_256.xmm[2] = 0x0000_0010_0000_0020_0000_0030_0000_0040;
            st_256.ymm_hi[1] = 0x0000_0005_0000_0006_0000_0007_0000_0008;
            st_256.ymm_hi[2] = 0x0000_0050_0000_0060_0000_0070_0000_0080;
            let inp_v256 = base_input(vec![0xc5, 0xf5, 0xfe, 0xc2], st_256.clone());
            match native.run(&inp_v256) {
                X86Outcome::Ok(o) => {
                    assert_eq!(o.state.xmm[0], 0x0000_0011_0000_0022_0000_0033_0000_0044);
                    assert_eq!(o.state.ymm_hi[0], 0x0000_0055_0000_0066_0000_0077_0000_0088);
                    for i in 1..16 {
                        assert_eq!(o.state.ymm_hi[i], st_256.ymm_hi[i]);
                    }
                }
                other => panic!("256-bit vpaddd failed: {other:?}"),
            }
        }
    }
}
