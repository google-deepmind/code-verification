/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Syscalls
public import ProofLib.Arm64
public import VerifiedLibraries.Musl.Proofs.Interfaces

/-!
# Reusable Linux Syscall Wrapper Contracts (`VerifiedLibraries.Musl.Proofs.Syscalls.Defs`)

Position-independent AAPCS64 contracts (`AbiSpec`) and `#derive_abi_frames` witnesses for Zig 0.17.1
/ musl 1.2.5 Linux syscall wrappers:
1. `madvise`: `madviseInvalidSpec`, `madviseWipeOnForkSpec`, `madviseNoopSpec`, `madviseZeroSpec`.
2. `syscall(SYS_getrandom)` & `getrandom`: `syscallGetrandomUninitSpec`, `syscallGetrandomSpec`,
   `syscallGetrandomZeroSpec`, `sccpGetrandom{,Uninit,Init,Zero}Spec`, and
   `getrandom{Raw,Uninit,Init,Zero}Spec`.
3. `sysconf(_SC_PAGESIZE = 30)`: `sysconfPageSizeSpec`.
4. Time & vDSO (`clock_gettime`, `cgt_init`, `__vdsosym`, `gettimeofday`, `time`):
   `encodeAuxvPairs`, `AuxvPairsCtx`, `VdsoFuncInv`, `clockGettimeUninitSpec`, `clockGettimeSpec`,
   `vdsoClockGettime{Uninit,}CalleeSpec`, `clockGettimeVdso{Uninit,}Spec`,
   `clockGettimeBundle{Uninit,}Spec`, `cgtInitNoVdsoSpec`, `vdsosymAbsentSpec`,
   `clockGettimeRealtimeCalleeSpec`, `gettimeofday{Null,Uninit,}Spec`,
   `time{Null,OutUninit,Out}Spec`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Syscalls

open Arm64 Arm64.Process AtomSep VerifiedLibraries.Musl

public section

/-! ## 1. `madvise` Contracts -/

/-- `madvise(addr, len, advice)` when `advice` fails Linux's upfront `madvise_behavior_valid`
    check (e.g., `advice = -1`): sets `*errno := EINVAL` (`22`) and returns `-1#32` (`0xffffffff`). -/
@[expose] def madviseInvalidSpec : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜isMadviseBehaviorValid ((rb.x2.truncate 32).signExtend 64) = false⌝ ∗ ErrnoOwn
  post := fun _ rb' =>
    ⌜rb'.x0 = 0xffffffff#64⌝ ∗ ErrnoOwn

#derive_abi_frames madviseInvalidSpec

/-- `madvise(addr, len, MADV_WIPEONFORK = 18)` on any owned anonymous mapped region `P`
    witnessed by `MunmapRegion P addr (Arm64.pageAlignUp len) refund`: returns `0` and preserves
    `P ∗ anonRange addr (Arm64.pageAlignUp len)`. -/
@[expose] def madviseWipeOnForkSpec (addr : BitVec 64) (len : Nat) (P : SepProp) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = addr ∧ rb.x1 = BitVec.ofNat 64 len ∧ rb.x2.truncate 32 = 18#32 ∧
      addr.toNat % PAGE_SIZE = 0 ∧ 0 < len ∧ len < 2 ^ 64 ∧
      addr.toNat + Arm64.pageAlignUp len ≤ USER_VA_LIMIT⌝ ∗
    P ∗ anonRange addr (Arm64.pageAlignUp len)
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗ P ∗ anonRange addr (Arm64.pageAlignUp len)

#derive_abi_frames madviseWipeOnForkSpec

/-- `madvise(addr, len, advice)` for any behavioral/hugepage/coredump/keeponfork noop hint
    (`isMadviseNoopHint (advice.zeroExtend 64) = true`) on an owned anonymous mapped region `P`:
    returns `0` and preserves `P ∗ anonRange addr (Arm64.pageAlignUp len)`. -/
@[expose] def madviseNoopSpec (addr : BitVec 64) (len : Nat) (advice : BitVec 32) (P : SepProp) :
    AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = addr ∧ rb.x1 = BitVec.ofNat 64 len ∧ rb.x2.truncate 32 = advice ∧
      isMadviseNoopHint (advice.zeroExtend 64) = true ∧
      addr.toNat % PAGE_SIZE = 0 ∧ 0 < len ∧ len < 2 ^ 64 ∧
      addr.toNat + Arm64.pageAlignUp len ≤ USER_VA_LIMIT⌝ ∗
    P ∗ anonRange addr (Arm64.pageAlignUp len)
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗ P ∗ anonRange addr (Arm64.pageAlignUp len)

#derive_abi_frames madviseNoopSpec

/-- `madvise(addr, 0, advice)` with zero length and any modeled advice: returns `0` without
    touching memory. -/
@[expose] def madviseZeroSpec (addr : BitVec 64) (advice : BitVec 32) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = addr ∧ rb.x1 = 0#64 ∧ rb.x2.truncate 32 = advice ∧
      (advice.zeroExtend 64 = MADV_DONTNEED ∨ advice.zeroExtend 64 = MADV_FREE ∨
       advice.zeroExtend 64 = MADV_WIPEONFORK ∨
       isMadviseNoopHint (advice.zeroExtend 64) = true) ∧
      addr.toNat % PAGE_SIZE = 0 ∧ addr.toNat ≤ USER_VA_LIMIT⌝
  post := fun _ rb' => ⌜rb'.x0 = 0#64⌝

#derive_abi_frames madviseZeroSpec

/-! ## 2. `syscall(SYS_getrandom, ...)` & `getrandom` Contracts -/

/-- `syscall(SYS_getrandom, bufPtr, len, flags)` into an uninitialized `len`-byte buffer. -/
@[expose] def syscallGetrandomUninitSpec (bufPtr : BitVec 64) (len : Nat) (flags : BitVec 32) :
    AbiSpec where
  stackNeed := 240
  pre := fun rb =>
    ⌜rb.x0 = SYS_GETRANDOM ∧ rb.x1 = bufPtr ∧ rb.x2 = BitVec.ofNat 64 len ∧
      rb.x3.truncate 32 = flags ∧
      0 < len ∧ len ≤ MAX_RW_COUNT ∧
      flags &&& ~~~GRND_KNOWN_MASK = 0#32 ∧
      flags &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE)⌝ ∗
    ptsToUninit bufPtr len
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 len⌝ ∗
    ∃ₛ bytes : List (BitVec 8), ⌜bytes.length = len⌝ ∗ ptsTo bufPtr .full bytes

#derive_abi_frames syscallGetrandomUninitSpec

/-- `syscall(SYS_getrandom, bufPtr, oldBytes.length, flags)` overwriting an initialized buffer. -/
@[expose] def syscallGetrandomSpec (bufPtr : BitVec 64) (oldBytes : List (BitVec 8))
    (flags : BitVec 32) : AbiSpec where
  stackNeed := 240
  pre := fun rb =>
    ⌜rb.x0 = SYS_GETRANDOM ∧ rb.x1 = bufPtr ∧ rb.x2 = BitVec.ofNat 64 oldBytes.length ∧
      rb.x3.truncate 32 = flags ∧
      0 < oldBytes.length ∧ oldBytes.length ≤ MAX_RW_COUNT ∧
      flags &&& ~~~GRND_KNOWN_MASK = 0#32 ∧
      flags &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE)⌝ ∗
    ptsTo bufPtr .full oldBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 oldBytes.length⌝ ∗
    ∃ₛ bytes : List (BitVec 8), ⌜bytes.length = oldBytes.length⌝ ∗ ptsTo bufPtr .full bytes

#derive_abi_frames syscallGetrandomSpec

/-- `syscall(SYS_getrandom, bufPtr, 0, flags)` with zero length (`bufPtr ≤ USER_VA_LIMIT`). -/
@[expose] def syscallGetrandomZeroSpec (bufPtr : BitVec 64) (flags : BitVec 32) : AbiSpec where
  stackNeed := 240
  pre := fun rb =>
    ⌜rb.x0 = SYS_GETRANDOM ∧ rb.x1 = bufPtr ∧ rb.x2 = 0#64 ∧
      rb.x3.truncate 32 = flags ∧
      bufPtr.toNat ≤ USER_VA_LIMIT ∧
      flags &&& ~~~GRND_KNOWN_MASK = 0#32 ∧
      flags &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE)⌝
  post := fun _ rb' => ⌜rb'.x0 = 0#64⌝

#derive_abi_frames syscallGetrandomZeroSpec

/-- Parameterized contract for `__syscall_cp(SYS_getrandom, buf, buflen, flags, 0, 0, 0)`. -/
@[expose] def sccpGetrandomSpec (sccpStack : Nat) (buf buflen : BitVec 64) (flags : BitVec 32)
    (preSys : SepProp) (rawRet : BitVec 64) (postSys : SepProp) : AbiSpec where
  stackNeed := sccpStack
  pre := fun rb =>
    ⌜rb.x0 = SYS_GETRANDOM ∧ rb.x1 = buf ∧ rb.x2 = buflen ∧
      rb.x3 = flags.zeroExtend 64 ∧ rb.x4 = 0#64 ∧ rb.x5 = 0#64 ∧ rb.x6 = 0#64⌝ ∗ preSys
  post := fun _ rb' => ⌜rb'.x0 = rawRet⌝ ∗ postSys

#derive_abi_frames sccpGetrandomSpec

/-- Concrete `__syscall_cp` / `__syscall_cp_c` contract for `SYS_getrandom` (uninit buffer). -/
@[expose] def sccpGetrandomUninitSpec (buf buflen : BitVec 64) (flags : BitVec 32) : AbiSpec :=
  sccpGetrandomSpec 0 buf buflen flags
    (⌜flags &&& ~~~GRND_KNOWN_MASK = 0#32 ∧
      flags &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE) ∧
      0 < buflen.toNat ∧ buflen.toNat ≤ MAX_RW_COUNT⌝ ∗ ptsToUninit buf buflen.toNat)
    buflen (∃ₛ bytes : List (BitVec 8), ⌜bytes.length = buflen.toNat⌝ ∗ ptsTo buf .full bytes)

#derive_abi_frames sccpGetrandomUninitSpec

/-- Concrete `__syscall_cp` / `__syscall_cp_c` contract for `SYS_getrandom` (init buffer). -/
@[expose] def sccpGetrandomInitSpec (buf buflen : BitVec 64) (flags : BitVec 32)
    (oldBs : List (BitVec 8)) : AbiSpec :=
  sccpGetrandomSpec 0 buf buflen flags
    (⌜flags &&& ~~~GRND_KNOWN_MASK = 0#32 ∧
      flags &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE) ∧
      0 < buflen.toNat ∧ buflen.toNat ≤ MAX_RW_COUNT ∧ oldBs.length = buflen.toNat⌝ ∗
      ptsTo buf .full oldBs)
    buflen (∃ₛ bytes : List (BitVec 8), ⌜bytes.length = buflen.toNat⌝ ∗ ptsTo buf .full bytes)

#derive_abi_frames sccpGetrandomInitSpec

/-- Concrete `__syscall_cp` / `__syscall_cp_c` contract for `SYS_getrandom` (`buflen = 0`). -/
@[expose] def sccpGetrandomZeroSpec (buf : BitVec 64) (flags : BitVec 32) : AbiSpec :=
  sccpGetrandomSpec 0 buf 0#64 flags
    ⌜flags &&& ~~~GRND_KNOWN_MASK = 0#32 ∧
      flags &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE) ∧
      buf.toNat ≤ USER_VA_LIMIT⌝ 0#64 emp

#derive_abi_frames sccpGetrandomZeroSpec

/-- Parameterized non-error contract for `getrandom(buf, buflen, flags)` when `__syscall_cp`
    returns `rawRet < Pure.syscallErrThreshold`. -/
@[expose] def getrandomRawSpec (sccpStack : Nat) (buf buflen : BitVec 64) (flags : BitVec 32)
    (preSys : SepProp) (rawRet : BitVec 64) (postSys : SepProp) : AbiSpec where
  stackNeed := 16 + sccpStack
  pre := fun rb =>
    ⌜rb.x0 = buf ∧ rb.x1 = buflen ∧ rb.x2.truncate 32 = flags ∧
      rawRet < Pure.syscallErrThreshold⌝ ∗ preSys
  post := fun _ rb' => ⌜rb'.x0 = rawRet⌝ ∗ postSys

#derive_abi_frames getrandomRawSpec

/-- End-to-end `getrandom(buf, buflen, flags)` contract for an uninitialized buffer. -/
@[expose] def getrandomUninitSpec (buf buflen : BitVec 64) (flags : BitVec 32) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = buf ∧ rb.x1 = buflen ∧ rb.x2.truncate 32 = flags ∧
      flags &&& ~~~GRND_KNOWN_MASK = 0#32 ∧
      flags &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE) ∧
      0 < buflen.toNat ∧ buflen.toNat ≤ MAX_RW_COUNT⌝ ∗ ptsToUninit buf buflen.toNat
  post := fun _ rb' =>
    ⌜rb'.x0 = buflen⌝ ∗
    ∃ₛ bytes : List (BitVec 8), ⌜bytes.length = buflen.toNat⌝ ∗ ptsTo buf .full bytes

#derive_abi_frames getrandomUninitSpec

/-- End-to-end `getrandom(buf, buflen, flags)` contract overwriting an initialized buffer. -/
@[expose] def getrandomInitSpec (buf buflen : BitVec 64) (flags : BitVec 32)
    (oldBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = buf ∧ rb.x1 = buflen ∧ rb.x2.truncate 32 = flags ∧
      flags &&& ~~~GRND_KNOWN_MASK = 0#32 ∧
      flags &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE) ∧
      0 < buflen.toNat ∧ buflen.toNat ≤ MAX_RW_COUNT ∧ oldBs.length = buflen.toNat⌝ ∗
    ptsTo buf .full oldBs
  post := fun _ rb' =>
    ⌜rb'.x0 = buflen⌝ ∗
    ∃ₛ bytes : List (BitVec 8), ⌜bytes.length = buflen.toNat⌝ ∗ ptsTo buf .full bytes

#derive_abi_frames getrandomInitSpec

/-- End-to-end `getrandom(buf, 0, flags)` contract (`buf.toNat ≤ USER_VA_LIMIT`). -/
@[expose] def getrandomZeroSpec (buf : BitVec 64) (flags : BitVec 32) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = buf ∧ rb.x1 = 0#64 ∧ rb.x2.truncate 32 = flags ∧
      flags &&& ~~~GRND_KNOWN_MASK = 0#32 ∧
      flags &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE) ∧
      buf.toNat ≤ USER_VA_LIMIT⌝
  post := fun _ rb' => ⌜rb'.x0 = 0#64⌝

#derive_abi_frames getrandomZeroSpec

/-! ## 3. `sysconf(_SC_PAGESIZE = 30)` Contract -/

/-- `sysconf(_SC_PAGESIZE = 30)`: reads `libc.page_size` at `__libc + 48` (under arbitrary fraction
    `dq : Dfrac`) and returns it in `x0`. -/
@[expose] def sysconfPageSizeSpec (libcAddr : BitVec 64) (dq : Dfrac) (pageSize : BitVec 64) :
    AbiSpec where
  stackNeed := 544
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = 30#32 ∧
      (libcAddr + 48#64).toNat % 8 = 0 ∧ (libcAddr + 48#64).toNat + 8 ≤ 2 ^ 64⌝ ∗
    ptsToU64 (libcAddr + 48#64) dq pageSize
  post := fun _ rb' =>
    ⌜rb'.x0 = pageSize⌝ ∗ ptsToU64 (libcAddr + 48#64) dq pageSize

#derive_abi_frames sysconfPageSizeSpec

/-! ## 4. Time & vDSO Contracts (`clock_gettime`, `cgt_init`, `__vdsosym`, `gettimeofday`, `time`) -/

/-- Little-endian byte encoding of a Linux `auxv` `(tag, val)` array terminated by `(0, 0)`. -/
@[expose] def encodeAuxvPairs : List (BitVec 64 × BitVec 64) → List (BitVec 8)
  | [] => leBytes64 0#64 ++ leBytes64 0#64
  | (k, v) :: rest => leBytes64 k ++ leBytes64 v ++ encodeAuxvPairs rest

/-- Persistent ownership of `libc.auxv` (`__libc + 8`) and its frozen `(tag, val)` array in
    memory (with non-zero tags before the `(0, 0)` terminator). -/
@[expose] def AuxvPairsCtx (libcAddr auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) :
    SepProp :=
  ⌜(∀ p ∈ pairs, p.1 ≠ 0#64) ∧
    (libcAddr + 8#64).toNat % 8 = 0 ∧ (libcAddr + 8#64).toNat + 8 ≤ 2 ^ 64 ∧
    auxvPtr.toNat % 8 = 0 ∧ auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
  ptsToU64 (libcAddr + 8#64) .discarded auxvPtr ∗
  ptsTo auxvPtr .discarded (encodeAuxvPairs pairs)

instance instSepPersistentAuxvPairsCtx (libcAddr auxvPtr : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64)) :
    SepPersistent (AuxvPairsCtx libcAddr auxvPtr pairs) := by
  unfold AuxvPairsCtx; infer_instance

/-- Two-state invariant for musl's `.data.vdso_func` pointer: either still initialized to
    `cgtInitAddr` (before the first call) or cleared to `0#64` (after `cgt_init` observes no vDSO
    and CASes `vdso_func` to `NULL`). -/
@[expose] def VdsoFuncInv (vdsoAddr cgtInitAddr : BitVec 64) : SepProp :=
  ∃ₛ v : BitVec 64, ⌜v = cgtInitAddr ∨ v = 0#64⌝ ∗ ptsToU64 vdsoAddr .full v

theorem vdsoFuncInv_of_init (vdsoAddr cgtInitAddr : BitVec 64) :
    ptsToU64 vdsoAddr .full cgtInitAddr ⊢ VdsoFuncInv vdsoAddr cgtInitAddr := by
  unfold VdsoFuncInv
  refine Entails.trans ?_
    (sepExists_intro (fun v => ⌜v = cgtInitAddr ∨ v = 0#64⌝ ∗ ptsToU64 vdsoAddr .full v) cgtInitAddr)
  exact pure_sepConj_intro_left (Or.inl rfl) Entails.rfl

theorem vdsoFuncInv_of_zero (vdsoAddr cgtInitAddr : BitVec 64) :
    ptsToU64 vdsoAddr .full 0#64 ⊢ VdsoFuncInv vdsoAddr cgtInitAddr := by
  unfold VdsoFuncInv
  refine Entails.trans ?_
    (sepExists_intro (fun v => ⌜v = cgtInitAddr ∨ v = 0#64⌝ ∗ ptsToU64 vdsoAddr .full v) 0#64)
  exact pure_sepConj_intro_left (Or.inr rfl) Entails.rfl

/-- Direct-syscall contract for `clock_gettime` / `__clock_gettime` (`*vdsoAddr = 0#64`, uninit
    16-byte `timespec`). -/
@[expose] def clockGettimeUninitSpec (vdsoAddr : BitVec 64) (dqVdso : Dfrac) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜(rb.x0.truncate 32).toNat ≤ 7⌝ ∗
    ptsToU64 vdsoAddr dqVdso 0#64 ∗ ptsToUninit rb.x1 16
  post := fun rb rb' =>
    ptsToU64 vdsoAddr dqVdso 0#64 ∗ ⌜rb'.x0 = 0#64⌝ ∗
    ∃ₛ ts : Timespec, ptsTo rb.x1 .full (encodeTimespec ts)

#derive_abi_frames clockGettimeUninitSpec

/-- Direct-syscall contract for `clock_gettime` / `__clock_gettime` (`*vdsoAddr = 0#64`, init
    16-byte `timespec`). -/
@[expose] def clockGettimeSpec (vdsoAddr : BitVec 64) (dqVdso : Dfrac)
    (oldBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜(rb.x0.truncate 32).toNat ≤ 7 ∧ oldBytes.length = 16⌝ ∗
    ptsToU64 vdsoAddr dqVdso 0#64 ∗ ptsTo rb.x1 .full oldBytes
  post := fun rb rb' =>
    ptsToU64 vdsoAddr dqVdso 0#64 ∗ ⌜rb'.x0 = 0#64⌝ ∗
    ∃ₛ ts : Timespec, ptsTo rb.x1 .full (encodeTimespec ts)

#derive_abi_frames clockGettimeSpec

/-- Indirect vDSO / `cgt_init` callee contract (uninit `timespec`): returns `0` (having written
    a normalized `Timespec`) or `-ENOSYS` (`-38#32`, leaving the buffer uninitialized). -/
@[expose] def vdsoClockGettimeUninitCalleeSpec (vdsoAddr vdsoFn : BitVec 64) (dqVdso : Dfrac)
    (vdsoPre vdsoPost : SepProp) (vdsoStack : Nat) : AbiSpec where
  stackNeed := vdsoStack
  pre := fun rb =>
    ⌜(rb.x0.truncate 32).toNat ≤ 7⌝ ∗
    ptsToU64 vdsoAddr dqVdso vdsoFn ∗ vdsoPre ∗ ptsToUninit rb.x1 16
  post := fun rb rb' =>
    vdsoPost ∗
    ((⌜rb'.x0 = 0#64⌝ ∗ ∃ₛ ts : Timespec, ptsTo rb.x1 .full (encodeTimespec ts)) ∨ₛ
     (⌜rb'.x0.truncate 32 = (-38#32)⌝ ∗ ptsToUninit rb.x1 16))

#derive_abi_frames vdsoClockGettimeUninitCalleeSpec

/-- Indirect vDSO / `cgt_init` callee contract (init `timespec`): returns `0` or `-ENOSYS`. -/
@[expose] def vdsoClockGettimeCalleeSpec (vdsoAddr vdsoFn : BitVec 64) (dqVdso : Dfrac)
    (vdsoPre vdsoPost : SepProp) (oldBytes : List (BitVec 8)) (vdsoStack : Nat) : AbiSpec where
  stackNeed := vdsoStack
  pre := fun rb =>
    ⌜(rb.x0.truncate 32).toNat ≤ 7 ∧ oldBytes.length = 16⌝ ∗
    ptsToU64 vdsoAddr dqVdso vdsoFn ∗ vdsoPre ∗ ptsTo rb.x1 .full oldBytes
  post := fun rb rb' =>
    vdsoPost ∗
    ((⌜rb'.x0 = 0#64⌝ ∗ ∃ₛ ts : Timespec, ptsTo rb.x1 .full (encodeTimespec ts)) ∨ₛ
     (⌜rb'.x0.truncate 32 = (-38#32)⌝ ∗ ptsTo rb.x1 .full oldBytes))

#derive_abi_frames vdsoClockGettimeCalleeSpec

/-- General contract for `clock_gettime` when `*vdsoAddr = vdsoFn ≠ 0#64` (uninit `timespec`). -/
@[expose] def clockGettimeVdsoUninitSpec (vdsoAddr vdsoFn : BitVec 64) (dqVdso : Dfrac)
    (vdsoPre vdsoPost : SepProp) (vdsoStack : Nat) : AbiSpec where
  stackNeed := 32 + vdsoStack
  pre := fun rb =>
    ⌜(rb.x0.truncate 32).toNat ≤ 7 ∧ vdsoFn ≠ 0#64⌝ ∗
    ptsToU64 vdsoAddr dqVdso vdsoFn ∗ vdsoPre ∗ ptsToUninit rb.x1 16
  post := fun rb rb' =>
    vdsoPost ∗ ⌜rb'.x0 = 0#64⌝ ∗ ∃ₛ ts : Timespec, ptsTo rb.x1 .full (encodeTimespec ts)

#derive_abi_frames clockGettimeVdsoUninitSpec

/-- General contract for `clock_gettime` when `*vdsoAddr = vdsoFn ≠ 0#64` (init `timespec`). -/
@[expose] def clockGettimeVdsoSpec (vdsoAddr vdsoFn : BitVec 64) (dqVdso : Dfrac)
    (vdsoPre vdsoPost : SepProp) (oldBytes : List (BitVec 8)) (vdsoStack : Nat) : AbiSpec where
  stackNeed := 32 + vdsoStack
  pre := fun rb =>
    ⌜(rb.x0.truncate 32).toNat ≤ 7 ∧ oldBytes.length = 16 ∧ vdsoFn ≠ 0#64⌝ ∗
    ptsToU64 vdsoAddr dqVdso vdsoFn ∗ vdsoPre ∗ ptsTo rb.x1 .full oldBytes
  post := fun rb rb' =>
    vdsoPost ∗ ⌜rb'.x0 = 0#64⌝ ∗ ∃ₛ ts : Timespec, ptsTo rb.x1 .full (encodeTimespec ts)

#derive_abi_frames clockGettimeVdsoSpec

/-- Turnkey contract for `clock_gettime` / `__clock_gettime` preserving `VdsoFuncInv` across both
    the lazy-init `cgt_init` call and subsequent direct `SYS_clock_gettime` calls (uninit buffer). -/
@[expose] def clockGettimeBundleUninitSpec (vdsoAddr cgtInitAddr : BitVec 64) : AbiSpec where
  stackNeed := 192
  pre := fun rb =>
    ⌜(rb.x0.truncate 32).toNat ≤ 7⌝ ∗
    VdsoFuncInv vdsoAddr cgtInitAddr ∗ ptsToUninit rb.x1 16
  post := fun rb rb' =>
    VdsoFuncInv vdsoAddr cgtInitAddr ∗ ⌜rb'.x0 = 0#64⌝ ∗
    ∃ₛ ts : Timespec, ptsTo rb.x1 .full (encodeTimespec ts)

#derive_abi_frames clockGettimeBundleUninitSpec

/-- Turnkey contract for `clock_gettime` / `__clock_gettime` preserving `VdsoFuncInv` across both
    the lazy-init `cgt_init` call and subsequent direct `SYS_clock_gettime` calls (init buffer). -/
@[expose] def clockGettimeBundleSpec (vdsoAddr cgtInitAddr : BitVec 64)
    (oldBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 192
  pre := fun rb =>
    ⌜(rb.x0.truncate 32).toNat ≤ 7 ∧ oldBytes.length = 16⌝ ∗
    VdsoFuncInv vdsoAddr cgtInitAddr ∗ ptsTo rb.x1 .full oldBytes
  post := fun rb rb' =>
    VdsoFuncInv vdsoAddr cgtInitAddr ∗ ⌜rb'.x0 = 0#64⌝ ∗
    ∃ₛ ts : Timespec, ptsTo rb.x1 .full (encodeTimespec ts)

#derive_abi_frames clockGettimeBundleSpec

/-- Musl `__vdsosym(vername, name)` returns `0#64` (`NULL`) when `auxv` has no non-null
    `AT_SYSINFO_EHDR` (`0x21`) entry. -/
@[expose] def vdsosymAbsentSpec : AbiSpec where
  stackNeed := 128
  pre := fun _ => emp
  post := fun _ rb' => ⌜rb'.x0 = 0#64⌝

#derive_abi_frames vdsosymAbsentSpec

/-- Musl `cgt_init(clkId, tsPtr)` when `__vdsosym` returns `0#64`: atomically CASes `*vdsoAddr`
    from `cgtInitAddr` to `0#64` and returns `-ENOSYS` (`-38#32`). -/
@[expose] def cgtInitNoVdsoSpec (vdsoAddr cgtInitAddr : BitVec 64) : AbiSpec where
  stackNeed := 160
  pre := fun _ => ptsToU64 vdsoAddr .full cgtInitAddr
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 32 = (-38#32)⌝ ∗ ptsToU64 vdsoAddr .full 0#64

#derive_abi_frames cgtInitNoVdsoSpec

/-- Parameterized `clock_gettime(0, tp)` callee contract consumed by `gettimeofday` and `time`. -/
@[expose] def clockGettimeRealtimeCalleeSpec (cgtPre cgtPost : SepProp) (cgtStack : Nat) :
    AbiSpec where
  stackNeed := cgtStack
  pre := fun rb =>
    ⌜(rb.x0.truncate 32).toNat ≤ 7⌝ ∗ cgtPre ∗ ptsToUninit rb.x1 16
  post := fun rb rb' =>
    cgtPost ∗ ⌜rb'.x0 = 0#64⌝ ∗ ∃ₛ ts : Timespec, ptsTo rb.x1 .full (encodeTimespec ts)

#derive_abi_frames clockGettimeRealtimeCalleeSpec

/-- Contract for `gettimeofday(NULL, tz)`: returns `0#64` immediately with `0` stack. -/
@[expose] def gettimeofdayNullSpec : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x0 = 0#64⌝
  post := fun _ rb' => ⌜rb'.x0 = 0#64⌝

#derive_abi_frames gettimeofdayNullSpec

/-- Contract for `gettimeofday(tv, tz)` (`tv ≠ 0#64`, uninit 16-byte `struct timeval`). -/
@[expose] def gettimeofdayUninitSpec (cgtPre cgtPost : SepProp) (cgtStack : Nat) : AbiSpec where
  stackNeed := 48 + cgtStack
  pre := fun rb => ⌜rb.x0 ≠ 0#64⌝ ∗ cgtPre ∗ ptsToUninit rb.x0 16
  post := fun rb rb' =>
    cgtPost ∗ ⌜rb'.x0 = 0#64⌝ ∗
    ∃ₛ ts : Timespec,
      ptsTo rb.x0 .full (leBytes64 ts.sec ++ leBytes64 (BitVec.ofNat 64 (ts.nsec.val / 1000)))

#derive_abi_frames gettimeofdayUninitSpec

/-- Contract for `gettimeofday(tv, tz)` (`tv ≠ 0#64`, init 16-byte `struct timeval`). -/
@[expose] def gettimeofdaySpec (cgtPre cgtPost : SepProp) (oldBytes : List (BitVec 8))
    (cgtStack : Nat) : AbiSpec where
  stackNeed := 48 + cgtStack
  pre := fun rb => ⌜rb.x0 ≠ 0#64 ∧ oldBytes.length = 16⌝ ∗ cgtPre ∗ ptsTo rb.x0 .full oldBytes
  post := fun rb rb' =>
    cgtPost ∗ ⌜rb'.x0 = 0#64⌝ ∗
    ∃ₛ ts : Timespec,
      ptsTo rb.x0 .full (leBytes64 ts.sec ++ leBytes64 (BitVec.ofNat 64 (ts.nsec.val / 1000)))

#derive_abi_frames gettimeofdaySpec

/-- Contract for `time(NULL)`: queries `CLOCK_REALTIME` and returns `ts.sec`. -/
@[expose] def timeNullSpec (cgtPre cgtPost : SepProp) (cgtStack : Nat) : AbiSpec where
  stackNeed := 48 + cgtStack
  pre := fun rb => ⌜rb.x0 = 0#64⌝ ∗ cgtPre
  post := fun _ rb' => cgtPost ∗ ∃ₛ ts : Timespec, ⌜rb'.x0 = ts.sec⌝

#derive_abi_frames timeNullSpec

/-- Contract for `time(tloc)` (`tloc ≠ 0#64`, uninit 8-byte `time_t`). -/
@[expose] def timeOutUninitSpec (cgtPre cgtPost : SepProp) (cgtStack : Nat) : AbiSpec where
  stackNeed := 48 + cgtStack
  pre := fun rb => ⌜rb.x0 ≠ 0#64⌝ ∗ cgtPre ∗ ptsToUninit rb.x0 8
  post := fun rb rb' =>
    cgtPost ∗ ∃ₛ ts : Timespec, ⌜rb'.x0 = ts.sec⌝ ∗ ptsTo rb.x0 .full (leBytes64 ts.sec)

#derive_abi_frames timeOutUninitSpec

/-- Contract for `time(tloc)` (`tloc ≠ 0#64`, init 8-byte `time_t`). -/
@[expose] def timeOutSpec (cgtPre cgtPost : SepProp) (oldBytes : List (BitVec 8))
    (cgtStack : Nat) : AbiSpec where
  stackNeed := 48 + cgtStack
  pre := fun rb => ⌜rb.x0 ≠ 0#64 ∧ oldBytes.length = 8⌝ ∗ cgtPre ∗ ptsTo rb.x0 .full oldBytes
  post := fun rb rb' =>
    cgtPost ∗ ∃ₛ ts : Timespec, ⌜rb'.x0 = ts.sec⌝ ∗ ptsTo rb.x0 .full (leBytes64 ts.sec)

#derive_abi_frames timeOutSpec

end

end VerifiedLibraries.Musl.Syscalls
