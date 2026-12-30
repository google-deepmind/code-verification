/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.RustStdX86.Generated.RustStdX86Atoms
public import VerifiedLibraries.RustStdX86.Proofs.Spec

/-!
# Public Contracts & Stream Oracle for `StdinDefaultRead` (`VerifiedLibraries.RustStdX86.Proofs.StdinDefaultReadDefs`)

Lightweight contract definitions shared by `StdinDefaultRead`, `StdinReadToEnd`, and `RawVecGrow`
without pulling in the `StdinDefaultRead` machine-proof elaboration cone.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open scoped X86.SepNotation

public section

/-! ## Public Callee & Atom Contracts -/

/-- Calling-convention ID for `sysv6Ret2Cc` (`rdi..r9 -> (rax, rdx)`). -/
@[expose] def ccSysv6Ret2StdinId : CallConvId := 1

/-- Code atom for `std::io::default_read_to_end::small_probe_read::<Stdin>`. -/
abbrev probeAtom : CodeAtom :=
  rINvNvNtCsiaXzZB6mOEP_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6Atom

/-- Code atom for `std::io::default_read_to_end::<Stdin>`. -/
abbrev defaultReadAtom : CodeAtom :=
  rINvNtCsiaXzZB6mOEP_3std2io19default_read_to_endNtNtNtNtB4_3sys5stdio4unix5StdinEB4Atom

/-- Abstract `ABI.FnSpec` for POSIX `read(0, bufPtr, reqLen)` returning `retLen` in `rax`. -/
@[expose] def cReadFd0FnSpec (bufPtr : BitVec 64) (reqLen retLen : Nat)
    (P Q : X86.SepProp) (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 fd :: .int .w64 buf :: .int .w64 n :: _ =>
          ⌜fd = 0#64 ∧ buf = bufPtr ∧ n = BitVec.ofNat 64 reqLen⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 (BitVec.ofNat 64 retLen)]⌝ ∗ Q }

/-- Abstract `ABI.FnSpec` for POSIX `memcpy(dst, src, len)`. -/
@[expose] def cMemcpyBytesFnSpec (dst src : BitVec 64) (len : Nat)
    (P Q : X86.SepProp) (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 aDst :: .int .w64 aSrc :: .int .w64 aLen :: _ =>
          ⌜aDst = dst ∧ aSrc = src ∧ aLen = BitVec.ofNat 64 len⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ _ => Q }

/-- Abstract `ABI.FnSpec` for `RawVecInner::do_reserve_and_handle(vecPtr, len, additional, 1, 1)`
    growing `Vec<u8>` at `vecPtr` from `(oldCap, oldPtr, len)` to `(newCap, newPtr, len)` for an
    existentially returned `newPtr`. -/
@[expose] def doReserveVecU8FnSpec (vecPtr : BitVec 64)
    (oldCap : Nat) (oldPtr : BitVec 64) (len additional newCap : Nat)
    (P : X86.SepProp) (Q : BitVec 64 → X86.SepProp) (stackNeed : Nat)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 v :: .int .w64 l :: .int .w64 add :: .int .w64 es :: .int .w64 al :: _ =>
          ⌜v = vecPtr ∧ l = BitVec.ofNat 64 len ∧ add = BitVec.ofNat 64 additional ∧
            es = 1#64 ∧ al = 1#64⌝ ∗
          X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗
          X86.ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
          X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 len) ∗ P
        | _ => ⌜False⌝
      post := fun _ _ =>
        ∃ₛ newPtr : BitVec 64,
          X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
          X86.ptsToU64 (vecPtr + 8#64) .full newPtr ∗
          X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 len) ∗ Q newPtr }

/-- Abstract `ABI.FnSpec` for `RawVecInner::finish_grow(sretPtr, oldCap, oldPtr, newCap, 1, 1)`
    succeeding with `Ok` (`[sretPtr] = 0#32`, `[sretPtr + 8] = newPtr`) for an existentially
    returned `newPtr`. -/
@[expose] def finishGrowVecU8OkFnSpec (sretPtr : BitVec 64)
    (oldCap : Nat) (oldPtr : BitVec 64) (newCap : Nat)
    (P : X86.SepProp) (Q : BitVec 64 → X86.SepProp) (stackNeed : Nat)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 sr :: .int .w64 oc :: .int .w64 op :: .int .w64 nc :: .int .w64 al :: .int .w64 es :: _ =>
          ⌜sr = sretPtr ∧ oc = BitVec.ofNat 64 oldCap ∧ op = oldPtr ∧
            nc = BitVec.ofNat 64 newCap ∧ al = 1#64 ∧ es = 1#64⌝ ∗
          X86.ptsToUninit sretPtr 24 ∗ P
        | _ => ⌜False⌝
      post := fun _ _ =>
        ∃ₛ newPtr : BitVec 64,
          X86.ptsToU32 sretPtr .full 0#32 ∗
          X86.ptsToUninit (sretPtr + 4#64) 4 ∗
          X86.ptsToU64 (sretPtr + 8#64) .full newPtr ∗
          X86.ptsToUninit (sretPtr + 16#64) 8 ∗ Q newPtr }

/-- Contract for `std::io::default_read_to_end::small_probe_read::<Stdin>(vecPtr)` on the
    non-erroring path: reads `chunk` (`chunk.length ≤ 32`) from fd 0 and appends it to `Vec<u8>`,
    existentially returning the resulting buffer pointer `newPtr`. -/
@[expose] def smallProbeReadOkFnSpec (vecPtr : BitVec 64)
    (oldCap : Nat) (oldPtr : BitVec 64) (bsOld chunk : List (BitVec 8))
    (newCap : Nat)
    (P : X86.SepProp) (Q : BitVec 64 → X86.SepProp) (stackNeed : Nat)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Ret2Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6Ret2StdinId
      pre := fun args =>
        match args with
        | .int .w64 v :: _ =>
          ⌜v = vecPtr⌝ ∗
          X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗
          X86.ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
          X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bsOld.length) ∗
          X86.ptsTo oldPtr .full bsOld ∗
          X86.ptsToUninit (oldPtr + BitVec.ofNat 64 bsOld.length) (oldCap - bsOld.length) ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ∃ₛ newPtr : BitVec 64,
          ⌜rets = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 chunk.length)]⌝ ∗
          X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
          X86.ptsToU64 (vecPtr + 8#64) .full newPtr ∗
          X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bsOld.length + chunk.length)) ∗
          X86.ptsTo newPtr .full (bsOld ++ chunk) ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 (bsOld.length + chunk.length))
            (newCap - (bsOld.length + chunk.length)) ∗ Q newPtr }

/-- Contract for `std::io::default_read_to_end::<Stdin>(vecPtr, 0, _)` (`probe_size = None`):
    reads all remaining `readBytes` from stdin until EOF, returning `(0, readBytes.length)`. -/
@[expose] def defaultReadToEndOkFnSpec (vecPtr : BitVec 64)
    (initCap : Nat) (initPtr : BitVec 64) (bsInit readBytes : List (BitVec 8))
    (P : X86.SepProp) (Q : Nat → BitVec 64 → X86.SepProp)
    (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Ret2Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6Ret2StdinId
      pre := fun args =>
        match args with
        | .int .w64 v :: .int .w64 probeTag :: _ =>
          ⌜v = vecPtr ∧ probeTag = 0#64⌝ ∗
          X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 initCap) ∗
          X86.ptsToU64 (vecPtr + 8#64) .full initPtr ∗
          X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bsInit.length) ∗
          X86.ptsTo initPtr .full bsInit ∗
          X86.ptsToUninit (initPtr + BitVec.ofNat 64 bsInit.length) (initCap - bsInit.length) ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ∃ₛ vecCap : Nat, ∃ₛ bufPtr : BitVec 64,
          ⌜rets = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 readBytes.length)] ∧
            bsInit.length + readBytes.length ≤ vecCap ∧ vecCap < 2 ^ 64⌝ ∗
          X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 vecCap) ∗
          X86.ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
          X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bsInit.length + readBytes.length)) ∗
          X86.ptsTo bufPtr .full (bsInit ++ readBytes) ∗
          X86.ptsToUninit (bufPtr + BitVec.ofNat 64 (bsInit.length + readBytes.length))
            (vecCap - (bsInit.length + readBytes.length)) ∗
          Q vecCap bufPtr }

/-- Abstract non-erroring streaming stdin + `Vec<u8>` growth oracle for `default_read_to_end`. -/
structure DefaultReadStream (runCfg : X86.RunCfg) (pl : LinkPlacement) (ctx : X86.SepProp)
    (vecPtr : BitVec 64) (calleeStack : Nat) where
  inv : Nat → BitVec 64 → List (BitVec 8) → List (BitVec 8) → X86.SepProp
  probe_eof : ∀ (cap : Nat) (bufPtr : BitVec 64) (acc : List (BitVec 8)),
    acc.length ≤ cap → cap < 2 ^ 64 →
    FnSpecAt runCfg
      (pl.atomAddr rINvNvNtCsiaXzZB6mOEP_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6Atom.id)
      ctx
      (smallProbeReadOkFnSpec vecPtr cap bufPtr acc [] cap
        (inv cap bufPtr acc []) (fun newPtr => inv cap newPtr acc []) calleeStack)
  probe_step : ∀ (cap : Nat) (bufPtr : BitVec 64) (acc rem : List (BitVec 8)),
    acc.length ≤ cap → cap < 2 ^ 64 → rem ≠ [] →
    2 * (acc.length + rem.length) + 32 < 2 ^ 64 →
    ∃ n newCap,
      0 < n ∧ n ≤ min 32 rem.length ∧
      acc.length + n ≤ newCap ∧ newCap < 2 ^ 64 ∧
      FnSpecAt runCfg
        (pl.atomAddr rINvNvNtCsiaXzZB6mOEP_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6Atom.id)
        ctx
        (smallProbeReadOkFnSpec vecPtr cap bufPtr acc (rem.take n) newCap
          (inv cap bufPtr acc rem)
          (fun newPtr => inv newCap newPtr (acc ++ rem.take n) (rem.drop n)) calleeStack)
  finish_grow : ∀ (sretPtr : BitVec 64) (oldCap : Nat) (oldPtr : BitVec 64)
      (acc rem : List (BitVec 8)),
    acc.length = oldCap → oldCap < 2 ^ 64 →
    let newCap := max (2 * oldCap) (oldCap + 32)
    newCap < 2 ^ 64 →
    FnSpecAt runCfg
      (pl.atomAddr rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtom.id)
      ctx
      (finishGrowVecU8OkFnSpec sretPtr oldCap oldPtr newCap
        (X86.ptsTo oldPtr .full acc ∗ inv oldCap oldPtr acc rem)
        (fun newPtr =>
          X86.ptsTo newPtr .full acc ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 acc.length) (newCap - acc.length) ∗
          inv newCap newPtr acc rem)
        calleeStack)
  read_eof : ∀ (cap : Nat) (bufPtr : BitVec 64) (acc : List (BitVec 8)) (reqLen : Nat),
    acc.length < cap → cap < 2 ^ 64 → 0 < reqLen → reqLen ≤ cap - acc.length →
    FnSpecAt runCfg (pl.codeTargetBase (.sym "read" false)) ctx
      (cReadFd0FnSpec (bufPtr + BitVec.ofNat 64 acc.length) reqLen 0
        (X86.ptsToUninit (bufPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗ inv cap bufPtr acc [])
        (X86.ptsToUninit (bufPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗ inv cap bufPtr acc [])
        calleeStack)
  read_step : ∀ (cap : Nat) (bufPtr : BitVec 64) (acc rem : List (BitVec 8)) (reqLen : Nat),
    acc.length < cap → cap < 2 ^ 64 → 0 < reqLen → reqLen ≤ cap - acc.length → rem ≠ [] →
    ∃ n,
      0 < n ∧ n ≤ min reqLen rem.length ∧
      FnSpecAt runCfg (pl.codeTargetBase (.sym "read" false)) ctx
        (cReadFd0FnSpec (bufPtr + BitVec.ofNat 64 acc.length) reqLen n
          (X86.ptsToUninit (bufPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗ inv cap bufPtr acc rem)
          (X86.ptsTo (bufPtr + BitVec.ofNat 64 acc.length) .full (rem.take n) ∗
           X86.ptsToUninit (bufPtr + BitVec.ofNat 64 (acc.length + n)) (cap - (acc.length + n)) ∗
           inv cap bufPtr (acc ++ rem.take n) (rem.drop n))
          calleeStack)

end

end VerifiedLibraries.RustStdX86
