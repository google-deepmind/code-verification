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
import ProofLib.X86.Lowering.Placement
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.RustStdX86.Proofs.StepHelpers
import VerifiedLibraries.RustStdX86.Proofs.StepExtras

/-!
# Verified `default_read_to_end` & `small_probe_read` (`VerifiedLibraries.RustStdX86.Proofs.StdinDefaultRead`)

Placement-generic `ProofLib.X86.ABI.FnSpecAt` proofs for:
1. `std::io::default_read_to_end::small_probe_read::<Stdin>` (non-erroring `read(0, stack32, 32)`
   with optional `RawVecInner::do_reserve_and_handle` and `memcpy` into `Vec<u8>`).
2. `std::io::default_read_to_end::<Stdin>` (`probe_size = None` streaming loop over arbitrary flat
   input byte sequences via `small_probe_read`, `RawVecInner::finish_grow`, and `read(0, ...)`
   until EOF).
-/

set_option autoImplicit false
set_option maxRecDepth 4000

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Helpers
open scoped X86.SepNotation

public section

/-! ## Public Callee & Atom Contracts -/

/-- Calling-convention ID for `sysv6Ret2Cc` (`rdi..r9 -> (rax, rdx)`). -/
@[expose] def ccSysv6Ret2StdinId : CallConvId := 1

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

/-! ## Private Instruction & ABI Helpers -/

private theorem readReg64_writeReg64_ite (rb : X86Regs) (r1 r2 : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r1 v).readReg64 r2 = if r1 = r2 then v else rb.readReg64 r2 := by
  by_cases h : r1 = r2
  · subst h; simp [readReg64_writeReg64_self]
  · simp [h, readReg64_writeReg64_of_ne _ h]

private theorem reaches_abstract_rb {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    {A B : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (h : ∀ rb' : X86Regs, rb' = rb → X86.Reaches cfg pc (A ∗ X86.regsOwn rb' ∗ B) Q) :
    X86.Reaches cfg pc (A ∗ X86.regsOwn rb ∗ B) Q := h rb rfl

private theorem reaches_abstract_rb_pair {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    {A M B : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (h : ∀ rb' : X86Regs, rb' = rb → X86.Reaches cfg pc (A ∗ (X86.regsOwn rb' ∗ M) ∗ B) Q) :
    X86.Reaches cfg pc (A ∗ (X86.regsOwn rb ∗ M) ∗ B) Q := h rb rfl

private theorem readCallConvArgs_sysv6Ret2 (rb : X86Regs) :
    readCallConvArgs sysv6Ret2Cc rb =
      [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi),
       .int .w64 (rb.readReg64 .rdx), .int .w64 (rb.readReg64 .rcx),
       .int .w64 (rb.readReg64 .r8), .int .w64 (rb.readReg64 .r9)] := rfl

private theorem readCallConvRets_sysv6Ret2 (rb : X86Regs) :
    readCallConvRets sysv6Ret2Cc rb =
      [.int .w64 (rb.readReg64 .rax), .int .w64 (rb.readReg64 .rdx)] := rfl

private theorem ret_sysv6Ret2 {runCfg : RunCfg} {base retAddr : BitVec 64} {off cap : Nat}
    {rb0 rb : X86Regs} {r0 r1 : BitVec 64} {Post : X86.SepProp}
    (hNoExt : runCfg.prog.externAt? (base + BitVec.ofNat 64 off) = none)
    (hRsp : rb.readReg64 .rsp = rb0.readReg64 .rsp)
    (hRbx : rb.readReg64 .rbx = rb0.readReg64 .rbx)
    (hRbp : rb.readReg64 .rbp = rb0.readReg64 .rbp)
    (hR12 : rb.readReg64 .r12 = rb0.readReg64 .r12)
    (hR13 : rb.readReg64 .r13 = rb0.readReg64 .r13)
    (hR14 : rb.readReg64 .r14 = rb0.readReg64 .r14)
    (hR15 : rb.readReg64 .r15 = rb0.readReg64 .r15)
    (hDf : rb.rflags.df = rb0.rflags.df)
    (hRax : rb.readReg64 .rax = r0)
    (hRdx : rb.readReg64 .rdx = r1) :
    X86.Reaches runCfg (base + BitVec.ofNat 64 off)
      (X86.codeAt (base + BitVec.ofNat 64 off) [0xc3#8] ∗
       X86.regsOwn rb ∗ X86.ptsToU64 (rb0.readReg64 .rsp) .full retAddr ∗
       X86.stackBytes (rb0.readReg64 .rsp) cap ∗ Post)
      (fun pc' =>
        X86.bupd (⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Ret2Cc rb0 rbOut⌝ ∗
          X86.regsOwn rbOut ∗
          X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb0.readReg64 .rsp) cap ∗
          ⌜readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 r0, .int .w64 r1]⌝ ∗ Post)) := by
  have hstep := X86.step_ret (q := .full) (rb := rb) (retAddr := retAddr) hNoExt
  dsimp only at hstep
  rw [hRsp] at hstep
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes (rb0.readReg64 .rsp) cap ∗ Post) hstep)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (⌜pc' = retAddr⌝ ∗
      (X86.regsOwn (rb.writeReg64 .rsp (rb0.readReg64 .rsp + 8#64)) ∗
       X86.ptsToU64 (rb0.readReg64 .rsp) .full retAddr ∗
       X86.stackBytes (rb0.readReg64 .rsp) cap ∗ Post))) ?_
  refine X86.Entails.trans ?_ (X86.bupd_intro _)
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (rb.writeReg64 .rsp (rb0.readReg64 .rsp + 8#64)))
  have hPres : SysvPreserved sysv6Ret2Cc rb0 (rb.writeReg64 .rsp (rb0.readReg64 .rsp + 8#64)) := by
    refine ⟨by simp [readReg64_writeReg64_self], hDf, fun loc hloc => ?_⟩
    simp only [sysv6Ret2Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil,
      or_false] at hloc
    rcases hloc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [x86LocEnv, readReg64_writeReg64_of_ne, hRbx, hRbp, hR12, hR13, hR14, hR15]
  refine X86.pure_sepConj_intro_left hPres ?_
  dsimp only [X86.retSlot]
  refine X86.Entails.trans (by sep_perm)
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.pure_sepConj_intro_left (show readCallConvRets sysv6Ret2Cc
          (rb.writeReg64 .rsp (rb0.readReg64 .rsp + 8#64)) = [.int .w64 r0, .int .w64 r1] by
        simp [readCallConvRets_sysv6Ret2, readReg64_writeReg64_of_ne, hRax, hRdx])
      (X86.Entails.refl _)))))

private theorem step_plt32_call {runCfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {off : Nat} {r : RelocSite}
    {ctx : X86.SepProp} {fnSpec : FnSpec} {rb : X86Regs} {cap : Nat}
    (hReal : codeAtomRealizesSlice atom pl slice = true)
    (hLen : slice.length = atom.bytes.length)
    (hr : r ∈ atom.relocs)
    (hrKind : r.kind = .plt32)
    (hrOff : r.offset = off + 1)
    (hrAdd : r.addend = -4)
    (hrNotTls : notTlsPaired atom.relocs r)
    (hDef : pl.isUndefWeakTarget r.target = false)
    (hBound : off + 5 ≤ atom.bytes.length)
    (hOpE8 : (slice.drop off).take 1 = [0xe8#8])
    (hNoExt : runCfg.prog.externAt? (pl.atomAddr atom.id + BitVec.ofNat 64 off) = none)
    (hNoRsp : X86Loc.gpr .rsp ∉ fnSpec.cc.argLocs)
    (hAlign : X86.rspAligned16 (rb.readReg64 .rsp))
    (hRspGe : 8 ≤ (rb.readReg64 .rsp).toNat)
    (hDf : rb.rflags.df = false)
    (hCap : fnSpec.stackNeed + 8 ≤ cap)
    (hCallee : FnSpecAt runCfg (pl.codeTargetBase r.target) ctx fnSpec) :
    let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
    let nextRip := pl.atomAddr atom.id + BitVec.ofNat 64 (off + 5)
    let rbEntry := rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)
    X86.Reaches runCfg pc
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ ctx ∗ tlsRes fnSpec.tls ∗
        x86V4Arch.ditInv fnSpec.lm ∗ X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb))
      (fun pc' =>
        ⌜pc' = nextRip⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧ SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) := by
  intro pc nextRip rbEntry
  have hBoundS : off + 5 ≤ slice.length := by omega
  have h1 : (slice.drop off).take 5 =
      ((slice.drop off).take 1) ++ ((slice.drop (off + 1)).take 4) := by
    have := List.take_add (l := slice.drop off) (i := 1) (j := 4)
    rw [List.drop_drop] at this; exact this
  rcases slice_word32_take4 (slice := slice) (off := off + 1) (by omega) with ⟨b0, b1, b2, b3, hb4, hw4⟩
  have hbs5 : (slice.drop off).take 5 = [0xe8#8, b0, b1, b2, b3] := by
    rw [h1, hOpE8, hb4]; rfl
  have hdec : X86.decode [0xe8#8, b0, b1, b2, b3] =
      some (.callRel ((X86.Obj.word32OfBytesLE slice (off + 1)).signExtend 64), 5) := by
    have hw : X86.Obj.word32OfBytesLE slice (off + 1) = (b3 ++ b2 ++ b1 ++ b0) := by
      rw [← hw4]; exact (bv32_append_eq_word32OfBytesLE b0 b1 b2 b3).symm
    rw [hw]
    exact decode_call_rel32 b0 b1 b2 b3
  have hTarget : pc + BitVec.ofNat 64 5 +
      (X86.Obj.word32OfBytesLE slice (off + 1)).signExtend 64 = pl.codeTargetBase r.target := by
    have hplt := codeAtomRealizesSlice_pc32_plt32_targetBase hReal hr (Or.inr hrKind) hrNotTls hDef
    rw [hrOff, hrAdd] at hplt
    have hpc5 : pc + BitVec.ofNat 64 5 = pl.atomAddr atom.id + BitVec.ofNat 64 (off + 5) :=
      bv64_add_ofNat (pl.atomAddr atom.id) off 5
    rw [hpc5]
    have hplt' := hplt (off + 5)
    have hzero : (-4 : Int) + (((off + 5 : Nat) : Int) - ((off + 1 : Nat) : Int)) = 0 := by omega
    rw [hzero] at hplt'
    simpa [LinkPlacement.codeTargetBase, hDef, BitVec.add_zero] using hplt'
  have hpc5 : pc + BitVec.ofNat 64 5 = nextRip := bv64_add_ofNat (pl.atomAddr atom.id) off 5
  have hsub := codeAt_atom_subslice hReal (off := off) (len := 5) hBound
  rw [hbs5] at hsub
  have hcall := FnSpecAt.call_rel (bs := [0xe8#8, b0, b1, b2, b3])
    (disp := (X86.Obj.word32OfBytesLE slice (off + 1)).signExtend 64)
    (ctx := ctx) (fnSpec := fnSpec) (rb := rb) (cap := cap)
    hNoExt (by simp) (by simp) hdec hNoRsp hAlign hRspGe hDf hCap
    (by
      change FnSpecAt runCfg (pc + BitVec.ofNat 64 5 +
        (X86.Obj.word32OfBytesLE slice (off + 1)).signExtend 64) ctx fnSpec
      rw [hTarget]; exact hCallee)
  dsimp only [List.length] at hcall
  rw [hpc5] at hcall
  exact X86.Reaches.mono_pre
    (X86.sepConj_mono_left _ hsub) hcall

private theorem step_got6_call_atom {runCfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {off : Nat} {r : RelocSite}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {fnSpec : FnSpec} {rb : X86Regs} {cap : Nat}
    (hReal : codeAtomRealizesSlice atom pl slice = true)
    (hSort : sortRelocsByOffset atom.relocs = atom.relocs)
    (hPairwise : List.Pairwise (fun x y => x.offset < y.offset) atom.relocs)
    (hNoTlsAll : ∀ r' ∈ atom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    (hGap2 : ∀ r' ∈ atom.relocs, r'.kind.isGotPcRel = true → 2 ≤ r'.offset)
    (hGap : ∀ r1 ∈ atom.relocs, ∀ r2 ∈ atom.relocs, r1.offset < r2.offset →
      r2.kind.isGotPcRel = true → r1.offset + relocWidth r1.kind ≤ r2.offset - 2)
    (hStart : ∀ r' ∈ atom.relocs, r'.kind.isGotPcRel = true → 0 ≤ r'.offset - 2)
    (hr : r ∈ atom.relocs)
    (hrGot : r.kind.isGotPcRel = true)
    (hrOff : r.offset = off + 2)
    (hrAdd : r.addend = -4)
    (hDef : pl.isUndefWeakTarget r.target = false)
    (hGotSlot : ctx ⊢ GotSlotFrozen pl r.target)
    (hBound : off + 6 ≤ atom.bytes.length)
    (hAtomOp : (atom.bytes.drop off).take 2 = [0xff#8, 0x15#8])
    (hNoExt0 : runCfg.prog.externAt? (pl.atomAddr atom.id + BitVec.ofNat 64 off) = none)
    (hNoExt5 : runCfg.prog.externAt? (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 5)) = none)
    (hNoRsp : X86Loc.gpr .rsp ∉ fnSpec.cc.argLocs)
    (hAlign : X86.rspAligned16 (rb.readReg64 .rsp))
    (hRspGe : 8 ≤ (rb.readReg64 .rsp).toNat)
    (hDf : rb.rflags.df = false)
    (hCap : fnSpec.stackNeed + 8 ≤ cap)
    (hCallee : FnSpecAt runCfg (pl.codeTargetBase r.target) ctx fnSpec) :
    let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
    let nextRip := pl.atomAddr atom.id + BitVec.ofNat 64 (off + 6)
    let rbEntry := rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)
    X86.Reaches runCfg pc
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ ctx ∗ tlsRes fnSpec.tls ∗
        x86V4Arch.ditInv fnSpec.lm ∗ X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb))
      (fun pc' =>
        ⌜pc' = nextRip⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧ SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) := by
  intro pc nextRip rbEntry
  have hBytes : codeAtomRealizesBytes pl (pl.atomAddr atom.id) 0 atom.bytes slice
      (sortRelocsByOffset atom.relocs) = true := by
    unfold codeAtomRealizesSlice at hReal
    exact (Bool.and_eq_true _ _).mp hReal |>.2
  rw [hSort] at hBytes
  have hge2 : r.offset - 2 - 0 = off := by omega
  have hGot6 := codeAtomRealizesBytes_got6 (pos := 0) hBytes hPairwise hNoTlsAll hGap2 hGap hStart
    hr hrGot (a2 := 0x15#8) (Or.inl rfl) (by rw [hge2]; exact hAtomOp)
  rcases hGot6 with ⟨s1, s2, s3, s4, s5, s6, hs6, hchk⟩
  rw [hge2] at hs6
  have hsub := codeAt_atom_subslice hReal (off := off) (len := 6) hBound
  rw [hs6] at hsub
  have hstep := step_got_call (runCfg := runCfg) (pl := pl) (base := pl.atomAddr atom.id)
    (off := off) (r := r) (s1 := s1) (s2 := s2) (s3 := s3) (s4 := s4) (s5 := s5) (s6 := s6)
    (ctx := ctx) (fnSpec := fnSpec) (rb := rb) (cap := cap)
    hNoExt0 hNoExt5 hrGot hrOff hrAdd hDef hGotSlot hNoRsp hAlign hRspGe hDf hCap hCallee hchk
  exact X86.Reaches.mono_pre (X86.sepConj_mono_left _ hsub) hstep

private theorem step_lea_sib1 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst base idx : Reg64} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lea .Q64 dst { base := some base, index := some (idx, .s1), disp := 0#64 }, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (rb.readReg64 base + rb.readReg64 idx))) := by
  refine X86.Reaches.step_pure_det (nextPc := pc + BitVec.ofNat 64 bs.length)
    (rb' := rb.writeReg64 dst (rb.readReg64 base + rb.readReg64 idx))
    hNoExt hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hres : X86.execInstPure (.lea .Q64 dst { base := some base, index := some (idx, .s1), disp := 0#64 }) bs.length s =
      EvalResult.pure ((s.writeReg64 dst (s.readReg64 base + s.readReg64 idx)).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    simp [execInstPure, execInstWithSvc, evalEffectiveOffset, CpuState.writeRegSize,
      Scale.shift, BitVec.add_zero]
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem elim_agreeExcept_zero_st {pc' nextPc : BitVec 64} {rb : X86Regs} {M : X86.SepProp} :
    (⌜pc' = nextPc⌝ ∗ (∃ₛ rb' : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb rb'⌝ ∗ X86.regsOwn rb') ∗ M) ⊢
    (⌜pc' = nextPc⌝ ∗ X86.regsOwn rb ∗ M) := by
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_left _ ?_)
  refine X86.sepExists_elim fun rb' => X86.pure_sepConj_elim_left fun hEq => ?_
  rw [X86Regs.agreeExcept_zero_iff.mp hEq]
  exact X86.Entails.refl _

private theorem step_sub_reg64_mem64 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst base : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 64}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .sub .Q64 (.reg dst) (.mem (baseDispAddr base disp)), bs.length)) :
    let addr := rb.readReg64 base + disp
    let res := computeSub .Q64 (rb.readReg64 dst) v false rb.rflags.df
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn ((rb.writeReg64 dst res.1).setRFlags res.2) ∗ X86.ptsToU64 addr q v) := by
  intro addr res
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero_st)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := (rb.writeReg64 dst res.1).setRFlags res.2) (q := q)
      (memBs := AsmCore.leBytes64 v) (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec fun s hrun hrip hrb hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hlen8 : (AsmCore.leBytes64 v).length = 8 := rfl
  have hRd8 : s.mem.canRead addr 8 = true := by rw [hlen8] at hRd; exact hRd
  have hVal : s.mem.read64 addr = v := by
    have h0 := hRdBs 0 (by rw [hlen8]; decide); have h1 := hRdBs 1 (by rw [hlen8]; decide)
    have h2 := hRdBs 2 (by rw [hlen8]; decide); have h3 := hRdBs 3 (by rw [hlen8]; decide)
    have h4 := hRdBs 4 (by rw [hlen8]; decide); have h5 := hRdBs 5 (by rw [hlen8]; decide)
    have h6 := hRdBs 6 (by rw [hlen8]; decide); have h7 := hRdBs 7 (by rw [hlen8]; decide)
    simp only [AsmCore.leBytes64, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
    unfold AsmCore.Mem.read64
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases c0 : i < 8
    · simp [c0]
    · by_cases c1 : i < 16
      · simp [c0, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
      · by_cases c2 : i < 24
        · simp [c0, show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega,
                show 16 + (i - 8 - 8) = i by omega]
        · by_cases c3 : i < 32
          · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                  show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]
          · by_cases c4 : i < 40
            · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                    show ¬ i - 8 - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 - 8 < 8 by omega,
                    show 32 + (i - 8 - 8 - 8 - 8) = i by omega]
            · by_cases c5 : i < 48
              · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                      show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
                      show i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                      show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
              · by_cases c6 : i < 56
                · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                        show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
                        show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                        show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                        show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
                · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                        show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
                        show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                        show ¬ i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                        show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                        show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
  have hres : X86.execInstPure (.alu .sub .Q64 (.reg dst) (.mem (baseDispAddr base disp))) bs.length s =
      EvalResult.pure (((s.writeReg64 dst res.1).setRFlags res.2).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand,
      writeRmOperand, evalAddr, evalEffectiveOffset, baseDispAddr, readOpSize, OpSize.bytes,
      CpuState.readRegSize, CpuState.writeRegSize]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    rw [show s.mem.canRead (s.readReg64 base + disp) 8 = true from hRd8]
    rw [show s.mem.read64 (s.readReg64 base + disp) = v from hVal]
    rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ptsTo_append_tail {ptr : BitVec 64} {bs1 bs2 : List (BitVec 8)}
    (hlen : bs1.length + bs2.length ≤ 2 ^ 64) :
    X86.ptsTo ptr .full bs1 ∗ X86.ptsTo (ptr + BitVec.ofNat 64 bs1.length) .full bs2 ⊢
      X86.ptsTo ptr .full (bs1 ++ bs2) := by
  rw [X86.ptsTo_append hlen]; exact X86.Entails.refl _

private theorem ptsToUninit_split_exact {addr : BitVec 64} {n m : Nat}
    (hle : n + m ≤ 2 ^ 64) :
    X86.ptsToUninit addr (n + m) ⊢
      X86.ptsToUninit addr n ∗ X86.ptsToUninit (addr + BitVec.ofNat 64 n) m := by
  rw [X86.ptsToUninit_add hle]; exact X86.Entails.refl _

private theorem ptsToUninit_merge_exact {addr : BitVec 64} {n m : Nat}
    (hle : n + m ≤ 2 ^ 64) :
    X86.ptsToUninit addr n ∗ X86.ptsToUninit (addr + BitVec.ofNat 64 n) m ⊢
      X86.ptsToUninit addr (n + m) := by
  rw [X86.ptsToUninit_add hle]; exact X86.Entails.refl _

private theorem le_pow64_of_lt {n : Nat} (h : n < 2 ^ 64) : n ≤ 2 ^ 64 := Nat.le_of_lt h

private theorem le128_pow64 : 128 ≤ 2 ^ 64 :=
  Nat.le_trans (by decide : 128 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 64))

private theorem bv64_sub_ofNat {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have hb : b < 2 ^ 64 := by omega
  have hab : a - b < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by
    change (BitVec.ofNat 64 b).toNat ≤ (BitVec.ofNat 64 a).toNat
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; omega)]
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab]

private theorem bv64_add_ofNat_nat {a b : Nat} :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

private theorem bv64_ofNat_lt_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a < BitVec.ofNat 64 b ↔ a < b := by
  change (BitVec.ofNat 64 a).toNat < (BitVec.ofNat 64 b).toNat ↔ a < b
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv64_ofNat_le_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b ↔ a ≤ b := by
  change (BitVec.ofNat 64 a).toNat ≤ (BitVec.ofNat 64 b).toNat ↔ a ≤ b
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv64_ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at ht
    exact ht
  · intro h; rw [h]

private theorem bv64_and_mask64_st (x : BitVec 64) : (x &&& 0xffffffffffffffff#64) = x := by
  have h1 : (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 := rfl
  rw [h1, BitVec.and_allOnes]

private theorem computeSub_Q64_cf_false {a b : BitVec 64} (df : Bool) :
    (computeSub .Q64 a b false df).2.cf = decide (a.toNat < b.toNat) := by
  simp only [computeSub, opSizeMask, bv64_and_mask64_st, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem computeSub_Q64_zf_false {a b : BitVec 64} (df : Bool) :
    (computeSub .Q64 a b false df).2.zf = decide (a = b) := by
  have h1 : (computeSub .Q64 a b false df).2.zf = ((a - b) == 0#64) := by
    simp only [computeSub, opSizeMask, bv64_and_mask64_st, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
  rw [h1]
  by_cases heq : a = b
  · subst heq; simp
  · have hne : a - b ≠ 0#64 := fun h => heq (by bv_omega)
    simp [heq, beq_false_of_ne hne]

private theorem computeSub_Q64_val {a b : BitVec 64} (df : Bool) :
    (computeSub .Q64 a b false df).1 = a - b := by
  simp only [computeSub, opSizeMask, bv64_and_mask64_st, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]

private theorem computeAdd_Q64_val {a b : BitVec 64} (df : Bool) :
    (computeAdd .Q64 a b false df).1 = a + b := by
  simp only [computeAdd, opSizeMask, bv64_and_mask64_st, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add]

/-! ## 1. `small_probe_read` (`rINvNvNtCsiaXzZB6mOEP_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6Atom`) -/

public abbrev probeAtom : CodeAtom :=
  rINvNvNtCsiaXzZB6mOEP_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6Atom

private theorem probe_relocs_sorted : sortRelocsByOffset probeAtom.relocs = probeAtom.relocs := by decide

private abbrev probeRelocRead : RelocSite :=
  { offset := 0x2c, kind := .gotpcrel, target := .sym "read" false, addend := -4 }
private abbrev probeRelocMemcpy : RelocSite :=
  { offset := 0x6b, kind := .gotpcrel, target := .sym "memcpy" false, addend := -4 }
private abbrev probeRelocReserve : RelocSite :=
  { offset := 0x15b, kind := .plt32
    target := .atom rINvNvMs2_NtCs8WDM7dFiV1N_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiaXzZB6mOEP_3stdAtomId 0
    addend := -4 }

private theorem probe_rRead_mem : probeRelocRead ∈ probeAtom.relocs := by decide
private theorem probe_rMemcpy_mem : probeRelocMemcpy ∈ probeAtom.relocs := by decide
private theorem probe_rReserve_mem : probeRelocReserve ∈ probeAtom.relocs := by decide

private theorem probe_relocs_pairwise :
    List.Pairwise (fun x y => x.offset < y.offset) probeAtom.relocs := by decide
private theorem probe_relocs_noTlsAll :
    ∀ r' ∈ probeAtom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld := by decide
private theorem probe_relocs_gap2 :
    ∀ r' ∈ probeAtom.relocs, r'.kind.isGotPcRel = true → 2 ≤ r'.offset := by decide
private theorem bv64_sub_add_sub (x a b c : BitVec 64) (h : a - b = c) :
    x - a + b = x - c := by subst h; bv_omega

private theorem bv64_sub_add_cancel (x a : BitVec 64) : x - a + a = x := by bv_omega

private theorem bv64_sub_sub_const (x a b c : BitVec 64) (h : a + b = c) :
    x - a - b = x - c := by subst h; bv_omega

private theorem bv64_add_add_const (x a b c d : BitVec 64) (h : a + b + c = d) :
    x + a + b + c = x + d := by subst h; bv_omega

private theorem bv64_align16_and_f (x : BitVec 64) (h : x.toNat % 16 = 0) :
    (x &&& 0xf#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change x.toNat &&& (2 ^ 4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact h

private theorem step_call_bind_frame {cfg : RunCfg} {pc nextRip : BitVec 64}
    {P F Pre : X86.SepProp} {Q : X86Regs → X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hcall : X86.Reaches cfg pc P (fun pc' => ⌜pc' = nextRip⌝ ∗ ∃ₛ rb' : X86Regs, Q rb'))
    (hpre : Pre ⊢ P ∗ F)
    (hcont : ∀ rb' : X86Regs, X86.Reaches cfg nextRip (Q rb' ∗ F) post) :
    X86.Reaches cfg pc Pre post := by
  refine X86.Reaches.mono_pre hpre ?_
  refine X86.Reaches.bind_at (nextPc := nextRip) (Q := (∃ₛ rb' : X86Regs, Q rb') ∗ F) ?_ ?_
  · exact X86.Reaches.conseq (X86.Entails.refl _) (fun _ => by sep_perm) (X86.Reaches.frame F hcall)
  · rw [X86.sepExists_sepConj_left]
    exact X86.reaches_exists_elim hcont

private theorem step_jcc_rel_cond {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {cc : CondCode} {rb : X86Regs} {taken : Bool}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.jccRel cc disp, bs.length))
    (hcc : X86.evalCond cc rb.rflags = taken) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = if taken then pc + BitVec.ofNat 64 bs.length + disp else pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb) := by
  have h := step_jcc_rel hext hpos hle15 hdec (rb := rb)
  simpa [hcc] using h

private theorem checkGotWindow7_ff_s0_st {k : X86.Obj.RelocKind} {rAddr tAddr gAddr : BitVec 64}
    {addend : Int} {a0 a2 s0 s1 s2 s3 s4 s5 s6 : BitVec 8}
    (ha2 : a2 = 0x15#8 ∨ a2 = 0x25#8)
    (h : checkGotWindow7 k rAddr tAddr gAddr addend a0 0xff#8 a2 s0 s1 s2 s3 s4 s5 s6 = true) :
    s0 = a0 := by
  unfold checkGotWindow7 at h
  cases hdet : detectGotRelaxBytes 0xff#8 a2 s1 s2 s6 (some a0) (some s0) with
  | none =>
    rw [hdet] at h
    exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1).1).1
  | some rk =>
    rw [hdet] at h
    cases rk with
    | movToImm32 =>
      unfold detectGotRelaxBytes at hdet
      rcases ha2 with rfl | rfl
      · simp [show (0xff#8 == 0x8b#8) = false from rfl] at hdet
        split at hdet <;> try cases hdet
        split at hdet <;> cases hdet
      · simp [show (0xff#8 == 0x8b#8) = false from rfl] at hdet
        split at hdet <;> try cases hdet
        split at hdet <;> cases hdet
    | movToLea | callAddr32 | callNop | jmpNop | jmpAddr32 =>
      exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp h).1

private theorem matchVerbatimGap_drop_st {n : Nat} {a s a' s' : List (BitVec 8)}
    (h : matchVerbatimGap n a s = some (a', s')) :
    a' = a.drop n ∧ s' = s.drop n := by
  induction n generalizing a s with
  | zero => simp only [matchVerbatimGap, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩
  | succ k ih =>
    cases a with
    | nil => simp [matchVerbatimGap] at h
    | cons a0 as =>
      cases s with
      | nil => simp [matchVerbatimGap] at h
      | cons s0 ss =>
        simp only [matchVerbatimGap] at h
        split at h
        · exact ih h
        · cases h

private theorem codeAtomRealizesBytes_got7_s0_upto {pl : LinkPlacement} {base : BitVec 64}
    {pos : Nat} {a s : List (BitVec 8)} {rs : List RelocSite}
    {r : RelocSite} (hr : r ∈ rs) (hgot : r.kind.isGotPcRel = true)
    (h : codeAtomRealizesBytes pl base pos a s rs = true)
    (hsorted : rs.Pairwise (fun x y => x.offset < y.offset))
    (hnoTls : ∀ r' ∈ rs, r'.offset ≤ r.offset → r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    (hgap3 : ∀ r' ∈ rs, r'.offset ≤ r.offset → r'.kind.isGotPcRel = true → 3 ≤ r'.offset)
    (hclear : ∀ r1 ∈ rs, ∀ r2 ∈ rs, r1.offset < r2.offset → r2.offset ≤ r.offset →
      r2.kind.isGotPcRel = true → r1.offset + relocWidth r1.kind ≤ r2.offset - 3)
    (hposAll : ∀ r' ∈ rs, r'.offset ≤ r.offset → r'.kind.isGotPcRel = true → pos ≤ r'.offset - 3)
    {a2 : BitVec 8} (ha2 : a2 = 0x15#8 ∨ a2 = 0x25#8)
    (hOrig : (a.drop (r.offset - 2 - pos)).take 2 = [0xff#8, a2]) :
    (s.drop (r.offset - 3 - pos)).take 1 = (a.drop (r.offset - 3 - pos)).take 1 := by
  induction rs generalizing pos a s with
  | nil => cases hr
  | cons r0 rs ih =>
    rcases List.pairwise_cons.mp hsorted with ⟨hltRest, hsortedTail⟩
    have hr0Le : r0.offset ≤ r.offset := by
      rcases List.mem_cons.mp hr with rfl | hrT
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (hltRest r hrT)
    have hnoTlsTail : ∀ r' ∈ rs, r'.offset ≤ r.offset → r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld :=
      fun r' hr' => hnoTls r' (List.mem_cons_of_mem _ hr')
    have hgapTail : ∀ r' ∈ rs, r'.offset ≤ r.offset → r'.kind.isGotPcRel = true → 3 ≤ r'.offset :=
      fun r' hr' => hgap3 r' (List.mem_cons_of_mem _ hr')
    have hclearTail : ∀ r1 ∈ rs, ∀ r2 ∈ rs, r1.offset < r2.offset → r2.offset ≤ r.offset →
        r2.kind.isGotPcRel = true → r1.offset + relocWidth r1.kind ≤ r2.offset - 3 :=
      fun r1 hr1 r2 hr2 => hclear r1 (List.mem_cons_of_mem _ hr1) r2 (List.mem_cons_of_mem _ hr2)
    unfold codeAtomRealizesBytes at h
    by_cases hg0 : r0.kind.isGotPcRel = true
    · simp only [hg0, ↓reduceIte] at h
      have hw0 : relocWidth r0.kind = 4 := by
        cases hk : r0.kind <;> simp [hk, X86.Obj.RelocKind.isGotPcRel] at hg0
        all_goals rfl
      have h7 : decide (r0.offset ≥ 3 ∧ pos ≤ r0.offset - 3) = true :=
        decide_eq_true ⟨hgap3 r0 (List.mem_cons_self ..) hr0Le hg0, hposAll r0 (List.mem_cons_self ..) hr0Le hg0⟩
      rw [h7] at h; simp only [↓reduceIte] at h
      have h7p := of_decide_eq_true h7
      split at h
      · rename_i a0 a1 a2' _ _ _ _ aNext s0 s1 s2 s3 s4 s5 s6 sNext hgap
        obtain ⟨haDrop, hsDrop⟩ := matchVerbatimGap_drop_st hgap
        simp only [Bool.and_eq_true] at h
        rcases List.mem_cons.mp hr with rfl | hrTail
        · have hdrop1 : (a.drop (r.offset - 2 - pos)).take 2 = [a1, a2'] := by
            have := congrArg (fun l => (l.drop 1).take 2) haDrop
            rw [List.drop_drop, show r.offset - 3 - pos + 1 = r.offset - 2 - pos by omega] at this
            simpa using this.symm
          rw [hOrig] at hdrop1
          have ha1Eq : a1 = 0xff#8 := by
            have := congrArg (fun l => l.getD 0 0#8) hdrop1; simpa using this.symm
          have ha2Eq : a2' = a2 := by
            have := congrArg (fun l => l.getD 1 0#8) hdrop1; simpa using this.symm
          subst ha1Eq; subst ha2Eq
          have hs0 : s0 = a0 := checkGotWindow7_ff_s0_st ha2 h.1
          have hst : (s.drop (r.offset - 3 - pos)).take 1 = [s0] := by
            simpa using (congrArg (List.take 1) hsDrop).symm
          have hat : (a.drop (r.offset - 3 - pos)).take 1 = [a0] := by
            simpa using (congrArg (List.take 1) haDrop).symm
          rw [hst, hat, hs0]
        · have hlt : r0.offset < r.offset := hltRest r hrTail
          have hclr : r0.offset + 4 ≤ r.offset - 3 := by
            simpa [hw0] using hclear r0 (List.mem_cons_self ..) r (List.mem_cons_of_mem _ hrTail) hlt (Nat.le_refl _) hgot
          have haNext : aNext = a.drop (r0.offset + 4 - pos) := by
            have := congrArg (List.drop 7) haDrop
            rw [List.drop_drop, show r0.offset - 3 - pos + 7 = r0.offset + 4 - pos by omega] at this
            simpa using this
          have hsNext : sNext = s.drop (r0.offset + 4 - pos) := by
            have := congrArg (List.drop 7) hsDrop
            rw [List.drop_drop, show r0.offset - 3 - pos + 7 = r0.offset + 4 - pos by omega] at this
            simpa using this
          have hposTail : ∀ r' ∈ rs, r'.offset ≤ r.offset → r'.kind.isGotPcRel = true → r0.offset + 4 ≤ r'.offset - 3 := by
            intro r' hr' hle' hg'
            simpa [hw0] using hclear r0 (List.mem_cons_self ..) r' (List.mem_cons_of_mem _ hr') (hltRest r' hr') hle' hg'
          have hOrigNext : (aNext.drop (r.offset - 2 - (r0.offset + 4))).take 2 = [0xff#8, a2] := by
            rw [haNext, List.drop_drop,
              show r0.offset + 4 - pos + (r.offset - 2 - (r0.offset + 4)) = r.offset - 2 - pos by omega]
            exact hOrig
          have ihRes := ih hrTail h.2 hsortedTail hnoTlsTail hgapTail hclearTail hposTail hOrigNext
          rw [haNext, hsNext, List.drop_drop, List.drop_drop,
            show r0.offset + 4 - pos + (r.offset - 3 - (r0.offset + 4)) = r.offset - 3 - pos by omega] at ihRes
          exact ihRes
      · cases h
    · have hnt := hnoTls r0 (List.mem_cons_self ..) hr0Le
      simp only [hg0, Bool.false_eq_true, ↓reduceIte,
        show (r0.kind == .tlsgd) = false from beq_false_of_ne hnt.1,
        show (r0.kind == .tlsld) = false from beq_false_of_ne hnt.2] at h
      rcases List.mem_cons.mp hr with rfl | hrTail
      · rw [hgot] at hg0; exact absurd rfl hg0
      · split at h
        · rename_i hle0
          have hle0p : pos ≤ r0.offset := of_decide_eq_true hle0
          split at h
          · rename_i a' s' hgap
            obtain ⟨haDrop, hsDrop⟩ := matchVerbatimGap_drop_st hgap
            split at h
            · rename_i hlenW
              simp only [Bool.and_eq_true] at h
              have hlt : r0.offset < r.offset := hltRest r hrTail
              have hclr : r0.offset + relocWidth r0.kind ≤ r.offset - 3 :=
                hclear r0 (List.mem_cons_self ..) r (List.mem_cons_of_mem _ hrTail) hlt (Nat.le_refl _) hgot
              have hposTail : ∀ r' ∈ rs, r'.offset ≤ r.offset → r'.kind.isGotPcRel = true →
                  r0.offset + relocWidth r0.kind ≤ r'.offset - 3 :=
                fun r' hr' hle' hg' =>
                  hclear r0 (List.mem_cons_self ..) r' (List.mem_cons_of_mem _ hr') (hltRest r' hr') hle' hg'
              have haN : a'.drop (relocWidth r0.kind) = a.drop (r0.offset + relocWidth r0.kind - pos) := by
                rw [haDrop, List.drop_drop, show r0.offset - pos + relocWidth r0.kind = r0.offset + relocWidth r0.kind - pos by omega]
              have hsN : s'.drop (relocWidth r0.kind) = s.drop (r0.offset + relocWidth r0.kind - pos) := by
                rw [hsDrop, List.drop_drop, show r0.offset - pos + relocWidth r0.kind = r0.offset + relocWidth r0.kind - pos by omega]
              have hOrigNext : ((a'.drop (relocWidth r0.kind)).drop (r.offset - 2 - (r0.offset + relocWidth r0.kind))).take 2 = [0xff#8, a2] := by
                rw [haN, List.drop_drop,
                  show r0.offset + relocWidth r0.kind - pos + (r.offset - 2 - (r0.offset + relocWidth r0.kind)) = r.offset - 2 - pos by omega]
                exact hOrig
              have ihRes := ih hrTail h.2 hsortedTail hnoTlsTail hgapTail hclearTail hposTail hOrigNext
              rw [haN, hsN, List.drop_drop, List.drop_drop,
                show r0.offset + relocWidth r0.kind - pos + (r.offset - 3 - (r0.offset + relocWidth r0.kind)) = r.offset - 3 - pos by omega] at ihRes
              exact ihRes
            · cases h
          · cases h
        · cases h

private theorem codeAt_atom_pre_got_eq_upto {atom : CodeAtom} {pl : LinkPlacement} {slice sub : List (BitVec 8)}
    {off len : Nat} {r : RelocSite} {a2 : BitVec 8}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hlenPos : 1 ≤ len) (hoffEnd : off + len = r.offset - 2) (hr3 : 3 ≤ r.offset)
    (hnoPrefix : sliceHasNoReloc atom.relocs off (len - 1) = true)
    (hbound : off + len ≤ atom.bytes.length)
    (hsorted : (sortRelocsByOffset atom.relocs).Pairwise (fun x y => x.offset < y.offset))
    (hnoTls : ∀ r' ∈ sortRelocsByOffset atom.relocs, r'.offset ≤ r.offset → r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    (hgap3 : ∀ r' ∈ sortRelocsByOffset atom.relocs, r'.offset ≤ r.offset → r'.kind.isGotPcRel = true → 3 ≤ r'.offset)
    (hclear : ∀ r1 ∈ sortRelocsByOffset atom.relocs, ∀ r2 ∈ sortRelocsByOffset atom.relocs,
      r1.offset < r2.offset → r2.offset ≤ r.offset → r2.kind.isGotPcRel = true →
      r1.offset + relocWidth r1.kind ≤ r2.offset - 3)
    (hr : r ∈ sortRelocsByOffset atom.relocs) (hgot : r.kind.isGotPcRel = true)
    (ha2 : a2 = 0x15#8 ∨ a2 = 0x25#8)
    (hOrig : (atom.bytes.drop (r.offset - 2)).take 2 = [0xff#8, a2])
    (heq : (atom.bytes.drop off).take len = sub) :
    X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) sub := by
  have hb : codeAtomRealizesBytes pl (pl.atomAddr atom.id) 0 atom.bytes slice
      (sortRelocsByOffset atom.relocs) = true := by
    unfold codeAtomRealizesSlice at hreal; simp only [Bool.and_eq_true] at hreal; exact hreal.2
  have hs0 : (slice.drop (r.offset - 3)).take 1 = (atom.bytes.drop (r.offset - 3)).take 1 := by
    simpa using codeAtomRealizesBytes_got7_s0_upto hr hgot hb hsorted hnoTls hgap3 hclear
      (fun _ _ _ _ => Nat.zero_le _) ha2 (by simpa using hOrig)
  have hpre : (slice.drop off).take (len - 1) = (atom.bytes.drop off).take (len - 1) :=
    codeAtomRealizesSlice_slice_eq_of_bool hreal hnoPrefix
  have htake : (slice.drop off).take len = (atom.bytes.drop off).take len := by
    have hsplit : ∀ l : List (BitVec 8),
        (l.drop off).take len = (l.drop off).take (len - 1) ++ (l.drop (off + (len - 1))).take 1 := fun l => by
      have := List.take_add (l := l.drop off) (i := len - 1) (j := 1)
      rw [show len - 1 + 1 = len by omega, List.drop_drop] at this
      exact this
    rw [hsplit slice, hsplit atom.bytes, hpre, show off + (len - 1) = r.offset - 3 by omega, hs0]
  have hsub := codeAt_atom_subslice hreal (off := off) (len := len) hbound
  rw [htake, heq] at hsub
  exact hsub

private theorem probe_relocs_gap3 :
    ∀ r' ∈ probeAtom.relocs, r'.offset ≤ 0x6b → r'.kind.isGotPcRel = true → 3 ≤ r'.offset := by decide
private theorem probe_relocs_got_gap3 :
    ∀ r1 ∈ probeAtom.relocs, ∀ r2 ∈ probeAtom.relocs, r1.offset < r2.offset → r2.offset ≤ 0x6b →
      r2.kind.isGotPcRel = true → r1.offset + relocWidth r1.kind ≤ r2.offset - 3 := by
  decide
private theorem probe_relocs_got_gap :
    ∀ r1 ∈ probeAtom.relocs, ∀ r2 ∈ probeAtom.relocs, r1.offset < r2.offset →
      r2.kind.isGotPcRel = true → r1.offset + relocWidth r1.kind ≤ r2.offset - 2 := by
  decide
private theorem probe_relocs_got_start :
    ∀ r' ∈ probeAtom.relocs, r'.kind.isGotPcRel = true → 0 ≤ r'.offset - 2 := by
  intro _ _ _; omega
private theorem probe_rReserve_notTls : notTlsPaired probeAtom.relocs probeRelocReserve := by
  intro r1 hr1
  have : r1.kind ≠ .tlsgd ∧ r1.kind ≠ .tlsld := by
    have hmem : ∀ r ∈ probeAtom.relocs, r.kind ≠ .tlsgd ∧ r.kind ≠ .tlsld := by decide
    exact hmem r1 hr1
  exact ⟨fun h => absurd h this.1, fun h => absurd h this.2⟩

private theorem probe_epilogue {runCfg : RunCfg} {pl : LinkPlacement} {base retAddr rsp0 : BitVec 64}
    {slice : List (BitVec 8)} {cap : Nat} {rb0 rb : X86Regs}
    {rbx0 rbp0 r120 r130 r140 r150 : BitVec 64} {n : Nat} {Post : X86.SepProp}
    (hReal : codeAtomRealizesSlice probeAtom pl slice = true)
    (hBase : base = pl.atomAddr probeAtom.id)
    (hNoExt : ∀ off < probeAtom.bytes.length, runCfg.prog.externAt? (base + BitVec.ofNat 64 off) = none)
    (hCap : 104 ≤ cap) (hCapLe64 : cap ≤ 2 ^ 64)
    (hRbp0 : rb0.readReg64 .rbp = rbp0)
    (hRbx0 : rb0.readReg64 .rbx = rbx0)
    (hR120 : rb0.readReg64 .r12 = r120)
    (hR130 : rb0.readReg64 .r13 = r130)
    (hR140 : rb0.readReg64 .r14 = r140)
    (hR150 : rb0.readReg64 .r15 = r150)
    (hRsp0 : rb0.readReg64 .rsp = rsp0)
    (hRsp : rb.readReg64 .rsp = rsp0 - 104#64)
    (hR14 : rb.readReg64 .r14 = BitVec.ofNat 64 n)
    (hDf0 : rb0.rflags.df = false)
    (hDf : rb.rflags.df = false) :
    X86.Reaches runCfg (base + BitVec.ofNat 64 0x76)
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
       X86.ptsToU64 (rsp0 - 8#64) .full rbp0 ∗
       X86.ptsToU64 (rsp0 - 16#64) .full r150 ∗
       X86.ptsToU64 (rsp0 - 24#64) .full r140 ∗
       X86.ptsToU64 (rsp0 - 32#64) .full r130 ∗
       X86.ptsToU64 (rsp0 - 40#64) .full r120 ∗
       X86.ptsToU64 (rsp0 - 48#64) .full rbx0 ∗
       X86.ptsToUninit (rsp0 - 104#64) 56 ∗
       X86.ptsToU64 rsp0 .full retAddr ∗
       X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗ Post)
      (fun pc' =>
        X86.bupd (⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Ret2Cc rb0 rbOut⌝ ∗
          X86.regsOwn rbOut ∗
          X86.retSlot rsp0 retAddr ∗
          X86.stackBytes rsp0 cap ∗
          ⌜readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 n)]⌝ ∗ Post)) := by
  subst hBase
  have hcode : ∀ (off n' : Nat) (sub : List (BitVec 8)),
      off + n' ≤ probeAtom.bytes.length →
      (probeAtom.bytes.drop off).take n' = sub →
      sliceHasNoReloc probeAtom.relocs off n' = true →
      X86.codeAt (pl.atomAddr probeAtom.id) slice ⊢
        X86.codeAt (pl.atomAddr probeAtom.id + BitVec.ofNat 64 off) sub := fun off n' sub hb heq hno =>
    codeAt_atom_noReloc_eq hReal hno hb heq
  -- 0x76: xor eax, eax (31 c0)
  have h76 := step_xor_reg32_self (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x76)
    (bs := [0x31#8, 0xc0#8]) (r := .rax) (rb := rb) (hNoExt 0x76 (by decide)) (by decide) (by decide) (by decide)
  -- 0x78: mov rdx, r14 (4c 89 f2)
  refine step_bind_exists_pure (hcode 0x76 2 [0x31#8, 0xc0#8] (by decide) (by decide) (by decide)) h76 (by sep_perm) fun rb78 hrb78 => ?_
  rw [bv64_add_ofNat]
  have h78 := step_mov_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x78)
    (bs := [0x4c#8, 0x89#8, 0xf2#8]) (dst := .rdx) (src := .r14) (rb := rb78)
    (hNoExt 0x78 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind (hcode 0x78 3 [0x4c#8, 0x89#8, 0xf2#8] (by decide) (by decide) (by decide)) h78 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x7b: add rsp, 0x38 (48 83 c4 38)
  have h7b := step_add_reg64_imm (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x7b)
    (bs := [0x48#8, 0x83#8, 0xc4#8, 0x38#8]) (r := .rsp) (imm := 0x38#64)
    (rb := rb78.writeReg64 .rdx (rb78.readReg64 .r14))
    (hNoExt 0x7b (by decide)) (by decide) (by decide) (by decide)
  refine step_bind (hcode 0x7b 4 [0x48#8, 0x83#8, 0xc4#8, 0x38#8] (by decide) (by decide) (by decide)) h7b (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb7f hrb7f => ?_
  have hRsp78 : rb78.readReg64 .rsp = rsp0 - 104#64 := by
    rw [← readReg64_of_agree0 hrb78, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hRsp]
  have hRax78 : rb78.readReg64 .rax = 0#64 := by
    rw [← readReg64_of_agree0 hrb78, readReg64_setRFlags, readReg64_writeReg64_self]
  have hR1478 : rb78.readReg64 .r14 = BitVec.ofNat 64 n := by
    rw [← readReg64_of_agree0 hrb78, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hR14]
  have hDf78 : rb78.rflags.df = false := by
    rw [← rflags_df_of_agree_af hrb78]; exact hDf
  have hRsp7f : rb7f.readReg64 .rsp = rsp0 - 48#64 := by
    rw [hrb7f, readReg64_setRFlags, readReg64_writeReg64_self,
      readReg64_writeReg64_of_ne _ (by decide), hRsp78]
    exact bv64_sub_add_sub rsp0 104#64 0x38#64 48#64 rfl
  have hRax7f : rb7f.readReg64 .rax = 0#64 := by
    rw [hrb7f, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), hRax78]
  have hRdx7f : rb7f.readReg64 .rdx = BitVec.ofNat 64 n := by
    rw [hrb7f, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_self, hR1478]
  have hDf7f : rb7f.rflags.df = false := by
    rw [hrb7f]; exact hDf78
  -- 0x7f: pop rbx (5b)
  have h7f := X86.step_pop_reg64 (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x7f)
    (bs := [0x5b#8]) (dst := .rbx) (rb := rb7f) (v := rbx0) (q := .full)
    (hNoExt 0x7f (by decide)) (by decide) (by decide) (by decide)
  dsimp only at h7f
  rw [hRsp7f, bv64_sub_add_sub rsp0 48#64 8#64 40#64 rfl] at h7f
  refine step_bind (hcode 0x7f 1 [0x5b#8] (by decide) (by decide) (by decide)) h7f (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x80: pop r12 (41 5c)
  have h80 := X86.step_pop_reg64 (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x80)
    (bs := [0x41#8, 0x5c#8]) (dst := .r12)
    (rb := (rb7f.writeReg64 .rsp (rsp0 - 40#64)).writeReg64 .rbx rbx0) (v := r120) (q := .full)
    (hNoExt 0x80 (by decide)) (by decide) (by decide) (by decide)
  dsimp only at h80
  rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self,
    bv64_sub_add_sub rsp0 40#64 8#64 32#64 rfl] at h80
  refine step_bind (hcode 0x80 2 [0x41#8, 0x5c#8] (by decide) (by decide) (by decide)) h80 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x82: pop r13 (41 5d)
  refine reaches_abstract_rb_pair fun rb82 hrb82 => ?_
  have hRsp82 : rb82.readReg64 .rsp = rsp0 - 32#64 := by
    rw [hrb82, readReg64_writeReg64_of_ne _ (by decide)]; exact readReg64_writeReg64_self _ _ _
  have h82 := X86.step_pop_reg64 (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x82)
    (bs := [0x41#8, 0x5d#8]) (dst := .r13) (rb := rb82) (v := r130) (q := .full)
    (hNoExt 0x82 (by decide)) (by decide) (by decide) (by decide)
  dsimp only at h82
  rw [hRsp82, bv64_sub_add_sub rsp0 32#64 8#64 24#64 rfl] at h82
  refine step_bind (hcode 0x82 2 [0x41#8, 0x5d#8] (by decide) (by decide) (by decide)) h82 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x84: pop r14 (41 5e)
  have h84 := X86.step_pop_reg64 (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x84)
    (bs := [0x41#8, 0x5e#8]) (dst := .r14)
    (rb := (rb82.writeReg64 .rsp (rsp0 - 24#64)).writeReg64 .r13 r130) (v := r140) (q := .full)
    (hNoExt 0x84 (by decide)) (by decide) (by decide) (by decide)
  dsimp only at h84
  rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self,
    bv64_sub_add_sub rsp0 24#64 8#64 16#64 rfl] at h84
  refine step_bind (hcode 0x84 2 [0x41#8, 0x5e#8] (by decide) (by decide) (by decide)) h84 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x86: pop r15 (41 5f)
  refine reaches_abstract_rb_pair fun rb86 hrb86 => ?_
  have hRsp86 : rb86.readReg64 .rsp = rsp0 - 16#64 := by
    rw [hrb86, readReg64_writeReg64_of_ne _ (by decide)]; exact readReg64_writeReg64_self _ _ _
  have h86 := X86.step_pop_reg64 (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x86)
    (bs := [0x41#8, 0x5f#8]) (dst := .r15) (rb := rb86) (v := r150) (q := .full)
    (hNoExt 0x86 (by decide)) (by decide) (by decide) (by decide)
  dsimp only at h86
  rw [hRsp86, bv64_sub_add_sub rsp0 16#64 8#64 8#64 rfl] at h86
  refine step_bind (hcode 0x86 2 [0x41#8, 0x5f#8] (by decide) (by decide) (by decide)) h86 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x88: pop rbp (5d)
  have h88 := X86.step_pop_reg64 (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x88)
    (bs := [0x5d#8]) (dst := .rbp)
    (rb := (rb86.writeReg64 .rsp (rsp0 - 8#64)).writeReg64 .r15 r150) (v := rbp0) (q := .full)
    (hNoExt 0x88 (by decide)) (by decide) (by decide) (by decide)
  dsimp only at h88
  rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self,
    bv64_sub_add_cancel rsp0 8#64] at h88
  refine step_bind (hcode 0x88 1 [0x5d#8] (by decide) (by decide) (by decide)) h88 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- Reassemble stackBytes rsp0 cap from 6 saved regs + 56 uninit + stackBytes (rsp0 - 104) (cap - 104)
  refine reaches_abstract_rb_pair fun rb89 hrb89 => ?_
  have hReasm :
      X86.ptsToU64 (rsp0 - 8#64) .full rbp0 ∗
      X86.ptsToU64 (rsp0 - 16#64) .full r150 ∗
      X86.ptsToU64 (rsp0 - 24#64) .full r140 ∗
      X86.ptsToU64 (rsp0 - 32#64) .full r130 ∗
      X86.ptsToU64 (rsp0 - 40#64) .full r120 ∗
      X86.ptsToU64 (rsp0 - 48#64) .full rbx0 ∗
      X86.ptsToUninit (rsp0 - 104#64) 56 ∗
      X86.stackBytes (rsp0 - 104#64) (cap - 104) ⊢
      |==> X86.stackBytes rsp0 cap := by
    have h6 : X86.ptsToUninit (rsp0 - 104#64) 56 ∗
        X86.ptsToU64 (rsp0 - 48#64) .full rbx0 ∗
        X86.ptsToU64 (rsp0 - 40#64) .full r120 ∗
        X86.ptsToU64 (rsp0 - 32#64) .full r130 ∗
        X86.ptsToU64 (rsp0 - 24#64) .full r140 ∗
        X86.ptsToU64 (rsp0 - 16#64) .full r150 ∗
        X86.ptsToU64 (rsp0 - 8#64) .full rbp0 ⊢ |==> X86.ptsToUninit (rsp0 - 104#64) 104 := by
      have hu1 := ptsToU64_to_uninit (rsp0 - 48#64) rbx0
      have hu2 := ptsToU64_to_uninit (rsp0 - 40#64) r120
      have hu3 := ptsToU64_to_uninit (rsp0 - 32#64) r130
      have hu4 := ptsToU64_to_uninit (rsp0 - 24#64) r140
      have hu5 := ptsToU64_to_uninit (rsp0 - 16#64) r150
      have hu6 := ptsToU64_to_uninit (rsp0 - 8#64) rbp0
      have hLift :
          X86.ptsToUninit (rsp0 - 104#64) 56 ∗
          (|==> X86.ptsToUninit (rsp0 - 48#64) 8) ∗
          (|==> X86.ptsToUninit (rsp0 - 40#64) 8) ∗
          (|==> X86.ptsToUninit (rsp0 - 32#64) 8) ∗
          (|==> X86.ptsToUninit (rsp0 - 24#64) 8) ∗
          (|==> X86.ptsToUninit (rsp0 - 16#64) 8) ∗
          (|==> X86.ptsToUninit (rsp0 - 8#64) 8) ⊢
          |==> (X86.ptsToUninit (rsp0 - 104#64) 56 ∗
            X86.ptsToUninit (rsp0 - 48#64) 8 ∗
            X86.ptsToUninit (rsp0 - 40#64) 8 ∗
            X86.ptsToUninit (rsp0 - 32#64) 8 ∗
            X86.ptsToUninit (rsp0 - 24#64) 8 ∗
            X86.ptsToUninit (rsp0 - 16#64) 8 ∗
            X86.ptsToUninit (rsp0 - 8#64) 8) := by
        refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.bupd_sepConj _ _)))))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _))))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _)))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.bupd_sepConj _ _))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _)) ?_
        exact X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono (by sep_perm))
      have m1 : X86.ptsToUninit (rsp0 - 104#64) 56 ∗ X86.ptsToUninit (rsp0 - 48#64) 8 ⊢
          X86.ptsToUninit (rsp0 - 104#64) 64 := by
        rw [← bv64_sub_add_sub rsp0 104#64 (BitVec.ofNat 64 56) 48#64 rfl]
        exact ptsToUninit_merge_exact (Nat.le_trans (by decide) le128_pow64)
      have m2 : X86.ptsToUninit (rsp0 - 104#64) 64 ∗ X86.ptsToUninit (rsp0 - 40#64) 8 ⊢
          X86.ptsToUninit (rsp0 - 104#64) 72 := by
        rw [← bv64_sub_add_sub rsp0 104#64 (BitVec.ofNat 64 64) 40#64 rfl]
        exact ptsToUninit_merge_exact (Nat.le_trans (by decide) le128_pow64)
      have m3 : X86.ptsToUninit (rsp0 - 104#64) 72 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ⊢
          X86.ptsToUninit (rsp0 - 104#64) 80 := by
        rw [← bv64_sub_add_sub rsp0 104#64 (BitVec.ofNat 64 72) 32#64 rfl]
        exact ptsToUninit_merge_exact (Nat.le_trans (by decide) le128_pow64)
      have m4 : X86.ptsToUninit (rsp0 - 104#64) 80 ∗ X86.ptsToUninit (rsp0 - 24#64) 8 ⊢
          X86.ptsToUninit (rsp0 - 104#64) 88 := by
        rw [← bv64_sub_add_sub rsp0 104#64 (BitVec.ofNat 64 80) 24#64 rfl]
        exact ptsToUninit_merge_exact (Nat.le_trans (by decide) le128_pow64)
      have m5 : X86.ptsToUninit (rsp0 - 104#64) 88 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ⊢
          X86.ptsToUninit (rsp0 - 104#64) 96 := by
        rw [← bv64_sub_add_sub rsp0 104#64 (BitVec.ofNat 64 88) 16#64 rfl]
        exact ptsToUninit_merge_exact (Nat.le_trans (by decide) le128_pow64)
      have m6 : X86.ptsToUninit (rsp0 - 104#64) 96 ∗ X86.ptsToUninit (rsp0 - 8#64) 8 ⊢
          X86.ptsToUninit (rsp0 - 104#64) 104 := by
        rw [← bv64_sub_add_sub rsp0 104#64 (BitVec.ofNat 64 96) 8#64 rfl]
        exact ptsToUninit_merge_exact (Nat.le_trans (by decide) le128_pow64)
      have hMerge :
          X86.ptsToUninit (rsp0 - 104#64) 56 ∗ X86.ptsToUninit (rsp0 - 48#64) 8 ∗
          X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
          X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
          X86.ptsToUninit (rsp0 - 8#64) 8 ⊢ X86.ptsToUninit (rsp0 - 104#64) 104 := by
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsToUninit (rsp0 - 104#64) 56 ∗ X86.ptsToUninit (rsp0 - 48#64) 8) ∗
            X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
            X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
            X86.ptsToUninit (rsp0 - 8#64) 8)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ m1) ?_
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsToUninit (rsp0 - 104#64) 64 ∗ X86.ptsToUninit (rsp0 - 40#64) 8) ∗
            X86.ptsToUninit (rsp0 - 32#64) 8 ∗ X86.ptsToUninit (rsp0 - 24#64) 8 ∗
            X86.ptsToUninit (rsp0 - 16#64) 8 ∗ X86.ptsToUninit (rsp0 - 8#64) 8)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ m2) ?_
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsToUninit (rsp0 - 104#64) 72 ∗ X86.ptsToUninit (rsp0 - 32#64) 8) ∗
            X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
            X86.ptsToUninit (rsp0 - 8#64) 8)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ m3) ?_
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsToUninit (rsp0 - 104#64) 80 ∗ X86.ptsToUninit (rsp0 - 24#64) 8) ∗
            X86.ptsToUninit (rsp0 - 16#64) 8 ∗ X86.ptsToUninit (rsp0 - 8#64) 8)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ m4) ?_
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsToUninit (rsp0 - 104#64) 88 ∗ X86.ptsToUninit (rsp0 - 16#64) 8) ∗
            X86.ptsToUninit (rsp0 - 8#64) 8)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ m5) m6
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono hu1
        (X86.sepConj_mono hu2 (X86.sepConj_mono hu3 (X86.sepConj_mono hu4 (X86.sepConj_mono hu5 hu6)))))) ?_
      exact X86.Entails.trans hLift (X86.bupd_mono hMerge)
    have hJoin := X86.stackBytes_join_entails (rsp := rsp0) (cap := cap) (frame := 104) hCap hCapLe64
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsToUninit (rsp0 - 104#64) 56 ∗
        X86.ptsToU64 (rsp0 - 48#64) .full rbx0 ∗
        X86.ptsToU64 (rsp0 - 40#64) .full r120 ∗
        X86.ptsToU64 (rsp0 - 32#64) .full r130 ∗
        X86.ptsToU64 (rsp0 - 24#64) .full r140 ∗
        X86.ptsToU64 (rsp0 - 16#64) .full r150 ∗
        X86.ptsToU64 (rsp0 - 8#64) .full rbp0) ∗
        X86.stackBytes (rsp0 - 104#64) (cap - 104))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ h6) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
    exact X86.bupd_mono (X86.Entails.trans (by sep_perm) hJoin)
  have hret := ret_sysv6Ret2 (runCfg := runCfg) (base := pl.atomAddr probeAtom.id)
    (retAddr := retAddr) (off := 0x89) (cap := cap) (rb0 := rb0) (rb := rb89)
    (r0 := 0#64) (r1 := BitVec.ofNat 64 n) (Post := Post)
    (hNoExt 0x89 (by decide))
    (by rw [hrb89, hRsp0, readReg64_writeReg64_of_ne _ (by decide)]; exact readReg64_writeReg64_self _ _ _)
    (by rw [hrb89, hRbx0, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      hrb86, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      hrb82, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_self])
    (by rw [hrb89, hRbp0]; exact readReg64_writeReg64_self _ _ _)
    (by rw [hrb89, hR120, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      hrb86, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      hrb82, readReg64_writeReg64_self])
    (by rw [hrb89, hR130, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      hrb86, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_self])
    (by rw [hrb89, hR140, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      hrb86, readReg64_writeReg64_self])
    (by rw [hrb89, hR150, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_self])
    (by rw [hrb89, hDf0]; change rb86.rflags.df = false; rw [hrb86]; change rb82.rflags.df = false; rw [hrb82]; exact hDf7f)
    (by rw [hrb89, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      hrb86, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      hrb82, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hRax7f])
    (by rw [hrb89, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      hrb86, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      hrb82, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hRdx7f])
  rw [hRsp0] at hret
  have hcode89 := hcode 0x89 1 [0xc3#8] (by decide) (by decide) (by decide)
  refine X86.Reaches.bupd_left ?_ hret
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsToU64 (rsp0 - 8#64) .full rbp0 ∗
      X86.ptsToU64 (rsp0 - 16#64) .full r150 ∗
      X86.ptsToU64 (rsp0 - 24#64) .full r140 ∗
      X86.ptsToU64 (rsp0 - 32#64) .full r130 ∗
      X86.ptsToU64 (rsp0 - 40#64) .full r120 ∗
      X86.ptsToU64 (rsp0 - 48#64) .full rbx0 ∗
      X86.ptsToUninit (rsp0 - 104#64) 56 ∗
      X86.stackBytes (rsp0 - 104#64) (cap - 104)) ∗
      (X86.codeAt (pl.atomAddr probeAtom.id) slice ∗ X86.regsOwn rb89 ∗
       X86.ptsToU64 rsp0 .full retAddr ∗ Post) ∗
      (X86.codeAt (pl.atomAddr probeAtom.id) slice ∗ X86.codeAt (pl.atomAddr probeAtom.id) slice ∗
       X86.codeAt (pl.atomAddr probeAtom.id) slice ∗ X86.codeAt (pl.atomAddr probeAtom.id) slice ∗
       X86.codeAt (pl.atomAddr probeAtom.id) slice ∗ X86.codeAt (pl.atomAddr probeAtom.id) slice ∗
       X86.codeAt (pl.atomAddr probeAtom.id) slice ∗ X86.codeAt (pl.atomAddr probeAtom.id) slice))) ?_
  refine X86.Entails.trans (X86.sepConj_mono hReasm (X86.sepConj_elim_left _ _)) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
  refine X86.bupd_mono (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hcode89)) (by sep_perm))

private theorem probe_cont6f {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {retAddr rsp0 vecPtr newPtr : BitVec 64}
    {cap newCap : Nat} {bsOld chunk : List (BitVec 8)} {Q : X86.SepProp}
    {rb rb6f : X86Regs}
    (hReal : codeAtomRealizesSlice probeAtom pl slice = true)
    (hNoExt : ∀ off < probeAtom.bytes.length,
      runCfg.prog.externAt? (pl.atomAddr probeAtom.id + BitVec.ofNat 64 off) = none)
    (hChunkLe : chunk.length ≤ 32)
    (hNewLenLe : bsOld.length + chunk.length ≤ newCap) (hNewCapLt : newCap < 2 ^ 64)
    (h104 : 104 ≤ cap) (hCapLe64 : cap ≤ 2 ^ 64)
    (hRsp0 : rb.readReg64 .rsp = rsp0) (hDf : rb.rflags.df = false)
    (hRsp6f : rb6f.readReg64 .rsp = rsp0 - 104#64)
    (hRbx6f : rb6f.readReg64 .rbx = vecPtr)
    (hR146f : rb6f.readReg64 .r14 = BitVec.ofNat 64 chunk.length)
    (hR156f : rb6f.readReg64 .r15 = BitVec.ofNat 64 bsOld.length)
    (hDf6f : rb6f.rflags.df = false) :
    X86.Reaches runCfg (pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x6f)
      (X86.codeAt (pl.atomAddr probeAtom.id) slice ∗ X86.regsOwn rb6f ∗
       X86.ptsToU64 (rsp0 - 8#64) .full (rb.readReg64 .rbp) ∗
       X86.ptsToU64 (rsp0 - 16#64) .full (rb.readReg64 .r15) ∗
       X86.ptsToU64 (rsp0 - 24#64) .full (rb.readReg64 .r14) ∗
       X86.ptsToU64 (rsp0 - 32#64) .full (rb.readReg64 .r13) ∗
       X86.ptsToU64 (rsp0 - 40#64) .full (rb.readReg64 .r12) ∗
       X86.ptsToU64 (rsp0 - 48#64) .full (rb.readReg64 .rbx) ∗
       X86.ptsToUninit (rsp0 - 72#64) 24 ∗
       X86.ptsTo (rsp0 - 104#64) .full chunk ∗
       X86.ptsToUninit ((rsp0 - 104#64) + BitVec.ofNat 64 chunk.length) (32 - chunk.length) ∗
       X86.ptsToU64 rsp0 .full retAddr ∗
       X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
       X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
       X86.ptsToU64 (vecPtr + 8#64) .full newPtr ∗
       X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bsOld.length) ∗
       X86.ptsTo newPtr .full bsOld ∗
       X86.ptsTo (newPtr + BitVec.ofNat 64 bsOld.length) .full chunk ∗
       X86.ptsToUninit (newPtr + BitVec.ofNat 64 (bsOld.length + chunk.length))
         (newCap - (bsOld.length + chunk.length)) ∗ Q)
      (fun pc' =>
        X86.bupd (⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Ret2Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗
          X86.retSlot rsp0 retAddr ∗
          X86.stackBytes rsp0 cap ∗
          ⌜readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 chunk.length)]⌝ ∗
          X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
          X86.ptsToU64 (vecPtr + 8#64) .full newPtr ∗
          X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bsOld.length + chunk.length)) ∗
          X86.ptsTo newPtr .full (bsOld ++ chunk) ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 (bsOld.length + chunk.length))
            (newCap - (bsOld.length + chunk.length)) ∗ Q)) := by
  have hcode : ∀ (off n' : Nat) (sub : List (BitVec 8)),
      off + n' ≤ probeAtom.bytes.length →
      (probeAtom.bytes.drop off).take n' = sub →
      sliceHasNoReloc probeAtom.relocs off n' = true →
      X86.codeAt (pl.atomAddr probeAtom.id) slice ⊢
        X86.codeAt (pl.atomAddr probeAtom.id + BitVec.ofNat 64 off) sub := fun off n' sub hb heq hno =>
    codeAt_atom_noReloc_eq hReal hno hb heq
  -- 0x6f: add r15, r14 (4d 01 f7)
  have h6f := step_add_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x6f)
    (bs := [0x4d#8, 0x01#8, 0xf7#8]) (dst := .r15) (src := .r14) (rb := rb6f)
    (hNoExt 0x6f (by decide)) (by decide) (by decide) (by decide)
  refine step_bind (hcode 0x6f 3 [0x4d#8, 0x01#8, 0xf7#8] (by decide) (by decide) (by decide)) h6f (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb72 hrb72 => ?_
  have hR1572 : rb72.readReg64 .r15 = BitVec.ofNat 64 (bsOld.length + chunk.length) := by
    rw [hrb72]; simp only [readReg64_setRFlags, readReg64_writeReg64_self, hR156f, hR146f, bv64_add_ofNat_nat]
  -- 0x72: mov [rbx+0x10], r15 (4c 89 7b 10)
  have h72 := step_mov_mem64_reg64_ptsTo (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x72)
    (disp := 0x10#64) (bs := [0x4c#8, 0x89#8, 0x7b#8, 0x10#8]) (base := .rbx) (src := .r15) (rb := rb72)
    (vOld := BitVec.ofNat 64 bsOld.length) (hNoExt 0x72 (by decide)) (by decide) (by decide) (by decide)
  dsimp only at h72
  rw [show rb72.readReg64 .rbx = vecPtr by rw [hrb72]; simp [readReg64_setRFlags, readReg64_writeReg64_ite, hRbx6f],
    hR1572] at h72
  refine step_bind (hcode 0x72 4 [0x4c#8, 0x89#8, 0x7b#8, 0x10#8] (by decide) (by decide) (by decide)) h72 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  have hLoc56 : X86.ptsTo (rsp0 - 104#64) .full chunk ∗
      X86.ptsToUninit ((rsp0 - 104#64) + BitVec.ofNat 64 chunk.length) (32 - chunk.length) ∗
      X86.ptsToUninit (rsp0 - 72#64) 24 ⊢ |==> X86.ptsToUninit (rsp0 - 104#64) 56 := by
    have hu := X86.ptsTo_to_uninit (rsp0 - 104#64) chunk
    have hm32 : X86.ptsToUninit (rsp0 - 104#64) chunk.length ∗
        X86.ptsToUninit ((rsp0 - 104#64) + BitVec.ofNat 64 chunk.length) (32 - chunk.length) ⊢
        X86.ptsToUninit (rsp0 - 104#64) 32 := by
      have := ptsToUninit_merge_exact (addr := rsp0 - 104#64) (n := chunk.length) (m := 32 - chunk.length)
        (Nat.le_trans (by omega) le128_pow64)
      simpa [show chunk.length + (32 - chunk.length) = 32 by omega] using this
    have hm56 : X86.ptsToUninit (rsp0 - 104#64) 32 ∗ X86.ptsToUninit (rsp0 - 72#64) 24 ⊢
        X86.ptsToUninit (rsp0 - 104#64) 56 := by
      rw [← bv64_sub_add_sub rsp0 104#64 (BitVec.ofNat 64 32) 72#64 rfl]
      exact ptsToUninit_merge_exact (Nat.le_trans (by decide) le128_pow64)
    refine X86.Entails.trans (X86.sepConj_mono_left _ hu) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
    exact X86.bupd_mono (X86.Entails.trans (by sep_perm) (X86.Entails.trans (X86.sepConj_mono_left _ hm32) hm56))
  have hApp : X86.ptsTo newPtr .full bsOld ∗ X86.ptsTo (newPtr + BitVec.ofNat 64 bsOld.length) .full chunk ⊢
      X86.ptsTo newPtr .full (bsOld ++ chunk) :=
    ptsTo_append_tail (le_pow64_of_lt (by omega))
  have hepi := probe_epilogue (runCfg := runCfg) (base := pl.atomAddr probeAtom.id)
    (retAddr := retAddr) (rsp0 := rsp0) (slice := slice) (cap := cap) (rb0 := rb) (rb := rb72)
    (rbx0 := rb.readReg64 .rbx) (rbp0 := rb.readReg64 .rbp) (r120 := rb.readReg64 .r12)
    (r130 := rb.readReg64 .r13) (r140 := rb.readReg64 .r14) (r150 := rb.readReg64 .r15)
    (n := chunk.length)
    (Post := X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
      X86.ptsToU64 (vecPtr + 8#64) .full newPtr ∗
      X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bsOld.length + chunk.length)) ∗
      X86.ptsTo newPtr .full (bsOld ++ chunk) ∗
      X86.ptsToUninit (newPtr + BitVec.ofNat 64 (bsOld.length + chunk.length))
        (newCap - (bsOld.length + chunk.length)) ∗ Q)
    hReal rfl hNoExt h104 hCapLe64 rfl rfl rfl rfl rfl rfl hRsp0
    (by rw [hrb72]; simp [readReg64_setRFlags, readReg64_writeReg64_ite, hRsp6f])
    (by rw [hrb72]; simp [readReg64_setRFlags, readReg64_writeReg64_ite, hR146f])
    hDf
    (by rw [hrb72]; exact hDf6f)
  refine X86.Reaches.bupd_left ?_ hepi
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsTo (rsp0 - 104#64) .full chunk ∗
      X86.ptsToUninit ((rsp0 - 104#64) + BitVec.ofNat 64 chunk.length) (32 - chunk.length) ∗
      X86.ptsToUninit (rsp0 - 72#64) 24) ∗
      (X86.ptsTo newPtr .full bsOld ∗ X86.ptsTo (newPtr + BitVec.ofNat 64 bsOld.length) .full chunk) ∗
      (X86.codeAt (pl.atomAddr probeAtom.id) slice ∗ X86.regsOwn rb72 ∗
       X86.ptsToU64 (rsp0 - 8#64) .full (rb.readReg64 .rbp) ∗
       X86.ptsToU64 (rsp0 - 16#64) .full (rb.readReg64 .r15) ∗
       X86.ptsToU64 (rsp0 - 24#64) .full (rb.readReg64 .r14) ∗
       X86.ptsToU64 (rsp0 - 32#64) .full (rb.readReg64 .r13) ∗
       X86.ptsToU64 (rsp0 - 40#64) .full (rb.readReg64 .r12) ∗
       X86.ptsToU64 (rsp0 - 48#64) .full (rb.readReg64 .rbx) ∗
       X86.ptsToU64 rsp0 .full retAddr ∗
       X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
       X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
       X86.ptsToU64 (vecPtr + 8#64) .full newPtr ∗
       X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bsOld.length + chunk.length)) ∗
       X86.ptsToUninit (newPtr + BitVec.ofNat 64 (bsOld.length + chunk.length))
         (newCap - (bsOld.length + chunk.length)) ∗ Q) ∗
      (X86.codeAt (pl.atomAddr probeAtom.id) slice ∗ X86.codeAt (pl.atomAddr probeAtom.id) slice))) ?_
  refine X86.Entails.trans (X86.sepConj_mono hLoc56 (X86.sepConj_mono hApp (X86.sepConj_elim_left _ _))) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (by sep_perm))

private theorem probe_codeAt_66 {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hReal : codeAtomRealizesSlice probeAtom pl slice = true) :
    X86.codeAt (pl.atomAddr probeAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x66) [0x4c#8, 0x89#8, 0xf2#8] :=
  codeAt_atom_pre_got_eq_upto (off := 0x66) (len := 3) (r := probeRelocMemcpy) (a2 := 0x15#8) hReal
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [probe_relocs_sorted]; exact probe_relocs_pairwise)
    (by rw [probe_relocs_sorted]; exact fun r' hr' _ => probe_relocs_noTlsAll r' hr')
    (by rw [probe_relocs_sorted]; exact probe_relocs_gap3)
    (by rw [probe_relocs_sorted]; exact probe_relocs_got_gap3)
    (by rw [probe_relocs_sorted]; exact probe_rMemcpy_mem)
    (by decide) (Or.inl rfl) (by decide) (by decide)

private theorem step_bind_c {cfg : RunCfg} {pc nextPc : BitVec 64}
    {C P Q R F PreRest : X86.SepProp} {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C]
    (hcode : C ⊢ P)
    (hstep : X86.Reaches cfg pc (P ∗ R) (fun pc' => ⌜pc' = nextPc⌝ ∗ Q))
    (hpre : PreRest ⊢ R ∗ F)
    (hcont : X86.Reaches cfg nextPc (C ∗ Q ∗ F) post) :
    X86.Reaches cfg pc (C ∗ PreRest) post :=
  step_bind hcode hstep (X86.sepConj_mono_right C hpre) hcont

private theorem step_bind_exists_pure_c {cfg : RunCfg} {pc pcNext : BitVec 64} {α : Type}
    {C Csub P F PreRest : X86.SepProp} {p : α → Prop} {Q : α → X86.SepProp}
    {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C]
    (hc : C ⊢ Csub)
    (hstep : X86.Reaches cfg pc (Csub ∗ P) (fun pc' => ⌜pc' = pcNext⌝ ∗ ∃ₛ x : α, ⌜p x⌝ ∗ Q x))
    (hpre : PreRest ⊢ P ∗ F)
    (hk : ∀ x : α, p x → X86.Reaches cfg pcNext (C ∗ Q x ∗ F) post) :
    X86.Reaches cfg pc (C ∗ PreRest) post :=
  step_bind_exists_pure hc hstep (X86.sepConj_mono_right C hpre) hk

private def probeSavedFrame (rsp0 retAddr : BitVec 64) (rb : X86Regs) : X86.SepProp :=
  X86.ptsToU64 (rsp0 - 8#64) .full (rb.readReg64 .rbp) ∗
  X86.ptsToU64 (rsp0 - 16#64) .full (rb.readReg64 .r15) ∗
  X86.ptsToU64 (rsp0 - 24#64) .full (rb.readReg64 .r14) ∗
  X86.ptsToU64 (rsp0 - 32#64) .full (rb.readReg64 .r13) ∗
  X86.ptsToU64 (rsp0 - 40#64) .full (rb.readReg64 .r12) ∗
  X86.ptsToU64 (rsp0 - 48#64) .full (rb.readReg64 .rbx) ∗
  X86.ptsToUninit (rsp0 - 72#64) 24 ∗
  X86.ptsToU64 rsp0 .full retAddr

private theorem probe_bound_2a : 0x2a + 6 ≤ probeAtom.bytes.length := by decide
private theorem probe_op_2a : (probeAtom.bytes.drop 0x2a).take 2 = [0xff#8, 0x15#8] := by decide

private theorem probe_bound_69 : 0x69 + 6 ≤ probeAtom.bytes.length := by decide
private theorem probe_op_69 : (probeAtom.bytes.drop 0x69).take 2 = [0xff#8, 0x15#8] := by decide

private theorem probe_bound_15a : 0x15a + 5 ≤ probeAtom.bytes.length := by decide
private theorem probe_noReloc_15a_1 : sliceHasNoReloc probeAtom.relocs 0x15a 1 = true := by decide
private theorem probe_op_15a_1 : (probeAtom.bytes.drop 0x15a).take 1 = [0xe8#8] := by decide

private theorem rflags_writeReg64 (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags = rb.rflags := rfl

private theorem rflags_setRFlags (rb : X86Regs) (rf : RFlags) :
    (rb.setRFlags rf).rflags = rf := rfl

private theorem computeLogicFlags_df (sz : OpSize) (v : BitVec 64) (df : Bool) :
    (computeLogicFlags sz v df).1.df = df := rfl

private theorem rflags_df_computeAdd (sz : OpSize) (a b : BitVec 64) (cin df : Bool) :
    (computeAdd sz a b cin df).2.df = df := rfl

private theorem rflags_df_computeSub (sz : OpSize) (a b : BitVec 64) (bin df : Bool) :
    (computeSub sz a b bin df).2.df = df := rfl

private theorem step_movaps_uninit {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {src : XmmReg} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseMove128 .movaps (.mem (baseDispAddr base disp)) (.xmm src), bs.length))
    (hAl : ((rb.readReg64 base + disp) &&& 0xf#64) = 0#64) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit (rb.readReg64 base + disp) 16)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb ∗
        X86.ptsToU128 (rb.readReg64 base + disp) .full (rb.readXmm src)) :=
  X86.step_sse_store128_aligned_uninit (kind := .movaps) hNoExt hpos hle15 hdec hAl

private theorem probe_cont5b {runCfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {slice : List (BitVec 8)} {retAddr rsp0 vecPtr newPtr : BitVec 64}
    {cap newCap calleeStack : Nat} {bsOld chunk : List (BitVec 8)} {Q : X86.SepProp}
    {rb rb5b : X86Regs}
    (hReal : codeAtomRealizesSlice probeAtom pl slice = true)
    (hNoExt : ∀ off < probeAtom.bytes.length,
      runCfg.prog.externAt? (pl.atomAddr probeAtom.id + BitVec.ofNat 64 off) = none)
    (hMemcpyDef : pl.isUndefWeakTarget (.sym "memcpy" false) = false)
    (hMemcpyGot : ctx ⊢ GotSlotFrozen pl (.sym "memcpy" false))
    (hChunkLe : chunk.length ≤ 32) (_hPos : chunk.length > 0)
    (hNewLenLe : bsOld.length + chunk.length ≤ newCap) (hNewCapLt : newCap < 2 ^ 64)
    (h104 : 104 ≤ cap) (hCapLe64 : cap ≤ 2 ^ 64) (hCapCallee : calleeStack + 112 ≤ cap)
    (hRsp0 : rb.readReg64 .rsp = rsp0) (hDf : rb.rflags.df = false)
    (hAlign104 : X86.rspAligned16 (rsp0 - 104#64)) (hRsp104Ge8 : 8 ≤ (rsp0 - 104#64).toNat)
    (hMemcpy : FnSpecAt runCfg (pl.codeTargetBase (.sym "memcpy" false)) ctx
      (cMemcpyBytesFnSpec (newPtr + BitVec.ofNat 64 bsOld.length) (rsp0 - 104#64) chunk.length
        (X86.ptsTo (rsp0 - 104#64) .full chunk ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 bsOld.length) (newCap - bsOld.length))
        (X86.ptsTo (rsp0 - 104#64) .full chunk ∗
          X86.ptsTo (newPtr + BitVec.ofNat 64 bsOld.length) .full chunk ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 (bsOld.length + chunk.length))
            (newCap - (bsOld.length + chunk.length)))
        calleeStack))
    (hRbx5b : rb5b.readReg64 .rbx = vecPtr)
    (hRbp5b : rb5b.readReg64 .rbp = rsp0 - 8#64)
    (hRsp5b : rb5b.readReg64 .rsp = rsp0 - 104#64)
    (hR145b : rb5b.readReg64 .r14 = BitVec.ofNat 64 chunk.length)
    (hR155b : rb5b.readReg64 .r15 = BitVec.ofNat 64 bsOld.length)
    (hDf5b : rb5b.rflags.df = false) :
    X86.Reaches runCfg (pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x5b)
      (X86.codeAt (pl.atomAddr probeAtom.id) slice ∗ ctx ∗ X86.regsOwn rb5b ∗
       probeSavedFrame rsp0 retAddr rb ∗
       X86.ptsTo (rsp0 - 104#64) .full chunk ∗
       X86.ptsToUninit ((rsp0 - 104#64) + BitVec.ofNat 64 chunk.length) (32 - chunk.length) ∗
       X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
       X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
       X86.ptsToU64 (vecPtr + 8#64) .full newPtr ∗
       X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bsOld.length) ∗
       X86.ptsTo newPtr .full bsOld ∗
       X86.ptsToUninit (newPtr + BitVec.ofNat 64 bsOld.length) (newCap - bsOld.length) ∗ Q)
      (fun pc' =>
        X86.bupd (⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Ret2Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗
          X86.retSlot rsp0 retAddr ∗
          X86.stackBytes rsp0 cap ∗
          ⌜readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 chunk.length)]⌝ ∗
          X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
          X86.ptsToU64 (vecPtr + 8#64) .full newPtr ∗
          X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bsOld.length + chunk.length)) ∗
          X86.ptsTo newPtr .full (bsOld ++ chunk) ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 (bsOld.length + chunk.length))
            (newCap - (bsOld.length + chunk.length)) ∗ Q)) := by
  have hcode : ∀ (off n' : Nat) (sub : List (BitVec 8)),
      off + n' ≤ probeAtom.bytes.length →
      (probeAtom.bytes.drop off).take n' = sub →
      sliceHasNoReloc probeAtom.relocs off n' = true →
      X86.codeAt (pl.atomAddr probeAtom.id) slice ⊢
        X86.codeAt (pl.atomAddr probeAtom.id + BitVec.ofNat 64 off) sub := fun off n' sub hb heq hno =>
    codeAt_atom_noReloc_eq hReal hno hb heq
  -- 0x5b: mov rdi, [rbx+0x8] (48 8b 7b 08)
  have h5b := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x5b)
    (disp := 8#64) (bs := [0x48#8, 0x8b#8, 0x7b#8, 0x08#8]) (dst := .rdi) (base := .rbx) (rb := rb5b)
    (q := .full) (v := newPtr) (hNoExt 0x5b (by decide)) (by decide) (by decide) (by decide)
  dsimp only at h5b; rw [hRbx5b] at h5b
  refine step_bind_c (hcode 0x5b 4 [0x48#8, 0x8b#8, 0x7b#8, 0x08#8] (by decide) (by decide) (by decide)) h5b (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x5f: add rdi, r15 (4c 01 ff)
  have h5f := step_add_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x5f)
    (bs := [0x4c#8, 0x01#8, 0xff#8]) (dst := .rdi) (src := .r15) (rb := rb5b.writeReg64 .rdi newPtr)
    (hNoExt 0x5f (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (hcode 0x5f 3 [0x4c#8, 0x01#8, 0xff#8] (by decide) (by decide) (by decide)) h5f (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x62: lea rsi, [rbp-0x60] (48 8d 75 a0)
  refine reaches_abstract_rb fun rb62 hrb62 => ?_
  have h62 := step_lea_baseDisp (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x62)
    (disp := -0x60#64) (bs := [0x48#8, 0x8d#8, 0x75#8, 0xa0#8]) (dst := .rsi) (base := .rbp) (rb := rb62)
    (hNoExt 0x62 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (hcode 0x62 4 [0x48#8, 0x8d#8, 0x75#8, 0xa0#8] (by decide) (by decide) (by decide)) h62 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x66: mov rdx, r14 (4c 89 f2)
  have h66 := step_mov_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x66)
    (bs := [0x4c#8, 0x89#8, 0xf2#8]) (dst := .rdx) (src := .r14)
    (rb := rb62.writeReg64 .rsi (rb62.readReg64 .rbp + (-0x60#64)))
    (hNoExt 0x66 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (probe_codeAt_66 hReal) h66 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb69 hrb69 => ?_
  have hRsp69 : rb69.readReg64 .rsp = rsp0 - 104#64 := by
    rw [hrb69]; simp only [readReg64_writeReg64_ite, hrb62, readReg64_setRFlags, reduceCtorEq, ↓reduceIte, hRsp5b]
  have hRbx69 : rb69.readReg64 .rbx = vecPtr := by
    rw [hrb69]; simp only [readReg64_writeReg64_ite, hrb62, readReg64_setRFlags, reduceCtorEq, ↓reduceIte, hRbx5b]
  have hR1469 : rb69.readReg64 .r14 = BitVec.ofNat 64 chunk.length := by
    rw [hrb69]; simp only [readReg64_writeReg64_ite, hrb62, readReg64_setRFlags, reduceCtorEq, ↓reduceIte, hR145b]
  have hR1569 : rb69.readReg64 .r15 = BitVec.ofNat 64 bsOld.length := by
    rw [hrb69]; simp only [readReg64_writeReg64_ite, hrb62, readReg64_setRFlags, reduceCtorEq, ↓reduceIte, hR155b]
  have hDf69 : rb69.rflags.df = false := by
    rw [hrb69, rflags_writeReg64, rflags_writeReg64, hrb62, rflags_setRFlags, rflags_df_computeAdd, rflags_writeReg64]
    exact hDf5b
  -- 0x69: call [rip+got(memcpy)]
  have hMcCall := step_got6_call_atom (runCfg := runCfg) (atom := probeAtom) (pl := pl) (slice := slice)
    (off := 0x69) (r := probeRelocMemcpy) (ctx := ctx)
    (fnSpec := cMemcpyBytesFnSpec (newPtr + BitVec.ofNat 64 bsOld.length) (rsp0 - 104#64) chunk.length
      (X86.ptsTo (rsp0 - 104#64) .full chunk ∗
        X86.ptsToUninit (newPtr + BitVec.ofNat 64 bsOld.length) (newCap - bsOld.length))
      (X86.ptsTo (rsp0 - 104#64) .full chunk ∗
        X86.ptsTo (newPtr + BitVec.ofNat 64 bsOld.length) .full chunk ∗
        X86.ptsToUninit (newPtr + BitVec.ofNat 64 (bsOld.length + chunk.length))
          (newCap - (bsOld.length + chunk.length)))
      calleeStack)
    (rb := rb69) (cap := cap - 104)
    hReal probe_relocs_sorted probe_relocs_pairwise probe_relocs_noTlsAll probe_relocs_gap2
    probe_relocs_got_gap probe_relocs_got_start
    probe_rMemcpy_mem rfl rfl rfl
    hMemcpyDef hMemcpyGot probe_bound_69 probe_op_69
    (hNoExt 0x69 (by decide)) (hNoExt 0x6e (by decide))
    (by simp [cMemcpyBytesFnSpec, sysv6Cc, mkX86Cc]) (by rw [hRsp69]; exact hAlign104) (by rw [hRsp69]; exact hRsp104Ge8)
    hDf69 (by dsimp only [cMemcpyBytesFnSpec]; omega)
    (by change FnSpecAt runCfg (pl.codeTargetBase (.sym "memcpy" false)) ctx _; exact hMemcpy)
  rw [hRsp69] at hMcCall
  dsimp only [cMemcpyBytesFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hMcCall
  rw [Helpers.readCallConvArgs_sysv6] at hMcCall
  simp only [X86.emp_sepConj] at hMcCall
  have hMcPre : rb69.readReg64 .rdi = newPtr + BitVec.ofNat 64 bsOld.length ∧
      rb69.readReg64 .rsi = rsp0 - 104#64 ∧ rb69.readReg64 .rdx = BitVec.ofNat 64 chunk.length := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hrb69]; simp only [readReg64_writeReg64_ite, hrb62, readReg64_setRFlags, reduceCtorEq, ↓reduceIte, hR155b]
    · rw [hrb69]; simp only [readReg64_writeReg64_ite, hrb62, readReg64_setRFlags, reduceCtorEq, ↓reduceIte, hRbp5b]
      exact bv64_sub_add_sub rsp0 8#64 (-0x60#64) 104#64 rfl
    · rw [hrb69]; simp only [readReg64_writeReg64_ite, hrb62, readReg64_setRFlags, reduceCtorEq, ↓reduceIte, hR145b]
  refine step_call_bind_frame hMcCall
    (by
      have hdupCode := X86.Entails.of_eq (X86.pers_dup (X86.codeAt (pl.atomAddr probeAtom.id) slice))
      refine X86.Entails.trans (X86.sepConj_mono_left _ hdupCode) ?_
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.codeAt (pl.atomAddr probeAtom.id) slice ∗ ctx ∗ X86.regsOwn rb69 ∗
          X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
          (X86.ptsTo (rsp0 - 104#64) .full chunk ∗
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 bsOld.length) (newCap - bsOld.length))) ∗
          (X86.codeAt (pl.atomAddr probeAtom.id) slice ∗ probeSavedFrame rsp0 retAddr rb ∗
           X86.ptsToUninit ((rsp0 - 104#64) + BitVec.ofNat 64 chunk.length) (32 - chunk.length) ∗
           X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
           X86.ptsToU64 (vecPtr + 8#64) .full newPtr ∗
           X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bsOld.length) ∗
           X86.ptsTo newPtr .full bsOld ∗ Q))) ?_
      exact X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.pure_sepConj_intro_left hMcPre (X86.Entails.refl _)))))))
    fun rb6f => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb6f.readReg64 .rsp = rsp0 - 104#64 ∧ SysvPreserved sysv6Cc (rb69.writeReg64 .rsp (rsp0 - 104#64 - 8#64)) rb6f⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hPost6f => ?_
  have hRsp6f : rb6f.readReg64 .rsp = rsp0 - 104#64 := hPost6f.1
  have hRbx6f : rb6f.readReg64 .rbx = vecPtr := by
    have := hPost6f.2.2.2 (.gpr .rbx) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    simpa [x86LocEnv, readReg64_writeReg64_ite, hRbx69] using this
  have hR146f : rb6f.readReg64 .r14 = BitVec.ofNat 64 chunk.length := by
    have := hPost6f.2.2.2 (.gpr .r14) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    simpa [x86LocEnv, readReg64_writeReg64_ite, hR1469] using this
  have hR156f : rb6f.readReg64 .r15 = BitVec.ofNat 64 bsOld.length := by
    have := hPost6f.2.2.2 (.gpr .r15) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    simpa [x86LocEnv, readReg64_writeReg64_ite, hR1569] using this
  have hDf6f : rb6f.rflags.df = false := hPost6f.2.2.1.trans hDf69
  have hTail := probe_cont6f (retAddr := retAddr) (newPtr := newPtr) (rb := rb) (rb6f := rb6f) (Q := Q)
    hReal hNoExt hChunkLe hNewLenLe hNewCapLt h104 hCapLe64 hRsp0 hDf
    hRsp6f hRbx6f hR146f hR156f hDf6f
  refine X86.Reaches.mono_pre ?_ hTail
  unfold probeSavedFrame
  sep_perm

private theorem probe_pack_ex {retAddr rsp0 vecPtr newPtr : BitVec 64}
    {cap newCap : Nat} {bsOld chunk : List (BitVec 8)} {Q : BitVec 64 → X86.SepProp}
    {rb : X86Regs} (pc' : BitVec 64) :
    X86.bupd (⌜pc' = retAddr⌝ ∗
      ∃ₛ rbOut : X86Regs,
        ⌜SysvPreserved sysv6Ret2Cc rb rbOut⌝ ∗
        X86.regsOwn rbOut ∗
        X86.retSlot rsp0 retAddr ∗
        X86.stackBytes rsp0 cap ∗
        ⌜readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 chunk.length)]⌝ ∗
        X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
        X86.ptsToU64 (vecPtr + 8#64) .full newPtr ∗
        X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bsOld.length + chunk.length)) ∗
        X86.ptsTo newPtr .full (bsOld ++ chunk) ∗
        X86.ptsToUninit (newPtr + BitVec.ofNat 64 (bsOld.length + chunk.length))
          (newCap - (bsOld.length + chunk.length)) ∗ Q newPtr) ⊢
    X86.bupd (⌜pc' = retAddr⌝ ∗
      ∃ₛ rbOut : X86Regs,
        ⌜SysvPreserved sysv6Ret2Cc rb rbOut⌝ ∗
        X86.regsOwn rbOut ∗
        X86.retSlot rsp0 retAddr ∗
        X86.stackBytes rsp0 cap ∗
        ∃ₛ newPtr : BitVec 64,
          ⌜readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 chunk.length)]⌝ ∗
          X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
          X86.ptsToU64 (vecPtr + 8#64) .full newPtr ∗
          X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bsOld.length + chunk.length)) ∗
          X86.ptsTo newPtr .full (bsOld ++ chunk) ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 (bsOld.length + chunk.length))
            (newCap - (bsOld.length + chunk.length)) ∗ Q newPtr) :=
  X86.bupd_mono (X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut =>
    X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepExists_intro (fun np =>
        ⌜readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 chunk.length)]⌝ ∗
        X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
        X86.ptsToU64 (vecPtr + 8#64) .full np ∗
        X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bsOld.length + chunk.length)) ∗
        X86.ptsTo np .full (bsOld ++ chunk) ∗
        X86.ptsToUninit (np + BitVec.ofNat 64 (bsOld.length + chunk.length))
          (newCap - (bsOld.length + chunk.length)) ∗ Q np) newPtr))))))

private theorem probe_slow_146 {runCfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {slice : List (BitVec 8)} {retAddr rsp0 vecPtr oldPtr : BitVec 64}
    {cap oldCap newCap calleeStack : Nat} {bsOld chunk : List (BitVec 8)}
    {Q : BitVec 64 → X86.SepProp} {R1 : X86.SepProp}
    {rb rb146 : X86Regs}
    (hReal : codeAtomRealizesSlice probeAtom pl slice = true)
    (hLen : slice.length = probeAtom.bytes.length)
    (hNoExt : ∀ off < probeAtom.bytes.length,
      runCfg.prog.externAt? (pl.atomAddr probeAtom.id + BitVec.ofNat 64 off) = none)
    (hMemcpyDef : pl.isUndefWeakTarget (.sym "memcpy" false) = false)
    (hMemcpyGot : ctx ⊢ GotSlotFrozen pl (.sym "memcpy" false))
    (hChunkLe : chunk.length ≤ 32) (hPos : chunk.length > 0)
    (hNewLenLe : bsOld.length + chunk.length ≤ newCap) (hNewCapLt : newCap < 2 ^ 64)
    (h104 : 104 ≤ cap) (hCapLe64 : cap ≤ 2 ^ 64) (hCapCallee : calleeStack + 112 ≤ cap)
    (hRsp0 : rb.readReg64 .rsp = rsp0) (hDf : rb.rflags.df = false)
    (hAlign104 : X86.rspAligned16 (rsp0 - 104#64)) (hRsp104Ge8 : 8 ≤ (rsp0 - 104#64).toNat)
    (hReserve : FnSpecAt runCfg
      (pl.atomAddr rINvNvMs2_NtCs8WDM7dFiV1N_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiaXzZB6mOEP_3stdAtom.id)
      ctx
      (doReserveVecU8FnSpec vecPtr oldCap oldPtr bsOld.length chunk.length newCap
        (X86.ptsTo oldPtr .full bsOld ∗
          X86.ptsToUninit (oldPtr + BitVec.ofNat 64 bsOld.length) (oldCap - bsOld.length) ∗ R1)
        (fun newPtr =>
          X86.ptsTo newPtr .full bsOld ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 bsOld.length) (newCap - bsOld.length) ∗ Q newPtr)
        calleeStack))
    (hMemcpy : ∀ (newPtr : BitVec 64),
      FnSpecAt runCfg (pl.codeTargetBase (.sym "memcpy" false)) ctx
        (cMemcpyBytesFnSpec (newPtr + BitVec.ofNat 64 bsOld.length) (rsp0 - 104#64) chunk.length
          (X86.ptsTo (rsp0 - 104#64) .full chunk ∗
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 bsOld.length) (newCap - bsOld.length))
          (X86.ptsTo (rsp0 - 104#64) .full chunk ∗
            X86.ptsTo (newPtr + BitVec.ofNat 64 bsOld.length) .full chunk ∗
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 (bsOld.length + chunk.length))
              (newCap - (bsOld.length + chunk.length)))
          calleeStack))
    (hRsp146 : rb146.readReg64 .rsp = rsp0 - 104#64)
    (hRbp146 : rb146.readReg64 .rbp = rsp0 - 8#64)
    (hRbx146 : rb146.readReg64 .rbx = vecPtr)
    (hR14146 : rb146.readReg64 .r14 = BitVec.ofNat 64 chunk.length)
    (hR15146 : rb146.readReg64 .r15 = BitVec.ofNat 64 bsOld.length)
    (hDf146 : rb146.rflags.df = false) :
    X86.Reaches runCfg (pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x146)
      (X86.codeAt (pl.atomAddr probeAtom.id) slice ∗ ctx ∗ X86.regsOwn rb146 ∗
       probeSavedFrame rsp0 retAddr rb ∗
       X86.ptsTo (rsp0 - 104#64) .full chunk ∗
       X86.ptsToUninit ((rsp0 - 104#64) + BitVec.ofNat 64 chunk.length) (32 - chunk.length) ∗
       X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
       X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗
       X86.ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
       X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bsOld.length) ∗
       X86.ptsTo oldPtr .full bsOld ∗
       X86.ptsToUninit (oldPtr + BitVec.ofNat 64 bsOld.length) (oldCap - bsOld.length) ∗ R1)
      (fun pc' =>
        X86.bupd (⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Ret2Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗
          X86.retSlot rsp0 retAddr ∗
          X86.stackBytes rsp0 cap ∗
          ∃ₛ newPtr : BitVec 64,
            ⌜readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 chunk.length)]⌝ ∗
            X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
            X86.ptsToU64 (vecPtr + 8#64) .full newPtr ∗
            X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bsOld.length + chunk.length)) ∗
            X86.ptsTo newPtr .full (bsOld ++ chunk) ∗
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 (bsOld.length + chunk.length))
              (newCap - (bsOld.length + chunk.length)) ∗ Q newPtr)) := by
  have hcode : ∀ (off n' : Nat) (sub : List (BitVec 8)),
      off + n' ≤ probeAtom.bytes.length →
      (probeAtom.bytes.drop off).take n' = sub →
      sliceHasNoReloc probeAtom.relocs off n' = true →
      X86.codeAt (pl.atomAddr probeAtom.id) slice ⊢
        X86.codeAt (pl.atomAddr probeAtom.id + BitVec.ofNat 64 off) sub := fun off n' sub hb heq hno =>
    codeAt_atom_noReloc_eq hReal hno hb heq
  -- 0x146: mov ecx, 1 (b9 01 00 00 00)
  have h146 := step_mov_reg32_imm (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x146)
    (imm := 1#64) (bs := [0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rcx) (rb := rb146)
    (hNoExt 0x146 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (hcode 0x146 5 [0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide)) h146 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x14b: mov r8d, 1 (41 b8 01 00 00 00)
  have h14b := step_mov_reg32_imm (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x14b)
    (imm := 1#64) (bs := [0x41#8, 0xb8#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .r8)
    (rb := rb146.writeReg64 .rcx (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)))
    (hNoExt 0x14b (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (hcode 0x14b 6 [0x41#8, 0xb8#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide)) h14b (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x151: mov rdi, rbx (48 89 df)
  refine reaches_abstract_rb fun rb151 hrb151 => ?_
  have h151 := step_mov_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x151)
    (bs := [0x48#8, 0x89#8, 0xdf#8]) (dst := .rdi) (src := .rbx) (rb := rb151)
    (hNoExt 0x151 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (hcode 0x151 3 [0x48#8, 0x89#8, 0xdf#8] (by decide) (by decide) (by decide)) h151 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x154: mov rsi, r15 (4c 89 fe)
  have h154 := step_mov_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x154)
    (bs := [0x4c#8, 0x89#8, 0xfe#8]) (dst := .rsi) (src := .r15)
    (rb := rb151.writeReg64 .rdi (rb151.readReg64 .rbx))
    (hNoExt 0x154 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (hcode 0x154 3 [0x4c#8, 0x89#8, 0xfe#8] (by decide) (by decide) (by decide)) h154 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x157: mov rdx, r14 (4c 89 f2)
  have h157 := step_mov_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x157)
    (bs := [0x4c#8, 0x89#8, 0xf2#8]) (dst := .rdx) (src := .r14)
    (rb := (rb151.writeReg64 .rdi (rb151.readReg64 .rbx)).writeReg64 .rsi
      ((rb151.writeReg64 .rdi (rb151.readReg64 .rbx)).readReg64 .r15))
    (hNoExt 0x157 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (hcode 0x157 3 [0x4c#8, 0x89#8, 0xf2#8] (by decide) (by decide) (by decide)) h157 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb15a hrb15a => ?_
  have hRsp15a : rb15a.readReg64 .rsp = rsp0 - 104#64 := by
    rw [hrb15a]; simp [readReg64_writeReg64_ite, hrb151, hRsp146]
  have hRbp15a : rb15a.readReg64 .rbp = rsp0 - 8#64 := by
    rw [hrb15a]; simp [readReg64_writeReg64_ite, hrb151, hRbp146]
  have hRbx15a : rb15a.readReg64 .rbx = vecPtr := by
    rw [hrb15a]; simp [readReg64_writeReg64_ite, hrb151, hRbx146]
  have hR1415a : rb15a.readReg64 .r14 = BitVec.ofNat 64 chunk.length := by
    rw [hrb15a]; simp [readReg64_writeReg64_ite, hrb151, hR14146]
  have hDf15a : rb15a.rflags.df = false := by
    rw [hrb15a]; simp only [rflags_writeReg64]; rw [hrb151]; simp only [rflags_writeReg64]; exact hDf146
  have hOpE8 : (slice.drop 0x15a).take 1 = [0xe8#8] := by
    rw [codeAtomRealizesSlice_slice_eq_of_bool hReal probe_noReloc_15a_1, probe_op_15a_1]
  -- 0x15a: call do_reserve_and_handle (plt32 reloc[11] at 0x15b)
  have hResCall := step_plt32_call (runCfg := runCfg) (atom := probeAtom) (pl := pl) (slice := slice)
    (off := 0x15a) (r := probeRelocReserve) (ctx := ctx)
    (fnSpec := doReserveVecU8FnSpec vecPtr oldCap oldPtr bsOld.length chunk.length newCap
      (X86.ptsTo oldPtr .full bsOld ∗
        X86.ptsToUninit (oldPtr + BitVec.ofNat 64 bsOld.length) (oldCap - bsOld.length) ∗ R1)
      (fun newPtr =>
        X86.ptsTo newPtr .full bsOld ∗
        X86.ptsToUninit (newPtr + BitVec.ofNat 64 bsOld.length) (newCap - bsOld.length) ∗ Q newPtr)
      calleeStack)
    (rb := rb15a) (cap := cap - 104)
    hReal hLen probe_rReserve_mem rfl rfl rfl
    probe_rReserve_notTls rfl probe_bound_15a hOpE8
    (hNoExt 0x15a (by decide))
    (by simp [doReserveVecU8FnSpec, sysv6Cc, mkX86Cc]) (by rw [hRsp15a]; exact hAlign104)
    (by rw [hRsp15a]; exact hRsp104Ge8) hDf15a (by dsimp only [doReserveVecU8FnSpec]; omega)
    (by
      have ht : pl.codeTargetBase probeRelocReserve.target =
          pl.atomAddr rINvNvMs2_NtCs8WDM7dFiV1N_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiaXzZB6mOEP_3stdAtom.id := by
        simp only [LinkPlacement.codeTargetBase, LinkPlacement.isUndefWeakTarget, LinkPlacement.targetBase,
          Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
        rfl
      rw [ht]; exact hReserve)
  rw [hRsp15a] at hResCall
  dsimp only [doReserveVecU8FnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hResCall
  rw [Helpers.readCallConvArgs_sysv6] at hResCall
  simp only [X86.emp_sepConj] at hResCall
  have hResPre : rb15a.readReg64 .rdi = vecPtr ∧
      rb15a.readReg64 .rsi = BitVec.ofNat 64 bsOld.length ∧
      rb15a.readReg64 .rdx = BitVec.ofNat 64 chunk.length ∧
      rb15a.readReg64 .rcx = 1#64 ∧ rb15a.readReg64 .r8 = 1#64 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hrb15a]; simp [readReg64_writeReg64_ite, hrb151, hRbx146]
    · rw [hrb15a]; simp [readReg64_writeReg64_ite, hrb151, hR15146]
    · rw [hrb15a]; simp [readReg64_writeReg64_ite, hrb151, hR14146]
    · rw [hrb15a]; simp [readReg64_writeReg64_ite, hrb151]
    · rw [hrb15a]; simp [readReg64_writeReg64_ite, hrb151]
  refine step_call_bind_frame hResCall
    (by
      have hdupCode := X86.Entails.of_eq (X86.pers_dup (X86.codeAt (pl.atomAddr probeAtom.id) slice))
      have hdupCtx := X86.Entails.of_eq (X86.pers_dup ctx)
      refine X86.Entails.trans (X86.sepConj_mono_left _ hdupCode) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ (ctx ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hdupCtx) ?_
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.codeAt (pl.atomAddr probeAtom.id) slice ∗ ctx ∗ X86.regsOwn rb15a ∗
          X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
          (X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗
            X86.ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
            X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bsOld.length) ∗
            X86.ptsTo oldPtr .full bsOld ∗
            X86.ptsToUninit (oldPtr + BitVec.ofNat 64 bsOld.length) (oldCap - bsOld.length) ∗ R1)) ∗
          (X86.codeAt (pl.atomAddr probeAtom.id) slice ∗ ctx ∗ probeSavedFrame rsp0 retAddr rb ∗
           X86.ptsTo (rsp0 - 104#64) .full chunk ∗
           X86.ptsToUninit ((rsp0 - 104#64) + BitVec.ofNat 64 chunk.length) (32 - chunk.length)))) ?_
      exact X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.pure_sepConj_intro_left hResPre (X86.Entails.refl _)))))))
    fun rb15f => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ ((∃ₛ newPtr : BitVec 64,
      X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
      X86.ptsToU64 (vecPtr + 8#64) .full newPtr ∗
      X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bsOld.length) ∗
      X86.ptsTo newPtr .full bsOld ∗
      X86.ptsToUninit (newPtr + BitVec.ofNat 64 bsOld.length) (newCap - bsOld.length) ∗ Q newPtr) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.Reaches.exists_left fun newPtr => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb15f.readReg64 .rsp = rsp0 - 104#64 ∧ SysvPreserved sysv6Cc (rb15a.writeReg64 .rsp (rsp0 - 104#64 - 8#64)) rb15f⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hPost15f => ?_
  have hRsp15f : rb15f.readReg64 .rsp = rsp0 - 104#64 := hPost15f.1
  have hRbp15f : rb15f.readReg64 .rbp = rsp0 - 8#64 := by
    have := hPost15f.2.2.2 (.gpr .rbp) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    simpa [x86LocEnv, readReg64_writeReg64_ite, hRbp15a] using this
  have hRbx15f : rb15f.readReg64 .rbx = vecPtr := by
    have := hPost15f.2.2.2 (.gpr .rbx) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    simpa [x86LocEnv, readReg64_writeReg64_ite, hRbx15a] using this
  have hR1415f : rb15f.readReg64 .r14 = BitVec.ofNat 64 chunk.length := by
    have := hPost15f.2.2.2 (.gpr .r14) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    simpa [x86LocEnv, readReg64_writeReg64_ite, hR1415a] using this
  have hDf15f : rb15f.rflags.df = false := hPost15f.2.2.1.trans hDf15a
  -- 0x15f: mov r15, [rbx+0x10] (4c 8b 7b 10)
  have h15f := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x15f)
    (disp := 0x10#64) (bs := [0x4c#8, 0x8b#8, 0x7b#8, 0x10#8]) (dst := .r15) (base := .rbx) (rb := rb15f)
    (q := .full) (v := BitVec.ofNat 64 bsOld.length) (hNoExt 0x15f (by decide)) (by decide) (by decide) (by decide)
  dsimp only at h15f; rw [hRbx15f] at h15f
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt (pl.atomAddr probeAtom.id) slice ∗ _)) ?_
  refine step_bind_c (hcode 0x15f 4 [0x4c#8, 0x8b#8, 0x7b#8, 0x10#8] (by decide) (by decide) (by decide)) h15f (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x163: jmp 0x5b (e9 f3 fe ff ff)
  have h163 := step_jmp_rel (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x163)
    (disp := 0xfffffffffffffef3#64) (bs := [0xe9#8, 0xf3#8, 0xfe#8, 0xff#8, 0xff#8])
    (rb := rb15f.writeReg64 .r15 (BitVec.ofNat 64 bsOld.length))
    (hNoExt 0x163 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (hcode 0x163 5 [0xe9#8, 0xf3#8, 0xfe#8, 0xff#8, 0xff#8] (by decide) (by decide) (by decide)) h163 (by sep_perm) ?_
  dsimp only [List.length_cons, List.length_nil]
  rw [bv64_add_add_const (pl.atomAddr probeAtom.id) (BitVec.ofNat 64 0x163) (BitVec.ofNat 64 5) 0xfffffffffffffef3#64 (BitVec.ofNat 64 0x5b) rfl]
  refine X86.Reaches.mono_pre (by sep_perm)
    (X86.Reaches.mono_post (probe_pack_ex (newPtr := newPtr) (Q := Q))
      (probe_cont5b (rb := rb) (rb5b := rb15f.writeReg64 .r15 (BitVec.ofNat 64 bsOld.length)) (Q := Q newPtr)
        hReal hNoExt hMemcpyDef hMemcpyGot hChunkLe hPos hNewLenLe hNewCapLt
        h104 hCapLe64 hCapCallee hRsp0 hDf hAlign104 hRsp104Ge8 (hMemcpy newPtr)
        (by rw [readReg64_writeReg64_of_ne _ (by decide), hRbx15f])
        (by rw [readReg64_writeReg64_of_ne _ (by decide), hRbp15f])
        (by rw [readReg64_writeReg64_of_ne _ (by decide), hRsp15f])
        (by rw [readReg64_writeReg64_of_ne _ (by decide), hR1415f])
        (by exact readReg64_writeReg64_self _ _ _)
        hDf15f))

private theorem probe_after_read {runCfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {slice : List (BitVec 8)} {retAddr rsp0 vecPtr oldPtr : BitVec 64}
    {cap oldCap newCap calleeStack : Nat} {bsOld chunk : List (BitVec 8)}
    {Q : BitVec 64 → X86.SepProp} {R1 : X86.SepProp}
    {rb rb30 : X86Regs}
    (hReal : codeAtomRealizesSlice probeAtom pl slice = true)
    (hLen : slice.length = probeAtom.bytes.length)
    (hNoExt : ∀ off < probeAtom.bytes.length,
      runCfg.prog.externAt? (pl.atomAddr probeAtom.id + BitVec.ofNat 64 off) = none)
    (hMemcpyDef : pl.isUndefWeakTarget (.sym "memcpy" false) = false)
    (hMemcpyGot : ctx ⊢ GotSlotFrozen pl (.sym "memcpy" false))
    (hOldLenLe : bsOld.length ≤ oldCap) (hOldCapLt : oldCap < 2 ^ 64)
    (hChunkLe : chunk.length ≤ 32)
    (hNewLenLe : bsOld.length + chunk.length ≤ newCap) (hNewCapLt : newCap < 2 ^ 64)
    (hNoReserveEq : chunk.length ≤ oldCap - bsOld.length → newCap = oldCap)
    (h104 : 104 ≤ cap) (hCapLe64 : cap ≤ 2 ^ 64) (hCapCallee : calleeStack + 112 ≤ cap)
    (hRsp0 : rb.readReg64 .rsp = rsp0) (hDf : rb.rflags.df = false)
    (hAlign104 : X86.rspAligned16 (rsp0 - 104#64)) (hRsp104Ge8 : 8 ≤ (rsp0 - 104#64).toNat)
    (hReserve : chunk.length > oldCap - bsOld.length →
      FnSpecAt runCfg
        (pl.atomAddr rINvNvMs2_NtCs8WDM7dFiV1N_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiaXzZB6mOEP_3stdAtom.id)
        ctx
        (doReserveVecU8FnSpec vecPtr oldCap oldPtr bsOld.length chunk.length newCap
          (X86.ptsTo oldPtr .full bsOld ∗
            X86.ptsToUninit (oldPtr + BitVec.ofNat 64 bsOld.length) (oldCap - bsOld.length) ∗ R1)
          (fun newPtr =>
            X86.ptsTo newPtr .full bsOld ∗
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 bsOld.length) (newCap - bsOld.length) ∗ Q newPtr)
          calleeStack))
    (hR1ToQ : chunk.length ≤ oldCap - bsOld.length → R1 ⊢ Q oldPtr)
    (hMemcpy : ∀ (newPtr : BitVec 64), chunk.length > 0 →
      FnSpecAt runCfg (pl.codeTargetBase (.sym "memcpy" false)) ctx
        (cMemcpyBytesFnSpec (newPtr + BitVec.ofNat 64 bsOld.length) (rsp0 - 104#64) chunk.length
          (X86.ptsTo (rsp0 - 104#64) .full chunk ∗
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 bsOld.length) (newCap - bsOld.length))
          (X86.ptsTo (rsp0 - 104#64) .full chunk ∗
            X86.ptsTo (newPtr + BitVec.ofNat 64 bsOld.length) .full chunk ∗
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 (bsOld.length + chunk.length))
              (newCap - (bsOld.length + chunk.length)))
          calleeStack))
    (hRsp30 : rb30.readReg64 .rsp = rsp0 - 104#64)
    (hRbp30 : rb30.readReg64 .rbp = rsp0 - 8#64)
    (hRbx30 : rb30.readReg64 .rbx = vecPtr)
    (hDf30 : rb30.rflags.df = false)
    (hRax30 : rb30.readReg64 .rax = BitVec.ofNat 64 chunk.length) :
    X86.Reaches runCfg (pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x30)
      (X86.codeAt (pl.atomAddr probeAtom.id) slice ∗ ctx ∗ X86.regsOwn rb30 ∗
       probeSavedFrame rsp0 retAddr rb ∗
       X86.ptsTo (rsp0 - 104#64) .full chunk ∗
       X86.ptsToUninit ((rsp0 - 104#64) + BitVec.ofNat 64 chunk.length) (32 - chunk.length) ∗
       X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
       X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗
       X86.ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
       X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bsOld.length) ∗
       X86.ptsTo oldPtr .full bsOld ∗
       X86.ptsToUninit (oldPtr + BitVec.ofNat 64 bsOld.length) (oldCap - bsOld.length) ∗ R1)
      (fun pc' =>
        X86.bupd (⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Ret2Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗
          X86.retSlot rsp0 retAddr ∗
          X86.stackBytes rsp0 cap ∗
          ∃ₛ newPtr : BitVec 64,
            ⌜readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 chunk.length)]⌝ ∗
            X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
            X86.ptsToU64 (vecPtr + 8#64) .full newPtr ∗
            X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bsOld.length + chunk.length)) ∗
            X86.ptsTo newPtr .full (bsOld ++ chunk) ∗
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 (bsOld.length + chunk.length))
              (newCap - (bsOld.length + chunk.length)) ∗ Q newPtr)) := by
  have hcode : ∀ (off n' : Nat) (sub : List (BitVec 8)),
      off + n' ≤ probeAtom.bytes.length →
      (probeAtom.bytes.drop off).take n' = sub →
      sliceHasNoReloc probeAtom.relocs off n' = true →
      X86.codeAt (pl.atomAddr probeAtom.id) slice ⊢
        X86.codeAt (pl.atomAddr probeAtom.id + BitVec.ofNat 64 off) sub := fun off n' sub hb heq hno =>
    codeAt_atom_noReloc_eq hReal hno hb heq
  -- 0x30: cmp rax, -1 (48 83 f8 ff)
  have h30 := step_cmp_reg64_imm (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x30)
    (imm := 0xffffffffffffffff#64) (bs := [0x48#8, 0x83#8, 0xf8#8, 0xff#8]) (r := .rax) (rb := rb30)
    (hNoExt 0x30 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (hcode 0x30 4 [0x48#8, 0x83#8, 0xf8#8, 0xff#8] (by decide) (by decide) (by decide)) h30 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x34: je 0x8a (74 54) -> not taken since chunk.length ≤ 32 ≠ 2^64-1
  have hNeNeg1 : BitVec.ofNat 64 chunk.length ≠ 0xffffffffffffffff#64 := by
    intro heq
    have ht := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
    have h2 : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
    omega
  have hcc34 : evalCond .e (computeSub .Q64 (rb30.readReg64 .rax) 0xffffffffffffffff#64 false rb30.rflags.df).2 = false := by
    rw [evalCond, computeSub_Q64_zf_false, hRax30]; simp [hNeNeg1]
  have h34 := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x34)
    (disp := 0x54#64) (bs := [0x74#8, 0x54#8]) (cc := .e) (taken := false)
    (rb := rb30.setRFlags (computeSub .Q64 (rb30.readReg64 .rax) 0xffffffffffffffff#64 false rb30.rflags.df).2)
    (hNoExt 0x34 (by decide)) (by decide) (by decide) (by decide) hcc34
  simp only [Bool.false_eq_true, ↓reduceIte] at h34
  refine step_bind_c (hcode 0x34 2 [0x74#8, 0x54#8] (by decide) (by decide) (by decide)) h34 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x36: mov r14, rax (49 89 c6)
  refine reaches_abstract_rb fun rb36 hrb36 => ?_
  have h36 := step_mov_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x36)
    (bs := [0x49#8, 0x89#8, 0xc6#8]) (dst := .r14) (src := .rax) (rb := rb36)
    (hNoExt 0x36 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (hcode 0x36 3 [0x49#8, 0x89#8, 0xc6#8] (by decide) (by decide) (by decide)) h36 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x39: cmp r14, 0x21 (49 83 fe 21)
  have h39 := step_cmp_reg64_imm (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x39)
    (imm := 0x21#64) (bs := [0x49#8, 0x83#8, 0xfe#8, 0x21#8]) (r := .r14)
    (rb := rb36.writeReg64 .r14 (rb36.readReg64 .rax))
    (hNoExt 0x39 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (hcode 0x39 4 [0x49#8, 0x83#8, 0xfe#8, 0x21#8] (by decide) (by decide) (by decide)) h39 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x3d: jae 0x12f (0f 83 ec 00 00 00) -> not taken since chunk.length < 33
  have hR1439 : (rb36.writeReg64 .r14 (rb36.readReg64 .rax)).readReg64 .r14 = BitVec.ofNat 64 chunk.length := by
    rw [readReg64_writeReg64_self, hrb36, readReg64_setRFlags, hRax30]
  have hcc3d : evalCond .ae
      (computeSub .Q64 ((rb36.writeReg64 .r14 (rb36.readReg64 .rax)).readReg64 .r14) 0x21#64 false
        (rb36.writeReg64 .r14 (rb36.readReg64 .rax)).rflags.df).2 = false := by
    rw [evalCond, computeSub_Q64_cf_false, hR1439]
    have hlt : (BitVec.ofNat 64 chunk.length).toNat < (0x21#64 : BitVec 64).toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; change chunk.length < 33; omega
    rw [decide_eq_true hlt]; rfl
  have h3d := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x3d)
    (disp := 0xec#64) (bs := [0x0f#8, 0x83#8, 0xec#8, 0x00#8, 0x00#8, 0x00#8]) (cc := .ae) (taken := false)
    (rb := (rb36.writeReg64 .r14 (rb36.readReg64 .rax)).setRFlags
      (computeSub .Q64 ((rb36.writeReg64 .r14 (rb36.readReg64 .rax)).readReg64 .r14) 0x21#64 false
        (rb36.writeReg64 .r14 (rb36.readReg64 .rax)).rflags.df).2)
    (hNoExt 0x3d (by decide)) (by decide) (by decide) (by decide) hcc3d
  simp only [Bool.false_eq_true, ↓reduceIte] at h3d
  refine step_bind_c (hcode 0x3d 6 [0x0f#8, 0x83#8, 0xec#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide)) h3d (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x43..0x50: load cap=[rbx], len=[rbx+0x10], sub rax, r15, cmp r14, rax, ja 0x146
  refine reaches_abstract_rb fun rb43 hrb43 => ?_
  have hRbx43 : rb43.readReg64 .rbx = vecPtr := by
    rw [hrb43]; simp [readReg64_setRFlags, readReg64_writeReg64_ite, hrb36, hRbx30]
  have hRbp43 : rb43.readReg64 .rbp = rsp0 - 8#64 := by
    rw [hrb43]; simp [readReg64_setRFlags, readReg64_writeReg64_ite, hrb36, hRbp30]
  have hRsp43 : rb43.readReg64 .rsp = rsp0 - 104#64 := by
    rw [hrb43]; simp [readReg64_setRFlags, readReg64_writeReg64_ite, hrb36, hRsp30]
  have hR1443 : rb43.readReg64 .r14 = BitVec.ofNat 64 chunk.length := by
    rw [hrb43, readReg64_setRFlags, hR1439]
  have hDf43 : rb43.rflags.df = false := by
    rw [hrb43]; change rb36.rflags.df = false; rw [hrb36]; exact hDf30
  -- 0x43: mov rax, [rbx] (48 8b 03)
  have h43 := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x43)
    (disp := 0#64) (bs := [0x48#8, 0x8b#8, 0x03#8]) (dst := .rax) (base := .rbx) (rb := rb43)
    (q := .full) (v := BitVec.ofNat 64 oldCap) (hNoExt 0x43 (by decide)) (by decide) (by decide) (by decide)
  dsimp only at h43; rw [hRbx43, BitVec.add_zero] at h43
  refine step_bind_c (hcode 0x43 3 [0x48#8, 0x8b#8, 0x03#8] (by decide) (by decide) (by decide)) h43 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x46: mov r15, [rbx+0x10] (4c 8b 7b 10)
  have h46 := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x46)
    (disp := 0x10#64) (bs := [0x4c#8, 0x8b#8, 0x7b#8, 0x10#8]) (dst := .r15) (base := .rbx)
    (rb := rb43.writeReg64 .rax (BitVec.ofNat 64 oldCap))
    (q := .full) (v := BitVec.ofNat 64 bsOld.length) (hNoExt 0x46 (by decide)) (by decide) (by decide) (by decide)
  dsimp only at h46; rw [readReg64_writeReg64_of_ne _ (by decide), hRbx43] at h46
  refine step_bind_c (hcode 0x46 4 [0x4c#8, 0x8b#8, 0x7b#8, 0x10#8] (by decide) (by decide) (by decide)) h46 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x4a: sub rax, r15 (4c 29 f8)
  have h4a := step_sub_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x4a)
    (bs := [0x4c#8, 0x29#8, 0xf8#8]) (dst := .rax) (src := .r15)
    (rb := (rb43.writeReg64 .rax (BitVec.ofNat 64 oldCap)).writeReg64 .r15 (BitVec.ofNat 64 bsOld.length))
    (hNoExt 0x4a (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (hcode 0x4a 3 [0x4c#8, 0x29#8, 0xf8#8] (by decide) (by decide) (by decide)) h4a (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb4d hrb4d => ?_
  have hRax4d : rb4d.readReg64 .rax = BitVec.ofNat 64 (oldCap - bsOld.length) := by
    rw [hrb4d]; simp [readReg64_setRFlags, readReg64_writeReg64_ite]
    exact bv64_sub_ofNat hOldLenLe hOldCapLt
  have hR144d : rb4d.readReg64 .r14 = BitVec.ofNat 64 chunk.length := by
    rw [hrb4d]; simp [readReg64_setRFlags, readReg64_writeReg64_ite, hR1443]
  have hR154d : rb4d.readReg64 .r15 = BitVec.ofNat 64 bsOld.length := by
    rw [hrb4d]; simp [readReg64_setRFlags, readReg64_writeReg64_ite]
  have hRbx4d : rb4d.readReg64 .rbx = vecPtr := by
    rw [hrb4d]; simp [readReg64_setRFlags, readReg64_writeReg64_ite, hRbx43]
  have hRbp4d : rb4d.readReg64 .rbp = rsp0 - 8#64 := by
    rw [hrb4d]; simp [readReg64_setRFlags, readReg64_writeReg64_ite, hRbp43]
  have hRsp4d : rb4d.readReg64 .rsp = rsp0 - 104#64 := by
    rw [hrb4d]; simp [readReg64_setRFlags, readReg64_writeReg64_ite, hRsp43]
  have hDf4d : rb4d.rflags.df = false := by
    rw [hrb4d]; exact hDf43
  -- 0x4d: cmp r14, rax (49 39 c6)
  have h4d := step_cmp_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x4d)
    (bs := [0x49#8, 0x39#8, 0xc6#8]) (r1 := .r14) (r2 := .rax) (rb := rb4d)
    (hNoExt 0x4d (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (hcode 0x4d 3 [0x49#8, 0x39#8, 0xc6#8] (by decide) (by decide) (by decide)) h4d (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- Branch on chunk.length ≤ oldCap - bsOld.length vs >
  by_cases hFits : chunk.length ≤ oldCap - bsOld.length
  · -- Fast path: ja 0x146 NOT taken -> 0x56
    have hCapEq := hNoReserveEq hFits; subst hCapEq
    have hcc50 : evalCond .a
        (computeSub .Q64 (rb4d.readReg64 .r14) (rb4d.readReg64 .rax) false rb4d.rflags.df).2 = false := by
      rw [evalCond, computeSub_Q64_cf_false, computeSub_Q64_zf_false, hR144d, hRax4d]
      by_cases heq : chunk.length = newCap - bsOld.length
      · simp [heq]
      · have hlt : (BitVec.ofNat 64 chunk.length).toNat < (BitVec.ofNat 64 (newCap - bsOld.length)).toNat := by
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        rw [decide_eq_true hlt]; rfl
    have h50 := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x50)
      (disp := 0xf0#64) (bs := [0x0f#8, 0x87#8, 0xf0#8, 0x00#8, 0x00#8, 0x00#8]) (cc := .a) (taken := false)
      (rb := rb4d.setRFlags (computeSub .Q64 (rb4d.readReg64 .r14) (rb4d.readReg64 .rax) false rb4d.rflags.df).2)
      (hNoExt 0x50 (by decide)) (by decide) (by decide) (by decide) hcc50
    simp only [Bool.false_eq_true, ↓reduceIte] at h50
    refine step_bind_c (hcode 0x50 6 [0x0f#8, 0x87#8, 0xf0#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide)) h50 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    refine reaches_abstract_rb fun rb56 hrb56 => ?_
    -- 0x56: test r14, r14 (4d 85 f6)
    have h56 := step_test_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x56)
      (bs := [0x4d#8, 0x85#8, 0xf6#8]) (r1 := .r14) (r2 := .r14) (rb := rb56)
      (hNoExt 0x56 (by decide)) (by decide) (by decide) (by decide)
    refine step_bind_exists_pure_c (hcode 0x56 3 [0x4d#8, 0x85#8, 0xf6#8] (by decide) (by decide) (by decide)) h56 (by sep_perm) fun rb59 hrb59 => ?_
    rw [bv64_add_ofNat]
    have hR1456 : rb56.readReg64 .r14 = BitVec.ofNat 64 chunk.length := by rw [hrb56, readReg64_setRFlags, hR144d]
    by_cases hZero : chunk.length = 0
    · -- EOF (chunk = []): je 0x6f TAKEN!
      have hChunkNil : chunk = [] := List.eq_nil_of_length_eq_zero hZero
      subst hChunkNil
      have hcc59 : evalCond .e rb59.rflags = true := by
        rw [evalCond, ← rflags_zf_of_agree_af hrb59]
        simp [X86Regs.setRFlags, computeLogicFlags, OpSize.bits, opSizeMask, hR1456]
      have h59 := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x59)
        (disp := 0x14#64) (bs := [0x74#8, 0x14#8]) (cc := .e) (taken := true) (rb := rb59)
        (hNoExt 0x59 (by decide)) (by decide) (by decide) (by decide) hcc59
      simp only [↓reduceIte] at h59
      refine step_bind_c (hcode 0x59 2 [0x74#8, 0x14#8] (by decide) (by decide) (by decide)) h59 (by sep_perm) ?_
      dsimp only [List.length_cons, List.length_nil]
      rw [bv64_add_add_const (pl.atomAddr probeAtom.id) (BitVec.ofNat 64 0x59) (BitVec.ofNat 64 2) 0x14#64 (BitVec.ofNat 64 0x6f) rfl]
      refine reaches_abstract_rb fun rb6f hrb6f => ?_
      have hR146f : rb6f.readReg64 .r14 = 0#64 := by
        rw [hrb6f, ← readReg64_of_agree0 hrb59, readReg64_setRFlags, hR1456]; rfl
      have hR156f : rb6f.readReg64 .r15 = BitVec.ofNat 64 bsOld.length := by
        rw [hrb6f, ← readReg64_of_agree0 hrb59, readReg64_setRFlags, hrb56, readReg64_setRFlags, hR154d]
      have hRbx6f : rb6f.readReg64 .rbx = vecPtr := by
        rw [hrb6f, ← readReg64_of_agree0 hrb59, readReg64_setRFlags, hrb56, readReg64_setRFlags, hRbx4d]
      have hRsp6f : rb6f.readReg64 .rsp = rsp0 - 104#64 := by
        rw [hrb6f, ← readReg64_of_agree0 hrb59, readReg64_setRFlags, hrb56, readReg64_setRFlags, hRsp4d]
      have hDf6f : rb6f.rflags.df = false := by
        rw [hrb6f, ← rflags_df_of_agree_af hrb59]; change rb56.rflags.df = false; rw [hrb56]; exact hDf4d
      -- 0x6f: add r15, r14 (adds 0)
      have h6f := step_add_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x6f)
        (bs := [0x4d#8, 0x01#8, 0xf7#8]) (dst := .r15) (src := .r14) (rb := rb6f)
        (hNoExt 0x6f (by decide)) (by decide) (by decide) (by decide)
      refine step_bind_c (hcode 0x6f 3 [0x4d#8, 0x01#8, 0xf7#8] (by decide) (by decide) (by decide)) h6f (by sep_perm) ?_
      rw [bv64_add_ofNat]
      refine reaches_abstract_rb fun rb72 hrb72 => ?_
      have hR1572 : rb72.readReg64 .r15 = BitVec.ofNat 64 bsOld.length := by
        rw [hrb72]; simp only [readReg64_setRFlags, readReg64_writeReg64_self, hR156f, hR146f, BitVec.add_zero]
      have h72 := step_mov_mem64_reg64_ptsTo (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x72)
        (disp := 0x10#64) (bs := [0x4c#8, 0x89#8, 0x7b#8, 0x10#8]) (base := .rbx) (src := .r15) (rb := rb72)
        (vOld := BitVec.ofNat 64 bsOld.length) (hNoExt 0x72 (by decide)) (by decide) (by decide) (by decide)
      dsimp only at h72
      rw [show rb72.readReg64 .rbx = vecPtr by rw [hrb72]; simp [readReg64_setRFlags, readReg64_writeReg64_ite, hRbx6f],
        hR1572] at h72
      refine step_bind_c (hcode 0x72 4 [0x4c#8, 0x89#8, 0x7b#8, 0x10#8] (by decide) (by decide) (by decide)) h72 (by sep_perm) ?_
      rw [bv64_add_ofNat]
      have hLoc56 : X86.ptsTo (rsp0 - 104#64) .full [] ∗
          X86.ptsToUninit ((rsp0 - 104#64) + BitVec.ofNat 64 0) 32 ∗
          X86.ptsToUninit (rsp0 - 72#64) 24 ⊢ X86.ptsToUninit (rsp0 - 104#64) 56 := by
        rw [BitVec.add_zero, X86.ptsTo_nil, X86.emp_sepConj,
          ← bv64_sub_add_sub rsp0 104#64 (BitVec.ofNat 64 32) 72#64 rfl]
        exact ptsToUninit_merge_exact (Nat.le_trans (by decide) le128_pow64)
      have hepi := probe_epilogue (runCfg := runCfg) (base := pl.atomAddr probeAtom.id)
        (retAddr := retAddr) (rsp0 := rsp0) (slice := slice) (cap := cap) (rb0 := rb) (rb := rb72)
        (rbx0 := rb.readReg64 .rbx) (rbp0 := rb.readReg64 .rbp) (r120 := rb.readReg64 .r12)
        (r130 := rb.readReg64 .r13) (r140 := rb.readReg64 .r14) (r150 := rb.readReg64 .r15)
        (n := 0)
        (Post := X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
          X86.ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
          X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bsOld.length + 0)) ∗
          X86.ptsTo oldPtr .full (bsOld ++ []) ∗
          X86.ptsToUninit (oldPtr + BitVec.ofNat 64 (bsOld.length + 0)) (newCap - (bsOld.length + 0)) ∗ Q oldPtr)
        hReal rfl hNoExt h104 hCapLe64 rfl rfl rfl rfl rfl rfl hRsp0
        (by rw [hrb72]; simp [readReg64_setRFlags, readReg64_writeReg64_ite, hRsp6f])
        (by rw [hrb72]; simp [readReg64_setRFlags, readReg64_writeReg64_ite, hR146f])
        hDf
        (by rw [hrb72]; exact hDf6f)
      refine X86.Reaches.mono_pre ?_
        (X86.Reaches.mono_post (probe_pack_ex (newPtr := oldPtr) (chunk := []) (Q := Q)) hepi)
      unfold probeSavedFrame
      simp only [Nat.add_zero, Nat.sub_zero, List.append_nil]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsTo (rsp0 - 104#64) .full [] ∗
          X86.ptsToUninit ((rsp0 - 104#64) + BitVec.ofNat 64 0) 32 ∗
          X86.ptsToUninit (rsp0 - 72#64) 24) ∗
          R1 ∗
          (X86.codeAt (pl.atomAddr probeAtom.id) slice ∗ X86.regsOwn rb72 ∗
           X86.ptsToU64 (rsp0 - 8#64) .full (rb.readReg64 .rbp) ∗
           X86.ptsToU64 (rsp0 - 16#64) .full (rb.readReg64 .r15) ∗
           X86.ptsToU64 (rsp0 - 24#64) .full (rb.readReg64 .r14) ∗
           X86.ptsToU64 (rsp0 - 32#64) .full (rb.readReg64 .r13) ∗
           X86.ptsToU64 (rsp0 - 40#64) .full (rb.readReg64 .r12) ∗
           X86.ptsToU64 (rsp0 - 48#64) .full (rb.readReg64 .rbx) ∗
           X86.ptsToU64 rsp0 .full retAddr ∗
           X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
           X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
           X86.ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
           X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bsOld.length) ∗
           X86.ptsTo oldPtr .full bsOld ∗
           X86.ptsToUninit (oldPtr + BitVec.ofNat 64 bsOld.length) (newCap - bsOld.length)) ∗ ctx)) ?_
      exact X86.Entails.trans (X86.sepConj_mono hLoc56 (X86.sepConj_mono (hR1ToQ hFits) (X86.sepConj_elim_left _ _))) (by sep_perm)
    · -- Non-empty chunk fits without reserve: je 0x6f NOT taken -> 0x5b
      have hPos : chunk.length > 0 := Nat.pos_of_ne_zero hZero
      have hcc59 : evalCond .e rb59.rflags = false := by
        rw [evalCond, ← rflags_zf_of_agree_af hrb59]
        have hne0 : BitVec.ofNat 64 chunk.length ≠ 0#64 := fun h => hZero ((bv64_ofNat_eq_iff (by omega) (by decide)).mp h)
        have hmask : BitVec.ofNat 64 chunk.length &&& opSizeMask .Q64 = BitVec.ofNat 64 chunk.length :=
          bv64_and_mask64_st _
        simp [X86Regs.setRFlags, computeLogicFlags, OpSize.bits, hR1456, BitVec.and_self, hmask, beq_false_of_ne hne0]
      have h59 := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x59)
        (disp := 0x14#64) (bs := [0x74#8, 0x14#8]) (cc := .e) (taken := false) (rb := rb59)
        (hNoExt 0x59 (by decide)) (by decide) (by decide) (by decide) hcc59
      simp only [Bool.false_eq_true, ↓reduceIte] at h59
      refine step_bind_c (hcode 0x59 2 [0x74#8, 0x14#8] (by decide) (by decide) (by decide)) h59 (by sep_perm) ?_
      rw [bv64_add_ofNat]
      refine X86.Reaches.mono_pre ?_
        (X86.Reaches.mono_post (probe_pack_ex (newPtr := oldPtr) (Q := Q))
          (probe_cont5b (rb := rb) (rb5b := rb59) (Q := Q oldPtr)
            hReal hNoExt hMemcpyDef hMemcpyGot hChunkLe hPos hNewLenLe hNewCapLt
            h104 hCapLe64 hCapCallee hRsp0 hDf hAlign104 hRsp104Ge8 (hMemcpy oldPtr hPos)
            (by rw [← readReg64_of_agree0 hrb59, readReg64_setRFlags, hrb56, readReg64_setRFlags, hRbx4d])
            (by rw [← readReg64_of_agree0 hrb59, readReg64_setRFlags, hrb56, readReg64_setRFlags, hRbp4d])
            (by rw [← readReg64_of_agree0 hrb59, readReg64_setRFlags, hrb56, readReg64_setRFlags, hRsp4d])
            (by rw [← readReg64_of_agree0 hrb59, readReg64_setRFlags, hR1456])
            (by rw [← readReg64_of_agree0 hrb59, readReg64_setRFlags, hrb56, readReg64_setRFlags, hR154d])
            (by rw [← rflags_df_of_agree_af hrb59]; change rb56.rflags.df = false; rw [hrb56]; exact hDf4d)))
      refine X86.Entails.trans (by sep_perm : _ ⊢ (R1 ∗ _)) ?_
      exact X86.Entails.trans (X86.sepConj_mono_left _ (hR1ToQ hFits)) (by sep_perm)
  · -- Slow path: chunk.length > oldCap - bsOld.length -> ja 0x146 TAKEN!
    have hGt : chunk.length > oldCap - bsOld.length := Nat.gt_of_not_le hFits
    have hPos : chunk.length > 0 := by omega
    have hcc50 : evalCond .a
        (computeSub .Q64 (rb4d.readReg64 .r14) (rb4d.readReg64 .rax) false rb4d.rflags.df).2 = true := by
      rw [evalCond, computeSub_Q64_cf_false, computeSub_Q64_zf_false, hR144d, hRax4d]
      have hnotlt : ¬ (BitVec.ofNat 64 chunk.length).toNat < (BitVec.ofNat 64 (oldCap - bsOld.length)).toNat := by
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hne : BitVec.ofNat 64 chunk.length ≠ BitVec.ofNat 64 (oldCap - bsOld.length) := fun h => by
        have := (bv64_ofNat_eq_iff (by omega) (by omega)).mp h; omega
      rw [decide_eq_false hnotlt, decide_eq_false hne]; rfl
    have h50 := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x50)
      (disp := 0xf0#64) (bs := [0x0f#8, 0x87#8, 0xf0#8, 0x00#8, 0x00#8, 0x00#8]) (cc := .a) (taken := true)
      (rb := rb4d.setRFlags (computeSub .Q64 (rb4d.readReg64 .r14) (rb4d.readReg64 .rax) false rb4d.rflags.df).2)
      (hNoExt 0x50 (by decide)) (by decide) (by decide) (by decide) hcc50
    simp only [↓reduceIte] at h50
    refine step_bind_c (hcode 0x50 6 [0x0f#8, 0x87#8, 0xf0#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide)) h50 (by sep_perm) ?_
    dsimp only [List.length_cons, List.length_nil]
    rw [bv64_add_add_const (pl.atomAddr probeAtom.id) (BitVec.ofNat 64 0x50) (BitVec.ofNat 64 6) 0xf0#64 (BitVec.ofNat 64 0x146) rfl]
    refine reaches_abstract_rb fun rb146 hrb146 => ?_
    refine X86.Reaches.mono_pre (by sep_perm) (probe_slow_146 (retAddr := retAddr) (rb := rb) (rb146 := rb146) (Q := Q) (R1 := R1)
      hReal hLen hNoExt hMemcpyDef hMemcpyGot hChunkLe hPos hNewLenLe hNewCapLt
      h104 hCapLe64 hCapCallee hRsp0 hDf hAlign104 hRsp104Ge8 (hReserve hGt) (fun newPtr => hMemcpy newPtr hPos)
      (by rw [hrb146, readReg64_setRFlags, hRsp4d])
      (by rw [hrb146, readReg64_setRFlags, hRbp4d])
      (by rw [hrb146, readReg64_setRFlags, hRbx4d])
      (by rw [hrb146, readReg64_setRFlags, hR144d])
      (by rw [hrb146, readReg64_setRFlags, hR154d])
      (by rw [hrb146]; exact hDf4d))

private theorem probe_codeAt_28 {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hReal : codeAtomRealizesSlice probeAtom pl slice = true) :
    X86.codeAt (pl.atomAddr probeAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x28) [0x31#8, 0xff#8] :=
  codeAt_atom_pre_got_eq_upto (off := 0x28) (len := 2) (r := probeRelocRead) (a2 := 0x15#8) hReal
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [probe_relocs_sorted]; exact probe_relocs_pairwise)
    (by rw [probe_relocs_sorted]; exact fun r' hr' _ => probe_relocs_noTlsAll r' hr')
    (by rw [probe_relocs_sorted]; exact fun r' hr' hle => probe_relocs_gap3 r' hr' (by change r'.offset ≤ 0x2c at hle; omega))
    (by rw [probe_relocs_sorted]; exact fun r1 h1 r2 h2 hlt hle => probe_relocs_got_gap3 r1 h1 r2 h2 hlt (by change r2.offset ≤ 0x2c at hle; omega))
    (by rw [probe_relocs_sorted]; exact probe_rRead_mem)
    (by decide) (Or.inl rfl) (by decide) (by decide)

private theorem probe_mid_2a {runCfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {slice : List (BitVec 8)} {retAddr rsp0 vecPtr oldPtr : BitVec 64}
    {cap oldCap newCap calleeStack : Nat} {bsOld chunk : List (BitVec 8)}
    {P : X86.SepProp} {Q : BitVec 64 → X86.SepProp} {R1 : X86.SepProp}
    {rb rb2a : X86Regs}
    (hReal : codeAtomRealizesSlice probeAtom pl slice = true)
    (hLen : slice.length = probeAtom.bytes.length)
    (hNoExt : ∀ off < probeAtom.bytes.length,
      runCfg.prog.externAt? (pl.atomAddr probeAtom.id + BitVec.ofNat 64 off) = none)
    (hReadDef : pl.isUndefWeakTarget (.sym "read" false) = false)
    (hReadGot : ctx ⊢ GotSlotFrozen pl (.sym "read" false))
    (hMemcpyDef : pl.isUndefWeakTarget (.sym "memcpy" false) = false)
    (hMemcpyGot : ctx ⊢ GotSlotFrozen pl (.sym "memcpy" false))
    (hOldLenLe : bsOld.length ≤ oldCap) (hOldCapLt : oldCap < 2 ^ 64)
    (hChunkLe : chunk.length ≤ 32)
    (hNewLenLe : bsOld.length + chunk.length ≤ newCap) (hNewCapLt : newCap < 2 ^ 64)
    (hNoReserveEq : chunk.length ≤ oldCap - bsOld.length → newCap = oldCap)
    (h104 : 104 ≤ cap) (hCapLe64 : cap ≤ 2 ^ 64) (hCapCallee : calleeStack + 112 ≤ cap)
    (hRsp0 : rb.readReg64 .rsp = rsp0) (hDf : rb.rflags.df = false)
    (hAlign104 : X86.rspAligned16 (rsp0 - 104#64)) (hRsp104Ge8 : 8 ≤ (rsp0 - 104#64).toNat)
    (hRead : ∀ (bufPtr : BitVec 64),
      FnSpecAt runCfg (pl.codeTargetBase (.sym "read" false)) ctx
        (cReadFd0FnSpec bufPtr 32 chunk.length
          (X86.ptsToU128 bufPtr .full 0#128 ∗ X86.ptsToU128 (bufPtr + 16#64) .full 0#128 ∗ P)
          (X86.ptsTo bufPtr .full chunk ∗
            X86.ptsToUninit (bufPtr + BitVec.ofNat 64 chunk.length) (32 - chunk.length) ∗ R1)
          calleeStack))
    (hReserve : chunk.length > oldCap - bsOld.length →
      FnSpecAt runCfg
        (pl.atomAddr rINvNvMs2_NtCs8WDM7dFiV1N_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiaXzZB6mOEP_3stdAtom.id)
        ctx
        (doReserveVecU8FnSpec vecPtr oldCap oldPtr bsOld.length chunk.length newCap
          (X86.ptsTo oldPtr .full bsOld ∗
            X86.ptsToUninit (oldPtr + BitVec.ofNat 64 bsOld.length) (oldCap - bsOld.length) ∗ R1)
          (fun newPtr =>
            X86.ptsTo newPtr .full bsOld ∗
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 bsOld.length) (newCap - bsOld.length) ∗ Q newPtr)
          calleeStack))
    (hR1ToQ : chunk.length ≤ oldCap - bsOld.length → R1 ⊢ Q oldPtr)
    (hMemcpy : ∀ (newPtr : BitVec 64), chunk.length > 0 →
      FnSpecAt runCfg (pl.codeTargetBase (.sym "memcpy" false)) ctx
        (cMemcpyBytesFnSpec (newPtr + BitVec.ofNat 64 bsOld.length) (rsp0 - 104#64) chunk.length
          (X86.ptsTo (rsp0 - 104#64) .full chunk ∗
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 bsOld.length) (newCap - bsOld.length))
          (X86.ptsTo (rsp0 - 104#64) .full chunk ∗
            X86.ptsTo (newPtr + BitVec.ofNat 64 bsOld.length) .full chunk ∗
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 (bsOld.length + chunk.length))
              (newCap - (bsOld.length + chunk.length)))
          calleeStack))
    (hRsp2a : rb2a.readReg64 .rsp = rsp0 - 104#64)
    (hRbp2a : rb2a.readReg64 .rbp = rsp0 - 8#64)
    (hRbx2a : rb2a.readReg64 .rbx = vecPtr)
    (hRdi2a : rb2a.readReg64 .rdi = 0#64)
    (hRsi2a : rb2a.readReg64 .rsi = rsp0 - 104#64)
    (hRdx2a : rb2a.readReg64 .rdx = BitVec.ofNat 64 32)
    (hDf2a : rb2a.rflags.df = false) :
    X86.Reaches runCfg (pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x2a)
      (X86.codeAt (pl.atomAddr probeAtom.id) slice ∗ ctx ∗ X86.regsOwn rb2a ∗
       probeSavedFrame rsp0 retAddr rb ∗
       X86.ptsToU128 (rsp0 - 104#64) .full 0#128 ∗
       X86.ptsToU128 (rsp0 - 88#64) .full 0#128 ∗
       X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
       X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗
       X86.ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
       X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bsOld.length) ∗
       X86.ptsTo oldPtr .full bsOld ∗
       X86.ptsToUninit (oldPtr + BitVec.ofNat 64 bsOld.length) (oldCap - bsOld.length) ∗ P)
      (fun pc' =>
        X86.bupd (⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Ret2Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗
          X86.retSlot rsp0 retAddr ∗
          X86.stackBytes rsp0 cap ∗
          ∃ₛ newPtr : BitVec 64,
            ⌜readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 chunk.length)]⌝ ∗
            X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
            X86.ptsToU64 (vecPtr + 8#64) .full newPtr ∗
            X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bsOld.length + chunk.length)) ∗
            X86.ptsTo newPtr .full (bsOld ++ chunk) ∗
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 (bsOld.length + chunk.length))
              (newCap - (bsOld.length + chunk.length)) ∗ Q newPtr)) := by
  -- 0x2a: call [rip+got(read)]
  have hReadCall := step_got6_call_atom (runCfg := runCfg) (atom := probeAtom) (pl := pl) (slice := slice)
    (off := 0x2a) (r := probeRelocRead) (ctx := ctx)
    (fnSpec := cReadFd0FnSpec (rsp0 - 104#64) 32 chunk.length
      (X86.ptsToU128 (rsp0 - 104#64) .full 0#128 ∗ X86.ptsToU128 (rsp0 - 88#64) .full 0#128 ∗ P)
      (X86.ptsTo (rsp0 - 104#64) .full chunk ∗
        X86.ptsToUninit ((rsp0 - 104#64) + BitVec.ofNat 64 chunk.length) (32 - chunk.length) ∗ R1)
      calleeStack)
    (rb := rb2a) (cap := cap - 104)
    hReal probe_relocs_sorted probe_relocs_pairwise probe_relocs_noTlsAll probe_relocs_gap2
    probe_relocs_got_gap probe_relocs_got_start
    probe_rRead_mem rfl rfl rfl
    hReadDef hReadGot probe_bound_2a probe_op_2a
    (hNoExt 0x2a (by decide)) (hNoExt 0x2f (by decide))
    (by simp [cReadFd0FnSpec, sysv6Cc, mkX86Cc]) (by rw [hRsp2a]; exact hAlign104) (by rw [hRsp2a]; exact hRsp104Ge8)
    hDf2a (by dsimp only [cReadFd0FnSpec]; omega)
    (by
      change FnSpecAt runCfg (pl.codeTargetBase (.sym "read" false)) ctx _
      simpa [bv64_sub_add_sub rsp0 104#64 16#64 88#64 rfl] using hRead (rsp0 - 104#64))
  rw [hRsp2a] at hReadCall
  dsimp only [cReadFd0FnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hReadCall
  rw [Helpers.readCallConvArgs_sysv6] at hReadCall
  simp only [X86.emp_sepConj] at hReadCall
  have hReadPre : rb2a.readReg64 .rdi = 0#64 ∧ rb2a.readReg64 .rsi = rsp0 - 104#64 ∧
      rb2a.readReg64 .rdx = BitVec.ofNat 64 32 := ⟨hRdi2a, hRsi2a, hRdx2a⟩
  refine step_call_bind_frame hReadCall
    (by
      have hdupCode := X86.Entails.of_eq (X86.pers_dup (X86.codeAt (pl.atomAddr probeAtom.id) slice))
      have hdupCtx := X86.Entails.of_eq (X86.pers_dup ctx)
      refine X86.Entails.trans (X86.sepConj_mono_left _ hdupCode) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ (ctx ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hdupCtx) ?_
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.codeAt (pl.atomAddr probeAtom.id) slice ∗ ctx ∗ X86.regsOwn rb2a ∗
          X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
          (X86.ptsToU128 (rsp0 - 104#64) .full 0#128 ∗ X86.ptsToU128 (rsp0 - 88#64) .full 0#128 ∗ P)) ∗
          (X86.codeAt (pl.atomAddr probeAtom.id) slice ∗ ctx ∗ probeSavedFrame rsp0 retAddr rb ∗
           X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗
           X86.ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
           X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bsOld.length) ∗
           X86.ptsTo oldPtr .full bsOld ∗
           X86.ptsToUninit (oldPtr + BitVec.ofNat 64 bsOld.length) (oldCap - bsOld.length)))) ?_
      exact X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.pure_sepConj_intro_left hReadPre (X86.Entails.refl _)))))))
    fun rb30 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb30.readReg64 .rsp = rsp0 - 104#64 ∧ SysvPreserved sysv6Cc (rb2a.writeReg64 .rsp (rsp0 - 104#64 - 8#64)) rb30⌝ ∗
      ⌜readCallConvRets sysv6Cc rb30 = [.int .w64 (BitVec.ofNat 64 chunk.length)]⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hPost30 => ?_
  refine X86.reaches_pure_elim fun hRet30 => ?_
  have hRsp30 : rb30.readReg64 .rsp = rsp0 - 104#64 := hPost30.1
  have hRbp30 : rb30.readReg64 .rbp = rsp0 - 8#64 := by
    have := hPost30.2.2.2 (.gpr .rbp) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    simpa [x86LocEnv, readReg64_writeReg64_ite, hRbp2a] using this
  have hRbx30 : rb30.readReg64 .rbx = vecPtr := by
    have := hPost30.2.2.2 (.gpr .rbx) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    simpa [x86LocEnv, readReg64_writeReg64_ite, hRbx2a] using this
  have hDf30 : rb30.rflags.df = false := hPost30.2.2.1.trans hDf2a
  have hRax30 : rb30.readReg64 .rax = BitVec.ofNat 64 chunk.length := by
    rw [Helpers.readCallConvRets_sysv6] at hRet30; injection hRet30 with h1 _; injection h1
  refine X86.Reaches.mono_pre (by sep_perm)
    (probe_after_read (runCfg := runCfg) (pl := pl) (ctx := ctx) (slice := slice)
      (retAddr := retAddr) (rsp0 := rsp0) (vecPtr := vecPtr) (oldPtr := oldPtr)
      (cap := cap) (oldCap := oldCap) (newCap := newCap) (calleeStack := calleeStack)
      (bsOld := bsOld) (chunk := chunk) (Q := Q) (R1 := R1) (rb := rb) (rb30 := rb30)
      hReal hLen hNoExt hMemcpyDef hMemcpyGot hOldLenLe hOldCapLt hChunkLe hNewLenLe hNewCapLt
      hNoReserveEq h104 hCapLe64 hCapCallee hRsp0 hDf hAlign104 hRsp104Ge8
      hReserve hR1ToQ hMemcpy hRsp30 hRbp30 hRbx30 hDf30 hRax30)

private theorem dec_xorps_xmm0 :
    X86.decode [0x0f#8, 0x57#8, 0xc0#8] = some (.sseBitwise .xorps .xmm0 (.xmm .xmm0), 3) := by decide
private theorem dec_movaps_b0 :
    X86.decode [0x0f#8, 0x29#8, 0x45#8, 0xb0#8] =
      some (.sseMove128 .movaps (.mem (baseDispAddr .rbp (-0x50#64))) (.xmm .xmm0), 4) := by decide
private theorem dec_movaps_a0 :
    X86.decode [0x0f#8, 0x29#8, 0x45#8, 0xa0#8] =
      some (.sseMove128 .movaps (.mem (baseDispAddr .rbp (-0x60#64))) (.xmm .xmm0), 4) := by decide
private theorem dec_lea_rsi_a0 :
    X86.decode [0x48#8, 0x8d#8, 0x75#8, 0xa0#8] =
      some (.lea .Q64 .rsi (baseDispAddr .rbp (-0x60#64)), 4) := by decide
private theorem dec_mov_edx_20 :
    X86.decode [0xba#8, 0x20#8, 0x00#8, 0x00#8, 0x00#8] =
      some (.mov .D32 (.reg .rdx) (.imm 0x20#64), 5) := by decide
private theorem dec_xor_edi :
    X86.decode [0x31#8, 0xff#8] = some (.alu .xor .D32 (.reg .rdi) (.reg .rdi), 2) := by decide

private theorem probeAtom_bytes_len : probeAtom.bytes.length = 386 := by decide

private theorem probe_code_11 {pl : LinkPlacement} {slice : List (BitVec 8)}
    (h : codeAtomRealizesSlice probeAtom pl slice = true) :
    X86.codeAt (pl.atomAddr probeAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x11) [0x48#8, 0x89#8, 0xfb#8] :=
  codeAt_atom_noReloc_eq (off := 0x11) (len := 3) h (by decide) (by decide) (by decide)
private theorem probe_code_14 {pl : LinkPlacement} {slice : List (BitVec 8)}
    (h : codeAtomRealizesSlice probeAtom pl slice = true) :
    X86.codeAt (pl.atomAddr probeAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x14) [0x0f#8, 0x57#8, 0xc0#8] :=
  codeAt_atom_noReloc_eq (off := 0x14) (len := 3) h (by decide) (by decide) (by decide)
private theorem probe_code_17 {pl : LinkPlacement} {slice : List (BitVec 8)}
    (h : codeAtomRealizesSlice probeAtom pl slice = true) :
    X86.codeAt (pl.atomAddr probeAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x17) [0x0f#8, 0x29#8, 0x45#8, 0xb0#8] :=
  codeAt_atom_noReloc_eq (off := 0x17) (len := 4) h (by decide) (by decide) (by decide)
private theorem probe_code_1b {pl : LinkPlacement} {slice : List (BitVec 8)}
    (h : codeAtomRealizesSlice probeAtom pl slice = true) :
    X86.codeAt (pl.atomAddr probeAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x1b) [0x0f#8, 0x29#8, 0x45#8, 0xa0#8] :=
  codeAt_atom_noReloc_eq (off := 0x1b) (len := 4) h (by decide) (by decide) (by decide)
private theorem probe_code_1f {pl : LinkPlacement} {slice : List (BitVec 8)}
    (h : codeAtomRealizesSlice probeAtom pl slice = true) :
    X86.codeAt (pl.atomAddr probeAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x1f) [0x48#8, 0x8d#8, 0x75#8, 0xa0#8] :=
  codeAt_atom_noReloc_eq (off := 0x1f) (len := 4) h (by decide) (by decide) (by decide)
private theorem probe_code_23 {pl : LinkPlacement} {slice : List (BitVec 8)}
    (h : codeAtomRealizesSlice probeAtom pl slice = true) :
    X86.codeAt (pl.atomAddr probeAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x23) [0xba#8, 0x20#8, 0x00#8, 0x00#8, 0x00#8] :=
  codeAt_atom_noReloc_eq (off := 0x23) (len := 5) h (by decide) (by decide) (by decide)

private theorem probe_mid_1f {runCfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {slice : List (BitVec 8)} {retAddr rsp0 vecPtr oldPtr : BitVec 64}
    {cap oldCap newCap calleeStack : Nat} {bsOld chunk : List (BitVec 8)}
    {P : X86.SepProp} {Q : BitVec 64 → X86.SepProp} {R1 : X86.SepProp}
    {rb rb17 : X86Regs}
    (hReal : codeAtomRealizesSlice probeAtom pl slice = true)
    (hLen : slice.length = probeAtom.bytes.length)
    (hNoExt : ∀ off < probeAtom.bytes.length,
      runCfg.prog.externAt? (pl.atomAddr probeAtom.id + BitVec.ofNat 64 off) = none)
    (hReadDef : pl.isUndefWeakTarget (.sym "read" false) = false)
    (hReadGot : ctx ⊢ GotSlotFrozen pl (.sym "read" false))
    (hMemcpyDef : pl.isUndefWeakTarget (.sym "memcpy" false) = false)
    (hMemcpyGot : ctx ⊢ GotSlotFrozen pl (.sym "memcpy" false))
    (hOldLenLe : bsOld.length ≤ oldCap) (hOldCapLt : oldCap < 2 ^ 64)
    (hChunkLe : chunk.length ≤ 32)
    (hNewLenLe : bsOld.length + chunk.length ≤ newCap) (hNewCapLt : newCap < 2 ^ 64)
    (hNoReserveEq : chunk.length ≤ oldCap - bsOld.length → newCap = oldCap)
    (h104 : 104 ≤ cap) (hCapLe64 : cap ≤ 2 ^ 64) (hCapCallee : calleeStack + 112 ≤ cap)
    (hRsp0 : rb.readReg64 .rsp = rsp0) (hDf : rb.rflags.df = false)
    (hAlign104 : X86.rspAligned16 (rsp0 - 104#64)) (hRsp104Ge8 : 8 ≤ (rsp0 - 104#64).toNat)
    (hRead : ∀ (bufPtr : BitVec 64),
      FnSpecAt runCfg (pl.codeTargetBase (.sym "read" false)) ctx
        (cReadFd0FnSpec bufPtr 32 chunk.length
          (X86.ptsToU128 bufPtr .full 0#128 ∗ X86.ptsToU128 (bufPtr + 16#64) .full 0#128 ∗ P)
          (X86.ptsTo bufPtr .full chunk ∗
            X86.ptsToUninit (bufPtr + BitVec.ofNat 64 chunk.length) (32 - chunk.length) ∗ R1)
          calleeStack))
    (hReserve : chunk.length > oldCap - bsOld.length →
      FnSpecAt runCfg
        (pl.atomAddr rINvNvMs2_NtCs8WDM7dFiV1N_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiaXzZB6mOEP_3stdAtom.id)
        ctx
        (doReserveVecU8FnSpec vecPtr oldCap oldPtr bsOld.length chunk.length newCap
          (X86.ptsTo oldPtr .full bsOld ∗
            X86.ptsToUninit (oldPtr + BitVec.ofNat 64 bsOld.length) (oldCap - bsOld.length) ∗ R1)
          (fun newPtr =>
            X86.ptsTo newPtr .full bsOld ∗
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 bsOld.length) (newCap - bsOld.length) ∗ Q newPtr)
          calleeStack))
    (hR1ToQ : chunk.length ≤ oldCap - bsOld.length → R1 ⊢ Q oldPtr)
    (hMemcpy : ∀ (newPtr : BitVec 64), chunk.length > 0 →
      FnSpecAt runCfg (pl.codeTargetBase (.sym "memcpy" false)) ctx
        (cMemcpyBytesFnSpec (newPtr + BitVec.ofNat 64 bsOld.length) (rsp0 - 104#64) chunk.length
          (X86.ptsTo (rsp0 - 104#64) .full chunk ∗
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 bsOld.length) (newCap - bsOld.length))
          (X86.ptsTo (rsp0 - 104#64) .full chunk ∗
            X86.ptsTo (newPtr + BitVec.ofNat 64 bsOld.length) .full chunk ∗
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 (bsOld.length + chunk.length))
              (newCap - (bsOld.length + chunk.length)))
          calleeStack))
    (hRsp17 : rb17.readReg64 .rsp = rsp0 - 104#64)
    (hRbp17 : rb17.readReg64 .rbp = rsp0 - 8#64)
    (hRbx17 : rb17.readReg64 .rbx = vecPtr)
    (hDf17 : rb17.rflags.df = false) :
    X86.Reaches runCfg (pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x1f)
      (X86.codeAt (pl.atomAddr probeAtom.id) slice ∗ ctx ∗ X86.regsOwn rb17 ∗
       probeSavedFrame rsp0 retAddr rb ∗
       X86.ptsToU128 (rsp0 - 104#64) .full 0#128 ∗
       X86.ptsToU128 (rsp0 - 88#64) .full 0#128 ∗
       X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
       X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗
       X86.ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
       X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bsOld.length) ∗
       X86.ptsTo oldPtr .full bsOld ∗
       X86.ptsToUninit (oldPtr + BitVec.ofNat 64 bsOld.length) (oldCap - bsOld.length) ∗ P)
      (fun pc' =>
        X86.bupd (⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Ret2Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗
          X86.retSlot rsp0 retAddr ∗
          X86.stackBytes rsp0 cap ∗
          ∃ₛ newPtr : BitVec 64,
            ⌜readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 chunk.length)]⌝ ∗
            X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
            X86.ptsToU64 (vecPtr + 8#64) .full newPtr ∗
            X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bsOld.length + chunk.length)) ∗
            X86.ptsTo newPtr .full (bsOld ++ chunk) ∗
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 (bsOld.length + chunk.length))
              (newCap - (bsOld.length + chunk.length)) ∗ Q newPtr)) := by
  have hNoExt' : ∀ off < 386, runCfg.prog.externAt? (pl.atomAddr probeAtom.id + BitVec.ofNat 64 off) = none :=
    fun off hlt => hNoExt off (by rw [probeAtom_bytes_len]; exact hlt)
  -- 0x1f: lea rsi, [rbp-0x60] (48 8d 75 a0)
  have h1f := step_lea_baseDisp (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x1f)
    (disp := -0x60#64) (bs := [0x48#8, 0x8d#8, 0x75#8, 0xa0#8]) (dst := .rsi) (base := .rbp) (rb := rb17)
    (hNoExt' 0x1f (by decide)) (by decide) (by decide) dec_lea_rsi_a0
  refine step_bind_c (probe_code_1f hReal) h1f (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x23: mov edx, 0x20 (ba 20 00 00 00)
  have h23 := step_mov_reg32_imm (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x23)
    (imm := 0x20#64) (bs := [0xba#8, 0x20#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rdx)
    (rb := rb17.writeReg64 .rsi (rb17.readReg64 .rbp + (-0x60#64)))
    (hNoExt' 0x23 (by decide)) (by decide) (by decide) dec_mov_edx_20
  refine step_bind_c (probe_code_23 hReal) h23 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x28: xor edi, edi (31 ff)
  have h28 := step_xor_reg32_self (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x28)
    (bs := [0x31#8, 0xff#8]) (r := .rdi)
    (rb := (rb17.writeReg64 .rsi (rb17.readReg64 .rbp + (-0x60#64))).writeReg64 .rdx
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0x20#64)))
    (hNoExt' 0x28 (by decide)) (by decide) (by decide) dec_xor_edi
  refine step_bind_exists_pure_c (probe_codeAt_28 hReal) h28 (by sep_perm) fun rb2a hrb2a => ?_
  rw [bv64_add_ofNat]
  have hRsp2a : rb2a.readReg64 .rsp = rsp0 - 104#64 := by
    rw [← readReg64_of_agree0 hrb2a, readReg64_setRFlags,
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), hRsp17]
  have hRbp2a : rb2a.readReg64 .rbp = rsp0 - 8#64 := by
    rw [← readReg64_of_agree0 hrb2a, readReg64_setRFlags,
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), hRbp17]
  have hRbx2a : rb2a.readReg64 .rbx = vecPtr := by
    rw [← readReg64_of_agree0 hrb2a, readReg64_setRFlags,
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), hRbx17]
  have hDf2a : rb2a.rflags.df = false := by
    rw [← rflags_df_of_agree_af hrb2a, rflags_setRFlags, computeLogicFlags_df,
      rflags_writeReg64, rflags_writeReg64]
    exact hDf17
  have hRdi2a : rb2a.readReg64 .rdi = 0#64 := by
    rw [← readReg64_of_agree0 hrb2a, readReg64_setRFlags, readReg64_writeReg64_self]
  have hRsi2a : rb2a.readReg64 .rsi = rsp0 - 104#64 := by
    rw [← readReg64_of_agree0 hrb2a, readReg64_setRFlags,
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_self, hRbp17]
    exact bv64_sub_add_sub rsp0 8#64 (-0x60#64) 104#64 rfl
  have hRdx2a : rb2a.readReg64 .rdx = BitVec.ofNat 64 32 := by
    rw [← readReg64_of_agree0 hrb2a, readReg64_setRFlags,
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]
    bv_omega
  refine X86.Reaches.mono_pre (by sep_perm)
    (probe_mid_2a (runCfg := runCfg) (pl := pl) (ctx := ctx) (slice := slice)
      (retAddr := retAddr) (rsp0 := rsp0) (vecPtr := vecPtr) (oldPtr := oldPtr)
      (cap := cap) (oldCap := oldCap) (newCap := newCap) (calleeStack := calleeStack)
      (bsOld := bsOld) (chunk := chunk) (P := P) (Q := Q) (R1 := R1) (rb := rb) (rb2a := rb2a)
      hReal hLen hNoExt hReadDef hReadGot hMemcpyDef hMemcpyGot hOldLenLe hOldCapLt hChunkLe
      hNewLenLe hNewCapLt hNoReserveEq h104 hCapLe64 hCapCallee hRsp0 hDf hAlign104 hRsp104Ge8
      hRead hReserve hR1ToQ hMemcpy hRsp2a hRbp2a hRbx2a hRdi2a hRsi2a hRdx2a hDf2a)

private theorem probe_mid_11 {runCfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {slice : List (BitVec 8)} {retAddr rsp0 vecPtr oldPtr : BitVec 64}
    {cap oldCap newCap calleeStack : Nat} {bsOld chunk : List (BitVec 8)}
    {P : X86.SepProp} {Q : BitVec 64 → X86.SepProp} {R1 : X86.SepProp}
    {rb rb11 : X86Regs}
    (hReal : codeAtomRealizesSlice probeAtom pl slice = true)
    (hLen : slice.length = probeAtom.bytes.length)
    (hNoExt : ∀ off < probeAtom.bytes.length,
      runCfg.prog.externAt? (pl.atomAddr probeAtom.id + BitVec.ofNat 64 off) = none)
    (hReadDef : pl.isUndefWeakTarget (.sym "read" false) = false)
    (hReadGot : ctx ⊢ GotSlotFrozen pl (.sym "read" false))
    (hMemcpyDef : pl.isUndefWeakTarget (.sym "memcpy" false) = false)
    (hMemcpyGot : ctx ⊢ GotSlotFrozen pl (.sym "memcpy" false))
    (hOldLenLe : bsOld.length ≤ oldCap) (hOldCapLt : oldCap < 2 ^ 64)
    (hChunkLe : chunk.length ≤ 32)
    (hNewLenLe : bsOld.length + chunk.length ≤ newCap) (hNewCapLt : newCap < 2 ^ 64)
    (hNoReserveEq : chunk.length ≤ oldCap - bsOld.length → newCap = oldCap)
    (h104 : 104 ≤ cap) (hCapLe64 : cap ≤ 2 ^ 64) (hCapCallee : calleeStack + 112 ≤ cap)
    (hRsp0 : rb.readReg64 .rsp = rsp0) (hDf : rb.rflags.df = false)
    (hAlignEntry : X86.rspAlignedEntry rsp0) (hRsp104 : 104 + 8 ≤ rsp0.toNat)
    (hRead : ∀ (bufPtr : BitVec 64),
      FnSpecAt runCfg (pl.codeTargetBase (.sym "read" false)) ctx
        (cReadFd0FnSpec bufPtr 32 chunk.length
          (X86.ptsToU128 bufPtr .full 0#128 ∗ X86.ptsToU128 (bufPtr + 16#64) .full 0#128 ∗ P)
          (X86.ptsTo bufPtr .full chunk ∗
            X86.ptsToUninit (bufPtr + BitVec.ofNat 64 chunk.length) (32 - chunk.length) ∗ R1)
          calleeStack))
    (hReserve : chunk.length > oldCap - bsOld.length →
      FnSpecAt runCfg
        (pl.atomAddr rINvNvMs2_NtCs8WDM7dFiV1N_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiaXzZB6mOEP_3stdAtom.id)
        ctx
        (doReserveVecU8FnSpec vecPtr oldCap oldPtr bsOld.length chunk.length newCap
          (X86.ptsTo oldPtr .full bsOld ∗
            X86.ptsToUninit (oldPtr + BitVec.ofNat 64 bsOld.length) (oldCap - bsOld.length) ∗ R1)
          (fun newPtr =>
            X86.ptsTo newPtr .full bsOld ∗
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 bsOld.length) (newCap - bsOld.length) ∗ Q newPtr)
          calleeStack))
    (hR1ToQ : chunk.length ≤ oldCap - bsOld.length → R1 ⊢ Q oldPtr)
    (hMemcpy : ∀ (newPtr : BitVec 64), chunk.length > 0 →
      FnSpecAt runCfg (pl.codeTargetBase (.sym "memcpy" false)) ctx
        (cMemcpyBytesFnSpec (newPtr + BitVec.ofNat 64 bsOld.length) (rsp0 - 104#64) chunk.length
          (X86.ptsTo (rsp0 - 104#64) .full chunk ∗
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 bsOld.length) (newCap - bsOld.length))
          (X86.ptsTo (rsp0 - 104#64) .full chunk ∗
            X86.ptsTo (newPtr + BitVec.ofNat 64 bsOld.length) .full chunk ∗
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 (bsOld.length + chunk.length))
              (newCap - (bsOld.length + chunk.length)))
          calleeStack))
    (hRbp11 : rb11.readReg64 .rbp = rsp0 - 8#64)
    (hRsp11 : rb11.readReg64 .rsp = rsp0 - 104#64)
    (hRdi11 : rb11.readReg64 .rdi = vecPtr)
    (hDf11 : rb11.rflags.df = false) :
    X86.Reaches runCfg (pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x11)
      (X86.codeAt (pl.atomAddr probeAtom.id) slice ∗ ctx ∗ X86.regsOwn rb11 ∗
       probeSavedFrame rsp0 retAddr rb ∗
       X86.ptsToUninit (rsp0 - 88#64) 16 ∗
       X86.ptsToUninit (rsp0 - 104#64) 16 ∗
       X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
       X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗
       X86.ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
       X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bsOld.length) ∗
       X86.ptsTo oldPtr .full bsOld ∗
       X86.ptsToUninit (oldPtr + BitVec.ofNat 64 bsOld.length) (oldCap - bsOld.length) ∗ P)
      (fun pc' =>
        X86.bupd (⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Ret2Cc rb rbOut⌝ ∗
          X86.regsOwn rbOut ∗
          X86.retSlot rsp0 retAddr ∗
          X86.stackBytes rsp0 cap ∗
          ∃ₛ newPtr : BitVec 64,
            ⌜readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 chunk.length)]⌝ ∗
            X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
            X86.ptsToU64 (vecPtr + 8#64) .full newPtr ∗
            X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bsOld.length + chunk.length)) ∗
            X86.ptsTo newPtr .full (bsOld ++ chunk) ∗
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 (bsOld.length + chunk.length))
              (newCap - (bsOld.length + chunk.length)) ∗ Q newPtr)) := by
  have hNoExt' : ∀ off < 386, runCfg.prog.externAt? (pl.atomAddr probeAtom.id + BitVec.ofNat 64 off) = none :=
    fun off hlt => hNoExt off (by rw [probeAtom_bytes_len]; exact hlt)
  -- 0x11: mov rbx, rdi (48 89 fb)
  have h11 := step_mov_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x11)
    (bs := [0x48#8, 0x89#8, 0xfb#8]) (dst := .rbx) (src := .rdi) (rb := rb11)
    (hNoExt' 0x11 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (probe_code_11 hReal) h11 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x14: xorps xmm0, xmm0 (0f 57 c0)
  have h14 := step_xorps_self (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x14)
    (bs := [0x0f#8, 0x57#8, 0xc0#8]) (x := .xmm0) (rb := rb11.writeReg64 .rbx (rb11.readReg64 .rdi))
    (hNoExt' 0x14 (by decide)) (by decide) (by decide) dec_xorps_xmm0
  refine step_bind_c (probe_code_14 hReal) h14 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb17 hrb17 => ?_
  have hRbp17 : rb17.readReg64 .rbp = rsp0 - 8#64 := by
    rw [hrb17, readReg64_writeXmm, readReg64_writeReg64_of_ne _ (by decide), hRbp11]
  have hXmm17 : rb17.readXmm .xmm0 = 0#128 := by rw [hrb17]; exact readXmm_writeXmm_self _ _ _
  have hRsp8Ge : 8 ≤ rsp0.toNat := by omega
  have hRspSub8 : (rsp0 - 8#64).toNat = rsp0.toNat - 8 := by
    simpa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl] using bv64_toNat_sub_of_le (x := rsp0) (k := 8) hRsp8Ge
  have hAlignRbp : X86.rspAligned16 (rsp0 - 8#64) := rspAlignedEntry_sub8_aligned16 hAlignEntry hRsp8Ge
  have hAl50 : ((rb17.readReg64 .rbp + (-0x50#64)) &&& 0xf#64) = 0#64 := by
    rw [hRbp17, bv64_sub_add_sub rsp0 8#64 (-0x50#64) 88#64 rfl]
    have h1 := rspAligned16_sub_aligned16 (k := 80) hAlignRbp (by decide) (by omega)
    rw [bv64_sub_sub_const rsp0 8#64 (BitVec.ofNat 64 80) 88#64 rfl] at h1
    exact bv64_align16_and_f _ h1
  have hAl60 : ((rb17.readReg64 .rbp + (-0x60#64)) &&& 0xf#64) = 0#64 := by
    rw [hRbp17, bv64_sub_add_sub rsp0 8#64 (-0x60#64) 104#64 rfl]
    have h1 := rspAligned16_sub_aligned16 (k := 96) hAlignRbp (by decide) (by omega)
    rw [bv64_sub_sub_const rsp0 8#64 (BitVec.ofNat 64 96) 104#64 rfl] at h1
    exact bv64_align16_and_f _ h1
  -- 0x17: movaps [rbp-0x50], xmm0 (0f 29 45 b0)
  have h17 := step_movaps_uninit (cfg := runCfg)
    (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x17) (disp := -0x50#64)
    (bs := [0x0f#8, 0x29#8, 0x45#8, 0xb0#8]) (base := .rbp) (src := .xmm0) (rb := rb17)
    (hNoExt' 0x17 (by decide)) (by decide) (by decide) dec_movaps_b0 hAl50
  rw [hRbp17, hXmm17, bv64_sub_add_sub rsp0 8#64 (-0x50#64) 88#64 rfl] at h17
  refine step_bind_c (probe_code_17 hReal) h17 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x1b: movaps [rbp-0x60], xmm0 (0f 29 45 a0)
  have h1b := step_movaps_uninit (cfg := runCfg)
    (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0x1b) (disp := -0x60#64)
    (bs := [0x0f#8, 0x29#8, 0x45#8, 0xa0#8]) (base := .rbp) (src := .xmm0) (rb := rb17)
    (hNoExt' 0x1b (by decide)) (by decide) (by decide) dec_movaps_a0 hAl60
  rw [hRbp17, hXmm17, bv64_sub_add_sub rsp0 8#64 (-0x60#64) 104#64 rfl] at h1b
  refine step_bind_c (probe_code_1b hReal) h1b (by sep_perm) ?_
  rw [bv64_add_ofNat]
  have hAlign104 : X86.rspAligned16 (rsp0 - 104#64) := by
    have h1 := rspAligned16_sub_aligned16 (k := 96) hAlignRbp (by decide) (by omega)
    rwa [bv64_sub_sub_const rsp0 8#64 (BitVec.ofNat 64 96) 104#64 rfl] at h1
  have hRsp104Ge8 : 8 ≤ (rsp0 - 104#64).toNat := by
    have hto := bv64_toNat_sub_of_le (x := rsp0) (k := 104) (by omega)
    rw [show (104#64 : BitVec 64) = BitVec.ofNat 64 104 from rfl, hto]; omega
  have hRsp17 : rb17.readReg64 .rsp = rsp0 - 104#64 := by
    rw [hrb17, readReg64_writeXmm, readReg64_writeReg64_of_ne _ (by decide), hRsp11]
  have hRbx17 : rb17.readReg64 .rbx = vecPtr := by
    rw [hrb17, readReg64_writeXmm, readReg64_writeReg64_self, hRdi11]
  have hDf17 : rb17.rflags.df = false := by
    rw [hrb17, rflags_writeXmm, rflags_writeReg64]; exact hDf11
  refine X86.Reaches.mono_pre (by sep_perm)
    (probe_mid_1f (runCfg := runCfg) (pl := pl) (ctx := ctx) (slice := slice)
      (retAddr := retAddr) (rsp0 := rsp0) (vecPtr := vecPtr) (oldPtr := oldPtr)
      (cap := cap) (oldCap := oldCap) (newCap := newCap) (calleeStack := calleeStack)
      (bsOld := bsOld) (chunk := chunk) (P := P) (Q := Q) (R1 := R1) (rb := rb) (rb17 := rb17)
      hReal hLen hNoExt hReadDef hReadGot hMemcpyDef hMemcpyGot hOldLenLe hOldCapLt hChunkLe
      hNewLenLe hNewCapLt hNoReserveEq h104 hCapLe64 hCapCallee hRsp0 hDf hAlign104 hRsp104Ge8
      hRead hReserve hR1ToQ hMemcpy hRsp17 hRbp17 hRbx17 hDf17)

/-- Placement-generic `FnSpecAt` proof for
    `std::io::default_read_to_end::small_probe_read::<Stdin>` on the non-erroring path. -/
public theorem smallProbeRead_fnSpecAt {runCfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {vecPtr : BitVec 64} {oldCap : Nat} {oldPtr : BitVec 64}
    {bsOld chunk : List (BitVec 8)} {newCap : Nat}
    {P : X86.SepProp} {Q : BitVec 64 → X86.SepProp} {R1 : X86.SepProp} {calleeStack : Nat}
    (hCtxAtom : ctx ⊢ CodeAtomLoaded probeAtom pl)
    (hNoExt : ∀ off < probeAtom.bytes.length,
      runCfg.prog.externAt? (pl.atomAddr probeAtom.id + BitVec.ofNat 64 off) = none)
    (hReadDef : pl.isUndefWeakTarget (.sym "read" false) = false)
    (hReadGot : ctx ⊢ GotSlotFrozen pl (.sym "read" false))
    (hMemcpyDef : pl.isUndefWeakTarget (.sym "memcpy" false) = false)
    (hMemcpyGot : ctx ⊢ GotSlotFrozen pl (.sym "memcpy" false))
    (hOldLenLe : bsOld.length ≤ oldCap)
    (hOldCapLt : oldCap < 2 ^ 64)
    (hChunkLe : chunk.length ≤ 32)
    (hNewLenLe : bsOld.length + chunk.length ≤ newCap)
    (hNewCapLt : newCap < 2 ^ 64)
    (hNoReserveEq : chunk.length ≤ oldCap - bsOld.length → newCap = oldCap)
    (hRead : ∀ (bufPtr : BitVec 64),
      FnSpecAt runCfg (pl.codeTargetBase (.sym "read" false)) ctx
        (cReadFd0FnSpec bufPtr 32 chunk.length
          (X86.ptsToU128 bufPtr .full 0#128 ∗ X86.ptsToU128 (bufPtr + 16#64) .full 0#128 ∗ P)
          (X86.ptsTo bufPtr .full chunk ∗
            X86.ptsToUninit (bufPtr + BitVec.ofNat 64 chunk.length) (32 - chunk.length) ∗ R1)
          calleeStack))
    (hReserve : chunk.length > oldCap - bsOld.length →
      FnSpecAt runCfg
        (pl.atomAddr rINvNvMs2_NtCs8WDM7dFiV1N_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiaXzZB6mOEP_3stdAtom.id)
        ctx
        (doReserveVecU8FnSpec vecPtr oldCap oldPtr bsOld.length chunk.length newCap
          (X86.ptsTo oldPtr .full bsOld ∗
            X86.ptsToUninit (oldPtr + BitVec.ofNat 64 bsOld.length) (oldCap - bsOld.length) ∗ R1)
          (fun newPtr =>
            X86.ptsTo newPtr .full bsOld ∗
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 bsOld.length) (newCap - bsOld.length) ∗ Q newPtr)
          calleeStack))
    (hR1ToQ : chunk.length ≤ oldCap - bsOld.length → R1 ⊢ Q oldPtr)
    (hMemcpy : ∀ (newPtr srcPtr : BitVec 64), chunk.length > 0 →
      FnSpecAt runCfg (pl.codeTargetBase (.sym "memcpy" false)) ctx
        (cMemcpyBytesFnSpec (newPtr + BitVec.ofNat 64 bsOld.length) srcPtr chunk.length
          (X86.ptsTo srcPtr .full chunk ∗
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 bsOld.length) (newCap - bsOld.length))
          (X86.ptsTo srcPtr .full chunk ∗
            X86.ptsTo (newPtr + BitVec.ofNat 64 bsOld.length) .full chunk ∗
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 (bsOld.length + chunk.length))
              (newCap - (bsOld.length + chunk.length)))
          calleeStack)) :
    FnSpecAt runCfg (pl.atomAddr probeAtom.id) ctx
      (smallProbeReadOkFnSpec vecPtr oldCap oldPtr bsOld chunk newCap P Q (calleeStack + 112)) := by
  intro rb retAddr cap hAlignEntry hDf hCap
  dsimp only [smallProbeReadOkFnSpec, tlsRes, x86V4Arch, x86V4ArchWith, X86.retSlot] at hCap ⊢
  rw [readCallConvArgs_sysv6Ret2]
  simp only [X86.emp_sepConj]
  refine X86.Reaches.bupd_post ?_
  refine X86.Reaches.mono_pre
    (X86.Entails.trans (X86.sepConj_mono_left _
      (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hCtxAtom)))
      (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))) ?_
  refine reaches_of_codeAtomLoaded fun slice hReal => ?_
  have hLen : slice.length = probeAtom.bytes.length := (codeAtomRealizesSlice_bounds hReal).1
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (X86.stackBytes (rb.readReg64 .rsp) cap ∗
      X86.codeAt (pl.atomAddr probeAtom.id) slice ∗ ctx ∗ X86.regsOwn rb ∗
      X86.ptsToU64 (rb.readReg64 .rsp) .full retAddr ∗
      ⌜rb.readReg64 .rdi = vecPtr⌝ ∗
      X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗
      X86.ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
      X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bsOld.length) ∗
      X86.ptsTo oldPtr .full bsOld ∗
      X86.ptsToUninit (oldPtr + BitVec.ofNat 64 bsOld.length) (oldCap - bsOld.length) ∗ P)) ?_
  refine reaches_stackBytes_bounds fun hRspGeCap hCapLe64 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb.readReg64 .rdi = vecPtr⌝ ∗
      X86.codeAt (pl.atomAddr probeAtom.id) slice ∗ ctx ∗ X86.regsOwn rb ∗
      X86.ptsToU64 (rb.readReg64 .rsp) .full retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap ∗
      X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗
      X86.ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
      X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bsOld.length) ∗
      X86.ptsTo oldPtr .full bsOld ∗
      X86.ptsToUninit (oldPtr + BitVec.ofNat 64 bsOld.length) (oldCap - bsOld.length) ∗ P)) ?_
  refine X86.reaches_pure_elim fun hArg => ?_
  have hRdi0 : rb.readReg64 .rdi = vecPtr := hArg
  let rsp0 := rb.readReg64 .rsp
  have h104 : 104 ≤ cap := by omega
  have h112 : 112 ≤ cap := by omega
  have hRsp104 : 104 ≤ rsp0.toNat := Nat.le_trans h104 hRspGeCap
  have hRsp112 : 112 ≤ rsp0.toNat := Nat.le_trans h112 hRspGeCap
  have hcode : ∀ (off n' : Nat) (sub : List (BitVec 8)),
      off + n' ≤ probeAtom.bytes.length →
      (probeAtom.bytes.drop off).take n' = sub →
      sliceHasNoReloc probeAtom.relocs off n' = true →
      X86.codeAt (pl.atomAddr probeAtom.id) slice ⊢
        X86.codeAt (pl.atomAddr probeAtom.id + BitVec.ofNat 64 off) sub := fun off n' sub hb heq hno =>
    codeAt_atom_noReloc_eq hReal hno hb heq
  -- Split stackBytes rsp0 cap into 6×8 saved regs + 56B local frame + remainder (cap - 104)
  have hStackSplit : X86.stackBytes rsp0 cap ⊢
      X86.ptsToUninit (rsp0 - 8#64) 8 ∗
      X86.ptsToUninit (rsp0 - 16#64) 8 ∗
      X86.ptsToUninit (rsp0 - 24#64) 8 ∗
      X86.ptsToUninit (rsp0 - 32#64) 8 ∗
      X86.ptsToUninit (rsp0 - 40#64) 8 ∗
      X86.ptsToUninit (rsp0 - 48#64) 8 ∗
      X86.ptsToUninit (rsp0 - 72#64) 24 ∗
      X86.ptsToUninit (rsp0 - 88#64) 16 ∗
      X86.ptsToUninit (rsp0 - 104#64) 16 ∗
      X86.stackBytes (rsp0 - 104#64) (cap - 104) := by
    refine X86.Entails.trans (X86.stackBytes_split (rsp := rsp0) (cap := cap) (frame := 104) h104) ?_
    have h56 : X86.ptsToUninit (rsp0 - 104#64) 104 ⊢
        X86.ptsToUninit (rsp0 - 104#64) 16 ∗ X86.ptsToUninit (rsp0 - 88#64) 16 ∗
        X86.ptsToUninit (rsp0 - 72#64) 24 ∗ X86.ptsToUninit (rsp0 - 48#64) 8 ∗
        X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
        X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
        X86.ptsToUninit (rsp0 - 8#64) 8 := by
      have s1 := ptsToUninit_split_exact (addr := rsp0 - 104#64) (n := 16) (m := 88) (Nat.le_trans (by decide) le128_pow64)
      have s2 := ptsToUninit_split_exact (addr := rsp0 - 88#64) (n := 16) (m := 72) (Nat.le_trans (by decide) le128_pow64)
      have s3 := ptsToUninit_split_exact (addr := rsp0 - 72#64) (n := 24) (m := 48) (Nat.le_trans (by decide) le128_pow64)
      have s4 := ptsToUninit_split_exact (addr := rsp0 - 48#64) (n := 8) (m := 40) (Nat.le_trans (by decide) le128_pow64)
      have s5 := ptsToUninit_split_exact (addr := rsp0 - 40#64) (n := 8) (m := 32) (Nat.le_trans (by decide) le128_pow64)
      have s6 := ptsToUninit_split_exact (addr := rsp0 - 32#64) (n := 8) (m := 24) (Nat.le_trans (by decide) le128_pow64)
      have s7 := ptsToUninit_split_exact (addr := rsp0 - 24#64) (n := 8) (m := 16) (Nat.le_trans (by decide) le128_pow64)
      have s8 := ptsToUninit_split_exact (addr := rsp0 - 16#64) (n := 8) (m := 8) (Nat.le_trans (by decide) le128_pow64)
      rw [bv64_sub_add_sub rsp0 104#64 (BitVec.ofNat 64 16) 88#64 rfl] at s1
      rw [bv64_sub_add_sub rsp0 88#64 (BitVec.ofNat 64 16) 72#64 rfl] at s2
      rw [bv64_sub_add_sub rsp0 72#64 (BitVec.ofNat 64 24) 48#64 rfl] at s3
      rw [bv64_sub_add_sub rsp0 48#64 (BitVec.ofNat 64 8) 40#64 rfl] at s4
      rw [bv64_sub_add_sub rsp0 40#64 (BitVec.ofNat 64 8) 32#64 rfl] at s5
      rw [bv64_sub_add_sub rsp0 32#64 (BitVec.ofNat 64 8) 24#64 rfl] at s6
      rw [bv64_sub_add_sub rsp0 24#64 (BitVec.ofNat 64 8) 16#64 rfl] at s7
      rw [bv64_sub_add_sub rsp0 16#64 (BitVec.ofNat 64 8) 8#64 rfl] at s8
      exact X86.Entails.trans s1 (X86.sepConj_mono_right _ (X86.Entails.trans s2
        (X86.sepConj_mono_right _ (X86.Entails.trans s3 (X86.sepConj_mono_right _ (X86.Entails.trans s4
          (X86.sepConj_mono_right _ (X86.Entails.trans s5 (X86.sepConj_mono_right _ (X86.Entails.trans s6
            (X86.sepConj_mono_right _ (X86.Entails.trans s7 (X86.sepConj_mono_right _ s8)))))))))))))
    refine X86.Entails.trans (X86.sepConj_mono_right _ h56) (by sep_perm)
  refine X86.Reaches.mono_pre
    (X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.codeAt (pl.atomAddr probeAtom.id) slice ∗
        (X86.stackBytes rsp0 cap ∗
         ctx ∗ X86.regsOwn rb ∗
         X86.ptsToU64 rsp0 .full retAddr ∗
         X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗
         X86.ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
         X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bsOld.length) ∗
         X86.ptsTo oldPtr .full bsOld ∗
         X86.ptsToUninit (oldPtr + BitVec.ofNat 64 bsOld.length) (oldCap - bsOld.length) ∗ P)))
      (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hStackSplit))) ?_
  -- 0x00: push rbp (55)
  have h00 := X86.step_push_reg64 (cfg := runCfg) (pc := pl.atomAddr probeAtom.id)
    (bs := [0x55#8]) (src := .rbp) (rb := rb) (by simpa using hNoExt 0 (by decide)) (by decide) (by decide) (by decide)
  have hcode00 : X86.codeAt (pl.atomAddr probeAtom.id) slice ⊢ X86.codeAt (pl.atomAddr probeAtom.id) [0x55#8] := by
    simpa [BitVec.add_zero] using hcode 0 1 [0x55#8] (by decide) (by decide) (by decide)
  refine step_bind_c hcode00 h00 (by sep_perm) ?_
  -- 0x01: mov rbp, rsp (48 89 e5)
  have h01 := step_mov_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 1)
    (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp)
    (rb := rb.writeReg64 .rsp (rsp0 - 8#64)) (hNoExt 1 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (hcode 1 3 [0x48#8, 0x89#8, 0xe5#8] (by decide) (by decide) (by decide)) h01 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x04..0x0c: push r15, r14, r13, r12, rbx
  refine reaches_abstract_rb fun rb04 hrb04 => ?_
  have hRsp04 : rb04.readReg64 .rsp = rsp0 - 8#64 := by
    rw [hrb04]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact readReg64_writeReg64_self _ _ _
  have h04 := X86.step_push_reg64 (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 4)
    (bs := [0x41#8, 0x57#8]) (src := .r15) (rb := rb04) (hNoExt 4 (by decide)) (by decide) (by decide) (by decide)
  rw [hRsp04, bv64_sub_sub_const rsp0 8#64 8#64 16#64 rfl,
    show rb04.readReg64 .r15 = rb.readReg64 .r15 by rw [hrb04]; simp [readReg64_writeReg64_ite]] at h04
  refine step_bind_c (hcode 4 2 [0x41#8, 0x57#8] (by decide) (by decide) (by decide)) h04 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  have h06 := X86.step_push_reg64 (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 6)
    (bs := [0x41#8, 0x56#8]) (src := .r14) (rb := rb04.writeReg64 .rsp (rsp0 - 16#64))
    (hNoExt 6 (by decide)) (by decide) (by decide) (by decide)
  rw [readReg64_writeReg64_self, bv64_sub_sub_const rsp0 16#64 8#64 24#64 rfl,
    show (rb04.writeReg64 .rsp (rsp0 - 16#64)).readReg64 .r14 = rb.readReg64 .r14 by
      rw [readReg64_writeReg64_of_ne _ (by decide), hrb04]; simp [readReg64_writeReg64_ite]] at h06
  refine step_bind_c (hcode 6 2 [0x41#8, 0x56#8] (by decide) (by decide) (by decide)) h06 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  have h08 := X86.step_push_reg64 (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 8)
    (bs := [0x41#8, 0x55#8]) (src := .r13) (rb := (rb04.writeReg64 .rsp (rsp0 - 16#64)).writeReg64 .rsp (rsp0 - 24#64))
    (hNoExt 8 (by decide)) (by decide) (by decide) (by decide)
  rw [readReg64_writeReg64_self, bv64_sub_sub_const rsp0 24#64 8#64 32#64 rfl,
    show ((rb04.writeReg64 .rsp (rsp0 - 16#64)).writeReg64 .rsp (rsp0 - 24#64)).readReg64 .r13 = rb.readReg64 .r13 by
      simp [readReg64_writeReg64_ite, hrb04]] at h08
  refine step_bind_c (hcode 8 2 [0x41#8, 0x55#8] (by decide) (by decide) (by decide)) h08 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb_pair fun rb0a hrb0a => ?_
  have hRsp0a : rb0a.readReg64 .rsp = rsp0 - 32#64 := by rw [hrb0a]; exact readReg64_writeReg64_self _ _ _
  have h0a := X86.step_push_reg64 (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0xa)
    (bs := [0x41#8, 0x54#8]) (src := .r12) (rb := rb0a) (hNoExt 0xa (by decide)) (by decide) (by decide) (by decide)
  rw [hRsp0a, bv64_sub_sub_const rsp0 32#64 8#64 40#64 rfl,
    show rb0a.readReg64 .r12 = rb.readReg64 .r12 by rw [hrb0a]; simp [readReg64_writeReg64_ite, hrb04]] at h0a
  refine step_bind_c (hcode 0xa 2 [0x41#8, 0x54#8] (by decide) (by decide) (by decide)) h0a (by sep_perm) ?_
  rw [bv64_add_ofNat]
  have h0c := X86.step_push_reg64 (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0xc)
    (bs := [0x53#8]) (src := .rbx) (rb := rb0a.writeReg64 .rsp (rsp0 - 40#64))
    (hNoExt 0xc (by decide)) (by decide) (by decide) (by decide)
  rw [readReg64_writeReg64_self, bv64_sub_sub_const rsp0 40#64 8#64 48#64 rfl,
    show (rb0a.writeReg64 .rsp (rsp0 - 40#64)).readReg64 .rbx = rb.readReg64 .rbx by
      rw [readReg64_writeReg64_of_ne _ (by decide), hrb0a]; simp [readReg64_writeReg64_ite, hrb04]] at h0c
  refine step_bind_c (hcode 0xc 1 [0x53#8] (by decide) (by decide) (by decide)) h0c (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x0d: sub rsp, 0x38 (48 83 ec 38)
  have h0d := step_sub_reg64_imm (cfg := runCfg) (pc := pl.atomAddr probeAtom.id + BitVec.ofNat 64 0xd)
    (bs := [0x48#8, 0x83#8, 0xec#8, 0x38#8]) (r := .rsp) (imm := 0x38#64)
    (rb := (rb0a.writeReg64 .rsp (rsp0 - 40#64)).writeReg64 .rsp (rsp0 - 48#64))
    (hNoExt 0xd (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (hcode 0xd 4 [0x48#8, 0x83#8, 0xec#8, 0x38#8] (by decide) (by decide) (by decide)) h0d (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb11 hrb11 => ?_
  have hRbp11 : rb11.readReg64 .rbp = rsp0 - 8#64 := by
    rw [hrb11]; simp [readReg64_setRFlags, readReg64_writeReg64_ite, hrb0a, hrb04]
  have hRsp11 : rb11.readReg64 .rsp = rsp0 - 104#64 := by
    rw [hrb11, readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_self]
    exact bv64_sub_sub_const rsp0 48#64 0x38#64 104#64 rfl
  have hRdi11 : rb11.readReg64 .rdi = vecPtr := by
    rw [hrb11]; simp [readReg64_setRFlags, readReg64_writeReg64_ite, hrb0a, hrb04, hRdi0]
  have hDf11 : rb11.rflags.df = false := by
    rw [hrb11]; change ((rb0a.writeReg64 .rsp (rsp0 - 40#64)).writeReg64 .rsp (rsp0 - 48#64)).rflags.df = false
    rw [hrb0a]; change rb04.rflags.df = false; rw [hrb04]; exact hDf
  refine X86.Reaches.mono_pre (by unfold probeSavedFrame; sep_perm)
    (probe_mid_11 (runCfg := runCfg) (pl := pl) (ctx := ctx) (slice := slice)
      (retAddr := retAddr) (rsp0 := rsp0) (vecPtr := vecPtr) (oldPtr := oldPtr)
      (cap := cap) (oldCap := oldCap) (newCap := newCap) (calleeStack := calleeStack)
      (bsOld := bsOld) (chunk := chunk) (P := P) (Q := Q) (R1 := R1) (rb := rb) (rb11 := rb11)
      hReal hLen hNoExt hReadDef hReadGot hMemcpyDef hMemcpyGot hOldLenLe hOldCapLt hChunkLe
      hNewLenLe hNewCapLt hNoReserveEq h104 hCapLe64 hCap rfl hDf hAlignEntry hRsp112
      hRead hReserve hR1ToQ (fun newPtr => hMemcpy newPtr (rsp0 - 104#64)) hRbp11 hRsp11 hRdi11 hDf11)

/-! ## 2. `default_read_to_end` (`rINvNtCsiaXzZB6mOEP_3std2io19default_read_to_endNtNtNtNtB4_3sys5stdio4unix5StdinEB4Atom`) -/

public abbrev defaultReadAtom : CodeAtom :=
  rINvNtCsiaXzZB6mOEP_3std2io19default_read_to_endNtNtNtNtB4_3sys5stdio4unix5StdinEB4Atom

private theorem dreAtom_bytes_len : defaultReadAtom.bytes.length = 721 := by decide
private theorem dre_relocs_sorted : sortRelocsByOffset defaultReadAtom.relocs = defaultReadAtom.relocs := by decide
private theorem dre_relocs_pairwise : List.Pairwise (fun x y => x.offset < y.offset) defaultReadAtom.relocs := by decide
private theorem dre_relocs_noTlsAll : ∀ r' ∈ defaultReadAtom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld := by decide
private theorem dre_relocs_gap2 : ∀ r' ∈ defaultReadAtom.relocs, r'.kind.isGotPcRel = true → 2 ≤ r'.offset := by decide
private theorem dre_relocs_gap3_151 : ∀ r' ∈ defaultReadAtom.relocs, r'.offset ≤ 0x151 → r'.kind.isGotPcRel = true → 3 ≤ r'.offset := by decide
private theorem dre_relocs_got_gap :
    ∀ r1 ∈ defaultReadAtom.relocs, ∀ r2 ∈ defaultReadAtom.relocs, r1.offset < r2.offset →
      r2.kind.isGotPcRel = true → r1.offset + relocWidth r1.kind ≤ r2.offset - 2 := by decide
private theorem dre_relocs_got_gap3_151 :
    ∀ r1 ∈ defaultReadAtom.relocs, ∀ r2 ∈ defaultReadAtom.relocs, r1.offset < r2.offset → r2.offset ≤ 0x151 →
      r2.kind.isGotPcRel = true → r1.offset + relocWidth r1.kind ≤ r2.offset - 3 := by decide
private theorem dre_relocs_got_start :
    ∀ r' ∈ defaultReadAtom.relocs, r'.kind.isGotPcRel = true → 0 ≤ r'.offset - 2 := fun _ _ _ => by omega

private abbrev dreRelocProbe1 : RelocSite :=
  { offset := 0x96, kind := .plt32
    target := .atom rINvNvNtCsiaXzZB6mOEP_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6AtomId 0
    addend := -4 }
private abbrev dreRelocProbe2 : RelocSite :=
  { offset := 0xde, kind := .plt32
    target := .atom rINvNvNtCsiaXzZB6mOEP_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6AtomId 0
    addend := -4 }
private abbrev dreRelocRead : RelocSite :=
  { offset := 0x151, kind := .gotpcrel, target := .sym "read" false, addend := -4 }
private abbrev dreRelocGrow : RelocSite :=
  { offset := 0x245, kind := .plt32
    target := .atom rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtomId 0
    addend := -4 }

private theorem dre_rProbe1_mem : dreRelocProbe1 ∈ defaultReadAtom.relocs := by decide
private theorem dre_rProbe2_mem : dreRelocProbe2 ∈ defaultReadAtom.relocs := by decide
private theorem dre_rRead_mem : dreRelocRead ∈ defaultReadAtom.relocs := by decide
private theorem dre_rGrow_mem : dreRelocGrow ∈ defaultReadAtom.relocs := by decide

private theorem dre_notTls (r : RelocSite) : notTlsPaired defaultReadAtom.relocs r := fun r1 hr1 =>
  ⟨fun h => absurd h (dre_relocs_noTlsAll r1 hr1).1, fun h => absurd h (dre_relocs_noTlsAll r1 hr1).2⟩

private theorem dre_probe_targetBase (pl : LinkPlacement) :
    pl.codeTargetBase dreRelocProbe1.target = pl.atomAddr probeAtom.id := by
  simp only [LinkPlacement.codeTargetBase, LinkPlacement.isUndefWeakTarget, LinkPlacement.targetBase,
    Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
  rfl

private theorem dre_grow_targetBase (pl : LinkPlacement) :
    pl.codeTargetBase dreRelocGrow.target =
      pl.atomAddr rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtom.id := by
  simp only [LinkPlacement.codeTargetBase, LinkPlacement.isUndefWeakTarget, LinkPlacement.targetBase,
    Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
  rfl

private theorem dre_bound_95 : 0x95 + 5 ≤ defaultReadAtom.bytes.length := by decide
private theorem dre_noReloc_95_1 : sliceHasNoReloc defaultReadAtom.relocs 0x95 1 = true := by decide
private theorem dre_op_95_1 : (defaultReadAtom.bytes.drop 0x95).take 1 = [0xe8#8] := by decide

private theorem dre_bound_dd : 0xdd + 5 ≤ defaultReadAtom.bytes.length := by decide
private theorem dre_noReloc_dd_1 : sliceHasNoReloc defaultReadAtom.relocs 0xdd 1 = true := by decide
private theorem dre_op_dd_1 : (defaultReadAtom.bytes.drop 0xdd).take 1 = [0xe8#8] := by decide

private theorem dre_bound_14f : 0x14f + 6 ≤ defaultReadAtom.bytes.length := by decide
private theorem dre_op_14f : (defaultReadAtom.bytes.drop 0x14f).take 2 = [0xff#8, 0x15#8] := by decide

private theorem dre_bound_244 : 0x244 + 5 ≤ defaultReadAtom.bytes.length := by decide
private theorem dre_noReloc_244_1 : sliceHasNoReloc defaultReadAtom.relocs 0x244 1 = true := by decide
private theorem dre_op_244_1 : (defaultReadAtom.bytes.drop 0x244).take 1 = [0xe8#8] := by decide

private theorem dre_codeAt_14c {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hReal : codeAtomRealizesSlice defaultReadAtom pl slice = true) :
    X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x14c) [0x4c#8, 0x89#8, 0xea#8] :=
  codeAt_atom_pre_got_eq_upto (off := 0x14c) (len := 3) (r := dreRelocRead) (a2 := 0x15#8) hReal
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [dre_relocs_sorted]; exact dre_relocs_pairwise)
    (by rw [dre_relocs_sorted]; exact fun r' hr' _ => dre_relocs_noTlsAll r' hr')
    (by rw [dre_relocs_sorted]; exact dre_relocs_gap3_151)
    (by rw [dre_relocs_sorted]; exact dre_relocs_got_gap3_151)
    (by rw [dre_relocs_sorted]; exact dre_rRead_mem)
    rfl (Or.inl rfl) (by decide) (by decide)

private theorem dre_relocs_gap3_161 : ∀ r' ∈ defaultReadAtom.relocs, r'.offset ≤ 0x161 → r'.kind.isGotPcRel = true → 3 ≤ r'.offset := by decide
private theorem dre_relocs_got_gap3_161 :
    ∀ r1 ∈ defaultReadAtom.relocs, ∀ r2 ∈ defaultReadAtom.relocs, r1.offset < r2.offset → r2.offset ≤ 0x161 →
      r2.kind.isGotPcRel = true → r1.offset + relocWidth r1.kind ≤ r2.offset - 3 := by decide
private abbrev dreRelocErrno : RelocSite :=
  { offset := 0x161, kind := .gotpcrel, target := .sym "__errno_location" false, addend := -4 }
private theorem dre_rErrno_mem : dreRelocErrno ∈ defaultReadAtom.relocs := by decide

private theorem dre_codeAt_159 {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hReal : codeAtomRealizesSlice defaultReadAtom pl slice = true) :
    X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x159)
        [0x0f#8, 0x85#8, 0x85#8, 0x00#8, 0x00#8, 0x00#8] :=
  codeAt_atom_pre_got_eq_upto (off := 0x159) (len := 6) (r := dreRelocErrno) (a2 := 0x15#8) hReal
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [dre_relocs_sorted]; exact dre_relocs_pairwise)
    (by rw [dre_relocs_sorted]; exact fun r' hr' _ => dre_relocs_noTlsAll r' hr')
    (by rw [dre_relocs_sorted]; exact dre_relocs_gap3_161)
    (by rw [dre_relocs_sorted]; exact dre_relocs_got_gap3_161)
    (by rw [dre_relocs_sorted]; exact dre_rErrno_mem)
    rfl (Or.inl rfl) (by decide) (by decide)

private theorem dre_code {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hReal : codeAtomRealizesSlice defaultReadAtom pl slice = true)
    (off len : Nat) (sub : List (BitVec 8))
    (hno : sliceHasNoReloc defaultReadAtom.relocs off len = true)
    (hb : off + len ≤ defaultReadAtom.bytes.length)
    (heq : (defaultReadAtom.bytes.drop off).take len = sub) :
    X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 off) sub :=
  codeAt_atom_noReloc_eq hReal hno hb heq

private theorem le256_pow64 : 256 ≤ 2 ^ 64 :=
  Nat.le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by decide : 8 ≤ 64))

private theorem ptsToU64_zero_eq_head_tail (addr : BitVec 64) :
    X86.ptsToU64 addr .full 0#64 =
      (X86.ptsTo addr .full [0#8] ∗ X86.ptsTo (addr + 1#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by
  change X86.ptsTo addr .full ([0#8] ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) = _
  rw [X86.ptsTo_append (Nat.le_trans (by decide) le256_pow64)]
  rfl

private theorem bv64_or_allOnes (x : BitVec 64) : (x ||| 0xffffffffffffffff#64) = 0xffffffffffffffff#64 := by
  have h1 : (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 := rfl
  rw [h1, BitVec.or_allOnes]

private theorem computeSub_Q64_zero_true_val (df : Bool) :
    (computeSub .Q64 0#64 0#64 true df).1 = 0xffffffffffffffff#64 := by
  simp only [computeSub, opSizeMask, bv64_and_mask64_st, ↓reduceIte]; rfl

private theorem computeLogicFlags_zf (sz : OpSize) (v : BitVec 64) (df : Bool) :
    (computeLogicFlags sz v df).1.zf = ((v &&& opSizeMask sz) == 0#64) := rfl

private theorem computeSub_B8_zero_one_cf (df : Bool) :
    (computeSub .B8 (BitVec.zeroExtend 64 0#8) (1#64 &&& 0xff#64) false df).2.cf = true := by
  simp only [computeSub, opSizeMask, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; decide

private theorem dre_cmov_b_val {a b : BitVec 64} {df : Bool} :
    (if X86.evalCond .b (computeSub .Q64 a b false df).2 then a else b) =
      BitVec.ofNat 64 (min a.toNat b.toNat) := by
  rw [evalCond, computeSub_Q64_cf_false]
  by_cases h : a.toNat < b.toNat
  · rw [decide_eq_true h, ite_eq_left rfl, Nat.min_eq_left (Nat.le_of_lt h), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [decide_eq_false h, ite_eq_right (by decide), Nat.min_eq_right (Nat.le_of_not_lt h), BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem dre_cmov_ae_val {a b : BitVec 64} {df : Bool} :
    (if X86.evalCond .ae (computeSub .Q64 a b false df).2 then b else a) =
      BitVec.ofNat 64 (min a.toNat b.toNat) := by
  rw [evalCond, computeSub_Q64_cf_false]
  by_cases h : a.toNat < b.toNat
  · rw [decide_eq_true h, Bool.not_true, ite_eq_right (by decide),
      Nat.min_eq_left (Nat.le_of_lt h), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [decide_eq_false h, Bool.not_false, ite_eq_left rfl,
      Nat.min_eq_right (Nat.le_of_not_lt h), BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem dre_cmov_a_val {a b : BitVec 64} {df : Bool} :
    (if X86.evalCond .a (computeSub .Q64 a b false df).2 then a else b) =
      BitVec.ofNat 64 (max a.toNat b.toNat) := by
  rw [evalCond, computeSub_Q64_cf_false, computeSub_Q64_zf_false]
  by_cases hlt : a.toNat < b.toNat
  · rw [decide_eq_true hlt, Bool.not_true, Bool.false_and, ite_eq_right (by decide),
      Nat.max_eq_right (Nat.le_of_lt hlt), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · by_cases heq : a = b
    · subst heq; simp
    · have hgt : b.toNat < a.toNat := by
        have hne' : a.toNat ≠ b.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
        omega
      rw [decide_eq_false hlt, decide_eq_false heq, Bool.not_false, Bool.and_self, ite_eq_left rfl,
        Nat.max_eq_left (Nat.le_of_lt hgt), BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Callee-saved registers, return slot, and bottom 8B stack padding for `default_read_to_end`. -/
private def dreSavedFrame (rsp0 retAddr : BitVec 64) (rb : X86Regs) : X86.SepProp :=
  X86.ptsToU64 (rsp0 - 8#64) .full (rb.readReg64 .rbp) ∗
  X86.ptsToU64 (rsp0 - 16#64) .full (rb.readReg64 .r15) ∗
  X86.ptsToU64 (rsp0 - 24#64) .full (rb.readReg64 .r14) ∗
  X86.ptsToU64 (rsp0 - 32#64) .full (rb.readReg64 .r13) ∗
  X86.ptsToU64 (rsp0 - 40#64) .full (rb.readReg64 .r12) ∗
  X86.ptsToU64 (rsp0 - 48#64) .full (rb.readReg64 .rbx) ∗
  X86.ptsToUninit (rsp0 - 136#64) 8 ∗
  X86.ptsToU64 rsp0 .full retAddr

/-- Local stack slots `[rbp-0x78 .. rbp-0x30)` (`rsp0 - 128 .. rsp0 - 48`, 80 bytes)
    holding `start_len`, `max_read_size`, `init_cap`, `probe_tag = 0`, `vecPtr`, and scratch/sret. -/
private def dreLocals (rsp0 : BitVec 64) (bsInitLen initCap : Nat)
    (maxRead vecPtr : BitVec 64) : X86.SepProp :=
  X86.ptsToU64 (rsp0 - 56#64) .full (BitVec.ofNat 64 bsInitLen) ∗
  X86.ptsToU64 (rsp0 - 64#64) .full maxRead ∗
  X86.ptsToU64 (rsp0 - 72#64) .full (BitVec.ofNat 64 initCap) ∗
  X86.ptsToU64 (rsp0 - 80#64) .full 0#64 ∗
  X86.ptsToU64 (rsp0 - 88#64) .full vecPtr ∗
  X86.ptsToUninit (rsp0 - 96#64) 8 ∗
  X86.ptsToUninit (rsp0 - 104#64) 8 ∗
  X86.ptsToUninit (rsp0 - 128#64) 24

/-- Owned `Vec<u8>` header + initialized bytes + uninitialized tail capacity. -/
private def dreVecState (vecPtr : BitVec 64) (cap : Nat) (bufPtr : BitVec 64)
    (acc : List (BitVec 8)) : X86.SepProp :=
  X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
  X86.ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
  X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 acc.length) ∗
  X86.ptsTo bufPtr .full acc ∗
  X86.ptsToUninit (bufPtr + BitVec.ofNat 64 acc.length) (cap - acc.length)

private theorem dreLocals_to_uninit80 (rsp0 : BitVec 64) (bsInitLen initCap : Nat)
    (maxRead vecPtr : BitVec 64) :
    dreLocals rsp0 bsInitLen initCap maxRead vecPtr ⊢ |==> X86.ptsToUninit (rsp0 - 128#64) 80 := by
  unfold dreLocals
  have u1 := ptsToU64_to_uninit (rsp0 - 56#64) (BitVec.ofNat 64 bsInitLen)
  have u2 := ptsToU64_to_uninit (rsp0 - 64#64) maxRead
  have u3 := ptsToU64_to_uninit (rsp0 - 72#64) (BitVec.ofNat 64 initCap)
  have u4 := ptsToU64_to_uninit (rsp0 - 80#64) 0#64
  have u5 := ptsToU64_to_uninit (rsp0 - 88#64) vecPtr
  have hLift :
      (|==> X86.ptsToUninit (rsp0 - 56#64) 8) ∗
      (|==> X86.ptsToUninit (rsp0 - 64#64) 8) ∗
      (|==> X86.ptsToUninit (rsp0 - 72#64) 8) ∗
      (|==> X86.ptsToUninit (rsp0 - 80#64) 8) ∗
      (|==> X86.ptsToUninit (rsp0 - 88#64) 8) ∗
      X86.ptsToUninit (rsp0 - 96#64) 8 ∗
      X86.ptsToUninit (rsp0 - 104#64) 8 ∗
      X86.ptsToUninit (rsp0 - 128#64) 24 ⊢
      |==> (X86.ptsToUninit (rsp0 - 128#64) 24 ∗
        X86.ptsToUninit (rsp0 - 104#64) 8 ∗
        X86.ptsToUninit (rsp0 - 96#64) 8 ∗
        X86.ptsToUninit (rsp0 - 88#64) 8 ∗
        X86.ptsToUninit (rsp0 - 80#64) 8 ∗
        X86.ptsToUninit (rsp0 - 72#64) 8 ∗
        X86.ptsToUninit (rsp0 - 64#64) 8 ∗
        X86.ptsToUninit (rsp0 - 56#64) 8) := by
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (((|==> X86.ptsToUninit (rsp0 - 56#64) 8) ∗
        (|==> X86.ptsToUninit (rsp0 - 64#64) 8) ∗
        (|==> X86.ptsToUninit (rsp0 - 72#64) 8) ∗
        (|==> X86.ptsToUninit (rsp0 - 80#64) 8) ∗
        (|==> X86.ptsToUninit (rsp0 - 88#64) 8)) ∗
        (X86.ptsToUninit (rsp0 - 96#64) 8 ∗ X86.ptsToUninit (rsp0 - 104#64) 8 ∗
         X86.ptsToUninit (rsp0 - 128#64) 24))) ?_
    have h5 : (|==> X86.ptsToUninit (rsp0 - 56#64) 8) ∗ (|==> X86.ptsToUninit (rsp0 - 64#64) 8) ∗
        (|==> X86.ptsToUninit (rsp0 - 72#64) 8) ∗ (|==> X86.ptsToUninit (rsp0 - 80#64) 8) ∗
        (|==> X86.ptsToUninit (rsp0 - 88#64) 8) ⊢
        |==> (X86.ptsToUninit (rsp0 - 56#64) 8 ∗ X86.ptsToUninit (rsp0 - 64#64) 8 ∗
          X86.ptsToUninit (rsp0 - 72#64) 8 ∗ X86.ptsToUninit (rsp0 - 80#64) 8 ∗
          X86.ptsToUninit (rsp0 - 88#64) 8) := by
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _)))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.bupd_sepConj _ _))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _)) ?_
      exact X86.bupd_sepConj _ _
    refine X86.Entails.trans (X86.sepConj_mono_left _ h5) ?_
    exact X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (by sep_perm))
  have m1 : X86.ptsToUninit (rsp0 - 128#64) 24 ∗ X86.ptsToUninit (rsp0 - 104#64) 8 ⊢
      X86.ptsToUninit (rsp0 - 128#64) 32 := by
    rw [← bv64_sub_add_sub rsp0 128#64 (BitVec.ofNat 64 24) 104#64 rfl]
    exact ptsToUninit_merge_exact (Nat.le_trans (by decide) le256_pow64)
  have m2 : X86.ptsToUninit (rsp0 - 128#64) 32 ∗ X86.ptsToUninit (rsp0 - 96#64) 8 ⊢
      X86.ptsToUninit (rsp0 - 128#64) 40 := by
    rw [← bv64_sub_add_sub rsp0 128#64 (BitVec.ofNat 64 32) 96#64 rfl]
    exact ptsToUninit_merge_exact (Nat.le_trans (by decide) le256_pow64)
  have m3 : X86.ptsToUninit (rsp0 - 128#64) 40 ∗ X86.ptsToUninit (rsp0 - 88#64) 8 ⊢
      X86.ptsToUninit (rsp0 - 128#64) 48 := by
    rw [← bv64_sub_add_sub rsp0 128#64 (BitVec.ofNat 64 40) 88#64 rfl]
    exact ptsToUninit_merge_exact (Nat.le_trans (by decide) le256_pow64)
  have m4 : X86.ptsToUninit (rsp0 - 128#64) 48 ∗ X86.ptsToUninit (rsp0 - 80#64) 8 ⊢
      X86.ptsToUninit (rsp0 - 128#64) 56 := by
    rw [← bv64_sub_add_sub rsp0 128#64 (BitVec.ofNat 64 48) 80#64 rfl]
    exact ptsToUninit_merge_exact (Nat.le_trans (by decide) le256_pow64)
  have m5 : X86.ptsToUninit (rsp0 - 128#64) 56 ∗ X86.ptsToUninit (rsp0 - 72#64) 8 ⊢
      X86.ptsToUninit (rsp0 - 128#64) 64 := by
    rw [← bv64_sub_add_sub rsp0 128#64 (BitVec.ofNat 64 56) 72#64 rfl]
    exact ptsToUninit_merge_exact (Nat.le_trans (by decide) le256_pow64)
  have m6 : X86.ptsToUninit (rsp0 - 128#64) 64 ∗ X86.ptsToUninit (rsp0 - 64#64) 8 ⊢
      X86.ptsToUninit (rsp0 - 128#64) 72 := by
    rw [← bv64_sub_add_sub rsp0 128#64 (BitVec.ofNat 64 64) 64#64 rfl]
    exact ptsToUninit_merge_exact (Nat.le_trans (by decide) le256_pow64)
  have m7 : X86.ptsToUninit (rsp0 - 128#64) 72 ∗ X86.ptsToUninit (rsp0 - 56#64) 8 ⊢
      X86.ptsToUninit (rsp0 - 128#64) 80 := by
    rw [← bv64_sub_add_sub rsp0 128#64 (BitVec.ofNat 64 72) 56#64 rfl]
    exact ptsToUninit_merge_exact (Nat.le_trans (by decide) le256_pow64)
  have hMerge :
      X86.ptsToUninit (rsp0 - 128#64) 24 ∗ X86.ptsToUninit (rsp0 - 104#64) 8 ∗
      X86.ptsToUninit (rsp0 - 96#64) 8 ∗ X86.ptsToUninit (rsp0 - 88#64) 8 ∗
      X86.ptsToUninit (rsp0 - 80#64) 8 ∗ X86.ptsToUninit (rsp0 - 72#64) 8 ∗
      X86.ptsToUninit (rsp0 - 64#64) 8 ∗ X86.ptsToUninit (rsp0 - 56#64) 8 ⊢
      X86.ptsToUninit (rsp0 - 128#64) 80 := by
    refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rsp0 - 128#64) 24 ∗ X86.ptsToUninit (rsp0 - 104#64) 8) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ m1) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rsp0 - 128#64) 32 ∗ X86.ptsToUninit (rsp0 - 96#64) 8) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ m2) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rsp0 - 128#64) 40 ∗ X86.ptsToUninit (rsp0 - 88#64) 8) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ m3) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rsp0 - 128#64) 48 ∗ X86.ptsToUninit (rsp0 - 80#64) 8) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ m4) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rsp0 - 128#64) 56 ∗ X86.ptsToUninit (rsp0 - 72#64) 8) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ m5) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rsp0 - 128#64) 64 ∗ X86.ptsToUninit (rsp0 - 64#64) 8) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ m6) m7
  refine X86.Entails.trans (X86.sepConj_mono u1 (X86.sepConj_mono u2 (X86.sepConj_mono u3
    (X86.sepConj_mono u4 (X86.sepConj_mono u5 (X86.Entails.refl _)))))) ?_
  exact X86.Entails.trans hLift (X86.bupd_mono hMerge)

private theorem dre_epilogue_272 {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {retAddr rsp0 : BitVec 64} {cap n : Nat}
    {rb0 rb : X86Regs} {Post : X86.SepProp}
    (hReal : codeAtomRealizesSlice defaultReadAtom pl slice = true)
    (hNoExt : ∀ off < defaultReadAtom.bytes.length,
      runCfg.prog.externAt? (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 off) = none)
    (h136 : 136 ≤ cap) (hCapLe64 : cap ≤ 2 ^ 64)
    (hRsp0 : rb0.readReg64 .rsp = rsp0) (hDf0 : rb0.rflags.df = false)
    (hRsp : rb.readReg64 .rsp = rsp0 - 136#64)
    (hRax : rb.readReg64 .rax = 0#64)
    (hR14 : rb.readReg64 .r14 = BitVec.ofNat 64 n)
    (hDf : rb.rflags.df = false) :
    X86.Reaches runCfg (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x272)
      (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ X86.regsOwn rb ∗
       dreSavedFrame rsp0 retAddr rb0 ∗
       X86.ptsToUninit (rsp0 - 128#64) 80 ∗
       X86.stackBytes (rsp0 - 136#64) (cap - 136) ∗ Post)
      (fun pc' =>
        X86.bupd (⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Ret2Cc rb0 rbOut⌝ ∗
          X86.regsOwn rbOut ∗
          X86.retSlot rsp0 retAddr ∗
          X86.stackBytes rsp0 cap ∗
          ⌜readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 n)]⌝ ∗ Post)) := by
  have hNoExt' : ∀ off < 721,
      runCfg.prog.externAt? (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 off) = none :=
    fun off hlt => hNoExt off (by rw [dreAtom_bytes_len]; exact hlt)
  -- 0x272: mov rdx, r14 (4c 89 f2)
  have h272 := step_mov_reg64_reg64 (cfg := runCfg)
    (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x272)
    (bs := [0x4c#8, 0x89#8, 0xf2#8]) (dst := .rdx) (src := .r14) (rb := rb)
    (hNoExt' 0x272 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x272 3 [0x4c#8, 0x89#8, 0xf2#8] (by decide) (by decide) (by decide))
    h272 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x275: add rsp, 0x58 (48 83 c4 58)
  have h275 := step_add_reg64_imm (cfg := runCfg)
    (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x275)
    (bs := [0x48#8, 0x83#8, 0xc4#8, 0x58#8]) (r := .rsp) (imm := 0x58#64)
    (rb := rb.writeReg64 .rdx (rb.readReg64 .r14))
    (hNoExt' 0x275 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x275 4 [0x48#8, 0x83#8, 0xc4#8, 0x58#8] (by decide) (by decide) (by decide))
    h275 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb279 hrb279 => ?_
  have hRsp279 : rb279.readReg64 .rsp = rsp0 - 48#64 := by
    rw [hrb279, readReg64_setRFlags, readReg64_writeReg64_self,
      readReg64_writeReg64_of_ne _ (by decide), hRsp]
    exact bv64_sub_add_sub rsp0 136#64 0x58#64 48#64 rfl
  have hRax279 : rb279.readReg64 .rax = 0#64 := by
    rw [hrb279, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), hRax]
  have hRdx279 : rb279.readReg64 .rdx = BitVec.ofNat 64 n := by
    rw [hrb279, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_self, hR14]
  have hDf279 : rb279.rflags.df = false := by
    rw [hrb279, rflags_setRFlags, rflags_df_computeAdd, rflags_writeReg64]; exact hDf
  refine X86.Reaches.mono_pre (by unfold dreSavedFrame; sep_perm) ?_
  -- 0x279..0x282: pop rbx, r12, r13, r14, r15, rbp
  have h279 := X86.step_pop_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x279)
    (bs := [0x5b#8]) (dst := .rbx) (rb := rb279) (v := rb0.readReg64 .rbx) (q := .full)
    (hNoExt' 0x279 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h279
  rw [hRsp279, bv64_sub_add_sub rsp0 48#64 8#64 40#64 rfl] at h279
  refine step_bind_c (dre_code hReal 0x279 1 [0x5b#8] (by decide) (by decide) (by decide)) h279 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  have h27a := X86.step_pop_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x27a)
    (bs := [0x41#8, 0x5c#8]) (dst := .r12)
    (rb := (rb279.writeReg64 .rsp (rsp0 - 40#64)).writeReg64 .rbx (rb0.readReg64 .rbx))
    (v := rb0.readReg64 .r12) (q := .full) (hNoExt' 0x27a (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h27a
  rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self,
    bv64_sub_add_sub rsp0 40#64 8#64 32#64 rfl] at h27a
  refine step_bind_c (dre_code hReal 0x27a 2 [0x41#8, 0x5c#8] (by decide) (by decide) (by decide)) h27a (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb_pair fun rb27c hrb27c => ?_
  have hRsp27c : rb27c.readReg64 .rsp = rsp0 - 32#64 := by
    rw [hrb27c, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]
  have h27c := X86.step_pop_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x27c)
    (bs := [0x41#8, 0x5d#8]) (dst := .r13) (rb := rb27c) (v := rb0.readReg64 .r13) (q := .full)
    (hNoExt' 0x27c (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h27c
  rw [hRsp27c, bv64_sub_add_sub rsp0 32#64 8#64 24#64 rfl] at h27c
  refine step_bind_c (dre_code hReal 0x27c 2 [0x41#8, 0x5d#8] (by decide) (by decide) (by decide)) h27c (by sep_perm) ?_
  rw [bv64_add_ofNat]
  have h27e := X86.step_pop_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x27e)
    (bs := [0x41#8, 0x5e#8]) (dst := .r14)
    (rb := (rb27c.writeReg64 .rsp (rsp0 - 24#64)).writeReg64 .r13 (rb0.readReg64 .r13))
    (v := rb0.readReg64 .r14) (q := .full) (hNoExt' 0x27e (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h27e
  rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self,
    bv64_sub_add_sub rsp0 24#64 8#64 16#64 rfl] at h27e
  refine step_bind_c (dre_code hReal 0x27e 2 [0x41#8, 0x5e#8] (by decide) (by decide) (by decide)) h27e (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb_pair fun rb280 hrb280 => ?_
  have hRsp280 : rb280.readReg64 .rsp = rsp0 - 16#64 := by
    rw [hrb280, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]
  have h280 := X86.step_pop_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x280)
    (bs := [0x41#8, 0x5f#8]) (dst := .r15) (rb := rb280) (v := rb0.readReg64 .r15) (q := .full)
    (hNoExt' 0x280 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h280
  rw [hRsp280, bv64_sub_add_sub rsp0 16#64 8#64 8#64 rfl] at h280
  refine step_bind_c (dre_code hReal 0x280 2 [0x41#8, 0x5f#8] (by decide) (by decide) (by decide)) h280 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  have h282 := X86.step_pop_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x282)
    (bs := [0x5d#8]) (dst := .rbp)
    (rb := (rb280.writeReg64 .rsp (rsp0 - 8#64)).writeReg64 .r15 (rb0.readReg64 .r15))
    (v := rb0.readReg64 .rbp) (q := .full) (hNoExt' 0x282 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h282
  rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self,
    bv64_sub_add_cancel rsp0 8#64] at h282
  refine step_bind_c (dre_code hReal 0x282 1 [0x5d#8] (by decide) (by decide) (by decide)) h282 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb_pair fun rb283 hrb283 => ?_
  have hReasm :
      X86.ptsToUninit (rsp0 - 136#64) 8 ∗
      X86.ptsToUninit (rsp0 - 128#64) 80 ∗
      X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
      X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
      X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
      X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
      X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
      X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
      X86.stackBytes (rsp0 - 136#64) (cap - 136) ⊢ |==> X86.stackBytes rsp0 cap := by
    have hu1 := ptsToU64_to_uninit (rsp0 - 48#64) (rb0.readReg64 .rbx)
    have hu2 := ptsToU64_to_uninit (rsp0 - 40#64) (rb0.readReg64 .r12)
    have hu3 := ptsToU64_to_uninit (rsp0 - 32#64) (rb0.readReg64 .r13)
    have hu4 := ptsToU64_to_uninit (rsp0 - 24#64) (rb0.readReg64 .r14)
    have hu5 := ptsToU64_to_uninit (rsp0 - 16#64) (rb0.readReg64 .r15)
    have hu6 := ptsToU64_to_uninit (rsp0 - 8#64) (rb0.readReg64 .rbp)
    have h6 : X86.ptsToUninit (rsp0 - 136#64) 8 ∗ X86.ptsToUninit (rsp0 - 128#64) 80 ∗
        X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ⊢ |==> X86.ptsToUninit (rsp0 - 136#64) 136 := by
      have m0 : X86.ptsToUninit (rsp0 - 136#64) 8 ∗ X86.ptsToUninit (rsp0 - 128#64) 80 ⊢
          X86.ptsToUninit (rsp0 - 136#64) 88 := by
        rw [← bv64_sub_add_sub rsp0 136#64 (BitVec.ofNat 64 8) 128#64 rfl]
        exact ptsToUninit_merge_exact (Nat.le_trans (by decide) le256_pow64)
      have m1 : X86.ptsToUninit (rsp0 - 136#64) 88 ∗ X86.ptsToUninit (rsp0 - 48#64) 8 ⊢
          X86.ptsToUninit (rsp0 - 136#64) 96 := by
        rw [← bv64_sub_add_sub rsp0 136#64 (BitVec.ofNat 64 88) 48#64 rfl]
        exact ptsToUninit_merge_exact (Nat.le_trans (by decide) le256_pow64)
      have m2 : X86.ptsToUninit (rsp0 - 136#64) 96 ∗ X86.ptsToUninit (rsp0 - 40#64) 8 ⊢
          X86.ptsToUninit (rsp0 - 136#64) 104 := by
        rw [← bv64_sub_add_sub rsp0 136#64 (BitVec.ofNat 64 96) 40#64 rfl]
        exact ptsToUninit_merge_exact (Nat.le_trans (by decide) le256_pow64)
      have m3 : X86.ptsToUninit (rsp0 - 136#64) 104 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ⊢
          X86.ptsToUninit (rsp0 - 136#64) 112 := by
        rw [← bv64_sub_add_sub rsp0 136#64 (BitVec.ofNat 64 104) 32#64 rfl]
        exact ptsToUninit_merge_exact (Nat.le_trans (by decide) le256_pow64)
      have m4 : X86.ptsToUninit (rsp0 - 136#64) 112 ∗ X86.ptsToUninit (rsp0 - 24#64) 8 ⊢
          X86.ptsToUninit (rsp0 - 136#64) 120 := by
        rw [← bv64_sub_add_sub rsp0 136#64 (BitVec.ofNat 64 112) 24#64 rfl]
        exact ptsToUninit_merge_exact (Nat.le_trans (by decide) le256_pow64)
      have m5 : X86.ptsToUninit (rsp0 - 136#64) 120 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ⊢
          X86.ptsToUninit (rsp0 - 136#64) 128 := by
        rw [← bv64_sub_add_sub rsp0 136#64 (BitVec.ofNat 64 120) 16#64 rfl]
        exact ptsToUninit_merge_exact (Nat.le_trans (by decide) le256_pow64)
      have m6 : X86.ptsToUninit (rsp0 - 136#64) 128 ∗ X86.ptsToUninit (rsp0 - 8#64) 8 ⊢
          X86.ptsToUninit (rsp0 - 136#64) 136 := by
        rw [← bv64_sub_add_sub rsp0 136#64 (BitVec.ofNat 64 128) 8#64 rfl]
        exact ptsToUninit_merge_exact (Nat.le_trans (by decide) le256_pow64)
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsToUninit (rsp0 - 136#64) 8 ∗ X86.ptsToUninit (rsp0 - 128#64) 80) ∗
          X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
          X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
          X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
          X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
          X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
          X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp))) ?_
      refine X86.Entails.trans (X86.sepConj_mono m0 (X86.sepConj_mono hu1 (X86.sepConj_mono hu2
        (X86.sepConj_mono hu3 (X86.sepConj_mono hu4 (X86.sepConj_mono hu5 hu6)))))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.bupd_sepConj _ _)))))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _))))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _)))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.bupd_sepConj _ _))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _)) ?_
      refine X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono ?_)
      refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rsp0 - 136#64) 88 ∗ X86.ptsToUninit (rsp0 - 48#64) 8) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ m1) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rsp0 - 136#64) 96 ∗ X86.ptsToUninit (rsp0 - 40#64) 8) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ m2) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rsp0 - 136#64) 104 ∗ X86.ptsToUninit (rsp0 - 32#64) 8) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ m3) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rsp0 - 136#64) 112 ∗ X86.ptsToUninit (rsp0 - 24#64) 8) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ m4) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rsp0 - 136#64) 120 ∗ X86.ptsToUninit (rsp0 - 16#64) 8) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ m5) m6
    have hJoin := X86.stackBytes_join_entails (rsp := rsp0) (cap := cap) (frame := 136) h136 hCapLe64
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsToUninit (rsp0 - 136#64) 8 ∗ X86.ptsToUninit (rsp0 - 128#64) 80 ∗
        X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
        X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp)) ∗
        X86.stackBytes (rsp0 - 136#64) (cap - 136))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ h6) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
    exact X86.bupd_mono (X86.Entails.trans (by sep_perm) hJoin)
  have hret := ret_sysv6Ret2 (runCfg := runCfg) (base := pl.atomAddr defaultReadAtom.id)
    (retAddr := retAddr) (off := 0x283) (cap := cap) (rb0 := rb0) (rb := rb283)
    (r0 := 0#64) (r1 := BitVec.ofNat 64 n) (Post := Post)
    (hNoExt' 0x283 (by decide))
    (by rw [hrb283, hRsp0, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self])
    (by rw [hrb283, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      hrb280, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      hrb27c, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_self])
    (by rw [hrb283, readReg64_writeReg64_self])
    (by rw [hrb283, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      hrb280, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      hrb27c, readReg64_writeReg64_self])
    (by rw [hrb283, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      hrb280, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_self])
    (by rw [hrb283, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      hrb280, readReg64_writeReg64_self])
    (by rw [hrb283, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_self])
    (by rw [hrb283, hDf0, rflags_writeReg64, rflags_writeReg64, rflags_writeReg64, rflags_writeReg64,
      hrb280, rflags_writeReg64, rflags_writeReg64, rflags_writeReg64, rflags_writeReg64,
      hrb27c, rflags_writeReg64, rflags_writeReg64, rflags_writeReg64, rflags_writeReg64]; exact hDf279)
    (by rw [hrb283, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      hrb280, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      hrb27c, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hRax279])
    (by rw [hrb283, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      hrb280, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      hrb27c, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hRdx279])
  rw [hRsp0] at hret
  have hcode283 := dre_code hReal 0x283 1 [0xc3#8] (by decide) (by decide) (by decide)
  refine X86.Reaches.bupd_left ?_ hret
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsToUninit (rsp0 - 136#64) 8 ∗ X86.ptsToUninit (rsp0 - 128#64) 80 ∗
      X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
      X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
      X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
      X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
      X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
      X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
      X86.stackBytes (rsp0 - 136#64) (cap - 136)) ∗
      (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ X86.regsOwn rb283 ∗
       X86.ptsToU64 rsp0 .full retAddr ∗ Post))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hReasm) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
  exact X86.bupd_mono (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hcode283)) (by sep_perm))

private theorem dre_exit_284 {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {retAddr rsp0 vecPtr maxRead : BitVec 64}
    {cap bsInitLen initCap readLen : Nat}
    {rb0 rb : X86Regs} {Post : X86.SepProp}
    (hReal : codeAtomRealizesSlice defaultReadAtom pl slice = true)
    (hNoExt : ∀ off < defaultReadAtom.bytes.length,
      runCfg.prog.externAt? (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 off) = none)
    (h136 : 136 ≤ cap) (hCapLe64 : cap ≤ 2 ^ 64)
    (hTotLt : bsInitLen + readLen < 2 ^ 64)
    (hRsp0 : rb0.readReg64 .rsp = rsp0) (hDf0 : rb0.rflags.df = false)
    (hRsp : rb.readReg64 .rsp = rsp0 - 136#64)
    (hRbp : rb.readReg64 .rbp = rsp0 - 8#64)
    (hR13 : rb.readReg64 .r13 = BitVec.ofNat 64 (bsInitLen + readLen))
    (hDf : rb.rflags.df = false) :
    X86.Reaches runCfg (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x284)
      (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ X86.regsOwn rb ∗
       dreSavedFrame rsp0 retAddr rb0 ∗
       dreLocals rsp0 bsInitLen initCap maxRead vecPtr ∗
       X86.stackBytes (rsp0 - 136#64) (cap - 136) ∗ Post)
      (fun pc' =>
        X86.bupd (⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Ret2Cc rb0 rbOut⌝ ∗
          X86.regsOwn rbOut ∗
          X86.retSlot rsp0 retAddr ∗
          X86.stackBytes rsp0 cap ∗
          ⌜readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 readLen)]⌝ ∗ Post)) := by
  have hNoExt' : ∀ off < 721,
      runCfg.prog.externAt? (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 off) = none :=
    fun off hlt => hNoExt off (by rw [dreAtom_bytes_len]; exact hlt)
  refine X86.Reaches.mono_pre (by unfold dreLocals; sep_perm) ?_
  -- 0x284: sub r13, [rbp-0x30] (4c 2b 6d d0)
  have h284 := step_sub_reg64_mem64 (cfg := runCfg)
    (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x284)
    (disp := -0x30#64) (bs := [0x4c#8, 0x2b#8, 0x6d#8, 0xd0#8]) (dst := .r13) (base := .rbp)
    (rb := rb) (q := .full) (v := BitVec.ofNat 64 bsInitLen)
    (hNoExt' 0x284 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h284
  rw [hRbp, bv64_sub_add_sub rsp0 8#64 (-0x30#64) 56#64 rfl] at h284
  refine step_bind_c (dre_code hReal 0x284 4 [0x4c#8, 0x2b#8, 0x6d#8, 0xd0#8] (by decide) (by decide) (by decide))
    h284 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb_pair fun rb288 hrb288 => ?_
  have hR13288 : rb288.readReg64 .r13 = BitVec.ofNat 64 readLen := by
    rw [hrb288, readReg64_setRFlags, readReg64_writeReg64_self, computeSub_Q64_val, hR13,
      bv64_sub_ofNat (Nat.le_add_right bsInitLen readLen) hTotLt, Nat.add_sub_cancel_left]
  -- 0x288: xor eax, eax (31 c0)
  have h288 := step_xor_reg32_self (cfg := runCfg)
    (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x288)
    (bs := [0x31#8, 0xc0#8]) (r := .rax) (rb := rb288)
    (hNoExt' 0x288 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure_c (dre_code hReal 0x288 2 [0x31#8, 0xc0#8] (by decide) (by decide) (by decide))
    h288 (by sep_perm) fun rb28a hrb28a => ?_
  rw [bv64_add_ofNat]
  -- 0x28a: mov r14, r13 (4d 89 ee)
  have h28a := step_mov_reg64_reg64 (cfg := runCfg)
    (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x28a)
    (bs := [0x4d#8, 0x89#8, 0xee#8]) (dst := .r14) (src := .r13) (rb := rb28a)
    (hNoExt' 0x28a (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x28a 3 [0x4d#8, 0x89#8, 0xee#8] (by decide) (by decide) (by decide))
    h28a (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x28d: jmp 0x272 (eb e3)
  have h28d := step_jmp_rel (cfg := runCfg)
    (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x28d)
    (disp := 0xffffffffffffffe3#64) (bs := [0xeb#8, 0xe3#8])
    (rb := rb28a.writeReg64 .r14 (rb28a.readReg64 .r13))
    (hNoExt' 0x28d (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x28d 2 [0xeb#8, 0xe3#8] (by decide) (by decide) (by decide))
    h28d (by sep_perm) ?_
  dsimp only [List.length]
  rw [bv64_add_add_const (pl.atomAddr defaultReadAtom.id) (BitVec.ofNat 64 0x28d) (BitVec.ofNat 64 2)
    0xffffffffffffffe3#64 (BitVec.ofNat 64 0x272) rfl]
  have hepi := dre_epilogue_272 (runCfg := runCfg) (pl := pl) (slice := slice)
    (retAddr := retAddr) (rsp0 := rsp0) (cap := cap) (n := readLen) (rb0 := rb0)
    (rb := rb28a.writeReg64 .r14 (rb28a.readReg64 .r13)) (Post := Post)
    hReal hNoExt h136 hCapLe64 hRsp0 hDf0
    (by rw [readReg64_writeReg64_of_ne _ (by decide), ← readReg64_of_agree0 hrb28a,
      readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hrb288,
      readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hRsp])
    (by rw [readReg64_writeReg64_of_ne _ (by decide), ← readReg64_of_agree0 hrb28a,
      readReg64_setRFlags, readReg64_writeReg64_self])
    (by rw [readReg64_writeReg64_self, ← readReg64_of_agree0 hrb28a,
      readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hR13288])
    (by rw [rflags_writeReg64, ← rflags_df_of_agree_af hrb28a, rflags_setRFlags, computeLogicFlags_df,
      hrb288, rflags_setRFlags, rflags_df_computeSub]; exact hDf)
  have hUn80 := dreLocals_to_uninit80 rsp0 bsInitLen initCap maxRead vecPtr
  refine X86.Reaches.bupd_left ?_ hepi
  refine X86.Entails.trans (by unfold dreLocals; sep_perm :
    _ ⊢ (dreLocals rsp0 bsInitLen initCap maxRead vecPtr ∗
      (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗
       X86.regsOwn (rb28a.writeReg64 .r14 (rb28a.readReg64 .r13)) ∗
       dreSavedFrame rsp0 retAddr rb0 ∗
       X86.stackBytes (rsp0 - 136#64) (cap - 136) ∗ Post))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hUn80) ?_
  exact X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (by sep_perm))

private theorem dre_exit_28f {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {retAddr rsp0 : BitVec 64}
    {cap : Nat} {rb0 rb : X86Regs} {Post : X86.SepProp}
    (hReal : codeAtomRealizesSlice defaultReadAtom pl slice = true)
    (hNoExt : ∀ off < defaultReadAtom.bytes.length,
      runCfg.prog.externAt? (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 off) = none)
    (h136 : 136 ≤ cap) (hCapLe64 : cap ≤ 2 ^ 64)
    (hRsp0 : rb0.readReg64 .rsp = rsp0) (hDf0 : rb0.rflags.df = false)
    (hRsp : rb.readReg64 .rsp = rsp0 - 136#64) (hDf : rb.rflags.df = false) :
    X86.Reaches runCfg (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x28f)
      (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ X86.regsOwn rb ∗
       dreSavedFrame rsp0 retAddr rb0 ∗
       X86.ptsToUninit (rsp0 - 128#64) 80 ∗
       X86.stackBytes (rsp0 - 136#64) (cap - 136) ∗ Post)
      (fun pc' =>
        X86.bupd (⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Ret2Cc rb0 rbOut⌝ ∗
          X86.regsOwn rbOut ∗
          X86.retSlot rsp0 retAddr ∗
          X86.stackBytes rsp0 cap ∗
          ⌜readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 0#64, .int .w64 0#64]⌝ ∗ Post)) := by
  have hNoExt' : ∀ off < 721,
      runCfg.prog.externAt? (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 off) = none :=
    fun off hlt => hNoExt off (by rw [dreAtom_bytes_len]; exact hlt)
  -- 0x28f: xor r14d, r14d (45 31 f6)
  have h28f := step_xor_reg32_self (cfg := runCfg)
    (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x28f)
    (bs := [0x45#8, 0x31#8, 0xf6#8]) (r := .r14) (rb := rb)
    (hNoExt' 0x28f (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure_c (dre_code hReal 0x28f 3 [0x45#8, 0x31#8, 0xf6#8] (by decide) (by decide) (by decide))
    h28f (by sep_perm) fun rb292 hrb292 => ?_
  rw [bv64_add_ofNat]
  -- 0x292: xor eax, eax (31 c0)
  have h292 := step_xor_reg32_self (cfg := runCfg)
    (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x292)
    (bs := [0x31#8, 0xc0#8]) (r := .rax) (rb := rb292)
    (hNoExt' 0x292 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure_c (dre_code hReal 0x292 2 [0x31#8, 0xc0#8] (by decide) (by decide) (by decide))
    h292 (by sep_perm) fun rb294 hrb294 => ?_
  rw [bv64_add_ofNat]
  -- 0x294: jmp 0x272 (eb dc)
  have h294 := step_jmp_rel (cfg := runCfg)
    (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x294)
    (disp := 0xffffffffffffffdc#64) (bs := [0xeb#8, 0xdc#8]) (rb := rb294)
    (hNoExt' 0x294 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x294 2 [0xeb#8, 0xdc#8] (by decide) (by decide) (by decide))
    h294 (by sep_perm) ?_
  dsimp only [List.length]
  rw [bv64_add_add_const (pl.atomAddr defaultReadAtom.id) (BitVec.ofNat 64 0x294) (BitVec.ofNat 64 2)
    0xffffffffffffffdc#64 (BitVec.ofNat 64 0x272) rfl]
  refine X86.Reaches.mono_pre (by sep_perm)
    (dre_epilogue_272 (runCfg := runCfg) (pl := pl) (slice := slice)
      (retAddr := retAddr) (rsp0 := rsp0) (cap := cap) (n := 0) (rb0 := rb0) (rb := rb294) (Post := Post)
      hReal hNoExt h136 hCapLe64 hRsp0 hDf0
      (by rw [← readReg64_of_agree0 hrb294, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
        ← readReg64_of_agree0 hrb292, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hRsp])
      (by rw [← readReg64_of_agree0 hrb294, readReg64_setRFlags, readReg64_writeReg64_self])
      (by rw [← readReg64_of_agree0 hrb294, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
        ← readReg64_of_agree0 hrb292, readReg64_setRFlags, readReg64_writeReg64_self])
      (by rw [← rflags_df_of_agree_af hrb294, rflags_setRFlags, computeLogicFlags_df,
        ← rflags_df_of_agree_af hrb292, rflags_setRFlags, computeLogicFlags_df]; exact hDf))

private def dreFinalPost (retAddr rsp0 vecPtr : BitVec 64) (cap : Nat)
    (bsInit readBytes : List (BitVec 8)) (rb0 : X86Regs)
    (Q : Nat → BitVec 64 → X86.SepProp) : BitVec 64 → X86.SepProp :=
  fun pc' =>
    X86.bupd (⌜pc' = retAddr⌝ ∗
    ∃ₛ rbOut : X86Regs,
      ⌜SysvPreserved sysv6Ret2Cc rb0 rbOut⌝ ∗
      X86.regsOwn rbOut ∗
      X86.retSlot rsp0 retAddr ∗
      X86.stackBytes rsp0 cap ∗
      ∃ₛ vecCap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 readBytes.length)] ∧
          bsInit.length + readBytes.length ≤ vecCap ∧ vecCap < 2 ^ 64⌝ ∗
        X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 vecCap) ∗
        X86.ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
        X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bsInit.length + readBytes.length)) ∗
        X86.ptsTo bufPtr .full (bsInit ++ readBytes) ∗
        X86.ptsToUninit (bufPtr + BitVec.ofNat 64 (bsInit.length + readBytes.length))
          (vecCap - (bsInit.length + readBytes.length)) ∗
        Q vecCap bufPtr)

private theorem dre_pack_final {retAddr rsp0 vecPtr bufPtr pc' : BitVec 64}
    {cap vecCap : Nat} {bsInit readBytes : List (BitVec 8)} {rb0 : X86Regs}
    {Q : Nat → BitVec 64 → X86.SepProp}
    (hle : bsInit.length + readBytes.length ≤ vecCap) (hlt : vecCap < 2 ^ 64) :
    X86.bupd (⌜pc' = retAddr⌝ ∗
      ∃ₛ rbOut : X86Regs,
        ⌜SysvPreserved sysv6Ret2Cc rb0 rbOut⌝ ∗
        X86.regsOwn rbOut ∗
        X86.retSlot rsp0 retAddr ∗
        X86.stackBytes rsp0 cap ∗
        ⌜readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 readBytes.length)]⌝ ∗
        dreVecState vecPtr vecCap bufPtr (bsInit ++ readBytes) ∗ Q vecCap bufPtr) ⊢
    dreFinalPost retAddr rsp0 vecPtr cap bsInit readBytes rb0 Q pc' := by
  unfold dreFinalPost dreVecState
  refine X86.bupd_mono (X86.sepConj_mono_right _ (X86.sepExists_elim fun rbOut =>
    X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)))
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.pure_sepConj_elim_left fun hRet => ?_))))
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ vecCap)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ bufPtr)
  refine X86.pure_sepConj_intro_left ⟨hRet, hle, hlt⟩ ?_
  simp only [List.length_append]
  sep_perm

private theorem dre_read_117 {runCfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {slice : List (BitVec 8)} {retAddr rsp0 vecPtr bufPtr maxRead : BitVec 64}
    {cap stackCap initCap calleeStack : Nat}
    {bsInit readBytes acc rem : List (BitVec 8)}
    {rb0 rb : X86Regs}
    (stream : DefaultReadStream runCfg pl ctx vecPtr calleeStack)
    (hReal : codeAtomRealizesSlice defaultReadAtom pl slice = true)
    (hNoExt : ∀ off < defaultReadAtom.bytes.length,
      runCfg.prog.externAt? (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 off) = none)
    (hReadDef : pl.isUndefWeakTarget (.sym "read" false) = false)
    (hReadGot : ctx ⊢ GotSlotFrozen pl (.sym "read" false))
    (h136 : 136 ≤ stackCap) (hCapLe64 : stackCap ≤ 2 ^ 64)
    (hCapCallee : calleeStack + 144 ≤ stackCap)
    (hAlign136 : X86.rspAligned16 (rsp0 - 136#64)) (hRsp136Ge8 : 8 ≤ (rsp0 - 136#64).toNat)
    (hRsp0 : rb0.readReg64 .rsp = rsp0) (hDf0 : rb0.rflags.df = false)
    (hAccRem : acc ++ rem = bsInit ++ readBytes)
    (hInitLeAcc : bsInit.length ≤ acc.length)
    (hAccLtCap : acc.length < cap) (hCapLt : cap < 2 ^ 64)
    (hTotLt : bsInit.length + readBytes.length < 2 ^ 64)
    (hMaxPos : 0 < maxRead.toNat)
    (hRsp : rb.readReg64 .rsp = rsp0 - 136#64)
    (hRbp : rb.readReg64 .rbp = rsp0 - 8#64)
    (hRbx : rb.readReg64 .rbx = BitVec.ofNat 64 cap)
    (hR12 : rb.readReg64 .r12 = vecPtr)
    (hR13 : rb.readReg64 .r13 = BitVec.ofNat 64 acc.length)
    (hR14 : rb.readReg64 .r14 = BitVec.ofNat 64 initCap)
    (hR15 : rb.readReg64 .r15 = bufPtr)
    (hDf : rb.rflags.df = false)
    (k0xd5 : ∀ (n : Nat) (rbNext : X86Regs),
      0 < n → n ≤ rem.length → acc.length + n = cap →
      rbNext.readReg64 .rsp = rsp0 - 136#64 →
      rbNext.readReg64 .rbp = rsp0 - 8#64 →
      rbNext.readReg64 .rsi = BitVec.ofNat 64 cap →
      rbNext.readReg64 .r12 = vecPtr →
      rbNext.readReg64 .r13 = BitVec.ofNat 64 (acc.length + n) →
      rbNext.readReg64 .r14 = BitVec.ofNat 64 initCap →
      rbNext.rflags.df = false →
      X86.Reaches runCfg (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xd5)
        (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ ctx ∗ X86.regsOwn rbNext ∗
         dreSavedFrame rsp0 retAddr rb0 ∗
         dreLocals rsp0 bsInit.length initCap 0xffffffffffffffff#64 vecPtr ∗
         X86.stackBytes (rsp0 - 136#64) (stackCap - 136) ∗
         dreVecState vecPtr cap bufPtr (acc ++ rem.take n) ∗
         stream.inv cap bufPtr (acc ++ rem.take n) (rem.drop n))
        (dreFinalPost retAddr rsp0 vecPtr stackCap bsInit readBytes rb0
          (fun c p => stream.inv c p (bsInit ++ readBytes) [])))
    (k0x105 : ∀ (n : Nat) (rbNext : X86Regs),
      0 < n → n ≤ rem.length → acc.length + n < cap →
      rbNext.readReg64 .rsp = rsp0 - 136#64 →
      rbNext.readReg64 .rbp = rsp0 - 8#64 →
      rbNext.readReg64 .rsi = BitVec.ofNat 64 cap →
      rbNext.readReg64 .r12 = vecPtr →
      rbNext.readReg64 .r13 = BitVec.ofNat 64 (acc.length + n) →
      rbNext.readReg64 .r14 = BitVec.ofNat 64 initCap →
      rbNext.rflags.df = false →
      X86.Reaches runCfg (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x105)
        (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ ctx ∗ X86.regsOwn rbNext ∗
         dreSavedFrame rsp0 retAddr rb0 ∗
         dreLocals rsp0 bsInit.length initCap 0xffffffffffffffff#64 vecPtr ∗
         X86.stackBytes (rsp0 - 136#64) (stackCap - 136) ∗
         dreVecState vecPtr cap bufPtr (acc ++ rem.take n) ∗
         stream.inv cap bufPtr (acc ++ rem.take n) (rem.drop n))
        (dreFinalPost retAddr rsp0 vecPtr stackCap bsInit readBytes rb0
          (fun c p => stream.inv c p (bsInit ++ readBytes) []))) :
    X86.Reaches runCfg (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x117)
      (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ ctx ∗ X86.regsOwn rb ∗
       dreSavedFrame rsp0 retAddr rb0 ∗
       dreLocals rsp0 bsInit.length initCap maxRead vecPtr ∗
       X86.stackBytes (rsp0 - 136#64) (stackCap - 136) ∗
       dreVecState vecPtr cap bufPtr acc ∗
       stream.inv cap bufPtr acc rem)
      (dreFinalPost retAddr rsp0 vecPtr stackCap bsInit readBytes rb0
        (fun c p => stream.inv c p (bsInit ++ readBytes) [])) := by
  have hNoExt' : ∀ off < 721,
      runCfg.prog.externAt? (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 off) = none :=
    fun off hlt => hNoExt off (by rw [dreAtom_bytes_len]; exact hlt)
  refine X86.Reaches.mono_pre (by unfold dreLocals; sep_perm) ?_
  -- 0x117: add r15, r13 (4d 01 ef)
  have h117 := step_add_reg64_reg64 (cfg := runCfg)
    (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x117)
    (bs := [0x4d#8, 0x01#8, 0xef#8]) (dst := .r15) (src := .r13) (rb := rb)
    (hNoExt' 0x117 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x117 3 [0x4d#8, 0x01#8, 0xef#8] (by decide) (by decide) (by decide))
    h117 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb11a hrb11a => ?_
  have hR1511a : rb11a.readReg64 .r15 = bufPtr + BitVec.ofNat 64 acc.length := by
    rw [hrb11a, readReg64_setRFlags, readReg64_writeReg64_self, hR15, hR13]
  have hR1311a : rb11a.readReg64 .r13 = BitVec.ofNat 64 acc.length := by
    rw [hrb11a, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hR13]
  have hRbx11a : rb11a.readReg64 .rbx = BitVec.ofNat 64 cap := by
    rw [hrb11a, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hRbx]
  have hRbp11a : rb11a.readReg64 .rbp = rsp0 - 8#64 := by
    rw [hrb11a, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hRbp]
  have hRsp11a : rb11a.readReg64 .rsp = rsp0 - 136#64 := by
    rw [hrb11a, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hRsp]
  have hR1211a : rb11a.readReg64 .r12 = vecPtr := by
    rw [hrb11a, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hR12]
  have hR1411a : rb11a.readReg64 .r14 = BitVec.ofNat 64 initCap := by
    rw [hrb11a, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hR14]
  have hDf11a : rb11a.rflags.df = false := by
    rw [hrb11a, rflags_setRFlags, rflags_df_computeAdd]; exact hDf
  -- 0x11a: mov rax, r13 (4c 89 e8)
  have h11a := step_mov_reg64_reg64 (cfg := runCfg)
    (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x11a)
    (bs := [0x4c#8, 0x89#8, 0xe8#8]) (dst := .rax) (src := .r13) (rb := rb11a)
    (hNoExt' 0x11a (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x11a 3 [0x4c#8, 0x89#8, 0xe8#8] (by decide) (by decide) (by decide))
    h11a (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x11d: mov [rbp-0x58], rbx (48 89 5d a8)
  have h11d := step_mov_mem64_reg64_uninit (cfg := runCfg)
    (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x11d)
    (disp := -0x58#64) (bs := [0x48#8, 0x89#8, 0x5d#8, 0xa8#8]) (base := .rbp) (src := .rbx)
    (rb := rb11a.writeReg64 .rax (rb11a.readReg64 .r13))
    (hNoExt' 0x11d (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h11d
  rw [readReg64_writeReg64_of_ne _ (by decide), hRbp11a, bv64_sub_add_sub rsp0 8#64 (-0x58#64) 96#64 rfl,
    readReg64_writeReg64_of_ne _ (by decide), hRbx11a] at h11d
  refine step_bind_c (dre_code hReal 0x11d 4 [0x48#8, 0x89#8, 0x5d#8, 0xa8#8] (by decide) (by decide) (by decide))
    h11d (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x121: mov r13, rbx (49 89 dd)
  have h121 := step_mov_reg64_reg64 (cfg := runCfg)
    (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x121)
    (bs := [0x49#8, 0x89#8, 0xdd#8]) (dst := .r13) (src := .rbx)
    (rb := rb11a.writeReg64 .rax (rb11a.readReg64 .r13))
    (hNoExt' 0x121 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x121 3 [0x49#8, 0x89#8, 0xdd#8] (by decide) (by decide) (by decide))
    h121 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x124: mov [rbp-0x60], rax (48 89 45 a0)
  refine reaches_abstract_rb fun rb124 hrb124 => ?_
  have h124 := step_mov_mem64_reg64_uninit (cfg := runCfg)
    (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x124)
    (disp := -0x60#64) (bs := [0x48#8, 0x89#8, 0x45#8, 0xa0#8]) (base := .rbp) (src := .rax)
    (rb := rb124) (hNoExt' 0x124 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h124
  have hRbp124 : rb124.readReg64 .rbp = rsp0 - 8#64 := by
    rw [hrb124, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hRbp11a]
  have hRax124 : rb124.readReg64 .rax = BitVec.ofNat 64 acc.length := by
    rw [hrb124, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self, hR1311a]
  have hR13124 : rb124.readReg64 .r13 = BitVec.ofNat 64 cap := by
    rw [hrb124, readReg64_writeReg64_self, readReg64_writeReg64_of_ne _ (by decide), hRbx11a]
  rw [hRbp124, bv64_sub_add_sub rsp0 8#64 (-0x60#64) 104#64 rfl, hRax124] at h124
  refine step_bind_c (dre_code hReal 0x124 4 [0x48#8, 0x89#8, 0x45#8, 0xa0#8] (by decide) (by decide) (by decide))
    h124 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x128: sub r13, rax (49 29 c5)
  have h128 := step_sub_reg64_reg64 (cfg := runCfg)
    (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x128)
    (bs := [0x49#8, 0x29#8, 0xc5#8]) (dst := .r13) (src := .rax) (rb := rb124)
    (hNoExt' 0x128 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x128 3 [0x49#8, 0x29#8, 0xc5#8] (by decide) (by decide) (by decide))
    h128 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb12b hrb12b => ?_
  have hR1312b : rb12b.readReg64 .r13 = BitVec.ofNat 64 (cap - acc.length) := by
    rw [hrb12b, readReg64_setRFlags, readReg64_writeReg64_self, hR13124, hRax124]
    exact bv64_sub_ofNat (Nat.le_of_lt hAccLtCap) hCapLt
  have hRbp12b : rb12b.readReg64 .rbp = rsp0 - 8#64 := by
    rw [hrb12b, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hRbp124]
  -- 0x12b: mov rax, [rbp-0x38] (48 8b 45 c8)
  have h12b := step_mov_reg64_mem64 (cfg := runCfg)
    (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x12b)
    (disp := -0x38#64) (bs := [0x48#8, 0x8b#8, 0x45#8, 0xc8#8]) (dst := .rax) (base := .rbp)
    (rb := rb12b) (q := .full) (v := maxRead)
    (hNoExt' 0x12b (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h12b
  rw [hRbp12b, bv64_sub_add_sub rsp0 8#64 (-0x38#64) 64#64 rfl] at h12b
  refine step_bind_c (dre_code hReal 0x12b 4 [0x48#8, 0x8b#8, 0x45#8, 0xc8#8] (by decide) (by decide) (by decide))
    h12b (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x12f: cmp rax, r13 (4c 39 e8)
  have h12f := step_cmp_reg64_reg64 (cfg := runCfg)
    (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x12f)
    (bs := [0x4c#8, 0x39#8, 0xe8#8]) (r1 := .rax) (r2 := .r13)
    (rb := rb12b.writeReg64 .rax maxRead)
    (hNoExt' 0x12f (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x12f 3 [0x4c#8, 0x39#8, 0xe8#8] (by decide) (by decide) (by decide))
    h12f (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x132: cmovb r13, rax (4c 0f 42 e8)
  refine reaches_abstract_rb fun rb132 hrb132 => ?_
  have h132 := step_cmovcc_reg64_reg64 (cfg := runCfg)
    (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x132)
    (bs := [0x4c#8, 0x0f#8, 0x42#8, 0xe8#8]) (cc := .b) (dst := .r13) (src := .rax) (rb := rb132)
    (hNoExt' 0x132 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x132 4 [0x4c#8, 0x0f#8, 0x42#8, 0xe8#8] (by decide) (by decide) (by decide))
    h132 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb136 hrb136 => ?_
  let req1 : Nat := min maxRead.toNat (cap - acc.length)
  have hR13136 : rb136.readReg64 .r13 = BitVec.ofNat 64 req1 := by
    have hR13_132 : rb132.readReg64 .r13 = BitVec.ofNat 64 (cap - acc.length) := by
      rw [hrb132, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hR1312b]
    have hRax_132 : rb132.readReg64 .rax = maxRead := by
      rw [hrb132, readReg64_setRFlags, readReg64_writeReg64_self]
    have hRf_132 : rb132.rflags =
        (computeSub .Q64 maxRead (BitVec.ofNat 64 (cap - acc.length)) false
          (rb12b.writeReg64 .rax maxRead).rflags.df).2 := by
      rw [hrb132, rflags_setRFlags, readReg64_writeReg64_self,
        readReg64_writeReg64_of_ne _ (by decide), hR1312b]
    rw [hrb136]
    split
    · rename_i hcond
      rw [readReg64_writeReg64_self, hRax_132]
      have hcv := dre_cmov_b_val (a := maxRead) (b := BitVec.ofNat 64 (cap - acc.length))
        (df := (rb12b.writeReg64 .rax maxRead).rflags.df)
      rw [hRf_132] at hcond
      rw [ite_eq_left hcond] at hcv
      rw [hcv]
      simp only [req1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show cap - acc.length < 2 ^ 64 by omega)]
    · rename_i hcond
      rw [hR13_132]
      have hcv := dre_cmov_b_val (a := maxRead) (b := BitVec.ofNat 64 (cap - acc.length))
        (df := (rb12b.writeReg64 .rax maxRead).rflags.df)
      rw [hRf_132] at hcond
      rw [ite_eq_right hcond] at hcv
      rw [hcv]
      simp only [req1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show cap - acc.length < 2 ^ 64 by omega)]
  -- 0x136: movabs rax, 0x7fffffffffffffff (48 b8 ff ff ff ff ff ff ff 7f)
  have h136s := step_movabs_reg64_imm (cfg := runCfg)
    (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x136)
    (imm := 0x7fffffffffffffff#64)
    (bs := [0x48#8, 0xb8#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0x7f#8])
    (dst := .rax) (rb := rb136) (hNoExt' 0x136 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x136 10 [0x48#8, 0xb8#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0x7f#8] (by decide) (by decide) (by decide))
    h136s (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x140: cmp r13, rax (49 39 c5)
  have h140 := step_cmp_reg64_reg64 (cfg := runCfg)
    (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x140)
    (bs := [0x49#8, 0x39#8, 0xc5#8]) (r1 := .r13) (r2 := .rax)
    (rb := rb136.writeReg64 .rax 0x7fffffffffffffff#64)
    (hNoExt' 0x140 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x140 3 [0x49#8, 0x39#8, 0xc5#8] (by decide) (by decide) (by decide))
    h140 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x143: cmovae r13, rax (4c 0f 43 e8)
  refine reaches_abstract_rb fun rb143 hrb143 => ?_
  have h143 := step_cmovcc_reg64_reg64 (cfg := runCfg)
    (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x143)
    (bs := [0x4c#8, 0x0f#8, 0x43#8, 0xe8#8]) (cc := .ae) (dst := .r13) (src := .rax) (rb := rb143)
    (hNoExt' 0x143 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x143 4 [0x4c#8, 0x0f#8, 0x43#8, 0xe8#8] (by decide) (by decide) (by decide))
    h143 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb147 hrb147 => ?_
  let reqLen : Nat := min req1 (0x7fffffffffffffff#64 : BitVec 64).toNat
  have hReqPos : 0 < reqLen := by
    have h7f : (0x7fffffffffffffff#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
    omega
  have hReqLe : reqLen ≤ cap - acc.length := by omega
  have hReqLt63 : reqLen < 2 ^ 63 := by
    have h7f : (0x7fffffffffffffff#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
    omega
  have hR13147 : rb147.readReg64 .r13 = BitVec.ofNat 64 reqLen := by
    have hR13_143 : rb143.readReg64 .r13 = BitVec.ofNat 64 req1 := by
      rw [hrb143, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hR13136]
    have hRax_143 : rb143.readReg64 .rax = 0x7fffffffffffffff#64 := by
      rw [hrb143, readReg64_setRFlags, readReg64_writeReg64_self]
    have hRf_143 : rb143.rflags =
        (computeSub .Q64 (BitVec.ofNat 64 req1) 0x7fffffffffffffff#64 false
          (rb136.writeReg64 .rax 0x7fffffffffffffff#64).rflags.df).2 := by
      rw [hrb143, rflags_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hR13136,
        readReg64_writeReg64_self]
    have hreq1Lt : req1 < 2 ^ 64 := by omega
    rw [hrb147]
    split
    · rename_i hcond
      rw [readReg64_writeReg64_self, hRax_143]
      have hcv := dre_cmov_ae_val (a := BitVec.ofNat 64 req1) (b := 0x7fffffffffffffff#64)
        (df := (rb136.writeReg64 .rax 0x7fffffffffffffff#64).rflags.df)
      rw [hRf_143] at hcond; rw [ite_eq_left hcond] at hcv; rw [hcv]
      simp only [reqLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hreq1Lt]
    · rename_i hcond
      rw [hR13_143]
      have hcv := dre_cmov_ae_val (a := BitVec.ofNat 64 req1) (b := 0x7fffffffffffffff#64)
        (df := (rb136.writeReg64 .rax 0x7fffffffffffffff#64).rflags.df)
      rw [hRf_143] at hcond; rw [ite_eq_right hcond] at hcv; rw [hcv]
      simp only [reqLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hreq1Lt]
  have hPreserve147 : ∀ r : Reg64, r ≠ .rax → r ≠ .r13 → rb147.readReg64 r = rb11a.readReg64 r := by
    intro r hneA hne13
    have h1 : rb147.readReg64 r = rb143.readReg64 r := by
      rw [hrb147]; split
      · exact readReg64_writeReg64_of_ne _ hne13.symm _
      · rfl
    have h2 : rb143.readReg64 r = rb136.readReg64 r := by
      rw [hrb143, readReg64_setRFlags, readReg64_writeReg64_of_ne _ hneA.symm]
    have h3 : rb136.readReg64 r = rb132.readReg64 r := by
      rw [hrb136]; split
      · exact readReg64_writeReg64_of_ne _ hne13.symm _
      · rfl
    have h4 : rb132.readReg64 r = rb12b.readReg64 r := by
      rw [hrb132, readReg64_setRFlags, readReg64_writeReg64_of_ne _ hneA.symm]
    have h5 : rb12b.readReg64 r = rb124.readReg64 r := by
      rw [hrb12b, readReg64_setRFlags, readReg64_writeReg64_of_ne _ hne13.symm]
    have h6 : rb124.readReg64 r = rb11a.readReg64 r := by
      rw [hrb124, readReg64_writeReg64_of_ne _ hne13.symm, readReg64_writeReg64_of_ne _ hneA.symm]
    rw [h1, h2, h3, h4, h5, h6]
  have hDf147 : rb147.rflags.df = false := by
    have h1 : rb147.rflags.df = rb143.rflags.df := by rw [hrb147]; split <;> simp [rflags_writeReg64]
    have h2 : rb143.rflags.df = rb136.rflags.df := by rw [hrb143, rflags_setRFlags, rflags_df_computeSub, rflags_writeReg64]
    have h3 : rb136.rflags.df = rb132.rflags.df := by rw [hrb136]; split <;> simp [rflags_writeReg64]
    have h4 : rb132.rflags.df = rb12b.rflags.df := by rw [hrb132, rflags_setRFlags, rflags_df_computeSub, rflags_writeReg64]
    have h5 : rb12b.rflags.df = rb124.rflags.df := by rw [hrb12b, rflags_setRFlags, rflags_df_computeSub]
    have h6 : rb124.rflags.df = rb11a.rflags.df := by rw [hrb124, rflags_writeReg64, rflags_writeReg64]
    rw [h1, h2, h3, h4, h5, h6]; exact hDf11a
  -- 0x147: xor edi, edi (31 ff)
  have h147 := step_xor_reg32_self (cfg := runCfg)
    (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x147)
    (bs := [0x31#8, 0xff#8]) (r := .rdi) (rb := rb147)
    (hNoExt' 0x147 (by decide)) (by decide) (by decide) dec_xor_edi
  refine step_bind_exists_pure_c (dre_code hReal 0x147 2 [0x31#8, 0xff#8] (by decide) (by decide) (by decide))
    h147 (by sep_perm) fun rb149 hrb149 => ?_
  rw [bv64_add_ofNat]
  -- 0x149: mov rsi, r15 (4c 89 fe)
  have h149 := step_mov_reg64_reg64 (cfg := runCfg)
    (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x149)
    (bs := [0x4c#8, 0x89#8, 0xfe#8]) (dst := .rsi) (src := .r15) (rb := rb149)
    (hNoExt' 0x149 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x149 3 [0x4c#8, 0x89#8, 0xfe#8] (by decide) (by decide) (by decide))
    h149 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x14c: mov rdx, r13 (4c 89 ea)
  have h14c := step_mov_reg64_reg64 (cfg := runCfg)
    (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x14c)
    (bs := [0x4c#8, 0x89#8, 0xea#8]) (dst := .rdx) (src := .r13)
    (rb := rb149.writeReg64 .rsi (rb149.readReg64 .r15))
    (hNoExt' 0x14c (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_codeAt_14c hReal) h14c (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb14f hrb14f => ?_
  have hRsp14f : rb14f.readReg64 .rsp = rsp0 - 136#64 := by
    rw [hrb14f, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      ← readReg64_of_agree0 hrb149, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      hPreserve147 .rsp (by decide) (by decide), hRsp11a]
  have hRbp14f : rb14f.readReg64 .rbp = rsp0 - 8#64 := by
    rw [hrb14f, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      ← readReg64_of_agree0 hrb149, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      hPreserve147 .rbp (by decide) (by decide), hRbp11a]
  have hR1414f : rb14f.readReg64 .r14 = BitVec.ofNat 64 initCap := by
    rw [hrb14f, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      ← readReg64_of_agree0 hrb149, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      hPreserve147 .r14 (by decide) (by decide), hR1411a]
  have hDf14f : rb14f.rflags.df = false := by
    rw [hrb14f, rflags_writeReg64, rflags_writeReg64, ← rflags_df_of_agree_af hrb149,
      rflags_setRFlags, computeLogicFlags_df]; exact hDf147
  have hReadPre : rb14f.readReg64 .rdi = 0#64 ∧
      rb14f.readReg64 .rsi = bufPtr + BitVec.ofNat 64 acc.length ∧
      rb14f.readReg64 .rdx = BitVec.ofNat 64 reqLen := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hrb14f, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
        ← readReg64_of_agree0 hrb149, readReg64_setRFlags, readReg64_writeReg64_self]
    · rw [hrb14f, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self,
        ← readReg64_of_agree0 hrb149, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
        hPreserve147 .r15 (by decide) (by decide), hR1511a]
    · rw [hrb14f, readReg64_writeReg64_self, readReg64_writeReg64_of_ne _ (by decide),
        ← readReg64_of_agree0 hrb149, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
        hR13147]
  -- Case split on rem = [] (EOF) vs rem ≠ [] (progress n > 0)
  cases rem with
  | nil =>
    have hAccEq : acc = bsInit ++ readBytes := by simpa using hAccRem
    have hAccLenEq : acc.length = bsInit.length + readBytes.length := by rw [hAccEq, List.length_append]
    have hReadCall := step_got6_call_atom (runCfg := runCfg) (atom := defaultReadAtom) (pl := pl) (slice := slice)
      (off := 0x14f) (r := dreRelocRead) (ctx := ctx)
      (fnSpec := cReadFd0FnSpec (bufPtr + BitVec.ofNat 64 acc.length) reqLen 0
        (X86.ptsToUninit (bufPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗ stream.inv cap bufPtr acc [])
        (X86.ptsToUninit (bufPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗ stream.inv cap bufPtr acc [])
        calleeStack)
      (rb := rb14f) (cap := stackCap - 136)
      hReal dre_relocs_sorted dre_relocs_pairwise dre_relocs_noTlsAll dre_relocs_gap2
      dre_relocs_got_gap dre_relocs_got_start dre_rRead_mem rfl rfl rfl
      hReadDef hReadGot dre_bound_14f dre_op_14f
      (hNoExt' 0x14f (by decide)) (hNoExt' 0x154 (by decide))
      (by simp [cReadFd0FnSpec, sysv6Cc, mkX86Cc])
      (by rw [hRsp14f]; exact hAlign136) (by rw [hRsp14f]; exact hRsp136Ge8)
      hDf14f (by dsimp only [cReadFd0FnSpec]; omega)
      (stream.read_eof cap bufPtr acc reqLen hAccLtCap hCapLt hReqPos hReqLe)
    rw [hRsp14f] at hReadCall
    dsimp only [cReadFd0FnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hReadCall
    rw [Helpers.readCallConvArgs_sysv6] at hReadCall
    simp only [X86.emp_sepConj] at hReadCall
    refine step_call_bind_frame hReadCall
      (by
        unfold dreVecState
        have hdupCode := X86.Entails.of_eq (X86.pers_dup (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice))
        refine X86.Entails.trans (X86.sepConj_mono_left _ hdupCode) ?_
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ ctx ∗ X86.regsOwn rb14f ∗
            X86.stackBytes (rsp0 - 136#64) (stackCap - 136) ∗
            (X86.ptsToUninit (bufPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗ stream.inv cap bufPtr acc [])) ∗
            (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ dreSavedFrame rsp0 retAddr rb0 ∗
             X86.ptsToU64 (rsp0 - 56#64) .full (BitVec.ofNat 64 bsInit.length) ∗
             X86.ptsToU64 (rsp0 - 64#64) .full maxRead ∗
             X86.ptsToU64 (rsp0 - 72#64) .full (BitVec.ofNat 64 initCap) ∗
             X86.ptsToU64 (rsp0 - 80#64) .full 0#64 ∗
             X86.ptsToU64 (rsp0 - 88#64) .full vecPtr ∗
             X86.ptsToU64 (rsp0 - 96#64) .full (BitVec.ofNat 64 cap) ∗
             X86.ptsToU64 (rsp0 - 104#64) .full (BitVec.ofNat 64 acc.length) ∗
             X86.ptsToUninit (rsp0 - 128#64) 24 ∗
             X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
             X86.ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
             X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 acc.length) ∗
             X86.ptsTo bufPtr .full acc))) ?_
        exact X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.pure_sepConj_intro_left hReadPre (X86.Entails.refl _)))))))
      fun rb155 => ?_
    refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜rb155.readReg64 .rsp = rsp0 - 136#64 ∧ SysvPreserved sysv6Cc (rb14f.writeReg64 .rsp (rsp0 - 136#64 - 8#64)) rb155⌝ ∗
        ⌜readCallConvRets sysv6Cc rb155 = [.int .w64 0#64]⌝ ∗ _)) ?_
    refine X86.reaches_pure_elim fun hPost155 => X86.reaches_pure_elim fun hRet155 => ?_
    have hRsp155 : rb155.readReg64 .rsp = rsp0 - 136#64 := hPost155.1
    have hRbp155 : rb155.readReg64 .rbp = rsp0 - 8#64 := by
      have := hPost155.2.2.2 (.gpr .rbp) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
      simpa [x86LocEnv, readReg64_writeReg64_ite, hRbp14f] using this
    have hDf155 : rb155.rflags.df = false := hPost155.2.2.1.trans hDf14f
    have hRax155 : rb155.readReg64 .rax = 0#64 := by
      rw [Helpers.readCallConvRets_sysv6] at hRet155; injection hRet155 with h1 _; injection h1
    -- 0x155: cmp rax, -1 (48 83 f8 ff); 0x159: jne 0x1e4 (0f 85 85 00 00 00) TAKEN
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ _)) ?_
    have h155 := step_cmp_reg64_imm (cfg := runCfg)
      (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x155)
      (imm := 0xffffffffffffffff#64) (bs := [0x48#8, 0x83#8, 0xf8#8, 0xff#8]) (r := .rax) (rb := rb155)
      (hNoExt' 0x155 (by decide)) (by decide) (by decide) (by decide)
    refine step_bind_c (dre_code hReal 0x155 4 [0x48#8, 0x83#8, 0xf8#8, 0xff#8] (by decide) (by decide) (by decide))
      h155 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    have hcc159 : evalCond .ne (computeSub .Q64 (rb155.readReg64 .rax) 0xffffffffffffffff#64 false rb155.rflags.df).2 = true := by
      rw [evalCond, computeSub_Q64_zf_false, hRax155]; decide
    have h159 := step_jcc_rel_cond (cfg := runCfg)
      (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x159)
      (disp := 0x85#64) (bs := [0x0f#8, 0x85#8, 0x85#8, 0x00#8, 0x00#8, 0x00#8]) (cc := .ne) (taken := true)
      (rb := rb155.setRFlags (computeSub .Q64 (rb155.readReg64 .rax) 0xffffffffffffffff#64 false rb155.rflags.df).2)
      (hNoExt' 0x159 (by decide)) (by decide) (by decide) (by decide) hcc159
    simp only [↓reduceIte] at h159
    refine step_bind_c (dre_codeAt_159 hReal)
      h159 (by sep_perm) ?_
    dsimp only [List.length]
    rw [bv64_add_add_const (pl.atomAddr defaultReadAtom.id) (BitVec.ofNat 64 0x159) (BitVec.ofNat 64 6) 0x85#64 (BitVec.ofNat 64 0x1e4) rfl]
    refine reaches_abstract_rb fun rb1e4 hrb1e4 => ?_
    have hRbp1e4 : rb1e4.readReg64 .rbp = rsp0 - 8#64 := by rw [hrb1e4, readReg64_setRFlags, hRbp155]
    -- 0x1e4: mov rsi, [rbp-0x58]; 0x1e8: mov r13, [rbp-0x60]; 0x1ec: add r13, rax; 0x1ef: mov r12, [rbp-0x50]; 0x1f3: mov [r12+0x10], r13
    have h1e4 := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x1e4)
      (disp := -0x58#64) (bs := [0x48#8, 0x8b#8, 0x75#8, 0xa8#8]) (dst := .rsi) (base := .rbp) (rb := rb1e4)
      (q := .full) (v := BitVec.ofNat 64 cap) (hNoExt' 0x1e4 (by decide)) (by decide) (by decide) (by decide)
    dsimp only [List.length] at h1e4; rw [hRbp1e4, bv64_sub_add_sub rsp0 8#64 (-0x58#64) 96#64 rfl] at h1e4
    refine step_bind_c (dre_code hReal 0x1e4 4 [0x48#8, 0x8b#8, 0x75#8, 0xa8#8] (by decide) (by decide) (by decide)) h1e4 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    have h1e8 := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x1e8)
      (disp := -0x60#64) (bs := [0x4c#8, 0x8b#8, 0x6d#8, 0xa0#8]) (dst := .r13) (base := .rbp)
      (rb := rb1e4.writeReg64 .rsi (BitVec.ofNat 64 cap)) (q := .full) (v := BitVec.ofNat 64 acc.length)
      (hNoExt' 0x1e8 (by decide)) (by decide) (by decide) (by decide)
    dsimp only [List.length] at h1e8
    rw [readReg64_writeReg64_of_ne _ (by decide), hRbp1e4, bv64_sub_add_sub rsp0 8#64 (-0x60#64) 104#64 rfl] at h1e8
    refine step_bind_c (dre_code hReal 0x1e8 4 [0x4c#8, 0x8b#8, 0x6d#8, 0xa0#8] (by decide) (by decide) (by decide)) h1e8 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    refine reaches_abstract_rb_pair fun rb1ec hrb1ec => ?_
    have h1ec := step_add_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x1ec)
      (bs := [0x49#8, 0x01#8, 0xc5#8]) (dst := .r13) (src := .rax) (rb := rb1ec)
      (hNoExt' 0x1ec (by decide)) (by decide) (by decide) (by decide)
    refine step_bind_c (dre_code hReal 0x1ec 3 [0x49#8, 0x01#8, 0xc5#8] (by decide) (by decide) (by decide)) h1ec (by sep_perm) ?_
    rw [bv64_add_ofNat]
    refine reaches_abstract_rb fun rb1ef hrb1ef => ?_
    have hRbp1ef : rb1ef.readReg64 .rbp = rsp0 - 8#64 := by
      rw [hrb1ef, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hrb1ec,
        readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hRbp1e4]
    have hRax1ef : rb1ef.readReg64 .rax = 0#64 := by
      rw [hrb1ef, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hrb1ec,
        readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
        hrb1e4, readReg64_setRFlags, hRax155]
    have hR131ef : rb1ef.readReg64 .r13 = BitVec.ofNat 64 acc.length := by
      rw [hrb1ef, readReg64_setRFlags, readReg64_writeReg64_self, hrb1ec,
        readReg64_writeReg64_self, readReg64_writeReg64_of_ne _ (by decide),
        readReg64_writeReg64_of_ne _ (by decide), hrb1e4, readReg64_setRFlags, hRax155, BitVec.add_zero]
    have h1ef := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x1ef)
      (disp := -0x50#64) (bs := [0x4c#8, 0x8b#8, 0x65#8, 0xb0#8]) (dst := .r12) (base := .rbp) (rb := rb1ef)
      (q := .full) (v := vecPtr) (hNoExt' 0x1ef (by decide)) (by decide) (by decide) (by decide)
    dsimp only [List.length] at h1ef; rw [hRbp1ef, bv64_sub_add_sub rsp0 8#64 (-0x50#64) 88#64 rfl] at h1ef
    refine step_bind_c (dre_code hReal 0x1ef 4 [0x4c#8, 0x8b#8, 0x65#8, 0xb0#8] (by decide) (by decide) (by decide)) h1ef (by sep_perm) ?_
    rw [bv64_add_ofNat]
    have h1f3 := step_mov_mem64_reg64_ptsTo (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x1f3)
      (disp := 0x10#64) (bs := [0x4d#8, 0x89#8, 0x6c#8, 0x24#8, 0x10#8]) (base := .r12) (src := .r13)
      (rb := rb1ef.writeReg64 .r12 vecPtr) (vOld := BitVec.ofNat 64 acc.length)
      (hNoExt' 0x1f3 (by decide)) (by decide) (by decide) (by decide)
    dsimp only [List.length] at h1f3
    rw [readReg64_writeReg64_self, readReg64_writeReg64_of_ne _ (by decide), hR131ef] at h1f3
    refine step_bind_c (dre_code hReal 0x1f3 5 [0x4d#8, 0x89#8, 0x6c#8, 0x24#8, 0x10#8] (by decide) (by decide) (by decide)) h1f3 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    -- 0x1f8: test rax, rax (48 85 c0); 0x1fb: je 0x284 (0f 84 83 00 00 00) TAKEN!
    have h1f8 := step_test_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x1f8)
      (bs := [0x48#8, 0x85#8, 0xc0#8]) (r1 := .rax) (r2 := .rax) (rb := rb1ef.writeReg64 .r12 vecPtr)
      (hNoExt' 0x1f8 (by decide)) (by decide) (by decide) (by decide)
    refine step_bind_exists_pure_c (dre_code hReal 0x1f8 3 [0x48#8, 0x85#8, 0xc0#8] (by decide) (by decide) (by decide))
      h1f8 (by sep_perm) fun rb1fb hrb1fb => ?_
    rw [bv64_add_ofNat]
    have hcc1fb : evalCond .e rb1fb.rflags = true := by
      rw [evalCond, ← rflags_zf_of_agree_af hrb1fb, rflags_setRFlags,
        readReg64_writeReg64_of_ne _ (by decide), hRax1ef, computeLogicFlags_zf]
      decide
    have h1fb := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x1fb)
      (disp := 0x83#64) (bs := [0x0f#8, 0x84#8, 0x83#8, 0x00#8, 0x00#8, 0x00#8]) (cc := .e) (taken := true)
      (rb := rb1fb) (hNoExt' 0x1fb (by decide)) (by decide) (by decide) (by decide) hcc1fb
    simp only [↓reduceIte] at h1fb
    refine step_bind_c (dre_code hReal 0x1fb 6 [0x0f#8, 0x84#8, 0x83#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide))
      h1fb (by sep_perm) ?_
    dsimp only [List.length]
    rw [bv64_add_add_const (pl.atomAddr defaultReadAtom.id) (BitVec.ofNat 64 0x1fb) (BitVec.ofNat 64 6) 0x83#64 (BitVec.ofNat 64 0x284) rfl]
    -- Convert [rbp-0x58] and [rbp-0x60] back to uninit for dreLocals, then invoke dre_exit_284
    have hu58 := ptsToU64_to_uninit (rsp0 - 96#64) (BitVec.ofNat 64 cap)
    have hu60 := ptsToU64_to_uninit (rsp0 - 104#64) (BitVec.ofNat 64 acc.length)
    have hexit := dre_exit_284 (runCfg := runCfg) (pl := pl) (slice := slice)
      (retAddr := retAddr) (rsp0 := rsp0) (vecPtr := vecPtr) (maxRead := maxRead)
      (cap := stackCap) (bsInitLen := bsInit.length) (initCap := initCap) (readLen := readBytes.length)
      (rb0 := rb0) (rb := rb1fb)
      (Post := dreVecState vecPtr cap bufPtr (bsInit ++ readBytes) ∗ stream.inv cap bufPtr (bsInit ++ readBytes) [])
      hReal hNoExt h136 hCapLe64 hTotLt hRsp0 hDf0
      (by rw [← readReg64_of_agree0 hrb1fb, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
        hrb1ef, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hrb1ec,
        readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
        hrb1e4, readReg64_setRFlags, hRsp155])
      (by rw [← readReg64_of_agree0 hrb1fb, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hRbp1ef])
      (by rw [← readReg64_of_agree0 hrb1fb, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
        hR131ef, hAccLenEq])
      (by rw [← rflags_df_of_agree_af hrb1fb, rflags_setRFlags, computeLogicFlags_df, rflags_writeReg64,
        hrb1ef, rflags_setRFlags, rflags_df_computeAdd, hrb1ec, rflags_writeReg64, rflags_writeReg64,
        hrb1e4, rflags_setRFlags, rflags_df_computeSub]; exact hDf155)
    refine X86.Reaches.bupd_left ?_ (X86.Reaches.mono_post (fun _ => dre_pack_final (bufPtr := bufPtr) (by omega) hCapLt) hexit)
    subst hAccEq
    refine X86.Entails.trans (by unfold dreVecState; sep_perm :
      _ ⊢ ((X86.ptsToU64 (rsp0 - 96#64) .full (BitVec.ofNat 64 cap) ∗
        X86.ptsToU64 (rsp0 - 104#64) .full (BitVec.ofNat 64 (bsInit ++ readBytes).length)) ∗
        (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ X86.regsOwn rb1fb ∗
         dreSavedFrame rsp0 retAddr rb0 ∗
         X86.ptsToU64 (rsp0 - 56#64) .full (BitVec.ofNat 64 bsInit.length) ∗
         X86.ptsToU64 (rsp0 - 64#64) .full maxRead ∗
         X86.ptsToU64 (rsp0 - 72#64) .full (BitVec.ofNat 64 initCap) ∗
         X86.ptsToU64 (rsp0 - 80#64) .full 0#64 ∗
         X86.ptsToU64 (rsp0 - 88#64) .full vecPtr ∗
         X86.ptsToUninit (rsp0 - 128#64) 24 ∗
         X86.stackBytes (rsp0 - 136#64) (stackCap - 136) ∗
         dreVecState vecPtr cap bufPtr (bsInit ++ readBytes) ∗
         stream.inv cap bufPtr (bsInit ++ readBytes) []))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.trans (X86.sepConj_mono hu58 hu60) (X86.bupd_sepConj _ _))) ?_
    exact X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (by unfold dreLocals; sep_perm))
  | cons b rem' =>
    have hRemNe : (b :: rem') ≠ [] := List.cons_ne_nil _ _
    rcases stream.read_step cap bufPtr acc (b :: rem') reqLen hAccLtCap hCapLt hReqPos hReqLe hRemNe with
      ⟨n, hNpos, hNle, hReadStep⟩
    have hNleRem : n ≤ (b :: rem').length := Nat.le_trans hNle (Nat.min_le_right _ _)
    have hNleReq : n ≤ reqLen := Nat.le_trans hNle (Nat.min_le_left _ _)
    have hNleSpace : n ≤ cap - acc.length := Nat.le_trans hNleReq hReqLe
    have hReadCall := step_got6_call_atom (runCfg := runCfg) (atom := defaultReadAtom) (pl := pl) (slice := slice)
      (off := 0x14f) (r := dreRelocRead) (ctx := ctx)
      (fnSpec := cReadFd0FnSpec (bufPtr + BitVec.ofNat 64 acc.length) reqLen n
        (X86.ptsToUninit (bufPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗ stream.inv cap bufPtr acc (b :: rem'))
        (X86.ptsTo (bufPtr + BitVec.ofNat 64 acc.length) .full ((b :: rem').take n) ∗
         X86.ptsToUninit (bufPtr + BitVec.ofNat 64 (acc.length + n)) (cap - (acc.length + n)) ∗
         stream.inv cap bufPtr (acc ++ (b :: rem').take n) ((b :: rem').drop n))
        calleeStack)
      (rb := rb14f) (cap := stackCap - 136)
      hReal dre_relocs_sorted dre_relocs_pairwise dre_relocs_noTlsAll dre_relocs_gap2
      dre_relocs_got_gap dre_relocs_got_start dre_rRead_mem rfl rfl rfl
      hReadDef hReadGot dre_bound_14f dre_op_14f
      (hNoExt' 0x14f (by decide)) (hNoExt' 0x154 (by decide))
      (by simp [cReadFd0FnSpec, sysv6Cc, mkX86Cc])
      (by rw [hRsp14f]; exact hAlign136) (by rw [hRsp14f]; exact hRsp136Ge8)
      hDf14f (by dsimp only [cReadFd0FnSpec]; omega) hReadStep
    rw [hRsp14f] at hReadCall
    dsimp only [cReadFd0FnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hReadCall
    rw [Helpers.readCallConvArgs_sysv6] at hReadCall
    simp only [X86.emp_sepConj] at hReadCall
    refine step_call_bind_frame hReadCall
      (by
        unfold dreVecState
        have hdupCode := X86.Entails.of_eq (X86.pers_dup (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice))
        have hdupCtx := X86.Entails.of_eq (X86.pers_dup ctx)
        refine X86.Entails.trans (X86.sepConj_mono_left _ hdupCode) ?_
        refine X86.Entails.trans (by sep_perm : _ ⊢ (ctx ∗ _)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ hdupCtx) ?_
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ ctx ∗ X86.regsOwn rb14f ∗
            X86.stackBytes (rsp0 - 136#64) (stackCap - 136) ∗
            (X86.ptsToUninit (bufPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗ stream.inv cap bufPtr acc (b :: rem'))) ∗
            (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ ctx ∗ dreSavedFrame rsp0 retAddr rb0 ∗
             X86.ptsToU64 (rsp0 - 56#64) .full (BitVec.ofNat 64 bsInit.length) ∗
             X86.ptsToU64 (rsp0 - 64#64) .full maxRead ∗
             X86.ptsToU64 (rsp0 - 72#64) .full (BitVec.ofNat 64 initCap) ∗
             X86.ptsToU64 (rsp0 - 80#64) .full 0#64 ∗
             X86.ptsToU64 (rsp0 - 88#64) .full vecPtr ∗
             X86.ptsToU64 (rsp0 - 96#64) .full (BitVec.ofNat 64 cap) ∗
             X86.ptsToU64 (rsp0 - 104#64) .full (BitVec.ofNat 64 acc.length) ∗
             X86.ptsToUninit (rsp0 - 128#64) 24 ∗
             X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
             X86.ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
             X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 acc.length) ∗
             X86.ptsTo bufPtr .full acc))) ?_
        exact X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.pure_sepConj_intro_left hReadPre (X86.Entails.refl _)))))))
      fun rb155 => ?_
    refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜rb155.readReg64 .rsp = rsp0 - 136#64 ∧ SysvPreserved sysv6Cc (rb14f.writeReg64 .rsp (rsp0 - 136#64 - 8#64)) rb155⌝ ∗
        ⌜readCallConvRets sysv6Cc rb155 = [.int .w64 (BitVec.ofNat 64 n)]⌝ ∗ _)) ?_
    refine X86.reaches_pure_elim fun hPost155 => X86.reaches_pure_elim fun hRet155 => ?_
    have hRsp155 : rb155.readReg64 .rsp = rsp0 - 136#64 := hPost155.1
    have hRbp155 : rb155.readReg64 .rbp = rsp0 - 8#64 := by
      have := hPost155.2.2.2 (.gpr .rbp) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
      simpa [x86LocEnv, readReg64_writeReg64_ite, hRbp14f] using this
    have hR14155 : rb155.readReg64 .r14 = BitVec.ofNat 64 initCap := by
      have := hPost155.2.2.2 (.gpr .r14) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
      simpa [x86LocEnv, readReg64_writeReg64_ite, hR1414f] using this
    have hDf155 : rb155.rflags.df = false := hPost155.2.2.1.trans hDf14f
    have hRax155 : rb155.readReg64 .rax = BitVec.ofNat 64 n := by
      rw [Helpers.readCallConvRets_sysv6] at hRet155; injection hRet155 with h1 _; injection h1
    -- 0x155: cmp rax, -1; 0x159: jne 0x1e4 TAKEN
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ _)) ?_
    have h155 := step_cmp_reg64_imm (cfg := runCfg)
      (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x155)
      (imm := 0xffffffffffffffff#64) (bs := [0x48#8, 0x83#8, 0xf8#8, 0xff#8]) (r := .rax) (rb := rb155)
      (hNoExt' 0x155 (by decide)) (by decide) (by decide) (by decide)
    refine step_bind_c (dre_code hReal 0x155 4 [0x48#8, 0x83#8, 0xf8#8, 0xff#8] (by decide) (by decide) (by decide))
      h155 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    have hNeNeg1 : BitVec.ofNat 64 n ≠ 0xffffffffffffffff#64 := fun heq => by
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
      have h2 : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
      omega
    have hcc159 : evalCond .ne (computeSub .Q64 (rb155.readReg64 .rax) 0xffffffffffffffff#64 false rb155.rflags.df).2 = true := by
      rw [evalCond, computeSub_Q64_zf_false, hRax155, decide_eq_false hNeNeg1]; rfl
    have h159 := step_jcc_rel_cond (cfg := runCfg)
      (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x159)
      (disp := 0x85#64) (bs := [0x0f#8, 0x85#8, 0x85#8, 0x00#8, 0x00#8, 0x00#8]) (cc := .ne) (taken := true)
      (rb := rb155.setRFlags (computeSub .Q64 (rb155.readReg64 .rax) 0xffffffffffffffff#64 false rb155.rflags.df).2)
      (hNoExt' 0x159 (by decide)) (by decide) (by decide) (by decide) hcc159
    simp only [↓reduceIte] at h159
    refine step_bind_c (dre_codeAt_159 hReal)
      h159 (by sep_perm) ?_
    dsimp only [List.length]
    rw [bv64_add_add_const (pl.atomAddr defaultReadAtom.id) (BitVec.ofNat 64 0x159) (BitVec.ofNat 64 6) 0x85#64 (BitVec.ofNat 64 0x1e4) rfl]
    refine reaches_abstract_rb fun rb1e4 hrb1e4 => ?_
    have hRbp1e4 : rb1e4.readReg64 .rbp = rsp0 - 8#64 := by rw [hrb1e4, readReg64_setRFlags, hRbp155]
    -- 0x1e4..0x1f3
    have h1e4 := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x1e4)
      (disp := -0x58#64) (bs := [0x48#8, 0x8b#8, 0x75#8, 0xa8#8]) (dst := .rsi) (base := .rbp) (rb := rb1e4)
      (q := .full) (v := BitVec.ofNat 64 cap) (hNoExt' 0x1e4 (by decide)) (by decide) (by decide) (by decide)
    dsimp only [List.length] at h1e4; rw [hRbp1e4, bv64_sub_add_sub rsp0 8#64 (-0x58#64) 96#64 rfl] at h1e4
    refine step_bind_c (dre_code hReal 0x1e4 4 [0x48#8, 0x8b#8, 0x75#8, 0xa8#8] (by decide) (by decide) (by decide)) h1e4 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    have h1e8 := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x1e8)
      (disp := -0x60#64) (bs := [0x4c#8, 0x8b#8, 0x6d#8, 0xa0#8]) (dst := .r13) (base := .rbp)
      (rb := rb1e4.writeReg64 .rsi (BitVec.ofNat 64 cap)) (q := .full) (v := BitVec.ofNat 64 acc.length)
      (hNoExt' 0x1e8 (by decide)) (by decide) (by decide) (by decide)
    dsimp only [List.length] at h1e8
    rw [readReg64_writeReg64_of_ne _ (by decide), hRbp1e4, bv64_sub_add_sub rsp0 8#64 (-0x60#64) 104#64 rfl] at h1e8
    refine step_bind_c (dre_code hReal 0x1e8 4 [0x4c#8, 0x8b#8, 0x6d#8, 0xa0#8] (by decide) (by decide) (by decide)) h1e8 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    refine reaches_abstract_rb_pair fun rb1ec hrb1ec => ?_
    have h1ec := step_add_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x1ec)
      (bs := [0x49#8, 0x01#8, 0xc5#8]) (dst := .r13) (src := .rax) (rb := rb1ec)
      (hNoExt' 0x1ec (by decide)) (by decide) (by decide) (by decide)
    refine step_bind_c (dre_code hReal 0x1ec 3 [0x49#8, 0x01#8, 0xc5#8] (by decide) (by decide) (by decide)) h1ec (by sep_perm) ?_
    rw [bv64_add_ofNat]
    refine reaches_abstract_rb fun rb1ef hrb1ef => ?_
    have hRbp1ef : rb1ef.readReg64 .rbp = rsp0 - 8#64 := by
      rw [hrb1ef, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hrb1ec,
        readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hRbp1e4]
    have hRax1ef : rb1ef.readReg64 .rax = BitVec.ofNat 64 n := by
      rw [hrb1ef, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hrb1ec,
        readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
        hrb1e4, readReg64_setRFlags, hRax155]
    have hR131ef : rb1ef.readReg64 .r13 = BitVec.ofNat 64 (acc.length + n) := by
      rw [hrb1ef, readReg64_setRFlags, readReg64_writeReg64_self, hrb1ec,
        readReg64_writeReg64_self, readReg64_writeReg64_of_ne _ (by decide),
        readReg64_writeReg64_of_ne _ (by decide), hrb1e4, readReg64_setRFlags, hRax155, bv64_add_ofNat_nat]
    have hRsi1ef : rb1ef.readReg64 .rsi = BitVec.ofNat 64 cap := by
      rw [hrb1ef, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hrb1ec,
        readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]
    have hRsp1ef : rb1ef.readReg64 .rsp = rsp0 - 136#64 := by
      rw [hrb1ef, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hrb1ec,
        readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
        hrb1e4, readReg64_setRFlags, hRsp155]
    have hR141ef : rb1ef.readReg64 .r14 = BitVec.ofNat 64 initCap := by
      rw [hrb1ef, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hrb1ec,
        readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
        hrb1e4, readReg64_setRFlags, hR14155]
    have hDf1ef : rb1ef.rflags.df = false := by
      rw [hrb1ef, rflags_setRFlags, rflags_df_computeAdd, hrb1ec, rflags_writeReg64, rflags_writeReg64,
        hrb1e4, rflags_setRFlags, rflags_df_computeSub]; exact hDf155
    have h1ef := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x1ef)
      (disp := -0x50#64) (bs := [0x4c#8, 0x8b#8, 0x65#8, 0xb0#8]) (dst := .r12) (base := .rbp) (rb := rb1ef)
      (q := .full) (v := vecPtr) (hNoExt' 0x1ef (by decide)) (by decide) (by decide) (by decide)
    dsimp only [List.length] at h1ef; rw [hRbp1ef, bv64_sub_add_sub rsp0 8#64 (-0x50#64) 88#64 rfl] at h1ef
    refine step_bind_c (dre_code hReal 0x1ef 4 [0x4c#8, 0x8b#8, 0x65#8, 0xb0#8] (by decide) (by decide) (by decide)) h1ef (by sep_perm) ?_
    rw [bv64_add_ofNat]
    have h1f3 := step_mov_mem64_reg64_ptsTo (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x1f3)
      (disp := 0x10#64) (bs := [0x4d#8, 0x89#8, 0x6c#8, 0x24#8, 0x10#8]) (base := .r12) (src := .r13)
      (rb := rb1ef.writeReg64 .r12 vecPtr) (vOld := BitVec.ofNat 64 acc.length)
      (hNoExt' 0x1f3 (by decide)) (by decide) (by decide) (by decide)
    dsimp only [List.length] at h1f3
    rw [readReg64_writeReg64_self, readReg64_writeReg64_of_ne _ (by decide), hR131ef] at h1f3
    refine step_bind_c (dre_code hReal 0x1f3 5 [0x4d#8, 0x89#8, 0x6c#8, 0x24#8, 0x10#8] (by decide) (by decide) (by decide)) h1f3 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    -- 0x1f8: test rax, rax; 0x1fb: je 0x284 NOT taken (n > 0)
    have h1f8 := step_test_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x1f8)
      (bs := [0x48#8, 0x85#8, 0xc0#8]) (r1 := .rax) (r2 := .rax) (rb := rb1ef.writeReg64 .r12 vecPtr)
      (hNoExt' 0x1f8 (by decide)) (by decide) (by decide) (by decide)
    refine step_bind_exists_pure_c (dre_code hReal 0x1f8 3 [0x48#8, 0x85#8, 0xc0#8] (by decide) (by decide) (by decide))
      h1f8 (by sep_perm) fun rb1fb hrb1fb => ?_
    rw [bv64_add_ofNat]
    have hNe0 : BitVec.ofNat 64 n ≠ 0#64 := fun h => by
      have := (bv64_ofNat_eq_iff (by omega) (by decide)).mp h; omega
    have hcc1fb : evalCond .e rb1fb.rflags = false := by
      rw [evalCond, ← rflags_zf_of_agree_af hrb1fb, rflags_setRFlags,
        readReg64_writeReg64_of_ne _ (by decide), hRax1ef]
      simp only [computeLogicFlags, BitVec.and_self, opSizeMask, bv64_and_mask64_st, beq_false_of_ne hNe0]
    have h1fb := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x1fb)
      (disp := 0x83#64) (bs := [0x0f#8, 0x84#8, 0x83#8, 0x00#8, 0x00#8, 0x00#8]) (cc := .e) (taken := false)
      (rb := rb1fb) (hNoExt' 0x1fb (by decide)) (by decide) (by decide) (by decide) hcc1fb
    simp only [Bool.false_eq_true, ↓reduceIte] at h1fb
    refine step_bind_c (dre_code hReal 0x1fb 6 [0x0f#8, 0x84#8, 0x83#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide))
      h1fb (by sep_perm) ?_
    rw [bv64_add_ofNat]
    -- 0x201: cmp BYTE [rbp-0x48], 0x1 (80 7d b8 01) -> CF = true
    have hRbp1fb : rb1fb.readReg64 .rbp = rsp0 - 8#64 := by
      rw [← readReg64_of_agree0 hrb1fb, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hRbp1ef]
    have h201 := step_cmp_mem8_imm (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x201)
      (disp := -0x48#64) (imm := 1#64) (bs := [0x80#8, 0x7d#8, 0xb8#8, 0x01#8]) (base := .rbp)
      (rb := rb1fb) (q := .full) (v := 0#8) (hNoExt' 0x201 (by decide)) (by decide) (by decide) (by decide)
    dsimp only [List.length] at h201; rw [hRbp1fb, bv64_sub_add_sub rsp0 8#64 (-0x48#64) 80#64 rfl] at h201
    refine X86.Reaches.mono_pre (by rw [ptsToU64_zero_eq_head_tail (rsp0 - 80#64)]; sep_perm) ?_
    refine step_bind_c (dre_code hReal 0x201 4 [0x80#8, 0x7d#8, 0xb8#8, 0x01#8] (by decide) (by decide) (by decide)) h201 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    refine reaches_abstract_rb_pair fun rb205 hrb205 => ?_
    -- 0x205: mov eax, 0 (b8 00 00 00 00)
    have h205 := step_mov_reg32_imm (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x205)
      (imm := 0#64) (bs := [0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (rb := rb205)
      (hNoExt' 0x205 (by decide)) (by decide) (by decide) (by decide)
    refine step_bind_c (dre_code hReal 0x205 5 [0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide)) h205 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    -- 0x20a: sbb rax, rax (48 19 c0) -> rax = -1
    have h20a := step_sbb_reg64_self (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x20a)
      (bs := [0x48#8, 0x19#8, 0xc0#8]) (r := .rax)
      (rb := rb205.writeReg64 .rax (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)))
      (hNoExt' 0x20a (by decide)) (by decide) (by decide) (by decide)
    refine step_bind_c (dre_code hReal 0x20a 3 [0x48#8, 0x19#8, 0xc0#8] (by decide) (by decide) (by decide)) h20a (by sep_perm) ?_
    rw [bv64_add_ofNat]
    refine reaches_abstract_rb fun rb20d hrb20d => ?_
    have hRbp20d : rb20d.readReg64 .rbp = rsp0 - 8#64 := by
      rw [hrb20d, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
        readReg64_writeReg64_of_ne _ (by decide), hrb205, readReg64_setRFlags, hRbp1fb]
    have hRax20d : rb20d.readReg64 .rax = 0xffffffffffffffff#64 := by
      have hCf205 : rb205.rflags.cf = true := by
        rw [hrb205, rflags_setRFlags]; exact computeSub_B8_zero_one_cf _
      rw [hrb20d, readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_self,
        rflags_writeReg64, hCf205]
      change (computeSub .Q64 0#64 0#64 true _).1 = 0xffffffffffffffff#64
      exact computeSub_Q64_zero_true_val _
    -- 0x20d: or [rbp-0x38], rax (48 09 45 c8) -> sets [rbp-0x38] = -1
    have h20d := step_or_mem64_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x20d)
      (disp := -0x38#64) (bs := [0x48#8, 0x09#8, 0x45#8, 0xc8#8]) (base := .rbp) (src := .rax)
      (rb := rb20d) (oldVal := maxRead) (hNoExt' 0x20d (by decide)) (by decide) (by decide) (by decide)
    dsimp only [List.length] at h20d
    rw [hRbp20d, bv64_sub_add_sub rsp0 8#64 (-0x38#64) 64#64 rfl, hRax20d, bv64_or_allOnes] at h20d
    refine step_bind_c (dre_code hReal 0x20d 4 [0x48#8, 0x09#8, 0x45#8, 0xc8#8] (by decide) (by decide) (by decide)) h20d (by sep_perm) ?_
    rw [bv64_add_ofNat]
    refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rb' : X86Regs,
        ⌜X86Regs.agreeExcept 0#16 { af := true }
          (rb20d.setRFlags (computeLogicFlags .Q64 0xffffffffffffffff#64 rb20d.rflags.df).1) rb'⌝ ∗
        X86.regsOwn rb') ∗ _)) ?_
    rw [X86.sepExists_sepConj_left]
    refine X86.reaches_exists_elim fun rb211 => ?_
    refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜X86Regs.agreeExcept 0#16 { af := true }
        (rb20d.setRFlags (computeLogicFlags .Q64 0xffffffffffffffff#64 rb20d.rflags.df).1) rb211⌝ ∗ _)) ?_
    refine X86.reaches_pure_elim fun hrb211 => ?_
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ _)) ?_
    have hPres211 : ∀ r : Reg64, r ≠ .rax → rb211.readReg64 r = rb1fb.readReg64 r := fun r hne => by
      rw [← readReg64_of_agree0 hrb211, readReg64_setRFlags, hrb20d, readReg64_setRFlags,
        readReg64_writeReg64_of_ne _ hne.symm, readReg64_writeReg64_of_ne _ hne.symm,
        hrb205, readReg64_setRFlags]
    have hR13211 : rb211.readReg64 .r13 = BitVec.ofNat 64 (acc.length + n) := by
      rw [hPres211 .r13 (by decide), ← readReg64_of_agree0 hrb1fb, readReg64_setRFlags,
        readReg64_writeReg64_of_ne _ (by decide), hR131ef]
    have hRsi211 : rb211.readReg64 .rsi = BitVec.ofNat 64 cap := by
      rw [hPres211 .rsi (by decide), ← readReg64_of_agree0 hrb1fb, readReg64_setRFlags,
        readReg64_writeReg64_of_ne _ (by decide), hRsi1ef]
    have hRsp211 : rb211.readReg64 .rsp = rsp0 - 136#64 := by
      rw [hPres211 .rsp (by decide), ← readReg64_of_agree0 hrb1fb, readReg64_setRFlags,
        readReg64_writeReg64_of_ne _ (by decide), hRsp1ef]
    have hRbp211 : rb211.readReg64 .rbp = rsp0 - 8#64 := by
      rw [hPres211 .rbp (by decide), hRbp1fb]
    have hR12211 : rb211.readReg64 .r12 = vecPtr := by
      rw [hPres211 .r12 (by decide), ← readReg64_of_agree0 hrb1fb, readReg64_setRFlags, readReg64_writeReg64_self]
    have hR14211 : rb211.readReg64 .r14 = BitVec.ofNat 64 initCap := by
      rw [hPres211 .r14 (by decide), ← readReg64_of_agree0 hrb1fb, readReg64_setRFlags,
        readReg64_writeReg64_of_ne _ (by decide), hR141ef]
    have hDf211 : rb211.rflags.df = false := by
      rw [← rflags_df_of_agree_af hrb211, rflags_setRFlags, computeLogicFlags_df,
        hrb20d, rflags_setRFlags, rflags_df_computeSub, rflags_writeReg64,
        hrb205, rflags_setRFlags, rflags_df_computeSub,
        ← rflags_df_of_agree_af hrb1fb, rflags_setRFlags, computeLogicFlags_df, rflags_writeReg64]
      exact hDf1ef
    -- 0x211: cmp r13, rsi (49 39 f5)
    have h211 := step_cmp_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x211)
      (bs := [0x49#8, 0x39#8, 0xf5#8]) (r1 := .r13) (r2 := .rsi) (rb := rb211)
      (hNoExt' 0x211 (by decide)) (by decide) (by decide) (by decide)
    refine step_bind_c (dre_code hReal 0x211 3 [0x49#8, 0x39#8, 0xf5#8] (by decide) (by decide) (by decide)) h211 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    -- Reassemble acc ++ take n and uninit [rbp-0x58], [rbp-0x60]
    have hApp : X86.ptsTo bufPtr .full acc ∗ X86.ptsTo (bufPtr + BitVec.ofNat 64 acc.length) .full ((b :: rem').take n) ⊢
        X86.ptsTo bufPtr .full (acc ++ (b :: rem').take n) :=
      ptsTo_append_tail (le_pow64_of_lt (by rw [List.length_take]; omega))
    have hNewLen : (acc ++ (b :: rem').take n).length = acc.length + n := by
      rw [List.length_append, List.length_take, Nat.min_eq_left hNleRem]
    have hu58 := ptsToU64_to_uninit (rsp0 - 96#64) (BitVec.ofNat 64 cap)
    have hu60 := ptsToU64_to_uninit (rsp0 - 104#64) (BitVec.ofNat 64 acc.length)
    by_cases hFull : acc.length + n = cap
    · -- 0x214: je 0xd5 TAKEN!
      have hcc214 : evalCond .e (computeSub .Q64 (rb211.readReg64 .r13) (rb211.readReg64 .rsi) false rb211.rflags.df).2 = true := by
        rw [evalCond, computeSub_Q64_zf_false, hR13211, hRsi211, hFull, decide_eq_true rfl]
      have h214 := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x214)
        (disp := 0xfffffffffffffebb#64) (bs := [0x0f#8, 0x84#8, 0xbb#8, 0xfe#8, 0xff#8, 0xff#8]) (cc := .e) (taken := true)
        (rb := rb211.setRFlags (computeSub .Q64 (rb211.readReg64 .r13) (rb211.readReg64 .rsi) false rb211.rflags.df).2)
        (hNoExt' 0x214 (by decide)) (by decide) (by decide) (by decide) hcc214
      simp only [↓reduceIte] at h214
      refine step_bind_c (dre_code hReal 0x214 6 [0x0f#8, 0x84#8, 0xbb#8, 0xfe#8, 0xff#8, 0xff#8] (by decide) (by decide) (by decide))
        h214 (by sep_perm) ?_
      dsimp only [List.length]
      rw [bv64_add_add_const (pl.atomAddr defaultReadAtom.id) (BitVec.ofNat 64 0x214) (BitVec.ofNat 64 6)
        0xfffffffffffffebb#64 (BitVec.ofNat 64 0xd5) rfl]
      refine reaches_abstract_rb fun rbNext hrbNext => ?_
      have hk := k0xd5 n rbNext hNpos hNleRem hFull
        (by rw [hrbNext, readReg64_setRFlags, hRsp211])
        (by rw [hrbNext, readReg64_setRFlags, hRbp211])
        (by rw [hrbNext, readReg64_setRFlags, hRsi211])
        (by rw [hrbNext, readReg64_setRFlags, hR12211])
        (by rw [hrbNext, readReg64_setRFlags, hR13211])
        (by rw [hrbNext, readReg64_setRFlags, hR14211])
        (by rw [hrbNext, rflags_setRFlags, rflags_df_computeSub]; exact hDf211)
      refine X86.Reaches.bupd_left ?_ hk
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsToU64 (rsp0 - 96#64) .full (BitVec.ofNat 64 cap) ∗
          X86.ptsToU64 (rsp0 - 104#64) .full (BitVec.ofNat 64 acc.length)) ∗
          (X86.ptsTo bufPtr .full acc ∗ X86.ptsTo (bufPtr + BitVec.ofNat 64 acc.length) .full ((b :: rem').take n)) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono (X86.Entails.trans (X86.sepConj_mono hu58 hu60) (X86.bupd_sepConj _ _))
        (X86.sepConj_mono_left _ hApp)) ?_
      refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
      unfold dreLocals dreVecState; rw [hNewLen, ptsToU64_zero_eq_head_tail (rsp0 - 80#64)]; sep_perm
    · -- 0x214: je 0xd5 NOT taken -> 0x21a: jmp 0x105
      have hLtCap : acc.length + n < cap := by omega
      have hNeCap : BitVec.ofNat 64 (acc.length + n) ≠ BitVec.ofNat 64 cap := fun h =>
        hFull ((bv64_ofNat_eq_iff (by omega) hCapLt).mp h)
      have hcc214 : evalCond .e (computeSub .Q64 (rb211.readReg64 .r13) (rb211.readReg64 .rsi) false rb211.rflags.df).2 = false := by
        rw [evalCond, computeSub_Q64_zf_false, hR13211, hRsi211, decide_eq_false hNeCap]
      have h214 := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x214)
        (disp := 0xfffffffffffffebb#64) (bs := [0x0f#8, 0x84#8, 0xbb#8, 0xfe#8, 0xff#8, 0xff#8]) (cc := .e) (taken := false)
        (rb := rb211.setRFlags (computeSub .Q64 (rb211.readReg64 .r13) (rb211.readReg64 .rsi) false rb211.rflags.df).2)
        (hNoExt' 0x214 (by decide)) (by decide) (by decide) (by decide) hcc214
      simp only [Bool.false_eq_true, ↓reduceIte] at h214
      refine step_bind_c (dre_code hReal 0x214 6 [0x0f#8, 0x84#8, 0xbb#8, 0xfe#8, 0xff#8, 0xff#8] (by decide) (by decide) (by decide))
        h214 (by sep_perm) ?_
      rw [bv64_add_ofNat]
      -- 0x21a: jmp 0x105 (e9 e6 fe ff ff)
      refine reaches_abstract_rb fun rb21a hrb21a => ?_
      have h21a := step_jmp_rel (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x21a)
        (disp := 0xfffffffffffffee6#64) (bs := [0xe9#8, 0xe6#8, 0xfe#8, 0xff#8, 0xff#8]) (rb := rb21a)
        (hNoExt' 0x21a (by decide)) (by decide) (by decide) (by decide)
      refine step_bind_c (dre_code hReal 0x21a 5 [0xe9#8, 0xe6#8, 0xfe#8, 0xff#8, 0xff#8] (by decide) (by decide) (by decide))
        h21a (by sep_perm) ?_
      dsimp only [List.length]
      rw [bv64_add_add_const (pl.atomAddr defaultReadAtom.id) (BitVec.ofNat 64 0x21a) (BitVec.ofNat 64 5)
        0xfffffffffffffee6#64 (BitVec.ofNat 64 0x105) rfl]
      have hk := k0x105 n rb21a hNpos hNleRem hLtCap
        (by rw [hrb21a, readReg64_setRFlags, hRsp211])
        (by rw [hrb21a, readReg64_setRFlags, hRbp211])
        (by rw [hrb21a, readReg64_setRFlags, hRsi211])
        (by rw [hrb21a, readReg64_setRFlags, hR12211])
        (by rw [hrb21a, readReg64_setRFlags, hR13211])
        (by rw [hrb21a, readReg64_setRFlags, hR14211])
        (by rw [hrb21a, rflags_setRFlags, rflags_df_computeSub]; exact hDf211)
      refine X86.Reaches.bupd_left ?_ hk
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsToU64 (rsp0 - 96#64) .full (BitVec.ofNat 64 cap) ∗
          X86.ptsToU64 (rsp0 - 104#64) .full (BitVec.ofNat 64 acc.length)) ∗
          (X86.ptsTo bufPtr .full acc ∗ X86.ptsTo (bufPtr + BitVec.ofNat 64 acc.length) .full ((b :: rem').take n)) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono (X86.Entails.trans (X86.sepConj_mono hu58 hu60) (X86.bupd_sepConj _ _))
        (X86.sepConj_mono_left _ hApp)) ?_
      refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
      unfold dreLocals dreVecState; rw [hNewLen, ptsToU64_zero_eq_head_tail (rsp0 - 80#64)]; sep_perm

private theorem step_lea_baseIndex1 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst base idx : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lea .Q64 dst { base := some base, index := some (idx, .s1), disp := 0#64 }, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (rb.readReg64 base + rb.readReg64 idx))) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAddr, evalEffectiveOffset, Scale.shift, CpuState.writeRegSize]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, BitVec.shiftLeft_zero]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ptsToU32_to_uninit (addr : BitVec 64) (v : BitVec 32) :
    X86.ptsToU32 addr .full v ⊢ |==> X86.ptsToUninit addr 4 := by
  simpa [X86.ptsToU32, AsmCore.leBytes32] using X86.ptsTo_to_uninit (addr := addr) (bs := AsmCore.leBytes32 v)

private theorem dre_uninit24_reassemble (addr newPtr : BitVec 64) :
    X86.ptsToU32 addr .full 0#32 ∗ X86.ptsToUninit (addr + 4#64) 4 ∗
    X86.ptsToU64 (addr + 8#64) .full newPtr ∗ X86.ptsToUninit (addr + 16#64) 8 ⊢
      |==> X86.ptsToUninit addr 24 := by
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsToU32 addr .full 0#32 ∗ X86.ptsToU64 (addr + 8#64) .full newPtr) ∗
      (X86.ptsToUninit (addr + 4#64) 4 ∗ X86.ptsToUninit (addr + 16#64) 8))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _
    (X86.Entails.trans (X86.sepConj_mono (ptsToU32_to_uninit addr 0#32)
      (ptsToU64_to_uninit (addr + 8#64) newPtr)) (X86.bupd_sepConj _ _))) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
  have h8a : X86.ptsToUninit addr 4 ∗ X86.ptsToUninit (addr + 4#64) 4 ⊢ X86.ptsToUninit addr 8 := by
    have h := (X86.ptsToUninit_add (addr := addr) (n := 4) (m := 4) (Nat.le_trans (by decide) le256_pow64)).symm
    exact X86.Entails.of_eq h
  have h16 : X86.ptsToUninit (addr + 8#64) 8 ∗ X86.ptsToUninit (addr + 16#64) 8 ⊢
      X86.ptsToUninit (addr + 8#64) 16 := by
    have h := (X86.ptsToUninit_add (addr := addr + 8#64) (n := 8) (m := 8) (Nat.le_trans (by decide) le256_pow64)).symm
    rw [show addr + 8#64 + BitVec.ofNat 64 8 = addr + 16#64 from by bv_omega] at h
    exact X86.Entails.of_eq h
  have h24 : X86.ptsToUninit addr 8 ∗ X86.ptsToUninit (addr + 8#64) 16 ⊢ X86.ptsToUninit addr 24 := by
    have h := (X86.ptsToUninit_add (addr := addr) (n := 8) (m := 16) (Nat.le_trans (by decide) le256_pow64)).symm
    exact X86.Entails.of_eq h
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsToUninit addr 4 ∗ X86.ptsToUninit (addr + 4#64) 4) ∗
      (X86.ptsToUninit (addr + 8#64) 8 ∗ X86.ptsToUninit (addr + 16#64) 8))) ?_
  exact X86.Entails.trans (X86.sepConj_mono h8a h16) h24

private theorem computeSub_D32_zero_one_zf (df : Bool) :
    (computeSub .D32 (BitVec.zeroExtend 64 0#32) (1#64 &&& 0xffffffff#64) false df).2.zf = false := by
  simp only [computeSub, opSizeMask, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; decide

private theorem dre_grow_21f
    {runCfg : X86.RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {retAddr rsp0 vecPtr bufPtr maxRead : BitVec 64}
    {stackCap calleeStack initCap cap : Nat}
    {bsInit readBytes acc rem : List (BitVec 8)}
    {rb0 rb : X86Regs}
    (stream : DefaultReadStream runCfg pl ctx vecPtr calleeStack)
    (hReal : codeAtomRealizesSlice defaultReadAtom pl slice = true)
    (hNoExt : ∀ off, off < defaultReadAtom.bytes.length →
      runCfg.prog.externAt? (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 off) = none)
    (hReadDef : pl.isUndefWeakTarget (.sym "read" false) = false) (hReadGot : ctx ⊢ GotSlotFrozen pl (.sym "read" false))
    (hStack : 144 + calleeStack ≤ stackCap) (hCapLe64 : stackCap ≤ 2 ^ 64)
    (hAlign136 : X86.rspAligned16 (rsp0 - 136#64)) (hRsp136Ge8 : 8 ≤ (rsp0 - 136#64).toNat)
    (hTotBound : 2 * (bsInit.length + readBytes.length) + 32 < 2 ^ 64)
    (hAccRem : acc ++ rem = bsInit ++ readBytes)
    (hInitLeAcc : bsInit.length ≤ acc.length)
    (hAccEqCap : acc.length = cap) (hCapLt : cap < 2 ^ 64)
    (hMaxPos : 0 < maxRead.toNat)
    (hRsp0 : rb0.readReg64 .rsp = rsp0) (hDf0 : rb0.rflags.df = false)
    (hRsp : rb.readReg64 .rsp = rsp0 - 136#64) (hRbp : rb.readReg64 .rbp = rsp0 - 8#64)
    (hRsi : rb.readReg64 .rsi = BitVec.ofNat 64 cap)
    (hR12 : rb.readReg64 .r12 = vecPtr)
    (hR13 : rb.readReg64 .r13 = BitVec.ofNat 64 acc.length)
    (hR14 : rb.readReg64 .r14 = BitVec.ofNat 64 initCap)
    (hR15 : rb.readReg64 .r15 = bufPtr)
    (hDf : rb.rflags.df = false)
    (k0xd5 : ∀ (newCap : Nat) (newPtr : BitVec 64) (n : Nat) (rbNext : X86Regs),
      acc.length < newCap → newCap < 2 ^ 64 →
      0 < n → n ≤ rem.length → acc.length + n = newCap →
      rbNext.readReg64 .rsp = rsp0 - 136#64 → rbNext.readReg64 .rbp = rsp0 - 8#64 →
      rbNext.readReg64 .rsi = BitVec.ofNat 64 newCap →
      rbNext.readReg64 .r12 = vecPtr →
      rbNext.readReg64 .r13 = BitVec.ofNat 64 (acc.length + n) →
      rbNext.readReg64 .r14 = BitVec.ofNat 64 initCap →
      rbNext.rflags.df = false →
      X86.Reaches runCfg (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xd5)
        (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ ctx ∗ X86.regsOwn rbNext ∗
         dreSavedFrame rsp0 retAddr rb0 ∗
         dreLocals rsp0 bsInit.length initCap 0xffffffffffffffff#64 vecPtr ∗
         X86.stackBytes (rsp0 - 136#64) (stackCap - 136) ∗
         dreVecState vecPtr newCap newPtr (acc ++ rem.take n) ∗
         stream.inv newCap newPtr (acc ++ rem.take n) (rem.drop n))
        (dreFinalPost retAddr rsp0 vecPtr stackCap bsInit readBytes rb0
          (fun c p => stream.inv c p (bsInit ++ readBytes) [])))
    (k0x105 : ∀ (newCap : Nat) (newPtr : BitVec 64) (n : Nat) (rbNext : X86Regs),
      acc.length < newCap → newCap < 2 ^ 64 →
      0 < n → n ≤ rem.length → acc.length + n < newCap →
      rbNext.readReg64 .rsp = rsp0 - 136#64 → rbNext.readReg64 .rbp = rsp0 - 8#64 →
      rbNext.readReg64 .rsi = BitVec.ofNat 64 newCap →
      rbNext.readReg64 .r12 = vecPtr →
      rbNext.readReg64 .r13 = BitVec.ofNat 64 (acc.length + n) →
      rbNext.readReg64 .r14 = BitVec.ofNat 64 initCap →
      rbNext.rflags.df = false →
      X86.Reaches runCfg (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x105)
        (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ ctx ∗ X86.regsOwn rbNext ∗
         dreSavedFrame rsp0 retAddr rb0 ∗
         dreLocals rsp0 bsInit.length initCap 0xffffffffffffffff#64 vecPtr ∗
         X86.stackBytes (rsp0 - 136#64) (stackCap - 136) ∗
         dreVecState vecPtr newCap newPtr (acc ++ rem.take n) ∗
         stream.inv newCap newPtr (acc ++ rem.take n) (rem.drop n))
        (dreFinalPost retAddr rsp0 vecPtr stackCap bsInit readBytes rb0
          (fun c p => stream.inv c p (bsInit ++ readBytes) []))) :
    X86.Reaches runCfg (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x21f)
      (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ ctx ∗ X86.regsOwn rb ∗
       dreSavedFrame rsp0 retAddr rb0 ∗
       dreLocals rsp0 bsInit.length initCap maxRead vecPtr ∗
       X86.stackBytes (rsp0 - 136#64) (stackCap - 136) ∗
       dreVecState vecPtr cap bufPtr acc ∗
       stream.inv cap bufPtr acc rem)
      (dreFinalPost retAddr rsp0 vecPtr stackCap bsInit readBytes rb0
        (fun c p => stream.inv c p (bsInit ++ readBytes) [])) := by
  have hNoExt' : ∀ off, off < 721 →
      runCfg.prog.externAt? (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 off) = none := hNoExt
  have hAccLeTot : acc.length ≤ bsInit.length + readBytes.length := by
    have := congrArg List.length hAccRem; rw [List.length_append, List.length_append] at this; omega
  let newCap : Nat := max (2 * cap) (cap + 32)
  have hNewCapLt : newCap < 2 ^ 64 := by omega
  have hCapPlus32Lt : cap + 32 < 2 ^ 64 := by omega
  have hTwoCapLt : 2 * cap < 2 ^ 64 := by omega
  -- 0x21f: lea rax, [rsi+0x20] (48 8d 46 20)
  have h21f := step_lea_baseDisp (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x21f)
    (disp := 0x20#64) (bs := [0x48#8, 0x8d#8, 0x46#8, 0x20#8]) (dst := .rax) (base := .rsi) (rb := rb)
    (hNoExt' 0x21f (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x21f 4 [0x48#8, 0x8d#8, 0x46#8, 0x20#8] (by decide) (by decide) (by decide)) h21f (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x223: lea rbx, [rsi+rsi*1] (48 8d 1c 36)
  have h223 := step_lea_baseIndex1 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x223)
    (bs := [0x48#8, 0x8d#8, 0x1c#8, 0x36#8]) (dst := .rbx) (base := .rsi) (idx := .rsi)
    (rb := rb.writeReg64 .rax (rb.readReg64 .rsi + 0x20#64))
    (hNoExt' 0x223 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x223 4 [0x48#8, 0x8d#8, 0x1c#8, 0x36#8] (by decide) (by decide) (by decide)) h223 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb227 hrb227 => ?_
  have hRax227 : rb227.readReg64 .rax = BitVec.ofNat 64 (cap + 32) := by
    rw [hrb227, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self, hRsi]
    exact bv64_add_ofNat_nat
  have hRbx227 : rb227.readReg64 .rbx = BitVec.ofNat 64 (2 * cap) := by
    rw [hrb227, readReg64_writeReg64_self, readReg64_writeReg64_of_ne _ (by decide), hRsi]
    rw [bv64_add_ofNat_nat, show cap + cap = 2 * cap by omega]
  have hPres227 : ∀ r : Reg64, r ≠ .rax → r ≠ .rbx → rb227.readReg64 r = rb.readReg64 r := fun r h1 h2 => by
    rw [hrb227, readReg64_writeReg64_of_ne _ h2.symm, readReg64_writeReg64_of_ne _ h1.symm]
  have hDf227 : rb227.rflags.df = false := by rw [hrb227, rflags_writeReg64, rflags_writeReg64]; exact hDf
  -- 0x227: cmp rax, rbx (48 39 d8); 0x22a: cmova rbx, rax (48 0f 47 d8)
  have h227 := step_cmp_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x227)
    (bs := [0x48#8, 0x39#8, 0xd8#8]) (r1 := .rax) (r2 := .rbx) (rb := rb227)
    (hNoExt' 0x227 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x227 3 [0x48#8, 0x39#8, 0xd8#8] (by decide) (by decide) (by decide)) h227 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  have h22a := step_cmovcc_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x22a)
    (bs := [0x48#8, 0x0f#8, 0x47#8, 0xd8#8]) (cc := .a) (dst := .rbx) (src := .rax)
    (rb := rb227.setRFlags (computeSub .Q64 (rb227.readReg64 .rax) (rb227.readReg64 .rbx) false rb227.rflags.df).2)
    (hNoExt' 0x22a (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x22a 4 [0x48#8, 0x0f#8, 0x47#8, 0xd8#8] (by decide) (by decide) (by decide)) h22a (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb22e hrb22e => ?_
  have hRbx22e : rb22e.readReg64 .rbx = BitVec.ofNat 64 newCap := by
    rw [hrb22e, rflags_setRFlags]
    split
    · rename_i hc
      rw [readReg64_writeReg64_self, readReg64_setRFlags]
      have h := dre_cmov_a_val (a := rb227.readReg64 .rax) (b := rb227.readReg64 .rbx) (df := rb227.rflags.df)
      rw [ite_eq_left hc] at h
      rw [h, hRax227, hRbx227, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCapPlus32Lt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTwoCapLt, Nat.max_comm]
    · rename_i hc
      rw [readReg64_setRFlags]
      have h := dre_cmov_a_val (a := rb227.readReg64 .rax) (b := rb227.readReg64 .rbx) (df := rb227.rflags.df)
      rw [ite_eq_right hc] at h
      rw [h, hRax227, hRbx227, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCapPlus32Lt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTwoCapLt, Nat.max_comm]
  have hPres22e : ∀ r : Reg64, r ≠ .rax → r ≠ .rbx → rb22e.readReg64 r = rb.readReg64 r := fun r h1 h2 => by
    rw [hrb22e]; split
    · rw [readReg64_writeReg64_of_ne _ h2.symm, readReg64_setRFlags, hPres227 r h1 h2]
    · rw [readReg64_setRFlags, hPres227 r h1 h2]
  have hDf22e : rb22e.rflags.df = false := by
    rw [hrb22e]; split
    · rw [rflags_writeReg64, rflags_setRFlags, rflags_df_computeSub]; exact hDf227
    · rw [rflags_setRFlags, rflags_df_computeSub]; exact hDf227
  -- 0x22e: mov r8d, 1; 0x234: mov r9d, 1; 0x23a: lea rdi, [rbp-0x78]; 0x23e: mov rdx, r15; 0x241: mov rcx, rbx
  have h22e := step_mov_reg32_imm (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x22e)
    (imm := 1#64) (bs := [0x41#8, 0xb8#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .r8) (rb := rb22e)
    (hNoExt' 0x22e (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x22e 6 [0x41#8, 0xb8#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide)) h22e (by sep_perm) ?_
  rw [bv64_add_ofNat]
  have h234 := step_mov_reg32_imm (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x234)
    (imm := 1#64) (bs := [0x41#8, 0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .r9)
    (rb := rb22e.writeReg64 .r8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)))
    (hNoExt' 0x234 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x234 6 [0x41#8, 0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide)) h234 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb23a hrb23a => ?_
  have h23a := step_lea_baseDisp (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x23a)
    (disp := -0x78#64) (bs := [0x48#8, 0x8d#8, 0x7d#8, 0x88#8]) (dst := .rdi) (base := .rbp) (rb := rb23a)
    (hNoExt' 0x23a (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x23a 4 [0x48#8, 0x8d#8, 0x7d#8, 0x88#8] (by decide) (by decide) (by decide)) h23a (by sep_perm) ?_
  rw [bv64_add_ofNat]
  have h23e := step_mov_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x23e)
    (bs := [0x4c#8, 0x89#8, 0xfa#8]) (dst := .rdx) (src := .r15)
    (rb := rb23a.writeReg64 .rdi (rb23a.readReg64 .rbp + -0x78#64))
    (hNoExt' 0x23e (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x23e 3 [0x4c#8, 0x89#8, 0xfa#8] (by decide) (by decide) (by decide)) h23e (by sep_perm) ?_
  rw [bv64_add_ofNat]
  have h241 := step_mov_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x241)
    (bs := [0x48#8, 0x89#8, 0xd9#8]) (dst := .rcx) (src := .rbx)
    (rb := (rb23a.writeReg64 .rdi (rb23a.readReg64 .rbp + -0x78#64)).writeReg64 .rdx
      ((rb23a.writeReg64 .rdi (rb23a.readReg64 .rbp + -0x78#64)).readReg64 .r15))
    (hNoExt' 0x241 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x241 3 [0x48#8, 0x89#8, 0xd9#8] (by decide) (by decide) (by decide)) h241 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb244 hrb244 => ?_
  have hPres244 : ∀ r : Reg64, r ≠ .r8 → r ≠ .r9 → r ≠ .rdi → r ≠ .rdx → r ≠ .rcx →
      rb244.readReg64 r = rb22e.readReg64 r := fun r h1 h2 h3 h4 h5 => by
    rw [hrb244, readReg64_writeReg64_of_ne _ h5.symm, readReg64_writeReg64_of_ne _ h4.symm,
      readReg64_writeReg64_of_ne _ h3.symm, hrb23a, readReg64_writeReg64_of_ne _ h2.symm,
      readReg64_writeReg64_of_ne _ h1.symm]
  have hRsp244 : rb244.readReg64 .rsp = rsp0 - 136#64 := by
    rw [hPres244 .rsp (by decide) (by decide) (by decide) (by decide) (by decide),
      hPres22e .rsp (by decide) (by decide), hRsp]
  have hRbp244 : rb244.readReg64 .rbp = rsp0 - 8#64 := by
    rw [hPres244 .rbp (by decide) (by decide) (by decide) (by decide) (by decide),
      hPres22e .rbp (by decide) (by decide), hRbp]
  have hRbx244 : rb244.readReg64 .rbx = BitVec.ofNat 64 newCap := by
    rw [hPres244 .rbx (by decide) (by decide) (by decide) (by decide) (by decide), hRbx22e]
  have hR12244 : rb244.readReg64 .r12 = vecPtr := by
    rw [hPres244 .r12 (by decide) (by decide) (by decide) (by decide) (by decide),
      hPres22e .r12 (by decide) (by decide), hR12]
  have hR13244 : rb244.readReg64 .r13 = BitVec.ofNat 64 acc.length := by
    rw [hPres244 .r13 (by decide) (by decide) (by decide) (by decide) (by decide),
      hPres22e .r13 (by decide) (by decide), hR13]
  have hR14244 : rb244.readReg64 .r14 = BitVec.ofNat 64 initCap := by
    rw [hPres244 .r14 (by decide) (by decide) (by decide) (by decide) (by decide),
      hPres22e .r14 (by decide) (by decide), hR14]
  have hDf244 : rb244.rflags.df = false := by
    rw [hrb244, rflags_writeReg64, rflags_writeReg64, rflags_writeReg64, hrb23a,
      rflags_writeReg64, rflags_writeReg64]; exact hDf22e
  have hGrowPre : rb244.readReg64 .rdi = rsp0 - 128#64 ∧
      rb244.readReg64 .rsi = BitVec.ofNat 64 cap ∧
      rb244.readReg64 .rdx = bufPtr ∧
      rb244.readReg64 .rcx = BitVec.ofNat 64 newCap ∧
      rb244.readReg64 .r8 = 1#64 ∧ rb244.readReg64 .r9 = 1#64 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrb244, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
        readReg64_writeReg64_self, hrb23a, readReg64_writeReg64_of_ne _ (by decide),
        readReg64_writeReg64_of_ne _ (by decide), hPres22e .rbp (by decide) (by decide), hRbp]
      exact bv64_sub_add_sub rsp0 8#64 (-0x78#64) 128#64 rfl
    · rw [hPres244 .rsi (by decide) (by decide) (by decide) (by decide) (by decide),
        hPres22e .rsi (by decide) (by decide), hRsi]
    · rw [hrb244, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self,
        readReg64_writeReg64_of_ne _ (by decide), hrb23a, readReg64_writeReg64_of_ne _ (by decide),
        readReg64_writeReg64_of_ne _ (by decide), hPres22e .r15 (by decide) (by decide), hR15]
    · rw [hrb244, readReg64_writeReg64_self, readReg64_writeReg64_of_ne _ (by decide),
        readReg64_writeReg64_of_ne _ (by decide), hrb23a, readReg64_writeReg64_of_ne _ (by decide),
        readReg64_writeReg64_of_ne _ (by decide), hRbx22e]
    · rw [hrb244, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
        readReg64_writeReg64_of_ne _ (by decide), hrb23a, readReg64_writeReg64_of_ne _ (by decide),
        readReg64_writeReg64_self]; rfl
    · rw [hrb244, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
        readReg64_writeReg64_of_ne _ (by decide), hrb23a, readReg64_writeReg64_self]; rfl
  -- 0x244: call finish_grow
  have hGrowSpec := stream.finish_grow (rsp0 - 128#64) cap bufPtr acc rem hAccEqCap hCapLt hNewCapLt
  have hLen := (codeAtomRealizesSlice_bounds hReal).1
  have hOp244 : (slice.drop 0x244).take 1 = [0xe8#8] := by
    rw [codeAtomRealizesSlice_slice_eq_of_bool hReal dre_noReloc_244_1, dre_op_244_1]
  have hGrowCall := step_plt32_call (runCfg := runCfg) (atom := defaultReadAtom) (pl := pl) (slice := slice)
    (off := 0x244) (r := dreRelocGrow) (ctx := ctx)
    (fnSpec := finishGrowVecU8OkFnSpec (rsp0 - 128#64) cap bufPtr newCap
      (X86.ptsTo bufPtr .full acc ∗ stream.inv cap bufPtr acc rem)
      (fun newPtr =>
        X86.ptsTo newPtr .full acc ∗
        X86.ptsToUninit (newPtr + BitVec.ofNat 64 acc.length) (newCap - acc.length) ∗
        stream.inv newCap newPtr acc rem)
      calleeStack)
    (rb := rb244) (cap := stackCap - 136)
    hReal hLen dre_rGrow_mem rfl rfl rfl (dre_notTls _) rfl
    dre_bound_244 hOp244 (hNoExt' 0x244 (by decide))
    (by simp [finishGrowVecU8OkFnSpec, sysv6Cc, mkX86Cc])
    (by rw [hRsp244]; exact hAlign136) (by rw [hRsp244]; exact hRsp136Ge8)
    hDf244 (by dsimp only [finishGrowVecU8OkFnSpec]; omega)
    (by rw [dre_grow_targetBase]; exact hGrowSpec)
  rw [hRsp244] at hGrowCall
  dsimp only [finishGrowVecU8OkFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hGrowCall
  rw [Helpers.readCallConvArgs_sysv6] at hGrowCall
  simp only [X86.emp_sepConj] at hGrowCall
  refine step_call_bind_frame hGrowCall
    (by
      unfold dreLocals dreVecState
      have hZeroUninit : X86.ptsToUninit (bufPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) = X86.emp := by
        rw [hAccEqCap, Nat.sub_self, X86.ptsToUninit_zero]
      rw [hZeroUninit]
      have hdupCode := X86.Entails.of_eq (X86.pers_dup (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice))
      have hdupCtx := X86.Entails.of_eq (X86.pers_dup ctx)
      refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ ctx ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono hdupCode (X86.sepConj_mono_left _ hdupCtx)) ?_
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ ctx ∗ X86.regsOwn rb244 ∗
          X86.stackBytes (rsp0 - 136#64) (stackCap - 136) ∗
          (X86.ptsToUninit (rsp0 - 128#64) 24 ∗ X86.ptsTo bufPtr .full acc ∗ stream.inv cap bufPtr acc rem)) ∗
          (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ ctx ∗ dreSavedFrame rsp0 retAddr rb0 ∗
           X86.ptsToU64 (rsp0 - 56#64) .full (BitVec.ofNat 64 bsInit.length) ∗
           X86.ptsToU64 (rsp0 - 64#64) .full maxRead ∗
           X86.ptsToU64 (rsp0 - 72#64) .full (BitVec.ofNat 64 initCap) ∗
           X86.ptsToU64 (rsp0 - 80#64) .full 0#64 ∗
           X86.ptsToU64 (rsp0 - 88#64) .full vecPtr ∗
           X86.ptsToUninit (rsp0 - 96#64) 8 ∗
           X86.ptsToUninit (rsp0 - 104#64) 8 ∗
           X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
           X86.ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
           X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 acc.length)))) ?_
      exact X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.pure_sepConj_intro_left hGrowPre (X86.Entails.refl _)))))))
    fun rb249 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ ((∃ₛ newPtr : BitVec 64,
      X86.ptsToU32 (rsp0 - 128#64) .full 0#32 ∗
      X86.ptsToUninit (rsp0 - 128#64 + 4#64) 4 ∗
      X86.ptsToU64 (rsp0 - 128#64 + 8#64) .full newPtr ∗
      X86.ptsToUninit (rsp0 - 128#64 + 16#64) 8 ∗
      X86.ptsTo newPtr .full acc ∗
      X86.ptsToUninit (newPtr + BitVec.ofNat 64 acc.length) (newCap - acc.length) ∗
      stream.inv newCap newPtr acc rem) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.Reaches.exists_left fun newPtr => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb249.readReg64 .rsp = rsp0 - 136#64 ∧ SysvPreserved sysv6Cc (rb244.writeReg64 .rsp (rsp0 - 136#64 - 8#64)) rb249⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hPost249 => ?_
  have hRsp249 : rb249.readReg64 .rsp = rsp0 - 136#64 := hPost249.1
  have hRbp249 : rb249.readReg64 .rbp = rsp0 - 8#64 := by
    have := hPost249.2.2.2 (.gpr .rbp) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    simpa [x86LocEnv, readReg64_writeReg64_ite, hRbp244] using this
  have hRbx249 : rb249.readReg64 .rbx = BitVec.ofNat 64 newCap := by
    have := hPost249.2.2.2 (.gpr .rbx) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    simpa [x86LocEnv, readReg64_writeReg64_ite, hRbx244] using this
  have hR12249 : rb249.readReg64 .r12 = vecPtr := by
    have := hPost249.2.2.2 (.gpr .r12) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    simpa [x86LocEnv, readReg64_writeReg64_ite, hR12244] using this
  have hR13249 : rb249.readReg64 .r13 = BitVec.ofNat 64 acc.length := by
    have := hPost249.2.2.2 (.gpr .r13) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    simpa [x86LocEnv, readReg64_writeReg64_ite, hR13244] using this
  have hR14249 : rb249.readReg64 .r14 = BitVec.ofNat 64 initCap := by
    have := hPost249.2.2.2 (.gpr .r14) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    simpa [x86LocEnv, readReg64_writeReg64_ite, hR14244] using this
  have hDf249 : rb249.rflags.df = false := hPost249.2.2.1.trans hDf244
  -- 0x249: cmp DWORD PTR [rbp-0x78], 1 (83 7d 88 01); 0x24d: je 0x296 (74 47) NOT taken
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ _)) ?_
  have h249 := step_cmp_mem32_imm (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x249)
    (disp := -0x78#64) (imm := 1#64) (bs := [0x83#8, 0x7d#8, 0x88#8, 0x01#8])
    (base := .rbp) (rb := rb249) (q := .full) (v := 0#32)
    (hNoExt' 0x249 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h249
  rw [hRbp249, bv64_sub_add_sub rsp0 8#64 (-0x78#64) 128#64 rfl] at h249
  refine step_bind_c (dre_code hReal 0x249 4 [0x83#8, 0x7d#8, 0x88#8, 0x01#8] (by decide) (by decide) (by decide)) h249 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  have hcc24d : evalCond .e (computeSub .D32 (BitVec.zeroExtend 64 0#32) (1#64 &&& 0xffffffff#64) false rb249.rflags.df).2 = false := by
    rw [evalCond]; exact computeSub_D32_zero_one_zf _
  have h24d := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x24d)
    (disp := 0x47#64) (bs := [0x74#8, 0x47#8]) (cc := .e) (taken := false)
    (rb := rb249.setRFlags (computeSub .D32 (BitVec.zeroExtend 64 0#32) (1#64 &&& 0xffffffff#64) false rb249.rflags.df).2)
    (hNoExt' 0x24d (by decide)) (by decide) (by decide) (by decide) hcc24d
  simp only [Bool.false_eq_true, ↓reduceIte] at h24d
  refine step_bind_c (dre_code hReal 0x24d 2 [0x74#8, 0x47#8] (by decide) (by decide) (by decide)) h24d (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb24f hrb24f => ?_
  have hRbp24f : rb24f.readReg64 .rbp = rsp0 - 8#64 := by rw [hrb24f, readReg64_setRFlags, hRbp249]
  -- 0x24f: mov r15, [rbp-0x70] (4c 8b 7d 90)
  have h24f := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x24f)
    (disp := -0x70#64) (bs := [0x4c#8, 0x8b#8, 0x7d#8, 0x90#8]) (dst := .r15) (base := .rbp) (rb := rb24f)
    (q := .full) (v := newPtr) (hNoExt' 0x24f (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h24f
  rw [hRbp24f, show rsp0 - 8#64 + -0x70#64 = rsp0 - 128#64 + 8#64 from by bv_omega] at h24f
  refine step_bind_c (dre_code hReal 0x24f 4 [0x4c#8, 0x8b#8, 0x7d#8, 0x90#8] (by decide) (by decide) (by decide)) h24f (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x253: mov [r12+8], r15 (4d 89 7c 24 08)
  have hR1224f : (rb24f.writeReg64 .r15 newPtr).readReg64 .r12 = vecPtr := by
    rw [readReg64_writeReg64_of_ne _ (by decide), hrb24f, readReg64_setRFlags, hR12249]
  have hRbx24f : (rb24f.writeReg64 .r15 newPtr).readReg64 .rbx = BitVec.ofNat 64 newCap := by
    rw [readReg64_writeReg64_of_ne _ (by decide), hrb24f, readReg64_setRFlags, hRbx249]
  have h253 := step_mov_mem64_reg64_ptsTo (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x253)
    (disp := 8#64) (bs := [0x4d#8, 0x89#8, 0x7c#8, 0x24#8, 0x08#8]) (base := .r12) (src := .r15)
    (rb := rb24f.writeReg64 .r15 newPtr) (vOld := bufPtr)
    (hNoExt' 0x253 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h253
  rw [hR1224f, readReg64_writeReg64_self] at h253
  refine step_bind_c (dre_code hReal 0x253 5 [0x4d#8, 0x89#8, 0x7c#8, 0x24#8, 0x08#8] (by decide) (by decide) (by decide)) h253 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x258: mov [r12], rbx (49 89 1c 24)
  have h258 := step_mov_mem64_reg64_ptsTo (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x258)
    (disp := 0#64) (bs := [0x49#8, 0x89#8, 0x1c#8, 0x24#8]) (base := .r12) (src := .rbx)
    (rb := rb24f.writeReg64 .r15 newPtr) (vOld := BitVec.ofNat 64 cap)
    (hNoExt' 0x258 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h258
  rw [hR1224f, BitVec.add_zero, hRbx24f] at h258
  refine step_bind_c (dre_code hReal 0x258 4 [0x49#8, 0x89#8, 0x1c#8, 0x24#8] (by decide) (by decide) (by decide)) h258 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x25c: jmp 0x117 (e9 b6 fe ff ff)
  have h25c := step_jmp_rel (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x25c)
    (disp := 0xfffffffffffffeb6#64) (bs := [0xe9#8, 0xb6#8, 0xfe#8, 0xff#8, 0xff#8])
    (rb := rb24f.writeReg64 .r15 newPtr)
    (hNoExt' 0x25c (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x25c 5 [0xe9#8, 0xb6#8, 0xfe#8, 0xff#8, 0xff#8] (by decide) (by decide) (by decide)) h25c (by sep_perm) ?_
  dsimp only [List.length]
  rw [bv64_add_add_const (pl.atomAddr defaultReadAtom.id) (BitVec.ofNat 64 0x25c) (BitVec.ofNat 64 5)
    0xfffffffffffffeb6#64 (BitVec.ofNat 64 0x117) rfl]
  have hAccLtNew : acc.length < newCap := by omega
  have hread := dre_read_117 (runCfg := runCfg) (pl := pl) (slice := slice) (ctx := ctx)
    (retAddr := retAddr) (rsp0 := rsp0) (vecPtr := vecPtr) (bufPtr := newPtr) (maxRead := maxRead)
    (stackCap := stackCap) (calleeStack := calleeStack) (initCap := initCap) (cap := newCap)
    (bsInit := bsInit) (readBytes := readBytes) (acc := acc) (rem := rem)
    (rb0 := rb0) (rb := rb24f.writeReg64 .r15 newPtr) stream
    hReal hNoExt hReadDef hReadGot (by omega) hCapLe64 (by omega) hAlign136 hRsp136Ge8
    hRsp0 hDf0 hAccRem hInitLeAcc hAccLtNew hNewCapLt (by omega) hMaxPos
    (by rw [readReg64_writeReg64_of_ne _ (by decide), hrb24f, readReg64_setRFlags, hRsp249])
    (by rw [readReg64_writeReg64_of_ne _ (by decide), hRbp24f])
    (by rw [readReg64_writeReg64_of_ne _ (by decide), hrb24f, readReg64_setRFlags, hRbx249])
    (by rw [readReg64_writeReg64_of_ne _ (by decide), hrb24f, readReg64_setRFlags, hR12249])
    (by rw [readReg64_writeReg64_of_ne _ (by decide), hrb24f, readReg64_setRFlags, hR13249])
    (by rw [readReg64_writeReg64_of_ne _ (by decide), hrb24f, readReg64_setRFlags, hR14249])
    (by rw [readReg64_writeReg64_self])
    (by rw [rflags_writeReg64, hrb24f, rflags_setRFlags, rflags_df_computeSub]; exact hDf249)
    (fun n rbNext => k0xd5 newCap newPtr n rbNext hAccLtNew hNewCapLt)
    (fun n rbNext => k0x105 newCap newPtr n rbNext hAccLtNew hNewCapLt)
  refine X86.Reaches.bupd_left ?_ hread
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsToU32 (rsp0 - 128#64) .full 0#32 ∗ X86.ptsToUninit (rsp0 - 128#64 + 4#64) 4 ∗
      X86.ptsToU64 (rsp0 - 128#64 + 8#64) .full newPtr ∗ X86.ptsToUninit (rsp0 - 128#64 + 16#64) 8) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (dre_uninit24_reassemble (rsp0 - 128#64) newPtr)) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
  unfold dreLocals dreVecState; sep_perm

private theorem dre_step_105
    {runCfg : X86.RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {retAddr rsp0 vecPtr bufPtr maxRead : BitVec 64}
    {stackCap calleeStack initCap cap : Nat}
    {bsInit readBytes acc rem : List (BitVec 8)}
    {rb0 rb : X86Regs}
    (stream : DefaultReadStream runCfg pl ctx vecPtr calleeStack)
    (hReal : codeAtomRealizesSlice defaultReadAtom pl slice = true)
    (hNoExt : ∀ off, off < defaultReadAtom.bytes.length →
      runCfg.prog.externAt? (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 off) = none)
    (hReadDef : pl.isUndefWeakTarget (.sym "read" false) = false) (hReadGot : ctx ⊢ GotSlotFrozen pl (.sym "read" false))
    (hStack : 144 + calleeStack ≤ stackCap) (hCapLe64 : stackCap ≤ 2 ^ 64)
    (hAlign136 : X86.rspAligned16 (rsp0 - 136#64)) (hRsp136Ge8 : 8 ≤ (rsp0 - 136#64).toNat)
    (hTotBound : 2 * (bsInit.length + readBytes.length) + 32 < 2 ^ 64)
    (hAccRem : acc ++ rem = bsInit ++ readBytes)
    (hInitLeAcc : bsInit.length ≤ acc.length)
    (hAccLeCap : acc.length ≤ cap) (hCapLt : cap < 2 ^ 64)
    (hMaxPos : 0 < maxRead.toNat)
    (hRsp0 : rb0.readReg64 .rsp = rsp0) (hDf0 : rb0.rflags.df = false)
    (hRsp : rb.readReg64 .rsp = rsp0 - 136#64) (hRbp : rb.readReg64 .rbp = rsp0 - 8#64)
    (hRsi : rb.readReg64 .rsi = BitVec.ofNat 64 cap)
    (hR12 : rb.readReg64 .r12 = vecPtr)
    (hR13 : rb.readReg64 .r13 = BitVec.ofNat 64 acc.length)
    (hR14 : rb.readReg64 .r14 = BitVec.ofNat 64 initCap)
    (hDf : rb.rflags.df = false)
    (k0xd5 : ∀ (c' : Nat) (p' : BitVec 64) (n : Nat) (rbNext : X86Regs),
      acc.length < c' → c' < 2 ^ 64 →
      0 < n → n ≤ rem.length → acc.length + n = c' →
      rbNext.readReg64 .rsp = rsp0 - 136#64 → rbNext.readReg64 .rbp = rsp0 - 8#64 →
      rbNext.readReg64 .rsi = BitVec.ofNat 64 c' →
      rbNext.readReg64 .r12 = vecPtr →
      rbNext.readReg64 .r13 = BitVec.ofNat 64 (acc.length + n) →
      rbNext.readReg64 .r14 = BitVec.ofNat 64 initCap →
      rbNext.rflags.df = false →
      X86.Reaches runCfg (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xd5)
        (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ ctx ∗ X86.regsOwn rbNext ∗
         dreSavedFrame rsp0 retAddr rb0 ∗
         dreLocals rsp0 bsInit.length initCap 0xffffffffffffffff#64 vecPtr ∗
         X86.stackBytes (rsp0 - 136#64) (stackCap - 136) ∗
         dreVecState vecPtr c' p' (acc ++ rem.take n) ∗
         stream.inv c' p' (acc ++ rem.take n) (rem.drop n))
        (dreFinalPost retAddr rsp0 vecPtr stackCap bsInit readBytes rb0
          (fun c p => stream.inv c p (bsInit ++ readBytes) [])))
    (k0x105 : ∀ (c' : Nat) (p' : BitVec 64) (n : Nat) (rbNext : X86Regs),
      acc.length < c' → c' < 2 ^ 64 →
      0 < n → n ≤ rem.length → acc.length + n < c' →
      rbNext.readReg64 .rsp = rsp0 - 136#64 → rbNext.readReg64 .rbp = rsp0 - 8#64 →
      rbNext.readReg64 .rsi = BitVec.ofNat 64 c' →
      rbNext.readReg64 .r12 = vecPtr →
      rbNext.readReg64 .r13 = BitVec.ofNat 64 (acc.length + n) →
      rbNext.readReg64 .r14 = BitVec.ofNat 64 initCap →
      rbNext.rflags.df = false →
      X86.Reaches runCfg (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x105)
        (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ ctx ∗ X86.regsOwn rbNext ∗
         dreSavedFrame rsp0 retAddr rb0 ∗
         dreLocals rsp0 bsInit.length initCap 0xffffffffffffffff#64 vecPtr ∗
         X86.stackBytes (rsp0 - 136#64) (stackCap - 136) ∗
         dreVecState vecPtr c' p' (acc ++ rem.take n) ∗
         stream.inv c' p' (acc ++ rem.take n) (rem.drop n))
        (dreFinalPost retAddr rsp0 vecPtr stackCap bsInit readBytes rb0
          (fun c p => stream.inv c p (bsInit ++ readBytes) []))) :
    X86.Reaches runCfg (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x105)
      (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ ctx ∗ X86.regsOwn rb ∗
       dreSavedFrame rsp0 retAddr rb0 ∗
       dreLocals rsp0 bsInit.length initCap maxRead vecPtr ∗
       X86.stackBytes (rsp0 - 136#64) (stackCap - 136) ∗
       dreVecState vecPtr cap bufPtr acc ∗
       stream.inv cap bufPtr acc rem)
      (dreFinalPost retAddr rsp0 vecPtr stackCap bsInit readBytes rb0
        (fun c p => stream.inv c p (bsInit ++ readBytes) [])) := by
  have hNoExt' : ∀ off, off < 721 →
      runCfg.prog.externAt? (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 off) = none := hNoExt
  -- 0x105: mov r15, [r12+8] (4d 8b 7c 24 08)
  have h105 := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x105)
    (disp := 8#64) (bs := [0x4d#8, 0x8b#8, 0x7c#8, 0x24#8, 0x08#8]) (dst := .r15) (base := .r12)
    (rb := rb) (q := .full) (v := bufPtr) (hNoExt' 0x105 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h105; rw [hR12] at h105
  refine step_bind_c (dre_code hReal 0x105 5 [0x4d#8, 0x8b#8, 0x7c#8, 0x24#8, 0x08#8] (by decide) (by decide) (by decide))
    h105 (by unfold dreVecState; sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x10a: cmp r13, rsi (49 39 f5)
  have h10a := step_cmp_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x10a)
    (bs := [0x49#8, 0x39#8, 0xf5#8]) (r1 := .r13) (r2 := .rsi) (rb := rb.writeReg64 .r15 bufPtr)
    (hNoExt' 0x10a (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x10a 3 [0x49#8, 0x39#8, 0xf5#8] (by decide) (by decide) (by decide)) h10a (by sep_perm) ?_
  rw [bv64_add_ofNat]
  by_cases hFull : acc.length = cap
  · -- 0x10d: je 0x21f (0f 84 0c 01 00 00) TAKEN!
    have hcc10d : evalCond .e (computeSub .Q64 ((rb.writeReg64 .r15 bufPtr).readReg64 .r13)
        ((rb.writeReg64 .r15 bufPtr).readReg64 .rsi) false (rb.writeReg64 .r15 bufPtr).rflags.df).2 = true := by
      rw [evalCond, computeSub_Q64_zf_false, readReg64_writeReg64_of_ne _ (by decide),
        readReg64_writeReg64_of_ne _ (by decide), hR13, hRsi, hFull, decide_eq_true rfl]
    have h10d := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x10d)
      (disp := 0x10c#64) (bs := [0x0f#8, 0x84#8, 0x0c#8, 0x01#8, 0x00#8, 0x00#8]) (cc := .e) (taken := true)
      (rb := (rb.writeReg64 .r15 bufPtr).setRFlags
        (computeSub .Q64 ((rb.writeReg64 .r15 bufPtr).readReg64 .r13)
          ((rb.writeReg64 .r15 bufPtr).readReg64 .rsi) false (rb.writeReg64 .r15 bufPtr).rflags.df).2)
      (hNoExt' 0x10d (by decide)) (by decide) (by decide) (by decide) hcc10d
    simp only [↓reduceIte] at h10d
    refine step_bind_c (dre_code hReal 0x10d 6 [0x0f#8, 0x84#8, 0x0c#8, 0x01#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide))
      h10d (by sep_perm) ?_
    dsimp only [List.length]
    rw [bv64_add_add_const (pl.atomAddr defaultReadAtom.id) (BitVec.ofNat 64 0x10d) (BitVec.ofNat 64 6)
      0x10c#64 (BitVec.ofNat 64 0x21f) rfl]
    refine reaches_abstract_rb fun rb21f hrb21f => ?_
    have hgrow := dre_grow_21f (bufPtr := bufPtr) (rb := rb21f) stream hReal hNoExt hReadDef hReadGot hStack hCapLe64 hAlign136 hRsp136Ge8
      hTotBound hAccRem hInitLeAcc hFull hCapLt hMaxPos hRsp0 hDf0
      (by rw [hrb21f, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hRsp])
      (by rw [hrb21f, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hRbp])
      (by rw [hrb21f, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hRsi])
      (by rw [hrb21f, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hR12])
      (by rw [hrb21f, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hR13])
      (by rw [hrb21f, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hR14])
      (by rw [hrb21f, readReg64_setRFlags, readReg64_writeReg64_self])
      (by rw [hrb21f, rflags_setRFlags, rflags_df_computeSub, rflags_writeReg64]; exact hDf)
      k0xd5 k0x105
    exact X86.Reaches.mono_pre (by unfold dreVecState; sep_perm) hgrow
  · -- 0x10d: je 0x21f NOT taken -> 0x113: mov rbx, [r12] -> 0x117
    have hAccLtCap : acc.length < cap := by omega
    have hNe : BitVec.ofNat 64 acc.length ≠ BitVec.ofNat 64 cap := fun h =>
      hFull ((bv64_ofNat_eq_iff (by omega) hCapLt).mp h)
    have hcc10d : evalCond .e (computeSub .Q64 ((rb.writeReg64 .r15 bufPtr).readReg64 .r13)
        ((rb.writeReg64 .r15 bufPtr).readReg64 .rsi) false (rb.writeReg64 .r15 bufPtr).rflags.df).2 = false := by
      rw [evalCond, computeSub_Q64_zf_false, readReg64_writeReg64_of_ne _ (by decide),
        readReg64_writeReg64_of_ne _ (by decide), hR13, hRsi, decide_eq_false hNe]
    have h10d := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x10d)
      (disp := 0x10c#64) (bs := [0x0f#8, 0x84#8, 0x0c#8, 0x01#8, 0x00#8, 0x00#8]) (cc := .e) (taken := false)
      (rb := (rb.writeReg64 .r15 bufPtr).setRFlags
        (computeSub .Q64 ((rb.writeReg64 .r15 bufPtr).readReg64 .r13)
          ((rb.writeReg64 .r15 bufPtr).readReg64 .rsi) false (rb.writeReg64 .r15 bufPtr).rflags.df).2)
      (hNoExt' 0x10d (by decide)) (by decide) (by decide) (by decide) hcc10d
    simp only [Bool.false_eq_true, ↓reduceIte] at h10d
    refine step_bind_c (dre_code hReal 0x10d 6 [0x0f#8, 0x84#8, 0x0c#8, 0x01#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide))
      h10d (by sep_perm) ?_
    rw [bv64_add_ofNat]
    refine reaches_abstract_rb fun rb113 hrb113 => ?_
    -- 0x113: mov rbx, [r12] (49 8b 1c 24)
    have hR12113 : rb113.readReg64 .r12 = vecPtr := by
      rw [hrb113, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hR12]
    have h113 := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x113)
      (disp := 0#64) (bs := [0x49#8, 0x8b#8, 0x1c#8, 0x24#8]) (dst := .rbx) (base := .r12)
      (rb := rb113) (q := .full) (v := BitVec.ofNat 64 cap)
      (hNoExt' 0x113 (by decide)) (by decide) (by decide) (by decide)
    dsimp only [List.length] at h113
    rw [hR12113, BitVec.add_zero] at h113
    refine step_bind_c (dre_code hReal 0x113 4 [0x49#8, 0x8b#8, 0x1c#8, 0x24#8] (by decide) (by decide) (by decide)) h113 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    have hread := dre_read_117 (bufPtr := bufPtr) (rb := rb113.writeReg64 .rbx (BitVec.ofNat 64 cap)) stream hReal hNoExt hReadDef hReadGot (by omega) hCapLe64 (by omega) hAlign136 hRsp136Ge8
      hRsp0 hDf0 hAccRem hInitLeAcc hAccLtCap hCapLt (by omega) hMaxPos
      (by rw [readReg64_writeReg64_of_ne _ (by decide), hrb113, readReg64_setRFlags,
        readReg64_writeReg64_of_ne _ (by decide), hRsp])
      (by rw [readReg64_writeReg64_of_ne _ (by decide), hrb113, readReg64_setRFlags,
        readReg64_writeReg64_of_ne _ (by decide), hRbp])
      (by rw [readReg64_writeReg64_self])
      (by rw [readReg64_writeReg64_of_ne _ (by decide), hrb113, readReg64_setRFlags,
        readReg64_writeReg64_of_ne _ (by decide), hR12])
      (by rw [readReg64_writeReg64_of_ne _ (by decide), hrb113, readReg64_setRFlags,
        readReg64_writeReg64_of_ne _ (by decide), hR13])
      (by rw [readReg64_writeReg64_of_ne _ (by decide), hrb113, readReg64_setRFlags,
        readReg64_writeReg64_of_ne _ (by decide), hR14])
      (by rw [readReg64_writeReg64_of_ne _ (by decide), hrb113, readReg64_setRFlags, readReg64_writeReg64_self])
      (by rw [rflags_writeReg64, hrb113, rflags_setRFlags, rflags_df_computeSub, rflags_writeReg64]; exact hDf)
      (fun n rbNext => k0xd5 cap bufPtr n rbNext hAccLtCap hCapLt)
      (fun n rbNext => k0x105 cap bufPtr n rbNext hAccLtCap hCapLt)
    exact X86.Reaches.mono_pre (by unfold dreVecState; sep_perm) hread

private theorem dre_step_d5
    {runCfg : X86.RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {retAddr rsp0 vecPtr bufPtr maxRead : BitVec 64}
    {stackCap calleeStack initCap cap : Nat}
    {bsInit readBytes acc rem : List (BitVec 8)}
    {rb0 rb : X86Regs}
    (stream : DefaultReadStream runCfg pl ctx vecPtr calleeStack)
    (hReal : codeAtomRealizesSlice defaultReadAtom pl slice = true)
    (hNoExt : ∀ off, off < defaultReadAtom.bytes.length →
      runCfg.prog.externAt? (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 off) = none)
    (hStack : 144 + calleeStack ≤ stackCap) (hCapLe64 : stackCap ≤ 2 ^ 64)
    (hAlign136 : X86.rspAligned16 (rsp0 - 136#64)) (hRsp136Ge8 : 8 ≤ (rsp0 - 136#64).toNat)
    (hTotBound : 2 * (bsInit.length + readBytes.length) + 32 < 2 ^ 64)
    (hAccRem : acc ++ rem = bsInit ++ readBytes)
    (hInitLeAcc : bsInit.length ≤ acc.length)
    (hAccLeCap : acc.length ≤ cap) (hCapLt : cap < 2 ^ 64) (hInitCapLt : initCap < 2 ^ 64)
    (hRsp0 : rb0.readReg64 .rsp = rsp0) (hDf0 : rb0.rflags.df = false)
    (hRsp : rb.readReg64 .rsp = rsp0 - 136#64) (hRbp : rb.readReg64 .rbp = rsp0 - 8#64)
    (hRsi : rb.readReg64 .rsi = BitVec.ofNat 64 cap)
    (hR12 : rb.readReg64 .r12 = vecPtr)
    (hR13 : rb.readReg64 .r13 = BitVec.ofNat 64 acc.length)
    (hR14 : rb.readReg64 .r14 = BitVec.ofNat 64 initCap)
    (hDf : rb.rflags.df = false)
    (kSame105 : ∀ (rbNext : X86Regs),
      rbNext.readReg64 .rsp = rsp0 - 136#64 → rbNext.readReg64 .rbp = rsp0 - 8#64 →
      rbNext.readReg64 .rsi = BitVec.ofNat 64 cap →
      rbNext.readReg64 .r12 = vecPtr →
      rbNext.readReg64 .r13 = BitVec.ofNat 64 acc.length →
      rbNext.readReg64 .r14 = BitVec.ofNat 64 initCap →
      rbNext.rflags.df = false →
      X86.Reaches runCfg (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x105)
        (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ ctx ∗ X86.regsOwn rbNext ∗
         dreSavedFrame rsp0 retAddr rb0 ∗
         dreLocals rsp0 bsInit.length initCap maxRead vecPtr ∗
         X86.stackBytes (rsp0 - 136#64) (stackCap - 136) ∗
         dreVecState vecPtr cap bufPtr acc ∗
         stream.inv cap bufPtr acc rem)
        (dreFinalPost retAddr rsp0 vecPtr stackCap bsInit readBytes rb0
          (fun c p => stream.inv c p (bsInit ++ readBytes) [])))
    (kStep105 : ∀ (n newCap : Nat) (newPtr : BitVec 64) (rbNext : X86Regs),
      0 < n → n ≤ rem.length → acc.length + n ≤ newCap → newCap < 2 ^ 64 →
      rbNext.readReg64 .rsp = rsp0 - 136#64 → rbNext.readReg64 .rbp = rsp0 - 8#64 →
      rbNext.readReg64 .rsi = BitVec.ofNat 64 newCap →
      rbNext.readReg64 .r12 = vecPtr →
      rbNext.readReg64 .r13 = BitVec.ofNat 64 (acc.length + n) →
      rbNext.readReg64 .r14 = BitVec.ofNat 64 initCap →
      rbNext.rflags.df = false →
      X86.Reaches runCfg (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x105)
        (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ ctx ∗ X86.regsOwn rbNext ∗
         dreSavedFrame rsp0 retAddr rb0 ∗
         dreLocals rsp0 bsInit.length initCap maxRead vecPtr ∗
         X86.stackBytes (rsp0 - 136#64) (stackCap - 136) ∗
         dreVecState vecPtr newCap newPtr (acc ++ rem.take n) ∗
         stream.inv newCap newPtr (acc ++ rem.take n) (rem.drop n))
        (dreFinalPost retAddr rsp0 vecPtr stackCap bsInit readBytes rb0
          (fun c p => stream.inv c p (bsInit ++ readBytes) []))) :
    X86.Reaches runCfg (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xd5)
      (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ ctx ∗ X86.regsOwn rb ∗
       dreSavedFrame rsp0 retAddr rb0 ∗
       dreLocals rsp0 bsInit.length initCap maxRead vecPtr ∗
       X86.stackBytes (rsp0 - 136#64) (stackCap - 136) ∗
       dreVecState vecPtr cap bufPtr acc ∗
       stream.inv cap bufPtr acc rem)
      (dreFinalPost retAddr rsp0 vecPtr stackCap bsInit readBytes rb0
        (fun c p => stream.inv c p (bsInit ++ readBytes) [])) := by
  have hNoExt' : ∀ off, off < 721 →
      runCfg.prog.externAt? (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 off) = none := hNoExt
  -- 0xd5: cmp rsi, r14 (4c 39 f6)
  have hd5 := step_cmp_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xd5)
    (bs := [0x4c#8, 0x39#8, 0xf6#8]) (r1 := .rsi) (r2 := .r14) (rb := rb)
    (hNoExt' 0xd5 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0xd5 3 [0x4c#8, 0x39#8, 0xf6#8] (by decide) (by decide) (by decide)) hd5 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  by_cases hEqInit : cap = initCap
  · -- 0xd8: jne 0x105 (75 2b) NOT taken -> call small_probe_read
    have hccd8 : evalCond .ne (computeSub .Q64 (rb.readReg64 .rsi) (rb.readReg64 .r14) false rb.rflags.df).2 = false := by
      rw [evalCond, computeSub_Q64_zf_false, hRsi, hR14, hEqInit, decide_eq_true rfl]; rfl
    have hd8 := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xd8)
      (disp := 0x2b#64) (bs := [0x75#8, 0x2b#8]) (cc := .ne) (taken := false)
      (rb := rb.setRFlags (computeSub .Q64 (rb.readReg64 .rsi) (rb.readReg64 .r14) false rb.rflags.df).2)
      (hNoExt' 0xd8 (by decide)) (by decide) (by decide) (by decide) hccd8
    simp only [Bool.false_eq_true, ↓reduceIte] at hd8
    refine step_bind_c (dre_code hReal 0xd8 2 [0x75#8, 0x2b#8] (by decide) (by decide) (by decide)) hd8 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    refine reaches_abstract_rb fun rbda hrbda => ?_
    -- 0xda: mov rdi, r12 (4c 89 e7)
    have hda := step_mov_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xda)
      (bs := [0x4c#8, 0x89#8, 0xe7#8]) (dst := .rdi) (src := .r12) (rb := rbda)
      (hNoExt' 0xda (by decide)) (by decide) (by decide) (by decide)
    refine step_bind_c (dre_code hReal 0xda 3 [0x4c#8, 0x89#8, 0xe7#8] (by decide) (by decide) (by decide)) hda (by sep_perm) ?_
    rw [bv64_add_ofNat]
    refine reaches_abstract_rb fun rbdd hrbdd => ?_
    have hRspdd : rbdd.readReg64 .rsp = rsp0 - 136#64 := by
      rw [hrbdd, readReg64_writeReg64_of_ne _ (by decide), hrbda, readReg64_setRFlags, hRsp]
    have hRbpdd : rbdd.readReg64 .rbp = rsp0 - 8#64 := by
      rw [hrbdd, readReg64_writeReg64_of_ne _ (by decide), hrbda, readReg64_setRFlags, hRbp]
    have hR12dd : rbdd.readReg64 .r12 = vecPtr := by
      rw [hrbdd, readReg64_writeReg64_of_ne _ (by decide), hrbda, readReg64_setRFlags, hR12]
    have hRdidd : rbdd.readReg64 .rdi = vecPtr := by
      rw [hrbdd, readReg64_writeReg64_self, hrbda, readReg64_setRFlags, hR12]
    have hDfdd : rbdd.rflags.df = false := by
      rw [hrbdd, rflags_writeReg64, hrbda, rflags_setRFlags, rflags_df_computeSub]; exact hDf
    cases rem with
    | nil =>
      have hAccEq : acc = bsInit ++ readBytes := by simpa using hAccRem
      have hAccLenEq : acc.length = bsInit.length + readBytes.length := by rw [hAccEq, List.length_append]
      have hProbeCall := step_plt32_call (runCfg := runCfg) (atom := defaultReadAtom) (pl := pl) (slice := slice)
        (off := 0xdd) (r := dreRelocProbe2) (ctx := ctx)
        (fnSpec := smallProbeReadOkFnSpec vecPtr cap bufPtr acc [] cap
          (stream.inv cap bufPtr acc []) (fun newPtr => stream.inv cap newPtr acc []) calleeStack)
        (rb := rbdd) (cap := stackCap - 136)
        hReal (codeAtomRealizesSlice_bounds hReal).1 dre_rProbe2_mem rfl rfl rfl (dre_notTls _) rfl
        dre_bound_dd (by rw [codeAtomRealizesSlice_slice_eq_of_bool hReal dre_noReloc_dd_1, dre_op_dd_1]) (hNoExt' 0xdd (by decide))
        (by simp [smallProbeReadOkFnSpec, sysv6Ret2Cc, mkX86Cc])
        (by rw [hRspdd]; exact hAlign136) (by rw [hRspdd]; exact hRsp136Ge8)
        hDfdd (by dsimp only [smallProbeReadOkFnSpec]; omega)
        (by rw [dre_probe_targetBase]; exact stream.probe_eof cap bufPtr acc hAccLeCap hCapLt)
      rw [hRspdd] at hProbeCall
      dsimp only [smallProbeReadOkFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hProbeCall
      rw [readCallConvArgs_sysv6Ret2] at hProbeCall
      simp only [X86.emp_sepConj, List.length_nil, Nat.add_zero, List.append_nil] at hProbeCall
      refine step_call_bind_frame hProbeCall
        (by
          unfold dreVecState
          have hdupCode := X86.Entails.of_eq (X86.pers_dup (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice))
          refine X86.Entails.trans (X86.sepConj_mono_left _ hdupCode) ?_
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ ctx ∗ X86.regsOwn rbdd ∗
              X86.stackBytes (rsp0 - 136#64) (stackCap - 136) ∗
              (X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ X86.ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
               X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 acc.length) ∗
               X86.ptsTo bufPtr .full acc ∗
               X86.ptsToUninit (bufPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗
               stream.inv cap bufPtr acc [])) ∗
              (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ dreSavedFrame rsp0 retAddr rb0 ∗
               dreLocals rsp0 bsInit.length initCap maxRead vecPtr))) ?_
          exact X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
              (X86.pure_sepConj_intro_left hRdidd (X86.Entails.refl _)))))))
        fun rbe2 => ?_
      refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ ((∃ₛ newPtr : BitVec 64,
          ⌜readCallConvRets sysv6Ret2Cc rbe2 = [.int .w64 0#64, .int .w64 0#64]⌝ ∗
          X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
          X86.ptsToU64 (vecPtr + 8#64) .full newPtr ∗
          X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 acc.length) ∗
          X86.ptsTo newPtr .full acc ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗
          stream.inv cap newPtr acc []) ∗ _)) ?_
      refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
      refine X86.Reaches.exists_left fun newPtr => ?_
      refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ (⌜rbe2.readReg64 .rsp = rsp0 - 136#64 ∧ SysvPreserved sysv6Ret2Cc (rbdd.writeReg64 .rsp (rsp0 - 136#64 - 8#64)) rbe2⌝ ∗
          ⌜readCallConvRets sysv6Ret2Cc rbe2 = [.int .w64 0#64, .int .w64 0#64]⌝ ∗ _)) ?_
      refine X86.reaches_pure_elim fun hPoste2 => X86.reaches_pure_elim fun hRete2 => ?_
      have hRspe2 : rbe2.readReg64 .rsp = rsp0 - 136#64 := hPoste2.1
      have hRbpe2 : rbe2.readReg64 .rbp = rsp0 - 8#64 := by
        have := hPoste2.2.2.2 (.gpr .rbp) (by simp [sysv6Ret2Cc, mkX86Cc, x86PreservedLocs])
        simpa [x86LocEnv, readReg64_writeReg64_ite, hRbpdd] using this
      have hR12e2 : rbe2.readReg64 .r12 = vecPtr := by
        have := hPoste2.2.2.2 (.gpr .r12) (by simp [sysv6Ret2Cc, mkX86Cc, x86PreservedLocs])
        simpa [x86LocEnv, readReg64_writeReg64_ite, hR12dd] using this
      have hDfe2 : rbe2.rflags.df = false := hPoste2.2.2.1.trans hDfdd
      have hRetPair : rbe2.readReg64 .rax = 0#64 ∧ rbe2.readReg64 .rdx = 0#64 := by
        rw [readCallConvRets_sysv6Ret2] at hRete2
        simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hRete2
        exact hRete2
      -- 0xe2: mov r14, rdx; 0xe5: cmp rax, 1; 0xe9: je 0x26d (NT); 0xef: mov r13, [r12+0x10]; 0xf4: test r14, r14; 0xf7: je 0x284 (TAKEN)
      refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ _)) ?_
      have he2 := step_mov_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xe2)
        (bs := [0x49#8, 0x89#8, 0xd6#8]) (dst := .r14) (src := .rdx) (rb := rbe2)
        (hNoExt' 0xe2 (by decide)) (by decide) (by decide) (by decide)
      refine step_bind_c (dre_code hReal 0xe2 3 [0x49#8, 0x89#8, 0xd6#8] (by decide) (by decide) (by decide)) he2 (by sep_perm) ?_
      rw [bv64_add_ofNat]
      have he5 := step_cmp_reg64_imm (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xe5)
        (imm := 1#64) (bs := [0x48#8, 0x83#8, 0xf8#8, 0x01#8]) (r := .rax)
        (rb := rbe2.writeReg64 .r14 (rbe2.readReg64 .rdx))
        (hNoExt' 0xe5 (by decide)) (by decide) (by decide) (by decide)
      refine step_bind_c (dre_code hReal 0xe5 4 [0x48#8, 0x83#8, 0xf8#8, 0x01#8] (by decide) (by decide) (by decide)) he5 (by sep_perm) ?_
      rw [bv64_add_ofNat]
      have hcce9 : evalCond .e (computeSub .Q64 ((rbe2.writeReg64 .r14 (rbe2.readReg64 .rdx)).readReg64 .rax)
          1#64 false (rbe2.writeReg64 .r14 (rbe2.readReg64 .rdx)).rflags.df).2 = false := by
        rw [evalCond, computeSub_Q64_zf_false, readReg64_writeReg64_of_ne _ (by decide), hRetPair.1]; decide
      have he9 := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xe9)
        (disp := 0x17e#64) (bs := [0x0f#8, 0x84#8, 0x7e#8, 0x01#8, 0x00#8, 0x00#8]) (cc := .e) (taken := false)
        (rb := (rbe2.writeReg64 .r14 (rbe2.readReg64 .rdx)).setRFlags
          (computeSub .Q64 ((rbe2.writeReg64 .r14 (rbe2.readReg64 .rdx)).readReg64 .rax)
            1#64 false (rbe2.writeReg64 .r14 (rbe2.readReg64 .rdx)).rflags.df).2)
        (hNoExt' 0xe9 (by decide)) (by decide) (by decide) (by decide) hcce9
      simp only [Bool.false_eq_true, ↓reduceIte] at he9
      refine step_bind_c (dre_code hReal 0xe9 6 [0x0f#8, 0x84#8, 0x7e#8, 0x01#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide)) he9 (by sep_perm) ?_
      rw [bv64_add_ofNat]
      refine reaches_abstract_rb fun rbef hrbef => ?_
      have hR12ef : rbef.readReg64 .r12 = vecPtr := by
        rw [hrbef, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hR12e2]
      have hef := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xef)
        (disp := 0x10#64) (bs := [0x4d#8, 0x8b#8, 0x6c#8, 0x24#8, 0x10#8]) (dst := .r13) (base := .r12)
        (rb := rbef) (q := .full) (v := BitVec.ofNat 64 acc.length)
        (hNoExt' 0xef (by decide)) (by decide) (by decide) (by decide)
      dsimp only [List.length] at hef
      rw [hR12ef] at hef
      refine step_bind_c (dre_code hReal 0xef 5 [0x4d#8, 0x8b#8, 0x6c#8, 0x24#8, 0x10#8] (by decide) (by decide) (by decide)) hef (by sep_perm) ?_
      rw [bv64_add_ofNat]
      have hf4 := step_test_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xf4)
        (bs := [0x4d#8, 0x85#8, 0xf6#8]) (r1 := .r14) (r2 := .r14)
        (rb := rbef.writeReg64 .r13 (BitVec.ofNat 64 acc.length))
        (hNoExt' 0xf4 (by decide)) (by decide) (by decide) (by decide)
      refine step_bind_exists_pure_c (dre_code hReal 0xf4 3 [0x4d#8, 0x85#8, 0xf6#8] (by decide) (by decide) (by decide))
        hf4 (by sep_perm) fun rbf7 hrbf7 => ?_
      rw [bv64_add_ofNat]
      have hccf7 : evalCond .e rbf7.rflags = true := by
        rw [evalCond, ← rflags_zf_of_agree_af hrbf7, rflags_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
          hrbef, readReg64_setRFlags, readReg64_writeReg64_self, hRetPair.2, computeLogicFlags_zf]; decide
      have hf7 := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xf7)
        (disp := 0x187#64) (bs := [0x0f#8, 0x84#8, 0x87#8, 0x01#8, 0x00#8, 0x00#8]) (cc := .e) (taken := true)
        (rb := rbf7) (hNoExt' 0xf7 (by decide)) (by decide) (by decide) (by decide) hccf7
      simp only [↓reduceIte] at hf7
      refine step_bind_c (dre_code hReal 0xf7 6 [0x0f#8, 0x84#8, 0x87#8, 0x01#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide)) hf7 (by sep_perm) ?_
      dsimp only [List.length]
      rw [bv64_add_add_const (pl.atomAddr defaultReadAtom.id) (BitVec.ofNat 64 0xf7) (BitVec.ofNat 64 6)
        0x187#64 (BitVec.ofNat 64 0x284) rfl]
      have hexit := dre_exit_284 (runCfg := runCfg) (pl := pl) (slice := slice)
        (retAddr := retAddr) (rsp0 := rsp0) (vecPtr := vecPtr) (maxRead := maxRead)
        (cap := stackCap) (bsInitLen := bsInit.length) (initCap := initCap) (readLen := readBytes.length)
        (rb0 := rb0) (rb := rbf7)
        (Post := dreVecState vecPtr cap newPtr (bsInit ++ readBytes) ∗ stream.inv cap newPtr (bsInit ++ readBytes) [])
        hReal hNoExt (by omega) hCapLe64 (by omega) hRsp0 hDf0
        (by rw [← readReg64_of_agree0 hrbf7, rflags_writeReg64 |> fun _ => readReg64_setRFlags,
          readReg64_writeReg64_of_ne _ (by decide), hrbef, readReg64_setRFlags,
          readReg64_writeReg64_of_ne _ (by decide), hRspe2])
        (by rw [← readReg64_of_agree0 hrbf7, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
          hrbef, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hRbpe2])
        (by rw [← readReg64_of_agree0 hrbf7, readReg64_setRFlags, readReg64_writeReg64_self, hAccLenEq])
        (by rw [← rflags_df_of_agree_af hrbf7, rflags_setRFlags, computeLogicFlags_df, rflags_writeReg64,
          hrbef, rflags_setRFlags, rflags_df_computeSub, rflags_writeReg64]; exact hDfe2)
      refine X86.Reaches.conseq (by unfold dreVecState; subst hAccEq; sep_perm)
        (fun pc' => dre_pack_final (bufPtr := newPtr) (by rw [← hAccLenEq]; exact hAccLeCap) hCapLt)
        hexit
    | cons b rem' =>
      obtain ⟨n, newCap, hNpos, hNleMin, hNewLe, hNewLt, hProbeSpec⟩ :=
        stream.probe_step cap bufPtr acc (b :: rem') hAccLeCap hCapLt (List.cons_ne_nil b rem')
          (by have hlen := congrArg List.length hAccRem; simp only [List.length_append] at hlen; omega)
      have hNleRem : n ≤ (b :: rem').length := Nat.le_trans hNleMin (Nat.min_le_right _ _)
      have hNle32 : n ≤ 32 := Nat.le_trans hNleMin (Nat.min_le_left _ _)
      have hNle32 : n ≤ 32 := Nat.le_trans hNleMin (Nat.min_le_left _ _)
      have hNlt64 : n < 2 ^ 64 := by omega
      have hNewLen : (acc ++ (b :: rem').take n).length = acc.length + n := by
        rw [List.length_append, List.length_take, Nat.min_eq_left hNleRem]
      have hProbeCall := step_plt32_call (runCfg := runCfg) (atom := defaultReadAtom) (pl := pl) (slice := slice)
        (off := 0xdd) (r := dreRelocProbe2) (ctx := ctx)
        (fnSpec := smallProbeReadOkFnSpec vecPtr cap bufPtr acc ((b :: rem').take n) newCap
          (stream.inv cap bufPtr acc (b :: rem'))
          (fun newPtr => stream.inv newCap newPtr (acc ++ (b :: rem').take n) ((b :: rem').drop n)) calleeStack)
        (rb := rbdd) (cap := stackCap - 136)
        hReal (codeAtomRealizesSlice_bounds hReal).1 dre_rProbe2_mem rfl rfl rfl (dre_notTls _) rfl
        dre_bound_dd (by rw [codeAtomRealizesSlice_slice_eq_of_bool hReal dre_noReloc_dd_1, dre_op_dd_1]) (hNoExt' 0xdd (by decide))
        (by simp [smallProbeReadOkFnSpec, sysv6Ret2Cc, mkX86Cc])
        (by rw [hRspdd]; exact hAlign136) (by rw [hRspdd]; exact hRsp136Ge8)
        hDfdd (by dsimp only [smallProbeReadOkFnSpec]; omega)
        (by rw [dre_probe_targetBase]; exact hProbeSpec)
      rw [hRspdd] at hProbeCall
      dsimp only [smallProbeReadOkFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hProbeCall
      rw [readCallConvArgs_sysv6Ret2] at hProbeCall
      simp only [X86.emp_sepConj, List.length_take, Nat.min_eq_left hNleRem] at hProbeCall
      refine step_call_bind_frame hProbeCall
        (by
          unfold dreVecState
          have hdupCode := X86.Entails.of_eq (X86.pers_dup (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice))
          have hdupCtx := X86.Entails.of_eq (X86.pers_dup ctx)
          refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ ctx ∗ _)) ?_
          refine X86.Entails.trans (X86.sepConj_mono hdupCode (X86.sepConj_mono_left _ hdupCtx)) ?_
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ ctx ∗ X86.regsOwn rbdd ∗
              X86.stackBytes (rsp0 - 136#64) (stackCap - 136) ∗
              (X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ X86.ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
               X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 acc.length) ∗
               X86.ptsTo bufPtr .full acc ∗
               X86.ptsToUninit (bufPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗
               stream.inv cap bufPtr acc (b :: rem'))) ∗
              (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ ctx ∗ dreSavedFrame rsp0 retAddr rb0 ∗
               dreLocals rsp0 bsInit.length initCap maxRead vecPtr))) ?_
          exact X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
              (X86.pure_sepConj_intro_left hRdidd (X86.Entails.refl _)))))))
        fun rbe2 => ?_
      refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ ((∃ₛ newPtr : BitVec 64,
          ⌜readCallConvRets sysv6Ret2Cc rbe2 = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 n)]⌝ ∗
          X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
          X86.ptsToU64 (vecPtr + 8#64) .full newPtr ∗
          X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (acc.length + n)) ∗
          X86.ptsTo newPtr .full (acc ++ (b :: rem').take n) ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 (acc.length + n)) (newCap - (acc.length + n)) ∗
          stream.inv newCap newPtr (acc ++ (b :: rem').take n) ((b :: rem').drop n)) ∗ _)) ?_
      refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
      refine X86.Reaches.exists_left fun newPtr => ?_
      refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ (⌜rbe2.readReg64 .rsp = rsp0 - 136#64 ∧ SysvPreserved sysv6Ret2Cc (rbdd.writeReg64 .rsp (rsp0 - 136#64 - 8#64)) rbe2⌝ ∗
          ⌜readCallConvRets sysv6Ret2Cc rbe2 = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 n)]⌝ ∗ _)) ?_
      refine X86.reaches_pure_elim fun hPoste2 => X86.reaches_pure_elim fun hRete2 => ?_
      have hRspe2 : rbe2.readReg64 .rsp = rsp0 - 136#64 := hPoste2.1
      have hRbpe2 : rbe2.readReg64 .rbp = rsp0 - 8#64 := by
        have := hPoste2.2.2.2 (.gpr .rbp) (by simp [sysv6Ret2Cc, mkX86Cc, x86PreservedLocs])
        simpa [x86LocEnv, readReg64_writeReg64_ite, hRbpdd] using this
      have hR12e2 : rbe2.readReg64 .r12 = vecPtr := by
        have := hPoste2.2.2.2 (.gpr .r12) (by simp [sysv6Ret2Cc, mkX86Cc, x86PreservedLocs])
        simpa [x86LocEnv, readReg64_writeReg64_ite, hR12dd] using this
      have hDfe2 : rbe2.rflags.df = false := hPoste2.2.2.1.trans hDfdd
      have hRetPair : rbe2.readReg64 .rax = 0#64 ∧ rbe2.readReg64 .rdx = BitVec.ofNat 64 n := by
        rw [readCallConvRets_sysv6Ret2] at hRete2
        simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hRete2
        exact hRete2
      refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ _)) ?_
      have he2 := step_mov_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xe2)
        (bs := [0x49#8, 0x89#8, 0xd6#8]) (dst := .r14) (src := .rdx) (rb := rbe2)
        (hNoExt' 0xe2 (by decide)) (by decide) (by decide) (by decide)
      refine step_bind_c (dre_code hReal 0xe2 3 [0x49#8, 0x89#8, 0xd6#8] (by decide) (by decide) (by decide)) he2 (by sep_perm) ?_
      rw [bv64_add_ofNat]
      have he5 := step_cmp_reg64_imm (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xe5)
        (imm := 1#64) (bs := [0x48#8, 0x83#8, 0xf8#8, 0x01#8]) (r := .rax)
        (rb := rbe2.writeReg64 .r14 (rbe2.readReg64 .rdx))
        (hNoExt' 0xe5 (by decide)) (by decide) (by decide) (by decide)
      refine step_bind_c (dre_code hReal 0xe5 4 [0x48#8, 0x83#8, 0xf8#8, 0x01#8] (by decide) (by decide) (by decide)) he5 (by sep_perm) ?_
      rw [bv64_add_ofNat]
      have hcce9 : evalCond .e (computeSub .Q64 ((rbe2.writeReg64 .r14 (rbe2.readReg64 .rdx)).readReg64 .rax)
          1#64 false (rbe2.writeReg64 .r14 (rbe2.readReg64 .rdx)).rflags.df).2 = false := by
        rw [evalCond, computeSub_Q64_zf_false, readReg64_writeReg64_of_ne _ (by decide), hRetPair.1]; decide
      have he9 := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xe9)
        (disp := 0x17e#64) (bs := [0x0f#8, 0x84#8, 0x7e#8, 0x01#8, 0x00#8, 0x00#8]) (cc := .e) (taken := false)
        (rb := (rbe2.writeReg64 .r14 (rbe2.readReg64 .rdx)).setRFlags
          (computeSub .Q64 ((rbe2.writeReg64 .r14 (rbe2.readReg64 .rdx)).readReg64 .rax)
            1#64 false (rbe2.writeReg64 .r14 (rbe2.readReg64 .rdx)).rflags.df).2)
        (hNoExt' 0xe9 (by decide)) (by decide) (by decide) (by decide) hcce9
      simp only [Bool.false_eq_true, ↓reduceIte] at he9
      refine step_bind_c (dre_code hReal 0xe9 6 [0x0f#8, 0x84#8, 0x7e#8, 0x01#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide)) he9 (by sep_perm) ?_
      rw [bv64_add_ofNat]
      refine reaches_abstract_rb fun rbef hrbef => ?_
      have hR12ef : rbef.readReg64 .r12 = vecPtr := by
        rw [hrbef, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hR12e2]
      have hef := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xef)
        (disp := 0x10#64) (bs := [0x4d#8, 0x8b#8, 0x6c#8, 0x24#8, 0x10#8]) (dst := .r13) (base := .r12)
        (rb := rbef) (q := .full) (v := BitVec.ofNat 64 (acc.length + n))
        (hNoExt' 0xef (by decide)) (by decide) (by decide) (by decide)
      dsimp only [List.length] at hef
      rw [hR12ef] at hef
      refine step_bind_c (dre_code hReal 0xef 5 [0x4d#8, 0x8b#8, 0x6c#8, 0x24#8, 0x10#8] (by decide) (by decide) (by decide)) hef (by sep_perm) ?_
      rw [bv64_add_ofNat]
      have hf4 := step_test_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xf4)
        (bs := [0x4d#8, 0x85#8, 0xf6#8]) (r1 := .r14) (r2 := .r14)
        (rb := rbef.writeReg64 .r13 (BitVec.ofNat 64 (acc.length + n)))
        (hNoExt' 0xf4 (by decide)) (by decide) (by decide) (by decide)
      refine step_bind_exists_pure_c (dre_code hReal 0xf4 3 [0x4d#8, 0x85#8, 0xf6#8] (by decide) (by decide) (by decide))
        hf4 (by sep_perm) fun rbf7 hrbf7 => ?_
      rw [bv64_add_ofNat]
      have hNne0 : BitVec.ofNat 64 n ≠ 0#64 := fun h => by
        have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNlt64, show (0#64 : BitVec 64).toNat = 0 from rfl] at ht; omega
      have hccf7 : evalCond .e rbf7.rflags = false := by
        rw [evalCond, ← rflags_zf_of_agree_af hrbf7, rflags_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
          hrbef, readReg64_setRFlags, readReg64_writeReg64_self, hRetPair.2, computeLogicFlags_zf,
          BitVec.and_self, opSizeMask, bv64_and_mask64_st]
        exact beq_false_of_ne hNne0
      have hf7 := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xf7)
        (disp := 0x187#64) (bs := [0x0f#8, 0x84#8, 0x87#8, 0x01#8, 0x00#8, 0x00#8]) (cc := .e) (taken := false)
        (rb := rbf7) (hNoExt' 0xf7 (by decide)) (by decide) (by decide) (by decide) hccf7
      simp only [Bool.false_eq_true, ↓reduceIte] at hf7
      refine step_bind_c (dre_code hReal 0xf7 6 [0x0f#8, 0x84#8, 0x87#8, 0x01#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide)) hf7 (by sep_perm) ?_
      rw [bv64_add_ofNat]
      -- 0xfd: mov rsi, [r12] (49 8b 34 24); 0x101: mov r14, [rbp-0x40] (4c 8b 75 c0) -> 0x105
      have hR12f7 : rbf7.readReg64 .r12 = vecPtr := by
        rw [← readReg64_of_agree0 hrbf7, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
          hrbef, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hR12e2]
      have hfd := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xfd)
        (disp := 0#64) (bs := [0x49#8, 0x8b#8, 0x34#8, 0x24#8]) (dst := .rsi) (base := .r12)
        (rb := rbf7) (q := .full) (v := BitVec.ofNat 64 newCap)
        (hNoExt' 0xfd (by decide)) (by decide) (by decide) (by decide)
      dsimp only [List.length] at hfd; rw [hR12f7, BitVec.add_zero] at hfd
      refine step_bind_c (dre_code hReal 0xfd 4 [0x49#8, 0x8b#8, 0x34#8, 0x24#8] (by decide) (by decide) (by decide)) hfd (by sep_perm) ?_
      rw [bv64_add_ofNat]
      have hRbpf7 : rbf7.readReg64 .rbp = rsp0 - 8#64 := by
        rw [← readReg64_of_agree0 hrbf7, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
          hrbef, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hRbpe2]
      have h101 := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x101)
        (disp := -0x40#64) (bs := [0x4c#8, 0x8b#8, 0x75#8, 0xc0#8]) (dst := .r14) (base := .rbp)
        (rb := rbf7.writeReg64 .rsi (BitVec.ofNat 64 newCap)) (q := .full) (v := BitVec.ofNat 64 initCap)
        (hNoExt' 0x101 (by decide)) (by decide) (by decide) (by decide)
      dsimp only [List.length] at h101
      rw [readReg64_writeReg64_of_ne _ (by decide), hRbpf7, bv64_sub_add_sub rsp0 8#64 (-0x40#64) 72#64 rfl] at h101
      refine step_bind_c (dre_code hReal 0x101 4 [0x4c#8, 0x8b#8, 0x75#8, 0xc0#8] (by decide) (by decide) (by decide))
        h101 (by unfold dreLocals; sep_perm) ?_
      rw [bv64_add_ofNat]
      refine X86.Reaches.mono_pre (by unfold dreLocals dreVecState; rw [hNewLen]; sep_perm)
        (kStep105 n newCap newPtr ((rbf7.writeReg64 .rsi (BitVec.ofNat 64 newCap)).writeReg64 .r14 (BitVec.ofNat 64 initCap))
          hNpos hNleRem hNewLe hNewLt
          (by rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            ← readReg64_of_agree0 hrbf7, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
            hrbef, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hRspe2])
          (by rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hRbpf7])
          (by rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self])
          (by rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hR12f7])
          (by rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            ← readReg64_of_agree0 hrbf7, readReg64_setRFlags, readReg64_writeReg64_self])
          (by rw [readReg64_writeReg64_self])
          (by rw [rflags_writeReg64, rflags_writeReg64, ← rflags_df_of_agree_af hrbf7, rflags_setRFlags,
            computeLogicFlags_df, rflags_writeReg64, hrbef, rflags_setRFlags, rflags_df_computeSub,
            rflags_writeReg64]; exact hDfe2))
  · -- 0xd8: jne 0x105 (75 2b) TAKEN!
    have hNe : BitVec.ofNat 64 cap ≠ BitVec.ofNat 64 initCap := fun h =>
      hEqInit ((bv64_ofNat_eq_iff hCapLt hInitCapLt).mp h)
    have hccd8 : evalCond .ne (computeSub .Q64 (rb.readReg64 .rsi) (rb.readReg64 .r14) false rb.rflags.df).2 = true := by
      rw [evalCond, computeSub_Q64_zf_false, hRsi, hR14, decide_eq_false hNe]; rfl
    have hd8 := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xd8)
      (disp := 0x2b#64) (bs := [0x75#8, 0x2b#8]) (cc := .ne) (taken := true)
      (rb := rb.setRFlags (computeSub .Q64 (rb.readReg64 .rsi) (rb.readReg64 .r14) false rb.rflags.df).2)
      (hNoExt' 0xd8 (by decide)) (by decide) (by decide) (by decide) hccd8
    simp only [↓reduceIte] at hd8
    refine step_bind_c (dre_code hReal 0xd8 2 [0x75#8, 0x2b#8] (by decide) (by decide) (by decide)) hd8 (by sep_perm) ?_
    dsimp only [List.length]
    rw [bv64_add_add_const (pl.atomAddr defaultReadAtom.id) (BitVec.ofNat 64 0xd8) (BitVec.ofNat 64 2)
      0x2b#64 (BitVec.ofNat 64 0x105) rfl]
    refine reaches_abstract_rb fun rbNext hrbNext => ?_
    refine X86.Reaches.mono_pre (by sep_perm)
      (kSame105 rbNext
        (by rw [hrbNext, readReg64_setRFlags, hRsp])
        (by rw [hrbNext, readReg64_setRFlags, hRbp])
        (by rw [hrbNext, readReg64_setRFlags, hRsi])
        (by rw [hrbNext, readReg64_setRFlags, hR12])
        (by rw [hrbNext, readReg64_setRFlags, hR13])
        (by rw [hrbNext, readReg64_setRFlags, hR14])
        (by rw [hrbNext, rflags_setRFlags, rflags_df_computeSub]; exact hDf))

private theorem dre_loop
    {runCfg : X86.RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {retAddr rsp0 vecPtr : BitVec 64}
    {stackCap calleeStack initCap : Nat}
    {bsInit readBytes : List (BitVec 8)}
    {rb0 : X86Regs}
    (stream : DefaultReadStream runCfg pl ctx vecPtr calleeStack)
    (hReal : codeAtomRealizesSlice defaultReadAtom pl slice = true)
    (hNoExt : ∀ off, off < defaultReadAtom.bytes.length →
      runCfg.prog.externAt? (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 off) = none)
    (hReadDef : pl.isUndefWeakTarget (.sym "read" false) = false) (hReadGot : ctx ⊢ GotSlotFrozen pl (.sym "read" false))
    (hStack : 144 + calleeStack ≤ stackCap) (hCapLe64 : stackCap ≤ 2 ^ 64)
    (hAlign136 : X86.rspAligned16 (rsp0 - 136#64)) (hRsp136Ge8 : 8 ≤ (rsp0 - 136#64).toNat)
    (hTotBound : 2 * (bsInit.length + readBytes.length) + 32 < 2 ^ 64)
    (hInitCapLt : initCap < 2 ^ 64)
    (hRsp0 : rb0.readReg64 .rsp = rsp0) (hDf0 : rb0.rflags.df = false)
    (k : Nat) :
    (∀ (cap : Nat) (bufPtr maxRead : BitVec 64) (acc rem : List (BitVec 8)) (rb : X86Regs),
      rem.length ≤ k → acc ++ rem = bsInit ++ readBytes → bsInit.length ≤ acc.length →
      acc.length ≤ cap → cap < 2 ^ 64 → 0 < maxRead.toNat →
      rb.readReg64 .rsp = rsp0 - 136#64 → rb.readReg64 .rbp = rsp0 - 8#64 →
      rb.readReg64 .rsi = BitVec.ofNat 64 cap →
      rb.readReg64 .r12 = vecPtr →
      rb.readReg64 .r13 = BitVec.ofNat 64 acc.length →
      rb.readReg64 .r14 = BitVec.ofNat 64 initCap →
      rb.rflags.df = false →
      X86.Reaches runCfg (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x105)
        (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ ctx ∗ X86.regsOwn rb ∗
         dreSavedFrame rsp0 retAddr rb0 ∗
         dreLocals rsp0 bsInit.length initCap maxRead vecPtr ∗
         X86.stackBytes (rsp0 - 136#64) (stackCap - 136) ∗
         dreVecState vecPtr cap bufPtr acc ∗
         stream.inv cap bufPtr acc rem)
        (dreFinalPost retAddr rsp0 vecPtr stackCap bsInit readBytes rb0
          (fun c p => stream.inv c p (bsInit ++ readBytes) []))) ∧
    (∀ (cap : Nat) (bufPtr maxRead : BitVec 64) (acc rem : List (BitVec 8)) (rb : X86Regs),
      rem.length ≤ k → acc ++ rem = bsInit ++ readBytes → bsInit.length ≤ acc.length →
      acc.length ≤ cap → cap < 2 ^ 64 → 0 < maxRead.toNat →
      rb.readReg64 .rsp = rsp0 - 136#64 → rb.readReg64 .rbp = rsp0 - 8#64 →
      rb.readReg64 .rsi = BitVec.ofNat 64 cap →
      rb.readReg64 .r12 = vecPtr →
      rb.readReg64 .r13 = BitVec.ofNat 64 acc.length →
      rb.readReg64 .r14 = BitVec.ofNat 64 initCap →
      rb.rflags.df = false →
      X86.Reaches runCfg (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xd5)
        (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ ctx ∗ X86.regsOwn rb ∗
         dreSavedFrame rsp0 retAddr rb0 ∗
         dreLocals rsp0 bsInit.length initCap maxRead vecPtr ∗
         X86.stackBytes (rsp0 - 136#64) (stackCap - 136) ∗
         dreVecState vecPtr cap bufPtr acc ∗
         stream.inv cap bufPtr acc rem)
        (dreFinalPost retAddr rsp0 vecPtr stackCap bsInit readBytes rb0
          (fun c p => stream.inv c p (bsInit ++ readBytes) []))) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hMaxNeg1Pos : 0 < (0xffffffffffffffff#64 : BitVec 64).toNat := by decide
    have h105 : ∀ (cap : Nat) (bufPtr maxRead : BitVec 64) (acc rem : List (BitVec 8)) (rb : X86Regs),
        rem.length ≤ k → acc ++ rem = bsInit ++ readBytes → bsInit.length ≤ acc.length →
        acc.length ≤ cap → cap < 2 ^ 64 → 0 < maxRead.toNat →
        rb.readReg64 .rsp = rsp0 - 136#64 → rb.readReg64 .rbp = rsp0 - 8#64 →
        rb.readReg64 .rsi = BitVec.ofNat 64 cap →
        rb.readReg64 .r12 = vecPtr →
        rb.readReg64 .r13 = BitVec.ofNat 64 acc.length →
        rb.readReg64 .r14 = BitVec.ofNat 64 initCap →
        rb.rflags.df = false →
        X86.Reaches runCfg (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x105)
          (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ ctx ∗ X86.regsOwn rb ∗
           dreSavedFrame rsp0 retAddr rb0 ∗
           dreLocals rsp0 bsInit.length initCap maxRead vecPtr ∗
           X86.stackBytes (rsp0 - 136#64) (stackCap - 136) ∗
           dreVecState vecPtr cap bufPtr acc ∗
           stream.inv cap bufPtr acc rem)
          (dreFinalPost retAddr rsp0 vecPtr stackCap bsInit readBytes rb0
            (fun c p => stream.inv c p (bsInit ++ readBytes) [])) := fun cap bufPtr maxRead acc rem rb
        hRemLe hAccRem hInitLeAcc hAccLe hCapLt hMaxPos hRsp hRbp hRsi hR12 hR13 hR14 hDf =>
      dre_step_105 stream hReal hNoExt hReadDef hReadGot hStack hCapLe64 hAlign136 hRsp136Ge8
        hTotBound hAccRem hInitLeAcc hAccLe hCapLt hMaxPos hRsp0 hDf0 hRsp hRbp hRsi hR12 hR13 hR14 hDf
        (fun c' p' n rbNext _ hc'Lt hNpos hNle hEq h1 h2 h3 h4 h5 h6 h7 => by
          have hDropLt : (rem.drop n).length < k := by rw [List.length_drop]; omega
          have hNewLen : (acc ++ rem.take n).length = acc.length + n := by
            rw [List.length_append, List.length_take, Nat.min_eq_left hNle]
          have hNewApp : (acc ++ rem.take n) ++ rem.drop n = bsInit ++ readBytes := by
            rw [List.append_assoc, List.take_append_drop, hAccRem]
          exact (ih (rem.drop n).length hDropLt).2 c' p' 0xffffffffffffffff#64 (acc ++ rem.take n) (rem.drop n) rbNext
            (Nat.le_refl _) hNewApp (by rw [hNewLen]; omega) (by rw [hNewLen]; omega) hc'Lt hMaxNeg1Pos
            h1 h2 h3 h4 (by rw [hNewLen]; exact h5) h6 h7)
        (fun c' p' n rbNext _ hc'Lt hNpos hNle hLt h1 h2 h3 h4 h5 h6 h7 => by
          have hDropLt : (rem.drop n).length < k := by rw [List.length_drop]; omega
          have hNewLen : (acc ++ rem.take n).length = acc.length + n := by
            rw [List.length_append, List.length_take, Nat.min_eq_left hNle]
          have hNewApp : (acc ++ rem.take n) ++ rem.drop n = bsInit ++ readBytes := by
            rw [List.append_assoc, List.take_append_drop, hAccRem]
          exact (ih (rem.drop n).length hDropLt).1 c' p' 0xffffffffffffffff#64 (acc ++ rem.take n) (rem.drop n) rbNext
            (Nat.le_refl _) hNewApp (by rw [hNewLen]; omega) (by rw [hNewLen]; omega) hc'Lt hMaxNeg1Pos
            h1 h2 h3 h4 (by rw [hNewLen]; exact h5) h6 h7)
    refine ⟨h105, fun cap bufPtr maxRead acc rem rb hRemLe hAccRem hInitLeAcc hAccLe hCapLt hMaxPos
        hRsp hRbp hRsi hR12 hR13 hR14 hDf => ?_⟩
    exact dre_step_d5 stream hReal hNoExt hStack hCapLe64 hAlign136 hRsp136Ge8 hTotBound
      hAccRem hInitLeAcc hAccLe hCapLt hInitCapLt hRsp0 hDf0 hRsp hRbp hRsi hR12 hR13 hR14 hDf
      (fun rbNext h1 h2 h3 h4 h5 h6 h7 =>
        h105 cap bufPtr maxRead acc rem rbNext hRemLe hAccRem hInitLeAcc hAccLe hCapLt hMaxPos h1 h2 h3 h4 h5 h6 h7)
      (fun n newCap newPtr rbNext hNpos hNle hNewLe hNewLt h1 h2 h3 h4 h5 h6 h7 => by
        have hDropLt : (rem.drop n).length < k := by rw [List.length_drop]; omega
        have hNewLen : (acc ++ rem.take n).length = acc.length + n := by
          rw [List.length_append, List.length_take, Nat.min_eq_left hNle]
        have hNewApp : (acc ++ rem.take n) ++ rem.drop n = bsInit ++ readBytes := by
          rw [List.append_assoc, List.take_append_drop, hAccRem]
        exact (ih (rem.drop n).length hDropLt).1 newCap newPtr maxRead (acc ++ rem.take n) (rem.drop n) rbNext
          (Nat.le_refl _) hNewApp (by rw [hNewLen]; omega) (by rw [hNewLen]; exact hNewLe) hNewLt hMaxPos
          h1 h2 h3 h4 (by rw [hNewLen]; exact h5) h6 h7)

private theorem dre_preheader_c2
    {runCfg : X86.RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {retAddr rsp0 vecPtr bufPtr : BitVec 64}
    {stackCap calleeStack initCap cap : Nat}
    {bsInit readBytes acc rem : List (BitVec 8)}
    {rb0 rb : X86Regs}
    (stream : DefaultReadStream runCfg pl ctx vecPtr calleeStack)
    (hReal : codeAtomRealizesSlice defaultReadAtom pl slice = true)
    (hNoExt : ∀ off, off < defaultReadAtom.bytes.length →
      runCfg.prog.externAt? (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 off) = none)
    (hReadDef : pl.isUndefWeakTarget (.sym "read" false) = false) (hReadGot : ctx ⊢ GotSlotFrozen pl (.sym "read" false))
    (hStack : 144 + calleeStack ≤ stackCap) (hCapLe64 : stackCap ≤ 2 ^ 64)
    (hAlign136 : X86.rspAligned16 (rsp0 - 136#64)) (hRsp136Ge8 : 8 ≤ (rsp0 - 136#64).toNat)
    (hTotBound : 2 * (bsInit.length + readBytes.length) + 32 < 2 ^ 64)
    (hAccRem : acc ++ rem = bsInit ++ readBytes)
    (hInitLeAcc : bsInit.length ≤ acc.length)
    (hAccLeCap : acc.length ≤ cap) (hCapLt : cap < 2 ^ 64) (hInitCapLt : initCap < 2 ^ 64)
    (hRsp0 : rb0.readReg64 .rsp = rsp0) (hDf0 : rb0.rflags.df = false)
    (hRsp : rb.readReg64 .rsp = rsp0 - 136#64) (hRbp : rb.readReg64 .rbp = rsp0 - 8#64)
    (hRsi : rb.readReg64 .rsi = BitVec.ofNat 64 cap)
    (hR12 : rb.readReg64 .r12 = vecPtr)
    (hR13 : rb.readReg64 .r13 = BitVec.ofNat 64 acc.length)
    (hR14 : rb.readReg64 .r14 = BitVec.ofNat 64 initCap)
    (hDf : rb.rflags.df = false) :
    X86.Reaches runCfg (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xc2)
      (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ ctx ∗ X86.regsOwn rb ∗
       dreSavedFrame rsp0 retAddr rb0 ∗
       X86.ptsToU64 (rsp0 - 56#64) .full (BitVec.ofNat 64 bsInit.length) ∗
       X86.ptsToU64 (rsp0 - 64#64) .full 0x2000#64 ∗
       X86.ptsToU64 (rsp0 - 72#64) .full (BitVec.ofNat 64 initCap) ∗
       X86.ptsToU64 (rsp0 - 80#64) .full 0#64 ∗
       X86.ptsToUninit (rsp0 - 88#64) 8 ∗
       X86.ptsToUninit (rsp0 - 96#64) 8 ∗
       X86.ptsToUninit (rsp0 - 104#64) 8 ∗
       X86.ptsToUninit (rsp0 - 128#64) 24 ∗
       X86.stackBytes (rsp0 - 136#64) (stackCap - 136) ∗
       dreVecState vecPtr cap bufPtr acc ∗
       stream.inv cap bufPtr acc rem)
      (dreFinalPost retAddr rsp0 vecPtr stackCap bsInit readBytes rb0
        (fun c p => stream.inv c p (bsInit ++ readBytes) [])) := by
  have hNoExt' : ∀ off, off < 721 →
      runCfg.prog.externAt? (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 off) = none := hNoExt
  -- 0xc2: mov rax, [rbp-0x48] (48 8b 45 b8)
  have hc2 := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xc2)
    (disp := -0x48#64) (bs := [0x48#8, 0x8b#8, 0x45#8, 0xb8#8]) (dst := .rax) (base := .rbp)
    (rb := rb) (q := .full) (v := 0#64) (hNoExt' 0xc2 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at hc2
  rw [hRbp, bv64_sub_add_sub rsp0 8#64 (-0x48#64) 80#64 rfl] at hc2
  refine step_bind_c (dre_code hReal 0xc2 4 [0x48#8, 0x8b#8, 0x45#8, 0xb8#8] (by decide) (by decide) (by decide)) hc2 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0xc6: and al, 1 (24 01)
  have hc6 := step_and_reg8_imm (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xc6)
    (imm := 1#64) (bs := [0x24#8, 0x01#8]) (r := .al) (rb := rb.writeReg64 .rax 0#64)
    (hNoExt' 0xc6 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure_c (dre_code hReal 0xc6 2 [0x24#8, 0x01#8] (by decide) (by decide) (by decide))
    hc6 (by sep_perm) fun rbc8 hrbc8 => ?_
  rw [bv64_add_ofNat]
  have hRaxc8 : rbc8.readReg64 .rax = 0#64 := by
    rw [← readReg64_of_agree0 hrbc8, readReg64_setRFlags]
    have h0 : (rb.writeReg64 .rax 0#64).readReg64 .rax = 0#64 := readReg64_writeReg64_self rb .rax 0#64
    change ((rb.writeReg64 .rax 0#64).writeReg64 .rax _).readReg64 .rax = 0#64
    rw [readReg64_writeReg64_self]
    have h0' : (rb.writeReg64 .rax 0#64).regs.get .rax = 0#64 := h0
    simp only [X86Regs.readReg8, Reg8.toReg64, Reg8.isHigh, Bool.false_eq_true, ↓reduceIte, h0']
    rfl
  have hPresc8 : ∀ r : Reg64, r ≠ .rax → rbc8.readReg64 r = rb.readReg64 r := fun r hne => by
    rw [← readReg64_of_agree0 hrbc8, readReg64_setRFlags]
    have hwr : ∀ b : BitVec 8, ((rb.writeReg64 .rax 0#64).writeReg8 .al b).readReg64 r = (rb.writeReg64 .rax 0#64).readReg64 r := fun b => by
      change ((rb.writeReg64 .rax 0#64).writeReg64 .rax _).readReg64 r = _
      rw [readReg64_writeReg64_of_ne _ hne.symm]
    rw [hwr _, readReg64_writeReg64_of_ne _ hne.symm]
  have hRbpc8 : rbc8.readReg64 .rbp = rsp0 - 8#64 := by rw [hPresc8 .rbp (by decide), hRbp]
  have hR12c8 : rbc8.readReg64 .r12 = vecPtr := by rw [hPresc8 .r12 (by decide), hR12]
  have hDfc8 : rbc8.rflags.df = false := by
    rw [← rflags_df_of_agree_af hrbc8, rflags_setRFlags, computeLogicFlags_df, rflags_writeReg64]; exact hDf
  -- 0xc8: mov [rbp-0x48], rax (48 89 45 b8); 0xcc: mov [rbp-0x50], r12 (4c 89 65 b0)
  have hc8 := step_mov_mem64_reg64_ptsTo (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xc8)
    (disp := -0x48#64) (bs := [0x48#8, 0x89#8, 0x45#8, 0xb8#8]) (base := .rbp) (src := .rax)
    (rb := rbc8) (vOld := 0#64) (hNoExt' 0xc8 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at hc8
  rw [hRbpc8, bv64_sub_add_sub rsp0 8#64 (-0x48#64) 80#64 rfl, hRaxc8] at hc8
  refine step_bind_c (dre_code hReal 0xc8 4 [0x48#8, 0x89#8, 0x45#8, 0xb8#8] (by decide) (by decide) (by decide)) hc8 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  have hcc := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xcc)
    (disp := -0x50#64) (bs := [0x4c#8, 0x89#8, 0x65#8, 0xb0#8]) (base := .rbp) (src := .r12)
    (rb := rbc8) (hNoExt' 0xcc (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at hcc
  rw [hRbpc8, bv64_sub_add_sub rsp0 8#64 (-0x50#64) 88#64 rfl, hR12c8] at hcc
  refine step_bind_c (dre_code hReal 0xcc 4 [0x4c#8, 0x89#8, 0x65#8, 0xb0#8] (by decide) (by decide) (by decide)) hcc (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0xd0: cmp r13, rsi (49 39 f5); 0xd3: jne 0x105 (75 30)
  have hd0 := step_cmp_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xd0)
    (bs := [0x49#8, 0x39#8, 0xf5#8]) (r1 := .r13) (r2 := .rsi) (rb := rbc8)
    (hNoExt' 0xd0 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0xd0 3 [0x49#8, 0x39#8, 0xf5#8] (by decide) (by decide) (by decide)) hd0 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  have hLoop := dre_loop (retAddr := retAddr) stream hReal hNoExt hReadDef hReadGot hStack hCapLe64 hAlign136 hRsp136Ge8
    hTotBound hInitCapLt hRsp0 hDf0 rem.length
  have h2000Pos : 0 < (0x2000#64 : BitVec 64).toNat := by decide
  by_cases hFull : acc.length = cap
  · have hccd3 : evalCond .ne (computeSub .Q64 (rbc8.readReg64 .r13) (rbc8.readReg64 .rsi) false rbc8.rflags.df).2 = false := by
      rw [evalCond, computeSub_Q64_zf_false, hPresc8 .r13 (by decide), hPresc8 .rsi (by decide), hR13, hRsi, hFull, decide_eq_true rfl]; rfl
    have hd3 := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xd3)
      (disp := 0x30#64) (bs := [0x75#8, 0x30#8]) (cc := .ne) (taken := false)
      (rb := rbc8.setRFlags (computeSub .Q64 (rbc8.readReg64 .r13) (rbc8.readReg64 .rsi) false rbc8.rflags.df).2)
      (hNoExt' 0xd3 (by decide)) (by decide) (by decide) (by decide) hccd3
    simp only [Bool.false_eq_true, ↓reduceIte] at hd3
    refine step_bind_c (dre_code hReal 0xd3 2 [0x75#8, 0x30#8] (by decide) (by decide) (by decide)) hd3 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    refine reaches_abstract_rb fun rbd5 hrbd5 => ?_
    refine X86.Reaches.mono_pre (by unfold dreLocals; sep_perm)
      (hLoop.2 cap bufPtr 0x2000#64 acc rem rbd5 (Nat.le_refl _) hAccRem hInitLeAcc hAccLeCap hCapLt h2000Pos
        (by rw [hrbd5, readReg64_setRFlags, hPresc8 .rsp (by decide), hRsp])
        (by rw [hrbd5, readReg64_setRFlags, hRbpc8])
        (by rw [hrbd5, readReg64_setRFlags, hPresc8 .rsi (by decide), hRsi])
        (by rw [hrbd5, readReg64_setRFlags, hR12c8])
        (by rw [hrbd5, readReg64_setRFlags, hPresc8 .r13 (by decide), hR13])
        (by rw [hrbd5, readReg64_setRFlags, hPresc8 .r14 (by decide), hR14])
        (by rw [hrbd5, rflags_setRFlags, rflags_df_computeSub]; exact hDfc8))
  · have hNe : BitVec.ofNat 64 acc.length ≠ BitVec.ofNat 64 cap := fun h =>
      hFull ((bv64_ofNat_eq_iff (by omega) hCapLt).mp h)
    have hccd3 : evalCond .ne (computeSub .Q64 (rbc8.readReg64 .r13) (rbc8.readReg64 .rsi) false rbc8.rflags.df).2 = true := by
      rw [evalCond, computeSub_Q64_zf_false, hPresc8 .r13 (by decide), hPresc8 .rsi (by decide), hR13, hRsi,
        decide_eq_false hNe]; rfl
    have hd3 := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xd3)
      (disp := 0x30#64) (bs := [0x75#8, 0x30#8]) (cc := .ne) (taken := true)
      (rb := rbc8.setRFlags (computeSub .Q64 (rbc8.readReg64 .r13) (rbc8.readReg64 .rsi) false rbc8.rflags.df).2)
      (hNoExt' 0xd3 (by decide)) (by decide) (by decide) (by decide) hccd3
    simp only [↓reduceIte] at hd3
    refine step_bind_c (dre_code hReal 0xd3 2 [0x75#8, 0x30#8] (by decide) (by decide) (by decide)) hd3 (by sep_perm) ?_
    dsimp only [List.length]
    rw [bv64_add_add_const (pl.atomAddr defaultReadAtom.id) (BitVec.ofNat 64 0xd3) (BitVec.ofNat 64 2)
      0x30#64 (BitVec.ofNat 64 0x105) rfl]
    refine reaches_abstract_rb fun rb105 hrb105 => ?_
    refine X86.Reaches.mono_pre (by unfold dreLocals; sep_perm)
      (hLoop.1 cap bufPtr 0x2000#64 acc rem rb105 (Nat.le_refl _) hAccRem hInitLeAcc hAccLeCap hCapLt h2000Pos
        (by rw [hrb105, readReg64_setRFlags, hPresc8 .rsp (by decide), hRsp])
        (by rw [hrb105, readReg64_setRFlags, hRbpc8])
        (by rw [hrb105, readReg64_setRFlags, hPresc8 .rsi (by decide), hRsi])
        (by rw [hrb105, readReg64_setRFlags, hR12c8])
        (by rw [hrb105, readReg64_setRFlags, hPresc8 .r13 (by decide), hR13])
        (by rw [hrb105, readReg64_setRFlags, hPresc8 .r14 (by decide), hR14])
        (by rw [hrb105, rflags_setRFlags, rflags_df_computeSub]; exact hDfc8))

/-- `std::io::default_read_to_end::<Stdin>` (`probe_size = None`) drains `readBytes` from stdin
    into `Vec<u8>` at `vecPtr` and returns `(0, readBytes.length)`. -/
public theorem defaultReadToEnd_fnSpecAt
    {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {vecPtr initPtr : BitVec 64} {initCap calleeStack : Nat}
    {bsInit readBytes : List (BitVec 8)}
    (stream : DefaultReadStream runCfg pl ctx vecPtr calleeStack)
    (hCtxAtom : ctx ⊢ CodeAtomLoaded defaultReadAtom pl)
    (hNoExt : ∀ off, off < defaultReadAtom.bytes.length →
      runCfg.prog.externAt? (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 off) = none)
    (hReadDef : pl.isUndefWeakTarget (.sym "read" false) = false)
    (hReadGot : ctx ⊢ GotSlotFrozen pl (.sym "read" false))
    (hInitLe : bsInit.length ≤ initCap)
    (hInitCapLt : initCap < 2 ^ 64)
    (hTotBound : 2 * (bsInit.length + readBytes.length) + 32 < 2 ^ 64) :
    FnSpecAt runCfg (pl.atomAddr defaultReadAtom.id) ctx
      (defaultReadToEndOkFnSpec vecPtr initCap initPtr bsInit readBytes
        (stream.inv initCap initPtr bsInit readBytes)
        (fun c p => stream.inv c p (bsInit ++ readBytes) [])
        (144 + calleeStack)) := by
  have hNoExt' : ∀ off, off < 721 →
      runCfg.prog.externAt? (pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 off) = none := hNoExt
  intro rb0 retAddr cap hAlignEntry hDf0 hCap
  dsimp only [defaultReadToEndOkFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hCap ⊢
  rw [readCallConvArgs_sysv6Ret2]
  simp only [X86.emp_sepConj]
  refine X86.Reaches.bupd_post ?_
  refine X86.Reaches.mono_pre
    (X86.Entails.trans (X86.sepConj_mono_left _
      (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hCtxAtom)))
      (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))) ?_
  refine reaches_of_codeAtomLoaded fun slice hReal => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (X86.stackBytes (rb0.readReg64 .rsp) cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hRspGeCap hCapLe64 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb0.readReg64 .rdi = vecPtr ∧ rb0.readReg64 .rsi = 0#64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hArgs => ?_
  rcases hArgs with ⟨hRdi0, hRsi0⟩
  let rsp0 := rb0.readReg64 .rsp
  have hRsp0 : rb0.readReg64 .rsp = rsp0 := rfl
  have hRspGeCap' : cap ≤ rsp0.toNat := hRspGeCap
  have hCapGe144 : 144 ≤ cap := by omega
  have hStack : 144 + calleeStack ≤ cap := by omega
  have hAlign136 : X86.rspAligned16 (rsp0 - 136#64) := by
    have hAlignRbp : X86.rspAligned16 (rsp0 - 8#64) := rspAlignedEntry_sub8_aligned16 hAlignEntry (by omega)
    have h1 := rspAligned16_sub_aligned16 (k := 128) hAlignRbp (by decide) (by
      have hSub : (rsp0 - 8#64).toNat = rsp0.toNat - 8 := by
        rw [BitVec.toNat_sub_of_le (by show (8#64 : BitVec 64).toNat ≤ rsp0.toNat; simpa using (show 8 ≤ rsp0.toNat by omega))]; rfl
      omega)
    simpa [bv64_sub_sub_const rsp0 8#64 128#64 136#64 rfl] using h1
  have hRsp136Ge8 : 8 ≤ (rsp0 - 136#64).toNat := by
    have hGe144 : 144 ≤ rsp0.toNat := by omega
    have hSub : (rsp0 - 136#64).toNat = rsp0.toNat - 136 := by
      rw [BitVec.toNat_sub_of_le (by show (136#64 : BitVec 64).toNat ≤ rsp0.toNat; simpa using (show 136 ≤ rsp0.toNat by omega))]; rfl
    omega
  change X86.Reaches runCfg (pl.atomAddr defaultReadAtom.id) _
    (dreFinalPost retAddr rsp0 vecPtr cap bsInit readBytes rb0
      (fun c p => stream.inv c p (bsInit ++ readBytes) []))
  -- Split stackBytes rsp0 cap into 136B frame + (cap - 136) callee stack
  have hStackSplit : X86.stackBytes rsp0 cap ⊢
      X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
      X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
      X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 48#64) 8 ∗
      X86.ptsToUninit (rsp0 - 56#64) 8 ∗ X86.ptsToUninit (rsp0 - 64#64) 8 ∗
      X86.ptsToUninit (rsp0 - 72#64) 8 ∗ X86.ptsToUninit (rsp0 - 80#64) 8 ∗
      X86.ptsToUninit (rsp0 - 88#64) 8 ∗ X86.ptsToUninit (rsp0 - 96#64) 8 ∗
      X86.ptsToUninit (rsp0 - 104#64) 8 ∗ X86.ptsToUninit (rsp0 - 128#64) 24 ∗
      X86.ptsToUninit (rsp0 - 136#64) 8 ∗ X86.stackBytes (rsp0 - 136#64) (cap - 136) := by
    have hs1 := X86.stackBytes_split (rsp := rsp0) (cap := cap) (frame := 136) (by omega)
    have h136eq : X86.ptsToUninit (rsp0 - 136#64) 136 =
        (X86.ptsToUninit (rsp0 - 136#64) 8 ∗ X86.ptsToUninit (rsp0 - 128#64) 24 ∗
         X86.ptsToUninit (rsp0 - 104#64) 8 ∗ X86.ptsToUninit (rsp0 - 96#64) 8 ∗
         X86.ptsToUninit (rsp0 - 88#64) 8 ∗ X86.ptsToUninit (rsp0 - 80#64) 8 ∗
         X86.ptsToUninit (rsp0 - 72#64) 8 ∗ X86.ptsToUninit (rsp0 - 64#64) 8 ∗
         X86.ptsToUninit (rsp0 - 56#64) 8 ∗ X86.ptsToUninit (rsp0 - 48#64) 8 ∗
         X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
         X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
         X86.ptsToUninit (rsp0 - 8#64) 8) := by
      rw [X86.ptsToUninit_add (n := 8) (m := 128) (Nat.le_trans (by decide) le256_pow64)]
      rw [show rsp0 - 136#64 + BitVec.ofNat 64 8 = rsp0 - 128#64 from by bv_omega]
      rw [X86.ptsToUninit_add (n := 24) (m := 104) (Nat.le_trans (by decide) le256_pow64)]
      rw [show rsp0 - 128#64 + BitVec.ofNat 64 24 = rsp0 - 104#64 from by bv_omega]
      rw [X86.ptsToUninit_add (n := 8) (m := 96) (Nat.le_trans (by decide) le256_pow64)]
      rw [show rsp0 - 104#64 + BitVec.ofNat 64 8 = rsp0 - 96#64 from by bv_omega]
      rw [X86.ptsToUninit_add (n := 8) (m := 88) (Nat.le_trans (by decide) le256_pow64)]
      rw [show rsp0 - 96#64 + BitVec.ofNat 64 8 = rsp0 - 88#64 from by bv_omega]
      rw [X86.ptsToUninit_add (n := 8) (m := 80) (Nat.le_trans (by decide) le256_pow64)]
      rw [show rsp0 - 88#64 + BitVec.ofNat 64 8 = rsp0 - 80#64 from by bv_omega]
      rw [X86.ptsToUninit_add (n := 8) (m := 72) (Nat.le_trans (by decide) le256_pow64)]
      rw [show rsp0 - 80#64 + BitVec.ofNat 64 8 = rsp0 - 72#64 from by bv_omega]
      rw [X86.ptsToUninit_add (n := 8) (m := 64) (Nat.le_trans (by decide) le256_pow64)]
      rw [show rsp0 - 72#64 + BitVec.ofNat 64 8 = rsp0 - 64#64 from by bv_omega]
      rw [X86.ptsToUninit_add (n := 8) (m := 56) (Nat.le_trans (by decide) le256_pow64)]
      rw [show rsp0 - 64#64 + BitVec.ofNat 64 8 = rsp0 - 56#64 from by bv_omega]
      rw [X86.ptsToUninit_add (n := 8) (m := 48) (Nat.le_trans (by decide) le256_pow64)]
      rw [show rsp0 - 56#64 + BitVec.ofNat 64 8 = rsp0 - 48#64 from by bv_omega]
      rw [X86.ptsToUninit_add (n := 8) (m := 40) (Nat.le_trans (by decide) le256_pow64)]
      rw [show rsp0 - 48#64 + BitVec.ofNat 64 8 = rsp0 - 40#64 from by bv_omega]
      rw [X86.ptsToUninit_add (n := 8) (m := 32) (Nat.le_trans (by decide) le256_pow64)]
      rw [show rsp0 - 40#64 + BitVec.ofNat 64 8 = rsp0 - 32#64 from by bv_omega]
      rw [X86.ptsToUninit_add (n := 8) (m := 24) (Nat.le_trans (by decide) le256_pow64)]
      rw [show rsp0 - 32#64 + BitVec.ofNat 64 8 = rsp0 - 24#64 from by bv_omega]
      rw [X86.ptsToUninit_add (addr := rsp0 - 24#64) (n := 8) (m := 16) (Nat.le_trans (by decide) le256_pow64)]
      rw [show rsp0 - 24#64 + BitVec.ofNat 64 8 = rsp0 - 16#64 from by bv_omega]
      rw [X86.ptsToUninit_add (addr := rsp0 - 16#64) (n := 8) (m := 8) (Nat.le_trans (by decide) le256_pow64)]
      rw [show rsp0 - 16#64 + BitVec.ofNat 64 8 = rsp0 - 8#64 from by bv_omega]
    refine X86.Entails.trans hs1 ?_
    rw [show BitVec.ofNat 64 136 = 136#64 from rfl, h136eq]; sep_perm
  refine X86.Reaches.mono_pre (by
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.stackBytes rsp0 cap ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hStackSplit) ?_
    sep_perm : _ ⊢ (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ _)) ?_
  -- 0x00: push rbp (55); 0x01: mov rbp, rsp (48 89 e5); 0x04..0x0c: push r15, r14, r13, r12, rbx
  have h00 := X86.step_push_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id)
    (bs := [0x55#8]) (src := .rbp) (rb := rb0) (by simpa using hNoExt' 0 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h00; rw [hRsp0] at h00
  have hCode0 := dre_code hReal 0 1 [0x55#8] (by decide) (by decide) (by decide)
  rw [show pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0 = pl.atomAddr defaultReadAtom.id from BitVec.add_zero _] at hCode0
  refine step_bind_c hCode0 h00 (by sep_perm) ?_
  have h01 := step_mov_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 1)
    (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp) (rb := rb0.writeReg64 .rsp (rsp0 - 8#64))
    (hNoExt' 1 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 1 3 [0x48#8, 0x89#8, 0xe5#8] (by decide) (by decide) (by decide)) h01 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb04 hrb04 => ?_
  have hRsp04 : rb04.readReg64 .rsp = rsp0 - 8#64 := by
    rw [hrb04, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]
  have hRbp04 : rb04.readReg64 .rbp = rsp0 - 8#64 := by
    rw [hrb04, readReg64_writeReg64_self, readReg64_writeReg64_self]
  have hPres04 : ∀ r : Reg64, r ≠ .rsp → r ≠ .rbp → rb04.readReg64 r = rb0.readReg64 r := fun r h1 h2 => by
    rw [hrb04, readReg64_writeReg64_of_ne _ h2.symm, readReg64_writeReg64_of_ne _ h1.symm]
  have h04 := X86.step_push_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 4)
    (bs := [0x41#8, 0x57#8]) (src := .r15) (rb := rb04) (hNoExt' 4 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h04
  rw [hRsp04, bv64_sub_sub_const rsp0 8#64 8#64 16#64 rfl, hPres04 .r15 (by decide) (by decide)] at h04
  refine step_bind_c (dre_code hReal 4 2 [0x41#8, 0x57#8] (by decide) (by decide) (by decide)) h04 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  have h06 := X86.step_push_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 6)
    (bs := [0x41#8, 0x56#8]) (src := .r14) (rb := rb04.writeReg64 .rsp (rsp0 - 16#64))
    (hNoExt' 6 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h06
  rw [readReg64_writeReg64_self, bv64_sub_sub_const rsp0 16#64 8#64 24#64 rfl,
    readReg64_writeReg64_of_ne _ (by decide), hPres04 .r14 (by decide) (by decide)] at h06
  refine step_bind_c (dre_code hReal 6 2 [0x41#8, 0x56#8] (by decide) (by decide) (by decide)) h06 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  have h08 := X86.step_push_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 8)
    (bs := [0x41#8, 0x55#8]) (src := .r13) (rb := (rb04.writeReg64 .rsp (rsp0 - 16#64)).writeReg64 .rsp (rsp0 - 24#64))
    (hNoExt' 8 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h08
  rw [readReg64_writeReg64_self, bv64_sub_sub_const rsp0 24#64 8#64 32#64 rfl,
    readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
    hPres04 .r13 (by decide) (by decide)] at h08
  refine step_bind_c (dre_code hReal 8 2 [0x41#8, 0x55#8] (by decide) (by decide) (by decide)) h08 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb_pair fun rb0a hrb0a => ?_
  have hPres0a : ∀ r : Reg64, r ≠ .rsp → rb0a.readReg64 r = rb04.readReg64 r := fun r h1 => by
    rw [hrb0a, readReg64_writeReg64_of_ne _ h1.symm, readReg64_writeReg64_of_ne _ h1.symm,
      readReg64_writeReg64_of_ne _ h1.symm]
  have hRsp0a : rb0a.readReg64 .rsp = rsp0 - 32#64 := by rw [hrb0a, readReg64_writeReg64_self]
  have h0a := X86.step_push_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xa)
    (bs := [0x41#8, 0x54#8]) (src := .r12) (rb := rb0a) (hNoExt' 0xa (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h0a
  rw [hRsp0a, bv64_sub_sub_const rsp0 32#64 8#64 40#64 rfl, hPres0a .r12 (by decide),
    hPres04 .r12 (by decide) (by decide)] at h0a
  refine step_bind_c (dre_code hReal 0xa 2 [0x41#8, 0x54#8] (by decide) (by decide) (by decide)) h0a (by sep_perm) ?_
  rw [bv64_add_ofNat]
  have h0c := X86.step_push_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xc)
    (bs := [0x53#8]) (src := .rbx) (rb := rb0a.writeReg64 .rsp (rsp0 - 40#64))
    (hNoExt' 0xc (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h0c
  rw [readReg64_writeReg64_self, bv64_sub_sub_const rsp0 40#64 8#64 48#64 rfl,
    readReg64_writeReg64_of_ne _ (by decide), hPres0a .rbx (by decide),
    hPres04 .rbx (by decide) (by decide)] at h0c
  refine step_bind_c (dre_code hReal 0xc 1 [0x53#8] (by decide) (by decide) (by decide)) h0c (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x0d: sub rsp, 0x58 (48 83 ec 58)
  refine reaches_abstract_rb_pair fun rb0d hrb0d => ?_
  have hPres0d : ∀ r : Reg64, r ≠ .rsp → rb0d.readReg64 r = rb04.readReg64 r := fun r h1 => by
    rw [hrb0d, readReg64_writeReg64_of_ne _ h1.symm, readReg64_writeReg64_of_ne _ h1.symm, hPres0a r h1]
  have hRsp0d : rb0d.readReg64 .rsp = rsp0 - 48#64 := by rw [hrb0d, readReg64_writeReg64_self]
  have hDf0d : rb0d.rflags.df = false := by
    rw [hrb0d, rflags_writeReg64, rflags_writeReg64, hrb0a, rflags_writeReg64, rflags_writeReg64,
      rflags_writeReg64, hrb04, rflags_writeReg64, rflags_writeReg64]; exact hDf0
  have h0d := step_sub_reg64_imm (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xd)
    (imm := 0x58#64) (bs := [0x48#8, 0x83#8, 0xec#8, 0x58#8]) (r := .rsp) (rb := rb0d)
    (hNoExt' 0xd (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0xd 4 [0x48#8, 0x83#8, 0xec#8, 0x58#8] (by decide) (by decide) (by decide)) h0d (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- Fold dreSavedFrame now!
  refine reaches_abstract_rb fun rb11 hrb11 => ?_
  refine X86.Reaches.mono_pre (by
    unfold dreSavedFrame X86.retSlot; sep_perm :
    _ ⊢ (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ X86.regsOwn rb11 ∗ dreSavedFrame rsp0 retAddr rb0 ∗ _)) ?_
  have hRsp11 : rb11.readReg64 .rsp = rsp0 - 136#64 := by
    rw [hrb11, readReg64_setRFlags, readReg64_writeReg64_self, hRsp0d]
    exact bv64_sub_sub_const rsp0 48#64 0x58#64 136#64 rfl
  have hPres11 : ∀ r : Reg64, r ≠ .rsp → rb11.readReg64 r = rb04.readReg64 r := fun r h1 => by
    rw [hrb11, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h1.symm, hPres0d r h1]
  have hRbp11 : rb11.readReg64 .rbp = rsp0 - 8#64 := by rw [hPres11 .rbp (by decide), hRbp04]
  have hRdi11 : rb11.readReg64 .rdi = vecPtr := by rw [hPres11 .rdi (by decide), hPres04 .rdi (by decide) (by decide), hRdi0]
  have hRsi11 : rb11.readReg64 .rsi = 0#64 := by rw [hPres11 .rsi (by decide), hPres04 .rsi (by decide) (by decide), hRsi0]
  have hDf11 : rb11.rflags.df = false := by rw [hrb11, rflags_setRFlags, rflags_df_computeSub]; exact hDf0d
  -- 0x11: mov r12, rdi; 0x14: mov r14, [rdi]; 0x17: mov rax, [rdi+0x10]; 0x1b: mov [rbp-0x30], rax
  have h11 := step_mov_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x11)
    (bs := [0x49#8, 0x89#8, 0xfc#8]) (dst := .r12) (src := .rdi) (rb := rb11)
    (hNoExt' 0x11 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x11 3 [0x49#8, 0x89#8, 0xfc#8] (by decide) (by decide) (by decide)) h11 (by sep_perm) ?_
  rw [bv64_add_ofNat, hRdi11]
  have h14 := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x14)
    (disp := 0#64) (bs := [0x4c#8, 0x8b#8, 0x37#8]) (dst := .r14) (base := .rdi)
    (rb := rb11.writeReg64 .r12 vecPtr) (q := .full) (v := BitVec.ofNat 64 initCap)
    (hNoExt' 0x14 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h14
  rw [readReg64_writeReg64_of_ne _ (by decide), hRdi11, BitVec.add_zero] at h14
  refine step_bind_c (dre_code hReal 0x14 3 [0x4c#8, 0x8b#8, 0x37#8] (by decide) (by decide) (by decide)) h14 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  have h17 := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x17)
    (disp := 0x10#64) (bs := [0x48#8, 0x8b#8, 0x47#8, 0x10#8]) (dst := .rax) (base := .rdi)
    (rb := (rb11.writeReg64 .r12 vecPtr).writeReg64 .r14 (BitVec.ofNat 64 initCap))
    (q := .full) (v := BitVec.ofNat 64 bsInit.length)
    (hNoExt' 0x17 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h17
  rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hRdi11] at h17
  refine step_bind_c (dre_code hReal 0x17 4 [0x48#8, 0x8b#8, 0x47#8, 0x10#8] (by decide) (by decide) (by decide)) h17 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb_pair fun rb1b hrb1b => ?_
  have hPres1b : ∀ r : Reg64, r ≠ .r12 → r ≠ .r14 → r ≠ .rax → rb1b.readReg64 r = rb11.readReg64 r := fun r h1 h2 h3 => by
    rw [hrb1b, readReg64_writeReg64_of_ne _ h3.symm, readReg64_writeReg64_of_ne _ h2.symm,
      readReg64_writeReg64_of_ne _ h1.symm]
  have hRbp1b : rb1b.readReg64 .rbp = rsp0 - 8#64 := by rw [hPres1b .rbp (by decide) (by decide) (by decide), hRbp11]
  have hRsi1b : rb1b.readReg64 .rsi = 0#64 := by rw [hPres1b .rsi (by decide) (by decide) (by decide), hRsi11]
  have hR121b : rb1b.readReg64 .r12 = vecPtr := by
    rw [hrb1b, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_self]
  have hR141b : rb1b.readReg64 .r14 = BitVec.ofNat 64 initCap := by
    rw [hrb1b, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]
  have hRax1b : rb1b.readReg64 .rax = BitVec.ofNat 64 bsInit.length := by rw [hrb1b, readReg64_writeReg64_self]
  have hDf1b : rb1b.rflags.df = false := by
    rw [hrb1b, rflags_writeReg64, rflags_writeReg64, rflags_writeReg64]; exact hDf11
  -- 0x1b: mov [rbp-0x30], rax; 0x1f: mov eax, 0x2000; 0x24: mov [rbp-0x38], rax; 0x28: mov [rbp-0x48], rsi; 0x2c: cmp rsi, 1; 0x30: mov [rbp-0x40], r14; 0x34: jne 0x82
  have h1b := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x1b)
    (disp := -0x30#64) (bs := [0x48#8, 0x89#8, 0x45#8, 0xd0#8]) (base := .rbp) (src := .rax)
    (rb := rb1b) (hNoExt' 0x1b (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h1b
  rw [hRbp1b, bv64_sub_add_sub rsp0 8#64 (-0x30#64) 56#64 rfl, hRax1b] at h1b
  refine step_bind_c (dre_code hReal 0x1b 4 [0x48#8, 0x89#8, 0x45#8, 0xd0#8] (by decide) (by decide) (by decide)) h1b (by sep_perm) ?_
  rw [bv64_add_ofNat]
  have h1f := step_mov_reg32_imm (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x1f)
    (imm := 0x2000#64) (bs := [0xb8#8, 0x00#8, 0x20#8, 0x00#8, 0x00#8]) (dst := .rax) (rb := rb1b)
    (hNoExt' 0x1f (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x1f 5 [0xb8#8, 0x00#8, 0x20#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide)) h1f (by sep_perm) ?_
  rw [bv64_add_ofNat]
  have h24 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x24)
    (disp := -0x38#64) (bs := [0x48#8, 0x89#8, 0x45#8, 0xc8#8]) (base := .rbp) (src := .rax)
    (rb := rb1b.writeReg64 .rax (BitVec.zeroExtend 64 (BitVec.truncate 32 0x2000#64)))
    (hNoExt' 0x24 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h24
  rw [readReg64_writeReg64_of_ne _ (by decide), hRbp1b, bv64_sub_add_sub rsp0 8#64 (-0x38#64) 64#64 rfl,
    readReg64_writeReg64_self, show BitVec.zeroExtend 64 (BitVec.truncate 32 0x2000#64) = 0x2000#64 from rfl] at h24
  refine step_bind_c (dre_code hReal 0x24 4 [0x48#8, 0x89#8, 0x45#8, 0xc8#8] (by decide) (by decide) (by decide)) h24 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  have h28 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x28)
    (disp := -0x48#64) (bs := [0x48#8, 0x89#8, 0x75#8, 0xb8#8]) (base := .rbp) (src := .rsi)
    (rb := rb1b.writeReg64 .rax (BitVec.zeroExtend 64 (BitVec.truncate 32 0x2000#64)))
    (hNoExt' 0x28 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h28
  rw [readReg64_writeReg64_of_ne _ (by decide), hRbp1b, bv64_sub_add_sub rsp0 8#64 (-0x48#64) 80#64 rfl,
    readReg64_writeReg64_of_ne _ (by decide), hRsi1b] at h28
  refine step_bind_c (dre_code hReal 0x28 4 [0x48#8, 0x89#8, 0x75#8, 0xb8#8] (by decide) (by decide) (by decide)) h28 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  have h2c := step_cmp_reg64_imm (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x2c)
    (imm := 1#64) (bs := [0x48#8, 0x83#8, 0xfe#8, 0x01#8]) (r := .rsi)
    (rb := rb1b.writeReg64 .rax (BitVec.zeroExtend 64 (BitVec.truncate 32 0x2000#64)))
    (hNoExt' 0x2c (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x2c 4 [0x48#8, 0x83#8, 0xfe#8, 0x01#8] (by decide) (by decide) (by decide)) h2c (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb30 hrb30 => ?_
  have hPres30 : ∀ r : Reg64, r ≠ .rax → rb30.readReg64 r = rb1b.readReg64 r := fun r h1 => by
    rw [hrb30, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h1.symm]
  have h30 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x30)
    (disp := -0x40#64) (bs := [0x4c#8, 0x89#8, 0x75#8, 0xc0#8]) (base := .rbp) (src := .r14)
    (rb := rb30) (hNoExt' 0x30 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h30
  rw [hPres30 .rbp (by decide), hRbp1b, bv64_sub_add_sub rsp0 8#64 (-0x40#64) 72#64 rfl,
    hPres30 .r14 (by decide), hR141b] at h30
  refine step_bind_c (dre_code hReal 0x30 4 [0x4c#8, 0x89#8, 0x75#8, 0xc0#8] (by decide) (by decide) (by decide)) h30 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  have hcc34 : evalCond .ne rb30.rflags = true := by
    rw [evalCond, hrb30, rflags_setRFlags, computeSub_Q64_zf_false,
      readReg64_writeReg64_of_ne _ (by decide), hRsi1b]; decide
  have h34 := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x34)
    (disp := 0x4c#64) (bs := [0x75#8, 0x4c#8]) (cc := .ne) (taken := true)
    (rb := rb30) (hNoExt' 0x34 (by decide)) (by decide) (by decide) (by decide) hcc34
  simp only [↓reduceIte] at h34
  refine step_bind_c (dre_code hReal 0x34 2 [0x75#8, 0x4c#8] (by decide) (by decide) (by decide)) h34 (by sep_perm) ?_
  dsimp only [List.length]
  rw [bv64_add_add_const (pl.atomAddr defaultReadAtom.id) (BitVec.ofNat 64 0x34) (BitVec.ofNat 64 2)
    0x4c#64 (BitVec.ofNat 64 0x82) rfl]
  -- 0x82: mov rax, r14; 0x85: mov r13, [rbp-0x30]; 0x89: sub rax, r13; 0x8c: cmp rax, 0x20; 0x90: jae 0xbf
  have h82 := step_mov_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x82)
    (bs := [0x4c#8, 0x89#8, 0xf0#8]) (dst := .rax) (src := .r14) (rb := rb30)
    (hNoExt' 0x82 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x82 3 [0x4c#8, 0x89#8, 0xf0#8] (by decide) (by decide) (by decide)) h82 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  have h85 := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x85)
    (disp := -0x30#64) (bs := [0x4c#8, 0x8b#8, 0x6d#8, 0xd0#8]) (dst := .r13) (base := .rbp)
    (rb := rb30.writeReg64 .rax (rb30.readReg64 .r14)) (q := .full) (v := BitVec.ofNat 64 bsInit.length)
    (hNoExt' 0x85 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h85
  rw [readReg64_writeReg64_of_ne _ (by decide), hPres30 .rbp (by decide), hRbp1b,
    bv64_sub_add_sub rsp0 8#64 (-0x30#64) 56#64 rfl] at h85
  refine step_bind_c (dre_code hReal 0x85 4 [0x4c#8, 0x8b#8, 0x6d#8, 0xd0#8] (by decide) (by decide) (by decide)) h85 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb_pair fun rb89 hrb89 => ?_
  have h89 := step_sub_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x89)
    (bs := [0x4c#8, 0x29#8, 0xe8#8]) (dst := .rax) (src := .r13) (rb := rb89)
    (hNoExt' 0x89 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x89 3 [0x4c#8, 0x29#8, 0xe8#8] (by decide) (by decide) (by decide)) h89 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb8c hrb8c => ?_
  have hRax8c : rb8c.readReg64 .rax = BitVec.ofNat 64 (initCap - bsInit.length) := by
    rw [hrb8c, readReg64_setRFlags, readReg64_writeReg64_self, hrb89, readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_self, readReg64_writeReg64_self, hPres30 .r14 (by decide), hR141b]
    exact bv64_sub_ofNat hInitLe hInitCapLt
  have hPres8c : ∀ r : Reg64, r ≠ .rax → r ≠ .r13 → rb8c.readReg64 r = rb1b.readReg64 r := fun r h1 h2 => by
    rw [hrb8c, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h1.symm, hrb89,
      readReg64_writeReg64_of_ne _ h2.symm, readReg64_writeReg64_of_ne _ h1.symm, hPres30 r h1]
  have hR138c : rb8c.readReg64 .r13 = BitVec.ofNat 64 bsInit.length := by
    rw [hrb8c, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hrb89, readReg64_writeReg64_self]
  have hDf8c : rb8c.rflags.df = false := by
    rw [hrb8c, rflags_setRFlags, rflags_df_computeSub, hrb89, rflags_writeReg64, rflags_writeReg64,
      hrb30, rflags_setRFlags, rflags_df_computeSub, rflags_writeReg64]; exact hDf1b
  have h8c := step_cmp_reg64_imm (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x8c)
    (imm := 0x20#64) (bs := [0x48#8, 0x83#8, 0xf8#8, 0x20#8]) (r := .rax) (rb := rb8c)
    (hNoExt' 0x8c (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (dre_code hReal 0x8c 4 [0x48#8, 0x83#8, 0xf8#8, 0x20#8] (by decide) (by decide) (by decide)) h8c (by sep_perm) ?_
  rw [bv64_add_ofNat]
  have hSpareLt : initCap - bsInit.length < 2 ^ 64 := by omega
  by_cases hSpareGe : 32 ≤ initCap - bsInit.length
  · -- 0x90: jae 0xbf TAKEN! -> 0xbf: mov rsi, r14 -> 0xc2
    have hcc90 : evalCond .ae (computeSub .Q64 (rb8c.readReg64 .rax) 0x20#64 false rb8c.rflags.df).2 = true := by
      rw [evalCond, computeSub_Q64_cf_false, hRax8c, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSpareLt,
        show (0x20#64 : BitVec 64).toNat = 32 from rfl, decide_eq_false (by omega)]; rfl
    have h90 := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x90)
      (disp := 0x2d#64) (bs := [0x73#8, 0x2d#8]) (cc := .ae) (taken := true)
      (rb := rb8c.setRFlags (computeSub .Q64 (rb8c.readReg64 .rax) 0x20#64 false rb8c.rflags.df).2)
      (hNoExt' 0x90 (by decide)) (by decide) (by decide) (by decide) hcc90
    simp only [↓reduceIte] at h90
    refine step_bind_c (dre_code hReal 0x90 2 [0x73#8, 0x2d#8] (by decide) (by decide) (by decide)) h90 (by sep_perm) ?_
    dsimp only [List.length]
    rw [bv64_add_add_const (pl.atomAddr defaultReadAtom.id) (BitVec.ofNat 64 0x90) (BitVec.ofNat 64 2)
      0x2d#64 (BitVec.ofNat 64 0xbf) rfl]
    refine reaches_abstract_rb fun rbbf hrbbf => ?_
    -- 0xbf: mov rsi, r14 (4c 89 f6)
    have hbf := step_mov_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xbf)
      (bs := [0x4c#8, 0x89#8, 0xf6#8]) (dst := .rsi) (src := .r14) (rb := rbbf)
      (hNoExt' 0xbf (by decide)) (by decide) (by decide) (by decide)
    refine step_bind_c (dre_code hReal 0xbf 3 [0x4c#8, 0x89#8, 0xf6#8] (by decide) (by decide) (by decide)) hbf (by sep_perm) ?_
    rw [bv64_add_ofNat]
    have hc2 := dre_preheader_c2 (retAddr := retAddr) (bufPtr := initPtr) (acc := bsInit) (rem := readBytes)
      (rb := rbbf.writeReg64 .rsi (rbbf.readReg64 .r14))
      stream hReal hNoExt hReadDef hReadGot hStack hCapLe64 hAlign136 hRsp136Ge8
      hTotBound rfl (Nat.le_refl _) hInitLe hInitCapLt hInitCapLt hRsp0 hDf0
      (by rw [readReg64_writeReg64_of_ne _ (by decide), hrbbf, readReg64_setRFlags,
        hPres8c .rsp (by decide) (by decide), hPres1b .rsp (by decide) (by decide) (by decide), hRsp11])
      (by rw [readReg64_writeReg64_of_ne _ (by decide), hrbbf, readReg64_setRFlags,
        hPres8c .rbp (by decide) (by decide), hRbp1b])
      (by rw [readReg64_writeReg64_self, hrbbf, readReg64_setRFlags,
        hPres8c .r14 (by decide) (by decide), hR141b])
      (by rw [readReg64_writeReg64_of_ne _ (by decide), hrbbf, readReg64_setRFlags,
        hPres8c .r12 (by decide) (by decide), hR121b])
      (by rw [readReg64_writeReg64_of_ne _ (by decide), hrbbf, readReg64_setRFlags, hR138c])
      (by rw [readReg64_writeReg64_of_ne _ (by decide), hrbbf, readReg64_setRFlags,
        hPres8c .r14 (by decide) (by decide), hR141b])
      (by rw [rflags_writeReg64, hrbbf, rflags_setRFlags, rflags_df_computeSub]; exact hDf8c)
    exact X86.Reaches.mono_pre (by unfold dreVecState; sep_perm) hc2
  · -- 0x90: jae 0xbf NOT taken -> 0x92: mov rdi, r12; 0x95: call small_probe_read
    have hcc90 : evalCond .ae (computeSub .Q64 (rb8c.readReg64 .rax) 0x20#64 false rb8c.rflags.df).2 = false := by
      rw [evalCond, computeSub_Q64_cf_false, hRax8c, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSpareLt,
        show (0x20#64 : BitVec 64).toNat = 32 from rfl, decide_eq_true (by omega)]; rfl
    have h90 := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x90)
      (disp := 0x2d#64) (bs := [0x73#8, 0x2d#8]) (cc := .ae) (taken := false)
      (rb := rb8c.setRFlags (computeSub .Q64 (rb8c.readReg64 .rax) 0x20#64 false rb8c.rflags.df).2)
      (hNoExt' 0x90 (by decide)) (by decide) (by decide) (by decide) hcc90
    simp only [Bool.false_eq_true, ↓reduceIte] at h90
    refine step_bind_c (dre_code hReal 0x90 2 [0x73#8, 0x2d#8] (by decide) (by decide) (by decide)) h90 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    refine reaches_abstract_rb fun rb92 hrb92 => ?_
    -- 0x92: mov rdi, r12 (4c 89 e7)
    have h92 := step_mov_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x92)
      (bs := [0x4c#8, 0x89#8, 0xe7#8]) (dst := .rdi) (src := .r12) (rb := rb92)
      (hNoExt' 0x92 (by decide)) (by decide) (by decide) (by decide)
    refine step_bind_c (dre_code hReal 0x92 3 [0x4c#8, 0x89#8, 0xe7#8] (by decide) (by decide) (by decide)) h92 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    refine reaches_abstract_rb fun rb95 hrb95 => ?_
    have hRsp95 : rb95.readReg64 .rsp = rsp0 - 136#64 := by
      rw [hrb95, readReg64_writeReg64_of_ne _ (by decide), hrb92, readReg64_setRFlags,
        hPres8c .rsp (by decide) (by decide), hPres1b .rsp (by decide) (by decide) (by decide), hRsp11]
    have hRbp95 : rb95.readReg64 .rbp = rsp0 - 8#64 := by
      rw [hrb95, readReg64_writeReg64_of_ne _ (by decide), hrb92, readReg64_setRFlags,
        hPres8c .rbp (by decide) (by decide), hRbp1b]
    have hR1295 : rb95.readReg64 .r12 = vecPtr := by
      rw [hrb95, readReg64_writeReg64_of_ne _ (by decide), hrb92, readReg64_setRFlags,
        hPres8c .r12 (by decide) (by decide), hR121b]
    have hRdi95 : rb95.readReg64 .rdi = vecPtr := by
      rw [hrb95, readReg64_writeReg64_self, hrb92, readReg64_setRFlags,
        hPres8c .r12 (by decide) (by decide), hR121b]
    have hDf95 : rb95.rflags.df = false := by
      rw [hrb95, rflags_writeReg64, hrb92, rflags_setRFlags, rflags_df_computeSub]; exact hDf8c
    cases readBytes with
    | nil =>
      have hProbeCall := step_plt32_call (runCfg := runCfg) (atom := defaultReadAtom) (pl := pl) (slice := slice)
        (off := 0x95) (r := dreRelocProbe1) (ctx := ctx)
        (fnSpec := smallProbeReadOkFnSpec vecPtr initCap initPtr bsInit [] initCap
          (stream.inv initCap initPtr bsInit []) (fun newPtr => stream.inv initCap newPtr bsInit []) calleeStack)
        (rb := rb95) (cap := cap - 136)
        hReal (codeAtomRealizesSlice_bounds hReal).1 dre_rProbe1_mem rfl rfl rfl (dre_notTls _) rfl
        dre_bound_95 (by rw [codeAtomRealizesSlice_slice_eq_of_bool hReal dre_noReloc_95_1, dre_op_95_1]) (hNoExt' 0x95 (by decide))
        (by simp [smallProbeReadOkFnSpec, sysv6Ret2Cc, mkX86Cc])
        (by rw [hRsp95]; exact hAlign136) (by rw [hRsp95]; exact hRsp136Ge8)
        hDf95 (by dsimp only [smallProbeReadOkFnSpec]; omega)
        (by rw [dre_probe_targetBase]; exact stream.probe_eof initCap initPtr bsInit hInitLe hInitCapLt)
      rw [hRsp95] at hProbeCall
      dsimp only [smallProbeReadOkFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hProbeCall
      rw [readCallConvArgs_sysv6Ret2] at hProbeCall
      simp only [X86.emp_sepConj, List.length_nil, Nat.add_zero, List.append_nil] at hProbeCall
      refine step_call_bind_frame hProbeCall
        (by
          have hdupCode := X86.Entails.of_eq (X86.pers_dup (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice))
          refine X86.Entails.trans (X86.sepConj_mono_left _ hdupCode) ?_
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ ctx ∗ X86.regsOwn rb95 ∗
              X86.stackBytes (rsp0 - 136#64) (cap - 136) ∗
              (X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 initCap) ∗ X86.ptsToU64 (vecPtr + 8#64) .full initPtr ∗
               X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bsInit.length) ∗
               X86.ptsTo initPtr .full bsInit ∗
               X86.ptsToUninit (initPtr + BitVec.ofNat 64 bsInit.length) (initCap - bsInit.length) ∗
               stream.inv initCap initPtr bsInit [])) ∗
              (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ dreSavedFrame rsp0 retAddr rb0 ∗
               X86.ptsToU64 (rsp0 - 56#64) .full (BitVec.ofNat 64 bsInit.length) ∗
               X86.ptsToU64 (rsp0 - 64#64) .full 0x2000#64 ∗
               X86.ptsToU64 (rsp0 - 72#64) .full (BitVec.ofNat 64 initCap) ∗
               X86.ptsToU64 (rsp0 - 80#64) .full 0#64 ∗
               X86.ptsToUninit (rsp0 - 88#64) 8 ∗
               X86.ptsToUninit (rsp0 - 96#64) 8 ∗
               X86.ptsToUninit (rsp0 - 104#64) 8 ∗
               X86.ptsToUninit (rsp0 - 128#64) 24))) ?_
          exact X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
              (X86.pure_sepConj_intro_left hRdi95 (X86.Entails.refl _)))))))
        fun rb9a => ?_
      refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ ((∃ₛ newPtr : BitVec 64,
          ⌜readCallConvRets sysv6Ret2Cc rb9a = [.int .w64 0#64, .int .w64 0#64]⌝ ∗
          X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 initCap) ∗
          X86.ptsToU64 (vecPtr + 8#64) .full newPtr ∗
          X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bsInit.length) ∗
          X86.ptsTo newPtr .full bsInit ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 bsInit.length) (initCap - bsInit.length) ∗
          stream.inv initCap newPtr bsInit []) ∗ _)) ?_
      refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
      refine X86.Reaches.exists_left fun newPtr => ?_
      refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ (⌜rb9a.readReg64 .rsp = rsp0 - 136#64 ∧ SysvPreserved sysv6Ret2Cc (rb95.writeReg64 .rsp (rsp0 - 136#64 - 8#64)) rb9a⌝ ∗
          ⌜readCallConvRets sysv6Ret2Cc rb9a = [.int .w64 0#64, .int .w64 0#64]⌝ ∗ _)) ?_
      refine X86.reaches_pure_elim fun hPost9a => X86.reaches_pure_elim fun hRet9a => ?_
      have hRsp9a : rb9a.readReg64 .rsp = rsp0 - 136#64 := hPost9a.1
      have hDf9a : rb9a.rflags.df = false := hPost9a.2.2.1.trans hDf95
      have hRetPair : rb9a.readReg64 .rax = 0#64 ∧ rb9a.readReg64 .rdx = 0#64 := by
        rw [readCallConvRets_sysv6Ret2] at hRet9a
        simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hRet9a
        exact hRet9a
      -- 0x9a: mov r14, rdx; 0x9d: cmp rax, 1; 0xa1: je 0x26d (NT); 0xa7: test r14, r14; 0xaa: je 0x28f (TAKEN)
      refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ _)) ?_
      have h9a := step_mov_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x9a)
        (bs := [0x49#8, 0x89#8, 0xd6#8]) (dst := .r14) (src := .rdx) (rb := rb9a)
        (hNoExt' 0x9a (by decide)) (by decide) (by decide) (by decide)
      refine step_bind_c (dre_code hReal 0x9a 3 [0x49#8, 0x89#8, 0xd6#8] (by decide) (by decide) (by decide)) h9a (by sep_perm) ?_
      rw [bv64_add_ofNat]
      have h9d := step_cmp_reg64_imm (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x9d)
        (imm := 1#64) (bs := [0x48#8, 0x83#8, 0xf8#8, 0x01#8]) (r := .rax)
        (rb := rb9a.writeReg64 .r14 (rb9a.readReg64 .rdx))
        (hNoExt' 0x9d (by decide)) (by decide) (by decide) (by decide)
      refine step_bind_c (dre_code hReal 0x9d 4 [0x48#8, 0x83#8, 0xf8#8, 0x01#8] (by decide) (by decide) (by decide)) h9d (by sep_perm) ?_
      rw [bv64_add_ofNat]
      have hcca1 : evalCond .e (computeSub .Q64 ((rb9a.writeReg64 .r14 (rb9a.readReg64 .rdx)).readReg64 .rax)
          1#64 false (rb9a.writeReg64 .r14 (rb9a.readReg64 .rdx)).rflags.df).2 = false := by
        rw [evalCond, computeSub_Q64_zf_false, readReg64_writeReg64_of_ne _ (by decide), hRetPair.1]; decide
      have ha1 := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xa1)
        (disp := 0x1c6#64) (bs := [0x0f#8, 0x84#8, 0xc6#8, 0x01#8, 0x00#8, 0x00#8]) (cc := .e) (taken := false)
        (rb := (rb9a.writeReg64 .r14 (rb9a.readReg64 .rdx)).setRFlags
          (computeSub .Q64 ((rb9a.writeReg64 .r14 (rb9a.readReg64 .rdx)).readReg64 .rax)
            1#64 false (rb9a.writeReg64 .r14 (rb9a.readReg64 .rdx)).rflags.df).2)
        (hNoExt' 0xa1 (by decide)) (by decide) (by decide) (by decide) hcca1
      simp only [Bool.false_eq_true, ↓reduceIte] at ha1
      refine step_bind_c (dre_code hReal 0xa1 6 [0x0f#8, 0x84#8, 0xc6#8, 0x01#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide)) ha1 (by sep_perm) ?_
      rw [bv64_add_ofNat]
      refine reaches_abstract_rb fun rba7 hrba7 => ?_
      have ha7 := step_test_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xa7)
        (bs := [0x4d#8, 0x85#8, 0xf6#8]) (r1 := .r14) (r2 := .r14) (rb := rba7)
        (hNoExt' 0xa7 (by decide)) (by decide) (by decide) (by decide)
      refine step_bind_exists_pure_c (dre_code hReal 0xa7 3 [0x4d#8, 0x85#8, 0xf6#8] (by decide) (by decide) (by decide))
        ha7 (by sep_perm) fun rbaa hrbaa => ?_
      rw [bv64_add_ofNat]
      have hccaa : evalCond .e rbaa.rflags = true := by
        rw [evalCond, ← rflags_zf_of_agree_af hrbaa, rflags_setRFlags, hrba7, readReg64_setRFlags,
          readReg64_writeReg64_self, hRetPair.2, computeLogicFlags_zf]; decide
      have haa := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xaa)
        (disp := 0x1df#64) (bs := [0x0f#8, 0x84#8, 0xdf#8, 0x01#8, 0x00#8, 0x00#8]) (cc := .e) (taken := true)
        (rb := rbaa) (hNoExt' 0xaa (by decide)) (by decide) (by decide) (by decide) hccaa
      simp only [↓reduceIte] at haa
      refine step_bind_c (dre_code hReal 0xaa 6 [0x0f#8, 0x84#8, 0xdf#8, 0x01#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide)) haa (by sep_perm) ?_
      dsimp only [List.length]
      rw [bv64_add_add_const (pl.atomAddr defaultReadAtom.id) (BitVec.ofNat 64 0xaa) (BitVec.ofNat 64 6)
        0x1df#64 (BitVec.ofNat 64 0x28f) rfl]
      -- Convert the 4 initialized local u64 slots to uninit 80 for dre_exit_28f
      have hu56 := ptsToU64_to_uninit (rsp0 - 56#64) (BitVec.ofNat 64 bsInit.length)
      have hu64 := ptsToU64_to_uninit (rsp0 - 64#64) 0x2000#64
      have hu72 := ptsToU64_to_uninit (rsp0 - 72#64) (BitVec.ofNat 64 initCap)
      have hu80 := ptsToU64_to_uninit (rsp0 - 80#64) 0#64
      have hLoc80 : X86.ptsToU64 (rsp0 - 56#64) .full (BitVec.ofNat 64 bsInit.length) ∗
          X86.ptsToU64 (rsp0 - 64#64) .full 0x2000#64 ∗
          X86.ptsToU64 (rsp0 - 72#64) .full (BitVec.ofNat 64 initCap) ∗
          X86.ptsToU64 (rsp0 - 80#64) .full 0#64 ∗
          X86.ptsToUninit (rsp0 - 88#64) 8 ∗ X86.ptsToUninit (rsp0 - 96#64) 8 ∗
          X86.ptsToUninit (rsp0 - 104#64) 8 ∗ X86.ptsToUninit (rsp0 - 128#64) 24 ⊢
            |==> X86.ptsToUninit (rsp0 - 128#64) 80 := by
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsToU64 (rsp0 - 56#64) .full (BitVec.ofNat 64 bsInit.length) ∗
            X86.ptsToU64 (rsp0 - 64#64) .full 0x2000#64 ∗
            X86.ptsToU64 (rsp0 - 72#64) .full (BitVec.ofNat 64 initCap) ∗
            X86.ptsToU64 (rsp0 - 80#64) .full 0#64) ∗
            (X86.ptsToUninit (rsp0 - 88#64) 8 ∗ X86.ptsToUninit (rsp0 - 96#64) 8 ∗
             X86.ptsToUninit (rsp0 - 104#64) 8 ∗ X86.ptsToUninit (rsp0 - 128#64) 24))) ?_
        have h4 : X86.ptsToU64 (rsp0 - 56#64) .full (BitVec.ofNat 64 bsInit.length) ∗
            X86.ptsToU64 (rsp0 - 64#64) .full 0x2000#64 ∗
            X86.ptsToU64 (rsp0 - 72#64) .full (BitVec.ofNat 64 initCap) ∗
            X86.ptsToU64 (rsp0 - 80#64) .full 0#64 ⊢
              |==> (X86.ptsToUninit (rsp0 - 56#64) 8 ∗ X86.ptsToUninit (rsp0 - 64#64) 8 ∗
                X86.ptsToUninit (rsp0 - 72#64) 8 ∗ X86.ptsToUninit (rsp0 - 80#64) 8) :=
          X86.Entails.trans (X86.sepConj_mono hu56 (X86.Entails.trans (X86.sepConj_mono hu64
            (X86.Entails.trans (X86.sepConj_mono hu72 hu80) (X86.bupd_sepConj _ _)))
            (X86.bupd_sepConj _ _))) (X86.bupd_sepConj _ _)
        refine X86.Entails.trans (X86.sepConj_mono_left _ h4) ?_
        refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
        have h80 : X86.ptsToUninit (rsp0 - 128#64) 80 =
            (X86.ptsToUninit (rsp0 - 128#64) 24 ∗ X86.ptsToUninit (rsp0 - 104#64) 8 ∗
             X86.ptsToUninit (rsp0 - 96#64) 8 ∗ X86.ptsToUninit (rsp0 - 88#64) 8 ∗
             X86.ptsToUninit (rsp0 - 80#64) 8 ∗ X86.ptsToUninit (rsp0 - 72#64) 8 ∗
             X86.ptsToUninit (rsp0 - 64#64) 8 ∗ X86.ptsToUninit (rsp0 - 56#64) 8) := by
          rw [X86.ptsToUninit_add (n := 24) (m := 56) (Nat.le_trans (by decide) le256_pow64)]
          rw [show rsp0 - 128#64 + BitVec.ofNat 64 24 = rsp0 - 104#64 from by bv_omega]
          rw [X86.ptsToUninit_add (n := 8) (m := 48) (Nat.le_trans (by decide) le256_pow64)]
          rw [show rsp0 - 104#64 + BitVec.ofNat 64 8 = rsp0 - 96#64 from by bv_omega]
          rw [X86.ptsToUninit_add (n := 8) (m := 40) (Nat.le_trans (by decide) le256_pow64)]
          rw [show rsp0 - 96#64 + BitVec.ofNat 64 8 = rsp0 - 88#64 from by bv_omega]
          rw [X86.ptsToUninit_add (n := 8) (m := 32) (Nat.le_trans (by decide) le256_pow64)]
          rw [show rsp0 - 88#64 + BitVec.ofNat 64 8 = rsp0 - 80#64 from by bv_omega]
          rw [X86.ptsToUninit_add (n := 8) (m := 24) (Nat.le_trans (by decide) le256_pow64)]
          rw [show rsp0 - 80#64 + BitVec.ofNat 64 8 = rsp0 - 72#64 from by bv_omega]
          rw [X86.ptsToUninit_add (addr := rsp0 - 72#64) (n := 8) (m := 16) (Nat.le_trans (by decide) le256_pow64)]
          rw [show rsp0 - 72#64 + BitVec.ofNat 64 8 = rsp0 - 64#64 from by bv_omega]
          rw [X86.ptsToUninit_add (addr := rsp0 - 64#64) (n := 8) (m := 8) (Nat.le_trans (by decide) le256_pow64)]
          rw [show rsp0 - 64#64 + BitVec.ofNat 64 8 = rsp0 - 56#64 from by bv_omega]
        rw [h80]; sep_perm
      have hexit := dre_exit_28f (runCfg := runCfg) (pl := pl) (slice := slice)
        (retAddr := retAddr) (rsp0 := rsp0) (cap := cap) (rb0 := rb0) (rb := rbaa)
        (Post := dreVecState vecPtr initCap newPtr (bsInit ++ []) ∗ stream.inv initCap newPtr (bsInit ++ []) [])
        hReal hNoExt (by omega) hCapLe64 hRsp0 hDf0
        (by rw [← readReg64_of_agree0 hrbaa, readReg64_setRFlags, hrba7, readReg64_setRFlags,
          readReg64_writeReg64_of_ne _ (by decide), hRsp9a])
        (by rw [← rflags_df_of_agree_af hrbaa, rflags_setRFlags, computeLogicFlags_df, hrba7,
          rflags_setRFlags, rflags_df_computeSub, rflags_writeReg64]; exact hDf9a)
      refine X86.Reaches.bupd_left ?_ (X86.Reaches.mono_post
        (fun pc' => dre_pack_final (bufPtr := newPtr) (by simpa using hInitLe) hInitCapLt)
        hexit)
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsToU64 (rsp0 - 56#64) .full (BitVec.ofNat 64 bsInit.length) ∗
          X86.ptsToU64 (rsp0 - 64#64) .full 0x2000#64 ∗
          X86.ptsToU64 (rsp0 - 72#64) .full (BitVec.ofNat 64 initCap) ∗
          X86.ptsToU64 (rsp0 - 80#64) .full 0#64 ∗
          X86.ptsToUninit (rsp0 - 88#64) 8 ∗ X86.ptsToUninit (rsp0 - 96#64) 8 ∗
          X86.ptsToUninit (rsp0 - 104#64) 8 ∗ X86.ptsToUninit (rsp0 - 128#64) 24) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hLoc80) ?_
      refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
      unfold dreVecState; simp only [List.append_nil]; sep_perm
    | cons b rem' =>
      obtain ⟨n, newCap, hNpos, hNleMin, hNewLe, hNewLt, hProbeSpec⟩ :=
        stream.probe_step initCap initPtr bsInit (b :: rem') hInitLe hInitCapLt (List.cons_ne_nil b rem') hTotBound
      have hNleRem : n ≤ (b :: rem').length := Nat.le_trans hNleMin (Nat.min_le_right _ _)
      have hNle32 : n ≤ 32 := Nat.le_trans hNleMin (Nat.min_le_left _ _)
      have hNlt64 : n < 2 ^ 64 := by omega
      have hNewLen : (bsInit ++ (b :: rem').take n).length = bsInit.length + n := by
        rw [List.length_append, List.length_take, Nat.min_eq_left hNleRem]
      have hProbeCall := step_plt32_call (runCfg := runCfg) (atom := defaultReadAtom) (pl := pl) (slice := slice)
        (off := 0x95) (r := dreRelocProbe1) (ctx := ctx)
        (fnSpec := smallProbeReadOkFnSpec vecPtr initCap initPtr bsInit ((b :: rem').take n) newCap
          (stream.inv initCap initPtr bsInit (b :: rem'))
          (fun newPtr => stream.inv newCap newPtr (bsInit ++ (b :: rem').take n) ((b :: rem').drop n)) calleeStack)
        (rb := rb95) (cap := cap - 136)
        hReal (codeAtomRealizesSlice_bounds hReal).1 dre_rProbe1_mem rfl rfl rfl (dre_notTls _) rfl
        dre_bound_95 (by rw [codeAtomRealizesSlice_slice_eq_of_bool hReal dre_noReloc_95_1, dre_op_95_1]) (hNoExt' 0x95 (by decide))
        (by simp [smallProbeReadOkFnSpec, sysv6Ret2Cc, mkX86Cc])
        (by rw [hRsp95]; exact hAlign136) (by rw [hRsp95]; exact hRsp136Ge8)
        hDf95 (by dsimp only [smallProbeReadOkFnSpec]; omega)
        (by rw [dre_probe_targetBase]; exact hProbeSpec)
      rw [hRsp95] at hProbeCall
      dsimp only [smallProbeReadOkFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hProbeCall
      rw [readCallConvArgs_sysv6Ret2] at hProbeCall
      simp only [X86.emp_sepConj, List.length_take, Nat.min_eq_left hNleRem] at hProbeCall
      refine step_call_bind_frame hProbeCall
        (by
          have hdupCode := X86.Entails.of_eq (X86.pers_dup (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice))
          have hdupCtx := X86.Entails.of_eq (X86.pers_dup ctx)
          refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ ctx ∗ _)) ?_
          refine X86.Entails.trans (X86.sepConj_mono hdupCode (X86.sepConj_mono_left _ hdupCtx)) ?_
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ ctx ∗ X86.regsOwn rb95 ∗
              X86.stackBytes (rsp0 - 136#64) (cap - 136) ∗
              (X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 initCap) ∗ X86.ptsToU64 (vecPtr + 8#64) .full initPtr ∗
               X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bsInit.length) ∗
               X86.ptsTo initPtr .full bsInit ∗
               X86.ptsToUninit (initPtr + BitVec.ofNat 64 bsInit.length) (initCap - bsInit.length) ∗
               stream.inv initCap initPtr bsInit (b :: rem'))) ∗
              (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ ctx ∗ dreSavedFrame rsp0 retAddr rb0 ∗
               X86.ptsToU64 (rsp0 - 56#64) .full (BitVec.ofNat 64 bsInit.length) ∗
               X86.ptsToU64 (rsp0 - 64#64) .full 0x2000#64 ∗
               X86.ptsToU64 (rsp0 - 72#64) .full (BitVec.ofNat 64 initCap) ∗
               X86.ptsToU64 (rsp0 - 80#64) .full 0#64 ∗
               X86.ptsToUninit (rsp0 - 88#64) 8 ∗
               X86.ptsToUninit (rsp0 - 96#64) 8 ∗
               X86.ptsToUninit (rsp0 - 104#64) 8 ∗
               X86.ptsToUninit (rsp0 - 128#64) 24))) ?_
          exact X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
              (X86.pure_sepConj_intro_left hRdi95 (X86.Entails.refl _)))))))
        fun rb9a => ?_
      refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ ((∃ₛ newPtr : BitVec 64,
          ⌜readCallConvRets sysv6Ret2Cc rb9a = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 n)]⌝ ∗
          X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
          X86.ptsToU64 (vecPtr + 8#64) .full newPtr ∗
          X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bsInit.length + n)) ∗
          X86.ptsTo newPtr .full (bsInit ++ (b :: rem').take n) ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 (bsInit.length + n)) (newCap - (bsInit.length + n)) ∗
          stream.inv newCap newPtr (bsInit ++ (b :: rem').take n) ((b :: rem').drop n)) ∗ _)) ?_
      refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
      refine X86.Reaches.exists_left fun newPtr => ?_
      refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ (⌜rb9a.readReg64 .rsp = rsp0 - 136#64 ∧ SysvPreserved sysv6Ret2Cc (rb95.writeReg64 .rsp (rsp0 - 136#64 - 8#64)) rb9a⌝ ∗
          ⌜readCallConvRets sysv6Ret2Cc rb9a = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 n)]⌝ ∗ _)) ?_
      refine X86.reaches_pure_elim fun hPost9a => X86.reaches_pure_elim fun hRet9a => ?_
      have hRsp9a : rb9a.readReg64 .rsp = rsp0 - 136#64 := hPost9a.1
      have hRbp9a : rb9a.readReg64 .rbp = rsp0 - 8#64 := by
        have := hPost9a.2.2.2 (.gpr .rbp) (by simp [sysv6Ret2Cc, mkX86Cc, x86PreservedLocs])
        simpa [x86LocEnv, readReg64_writeReg64_ite, hRbp95] using this
      have hR129a : rb9a.readReg64 .r12 = vecPtr := by
        have := hPost9a.2.2.2 (.gpr .r12) (by simp [sysv6Ret2Cc, mkX86Cc, x86PreservedLocs])
        simpa [x86LocEnv, readReg64_writeReg64_ite, hR1295] using this
      have hDf9a : rb9a.rflags.df = false := hPost9a.2.2.1.trans hDf95
      have hRetPair : rb9a.readReg64 .rax = 0#64 ∧ rb9a.readReg64 .rdx = BitVec.ofNat 64 n := by
        rw [readCallConvRets_sysv6Ret2] at hRet9a
        simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hRet9a
        exact hRet9a
      refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt (pl.atomAddr defaultReadAtom.id) slice ∗ _)) ?_
      have h9a := step_mov_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x9a)
        (bs := [0x49#8, 0x89#8, 0xd6#8]) (dst := .r14) (src := .rdx) (rb := rb9a)
        (hNoExt' 0x9a (by decide)) (by decide) (by decide) (by decide)
      refine step_bind_c (dre_code hReal 0x9a 3 [0x49#8, 0x89#8, 0xd6#8] (by decide) (by decide) (by decide)) h9a (by sep_perm) ?_
      rw [bv64_add_ofNat]
      have h9d := step_cmp_reg64_imm (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0x9d)
        (imm := 1#64) (bs := [0x48#8, 0x83#8, 0xf8#8, 0x01#8]) (r := .rax)
        (rb := rb9a.writeReg64 .r14 (rb9a.readReg64 .rdx))
        (hNoExt' 0x9d (by decide)) (by decide) (by decide) (by decide)
      refine step_bind_c (dre_code hReal 0x9d 4 [0x48#8, 0x83#8, 0xf8#8, 0x01#8] (by decide) (by decide) (by decide)) h9d (by sep_perm) ?_
      rw [bv64_add_ofNat]
      have hcca1 : evalCond .e (computeSub .Q64 ((rb9a.writeReg64 .r14 (rb9a.readReg64 .rdx)).readReg64 .rax)
          1#64 false (rb9a.writeReg64 .r14 (rb9a.readReg64 .rdx)).rflags.df).2 = false := by
        rw [evalCond, computeSub_Q64_zf_false, readReg64_writeReg64_of_ne _ (by decide), hRetPair.1]; decide
      have ha1 := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xa1)
        (disp := 0x1c6#64) (bs := [0x0f#8, 0x84#8, 0xc6#8, 0x01#8, 0x00#8, 0x00#8]) (cc := .e) (taken := false)
        (rb := (rb9a.writeReg64 .r14 (rb9a.readReg64 .rdx)).setRFlags
          (computeSub .Q64 ((rb9a.writeReg64 .r14 (rb9a.readReg64 .rdx)).readReg64 .rax)
            1#64 false (rb9a.writeReg64 .r14 (rb9a.readReg64 .rdx)).rflags.df).2)
        (hNoExt' 0xa1 (by decide)) (by decide) (by decide) (by decide) hcca1
      simp only [Bool.false_eq_true, ↓reduceIte] at ha1
      refine step_bind_c (dre_code hReal 0xa1 6 [0x0f#8, 0x84#8, 0xc6#8, 0x01#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide)) ha1 (by sep_perm) ?_
      rw [bv64_add_ofNat]
      refine reaches_abstract_rb fun rba7 hrba7 => ?_
      have ha7 := step_test_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xa7)
        (bs := [0x4d#8, 0x85#8, 0xf6#8]) (r1 := .r14) (r2 := .r14) (rb := rba7)
        (hNoExt' 0xa7 (by decide)) (by decide) (by decide) (by decide)
      refine step_bind_exists_pure_c (dre_code hReal 0xa7 3 [0x4d#8, 0x85#8, 0xf6#8] (by decide) (by decide) (by decide))
        ha7 (by sep_perm) fun rbaa hrbaa => ?_
      rw [bv64_add_ofNat]
      have hNne0 : BitVec.ofNat 64 n ≠ 0#64 := fun h => by
        have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNlt64, show (0#64 : BitVec 64).toNat = 0 from rfl] at ht; omega
      have hccaa : evalCond .e rbaa.rflags = false := by
        rw [evalCond, ← rflags_zf_of_agree_af hrbaa, rflags_setRFlags, hrba7, readReg64_setRFlags,
          readReg64_writeReg64_self, hRetPair.2, computeLogicFlags_zf, BitVec.and_self, opSizeMask, bv64_and_mask64_st]
        exact beq_false_of_ne hNne0
      have haa := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xaa)
        (disp := 0x1df#64) (bs := [0x0f#8, 0x84#8, 0xdf#8, 0x01#8, 0x00#8, 0x00#8]) (cc := .e) (taken := false)
        (rb := rbaa) (hNoExt' 0xaa (by decide)) (by decide) (by decide) (by decide) hccaa
      simp only [Bool.false_eq_true, ↓reduceIte] at haa
      refine step_bind_c (dre_code hReal 0xaa 6 [0x0f#8, 0x84#8, 0xdf#8, 0x01#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide)) haa (by sep_perm) ?_
      rw [bv64_add_ofNat]
      -- 0xb0: mov rsi, [r12]; 0xb4: mov r13, [r12+0x10]; 0xb9: mov r14, [rbp-0x40]; 0xbd: jmp 0xc2
      have hR12aa : rbaa.readReg64 .r12 = vecPtr := by
        rw [← readReg64_of_agree0 hrbaa, readReg64_setRFlags, hrba7, readReg64_setRFlags,
          readReg64_writeReg64_of_ne _ (by decide), hR129a]
      have hRbpaa : rbaa.readReg64 .rbp = rsp0 - 8#64 := by
        rw [← readReg64_of_agree0 hrbaa, readReg64_setRFlags, hrba7, readReg64_setRFlags,
          readReg64_writeReg64_of_ne _ (by decide), hRbp9a]
      have hb0 := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xb0)
        (disp := 0#64) (bs := [0x49#8, 0x8b#8, 0x34#8, 0x24#8]) (dst := .rsi) (base := .r12)
        (rb := rbaa) (q := .full) (v := BitVec.ofNat 64 newCap)
        (hNoExt' 0xb0 (by decide)) (by decide) (by decide) (by decide)
      dsimp only [List.length] at hb0; rw [hR12aa, BitVec.add_zero] at hb0
      refine step_bind_c (dre_code hReal 0xb0 4 [0x49#8, 0x8b#8, 0x34#8, 0x24#8] (by decide) (by decide) (by decide)) hb0 (by sep_perm) ?_
      rw [bv64_add_ofNat]
      have hb4 := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xb4)
        (disp := 0x10#64) (bs := [0x4d#8, 0x8b#8, 0x6c#8, 0x24#8, 0x10#8]) (dst := .r13) (base := .r12)
        (rb := rbaa.writeReg64 .rsi (BitVec.ofNat 64 newCap)) (q := .full) (v := BitVec.ofNat 64 (bsInit.length + n))
        (hNoExt' 0xb4 (by decide)) (by decide) (by decide) (by decide)
      dsimp only [List.length] at hb4
      rw [readReg64_writeReg64_of_ne _ (by decide), hR12aa] at hb4
      refine step_bind_c (dre_code hReal 0xb4 5 [0x4d#8, 0x8b#8, 0x6c#8, 0x24#8, 0x10#8] (by decide) (by decide) (by decide)) hb4 (by sep_perm) ?_
      rw [bv64_add_ofNat]
      have hb9 := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xb9)
        (disp := -0x40#64) (bs := [0x4c#8, 0x8b#8, 0x75#8, 0xc0#8]) (dst := .r14) (base := .rbp)
        (rb := (rbaa.writeReg64 .rsi (BitVec.ofNat 64 newCap)).writeReg64 .r13 (BitVec.ofNat 64 (bsInit.length + n)))
        (q := .full) (v := BitVec.ofNat 64 initCap)
        (hNoExt' 0xb9 (by decide)) (by decide) (by decide) (by decide)
      dsimp only [List.length] at hb9
      rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
        hRbpaa, bv64_sub_add_sub rsp0 8#64 (-0x40#64) 72#64 rfl] at hb9
      refine step_bind_c (dre_code hReal 0xb9 4 [0x4c#8, 0x8b#8, 0x75#8, 0xc0#8] (by decide) (by decide) (by decide)) hb9 (by sep_perm) ?_
      rw [bv64_add_ofNat]
      refine reaches_abstract_rb_pair fun rbbd hrbbd => ?_
      have hbd := step_jmp_rel (cfg := runCfg) (pc := pl.atomAddr defaultReadAtom.id + BitVec.ofNat 64 0xbd)
        (disp := 3#64) (bs := [0xeb#8, 0x03#8]) (rb := rbbd)
        (hNoExt' 0xbd (by decide)) (by decide) (by decide) (by decide)
      refine step_bind_c (dre_code hReal 0xbd 2 [0xeb#8, 0x03#8] (by decide) (by decide) (by decide)) hbd (by sep_perm) ?_
      dsimp only [List.length]
      rw [bv64_add_add_const (pl.atomAddr defaultReadAtom.id) (BitVec.ofNat 64 0xbd) (BitVec.ofNat 64 2)
        3#64 (BitVec.ofNat 64 0xc2) rfl]
      have hc2 := dre_preheader_c2 (retAddr := retAddr) (bufPtr := newPtr) (acc := bsInit ++ (b :: rem').take n)
        (rem := (b :: rem').drop n) (rb := rbbd)
        stream hReal hNoExt hReadDef hReadGot hStack hCapLe64 hAlign136 hRsp136Ge8
        hTotBound (by rw [List.append_assoc, List.take_append_drop]) (by rw [hNewLen]; omega)
        (by rw [hNewLen]; exact hNewLe)
        hNewLt hInitCapLt hRsp0 hDf0
        (by rw [hrbbd, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
          readReg64_writeReg64_of_ne _ (by decide), ← readReg64_of_agree0 hrbaa, readReg64_setRFlags,
          hrba7, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hRsp9a])
        (by rw [hrbbd, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
          readReg64_writeReg64_of_ne _ (by decide), hRbpaa])
        (by rw [hrbbd, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
          readReg64_writeReg64_self])
        (by rw [hrbbd, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
          readReg64_writeReg64_of_ne _ (by decide), hR12aa])
        (by rw [hrbbd, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self, hNewLen])
        (by rw [hrbbd, readReg64_writeReg64_self])
        (by rw [hrbbd, rflags_writeReg64, rflags_writeReg64, rflags_writeReg64,
          ← rflags_df_of_agree_af hrbaa, rflags_setRFlags, computeLogicFlags_df,
          hrba7, rflags_setRFlags, rflags_df_computeSub, rflags_writeReg64]; exact hDf9a)
      exact X86.Reaches.mono_pre (by unfold dreVecState; rw [hNewLen]; sep_perm) hc2

end VerifiedLibraries.RustStdX86
