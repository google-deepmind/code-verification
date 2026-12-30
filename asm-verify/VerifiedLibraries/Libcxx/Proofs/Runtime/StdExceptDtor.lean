/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms
public import VerifiedLibraries.Libcxx.Proofs.Containers.StdExceptAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StdExcept
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StdExceptEhAtoms

import ProofLib.Arm64.ABI.DeriveFnSpecs
import ProofLib.Arm64.V5
import ProofLib.Core.BV.Solve
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.SymExec.Stepper
import VerifiedLibraries.Libcxx.Generated.RuntimeErrorDtorDecomp
import VerifiedLibraries.Libcxx.Generated.RuntimeErrorDtorEhDecomp

/-!
# LLVM `libc++` `std::runtime_error::~runtime_error()` Proofs (`VerifiedLibraries.Libcxx.Proofs.Runtime.StdExceptDtor`)

Placement-generic proofs for both execution paths of `std::runtime_error::~runtime_error()`
(`_ZNSt13runtime_errorD2Ev` / `_ZNSt13runtime_errorD1Ev`, `84` B, `21` insns, shrink-wrapped
prologue at `+0x28`) across both `-fno-exceptions` (`std_range_error_range_errorAtom`) and
`-fexceptions` (`runtimeErrorDtorEhCanonAtom` via `isRuntimeErrorDtorEhAtom`):

1. **Shared-owner refcount decrement path** (`runtimeErrorDtorDecSpec`, `0 < rc.toNat ∧ rc.toNat < 2 ^ 31`,
   `stackNeed := 0`): installs `_ZTVSt13runtime_error + 16` into `[objPtr]`, decrements
   `[msgPtr - 8]` by `1#32` without allocating a stack frame, and tail-calls `_ZNSt9exceptionD2Ev`.
2. **Last-owner deallocation path** (`runtimeErrorDtorFreeSpec`, `rc = 0#32`,
   `stackNeed := delStack + 32`, ProofLib V5 Tier 0 `MidProg`): installs `_ZTVSt13runtime_error + 16`
   into `[objPtr]`, decrements `[msgPtr - 8]`, allocates the 32-byte shrink-wrapped frame, frees
   `msgPtr - 24#64` via parametric `_ZdlPv`, restores the frame, and tail-calls `_ZNSt9exceptionD2Ev`.

Both paths are parameterized over `AbiCallOk` for `_ZNSt9exceptionD2Ev` (`exceptionDtorSpec`),
and the deallocation path is parameterized over `AbiCallOk` for `_ZdlPv` (`runtimeErrorDeleteSpec`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Generated.RuntimeErrorDtorDecomp
open VerifiedLibraries.Libcxx.Generated.RuntimeErrorDtorEhDecomp

/-! ## 1. Public Specifications -/

public section

/-- V2 `CallSpec` for `std::runtime_error::~runtime_error()` (`D1`/`D2`) on the non-freeing
    shared-owner path (`0 < rc.toNat ∧ rc.toNat < 2 ^ 31`, `stackNeed := 0`). Installs the
    `std::runtime_error` vtable pointer at `[objPtr]` and decrements the `__libcpp_refstring`
    refcount by `1#32` without touching the heap. -/
@[expose] def runtimeErrorDtorDecSpec (pl : LinkPlacement)
    (block : BitVec 64 → Nat → SepProp)
    (msgPtr : BitVec 64) (rc : BitVec 32) (bs : List (BitVec 8)) : CallSpec :=
  .fn1_void (stackNeed := 0)
    (pre := fun objPtr =>
      ⌜0 < rc.toNat ∧ rc.toNat < 2 ^ 31⌝ ∗
      (∃ₛ vptr : BitVec 64, ptsToU64 objPtr .full vptr) ∗
      ptsToU64 (objPtr + 8#64) .full msgPtr ∗
      LibcppRefstringAt block msgPtr rc bs)
    (post := fun objPtr =>
      RuntimeErrorAt pl objPtr msgPtr ∗
      LibcppRefstringAt block msgPtr (rc - 1#32) bs)

/-- Parametric V2 `CallSpec` for `operator delete(void*)` (`_ZdlPv`) freeing a non-null heap
    block `(ptr, len)` with stack requirement `delStack`. -/
@[expose] def runtimeErrorDeleteSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (len delStack : Nat) : CallSpec :=
  .fn1_void (stackNeed := delStack)
    (pre := fun arg0 =>
      ⌜arg0 = ptr ∧ ptr ≠ 0#64⌝ ∗
      ptsToUninit ptr len ∗
      block ptr len ∗
      heapPre)
    (post := fun _ => heapPost)

/-- V2 `CallSpec` for `std::runtime_error::~runtime_error()` (`D1`/`D2`) on the last-owner
    deallocation path (`rc = 0#32`, `stackNeed := delStack + 32`). Installs the
    `std::runtime_error` vtable pointer at `[objPtr]`, frees `msgPtr - 24#64` via `_ZdlPv`, and
    returns `RuntimeErrorAt pl objPtr msgPtr ∗ heapPost`. -/
@[expose] def runtimeErrorDtorFreeSpec (pl : LinkPlacement)
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (delStack : Nat) (msgPtr : BitVec 64) (bs : List (BitVec 8)) : CallSpec :=
  .fn1_void (stackNeed := delStack + 32)
    (pre := fun objPtr =>
      (∃ₛ vptr : BitVec 64, ptsToU64 objPtr .full vptr) ∗
      ptsToU64 (objPtr + 8#64) .full msgPtr ∗
      LibcppRefstringAt block msgPtr 0#32 bs ∗
      heapPre)
    (post := fun objPtr =>
      RuntimeErrorAt pl objPtr msgPtr ∗
      heapPost)

end -- public section

/-! ## 2. Internal Helpers -/

private theorem ptsToU64_uninit (a v : BitVec 64) :
    ptsToU64 a .full v ⊢ |==> ptsToUninit a 8 := by
  unfold ptsToU64
  simpa [Arm64.leBytes64] using ptsTo_uninit_of_full a (Arm64.leBytes64 v)

private theorem ptsToU32_uninit (a : BitVec 64) (v : BitVec 32) :
    ptsToU32 a .full v ⊢ |==> ptsToUninit a 4 := by
  unfold ptsToU32
  simpa [Arm64.leBytes32] using ptsTo_uninit_of_full a (Arm64.leBytes32 v)

private theorem bupd_sep_r {P Q R : SepProp} (h : P ⊢ |==> Q) :
    (P ∗ R) ⊢ |==> (Q ∗ R) :=
  Entails.trans (sepConj_mono h (bupd_intro R)) (bupd_sepConj Q R)

private theorem libcppRefstring_to_uninit (block : BitVec 64 → Nat → SepProp)
    (msgPtr : BitVec 64) (rc : BitVec 32) (bs : List (BitVec 8)) :
    LibcppRefstringAt block msgPtr rc bs ⊢
      |==> (⌜msgPtr - 24#64 ≠ 0#64⌝ ∗
            ptsToUninit (msgPtr - 24#64) (bs.length + 25) ∗
            block (msgPtr - 24#64) (bs.length + 25)) := by
  unfold LibcppRefstringAt
  refine pure_sepConj_elim_left fun ⟨hne, _, _, _, hva64⟩ => ?_
  have hraw24 : (msgPtr - 24#64) + BitVec.ofNat 64 24 = msgPtr := by bv_omega
  have hlenEq : 24 + (bs.length + 1) = bs.length + 25 := by omega
  have h5 : ptsTo msgPtr .full (bs ++ [0#8]) ⊢
      |==> ptsToUninit (msgPtr - 24#64 + BitVec.ofNat 64 24) (bs.length + 1) := by
    rw [hraw24]
    simpa [List.length_append] using ptsTo_uninit_of_full msgPtr (bs ++ [0#8])
  have h16 : (ptsToU64 (msgPtr - 24#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (msgPtr - 24#64 + 8#64) .full (BitVec.ofNat 64 bs.length)) ⊢
      |==> ptsToUninit (msgPtr - 24#64) 16 := by
    refine Entails.trans (sepConj_mono (ptsToU64_uninit _ _) (ptsToU64_uninit _ _)) ?_
    refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
    rw [← ptsToUninit_add (by omega)]
    exact Entails.refl _
  have h20 : (ptsToUninit (msgPtr - 24#64) 16 ∗
      ptsToU32 (msgPtr - 24#64 + 16#64) .full rc) ⊢
      |==> ptsToUninit (msgPtr - 24#64) 20 := by
    refine Entails.trans (sepConj_mono (bupd_intro _) (ptsToU32_uninit _ _)) ?_
    refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
    rw [← ptsToUninit_add (by omega)]
    exact Entails.refl _
  have h24 : (ptsToUninit (msgPtr - 24#64) 20 ∗
      ptsToUninit (msgPtr - 24#64 + 20#64) 4) ⊢
      ptsToUninit (msgPtr - 24#64) 24 := by
    rw [← ptsToUninit_add (by omega)]
    exact Entails.refl _
  have hAll : (ptsToUninit (msgPtr - 24#64) 24 ∗
      ptsTo msgPtr .full (bs ++ [0#8])) ⊢
      |==> ptsToUninit (msgPtr - 24#64) (bs.length + 25) := by
    refine Entails.trans (sepConj_mono (bupd_intro _) h5) ?_
    refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
    rw [← hlenEq, ← ptsToUninit_add (by omega)]
    exact Entails.refl _
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 (msgPtr - 24#64) .full (BitVec.ofNat 64 bs.length) ∗
     ptsToU64 (msgPtr - 24#64 + 8#64) .full (BitVec.ofNat 64 bs.length)) ∗
    (ptsToU32 (msgPtr - 24#64 + 16#64) .full rc ∗
     ptsToUninit (msgPtr - 24#64 + 20#64) 4 ∗
     ptsTo msgPtr .full (bs ++ [0#8]) ∗
     block (msgPtr - 24#64) (bs.length + 25))) ?_
  refine Entails.trans (bupd_sep_r h16) (bupd_bind ?_)
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToUninit (msgPtr - 24#64) 16 ∗ ptsToU32 (msgPtr - 24#64 + 16#64) .full rc) ∗
    (ptsToUninit (msgPtr - 24#64 + 20#64) 4 ∗
     ptsTo msgPtr .full (bs ++ [0#8]) ∗
     block (msgPtr - 24#64) (bs.length + 25))) ?_
  refine Entails.trans (bupd_sep_r h20) (bupd_bind ?_)
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToUninit (msgPtr - 24#64) 20 ∗ ptsToUninit (msgPtr - 24#64 + 20#64) 4) ∗
    (ptsTo msgPtr .full (bs ++ [0#8]) ∗ block (msgPtr - 24#64) (bs.length + 25))) ?_
  refine Entails.trans (sepConj_mono_left _ h24) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToUninit (msgPtr - 24#64) 24 ∗ ptsTo msgPtr .full (bs ++ [0#8])) ∗
    block (msgPtr - 24#64) (bs.length + 25)) ?_
  refine Entails.trans (bupd_sep_r hAll) (bupd_mono ?_)
  exact pure_sepConj_intro_left hne (Entails.refl _)

private theorem dtorFree_reclaim_for_delete
    {pl : LinkPlacement} {heapPre : SepProp} {block : BitVec 64 → Nat → SepProp}
    {delStack : Nat} {objPtr msgPtr : BitVec 64} {bs : List (BitVec 8)}
    (hGuard : msgPtr - 24#64 ≠ 0#64 ∧ (msgPtr - 24#64).toNat % 16 = 0 ∧ 0#8 ∉ bs ∧
      (msgPtr - 24#64).toNat + (bs.length + 25) ≤ USER_VA_LIMIT ∧
      (msgPtr - 24#64).toNat + (bs.length + 25) ≤ 2 ^ 64) :
    (ptsToU64 objPtr .full (pl.symAddr "_ZTVSt13runtime_error" + 16#64) ∗
     ptsToU64 (objPtr + 8#64) .full msgPtr ∗
     ptsToU64 (msgPtr - 24#64) .full (BitVec.ofNat 64 bs.length) ∗
     ptsToU64 (msgPtr - 24#64 + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
     ptsToU32 (msgPtr + 0xfffffffffffffff8#64) .full (0#32 - 1#32) ∗
     ptsToUninit (msgPtr - 24#64 + 20#64) 4 ∗
     ptsTo msgPtr .full (bs ++ [0#8]) ∗
     block (msgPtr - 24#64) (bs.length + 25) ∗
     heapPre) ⊢
    |==> ((runtimeErrorDeleteSpec heapPre heapPre block (msgPtr - 24#64) (bs.length + 25) delStack).pre
            (List.map AbiVal.gpr [msgPtr - 24#64]) ∗
          RuntimeErrorAt pl objPtr msgPtr) := by
  have hReclaim := libcppRefstring_to_uninit block msgPtr (0#32 - 1#32) bs
  have hPack :
      (ptsToU64 objPtr .full (pl.symAddr "_ZTVSt13runtime_error" + 16#64) ∗
       ptsToU64 (objPtr + 8#64) .full msgPtr ∗
       ptsToU64 (msgPtr - 24#64) .full (BitVec.ofNat 64 bs.length) ∗
       ptsToU64 (msgPtr - 24#64 + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
       ptsToU32 (msgPtr + 0xfffffffffffffff8#64) .full (0#32 - 1#32) ∗
       ptsToUninit (msgPtr - 24#64 + 20#64) 4 ∗
       ptsTo msgPtr .full (bs ++ [0#8]) ∗
       block (msgPtr - 24#64) (bs.length + 25) ∗
       heapPre) ⊢
      (LibcppRefstringAt block msgPtr (0#32 - 1#32) bs ∗
       (heapPre ∗ RuntimeErrorAt pl objPtr msgPtr)) := by
    unfold LibcppRefstringAt RuntimeErrorAt
    rw [libcppRefstring_rc_addr msgPtr]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hGuard (Entails.refl _)))
    sep_perm
  refine Entails.trans hPack (Entails.trans (bupd_sep_r hReclaim) (bupd_mono ?_))
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hne => ?_
  dsimp only [runtimeErrorDeleteSpec, CallSpec.fn1_void, CallSpec.a64,
    CallSpec.listGetD, AbiVal.as64, List.map]
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hne⟩ (Entails.refl _)))
  sep_perm

private theorem runtimeErrorDtorEh_pull_atomAddr (pl : LinkPlacement) (atomId : AtomId) :
    (pullPlacement0 pl (stdExceptEhIdMap1 canonRuntimeErrorDtorEhId atomId) id).atomAddr
      runtimeErrorDtorEhCanonAtom.id = pl.atomAddr atomId := by
  simp [pullPlacement0, stdExceptEhIdMap1, runtimeErrorDtorEhCanonAtom, canonRuntimeErrorDtorEhId]

private theorem sle_zero_false_of_pos_lt {rc : BitVec 32}
    (hpos : 0 < rc.toNat) (hlt : rc.toNat < 2 ^ 31) :
    rc.sle (BitVec.truncate 32 0#64) = false := by
  change BitVec.sle rc 0#32 = false
  simp only [BitVec.sle, BitVec.toInt, decide_eq_false_iff_not, BitVec.toNat_ofNat]
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  omega

/-! ## 3. Shared-Owner Refcount-Decrement Path (`stackNeed := 0`) -/

private theorem runtimeErrorDtorDec_exc_target_ok
    {onExit : ProcessOutcome → Prop} {atom : CodeAtom} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hmem : ({ offset := 0x24, kind := .jump26,
               target := .sym "_ZNSt9exceptionD2Ev" false, addend := 0 } : RelocSite) ∈ atom.relocs)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hexc : AbiCallOk onExit (pl.symAddr "_ZNSt9exceptionD2Ev") ctx exceptionDtorSpec.toAbiSpec) :
    AbiCallOk onExit (pl.callTarget atom.id 0x24 (.sym "_ZNSt9exceptionD2Ev" false)) ctx
      exceptionDtorSpec.toAbiSpec := by
  have hFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZNSt9exceptionD2Ev") exceptionDtorSpec :=
    fnSpecAt_of_abiCallOk hexc
  have hTarget : ctx ⊢ FnSpecAt onExit
      (pl.callTargetAddend atom.id 0x24 (.sym "_ZNSt9exceptionD2Ev" false) 0)
      exceptionDtorSpec := by
    have hRes : pl.resolveTarget (.sym "_ZNSt9exceptionD2Ev" false) 0 =
        pl.symAddr "_ZNSt9exceptionD2Ev" := by
      simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
    refine Entails.trans (by rw [pers_dup ctx]; exact sepConj_mono hven hFn) ?_
    rw [← hRes]
    exact atomVeneersLoaded_callTargetAddend hmem (Or.inr rfl)
  have hEq : pl.callTargetAddend atom.id 0x24 (.sym "_ZNSt9exceptionD2Ev" false) 0 =
      pl.callTarget atom.id 0x24 (.sym "_ZNSt9exceptionD2Ev" false) := by
    simp [LinkPlacement.callTargetAddend, LinkPlacement.callTarget,
      LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  rw [hEq] at hTarget
  exact abiCallOk_of_fnSpecAt hTarget

private theorem runtimeErrorDtorDec_tail_close
    {onExit : ProcessOutcome → Prop} {atom : CodeAtom} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {rb0 rb1 : MachineRegs} {stackCap : Nat} {Pmem R : SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : relocSiteAt atom.relocs 0x24 =
      some { offset := 0x24, kind := .jump26,
             target := .sym "_ZNSt9exceptionD2Ev" false, addend := 0 })
    (hw24 : (word32OfBytesLE atom.bytes 0x24) &&& 0xfc000000#32 = 0x14000000#32)
    (halign : Nat.max atom.align 4 % 4 = 0)
    (hsp1 : rb1.sp = rb0.sp) (hx30 : rb1.x30 = rb0.x30)
    (hcs : CalleeSavedPreservedFor .sysv rb0 rb1)
    (hsp : rb0.sp.toNat % 16 = 0)
    (hcap : 0 ≤ stackCap)
    (hExcTarget : AbiCallOk onExit
      (pl.callTarget atom.id 0x24 (.sym "_ZNSt9exceptionD2Ev" false)) ctx
      exceptionDtorSpec.toAbiSpec)
    (hMem : Pmem ⊢ StackBelow rb0.sp stackCap ∗ R) :
    Reaches onExit (pl.atomAddr atom.id + 36#64)
      (ctx ∗ regsOwn rb1 ∗ Pmem)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp stackCap ∗ R) := by
  let framedSpec : AbiSpec :=
    { stackNeed := 0
      pre := fun _ => R
      post := fun _ _ => R }
  have hFramed : AbiCallOk onExit
      (pl.callTarget atom.id 0x24 (.sym "_ZNSt9exceptionD2Ev" false)) ctx framedSpec := by
    refine AbiCallOk.conseq (spec := exceptionDtorSpec.toAbiSpec.frame R)
      (Nat.le_refl 0)
      (fun _ => by dsimp only [framedSpec, AbiSpec.frame, exceptionDtorSpec, CallSpec.toAbiSpec, CallSpec.fn1_void]; sep_perm)
      (fun _ _ => by dsimp only [framedSpec, AbiSpec.frame, exceptionDtorSpec, CallSpec.toAbiSpec, CallSpec.fn1_void]; sep_perm)
      (AbiCallOk.frame R hExcTarget)
  have hStep := step_atom_tail_jump26 (off := 0x24) (rb := rb1) (cap := stackCap)
    (spec := framedSpec) (flavor := .sysv)
    hcode hrel rfl rfl rfl hw24 halign (by rw [hsp1]; exact hsp) hcap hFramed
  refine Reaches.conseq
    (sepConj_mono_right ctx (sepConj_mono_right _ (by rw [hsp1]; exact hMem)))
    (fun pc' => ?_) hStep
  rw [hx30, hsp1]
  refine sepConj_mono_right _ (sepExists_elim fun rb' => ?_)
  refine pure_sepConj_elim_left fun hcs' => ?_
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact pure_sepConj_intro_left (CalleeSavedPreservedFor.trans hcs hcs') (Entails.refl _)

private theorem runtimeErrorDtorDec_ehCanon_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded runtimeErrorDtorEhCanonAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded runtimeErrorDtorEhCanonAtom pl)
    (hexc : AbiCallOk onExit (pl.symAddr "_ZNSt9exceptionD2Ev") ctx exceptionDtorSpec.toAbiSpec)
    (block : BitVec 64 → Nat → SepProp)
    (msgPtr : BitVec 64) (rc : BitVec 32) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr runtimeErrorDtorEhCanonAtom.id) ctx
      (runtimeErrorDtorDecSpec pl block msgPtr rc bs).toAbiSpec := by
  have hExcTarget := runtimeErrorDtorDec_exc_target_ok
    (atom := runtimeErrorDtorEhCanonAtom) (by decide) hven hexc
  rw [AbiCallOk.def_iff]
  intro rb0 stackCap hsp hcap
  dsimp only [runtimeErrorDtorDecSpec, CallSpec.toAbiSpec, CallSpec.fn1_void, CallSpec.a64,
    CallSpec.listGetD, AbiVal.as64, CallSig.c, CallSig.readArgs, RegLoc.gprs, RegLoc.read, List.map]
  refine Reaches.mono_pre (P' := ⌜0 < rc.toNat ∧ rc.toNat < 2 ^ 31⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackCap ∗
        (∃ₛ vptr : BitVec 64, ptsToU64 rb0.x0 .full vptr) ∗
        ptsToU64 (rb0.x0 + 8#64) .full msgPtr ∗
        LibcppRefstringAt block msgPtr rc bs))
    (by sep_perm) (Reaches.pure_left fun ⟨hpos, hlt⟩ => ?_)
  refine Reaches.mono_pre (P' := ∃ₛ vptr : BitVec 64,
      ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackCap ∗
        ptsToU64 rb0.x0 .full vptr ∗
        ptsToU64 (rb0.x0 + 8#64) .full msgPtr ∗
        LibcppRefstringAt block msgPtr rc bs)
    (by
      refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ vptr : BitVec 64, ptsToU64 rb0.x0 .full vptr) ∗ _) ?_
      rw [sepExists_sepConj_left]
      exact sepExists_mono fun vptr => by sep_perm)
    (Reaches.exists_left fun vptr => ?_)
  unfold LibcppRefstringAt
  rw [libcppRefstring_rc_addr msgPtr]
  sym_steps 8
  sym_branch
  · rw [sle_zero_false_of_pos_lt hpos hlt] at hbr
    cases hbr
  · refine runtimeErrorDtorDec_tail_close (rb0 := rb0)
      hcode (by decide) (by decide) (by decide) rfl rfl
      (by simp [CalleeSavedPreservedFor]; repeat constructor)
      hsp (Nat.zero_le stackCap) hExcTarget ?_
    unfold RuntimeErrorAt
    have hOne : BitVec.truncate 32 1#64 = 1#32 := rfl
    rw [hOne]
    have hAdrp : pl.resolveTarget (.sym "_ZTVSt13runtime_error" false) 16 =
        pl.symAddr "_ZTVSt13runtime_error" + 16#64 := by
      simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
    rw [hAdrp]
    sep_perm

/-! ## 4. Last-Owner Deallocation Path (`stackNeed := delStack + 32`, ProofLib V5 Tier 0) -/

private def dtorSymAddr (pl : LinkPlacement) (entryAddr : BitVec 64) : SymId → BitVec 64
  | 0 => pl.symAddr "_ZTVSt13runtime_error" + 16#64
  | 1 => pl.symAddr "_ZNSt9exceptionD2Ev"
  | 2 => pl.symAddr "_ZdlPv"
  | _ => entryAddr

private def dtorStackOf (delStack : Nat) : SymId → Nat
  | 1 => 0
  | 2 => delStack
  | _ => delStack + 32

private def dtorFreeProg : MidProg :=
  MidProg.add MidProg.empty 3 { fn := runtimeErrorDtor_l2, cc := 0 }

private def dtorFreeEhProg : MidProg :=
  MidProg.add MidProg.empty 3 { fn := runtimeErrorDtorEh_l2, cc := 0 }

private theorem runtimeErrorDtorFree_ehCanon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heapPre heapPost : SepProp} {block : BitVec 64 → Nat → SepProp}
    {delStack : Nat} {msgPtr : BitVec 64} {bs : List (BitVec 8)}
    (hcode : ctx ⊢ CodeAtomLoaded runtimeErrorDtorEhCanonAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded runtimeErrorDtorEhCanonAtom pl)
    (hexc : AbiCallOk onExit (pl.symAddr "_ZNSt9exceptionD2Ev") ctx exceptionDtorSpec.toAbiSpec)
    (hdel : AbiCallOk onExit (pl.symAddr "_ZdlPv") ctx
      (runtimeErrorDeleteSpec heapPre heapPost block (msgPtr - 24#64) (bs.length + 25) delStack).toAbiSpec) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr runtimeErrorDtorEhCanonAtom.id)
      (runtimeErrorDtorFreeSpec pl heapPre heapPost block delStack msgPtr bs) := by
  have hLookup0 : runtimeErrorDtorEh_ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false) := by decide
  have hLookup1 : runtimeErrorDtorEh_ccTable.lookup 1 = some (aapcs64CallConv 1 0 0 0 false) := by decide
  have hCcEq : runtimeErrorDtorEh_cc = aapcs64CallConv 1 0 0 0 false := by decide
  let delCs := runtimeErrorDeleteSpec heapPre heapPost block (msgPtr - 24#64) (bs.length + 25) delStack
  let excV4 := V4CallSpec.ofCallSpecExact 1 1 0 exceptionDtorSpec
  let delV4 := V4CallSpec.ofCallSpecExact 1 1 0 delCs
  let symFn := dtorSymAddr pl (pl.atomAddr runtimeErrorDtorEhCanonAtom.id)
  let ext : Arm64EnvCtx :=
    ProofLib.Arm64.V5.Arm64EnvCtx.withCall
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall
        (Arm64EnvCtx.empty symFn runtimeErrorDtorEh_ccTable) 1 1 excV4)
      2 1 delV4
  let stackOf := dtorStackOf delStack
  have hExcFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZNSt9exceptionD2Ev") exceptionDtorSpec :=
    fnSpecAt_of_abiCallOk hexc
  have hDelFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPv") delCs :=
    fnSpecAt_of_abiCallOk hdel
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_callSpec
      (arm64ExtSound_withCall_callSpec
        (arm64ExtSound_empty symFn runtimeErrorDtorEh_ccTable stackOf)
        hLookup1 rfl (Nat.le_refl 0) hExcFn)
      hLookup1 rfl (Nat.le_refl delStack) hDelFn
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 3) ctx envCtx
        (aapcs64CallConv 1 0 0 0 false) (stackOf 3) .sysv runtimeErrorDtorEh_l2 := by
    intro envCtx hSymAddr _ _ hEnvCalls
    have hLo := runtimeErrorDtorEh_lowerSoundWith onExit pl ctx envCtx delStack
      (fun d => stackOf d.sym) hcode hven
      (fun d hd => by
        simp only [runtimeErrorDtorEh_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact Nat.zero_le delStack
        · exact Nat.le_refl delStack)
      (fun desc calleeCc sig spec hMem hLk hSig hCall => by
        simp only [runtimeErrorDtorEh_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl
        · refine ⟨rfl, ?_⟩
          have hSpec := hEnvCalls 1 1 calleeCc sig spec hLk hSig hCall
          simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
            BitVec.add_zero, ext, ProofLib.Arm64.V4.Arm64EnvCtx.withCall, Arm64EnvCtx.empty,
            symFn, dtorSymAddr] using hSpec
        · refine ⟨rfl, ?_⟩
          have hSpec := hEnvCalls 2 1 calleeCc sig spec hLk hSig hCall
          simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
            BitVec.add_zero, ext, ProofLib.Arm64.V4.Arm64EnvCtx.withCall, Arm64EnvCtx.empty,
            symFn, dtorSymAddr] using hSpec)
      (fun desc hMem => by
        simp only [runtimeErrorDtorEh_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        subst hMem
        rw [hSymAddr]
        rfl)
    have hSnEq : runtimeErrorDtorEh_hints.frameSize + delStack = stackOf 3 := by
      change 32 + delStack = delStack + 32; omega
    simpa [ext, ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symFn, dtorSymAddr,
      hCcEq, hSnEq] using hLo.forget
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (ext := ext) (stackOf := stackOf)
    (sym := 3) (ccId := 0) (nArgs := 1) (nRets := 0) (sn := delStack + 32)
    (fn := runtimeErrorDtorEh_l2)
    (spec := runtimeErrorDtorFreeSpec pl heapPre heapPost block delStack msgPtr bs)
    hExt hLookup0 rfl (Nat.le_refl _) hLower ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, runtimeErrorDtorFreeSpec, CallSpec.fn1_void]
  refine matchGprList_elim1 (Q := fun a =>
    wpProgCall arm64V4Arch .erased dtorFreeEhProg ext { tlsBase := 0#64 }
      (fun o _ => onExit o) 3 0 a
      (fun rets => matchGprList 1 a fun xs => matchGprList 0 rets fun _ =>
        RuntimeErrorAt pl (CallSpec.a64 (xs.map AbiVal.gpr) 0) msgPtr ∗ heapPost))
    fun objPtr => ?_
  dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, matchGprList]
  refine Entails.trans (by rw [sepExists_sepConj_left]; exact Entails.refl _)
    (sepExists_elim fun vptr => ?_)
  unfold LibcppRefstringAt
  rw [libcppRefstring_rc_addr msgPtr]
  refine Entails.trans
    (by sep_perm : _ ⊢
      ⌜msgPtr - 24#64 ≠ 0#64 ∧ (msgPtr - 24#64).toNat % 16 = 0 ∧ 0#8 ∉ bs ∧
        (msgPtr - 24#64).toNat + (bs.length + 25) ≤ USER_VA_LIMIT ∧
        (msgPtr - 24#64).toNat + (bs.length + 25) ≤ 2 ^ 64⌝ ∗
      (ptsToU64 objPtr .full vptr ∗
       ptsToU64 (objPtr + 8#64) .full msgPtr ∗
       ptsToU64 (msgPtr - 24#64) .full (BitVec.ofNat 64 bs.length) ∗
       ptsToU64 (msgPtr - 24#64 + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
       ptsToU32 (msgPtr + 0xfffffffffffffff8#64) .full 0#32 ∗
       ptsToUninit (msgPtr - 24#64 + 20#64) 4 ∗
       ptsTo msgPtr .full (bs ++ [0#8]) ∗
       block (msgPtr - 24#64) (bs.length + 25) ∗
       heapPre))
    (pure_sepConj_elim_left fun hGuard => ?_)
  prog_inline
  intro ab _
  prog_steps_block
  prog_steps_block
  refine wpProgOps_call_ext_gpr0_bupd (F := RuntimeErrorAt pl objPtr msgPtr)
    (xs := [msgPtr - 24#64]) rfl (Or.inl ⟨rfl, rfl, rfl⟩) ?_ rfl ?_ ?_
  · simp [envGetList, envGet]
  · refine Entails.trans (by sep_perm)
      (dtorFree_reclaim_for_delete (pl := pl) (heapPre := heapPre) (delStack := delStack) hGuard)
  · prog_steps_block
    refine wpProgTerm_tailCall_ext_gpr0 (F := RuntimeErrorAt pl objPtr msgPtr ∗ heapPost)
      (xs := [objPtr]) rfl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) ?_ rfl ?_ ?_
    · simp [envGetList, envGet]
    · dsimp only [delCs, runtimeErrorDeleteSpec, exceptionDtorSpec, CallSpec.fn1_void]
      sep_perm
    · dsimp only [exceptionDtorSpec, CallSpec.fn1_void, matchGprList]
      sep_perm

/-! ## 5. Public Exports — `-fno-exceptions` (`std_range_error_range_errorAtom`) -/

public section

/-- Placement-generic `AbiCallOk` contract for `std_range_error_range_errorAtom`
    (`std::runtime_error::~runtime_error()`) on the shared-owner decrement path
    (`0 < rc.toNat ∧ rc.toNat < 2 ^ 31`, `stackNeed := 0`). -/
theorem std_runtime_error_dtor_dec_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded std_range_error_range_errorAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded std_range_error_range_errorAtom pl)
    (hexc : AbiCallOk onExit (pl.symAddr "_ZNSt9exceptionD2Ev") ctx exceptionDtorSpec.toAbiSpec)
    (block : BitVec 64 → Nat → SepProp)
    (msgPtr : BitVec 64) (rc : BitVec 32) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr std_range_error_range_errorAtom.id) ctx
      (runtimeErrorDtorDecSpec pl block msgPtr rc bs).toAbiSpec := by
  have hExcTarget := runtimeErrorDtorDec_exc_target_ok
    (atom := std_range_error_range_errorAtom) (by decide) hven hexc
  rw [AbiCallOk.def_iff]
  intro rb0 stackCap hsp hcap
  dsimp only [runtimeErrorDtorDecSpec, CallSpec.toAbiSpec, CallSpec.fn1_void, CallSpec.a64,
    CallSpec.listGetD, AbiVal.as64, CallSig.c, CallSig.readArgs, RegLoc.gprs, RegLoc.read, List.map]
  refine Reaches.mono_pre (P' := ⌜0 < rc.toNat ∧ rc.toNat < 2 ^ 31⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackCap ∗
        (∃ₛ vptr : BitVec 64, ptsToU64 rb0.x0 .full vptr) ∗
        ptsToU64 (rb0.x0 + 8#64) .full msgPtr ∗
        LibcppRefstringAt block msgPtr rc bs))
    (by sep_perm) (Reaches.pure_left fun ⟨hpos, hlt⟩ => ?_)
  refine Reaches.mono_pre (P' := ∃ₛ vptr : BitVec 64,
      ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackCap ∗
        ptsToU64 rb0.x0 .full vptr ∗
        ptsToU64 (rb0.x0 + 8#64) .full msgPtr ∗
        LibcppRefstringAt block msgPtr rc bs)
    (by
      refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ vptr : BitVec 64, ptsToU64 rb0.x0 .full vptr) ∗ _) ?_
      rw [sepExists_sepConj_left]
      exact sepExists_mono fun vptr => by sep_perm)
    (Reaches.exists_left fun vptr => ?_)
  unfold LibcppRefstringAt
  rw [libcppRefstring_rc_addr msgPtr]
  sym_steps 8
  sym_branch
  · rw [sle_zero_false_of_pos_lt hpos hlt] at hbr
    cases hbr
  · refine runtimeErrorDtorDec_tail_close (rb0 := rb0)
      hcode (by decide) (by decide) (by decide) rfl rfl
      (by simp [CalleeSavedPreservedFor]; repeat constructor)
      hsp (Nat.zero_le stackCap) hExcTarget ?_
    unfold RuntimeErrorAt
    have hOne : BitVec.truncate 32 1#64 = 1#32 := rfl
    rw [hOne]
    have hAdrp : pl.resolveTarget (.sym "_ZTVSt13runtime_error" false) 16 =
        pl.symAddr "_ZTVSt13runtime_error" + 16#64 := by
      simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
    rw [hAdrp]
    sep_perm

/-- Placement-generic `FnSpecAt` contract for `std_range_error_range_errorAtom` on the
    shared-owner decrement path (`stackNeed := 0`). -/
theorem std_runtime_error_dtor_dec_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded std_range_error_range_errorAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded std_range_error_range_errorAtom pl)
    (hexc : AbiCallOk onExit (pl.symAddr "_ZNSt9exceptionD2Ev") ctx exceptionDtorSpec.toAbiSpec)
    (block : BitVec 64 → Nat → SepProp)
    (msgPtr : BitVec 64) (rc : BitVec 32) (bs : List (BitVec 8)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr std_range_error_range_errorAtom.id)
      (runtimeErrorDtorDecSpec pl block msgPtr rc bs) :=
  fnSpecAt_of_abiCallOk (std_runtime_error_dtor_dec_abi_ok hcode hven hexc block msgPtr rc bs)

/-- Symbol-addressed `@[fn_spec]` theorem for `std::runtime_error::~runtime_error()` (D2 base
    destructor, shared-owner decrement path, `stackNeed := 0`). -/
@[fn_spec "_ZNSt13runtime_errorD2Ev"]
theorem std_runtime_error_dtor_dec_d2_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "_ZNSt13runtime_errorD2Ev" = pl.atomAddr std_range_error_range_errorAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_range_error_range_errorAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded std_range_error_range_errorAtom pl)
    (hexc : AbiCallOk onExit (pl.symAddr "_ZNSt9exceptionD2Ev") ctx exceptionDtorSpec.toAbiSpec)
    (block : BitVec 64 → Nat → SepProp)
    (msgPtr : BitVec 64) (rc : BitVec 32) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "_ZNSt13runtime_errorD2Ev") ctx
      (runtimeErrorDtorDecSpec pl block msgPtr rc bs).toAbiSpec :=
  hsym ▸ std_runtime_error_dtor_dec_abi_ok hcode hven hexc block msgPtr rc bs

/-- Symbol-addressed `@[fn_spec]` theorem for `std::runtime_error::~runtime_error()` (D1 complete
    destructor, shared-owner decrement path, `stackNeed := 0`). -/
@[fn_spec "_ZNSt13runtime_errorD1Ev"]
theorem std_runtime_error_dtor_dec_d1_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "_ZNSt13runtime_errorD1Ev" = pl.atomAddr std_range_error_range_errorAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_range_error_range_errorAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded std_range_error_range_errorAtom pl)
    (hexc : AbiCallOk onExit (pl.symAddr "_ZNSt9exceptionD2Ev") ctx exceptionDtorSpec.toAbiSpec)
    (block : BitVec 64 → Nat → SepProp)
    (msgPtr : BitVec 64) (rc : BitVec 32) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "_ZNSt13runtime_errorD1Ev") ctx
      (runtimeErrorDtorDecSpec pl block msgPtr rc bs).toAbiSpec :=
  hsym ▸ std_runtime_error_dtor_dec_abi_ok hcode hven hexc block msgPtr rc bs

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` contract for `std_range_error_range_errorAtom`
    (`std::runtime_error::~runtime_error()`) on the last-owner deallocation path
    (`rc = 0#32`, `stackNeed := delStack + 32`). -/
theorem std_runtime_error_dtor_free_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heapPre heapPost : SepProp} {block : BitVec 64 → Nat → SepProp}
    {delStack : Nat} {msgPtr : BitVec 64} {bs : List (BitVec 8)}
    (hcode : ctx ⊢ CodeAtomLoaded std_range_error_range_errorAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded std_range_error_range_errorAtom pl)
    (hexc : AbiCallOk onExit (pl.symAddr "_ZNSt9exceptionD2Ev") ctx exceptionDtorSpec.toAbiSpec)
    (hdel : AbiCallOk onExit (pl.symAddr "_ZdlPv") ctx
      (runtimeErrorDeleteSpec heapPre heapPost block (msgPtr - 24#64) (bs.length + 25) delStack).toAbiSpec) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr std_range_error_range_errorAtom.id)
      (runtimeErrorDtorFreeSpec pl heapPre heapPost block delStack msgPtr bs) := by
  have hLookup0 : runtimeErrorDtor_ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false) := by decide
  have hLookup1 : runtimeErrorDtor_ccTable.lookup 1 = some (aapcs64CallConv 1 0 0 0 false) := by decide
  have hCcEq : runtimeErrorDtor_cc = aapcs64CallConv 1 0 0 0 false := by decide
  let delCs := runtimeErrorDeleteSpec heapPre heapPost block (msgPtr - 24#64) (bs.length + 25) delStack
  let excV4 := V4CallSpec.ofCallSpecExact 1 1 0 exceptionDtorSpec
  let delV4 := V4CallSpec.ofCallSpecExact 1 1 0 delCs
  let symFn := dtorSymAddr pl (pl.atomAddr std_range_error_range_errorAtom.id)
  let ext : Arm64EnvCtx :=
    ProofLib.Arm64.V5.Arm64EnvCtx.withCall
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall
        (Arm64EnvCtx.empty symFn runtimeErrorDtor_ccTable) 1 1 excV4)
      2 1 delV4
  let stackOf := dtorStackOf delStack
  have hExcFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZNSt9exceptionD2Ev") exceptionDtorSpec :=
    fnSpecAt_of_abiCallOk hexc
  have hDelFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPv") delCs :=
    fnSpecAt_of_abiCallOk hdel
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_callSpec
      (arm64ExtSound_withCall_callSpec
        (arm64ExtSound_empty symFn runtimeErrorDtor_ccTable stackOf)
        hLookup1 rfl (Nat.le_refl 0) hExcFn)
      hLookup1 rfl (Nat.le_refl delStack) hDelFn
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 3) ctx envCtx
        (aapcs64CallConv 1 0 0 0 false) (stackOf 3) .sysv runtimeErrorDtor_l2 := by
    intro envCtx hSymAddr _ _ hEnvCalls
    have hLo := runtimeErrorDtor_lowerSoundWith onExit pl ctx envCtx delStack
      (fun d => stackOf d.sym) hcode hven
      (fun d hd => by
        simp only [runtimeErrorDtor_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact Nat.zero_le delStack
        · exact Nat.le_refl delStack)
      (fun desc calleeCc sig spec hMem hLk hSig hCall => by
        simp only [runtimeErrorDtor_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl
        · refine ⟨rfl, ?_⟩
          have hSpec := hEnvCalls 1 1 calleeCc sig spec hLk hSig hCall
          simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
            BitVec.add_zero, ext, ProofLib.Arm64.V4.Arm64EnvCtx.withCall, Arm64EnvCtx.empty,
            symFn, dtorSymAddr] using hSpec
        · refine ⟨rfl, ?_⟩
          have hSpec := hEnvCalls 2 1 calleeCc sig spec hLk hSig hCall
          simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
            BitVec.add_zero, ext, ProofLib.Arm64.V4.Arm64EnvCtx.withCall, Arm64EnvCtx.empty,
            symFn, dtorSymAddr] using hSpec)
      (fun desc hMem => by
        simp only [runtimeErrorDtor_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        subst hMem
        rw [hSymAddr]
        rfl)
    have hSnEq : runtimeErrorDtor_hints.frameSize + delStack = stackOf 3 := by
      change 32 + delStack = delStack + 32; omega
    simpa [ext, ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symFn, dtorSymAddr,
      hCcEq, hSnEq] using hLo.forget
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (ext := ext) (stackOf := stackOf)
    (sym := 3) (ccId := 0) (nArgs := 1) (nRets := 0) (sn := delStack + 32)
    (fn := runtimeErrorDtor_l2)
    (spec := runtimeErrorDtorFreeSpec pl heapPre heapPost block delStack msgPtr bs)
    hExt hLookup0 rfl (Nat.le_refl _) hLower ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, runtimeErrorDtorFreeSpec, CallSpec.fn1_void]
  refine matchGprList_elim1 (Q := fun a =>
    wpProgCall arm64V4Arch .erased dtorFreeProg ext { tlsBase := 0#64 }
      (fun o _ => onExit o) 3 0 a
      (fun rets => matchGprList 1 a fun xs => matchGprList 0 rets fun _ =>
        RuntimeErrorAt pl (CallSpec.a64 (xs.map AbiVal.gpr) 0) msgPtr ∗ heapPost))
    fun objPtr => ?_
  dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, matchGprList]
  refine Entails.trans (by rw [sepExists_sepConj_left]; exact Entails.refl _)
    (sepExists_elim fun vptr => ?_)
  unfold LibcppRefstringAt
  rw [libcppRefstring_rc_addr msgPtr]
  refine Entails.trans
    (by sep_perm : _ ⊢
      ⌜msgPtr - 24#64 ≠ 0#64 ∧ (msgPtr - 24#64).toNat % 16 = 0 ∧ 0#8 ∉ bs ∧
        (msgPtr - 24#64).toNat + (bs.length + 25) ≤ USER_VA_LIMIT ∧
        (msgPtr - 24#64).toNat + (bs.length + 25) ≤ 2 ^ 64⌝ ∗
      (ptsToU64 objPtr .full vptr ∗
       ptsToU64 (objPtr + 8#64) .full msgPtr ∗
       ptsToU64 (msgPtr - 24#64) .full (BitVec.ofNat 64 bs.length) ∗
       ptsToU64 (msgPtr - 24#64 + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
       ptsToU32 (msgPtr + 0xfffffffffffffff8#64) .full 0#32 ∗
       ptsToUninit (msgPtr - 24#64 + 20#64) 4 ∗
       ptsTo msgPtr .full (bs ++ [0#8]) ∗
       block (msgPtr - 24#64) (bs.length + 25) ∗
       heapPre))
    (pure_sepConj_elim_left fun hGuard => ?_)
  prog_inline
  intro ab _
  prog_steps_block
  prog_steps_block
  refine wpProgOps_call_ext_gpr0_bupd (F := RuntimeErrorAt pl objPtr msgPtr)
    (xs := [msgPtr - 24#64]) rfl (Or.inl ⟨rfl, rfl, rfl⟩) ?_ rfl ?_ ?_
  · simp [envGetList, envGet]
  · refine Entails.trans (by sep_perm)
      (dtorFree_reclaim_for_delete (pl := pl) (heapPre := heapPre) (delStack := delStack) hGuard)
  · prog_steps_block
    refine wpProgTerm_tailCall_ext_gpr0 (F := RuntimeErrorAt pl objPtr msgPtr ∗ heapPost)
      (xs := [objPtr]) rfl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) ?_ rfl ?_ ?_
    · simp [envGetList, envGet]
    · dsimp only [delCs, runtimeErrorDeleteSpec, exceptionDtorSpec, CallSpec.fn1_void]
      sep_perm
    · dsimp only [exceptionDtorSpec, CallSpec.fn1_void, matchGprList]
      sep_perm

/-- Placement-generic `AbiCallOk` contract for `std_range_error_range_errorAtom` on the last-owner
    deallocation path (`rc = 0#32`, `stackNeed := delStack + 32`). -/
theorem std_runtime_error_dtor_free_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heapPre heapPost : SepProp} {block : BitVec 64 → Nat → SepProp}
    {delStack : Nat} {msgPtr : BitVec 64} {bs : List (BitVec 8)}
    (hcode : ctx ⊢ CodeAtomLoaded std_range_error_range_errorAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded std_range_error_range_errorAtom pl)
    (hexc : AbiCallOk onExit (pl.symAddr "_ZNSt9exceptionD2Ev") ctx exceptionDtorSpec.toAbiSpec)
    (hdel : AbiCallOk onExit (pl.symAddr "_ZdlPv") ctx
      (runtimeErrorDeleteSpec heapPre heapPost block (msgPtr - 24#64) (bs.length + 25) delStack).toAbiSpec) :
    AbiCallOk onExit (pl.atomAddr std_range_error_range_errorAtom.id) ctx
      (runtimeErrorDtorFreeSpec pl heapPre heapPost block delStack msgPtr bs).toAbiSpec :=
  abiCallOk_of_fnSpecAt (std_runtime_error_dtor_free_fnSpecAt hcode hven hexc hdel)

/-- Symbol-addressed `@[fn_spec]` theorem for `std::runtime_error::~runtime_error()` (D2 base
    destructor, last-owner deallocation path, `stackNeed := delStack + 32`). -/
@[fn_spec "_ZNSt13runtime_errorD2Ev"]
theorem std_runtime_error_dtor_free_d2_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heapPre heapPost : SepProp} {block : BitVec 64 → Nat → SepProp}
    {delStack : Nat} {msgPtr : BitVec 64} {bs : List (BitVec 8)}
    (hsym : pl.symAddr "_ZNSt13runtime_errorD2Ev" = pl.atomAddr std_range_error_range_errorAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_range_error_range_errorAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded std_range_error_range_errorAtom pl)
    (hexc : AbiCallOk onExit (pl.symAddr "_ZNSt9exceptionD2Ev") ctx exceptionDtorSpec.toAbiSpec)
    (hdel : AbiCallOk onExit (pl.symAddr "_ZdlPv") ctx
      (runtimeErrorDeleteSpec heapPre heapPost block (msgPtr - 24#64) (bs.length + 25) delStack).toAbiSpec) :
    AbiCallOk onExit (pl.symAddr "_ZNSt13runtime_errorD2Ev") ctx
      (runtimeErrorDtorFreeSpec pl heapPre heapPost block delStack msgPtr bs).toAbiSpec :=
  hsym ▸ std_runtime_error_dtor_free_abi_ok hcode hven hexc hdel

/-- Symbol-addressed `@[fn_spec]` theorem for `std::runtime_error::~runtime_error()` (D1 complete
    destructor, last-owner deallocation path, `stackNeed := delStack + 32`). -/
@[fn_spec "_ZNSt13runtime_errorD1Ev"]
theorem std_runtime_error_dtor_free_d1_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heapPre heapPost : SepProp} {block : BitVec 64 → Nat → SepProp}
    {delStack : Nat} {msgPtr : BitVec 64} {bs : List (BitVec 8)}
    (hsym : pl.symAddr "_ZNSt13runtime_errorD1Ev" = pl.atomAddr std_range_error_range_errorAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_range_error_range_errorAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded std_range_error_range_errorAtom pl)
    (hexc : AbiCallOk onExit (pl.symAddr "_ZNSt9exceptionD2Ev") ctx exceptionDtorSpec.toAbiSpec)
    (hdel : AbiCallOk onExit (pl.symAddr "_ZdlPv") ctx
      (runtimeErrorDeleteSpec heapPre heapPost block (msgPtr - 24#64) (bs.length + 25) delStack).toAbiSpec) :
    AbiCallOk onExit (pl.symAddr "_ZNSt13runtime_errorD1Ev") ctx
      (runtimeErrorDtorFreeSpec pl heapPre heapPost block delStack msgPtr bs).toAbiSpec :=
  hsym ▸ std_runtime_error_dtor_free_abi_ok hcode hven hexc hdel

/-! ## 6. Public Exports — `-fexceptions` Byte-Matched Template (`isRuntimeErrorDtorEhAtom`) -/

/-- Byte-matched `AbiCallOk` contract for any `-fexceptions` `std::runtime_error::~runtime_error()`
    atom matching `isRuntimeErrorDtorEhAtom` on the shared-owner decrement path
    (`0 < rc.toNat ∧ rc.toNat < 2 ^ 31`, `stackNeed := 0`). -/
theorem libcxx_runtime_error_dtor_dec_eh_abi_ok
    {onExit : ProcessOutcome → Prop} {atom : CodeAtom} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hMatch : isRuntimeErrorDtorEhAtom atom = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hexc : AbiCallOk onExit (pl.symAddr "_ZNSt9exceptionD2Ev") ctx exceptionDtorSpec.toAbiSpec)
    (block : BitVec 64 → Nat → SepProp)
    (msgPtr : BitVec 64) (rc : BitVec 32) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (runtimeErrorDtorDecSpec pl block msgPtr rc bs).toAbiSpec := by
  let pl' := pullPlacement0 pl (stdExceptEhIdMap1 canonRuntimeErrorDtorEhId atom.id) id
  have hcode' : ctx ⊢ CodeAtomLoaded runtimeErrorDtorEhCanonAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_runtimeErrorDtorEh_match hMatch)
  have hven' : ctx ⊢ AtomVeneersLoaded runtimeErrorDtorEhCanonAtom pl' :=
    Entails.trans hven (atomVeneersLoaded_of_runtimeErrorDtorEh_match hMatch)
  have hOk := runtimeErrorDtorDec_ehCanon_abi_ok (pl := pl') hcode' hven' hexc block msgPtr rc bs
  rwa [runtimeErrorDtorEh_pull_atomAddr] at hOk

/-- Byte-matched `FnSpecAt` contract for any `-fexceptions` `std::runtime_error::~runtime_error()`
    atom matching `isRuntimeErrorDtorEhAtom` on the shared-owner decrement path (`stackNeed := 0`). -/
theorem libcxx_runtime_error_dtor_dec_eh_fnSpecAt
    {onExit : ProcessOutcome → Prop} {atom : CodeAtom} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hMatch : isRuntimeErrorDtorEhAtom atom = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hexc : AbiCallOk onExit (pl.symAddr "_ZNSt9exceptionD2Ev") ctx exceptionDtorSpec.toAbiSpec)
    (block : BitVec 64 → Nat → SepProp)
    (msgPtr : BitVec 64) (rc : BitVec 32) (bs : List (BitVec 8)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (runtimeErrorDtorDecSpec pl block msgPtr rc bs) :=
  fnSpecAt_of_abiCallOk
    (libcxx_runtime_error_dtor_dec_eh_abi_ok hMatch hcode hven hexc block msgPtr rc bs)

/-- Byte-matched symbol-addressed `AbiCallOk` contract (`D2`) for `-fexceptions`
    `std::runtime_error::~runtime_error()` on the shared-owner decrement path (`stackNeed := 0`). -/
theorem libcxx_runtime_error_dtor_dec_eh_d2_sym_ok
    {onExit : ProcessOutcome → Prop} {atom : CodeAtom} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "_ZNSt13runtime_errorD2Ev" = pl.atomAddr atom.id)
    (hMatch : isRuntimeErrorDtorEhAtom atom = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hexc : AbiCallOk onExit (pl.symAddr "_ZNSt9exceptionD2Ev") ctx exceptionDtorSpec.toAbiSpec)
    (block : BitVec 64 → Nat → SepProp)
    (msgPtr : BitVec 64) (rc : BitVec 32) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "_ZNSt13runtime_errorD2Ev") ctx
      (runtimeErrorDtorDecSpec pl block msgPtr rc bs).toAbiSpec :=
  hsym ▸ libcxx_runtime_error_dtor_dec_eh_abi_ok hMatch hcode hven hexc block msgPtr rc bs

/-- Byte-matched symbol-addressed `AbiCallOk` contract (`D1`) for `-fexceptions`
    `std::runtime_error::~runtime_error()` on the shared-owner decrement path (`stackNeed := 0`). -/
theorem libcxx_runtime_error_dtor_dec_eh_d1_sym_ok
    {onExit : ProcessOutcome → Prop} {atom : CodeAtom} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "_ZNSt13runtime_errorD1Ev" = pl.atomAddr atom.id)
    (hMatch : isRuntimeErrorDtorEhAtom atom = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hexc : AbiCallOk onExit (pl.symAddr "_ZNSt9exceptionD2Ev") ctx exceptionDtorSpec.toAbiSpec)
    (block : BitVec 64 → Nat → SepProp)
    (msgPtr : BitVec 64) (rc : BitVec 32) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "_ZNSt13runtime_errorD1Ev") ctx
      (runtimeErrorDtorDecSpec pl block msgPtr rc bs).toAbiSpec :=
  hsym ▸ libcxx_runtime_error_dtor_dec_eh_abi_ok hMatch hcode hven hexc block msgPtr rc bs

/-- Byte-matched ProofLib V5 Tier 0 `FnSpecAt` contract for any `-fexceptions`
    `std::runtime_error::~runtime_error()` atom matching `isRuntimeErrorDtorEhAtom` on the
    last-owner deallocation path (`rc = 0#32`, `stackNeed := delStack + 32`). -/
theorem libcxx_runtime_error_dtor_free_eh_fnSpecAt
    {onExit : ProcessOutcome → Prop} {atom : CodeAtom} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heapPre heapPost : SepProp} {block : BitVec 64 → Nat → SepProp}
    {delStack : Nat} {msgPtr : BitVec 64} {bs : List (BitVec 8)}
    (hMatch : isRuntimeErrorDtorEhAtom atom = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hexc : AbiCallOk onExit (pl.symAddr "_ZNSt9exceptionD2Ev") ctx exceptionDtorSpec.toAbiSpec)
    (hdel : AbiCallOk onExit (pl.symAddr "_ZdlPv") ctx
      (runtimeErrorDeleteSpec heapPre heapPost block (msgPtr - 24#64) (bs.length + 25) delStack).toAbiSpec) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (runtimeErrorDtorFreeSpec pl heapPre heapPost block delStack msgPtr bs) := by
  let pl' := pullPlacement0 pl (stdExceptEhIdMap1 canonRuntimeErrorDtorEhId atom.id) id
  have hcode' : ctx ⊢ CodeAtomLoaded runtimeErrorDtorEhCanonAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_runtimeErrorDtorEh_match hMatch)
  have hven' : ctx ⊢ AtomVeneersLoaded runtimeErrorDtorEhCanonAtom pl' :=
    Entails.trans hven (atomVeneersLoaded_of_runtimeErrorDtorEh_match hMatch)
  have hFn := runtimeErrorDtorFree_ehCanon_fnSpecAt (pl := pl') hcode' hven' hexc hdel
  rwa [runtimeErrorDtorEh_pull_atomAddr] at hFn

/-- Byte-matched `AbiCallOk` contract for any `-fexceptions` `std::runtime_error::~runtime_error()`
    atom matching `isRuntimeErrorDtorEhAtom` on the last-owner deallocation path
    (`rc = 0#32`, `stackNeed := delStack + 32`). -/
theorem libcxx_runtime_error_dtor_free_eh_abi_ok
    {onExit : ProcessOutcome → Prop} {atom : CodeAtom} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heapPre heapPost : SepProp} {block : BitVec 64 → Nat → SepProp}
    {delStack : Nat} {msgPtr : BitVec 64} {bs : List (BitVec 8)}
    (hMatch : isRuntimeErrorDtorEhAtom atom = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hexc : AbiCallOk onExit (pl.symAddr "_ZNSt9exceptionD2Ev") ctx exceptionDtorSpec.toAbiSpec)
    (hdel : AbiCallOk onExit (pl.symAddr "_ZdlPv") ctx
      (runtimeErrorDeleteSpec heapPre heapPost block (msgPtr - 24#64) (bs.length + 25) delStack).toAbiSpec) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (runtimeErrorDtorFreeSpec pl heapPre heapPost block delStack msgPtr bs).toAbiSpec :=
  abiCallOk_of_fnSpecAt
    (libcxx_runtime_error_dtor_free_eh_fnSpecAt hMatch hcode hven hexc hdel)

/-- Byte-matched symbol-addressed `AbiCallOk` contract (`D2`) for `-fexceptions`
    `std::runtime_error::~runtime_error()` on the last-owner deallocation path
    (`rc = 0#32`, `stackNeed := delStack + 32`). -/
theorem libcxx_runtime_error_dtor_free_eh_d2_sym_ok
    {onExit : ProcessOutcome → Prop} {atom : CodeAtom} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heapPre heapPost : SepProp} {block : BitVec 64 → Nat → SepProp}
    {delStack : Nat} {msgPtr : BitVec 64} {bs : List (BitVec 8)}
    (hsym : pl.symAddr "_ZNSt13runtime_errorD2Ev" = pl.atomAddr atom.id)
    (hMatch : isRuntimeErrorDtorEhAtom atom = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hexc : AbiCallOk onExit (pl.symAddr "_ZNSt9exceptionD2Ev") ctx exceptionDtorSpec.toAbiSpec)
    (hdel : AbiCallOk onExit (pl.symAddr "_ZdlPv") ctx
      (runtimeErrorDeleteSpec heapPre heapPost block (msgPtr - 24#64) (bs.length + 25) delStack).toAbiSpec) :
    AbiCallOk onExit (pl.symAddr "_ZNSt13runtime_errorD2Ev") ctx
      (runtimeErrorDtorFreeSpec pl heapPre heapPost block delStack msgPtr bs).toAbiSpec :=
  hsym ▸ libcxx_runtime_error_dtor_free_eh_abi_ok hMatch hcode hven hexc hdel

/-- Byte-matched symbol-addressed `AbiCallOk` contract (`D1`) for `-fexceptions`
    `std::runtime_error::~runtime_error()` on the last-owner deallocation path
    (`rc = 0#32`, `stackNeed := delStack + 32`). -/
theorem libcxx_runtime_error_dtor_free_eh_d1_sym_ok
    {onExit : ProcessOutcome → Prop} {atom : CodeAtom} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heapPre heapPost : SepProp} {block : BitVec 64 → Nat → SepProp}
    {delStack : Nat} {msgPtr : BitVec 64} {bs : List (BitVec 8)}
    (hsym : pl.symAddr "_ZNSt13runtime_errorD1Ev" = pl.atomAddr atom.id)
    (hMatch : isRuntimeErrorDtorEhAtom atom = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hexc : AbiCallOk onExit (pl.symAddr "_ZNSt9exceptionD2Ev") ctx exceptionDtorSpec.toAbiSpec)
    (hdel : AbiCallOk onExit (pl.symAddr "_ZdlPv") ctx
      (runtimeErrorDeleteSpec heapPre heapPost block (msgPtr - 24#64) (bs.length + 25) delStack).toAbiSpec) :
    AbiCallOk onExit (pl.symAddr "_ZNSt13runtime_errorD1Ev") ctx
      (runtimeErrorDtorFreeSpec pl heapPre heapPost block delStack msgPtr bs).toAbiSpec :=
  hsym ▸ libcxx_runtime_error_dtor_free_eh_abi_ok hMatch hcode hven hexc hdel

end -- public section

end VerifiedLibraries.Libcxx
