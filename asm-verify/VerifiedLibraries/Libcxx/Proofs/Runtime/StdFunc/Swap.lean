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
public import VerifiedLibraries.Libcxx.Proofs.Containers.StdFuncAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StdFunc.Atoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.V5.Arm64Bridge
import ProofLib.Core.V5.MidProg.Tactics
import ProofLib.Core.V5.MidProg.Rules
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.StdFuncValueFuncSwapDecomp

set_option autoImplicit false

/-!
# LLVM `libc++` `std::__1::__function::__value_func::swap` Proofs (`VerifiedLibraries.Libcxx.Proofs.Runtime.StdFunc.Swap`)

Placement-generic ProofLib V5 Tier 0 (`MidProg`) machine-code proofs (`FnSpecAt` and `AbiCallOk`)
covering every control-flow path of LLVM `22.1.8` `libc++` `-fno-exceptions -fno-rtti`
`std::__1::__function::__value_func::swap` (`stdFuncValueFuncSwapCanonAtom`, `312` B, `78` insns):

1. **Self-swap (`p1 = p2`)**: `stdFuncSwapSelf{Call,}Spec`, `libcxx_stdFunc_swap_self_{fnSpecAt,abi_ok}`
   (early `ret`, touches zero memory).
2. **Non-SBO fast path (`f1 ≠ p1 ∧ f2 ≠ p2`)**: `stdFuncSwapNonSbo{Call,}Spec`,
   `libcxx_stdFunc_swap_nonSbo_{fnSpecAt,abi_ok}` (pointer swap, zero indirect calls).
3. **SBO-left / non-SBO-right (`f1 = p1 ∧ f2 ≠ p2`)**: `stdFuncSwapSboLeft{Call,}Spec`,
   `libcxx_stdFunc_swap_sbo_left_{fnSpecAt,abi_ok}` (in-place clone + destroy through vtable slots
   `+24` and `+32`).
4. **Non-SBO-left / SBO-right (`f1 ≠ p1 ∧ f2 = p2`)**: `stdFuncSwapSboRight{Call,}Spec`,
   `libcxx_stdFunc_swap_sbo_right_{fnSpecAt,abi_ok}` (symmetric clone + destroy).
5. **SBO-both (`f1 = p1 ∧ f2 = p2`)**: `stdFuncSwapSboBoth{Call,}Spec`,
   `libcxx_stdFunc_swap_sbo_both_{fnSpecAt,abi_ok}` (3-way move through the 32-byte stack temporary
   buffer `[sp .. sp+31]`, supporting both identical and distinct SBO target vtables).
-/

namespace VerifiedLibraries.Libcxx.StdFunc

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Generated.StdFuncValueFuncSwapDecomp

/-! ## 1. Public Specifications -/

public section

/-- V2 `CallSpec` for `std::__1::__function::__value_func::swap(p1, p2)` on self-swap (`p1 = p2`):
    returns immediately without touching memory. -/
@[expose] def stdFuncSwapSelfCallSpec : CallSpec :=
  .fn2_void (stackNeed := 64)
    (pre := fun p1 p2 => ⌜p1 = p2⌝)
    (post := fun _ _ => emp)

/-- `AbiSpec` for `__value_func::swap(p1, p2)` on self-swap (`p1 = p2`). -/
@[expose] def stdFuncSwapSelfSpec : AbiSpec :=
  stdFuncSwapSelfCallSpec.toAbiSpec

/-- V2 `CallSpec` for `__value_func::swap(p1, p2)` on the non-SBO fast path (`f1 ≠ p1 ∧ f2 ≠ p2`):
    swaps the `__f_` target pointers at `[p1 + 32]` and `[p2 + 32]` with zero indirect calls.
    Distinctness `p1 ≠ p2` follows automatically from disjoint `.full` ownership of `[p1 + 32]`
    and `[p2 + 32]`. -/
@[expose] def stdFuncSwapNonSboCallSpec (f1 f2 : BitVec 64) : CallSpec :=
  .fn2_void (stackNeed := 64)
    (pre := fun p1 p2 =>
      ⌜f1 ≠ p1 ∧ f2 ≠ p2⌝ ∗
      ptsToU64 (p1 + 32#64) .full f1 ∗
      ptsToU64 (p2 + 32#64) .full f2)
    (post := fun p1 p2 =>
      ptsToU64 (p1 + 32#64) .full f2 ∗
      ptsToU64 (p2 + 32#64) .full f1)

/-- `AbiSpec` for `__value_func::swap(p1, p2)` on the non-SBO fast path (`f1 ≠ p1 ∧ f2 ≠ p2`). -/
@[expose] def stdFuncSwapNonSboSpec (f1 f2 : BitVec 64) : AbiSpec :=
  (stdFuncSwapNonSboCallSpec f1 f2).toAbiSpec

/-- Minimal `__clone(__base*)` `AbiSpec` for an SBO object whose vptr is `vt`:
    reads `(ptsToU64 src dqObj vt ∗ sboRest src)` and initializes `dstBufPre dst` into
    `dstBufPost dst`. -/
@[expose] def stdFuncSboCloneSpec (vt : BitVec 64) (dqObj : Dfrac)
    (sboRest dstBufPre dstBufPost : BitVec 64 → SepProp) (cloneStack : Nat) : AbiSpec where
  stackNeed := cloneStack
  pre := fun rb => ptsToU64 rb.x0 dqObj vt ∗ sboRest rb.x0 ∗ dstBufPre rb.x1
  post := fun rb _ => ptsToU64 rb.x0 dqObj vt ∗ sboRest rb.x0 ∗ dstBufPost rb.x1

/-- Minimal `destroy()` `AbiSpec` for an SBO object whose vptr is `vt`:
    consumes `(ptsToU64 src dqObj vt ∗ sboRest src)` and yields `destroyed src`. -/
@[expose] def stdFuncSboDestroySpec (vt : BitVec 64) (dqObj : Dfrac)
    (sboRest destroyed : BitVec 64 → SepProp) (destroyStack : Nat) : AbiSpec where
  stackNeed := destroyStack
  pre := fun rb => ptsToU64 rb.x0 dqObj vt ∗ sboRest rb.x0
  post := fun rb _ => destroyed rb.x0

/-- V2 `CallSpec` for `__value_func::swap(p1, p2)` when `p1` is SBO (`__f_ = p1`) and `p2` is
    non-SBO (`f2 ≠ p2`): clones `p1` into `p2`, destroys `p1`, sets `[p1 + 32] = f2` and
    `[p2 + 32] = p2`. -/
@[expose] def stdFuncSwapSboLeftCallSpec (vt1 clone1 destroy1 f2 : BitVec 64)
    (sboRest1 destroyed1 dstBufPre dstBufPost : BitVec 64 → SepProp)
    (cloneStack destroyStack : Nat)
    (dqObj1 : Dfrac := .full) (dqVt1 : Dfrac := .discarded) : CallSpec :=
  .fn2_void (stackNeed := 64 + max cloneStack destroyStack)
    (pre := fun p1 p2 =>
      ⌜f2 ≠ p2⌝ ∗
      ptsToU64 p1 dqObj1 vt1 ∗
      sboRest1 p1 ∗
      ptsToU64 (p1 + 32#64) .full p1 ∗
      dstBufPre p2 ∗
      ptsToU64 (p2 + 32#64) .full f2 ∗
      ptsToU64 (vt1 + 24#64) dqVt1 clone1 ∗
      ptsToU64 (vt1 + 32#64) dqVt1 destroy1)
    (post := fun p1 p2 =>
      destroyed1 p1 ∗
      ptsToU64 (p1 + 32#64) .full f2 ∗
      dstBufPost p2 ∗
      ptsToU64 (p2 + 32#64) .full p2 ∗
      ptsToU64 (vt1 + 24#64) dqVt1 clone1 ∗
      ptsToU64 (vt1 + 32#64) dqVt1 destroy1)

/-- `AbiSpec` for `__value_func::swap(p1, p2)` when `p1` is SBO and `p2` is non-SBO. -/
@[expose] def stdFuncSwapSboLeftSpec (vt1 clone1 destroy1 f2 : BitVec 64)
    (sboRest1 destroyed1 dstBufPre dstBufPost : BitVec 64 → SepProp)
    (cloneStack destroyStack : Nat)
    (dqObj1 : Dfrac := .full) (dqVt1 : Dfrac := .discarded) : AbiSpec :=
  (stdFuncSwapSboLeftCallSpec vt1 clone1 destroy1 f2 sboRest1 destroyed1 dstBufPre dstBufPost
    cloneStack destroyStack dqObj1 dqVt1).toAbiSpec

/-- V2 `CallSpec` for `__value_func::swap(p1, p2)` when `p1` is non-SBO (`f1 ≠ p1`) and `p2` is
    SBO (`__f_ = p2`): clones `p2` into `p1`, destroys `p2`, sets `[p2 + 32] = f1` and
    `[p1 + 32] = p1`. -/
@[expose] def stdFuncSwapSboRightCallSpec (vt2 clone2 destroy2 f1 : BitVec 64)
    (sboRest2 destroyed2 dstBufPre dstBufPost : BitVec 64 → SepProp)
    (cloneStack destroyStack : Nat)
    (dqObj2 : Dfrac := .full) (dqVt2 : Dfrac := .discarded) : CallSpec :=
  .fn2_void (stackNeed := 64 + max cloneStack destroyStack)
    (pre := fun p1 p2 =>
      ⌜f1 ≠ p1⌝ ∗
      dstBufPre p1 ∗
      ptsToU64 (p1 + 32#64) .full f1 ∗
      ptsToU64 p2 dqObj2 vt2 ∗
      sboRest2 p2 ∗
      ptsToU64 (p2 + 32#64) .full p2 ∗
      ptsToU64 (vt2 + 24#64) dqVt2 clone2 ∗
      ptsToU64 (vt2 + 32#64) dqVt2 destroy2)
    (post := fun p1 p2 =>
      dstBufPost p1 ∗
      ptsToU64 (p1 + 32#64) .full p1 ∗
      destroyed2 p2 ∗
      ptsToU64 (p2 + 32#64) .full f1 ∗
      ptsToU64 (vt2 + 24#64) dqVt2 clone2 ∗
      ptsToU64 (vt2 + 32#64) dqVt2 destroy2)

/-- `AbiSpec` for `__value_func::swap(p1, p2)` when `p1` is non-SBO and `p2` is SBO. -/
@[expose] def stdFuncSwapSboRightSpec (vt2 clone2 destroy2 f1 : BitVec 64)
    (sboRest2 destroyed2 dstBufPre dstBufPost : BitVec 64 → SepProp)
    (cloneStack destroyStack : Nat)
    (dqObj2 : Dfrac := .full) (dqVt2 : Dfrac := .discarded) : AbiSpec :=
  (stdFuncSwapSboRightCallSpec vt2 clone2 destroy2 f1 sboRest2 destroyed2 dstBufPre dstBufPost
    cloneStack destroyStack dqObj2 dqVt2).toAbiSpec

/-- V2 `CallSpec` for `__value_func::swap(p1, p2)` when both `p1` and `p2` are SBO
    (`__f_ = p1` and `__f_ = p2`): performs a 3-way move through the 32-byte stack temporary buffer,
    exchanging `(vt1, sboRest1)` at `p1` with `(vt2, sboRest2)` at `p2`. Works both when
    `vt1 = vt2` (using `.discarded` vtable entries) and when `vt1 ≠ vt2`. -/
@[expose] def stdFuncSwapSboBothCallSpec
    (vt1 clone1 destroy1 vt2 clone2 destroy2 : BitVec 64)
    (sboRest1 sboRest2 : BitVec 64 → SepProp)
    (clone1Stack destroy1Stack clone2Stack destroy2Stack : Nat) : CallSpec :=
  .fn2_void (stackNeed := 64 + max (max clone1Stack destroy1Stack) (max clone2Stack destroy2Stack))
    (pre := fun p1 p2 =>
      ptsToU64 p1 .full vt1 ∗
      sboRest1 p1 ∗
      ptsToU64 (p1 + 32#64) .full p1 ∗
      ptsToU64 p2 .full vt2 ∗
      sboRest2 p2 ∗
      ptsToU64 (p2 + 32#64) .full p2 ∗
      ptsToU64 (vt1 + 24#64) .discarded clone1 ∗
      ptsToU64 (vt1 + 32#64) .discarded destroy1 ∗
      ptsToU64 (vt2 + 24#64) .discarded clone2 ∗
      ptsToU64 (vt2 + 32#64) .discarded destroy2)
    (post := fun p1 p2 =>
      ptsToU64 p1 .full vt2 ∗
      sboRest2 p1 ∗
      ptsToU64 (p1 + 32#64) .full p1 ∗
      ptsToU64 p2 .full vt1 ∗
      sboRest1 p2 ∗
      ptsToU64 (p2 + 32#64) .full p2 ∗
      ptsToU64 (vt1 + 24#64) .discarded clone1 ∗
      ptsToU64 (vt1 + 32#64) .discarded destroy1 ∗
      ptsToU64 (vt2 + 24#64) .discarded clone2 ∗
      ptsToU64 (vt2 + 32#64) .discarded destroy2)

/-- `AbiSpec` for `__value_func::swap(p1, p2)` when both `p1` and `p2` are SBO. -/
@[expose] def stdFuncSwapSboBothSpec
    (vt1 clone1 destroy1 vt2 clone2 destroy2 : BitVec 64)
    (sboRest1 sboRest2 : BitVec 64 → SepProp)
    (clone1Stack destroy1Stack clone2Stack destroy2Stack : Nat) : AbiSpec :=
  (stdFuncSwapSboBothCallSpec vt1 clone1 destroy1 vt2 clone2 destroy2 sboRest1 sboRest2
    clone1Stack destroy1Stack clone2Stack destroy2Stack).toAbiSpec

end

/-! ## 2. Private Helpers & Transport Lemmas -/

private theorem swap_pull_atomAddr (pl : LinkPlacement) (atomId : AtomId) :
    (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncValueFuncSwapId atomId) id).atomAddr
      stdFuncValueFuncSwapCanonAtom.id = pl.atomAddr atomId := by
  change pl.atomAddr (stdFuncIdMap1 canonStdFuncValueFuncSwapId atomId
    canonStdFuncValueFuncSwapId) = pl.atomAddr atomId
  simp [stdFuncIdMap1]

private theorem swap_cc_eq :
    stdFuncValueFuncSwap_cc = aapcs64CallConv 2 0 0 0 false := by decide

private theorem swap_lk0 :
    stdFuncValueFuncSwap_ccTable.lookup 0 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem swap_lk1 :
    stdFuncValueFuncSwap_ccTable.lookup 1 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem swap_lk2 :
    stdFuncValueFuncSwap_ccTable.lookup 2 = some (aapcs64CallConv 1 0 0 0 false) := by decide

private theorem swap_frame_eq :
    stdFuncValueFuncSwap_hints.frameSize = 64 := by decide

private theorem swap_stack_eq :
    stdFuncValueFuncSwap_hints.frameSize + stdFuncValueFuncSwap_hints.maxCalleeStack = 64 := by
  decide

private theorem ptsToU64_add32_ne {p1 p2 v1 v2 : BitVec 64} :
    (ptsToU64 (p1 + 32#64) .full v1 ∗ ptsToU64 (p2 + 32#64) .full v2) ⊢
      ⌜p1 ≠ p2⌝ ∗ (ptsToU64 (p1 + 32#64) .full v1 ∗ ptsToU64 (p2 + 32#64) .full v2) := by
  by_cases hEq : p1 = p2
  · subst hEq
    exact Entails.trans
      (ptsTo_disjoint_full (addr := p1 + 32#64) (dq := .full)
        (bs1 := leBytes64 v1) (bs2 := leBytes64 v2) (by simp [leBytes64]) (by simp [leBytes64]))
      (pure_elim False.elim)
  · exact pure_sepConj_intro_left hEq Entails.rfl

private theorem sub_beq_zero_false_of_ne {a b : BitVec 64} (h : a ≠ b) :
    ((a - b) == 0#64) = false :=
  beq_false_of_ne (by intro hEq; apply h; bv_omega)

private theorem swap_noInd_lower {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom}
    (hMatch : isStdFuncValueFuncSwapAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (envCtx : Arm64EnvCtx)
    (hInd : envCtx.callsInd =
      (Arm64EnvCtx.empty (fun s : SymId => if s = 10 then pl.atomAddr atom.id else 0#64)
        stdFuncValueFuncSwap_ccTable).callsInd) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      ((Arm64EnvCtx.empty (fun s : SymId => if s = 10 then pl.atomAddr atom.id else 0#64)
        stdFuncValueFuncSwap_ccTable).symAddr 10)
      ctx envCtx (aapcs64CallConv 2 0 0 0 false) 64 .sysv stdFuncValueFuncSwap_l2 := by
  let pl' := pullPlacement0 pl (stdFuncIdMap1 canonStdFuncValueFuncSwapId atom.id) id
  have hCode' : ctx ⊢ CodeAtomLoaded stdFuncValueFuncSwapCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_stdFuncValueFuncSwap_match hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded stdFuncValueFuncSwapCanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_stdFuncValueFuncSwap_match hMatch)
  have hLo := stdFuncValueFuncSwap_lowerSound onExit pl' ctx envCtx hCode' hVen'
    (fun _ _ _ _ _ _ hCallInd => by rw [hInd] at hCallInd; exact False.elim hCallInd)
  have hEntryEq : pl'.atomAddr stdFuncValueFuncSwapCanonAtom.id = pl.atomAddr atom.id :=
    swap_pull_atomAddr pl atom.id
  simpa [Arm64EnvCtx.empty, hEntryEq, swap_cc_eq, swap_stack_eq] using hLo

/-! ## 3. Self-Swap (`p1 = p2`) & Non-SBO Fast Path (`f1 ≠ p1 ∧ f2 ≠ p2`) -/

public section

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` contract for `__value_func::swap(p1, p2)`
    when `p1 = p2` (early return, zero memory accesses). -/
theorem libcxx_stdFunc_swap_self_fnSpecAt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom}
    (hMatch : isStdFuncValueFuncSwapAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) stdFuncSwapSelfCallSpec := by
  let entry := pl.atomAddr atom.id
  let symAddr : SymId → BitVec 64 := fun s => if s = 10 then entry else 0#64
  let stackOf : SymId → Nat := fun s => if s = 10 then 64 else 0
  let ext := Arm64EnvCtx.empty symAddr stdFuncValueFuncSwap_ccTable
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_empty symAddr stdFuncValueFuncSwap_ccTable stackOf
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 10) (ccId := 0) (nArgs := 2) (nRets := 0) (sn := 64)
    (fn := stdFuncValueFuncSwap_l2)
    (spec := stdFuncSwapSelfCallSpec)
    hExt swap_lk0 rfl (by simp [stackOf])
    (fun envCtx _ hInd _ _ => swap_noInd_lower hMatch hCode hVen envCtx hInd) ?_
  intro args
  cases args with
  | nil => exact pure_elim False.elim
  | cons a0 tl0 =>
    cases a0 <;> try exact pure_elim False.elim
    rename_i w0 p1
    cases w0 <;> try exact pure_elim False.elim
    cases tl0 with
    | nil => exact pure_elim False.elim
    | cons a1 tl1 =>
      cases a1 <;> try exact pure_elim False.elim
      rename_i w1 p2
      cases w1 <;> try exact pure_elim False.elim
      cases tl1 with
      | cons _ _ => exact pure_elim False.elim
      | nil =>
        change (⌜p1 = p2⌝ : SepProp) ⊢ _
        refine pure_elim fun hEq => ?_
        subst hEq
        prog_inline; intro ab _
        prog_steps_block
        simp only [beq_self_eq_true, ↓reduceIte]
        prog_steps
        change (emp ∗ midAllocaRes arm64V4Arch.logic stdFuncValueFuncSwap_l2.allocas ab) ⊢
          |==> (midAllocaRes arm64V4Arch.logic stdFuncValueFuncSwap_l2.allocas ab ∗ emp)
        refine Entails.trans ?_ (bupd_intro _)
        sep_perm

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` contract for `__value_func::swap(p1, p2)`
    when `p1 = p2`. -/
theorem libcxx_stdFunc_swap_self_abi_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom}
    (hMatch : isStdFuncValueFuncSwapAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx stdFuncSwapSelfSpec :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_stdFunc_swap_self_fnSpecAt hMatch hCode hVen)

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` contract for `__value_func::swap(p1, p2)`
    on the non-SBO fast path (`f1 ≠ p1 ∧ f2 ≠ p2`, zero indirect calls). -/
theorem libcxx_stdFunc_swap_nonSbo_fnSpecAt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {f1 f2 : BitVec 64}
    (hMatch : isStdFuncValueFuncSwapAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) (stdFuncSwapNonSboCallSpec f1 f2) := by
  let entry := pl.atomAddr atom.id
  let symAddr : SymId → BitVec 64 := fun s => if s = 10 then entry else 0#64
  let stackOf : SymId → Nat := fun s => if s = 10 then 64 else 0
  let ext := Arm64EnvCtx.empty symAddr stdFuncValueFuncSwap_ccTable
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_empty symAddr stdFuncValueFuncSwap_ccTable stackOf
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 10) (ccId := 0) (nArgs := 2) (nRets := 0) (sn := 64)
    (fn := stdFuncValueFuncSwap_l2)
    (spec := stdFuncSwapNonSboCallSpec f1 f2)
    hExt swap_lk0 rfl (by simp [stackOf])
    (fun envCtx _ hInd _ _ => swap_noInd_lower hMatch hCode hVen envCtx hInd) ?_
  intro args
  cases args with
  | nil => exact pure_elim False.elim
  | cons a0 tl0 =>
    cases a0 <;> try exact pure_elim False.elim
    rename_i w0 p1
    cases w0 <;> try exact pure_elim False.elim
    cases tl0 with
    | nil => exact pure_elim False.elim
    | cons a1 tl1 =>
      cases a1 <;> try exact pure_elim False.elim
      rename_i w1 p2
      cases w1 <;> try exact pure_elim False.elim
      cases tl1 with
      | cons _ _ => exact pure_elim False.elim
      | nil =>
        change (⌜f1 ≠ p1 ∧ f2 ≠ p2⌝ ∗
          ptsToU64 (p1 + 32#64) .full f1 ∗
          ptsToU64 (p2 + 32#64) .full f2) ⊢ _
        refine pure_sepConj_elim_left fun ⟨hF1, hF2⟩ => ?_
        refine Entails.trans ptsToU64_add32_ne ?_
        refine pure_sepConj_elim_left fun hNe => ?_
        prog_inline; intro ab _
        prog_steps_block
        have h1 : (p2 == p1) = false := beq_false_of_ne (Ne.symm hNe)
        have h2 : (f1 == p1) = false := beq_false_of_ne hF1
        have h3 : (f2 == p2) = false := beq_false_of_ne hF2
        simp only [h1, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        simp only [h2, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        simp only [h3, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        prog_steps
        change _ ⊢ |==> (midAllocaRes arm64V4Arch.logic stdFuncValueFuncSwap_l2.allocas ab ∗
          (ptsToU64 (p1 + 32#64) .full f2 ∗ ptsToU64 (p2 + 32#64) .full f1))
        refine Entails.trans ?_ (bupd_intro _)
        sep_frame

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` contract for `__value_func::swap(p1, p2)`
    on the non-SBO fast path (`f1 ≠ p1 ∧ f2 ≠ p2`). -/
theorem libcxx_stdFunc_swap_nonSbo_abi_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {f1 f2 : BitVec 64}
    (hMatch : isStdFuncValueFuncSwapAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (stdFuncSwapNonSboSpec f1 f2) :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_stdFunc_swap_nonSbo_fnSpecAt hMatch hCode hVen)

end

/-! ## 4. SBO-Left / Non-SBO-Right (`f1 = p1 ∧ f2 ≠ p2`) -/

private theorem swap_indCall_isTail_false :
    ∀ desc ∈ stdFuncValueFuncSwap_hints.indCalls, desc.isTail = false := by decide

private theorem swap_indCall_flavor_sysv :
    ∀ desc ∈ stdFuncValueFuncSwap_hints.indCalls, desc.flavor = .sysv := by decide

public section

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` contract for `__value_func::swap(p1, p2)`
    when `p1` is SBO (`__f_ = p1`) and `p2` is non-SBO (`f2 ≠ p2`). -/
theorem libcxx_stdFunc_swap_sbo_left_fnSpecAt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom}
    {vt1 clone1 destroy1 f2 : BitVec 64}
    {sboRest1 destroyed1 dstBufPre dstBufPost : BitVec 64 → SepProp}
    {cloneStack destroyStack : Nat} {dqObj1 dqVt1 : Dfrac}
    (hMatch : isStdFuncValueFuncSwapAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hClone : AbiCallOk onExit clone1 ctx
      (stdFuncSboCloneSpec vt1 dqObj1 sboRest1 dstBufPre dstBufPost cloneStack))
    (hDestroy : AbiCallOk onExit destroy1 ctx
      (stdFuncSboDestroySpec vt1 dqObj1 sboRest1 destroyed1 destroyStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (stdFuncSwapSboLeftCallSpec vt1 clone1 destroy1 f2 sboRest1 destroyed1 dstBufPre dstBufPost
        cloneStack destroyStack dqObj1 dqVt1) := by
  let pl' := pullPlacement0 pl (stdFuncIdMap1 canonStdFuncValueFuncSwapId atom.id) id
  have hCode' : ctx ⊢ CodeAtomLoaded stdFuncValueFuncSwapCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_stdFuncValueFuncSwap_match hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded stdFuncValueFuncSwapCanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_stdFuncValueFuncSwap_match hMatch)
  let entry := pl.atomAddr atom.id
  let maxCallee := max cloneStack destroyStack
  let symAddr : SymId → BitVec 64 := fun s => if s = 10 then entry else 0#64
  let stackOf : SymId → Nat := fun s => if s = 10 then 64 + maxCallee else 0
  let cloneV4 : V4CallSpec SepProp :=
    mkV4GprSpec 1 2 0
      (fun xs => match xs with
        | [src, dst] => ptsToU64 src dqObj1 vt1 ∗ sboRest1 src ∗ dstBufPre dst
        | _ => ⌜False⌝)
      (fun xs _ => match xs with
        | [src, dst] => ptsToU64 src dqObj1 vt1 ∗ sboRest1 src ∗ dstBufPost dst
        | _ => ⌜False⌝)
  let destroyV4 : V4CallSpec SepProp :=
    mkV4GprSpec 2 1 0
      (fun xs => match xs with
        | [src] => ptsToU64 src dqObj1 vt1 ∗ sboRest1 src
        | _ => ⌜False⌝)
      (fun xs _ => match xs with
        | [src] => destroyed1 src
        | _ => ⌜False⌝)
  let ext0 := Arm64EnvCtx.empty symAddr stdFuncValueFuncSwap_ccTable
  let ext1 := ext0.withCallInd clone1 1 cloneV4
  let ext := ext1.withCallInd destroy1 2 destroyV4
  have hCloneFn : ctx ⊢ FnSpecAt onExit clone1
      (V4CallSpec.toCallSpec (CallSig.c 2 0 cloneStack .sysv) cloneV4) := by
    refine abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 2 0 0 0 false)
      (stackNeed := cloneStack) (flavor := .sysv)
      (abiSpec := stdFuncSboCloneSpec vt1 dqObj1 sboRest1 dstBufPre dstBufPost cloneStack)
      (v4Spec := cloneV4) rfl (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hClone
  have hDestroyFn : ctx ⊢ FnSpecAt onExit destroy1
      (V4CallSpec.toCallSpec (CallSig.c 1 0 destroyStack .sysv) destroyV4) := by
    refine abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 1 0 0 0 false)
      (stackNeed := destroyStack) (flavor := .sysv)
      (abiSpec := stdFuncSboDestroySpec vt1 dqObj1 sboRest1 destroyed1 destroyStack)
      (v4Spec := destroyV4) rfl (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hDestroy
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_empty symAddr stdFuncValueFuncSwap_ccTable stackOf
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 10) ctx envCtx
        (aapcs64CallConv 2 0 0 0 false) (stackOf 10) .sysv stdFuncValueFuncSwap_l1 := by
    intro envCtx _ hInd _ _
    have hLo := arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit
      stdFuncValueFuncSwapCanonAtom pl' ctx stdFuncValueFuncSwap_ccTable stdFuncValueFuncSwap_cc
      stdFuncValueFuncSwap_hints stdFuncValueFuncSwap_l1 envCtx maxCallee (fun _ => 0)
      (by rfl) (fun _ hl => hl) hCode' hVen' stdFuncValueFuncSwap_atom_ok
      stdFuncValueFuncSwap_no_tpidr
      (by intro d h; cases h)
      (by intro d _ _ _ h; cases h)
      (hIndCalls := fun desc calleeCc targetPc sp hMem hLk hCallInd => by
        rw [hInd] at hCallInd
        have hTail := swap_indCall_isTail_false desc hMem
        have hFlav := swap_indCall_flavor_sysv desc hMem
        rw [hTail, hFlav]
        dsimp only [ext, ext1, ext0, Arm64EnvCtx.withCallInd, Arm64EnvCtx.empty] at hCallInd
        rcases hCallInd with ⟨rfl, hCcId, rfl⟩ | ⟨rfl, hCcId, rfl⟩ | hFalse
        · rw [hCcId, swap_lk2] at hLk; injection hLk with hCc; subst hCc
          exact ⟨destroyStack, CallSig.c 1 0 destroyStack .sysv, by
            simp only [Bool.false_eq_true, ↓reduceIte, maxCallee]; omega, rfl, hDestroyFn⟩
        · rw [hCcId, swap_lk1] at hLk; injection hLk with hCc; subst hCc
          exact ⟨cloneStack, CallSig.c 2 0 cloneStack .sysv, by
            simp only [Bool.false_eq_true, ↓reduceIte, maxCallee]; omega, rfl, hCloneFn⟩
        · exact False.elim hFalse)
    have hEntryEq : pl'.atomAddr stdFuncValueFuncSwapCanonAtom.id = ext.symAddr 10 :=
      swap_pull_atomAddr pl atom.id
    have hSnEq : stdFuncValueFuncSwap_hints.frameSize + maxCallee = stackOf 10 := by
      rw [swap_frame_eq]; simp [stackOf]
    simpa [hEntryEq, swap_cc_eq, hSnEq] using hLo.forget
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 10) (ccId := 0) (nArgs := 2) (nRets := 0) (sn := 64 + maxCallee)
    (fn := stdFuncValueFuncSwap_l1)
    (spec := stdFuncSwapSboLeftCallSpec vt1 clone1 destroy1 f2 sboRest1 destroyed1 dstBufPre
      dstBufPost cloneStack destroyStack dqObj1 dqVt1)
    hExt swap_lk0 rfl (by simp [stackOf]) hLower ?_
  intro args
  cases args with
  | nil => exact pure_elim False.elim
  | cons a0 tl0 =>
    cases a0 <;> try exact pure_elim False.elim
    rename_i w0 p1
    cases w0 <;> try exact pure_elim False.elim
    cases tl0 with
    | nil => exact pure_elim False.elim
    | cons a1 tl1 =>
      cases a1 <;> try exact pure_elim False.elim
      rename_i w1 p2
      cases w1 <;> try exact pure_elim False.elim
      cases tl1 with
      | cons _ _ => exact pure_elim False.elim
      | nil =>
        change (⌜f2 ≠ p2⌝ ∗
          ptsToU64 p1 dqObj1 vt1 ∗
          sboRest1 p1 ∗
          ptsToU64 (p1 + 32#64) .full p1 ∗
          dstBufPre p2 ∗
          ptsToU64 (p2 + 32#64) .full f2 ∗
          ptsToU64 (vt1 + 24#64) dqVt1 clone1 ∗
          ptsToU64 (vt1 + 32#64) dqVt1 destroy1) ⊢ _
        refine pure_sepConj_elim_left fun hF2 => ?_
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 (p1 + 32#64) .full p1 ∗ ptsToU64 (p2 + 32#64) .full f2) ∗
          (ptsToU64 p1 dqObj1 vt1 ∗ sboRest1 p1 ∗ dstBufPre p2 ∗
            ptsToU64 (vt1 + 24#64) dqVt1 clone1 ∗ ptsToU64 (vt1 + 32#64) dqVt1 destroy1)) ?_
        refine Entails.trans (sepConj_mono_left _ ptsToU64_add32_ne) ?_
        refine Entails.trans (by sep_perm : _ ⊢ ⌜p1 ≠ p2⌝ ∗ _) ?_
        refine pure_sepConj_elim_left fun hNe => ?_
        prog_inline; intro ab _
        prog_steps_block
        have h1 : ((p2 - p1) == 0#64) = false := sub_beq_zero_false_of_ne (Ne.symm hNe)
        have h3 : ((f2 - p2) == 0#64) = false := sub_beq_zero_false_of_ne hF2
        simp only [h1, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        simp only [BitVec.sub_self, beq_self_eq_true, ↓reduceIte]
        prog_steps_block
        simp only [h3, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        have hIndClone : (progArch arm64V4Arch .erased
            (MidProg.add MidProg.empty 10 { fn := stdFuncValueFuncSwap_l1, cc := 0 })
            ext { tlsBase := 0#64 } (fun o _ => onExit o)).hasCallInd ext clone1 1 cloneV4 :=
          Or.inr (Arm64EnvCtx.withCallInd_hasCallInd_self _ _ _ _)
        prog_ind_call! hIndClone
        intro cloneRets
        cases cloneRets with
        | cons _ _ => change ⌜False⌝ ∗ _ ⊢ _; exact pure_sepConj_elim_left False.elim
        | nil =>
          dsimp only [cloneV4, mkV4GprSpec, matchGprList]
          prog_steps_block
          have hIndDestroy : (progArch arm64V4Arch .erased
              (MidProg.add MidProg.empty 10 { fn := stdFuncValueFuncSwap_l1, cc := 0 })
              ext { tlsBase := 0#64 } (fun o _ => onExit o)).hasCallInd ext destroy1 2 destroyV4 :=
            Arm64EnvCtx.withCallInd_hasCallInd_self _ _ _ _
          prog_ind_call! hIndDestroy
          intro destroyRets
          cases destroyRets with
          | cons _ _ => change ⌜False⌝ ∗ _ ⊢ _; exact pure_sepConj_elim_left False.elim
          | nil =>
            dsimp only [destroyV4, mkV4GprSpec, matchGprList]
            prog_steps_block
            prog_steps_block
            prog_steps
            change _ ⊢ |==> (midAllocaRes arm64V4Arch.logic stdFuncValueFuncSwap_l1.allocas ab ∗
              (destroyed1 p1 ∗
                ptsToU64 (p1 + 32#64) .full f2 ∗
                dstBufPost p2 ∗
                ptsToU64 (p2 + 32#64) .full p2 ∗
                ptsToU64 (vt1 + 24#64) dqVt1 clone1 ∗
                ptsToU64 (vt1 + 32#64) dqVt1 destroy1))
            refine Entails.trans ?_ (bupd_intro _)
            sep_frame

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` contract for `__value_func::swap(p1, p2)`
    when `p1` is SBO and `p2` is non-SBO. -/
theorem libcxx_stdFunc_swap_sbo_left_abi_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom}
    {vt1 clone1 destroy1 f2 : BitVec 64}
    {sboRest1 destroyed1 dstBufPre dstBufPost : BitVec 64 → SepProp}
    {cloneStack destroyStack : Nat} {dqObj1 dqVt1 : Dfrac}
    (hMatch : isStdFuncValueFuncSwapAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hClone : AbiCallOk onExit clone1 ctx
      (stdFuncSboCloneSpec vt1 dqObj1 sboRest1 dstBufPre dstBufPost cloneStack))
    (hDestroy : AbiCallOk onExit destroy1 ctx
      (stdFuncSboDestroySpec vt1 dqObj1 sboRest1 destroyed1 destroyStack)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (stdFuncSwapSboLeftSpec vt1 clone1 destroy1 f2 sboRest1 destroyed1 dstBufPre dstBufPost
        cloneStack destroyStack dqObj1 dqVt1) :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_stdFunc_swap_sbo_left_fnSpecAt hMatch hCode hVen hClone hDestroy)

/-! ## 5. Non-SBO-Left / SBO-Right (`f1 ≠ p1 ∧ f2 = p2`) -/

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` contract for `__value_func::swap(p1, p2)`
    when `p1` is non-SBO (`f1 ≠ p1`) and `p2` is SBO (`__f_ = p2`). -/
theorem libcxx_stdFunc_swap_sbo_right_fnSpecAt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom}
    {vt2 clone2 destroy2 f1 : BitVec 64}
    {sboRest2 destroyed2 dstBufPre dstBufPost : BitVec 64 → SepProp}
    {cloneStack destroyStack : Nat} {dqObj2 dqVt2 : Dfrac}
    (hMatch : isStdFuncValueFuncSwapAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hClone : AbiCallOk onExit clone2 ctx
      (stdFuncSboCloneSpec vt2 dqObj2 sboRest2 dstBufPre dstBufPost cloneStack))
    (hDestroy : AbiCallOk onExit destroy2 ctx
      (stdFuncSboDestroySpec vt2 dqObj2 sboRest2 destroyed2 destroyStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (stdFuncSwapSboRightCallSpec vt2 clone2 destroy2 f1 sboRest2 destroyed2 dstBufPre dstBufPost
        cloneStack destroyStack dqObj2 dqVt2) := by
  let pl' := pullPlacement0 pl (stdFuncIdMap1 canonStdFuncValueFuncSwapId atom.id) id
  have hCode' : ctx ⊢ CodeAtomLoaded stdFuncValueFuncSwapCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_stdFuncValueFuncSwap_match hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded stdFuncValueFuncSwapCanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_stdFuncValueFuncSwap_match hMatch)
  let entry := pl.atomAddr atom.id
  let maxCallee := max cloneStack destroyStack
  let symAddr : SymId → BitVec 64 := fun s => if s = 10 then entry else 0#64
  let stackOf : SymId → Nat := fun s => if s = 10 then 64 + maxCallee else 0
  let cloneV4 : V4CallSpec SepProp :=
    mkV4GprSpec 1 2 0
      (fun xs => match xs with
        | [src, dst] => ptsToU64 src dqObj2 vt2 ∗ sboRest2 src ∗ dstBufPre dst
        | _ => ⌜False⌝)
      (fun xs _ => match xs with
        | [src, dst] => ptsToU64 src dqObj2 vt2 ∗ sboRest2 src ∗ dstBufPost dst
        | _ => ⌜False⌝)
  let destroyV4 : V4CallSpec SepProp :=
    mkV4GprSpec 2 1 0
      (fun xs => match xs with
        | [src] => ptsToU64 src dqObj2 vt2 ∗ sboRest2 src
        | _ => ⌜False⌝)
      (fun xs _ => match xs with
        | [src] => destroyed2 src
        | _ => ⌜False⌝)
  let ext0 := Arm64EnvCtx.empty symAddr stdFuncValueFuncSwap_ccTable
  let ext1 := ext0.withCallInd clone2 1 cloneV4
  let ext := ext1.withCallInd destroy2 2 destroyV4
  have hCloneFn : ctx ⊢ FnSpecAt onExit clone2
      (V4CallSpec.toCallSpec (CallSig.c 2 0 cloneStack .sysv) cloneV4) := by
    refine abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 2 0 0 0 false)
      (stackNeed := cloneStack) (flavor := .sysv)
      (abiSpec := stdFuncSboCloneSpec vt2 dqObj2 sboRest2 dstBufPre dstBufPost cloneStack)
      (v4Spec := cloneV4) rfl (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hClone
  have hDestroyFn : ctx ⊢ FnSpecAt onExit destroy2
      (V4CallSpec.toCallSpec (CallSig.c 1 0 destroyStack .sysv) destroyV4) := by
    refine abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 1 0 0 0 false)
      (stackNeed := destroyStack) (flavor := .sysv)
      (abiSpec := stdFuncSboDestroySpec vt2 dqObj2 sboRest2 destroyed2 destroyStack)
      (v4Spec := destroyV4) rfl (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hDestroy
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_empty symAddr stdFuncValueFuncSwap_ccTable stackOf
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 10) ctx envCtx
        (aapcs64CallConv 2 0 0 0 false) (stackOf 10) .sysv stdFuncValueFuncSwap_l1 := by
    intro envCtx _ hInd _ _
    have hLo := arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit
      stdFuncValueFuncSwapCanonAtom pl' ctx stdFuncValueFuncSwap_ccTable stdFuncValueFuncSwap_cc
      stdFuncValueFuncSwap_hints stdFuncValueFuncSwap_l1 envCtx maxCallee (fun _ => 0)
      (by rfl) (fun _ hl => hl) hCode' hVen' stdFuncValueFuncSwap_atom_ok
      stdFuncValueFuncSwap_no_tpidr
      (by intro d h; cases h)
      (by intro d _ _ _ h; cases h)
      (hIndCalls := fun desc calleeCc targetPc sp hMem hLk hCallInd => by
        rw [hInd] at hCallInd
        have hTail := swap_indCall_isTail_false desc hMem
        have hFlav := swap_indCall_flavor_sysv desc hMem
        rw [hTail, hFlav]
        dsimp only [ext, ext1, ext0, Arm64EnvCtx.withCallInd, Arm64EnvCtx.empty] at hCallInd
        rcases hCallInd with ⟨rfl, hCcId, rfl⟩ | ⟨rfl, hCcId, rfl⟩ | hFalse
        · rw [hCcId, swap_lk2] at hLk; injection hLk with hCc; subst hCc
          exact ⟨destroyStack, CallSig.c 1 0 destroyStack .sysv, by
            simp only [Bool.false_eq_true, ↓reduceIte, maxCallee]; omega, rfl, hDestroyFn⟩
        · rw [hCcId, swap_lk1] at hLk; injection hLk with hCc; subst hCc
          exact ⟨cloneStack, CallSig.c 2 0 cloneStack .sysv, by
            simp only [Bool.false_eq_true, ↓reduceIte, maxCallee]; omega, rfl, hCloneFn⟩
        · exact False.elim hFalse)
    have hEntryEq : pl'.atomAddr stdFuncValueFuncSwapCanonAtom.id = ext.symAddr 10 :=
      swap_pull_atomAddr pl atom.id
    have hSnEq : stdFuncValueFuncSwap_hints.frameSize + maxCallee = stackOf 10 := by
      rw [swap_frame_eq]; simp [stackOf]
    simpa [hEntryEq, swap_cc_eq, hSnEq] using hLo.forget
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 10) (ccId := 0) (nArgs := 2) (nRets := 0) (sn := 64 + maxCallee)
    (fn := stdFuncValueFuncSwap_l1)
    (spec := stdFuncSwapSboRightCallSpec vt2 clone2 destroy2 f1 sboRest2 destroyed2 dstBufPre
      dstBufPost cloneStack destroyStack dqObj2 dqVt2)
    hExt swap_lk0 rfl (by simp [stackOf]) hLower ?_
  intro args
  cases args with
  | nil => exact pure_elim False.elim
  | cons a0 tl0 =>
    cases a0 <;> try exact pure_elim False.elim
    rename_i w0 p1
    cases w0 <;> try exact pure_elim False.elim
    cases tl0 with
    | nil => exact pure_elim False.elim
    | cons a1 tl1 =>
      cases a1 <;> try exact pure_elim False.elim
      rename_i w1 p2
      cases w1 <;> try exact pure_elim False.elim
      cases tl1 with
      | cons _ _ => exact pure_elim False.elim
      | nil =>
        change (⌜f1 ≠ p1⌝ ∗
          dstBufPre p1 ∗
          ptsToU64 (p1 + 32#64) .full f1 ∗
          ptsToU64 p2 dqObj2 vt2 ∗
          sboRest2 p2 ∗
          ptsToU64 (p2 + 32#64) .full p2 ∗
          ptsToU64 (vt2 + 24#64) dqVt2 clone2 ∗
          ptsToU64 (vt2 + 32#64) dqVt2 destroy2) ⊢ _
        refine pure_sepConj_elim_left fun hF1 => ?_
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 (p1 + 32#64) .full f1 ∗ ptsToU64 (p2 + 32#64) .full p2) ∗
          (dstBufPre p1 ∗ ptsToU64 p2 dqObj2 vt2 ∗ sboRest2 p2 ∗
            ptsToU64 (vt2 + 24#64) dqVt2 clone2 ∗ ptsToU64 (vt2 + 32#64) dqVt2 destroy2)) ?_
        refine Entails.trans (sepConj_mono_left _ ptsToU64_add32_ne) ?_
        refine Entails.trans (by sep_perm : _ ⊢ ⌜p1 ≠ p2⌝ ∗ _) ?_
        refine pure_sepConj_elim_left fun hNe => ?_
        prog_inline; intro ab _
        prog_steps_block
        have h1 : ((p2 - p1) == 0#64) = false := sub_beq_zero_false_of_ne (Ne.symm hNe)
        have h2 : ((f1 - p1) == 0#64) = false := sub_beq_zero_false_of_ne hF1
        simp only [h1, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        simp only [h2, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        simp only [BitVec.sub_self, beq_self_eq_true, ↓reduceIte]
        prog_steps_block
        have hIndClone : (progArch arm64V4Arch .erased
            (MidProg.add MidProg.empty 10 { fn := stdFuncValueFuncSwap_l1, cc := 0 })
            ext { tlsBase := 0#64 } (fun o _ => onExit o)).hasCallInd ext clone2 1 cloneV4 :=
          Or.inr (Arm64EnvCtx.withCallInd_hasCallInd_self _ _ _ _)
        prog_ind_call! hIndClone
        intro cloneRets
        cases cloneRets with
        | cons _ _ => change ⌜False⌝ ∗ _ ⊢ _; exact pure_sepConj_elim_left False.elim
        | nil =>
          dsimp only [cloneV4, mkV4GprSpec, matchGprList]
          prog_steps_block
          have hIndDestroy : (progArch arm64V4Arch .erased
              (MidProg.add MidProg.empty 10 { fn := stdFuncValueFuncSwap_l1, cc := 0 })
              ext { tlsBase := 0#64 } (fun o _ => onExit o)).hasCallInd ext destroy2 2 destroyV4 :=
            Arm64EnvCtx.withCallInd_hasCallInd_self _ _ _ _
          prog_ind_call! hIndDestroy
          intro destroyRets
          cases destroyRets with
          | cons _ _ => change ⌜False⌝ ∗ _ ⊢ _; exact pure_sepConj_elim_left False.elim
          | nil =>
            dsimp only [destroyV4, mkV4GprSpec, matchGprList]
            prog_steps_block
            prog_steps
            change _ ⊢ |==> (midAllocaRes arm64V4Arch.logic stdFuncValueFuncSwap_l1.allocas ab ∗
              (dstBufPost p1 ∗
                ptsToU64 (p1 + 32#64) .full p1 ∗
                destroyed2 p2 ∗
                ptsToU64 (p2 + 32#64) .full f1 ∗
                ptsToU64 (vt2 + 24#64) dqVt2 clone2 ∗
                ptsToU64 (vt2 + 32#64) dqVt2 destroy2))
            refine Entails.trans ?_ (bupd_intro _)
            sep_frame

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` contract for `__value_func::swap(p1, p2)`
    when `p1` is non-SBO and `p2` is SBO. -/
theorem libcxx_stdFunc_swap_sbo_right_abi_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom}
    {vt2 clone2 destroy2 f1 : BitVec 64}
    {sboRest2 destroyed2 dstBufPre dstBufPost : BitVec 64 → SepProp}
    {cloneStack destroyStack : Nat} {dqObj2 dqVt2 : Dfrac}
    (hMatch : isStdFuncValueFuncSwapAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hClone : AbiCallOk onExit clone2 ctx
      (stdFuncSboCloneSpec vt2 dqObj2 sboRest2 dstBufPre dstBufPost cloneStack))
    (hDestroy : AbiCallOk onExit destroy2 ctx
      (stdFuncSboDestroySpec vt2 dqObj2 sboRest2 destroyed2 destroyStack)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (stdFuncSwapSboRightSpec vt2 clone2 destroy2 f1 sboRest2 destroyed2 dstBufPre dstBufPost
        cloneStack destroyStack dqObj2 dqVt2) :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_stdFunc_swap_sbo_right_fnSpecAt hMatch hCode hVen hClone hDestroy)

/-! ## 6. SBO-Both (`f1 = p1 ∧ f2 = p2`, 3-Way Stack-Temp Swap) -/

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` contract for `__value_func::swap(p1, p2)`
    when both `p1` and `p2` are SBO (`__f_ = p1` and `__f_ = p2`). Supports both same-type
    (`vt1 = vt2`, `clone1 = clone2`, `destroy1 = destroy2`) and distinct-type SBO targets. -/
theorem libcxx_stdFunc_swap_sbo_both_fnSpecAt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom}
    {vt1 clone1 destroy1 vt2 clone2 destroy2 : BitVec 64}
    {sboRest1 sboRest2 : BitVec 64 → SepProp}
    {clone1Stack destroy1Stack clone2Stack destroy2Stack : Nat}
    (hMatch : isStdFuncValueFuncSwapAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hClone1 : AbiCallOk onExit clone1 ctx
      (stdFuncSboCloneSpec vt1 .full sboRest1
        (fun dst => ptsToUninit dst 32)
        (fun dst => ptsToU64 dst .full vt1 ∗ sboRest1 dst)
        clone1Stack))
    (hDestroy1 : AbiCallOk onExit destroy1 ctx
      (stdFuncSboDestroySpec vt1 .full sboRest1 (fun src => ptsToUninit src 32) destroy1Stack))
    (hClone2 : AbiCallOk onExit clone2 ctx
      (stdFuncSboCloneSpec vt2 .full sboRest2
        (fun dst => ptsToUninit dst 32)
        (fun dst => ptsToU64 dst .full vt2 ∗ sboRest2 dst)
        clone2Stack))
    (hDestroy2 : AbiCallOk onExit destroy2 ctx
      (stdFuncSboDestroySpec vt2 .full sboRest2 (fun src => ptsToUninit src 32) destroy2Stack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (stdFuncSwapSboBothCallSpec vt1 clone1 destroy1 vt2 clone2 destroy2 sboRest1 sboRest2
        clone1Stack destroy1Stack clone2Stack destroy2Stack) := by
  let pl' := pullPlacement0 pl (stdFuncIdMap1 canonStdFuncValueFuncSwapId atom.id) id
  have hCode' : ctx ⊢ CodeAtomLoaded stdFuncValueFuncSwapCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_stdFuncValueFuncSwap_match hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded stdFuncValueFuncSwapCanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_stdFuncValueFuncSwap_match hMatch)
  let entry := pl.atomAddr atom.id
  let maxCallee := max (max clone1Stack destroy1Stack) (max clone2Stack destroy2Stack)
  let symAddr : SymId → BitVec 64 := fun s => if s = 10 then entry else 0#64
  let stackOf : SymId → Nat := fun s => if s = 10 then 64 + maxCallee else 0
  let clone1V4 : V4CallSpec SepProp :=
    mkV4GprSpec 1 2 0
      (fun xs => match xs with
        | [src, dst] => ptsToU64 src .full vt1 ∗ sboRest1 src ∗ ptsToUninit dst 32
        | _ => ⌜False⌝)
      (fun xs _ => match xs with
        | [src, dst] => ptsToU64 src .full vt1 ∗ sboRest1 src ∗ (ptsToU64 dst .full vt1 ∗ sboRest1 dst)
        | _ => ⌜False⌝)
  let destroy1V4 : V4CallSpec SepProp :=
    mkV4GprSpec 2 1 0
      (fun xs => match xs with
        | [src] => ptsToU64 src .full vt1 ∗ sboRest1 src
        | _ => ⌜False⌝)
      (fun xs _ => match xs with
        | [src] => ptsToUninit src 32
        | _ => ⌜False⌝)
  let clone2V4 : V4CallSpec SepProp :=
    mkV4GprSpec 1 2 0
      (fun xs => match xs with
        | [src, dst] => ptsToU64 src .full vt2 ∗ sboRest2 src ∗ ptsToUninit dst 32
        | _ => ⌜False⌝)
      (fun xs _ => match xs with
        | [src, dst] => ptsToU64 src .full vt2 ∗ sboRest2 src ∗ (ptsToU64 dst .full vt2 ∗ sboRest2 dst)
        | _ => ⌜False⌝)
  let destroy2V4 : V4CallSpec SepProp :=
    mkV4GprSpec 2 1 0
      (fun xs => match xs with
        | [src] => ptsToU64 src .full vt2 ∗ sboRest2 src
        | _ => ⌜False⌝)
      (fun xs _ => match xs with
        | [src] => ptsToUninit src 32
        | _ => ⌜False⌝)
  let ext0 := Arm64EnvCtx.empty symAddr stdFuncValueFuncSwap_ccTable
  let ext1 := ext0.withCallInd clone1 1 clone1V4
  let ext2 := ext1.withCallInd destroy1 2 destroy1V4
  let ext3 := ext2.withCallInd clone2 1 clone2V4
  let ext := ext3.withCallInd destroy2 2 destroy2V4
  have hClone1Fn : ctx ⊢ FnSpecAt onExit clone1
      (V4CallSpec.toCallSpec (CallSig.c 2 0 clone1Stack .sysv) clone1V4) :=
    abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 2 0 0 0 false)
      (stackNeed := clone1Stack) (flavor := .sysv)
      (abiSpec := stdFuncSboCloneSpec vt1 .full sboRest1
        (fun dst => ptsToUninit dst 32)
        (fun dst => ptsToU64 dst .full vt1 ∗ sboRest1 dst) clone1Stack)
      (v4Spec := clone1V4) rfl (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hClone1
  have hDestroy1Fn : ctx ⊢ FnSpecAt onExit destroy1
      (V4CallSpec.toCallSpec (CallSig.c 1 0 destroy1Stack .sysv) destroy1V4) :=
    abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 1 0 0 0 false)
      (stackNeed := destroy1Stack) (flavor := .sysv)
      (abiSpec := stdFuncSboDestroySpec vt1 .full sboRest1 (fun src => ptsToUninit src 32) destroy1Stack)
      (v4Spec := destroy1V4) rfl (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hDestroy1
  have hClone2Fn : ctx ⊢ FnSpecAt onExit clone2
      (V4CallSpec.toCallSpec (CallSig.c 2 0 clone2Stack .sysv) clone2V4) :=
    abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 2 0 0 0 false)
      (stackNeed := clone2Stack) (flavor := .sysv)
      (abiSpec := stdFuncSboCloneSpec vt2 .full sboRest2
        (fun dst => ptsToUninit dst 32)
        (fun dst => ptsToU64 dst .full vt2 ∗ sboRest2 dst) clone2Stack)
      (v4Spec := clone2V4) rfl (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hClone2
  have hDestroy2Fn : ctx ⊢ FnSpecAt onExit destroy2
      (V4CallSpec.toCallSpec (CallSig.c 1 0 destroy2Stack .sysv) destroy2V4) :=
    abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 1 0 0 0 false)
      (stackNeed := destroy2Stack) (flavor := .sysv)
      (abiSpec := stdFuncSboDestroySpec vt2 .full sboRest2 (fun src => ptsToUninit src 32) destroy2Stack)
      (v4Spec := destroy2V4) rfl (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hDestroy2
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_empty symAddr stdFuncValueFuncSwap_ccTable stackOf
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 10) ctx envCtx
        (aapcs64CallConv 2 0 0 0 false) (stackOf 10) .sysv stdFuncValueFuncSwap_l1 := by
    intro envCtx _ hInd _ _
    have hLo := arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit
      stdFuncValueFuncSwapCanonAtom pl' ctx stdFuncValueFuncSwap_ccTable stdFuncValueFuncSwap_cc
      stdFuncValueFuncSwap_hints stdFuncValueFuncSwap_l1 envCtx maxCallee (fun _ => 0)
      (by rfl) (fun _ hl => hl) hCode' hVen' stdFuncValueFuncSwap_atom_ok
      stdFuncValueFuncSwap_no_tpidr
      (by intro d h; cases h)
      (by intro d _ _ _ h; cases h)
      (hIndCalls := fun desc calleeCc targetPc sp hMem hLk hCallInd => by
        rw [hInd] at hCallInd
        have hTail := swap_indCall_isTail_false desc hMem
        have hFlav := swap_indCall_flavor_sysv desc hMem
        rw [hTail, hFlav]
        dsimp only [ext, ext3, ext2, ext1, ext0, Arm64EnvCtx.withCallInd, Arm64EnvCtx.empty] at hCallInd
        rcases hCallInd with ⟨rfl, hCcId, rfl⟩ | ⟨rfl, hCcId, rfl⟩ | ⟨rfl, hCcId, rfl⟩ | ⟨rfl, hCcId, rfl⟩ | hFalse
        · rw [hCcId, swap_lk2] at hLk; injection hLk with hCc; subst hCc
          exact ⟨destroy2Stack, CallSig.c 1 0 destroy2Stack .sysv, by
            simp only [Bool.false_eq_true, ↓reduceIte, maxCallee]; omega, rfl, hDestroy2Fn⟩
        · rw [hCcId, swap_lk1] at hLk; injection hLk with hCc; subst hCc
          exact ⟨clone2Stack, CallSig.c 2 0 clone2Stack .sysv, by
            simp only [Bool.false_eq_true, ↓reduceIte, maxCallee]; omega, rfl, hClone2Fn⟩
        · rw [hCcId, swap_lk2] at hLk; injection hLk with hCc; subst hCc
          exact ⟨destroy1Stack, CallSig.c 1 0 destroy1Stack .sysv, by
            simp only [Bool.false_eq_true, ↓reduceIte, maxCallee]; omega, rfl, hDestroy1Fn⟩
        · rw [hCcId, swap_lk1] at hLk; injection hLk with hCc; subst hCc
          exact ⟨clone1Stack, CallSig.c 2 0 clone1Stack .sysv, by
            simp only [Bool.false_eq_true, ↓reduceIte, maxCallee]; omega, rfl, hClone1Fn⟩
        · exact False.elim hFalse)
    have hEntryEq : pl'.atomAddr stdFuncValueFuncSwapCanonAtom.id = ext.symAddr 10 :=
      swap_pull_atomAddr pl atom.id
    have hSnEq : stdFuncValueFuncSwap_hints.frameSize + maxCallee = stackOf 10 := by
      rw [swap_frame_eq]; simp [stackOf]
    simpa [hEntryEq, swap_cc_eq, hSnEq] using hLo.forget
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 10) (ccId := 0) (nArgs := 2) (nRets := 0) (sn := 64 + maxCallee)
    (fn := stdFuncValueFuncSwap_l1)
    (spec := stdFuncSwapSboBothCallSpec vt1 clone1 destroy1 vt2 clone2 destroy2 sboRest1 sboRest2
      clone1Stack destroy1Stack clone2Stack destroy2Stack)
    hExt swap_lk0 rfl (by simp [stackOf]) hLower ?_
  intro args
  cases args with
  | nil => exact pure_elim False.elim
  | cons a0 tl0 =>
    cases a0 <;> try exact pure_elim False.elim
    rename_i w0 p1
    cases w0 <;> try exact pure_elim False.elim
    cases tl0 with
    | nil => exact pure_elim False.elim
    | cons a1 tl1 =>
      cases a1 <;> try exact pure_elim False.elim
      rename_i w1 p2
      cases w1 <;> try exact pure_elim False.elim
      cases tl1 with
      | cons _ _ => exact pure_elim False.elim
      | nil =>
        change (ptsToU64 p1 .full vt1 ∗
          sboRest1 p1 ∗
          ptsToU64 (p1 + 32#64) .full p1 ∗
          ptsToU64 p2 .full vt2 ∗
          sboRest2 p2 ∗
          ptsToU64 (p2 + 32#64) .full p2 ∗
          ptsToU64 (vt1 + 24#64) .discarded clone1 ∗
          ptsToU64 (vt1 + 32#64) .discarded destroy1 ∗
          ptsToU64 (vt2 + 24#64) .discarded clone2 ∗
          ptsToU64 (vt2 + 32#64) .discarded destroy2) ⊢ _
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 (p1 + 32#64) .full p1 ∗ ptsToU64 (p2 + 32#64) .full p2) ∗
          (ptsToU64 p1 .full vt1 ∗ sboRest1 p1 ∗
            ptsToU64 p2 .full vt2 ∗ sboRest2 p2 ∗
            ptsToU64 (vt1 + 24#64) .discarded clone1 ∗
            ptsToU64 (vt1 + 32#64) .discarded destroy1 ∗
            ptsToU64 (vt2 + 24#64) .discarded clone2 ∗
            ptsToU64 (vt2 + 32#64) .discarded destroy2)) ?_
        refine Entails.trans (sepConj_mono_left _ ptsToU64_add32_ne) ?_
        refine Entails.trans (by sep_perm : _ ⊢ ⌜p1 ≠ p2⌝ ∗ _) ?_
        refine pure_sepConj_elim_left fun hNe => ?_
        prog_inline; intro ab _
        change _ ∗ (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗ emp) ⊢ _
        refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ _) ?_
        refine pure_sepConj_elim_left fun hAb0 => ?_
        prog_steps_block
        have h1 : ((p2 - p1) == 0#64) = false := sub_beq_zero_false_of_ne (Ne.symm hNe)
        simp only [h1, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        simp only [BitVec.sub_self, beq_self_eq_true, ↓reduceIte]
        prog_steps_block
        simp only [BitVec.sub_self, beq_self_eq_true, ↓reduceIte]
        prog_steps_block
        have hIndClone1 : (progArch arm64V4Arch .erased
            (MidProg.add MidProg.empty 10 { fn := stdFuncValueFuncSwap_l1, cc := 0 })
            ext { tlsBase := 0#64 } (fun o _ => onExit o)).hasCallInd ext clone1 1 clone1V4 :=
          Or.inr (Or.inr (Or.inr (Arm64EnvCtx.withCallInd_hasCallInd_self _ _ _ _)))
        have hIndDestroy1 : (progArch arm64V4Arch .erased
            (MidProg.add MidProg.empty 10 { fn := stdFuncValueFuncSwap_l1, cc := 0 })
            ext { tlsBase := 0#64 } (fun o _ => onExit o)).hasCallInd ext destroy1 2 destroy1V4 :=
          Or.inr (Or.inr (Arm64EnvCtx.withCallInd_hasCallInd_self _ _ _ _))
        have hIndClone2 : (progArch arm64V4Arch .erased
            (MidProg.add MidProg.empty 10 { fn := stdFuncValueFuncSwap_l1, cc := 0 })
            ext { tlsBase := 0#64 } (fun o _ => onExit o)).hasCallInd ext clone2 1 clone2V4 :=
          Or.inr (Arm64EnvCtx.withCallInd_hasCallInd_self _ _ _ _)
        have hIndDestroy2 : (progArch arm64V4Arch .erased
            (MidProg.add MidProg.empty 10 { fn := stdFuncValueFuncSwap_l1, cc := 0 })
            ext { tlsBase := 0#64 } (fun o _ => onExit o)).hasCallInd ext destroy2 2 destroy2V4 :=
          Arm64EnvCtx.withCallInd_hasCallInd_self _ _ _ _
        prog_ind_call! hIndClone1
        intro r1; cases r1 with
        | cons _ _ => change ⌜False⌝ ∗ _ ⊢ _; exact pure_sepConj_elim_left False.elim
        | nil =>
          dsimp only [clone1V4, mkV4GprSpec, matchGprList]
          prog_steps_block
          prog_ind_call! hIndDestroy1
          intro r2; cases r2 with
          | cons _ _ => change ⌜False⌝ ∗ _ ⊢ _; exact pure_sepConj_elim_left False.elim
          | nil =>
            dsimp only [destroy1V4, mkV4GprSpec, matchGprList]
            prog_steps_block
            prog_ind_call! hIndClone2
            intro r3; cases r3 with
            | cons _ _ => change ⌜False⌝ ∗ _ ⊢ _; exact pure_sepConj_elim_left False.elim
            | nil =>
              dsimp only [clone2V4, mkV4GprSpec, matchGprList]
              prog_steps_block
              prog_ind_call! hIndDestroy2
              intro r4; cases r4 with
              | cons _ _ => change ⌜False⌝ ∗ _ ⊢ _; exact pure_sepConj_elim_left False.elim
              | nil =>
                dsimp only [destroy2V4, mkV4GprSpec, matchGprList]
                prog_steps_block
                prog_ind_call! hIndClone1
                intro r5; cases r5 with
                | cons _ _ => change ⌜False⌝ ∗ _ ⊢ _; exact pure_sepConj_elim_left False.elim
                | nil =>
                  dsimp only [clone1V4, mkV4GprSpec, matchGprList]
                  prog_steps_block
                  prog_ind_call! hIndDestroy1
                  intro r6; cases r6 with
                  | cons _ _ => change ⌜False⌝ ∗ _ ⊢ _; exact pure_sepConj_elim_left False.elim
                  | nil =>
                    dsimp only [destroy1V4, mkV4GprSpec, matchGprList]
                    prog_steps_block
                    prog_steps_block
                    prog_steps
                    change _ ⊢ |==> ((⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗ emp) ∗
                      (ptsToU64 p1 .full vt2 ∗
                        sboRest2 p1 ∗
                        ptsToU64 (p1 + 32#64) .full p1 ∗
                        ptsToU64 p2 .full vt1 ∗
                        sboRest1 p2 ∗
                        ptsToU64 (p2 + 32#64) .full p2 ∗
                        ptsToU64 (vt1 + 24#64) .discarded clone1 ∗
                        ptsToU64 (vt1 + 32#64) .discarded destroy1 ∗
                        ptsToU64 (vt2 + 24#64) .discarded clone2 ∗
                        ptsToU64 (vt2 + 32#64) .discarded destroy2))
                    refine Entails.trans ?_ (bupd_intro _)
                    sep_frame

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` contract for `__value_func::swap(p1, p2)`
    when both `p1` and `p2` are SBO. -/
theorem libcxx_stdFunc_swap_sbo_both_abi_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom}
    {vt1 clone1 destroy1 vt2 clone2 destroy2 : BitVec 64}
    {sboRest1 sboRest2 : BitVec 64 → SepProp}
    {clone1Stack destroy1Stack clone2Stack destroy2Stack : Nat}
    (hMatch : isStdFuncValueFuncSwapAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hClone1 : AbiCallOk onExit clone1 ctx
      (stdFuncSboCloneSpec vt1 .full sboRest1
        (fun dst => ptsToUninit dst 32)
        (fun dst => ptsToU64 dst .full vt1 ∗ sboRest1 dst)
        clone1Stack))
    (hDestroy1 : AbiCallOk onExit destroy1 ctx
      (stdFuncSboDestroySpec vt1 .full sboRest1 (fun src => ptsToUninit src 32) destroy1Stack))
    (hClone2 : AbiCallOk onExit clone2 ctx
      (stdFuncSboCloneSpec vt2 .full sboRest2
        (fun dst => ptsToUninit dst 32)
        (fun dst => ptsToU64 dst .full vt2 ∗ sboRest2 dst)
        clone2Stack))
    (hDestroy2 : AbiCallOk onExit destroy2 ctx
      (stdFuncSboDestroySpec vt2 .full sboRest2 (fun src => ptsToUninit src 32) destroy2Stack)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (stdFuncSwapSboBothSpec vt1 clone1 destroy1 vt2 clone2 destroy2 sboRest1 sboRest2
        clone1Stack destroy1Stack clone2Stack destroy2Stack) :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_stdFunc_swap_sbo_both_fnSpecAt hMatch hCode hVen hClone1 hDestroy1 hClone2 hDestroy2)

end

end VerifiedLibraries.Libcxx.StdFunc
