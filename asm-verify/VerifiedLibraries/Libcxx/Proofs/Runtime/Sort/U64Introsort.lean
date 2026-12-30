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
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64Atoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64Defs
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64IntrosortCommon
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64IntrosortOuter
import VerifiedLibraries.Libcxx.Generated.StdIntrosortU64Decomp

/-!
# V5 Proof of `std::__1::__introsort<uint64_t*, true>`

Verifies `std::__1::__introsort<_ClassicAlgPolicy, std::__1::ranges::less, uint64_t*, true>`
(`380` insns, `frameSize = 96`, `1` 16-byte stack alloca, self-recursive with external calls to
`__bitset_partition`, `__insertion_sort_incomplete`, and `__partial_sort_impl`) on ProofLib V5
Tier 0 (`MidProg`) via depth-indexed `Arm64ProgLinkedDepth` and `wpProgCallN_introsort`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.SortU64

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Generated.StdIntrosortU64Decomp

/-! ## 1. `introsortU64Placement` Resolution Helpers -/

private theorem introsortU64Placement_atomAddr (pl : LinkPlacement) (realId : AtomId)
    (introsortTgt bitsetTgt partialTgt insTgt : TargetRef) :
    (introsortU64Placement pl realId introsortTgt bitsetTgt partialTgt insTgt).atomAddr
      stdIntrosortU64CanonAtom.id = pl.atomAddr realId := by
  have hId : stdIntrosortU64CanonAtom.id = canonStdIntrosortU64Id := rfl
  rw [hId]
  simp [introsortU64Placement, sortU64Placement]

private theorem introsortU64Placement_resolve_self (pl : LinkPlacement) (realId : AtomId)
    (introsortTgt bitsetTgt partialTgt insTgt : TargetRef) :
    (introsortU64Placement pl realId introsortTgt bitsetTgt partialTgt insTgt).resolveTarget
      (.sym stdIntrosortU64Sym true) 0 = pl.resolveTarget introsortTgt 0 := by
  simp [introsortU64Placement, sortU64Placement, LinkPlacement.resolveTarget,
    LinkPlacement.targetBase, stdIntrosortU64Sym]

private theorem introsortU64Placement_resolve_bitset (pl : LinkPlacement) (realId : AtomId)
    (introsortTgt bitsetTgt partialTgt insTgt : TargetRef) :
    (introsortU64Placement pl realId introsortTgt bitsetTgt partialTgt insTgt).resolveTarget
      (.sym stdBitsetPartitionU64Sym true) 0 = pl.resolveTarget bitsetTgt 0 := by
  simp [introsortU64Placement, sortU64Placement, LinkPlacement.resolveTarget,
    LinkPlacement.targetBase, stdIntrosortU64Sym, stdBitsetPartitionU64Sym]

private theorem introsortU64Placement_resolve_partial (pl : LinkPlacement) (realId : AtomId)
    (introsortTgt bitsetTgt partialTgt insTgt : TargetRef) :
    (introsortU64Placement pl realId introsortTgt bitsetTgt partialTgt insTgt).resolveTarget
      (.sym stdPartialSortU64Sym true) 0 = pl.resolveTarget partialTgt 0 := by
  simp [introsortU64Placement, sortU64Placement, LinkPlacement.resolveTarget,
    LinkPlacement.targetBase, stdIntrosortU64Sym, stdBitsetPartitionU64Sym, stdPartialSortU64Sym]

private theorem introsortU64Placement_resolve_ins (pl : LinkPlacement) (realId : AtomId)
    (introsortTgt bitsetTgt partialTgt insTgt : TargetRef) :
    (introsortU64Placement pl realId introsortTgt bitsetTgt partialTgt insTgt).resolveTarget
      (.sym stdInsertionSortU64Sym true) 0 = pl.resolveTarget insTgt 0 := by
  simp [introsortU64Placement, sortU64Placement, LinkPlacement.resolveTarget,
    LinkPlacement.targetBase, stdIntrosortU64Sym, stdBitsetPartitionU64Sym,
    stdPartialSortU64Sym, stdInsertionSortU64Sym]

private theorem introsortU64Placement_weak_self (pl : LinkPlacement) (realId : AtomId)
    (introsortTgt bitsetTgt partialTgt insTgt : TargetRef) :
    (introsortU64Placement pl realId introsortTgt bitsetTgt partialTgt insTgt).isUndefWeakTarget
      (.sym stdIntrosortU64Sym true) = pl.isUndefWeakTarget introsortTgt := by
  simp [introsortU64Placement, sortU64Placement, LinkPlacement.isUndefWeakTarget,
    stdIntrosortU64Sym]

private theorem introsortU64Placement_weak_bitset (pl : LinkPlacement) (realId : AtomId)
    (introsortTgt bitsetTgt partialTgt insTgt : TargetRef) :
    (introsortU64Placement pl realId introsortTgt bitsetTgt partialTgt insTgt).isUndefWeakTarget
      (.sym stdBitsetPartitionU64Sym true) = pl.isUndefWeakTarget bitsetTgt := by
  simp [introsortU64Placement, sortU64Placement, LinkPlacement.isUndefWeakTarget,
    stdIntrosortU64Sym, stdBitsetPartitionU64Sym]

private theorem introsortU64Placement_weak_partial (pl : LinkPlacement) (realId : AtomId)
    (introsortTgt bitsetTgt partialTgt insTgt : TargetRef) :
    (introsortU64Placement pl realId introsortTgt bitsetTgt partialTgt insTgt).isUndefWeakTarget
      (.sym stdPartialSortU64Sym true) = pl.isUndefWeakTarget partialTgt := by
  simp [introsortU64Placement, sortU64Placement, LinkPlacement.isUndefWeakTarget,
    stdIntrosortU64Sym, stdBitsetPartitionU64Sym, stdPartialSortU64Sym]

private theorem introsortU64Placement_weak_ins (pl : LinkPlacement) (realId : AtomId)
    (introsortTgt bitsetTgt partialTgt insTgt : TargetRef) :
    (introsortU64Placement pl realId introsortTgt bitsetTgt partialTgt insTgt).isUndefWeakTarget
      (.sym stdInsertionSortU64Sym true) = pl.isUndefWeakTarget insTgt := by
  simp [introsortU64Placement, sortU64Placement, LinkPlacement.isUndefWeakTarget,
    stdIntrosortU64Sym, stdBitsetPartitionU64Sym, stdPartialSortU64Sym, stdInsertionSortU64Sym]

/-! ## 2. Public `FnSpecAt` & `AbiCallOk` Contracts -/

public section

/-- Placement-generic `FnSpecAt` for `std::__1::__introsort<uint64_t*, true>`, verified on ProofLib V5
    Tier 0 (`MidProg`) with depth-indexed self-recursion (`96 * (depth + 1) ≤ stackNeed`). -/
theorem libcxx_std_introsort_u64_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 64)) (depth : Nat) (leftmost : Bool)
    (dqSent : Dfrac) (sentVal : BitVec 64) (stackNeed : Nat)
    (introsortTgt : TargetRef := .sym stdIntrosortU64Sym true)
    (bitsetTgt : TargetRef := .sym stdBitsetPartitionU64Sym true)
    (partialTgt : TargetRef := .sym stdPartialSortU64Sym true)
    (insTgt : TargetRef := .sym stdInsertionSortU64Sym true)
    {introsortAtom : CodeAtom}
    (hDepth : depth < 2 ^ 64)
    (hStack : 96 * (depth + 1) ≤ stackNeed)
    (hMatch : isStdIntrosortU64Atom introsortTgt bitsetTgt partialTgt insTgt introsortAtom = true)
    (hCode : ctx ⊢ CodeAtomLoaded introsortAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded introsortAtom pl)
    (hSelfAddr : pl.resolveTarget introsortTgt 0 = pl.atomAddr introsortAtom.id)
    (hWeakSelf : pl.isUndefWeakTarget introsortTgt = false)
    (hWeakBitset : pl.isUndefWeakTarget bitsetTgt = false)
    (hWeakPartial : pl.isUndefWeakTarget partialTgt = false)
    (hWeakIns : pl.isUndefWeakTarget insTgt = false)
    (hBitset : ∀ ys : List (BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget bitsetTgt 0) (stdBitsetPartitionU64Spec ys 0))
    (hPartial : ∀ ys : List (BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget partialTgt 0) (stdPartialSortImplU64Spec ys 0))
    (hIns : ∀ ys : List (BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget insTgt 0) (stdInsertionSortIncompleteU64Spec ys 0)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr introsortAtom.id)
      (stdIntrosortU64Spec xs depth leftmost dqSent sentVal stackNeed) := by
  let pl' := introsortU64Placement pl introsortAtom.id introsortTgt bitsetTgt partialTgt insTgt
  have hCode' : ctx ⊢ CodeAtomLoaded stdIntrosortU64CanonAtom pl' :=
    Entails.trans hCode (stdIntrosortU64_atomCodeLoaded hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded stdIntrosortU64CanonAtom pl' :=
    Entails.trans hVen (stdIntrosortU64_atomVeneersLoaded hMatch)
  have hLookup1 : stdIntrosortU64_ccTable.lookup 1 = some (aapcs64CallConv 2 2 0 0 false) := by decide
  have hLookup2 : stdIntrosortU64_ccTable.lookup 2 = some (aapcs64CallConv 2 1 0 0 false) := by decide
  have hLookup3 : stdIntrosortU64_ccTable.lookup 3 = some (aapcs64CallConv 5 0 0 0 false) := by decide
  have hLookup4 : stdIntrosortU64_ccTable.lookup 4 = some (aapcs64CallConv 3 1 0 0 false) := by decide
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.resolveTarget bitsetTgt 0
    else if s == 1 then pl.resolveTarget insTgt 0
    else if s == 2 then pl.atomAddr introsortAtom.id
    else pl.resolveTarget partialTgt 0
  let extCalls : SymId → CallConvId → V4CallSpec SepProp → Prop := fun s cc sp =>
    (s = 0 ∧ cc = 1 ∧ ∃ ys : List (BitVec 64),
      sp = V4CallSpec.ofCallSpecExact 1 2 2 (stdBitsetPartitionU64Spec ys 0)) ∨
    (s = 1 ∧ cc = 2 ∧ ∃ ys : List (BitVec 64),
      sp = V4CallSpec.ofCallSpecExact 2 2 1 (stdInsertionSortIncompleteU64Spec ys 0)) ∨
    (s = 3 ∧ cc = 4 ∧ ∃ ys : List (BitVec 64),
      sp = V4CallSpec.ofCallSpecExact 4 3 1 (stdPartialSortImplU64Spec ys 0))
  let ext : Arm64EnvCtx :=
    { symAddr := symAddr
      calls := extCalls
      callsInd := fun _ _ _ => False
      callConvs := stdIntrosortU64_ccTable }
  have hExtCalls : IntrosortExtCalls ext :=
    ⟨fun ys => Or.inl ⟨rfl, rfl, ys, rfl⟩,
     fun ys => Or.inr (Or.inl ⟨rfl, rfl, ys, rfl⟩),
     fun ys => Or.inr (Or.inr ⟨rfl, rfl, ys, rfl⟩)⟩
  let stackOf : Nat → SymId → Nat := fun d s => if s == 2 then 96 * d else 0
  have hLinked : Arm64ProgLinkedDepth onExit ctx introsortProg ext stackOf .sysv :=
    arm64ProgLinkedDepth_single
      (hExt := by
        intro d s cId c sig sp hCall hLk hSig
        rcases hCall with ⟨rfl, rfl, ys, rfl⟩ | ⟨rfl, rfl, ys, rfl⟩ | ⟨rfl, rfl, ys, rfl⟩
        · dsimp only [ext] at hLk
          rw [hLookup1] at hLk; cases hLk
          simp [stackOf] at hSig
          subst hSig
          exact fnSpecAt_ofCallSpecExact (ccId := 1) (nArgs := 2) (nRets := 2) (sn := 0)
            (stackNeed := 0) rfl (Nat.le_refl 0) (hBitset ys)
        · dsimp only [ext] at hLk
          rw [hLookup2] at hLk; cases hLk
          simp [stackOf] at hSig
          subst hSig
          exact fnSpecAt_ofCallSpecExact (ccId := 2) (nArgs := 2) (nRets := 1) (sn := 0)
            (stackNeed := 0) rfl (Nat.le_refl 0) (hIns ys)
        · dsimp only [ext] at hLk
          rw [hLookup4] at hLk; cases hLk
          simp [stackOf] at hSig
          subst hSig
          exact fnSpecAt_ofCallSpecExact (ccId := 4) (nArgs := 3) (nRets := 1) (sn := 0)
            (stackNeed := 0) rfl (Nat.le_refl 0) (hPartial ys))
      (hCc := hLookup3)
      (hLower := by
        intro d envCtx _ _ _ hEnvCalls
        have hLo := stdIntrosortU64_lowerSoundWith onExit pl' ctx envCtx (96 * d)
          (fun desc => stackOf d desc.sym) hCode' hVen'
          (by
            intro desc hMem
            simp only [stdIntrosortU64_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl | rfl | rfl | rfl <;> dsimp [stackOf] <;> omega)
          (by
            intro desc calleeCc sig spec hMem hLk hSig hCall
            simp only [stdIntrosortU64_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl | rfl | rfl | rfl
            · -- sym 0: __bitset_partition
              refine ⟨?_, ?_⟩
              · exact (introsortU64Placement_weak_bitset pl introsortAtom.id
                  introsortTgt bitsetTgt partialTgt insTgt).trans hWeakBitset
              · have hSpec := hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
                have hAddr : pl'.resolveTarget (.sym stdBitsetPartitionU64Sym true) 0 = ext.symAddr 0 :=
                  introsortU64Placement_resolve_bitset pl introsortAtom.id
                    introsortTgt bitsetTgt partialTgt insTgt
                change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym stdBitsetPartitionU64Sym true) 0)
                  (V4CallSpec.toCallSpec sig spec)
                rw [hAddr]; exact hSpec
            · -- sym 1: __insertion_sort_incomplete
              refine ⟨?_, ?_⟩
              · exact (introsortU64Placement_weak_ins pl introsortAtom.id
                  introsortTgt bitsetTgt partialTgt insTgt).trans hWeakIns
              · have hSpec := hEnvCalls 1 2 calleeCc sig spec hLk hSig hCall
                have hAddr : pl'.resolveTarget (.sym stdInsertionSortU64Sym true) 0 = ext.symAddr 1 :=
                  introsortU64Placement_resolve_ins pl introsortAtom.id
                    introsortTgt bitsetTgt partialTgt insTgt
                change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym stdInsertionSortU64Sym true) 0)
                  (V4CallSpec.toCallSpec sig spec)
                rw [hAddr]; exact hSpec
            · -- sym 2: self-recursive __introsort
              refine ⟨?_, ?_⟩
              · exact (introsortU64Placement_weak_self pl introsortAtom.id
                  introsortTgt bitsetTgt partialTgt insTgt).trans hWeakSelf
              · have hSpec := hEnvCalls 2 3 calleeCc sig spec hLk hSig hCall
                have hAddr : pl'.resolveTarget (.sym stdIntrosortU64Sym true) 0 = ext.symAddr 2 :=
                  (introsortU64Placement_resolve_self pl introsortAtom.id
                    introsortTgt bitsetTgt partialTgt insTgt).trans hSelfAddr
                change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym stdIntrosortU64Sym true) 0)
                  (V4CallSpec.toCallSpec sig spec)
                rw [hAddr]; exact hSpec
            · -- sym 3: __partial_sort_impl
              refine ⟨?_, ?_⟩
              · exact (introsortU64Placement_weak_partial pl introsortAtom.id
                  introsortTgt bitsetTgt partialTgt insTgt).trans hWeakPartial
              · have hSpec := hEnvCalls 3 4 calleeCc sig spec hLk hSig hCall
                have hAddr : pl'.resolveTarget (.sym stdPartialSortU64Sym true) 0 = ext.symAddr 3 :=
                  introsortU64Placement_resolve_partial pl introsortAtom.id
                    introsortTgt bitsetTgt partialTgt insTgt
                change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym stdPartialSortU64Sym true) 0)
                  (V4CallSpec.toCallSpec sig spec)
                rw [hAddr]; exact hSpec)
        have hEntryEq : pl'.atomAddr stdIntrosortU64CanonAtom.id = ext.symAddr 2 := by
          change pl'.atomAddr stdIntrosortU64CanonAtom.id = pl.atomAddr introsortAtom.id
          exact introsortU64Placement_atomAddr pl introsortAtom.id introsortTgt bitsetTgt partialTgt insTgt
        have hCcEq : stdIntrosortU64_cc = aapcs64CallConv 5 0 0 0 false := by decide
        have hSnEq : stdIntrosortU64_hints.frameSize + 96 * d = stackOf (d + 1) 2 := by
          dsimp [stdIntrosortU64_hints, stackOf]; omega
        simpa [hEntryEq, hCcEq, hSnEq] using hLo.forget)
  let topSpec := stdIntrosortU64Spec xs depth leftmost dqSent sentVal stackNeed
  have hAbi : AbiCallOk onExit (ext.symAddr 2) ctx
      (V4CallSpec.toAbiSpec (aapcs64CallConv 5 0 0 0 false) (stackOf (depth + 1) 2)
        (V4CallSpec.ofCallSpecExact 3 5 0 topSpec)) .sysv := by
    refine abiCallOk_of_wpProgCallN_noTpidr hLinked (depth + 1) hLookup3
      (callConvToCallSig?_aapcs64C 5 0 (stackOf (depth + 1) 2) .sysv (by omega) (by omega)) ?_
    intro args
    dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, topSpec, stdIntrosortU64Spec,
      CallSpec.fn5_void]
    refine matchGprList_elim 5 args _
      (fun a => wpProgCallN arm64V4Arch .erased introsortProg ext { tlsBase := 0#64 }
        (fun o _ => onExit o) (depth + 1) 2 3 a
        (fun rets => matchGprList 5 a fun xs_1 => matchGprList 0 rets fun _ =>
          ∃ₛ sorted, ⌜sorted.Perm xs ∧ sorted.Pairwise (· ≤ ·)⌝ ∗
            ptsTo (CallSpec.a64 (xs_1.map AbiVal.gpr) 0) .full (u64ListBytes sorted) ∗
            (if leftmost = true then emp
              else ptsTo (CallSpec.a64 (xs_1.map AbiVal.gpr) 0 - 8#64) dqSent (Arm64.leBytes64 sentVal))))
      fun argVals hLen => ?_
    rcases argVals with _ | ⟨first, _ | ⟨last, _ | ⟨comp, _ | ⟨aDepth, _ | ⟨lmVal, _ | _⟩⟩⟩⟩⟩
    all_goals try (simp at hLen)
    dsimp only [List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64, matchGprList]
    refine pure_sepConj_elim_left fun ⟨hLast, hDepthEq, hLm, hSentLe⟩ => ?_
    subst hDepthEq
    have hWp := wpProgCallN_introsort (onExit := onExit) hExtCalls depth
      xs first last comp lmVal leftmost dqSent sentVal depth emp
      (Nat.le_refl depth) hDepth hLast hLm hSentLe
    refine Entails.trans (by sep_perm) (Entails.trans hWp ?_)
    refine wpProgCallN_mono_k arm64V4Arch .erased introsortProg ext { tlsBase := 0#64 }
      (fun o _ => onExit o) (depth + 1) ?_ 2 3 _
    intro rets
    change (⌜rets = []⌝ ∗ _) ⊢ _
    refine pure_sepConj_elim_left fun hRets => ?_
    subst hRets
    dsimp only [matchGprList]
    refine sepExists_elim fun sorted => ?_
    refine pure_sepConj_elim_left fun hSort => ?_
    refine Entails.trans ?_ (sepExists_intro _ sorted)
    exact pure_sepConj_intro_left hSort (by sep_perm)
  exact fnSpecAt_of_abiCallOk_ofCallSpecExact (ccId := 3) (nArgs := 5) (nRets := 0)
    (sn := stackNeed) (stackNeed := stackOf (depth + 1) 2) (spec := topSpec)
    rfl (by dsimp [stackOf]; exact hStack) hAbi

/-- Placement-generic `AbiCallOk` for `std::__1::__introsort<uint64_t*, true>`, derived in 1 line
    from `libcxx_std_introsort_u64_fnSpecAt`. -/
theorem libcxx_std_introsort_u64_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 64)) (depth : Nat) (leftmost : Bool)
    (dqSent : Dfrac) (sentVal : BitVec 64) (stackNeed : Nat)
    (introsortTgt : TargetRef := .sym stdIntrosortU64Sym true)
    (bitsetTgt : TargetRef := .sym stdBitsetPartitionU64Sym true)
    (partialTgt : TargetRef := .sym stdPartialSortU64Sym true)
    (insTgt : TargetRef := .sym stdInsertionSortU64Sym true)
    {introsortAtom : CodeAtom}
    (hDepth : depth < 2 ^ 64)
    (hStack : 96 * (depth + 1) ≤ stackNeed)
    (hMatch : isStdIntrosortU64Atom introsortTgt bitsetTgt partialTgt insTgt introsortAtom = true)
    (hCode : ctx ⊢ CodeAtomLoaded introsortAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded introsortAtom pl)
    (hSelfAddr : pl.resolveTarget introsortTgt 0 = pl.atomAddr introsortAtom.id)
    (hWeakSelf : pl.isUndefWeakTarget introsortTgt = false)
    (hWeakBitset : pl.isUndefWeakTarget bitsetTgt = false)
    (hWeakPartial : pl.isUndefWeakTarget partialTgt = false)
    (hWeakIns : pl.isUndefWeakTarget insTgt = false)
    (hBitset : ∀ ys : List (BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget bitsetTgt 0) (stdBitsetPartitionU64Spec ys 0))
    (hPartial : ∀ ys : List (BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget partialTgt 0) (stdPartialSortImplU64Spec ys 0))
    (hIns : ∀ ys : List (BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget insTgt 0) (stdInsertionSortIncompleteU64Spec ys 0)) :
    AbiCallOk onExit (pl.atomAddr introsortAtom.id) ctx
      (stdIntrosortU64Spec xs depth leftmost dqSent sentVal stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_introsort_u64_fnSpecAt xs depth leftmost dqSent sentVal stackNeed
      introsortTgt bitsetTgt partialTgt insTgt hDepth hStack hMatch hCode hVen hSelfAddr
      hWeakSelf hWeakBitset hWeakPartial hWeakIns hBitset hPartial hIns)

end

end VerifiedLibraries.Libcxx.SortU64
