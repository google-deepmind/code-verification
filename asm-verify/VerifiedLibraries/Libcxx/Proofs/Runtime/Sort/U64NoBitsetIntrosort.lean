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
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64NoBitsetIntrosortCommon
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64NoBitsetIntrosortOuter
import VerifiedLibraries.Libcxx.Generated.StdIntrosortU64NoBitsetDecomp

/-!
# LLVM 22 `libc++` `std::__1::__introsort<u64_struct*, false>` — V5 Tier 0 Export

Placement-generic `FnSpecAt` and `AbiCallOk` contracts for LLVM 22 `libc++` 8-byte
unsigned-ascending `std::__1::__introsort<..., false>` (`StdIntrosortU64NoBitsetDecomp`,
491 insns, `frameSize = 80`, `0` allocas, 4 live relocations), verified on ProofLib V5
Tier 0 (`MidProg`) with depth-indexed self-recursion (`80 * (depth + 1) ≤ stackNeed`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.SortU64

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Generated.StdIntrosortU64NoBitsetDecomp

/-! ## 1. Placement & Callee-Bridge Helpers -/

private theorem nb_placement_atomAddr (pl : LinkPlacement) (realId : AtomId)
    (nbIntrosortTgt nbPartialTgt nbInsTgt : TargetRef) :
    (introsortU64NoBitsetPlacement pl realId nbIntrosortTgt nbPartialTgt nbInsTgt).atomAddr
      stdIntrosortU64NoBitsetCanonAtom.id = pl.atomAddr realId := rfl

private theorem nb_placement_resolve_ins (pl : LinkPlacement) (realId : AtomId)
    (nbIntrosortTgt nbPartialTgt nbInsTgt : TargetRef) :
    (introsortU64NoBitsetPlacement pl realId nbIntrosortTgt nbPartialTgt nbInsTgt).resolveTarget
      (.sym "__libcxx_sort_u64_nobitset_insertion_sort" true) 0 = pl.resolveTarget nbInsTgt 0 := by
  simp [introsortU64NoBitsetPlacement, sortU64Placement,
    stdInsertionSortU64NoBitsetSym, stdIntrosortU64NoBitsetSym, stdPartialSortU64NoBitsetSym,
    stdIntrosortU64Sym, stdBitsetPartitionU64Sym, stdPartialSortU64Sym, stdInsertionSortU64Sym]

private theorem nb_placement_resolve_self (pl : LinkPlacement) (realId : AtomId)
    (nbIntrosortTgt nbPartialTgt nbInsTgt : TargetRef) :
    (introsortU64NoBitsetPlacement pl realId nbIntrosortTgt nbPartialTgt nbInsTgt).resolveTarget
      (.sym "__libcxx_sort_u64_nobitset_introsort" true) 0 = pl.resolveTarget nbIntrosortTgt 0 := by
  simp [introsortU64NoBitsetPlacement, sortU64Placement,
    stdInsertionSortU64NoBitsetSym, stdIntrosortU64NoBitsetSym, stdPartialSortU64NoBitsetSym,
    stdIntrosortU64Sym, stdBitsetPartitionU64Sym, stdPartialSortU64Sym, stdInsertionSortU64Sym]

private theorem nb_placement_resolve_partial (pl : LinkPlacement) (realId : AtomId)
    (nbIntrosortTgt nbPartialTgt nbInsTgt : TargetRef) :
    (introsortU64NoBitsetPlacement pl realId nbIntrosortTgt nbPartialTgt nbInsTgt).resolveTarget
      (.sym "__libcxx_sort_u64_nobitset_partial_sort" true) 0 = pl.resolveTarget nbPartialTgt 0 := by
  simp [introsortU64NoBitsetPlacement, sortU64Placement,
    stdInsertionSortU64NoBitsetSym, stdIntrosortU64NoBitsetSym, stdPartialSortU64NoBitsetSym,
    stdIntrosortU64Sym, stdBitsetPartitionU64Sym, stdPartialSortU64Sym, stdInsertionSortU64Sym]

private theorem nb_placement_weak_ins (pl : LinkPlacement) (realId : AtomId)
    (nbIntrosortTgt nbPartialTgt nbInsTgt : TargetRef) :
    (introsortU64NoBitsetPlacement pl realId nbIntrosortTgt nbPartialTgt nbInsTgt).isUndefWeakTarget
      (.sym "__libcxx_sort_u64_nobitset_insertion_sort" true) = pl.isUndefWeakTarget nbInsTgt := by
  simp [LinkPlacement.isUndefWeakTarget, introsortU64NoBitsetPlacement, sortU64Placement,
    stdInsertionSortU64NoBitsetSym, stdIntrosortU64NoBitsetSym,
    stdPartialSortU64NoBitsetSym, stdIntrosortU64Sym, stdBitsetPartitionU64Sym,
    stdPartialSortU64Sym, stdInsertionSortU64Sym]

private theorem nb_placement_weak_self (pl : LinkPlacement) (realId : AtomId)
    (nbIntrosortTgt nbPartialTgt nbInsTgt : TargetRef) :
    (introsortU64NoBitsetPlacement pl realId nbIntrosortTgt nbPartialTgt nbInsTgt).isUndefWeakTarget
      (.sym "__libcxx_sort_u64_nobitset_introsort" true) = pl.isUndefWeakTarget nbIntrosortTgt := by
  simp [LinkPlacement.isUndefWeakTarget, introsortU64NoBitsetPlacement, sortU64Placement,
    stdInsertionSortU64NoBitsetSym, stdIntrosortU64NoBitsetSym,
    stdPartialSortU64NoBitsetSym, stdIntrosortU64Sym, stdBitsetPartitionU64Sym,
    stdPartialSortU64Sym, stdInsertionSortU64Sym]

private theorem nb_placement_weak_partial (pl : LinkPlacement) (realId : AtomId)
    (nbIntrosortTgt nbPartialTgt nbInsTgt : TargetRef) :
    (introsortU64NoBitsetPlacement pl realId nbIntrosortTgt nbPartialTgt nbInsTgt).isUndefWeakTarget
      (.sym "__libcxx_sort_u64_nobitset_partial_sort" true) = pl.isUndefWeakTarget nbPartialTgt := by
  simp [LinkPlacement.isUndefWeakTarget, introsortU64NoBitsetPlacement, sortU64Placement,
    stdInsertionSortU64NoBitsetSym, stdIntrosortU64NoBitsetSym,
    stdPartialSortU64NoBitsetSym, stdIntrosortU64Sym, stdBitsetPartitionU64Sym,
    stdPartialSortU64Sym, stdInsertionSortU64Sym]

private theorem nb_fnSpecAt_toCallSpec_ins {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] (ys : List (BitVec 64))
    (h : ctx ⊢ FnSpecAt onExit entry (stdInsertionSortIncompleteU64Spec ys 0)) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 2 1 0 .sysv)
        (V4CallSpec.ofCallSpecExact 1 2 1 (stdInsertionSortIncompleteU64Spec ys 0))) := by
  have hAbi := abiCallOk_of_fnSpecAt h
  refine fnSpecAt_of_abiCallOk_conseq
    (abi := (stdInsertionSortIncompleteU64Spec ys 0).toAbiSpec) (Nat.le_refl 0) ?_ ?_ hAbi
  · intro rb
    exact Entails.refl _
  · intro rb rb' _
    exact Entails.refl _

private theorem nb_fnSpecAt_toCallSpec_partial {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] (ys : List (BitVec 64))
    (h : ctx ⊢ FnSpecAt onExit entry (stdPartialSortImplU64Spec ys 0)) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 3 0 0 .sysv)
        (V4CallSpec.ofCallSpecExact 3 3 0 (stdPartialSortImplU64VoidSpec ys 0))) := by
  have hVoid := fnSpecAt_partialSort_to_void ys 0 h
  have hAbi := abiCallOk_of_fnSpecAt hVoid
  refine fnSpecAt_of_abiCallOk_conseq
    (abi := (stdPartialSortImplU64VoidSpec ys 0).toAbiSpec) (Nat.le_refl 0) ?_ ?_ hAbi
  · intro rb
    exact Entails.refl _
  · intro rb rb' _
    exact Entails.refl _

/-! ## 2. Public `FnSpecAt` & `AbiCallOk` Exports -/

/-- Placement-generic `FnSpecAt` for `std::__1::__introsort<u64_struct*, false>`, verified on
    ProofLib V5 Tier 0 (`MidProg`) with depth-indexed self-recursion (`80 * (depth + 1) ≤ stackNeed`). -/
theorem libcxx_std_introsort_u64_nobitset_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 64)) (depth : Nat) (leftmost : Bool)
    (dqSent : Dfrac) (sentVal : BitVec 64) (stackNeed : Nat)
    (nbIntrosortTgt : TargetRef := .sym stdIntrosortU64NoBitsetSym true)
    (nbPartialTgt : TargetRef := .sym stdPartialSortU64NoBitsetSym true)
    (nbInsTgt : TargetRef := .sym stdInsertionSortU64NoBitsetSym true)
    {introsortAtom : CodeAtom}
    (hDepth : depth < 2 ^ 64)
    (hStack : 80 * (depth + 1) ≤ stackNeed)
    (hMatch : isStdIntrosortU64NoBitsetAtom nbIntrosortTgt nbPartialTgt nbInsTgt introsortAtom = true)
    (hCode : ctx ⊢ CodeAtomLoaded introsortAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded introsortAtom pl)
    (hSelfAddr : pl.resolveTarget nbIntrosortTgt 0 = pl.atomAddr introsortAtom.id)
    (hWeakSelf : pl.isUndefWeakTarget nbIntrosortTgt = false)
    (hWeakPartial : pl.isUndefWeakTarget nbPartialTgt = false)
    (hWeakIns : pl.isUndefWeakTarget nbInsTgt = false)
    (hPartial : ∀ ys : List (BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget nbPartialTgt 0) (stdPartialSortImplU64Spec ys 0))
    (hIns : ∀ ys : List (BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget nbInsTgt 0) (stdInsertionSortIncompleteU64Spec ys 0)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr introsortAtom.id)
      (stdIntrosortU64Spec xs depth leftmost dqSent sentVal stackNeed) := by
  let pl' := introsortU64NoBitsetPlacement pl introsortAtom.id nbIntrosortTgt nbPartialTgt nbInsTgt
  have hCode' : ctx ⊢ CodeAtomLoaded stdIntrosortU64NoBitsetCanonAtom pl' :=
    Entails.trans hCode (stdIntrosortU64NoBitset_atomCodeLoaded hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded stdIntrosortU64NoBitsetCanonAtom pl' :=
    Entails.trans hVen (stdIntrosortU64NoBitset_atomVeneersLoaded hMatch)
  have hLookup1 : stdIntrosortU64NoBitset_ccTable.lookup 1 = some (aapcs64CallConv 2 1 0 0 false) := by decide
  have hLookup2 : stdIntrosortU64NoBitset_ccTable.lookup 2 = some (aapcs64CallConv 5 0 0 0 false) := by decide
  have hLookup3 : stdIntrosortU64NoBitset_ccTable.lookup 3 = some (aapcs64CallConv 3 0 0 0 false) := by decide
  have hSig1 : callConvToCallSig? (aapcs64CallConv 2 1 0 0 false) 0 .sysv =
      some (CallSig.c 2 1 0 .sysv) := rfl
  have hSig3 : callConvToCallSig? (aapcs64CallConv 3 0 0 0 false) 0 .sysv =
      some (CallSig.c 3 0 0 .sysv) := rfl
  let stackOf : Nat → SymId → Nat := fun d s => if s == 1 then 80 * d else 0
  let ext : Arm64EnvCtx := {
    symAddr := fun s =>
      if s == 0 then pl.resolveTarget nbInsTgt 0
      else if s == 1 then pl.atomAddr introsortAtom.id
      else if s == 2 then pl.resolveTarget nbPartialTgt 0
      else 0#64
    callConvs := stdIntrosortU64NoBitset_ccTable
    calls := fun s cId sp =>
      (s = 0 ∧ cId = 1 ∧ ∃ ys : List (BitVec 64),
        sp = V4CallSpec.ofCallSpecExact 1 2 1 (stdInsertionSortIncompleteU64Spec ys 0)) ∨
      (s = 2 ∧ cId = 3 ∧ ∃ ys : List (BitVec 64),
        sp = V4CallSpec.ofCallSpecExact 3 3 0 (stdPartialSortImplU64VoidSpec ys 0))
    callsInd := fun _ _ _ => False
  }
  have hExtCalls : NbIntrosortExtCalls ext := {
    hIns := fun ys => Or.inl ⟨rfl, rfl, ys, rfl⟩
    hPartial := fun ys => Or.inr ⟨rfl, rfl, ys, rfl⟩
  }
  have hLinked : Arm64ProgLinkedDepth onExit ctx nbIntrosortProg ext stackOf .sysv := by
    refine arm64ProgLinkedDepth_single (sym := 1) (ccId := 2)
      (cc := aapcs64CallConv 5 0 0 0 false) (fn := stdIntrosortU64NoBitset_l2) ?_ hLookup2 ?_
    · intro d s cId c sig sp hCall hCc hSig
      rcases hCall with ⟨rfl, rfl, ys, rfl⟩ | ⟨rfl, rfl, ys, rfl⟩
      · have hCcEq : c = aapcs64CallConv 2 1 0 0 false := Option.some.inj (hCc.symm.trans hLookup1)
        subst hCcEq
        have hSigEq : sig = CallSig.c 2 1 0 .sysv := Option.some.inj (hSig.symm.trans hSig1)
        subst hSigEq
        exact nb_fnSpecAt_toCallSpec_ins ys (hIns ys)
      · have hCcEq : c = aapcs64CallConv 3 0 0 0 false := Option.some.inj (hCc.symm.trans hLookup3)
        subst hCcEq
        have hSigEq : sig = CallSig.c 3 0 0 .sysv := Option.some.inj (hSig.symm.trans hSig3)
        subst hSigEq
        exact nb_fnSpecAt_toCallSpec_partial ys (hPartial ys)
    · intro d envCtx _ _ _ hCalls
      have hSound := stdIntrosortU64NoBitset_lowerSoundWith onExit pl' ctx envCtx
        (80 * d) (fun desc => stackOf d desc.sym) hCode' hVen' ?_ ?_
      · have hEntry : pl'.atomAddr stdIntrosortU64NoBitsetCanonAtom.id = ext.symAddr 1 := by
          rw [nb_placement_atomAddr]; rfl
        have hStackEq : stdIntrosortU64NoBitset_hints.frameSize + 80 * d = stackOf (d + 1) 1 := by
          change 80 + 80 * d = stackOf (d + 1) 1
          simp [stackOf]; omega
        rw [hEntry, hStackEq] at hSound
        intro tls rb sn post tailPost hSp hSn
        rcases hSound tls rb sn post tailPost hSp hSn with ⟨ab, _, hR⟩
        exact ⟨ab, hR⟩
      · intro desc hMem
        simp only [stdIntrosortU64NoBitset_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl <;> simp [stackOf]
      · intro desc calleeCc sig spec hMem hCc hSig hCall
        simp only [stdIntrosortU64NoBitset_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl
        · dsimp only
          refine ⟨?_, ?_⟩
          · rw [nb_placement_weak_ins]; exact hWeakIns
          · have hAddr : pl'.resolveTarget (.sym "__libcxx_sort_u64_nobitset_insertion_sort" true) 0 =
                ext.symAddr 0 :=
              nb_placement_resolve_ins pl introsortAtom.id nbIntrosortTgt nbPartialTgt nbInsTgt
            rw [hAddr]
            exact hCalls 0 1 calleeCc sig spec hCc hSig hCall
        · dsimp only
          refine ⟨?_, ?_⟩
          · rw [nb_placement_weak_self]; exact hWeakSelf
          · have hAddr : pl'.resolveTarget (.sym "__libcxx_sort_u64_nobitset_introsort" true) 0 =
                ext.symAddr 1 := by
              rw [nb_placement_resolve_self, hSelfAddr]; rfl
            rw [hAddr]
            exact hCalls 1 2 calleeCc sig spec hCc hSig hCall
        · dsimp only
          refine ⟨?_, ?_⟩
          · rw [nb_placement_weak_partial]; exact hWeakPartial
          · have hAddr : pl'.resolveTarget (.sym "__libcxx_sort_u64_nobitset_partial_sort" true) 0 =
                ext.symAddr 2 :=
              nb_placement_resolve_partial pl introsortAtom.id nbIntrosortTgt nbPartialTgt nbInsTgt
            rw [hAddr]
            exact hCalls 2 3 calleeCc sig spec hCc hSig hCall
  let vspec := V4CallSpec.ofCallSpecExact 2 5 0
    (stdIntrosortU64Spec xs depth leftmost dqSent sentVal stackNeed)
  have hSigTop : callConvToCallSig? (aapcs64CallConv 5 0 0 0 false) (stackOf (depth + 1) 1) .sysv =
      some (CallSig.c 5 0 (80 * (depth + 1)) .sysv) := by
    simp only [stackOf, beq_self_eq_true, ite_true]
    rfl
  have hAbi := abiCallOk_of_wpProgCallN_noTpidr hLinked (sym := 1) (ccId := 2)
    (cc := aapcs64CallConv 5 0 0 0 false) (sig := CallSig.c 5 0 (80 * (depth + 1)) .sysv)
    (spec := vspec) (depth + 1) hLookup2 hSigTop ?_
  · have hStackEq : stackOf (depth + 1) 1 = 80 * (depth + 1) := by simp [stackOf]
    rw [hStackEq] at hAbi
    exact fnSpecAt_of_abiCallOk_ofCallSpecExact (ccId := 2) (nArgs := 5) (nRets := 0)
      (sn := stackNeed) (stackNeed := 80 * (depth + 1)) rfl hStack hAbi
  · intro args
    change Bridges.matchGprList 5 args _ ⊢ _
    refine Bridges.matchGprList_elim 5 args _
      (fun vals => wpProgCallN arm64V4Arch .erased nbIntrosortProg ext { tlsBase := 0#64 }
        (fun o _ => onExit o) (depth + 1) 1 2 vals (vspec.post vals)) fun argBvs hLen5 => ?_
    rcases argBvs with _ | ⟨first, _ | ⟨last, _ | ⟨comp, _ | ⟨aDepth, _ | ⟨lmVal, _ | _⟩⟩⟩⟩⟩ <;>
      simp at hLen5
    change (⌜last = first + BitVec.ofNat 64 (8 * xs.length) ∧
        aDepth = BitVec.ofNat 64 depth ∧
        lmVal.getLsbD 0 = leftmost ∧
        (leftmost = false → ∀ x ∈ xs, sentVal ≤ x)⌝ ∗
      ptsTo first .full (u64ListBytes xs) ∗
      (if leftmost then emp else ptsTo (first - 8#64) dqSent (Arm64.leBytes64 sentVal))) ⊢
      wpProgCallN arm64V4Arch .erased nbIntrosortProg ext { tlsBase := 0#64 }
        (fun o _ => onExit o) (depth + 1) 1 2
        [.int .w64 first, .int .w64 last, .int .w64 comp, .int .w64 aDepth, .int .w64 lmVal]
        (vspec.post [.int .w64 first, .int .w64 last, .int .w64 comp, .int .w64 aDepth, .int .w64 lmVal])
    refine pure_sepConj_elim_left fun ⟨hLast, hADepth, hLm, hSentLe⟩ => ?_
    subst hADepth
    refine wpProgCallN_apply_lemma (A := arm64V4Arch) (P := nbIntrosortProg) (F := emp)
      (hSpec := wpProgCallN_nbIntrosort (onExit := onExit) hExtCalls depth depth xs
        first last comp lmVal leftmost dqSent sentVal (Nat.le_refl depth) hDepth hLast hLm hSentLe)
      (by change (_ ⊢ _ ∗ _); sep_perm) ?_
    intro rets
    change (_ ∗ _ ⊢ _)
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hNil => ?_)
    subst hNil
    exact Entails.trans (Entails.of_eq (sepConj_emp _)) (Entails.refl _)

/-- Placement-generic `AbiCallOk` for `std::__1::__introsort<u64_struct*, false>`, derived in 1 line
    from `libcxx_std_introsort_u64_nobitset_fnSpecAt`. -/
theorem libcxx_std_introsort_u64_nobitset_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 64)) (depth : Nat) (leftmost : Bool)
    (dqSent : Dfrac) (sentVal : BitVec 64) (stackNeed : Nat)
    (nbIntrosortTgt : TargetRef := .sym stdIntrosortU64NoBitsetSym true)
    (nbPartialTgt : TargetRef := .sym stdPartialSortU64NoBitsetSym true)
    (nbInsTgt : TargetRef := .sym stdInsertionSortU64NoBitsetSym true)
    {introsortAtom : CodeAtom}
    (hDepth : depth < 2 ^ 64)
    (hStack : 80 * (depth + 1) ≤ stackNeed)
    (hMatch : isStdIntrosortU64NoBitsetAtom nbIntrosortTgt nbPartialTgt nbInsTgt introsortAtom = true)
    (hCode : ctx ⊢ CodeAtomLoaded introsortAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded introsortAtom pl)
    (hSelfAddr : pl.resolveTarget nbIntrosortTgt 0 = pl.atomAddr introsortAtom.id)
    (hWeakSelf : pl.isUndefWeakTarget nbIntrosortTgt = false)
    (hWeakPartial : pl.isUndefWeakTarget nbPartialTgt = false)
    (hWeakIns : pl.isUndefWeakTarget nbInsTgt = false)
    (hPartial : ∀ ys : List (BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget nbPartialTgt 0) (stdPartialSortImplU64Spec ys 0))
    (hIns : ∀ ys : List (BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget nbInsTgt 0) (stdInsertionSortIncompleteU64Spec ys 0)) :
    AbiCallOk onExit (pl.atomAddr introsortAtom.id) ctx
      (stdIntrosortU64Spec xs depth leftmost dqSent sentVal stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_introsort_u64_nobitset_fnSpecAt xs depth leftmost dqSent sentVal stackNeed
      nbIntrosortTgt nbPartialTgt nbInsTgt hDepth hStack hMatch hCode hVen hSelfAddr
      hWeakSelf hWeakPartial hWeakIns hPartial hIns)

end VerifiedLibraries.Libcxx.SortU64

end
