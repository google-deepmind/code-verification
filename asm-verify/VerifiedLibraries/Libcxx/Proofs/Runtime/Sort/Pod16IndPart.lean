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
public import VerifiedLibraries.Libcxx.Proofs.Pure.Introsort
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16Defs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16IndAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16IndDefs
import ProofLib.Arm64.V5
import ProofLib.Arm64.IPM
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16V5Helpers
import VerifiedLibraries.Libcxx.Generated.StdPartLeftPod16IndDecomp
import VerifiedLibraries.Libcxx.Generated.StdPartRightPod16IndDecomp

/-!
# V5 Proofs of `__partition_with_equals_on_left` and `__partition_with_equals_on_right` (16-Byte POD, Indirect Comparator)

Verifies LLVM 22 `libc++` `std::__1::__partition_with_equals_on_left` (`77` insns, `0` relocs,
`6` `BLR`, frame `0x50`) and `std::__1::__partition_with_equals_on_right` (`77` insns, `0` relocs,
`5` `BLR`, frame `0x60`) for 16-byte POD structs with an indirect function-pointer comparator
`bool (*&)(T, T)` on ProofLib V5 Tier 0 (`MidProg`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdPartLeftPod16IndDecomp
open VerifiedLibraries.Libcxx.Generated.StdPartRightPod16IndDecomp

/-! ## 1. Shared Stride-16 Arithmetic, Swap, & `Pod16` Helpers -/

private theorem bv64_ptr_eq_iff_16 {base : BitVec 64} {n i j : Nat}
    (hva : base.toNat + 16 * n ≤ 2 ^ 48) (hi : i ≤ n) (hj : j ≤ n) :
    (base + BitVec.ofNat 64 (16 * i) == base + BitVec.ofNat 64 (16 * j)) = decide (i = j) := by
  have h1 := bv64_ptr_toNat_16 hva hi
  have h2 := bv64_ptr_toNat_16 hva hj
  by_cases h : i = j
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro heq
    have hnat := congrArg BitVec.toNat heq
    omega

private theorem bv64_ptr_ult_iff_16 {base : BitVec 64} {n i j : Nat}
    (hva : base.toNat + 16 * n ≤ 2 ^ 48) (hi : i ≤ n) (hj : j ≤ n) :
    (base + BitVec.ofNat 64 (16 * i)).ult (base + BitVec.ofNat 64 (16 * j)) = decide (i < j) := by
  rw [BitVec.ult, bv64_ptr_toNat_16 hva hi, bv64_ptr_toNat_16 hva hj]
  by_cases h : i < j
  · have h' : base.toNat + 16 * i < base.toNat + 16 * j := by omega
    simp [h, h']
  · have h' : ¬ (base.toNat + 16 * i < base.toNat + 16 * j) := by omega
    simp [h, h']

private theorem bv64_ptr_ule_iff_16 {base : BitVec 64} {n i j : Nat}
    (hva : base.toNat + 16 * n ≤ 2 ^ 48) (hi : i ≤ n) (hj : j ≤ n) :
    (base + BitVec.ofNat 64 (16 * i)).ule (base + BitVec.ofNat 64 (16 * j)) = decide (i ≤ j) := by
  rw [BitVec.ule, bv64_ptr_toNat_16 hva hi, bv64_ptr_toNat_16 hva hj]
  by_cases h : i ≤ j
  · have h' : base.toNat + 16 * i ≤ base.toNat + 16 * j := by omega
    simp [h, h']
  · have h' : ¬ (base.toNat + 16 * i ≤ base.toNat + 16 * j) := by omega
    simp [h, h']

private theorem bv64_16_mul_add_neg16 (base : BitVec 64) {i : Nat} (hi : 0 < i) :
    base + BitVec.ofNat 64 (16 * i) + 0xfffffffffffffff0#64 =
      base + BitVec.ofNat 64 (16 * (i - 1)) := by
  have h : 0xfffffffffffffff0#64 = -(16#64) := by decide
  rw [h, ← BitVec.sub_eq_add_neg]
  exact bv64_16_mul_sub_16 base hi

private theorem bv64_16_mul_add_24 (base : BitVec 64) (i : Nat) :
    base + BitVec.ofNat 64 (16 * i) + 24#64 = base + BitVec.ofNat 64 (16 * (i + 1)) + 8#64 := by
  have h : BitVec.ofNat 64 (16 * (i + 1)) = BitVec.ofNat 64 (16 * i) + 16#64 := by bv_omega
  rw [h]; bv_omega

private theorem bv64_and1_eq0_iff (r : BitVec 64) :
    ((r &&& 1#64) == 0#64) = !(r.getLsbD 0) := by
  cases h : r.getLsbD 0
  · simp only [Bool.not_false, beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hi0 : i = 0
    · subst hi0; rw [h]; rfl
    · have h1 : (1#64 : BitVec 64).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat]
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ≤ 2 ^ i := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        have hdiv : 1 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv]
      rw [h1, Bool.and_false]
  · simp only [Bool.not_true, beq_eq_false_iff_ne]
    intro heq
    have h0 := congrArg (fun v => v.getLsbD 0) heq
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at h0
    rw [h] at h0
    exact Bool.noConfusion h0

private theorem bv64_and1_ne0_iff (r : BitVec 64) :
    ((r &&& 1#64) != 0#64) = r.getLsbD 0 := by
  simp [bne, bv64_and1_eq0_iff]

private theorem ite_t {α : Type _} {b : Bool} {x y : α} (h : b = true) :
    (if b = true then x else y) = x := by rw [h]; rfl

private theorem ite_f {α : Type _} {b : Bool} {x y : α} (h : b = false) :
    (if b = true then x else y) = y := by rw [h]; rfl

private theorem arm64ExtSound_withCallInd_empty
    {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (symAddr : SymId → BitVec 64) (ccTable : CallConvTable Arm64Loc)
    (tgt : BitVec 64) (ccId : CallConvId) (spec : V4CallSpec SepProp)
    (stackOf : SymId → Nat) :
    Arm64ExtSound onExit ctx
      ((Arm64EnvCtx.empty symAddr ccTable).withCallInd tgt ccId spec) stackOf .sysv :=
  fun _ _ _ _ _ h => False.elim h

private theorem list_set_pod16_pair (xs : List Pod16) {i : Nat} (hi : i < xs.length) (p : Pod16) :
    (xs.set i (p.1, (xs[i]'hi).2)).set i (((xs.set i (p.1, (xs[i]'hi).2))[i]'(by simp [hi])).1, p.2) =
      xs.set i p := by
  rw [List.getElem_set_self, List.set_set]

private theorem reclaim_alloca16 {ab : AllocaId → BitVec 64} {tmpBs : List (BitVec 8)}
    {P Q : SepProp} (hLen : tmpBs.length = 16) (hPQ : P ⊢ Q) :
    (P ∗ ptsTo (ab 0) .full tmpBs) ⊢
      |==> (midAllocaRes «IPM».instIpmLogicAtomSep [{ size := 16, align := 16 }] ab ∗ Q) := by
  have hVa : ptsTo (ab 0) .full tmpBs ⊢ ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0) .full tmpBs := by
    have hNe : tmpBs ≠ [] := by intro h; subst h; simp at hLen
    have hB : ptsTo (ab 0) .full tmpBs ⊢ ⌜(ab 0).toNat + tmpBs.length ≤ 2 ^ 48⌝ :=
      ptsTo_va_bound hNe
    rw [hLen] at hB
    rw [← pers_and_eq_sepConj]
    exact sepAnd_intro (Entails.trans hB (pure_elim fun h => pure_intro (by omega))) (Entails.refl _)
  ipm enter as [hP, hTmp]
  ipm have [hBnd, hTmp'] consuming hTmp by hVa
  ipm update [hU] consuming hTmp' by AtomSep.IPM.ptsTo_reclaim_len (L := «IPM».instIpmLogicAtomSep) 16 hLen
  ipm have [hQ] consuming hP by hPQ
  ipm exit
  refine Entails.trans ?_ (bupd_intro _)
  change _ ⊢ (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 16 ∗ emp)) ∗ Q
  sep_perm

/-! ## 2. `__partition_with_equals_on_left` (`stdPartLeftPod16Ind_l2`) -/

private theorem stdPartLeftPod16Ind_lower_sym
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [hPers : SepPersistent ctx]
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {cmpFn : BitVec 64} {cmpStack : Nat} {real : CodeAtom}
    (hMatch : isStdPartLeftPod16IndAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack))
    (envCtx : Arm64EnvCtx)
    (hIndEq : envCtx.callsInd =
      ((Arm64EnvCtx.empty (fun _ => pl.atomAddr real.id) stdPartLeftPod16Ind_ccTable).withCallInd
        cmpFn 1 (pod16IndCmpV4Spec 1 lt valid cmpMem cmpStack)).callsInd) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr real.id) ctx envCtx
      (aapcs64CallConv 3 1 0 0 false) (80 + cmpStack) .sysv stdPartLeftPod16Ind_l2 := by
  unfold isStdPartLeftPod16IndAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  let idMap := sortIdMap1 canonStdPartLeftPod16IndId real.id
  let pl' := pullPlacement0 pl idMap id
  have hCanonId : stdPartLeftPod16IndCanonAtom.id = canonStdPartLeftPod16IndId := rfl
  have hEntry : pl'.atomAddr stdPartLeftPod16IndCanonAtom.id = pl.atomAddr real.id := by
    rw [hCanonId]; simp [pl', pullPlacement0, idMap, sortIdMap1]
  have hCode' : ctx ⊢ CodeAtomLoaded stdPartLeftPod16IndCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_retag0_match
      (by rw [hCanonId]; simp [idMap, sortIdMap1]) rfl hAlign hBytes (by rw [hRels]; rfl) rfl)
  have hVen' : ctx ⊢ AtomVeneersLoaded stdPartLeftPod16IndCanonAtom pl' :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noRelocs rfl)
  have hAllDesc : ∀ d ∈ stdPartLeftPod16Ind_hints.indCalls, d.isTail = false ∧ d.flavor = .sysv := by
    decide
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith
    onExit stdPartLeftPod16IndCanonAtom pl' ctx
    stdPartLeftPod16Ind_ccTable stdPartLeftPod16Ind_cc
    stdPartLeftPod16Ind_hints stdPartLeftPod16Ind_l1 envCtx
    cmpStack (fun d => d.stackNeed)
    (by decide) (fun _ h => h) hCode' hVen'
    stdPartLeftPod16Ind_atom_ok stdPartLeftPod16Ind_no_tpidr
    (by intro _ h; cases h)
    (by intro _ _ _ _ h; cases h)
    (hIndCalls := by
      intro desc calleeCc targetPc spec hDesc hCc hCall
      rw [hIndEq] at hCall
      rcases hCall with ⟨hTgt, hCcId, hSp⟩ | hFalse
      · subst hTgt hSp
        have hCc1 : desc.ccId = 1 := hCcId
        have hCcVal : calleeCc = aapcs64CallConv 4 1 0 0 false := by
          rw [hCc1] at hCc
          have : stdPartLeftPod16Ind_ccTable.lookup 1 = some (aapcs64CallConv 4 1 0 0 false) := by decide
          rw [this] at hCc; exact Option.some.inj hCc.symm
        have hDescProps := hAllDesc desc hDesc
        refine ⟨cmpStack, CallSig.c 4 1 cmpStack .sysv, ?_, ?_, ?_⟩
        · simp [hDescProps.1]
        · rw [hCcVal, hDescProps.2]
          exact callConvToCallSig?_aapcs64C 4 1 cmpStack .sysv (by omega) (by omega)
        · exact fnSpecAt_toCallSpec_pod16IndCmp (Nat.le_refl cmpStack) hCmp
      · exact False.elim hFalse)
  have hL2 : Arm64AbiLowerSoundTermNoTpidr onExit (pl'.atomAddr stdPartLeftPod16IndCanonAtom.id) ctx envCtx
      stdPartLeftPod16Ind_cc (stdPartLeftPod16Ind_hints.frameSize + cmpStack) .sysv stdPartLeftPod16Ind_l2 :=
    Arm64AbiLowerSoundTermNoTpidr.of_refines
      (hAlloc := (ProofLib.V4.L2.raiseFn_meta .erased stdPartLeftPod16Ind_l1 .default).2.2)
      (hCtx := Entails.refl ctx)
      (hRef := ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers
        stdPartLeftPod16Ind_l1 ProofLib.V4.L2.L2Hints.default
        (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
        (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
      hL1.forget
  have hCcEq : stdPartLeftPod16Ind_cc = aapcs64CallConv 3 1 0 0 false := by decide
  have hFrameEq : stdPartLeftPod16Ind_hints.frameSize = 80 := by decide
  rw [hEntry, hCcEq, hFrameEq] at hL2
  exact hL2

private abbrev partLeftProg : MidProg :=
  MidProg.add MidProg.empty 0 { fn := stdPartLeftPod16Ind_l2, cc := 0 }

private abbrev partLeftExt (entry cmpFn : BitVec 64)
    (lt : Pod16 → Pod16 → Bool) (valid : Pod16 → Prop) (cmpMem : SepProp) (cmpStack : Nat) :
    Arm64EnvCtx :=
  (Arm64EnvCtx.empty (fun _ => entry) stdPartLeftPod16Ind_ccTable).withCallInd
    cmpFn 1 (pod16IndCmpV4Spec 1 lt valid cmpMem cmpStack)

private abbrev wpPartLeftBlk (entry cmpFn : BitVec 64)
    (lt : Pod16 → Pod16 → Bool) (valid : Pod16 → Prop) (cmpMem : SepProp) (cmpStack : Nat)
    (onExit : ProcessOutcome → Prop) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased partLeftProg
    (partLeftExt entry cmpFn lt valid cmpMem cmpStack) { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased (partLeftExt entry cmpFn lt valid cmpMem cmpStack) { tlsBase := 0#64 }
    stdPartLeftPod16Ind_l2 ab post post (fun o _ => onExit o) blkId args

private abbrev partLeftRetPost (lt : Pod16 → Pod16 → Bool) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64) (xs : List Pod16)
    (first compSlot : BitVec 64) (ab : AllocaId → BitVec 64) (rets : List Val) : SepProp :=
  |==> (midAllocaRes «IPM».instIpmLogicAtomSep stdPartLeftPod16Ind_l2.allocas ab ∗
    matchGprList 1 rets fun rs =>
      ∃ₛ (xs' : List Pod16) (r : Nat),
        ⌜1 ≤ r ∧ r ≤ xs'.length ∧
          CallSpec.a64 (rs.map AbiVal.gpr) 0 = first + BitVec.ofNat 64 (16 * r) ∧
          xs'.Perm xs ∧
          (∀ (h0 : 0 < xs.length) (hr : r - 1 < xs'.length),
            xs'[r - 1]'hr = xs[0]'h0 ∧ IsPartLeftResult lt xs' (xs[0]'h0) r)⌝ ∗
        ptsTo first .full (pod16ListBytes xs') ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)

/-- Epilogue `B14`–`B16` of `__partition_with_equals_on_left`:
    swaps `ys[0] = pivot` into `ys[i - 1]` (if `i ≥ 2`) and returns `first + 16 * i`. -/
private theorem wpPartLeft_B14_finish
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {xs ys : List Pod16} {cmpStack : Nat}
    {first compSlot : BitVec 64} {ab : AllocaId → BitVec 64}
    {tmpBs : List (BitVec 8)} {piv : Pod16} {i : Nat}
    (hord : StrictWeakOrder lt)
    (hVa : first.toNat + 16 * ys.length ≤ 2 ^ 48)
    (hPerm : ys.Perm xs) (hTmpLen : tmpBs.length = 16)
    (hi1 : 1 ≤ i) (hiN : i ≤ ys.length)
    (hPivOrig : ∀ h0 : 0 < xs.length, xs[0]'h0 = piv)
    (hPiv0 : ys[0]'(by omega) = piv)
    (hLeft : ∀ t (ht : t < ys.length), t < i → lt piv (ys[t]'ht) = false)
    (hRight : ∀ t (ht : t < ys.length), i ≤ t → lt piv (ys[t]'ht) = true) :
    (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
      ptsTo (ab 0) .full tmpBs) ⊢
      wpPartLeftBlk entry cmpFn lt valid cmpMem cmpStack onExit ab
        (partLeftRetPost lt cmpMem dqComp cmpFn xs first compSlot ab) 14
        [.int .w64 piv.2, .int .w64 piv.1, .int .w64 first,
         .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
  have hBound64 : 16 * ys.length ≤ 2 ^ 64 := by omega
  have hSubM : first + BitVec.ofNat 64 (16 * i) - 16#64 =
      first + BitVec.ofNat 64 (16 * (i - 1)) := bv64_16_mul_sub_16 first (by omega)
  have hSub : first + BitVec.ofNat 64 (16 * i) + 0xfffffffffffffff0#64 =
      first + BitVec.ofNat 64 (16 * (i - 1)) := bv64_16_mul_add_neg16 first (by omega)
  prog_enter
  prog_steps_block
  by_cases hiEq1 : i = 1
  · subst hiEq1
    have hEq : (first == first + BitVec.ofNat 64 (16 * 1) - 16#64) = true := by
      rw [hSubM]; simp
    rw [ite_t hEq]
    prog_enter
    prog_steps_block
    refine wpOps_store_pod16_lo (i := 0) (lo' := piv.1) (hi := by omega) (hBound := hBound64)
      (hAddr := ?_) (hVal := ?_) (hCont := ?_)
    · simp [envGet, Val.as64]
    · simp [envGet]
    prog_steps_block
    refine wpOps_store_pod16_hi (i := 0) (hi' := piv.2) (hi := by simp; omega) (hBound := by simp; omega)
      (hAddr := ?_) (hVal := ?_) (hCont := ?_)
    · simp [envGet, Val.as64]
    · simp [envGet]
    rw [list_set_pod16_pair ys (by omega) piv, ← hPiv0, List.set_getElem_self]
    prog_steps_block
    dsimp only [partLeftRetPost, matchGprList, CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map]
    refine Entails.trans (Q := (ptsTo first .full (pod16ListBytes ys) ∗
      ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ∗ ptsTo (ab 0) .full tmpBs) (by sep_perm) ?_
    refine reclaim_alloca16 hTmpLen ?_
    refine Entails.trans ?_ (sepExists_intro _ ys)
    refine Entails.trans ?_ (sepExists_intro _ 1)
    refine pure_sepConj_intro_left ?_ (by sep_perm)
    refine ⟨Nat.le_refl 1, hiN, rfl, hPerm, fun h0 hr => ?_⟩
    rw [hPivOrig h0]
    exact ⟨hPiv0, hiN, hLeft, hRight⟩
  · have hNe : (first == first + BitVec.ofNat 64 (16 * i) - 16#64) = false := by
      rw [hSubM]
      have h0 := bv64_ptr_eq_iff_16 hVa (Nat.zero_le _) (show i - 1 ≤ ys.length by omega)
      simp only [Nat.mul_zero, BitVec.add_zero] at h0
      rw [h0]; simp [show 0 ≠ i - 1 by omega]
    rw [ite_f hNe]
    prog_enter
    refine wpOps_load_pod16_v128 (i := i - 1) (hi := by omega) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
    · simp [envGet, Val.as64, hSubM]
    refine wpOps_store_pod16_v128 (i := 0) (v := ys[i - 1]'(by omega)) (hi := by omega) (hBound := hBound64)
      (hAddr := ?_) (hVal := ?_) (hCont := ?_)
    · simp [envGet, Val.as64]
    · simp [envGet]
    prog_steps_block
    refine wpOps_store_pod16_lo (i := i - 1) (lo' := piv.1) (hi := by simp; omega) (hBound := by simp; omega)
      (hAddr := ?_) (hVal := ?_) (hCont := ?_)
    · simp [envGet, Val.as64, hSub]
    · simp [envGet]
    prog_steps_block
    refine wpOps_store_pod16_hi (i := i - 1) (hi' := piv.2) (hi := by simp; omega) (hBound := by simp; omega)
      (hAddr := ?_) (hVal := ?_) (hCont := ?_)
    · simp [envGet, Val.as64, hSub]
    · simp [envGet]
    rw [list_set_pod16_pair (ys.set 0 (ys[i - 1]'(by omega))) (by simp; omega) piv]
    have hSwapEq : (ys.set 0 (ys[i - 1]'(by omega))).set (i - 1) piv = listSwap ys 0 (i - 1) := by
      rw [listSwap_eq_set_set ys (by omega) (by omega), hPiv0]
    rw [hSwapEq]
    prog_steps_block
    dsimp only [partLeftRetPost, matchGprList, CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map]
    refine Entails.trans (Q := (ptsTo first .full (pod16ListBytes (listSwap ys 0 (i - 1))) ∗
      ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ∗ ptsTo (ab 0) .full tmpBs) (by sep_perm) ?_
    refine reclaim_alloca16 hTmpLen ?_
    refine Entails.trans ?_ (sepExists_intro _ (listSwap ys 0 (i - 1)))
    refine Entails.trans ?_ (sepExists_intro _ i)
    refine pure_sepConj_intro_left ?_ (by sep_perm)
    have hSwapLen : (listSwap ys 0 (i - 1)).length = ys.length := listSwap_length ys 0 (i - 1)
    refine ⟨hi1, by rw [hSwapLen]; exact hiN, rfl, (listSwap_perm ys 0 (i - 1)).trans hPerm,
      fun h0 hr => ?_⟩
    rw [hPivOrig h0]
    refine ⟨?_, by rw [hSwapLen]; exact hiN, ?_, ?_⟩
    · rw [listSwap_getElem_right ys (by omega) (by omega), hPiv0]
    · intro t ht hti
      by_cases ht0 : t = 0
      · subst ht0; rw [listSwap_getElem_left ys (by omega) (by omega)]
        exact hLeft (i - 1) (by omega) (by omega)
      · by_cases htm : t = i - 1
        · subst htm; rw [listSwap_getElem_right ys (by omega) (by omega), hPiv0]
          exact hord.irrefl piv
        · rw [listSwap_getElem_other ys (by omega) (by omega) (by omega) ht0 htm]
          exact hLeft t (by omega) hti
    · intro t ht hti
      rw [listSwap_getElem_other ys (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hRight t (by omega) hti

/-- Inner forward scan `B11` of `__partition_with_equals_on_left`:
    increments `i` until `lt piv ys[i'] = true` (guaranteed by `lt piv ys[j] = true` with `i < j`). -/
private theorem wpPartLeft_B11_scan
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {ys : List Pod16} {cmpStack : Nat}
    {first compSlot : BitVec 64} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {tmpBs : List (BitVec 8)} {piv : Pod16} {j : Nat}
    (hBound64 : 16 * ys.length ≤ 2 ^ 64)
    (hValid : ∀ x ∈ ys, valid x) (hPivValid : valid piv)
    (hjN : j < ys.length) (hGtJ : lt piv (ys[j]'hjN) = true)
    (rem : Nat) :
    ∀ (i : Nat),
      j - i = rem → i < j →
      (∀ t (ht : t < ys.length), t ≤ i → lt piv (ys[t]'ht) = false) →
      (∀ i' (hi' : i' < ys.length),
        i < i' → i' ≤ j →
        (∀ t (ht : t < ys.length), t < i' → lt piv (ys[t]'ht) = false) →
        lt piv (ys[i']'hi') = true →
        (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
          ptsTo (ab 0) .full tmpBs) ⊢
          wpPartLeftBlk entry cmpFn lt valid cmpMem cmpStack onExit ab post 12
            [.int .w64 piv.2, .int .w64 piv.1, .int .w64 first, .int .w64 compSlot,
             .int .w64 (first + BitVec.ofNat 64 (16 * j)),
             .int .w64 (first + BitVec.ofNat 64 (16 * i'))]) →
      (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
        ptsTo (ab 0) .full tmpBs) ⊢
        wpPartLeftBlk entry cmpFn lt valid cmpMem cmpStack onExit ab post 11
          [.int .w64 piv.2, .int .w64 piv.1, .int .w64 first, .int .w64 compSlot,
           .int .w64 (first + BitVec.ofNat 64 (16 * j)),
           .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
  induction rem with
  | zero => intro i hrem hij; omega
  | succ rem' ih =>
    intro i hrem hij hLeft hCont
    have hi1N : i + 1 < ys.length := by omega
    prog_enter
    prog_steps_block
    refine wpOps_load_pod16_lo (i := i + 1) (hi := hi1N) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
    · simp [envGet, Val.as64, bv64_16_mul_add_16]
    prog_steps_block
    refine wpOps_load_pod16_hi (i := i + 1) (hi := hi1N) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
    · simp [envGet, Val.as64, bv64_16_mul_add_24]
    prog_steps_block
    prog_ind_call! => r0
    · exact ⟨hPivValid, hValid _ (List.getElem_mem hi1N)⟩
    · dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map]
      refine Entails.trans (Q := ⌜r0.getLsbD 0 = lt piv (ys[i + 1]'hi1N)⌝ ∗
        (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
          ptsTo (ab 0) .full tmpBs)) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun hR0 => ?_
      prog_steps_block
      cases hCmp : lt piv (ys[i + 1]'hi1N)
      · rw [ite_t (by rw [bv64_and1_eq0_iff, hR0, hCmp]; rfl), bv64_16_mul_add_16]
        have hij1 : i + 1 < j := by
          by_cases hEq : i + 1 = j
          · exfalso; subst hEq; rw [hCmp] at hGtJ; exact Bool.noConfusion hGtJ
          · omega
        have hLeft1 : ∀ t (ht : t < ys.length), t ≤ i + 1 → lt piv (ys[t]'ht) = false := by
          intro t ht hti
          by_cases hteq : t = i + 1
          · subst hteq; exact hCmp
          · exact hLeft t ht (by omega)
        exact ih (i + 1) (by omega) hij1 hLeft1 (fun i' hi' hlt hle hL hG =>
          hCont i' hi' (by omega) hle hL hG)
      · rw [ite_f (by rw [bv64_and1_eq0_iff, hR0, hCmp]; rfl), bv64_16_mul_add_16]
        exact hCont (i + 1) hi1N (by omega) (by omega) (fun t ht hti => hLeft t ht (by omega)) hCmp

/-- Inner backward scan `B12` of `__partition_with_equals_on_left`:
    decrements `j` until `lt piv ys[j'] = false` (guaranteed by `ys[0] = piv` and `j ≥ 1`). -/
private theorem wpPartLeft_B12_scan
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {ys : List Pod16} {cmpStack : Nat}
    {first compSlot : BitVec 64} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {tmpBs : List (BitVec 8)} {piv : Pod16} {i : Nat}
    (hord : StrictWeakOrder lt)
    (hBound64 : 16 * ys.length ≤ 2 ^ 64)
    (hValid : ∀ x ∈ ys, valid x) (hPivValid : valid piv)
    (h0 : 0 < ys.length) (hPiv0 : ys[0]'h0 = piv)
    (j : Nat) :
    0 < j → j ≤ ys.length →
    (∀ t (ht : t < ys.length), j ≤ t → lt piv (ys[t]'ht) = true) →
    (∀ j' (hj' : j' < ys.length),
      j' < j →
      (∀ t (ht : t < ys.length), j' < t → lt piv (ys[t]'ht) = true) →
      lt piv (ys[j']'hj') = false →
      (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
        ptsTo (ab 0) .full tmpBs) ⊢
        wpPartLeftBlk entry cmpFn lt valid cmpMem cmpStack onExit ab post 13
          [.int .w64 piv.2, .int .w64 piv.1, .int .w64 first, .int .w64 compSlot,
           .int .w64 (first + BitVec.ofNat 64 (16 * j')),
           .int .w64 (first + BitVec.ofNat 64 (16 * i))]) →
    (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
      ptsTo (ab 0) .full tmpBs) ⊢
      wpPartLeftBlk entry cmpFn lt valid cmpMem cmpStack onExit ab post 12
        [.int .w64 piv.2, .int .w64 piv.1, .int .w64 first, .int .w64 compSlot,
         .int .w64 (first + BitVec.ofNat 64 (16 * j)),
         .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
  induction j with
  | zero => intro hj0; omega
  | succ j' ih =>
    intro _ hjN hRight hCont
    have hj'N : j' < ys.length := by omega
    prog_enter
    prog_steps_block
    refine wpOps_load_pod16_lo (i := j') (hi := hj'N) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
    · simp [envGet, Val.as64, bv64_16_mul_add_neg16 first (i := j' + 1) (by omega)]
    prog_steps_block
    refine wpOps_load_pod16_hi (i := j') (hi := hj'N) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
    · simp [envGet, Val.as64, bv64_16_mul_add_neg16 first (i := j' + 1) (by omega)]
    prog_steps_block
    prog_ind_call! => r0
    · exact ⟨hPivValid, hValid _ (List.getElem_mem hj'N)⟩
    · dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map]
      refine Entails.trans (Q := ⌜r0.getLsbD 0 = lt piv (ys[j']'hj'N)⌝ ∗
        (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
          ptsTo (ab 0) .full tmpBs)) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun hR0 => ?_
      prog_steps_block
      have hSubJ : first + BitVec.ofNat 64 (16 * (j' + 1)) + 0xfffffffffffffff0#64 =
          first + BitVec.ofNat 64 (16 * j') := by
        simpa [Nat.add_sub_cancel] using bv64_16_mul_add_neg16 first (i := j' + 1) (by omega)
      cases hCmp : lt piv (ys[j']'hj'N)
      · rw [ite_f (by rw [bv64_and1_ne0_iff, hR0, hCmp]), hSubJ]
        exact hCont j' hj'N (by omega) (fun t ht hlt => hRight t ht (by omega)) hCmp
      · rw [ite_t (by rw [bv64_and1_ne0_iff, hR0, hCmp]), hSubJ]
        have hj'Pos : 0 < j' := by
          by_cases h0eq : j' = 0
          · exfalso; subst h0eq; rw [hPiv0, hord.irrefl piv] at hCmp; exact Bool.noConfusion hCmp
          · omega
        have hRight' : ∀ t (ht : t < ys.length), j' ≤ t → lt piv (ys[t]'ht) = true := by
          intro t ht hge
          by_cases hteq : t = j'
          · subst hteq; exact hCmp
          · exact hRight t ht (by omega)
        exact ih hj'Pos (by omega) hRight' (fun j'' hj'' hlt hR hL =>
          hCont j'' hj'' (by omega) hR hL)

/-- Main Hoare swap loop `B13` → `B10` → `B11` → `B12` → `B13`, exiting to `B14`. -/
private theorem wpPartLeft_B13_loop
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {xs : List Pod16} {cmpStack : Nat}
    {first compSlot : BitVec 64} {ab : AllocaId → BitVec 64}
    {piv : Pod16}
    (hord : StrictWeakOrder lt)
    (hVaOrig : first.toNat + 16 * xs.length ≤ 2 ^ 48)
    (hValidOrig : ∀ x ∈ xs, valid x)
    (hPivOrig : ∀ h0 : 0 < xs.length, xs[0]'h0 = piv)
    (hPivValid : valid piv)
    (gap : Nat) :
    ∀ (ys : List Pod16) (tmpBs : List (BitVec 8)) (i j : Nat),
      j - i ≤ gap →
      ys.Perm xs → tmpBs.length = 16 →
      (hi1 : 1 ≤ i) → (hiN : i < ys.length) → (hjN : j < ys.length) →
      ys[0]'(by omega) = piv →
      (∀ t (ht : t < ys.length), t < i → lt piv (ys[t]'ht) = false) →
      lt piv (ys[i]'hiN) = true →
      (∀ t (ht : t < ys.length), j < t → lt piv (ys[t]'ht) = true) →
      lt piv (ys[j]'hjN) = false →
      (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
        ptsTo (ab 0) .full tmpBs) ⊢
        wpPartLeftBlk entry cmpFn lt valid cmpMem cmpStack onExit ab
          (partLeftRetPost lt cmpMem dqComp cmpFn xs first compSlot ab) 13
          [.int .w64 piv.2, .int .w64 piv.1, .int .w64 first, .int .w64 compSlot,
           .int .w64 (first + BitVec.ofNat 64 (16 * j)),
           .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
  induction gap with
  | zero =>
    intro ys tmpBs i j hgap hPerm hTmpLen hi1 hiN hjN hPiv0 hLeft hGtI hRight hLeJ
    have hLenEq : ys.length = xs.length := hPerm.length_eq
    have hVa : first.toNat + 16 * ys.length ≤ 2 ^ 48 := by rw [hLenEq]; exact hVaOrig
    have hNotLt : ¬ (i < j) := by omega
    prog_enter
    prog_steps_block
    rw [ite_f (by rw [bv64_ptr_ult_iff_16 hVa (by omega) (by omega)]; simp [hNotLt])]
    have hjLtI : j < i := by
      by_cases hij : j = i
      · exfalso; subst hij; rw [hGtI] at hLeJ; exact Bool.noConfusion hLeJ
      · omega
    exact wpPartLeft_B14_finish hord hVa hPerm hTmpLen hi1 (by omega) hPivOrig hPiv0 hLeft
      (fun t ht hti => hRight t ht (by omega))
  | succ gap' ih =>
    intro ys tmpBs i j hgap hPerm hTmpLen hi1 hiN hjN hPiv0 hLeft hGtI hRight hLeJ
    have hLenEq : ys.length = xs.length := hPerm.length_eq
    have hVa : first.toNat + 16 * ys.length ≤ 2 ^ 48 := by rw [hLenEq]; exact hVaOrig
    have hBound64 : 16 * ys.length ≤ 2 ^ 64 := by omega
    prog_enter
    prog_steps_block
    by_cases hij : i < j
    · rw [ite_t (by rw [bv64_ptr_ult_iff_16 hVa (by omega) (by omega)]; simp [hij])]
      -- B10: swap ys[i] and ys[j] via [ab 0]
      prog_enter
      refine wpOps_load_pod16_v128 (i := i) (hi := hiN) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
      · simp [envGet, Val.as64]
      prog_steps_block
      refine Entails.trans (Q := ptsTo first .full (pod16ListBytes ys) ∗
        (ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
          ptsTo (ab 0) .full (Val.encodeLE .w128 (.v128 (pod16ToU128 (ys[i]'hiN)))))) (by sep_perm) ?_
      refine wpOps_load_pod16_v128 (i := j) (hi := hjN) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
      · simp [envGet, Val.as64]
      refine wpOps_store_pod16_v128 (i := i) (v := ys[j]'hjN) (hi := hiN) (hBound := hBound64)
        (hAddr := ?_) (hVal := ?_) (hCont := ?_)
      · simp [envGet, Val.as64]
      · simp [envGet]
      prog_steps_block
      refine Entails.trans (Q := ptsTo first .full (pod16ListBytes (ys.set i (ys[j]'hjN))) ∗
        (ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
          ptsTo (ab 0) .full (Val.encodeLE .w128 (.v128 (pod16ToU128 (ys[i]'hiN)))))) (by sep_perm) ?_
      refine wpOps_store_pod16_v128 (i := j) (v := ys[i]'hiN) (hi := by simp; omega)
        (hBound := by simp; omega) (hAddr := ?_) (hVal := ?_) (hCont := ?_)
      · simp [envGet, Val.as64]
      · simp [envGet]
      rw [← listSwap_eq_set_set ys hiN hjN]
      have hEncLen : (Val.encodeLE .w128 (.v128 (pod16ToU128 (ys[i]'hiN)))).length = 16 := by
        simp [Val.encodeLE]
      prog_term; prog_term
      let ys1 := listSwap ys i j
      have hPerm1 : ys1.Perm xs := (listSwap_perm ys i j).trans hPerm
      have hLen1 : ys1.length = ys.length := listSwap_length ys i j
      have hValid1 : ∀ x ∈ ys1, valid x := valid_of_perm hValidOrig hPerm1
      have hBound1 : 16 * ys1.length ≤ 2 ^ 64 := by rw [hLen1]; exact hBound64
      have hPiv01 : ys1[0]'(by omega) = piv := by
        dsimp only [ys1]
        rw [listSwap_getElem_other ys hiN hjN (by omega) (by omega) (by omega)]
        exact hPiv0
      have hGtJ1 : lt piv (ys1[j]'(by omega)) = true := by
        dsimp only [ys1]; rw [listSwap_getElem_right ys hiN hjN]; exact hGtI
      have hLeft1 : ∀ t (ht : t < ys1.length), t ≤ i → lt piv (ys1[t]'ht) = false := by
        intro t ht hti
        dsimp only [ys1]
        by_cases hteq : t = i
        · subst hteq; rw [listSwap_getElem_left ys hiN hjN]; exact hLeJ
        · rw [listSwap_getElem_other ys hiN hjN (by omega) hteq (by omega)]
          exact hLeft t (by omega) (by omega)
      have hRight1 : ∀ t (ht : t < ys1.length), j ≤ t → lt piv (ys1[t]'ht) = true := by
        intro t ht hjt
        dsimp only [ys1]
        by_cases hteq : t = j
        · subst hteq; rw [listSwap_getElem_right ys hiN hjN]; exact hGtI
        · rw [listSwap_getElem_other ys hiN hjN (by omega) (by omega) hteq]
          exact hRight t (by omega) (by omega)
      refine wpPartLeft_B11_scan hBound1 hValid1 hPivValid (by omega) hGtJ1 (j - i) i rfl hij hLeft1 ?_
      intro i' hi' hii' hi'j hLeft' hGtI'
      refine wpPartLeft_B12_scan hord hBound1 hValid1 hPivValid (by omega) hPiv01 j (by omega) (by omega) hRight1 ?_
      intro j' hj' hj'lt hRight' hLeJ'
      exact ih ys1 _ i' j' (by omega) hPerm1 hEncLen
        (by omega) hi' hj' hPiv01 hLeft' hGtI' hRight' hLeJ'
    · rw [ite_f (by rw [bv64_ptr_ult_iff_16 hVa (by omega) (by omega)]; simp [hij])]
      have hjLtI : j < i := by
        by_cases heq : j = i
        · exfalso; subst heq; rw [hGtI] at hLeJ; exact Bool.noConfusion hLeJ
        · omega
      exact wpPartLeft_B14_finish hord hVa hPerm hTmpLen hi1 (by omega) hPivOrig hPiv0 hLeft
        (fun t ht hti => hRight t ht (by omega))

/-- Initial backward scan `B8` (`B8` → `B9` → `B13`) of `__partition_with_equals_on_left`. -/
private theorem wpPartLeft_B8_scan
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {xs : List Pod16} {cmpStack : Nat}
    {first compSlot : BitVec 64} {ab : AllocaId → BitVec 64}
    {tmpBs : List (BitVec 8)} {piv : Pod16} {i : Nat}
    (hord : StrictWeakOrder lt)
    (hVa : first.toNat + 16 * xs.length ≤ 2 ^ 48)
    (hValid : ∀ x ∈ xs, valid x) (hPivValid : valid piv)
    (hTmpLen : tmpBs.length = 16)
    (hi1 : 1 ≤ i) (hiN : i < xs.length)
    (hPiv0 : xs[0]'(by omega) = piv)
    (hLeft : ∀ t (ht : t < xs.length), t < i → lt piv (xs[t]'ht) = false)
    (hGtI : lt piv (xs[i]'hiN) = true)
    (j : Nat) :
    0 < j → j ≤ xs.length →
    (∀ t (ht : t < xs.length), j ≤ t → lt piv (xs[t]'ht) = true) →
    (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
      ptsTo (ab 0) .full tmpBs) ⊢
      wpPartLeftBlk entry cmpFn lt valid cmpMem cmpStack onExit ab
        (partLeftRetPost lt cmpMem dqComp cmpFn xs first compSlot ab) 8
        [.int .w64 piv.2, .int .w64 piv.1, .int .w64 first, .int .w64 compSlot,
         .int .w64 (first + BitVec.ofNat 64 (16 * j)),
         .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
  have hBound64 : 16 * xs.length ≤ 2 ^ 64 := by omega
  induction j with
  | zero => intro hj0; omega
  | succ j' ih =>
    intro _ hjN hRight
    have hj'N : j' < xs.length := by omega
    prog_enter
    prog_steps_block
    refine wpOps_load_pod16_lo (i := j') (hi := hj'N) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
    · simp [envGet, Val.as64, bv64_16_mul_add_neg16 first (i := j' + 1) (by omega)]
    prog_steps_block
    refine wpOps_load_pod16_hi (i := j') (hi := hj'N) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
    · simp [envGet, Val.as64, bv64_16_mul_add_neg16 first (i := j' + 1) (by omega)]
    prog_steps_block
    prog_ind_call! => r0
    · exact ⟨hPivValid, hValid _ (List.getElem_mem hj'N)⟩
    · dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map]
      refine Entails.trans (Q := ⌜r0.getLsbD 0 = lt piv (xs[j']'hj'N)⌝ ∗
        (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
          ptsTo (ab 0) .full tmpBs)) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun hR0 => ?_
      prog_steps_block
      have hSubJ : first + BitVec.ofNat 64 (16 * (j' + 1)) + 0xfffffffffffffff0#64 =
          first + BitVec.ofNat 64 (16 * j') := by
        simpa [Nat.add_sub_cancel] using bv64_16_mul_add_neg16 first (i := j' + 1) (by omega)
      cases hCmp : lt piv (xs[j']'hj'N)
      · rw [ite_f (by rw [bv64_and1_ne0_iff, hR0, hCmp]), hSubJ]
        prog_steps_block
        exact wpPartLeft_B13_loop hord hVa hValid (fun _ => hPiv0) hPivValid (j' - i)
          xs tmpBs i j' (Nat.le_refl _) (List.Perm.refl _) hTmpLen hi1 hiN hj'N hPiv0
          hLeft hGtI (fun t ht hlt => hRight t ht (by omega)) hCmp
      · rw [ite_t (by rw [bv64_and1_ne0_iff, hR0, hCmp]), hSubJ]
        have hj'Pos : 0 < j' := by
          by_cases h0eq : j' = 0
          · exfalso; subst h0eq; rw [hPiv0, hord.irrefl piv] at hCmp; exact Bool.noConfusion hCmp
          · omega
        have hRight' : ∀ t (ht : t < xs.length), j' ≤ t → lt piv (xs[t]'ht) = true := by
          intro t ht hge
          by_cases hteq : t = j'
          · subst hteq; exact hCmp
          · exact hRight t ht (by omega)
        exact ih hj'Pos (by omega) hRight'

/-- Join block `B7` after initial forward scan of `__partition_with_equals_on_left`. -/
private theorem wpPartLeft_B7_join
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {xs : List Pod16} {cmpStack : Nat}
    {first compSlot : BitVec 64} {ab : AllocaId → BitVec 64}
    {tmpBs : List (BitVec 8)} {piv : Pod16} {i : Nat}
    (hord : StrictWeakOrder lt)
    (hVa : first.toNat + 16 * xs.length ≤ 2 ^ 48)
    (hValid : ∀ x ∈ xs, valid x) (hPivValid : valid piv)
    (hTmpLen : tmpBs.length = 16)
    (hi1 : 1 ≤ i) (hiN : i ≤ xs.length)
    (hPiv0 : xs[0]'(by omega) = piv)
    (hLeft : ∀ t (ht : t < xs.length), t < i → lt piv (xs[t]'ht) = false)
    (hGtIfLt : ∀ hi' : i < xs.length, lt piv (xs[i]'hi') = true) :
    (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
      ptsTo (ab 0) .full tmpBs) ⊢
      wpPartLeftBlk entry cmpFn lt valid cmpMem cmpStack onExit ab
        (partLeftRetPost lt cmpMem dqComp cmpFn xs first compSlot ab) 7
        [.int .w64 piv.2, .int .w64 piv.1, .int .w64 first, .int .w64 compSlot,
         .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
         .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
  prog_enter
  prog_steps_block
  by_cases hiEqN : xs.length ≤ i
  · have hEq : i = xs.length := by omega
    subst hEq
    rw [ite_t (by rw [bv64_ptr_ule_iff_16 hVa (Nat.le_refl _) (Nat.le_refl _)]; simp)]
    -- B13 with i = j = n -> immediately exits to B14
    prog_enter
    prog_steps_block
    rw [ite_f (by rw [bv64_ptr_ult_iff_16 hVa (Nat.le_refl _) (Nat.le_refl _)]; simp)]
    exact wpPartLeft_B14_finish hord hVa (List.Perm.refl _) hTmpLen hi1 (Nat.le_refl _)
      (fun _ => hPiv0) hPiv0 hLeft (fun t ht hge => by omega)
  · rw [ite_f (by rw [bv64_ptr_ule_iff_16 hVa (Nat.le_refl _) hiN]; simp [hiEqN])]
    have hiLtN : i < xs.length := by omega
    exact wpPartLeft_B8_scan hord hVa hValid hPivValid hTmpLen hi1 hiLtN hPiv0 hLeft
      (hGtIfLt hiLtN) xs.length (by omega) (Nat.le_refl _) (fun t ht hge => by omega)

/-- Unguarded initial forward scan `B2` (`lt piv xs[n - 1] = true`). -/
private theorem wpPartLeft_B2_scan
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {xs : List Pod16} {cmpStack : Nat}
    {first compSlot : BitVec 64} {ab : AllocaId → BitVec 64}
    {tmpBs : List (BitVec 8)} {piv : Pod16}
    (hord : StrictWeakOrder lt)
    (hVa : first.toNat + 16 * xs.length ≤ 2 ^ 48)
    (hValid : ∀ x ∈ xs, valid x) (hPivValid : valid piv)
    (hTmpLen : tmpBs.length = 16)
    (hLen : 1 ≤ xs.length) (hPiv0 : xs[0]'(by omega) = piv)
    (hGtLast : lt piv (xs[xs.length - 1]'(by omega)) = true)
    (rem : Nat) :
    ∀ (i : Nat),
      (xs.length - 1) - i = rem → i < xs.length - 1 →
      (∀ t (ht : t < xs.length), t ≤ i → lt piv (xs[t]'ht) = false) →
      (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
        ptsTo (ab 0) .full tmpBs) ⊢
        wpPartLeftBlk entry cmpFn lt valid cmpMem cmpStack onExit ab
          (partLeftRetPost lt cmpMem dqComp cmpFn xs first compSlot ab) 2
          [.int .w64 piv.2, .int .w64 piv.1, .int .w64 first, .int .w64 compSlot,
           .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
           .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
  have hBound64 : 16 * xs.length ≤ 2 ^ 64 := by omega
  induction rem with
  | zero => intro i hrem hilt; omega
  | succ rem' ih =>
    intro i hrem hilt hLeft
    have hi1N : i + 1 < xs.length := by omega
    prog_enter
    prog_steps_block
    refine wpOps_load_pod16_lo (i := i + 1) (hi := hi1N) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
    · simp [envGet, Val.as64, bv64_16_mul_add_16]
    prog_steps_block
    refine wpOps_load_pod16_hi (i := i + 1) (hi := hi1N) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
    · simp [envGet, Val.as64, bv64_16_mul_add_24]
    prog_steps_block
    prog_ind_call! => r0
    · exact ⟨hPivValid, hValid _ (List.getElem_mem hi1N)⟩
    · dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map]
      refine Entails.trans (Q := ⌜r0.getLsbD 0 = lt piv (xs[i + 1]'hi1N)⌝ ∗
        (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
          ptsTo (ab 0) .full tmpBs)) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun hR0 => ?_
      prog_steps_block
      cases hCmp : lt piv (xs[i + 1]'hi1N)
      · rw [ite_t (by rw [bv64_and1_eq0_iff, hR0, hCmp]; rfl), bv64_16_mul_add_16]
        have hilt1 : i + 1 < xs.length - 1 := by
          by_cases hEq : i + 1 = xs.length - 1
          · exfalso; simp only [hEq] at hCmp; rw [hCmp] at hGtLast; exact Bool.noConfusion hGtLast
          · omega
        have hLeft1 : ∀ t (ht : t < xs.length), t ≤ i + 1 → lt piv (xs[t]'ht) = false := by
          intro t ht hti
          by_cases hteq : t = i + 1
          · subst hteq; exact hCmp
          · exact hLeft t ht (by omega)
        exact ih (i + 1) (by omega) hilt1 hLeft1
      · rw [ite_f (by rw [bv64_and1_eq0_iff, hR0, hCmp]; rfl), bv64_16_mul_add_16]
        prog_steps_block
        exact wpPartLeft_B7_join hord hVa hValid hPivValid hTmpLen (by omega) (by omega) hPiv0
          (fun t ht hti => hLeft t ht (by omega)) (fun _ => hCmp)

/-- Guarded initial forward scan `B5` (`lt piv xs[n - 1] = false`). -/
private theorem wpPartLeft_B5_scan
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {xs : List Pod16} {cmpStack : Nat}
    {first compSlot : BitVec 64} {ab : AllocaId → BitVec 64}
    {tmpBs : List (BitVec 8)} {piv : Pod16}
    (hord : StrictWeakOrder lt)
    (hVa : first.toNat + 16 * xs.length ≤ 2 ^ 48)
    (hValid : ∀ x ∈ xs, valid x) (hPivValid : valid piv)
    (hTmpLen : tmpBs.length = 16)
    (hLen : 1 ≤ xs.length) (hPiv0 : xs[0]'(by omega) = piv)
    (rem : Nat) :
    ∀ (i : Nat),
      xs.length - i = rem → 1 ≤ i → i ≤ xs.length →
      (∀ t (ht : t < xs.length), t < i → lt piv (xs[t]'ht) = false) →
      (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
        ptsTo (ab 0) .full tmpBs) ⊢
        wpPartLeftBlk entry cmpFn lt valid cmpMem cmpStack onExit ab
          (partLeftRetPost lt cmpMem dqComp cmpFn xs first compSlot ab) 5
          [.int .w64 piv.2, .int .w64 piv.1, .int .w64 first, .int .w64 compSlot,
           .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
           .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
  have hBound64 : 16 * xs.length ≤ 2 ^ 64 := by omega
  induction rem with
  | zero =>
    intro i hrem hi1 hiN hLeft
    have hEq : i = xs.length := by omega
    subst hEq
    prog_enter
    prog_steps_block
    rw [ite_t (by rw [bv64_ptr_ule_iff_16 hVa (Nat.le_refl _) (Nat.le_refl _)]; simp)]
    exact wpPartLeft_B7_join hord hVa hValid hPivValid hTmpLen hi1 (Nat.le_refl _) hPiv0 hLeft
      (fun h => by omega)
  | succ rem' ih =>
    intro i hrem hi1 hiN hLeft
    have hiLtN : i < xs.length := by omega
    prog_enter
    prog_steps_block
    have hNotLe : ¬ (xs.length ≤ i) := by omega
    rw [ite_f (by rw [bv64_ptr_ule_iff_16 hVa (Nat.le_refl _) hiN]; simp [hNotLe])]
    -- B6: load xs[i], call cmp(piv, xs[i])
    prog_enter
    refine wpOps_load_pod16_lo (i := i) (hi := hiLtN) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
    · simp [envGet, Val.as64]
    prog_steps_block
    refine wpOps_load_pod16_hi (i := i) (hi := hiLtN) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
    · simp [envGet, Val.as64]
    prog_steps_block
    prog_ind_call! => r0
    · exact ⟨hPivValid, hValid _ (List.getElem_mem hiLtN)⟩
    · dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map]
      refine Entails.trans (Q := ⌜r0.getLsbD 0 = lt piv (xs[i]'hiLtN)⌝ ∗
        (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
          ptsTo (ab 0) .full tmpBs)) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun hR0 => ?_
      prog_steps_block
      cases hCmp : lt piv (xs[i]'hiLtN)
      · rw [ite_t (by rw [bv64_and1_eq0_iff, hR0, hCmp]; rfl), bv64_16_mul_add_16]
        have hLeft1 : ∀ t (ht : t < xs.length), t < i + 1 → lt piv (xs[t]'ht) = false := by
          intro t ht hti
          by_cases hteq : t = i
          · subst hteq; exact hCmp
          · exact hLeft t ht (by omega)
        exact ih (i + 1) (by omega) (by omega) (by omega) hLeft1
      · rw [ite_f (by rw [bv64_and1_eq0_iff, hR0, hCmp]; rfl)]
        exact wpPartLeft_B7_join hord hVa hValid hPivValid hTmpLen hi1 hiN hPiv0 hLeft
          (fun _ => hCmp)

public section

/-- Placement-generic `FnSpecAt` for `std::__1::__partition_with_equals_on_left` on 16-byte POD
    structs with an indirect comparator `bool (*&)(T, T)`. -/
theorem libcxx_std_part_left_pod16_ind_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (lt : Pod16 → Pod16 → Bool) (valid : Pod16 → Prop) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64) (xs : List Pod16) (cmpStack : Nat)
    {real : CodeAtom}
    (hord : StrictWeakOrder lt)
    (hMatch : isStdPartLeftPod16IndAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stdPartLeftPod16IndSpec lt valid cmpMem dqComp cmpFn xs cmpStack) := by
  let ext := partLeftExt (pl.atomAddr real.id) cmpFn lt valid cmpMem cmpStack
  let stackOf : SymId → Nat := fun _ => 80 + cmpStack
  have hLookup0 : stdPartLeftPod16Ind_ccTable.lookup 0 = some (aapcs64CallConv 3 1 0 0 false) := by decide
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCallInd_empty _ _ _ _ _ _
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 0) (ccId := 0) (nArgs := 3) (nRets := 1) (sn := 80 + cmpStack)
    (fn := stdPartLeftPod16Ind_l2)
    (spec := stdPartLeftPod16IndSpec lt valid cmpMem dqComp cmpFn xs cmpStack)
    hExt hLookup0 rfl (Nat.le_refl _)
    (fun envCtx _ hIndEq _ _ =>
      stdPartLeftPod16Ind_lower_sym hMatch hCode hCmp envCtx hIndEq)
    ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdPartLeftPod16IndSpec, CallSpec.fn3]
  refine matchGprList_elim3 (Q := fun a =>
    wpProgCall arm64V4Arch .erased partLeftProg ext { tlsBase := 0#64 } (fun o _ => onExit o)
      0 0 a (fun rets => matchGprList 3 a fun xs_1 => matchGprList 1 rets fun rs =>
        ∃ₛ (xs' : List Pod16) (r : Nat),
          ⌜1 ≤ r ∧ r ≤ xs'.length ∧
            CallSpec.a64 (rs.map AbiVal.gpr) 0 =
              CallSpec.a64 (xs_1.map AbiVal.gpr) 0 + BitVec.ofNat 64 (16 * r) ∧
            xs'.Perm xs ∧
            (∀ (h0 : 0 < xs.length) (hr : r - 1 < xs'.length),
              xs'[r - 1]'hr = xs[0]'h0 ∧ IsPartLeftResult lt xs' (xs[0]'h0) r)⌝ ∗
          ptsTo (CallSpec.a64 (xs_1.map AbiVal.gpr) 0) .full (pod16ListBytes xs') ∗
          ptsToU64 (CallSpec.a64 (xs_1.map AbiVal.gpr) 2) dqComp cmpFn ∗ cmpMem))
    fun first last compSlot => ?_
  dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, matchGprList]
  refine pure_sepConj_elim_left fun ⟨hLast, hLen, hValid⟩ => ?_
  have hNe : xs ≠ [] := by intro h; subst h; simp at hLen
  refine Entails.trans (sepConj_mono_left _ (ptsTo_pod16List_va_bound_full first .full xs hNe)) ?_
  refine Entails.trans (Q := ⌜first.toNat + 16 * xs.length ≤ 2 ^ 48⌝ ∗
    (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)) (by sep_perm) ?_
  refine pure_sepConj_elim_left fun hVa => ?_
  have hBound64 : 16 * xs.length ≤ 2 ^ 64 := by omega
  have hPivValid : valid (xs[0]'(by omega)) := hValid _ (List.getElem_mem (by omega))
  subst hLast
  prog_inline
  intro ab _
  prog_alloca_split (ab 0) into [16]
  prog_enter
  prog_materialize (ab 0)
  intro tmpBs hTmpLen
  refine Entails.trans (Q := ptsTo first .full (pod16ListBytes xs) ∗
    (ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ ptsTo (ab 0) .full tmpBs)) (by sep_perm) ?_
  refine wpOps_load_pod16_lo (i := 0) (hi := by omega) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
  · simp [envGet, Val.as64]
  prog_steps_block
  refine wpOps_load_pod16_hi (i := 0) (hi := by omega) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
  · simp [envGet, Val.as64]
  prog_steps_block
  refine wpOps_load_pod16_lo (i := xs.length - 1) (hi := by omega) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
  · simp [envGet, Val.as64, bv64_16_mul_add_neg16 first (i := xs.length) (by omega)]
  prog_steps_block
  refine wpOps_load_pod16_hi (i := xs.length - 1) (hi := by omega) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
  · simp [envGet, Val.as64, bv64_16_mul_add_neg16 first (i := xs.length) (by omega)]
  prog_steps_block
  prog_ind_call! => r0
  · exact ⟨hPivValid, hValid _ (List.getElem_mem (by omega))⟩
  · dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map]
    refine Entails.trans (Q := ⌜r0.getLsbD 0 = lt (xs[0]'(by omega)) (xs[xs.length - 1]'(by omega))⌝ ∗
      (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
        ptsTo (ab 0) .full tmpBs)) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hR0 => ?_
    prog_steps_block
    cases hCmp0 : lt (xs[0]'(by omega)) (xs[xs.length - 1]'(by omega))
    · rw [ite_t (by rw [bv64_and1_eq0_iff, hR0, hCmp0]; rfl)]
      prog_steps_block
      exact wpPartLeft_B5_scan hord hVa hValid hPivValid hTmpLen hLen rfl (xs.length - 1) 1
        rfl (Nat.le_refl 1) hLen (fun t ht hlt => by
          have ht0 : t = 0 := by omega
          subst ht0; exact hord.irrefl _)
    · rw [ite_f (by rw [bv64_and1_eq0_iff, hR0, hCmp0]; rfl)]
      prog_steps_block
      have hGt1 : 0 < xs.length - 1 := by
        by_cases h1 : xs.length = 1
        · exfalso
          have h0eq : xs.length - 1 = 0 := by omega
          simp only [h0eq, hord.irrefl] at hCmp0
          exact Bool.noConfusion hCmp0
        · omega
      have hB2 := wpPartLeft_B2_scan (onExit := onExit) (entry := pl.atomAddr real.id)
        (cmpMem := cmpMem) (dqComp := dqComp) (cmpFn := cmpFn) (cmpStack := cmpStack)
        (compSlot := compSlot) (ab := ab)
        hord hVa hValid hPivValid hTmpLen hLen rfl hCmp0
        (xs.length - 1) 0 (by omega) hGt1 (fun t ht hle => by
          have ht0 : t = 0 := by omega
          subst ht0; exact hord.irrefl _)
      have hZero : first + BitVec.ofNat 64 (16 * 0) = first := by simp
      rw [hZero] at hB2
      exact hB2

/-- Placement-generic `AbiCallOk` for `std::__1::__partition_with_equals_on_left` on 16-byte POD
    structs with an indirect comparator `bool (*&)(T, T)`. -/
theorem libcxx_std_part_left_pod16_ind_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (lt : Pod16 → Pod16 → Bool) (valid : Pod16 → Prop) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64) (xs : List Pod16) (cmpStack : Nat)
    {real : CodeAtom}
    (hord : StrictWeakOrder lt)
    (hMatch : isStdPartLeftPod16IndAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stdPartLeftPod16IndSpec lt valid cmpMem dqComp cmpFn xs cmpStack).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_part_left_pod16_ind_fnSpecAt lt valid cmpMem dqComp cmpFn xs cmpStack
      hord hMatch hCode hCmp)

end

/-! ## 3. `__partition_with_equals_on_right` (`stdPartRightPod16Ind_l2`) -/

private theorem stdPartRightPod16Ind_lower_sym
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [hPers : SepPersistent ctx]
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {cmpFn : BitVec 64} {cmpStack : Nat} {real : CodeAtom}
    (hMatch : isStdPartRightPod16IndAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack))
    (envCtx : Arm64EnvCtx)
    (hIndEq : envCtx.callsInd =
      ((Arm64EnvCtx.empty (fun _ => pl.atomAddr real.id) stdPartRightPod16Ind_ccTable).withCallInd
        cmpFn 1 (pod16IndCmpV4Spec 1 lt valid cmpMem cmpStack)).callsInd) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr real.id) ctx envCtx
      (aapcs64CallConv 3 2 0 0 false) (96 + cmpStack) .sysv stdPartRightPod16Ind_l2 := by
  unfold isStdPartRightPod16IndAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  let idMap := sortIdMap1 canonStdPartRightPod16IndId real.id
  let pl' := pullPlacement0 pl idMap id
  have hCanonId : stdPartRightPod16IndCanonAtom.id = canonStdPartRightPod16IndId := rfl
  have hEntry : pl'.atomAddr stdPartRightPod16IndCanonAtom.id = pl.atomAddr real.id := by
    rw [hCanonId]; simp [pl', pullPlacement0, idMap, sortIdMap1]
  have hCode' : ctx ⊢ CodeAtomLoaded stdPartRightPod16IndCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_retag0_match
      (by rw [hCanonId]; simp [idMap, sortIdMap1]) rfl hAlign hBytes (by rw [hRels]; rfl) rfl)
  have hVen' : ctx ⊢ AtomVeneersLoaded stdPartRightPod16IndCanonAtom pl' :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noRelocs rfl)
  have hAllDesc : ∀ d ∈ stdPartRightPod16Ind_hints.indCalls, d.isTail = false ∧ d.flavor = .sysv := by
    decide
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith
    onExit stdPartRightPod16IndCanonAtom pl' ctx
    stdPartRightPod16Ind_ccTable stdPartRightPod16Ind_cc
    stdPartRightPod16Ind_hints stdPartRightPod16Ind_l1 envCtx
    cmpStack (fun d => d.stackNeed)
    (by decide) (fun _ h => h) hCode' hVen'
    stdPartRightPod16Ind_atom_ok stdPartRightPod16Ind_no_tpidr
    (by intro _ h; cases h)
    (by intro _ _ _ _ h; cases h)
    (hIndCalls := by
      intro desc calleeCc targetPc spec hDesc hCc hCall
      rw [hIndEq] at hCall
      rcases hCall with ⟨hTgt, hCcId, hSp⟩ | hFalse
      · subst hTgt hSp
        have hCc1 : desc.ccId = 1 := hCcId
        have hCcVal : calleeCc = aapcs64CallConv 4 1 0 0 false := by
          rw [hCc1] at hCc
          have : stdPartRightPod16Ind_ccTable.lookup 1 = some (aapcs64CallConv 4 1 0 0 false) := by decide
          rw [this] at hCc; exact Option.some.inj hCc.symm
        have hDescProps := hAllDesc desc hDesc
        refine ⟨cmpStack, CallSig.c 4 1 cmpStack .sysv, ?_, ?_, ?_⟩
        · simp [hDescProps.1]
        · rw [hCcVal, hDescProps.2]
          exact callConvToCallSig?_aapcs64C 4 1 cmpStack .sysv (by omega) (by omega)
        · exact fnSpecAt_toCallSpec_pod16IndCmp (Nat.le_refl cmpStack) hCmp
      · exact False.elim hFalse)
  have hL2 : Arm64AbiLowerSoundTermNoTpidr onExit (pl'.atomAddr stdPartRightPod16IndCanonAtom.id) ctx envCtx
      stdPartRightPod16Ind_cc (stdPartRightPod16Ind_hints.frameSize + cmpStack) .sysv stdPartRightPod16Ind_l2 :=
    Arm64AbiLowerSoundTermNoTpidr.of_refines
      (hAlloc := (ProofLib.V4.L2.raiseFn_meta .erased stdPartRightPod16Ind_l1 .default).2.2)
      (hCtx := Entails.refl ctx)
      (hRef := ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers
        stdPartRightPod16Ind_l1 ProofLib.V4.L2.L2Hints.default
        (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
        (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
      hL1.forget
  have hCcEq : stdPartRightPod16Ind_cc = aapcs64CallConv 3 2 0 0 false := by decide
  have hFrameEq : stdPartRightPod16Ind_hints.frameSize = 96 := by decide
  rw [hEntry, hCcEq, hFrameEq] at hL2
  exact hL2

private abbrev partRightProg : MidProg :=
  MidProg.add MidProg.empty 0 { fn := stdPartRightPod16Ind_l2, cc := 0 }

private abbrev partRightExt (entry cmpFn : BitVec 64)
    (lt : Pod16 → Pod16 → Bool) (valid : Pod16 → Prop) (cmpMem : SepProp) (cmpStack : Nat) :
    Arm64EnvCtx :=
  (Arm64EnvCtx.empty (fun _ => entry) stdPartRightPod16Ind_ccTable).withCallInd
    cmpFn 1 (pod16IndCmpV4Spec 1 lt valid cmpMem cmpStack)

private abbrev wpPartRightBlk (entry cmpFn : BitVec 64)
    (lt : Pod16 → Pod16 → Bool) (valid : Pod16 → Prop) (cmpMem : SepProp) (cmpStack : Nat)
    (onExit : ProcessOutcome → Prop) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased partRightProg
    (partRightExt entry cmpFn lt valid cmpMem cmpStack) { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased (partRightExt entry cmpFn lt valid cmpMem cmpStack) { tlsBase := 0#64 }
    stdPartRightPod16Ind_l2 ab post post (fun o _ => onExit o) blkId args

private abbrev partRightRetPost (lt : Pod16 → Pod16 → Bool) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64) (xs : List Pod16)
    (first compSlot : BitVec 64) (ab : AllocaId → BitVec 64) (rets : List Val) : SepProp :=
  |==> (midAllocaRes «IPM».instIpmLogicAtomSep stdPartRightPod16Ind_l2.allocas ab ∗
    matchGprList 2 rets fun rs =>
      ∃ₛ (xs' : List Pod16) (k : Nat) (alreadyPart : Bool),
        ⌜k < xs'.length ∧
          CallSpec.a64 (rs.map AbiVal.gpr) 0 = first + BitVec.ofNat 64 (16 * k) ∧
          CallSpec.a64 (rs.map AbiVal.gpr) 1 = (if alreadyPart then 1#64 else 0#64) ∧
          xs'.Perm xs ∧
          (∀ (h0 : 0 < xs.length) (hk : k < xs'.length),
            xs'[k]'hk = xs[0]'h0 ∧ IsPartRightResult lt xs' (xs[0]'h0) k)⌝ ∗
        ptsTo first .full (pod16ListBytes xs') ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)

/-- Epilogue `B13`–`B15` of `__partition_with_equals_on_right`:
    swaps `ys[0] = piv` into `ys[i - 1]` (if `i ≥ 2`) and returns `(first + 16 * (i - 1), hs)`. -/
private theorem wpPartRight_B13_finish
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {xs ys : List Pod16} {cmpStack : Nat}
    {first compSlot i0Ptr j0Ptr : BitVec 64} {ab : AllocaId → BitVec 64}
    {tmpBs : List (BitVec 8)} {piv : Pod16} {i : Nat}
    (hord : StrictWeakOrder lt)
    (hVa : first.toNat + 16 * ys.length ≤ 2 ^ 48)
    (hPerm : ys.Perm xs) (hTmpLen : tmpBs.length = 16)
    (hi1 : 1 ≤ i) (hiN : i ≤ ys.length)
    (hPivOrig : ∀ h0 : 0 < xs.length, xs[0]'h0 = piv)
    (hPiv0 : ys[0]'(by omega) = piv)
    (hLeft : ∀ t (ht : t < ys.length), 1 ≤ t → t < i → lt (ys[t]'ht) piv = true)
    (hRight : ∀ t (ht : t < ys.length), i ≤ t → lt (ys[t]'ht) piv = false) :
    (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
      ptsTo (ab 0) .full tmpBs) ⊢
      wpPartRightBlk entry cmpFn lt valid cmpMem cmpStack onExit ab
        (partRightRetPost lt cmpMem dqComp cmpFn xs first compSlot ab) 13
        [.int .w64 piv.2, .int .w64 piv.1, .int .w64 j0Ptr,
         .int .w64 first, .int .w64 i0Ptr,
         .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
  have hBound64 : 16 * ys.length ≤ 2 ^ 64 := by omega
  have hSubM : first + BitVec.ofNat 64 (16 * i) - 16#64 =
      first + BitVec.ofNat 64 (16 * (i - 1)) := bv64_16_mul_sub_16 first (by omega)
  have hSub : first + BitVec.ofNat 64 (16 * i) + 0xfffffffffffffff0#64 =
      first + BitVec.ofNat 64 (16 * (i - 1)) := bv64_16_mul_add_neg16 first (by omega)
  prog_enter
  prog_steps_block
  by_cases hiEq1 : i = 1
  · subst hiEq1
    have hEq : (first == first + BitVec.ofNat 64 (16 * 1) - 16#64) = true := by
      rw [hSubM]; simp
    rw [ite_t hEq]
    prog_enter
    prog_steps_block
    refine wpOps_store_pod16_lo (i := 0) (lo' := piv.1) (hi := by omega) (hBound := hBound64)
      (hAddr := ?_) (hVal := ?_) (hCont := ?_)
    · simp [envGet, Val.as64]
    · simp [envGet]
    prog_steps_block
    refine wpOps_store_pod16_hi (i := 0) (hi' := piv.2) (hi := by simp; omega) (hBound := by simp; omega)
      (hAddr := ?_) (hVal := ?_) (hCont := ?_)
    · simp [envGet, Val.as64]
    · simp [envGet]
    rw [list_set_pod16_pair ys (by omega) piv, ← hPiv0, List.set_getElem_self]
    prog_steps_block
    dsimp only [partRightRetPost, matchGprList, CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map]
    refine Entails.trans (Q := (ptsTo first .full (pod16ListBytes ys) ∗
      ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ∗ ptsTo (ab 0) .full tmpBs) (by sep_perm) ?_
    refine reclaim_alloca16 hTmpLen ?_
    refine Entails.trans ?_ (sepExists_intro _ ys)
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ (!i0Ptr.ult j0Ptr))
    refine pure_sepConj_intro_left ?_ (by sep_perm)
    refine ⟨by omega, by simp [hSubM], ?_, hPerm, fun h0 hk => ?_⟩
    · cases i0Ptr.ult j0Ptr <;> rfl
    · rw [hPivOrig h0]
      refine ⟨hPiv0, by omega, fun t ht hlt => by omega, fun t ht hge => ?_⟩
      by_cases ht0 : t = 0
      · subst ht0; rw [hPiv0]; exact hord.irrefl piv
      · exact hRight t ht (by omega)
  · have hNe : (first == first + BitVec.ofNat 64 (16 * i) - 16#64) = false := by
      rw [hSubM]
      have h0 := bv64_ptr_eq_iff_16 hVa (Nat.zero_le _) (show i - 1 ≤ ys.length by omega)
      simp only [Nat.mul_zero, BitVec.add_zero] at h0
      rw [h0]; simp [show 0 ≠ i - 1 by omega]
    rw [ite_f hNe]
    prog_enter
    refine wpOps_load_pod16_v128 (i := i - 1) (hi := by omega) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
    · simp [envGet, Val.as64, hSubM]
    refine wpOps_store_pod16_v128 (i := 0) (v := ys[i - 1]'(by omega)) (hi := by omega) (hBound := hBound64)
      (hAddr := ?_) (hVal := ?_) (hCont := ?_)
    · simp [envGet, Val.as64]
    · simp [envGet]
    prog_steps_block
    refine wpOps_store_pod16_lo (i := i - 1) (lo' := piv.1) (hi := by simp; omega) (hBound := by simp; omega)
      (hAddr := ?_) (hVal := ?_) (hCont := ?_)
    · simp [envGet, Val.as64, hSub]
    · simp [envGet]
    prog_steps_block
    refine wpOps_store_pod16_hi (i := i - 1) (hi' := piv.2) (hi := by simp; omega) (hBound := by simp; omega)
      (hAddr := ?_) (hVal := ?_) (hCont := ?_)
    · simp [envGet, Val.as64, hSub]
    · simp [envGet]
    rw [list_set_pod16_pair (ys.set 0 (ys[i - 1]'(by omega))) (by simp; omega) piv]
    have hSwapEq : (ys.set 0 (ys[i - 1]'(by omega))).set (i - 1) piv = listSwap ys 0 (i - 1) := by
      rw [listSwap_eq_set_set ys (by omega) (by omega), hPiv0]
    rw [hSwapEq]
    prog_steps_block
    dsimp only [partRightRetPost, matchGprList, CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map]
    refine Entails.trans (Q := (ptsTo first .full (pod16ListBytes (listSwap ys 0 (i - 1))) ∗
      ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ∗ ptsTo (ab 0) .full tmpBs) (by sep_perm) ?_
    refine reclaim_alloca16 hTmpLen ?_
    refine Entails.trans ?_ (sepExists_intro _ (listSwap ys 0 (i - 1)))
    refine Entails.trans ?_ (sepExists_intro _ (i - 1))
    refine Entails.trans ?_ (sepExists_intro _ (!i0Ptr.ult j0Ptr))
    refine pure_sepConj_intro_left ?_ (by sep_perm)
    have hSwapLen : (listSwap ys 0 (i - 1)).length = ys.length := listSwap_length ys 0 (i - 1)
    refine ⟨by rw [hSwapLen]; omega, hSubM, ?_, (listSwap_perm ys 0 (i - 1)).trans hPerm,
      fun h0 hk => ?_⟩
    · cases i0Ptr.ult j0Ptr <;> rfl
    · rw [hPivOrig h0]
      refine ⟨?_, by rw [hSwapLen]; omega, ?_, ?_⟩
      · rw [listSwap_getElem_right ys (by omega) (by omega), hPiv0]
      · intro t ht hlt
        by_cases ht0 : t = 0
        · subst ht0; rw [listSwap_getElem_left ys (by omega) (by omega)]
          exact hLeft (i - 1) (by omega) (by omega) (by omega)
        · rw [listSwap_getElem_other ys (by omega) (by omega) (by omega) ht0 (by omega)]
          exact hLeft t (by omega) (by omega) (by omega)
      · intro t ht hge
        by_cases htm : t = i - 1
        · subst htm; rw [listSwap_getElem_right ys (by omega) (by omega), hPiv0]
          exact hord.irrefl piv
        · rw [listSwap_getElem_other ys (by omega) (by omega) (by omega) (by omega) htm]
          exact hRight t (by omega) (by omega)

/-- Inner forward scan `B10` of `__partition_with_equals_on_right`:
    increments `i` until `lt ys[i'] piv = false` (guaranteed by `lt ys[j] piv = false`, `i < j`). -/
private theorem wpPartRight_B10_scan
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {ys : List Pod16} {cmpStack : Nat}
    {first compSlot i0Ptr j0Ptr : BitVec 64} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {tmpBs : List (BitVec 8)} {piv : Pod16} {j : Nat}
    (hBound64 : 16 * ys.length ≤ 2 ^ 64)
    (hValid : ∀ x ∈ ys, valid x) (hPivValid : valid piv)
    (hjN : j < ys.length) (hGeJ : lt (ys[j]'hjN) piv = false)
    (rem : Nat) :
    ∀ (i : Nat),
      j - i = rem → 1 ≤ i → i < j →
      (∀ t (ht : t < ys.length), 1 ≤ t → t ≤ i → lt (ys[t]'ht) piv = true) →
      (∀ i' (hi' : i' < ys.length),
        i < i' → i' ≤ j →
        (∀ t (ht : t < ys.length), 1 ≤ t → t < i' → lt (ys[t]'ht) piv = true) →
        lt (ys[i']'hi') piv = false →
        (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
          ptsTo (ab 0) .full tmpBs) ⊢
          wpPartRightBlk entry cmpFn lt valid cmpMem cmpStack onExit ab post 11
            [.int .w64 piv.2, .int .w64 piv.1, .int .w64 j0Ptr,
             .int .w64 first, .int .w64 compSlot, .int .w64 i0Ptr,
             .int .w64 (first + BitVec.ofNat 64 (16 * i')),
             .int .w64 (first + BitVec.ofNat 64 (16 * j))]) →
      (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
        ptsTo (ab 0) .full tmpBs) ⊢
        wpPartRightBlk entry cmpFn lt valid cmpMem cmpStack onExit ab post 10
          [.int .w64 piv.2, .int .w64 piv.1, .int .w64 j0Ptr,
           .int .w64 first, .int .w64 compSlot, .int .w64 i0Ptr,
           .int .w64 (first + BitVec.ofNat 64 (16 * i)),
           .int .w64 (first + BitVec.ofNat 64 (16 * j))] := by
  induction rem with
  | zero => intro i hrem _ hij; omega
  | succ rem' ih =>
    intro i hrem hi1 hij hLeft hCont
    have hi1N : i + 1 < ys.length := by omega
    prog_enter
    prog_steps_block
    refine wpOps_load_pod16_lo (i := i + 1) (hi := hi1N) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
    · simp [envGet, Val.as64, bv64_16_mul_add_16]
    prog_steps_block
    refine wpOps_load_pod16_hi (i := i + 1) (hi := hi1N) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
    · simp [envGet, Val.as64, bv64_16_mul_add_24]
    prog_steps_block
    prog_ind_call! => r0
    · exact ⟨hValid _ (List.getElem_mem hi1N), hPivValid⟩
    · dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map]
      refine Entails.trans (Q := ⌜r0.getLsbD 0 = lt (ys[i + 1]'hi1N) piv⌝ ∗
        (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
          ptsTo (ab 0) .full tmpBs)) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun hR0 => ?_
      prog_steps_block
      cases hCmp : lt (ys[i + 1]'hi1N) piv
      · rw [ite_f (by rw [bv64_and1_ne0_iff, hR0, hCmp]), bv64_16_mul_add_16]
        exact hCont (i + 1) hi1N (by omega) (by omega)
          (fun t ht h1 hlt => hLeft t ht h1 (by omega)) hCmp
      · rw [ite_t (by rw [bv64_and1_ne0_iff, hR0, hCmp]), bv64_16_mul_add_16]
        have hij1 : i + 1 < j := by
          by_cases hEq : i + 1 = j
          · exfalso; subst hEq; rw [hCmp] at hGeJ; exact Bool.noConfusion hGeJ
          · omega
        have hLeft1 : ∀ t (ht : t < ys.length), 1 ≤ t → t ≤ i + 1 → lt (ys[t]'ht) piv = true := by
          intro t ht h1 hti
          by_cases hteq : t = i + 1
          · subst hteq; exact hCmp
          · exact hLeft t ht h1 (by omega)
        exact ih (i + 1) (by omega) (by omega) hij1 hLeft1 (fun i' hi' hlt hle hL hG =>
          hCont i' hi' (by omega) hle hL hG)

/-- Inner backward scan `B11` of `__partition_with_equals_on_right`:
    decrements `j` until `lt ys[j'] piv = true` (guaranteed by `lt ys[guard] piv = true`, `guard < j`). -/
private theorem wpPartRight_B11_scan
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {ys : List Pod16} {cmpStack : Nat}
    {first compSlot i0Ptr j0Ptr : BitVec 64} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {tmpBs : List (BitVec 8)} {piv : Pod16} {i guard : Nat}
    (hBound64 : 16 * ys.length ≤ 2 ^ 64)
    (hValid : ∀ x ∈ ys, valid x) (hPivValid : valid piv)
    (hGuardN : guard < ys.length) (hGuard1 : 1 ≤ guard)
    (hGuardLt : lt (ys[guard]'hGuardN) piv = true)
    (j : Nat) :
    guard < j → j ≤ ys.length →
    (∀ t (ht : t < ys.length), j ≤ t → lt (ys[t]'ht) piv = false) →
    (∀ j' (hj' : j' < ys.length),
      guard ≤ j' → j' < j →
      (∀ t (ht : t < ys.length), j' < t → lt (ys[t]'ht) piv = false) →
      lt (ys[j']'hj') piv = true →
      (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
        ptsTo (ab 0) .full tmpBs) ⊢
        wpPartRightBlk entry cmpFn lt valid cmpMem cmpStack onExit ab post 12
          [.int .w64 piv.2, .int .w64 piv.1, .int .w64 j0Ptr,
           .int .w64 first, .int .w64 compSlot, .int .w64 i0Ptr,
           .int .w64 (first + BitVec.ofNat 64 (16 * i)),
           .int .w64 (first + BitVec.ofNat 64 (16 * j'))]) →
    (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
      ptsTo (ab 0) .full tmpBs) ⊢
      wpPartRightBlk entry cmpFn lt valid cmpMem cmpStack onExit ab post 11
        [.int .w64 piv.2, .int .w64 piv.1, .int .w64 j0Ptr,
         .int .w64 first, .int .w64 compSlot, .int .w64 i0Ptr,
         .int .w64 (first + BitVec.ofNat 64 (16 * i)),
         .int .w64 (first + BitVec.ofNat 64 (16 * j))] := by
  induction j with
  | zero => intro hgj; omega
  | succ j' ih =>
    intro hgj hjN hRight hCont
    have hj'N : j' < ys.length := by omega
    prog_enter
    prog_steps_block
    refine wpOps_load_pod16_lo (i := j') (hi := hj'N) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
    · simp [envGet, Val.as64, bv64_16_mul_add_neg16 first (i := j' + 1) (by omega)]
    prog_steps_block
    refine wpOps_load_pod16_hi (i := j') (hi := hj'N) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
    · simp [envGet, Val.as64, bv64_16_mul_add_neg16 first (i := j' + 1) (by omega)]
    prog_steps_block
    prog_ind_call! => r0
    · exact ⟨hValid _ (List.getElem_mem hj'N), hPivValid⟩
    · dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map]
      refine Entails.trans (Q := ⌜r0.getLsbD 0 = lt (ys[j']'hj'N) piv⌝ ∗
        (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
          ptsTo (ab 0) .full tmpBs)) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun hR0 => ?_
      prog_steps_block
      have hSubJ : first + BitVec.ofNat 64 (16 * (j' + 1)) + 0xfffffffffffffff0#64 =
          first + BitVec.ofNat 64 (16 * j') := by
        simpa [Nat.add_sub_cancel] using bv64_16_mul_add_neg16 first (i := j' + 1) (by omega)
      cases hCmp : lt (ys[j']'hj'N) piv
      · rw [ite_t (by rw [bv64_and1_eq0_iff, hR0, hCmp]; rfl), hSubJ]
        have hgt : guard < j' := by
          by_cases hEq : j' = guard
          · exfalso; subst hEq; rw [hCmp] at hGuardLt; exact Bool.noConfusion hGuardLt
          · omega
        have hRight' : ∀ t (ht : t < ys.length), j' ≤ t → lt (ys[t]'ht) piv = false := by
          intro t ht hge
          by_cases hteq : t = j'
          · subst hteq; exact hCmp
          · exact hRight t ht (by omega)
        exact ih hgt (by omega) hRight' (fun j'' hj'' hge hlt hR hL =>
          hCont j'' hj'' hge (by omega) hR hL)
      · rw [ite_f (by rw [bv64_and1_eq0_iff, hR0, hCmp]; rfl), hSubJ]
        exact hCont j' hj'N (by omega) (by omega) (fun t ht hlt => hRight t ht (by omega)) hCmp

/-- Main Hoare swap loop `B9` → `B10` → `B11` → `B12` → `B9`, exiting to `B13`. -/
private theorem wpPartRight_B9_loop
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {xs : List Pod16} {cmpStack : Nat}
    {first compSlot i0Ptr j0Ptr : BitVec 64} {ab : AllocaId → BitVec 64}
    {piv : Pod16}
    (hord : StrictWeakOrder lt)
    (hVaOrig : first.toNat + 16 * xs.length ≤ 2 ^ 48)
    (hValidOrig : ∀ x ∈ xs, valid x)
    (hPivOrig : ∀ h0 : 0 < xs.length, xs[0]'h0 = piv)
    (hPivValid : valid piv)
    (gap : Nat) :
    ∀ (ys : List Pod16) (tmpBs : List (BitVec 8)) (i j : Nat),
      j - i ≤ gap →
      ys.Perm xs → tmpBs.length = 16 →
      (hi1 : 1 ≤ i) → (hij : i < j) → (hjN : j < ys.length) →
      ys[0]'(by omega) = piv →
      (∀ t (ht : t < ys.length), 1 ≤ t → t < i → lt (ys[t]'ht) piv = true) →
      lt (ys[i]'(by omega)) piv = false →
      (∀ t (ht : t < ys.length), j < t → lt (ys[t]'ht) piv = false) →
      lt (ys[j]'hjN) piv = true →
      (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
        ptsTo (ab 0) .full tmpBs) ⊢
        wpPartRightBlk entry cmpFn lt valid cmpMem cmpStack onExit ab
          (partRightRetPost lt cmpMem dqComp cmpFn xs first compSlot ab) 9
          [.int .w64 piv.2, .int .w64 piv.1, .int .w64 j0Ptr,
           .int .w64 first, .int .w64 compSlot, .int .w64 i0Ptr,
           .int .w64 (first + BitVec.ofNat 64 (16 * i)),
           .int .w64 (first + BitVec.ofNat 64 (16 * j))] := by
  induction gap with
  | zero => intro ys tmpBs i j hgap _ _ _ hij; omega
  | succ gap' ih =>
    intro ys tmpBs i j hgap hPerm hTmpLen hi1 hij hjN hPiv0 hLeft hGeI hRight hLtJ
    have hiN : i < ys.length := by omega
    have hLenEq : ys.length = xs.length := hPerm.length_eq
    have hVa : first.toNat + 16 * ys.length ≤ 2 ^ 48 := by rw [hLenEq]; exact hVaOrig
    have hBound64 : 16 * ys.length ≤ 2 ^ 64 := by omega
    -- B9: swap ys[i] and ys[j] via [ab 0]
    prog_enter
    refine wpOps_load_pod16_v128 (i := i) (hi := hiN) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
    · simp [envGet, Val.as64]
    prog_steps_block
    refine Entails.trans (Q := ptsTo first .full (pod16ListBytes ys) ∗
      (ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
        ptsTo (ab 0) .full (Val.encodeLE .w128 (.v128 (pod16ToU128 (ys[i]'hiN)))))) (by sep_perm) ?_
    refine wpOps_load_pod16_v128 (i := j) (hi := hjN) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
    · simp [envGet, Val.as64]
    refine wpOps_store_pod16_v128 (i := i) (v := ys[j]'hjN) (hi := hiN) (hBound := hBound64)
      (hAddr := ?_) (hVal := ?_) (hCont := ?_)
    · simp [envGet, Val.as64]
    · simp [envGet]
    prog_steps_block
    refine Entails.trans (Q := ptsTo first .full (pod16ListBytes (ys.set i (ys[j]'hjN))) ∗
      (ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
        ptsTo (ab 0) .full (Val.encodeLE .w128 (.v128 (pod16ToU128 (ys[i]'hiN)))))) (by sep_perm) ?_
    refine wpOps_store_pod16_v128 (i := j) (v := ys[i]'hiN) (hi := by simp; omega)
      (hBound := by simp; omega) (hAddr := ?_) (hVal := ?_) (hCont := ?_)
    · simp [envGet, Val.as64]
    · simp [envGet]
    rw [← listSwap_eq_set_set ys hiN hjN]
    have hEncLen : (Val.encodeLE .w128 (.v128 (pod16ToU128 (ys[i]'hiN)))).length = 16 := by
      simp [Val.encodeLE]
    prog_term; prog_term
    let ys1 := listSwap ys i j
    have hPerm1 : ys1.Perm xs := (listSwap_perm ys i j).trans hPerm
    have hLen1 : ys1.length = ys.length := listSwap_length ys i j
    have hValid1 : ∀ x ∈ ys1, valid x := valid_of_perm hValidOrig hPerm1
    have hBound1 : 16 * ys1.length ≤ 2 ^ 64 := by rw [hLen1]; exact hBound64
    have hVa1 : first.toNat + 16 * ys1.length ≤ 2 ^ 48 := by rw [hLen1]; exact hVa
    have hPiv01 : ys1[0]'(by omega) = piv := by
      dsimp only [ys1]
      rw [listSwap_getElem_other ys hiN hjN (by omega) (by omega) (by omega)]
      exact hPiv0
    have hGeJ1 : lt (ys1[j]'(by omega)) piv = false := by
      dsimp only [ys1]; rw [listSwap_getElem_right ys hiN hjN]; exact hGeI
    have hLtI1 : lt (ys1[i]'(by omega)) piv = true := by
      dsimp only [ys1]; rw [listSwap_getElem_left ys hiN hjN]; exact hLtJ
    have hLeft1 : ∀ t (ht : t < ys1.length), 1 ≤ t → t ≤ i → lt (ys1[t]'ht) piv = true := by
      intro t ht h1 hti
      dsimp only [ys1]
      by_cases hteq : t = i
      · subst hteq; rw [listSwap_getElem_left ys hiN hjN]; exact hLtJ
      · rw [listSwap_getElem_other ys hiN hjN (by omega) hteq (by omega)]
        exact hLeft t (by omega) h1 (by omega)
    have hRight1 : ∀ t (ht : t < ys1.length), j ≤ t → lt (ys1[t]'ht) piv = false := by
      intro t ht hjt
      dsimp only [ys1]
      by_cases hteq : t = j
      · subst hteq; rw [listSwap_getElem_right ys hiN hjN]; exact hGeI
      · rw [listSwap_getElem_other ys hiN hjN (by omega) (by omega) hteq]
        exact hRight t (by omega) (by omega)
    refine wpPartRight_B10_scan hBound1 hValid1 hPivValid (by omega) hGeJ1 (j - i) i rfl hi1 hij hLeft1 ?_
    intro i' hi' hii' hi'j hLeft' hGeI'
    refine wpPartRight_B11_scan hBound1 hValid1 hPivValid (by omega) hi1 hLtI1 j hij (by omega) hRight1 ?_
    intro j' hj' _ hj'lt hRight' hLtJ'
    -- B12: check i' < j'
    prog_enter
    prog_steps_block
    by_cases hij' : i' < j'
    · rw [ite_t (by rw [bv64_ptr_ult_iff_16 hVa1 (by omega) (by omega)]; simp [hij'])]
      exact ih ys1 _ i' j' (by omega) hPerm1 hEncLen (by omega) hij' hj' hPiv01 hLeft' hGeI' hRight' hLtJ'
    · rw [ite_f (by rw [bv64_ptr_ult_iff_16 hVa1 (by omega) (by omega)]; simp [hij'])]
      have hj'LtI' : j' < i' := by
        by_cases heq : j' = i'
        · exfalso; subst heq; rw [hGeI'] at hLtJ'; exact Bool.noConfusion hLtJ'
        · omega
      exact wpPartRight_B13_finish hord hVa1 hPerm1 hEncLen (by omega) (by omega) hPivOrig hPiv01
        hLeft' (fun t ht hti => hRight' t ht (by omega))

/-- Join block `B7` after initial forward+backward scan of `__partition_with_equals_on_right`. -/
private theorem wpPartRight_B7_join
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {xs : List Pod16} {cmpStack : Nat}
    {first compSlot : BitVec 64} {ab : AllocaId → BitVec 64}
    {tmpBs : List (BitVec 8)} {piv : Pod16} {i j : Nat}
    (hord : StrictWeakOrder lt)
    (hVa : first.toNat + 16 * xs.length ≤ 2 ^ 48)
    (hValid : ∀ x ∈ xs, valid x) (hPivValid : valid piv)
    (hTmpLen : tmpBs.length = 16)
    (hi1 : 1 ≤ i) (hiN : i < xs.length) (hjN : j < xs.length)
    (hPiv0 : xs[0]'(by omega) = piv)
    (hLeft : ∀ t (ht : t < xs.length), 1 ≤ t → t < i → lt (xs[t]'ht) piv = true)
    (hGeI : lt (xs[i]'hiN) piv = false)
    (hRight : ∀ t (ht : t < xs.length), j < t → lt (xs[t]'ht) piv = false)
    (hLtJIf : i < j → lt (xs[j]'hjN) piv = true) :
    (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
      ptsTo (ab 0) .full tmpBs) ⊢
      wpPartRightBlk entry cmpFn lt valid cmpMem cmpStack onExit ab
        (partRightRetPost lt cmpMem dqComp cmpFn xs first compSlot ab) 7
        [.int .w64 piv.2, .int .w64 piv.1,
         .int .w64 (first + BitVec.ofNat 64 (16 * j)),
         .int .w64 first, .int .w64 compSlot,
         .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
  prog_enter
  prog_steps_block
  by_cases hji : j ≤ i
  · rw [ite_t (by rw [bv64_ptr_ule_iff_16 hVa (by omega) (by omega)]; simp [hji])]
    have hRightAll : ∀ t (ht : t < xs.length), i ≤ t → lt (xs[t]'ht) piv = false := by
      intro t ht hti
      by_cases hteq : t = i
      · subst hteq; exact hGeI
      · exact hRight t ht (by omega)
    exact wpPartRight_B13_finish hord hVa (List.Perm.refl _) hTmpLen hi1 (by omega)
      (fun _ => hPiv0) hPiv0 hLeft hRightAll
  · rw [ite_f (by rw [bv64_ptr_ule_iff_16 hVa (by omega) (by omega)]; simp [hji])]
    have hij : i < j := by omega
    -- B8 -> B9
    prog_enter; prog_pure_n 2; prog_term; prog_term
    exact wpPartRight_B9_loop hord hVa hValid (fun _ => hPiv0) hPivValid (j - i)
      xs tmpBs i j (Nat.le_refl _) (List.Perm.refl _) hTmpLen hi1 hij hjN hPiv0
      hLeft hGeI hRight (hLtJIf hij)

/-- Unguarded initial backward scan `B3` (`i ≥ 2`, so `lt xs[1] piv = true` acts as left guard). -/
private theorem wpPartRight_B3_scan
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {xs : List Pod16} {cmpStack : Nat}
    {first compSlot : BitVec 64} {ab : AllocaId → BitVec 64}
    {tmpBs : List (BitVec 8)} {piv : Pod16} {i : Nat}
    (hord : StrictWeakOrder lt)
    (hVa : first.toNat + 16 * xs.length ≤ 2 ^ 48)
    (hValid : ∀ x ∈ xs, valid x) (hPivValid : valid piv)
    (hTmpLen : tmpBs.length = 16)
    (hi2 : 2 ≤ i) (hiN : i < xs.length)
    (hPiv0 : xs[0]'(by omega) = piv)
    (hLeft : ∀ t (ht : t < xs.length), 1 ≤ t → t < i → lt (xs[t]'ht) piv = true)
    (hGeI : lt (xs[i]'hiN) piv = false)
    (j : Nat) :
    1 < j → j ≤ xs.length →
    (∀ t (ht : t < xs.length), j ≤ t → lt (xs[t]'ht) piv = false) →
    (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
      ptsTo (ab 0) .full tmpBs) ⊢
      wpPartRightBlk entry cmpFn lt valid cmpMem cmpStack onExit ab
        (partRightRetPost lt cmpMem dqComp cmpFn xs first compSlot ab) 3
        [.int .w64 piv.2, .int .w64 piv.1,
         .int .w64 (first + BitVec.ofNat 64 (16 * j)),
         .int .w64 first, .int .w64 compSlot,
         .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
  have hBound64 : 16 * xs.length ≤ 2 ^ 64 := by omega
  induction j with
  | zero => intro hj1; omega
  | succ j' ih =>
    intro hj1 hjN hRight
    have hj'N : j' < xs.length := by omega
    prog_enter
    prog_steps_block
    refine wpOps_load_pod16_lo (i := j') (hi := hj'N) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
    · simp [envGet, Val.as64, bv64_16_mul_add_neg16 first (i := j' + 1) (by omega)]
    prog_steps_block
    refine wpOps_load_pod16_hi (i := j') (hi := hj'N) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
    · simp [envGet, Val.as64, bv64_16_mul_add_neg16 first (i := j' + 1) (by omega)]
    prog_steps_block
    prog_ind_call! => r0
    · exact ⟨hValid _ (List.getElem_mem hj'N), hPivValid⟩
    · dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map]
      refine Entails.trans (Q := ⌜r0.getLsbD 0 = lt (xs[j']'hj'N) piv⌝ ∗
        (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
          ptsTo (ab 0) .full tmpBs)) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun hR0 => ?_
      prog_steps_block
      have hSubJ : first + BitVec.ofNat 64 (16 * (j' + 1)) + 0xfffffffffffffff0#64 =
          first + BitVec.ofNat 64 (16 * j') := by
        simpa [Nat.add_sub_cancel] using bv64_16_mul_add_neg16 first (i := j' + 1) (by omega)
      cases hCmp : lt (xs[j']'hj'N) piv
      · rw [ite_t (by rw [bv64_and1_eq0_iff, hR0, hCmp]; rfl), hSubJ]
        have hj'Gt1 : 1 < j' := by
          by_cases h1eq : j' = 1
          · exfalso; subst h1eq
            have hL1 := hLeft 1 (by omega) (Nat.le_refl 1) (by omega)
            rw [hCmp] at hL1; exact Bool.noConfusion hL1
          · omega
        have hRight' : ∀ t (ht : t < xs.length), j' ≤ t → lt (xs[t]'ht) piv = false := by
          intro t ht hge
          by_cases hteq : t = j'
          · subst hteq; exact hCmp
          · exact hRight t ht (by omega)
        exact ih hj'Gt1 (by omega) hRight'
      · rw [ite_f (by rw [bv64_and1_eq0_iff, hR0, hCmp]; rfl), hSubJ]
        prog_steps_block
        exact wpPartRight_B7_join hord hVa hValid hPivValid hTmpLen (by omega) hiN hj'N hPiv0
          hLeft hGeI (fun t ht hlt => hRight t ht (by omega)) (fun _ => hCmp)

/-- Guarded initial backward scan `B6` → `B5` (`i = 1`). -/
private theorem wpPartRight_B6_scan
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {xs : List Pod16} {cmpStack : Nat}
    {first compSlot : BitVec 64} {ab : AllocaId → BitVec 64}
    {tmpBs : List (BitVec 8)} {piv : Pod16}
    (hord : StrictWeakOrder lt)
    (hVa : first.toNat + 16 * xs.length ≤ 2 ^ 48)
    (hValid : ∀ x ∈ xs, valid x) (hPivValid : valid piv)
    (hTmpLen : tmpBs.length = 16)
    (hLen : 2 ≤ xs.length) (hPiv0 : xs[0]'(by omega) = piv)
    (hGe1 : lt (xs[1]'(by omega)) piv = false)
    (j : Nat) :
    1 ≤ j → j ≤ xs.length →
    (∀ t (ht : t < xs.length), j ≤ t → lt (xs[t]'ht) piv = false) →
    (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
      ptsTo (ab 0) .full tmpBs) ⊢
      wpPartRightBlk entry cmpFn lt valid cmpMem cmpStack onExit ab
        (partRightRetPost lt cmpMem dqComp cmpFn xs first compSlot ab) 6
        [.int .w64 piv.2, .int .w64 piv.1,
         .int .w64 (first + BitVec.ofNat 64 (16 * j)),
         .int .w64 first, .int .w64 compSlot,
         .int .w64 (first + BitVec.ofNat 64 (16 * 1))] := by
  have hBound64 : 16 * xs.length ≤ 2 ^ 64 := by omega
  induction j with
  | zero => intro hj1; omega
  | succ j' ih =>
    intro hj1 hjN hRight
    prog_enter
    prog_steps_block
    by_cases h1lt : 1 < j' + 1
    · rw [ite_t (by rw [bv64_ptr_ult_iff_16 hVa (by omega) hjN]; simp [h1lt])]
      have hj'N : j' < xs.length := by omega
      -- B5: decrement j, load xs[j'], call cmp(xs[j'], piv)
      prog_enter
      prog_steps_block
      refine wpOps_load_pod16_lo (i := j') (hi := hj'N) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
      · simp [envGet, Val.as64, bv64_16_mul_add_neg16 first (i := j' + 1) (by omega)]
      prog_steps_block
      refine wpOps_load_pod16_hi (i := j') (hi := hj'N) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
      · simp [envGet, Val.as64, bv64_16_mul_add_neg16 first (i := j' + 1) (by omega)]
      prog_steps_block
      prog_ind_call! => r0
      · exact ⟨hValid _ (List.getElem_mem hj'N), hPivValid⟩
      · dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map]
        refine Entails.trans (Q := ⌜r0.getLsbD 0 = lt (xs[j']'hj'N) piv⌝ ∗
          (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
            ptsTo (ab 0) .full tmpBs)) (by sep_perm) ?_
        refine pure_sepConj_elim_left fun hR0 => ?_
        prog_steps_block
        have hSubJ : first + BitVec.ofNat 64 (16 * (j' + 1)) + 0xfffffffffffffff0#64 =
            first + BitVec.ofNat 64 (16 * j') := by
          simpa [Nat.add_sub_cancel] using bv64_16_mul_add_neg16 first (i := j' + 1) (by omega)
        cases hCmp : lt (xs[j']'hj'N) piv
        · rw [ite_f (by rw [bv64_and1_ne0_iff, hR0, hCmp]), hSubJ]
          have hRight' : ∀ t (ht : t < xs.length), j' ≤ t → lt (xs[t]'ht) piv = false := by
            intro t ht hge
            by_cases hteq : t = j'
            · subst hteq; exact hCmp
            · exact hRight t ht (by omega)
          exact ih (by omega) (by omega) hRight'
        · rw [ite_t (by rw [bv64_and1_ne0_iff, hR0, hCmp]), hSubJ]
          exact wpPartRight_B7_join hord hVa hValid hPivValid hTmpLen (Nat.le_refl 1) (by omega) hj'N
            hPiv0 (fun t ht h1 hlt => by omega) hGe1 (fun t ht hlt => hRight t ht (by omega))
            (fun _ => hCmp)
    · rw [ite_f (by rw [bv64_ptr_ult_iff_16 hVa (by omega) hjN]; simp [h1lt])]
      have hjEq1 : j' + 1 = 1 := by omega
      rw [hjEq1]
      exact wpPartRight_B7_join hord hVa hValid hPivValid hTmpLen (Nat.le_refl 1) (by omega) (by omega)
        hPiv0 (fun t ht h1 hlt => by omega) hGe1
        (fun t ht hlt => hRight t ht (by omega)) (fun h => by omega)

/-- Initial unguarded forward scan `B1` (`∃ m ∈ [1, n), lt xs[m] piv = false` guarantees termination). -/
private theorem wpPartRight_B1_scan
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {xs : List Pod16} {cmpStack : Nat}
    {first compSlot : BitVec 64} {ab : AllocaId → BitVec 64}
    {tmpBs : List (BitVec 8)} {piv : Pod16} {m : Nat}
    (hord : StrictWeakOrder lt)
    (hVa : first.toNat + 16 * xs.length ≤ 2 ^ 48)
    (hValid : ∀ x ∈ xs, valid x) (hPivValid : valid piv)
    (hTmpLen : tmpBs.length = 16)
    (hLen : 2 ≤ xs.length) (hPiv0 : xs[0]'(by omega) = piv)
    (hmN : m < xs.length) (hm1 : 1 ≤ m) (hGuard : lt (xs[m]'hmN) piv = false)
    (rem : Nat) :
    ∀ (k : Nat),
      m - k = rem → k < m →
      (∀ t (ht : t < xs.length), 1 ≤ t → t ≤ k → lt (xs[t]'ht) piv = true) →
      (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
        ptsTo (ab 0) .full tmpBs) ⊢
        wpPartRightBlk entry cmpFn lt valid cmpMem cmpStack onExit ab
          (partRightRetPost lt cmpMem dqComp cmpFn xs first compSlot ab) 1
          [.int .w64 piv.2, .int .w64 piv.1,
           .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
           .int .w64 first, .int .w64 compSlot,
           .int .w64 (BitVec.ofNat 64 (16 * k))] := by
  have hBound64 : 16 * xs.length ≤ 2 ^ 64 := by omega
  induction rem with
  | zero => intro k hrem hkm; omega
  | succ rem' ih =>
    intro k hrem hkm hLeft
    have hk1N : k + 1 < xs.length := by omega
    prog_enter
    prog_steps_block
    refine wpOps_load_pod16_lo (i := k + 1) (hi := hk1N) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
    · simp [envGet, Val.as64, bv64_16_mul_add_16]
    prog_steps_block
    refine wpOps_load_pod16_hi (i := k + 1) (hi := hk1N) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
    · simp [envGet, Val.as64, bv64_16_mul_add_24]
    prog_steps_block
    prog_ind_call! => r0
    · exact ⟨hValid _ (List.getElem_mem hk1N), hPivValid⟩
    · dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map]
      refine Entails.trans (Q := ⌜r0.getLsbD 0 = lt (xs[k + 1]'hk1N) piv⌝ ∗
        (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
          ptsTo (ab 0) .full tmpBs)) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun hR0 => ?_
      prog_steps_block
      have hOffSucc : BitVec.ofNat 64 (16 * k) + 16#64 = BitVec.ofNat 64 (16 * (k + 1)) := by
        bv_omega
      cases hCmp : lt (xs[k + 1]'hk1N) piv
      · rw [ite_f (by rw [bv64_and1_ne0_iff, hR0, hCmp]), hOffSucc]
        -- B2: check 16 * (k + 1) == 16
        prog_enter
        prog_steps_block
        by_cases hk0 : k = 0
        · subst hk0
          rw [ite_t (by decide)]
          exact wpPartRight_B6_scan hord hVa hValid hPivValid hTmpLen hLen hPiv0 hCmp
            xs.length (by omega) (Nat.le_refl _) (fun t ht hge => by omega)
        · have hNe16 : (BitVec.ofNat 64 (16 * (k + 1)) == 16#64) = false := by
            rw [beq_eq_false_iff_ne]
            intro heq
            have hnat := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat] at hnat
            rw [Nat.mod_eq_of_lt (by omega)] at hnat
            omega
          rw [ite_f hNe16]
          exact wpPartRight_B3_scan hord hVa hValid hPivValid hTmpLen (by omega) hk1N hPiv0
            (fun t ht h1 hlt => hLeft t ht h1 (by omega)) hCmp
            xs.length (by omega) (Nat.le_refl _) (fun t ht hge => by omega)
      · rw [ite_t (by rw [bv64_and1_ne0_iff, hR0, hCmp]), hOffSucc]
        have hk1m : k + 1 < m := by
          by_cases hEq : k + 1 = m
          · exfalso; subst hEq; rw [hCmp] at hGuard; exact Bool.noConfusion hGuard
          · omega
        have hLeft1 : ∀ t (ht : t < xs.length), 1 ≤ t → t ≤ k + 1 → lt (xs[t]'ht) piv = true := by
          intro t ht h1 htk
          by_cases hteq : t = k + 1
          · subst hteq; exact hCmp
          · exact hLeft t ht h1 (by omega)
        exact ih (k + 1) (by omega) hk1m hLeft1

public section

/-- Placement-generic `FnSpecAt` for `std::__1::__partition_with_equals_on_right` on 16-byte POD
    structs with an indirect comparator `bool (*&)(T, T)`. -/
theorem libcxx_std_part_right_pod16_ind_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (lt : Pod16 → Pod16 → Bool) (valid : Pod16 → Prop) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64) (xs : List Pod16) (cmpStack : Nat)
    {real : CodeAtom}
    (hord : StrictWeakOrder lt)
    (hMatch : isStdPartRightPod16IndAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stdPartRightPod16IndSpec lt valid cmpMem dqComp cmpFn xs cmpStack) := by
  let ext := partRightExt (pl.atomAddr real.id) cmpFn lt valid cmpMem cmpStack
  let stackOf : SymId → Nat := fun _ => 96 + cmpStack
  have hLookup0 : stdPartRightPod16Ind_ccTable.lookup 0 = some (aapcs64CallConv 3 2 0 0 false) := by decide
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCallInd_empty _ _ _ _ _ _
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 0) (ccId := 0) (nArgs := 3) (nRets := 2) (sn := 96 + cmpStack)
    (fn := stdPartRightPod16Ind_l2)
    (spec := stdPartRightPod16IndSpec lt valid cmpMem dqComp cmpFn xs cmpStack)
    hExt hLookup0 rfl (Nat.le_refl _)
    (fun envCtx _ hIndEq _ _ =>
      stdPartRightPod16Ind_lower_sym hMatch hCode hCmp envCtx hIndEq)
    ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdPartRightPod16IndSpec, CallSpec.fn3_pair]
  refine matchGprList_elim3 (Q := fun a =>
    wpProgCall arm64V4Arch .erased partRightProg ext { tlsBase := 0#64 } (fun o _ => onExit o)
      0 0 a (fun rets => matchGprList 3 a fun xs_1 => matchGprList 2 rets fun rs =>
        ∃ₛ (xs' : List Pod16) (k : Nat) (alreadyPart : Bool),
          ⌜k < xs'.length ∧
            CallSpec.a64 (rs.map AbiVal.gpr) 0 =
              CallSpec.a64 (xs_1.map AbiVal.gpr) 0 + BitVec.ofNat 64 (16 * k) ∧
            CallSpec.a64 (rs.map AbiVal.gpr) 1 = (if alreadyPart then 1#64 else 0#64) ∧
            xs'.Perm xs ∧
            (∀ (h0 : 0 < xs.length) (hk : k < xs'.length),
              xs'[k]'hk = xs[0]'h0 ∧ IsPartRightResult lt xs' (xs[0]'h0) k)⌝ ∗
          ptsTo (CallSpec.a64 (xs_1.map AbiVal.gpr) 0) .full (pod16ListBytes xs') ∗
          ptsToU64 (CallSpec.a64 (xs_1.map AbiVal.gpr) 2) dqComp cmpFn ∗ cmpMem))
    fun first last compSlot => ?_
  dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, matchGprList]
  refine pure_sepConj_elim_left fun ⟨hLast, hLen, hValid, hGuardEx⟩ => ?_
  obtain ⟨m, hmN, hm1, hGuard⟩ := hGuardEx (by omega)
  have hNe : xs ≠ [] := by intro h; subst h; simp at hLen
  refine Entails.trans (sepConj_mono_left _ (ptsTo_pod16List_va_bound_full first .full xs hNe)) ?_
  refine Entails.trans (Q := ⌜first.toNat + 16 * xs.length ≤ 2 ^ 48⌝ ∗
    (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)) (by sep_perm) ?_
  refine pure_sepConj_elim_left fun hVa => ?_
  have hBound64 : 16 * xs.length ≤ 2 ^ 64 := by omega
  have hPivValid : valid (xs[0]'(by omega)) := hValid _ (List.getElem_mem (by omega))
  subst hLast
  prog_inline
  intro ab _
  prog_alloca_split (ab 0) into [16]
  prog_enter
  prog_materialize (ab 0)
  intro tmpBs hTmpLen
  refine Entails.trans (Q := ptsTo first .full (pod16ListBytes xs) ∗
    (ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ ptsTo (ab 0) .full tmpBs)) (by sep_perm) ?_
  refine wpOps_load_pod16_lo (i := 0) (hi := by omega) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
  · simp [envGet, Val.as64]
  prog_steps_block
  refine wpOps_load_pod16_hi (i := 0) (hi := by omega) (hBound := hBound64) (hAddr := ?_) (hCont := ?_)
  · simp [envGet, Val.as64]
  prog_pure_n 7
  prog_term; prog_term
  exact wpPartRight_B1_scan hord hVa hValid hPivValid hTmpLen hLen rfl hmN hm1 hGuard m 0
    (by omega) (by omega) (fun t ht h1 hle => by omega)

/-- Placement-generic `AbiCallOk` for `std::__1::__partition_with_equals_on_right` on 16-byte POD
    structs with an indirect comparator `bool (*&)(T, T)`. -/
theorem libcxx_std_part_right_pod16_ind_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (lt : Pod16 → Pod16 → Bool) (valid : Pod16 → Prop) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64) (xs : List Pod16) (cmpStack : Nat)
    {real : CodeAtom}
    (hord : StrictWeakOrder lt)
    (hMatch : isStdPartRightPod16IndAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stdPartRightPod16IndSpec lt valid cmpMem dqComp cmpFn xs cmpStack).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_part_right_pod16_ind_fnSpecAt lt valid cmpMem dqComp cmpFn xs cmpStack
      hord hMatch hCode hCmp)

end

end VerifiedLibraries.Libcxx.Sort
