/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Common.PoolPotentialCore -- proof-setup: allow-public-import
meta import Lean

/-!
# Unified Medium-Root (`RatchetPoolPred`) Potential Engine (`LibsignalBinary.Proofs.Common.PoolPotentialCoreRatchet`)

Consolidates the duplicated medium-root potential conservation engine previously copy-pasted across
`Cli.SmallDeserPool{1,2a,2,3}` and `Protocol.PoolAllocRatchet{1a,1b,1,2}` into one parametric
module parameterized by `(gid0 paFloor saFloor remSeeds : Nat)`, backed by
`PoolPotentialCore.freeBlockOpenPost_mapped_diff` and `Gib2PoolPredLaws`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Common.PoolPotentialCoreRatchet

open Arm64 (USER_VA_LIMIT)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails GName VaGranularity AbiSpec AbiCallOk
  ptsToUninit sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono_right)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (HeapStatePred Gib2IfacePred MallocngPlacement MallocngDepsIfaceAt
  MallocngBlock MallocngHeapPAt MallocngCodeRodataCtx mkMallocngIfaceGib2 maxHeapPhysInit
  SlottedOpenStepAt Mmap63OpenStepAt FreeBlockOpenPost ReallocInplaceStepAt ReallocMremapStepAt
  mallocngStateInv_group_props inv_groupId_nodup mallocOpenPoolStepSpecAt
  malloc_open_pool_step_sym_ok_at)
open VerifiedLibraries.Mallocng.Pure (SlotStatus GroupDesc MallocngState MallocngStateInv
  MMAP_THRESHOLD MMAP_SC mallocPhysCost mallocSlotsCost freePhysRefund
  sizeClassStride sizeToClass smallCntTabBytes exactSmallCntIdx exactSmallCntIdx_lt_3
  exactAllocSlotCnt allocSlotPhysNeed allocSlotPhysNeed_le_mallocPhysCost allocSlotSlotsNeed
  allocSlotMaxDepth allocSlotMaxDepth_le_6 allocSlotMaxDepth_rec ctz32Pure
  isGuardedCntOverride isGuardedCntOverride_iff heapPhysUsed mappedGroupCount heapSlotsUsed
  GroupsSlotRel MetaSupplyStep AllocSlotStepTrace commitUserAllocState
  inPlaceResizeState mremapResizeState mremapResizeGroup)
open VerifiedLibraries.RustStd (rustAllocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Common.PoolPotentialCore (freeMetaSupply isFreeSlot groupFreeSlots
  classFreeSlots isClonePoolSc ZeroMaskNoFree zeroMaskNoFree_of_inv
  isMedSc isMedSc_iff medSlotWeight maxMedSlab groupNonFreeSlots
  isNewRootAt isNewMedRoot newRootPhysAt newRootNonFreeAt newMedPhysSum newMedSlots32
  groupFreeSlots_replicate_free groupFreeSlots_zero_of_classFreeSlots_zero
  filter_singleton map_set_eq_of_eq filter_map_set_eq_cond map_sum_set_eq
  filter_set_false_eq filter_len_set_free_to_nonfree
  groupsSlotRel_filter_eq groupsSlotRel_preserves_free zeroMaskNoFree_of_groupsSlotRel
  medIterCnt exactAllocSlotCnt_eq_medIterCnt slottedChoice_le_5_of_le_64
  large_root_pgLen_fin proc_pageAlignUp_eq stride_le_2032_of_med med_root_exact_fin
  mallocPhys_le_of_le_64_fin
  filter_mapped_sum_eq filter_mapped_len_eq freeBlockOpenPost_mapped_diff
  freeBlockOpenPost_freeMetaSupply_le
  gib2IfacePred_slot_bound gib2IfacePred_slotted gib2IfacePred_mmap
  gib2IfacePred_slotted_zero gib2IfacePred_free gib2IfacePred_inplace gib2IfacePred_mremap
  mallocngHeapP_rebudget Gib2PoolPredLaws rust_alloc_of_malloc_open_ok)

private meta def isNatLikeType (ty : Lean.Expr) : Bool :=
  let h := ty.cleanupAnnotations.getAppFn
  h.isConstOf ``Nat || h.isConstOf ``Int || h.isConstOf ``Fin || h.isConstOf ``BitVec

private meta partial def isArithProp (ty : Lean.Expr) : Bool :=
  let ty := ty.cleanupAnnotations
  let h := ty.getAppFn
  if h.isConstOf ``Eq || h.isConstOf ``Ne || h.isConstOf ``LE.le ||
     h.isConstOf ``LT.lt || h.isConstOf ``GE.ge || h.isConstOf ``GT.gt then
    let args := ty.getAppArgs
    args.size >= 1 && isNatLikeType args[0]!
  else if h.isConstOf ``Not then
    let args := ty.getAppArgs
    args.size == 1 && isArithProp args[0]!
  else if h.isConstOf ``And || h.isConstOf ``Or then
    let args := ty.getAppArgs
    args.size == 2 && (isArithProp args[0]! || isArithProp args[1]!)
  else false

private meta def fvarsOverlap (a b : Lean.FVarIdSet) : Bool :=
  a.any fun fv => b.contains fv

private meta def pmOmegaCore (g : Lean.MVarId) : Lean.MetaM Unit := do
  if (← Lean.Meta.withReducibleAndInstances do
      let saved ← Lean.saveState
      try g.assumption; return true
      catch _ => Lean.restoreState saved; return false) then
    return
  if (← Lean.Meta.withReducible do
      let saved ← Lean.saveState
      try g.refl; return true
      catch _ => Lean.restoreState saved; return false) then
    return
  let isFalseGoal := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations.isConstOf ``False
  let g ← if isFalseGoal then pure g else do
    let some g' ← g.falseOrByContra | return
    pure g'
  g.withContext do
    let type ← g.getType
    let lctx ← Lean.getLCtx
    let tryFacts (facts : List Lean.Expr) : Lean.MetaM Bool := do
      let saved ← Lean.saveState
      try
        let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
        Lean.Elab.Tactic.Omega.omega facts g'.mvarId! {}
        let prf ← Lean.instantiateMVars g'
        g.assign prf
        return true
      catch _ =>
        Lean.restoreState saved
        return false
    let mut negFVar? : Option Lean.FVarId := none
    if !isFalseGoal then
      for decl in lctx do
        if decl.isImplementationDetail then continue
        negFVar? := some decl.fvarId
    let mut cands : Array (Lean.Expr × Lean.FVarIdSet × Bool) := #[]
    for decl in lctx do
      if decl.isImplementationDetail then continue
      if some decl.fvarId == negFVar? then continue
      let ty ← Lean.instantiateMVars decl.type
      if !(← Lean.Meta.isProp ty) then continue
      if !isArithProp ty then continue
      let fvs := (Lean.collectFVars {} ty).fvarSet
      let isAnd := ty.cleanupAnnotations.getAppFn.isConstOf ``And
      cands := cands.push (decl.toExpr, fvs, !isAnd)
    if let some negFVar := negFVar? then
      let negExpr := Lean.mkFVar negFVar
      let negTy ← Lean.instantiateMVars (← Lean.Meta.inferType negExpr)
      if (← tryFacts [negExpr]) then return
      let seed0 := (Lean.collectFVars {} negTy).fvarSet
      let mut t1a : Array Lean.Expr := #[negExpr]
      let mut t1b : Array Lean.Expr := #[negExpr]
      let mut fvs1 := seed0
      for (e, fvs, nonAnd) in cands do
        if fvarsOverlap fvs seed0 then
          t1b := t1b.push e
          if nonAnd then t1a := t1a.push e
          fvs1 := fvs.foldl (init := fvs1) fun acc fv => acc.insert fv
      if t1a.size > 1 && (← tryFacts t1a.toList) then return
      if t1b.size > t1a.size && (← tryFacts t1b.toList) then return
      let mut t2 : Array Lean.Expr := #[negExpr]
      for (e, fvs, _) in cands do
        if fvarsOverlap fvs fvs1 then
          t2 := t2.push e
      if t2.size > t1b.size && (← tryFacts t2.toList) then return
      let mut t3 : Array Lean.Expr := #[negExpr]
      for (e, _, _) in cands do
        t3 := t3.push e
      if (← tryFacts t3.toList) then return
    else
      let mut t3 : Array Lean.Expr := #[]
      for (e, _, _) in cands do
        t3 := t3.push e
      if t3.size > 0 && (← tryFacts t3.toList) then return
    let allHyps := (← Lean.getLocalHyps).toList
    let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
    Lean.Elab.Tactic.Omega.omega allHyps g'.mvarId! {}
    let prf ← Lean.instantiateMVars g'
    g.assign prf

local elab "pm_omega" : tactic => Lean.Elab.Tactic.liftMetaFinishingTactic pmOmegaCore

/-! ## 1. Tight `meta` Credits (`41` B / `1/32` Slot) & Parametric `RatchetPoolPred` -/

@[expose] def metaCredit41 (st : MallocngState) : Nat := 41 * min 100 (freeMetaSupply st)
@[expose] def slotMetaCredit32 (st : MallocngState) : Nat := min 100 (freeMetaSupply st)

theorem metaCredit41_le (st : MallocngState) : metaCredit41 st ≤ 4100 := by unfold metaCredit41; pm_omega
theorem slotMetaCredit32_le (st : MallocngState) : slotMetaCredit32 st ≤ 100 := Nat.min_le_left 100 _

theorem metaSupplyStep_ratchet_pot {st0 st2 : MallocngState} (h : MetaSupplyStep st0 st2) :
    4096 * st2.metaAreas.length + metaCredit41 st0 ≤ 4096 * st0.metaAreas.length + metaCredit41 st2 + 41 ∧
    64 * st2.metaAreas.length + slotMetaCredit32 st0 ≤ 64 * st0.metaAreas.length + slotMetaCredit32 st2 + 1 := by
  unfold metaCredit41 slotMetaCredit32 freeMetaSupply
  rcases h with ⟨_, _⟩ | ⟨hf0, ha0, hma, hf2, ha2⟩
  · exact ⟨by pm_omega, by pm_omega⟩
  · rw [hf0, ha0, hma, hf2, ha2]; simp only [List.length_nil]; exact ⟨by pm_omega, by pm_omega⟩

theorem metaSupplyStep_ratchet_drop {st0 st2 : MallocngState} (h : MetaSupplyStep st0 st2) :
    metaCredit41 st0 ≤ metaCredit41 st2 + 41 ∧ slotMetaCredit32 st0 ≤ slotMetaCredit32 st2 + 1 ∧
    st2.metaAreas.length ≤ st0.metaAreas.length + 1 := by
  unfold metaCredit41 slotMetaCredit32 freeMetaSupply
  rcases h with ⟨_, _⟩ | ⟨hf0, ha0, hma, hf2, ha2⟩
  · exact ⟨by pm_omega, by pm_omega, by pm_omega⟩
  · rw [hf0, ha0, hma, hf2, ha2]; simp only [List.length_nil]; exact ⟨by pm_omega, by pm_omega, by pm_omega⟩

@[expose] def NewMedRootsWf (gid0 : Nat) (st : MallocngState) : Prop :=
  ∀ g ∈ st.groups, isNewMedRoot gid0 g = true →
    g.physBytes = medSlotWeight g.sc * g.slots.length ∧
    g.physBytes ≤ maxMedSlab g.sc ∧ 4096 ≤ g.physBytes

@[expose] def MedCarvedStateOk (gid0 : Nat) (st : MallocngState) (c15 c19 c23 : Nat) : Prop :=
  newRootNonFreeAt gid0 15 st ≤ c15 ∧ newRootPhysAt gid0 15 st ≤ 512 * c15 + 16384 ∧
  newRootNonFreeAt gid0 19 st ≤ c19 ∧ newRootPhysAt gid0 19 st ≤ 1024 * c19 + 32768 ∧
  newRootNonFreeAt gid0 23 st ≤ c23 ∧ newRootPhysAt gid0 23 st ≤ 2048 * c23 + 65536

@[expose] def RatchetPoolPred (gid0 paFloor saFloor remSeeds : Nat) : HeapStatePred :=
  fun st pa pe sa se =>
    gid0 ≤ st.nextGroupId ∧ NewMedRootsWf gid0 st ∧
    Gib2IfacePred st pa pe sa se ∧
    ∃ c15 c19 c23 : Nat,
      MedCarvedStateOk gid0 st c15 c19 c23 ∧
      paFloor + 256000 + 2212 * remSeeds + (512 * c15 + 1024 * c19 + 2048 * c23) ≤
        pe + newMedPhysSum gid0 st + metaCredit41 st ∧
      32 * (saFloor + 64) + 1892 + 36 * remSeeds + (8 * c15 + 16 * c19 + 32 * c23) ≤
        32 * se + newMedSlots32 gid0 st + slotMetaCredit32 st

theorem ratchetPoolPred_shiftMono (gid0 paFloor saFloor remSeeds : Nat) :
    (RatchetPoolPred gid0 paFloor saFloor remSeeds).ShiftMono :=
  HeapStatePred.ShiftMono.mk fun hpa hsa ⟨hgid, hwf, hgib, c15, c19, c23, hc, hp, hs⟩ =>
    ⟨hgid, hwf, by unfold Gib2IfacePred at hgib ⊢; pm_omega, c15, c19, c23, hc, by pm_omega, by pm_omega⟩

theorem ratchetPoolPred_slot_bound {gid0 paFloor saFloor remSeeds : Nat}
    {st : MallocngState} {pa pe sa se : Nat}
    (h : RatchetPoolPred gid0 paFloor saFloor remSeeds st pa pe sa se) :
    pa ≤ VaGranularity.slotBytes .gib2 :=
  gib2IfacePred_slot_bound h.2.2.1

theorem newMedPhysSum_eq_filter_sum (gid0 : Nat) (gs : List GroupDesc) :
    ((gs.filter (isNewRootAt gid0 15)).map GroupDesc.physBytes).sum +
      ((gs.filter (isNewRootAt gid0 19)).map GroupDesc.physBytes).sum +
      ((gs.filter (isNewRootAt gid0 23)).map GroupDesc.physBytes).sum =
      ((gs.filter (isNewMedRoot gid0)).map GroupDesc.physBytes).sum := by
  induction gs with
  | nil => rfl
  | cons g tl ih =>
    have hpart : (if isNewRootAt gid0 15 g then g.physBytes else 0) +
        (if isNewRootAt gid0 19 g then g.physBytes else 0) +
        (if isNewRootAt gid0 23 g then g.physBytes else 0) =
        (if isNewMedRoot gid0 g then g.physBytes else 0) := by
      unfold isNewRootAt isNewMedRoot isMedSc
      cases decide (0 < g.mapPages) <;> cases decide (gid0 ≤ g.groupId) <;> simp only [Bool.false_and,
        Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      by_cases h15 : g.sc = 15
      · rw [h15]; simp
      · by_cases h19 : g.sc = 19
        · rw [h19]; simp
        · by_cases h23 : g.sc = 23
          · rw [h23]; simp
          · simp [beq_false_of_ne h15, beq_false_of_ne h19, beq_false_of_ne h23]
    cases h1 : isNewRootAt gid0 15 g <;> cases h2 : isNewRootAt gid0 19 g <;>
      cases h3 : isNewRootAt gid0 23 g <;> cases hm : isNewMedRoot gid0 g <;>
      simp only [List.filter_cons, h1, h2, h3, hm, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons] at hpart ⊢ <;> pm_omega

theorem newMedSlots32_64_le_physSum {gid0 : Nat} {st : MallocngState} (hwf : NewMedRootsWf gid0 st) :
    64 * newMedSlots32 gid0 st ≤ newMedPhysSum gid0 st := by
  unfold newMedSlots32 newMedPhysSum newRootPhysAt; rw [newMedPhysSum_eq_filter_sum]
  suffices h : ∀ (gs : List GroupDesc), (∀ g ∈ gs, isNewMedRoot gid0 g = true → 4096 ≤ g.physBytes) →
      64 * (64 * (gs.filter (isNewMedRoot gid0)).length) ≤
        ((gs.filter (isNewMedRoot gid0)).map GroupDesc.physBytes).sum from
    h st.groups (fun g hg hm => (hwf g hg hm).2.2)
  intro gs hgs; induction gs with
  | nil => simp
  | cons g tl ih =>
    have ih' := ih (fun x hx hm => hgs x (List.mem_cons_of_mem _ hx) hm)
    cases hm : isNewMedRoot gid0 g
    · simp only [List.filter_cons, hm, Bool.false_eq_true, ↓reduceIte]; exact ih'
    · have hg4k := hgs g List.mem_cons_self hm
      simp only [List.filter_cons, hm, ↓reduceIte, List.length_cons, List.map_cons, List.sum_cons]; pm_omega

theorem ratchetPoolPred_pe_se_floor {gid0 paFloor saFloor remSeeds : Nat}
    {st : MallocngState} {pa pe sa se : Nat}
    (h : RatchetPoolPred gid0 paFloor saFloor remSeeds st pa pe sa se) :
    paFloor + 137212 + 2212 * remSeeds ≤ pe ∧ saFloor + 64 + remSeeds ≤ se := by
  obtain ⟨_, hwf, _, c15, c19, c23, ⟨_, hp15, _, hp19, _, hp23⟩, hp, hs⟩ := h
  have hmc := metaCredit41_le st; have hsc := slotMetaCredit32_le st
  have hsl_le := newMedSlots32_64_le_physSum hwf
  clear hwf; unfold newMedPhysSum at hp hsl_le; exact ⟨by pm_omega, by pm_omega⟩

theorem ratchetPoolPred_init_gen {st : MallocngState} {paFloor saFloor remSeeds pa pe sa se : Nat}
    (hinv : MallocngStateInv st)
    (hpe : paFloor + 256000 + 2212 * remSeeds ≤ pe)
    (hse : 32 * (saFloor + 64) + 1892 + 36 * remSeeds ≤ 32 * se)
    (hgib : Gib2IfacePred st pa pe sa se) :
    RatchetPoolPred st.nextGroupId paFloor saFloor remSeeds st pa pe sa se := by
  have hlt_all : ∀ g ∈ st.groups, g.groupId < st.nextGroupId :=
    fun g hg => ((mallocngStateInv_group_props hinv).1 g hg).1
  clear hinv
  have hno_new : ∀ (p : GroupDesc → Bool),
      (∀ g, p g = true → st.nextGroupId ≤ g.groupId) → st.groups.filter p = [] := by
    intro p hp_imp; rw [List.filter_eq_nil_iff]; intro g hg
    have hlt := hlt_all g hg
    cases hp : p g
    · simp
    · exact absurd (hp_imp g hp) (by clear hlt_all; pm_omega)
  have hfr : ∀ c, st.groups.filter (isNewRootAt st.nextGroupId c) = [] := fun c =>
    hno_new _ fun g h => by unfold isNewRootAt at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2
  have hfm : st.groups.filter (isNewMedRoot st.nextGroupId) = [] :=
    hno_new _ fun g h => by unfold isNewMedRoot at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2
  refine ⟨Nat.le_refl _, fun g hg hm => ?_, hgib, 0, 0, 0, ?_, ?_, ?_⟩
  · have hlt := hlt_all g hg; unfold isNewMedRoot at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; exact absurd hm.1.2 (Nat.not_le.mpr hlt)
  · unfold MedCarvedStateOk newRootNonFreeAt newRootPhysAt; rw [hfr 15, hfr 19, hfr 23]; simp
  · unfold newMedPhysSum newRootPhysAt; rw [hfr 15, hfr 19, hfr 23]
    simp only [List.map_nil, List.sum_nil, Nat.add_zero]; pm_omega
  · unfold newMedSlots32; rw [hfm]; simp only [List.length_nil, Nat.mul_zero]; pm_omega

/-! ## 2. `AllocSlotStepTrace`, `SlottedOpenStepAt`, & `Mmap63OpenStepAt` Conservation -/

@[expose] def cloneDepth (c : Nat) : Nat :=
  if c ≤ 5 then 3 else if c = 15 then 2 else if c = 19 then 1 else 0

theorem cloneDepth_le_3 (c : Nat) : cloneDepth c ≤ 3 := by
  unfold cloneDepth; repeat (first | pm_omega | split)

private theorem small_nested_pSc_fin (s : Fin 6) (j : Fin 3) :
    let cnt := (smallCntTabBytes.getD (3 * s.val + j.val) 0#8).toNat
    let pSc := sizeToClass (cnt * sizeClassStride s.val + 12)
    isClonePoolSc pSc = true ∧ cloneDepth pSc < cloneDepth s.val := by revert s j; decide

private theorem med_nested_pSc_fin (k : Fin 6) :
    ∀ sc ∈ [15, 19, 23], let cnt := medIterCnt sc k.val
      cnt * sizeClassStride sc + 16 ≤ 2048 →
        let pSc := sizeToClass (cnt * sizeClassStride sc + 12)
        isClonePoolSc pSc = true ∧ cloneDepth pSc < cloneDepth sc := by revert k; decide

private theorem phys_eq_weight_mul_nonfree_of_full {gid0 c : Nat} {st : MallocngState}
    (hc : isMedSc c = true) (hwf : NewMedRootsWf gid0 st) (hz : classFreeSlots st c = 0) :
    newRootPhysAt gid0 c st = medSlotWeight c * newRootNonFreeAt gid0 c st := by
  unfold newRootPhysAt newRootNonFreeAt
  suffices h : ∀ (gs : List GroupDesc), (∀ g ∈ gs, g ∈ st.groups) →
      ((gs.filter (isNewRootAt gid0 c)).map GroupDesc.physBytes).sum =
        medSlotWeight c * ((gs.filter (isNewRootAt gid0 c)).map groupNonFreeSlots).sum from
    h st.groups (fun _ hx => hx)
  intro gs hsub; induction gs with
  | nil => simp
  | cons g tl ih =>
    have ih' := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
    cases hr : isNewRootAt gid0 c g
    · simp only [List.filter_cons, hr, Bool.false_eq_true, ↓reduceIte]; exact ih'
    · have hg_in : g ∈ st.groups := hsub g List.mem_cons_self
      have hsc_eq : g.sc = c := by unfold isNewRootAt at hr; simp only [Bool.and_eq_true, beq_iff_eq] at hr; exact hr.2
      have hm_ok : isNewMedRoot gid0 g = true := by
        unfold isNewRootAt at hr; unfold isNewMedRoot; simp only [Bool.and_eq_true, beq_iff_eq] at hr ⊢; exact ⟨hr.1, hsc_eq ▸ hc⟩
      have hpb := (hwf g hg_in hm_ok).1
      have hfr0 := groupFreeSlots_zero_of_classFreeSlots_zero hz hg_in hsc_eq
      have hnf : groupNonFreeSlots g = g.slots.length := by unfold groupNonFreeSlots; rw [hfr0]; pm_omega
      rw [hsc_eq, ← hnf] at hpb
      simp only [List.filter_cons, hr, ↓reduceIte, List.map_cons, List.sum_cons, hpb, ih', Nat.mul_add]

theorem groupsSlotRel_med_eq (gid0 : Nat) {st0 st1 : MallocngState}
    (h : GroupsSlotRel st0.groups st1.groups) :
    (∀ c, newRootPhysAt gid0 c st1 = newRootPhysAt gid0 c st0) ∧
    (∀ c, newRootNonFreeAt gid0 c st1 = newRootNonFreeAt gid0 c st0) ∧
    newMedPhysSum gid0 st1 = newMedPhysSum gid0 st0 ∧
    newMedSlots32 gid0 st1 = newMedSlots32 gid0 st0 ∧
    (NewMedRootsWf gid0 st0 → NewMedRootsWf gid0 st1) := by
  have hp : ∀ c, newRootPhysAt gid0 c st1 = newRootPhysAt gid0 c st0 := fun c =>
    (groupsSlotRel_filter_eq h (isNewRootAt gid0 c) GroupDesc.physBytes
      fun _ _ e1 e2 e3 _ => ⟨by unfold isNewRootAt; rw [e1, e2, e3], by unfold GroupDesc.physBytes; rw [e3]⟩).1
  have hnf : ∀ c, newRootNonFreeAt gid0 c st1 = newRootNonFreeAt gid0 c st0 := fun c =>
    (groupsSlotRel_filter_eq h (isNewRootAt gid0 c) groupNonFreeSlots
      fun _ _ e1 e2 e3 e4 => ⟨by unfold isNewRootAt; rw [e1, e2, e3],
        by unfold groupNonFreeSlots groupFreeSlots; rw [e4]⟩).1
  have hsl : newMedSlots32 gid0 st1 = newMedSlots32 gid0 st0 := by
    unfold newMedSlots32
    rw [(groupsSlotRel_filter_eq h (isNewMedRoot gid0) (fun _ => 0)
      fun _ _ e1 e2 e3 _ => ⟨by unfold isNewMedRoot; rw [e1, e2, e3], rfl⟩).2]
  refine ⟨hp, hnf, by unfold newMedPhysSum; rw [hp 15, hp 19, hp 23], hsl, fun hwf0 g1 hg1 hm1 => ?_⟩
  obtain ⟨i, hi1, rfl⟩ := List.getElem_of_mem hg1
  have hi0 : i < st0.groups.length := h.1 ▸ hi1
  obtain ⟨e1, e2, _, e4, _, e6⟩ := h.2 i hi1 hi0
  have hm0 : isNewMedRoot gid0 (st0.groups[i]'hi0) = true := by unfold isNewMedRoot at hm1 ⊢; rwa [← e1, ← e2, ← e4]
  have hw := hwf0 _ (List.getElem_mem hi0) hm0
  unfold GroupDesc.physBytes at hw ⊢; rw [e4, e2, e6]; exact hw

theorem set_med_props (gid0 : Nat) (gs : List GroupDesc) {i : Nat} (hi : i < gs.length)
    (g' : GroupDesc) (hgid : g'.groupId = (gs[i]'hi).groupId)
    (hsc : g'.sc = (gs[i]'hi).sc) (hmp : g'.mapPages = (gs[i]'hi).mapPages)
    (hlen : g'.slots.length = (gs[i]'hi).slots.length) :
    (∀ c, (((gs.set i g').filter (isNewRootAt gid0 c)).map GroupDesc.physBytes).sum =
      ((gs.filter (isNewRootAt gid0 c)).map GroupDesc.physBytes).sum) ∧
    ((gs.set i g').filter (isNewMedRoot gid0)).length = (gs.filter (isNewMedRoot gid0)).length ∧
    ((∀ g ∈ gs, isNewMedRoot gid0 g = true →
        g.physBytes = medSlotWeight g.sc * g.slots.length ∧ g.physBytes ≤ maxMedSlab g.sc ∧ 4096 ≤ g.physBytes) →
      (∀ g ∈ gs.set i g', isNewMedRoot gid0 g = true →
        g.physBytes = medSlotWeight g.sc * g.slots.length ∧ g.physBytes ≤ maxMedSlab g.sc ∧ 4096 ≤ g.physBytes)) := by
  have hp : ∀ c, (((gs.set i g').filter (isNewRootAt gid0 c)).map GroupDesc.physBytes).sum =
      ((gs.filter (isNewRootAt gid0 c)).map GroupDesc.physBytes).sum := fun c =>
    congrArg List.sum (filter_map_set_eq_cond gs hi g' (isNewRootAt gid0 c) GroupDesc.physBytes
      (by unfold isNewRootAt; rw [hgid, hsc, hmp]) (fun _ => by unfold GroupDesc.physBytes; rw [hmp]))
  have hl : ((gs.set i g').filter (isNewMedRoot gid0)).length = (gs.filter (isNewMedRoot gid0)).length := by
    have hm := congrArg List.length (filter_map_set_eq_cond gs hi g' (isNewMedRoot gid0) (fun _ => ())
      (by unfold isNewMedRoot; rw [hgid, hsc, hmp]) (fun _ => rfl))
    simpa only [List.length_map] using hm
  refine ⟨hp, hl, fun hwf g hg hm => ?_⟩
  rcases List.mem_or_eq_of_mem_set hg with hin | heq
  · exact hwf g hin hm
  · subst g
    have hm0 : isNewMedRoot gid0 (gs[i]'hi) = true := by unfold isNewMedRoot at hm ⊢; rwa [← hgid, ← hsc, ← hmp]
    have hw := hwf _ (List.getElem_mem hi) hm0
    unfold GroupDesc.physBytes at hw ⊢; rw [hmp, hsc, hlen]; exact hw

theorem set_nonfree_step (gid0 : Nat) :
    ∀ (gs : List GroupDesc) {i : Nat} (hi : i < gs.length) (g' : GroupDesc) (c : Nat),
      g'.groupId = (gs[i]'hi).groupId → g'.sc = (gs[i]'hi).sc → g'.mapPages = (gs[i]'hi).mapPages →
      groupNonFreeSlots g' ≤ groupNonFreeSlots (gs[i]'hi) + 1 →
      (((gs.set i g').filter (isNewRootAt gid0 c)).map groupNonFreeSlots).sum ≤
        ((gs.filter (isNewRootAt gid0 c)).map groupNonFreeSlots).sum + (if isNewRootAt gid0 c (gs[i]'hi) then 1 else 0)
  | [], _, hi, _, _, _, _, _, _ => nomatch hi
  | g0 :: _, 0, _, g', c, hgid, hsc, hmp, hnf => by
    simp only [List.getElem_cons_zero] at hgid hsc hmp hnf ⊢
    have hpred : isNewRootAt gid0 c g' = isNewRootAt gid0 c g0 := by unfold isNewRootAt; rw [hgid, hsc, hmp]
    by_cases hr : isNewRootAt gid0 c g0 = true
    · simp only [List.set, List.filter, hr, hpred.trans hr, ↓reduceIte, List.map_cons, List.sum_cons]; pm_omega
    · have hrf : isNewRootAt gid0 c g0 = false := Bool.eq_false_iff.mpr hr
      simp only [List.set, List.filter, hrf, hpred.trans hrf, Bool.false_eq_true, ↓reduceIte]; pm_omega
  | g0 :: tl, _ + 1, hi, g', c, hgid, hsc, hmp, hnf => by
    have ih := set_nonfree_step gid0 tl (Nat.lt_of_succ_lt_succ hi) g' c hgid hsc hmp hnf
    simp only [List.getElem_cons_succ] at hgid hsc hmp hnf ⊢
    by_cases hr : isNewRootAt gid0 c g0 = true
    · simp only [List.set, List.filter, hr, List.map_cons, List.sum_cons]; pm_omega
    · simp only [List.set, List.filter, Bool.eq_false_iff.mpr hr]; exact ih

theorem medCarved_bump_at {gid0 : Nat} {st0 st1 : MallocngState}
    {c15 c19 c23 : Nat} (hc : MedCarvedStateOk gid0 st0 c15 c19 c23)
    (hp_eq : ∀ c, newRootPhysAt gid0 c st1 = newRootPhysAt gid0 c st0)
    (sc : Nat) (hsc_step : newRootNonFreeAt gid0 sc st1 ≤ newRootNonFreeAt gid0 sc st0 + 1)
    (hne_step : ∀ c, c ≠ sc → newRootNonFreeAt gid0 c st1 = newRootNonFreeAt gid0 c st0) :
    ∃ c15' c19' c23' : Nat, MedCarvedStateOk gid0 st1 c15' c19' c23' ∧
      512 * c15' + 1024 * c19' + 2048 * c23' ≤ 512 * c15 + 1024 * c19 + 2048 * c23 + 2048 ∧
      8 * c15' + 16 * c19' + 32 * c23' ≤ 8 * c15 + 16 * c19 + 32 * c23 + 32 := by
  obtain ⟨hn15, hp15, hn19, hp19, hn23, hp23⟩ := hc
  by_cases h15 : sc = 15
  · subst h15; refine ⟨c15 + 1, c19, c23, ?_, by pm_omega, by pm_omega⟩; unfold MedCarvedStateOk
    rw [hp_eq 15, hp_eq 19, hp_eq 23, hne_step 19 (by decide), hne_step 23 (by decide)]
    exact ⟨by pm_omega, by pm_omega, hn19, hp19, hn23, hp23⟩
  · by_cases h19 : sc = 19
    · subst h19; refine ⟨c15, c19 + 1, c23, ?_, by pm_omega, by pm_omega⟩; unfold MedCarvedStateOk
      rw [hp_eq 15, hp_eq 19, hp_eq 23, hne_step 15 (by decide), hne_step 23 (by decide)]
      exact ⟨hn15, hp15, by pm_omega, by pm_omega, hn23, hp23⟩
    · by_cases h23 : sc = 23
      · subst h23; refine ⟨c15, c19, c23 + 1, ?_, by pm_omega, by pm_omega⟩; unfold MedCarvedStateOk
        rw [hp_eq 15, hp_eq 19, hp_eq 23, hne_step 15 (by decide), hne_step 19 (by decide)]
        exact ⟨hn15, hp15, hn19, hp19, by pm_omega, by pm_omega⟩
      · refine ⟨c15, c19, c23, ?_, by pm_omega, by pm_omega⟩; unfold MedCarvedStateOk
        rw [hp_eq 15, hp_eq 19, hp_eq 23, hne_step 15 (Ne.symm h15),
          hne_step 19 (Ne.symm h19), hne_step 23 (Ne.symm h23)]
        exact ⟨hn15, hp15, hn19, hp19, hn23, hp23⟩

@[expose] def MappedZeroFreeAt (st : MallocngState) (d : Nat) : Prop :=
  ∀ g ∈ st.groups, 0 < g.mapPages → g.sc = d → groupFreeSlots g = 0

theorem allocSlotStepTrace_ratchet_step (gid0 : Nat) {sc req : Nat}
    {st0 st1 : MallocngState} {c15 c19 c23 : Nat}
    (hsc48 : sc < 48) (htr : AllocSlotStepTrace sc req st0 st1)
    (hz0 : ZeroMaskNoFree st0) (hwf0 : NewMedRootsWf gid0 st0)
    (hc0 : MedCarvedStateOk gid0 st0 c15 c19 c23)
    (hnd1 : (st1.groups.map GroupDesc.groupId).Nodup)
    (hnew_gid : ∀ g1 ∈ st1.groups,
      (∀ g0 ∈ st0.groups, g1.groupId ≠ g0.groupId ∨ g1.mapPages ≠ g0.mapPages) → gid0 ≤ g1.groupId) :
    NewMedRootsWf gid0 st1 ∧
    newMedPhysSum gid0 st0 ≤ newMedPhysSum gid0 st1 ∧
    newMedSlots32 gid0 st0 ≤ newMedSlots32 gid0 st1 ∧
    metaCredit41 st0 ≤ metaCredit41 st1 + 41 * (allocSlotMaxDepth sc + 1) ∧
    slotMetaCredit32 st0 ≤ slotMetaCredit32 st1 + (allocSlotMaxDepth sc + 1) ∧
    (isClonePoolSc sc = true →
      4096 * st1.metaAreas.length + metaCredit41 st0 ≤
        4096 * st0.metaAreas.length + metaCredit41 st1 + 41 * (cloneDepth sc + 1) ∧
      64 * st1.metaAreas.length + slotMetaCredit32 st0 ≤
        64 * st0.metaAreas.length + slotMetaCredit32 st1 + (cloneDepth sc + 1) ∧
      (st1.groups.map GroupDesc.physBytes).sum + newMedPhysSum gid0 st0 =
        (st0.groups.map GroupDesc.physBytes).sum + newMedPhysSum gid0 st1 ∧
      64 * mappedGroupCount st1 + newMedSlots32 gid0 st0 =
        64 * mappedGroupCount st0 + newMedSlots32 gid0 st1) ∧
    (∀ d < sc, MappedZeroFreeAt st0 d → MappedZeroFreeAt st1 d) ∧
    ((MedCarvedStateOk gid0 st1 c15 c19 c23) ∨
      (MappedZeroFreeAt st1 sc ∧
        ∃ c15' c19' c23' : Nat,
          MedCarvedStateOk gid0 st1 c15' c19' c23' ∧
          512 * c15' + 1024 * c19' + 2048 * c23' ≤ 512 * c15 + 1024 * c19 + 2048 * c23 + 2048 ∧
          8 * c15' + 16 * c19' + 32 * c23' ≤ 8 * c15 + 16 * c19 + 32 * c23 + 32)) := by
  revert hsc48 hz0 hwf0 hc0 hnd1 hnew_gid c15 c19 c23
  induction htr with
  | @reuse sc req st st' hgrps hma hcnt =>
    intro c15 c19 c23 _ _ hwf0 hc0 _ _
    obtain ⟨hp_eq, hnf_eq, hsum_eq, hsl_eq, hwf_imp⟩ := groupsSlotRel_med_eq gid0 hgrps
    obtain ⟨hpb_eq, hmc_eq, _⟩ := groupsSlotRel_preserves_free hgrps
    have hmc41 : metaCredit41 st' = metaCredit41 st := by unfold metaCredit41 freeMetaSupply; pm_omega
    have hsc32 : slotMetaCredit32 st' = slotMetaCredit32 st := by unfold slotMetaCredit32 freeMetaSupply; pm_omega
    have hc1 : MedCarvedStateOk gid0 st' c15 c19 c23 := by
      unfold MedCarvedStateOk at hc0 ⊢
      rw [hnf_eq 15, hnf_eq 19, hnf_eq 23, hp_eq 15, hp_eq 19, hp_eq 23]; exact hc0
    refine ⟨hwf_imp hwf0, by pm_omega, by pm_omega, by pm_omega, by pm_omega, fun _ => ?_, ?_, Or.inl hc1⟩
    · refine ⟨by pm_omega, by pm_omega, by pm_omega, ?_⟩; unfold mappedGroupCount; rw [hmc_eq, hsl_eq]
    · intro d _ h0 g1 hg1 hmp1 hsc1
      obtain ⟨i, hi1, rfl⟩ := List.getElem_of_mem hg1
      have hi0 : i < st.groups.length := hgrps.1 ▸ hi1
      obtain ⟨_, e2, _, e4, _, e6⟩ := hgrps.2 i hi1 hi0
      have hfr : groupFreeSlots (st'.groups[i]'hi1) = groupFreeSlots (st.groups[i]'hi0) := by unfold groupFreeSlots; rw [e6]
      rw [hfr]; exact h0 _ (List.getElem_mem hi0) (e4 ▸ hmp1) (e2 ▸ hsc1)
  | @rootMmap sc req cnt' pgLen st st' prevGroups newG
      _ hreq_sc _ hmp hng hprev hgrps' hmeta hfull hgt2048 hchoice =>
    intro c15 c19 c23 hsc48 hz0 hwf0 hc0 hnd1 hnew_gid
    let stPrev : MallocngState := { st' with groups := prevGroups }
    obtain ⟨hp_prev, hnf_prev, hsum_prev, hsl_prev, hwf_prev⟩ :=
      groupsSlotRel_med_eq gid0 (st0 := st) (st1 := stPrev) hprev
    obtain ⟨hpb_prev, hmc_prev, _⟩ := groupsSlotRel_preserves_free (st0 := st) (st1 := stPrev) hprev
    obtain ⟨hmp_p, hmp_s⟩ := metaSupplyStep_ratchet_pot hmeta.1
    obtain ⟨hmd_p, hmd_s, _⟩ := metaSupplyStep_ratchet_drop hmeta.1
    have hng_nf0 : groupNonFreeSlots newG = 0 := by
      unfold groupNonFreeSlots groupFreeSlots
      rw [hng.2.2, groupFreeSlots_replicate_free, List.length_replicate, Nat.sub_self]
    have hnf_st' : ∀ c, newRootNonFreeAt gid0 c st' = newRootNonFreeAt gid0 c st := fun c => by
      have hnf_c : ((prevGroups.filter (isNewRootAt gid0 c)).map groupNonFreeSlots).sum =
          ((st.groups.filter (isNewRootAt gid0 c)).map groupNonFreeSlots).sum := hnf_prev c
      simp only [newRootNonFreeAt, hgrps', List.filter_append, filter_singleton, List.map_append, List.sum_append]
      rw [hnf_c]; cases isNewRootAt gid0 c newG <;> simp [hng_nf0]
    have hlow_zero : ∀ d < sc, MappedZeroFreeAt st d → MappedZeroFreeAt st' d := by
      intro d _ h0 g1 hg1 hmp1 hsc1; rw [hgrps', List.mem_append] at hg1
      rcases hg1 with hp1 | hn1
      · obtain ⟨i, hi1, rfl⟩ := List.getElem_of_mem hp1
        have hi0 : i < st.groups.length := hprev.1 ▸ hi1
        obtain ⟨_, e2, _, e4, _, e6⟩ := hprev.2 i hi1 hi0
        have hfr : groupFreeSlots (prevGroups[i]'hi1) = groupFreeSlots (st.groups[i]'hi0) := by unfold groupFreeSlots; rw [e6]
        rw [hfr]; exact h0 _ (List.getElem_mem hi0) (e4 ▸ hmp1) (e2 ▸ hsc1)
      · simp only [List.mem_singleton] at hn1; subst g1; rw [hng.1] at hsc1; pm_omega
    have hgid_ng : gid0 ≤ newG.groupId := by
      have hdisj : ∀ x ∈ prevGroups, x.groupId ≠ newG.groupId := by
        rw [hgrps', List.map_append, List.map_singleton, List.nodup_append] at hnd1
        exact fun x hx heq => hnd1.2.2 _ (List.mem_map_of_mem hx) _ (List.mem_singleton.mpr rfl) heq
      refine hnew_gid newG (by rw [hgrps']; exact List.mem_append_right _ (List.mem_singleton_self _))
        fun g0 hg0 => Or.inl fun heq => ?_
      obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
      exact hdisj _ (List.getElem_mem (hprev.1.symm ▸ hi0)) ((hprev.2 i (hprev.1.symm ▸ hi0) hi0).1.trans heq.symm)
    by_cases hmed : isMedSc sc = true
    · have hstr2032 := stride_le_2032_of_med hmed
      have hov : isGuardedCntOverride sc
          (exactAllocSlotCnt sc (st.usageByClass.getD sc 0#64).toNat) cnt' = true ∧
          pgLen = Arm64.Process.pageAlignUp (cnt' * sizeClassStride sc + 16) := by
        rcases hchoice with hg | ⟨_, hpg_eq, hsub⟩
        · exact hg
        · exfalso
          have h4k : Arm64.Process.pageAlignUp (req + 20) = 4096 := by simp only [proc_pageAlignUp_eq]; pm_omega
          rcases hsub with hlt | ⟨_, h16k⟩ <;> rw [hpg_eq, h4k] at * <;> pm_omega
      have hsc_cases := (isMedSc_iff sc).mp hmed
      have hmod3 : sc % 4 = 3 := by rcases hsc_cases with h | h | h <;> rw [h]
      have hcnt'_eq : cnt' = exactAllocSlotCnt sc (st.usageByClass.getD sc 0#64).toNat := by
        have h1 := hov.1; unfold isGuardedCntOverride at h1; rw [hmod3] at h1; simpa using h1
      rw [← hcnt'_eq] at hgt2048
      obtain ⟨k, hk5, hk_med⟩ := exactAllocSlotCnt_eq_medIterCnt (sc := sc)
        (inUse := (st.usageByClass.getD sc 0#64).toNat) (by pm_omega)
      have hcnt'_med : cnt' = medIterCnt sc k := hcnt'_eq.trans hk_med
      have hsc_mem : sc ∈ [15, 19, 23] := by rcases hsc_cases with h | h | h <;> rw [h] <;> simp
      have hpg_props : pgLen = medSlotWeight sc * cnt' ∧ pgLen ≤ maxMedSlab sc ∧ 4096 ≤ pgLen := by
        rw [hov.2]; rw [hcnt'_med] at hgt2048 ⊢; exact med_root_exact_fin ⟨k, by pm_omega⟩ sc hsc_mem hgt2048
      have hwf1 : NewMedRootsWf gid0 st' := fun g hg hm => by
        rw [hgrps', List.mem_append] at hg
        rcases hg with hp1 | hn1
        · exact (hwf_prev hwf0) g hp1 hm
        · simp only [List.mem_singleton] at hn1; subst g
          have hlen_ng : newG.slots.length = cnt' := by rw [hng.2.2, List.length_replicate]
          rw [hmp.2, hng.1, hlen_ng]; exact hpg_props
      have hphys_full := phys_eq_weight_mul_nonfree_of_full hmed hwf0 (hz0 sc hsc48 hfull)
      have hp_st'_eq : ∀ c, newRootPhysAt gid0 c st' =
          newRootPhysAt gid0 c st + (if c = sc then pgLen else 0) := fun c => by
        simp only [newRootPhysAt, hgrps', List.filter_append, filter_singleton, List.map_append, List.sum_append]
        have hp_c : ((prevGroups.filter (isNewRootAt gid0 c)).map GroupDesc.physBytes).sum =
            ((st.groups.filter (isNewRootAt gid0 c)).map GroupDesc.physBytes).sum := hp_prev c
        rw [hp_c]
        by_cases hc_eq : c = sc
        · subst c
          have hrt : isNewRootAt gid0 sc newG = true := by
            unfold isNewRootAt; simp [decide_eq_true hmp.1, decide_eq_true hgid_ng, hng.1]
          simp [hrt, hmp.2]
        · have hrf : isNewRootAt gid0 c newG = false := by
            unfold isNewRootAt; rw [hng.1, beq_false_of_ne (Ne.symm hc_eq), Bool.and_false]
          simp [hc_eq, hrf]
      have hsum_add : newMedPhysSum gid0 st' = newMedPhysSum gid0 st + pgLen := by
        unfold newMedPhysSum; rw [hp_st'_eq 15, hp_st'_eq 19, hp_st'_eq 23]
        rcases hsc_cases with h | h | h <;> rw [h] <;> simp <;> pm_omega
      have hsl_add : newMedSlots32 gid0 st' = newMedSlots32 gid0 st + 64 := by
        have hm_ng : isNewMedRoot gid0 newG = true := by
          unfold isNewMedRoot; simp [decide_eq_true hmp.1, decide_eq_true hgid_ng, hng.1, hmed]
        have hsl_p : 64 * (prevGroups.filter (isNewMedRoot gid0)).length = newMedSlots32 gid0 st := hsl_prev
        unfold newMedSlots32
        rw [hgrps', List.filter_append, filter_singleton, List.length_append, Nat.mul_add, hsl_p]
        unfold newMedSlots32; simp [hm_ng]
      have hpb1 : (st'.groups.map GroupDesc.physBytes).sum = (st.groups.map GroupDesc.physBytes).sum + pgLen := by
        rw [hgrps', List.map_append, List.sum_append, hpb_prev]; simp [hmp.2]
      have hmc1 : mappedGroupCount st' = mappedGroupCount st + 1 := by
        unfold mappedGroupCount; rw [hgrps', List.filter_append, filter_singleton, List.length_append, hmc_prev]
        simp [decide_eq_true hmp.1]
      have hc1 : MedCarvedStateOk gid0 st' c15 c19 c23 := by
        obtain ⟨hn15, hp15, hn19, hp19, hn23, hp23⟩ := hc0
        unfold MedCarvedStateOk
        rw [hnf_st' 15, hnf_st' 19, hnf_st' 23, hp_st'_eq 15, hp_st'_eq 19, hp_st'_eq 23]
        rcases hsc_cases with h | h | h
        · rw [h] at hpg_props hphys_full ⊢
          have hw : medSlotWeight 15 = 512 ∧ maxMedSlab 15 = 16384 := ⟨rfl, rfl⟩
          rw [hw.1] at hphys_full; rw [hw.1, hw.2] at hpg_props
          simp only [↓reduceIte, show (19 : Nat) ≠ 15 by decide, show (23 : Nat) ≠ 15 by decide]
          exact ⟨hn15, by pm_omega, hn19, by pm_omega, hn23, by pm_omega⟩
        · rw [h] at hpg_props hphys_full ⊢
          have hw : medSlotWeight 19 = 1024 ∧ maxMedSlab 19 = 32768 := ⟨rfl, rfl⟩
          rw [hw.1] at hphys_full; rw [hw.1, hw.2] at hpg_props
          simp only [↓reduceIte, show (15 : Nat) ≠ 19 by decide, show (23 : Nat) ≠ 19 by decide]
          exact ⟨hn15, by pm_omega, hn19, by pm_omega, hn23, by pm_omega⟩
        · rw [h] at hpg_props hphys_full ⊢
          have hw : medSlotWeight 23 = 2048 ∧ maxMedSlab 23 = 65536 := ⟨rfl, rfl⟩
          rw [hw.1] at hphys_full; rw [hw.1, hw.2] at hpg_props
          simp only [↓reduceIte, show (15 : Nat) ≠ 23 by decide, show (19 : Nat) ≠ 23 by decide]
          exact ⟨hn15, by pm_omega, hn19, by pm_omega, hn23, by pm_omega⟩
      refine ⟨hwf1, by pm_omega, by pm_omega, by pm_omega, by pm_omega,
        fun _ => ⟨by pm_omega, by pm_omega, by pm_omega, by pm_omega⟩, hlow_zero, Or.inl hc1⟩
    · have hmed_f : isMedSc sc = false := Bool.eq_false_iff.mpr hmed
      have hnot_clone : isClonePoolSc sc = false := by
        unfold isClonePoolSc; unfold isMedSc at hmed_f
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hmed_f ⊢
        exact ⟨⟨⟨by pm_omega, hmed_f.1.1⟩, hmed_f.1.2⟩, hmed_f.2⟩
      have hnm_ng : isNewMedRoot gid0 newG = false := by unfold isNewMedRoot; rw [hng.1, hmed_f, Bool.and_false]
      have hnr_ng : ∀ c ∈ ([15, 19, 23] : List Nat), isNewRootAt gid0 c newG = false := fun c hc_in => by
        unfold isNewRootAt
        have hne : newG.sc ≠ c := by
          rw [hng.1]; intro heq; subst c
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_in
          exact hmed (by rcases hc_in with h | h | h <;> rw [h] <;> rfl)
        rw [beq_false_of_ne hne, Bool.and_false]
      have hp_eq : ∀ c ∈ ([15, 19, 23] : List Nat), newRootPhysAt gid0 c st' = newRootPhysAt gid0 c st :=
        fun c hc_in => by
          have hp_c : ((prevGroups.filter (isNewRootAt gid0 c)).map GroupDesc.physBytes).sum =
              ((st.groups.filter (isNewRootAt gid0 c)).map GroupDesc.physBytes).sum := hp_prev c
          simp only [newRootPhysAt, hgrps', List.filter_append, filter_singleton, List.map_append, List.sum_append]
          rw [hp_c, hnr_ng c hc_in]; simp
      have hwf1 : NewMedRootsWf gid0 st' := fun g hg hm => by
        rw [hgrps', List.mem_append] at hg
        rcases hg with hp1 | hn1
        · exact (hwf_prev hwf0) g hp1 hm
        · simp only [List.mem_singleton] at hn1; subst g; rw [hnm_ng] at hm; cases hm
      have hsum_eq : newMedPhysSum gid0 st' = newMedPhysSum gid0 st := by
        unfold newMedPhysSum; rw [hp_eq 15 (by simp), hp_eq 19 (by simp), hp_eq 23 (by simp)]
      have hsl_eq : newMedSlots32 gid0 st' = newMedSlots32 gid0 st := by
        have hsl_p : 64 * (prevGroups.filter (isNewMedRoot gid0)).length = newMedSlots32 gid0 st := hsl_prev
        unfold newMedSlots32
        rw [hgrps', List.filter_append, filter_singleton, List.length_append, Nat.mul_add, hsl_p, hnm_ng]
        unfold newMedSlots32; simp
      have hc1 : MedCarvedStateOk gid0 st' c15 c19 c23 := by
        unfold MedCarvedStateOk at hc0 ⊢
        rw [hnf_st' 15, hnf_st' 19, hnf_st' 23, hp_eq 15 (by simp), hp_eq 19 (by simp), hp_eq 23 (by simp)]; exact hc0
      refine ⟨hwf1, by pm_omega, by pm_omega, by pm_omega, by pm_omega,
        (fun hc_cl => absurd hc_cl (by simp [hnot_clone])), hlow_zero, Or.inl hc1⟩
  | @nested sc req cnt pSc preq pPos pIdx st st2 st3 st' pHdr3 pg' childG
      hsc_bounds hcnt_bds hcnt_eq hfit2048 hpreq hfull_sc hrel2 _ _ _ hcommit ih =>
    intro c15 c19 c23 hsc48 hz0 hwf0 hc0 hnd1 hnew_gid
    obtain ⟨hg2, _, hmasks2, hmeta2⟩ := hrel2
    obtain ⟨hpPos, hpg_sc, hpIdx_lt, hpSlot, hpg_gid, hpg_sc', _, hpg_mp, _,
      hpg_slots, hch_sc, hch_mp, _, hch_slots, hgrps', hma', hcnt'⟩ := hcommit
    obtain ⟨hp20, hnf20, hsum20, hsl20, hwf20⟩ := groupsSlotRel_med_eq gid0 hg2
    obtain ⟨hpb20, hmc20, hfr20⟩ := groupsSlotRel_preserves_free hg2
    obtain ⟨hmp2_p, hmp2_s⟩ := metaSupplyStep_ratchet_pot hmeta2
    obtain ⟨hmd2_p, hmd2_s, _⟩ := metaSupplyStep_ratchet_drop hmeta2
    obtain ⟨_, _, hdepth_lt⟩ := allocSlotMaxDepth_rec hsc48 hcnt_bds.1 (by pm_omega) (by pm_omega)
    have hdepth_p : allocSlotMaxDepth pSc < allocSlotMaxDepth sc := by rw [hpreq.2, hpreq.1]; exact hdepth_lt
    have hz2 := zeroMaskNoFree_of_groupsSlotRel hg2 hmasks2 hz0
    have hc2 : MedCarvedStateOk gid0 st2 c15 c19 c23 := by
      unfold MedCarvedStateOk at hc0 ⊢; rw [hnf20 15, hnf20 19, hnf20 23, hp20 15, hp20 19, hp20 23]; exact hc0
    have hnd3 : (st3.groups.map GroupDesc.groupId).Nodup := by
      have hmap_eq := map_set_eq_of_eq st3.groups hpPos pg' GroupDesc.groupId hpg_gid
      rw [hgrps', List.map_append, hmap_eq, List.nodup_append] at hnd1; exact hnd1.1
    have hnew_gid3 : ∀ g3 ∈ st3.groups,
        (∀ g2 ∈ st2.groups, g3.groupId ≠ g2.groupId ∨ g3.mapPages ≠ g2.mapPages) → gid0 ≤ g3.groupId := by
      intro g3 hg3 hnot2
      have hnot0 : ∀ g0 ∈ st.groups, g3.groupId ≠ g0.groupId ∨ g3.mapPages ≠ g0.mapPages := by
        intro g0 hg0; obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
        have hi2 : i < st2.groups.length := hg2.1.symm ▸ hi0
        obtain ⟨e1, _, _, e4, _, _⟩ := hg2.2 i hi2 hi0
        rcases hnot2 _ (List.getElem_mem hi2) with h1 | h2
        · exact Or.inl (fun h => h1 (h.trans e1.symm))
        · exact Or.inr (fun h => h2 (h.trans e4.symm))
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg3
      by_cases hjp : j = pPos
      · subst hjp
        have hpPos' : j < (st3.groups.set j pg').length := by simp [hpPos]
        have hpg_in1 : pg' ∈ st'.groups := by
          rw [hgrps']; exact List.mem_append_left _ (by simpa using List.getElem_mem hpPos')
        have hg_pg' := hnew_gid pg' hpg_in1 fun g0 hg0 => by
          rcases hnot0 g0 hg0 with h1 | h2
          · exact Or.inl (hpg_gid.symm ▸ h1)
          · exact Or.inr (hpg_mp.symm ▸ h2)
        rwa [hpg_gid] at hg_pg'
      · have hj' : j < (st3.groups.set pPos pg').length := by simp [hj]
        have hset_j : (st3.groups.set pPos pg')[j]'hj' = st3.groups[j]'hj := List.getElem_set_ne (Ne.symm hjp) hj'
        exact hnew_gid _ (by rw [hgrps']; exact List.mem_append_left _ (hset_j ▸ List.getElem_mem hj')) hnot0
    obtain ⟨hwf3, hsum23, hsl23, hmd3_p, hmd3_s, hclone3, hlow3, hcarved3⟩ :=
      ih (by pm_omega) hz2 (hwf20 hwf0) hc2 hnd3 hnew_gid3
    have hpg_len : pg'.slots.length = (st3.groups[pPos]'hpPos).slots.length := by rw [hpg_slots, List.length_set]
    obtain ⟨hset_phys, hset_len, hset_wf⟩ :=
      set_med_props gid0 st3.groups hpPos pg' hpg_gid hpg_sc' hpg_mp hpg_len
    have hch_nr : ∀ c, isNewRootAt gid0 c childG = false := fun c => by unfold isNewRootAt; simp [hch_mp]
    have hch_nm : isNewMedRoot gid0 childG = false := by unfold isNewMedRoot; simp [hch_mp]
    have hp_st'_eq3 : ∀ c, newRootPhysAt gid0 c st' = newRootPhysAt gid0 c st3 := fun c => by
      unfold newRootPhysAt; rw [hgrps', List.filter_append, filter_singleton, List.map_append, List.sum_append]
      simp [hch_nr c, hset_phys c]
    have hsum_eq3 : newMedPhysSum gid0 st' = newMedPhysSum gid0 st3 := by
      unfold newMedPhysSum; rw [hp_st'_eq3 15, hp_st'_eq3 19, hp_st'_eq3 23]
    have hsl_eq3 : newMedSlots32 gid0 st' = newMedSlots32 gid0 st3 := by
      unfold newMedSlots32; rw [hgrps', List.filter_append, filter_singleton, List.length_append]
      simp [hch_nm, hset_len]
    have hwf1 : NewMedRootsWf gid0 st' := fun g hg hm => by
      rw [hgrps', List.mem_append] at hg
      rcases hg with hs1 | hc1
      · exact hset_wf hwf3 g hs1 hm
      · simp only [List.mem_singleton] at hc1; subst g; rw [hch_nm] at hm; cases hm
    have hmc41_3 : metaCredit41 st' = metaCredit41 st3 := by unfold metaCredit41 freeMetaSupply; pm_omega
    have hsc32_3 : slotMetaCredit32 st' = slotMetaCredit32 st3 := by unfold slotMetaCredit32 freeMetaSupply; pm_omega
    have hpb3' : (st'.groups.map GroupDesc.physBytes).sum = (st3.groups.map GroupDesc.physBytes).sum := by
      have hpb_set : ((st3.groups.set pPos pg').map GroupDesc.physBytes).sum =
          (st3.groups.map GroupDesc.physBytes).sum := by
        have hsum := map_sum_set_eq st3.groups hpPos pg' GroupDesc.physBytes
        have heq_pb : pg'.physBytes = (st3.groups[pPos]'hpPos).physBytes := by unfold GroupDesc.physBytes; rw [hpg_mp]
        pm_omega
      have hch_pb : childG.physBytes = 0 := by unfold GroupDesc.physBytes; rw [hch_mp]
      rw [hgrps', List.map_append, List.sum_append, hpb_set]; simp [hch_pb]
    have hmc3' : mappedGroupCount st' = mappedGroupCount st3 := by
      unfold mappedGroupCount; rw [hgrps', List.filter_append, filter_singleton, List.length_append]
      have hset := congrArg List.length (filter_map_set_eq_cond st3.groups hpPos pg'
        (fun g => decide (0 < g.mapPages)) (fun _ => ()) (by rw [hpg_mp]) (fun _ => rfl))
      simp only [List.length_map] at hset; simp [hset, hch_mp]
    have hclone1 : isClonePoolSc sc = true →
        4096 * st'.metaAreas.length + metaCredit41 st ≤
          4096 * st.metaAreas.length + metaCredit41 st' + 41 * (cloneDepth sc + 1) ∧
        64 * st'.metaAreas.length + slotMetaCredit32 st ≤
          64 * st.metaAreas.length + slotMetaCredit32 st' + (cloneDepth sc + 1) ∧
        (st'.groups.map GroupDesc.physBytes).sum + newMedPhysSum gid0 st =
          (st.groups.map GroupDesc.physBytes).sum + newMedPhysSum gid0 st' ∧
        64 * mappedGroupCount st' + newMedSlots32 gid0 st =
          64 * mappedGroupCount st + newMedSlots32 gid0 st' := by
      intro hsc_cl
      have hpSc_bds : isClonePoolSc pSc = true ∧ cloneDepth pSc < cloneDepth sc := by
        have hsc_c : sc ≤ 5 ∨ sc = 15 ∨ sc = 19 := by
          unfold isClonePoolSc at hsc_cl; simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hsc_cl; pm_omega
        rcases hsc_c with hle5 | hmed_sc
        · have hj := exactSmallCntIdx_lt_3 sc (st.usageByClass.getD sc 0#64).toNat
          have hce : cnt = (smallCntTabBytes.getD (3 * sc + exactSmallCntIdx sc (st.usageByClass.getD sc 0#64).toNat) 0#8).toNat := by
            rw [hcnt_eq]; unfold exactAllocSlotCnt; simp [show sc ≤ 8 by pm_omega]
          have hf := small_nested_pSc_fin ⟨sc, by pm_omega⟩ ⟨_, hj⟩
          dsimp only at hf; rw [← hce, ← hpreq.1, ← hpreq.2] at hf; exact hf
        · obtain ⟨k, hk5, hk_med⟩ := exactAllocSlotCnt_eq_medIterCnt (sc := sc)
            (inUse := (st.usageByClass.getD sc 0#64).toNat) (by pm_omega)
          have hce : cnt = medIterCnt sc k := hcnt_eq.trans hk_med
          have hmem : sc ∈ [15, 19, 23] := by rcases hmed_sc with h | h <;> rw [h] <;> simp
          have hf := med_nested_pSc_fin ⟨k, by pm_omega⟩ sc hmem (by rw [← hce]; exact hfit2048)
          dsimp only at hf; rw [← hce, ← hpreq.1, ← hpreq.2] at hf; exact hf
      obtain ⟨c_mp, c_ms, c_pb, c_sl⟩ := hclone3 hpSc_bds.1
      have hd_lt := hpSc_bds.2
      rw [hma', hmc41_3, hsc32_3, hpb3', hsum_eq3, hmc3', hsl_eq3]
      have hmc20' : mappedGroupCount st2 = mappedGroupCount st := hmc20
      exact ⟨by pm_omega, by pm_omega, by pm_omega, by pm_omega⟩
    have hmzf_lift : ∀ d < pSc, MappedZeroFreeAt st3 d → MappedZeroFreeAt st' d := by
      intro d _ h3 g1 hg1 hmp1 hsc1; rw [hgrps', List.mem_append] at hg1
      rcases hg1 with hs1 | hc1
      · rcases List.mem_or_eq_of_mem_set hs1 with hin3 | heq
        · exact h3 g1 hin3 hmp1 hsc1
        · subst g1; rw [hpg_sc', hpg_sc] at hsc1; pm_omega
      · simp only [List.mem_singleton] at hc1; subst g1; rw [hch_mp] at hmp1; pm_omega
    have hlow1 : ∀ d < sc, MappedZeroFreeAt st d → MappedZeroFreeAt st' d := by
      intro d hd h0
      refine hmzf_lift d (by pm_omega) (hlow3 d (by pm_omega) fun g2 hg2_in hmp2 hsc2 => ?_)
      obtain ⟨i, hi2, rfl⟩ := List.getElem_of_mem hg2_in
      have hi0 : i < st.groups.length := hg2.1 ▸ hi2
      obtain ⟨_, e2, _, e4, _, e6⟩ := hg2.2 i hi2 hi0
      have hfr : groupFreeSlots (st2.groups[i]'hi2) = groupFreeSlots (st.groups[i]'hi0) := by unfold groupFreeSlots; rw [e6]
      rw [hfr]; exact h0 _ (List.getElem_mem hi0) (e4 ▸ hmp2) (e2 ▸ hsc2)
    have hmzf_sc1 : MappedZeroFreeAt st' sc := by
      have hz_sc0 := hz0 sc hsc48 hfull_sc
      refine hmzf_lift sc hsc_bounds.2.2.2.1 (hlow3 sc hsc_bounds.2.2.2.1 fun g2 hg2_in _ hsc2 => ?_)
      exact groupFreeSlots_zero_of_classFreeSlots_zero ((hfr20 sc).trans hz_sc0) hg2_in hsc2
    have hpSlot_eq : (st3.groups[pPos]'hpPos).slots[pIdx]'hpIdx_lt = .free pHdr3 := by
      rw [List.getElem?_eq_getElem hpIdx_lt] at hpSlot; injection hpSlot
    have hpg'_free : groupFreeSlots pg' + 1 = groupFreeSlots (st3.groups[pPos]'hpPos) := by
      unfold groupFreeSlots; rw [hpg_slots]; exact filter_len_set_free_to_nonfree _ hpIdx_lt hpSlot_eq rfl
    have hfr_le_len : groupFreeSlots (st3.groups[pPos]'hpPos) ≤ (st3.groups[pPos]'hpPos).slots.length :=
      List.length_filter_le _ _
    have hpg'_nf : groupNonFreeSlots pg' ≤ groupNonFreeSlots (st3.groups[pPos]'hpPos) + 1 := by
      unfold groupNonFreeSlots; rw [hpg_len]; pm_omega
    refine ⟨hwf1, by pm_omega, by pm_omega, by pm_omega, by pm_omega, hclone1, hlow1, Or.inr ⟨hmzf_sc1, ?_⟩⟩
    rcases hcarved3 with hc3 | ⟨hmzf_pSc, c15', c19', c23', hc3, hbP, hbS⟩
    · have hsc_step : newRootNonFreeAt gid0 pSc st' ≤ newRootNonFreeAt gid0 pSc st3 + 1 := by
        unfold newRootNonFreeAt
        rw [hgrps', List.filter_append, filter_singleton, List.map_append, List.sum_append]
        have hs := set_nonfree_step gid0 st3.groups hpPos pg' pSc hpg_gid hpg_sc' hpg_mp hpg'_nf
        rw [hch_nr pSc]
        cases hr : isNewRootAt gid0 pSc (st3.groups[pPos]'hpPos) <;>
          simp only [hr, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil] at hs ⊢ <;> pm_omega
      have hne_step : ∀ c, c ≠ pSc → newRootNonFreeAt gid0 c st' = newRootNonFreeAt gid0 c st3 := fun c hne => by
        unfold newRootNonFreeAt; rw [hgrps', List.filter_append, filter_singleton, List.map_append, List.sum_append]
        have hnr_pg : isNewRootAt gid0 c (st3.groups[pPos]'hpPos) = false := by
          unfold isNewRootAt; rw [hpg_sc, beq_false_of_ne (Ne.symm hne), Bool.and_false]
        have hset := congrArg List.sum (filter_map_set_eq_cond st3.groups hpPos pg'
          (isNewRootAt gid0 c) groupNonFreeSlots
          (by unfold isNewRootAt; rw [hpg_gid, hpg_sc', hpg_mp]) (fun hb => by rw [hnr_pg] at hb; cases hb))
        simp [hch_nr c, hset]
      exact medCarved_bump_at hc3 hp_st'_eq3 pSc hsc_step hne_step
    · have hpg_mp0 : (st3.groups[pPos]'hpPos).mapPages = 0 := by
        by_cases hmp_pos : 0 < (st3.groups[pPos]'hpPos).mapPages
        · have hz_pg := hmzf_pSc _ (List.getElem_mem hpPos) hmp_pos hpg_sc; pm_omega
        · pm_omega
      have hnf_eq3 : ∀ c, newRootNonFreeAt gid0 c st' = newRootNonFreeAt gid0 c st3 := fun c => by
        unfold newRootNonFreeAt; rw [hgrps', List.filter_append, filter_singleton, List.map_append, List.sum_append]
        have hnr_pg : isNewRootAt gid0 c (st3.groups[pPos]'hpPos) = false := by unfold isNewRootAt; simp [hpg_mp0]
        have hset := congrArg List.sum (filter_map_set_eq_cond st3.groups hpPos pg'
          (isNewRootAt gid0 c) groupNonFreeSlots
          (by unfold isNewRootAt; rw [hpg_gid, hpg_sc', hpg_mp]) (fun hb => by rw [hnr_pg] at hb; cases hb))
        simp [hch_nr c, hset]
      refine ⟨c15', c19', c23', ?_, hbP, hbS⟩
      unfold MedCarvedStateOk at hc3 ⊢
      rw [hnf_eq3 15, hnf_eq3 19, hnf_eq3 23, hp_st'_eq3 15, hp_st'_eq3 19, hp_st'_eq3 23]; exact hc3

theorem ratchetPoolPred_seed32_open (gid0 paFloor saFloor remSeeds : Nat)
    {st st'' : MallocngState} {pe se req physRem slotsRem : Nat}
    (h1 : 1 ≤ req) (h64 : req ≤ 64) (hinv : MallocngStateInv st)
    (hP : RatchetPoolPred gid0 paFloor saFloor (remSeeds + 1) st 0 pe 0 se)
    (hstep : SlottedOpenStepAt .gib2 false req pe se st st'' physRem slotsRem) :
    RatchetPoolPred gid0 paFloor saFloor remSeeds st'' 0 physRem 0 slotsRem := by
  obtain ⟨hgid0, hwf0, hgib0, c15, c19, c23, hc0, hp0, hs0⟩ := hP
  have hgib'' := gib2IfacePred_slotted_zero h1 (by unfold MMAP_THRESHOLD; pm_omega) hgib0 hstep
  obtain ⟨hinv'', _, _, _, sc, gPos, st', hgPos, off, hsc48, hch, hpostOk, hextra, _, _, hst''⟩ := hstep
  have hgid_le : st.nextGroupId ≤ st'.nextGroupId := hextra.2.2.2.2.1
  have hgrel := hextra.2.2.2.2.2.1
  obtain ⟨_, _, _, hphys_tr, hslots_tr, htr⟩ := hextra.2.2.2.2.2.2
  obtain ⟨_, hidx, _, hsl_free, hg_sc, _⟩ := hpostOk.slot_free_props hsc48
  let g := st'.groups[gPos]'hgPos
  let g' : GroupDesc := { g with
    availMask := VerifiedLibraries.Mallocng.Pure.popLowestBit32 g.availMask
    slots := g.slots.set (ctz32Pure g.availMask) (.userAlloc st'.nextAllocId req off) }
  have hnd1 : (st'.groups.map GroupDesc.groupId).Nodup := by
    have hnd'' := inv_groupId_nodup hinv''
    rw [hst''] at hnd''; dsimp only [commitUserAllocState] at hnd''
    rwa [map_set_eq_of_eq st'.groups hgPos g' GroupDesc.groupId rfl] at hnd''
  have hnew_gid : ∀ g1 ∈ st'.groups,
      (∀ g0 ∈ st.groups, g1.groupId ≠ g0.groupId ∨ g1.mapPages ≠ g0.mapPages) → gid0 ≤ g1.groupId :=
    fun g1 hg1 hnot => by
      rcases hgrel.1 g1 hg1 with ⟨g0, hg0, e1, _, _, e4, _⟩ | ⟨hge, _⟩
      · rcases hnot g0 hg0 with h1' | h4'
        · exact absurd e1 h1'
        · exact absurd e4 h4'
      · pm_omega
  obtain ⟨hwf', _, _, _, _, hclone', _, hcarved'⟩ :=
    allocSlotStepTrace_ratchet_step gid0 hsc48 htr (zeroMaskNoFree_of_inv hinv) hwf0 hc0 hnd1 hnew_gid
  have hsc5 : sc ≤ 5 := slottedChoice_le_5_of_le_64 h1 h64 hch
  have hd3 : cloneDepth sc = 3 := by unfold cloneDepth; simp [hsc5]
  obtain ⟨hmp_p, hmp_s, hpb_eq, hsl_eq⟩ := hclone' (by unfold isClonePoolSc; simp [hsc5])
  rw [hd3] at hmp_p hmp_s
  have hg'_len : g'.slots.length = (st'.groups[gPos]'hgPos).slots.length := by dsimp only [g', g]; rw [List.length_set]
  obtain ⟨hset_phys, hset_len, hset_wf⟩ := set_med_props gid0 st'.groups hgPos g' rfl rfl rfl hg'_len
  have hp_eq'' : ∀ c, newRootPhysAt gid0 c st'' = newRootPhysAt gid0 c st' := fun c => by
    unfold newRootPhysAt; rw [hst'']; exact hset_phys c
  have hsum'' : newMedPhysSum gid0 st'' = newMedPhysSum gid0 st' := by
    unfold newMedPhysSum; rw [hp_eq'' 15, hp_eq'' 19, hp_eq'' 23]
  have hsl'' : newMedSlots32 gid0 st'' = newMedSlots32 gid0 st' := by
    unfold newMedSlots32; rw [hst'']; dsimp only [commitUserAllocState]; rw [hset_len]
  have hmc'' : metaCredit41 st'' = metaCredit41 st' := by rw [hst'']; rfl
  have hsc'' : slotMetaCredit32 st'' = slotMetaCredit32 st' := by rw [hst'']; rfl
  have hnf'' : ∀ c ∈ ([15, 19, 23] : List Nat), newRootNonFreeAt gid0 c st'' = newRootNonFreeAt gid0 c st' :=
    fun c hc_in => by
      unfold newRootNonFreeAt; rw [hst'']; dsimp only [commitUserAllocState]
      have hnr : isNewRootAt gid0 c (st'.groups[gPos]'hgPos) = false := by
        unfold isNewRootAt
        have hne : (st'.groups[gPos]'hgPos).sc ≠ c := by
          rw [hg_sc]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_in
          rcases hc_in with rfl | rfl | rfl <;> pm_omega
        rw [beq_false_of_ne hne, Bool.and_false]
      exact congrArg List.sum (filter_map_set_eq_cond st'.groups hgPos g'
        (isNewRootAt gid0 c) groupNonFreeSlots rfl (fun hb => by rw [hnr] at hb; cases hb))
  have hwf'' : NewMedRootsWf gid0 st'' := fun x hx hmx => by rw [hst''] at hx; exact hset_wf hwf' x hx hmx
  have hgid'' : gid0 ≤ st''.nextGroupId := by rw [hst'']; dsimp only [commitUserAllocState]; pm_omega
  unfold heapPhysUsed at hphys_tr; unfold heapSlotsUsed at hslots_tr
  rcases hcarved' with hc' | ⟨_, c15', c19', c23', hc', hbP, hbS⟩
  · refine ⟨hgid'', hwf'', hgib'', c15, c19, c23, ?_, by rw [hsum'', hmc'']; pm_omega, by rw [hsl'', hsc'']; pm_omega⟩
    unfold MedCarvedStateOk at hc' ⊢
    rw [hnf'' 15 (by simp), hnf'' 19 (by simp), hnf'' 23 (by simp), hp_eq'' 15, hp_eq'' 19, hp_eq'' 23]; exact hc'
  · refine ⟨hgid'', hwf'', hgib'', c15', c19', c23', ?_, by rw [hsum'', hmc'']; pm_omega, by rw [hsl'', hsc'']; pm_omega⟩
    unfold MedCarvedStateOk at hc' ⊢
    rw [hnf'' 15 (by simp), hnf'' 19 (by simp), hnf'' 23 (by simp), hp_eq'' 15, hp_eq'' 19, hp_eq'' 23]; exact hc'

theorem ratchetPoolPred_slotted_step (gid0 paFloor saFloor remSeeds : Nat)
    {st st'' : MallocngState} {pa pe sa se req physRem slotsRem : Nat}
    (h1 : 1 ≤ req) (hlt : req < MMAP_THRESHOLD)
    (hpc : mallocPhysCost req ≤ pa) (hsc_cost : mallocSlotsCost req ≤ sa)
    (hinv : MallocngStateInv st) (hP : RatchetPoolPred gid0 paFloor saFloor remSeeds st pa pe sa se)
    (hstep : SlottedOpenStepAt .gib2 false req (pa + pe) (sa + se) st st'' physRem slotsRem) :
    RatchetPoolPred gid0 paFloor saFloor remSeeds st''
      (pa - mallocPhysCost req) (physRem - (pa - mallocPhysCost req))
      (sa - mallocSlotsCost req) (slotsRem - (sa - mallocSlotsCost req)) := by
  obtain ⟨hgid0, hwf0, hgib0, c15, c19, c23, hc0, hp0, hs0⟩ := hP
  have hgib'' := gib2IfacePred_slotted h1 hlt hpc hgib0 hstep
  obtain ⟨hinv'', _, _, _, sc, gPos, st', hgPos, off, hsc48, hch, hpostOk, hextra, _, _, hst''⟩ := hstep
  have hgid_le : st.nextGroupId ≤ st'.nextGroupId := hextra.2.2.2.2.1
  have hgrel := hextra.2.2.2.2.2.1
  obtain ⟨hphys_std, hslots_std, _, hphys_tr, hslots_tr, htr⟩ := hextra.2.2.2.2.2.2
  obtain ⟨_, hidx, _, hsl_free, hg_sc, _⟩ := hpostOk.slot_free_props hsc48
  let g := st'.groups[gPos]'hgPos
  let g' : GroupDesc := { g with
    availMask := VerifiedLibraries.Mallocng.Pure.popLowestBit32 g.availMask
    slots := g.slots.set (ctz32Pure g.availMask) (.userAlloc st'.nextAllocId req off) }
  have hnd1 : (st'.groups.map GroupDesc.groupId).Nodup := by
    have hnd'' := inv_groupId_nodup hinv''
    rw [hst''] at hnd''; dsimp only [commitUserAllocState] at hnd''
    rwa [map_set_eq_of_eq st'.groups hgPos g' GroupDesc.groupId rfl] at hnd''
  have hnew_gid : ∀ g1 ∈ st'.groups,
      (∀ g0 ∈ st.groups, g1.groupId ≠ g0.groupId ∨ g1.mapPages ≠ g0.mapPages) → gid0 ≤ g1.groupId :=
    fun g1 hg1 hnot => by
      rcases hgrel.1 g1 hg1 with ⟨g0, hg0, e1, _, _, e4, _⟩ | ⟨hge, _⟩
      · rcases hnot g0 hg0 with h1' | h4'
        · exact absurd e1 h1'
        · exact absurd e4 h4'
      · pm_omega
  obtain ⟨hwf', hsum_le, hsl_le, hmd_p, hmd_s, _, _, hcarved'⟩ :=
    allocSlotStepTrace_ratchet_step gid0 hsc48 htr (zeroMaskNoFree_of_inv hinv) hwf0 hc0 hnd1 hnew_gid
  have hg'_len : g'.slots.length = (st'.groups[gPos]'hgPos).slots.length := by dsimp only [g', g]; rw [List.length_set]
  obtain ⟨hset_phys, hset_len, hset_wf⟩ := set_med_props gid0 st'.groups hgPos g' rfl rfl rfl hg'_len
  have hp_eq'' : ∀ c, newRootPhysAt gid0 c st'' = newRootPhysAt gid0 c st' := fun c => by
    unfold newRootPhysAt; rw [hst'']; exact hset_phys c
  have hsum'' : newMedPhysSum gid0 st'' = newMedPhysSum gid0 st' := by
    unfold newMedPhysSum; rw [hp_eq'' 15, hp_eq'' 19, hp_eq'' 23]
  have hsl'' : newMedSlots32 gid0 st'' = newMedSlots32 gid0 st' := by
    unfold newMedSlots32; rw [hst'']; dsimp only [commitUserAllocState]; rw [hset_len]
  have hmc'' : metaCredit41 st'' = metaCredit41 st' := by rw [hst'']; rfl
  have hsc'' : slotMetaCredit32 st'' = slotMetaCredit32 st' := by rw [hst'']; rfl
  have hwf'' : NewMedRootsWf gid0 st'' := fun x hx hmx => by rw [hst''] at hx; exact hset_wf hwf' x hx hmx
  have hgid'' : gid0 ≤ st''.nextGroupId := by rw [hst'']; dsimp only [commitUserAllocState]; pm_omega
  have hm_slots : mallocSlotsCost req = 32 := by unfold mallocSlotsCost; simp [hlt]
  have hm_ge131 : 131072 ≤ mallocPhysCost req := by
    unfold mallocPhysCost; simp only [hlt, ↓reduceIte, Nat.min_def]; split <;> pm_omega
  have hg'_free : groupFreeSlots g' + 1 = groupFreeSlots (st'.groups[gPos]'hgPos) := by
    unfold groupFreeSlots; exact filter_len_set_free_to_nonfree g.slots hidx hsl_free rfl
  have hfr_le : groupFreeSlots (st'.groups[gPos]'hgPos) ≤ (st'.groups[gPos]'hgPos).slots.length :=
    List.length_filter_le _ _
  have hg'_nf : groupNonFreeSlots g' ≤ groupNonFreeSlots (st'.groups[gPos]'hgPos) + 1 := by
    unfold groupNonFreeSlots; rw [hg'_len]; pm_omega
  have hcom_sc : newRootNonFreeAt gid0 sc st'' ≤ newRootNonFreeAt gid0 sc st' + 1 := by
    unfold newRootNonFreeAt; rw [hst'']; dsimp only [commitUserAllocState]
    exact Nat.le_trans (set_nonfree_step gid0 st'.groups hgPos g' sc rfl rfl rfl hg'_nf) (by split <;> pm_omega)
  have hcom_ne : ∀ c, c ≠ sc → newRootNonFreeAt gid0 c st'' = newRootNonFreeAt gid0 c st' := fun c hne => by
    unfold newRootNonFreeAt; rw [hst'']; dsimp only [commitUserAllocState]
    have hnr : isNewRootAt gid0 c (st'.groups[gPos]'hgPos) = false := by
      unfold isNewRootAt; rw [hg_sc, beq_false_of_ne (Ne.symm hne), Bool.and_false]
    exact congrArg List.sum (filter_map_set_eq_cond st'.groups hgPos g'
      (isNewRootAt gid0 c) groupNonFreeSlots rfl (fun hb => by rw [hnr] at hb; cases hb))
  by_cases hsc24 : sc ≤ 24
  · have hd6 := allocSlotMaxDepth_le_6 sc
    have hp_need : allocSlotPhysNeed sc req ≤ 118784 := by unfold allocSlotPhysNeed; simp [hsc24]; pm_omega
    have hs_need : allocSlotSlotsNeed sc ≤ 16 := by unfold allocSlotSlotsNeed; pm_omega
    have ⟨c15a, c19a, c23a, hca, hbPa, hbSa⟩ :
        ∃ c15a c19a c23a, MedCarvedStateOk gid0 st' c15a c19a c23a ∧
          512 * c15a + 1024 * c19a + 2048 * c23a ≤ 512 * c15 + 1024 * c19 + 2048 * c23 + 2048 ∧
          8 * c15a + 16 * c19a + 32 * c23a ≤ 8 * c15 + 16 * c19 + 32 * c23 + 32 := by
      rcases hcarved' with hc' | ⟨_, c15', c19', c23', hc', hbP, hbS⟩
      · exact ⟨c15, c19, c23, hc', by pm_omega, by pm_omega⟩
      · exact ⟨c15', c19', c23', hc', hbP, hbS⟩
    obtain ⟨c15b, c19b, c23b, hcb, hbPb, hbSb⟩ := medCarved_bump_at hca hp_eq'' sc hcom_sc hcom_ne
    refine ⟨hgid'', hwf'', hgib'', c15b, c19b, c23b, hcb, ?_, ?_⟩
    · rw [hsum'', hmc'']
      have h1 : paFloor + 256000 + 2212 * remSeeds + (512 * c15b + 1024 * c19b + 2048 * c23b) ≤
          pe + newMedPhysSum gid0 st + metaCredit41 st + 4096 := by
        clear hwf0 hgib0 hgib'' hinv hinv'' hpostOk htr hwf' hset_wf hwf'' hca hcb hcom_sc hcom_ne hnd1 hnew_gid
        pm_omega
      have h2 : pa + pe - allocSlotPhysNeed sc req ≤ physRem := by
        clear hwf0 hgib0 hgib'' hinv hinv'' hpostOk htr hwf' hset_wf hwf'' hca hcb hcom_sc hcom_ne hnd1 hnew_gid
        pm_omega
      clear hwf0 hgib0 hgib'' hinv hinv'' hpostOk htr hwf' hset_wf hwf'' hca hcb hcom_sc hcom_ne hnd1 hnew_gid
      pm_omega
    · rw [hsl'', hsc'']; rw [hm_slots] at hsc_cost ⊢
      clear hwf0 hgib0 hgib'' hinv hinv'' hpostOk htr hwf' hset_wf hwf'' hca hcb hcom_sc hcom_ne hnd1 hnew_gid
      pm_omega
  · have hnf_eq25 : ∀ c ∈ ([15, 19, 23] : List Nat),
        newRootNonFreeAt gid0 c st'' = newRootNonFreeAt gid0 c st' := fun c hc_in =>
      hcom_ne c (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_in; rcases hc_in with rfl | rfl | rfl <;> pm_omega)
    cases htr with
    | reuse hgrps hma hcnt =>
      obtain ⟨hpb, hmc, _⟩ := groupsSlotRel_preserves_free hgrps
      have hmc_tr : metaCredit41 st' = metaCredit41 st := by unfold metaCredit41 freeMetaSupply; pm_omega
      have hsc_tr : slotMetaCredit32 st' = slotMetaCredit32 st := by unfold slotMetaCredit32 freeMetaSupply; pm_omega
      have hhp_tr : heapPhysUsed st' = heapPhysUsed st := by unfold heapPhysUsed; rw [hma, hpb]
      have hhs_tr : heapSlotsUsed st' = heapSlotsUsed st := by unfold heapSlotsUsed mappedGroupCount; rw [hma, hmc]
      obtain ⟨hp_r, hnf_r, _, _, _⟩ := groupsSlotRel_med_eq gid0 hgrps
      have hc'' : MedCarvedStateOk gid0 st'' c15 c19 c23 := by
        unfold MedCarvedStateOk at hc0 ⊢
        rw [hnf_eq25 15 (by simp), hnf_eq25 19 (by simp), hnf_eq25 23 (by simp),
          hp_eq'' 15, hp_eq'' 19, hp_eq'' 23, hnf_r 15, hnf_r 19, hnf_r 23, hp_r 15, hp_r 19, hp_r 23]
        exact hc0
      refine ⟨hgid'', hwf'', hgib'', c15, c19, c23, hc'', by rw [hsum'', hmc'', hmc_tr]; pm_omega,
        by rw [hsl'', hsc'', hsc_tr]; rw [hm_slots] at hsc_cost ⊢; pm_omega⟩
    | @rootMmap _ _ cnt' pgLen _ _ prevGroups newG _ _ _ hmp hng hprev hgrps' hmeta _ _ hchoice =>
      let stPrev : MallocngState := { st' with groups := prevGroups }
      obtain ⟨hpb_prev, hmc_prev, _⟩ := groupsSlotRel_preserves_free (st0 := st) (st1 := stPrev) hprev
      obtain ⟨hmc_d, hsc_d, hma_le⟩ := metaSupplyStep_ratchet_drop hmeta.1
      have hpg_bds : pgLen ≤ 1048576 ∧
          pgLen ≤ Arm64.Process.pageAlignUp (Nat.max (req + 20) (32 * sizeClassStride sc + 16)) := by
        rcases hchoice with ⟨hov, rfl⟩ | ⟨_, rfl, _⟩
        · obtain ⟨k, hk5, hce⟩ := exactAllocSlotCnt_eq_medIterCnt (sc := sc)
            (inUse := (st.usageByClass.getD sc 0#64).toNat) (by pm_omega)
          rw [hce] at hov
          have hmem : cnt' ∈ [medIterCnt sc k, 2, 3, 5] := by
            rcases (isGuardedCntOverride_iff.mp hov).untyped with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ <;> simp
          obtain ⟨h1m, hle32⟩ := large_root_pgLen_fin ⟨sc, hsc48⟩ ⟨k, by pm_omega⟩ (show 25 ≤ sc by pm_omega) cnt' hmem hov
          refine ⟨h1m, Nat.le_trans hle32 ?_⟩; simp only [proc_pageAlignUp_eq, Nat.max_def]; split <;> pm_omega
        · exact ⟨by unfold MMAP_THRESHOLD at hlt; simp only [proc_pageAlignUp_eq]; pm_omega,
            by simp only [proc_pageAlignUp_eq, Nat.max_def]; split <;> pm_omega⟩
      have hneed_le := allocSlotPhysNeed_le_mallocPhysCost h1 hlt hsc48 hch.to_or
      have hcost : pgLen + 4096 + 64 ≤ mallocPhysCost req := by
        unfold allocSlotPhysNeed at hneed_le
        simp only [show ¬ sc ≤ 24 by pm_omega, ↓reduceIte, Nat.min_def] at hneed_le; split at hneed_le <;> pm_omega
      have hpb1 : (st'.groups.map GroupDesc.physBytes).sum = (st.groups.map GroupDesc.physBytes).sum + pgLen := by
        rw [hgrps', List.map_append, List.sum_append, hpb_prev]; simp [hmp.2]
      have hmc1 : mappedGroupCount st' = mappedGroupCount st + 1 := by
        unfold mappedGroupCount; rw [hgrps', List.filter_append, filter_singleton, List.length_append, hmc_prev]
        simp [decide_eq_true hmp.1]
      have hhp_b : heapPhysUsed st' ≤ heapPhysUsed st + 4096 + pgLen := by unfold heapPhysUsed; rw [hpb1]; pm_omega
      have hhs_b : heapSlotsUsed st' ≤ heapSlotsUsed st + 4 := by unfold heapSlotsUsed; rw [hmc1]; pm_omega
      obtain ⟨hp_prev, hnf_prev, _, _, _⟩ := groupsSlotRel_med_eq gid0 (st0 := st) (st1 := stPrev) hprev
      have hnr_ng : ∀ c ∈ ([15, 19, 23] : List Nat), isNewRootAt gid0 c newG = false := fun c hc_in => by
        unfold isNewRootAt
        have hne : newG.sc ≠ c := by
          rw [hng.1]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_in
          rcases hc_in with rfl | rfl | rfl <;> pm_omega
        rw [beq_false_of_ne hne, Bool.and_false]
      have hp_rm : ∀ c ∈ ([15, 19, 23] : List Nat), newRootPhysAt gid0 c st' = newRootPhysAt gid0 c st :=
        fun c hc_in => by
          have hpc' : ((prevGroups.filter (isNewRootAt gid0 c)).map GroupDesc.physBytes).sum =
              ((st.groups.filter (isNewRootAt gid0 c)).map GroupDesc.physBytes).sum := hp_prev c
          simp only [newRootPhysAt, hgrps', List.filter_append, filter_singleton, List.map_append, List.sum_append]
          rw [hpc', hnr_ng c hc_in]; simp
      have hnf_rm : ∀ c ∈ ([15, 19, 23] : List Nat), newRootNonFreeAt gid0 c st' = newRootNonFreeAt gid0 c st :=
        fun c hc_in => by
          have hnfc' : ((prevGroups.filter (isNewRootAt gid0 c)).map groupNonFreeSlots).sum =
              ((st.groups.filter (isNewRootAt gid0 c)).map groupNonFreeSlots).sum := hnf_prev c
          simp only [newRootNonFreeAt, hgrps', List.filter_append, filter_singleton, List.map_append, List.sum_append]
          rw [hnfc', hnr_ng c hc_in]; simp
      have hc'' : MedCarvedStateOk gid0 st'' c15 c19 c23 := by
        unfold MedCarvedStateOk at hc0 ⊢
        rw [hnf_eq25 15 (by simp), hnf_eq25 19 (by simp), hnf_eq25 23 (by simp),
          hp_eq'' 15, hp_eq'' 19, hp_eq'' 23, hnf_rm 15 (by simp), hnf_rm 19 (by simp), hnf_rm 23 (by simp),
          hp_rm 15 (by simp), hp_rm 19 (by simp), hp_rm 23 (by simp)]; exact hc0
      refine ⟨hgid'', hwf'', hgib'', c15, c19, c23, hc'', by rw [hsum'', hmc'']; pm_omega,
        by rw [hsl'', hsc'']; rw [hm_slots] at hsc_cost ⊢; pm_omega⟩
    | nested hsc_bounds _ _ _ _ _ _ _ _ _ _ => pm_omega

theorem ratchetPoolPred_mmap_step (gid0 paFloor saFloor remSeeds : Nat)
    {st st' : MallocngState} {newG : GroupDesc} {pa pe sa se req physRem slotsRem : Nat}
    (hge : MMAP_THRESHOLD ≤ req) (hpc : mallocPhysCost req ≤ pa) (hsc_cost : mallocSlotsCost req ≤ sa)
    (_hinv : MallocngStateInv st) (hP : RatchetPoolPred gid0 paFloor saFloor remSeeds st pa pe sa se)
    (hstep : Mmap63OpenStepAt .gib2 false req (pa + pe) (sa + se) st st' newG physRem slotsRem) :
    RatchetPoolPred gid0 paFloor saFloor remSeeds st'
      (pa - mallocPhysCost req) (physRem - (pa - mallocPhysCost req))
      (sa - mallocSlotsCost req) (slotsRem - (sa - mallocSlotsCost req)) := by
  obtain ⟨hgid0, hwf0, hgib0, c15, c19, c23, hc0, hp0, hs0⟩ := hP
  have hgib' := gib2IfacePred_mmap hge hpc hgib0 hstep
  obtain ⟨_, _, _, _, hngid, _, hsc63, _, _, _, _, hgrps', _, _, hout⟩ := hstep
  have hm_phys : mallocPhysCost req = Arm64.pageAlignUp (req + 20) + 16384 := by
    unfold mallocPhysCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]; rfl
  have hm_slots : mallocSlotsCost req = 12 := by unfold mallocSlotsCost; simp [Nat.not_lt.mpr hge]
  have hnm : isNewMedRoot gid0 newG = false := by unfold isNewMedRoot isMedSc; rw [hsc63]; unfold MMAP_SC; simp
  have hnr : ∀ c ∈ ([15, 19, 23] : List Nat), isNewRootAt gid0 c newG = false := fun c hc_in => by
    unfold isNewRootAt
    have hne : newG.sc ≠ c := by
      rw [hsc63]; unfold MMAP_SC; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_in
      rcases hc_in with rfl | rfl | rfl <;> pm_omega
    rw [beq_false_of_ne hne, Bool.and_false]
  have hp_eq : ∀ c ∈ ([15, 19, 23] : List Nat), newRootPhysAt gid0 c st' = newRootPhysAt gid0 c st :=
    fun c hc_in => by simp only [newRootPhysAt, hgrps', List.filter_append, filter_singleton, hnr c hc_in,
      Bool.false_eq_true, ↓reduceIte, List.append_nil]
  have hnf_eq : ∀ c ∈ ([15, 19, 23] : List Nat), newRootNonFreeAt gid0 c st' = newRootNonFreeAt gid0 c st :=
    fun c hc_in => by simp only [newRootNonFreeAt, hgrps', List.filter_append, filter_singleton, hnr c hc_in,
      Bool.false_eq_true, ↓reduceIte, List.append_nil]
  have hwf' : NewMedRootsWf gid0 st' := fun g hg hm => by
    rw [hgrps', List.mem_append] at hg
    rcases hg with h0 | hn1; · exact hwf0 g h0 hm
    · simp only [List.mem_singleton] at hn1; subst g; rw [hnm] at hm; cases hm
  have hsum_eq : newMedPhysSum gid0 st' = newMedPhysSum gid0 st := by
    unfold newMedPhysSum; rw [hp_eq 15 (by simp), hp_eq 19 (by simp), hp_eq 23 (by simp)]
  have hsl_eq : newMedSlots32 gid0 st' = newMedSlots32 gid0 st := by
    simp only [newMedSlots32, hgrps', List.filter_append, filter_singleton, hnm, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  have hc' : MedCarvedStateOk gid0 st' c15 c19 c23 := by
    unfold MedCarvedStateOk at hc0 ⊢
    rw [hnf_eq 15 (by simp), hnf_eq 19 (by simp), hnf_eq 23 (by simp),
      hp_eq 15 (by simp), hp_eq 19 (by simp), hp_eq 23 (by simp)]; exact hc0
  refine ⟨by pm_omega, hwf', hgib', c15, c19, c23, hc', ?_, ?_⟩
  · rw [hsum_eq]; rw [hm_phys] at hpc ⊢
    rcases hout with ⟨hp_rem, _, hma, hf, ha⟩ | ⟨_, hf0, ha0, _, hf', ha', _, _, hp_rem, _⟩
    · have hmc : metaCredit41 st ≤ metaCredit41 st' + 41 := by
        unfold metaCredit41 freeMetaSupply; clear hwf0 hgib0 hgib' _hinv hwf' hc0 hc' hnr hp_eq hnf_eq hsum_eq hsl_eq; pm_omega
      clear hwf0 hgib0 hgib' _hinv hwf' hc0 hc' hnr hp_eq hnf_eq hsum_eq hsl_eq; pm_omega
    · have hmc : metaCredit41 st ≤ metaCredit41 st' := by
        unfold metaCredit41 freeMetaSupply; rw [hf0, ha0, hf', ha']; simp only [List.length_nil]
        clear hwf0 hgib0 hgib' _hinv hwf' hc0 hc' hnr hp_eq hnf_eq hsum_eq hsl_eq; pm_omega
      clear hwf0 hgib0 hgib' _hinv hwf' hc0 hc' hnr hp_eq hnf_eq hsum_eq hsl_eq; pm_omega
  · rw [hsl_eq]; rw [hm_slots] at hsc_cost ⊢
    rcases hout with ⟨_, hs_rem, hma, hf, ha⟩ | ⟨_, hf0, ha0, _, hf', ha', _, _, _, hs_rem⟩
    · have hsc : slotMetaCredit32 st ≤ slotMetaCredit32 st' + 1 := by
        unfold slotMetaCredit32 freeMetaSupply; clear hwf0 hgib0 hgib' _hinv hwf' hc0 hc' hnr hp_eq hnf_eq hsum_eq hsl_eq; pm_omega
      clear hwf0 hgib0 hgib' _hinv hwf' hc0 hc' hnr hp_eq hnf_eq hsum_eq hsl_eq; pm_omega
    · have hsc : slotMetaCredit32 st ≤ slotMetaCredit32 st' := by
        unfold slotMetaCredit32 freeMetaSupply; rw [hf0, ha0, hf', ha']; simp only [List.length_nil]
        clear hwf0 hgib0 hgib' _hinv hwf' hc0 hc' hnr hp_eq hnf_eq hsum_eq hsl_eq; pm_omega
      clear hwf0 hgib0 hgib' _hinv hwf' hc0 hc' hnr hp_eq hnf_eq hsum_eq hsl_eq; pm_omega

/-! ## 3. `FreeBlockOpenPost`, `ReallocInplaceStepAt`, `ReallocMremapStepAt`, & `Gib2PoolPredLaws` -/

private theorem filter_rootAt_sum_eq (gid0 c : Nat) (fn : GroupDesc → Nat) (gs : List GroupDesc) :
    ((gs.filter (isNewRootAt gid0 c)).map fn).sum =
      ((gs.filter (fun g => decide (0 < g.mapPages))).map
        (fun g => if decide (gid0 ≤ g.groupId) && (g.sc == c) then fn g else 0)).sum := by
  have heq : gs.filter (isNewRootAt gid0 c) =
      gs.filter (fun g => decide (0 < g.mapPages) && (decide (gid0 ≤ g.groupId) && (g.sc == c))) :=
    List.filter_congr fun g _ => by unfold isNewRootAt; exact Bool.and_assoc _ _ _
  rw [heq]; exact filter_mapped_sum_eq _ fn gs

private theorem filter_medRoot_len_eq (gid0 : Nat) (gs : List GroupDesc) :
    (gs.filter (isNewMedRoot gid0)).length =
      ((gs.filter (fun g => decide (0 < g.mapPages))).map
        (fun g => if decide (gid0 ≤ g.groupId) && isMedSc g.sc then 1 else 0)).sum := by
  have heq : gs.filter (isNewMedRoot gid0) =
      gs.filter (fun g => decide (0 < g.mapPages) && (decide (gid0 ≤ g.groupId) && isMedSc g.sc)) :=
    List.filter_congr fun g _ => by unfold isNewMedRoot; exact Bool.and_assoc _ _ _
  rw [heq]; exact filter_mapped_len_eq _ gs

theorem ratchetPoolPred_free_step (gid0 paFloor saFloor remSeeds : Nat)
    {st st2 : MallocngState} {pa pe sa se gPos idx allocId req off unmapPages : Nat}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hinv : MallocngStateInv st) (hP : RatchetPoolPred gid0 paFloor saFloor remSeeds st pa pe sa se)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hpost : FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages) :
    RatchetPoolPred gid0 paFloor saFloor remSeeds st2 (pa + freePhysRefund req)
      (pe + (unmapPages * 4096 - freePhysRefund req)) sa (se + (if 0 < unmapPages then 2 else 0)) := by
  obtain ⟨hgid0, hwf0, hgib0, c15, c19, c23, hc0, hp0, hs0⟩ := hP
  have hgib2 := gib2IfacePred_free hgib0 hpost
  have hmatch := PoolPotentialCore.freeBlockOpenPost_group_match hgPos hidx hinv hpost
  obtain ⟨hdiff_pos, hdiff_zero⟩ := freeBlockOpenPost_mapped_diff hgPos hidx hinv hpost
  have hwf2 : NewMedRootsWf gid0 st2 := fun g' hg' hm' => by
    obtain ⟨g, hg, hid, hsc, hmp, _, hlen, _⟩ := hmatch g' hg'
    have hm0 : isNewMedRoot gid0 g = true := by unfold isNewMedRoot at hm' ⊢; rwa [← hid, ← hsc, ← hmp]
    have hw := hwf0 g hg hm0; unfold GroupDesc.physBytes at hw ⊢; rw [hmp, hsc, hlen]; exact hw
  have hmeta_le : metaCredit41 st ≤ metaCredit41 st2 ∧ slotMetaCredit32 st ≤ slotMetaCredit32 st2 := by
    have hms := freeBlockOpenPost_freeMetaSupply_le hgPos hidx hinv hpost
    unfold metaCredit41 slotMetaCredit32; exact ⟨by pm_omega, by pm_omega⟩
  have hgid2 : gid0 ≤ st2.nextGroupId := by rw [hpost.meta_next.2]; exact hgid0
  by_cases hunmap : 0 < unmapPages
  · obtain ⟨g_u, _, _, hunm_pb, hgu_63, heq_map, _, hge_map⟩ := hdiff_pos hunmap
    have hnf_le_all : ∀ c, newRootNonFreeAt gid0 c st2 ≤ newRootNonFreeAt gid0 c st := fun c => by
      unfold newRootNonFreeAt; rw [filter_rootAt_sum_eq, filter_rootAt_sum_eq]
      have hge := hge_map (fun g => if decide (gid0 ≤ g.groupId) && (g.sc == c) then groupNonFreeSlots g else 0)
        fun x y hid hsc _ hlen hfr => by
          rw [hid, hsc]; have : groupNonFreeSlots x ≤ groupNonFreeSlots y := by unfold groupNonFreeSlots; rw [hlen]; pm_omega
          split <;> pm_omega
      pm_omega
    have hp_rem_eq : ∀ c, newRootPhysAt gid0 c st = newRootPhysAt gid0 c st2 +
        (if decide (gid0 ≤ g_u.groupId) && (g_u.sc == c) then g_u.physBytes else 0) := fun c => by
      unfold newRootPhysAt; rw [filter_rootAt_sum_eq, filter_rootAt_sum_eq]
      exact heq_map (fun g => if decide (gid0 ≤ g.groupId) && (g.sc == c) then g.physBytes else 0)
        fun x y hid hsc hmp => by unfold GroupDesc.physBytes; rw [hid, hsc, hmp]
    have hsl_rem_eq : newMedSlots32 gid0 st = newMedSlots32 gid0 st2 +
        64 * (if decide (gid0 ≤ g_u.groupId) && isMedSc g_u.sc then 1 else 0) := by
      unfold newMedSlots32; rw [filter_medRoot_len_eq, filter_medRoot_len_eq]
      have h := heq_map (fun g => if decide (gid0 ≤ g.groupId) && isMedSc g.sc then 1 else 0)
        fun x y hid hsc _ => by rw [hid, hsc]
      pm_omega
    have hc2 : MedCarvedStateOk gid0 st2 c15 c19 c23 := by
      obtain ⟨hn15, hp15, hn19, hp19, hn23, hp23⟩ := hc0
      have l15 := hnf_le_all 15; have l19 := hnf_le_all 19; have l23 := hnf_le_all 23
      have r15 := hp_rem_eq 15; have r19 := hp_rem_eq 19; have r23 := hp_rem_eq 23
      exact ⟨by pm_omega, by pm_omega, by pm_omega, by pm_omega, by pm_omega, by pm_omega⟩
    refine ⟨hgid2, hwf2, hgib2, c15, c19, c23, hc2, ?_, ?_⟩
    · have href_le := hpost.mmap_and_refund.2
      have hg0_wf := (mallocngStateInv_group_props hinv).1 (st.groups[gPos]'hgPos) (List.getElem_mem hgPos)
      rcases hg0_wf.2.2.2.2.2.2.2.2.1 with hg0_48 | hg0_63
      · have hsl_wf0 := hg0_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
        dsimp only at hsl_wf0; rw [hsl] at hsl_wf0
        have hreq_lt : req < MMAP_THRESHOLD := Classical.byContradiction fun hge => by
          have := hsl_wf0.2.2.2.2.1 (Nat.not_lt.mp hge); unfold MMAP_SC at this; pm_omega
        have href0 : freePhysRefund req = 0 := by unfold freePhysRefund; simp [hreq_lt]
        have hsum_drop : newMedPhysSum gid0 st ≤ newMedPhysSum gid0 st2 + unmapPages * 4096 := by
          unfold newMedPhysSum; rw [hp_rem_eq 15, hp_rem_eq 19, hp_rem_eq 23, hunm_pb]
          cases decide (gid0 ≤ g_u.groupId)
          · simp
          · simp only [Bool.true_and]
            by_cases h15 : g_u.sc = 15
            · rw [h15]; simp; pm_omega
            · by_cases h19 : g_u.sc = 19
              · rw [h19]; simp; pm_omega
              · by_cases h23 : g_u.sc = 23
                · rw [h23]; simp; pm_omega
                · simp [beq_false_of_ne h15, beq_false_of_ne h19, beq_false_of_ne h23]
        rw [href0]; pm_omega
      · have hgu_sc63 : g_u.sc = MMAP_SC := by rw [hgu_63 hg0_63, hg0_63]
        have hsum_eq : newMedPhysSum gid0 st = newMedPhysSum gid0 st2 := by
          unfold newMedPhysSum; rw [hp_rem_eq 15, hp_rem_eq 19, hp_rem_eq 23, hgu_sc63]; unfold MMAP_SC; simp
        pm_omega
    · simp only [hunmap, ↓reduceIte]
      have hsl_drop : newMedSlots32 gid0 st ≤ newMedSlots32 gid0 st2 + 64 := by rw [hsl_rem_eq]; split <;> pm_omega
      pm_omega
  · have hun0 : unmapPages = 0 := by pm_omega
    subst hun0
    have href0 : freePhysRefund req = 0 := by have := hpost.mmap_and_refund.2; pm_omega
    obtain ⟨heq_map, _, hge_map⟩ := hdiff_zero rfl
    have hnf_le_all : ∀ c, newRootNonFreeAt gid0 c st2 ≤ newRootNonFreeAt gid0 c st := fun c => by
      unfold newRootNonFreeAt; rw [filter_rootAt_sum_eq, filter_rootAt_sum_eq]
      exact hge_map (fun g => if decide (gid0 ≤ g.groupId) && (g.sc == c) then groupNonFreeSlots g else 0)
        fun x y hid hsc _ hlen hfr => by
          rw [hid, hsc]; have : groupNonFreeSlots x ≤ groupNonFreeSlots y := by unfold groupNonFreeSlots; rw [hlen]; pm_omega
          split <;> pm_omega
    have hp_eq_all : ∀ c, newRootPhysAt gid0 c st = newRootPhysAt gid0 c st2 := fun c => by
      unfold newRootPhysAt; rw [filter_rootAt_sum_eq, filter_rootAt_sum_eq]
      exact heq_map (fun g => if decide (gid0 ≤ g.groupId) && (g.sc == c) then g.physBytes else 0)
        fun x y hid hsc hmp => by unfold GroupDesc.physBytes; rw [hid, hsc, hmp]
    have hsl_eq : newMedSlots32 gid0 st = newMedSlots32 gid0 st2 := by
      unfold newMedSlots32; rw [filter_medRoot_len_eq, filter_medRoot_len_eq]
      exact congrArg (64 * ·) (heq_map (fun g => if decide (gid0 ≤ g.groupId) && isMedSc g.sc then 1 else 0)
        fun x y hid hsc _ => by rw [hid, hsc])
    have hc2 : MedCarvedStateOk gid0 st2 c15 c19 c23 := by
      obtain ⟨hn15, hp15, hn19, hp19, hn23, hp23⟩ := hc0
      have l15 := hnf_le_all 15; have l19 := hnf_le_all 19; have l23 := hnf_le_all 23
      unfold MedCarvedStateOk; rw [← hp_eq_all 15, ← hp_eq_all 19, ← hp_eq_all 23]
      exact ⟨by pm_omega, hp15, by pm_omega, hp19, by pm_omega, hp23⟩
    have hsum_eq : newMedPhysSum gid0 st = newMedPhysSum gid0 st2 := by
      unfold newMedPhysSum; rw [hp_eq_all 15, hp_eq_all 19, hp_eq_all 23]
    rw [href0] at hgib2 ⊢
    simp only [Nat.lt_irrefl, ↓reduceIte, Nat.add_zero, Nat.zero_mul, Nat.sub_zero] at hgib2 ⊢
    exact ⟨hgid2, hwf2, hgib2, c15, c19, c23, hc2, by pm_omega, by pm_omega⟩

theorem ratchetPoolPred_inplace_step (gid0 paFloor saFloor remSeeds oldReq pa sa : Nat) :
    ReallocInplaceStepAt .gib2 (RatchetPoolPred gid0 paFloor saFloor remSeeds)
      (RatchetPoolPred gid0 paFloor saFloor remSeeds) oldReq pa sa := by
  intro st pe se allocId newReq gPos idx off hgPos hidx hinv hcap ⟨hgid0, hwf0, hgib0, c15, c19, c23, hc0, hp0, hs0⟩ hsl h1 h2 h3 h4 h5 h6
  have hgib' := gib2IfacePred_inplace oldReq pa sa st pe se allocId newReq gPos idx off hgPos hidx hinv hcap hgib0 hsl h1 h2 h3 h4 h5 h6
  let st' := inPlaceResizeState st gPos idx allocId newReq off
  let g' : GroupDesc := { (st.groups[gPos]'hgPos) with slots := (st.groups[gPos]'hgPos).slots.set idx (.userAlloc allocId newReq off) }
  have hst'_grps : st'.groups = st.groups.set gPos g' := by dsimp only [st']; unfold inPlaceResizeState; rw [List.getElem?_eq_getElem hgPos]
  have hg'_len : g'.slots.length = (st.groups[gPos]'hgPos).slots.length := by dsimp only [g']; rw [List.length_set]
  obtain ⟨hset_phys, hset_len, hset_wf⟩ := set_med_props gid0 st.groups hgPos g' rfl rfl rfl hg'_len
  have hg'_nf : groupNonFreeSlots g' = groupNonFreeSlots (st.groups[gPos]'hgPos) := by
    unfold groupNonFreeSlots groupFreeSlots; dsimp only [g']
    rw [List.length_set, filter_set_false_eq isFreeSlot (st.groups[gPos]'hgPos).slots hidx (by rw [hsl]; rfl) rfl]
  have hnf_eq : ∀ c, newRootNonFreeAt gid0 c st' = newRootNonFreeAt gid0 c st := fun c => by
    unfold newRootNonFreeAt; rw [hst'_grps]
    exact congrArg List.sum (filter_map_set_eq_cond st.groups hgPos g' (isNewRootAt gid0 c) groupNonFreeSlots rfl (fun _ => hg'_nf))
  have hp_eq : ∀ c, newRootPhysAt gid0 c st' = newRootPhysAt gid0 c st := fun c => by
    unfold newRootPhysAt; rw [hst'_grps]; exact hset_phys c
  have hsum_eq : newMedPhysSum gid0 st' = newMedPhysSum gid0 st := by unfold newMedPhysSum; rw [hp_eq 15, hp_eq 19, hp_eq 23]
  have hsl_eq : newMedSlots32 gid0 st' = newMedSlots32 gid0 st := by unfold newMedSlots32; rw [hst'_grps, hset_len]
  have hmc_eq : metaCredit41 st' = metaCredit41 st := by dsimp only [st']; unfold inPlaceResizeState; rw [List.getElem?_eq_getElem hgPos]; rfl
  have hsc_eq : slotMetaCredit32 st' = slotMetaCredit32 st := by dsimp only [st']; unfold inPlaceResizeState; rw [List.getElem?_eq_getElem hgPos]; rfl
  have hgid' : gid0 ≤ st'.nextGroupId := by dsimp only [st']; unfold inPlaceResizeState; rw [List.getElem?_eq_getElem hgPos]; exact hgid0
  have hwf' : NewMedRootsWf gid0 st' := fun x hx hm => by rw [hst'_grps] at hx; exact hset_wf hwf0 x hx hm
  have hc' : MedCarvedStateOk gid0 st' c15 c19 c23 := by
    unfold MedCarvedStateOk at hc0 ⊢; rw [hnf_eq 15, hnf_eq 19, hnf_eq 23, hp_eq 15, hp_eq 19, hp_eq 23]; exact hc0
  refine ⟨hgid', hwf', hgib', c15, c19, c23, hc', ?_, ?_⟩
  · change _ ≤ _ + newMedPhysSum gid0 st' + metaCredit41 st'; rw [hsum_eq, hmc_eq]; pm_omega
  · change _ ≤ _ + newMedSlots32 gid0 st' + slotMetaCredit32 st'; rw [hsl_eq, hsc_eq]; pm_omega

theorem ratchetPoolPred_mremap_step (gid0 paFloor saFloor remSeeds oldReq pa sa : Nat) :
    ReallocMremapStepAt .gib2 (RatchetPoolPred gid0 paFloor saFloor remSeeds)
      (RatchetPoolPred gid0 paFloor saFloor remSeeds) oldReq pa sa := by
  intro st pe se allocId newReq gPos off hgPos h0 newBase newPages hinv hcap ⟨hgid0, hwf0, hgib0, c15, c19, c23, hc0, hp0, hs0⟩ h1 hsc63 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have hgib' := gib2IfacePred_mremap oldReq pa sa st pe se allocId newReq gPos off hgPos h0 newBase newPages hinv hcap hgib0 h1 hsc63 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  let st' := mremapResizeState st gPos newBase newPages allocId newReq off
  let g' := mremapResizeGroup (st.groups[gPos]'hgPos) newBase newPages allocId newReq off
  have hst'_grps : st'.groups = st.groups.set gPos g' := by dsimp only [st']; unfold mremapResizeState; rw [List.getElem?_eq_getElem hgPos]
  have hnm0 : isNewMedRoot gid0 (st.groups[gPos]'hgPos) = false := by unfold isNewMedRoot isMedSc; rw [hsc63]; unfold MMAP_SC; simp
  have hnm' : isNewMedRoot gid0 g' = false := by have : g'.sc = (st.groups[gPos]'hgPos).sc := rfl; unfold isNewMedRoot isMedSc; rw [this, hsc63]; unfold MMAP_SC; simp
  have hnr0 : ∀ c ∈ ([15, 19, 23] : List Nat), isNewRootAt gid0 c (st.groups[gPos]'hgPos) = false := fun c hc_in => by
    unfold isNewRootAt; rw [hsc63]; unfold MMAP_SC; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_in
    rcases hc_in with rfl | rfl | rfl <;> simp
  have hnr' : ∀ c ∈ ([15, 19, 23] : List Nat), isNewRootAt gid0 c g' = false := fun c hc_in => by
    have : g'.sc = (st.groups[gPos]'hgPos).sc := rfl; unfold isNewRootAt; rw [this, hsc63]; unfold MMAP_SC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_in; rcases hc_in with rfl | rfl | rfl <;> simp
  have hp_eq : ∀ c ∈ ([15, 19, 23] : List Nat), newRootPhysAt gid0 c st' = newRootPhysAt gid0 c st := fun c hc_in => by
    unfold newRootPhysAt; rw [hst'_grps]
    exact congrArg List.sum (filter_map_set_eq_cond st.groups hgPos g' (isNewRootAt gid0 c) GroupDesc.physBytes
      (by rw [hnr' c hc_in, hnr0 c hc_in]) (fun hb => by rw [hnr0 c hc_in] at hb; cases hb))
  have hnf_eq : ∀ c ∈ ([15, 19, 23] : List Nat), newRootNonFreeAt gid0 c st' = newRootNonFreeAt gid0 c st := fun c hc_in => by
    unfold newRootNonFreeAt; rw [hst'_grps]
    exact congrArg List.sum (filter_map_set_eq_cond st.groups hgPos g' (isNewRootAt gid0 c) groupNonFreeSlots
      (by rw [hnr' c hc_in, hnr0 c hc_in]) (fun hb => by rw [hnr0 c hc_in] at hb; cases hb))
  have hsl_eq : newMedSlots32 gid0 st' = newMedSlots32 gid0 st := by
    unfold newMedSlots32; rw [hst'_grps]
    have hm := congrArg List.length (filter_map_set_eq_cond st.groups hgPos g' (isNewMedRoot gid0) (fun _ => ()) (by rw [hnm', hnm0]) (fun _ => rfl))
    simp only [List.length_map] at hm; rw [hm]
  have hsum_eq : newMedPhysSum gid0 st' = newMedPhysSum gid0 st := by unfold newMedPhysSum; rw [hp_eq 15 (by simp), hp_eq 19 (by simp), hp_eq 23 (by simp)]
  have hmc_eq : metaCredit41 st' = metaCredit41 st := by dsimp only [st']; unfold mremapResizeState; rw [List.getElem?_eq_getElem hgPos]; rfl
  have hsc_eq : slotMetaCredit32 st' = slotMetaCredit32 st := by dsimp only [st']; unfold mremapResizeState; rw [List.getElem?_eq_getElem hgPos]; rfl
  have hgid' : gid0 ≤ st'.nextGroupId := by dsimp only [st']; unfold mremapResizeState; rw [List.getElem?_eq_getElem hgPos]; exact hgid0
  have hwf' : NewMedRootsWf gid0 st' := fun x hx hm => by
    rw [hst'_grps] at hx; rcases List.mem_or_eq_of_mem_set hx with hin | heq
    · exact hwf0 x hin hm
    · subst x; rw [hnm'] at hm; cases hm
  have hc' : MedCarvedStateOk gid0 st' c15 c19 c23 := by
    unfold MedCarvedStateOk at hc0 ⊢
    rw [hnf_eq 15 (by simp), hnf_eq 19 (by simp), hnf_eq 23 (by simp),
      hp_eq 15 (by simp), hp_eq 19 (by simp), hp_eq 23 (by simp)]; exact hc0
  refine ⟨hgid', hwf', hgib', c15, c19, c23, hc', ?_, ?_⟩
  · change _ ≤ pe + newMedPhysSum gid0 st' + metaCredit41 st'; rw [hsum_eq, hmc_eq]; exact hp0
  · change _ ≤ 32 * se + newMedSlots32 gid0 st' + slotMetaCredit32 st'; rw [hsl_eq, hsc_eq]; exact hs0

theorem ratchetPoolPred_laws (gid0 paFloor saFloor remSeeds : Nat) :
    Gib2PoolPredLaws (RatchetPoolPred gid0 paFloor saFloor remSeeds) where
  shiftMono := ratchetPoolPred_shiftMono gid0 paFloor saFloor remSeeds
  slot_bound := fun _ _ hP => ratchetPoolPred_slot_bound hP
  slotted_step := fun h1 hlt hpc hsc hinv _ hP hstep =>
    ratchetPoolPred_slotted_step gid0 paFloor saFloor remSeeds h1 hlt hpc hsc hinv hP hstep
  mmap_step := fun hge _ hpc hsc hinv _ hP hstep =>
    ratchetPoolPred_mmap_step gid0 paFloor saFloor remSeeds hge hpc hsc hinv hP hstep
  free_step := fun hgPos hidx hinv _ hP hsl hpost =>
    ratchetPoolPred_free_step gid0 paFloor saFloor remSeeds hgPos hidx hinv hP hsl hpost
  inplace_step := ratchetPoolPred_inplace_step gid0 paFloor saFloor remSeeds
  mremap_step := ratchetPoolPred_mremap_step gid0 paFloor saFloor remSeeds

/-! ## 4. Shared Spatial `malloc` / `__rust_alloc` Small-64 Step on `RatchetPoolPred` -/

private theorem ratchet_rebudget_in_p {pf pa k r m pe x : Nat} (h : pf + k + r + m ≤ pe + x) :
    pf + pa + k + r + m ≤ pa + pe + x := by pm_omega
private theorem ratchet_rebudget_in_s {sf sa k r1 r2 m se x : Nat}
    (h : 32 * (sf + k) + r1 + r2 + m ≤ 32 * se + x) :
    32 * (sf + sa + k) + r1 + r2 + m ≤ 32 * (sa + se) + x := by pm_omega
private theorem ratchet_rebudget_out_p {pf pa k r m pe x : Nat} (h : pf + pa + k + r + m ≤ pe + x) (hpe : pa ≤ pe) :
    pf + k + r + m ≤ (pe - pa) + x := by pm_omega
private theorem ratchet_rebudget_out_s {sf sa k r1 r2 m se x : Nat}
    (h : 32 * (sf + sa + k) + r1 + r2 + m ≤ 32 * se + x) (hse : sa ≤ se) :
    32 * (sf + k) + r1 + r2 + m ≤ 32 * (se - sa) + x := by pm_omega

theorem malloc_ratchet_seed32_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (gid0 paFloor saFloor remSeeds pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocOpenPoolStepSpecAt .gib2 (fun req => 1 ≤ req ∧ req ≤ 64)
        (MallocngHeapPAt .gib2 (RatchetPoolPred gid0 paFloor saFloor (remSeeds + 1)) γ pl pa sa)
        (MallocngHeapPAt .gib2 (RatchetPoolPred gid0 paFloor saFloor remSeeds) γ pl pa sa)
        (MallocngBlock γ) 4880) := by
  let deps := MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps
  have hm' : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte := hm
  have hzero := malloc_open_pool_step_sym_ok_at (vg := .gib2)
    (P := RatchetPoolPred gid0 (paFloor + pa) (saFloor + sa) (remSeeds + 1))
    (Q := RatchetPoolPred gid0 (paFloor + pa) (saFloor + sa) remSeeds)
    (reqCond := fun req => 1 ≤ req ∧ req ≤ 64) (γ := γ) hplM deps hm'
    (fun st pe se r _ _ ⟨hr1, hr64⟩ _ hP => by
      obtain ⟨hpe, hse⟩ := ratchetPoolPred_pe_se_floor hP
      obtain ⟨hmp, hms⟩ := mallocPhys_le_of_le_64_fin ⟨r, by pm_omega⟩ hr1
      dsimp only at hmp hms; exact ⟨by pm_omega, by pm_omega⟩)
    (fun st st'' pe se r physRem slotsRem _ _ ⟨hr1, hr64⟩ hinv _ hP hstep =>
      ratchetPoolPred_seed32_open gid0 (paFloor + pa) (saFloor + sa) remSeeds hr1 hr64 hinv hP hstep)
    (fun _ _ _ _ _ r _ _ hge _ ⟨_, hr64⟩ _ _ _ _ => by unfold MMAP_THRESHOLD at hge; pm_omega)
    (hmeta_guard := fun _ _ _ _ _ _ _ _ _ _ => trivial)
    (hva_guard := by intros; trivial)
  refine AbiCallOk.conseq
    (spec := mallocOpenPoolStepSpecAt .gib2 (fun req => 1 ≤ req ∧ req ≤ 64)
      (MallocngHeapPAt .gib2 (RatchetPoolPred gid0 (paFloor + pa) (saFloor + sa) (remSeeds + 1)) γ pl 0 0)
      (MallocngHeapPAt .gib2 (RatchetPoolPred gid0 (paFloor + pa) (saFloor + sa) remSeeds) γ pl 0 0)
      (MallocngBlock γ) 4880)
    (Nat.le_refl 4880) (fun _ => ?_) (fun _ _ => ?_) hzero
  · dsimp only [mallocOpenPoolStepSpecAt]
    refine sepConj_mono_right _ (mallocngHeapP_rebudget fun st pe1 se1 _ ⟨hgid, hwf, hgib, c15, c19, c23, hc, hp, hs⟩ => ?_)
    have hg' : Gib2IfacePred st 0 (pa + pe1) 0 (sa + se1) := by dsimp only [Gib2IfacePred] at hgib ⊢; pm_omega
    exact ⟨pa + pe1, sa + se1, by pm_omega, by pm_omega, hgid, hwf, hg', c15, c19, c23, hc,
      by rw [Nat.add_assoc (pa + pe1)]; exact ratchet_rebudget_in_p (by rw [← Nat.add_assoc pe1]; exact hp),
      by rw [Nat.add_assoc (32 * (sa + se1))]; exact ratchet_rebudget_in_s (by rw [← Nat.add_assoc (32 * se1)]; exact hs)⟩
  · dsimp only [mallocOpenPoolStepSpecAt]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (mallocngHeapP_rebudget fun st pe2 se2 _ hP => ?_)))
    obtain ⟨hpe, hse⟩ := ratchetPoolPred_pe_se_floor hP
    obtain ⟨hgid, hwf, hgib, c15, c19, c23, hc, hp, hs⟩ := hP
    have hg' : Gib2IfacePred st pa (pe2 - pa) sa (se2 - sa) := by dsimp only [Gib2IfacePred] at hgib ⊢; pm_omega
    exact ⟨pe2 - pa, se2 - sa, by pm_omega, by pm_omega, hgid, hwf, hg', c15, c19, c23, hc,
      by rw [Nat.add_assoc (pe2 - pa)]; exact ratchet_rebudget_out_p (by rw [← Nat.add_assoc pe2]; exact hp) (by pm_omega),
      by rw [Nat.add_assoc (32 * (se2 - sa))]; exact ratchet_rebudget_out_s (by rw [← Nat.add_assoc (32 * se2)]; exact hs) (by pm_omega)⟩

end LibsignalBinary.Proofs.Common.PoolPotentialCoreRatchet
