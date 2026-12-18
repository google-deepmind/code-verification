/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import Lean
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Common.PoolPotentialCore -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4a -- proof-setup: allow-public-import

/-!
# Pure `DeserPoolPred` Conservation Across `malloc`, `free`, & `realloc` (`Protocol.PoolAlloc4b1`)

Part of [LibsignalBinary](../../../README.md).

Consolidates `DeserPoolPred` and its `0-sorry` pure conservation across `AllocSlotStepTrace`,
initialization, `SlottedOpenStepAt`, `Mmap63OpenStepAt`, `FreeBlockOpenPost`, `inPlaceResizeState`,
and `mremapResizeState`, delegating generic list/nodup/free/slot-child primitives to
`Common.PoolPotentialCore`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc4b1

open AtomSep (VaGranularity)
open VerifiedLibraries.Mallocng (HeapStatePred Gib2IfacePred SlottedOpenStepAt Mmap63OpenStepAt
  FreeBlockOpenPost freePhysRefund_le_unmap mallocngStateInv_group_props inv_groupId_nodup
  nodup_groupId_filter)
open VerifiedLibraries.Mallocng.Pure (SlotStatus GroupDesc MallocngState MallocngStateInv
  MMAP_THRESHOLD MMAP_SC sizeClassStride ctz32Pure popLowestBit32 exactAllocSlotCnt sizeToClass
  allocSlotMaxDepth allocSlotMaxDepth_rec allocSlotMaxDepth_le_6
  freePhysRefund mallocPhysCost reallocPhysCost reallocSlotsCost mmapAllocPageBytes
  heapPhysUsed mappedGroupCount heapSlotsUsed mmap63PhysUsed
  GroupsSlotRel MetaSupplyStep AllocSlotStepTrace
  commitUserAllocState inPlaceResizeState mremapResizeState mremapResizeGroup)
open LibsignalBinary.Proofs.Common.PoolPotentialCore (freeMetaSupply groupFreeSlots classFreeSlots
  ZeroMaskNoFree zeroMaskNoFree_of_inv zeroMaskNoFree_of_groupsSlotRel groupsSlotRel_filter_eq
  slot_len_partition replicate_free_user_nested_zero groupFreeSlots_zero_of_classFreeSlots_zero
  no_nested_zero filter_singleton map_set_eq_of_eq filter_map_set_eq_cond set_filter_sum_eq
  set_filter_len_eq map_sum_set_eq filter_map_set_bump1 filter_len_set_free_to_user
  filter_len_set_free_to_nested sum_le_of_pt range_sum_inc_at mem_eq_of_gid
  nodup_length_le_of_gid_sub nodup_sub_sum_le inv_to_slotChildSound nestedSlots_le_children
  allocSlotStepTrace_gid_sub proc_pageAlignUp_eq freeBlockOpenPost_group_match
  gib2IfacePred_slot_bound gib2IfacePred_free)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4a (maxClassRootPgLen isMedParentSc medSlotWeight
  minNestedCnt nestedCapSumBelow15 maxNestedCount maxNestedSumBelow maxMedRootPhysAt
  nonMedRootBaseSum slotReqWeight slotReqCnt slotReqWeight_ge_choice
  nested_step_props rootMmap_pgLen_props
  isOldGrp isNewGrp isUserSlot isNestedSlot groupUserSlots groupNestedSlots
  oldSlottedPhys oldMappedSlottedCnt oldGroupsLen
  newNestedCountAt newRootPhysAt newRootMappedAt newClassUserAt newClassNestedSlotsAt
  newTotalSlottedUser NewSlottedGroupWf OldParentClosed DeserClassCapsOk
  newSlottedPhysSum newSlottedRootsLen newSlottedGroupsLen
  maxNewSlottedPhys maxNewSlottedRoots maxNewSlottedGroups)


private meta def isArithProp (ty : Lean.Expr) : Bool :=
  let h := ty.cleanupAnnotations.getAppFn
  h.isConstOf ``LE.le || h.isConstOf ``LT.lt || h.isConstOf ``GE.ge ||
  h.isConstOf ``GT.gt || h.isConstOf ``Eq || h.isConstOf ``Ne ||
  h.isConstOf ``Not || h.isConstOf ``And || h.isConstOf ``Or

private meta def fvarsOverlap (a b : Lean.FVarIdSet) : Bool :=
  a.any fun fv => b.contains fv


private meta partial def pmNatVal? (e : Lean.Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  if let some n := e.rawNatLit? then some n
  else if e.isAppOfArity ``OfNat.ofNat 3 then (e.getArg! 1).rawNatLit?
  else if e.isAppOfArity ``HAdd.hAdd 6 then
    match pmNatVal? (e.getArg! 4), pmNatVal? (e.getArg! 5) with
    | some a, some b => some (a + b) | _, _ => none
  else if e.isAppOfArity ``HSub.hSub 6 then
    match pmNatVal? (e.getArg! 4), pmNatVal? (e.getArg! 5) with
    | some a, some b => some (a - b) | _, _ => none
  else if e.isAppOfArity ``HMul.hMul 6 then
    match pmNatVal? (e.getArg! 4), pmNatVal? (e.getArg! 5) with
    | some a, some b => some (a * b) | _, _ => none
  else if e.isAppOfArity ``Min.min 4 then
    match pmNatVal? (e.getArg! 2), pmNatVal? (e.getArg! 3) with
    | some a, some b => some (min a b) | _, _ => none
  else if e.isAppOfArity ``Max.max 4 then
    match pmNatVal? (e.getArg! 2), pmNatVal? (e.getArg! 3) with
    | some a, some b => some (max a b) | _, _ => none
  else none

private meta def tryClosedNat (g : Lean.MVarId) : Lean.MetaM Bool := g.withContext do
  let ty := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations
  let tryClose (prf : Lean.Expr) : Lean.MetaM Bool := do
    let saved ← Lean.saveState
    try
      if ← Lean.Meta.isDefEq (← Lean.Meta.inferType prf) ty then
        g.assign prf; return true
      else Lean.restoreState saved; return false
    catch _ => Lean.restoreState saved; return false
  let rflTrue ← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true)
  if ty.isAppOfArity ``LE.le 4 then
    if let (some a, some b) := (pmNatVal? (ty.getArg! 2), pmNatVal? (ty.getArg! 3)) then
      if a ≤ b then
        let prf := Lean.mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) (ty.getArg! 2) (ty.getArg! 3) rflTrue
        if (← tryClose prf) then return true
  else if ty.isAppOfArity ``LT.lt 4 then
    if let (some a, some b) := (pmNatVal? (ty.getArg! 2), pmNatVal? (ty.getArg! 3)) then
      if a < b then
        let prf := Lean.mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) (Lean.mkApp (Lean.mkConst ``Nat.succ) (ty.getArg! 2)) (ty.getArg! 3) rflTrue
        if (← tryClose prf) then return true
  else if let some (_, l, r) := ty.eq? then
    if let (some a, some b) := (pmNatVal? l, pmNatVal? r) then
      if a == b then
        if (← tryClose (← Lean.Meta.mkEqRefl l)) then return true
  return false

private meta def tryRewriteEqAndClose (g : Lean.MVarId) : Lean.MetaM Bool := g.withContext do
  if (← tryClosedNat g) then return true
  let ty := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations
  let seed := (Lean.collectFVars {} ty).fvarSet
  if seed.isEmpty then return false
  let lctx ← Lean.getLCtx
  let mut eqs : Array Lean.Expr := #[]
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let dty := (← Lean.instantiateMVars decl.type).cleanupAnnotations
    if let some (_, dl, dr) := dty.eq? then
      if (pmNatVal? dr).isSome then
        let dfvs := (Lean.collectFVars {} dl).fvarSet
        if fvarsOverlap dfvs seed then
          eqs := eqs.push decl.toExpr
  if eqs.isEmpty then return false
  let saved ← Lean.saveState
  try
    let mut curG := g
    for heq in eqs do
      let res? ← curG.withContext do
        try
          let res ← curG.rewrite (← curG.getType) heq false
          let g' ← curG.replaceTargetEq res.eNew res.eqProof
          return some g'
        catch _ => return none
      if let some g' := res? then
        curG := g'
        if (← tryClosedNat curG) then return true
    Lean.restoreState saved
    return false
  catch _ =>
    Lean.restoreState saved
    return false

private meta def pmOmegaCore (g : Lean.MVarId) : Lean.MetaM Unit := do
  if (← tryRewriteEqAndClose g) then return
  if (← Lean.Meta.withReducibleAndInstances do
      let saved ← Lean.saveState
      try g.assumption; return true
      catch _ => Lean.restoreState saved; return false) then
    return
  let some g ← g.falseOrByContra | return
  g.withContext do
    let type ← g.getType
    let lctx ← Lean.getLCtx
    let mut negFVar? : Option Lean.FVarId := none
    let mut cands : Array (Lean.Expr × Lean.Expr × Lean.FVarIdSet × Bool) := #[]
    for decl in lctx do
      if decl.isImplementationDetail then continue
      negFVar? := some decl.fvarId
    let some negFVar := negFVar? | throwError "pm_omega: empty context"
    let negExpr := Lean.mkFVar negFVar
    let negTy ← Lean.instantiateMVars (← Lean.Meta.inferType negExpr)
    let seed0 := (Lean.collectFVars {} negTy).fvarSet
    let mut ignoreSet : Lean.FVarIdSet := {}
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let s := decl.userName.toString
      if s == "st" || s == "st'" || s == "st1" || s == "st2" || s == "st0" || s == "gid0" || s == "gs" || s == "g" || s == "g0" || s == "newG" || s == "p" || s == "f" || s == "uCap" || s == "wCap" || s == "maxExtra" || s == "paFloor" || s == "saFloor" then
        ignoreSet := ignoreSet.insert decl.fvarId
    let seedTight := seed0.foldl (init := ({} : Lean.FVarIdSet)) fun acc fv =>
      if ignoreSet.contains fv then acc else acc.insert fv
    for decl in lctx do
      if decl.isImplementationDetail || decl.fvarId == negFVar then continue
      let nmStr := decl.userName.toString
      if nmStr.startsWith "hcb_sc" then continue
      let ty ← Lean.instantiateMVars decl.type
      if !(← Lean.Meta.isProp ty) then continue
      if !isArithProp ty then continue
      let fvs := (Lean.collectFVars {} ty).fvarSet
      let isAnd := ty.cleanupAnnotations.getAppFn.isConstOf ``And
      cands := cands.push (decl.toExpr, ty, fvs, !isAnd)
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
    if (← tryFacts [negExpr]) then return
    let mut t1aRaw : Array (Lean.Expr × Lean.FVarIdSet × Nat) := #[]
    let mut t1b : Array Lean.Expr := #[negExpr]
    let mut fvs1 := seedTight
    for (e, ty, fvs, nonAnd) in cands do
      if fvarsOverlap fvs seedTight then
        t1b := t1b.push e
        if nonAnd then t1aRaw := t1aRaw.push (e, fvs, ty.approxDepth.toNat)
        fvs1 := fvs.foldl (init := fvs1) fun acc fv => if ignoreSet.contains fv then acc else acc.insert fv
    let t1aSorted := t1aRaw.qsort (fun a b => a.2.2 < b.2.2)
    -- Tier 0.5: single-fact omega (minimal kernel certificate!)
    for (e, _, _) in t1aSorted do
      if (← tryFacts [negExpr, e]) then return
    -- Tier 0.6: facts whose non-ignored fvars are a subset of seedTight
    let mut tSub : Array Lean.Expr := #[negExpr]
    for (e, fvs, _) in t1aSorted do
      let allIn := fvs.all fun fv => ignoreSet.contains fv || seedTight.contains fv
      if allIn then tSub := tSub.push e
    if tSub.size > 2 && tSub.size ≤ t1aSorted.size && (← tryFacts tSub.toList) then return
    -- Tier 0.75: 2-fact omega (bounded to first 10 simplest facts -> at most 45 pairs)
    let lim := min t1aSorted.size 10
    for i in [:lim] do
      for j in [i+1:lim] do
        if (← tryFacts [negExpr, t1aSorted[i]!.1, t1aSorted[j]!.1]) then return
    let t1a := #[negExpr] ++ t1aSorted.map (·.1)
    if t1a.size > 1 && (← tryFacts t1a.toList) then return
    if t1b.size > t1a.size && (← tryFacts t1b.toList) then return
    let mut t2 : Array Lean.Expr := #[negExpr]
    for (e, _, fvs, _) in cands do
      if fvarsOverlap fvs fvs1 then
        t2 := t2.push e
    if t2.size > t1b.size && (← tryFacts t2.toList) then return
    let mut t3 : Array Lean.Expr := #[negExpr]
    for (e, _, fvs, _) in cands do
      if fvarsOverlap fvs seed0 || fvarsOverlap fvs fvs1 then
        t3 := t3.push e
    if t3.size > 1 && (← tryFacts t3.toList) then return
    let allFacts := #[negExpr] ++ cands.map (·.1)
    if (← tryFacts allFacts.toList) then return
    let allHyps := (← Lean.getLocalHyps).toList
    let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
    Lean.Elab.Tactic.Omega.omega allHyps g'.mvarId! {}
    g.assign (← Lean.instantiateMVars g')

local elab "pm_omega" : tactic => Lean.Elab.Tactic.liftMetaFinishingTactic pmOmegaCore

/-! ## 1. Auxiliary Projections, `NestedSlotBoundOk`, & Aggregate Bounds -/

@[expose] def totalMetaSlots (st : MallocngState) : Nat :=
  st.groups.length + freeMetaSupply st

@[expose] def mmap63GroupsLen (st : MallocngState) : Nat :=
  (st.groups.filter (·.sc == MMAP_SC)).length

@[expose] def AllNewSlottedWf (gid0 : Nat) (st : MallocngState) : Prop :=
  ∀ g ∈ st.groups, isNewGrp gid0 g = true → g.sc < 48 → NewSlottedGroupWf g

@[expose] def NestedSlotBoundOk (gid0 : Nat) (st : MallocngState) : Prop :=
  ∀ c < 48, newClassNestedSlotsAt gid0 c st ≤
    ((List.range (min c 20)).map (fun d => newNestedCountAt gid0 d st)).sum

@[expose] def oldSlottedGroupsLen (gid0 : Nat) (st : MallocngState) : Nat :=
  (st.groups.filter (fun g => decide (g.sc < 48) && isOldGrp gid0 g)).length

@[expose] def totalMetaWithInFlight (k : Nat) (st : MallocngState) : Nat :=
  st.groups.length + k + freeMetaSupply st

theorem nodup_filter_sum_le (p : GroupDesc → Bool) (f : GroupDesc → Nat)
    (xs ys : List GroupDesc)
    (hnd_x : (xs.map GroupDesc.groupId).Nodup) (hnd_y : (ys.map GroupDesc.groupId).Nodup)
    (hsub : ∀ x ∈ xs, ∃ y ∈ ys, x.groupId = y.groupId ∧ (p x = true → p y = true ∧ f x ≤ f y)) :
    ((xs.filter p).map f).sum ≤ ((ys.filter p).map f).sum :=
  nodup_sub_sum_le f _ _ (nodup_groupId_filter p hnd_x) (nodup_groupId_filter p hnd_y) fun x hx => by
    obtain ⟨hx_in, hpx⟩ := List.mem_filter.mp hx
    obtain ⟨y, hy_in, hid, hpf⟩ := hsub x hx_in
    obtain ⟨hpy, hfx⟩ := hpf hpx
    exact ⟨y, List.mem_filter.mpr ⟨hy_in, hpy⟩, hid, hfx⟩

theorem nodup_filter_len_le (p : GroupDesc → Bool) (xs ys : List GroupDesc)
    (hnd_x : (xs.map GroupDesc.groupId).Nodup) (hnd_y : (ys.map GroupDesc.groupId).Nodup)
    (hsub : ∀ x ∈ xs, ∃ y ∈ ys, x.groupId = y.groupId ∧ (p x = true → p y = true)) :
    (xs.filter p).length ≤ (ys.filter p).length :=
  nodup_length_le_of_gid_sub _ _ (nodup_groupId_filter p hnd_x) (nodup_groupId_filter p hnd_y) fun x hx => by
    obtain ⟨hx_in, hpx⟩ := List.mem_filter.mp hx
    obtain ⟨y, hy_in, hid, hp⟩ := hsub x hx_in
    exact ⟨y, List.mem_filter.mpr ⟨hy_in, hp hpx⟩, hid⟩

private theorem partition_sc_sum (gs : List GroupDesc) (p : GroupDesc → Bool) (f : GroupDesc → Nat) :
    ∀ n : Nat,
      ((gs.filter (fun g => p g && decide (g.sc < n))).map f).sum =
        ((List.range n).map (fun c => ((gs.filter (fun g => p g && (g.sc == c))).map f).sum)).sum
  | 0 => by
    rw [List.filter_eq_nil_iff.mpr (fun _ _ => by simp)]; rfl
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, ← partition_sc_sum gs p f m]
    simp only [List.map_singleton, List.sum_singleton]
    induction gs with
    | nil => simp
    | cons g tl ih =>
      cases hp : p g
      · simp [hp]; exact ih
      · by_cases hlt : g.sc < m
        · simp [hp, hlt, show g.sc < m + 1 by pm_omega, beq_false_of_ne (show g.sc ≠ m by pm_omega)]; pm_omega
        · by_cases heq : g.sc = m
          · simp [hp, heq]; pm_omega
          · simp [hp, hlt, show ¬ g.sc < m + 1 by pm_omega, beq_false_of_ne heq]; exact ih

private theorem partition_sc_len (gs : List GroupDesc) (p : GroupDesc → Bool) (n : Nat) :
    (gs.filter (fun g => p g && decide (g.sc < n))).length =
      ((List.range n).map (fun c => (gs.filter (fun g => p g && (g.sc == c))).length)).sum := by
  have hm : ∀ xs : List GroupDesc, (xs.map (fun _ => 1)).sum = xs.length := fun xs => by
    induction xs with | nil => rfl | cons _ _ ih => simp [ih]; pm_omega
  have h1 := partition_sc_sum gs p (fun _ => 1) n
  rw [hm] at h1; rw [h1]; congr 1; congr 1; funext c; exact hm _

theorem nestedSlotBound_of_inv {gid0 : Nat} {st : MallocngState}
    (hinv : MallocngStateInv st) (hopc : OldParentClosed gid0 st) (hwf : AllNewSlottedWf gid0 st) :
    NestedSlotBoundOk gid0 st := by
  obtain ⟨hsnd, _, hnc⟩ := inv_to_slotChildSound hinv hopc
  intro c hc
  let P : GroupDesc → Bool := fun g => (g.sc == c) && isNewGrp gid0 g
  let Q : GroupDesc → Bool := fun g => (g.mapPages == 0) && isNewGrp gid0 g && decide (g.sc < min c 20)
  have hle := nestedSlots_le_children hsnd P Q fun pg hpg hP cg hcg hmp0 hlt ⟨k, hk, r, o, heq⟩ => by
    simp only [P, Bool.and_eq_true, beq_iff_eq] at hP
    have hge_pg : gid0 ≤ pg.groupId := by unfold isNewGrp at hP; exact decide_eq_true_eq.mp hP.2
    have hge_cg : gid0 ≤ cg.groupId := hnc pg hpg hge_pg k hk cg.groupId r o heq
    have hcg_new : isNewGrp gid0 cg = true := decide_eq_true hge_cg
    have hcg_wf := hwf cg hcg hcg_new (by pm_omega)
    have hcg_le19 := (hcg_wf.2.1 hmp0).1
    simp only [Q, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨hmp0, hcg_new⟩, by pm_omega⟩
  have hq_eq : (st.groups.filter Q).length =
      ((List.range (min c 20)).map (fun d => newNestedCountAt gid0 d st)).sum := by
    rw [partition_sc_len st.groups (fun g => (g.mapPages == 0) && isNewGrp gid0 g) (min c 20)]
    congr 1; congr 1; funext d; unfold newNestedCountAt; congr 1
    refine List.filter_congr fun g _ => ?_
    cases g.mapPages == 0 <;> cases isNewGrp gid0 g <;> cases g.sc == d <;> rfl
  exact hq_eq ▸ hle

private theorem sum_range_getD_le_sum (n : Nat) (xs : List Nat) :
    ((List.range n).map (fun i => xs.getD i 0)).sum ≤ xs.sum := by
  have hsplit : ∀ (k : Nat) (ys : List Nat),
      ((List.range k).map (fun i => ys.getD i 0)).sum ≤ (ys.take k).sum := by
    intro k; induction k with
    | zero => intro _; simp
    | succ j ih =>
      intro ys; cases ys with
      | nil =>
        rw [List.range_succ, List.map_append, List.sum_append]
        have := ih []; simp at this ⊢; exact this
      | cons y tl =>
        have h := ih tl
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map,
          show ((fun i => (y :: tl).getD i 0) ∘ (· + 1)) = (fun i => tl.getD i 0) from funext fun _ => rfl,
          List.take_succ_cons, List.sum_cons]
        change y + _ ≤ y + _; pm_omega
  have h2 : (xs.take n).sum ≤ xs.sum := by
    conv => rhs; rw [← List.take_append_drop n xs, List.sum_append]
    pm_omega
  exact Nat.le_trans (hsplit n xs) h2

private theorem filter_sub_sum_le {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat) :
    ((xs.filter p).map f).sum ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x tl ih => cases hp : p x <;> simp [hp] <;> pm_omega

private theorem sum_add_map {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with | nil => rfl | cons _ _ ih => simp [ih]; pm_omega

private theorem partition_bool_sum {α : Type} (xs : List α) (b : α → Bool) (f : α → Nat) :
    (xs.map f).sum = ((xs.filter (fun x => !b x)).map f).sum + ((xs.filter b).map f).sum := by
  induction xs with | nil => simp | cons a _ ih => cases hb : b a <;> simp [hb, ih] <;> pm_omega

private theorem med_filter_range48 : (List.range 48).filter isMedParentSc = [15, 19, 23] := by decide
private theorem nonMed_ge7_count :
    (((List.range 48).filter (fun c => !isMedParentSc c)).map (fun c => if c < 7 then 0 else 1)).sum = 38 := by
  decide

theorem deserClassCapsOk_sums {gid0 uCap wCap : Nat} {cumW cumCnt : List Nat} {st : MallocngState}
    (hcaps : DeserClassCapsOk gid0 uCap cumW cumCnt st)
    (hw_sum : cumW.sum ≤ wCap) (hcnt_sum : cumCnt.sum ≤ uCap) :
    newSlottedPhysSum gid0 st ≤ maxNewSlottedPhys uCap wCap ∧
    newSlottedRootsLen gid0 st ≤ maxNewSlottedRoots uCap ∧
    newSlottedGroupsLen gid0 st ≤ maxNewSlottedGroups uCap := by
  obtain ⟨_, _, _, _, hnest_lt, hnest_ge, hnonMed, hmed⟩ := hcaps
  have hphys_bd : newSlottedPhysSum gid0 st ≤ maxNewSlottedPhys uCap wCap := by
    have hpart : newSlottedPhysSum gid0 st = ((List.range 48).map (fun c => newRootPhysAt gid0 c st)).sum := by
      unfold newSlottedPhysSum newRootPhysAt
      rw [partition_sc_sum st.groups (fun g => decide (0 < g.mapPages) && isNewGrp gid0 g) GroupDesc.physBytes 48]
      congr 1; congr 1; funext c; congr 2
      exact List.filter_congr fun g _ => by cases decide (0 < g.mapPages) <;> cases isNewGrp gid0 g <;> cases g.sc == c <;> rfl
    rw [hpart, partition_bool_sum (List.range 48) isMedParentSc]
    have hm_eq : (((List.range 48).filter isMedParentSc).map (fun c => newRootPhysAt gid0 c st)).sum ≤
        maxMedRootPhysAt uCap 15 + maxMedRootPhysAt uCap 19 + maxMedRootPhysAt uCap 23 := by
      rw [med_filter_range48]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have := (hmed 15 (by pm_omega) rfl).1; have := (hmed 19 (by pm_omega) rfl).1; have := (hmed 23 (by pm_omega) rfl).1; pm_omega
    have hnm_le : (((List.range 48).filter (fun c => !isMedParentSc c)).map
        (fun c => newRootPhysAt gid0 c st)).sum ≤ nonMedRootBaseSum + wCap := by
      have h1 := sum_le_of_pt ((List.range 48).filter (fun c => !isMedParentSc c)) _
        (fun c => maxClassRootPgLen c + cumW.getD c 0) fun c hc => by
          obtain ⟨hcr, hcf⟩ := List.mem_filter.mp hc
          exact (hnonMed c (List.mem_range.mp hcr) (by simp at hcf; exact hcf)).1
      rw [sum_add_map] at h1
      have := filter_sub_sum_le (List.range 48) (fun c => !isMedParentSc c) (fun c => cumW.getD c 0)
      have := sum_range_getD_le_sum 48 cumW
      change _ ≤ nonMedRootBaseSum + _ at h1; pm_omega
    unfold maxNewSlottedPhys; pm_omega
  have hroots_bd : newSlottedRootsLen gid0 st ≤ maxNewSlottedRoots uCap := by
    have hpart : newSlottedRootsLen gid0 st = ((List.range 48).map (fun c => newRootMappedAt gid0 c st)).sum := by
      unfold newSlottedRootsLen newRootMappedAt
      rw [partition_sc_len st.groups (fun g => decide (0 < g.mapPages) && isNewGrp gid0 g) 48]
      congr 1; congr 1; funext c; congr 1
      exact List.filter_congr fun g _ => by cases decide (0 < g.mapPages) <;> cases isNewGrp gid0 g <;> cases g.sc == c <;> rfl
    rw [hpart, partition_bool_sum (List.range 48) isMedParentSc]
    have hm_r : (((List.range 48).filter isMedParentSc).map (fun c => newRootMappedAt gid0 c st)).sum ≤
        maxMedRootPhysAt uCap 15 / 4096 + maxMedRootPhysAt uCap 19 / 4096 + maxMedRootPhysAt uCap 23 / 4096 := by
      rw [med_filter_range48]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have := (hmed 15 (by pm_omega) rfl).2; have := (hmed 19 (by pm_omega) rfl).2; have := (hmed 23 (by pm_omega) rfl).2; pm_omega
    have hnm_r : (((List.range 48).filter (fun c => !isMedParentSc c)).map
        (fun c => newRootMappedAt gid0 c st)).sum ≤ 38 + uCap := by
      have h1 := sum_le_of_pt ((List.range 48).filter (fun c => !isMedParentSc c)) _
        (fun c => (if c < 7 then 0 else 1) + (if c < 7 then 0 else cumCnt.getD c 0)) fun c hc => by
          obtain ⟨hcr, hcf⟩ := List.mem_filter.mp hc
          have hb := (hnonMed c (List.mem_range.mp hcr) (by simp at hcf; exact hcf)).2
          by_cases hc7 : c < 7 <;> simp only [hc7, ↓reduceIte] at hb ⊢ <;> pm_omega
      rw [sum_add_map, nonMed_ge7_count] at h1
      have := sum_le_of_pt ((List.range 48).filter (fun c => !isMedParentSc c))
        (fun c => if c < 7 then 0 else cumCnt.getD c 0) (fun c => cumCnt.getD c 0) (fun _ _ => by split <;> pm_omega)
      have := filter_sub_sum_le (List.range 48) (fun c => !isMedParentSc c) (fun c => cumCnt.getD c 0)
      have := sum_range_getD_le_sum 48 cumCnt; pm_omega
    unfold maxNewSlottedRoots; pm_omega
  have hgrps_split : newSlottedGroupsLen gid0 st =
      (st.groups.filter (fun g => (g.mapPages == 0) && isNewGrp gid0 g && decide (g.sc < 48))).length +
        newSlottedRootsLen gid0 st := by
    unfold newSlottedGroupsLen newSlottedRootsLen
    induction st.groups with
    | nil => simp
    | cons g _ ih =>
      by_cases h0 : g.mapPages = 0
      · cases h1 : isNewGrp gid0 g <;> cases h2 : decide (g.sc < 48) <;>
          simp [h0, h1, h2] <;> pm_omega
      · cases h1 : isNewGrp gid0 g <;> cases h2 : decide (g.sc < 48) <;>
          simp [beq_false_of_ne h0, decide_eq_true (show 0 < g.mapPages by pm_omega), h1, h2] <;> pm_omega
  have hnest_part :
      (st.groups.filter (fun g => (g.mapPages == 0) && isNewGrp gid0 g && decide (g.sc < 48))).length ≤
        maxNestedSumBelow uCap 20 := by
    have h48_eq20 : st.groups.filter (fun g => (g.mapPages == 0) && isNewGrp gid0 g && decide (g.sc < 48)) =
        st.groups.filter (fun g => (g.mapPages == 0) && isNewGrp gid0 g && decide (g.sc < 20)) :=
      List.filter_congr fun g hg => by
        by_cases h20 : g.sc < 20
        · simp [h20, show g.sc < 48 by pm_omega]
        · by_cases h48 : g.sc < 48
          · cases hmp : (g.mapPages == 0) <;> cases hnw : isNewGrp gid0 g <;> simp [h20, h48]
            have hz := hnest_ge g.sc (by pm_omega) h48
            unfold newNestedCountAt at hz
            have hmem : g ∈ st.groups.filter (fun x => (x.mapPages == 0) && (x.sc == g.sc) && isNewGrp gid0 x) :=
              List.mem_filter.mpr ⟨hg, by simp [hmp, hnw]⟩
            cases List.eq_nil_of_length_eq_zero hz ▸ hmem
          · simp [h20, h48]
    rw [h48_eq20, partition_sc_len st.groups (fun g => (g.mapPages == 0) && isNewGrp gid0 g) 20]
    have hcongr : (List.range 20).map (fun c =>
        (st.groups.filter (fun g => (g.mapPages == 0) && isNewGrp gid0 g && (g.sc == c))).length) =
        (List.range 20).map (fun c => newNestedCountAt gid0 c st) := by
      congr 1; funext c; unfold newNestedCountAt; congr 1
      exact List.filter_congr fun g _ => by cases g.mapPages == 0 <;> cases isNewGrp gid0 g <;> cases g.sc == c <;> rfl
    rw [hcongr]; unfold maxNestedSumBelow
    exact sum_le_of_pt (List.range 20) _ _ fun d hd => hnest_lt d (List.mem_range.mp hd)
  exact ⟨hphys_bd, hroots_bd, by unfold maxNewSlottedGroups; pm_omega⟩

/-! ## 2. `GroupsSlotRel`, Full-Class Caps, & `AllocSlotStepTrace` Conservation -/

private theorem groupsSlotRel_deser_eq (gid0 : Nat) {st0 st1 : MallocngState}
    (h : GroupsSlotRel st0.groups st1.groups) :
    oldSlottedPhys gid0 st1 = oldSlottedPhys gid0 st0 ∧
    oldMappedSlottedCnt gid0 st1 = oldMappedSlottedCnt gid0 st0 ∧
    oldSlottedGroupsLen gid0 st1 = oldSlottedGroupsLen gid0 st0 ∧
    mmap63GroupsLen st1 = mmap63GroupsLen st0 ∧
    mmap63PhysUsed st1 = mmap63PhysUsed st0 ∧
    newTotalSlottedUser gid0 st1 = newTotalSlottedUser gid0 st0 ∧
    (∀ c, newNestedCountAt gid0 c st1 = newNestedCountAt gid0 c st0) ∧
    (∀ c, newRootPhysAt gid0 c st1 = newRootPhysAt gid0 c st0) ∧
    (∀ c, newRootMappedAt gid0 c st1 = newRootMappedAt gid0 c st0) ∧
    (∀ c, newClassUserAt gid0 c st1 = newClassUserAt gid0 c st0) ∧
    (∀ c, newClassNestedSlotsAt gid0 c st1 = newClassNestedSlotsAt gid0 c st0) ∧
    (AllNewSlottedWf gid0 st0 → AllNewSlottedWf gid0 st1) := by
  refine ⟨
    (groupsSlotRel_filter_eq h _ GroupDesc.physBytes fun _ _ e1 e2 e3 _ =>
      ⟨by unfold isOldGrp; rw [e1, e2], by unfold GroupDesc.physBytes; rw [e3]⟩).1,
    (groupsSlotRel_filter_eq h _ (fun _ => 0) fun _ _ e1 e2 e3 _ => ⟨by unfold isOldGrp; rw [e1, e2, e3], rfl⟩).2,
    (groupsSlotRel_filter_eq h _ (fun _ => 0) fun _ _ e1 e2 _ _ => ⟨by unfold isOldGrp; rw [e1, e2], rfl⟩).2,
    (groupsSlotRel_filter_eq h _ (fun _ => 0) fun _ _ _ e2 _ _ => ⟨by rw [e2], rfl⟩).2,
    (groupsSlotRel_filter_eq h _ GroupDesc.physBytes fun _ _ _ e2 e3 _ =>
      ⟨by rw [e2], by unfold GroupDesc.physBytes; rw [e3]⟩).1,
    (groupsSlotRel_filter_eq h _ groupUserSlots fun _ _ e1 e2 _ e4 =>
      ⟨by unfold isNewGrp; rw [e1, e2], by unfold groupUserSlots; rw [e4]⟩).1,
    fun c => (groupsSlotRel_filter_eq h _ (fun _ => 0) fun _ _ e1 e2 e3 _ =>
      ⟨by unfold isNewGrp; rw [e1, e2, e3], rfl⟩).2,
    fun c => (groupsSlotRel_filter_eq h _ GroupDesc.physBytes fun _ _ e1 e2 e3 _ =>
      ⟨by unfold isNewGrp; rw [e1, e2, e3], by unfold GroupDesc.physBytes; rw [e3]⟩).1,
    fun c => (groupsSlotRel_filter_eq h _ (fun _ => 0) fun _ _ e1 e2 e3 _ =>
      ⟨by unfold isNewGrp; rw [e1, e2, e3], rfl⟩).2,
    fun c => (groupsSlotRel_filter_eq h _ groupUserSlots fun _ _ e1 e2 _ e4 =>
      ⟨by unfold isNewGrp; rw [e1, e2], by unfold groupUserSlots; rw [e4]⟩).1,
    fun c => (groupsSlotRel_filter_eq h _ groupNestedSlots fun _ _ e1 e2 _ e4 =>
      ⟨by unfold isNewGrp; rw [e1, e2], by unfold groupNestedSlots; rw [e4]⟩).1,
    fun hwf g1 hg1 hnew1 hsc1 => by
      obtain ⟨i, hi1, rfl⟩ := List.getElem_of_mem hg1
      have hi0 := h.1 ▸ hi1; obtain ⟨e1, e2, _, e4, _, e6⟩ := h.2 i hi1 hi0
      have hw := hwf _ (List.getElem_mem hi0) (by unfold isNewGrp at hnew1 ⊢; rwa [← e1]) (e2 ▸ hsc1)
      unfold NewSlottedGroupWf GroupDesc.physBytes at hw ⊢; rw [e2, e4, e6]; exact hw⟩

private theorem newClassUserAt_le_total {gid0 sc : Nat} {st : MallocngState} (hsc : sc < 48) :
    newClassUserAt gid0 sc st ≤ newTotalSlottedUser gid0 st := by
  unfold newClassUserAt newTotalSlottedUser
  induction st.groups with
  | nil => simp
  | cons g _ ih =>
    by_cases heq : g.sc = sc
    · cases h1 : isNewGrp gid0 g <;> simp [heq, h1, hsc] <;> pm_omega
    · cases h1 : decide (g.sc < 48) && isNewGrp gid0 g <;> simp [h1, beq_false_of_ne heq] <;> pm_omega

private theorem nested_full_count_lt {gid0 uCap sc : Nat} {cumW cumCnt : List Nat} {st : MallocngState}
    (hsc_bds : sc ≤ 19 ∧ sc ≠ 16 ∧ sc ≠ 18) (hz : classFreeSlots st sc = 0)
    (hwf : AllNewSlottedWf gid0 st) (hnsb : NestedSlotBoundOk gid0 st)
    (hcaps : DeserClassCapsOk gid0 uCap cumW cumCnt st) :
    newNestedCountAt gid0 sc st + 1 ≤ maxNestedCount uCap sc := by
  obtain ⟨_, _, htot_u, _, hnest_lt, _, _, _⟩ := hcaps
  have hcu_uCap : newClassUserAt gid0 sc st ≤ uCap :=
    Nat.le_trans (newClassUserAt_le_total (by pm_omega)) htot_u
  have hmul : newNestedCountAt gid0 sc st * minNestedCnt sc ≤
      newClassUserAt gid0 sc st + (if isMedParentSc sc then newClassNestedSlotsAt gid0 sc st else 0) := by
    unfold newNestedCountAt newClassUserAt newClassNestedSlotsAt
    suffices ∀ gs : List GroupDesc, (∀ g ∈ gs, g ∈ st.groups) →
        (gs.filter (fun g => (g.mapPages == 0) && (g.sc == sc) && isNewGrp gid0 g)).length * minNestedCnt sc ≤
          ((gs.filter (fun g => (g.sc == sc) && isNewGrp gid0 g)).map groupUserSlots).sum +
            (if isMedParentSc sc then ((gs.filter (fun g => (g.sc == sc) && isNewGrp gid0 g)).map groupNestedSlots).sum else 0) from
      this st.groups fun _ h => h
    intro gs hsub; induction gs with
    | nil => simp
    | cons g _ ih =>
      have iht := ih fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      have hg_in := hsub g List.mem_cons_self
      by_cases hm : ((g.sc == sc) && isNewGrp gid0 g) = true
      · obtain ⟨hsc_g, hnew_g⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using hm
        have hfr0 := groupFreeSlots_zero_of_classFreeSlots_zero hz hg_in hsc_g
        have hpart := slot_len_partition g.slots
        have hg_wf := hwf g hg_in hnew_g (by pm_omega)
        by_cases hmp0 : g.mapPages = 0
        · have hmin_g := hsc_g ▸ (hg_wf.2.1 hmp0).2.2.2
          by_cases hmed : isMedParentSc sc = true
          · simp only [hmed, ↓reduceIte] at iht
            simp [hmp0, hsc_g, hnew_g, hmed, Nat.succ_mul]
            unfold groupFreeSlots groupUserSlots groupNestedSlots at *; pm_omega
          · have hmed_f := Bool.eq_false_iff.mpr hmed
            have hnn0 : groupNestedSlots g = 0 := no_nested_zero fun sl hsl hn => by
              have := hg_wf.2.2.2 sl hsl hn; rw [hsc_g, hmed_f] at this; cases this
            simp only [hmed_f, Bool.false_eq_true, ↓reduceIte] at iht
            simp [hmp0, hsc_g, hnew_g, hmed_f, Nat.succ_mul]
            unfold groupFreeSlots groupUserSlots groupNestedSlots at *; pm_omega
        · cases hm_b : isMedParentSc sc <;> simp [beq_false_of_ne hmp0, hsc_g, hnew_g, hm_b] at iht ⊢ <;> pm_omega
      · have hmf := Bool.eq_false_iff.mpr hm
        simp [hmf, show ((g.mapPages == 0) && (g.sc == sc) && isNewGrp gid0 g) = false by cases g.mapPages == 0 <;> simp [hmf]]; exact iht
  have hs15_le : ((List.range 15).map (fun d => newNestedCountAt gid0 d st)).sum ≤ nestedCapSumBelow15 uCap := by
    unfold nestedCapSumBelow15
    exact sum_le_of_pt (List.range 15) _ _ fun d hd => by
      have hd15 := List.mem_range.mp hd; have hb := hnest_lt d (by pm_omega); unfold maxNestedCount at hb; simpa [hd15] using hb
  by_cases hlt15 : sc < 15
  · have hmed_f : isMedParentSc sc = false := by unfold isMedParentSc; simp; pm_omega
    rw [hmed_f] at hmul; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hmul
    have hpos : 0 < minNestedCnt sc := (by decide : ∀ s : Fin 15, 0 < minNestedCnt s.val) ⟨sc, hlt15⟩
    unfold maxNestedCount; simp only [hlt15, ↓reduceIte]
    have := (Nat.le_div_iff_mul_le hpos).mpr (by pm_omega : newNestedCountAt gid0 sc st * minNestedCnt sc ≤ uCap); pm_omega
  · by_cases h15 : sc = 15
    · subst h15; have hns := hnsb 15 (by pm_omega); change _ ≤ ((List.range 15).map _).sum at hns
      change newNestedCountAt gid0 15 st * 2 ≤ newClassUserAt gid0 15 st + newClassNestedSlotsAt gid0 15 st at hmul
      unfold maxNestedCount; simp only [show ¬ (15 < 15) by pm_omega, ↓reduceIte]; pm_omega
    · by_cases h17 : sc = 17
      · subst h17; change newNestedCountAt gid0 17 st * 3 ≤ newClassUserAt gid0 17 st + 0 at hmul
        unfold maxNestedCount; simp only [show ¬ (17 < 15) by pm_omega, show (17 : Nat) ≠ 15 by decide, ↓reduceIte]; pm_omega
      · have h19 : sc = 19 := by pm_omega
        subst h19
        have hns := hnsb 19 (by pm_omega); change _ ≤ ((List.range 19).map _).sum at hns
        have hr19 : List.range 19 = List.range 15 ++ [15, 16, 17, 18] := by decide
        rw [hr19, List.map_append, List.sum_append] at hns
        have b15 := hnest_lt 15 (by pm_omega); have b16 := hnest_lt 16 (by pm_omega)
        have b17 := hnest_lt 17 (by pm_omega); have b18 := hnest_lt 18 (by pm_omega)
        change _ ≤ 1 + (uCap + nestedCapSumBelow15 uCap) / 2 at b15
        change _ ≤ 0 at b16; change _ ≤ 1 + uCap / 3 at b17; change _ ≤ 0 at b18
        change newNestedCountAt gid0 19 st * 2 ≤ newClassUserAt gid0 19 st + newClassNestedSlotsAt gid0 19 st at hmul
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hns
        unfold maxNestedCount
        simp only [show ¬ (19 < 15) by pm_omega, show (19 : Nat) ≠ 15 by decide, show (19 : Nat) ≠ 17 by decide, ↓reduceIte]; pm_omega

private theorem rootMmap_full_caps_step {gid0 uCap sc pgLen : Nat} {cumW cumCnt : List Nat}
    {st : MallocngState} (hsc7 : 7 ≤ sc ∧ sc < 48) (hz : classFreeSlots st sc = 0)
    (hpg_max : pgLen ≤ maxClassRootPgLen sc) (hwf : AllNewSlottedWf gid0 st)
    (hnsb : NestedSlotBoundOk gid0 st) (hcaps : DeserClassCapsOk gid0 uCap cumW cumCnt st) :
    (isMedParentSc sc = false →
      newRootPhysAt gid0 sc st + pgLen ≤ maxClassRootPgLen sc + cumW.getD sc 0 ∧
      newRootMappedAt gid0 sc st + 1 ≤ 1 + cumCnt.getD sc 0) ∧
    (isMedParentSc sc = true →
      newRootPhysAt gid0 sc st + pgLen ≤ maxMedRootPhysAt uCap sc ∧
      newRootMappedAt gid0 sc st + 1 ≤ maxMedRootPhysAt uCap sc / 4096) := by
  obtain ⟨_, _, htot_u, hcu_bd, hnest_lt, _, _, _⟩ := hcaps
  refine ⟨fun hmed_f => ?_, fun hmed_t => ?_⟩
  · have hsum_le : newRootPhysAt gid0 sc st ≤ newClassUserAt gid0 sc st * (sizeClassStride sc + 4112) ∧
        newRootMappedAt gid0 sc st ≤ newClassUserAt gid0 sc st := by
      unfold newRootPhysAt newRootMappedAt newClassUserAt
      suffices ∀ gs : List GroupDesc, (∀ g ∈ gs, g ∈ st.groups) →
          ((gs.filter (fun g => decide (0 < g.mapPages) && (g.sc == sc) && isNewGrp gid0 g)).map GroupDesc.physBytes).sum ≤
            ((gs.filter (fun g => (g.sc == sc) && isNewGrp gid0 g)).map groupUserSlots).sum * (sizeClassStride sc + 4112) ∧
          (gs.filter (fun g => decide (0 < g.mapPages) && (g.sc == sc) && isNewGrp gid0 g)).length ≤
            ((gs.filter (fun g => (g.sc == sc) && isNewGrp gid0 g)).map groupUserSlots).sum from
        this st.groups fun _ h => h
      intro gs hsub; induction gs with
      | nil => simp
      | cons g tl ih =>
        obtain ⟨ih_p, ih_m⟩ := ih fun x hx => hsub x (List.mem_cons_of_mem _ hx)
        have hg_in := hsub g List.mem_cons_self
        by_cases hm : ((g.sc == sc) && isNewGrp gid0 g) = true
        · obtain ⟨hsc_g, hnew_g⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using hm
          by_cases hmp : 0 < g.mapPages
          · have hfr0 := groupFreeSlots_zero_of_classFreeSlots_zero hz hg_in hsc_g
            have hpart := slot_len_partition g.slots; have hg_wf := hwf g hg_in hnew_g (by pm_omega)
            have hnn0 : groupNestedSlots g = 0 := no_nested_zero fun sl hsl hn => by
              have := hg_wf.2.2.2 sl hsl hn; rw [hsc_g, hmed_f] at this; cases this
            have hu_len : groupUserSlots g = g.slots.length := by
              unfold groupFreeSlots groupUserSlots groupNestedSlots at *; pm_omega
            have hpb_g := (hg_wf.2.2.1 hmp).2.2.1; rw [hsc_g, ← hu_len] at hpb_g
            have hpb_mul : g.physBytes ≤ groupUserSlots g * (sizeClassStride sc + 4112) := by
              rw [Nat.mul_add]; have := Nat.le_mul_of_pos_left 4112 (hu_len.symm ▸ hg_wf.1); pm_omega
            have hgu1 : 1 ≤ groupUserSlots g := hu_len.symm ▸ hg_wf.1
            simp only [List.filter_cons, decide_eq_true hmp, beq_iff_eq.mpr hsc_g, hnew_g,
              Bool.and_self, ↓reduceIte, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]
            exact ⟨by pm_omega, by pm_omega⟩
          · simp only [List.filter_cons, decide_eq_false hmp, beq_iff_eq.mpr hsc_g, hnew_g,
              Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, Nat.add_mul]
            exact ⟨Nat.le_trans ih_p (Nat.le_add_left _ _), Nat.le_trans ih_m (Nat.le_add_left _ _)⟩
        · have hmf := Bool.eq_false_iff.mpr hm
          simp [hmf, show (decide (0 < g.mapPages) && (g.sc == sc) && isNewGrp gid0 g) = false by
            cases decide (0 < g.mapPages) <;> simp [hmf]]; exact ⟨ih_p, ih_m⟩
    have := hcu_bd sc hsc7.2; exact ⟨by pm_omega, by pm_omega⟩
  · have hcu_uCap : newClassUserAt gid0 sc st ≤ uCap :=
      Nat.le_trans (newClassUserAt_le_total hsc7.2) htot_u
    have hphys_med : newRootPhysAt gid0 sc st ≤
        medSlotWeight sc * (newClassUserAt gid0 sc st + newClassNestedSlotsAt gid0 sc st) ∧
        4096 * newRootMappedAt gid0 sc st ≤ newRootPhysAt gid0 sc st := by
      unfold newRootPhysAt newRootMappedAt newClassUserAt newClassNestedSlotsAt
      suffices ∀ gs : List GroupDesc, (∀ g ∈ gs, g ∈ st.groups) →
          ((gs.filter (fun g => decide (0 < g.mapPages) && (g.sc == sc) && isNewGrp gid0 g)).map GroupDesc.physBytes).sum ≤
            medSlotWeight sc *
              (((gs.filter (fun g => (g.sc == sc) && isNewGrp gid0 g)).map groupUserSlots).sum +
               ((gs.filter (fun g => (g.sc == sc) && isNewGrp gid0 g)).map groupNestedSlots).sum) ∧
          4096 * (gs.filter (fun g => decide (0 < g.mapPages) && (g.sc == sc) && isNewGrp gid0 g)).length ≤
            ((gs.filter (fun g => decide (0 < g.mapPages) && (g.sc == sc) && isNewGrp gid0 g)).map GroupDesc.physBytes).sum from
        this st.groups fun _ h => h
      intro gs hsub; induction gs with
      | nil => simp
      | cons g tl ih =>
        obtain ⟨ih_p, ih_m⟩ := ih fun x hx => hsub x (List.mem_cons_of_mem _ hx)
        have hg_in := hsub g List.mem_cons_self
        by_cases hm : ((g.sc == sc) && isNewGrp gid0 g) = true
        · obtain ⟨hsc_g, hnew_g⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using hm
          by_cases hmp : 0 < g.mapPages
          · have hfr0 := groupFreeSlots_zero_of_classFreeSlots_zero hz hg_in hsc_g
            have hpart := slot_len_partition g.slots; have hg_wf := hwf g hg_in hnew_g (by pm_omega)
            have hexact := (hg_wf.2.2.1 hmp).2.2.2 (hsc_g ▸ hmed_t)
            have h4k : 4096 ≤ g.physBytes := by unfold GroupDesc.physBytes; pm_omega
            have hlen_eq : g.slots.length = groupUserSlots g + groupNestedSlots g := by
              unfold groupFreeSlots groupUserSlots groupNestedSlots at *; pm_omega
            rw [hsc_g, hlen_eq] at hexact
            simp only [List.filter_cons, decide_eq_true hmp, beq_iff_eq.mpr hsc_g, hnew_g,
              Bool.and_self, ↓reduceIte, List.map_cons, List.sum_cons, List.length_cons]
            refine ⟨?_, by pm_omega⟩
            have hdist : medSlotWeight sc * ((groupUserSlots g +
                ((tl.filter (fun g => (g.sc == sc) && isNewGrp gid0 g)).map groupUserSlots).sum) +
                (groupNestedSlots g +
                ((tl.filter (fun g => (g.sc == sc) && isNewGrp gid0 g)).map groupNestedSlots).sum)) =
                medSlotWeight sc * (groupUserSlots g + groupNestedSlots g) +
                medSlotWeight sc * (((tl.filter (fun g => (g.sc == sc) && isNewGrp gid0 g)).map groupUserSlots).sum +
                ((tl.filter (fun g => (g.sc == sc) && isNewGrp gid0 g)).map groupNestedSlots).sum) := by
              rw [← Nat.mul_add]; congr 1; pm_omega
            rw [hdist]; pm_omega
          · simp only [List.filter_cons, decide_eq_false hmp, beq_iff_eq.mpr hsc_g, hnew_g,
              Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
            exact ⟨Nat.le_trans ih_p (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _))), ih_m⟩
        · have hmf := Bool.eq_false_iff.mpr hm
          simp [hmf, show (decide (0 < g.mapPages) && (g.sc == sc) && isNewGrp gid0 g) = false by
            cases decide (0 < g.mapPages) <;> simp [hmf]]; exact ⟨ih_p, ih_m⟩
    have hns := hnsb sc hsc7.2
    have hns_cap : ((List.range (min sc 20)).map (fun d => newNestedCountAt gid0 d st)).sum ≤
        maxNestedSumBelow uCap (min sc 20) :=
      sum_le_of_pt (List.range (min sc 20)) _ _ fun d hd => hnest_lt d (by have := List.mem_range.mp hd; pm_omega)
    have hsc_cases : sc = 15 ∨ sc = 19 ∨ sc = 23 := by
      unfold isMedParentSc at hmed_t; simp only [Bool.or_eq_true, beq_iff_eq] at hmed_t; pm_omega
    have hbd_4k : newRootPhysAt gid0 sc st + pgLen ≤ maxMedRootPhysAt uCap sc ∧
        4096 * (newRootMappedAt gid0 sc st + 1) ≤ maxMedRootPhysAt uCap sc := by
      rcases hsc_cases with rfl | rfl | rfl
      · change _ ≤ ((List.range 15).map _).sum at hns
        change ((List.range 15).map _).sum ≤ maxNestedSumBelow uCap 15 at hns_cap
        have : 512 * (newClassUserAt gid0 15 st + newClassNestedSlotsAt gid0 15 st) ≤
            512 * (uCap + maxNestedSumBelow uCap 15) := Nat.mul_le_mul_left 512 (by pm_omega)
        change pgLen ≤ 16384 at hpg_max; unfold maxMedRootPhysAt medSlotWeight at *; simp at *; pm_omega
      · change _ ≤ ((List.range 19).map _).sum at hns
        change ((List.range 19).map _).sum ≤ maxNestedSumBelow uCap 19 at hns_cap
        have : 1024 * (newClassUserAt gid0 19 st + newClassNestedSlotsAt gid0 19 st) ≤
            1024 * (uCap + maxNestedSumBelow uCap 19) := Nat.mul_le_mul_left 1024 (by pm_omega)
        change pgLen ≤ 32768 at hpg_max; unfold maxMedRootPhysAt medSlotWeight at *; simp at *; pm_omega
      · change _ ≤ ((List.range 20).map _).sum at hns
        change ((List.range 20).map _).sum ≤ maxNestedSumBelow uCap 20 at hns_cap
        have : 2048 * (newClassUserAt gid0 23 st + newClassNestedSlotsAt gid0 23 st) ≤
            2048 * (uCap + maxNestedSumBelow uCap 20) := Nat.mul_le_mul_left 2048 (by pm_omega)
        change pgLen ≤ 65536 at hpg_max; unfold maxMedRootPhysAt medSlotWeight at *; simp at *; pm_omega
    exact ⟨hbd_4k.1, (Nat.le_div_iff_mul_le (by decide)).mpr (by pm_omega)⟩

private theorem groups_len_deser_partition {gid0 : Nat} {st : MallocngState}
    (hsc_ok : ∀ g ∈ st.groups, g.sc < 48 ∨ g.sc = MMAP_SC) :
    st.groups.length = oldSlottedGroupsLen gid0 st + newSlottedGroupsLen gid0 st + mmap63GroupsLen st := by
  unfold oldSlottedGroupsLen newSlottedGroupsLen mmap63GroupsLen
  generalize st.groups = gs at hsc_ok ⊢
  induction gs with
  | nil => rfl
  | cons g _ ih =>
    have iht := ih fun x hx => hsc_ok x (List.mem_cons_of_mem _ hx)
    rcases hsc_ok g List.mem_cons_self with hlt | h63
    · have hn63 : (g.sc == MMAP_SC) = false := beq_false_of_ne (by unfold MMAP_SC; pm_omega)
      by_cases hold : g.groupId < gid0
      · simp [hlt, show isOldGrp gid0 g = true from decide_eq_true hold,
          show isNewGrp gid0 g = false from decide_eq_false (by pm_omega), hn63]; pm_omega
      · simp [hlt, show isOldGrp gid0 g = false from decide_eq_false hold,
          show isNewGrp gid0 g = true from decide_eq_true (by pm_omega), hn63]; pm_omega
    · simp [h63, (by decide : decide (MMAP_SC < 48) = false)]; pm_omega

private theorem set_nested_step (gid0 : Nat) (gs : List GroupDesc) {i : Nat} (hi : i < gs.length)
    (g' : GroupDesc) (c : Nat) (hgid : g'.groupId = (gs[i]'hi).groupId) (hsc : g'.sc = (gs[i]'hi).sc)
    (hns : groupNestedSlots g' = groupNestedSlots (gs[i]'hi) + 1) :
    (((gs.set i g').filter (fun g => (g.sc == c) && isNewGrp gid0 g)).map groupNestedSlots).sum ≤
      ((gs.filter (fun g => (g.sc == c) && isNewGrp gid0 g)).map groupNestedSlots).sum +
        (if (gs[i]'hi).sc == c then 1 else 0) := by
  have hb := filter_map_set_bump1 gs hi g' (fun g => (g.sc == c) && isNewGrp gid0 g) groupNestedSlots
    (by unfold isNewGrp; rw [hsc, hgid]) hns
  rw [hb]; cases (gs[i]'hi).sc == c <;> cases isNewGrp gid0 (gs[i]'hi) <;> simp

theorem allocSlotStepTrace_deser_step
    (gid0 uCap wCap ma0 tm0 g0Sl0 m63Cnt0 maxExtra : Nat) (cumW cumCnt : List Nat)
    {sc req inFlight : Nat} {st0 st1 : MallocngState}
    (hsc48 : sc < 48) (htr : AllocSlotStepTrace sc req st0 st1)
    (hif_depth : inFlight + allocSlotMaxDepth sc ≤ 6) (hg0_tm : g0Sl0 + m63Cnt0 ≤ tm0)
    (hw_sum : cumW.sum ≤ wCap) (hcnt_sum : cumCnt.sum ≤ uCap)
    (hextra_cap : maxNewSlottedGroups uCap + (mmap63GroupsLen st0 - m63Cnt0) + 6 ≤ maxExtra)
    (hm63_ge : m63Cnt0 ≤ mmap63GroupsLen st0 ∨ g0Sl0 + mmap63GroupsLen st0 ≤ tm0)
    (hsc_ok0 : ∀ g ∈ st0.groups, g.sc < 48 ∨ g.sc = MMAP_SC) (hz0 : ZeroMaskNoFree st0)
    (hwf0 : AllNewSlottedWf gid0 st0) (hnsb0 : NestedSlotBoundOk gid0 st0)
    (hcaps0 : DeserClassCapsOk gid0 uCap cumW cumCnt st0) (hog0 : oldSlottedGroupsLen gid0 st0 ≤ g0Sl0)
    (hma0 : ma0 ≤ st0.metaAreas.length ∧ st0.metaAreas.length ≤ ma0 + 1 + maxExtra / 101 ∧
      totalMetaWithInFlight inFlight st0 = tm0 + 101 * (st0.metaAreas.length - ma0))
    (hnd1 : (st1.groups.map GroupDesc.groupId).Nodup)
    (hnew_gid : ∀ g1 ∈ st1.groups,
      (∀ g0 ∈ st0.groups, g1.groupId ≠ g0.groupId ∨ g1.mapPages ≠ g0.mapPages) → gid0 ≤ g1.groupId) :
    (∀ g ∈ st1.groups, g.sc < 48 ∨ g.sc = MMAP_SC) ∧ AllNewSlottedWf gid0 st1 ∧
    NestedSlotBoundOk gid0 st1 ∧ DeserClassCapsOk gid0 uCap cumW cumCnt st1 ∧
    (∀ c < sc, newNestedCountAt gid0 c st1 = newNestedCountAt gid0 c st0) ∧
    oldSlottedPhys gid0 st1 = oldSlottedPhys gid0 st0 ∧
    oldMappedSlottedCnt gid0 st1 = oldMappedSlottedCnt gid0 st0 ∧
    oldSlottedGroupsLen gid0 st1 = oldSlottedGroupsLen gid0 st0 ∧
    mmap63GroupsLen st1 = mmap63GroupsLen st0 ∧
    mmap63PhysUsed st1 = mmap63PhysUsed st0 ∧
    ma0 ≤ st1.metaAreas.length ∧ st1.metaAreas.length ≤ ma0 + 1 + maxExtra / 101 ∧
    totalMetaWithInFlight inFlight st1 = tm0 + 101 * (st1.metaAreas.length - ma0) ∧
    (∀ g0 ∈ st0.groups, ∀ k (hk0 : k < g0.slots.length) cgid preq off,
      g0.slots[k]'hk0 = .nestedGroup cgid preq off →
      ∃ g1 ∈ st1.groups, g1.groupId = g0.groupId ∧
        ∃ hk1 : k < g1.slots.length, g1.slots[k]'hk1 = .nestedGroup cgid preq off) := by
  have hgrps_bd : ∀ {s : MallocngState} {k : Nat}, k ≤ 6 → oldSlottedGroupsLen gid0 s ≤ g0Sl0 →
      DeserClassCapsOk gid0 uCap cumW cumCnt s →
      maxNewSlottedGroups uCap + (mmap63GroupsLen s - m63Cnt0) + 6 ≤ maxExtra →
      (m63Cnt0 ≤ mmap63GroupsLen s ∨ g0Sl0 + mmap63GroupsLen s ≤ tm0) →
      (∀ g ∈ s.groups, g.sc < 48 ∨ g.sc = MMAP_SC) → s.groups.length + k ≤ tm0 + maxExtra :=
    fun hk hog hcap hex hm hsc => by
      have := (deserClassCapsOk_sums hcap hw_sum hcnt_sum).2.2
      have := groups_len_deser_partition (gid0 := gid0) hsc
      rcases hm with _ | _ <;> pm_omega
  induction htr generalizing inFlight with
  | @reuse sc req st st' hgrps hma hcnt =>
    obtain ⟨hop, hom, hog, hm63l, hm63p, htu, hnc, hrp, hrm, hcu, hcn, hwf⟩ := groupsSlotRel_deser_eq gid0 hgrps
    have hsc_ok1 : ∀ g ∈ st'.groups, g.sc < 48 ∨ g.sc = MMAP_SC := fun g hg => by
      obtain ⟨i, hi1, rfl⟩ := List.getElem_of_mem hg
      rw [(hgrps.2 i hi1 (hgrps.1 ▸ hi1)).2.1]; exact hsc_ok0 _ (List.getElem_mem _)
    have hnsb1 : NestedSlotBoundOk gid0 st' := fun c hc => by
      rw [hcn c, show (List.range (min c 20)).map (fun d => newNestedCountAt gid0 d st') =
        (List.range (min c 20)).map (fun d => newNestedCountAt gid0 d st) by congr 1; funext d; exact hnc d]
      exact hnsb0 c hc
    have hcaps1 : DeserClassCapsOk gid0 uCap cumW cumCnt st' := by
      obtain ⟨l1, l2, u1, u2, n1, n2, r1, r2⟩ := hcaps0
      exact ⟨l1, l2, htu ▸ u1, fun c hc => by rw [hcu c]; exact u2 c hc,
        fun c hc => by rw [hnc c]; exact n1 c hc, fun c hlo hhi => by rw [hnc c]; exact n2 c hlo hhi,
        fun c hc hf => by rw [hrp c, hrm c]; exact r1 c hc hf, fun c hc ht => by rw [hrp c, hrm c]; exact r2 c hc ht⟩
    have htm1 : totalMetaWithInFlight inFlight st' = tm0 + 101 * (st'.metaAreas.length - ma0) := by
      unfold totalMetaWithInFlight freeMetaSupply at *; have := hgrps.1; pm_omega
    refine ⟨hsc_ok1, hwf hwf0, hnsb1, hcaps1, fun c _ => hnc c, hop, hom, hog, hm63l, hm63p,
      hma ▸ hma0.1, hma ▸ hma0.2.1, htm1, fun g0 hg0 k hk0 cgid preq off hsl => ?_⟩
    obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
    have hi1 := hgrps.1.symm ▸ hi0; obtain ⟨e1, _, _, _, _, e6⟩ := hgrps.2 i hi1 hi0
    exact ⟨st'.groups[i]'hi1, List.getElem_mem hi1, e1, e6.symm ▸ hk0, by simpa [e6] using hsl⟩
  | @rootMmap sc req cnt' pgLen st st' prevGroups newG
      hsc7 hreq_sc hcnt' hmp hng hprev hgrps' hmeta hfull hgt2048 hchoice =>
    let stPrev : MallocngState := { st with groups := prevGroups }
    obtain ⟨hop, hom, hog, hm63l, hm63p, htu, hnc, hrp, hrm, hcu, hcn, hwfP⟩ :=
      groupsSlotRel_deser_eq gid0 (st0 := st) (st1 := stPrev) hprev
    obtain ⟨hpg_max, hpg_str, hpg_med⟩ := rootMmap_pgLen_props hsc7 hreq_sc hgt2048 hchoice
    obtain ⟨hng_u0, hng_n0⟩ := replicate_free_user_nested_zero cnt'
    have hgid_ng : gid0 ≤ newG.groupId := by
      rw [hgrps', List.map_append, List.map_singleton, List.nodup_append] at hnd1
      refine hnew_gid newG (by rw [hgrps']; exact List.mem_append_right _ (List.mem_singleton_self _))
        fun g0 hg0 => Or.inl fun heq => ?_
      obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
      exact hnd1.2.2 _ (List.mem_map_of_mem (List.getElem_mem (hprev.1.symm ▸ hi0))) _
        (List.mem_singleton.mpr rfl) ((hprev.2 i _ hi0).1.trans heq.symm)
    have hold_ng : isOldGrp gid0 newG = false := decide_eq_false (Nat.not_lt.mpr hgid_ng)
    have hnew_ng : isNewGrp gid0 newG = true := decide_eq_true hgid_ng
    have hne63 : (newG.sc == MMAP_SC) = false := by rw [hng.1]; unfold MMAP_SC; simp; pm_omega
    have hu0 : groupUserSlots newG = 0 := by unfold groupUserSlots; rw [hng.2.2]; exact hng_u0
    have hn0 : groupNestedSlots newG = 0 := by unfold groupNestedSlots; rw [hng.2.2]; exact hng_n0
    have hsc_ok1 : ∀ g ∈ st'.groups, g.sc < 48 ∨ g.sc = MMAP_SC := fun g hg => by
      rw [hgrps', List.mem_append] at hg
      rcases hg with hp | hn
      · obtain ⟨i, hi1, rfl⟩ := List.getElem_of_mem hp
        rw [(hprev.2 i hi1 (hprev.1 ▸ hi1)).2.1]; exact hsc_ok0 _ (List.getElem_mem _)
      · rw [List.mem_singleton.mp hn, hng.1]; exact Or.inl hsc48
    have hwf1 : AllNewSlottedWf gid0 st' := fun g hg hnew hlt => by
      rw [hgrps', List.mem_append] at hg
      rcases hg with hp | hn
      · exact hwfP hwf0 g hp hnew hlt
      · rw [List.mem_singleton.mp hn]
        refine ⟨by rw [hng.2.2, List.length_replicate]; exact hcnt'.1, fun h0 => by pm_omega,
          fun _ => ⟨by rw [hng.1]; exact hsc7.1, by rw [hmp.2, hng.1]; exact hpg_max,
            by rw [hmp.2, hng.1, hng.2.2, List.length_replicate]; exact hpg_str,
            fun hm => by rw [hmp.2, hng.1, hng.2.2, List.length_replicate]; exact hpg_med (hng.1 ▸ hm)⟩,
          fun sl hsl hns => by rw [hng.2.2] at hsl; rw [(List.mem_replicate.mp hsl).2] at hns; cases hns⟩
    have hop1 : oldSlottedPhys gid0 st' = oldSlottedPhys gid0 st := by
      unfold oldSlottedPhys; rw [hgrps', List.filter_append, filter_singleton]; simp [hold_ng]; exact hop
    have hom1 : oldMappedSlottedCnt gid0 st' = oldMappedSlottedCnt gid0 st := by
      unfold oldMappedSlottedCnt; rw [hgrps', List.filter_append, filter_singleton]; simp [hold_ng]; exact hom
    have hog1 : oldSlottedGroupsLen gid0 st' = oldSlottedGroupsLen gid0 st := by
      unfold oldSlottedGroupsLen; rw [hgrps', List.filter_append, filter_singleton]; simp [hold_ng]; exact hog
    have hm63l1 : mmap63GroupsLen st' = mmap63GroupsLen st := by
      unfold mmap63GroupsLen; rw [hgrps', List.filter_append, filter_singleton]; simp [hne63]; exact hm63l
    have hm63p1 : mmap63PhysUsed st' = mmap63PhysUsed st := by
      unfold mmap63PhysUsed; rw [hgrps', List.filter_append, filter_singleton]; simp [hne63]; exact hm63p
    have htu1 : newTotalSlottedUser gid0 st' = newTotalSlottedUser gid0 st := by
      unfold newTotalSlottedUser; rw [hgrps', List.filter_append, filter_singleton, List.map_append, List.sum_append]
      cases decide (newG.sc < 48) && isNewGrp gid0 newG <;> simp [hu0] <;> exact htu
    have hcu1 : ∀ c, newClassUserAt gid0 c st' = newClassUserAt gid0 c st := fun c => by
      unfold newClassUserAt; rw [hgrps', List.filter_append, filter_singleton, List.map_append, List.sum_append]
      cases (newG.sc == c) && isNewGrp gid0 newG <;> simp [hu0] <;> exact hcu c
    have hcn1 : ∀ c, newClassNestedSlotsAt gid0 c st' = newClassNestedSlotsAt gid0 c st := fun c => by
      unfold newClassNestedSlotsAt; rw [hgrps', List.filter_append, filter_singleton, List.map_append, List.sum_append]
      cases (newG.sc == c) && isNewGrp gid0 newG <;> simp [hn0] <;> exact hcn c
    have hnc1 : ∀ c, newNestedCountAt gid0 c st' = newNestedCountAt gid0 c st := fun c => by
      unfold newNestedCountAt; rw [hgrps', List.filter_append, filter_singleton]
      simp [beq_false_of_ne (show newG.mapPages ≠ 0 by pm_omega)]; exact hnc c
    have hnsb1 : NestedSlotBoundOk gid0 st' := fun c hc => by
      rw [hcn1 c, show (List.range (min c 20)).map (fun d => newNestedCountAt gid0 d st') =
        (List.range (min c 20)).map (fun d => newNestedCountAt gid0 d st) by congr 1; funext d; exact hnc1 d]
      exact hnsb0 c hc
    have hrp1 : ∀ c, newRootPhysAt gid0 c st' = newRootPhysAt gid0 c st + (if c = sc then pgLen else 0) := fun c => by
      conv => lhs; unfold newRootPhysAt
      rw [hgrps', List.filter_append, filter_singleton, List.map_append, List.sum_append]
      have hp_c : ((prevGroups.filter (fun g => decide (0 < g.mapPages) && (g.sc == c) && isNewGrp gid0 g)).map
          GroupDesc.physBytes).sum = newRootPhysAt gid0 c st := hrp c
      rw [hp_c]; by_cases hc : c = sc
      · subst hc; simp [hmp.1, hng.1, hnew_ng, hmp.2]
      · simp [hc, hng.1, beq_false_of_ne (Ne.symm hc)]
    have hrm1 : ∀ c, newRootMappedAt gid0 c st' = newRootMappedAt gid0 c st + (if c = sc then 1 else 0) := fun c => by
      conv => lhs; unfold newRootMappedAt
      rw [hgrps', List.filter_append, filter_singleton, List.length_append]
      have hm_c : (prevGroups.filter (fun g => decide (0 < g.mapPages) && (g.sc == c) && isNewGrp gid0 g)).length =
          newRootMappedAt gid0 c st := hrm c
      rw [hm_c]; by_cases hc : c = sc
      · subst hc; simp [hmp.1, hng.1, hnew_ng]
      · simp [hc, hng.1, beq_false_of_ne (Ne.symm hc)]
    obtain ⟨hcap_nm_sc, hcap_m_sc⟩ := rootMmap_full_caps_step hsc7 (hz0 sc hsc48 hfull) hpg_max hwf0 hnsb0 hcaps0
    have hcaps1 : DeserClassCapsOk gid0 uCap cumW cumCnt st' := by
      obtain ⟨l1, l2, u1, u2, n1, n2, r1, r2⟩ := hcaps0
      refine ⟨l1, l2, htu1 ▸ u1, fun c hc => by rw [hcu1 c]; exact u2 c hc,
        fun c hc => by rw [hnc1 c]; exact n1 c hc, fun c hlo hhi => by rw [hnc1 c]; exact n2 c hlo hhi,
        fun c hc hf => ?_, fun c hc ht => ?_⟩
      · rw [hrp1 c, hrm1 c]; by_cases heq : c = sc
        · subst heq; simp [show ¬ c < 7 by pm_omega]; exact hcap_nm_sc hf
        · simp [heq]; exact r1 c hc hf
      · rw [hrp1 c, hrm1 c]; by_cases heq : c = sc
        · subst heq; simp; exact hcap_m_sc ht
        · simp [heq]; exact r2 c hc ht
    have hgl1 : st'.groups.length = st.groups.length + 1 := by rw [hgrps', List.length_append, hprev.1]; simp
    have hmeta_ok : ma0 ≤ st'.metaAreas.length ∧ st'.metaAreas.length ≤ ma0 + 1 + maxExtra / 101 ∧
        totalMetaWithInFlight inFlight st' = tm0 + 101 * (st'.metaAreas.length - ma0) := by
      unfold totalMetaWithInFlight freeMetaSupply at hma0 ⊢
      rcases hmeta with ⟨hma_eq, hfms⟩ | ⟨hr0, ha0, hma_inc, hr1, ha1⟩
      · exact ⟨by pm_omega, by pm_omega, by pm_omega⟩
      · have hg_bd := hgrps_bd (show inFlight ≤ 6 by pm_omega) hog0 hcaps0 hextra_cap hm63_ge hsc_ok0
        rw [hr0, ha0, List.length_nil] at hma0; rw [hr1, ha1, List.length_nil, hgl1, hma_inc]
        exact ⟨by pm_omega, by pm_omega, by pm_omega⟩
    refine ⟨hsc_ok1, hwf1, hnsb1, hcaps1, fun c _ => hnc1 c, hop1, hom1, hog1, hm63l1, hm63p1,
      hmeta_ok.1, hmeta_ok.2.1, hmeta_ok.2.2, fun g0 hg0 k hk0 cgid preq off hsl => ?_⟩
    obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
    have hi1 := hprev.1.symm ▸ hi0; obtain ⟨e1, _, _, _, _, e6⟩ := hprev.2 i hi1 hi0
    exact ⟨prevGroups[i]'hi1, by rw [hgrps']; exact List.mem_append_left _ (List.getElem_mem hi1),
      e1, e6.symm ▸ hk0, by simpa [e6] using hsl⟩
  | @nested sc req cnt pSc preq pPos pIdx st st2 st3 st' pHdr3 pg' childG
      hsc_bounds hcnt_bds hcnt_eq hfit2048 hpreq hfull_sc hrel2 _ hrec _ hcommit ih =>
    obtain ⟨hg2, _, hmasks2, hmeta2⟩ := hrel2
    obtain ⟨hpPos, hpg_sc, hpIdx_lt, hpSlot, hpg_gid, hpg_sc', _, hpg_mp, _,
      hpg_slots, hch_sc, hch_mp, _, hch_slots, hgrps', hma', hcnt'⟩ := hcommit
    obtain ⟨hop20, hom20, hog20, hm63l20, hm63p20, htu20, hnc20, hrp20, hrm20, hcu20, hcn20, hwf20⟩ :=
      groupsSlotRel_deser_eq gid0 hg2
    obtain ⟨_, _, hdepth_lt⟩ := allocSlotMaxDepth_rec hsc48 hcnt_bds.1 (by pm_omega) (by pm_omega)
    have hdepth_p : allocSlotMaxDepth pSc < allocSlotMaxDepth sc := by rw [hpreq.2, hpreq.1]; exact hdepth_lt
    have hsc_ok2 : ∀ g ∈ st2.groups, g.sc < 48 ∨ g.sc = MMAP_SC := fun g hg => by
      obtain ⟨i, hi2, rfl⟩ := List.getElem_of_mem hg
      rw [(hg2.2 i hi2 (hg2.1 ▸ hi2)).2.1]; exact hsc_ok0 _ (List.getElem_mem _)
    have hz2 : ZeroMaskNoFree st2 := zeroMaskNoFree_of_groupsSlotRel hg2 hmasks2 hz0
    have hnsb2 : NestedSlotBoundOk gid0 st2 := fun c hc => by
      rw [hcn20 c, show (List.range (min c 20)).map (fun d => newNestedCountAt gid0 d st2) =
        (List.range (min c 20)).map (fun d => newNestedCountAt gid0 d st) by congr 1; funext d; exact hnc20 d]
      exact hnsb0 c hc
    have hcaps2 : DeserClassCapsOk gid0 uCap cumW cumCnt st2 := by
      obtain ⟨l1, l2, u1, u2, n1, n2, r1, r2⟩ := hcaps0
      exact ⟨l1, l2, htu20 ▸ u1, fun c hc => by rw [hcu20 c]; exact u2 c hc,
        fun c hc => by rw [hnc20 c]; exact n1 c hc, fun c hlo hhi => by rw [hnc20 c]; exact n2 c hlo hhi,
        fun c hc hf => by rw [hrp20 c, hrm20 c]; exact r1 c hc hf, fun c hc ht => by rw [hrp20 c, hrm20 c]; exact r2 c hc ht⟩
    have hma2 : ma0 ≤ st2.metaAreas.length ∧ st2.metaAreas.length ≤ ma0 + 1 + maxExtra / 101 ∧
        totalMetaWithInFlight (inFlight + 1) st2 = tm0 + 101 * (st2.metaAreas.length - ma0) := by
      unfold totalMetaWithInFlight freeMetaSupply at hma0 ⊢; have hgl2 := hg2.1
      rcases hmeta2 with ⟨hma_eq, hfms⟩ | ⟨hr0, ha0, hma_inc, hr2, ha2⟩
      · exact ⟨by pm_omega, by pm_omega, by pm_omega⟩
      · have hg_bd := hgrps_bd (show inFlight ≤ 6 by pm_omega) hog0 hcaps0 hextra_cap hm63_ge hsc_ok0
        rw [hr0, ha0, List.length_nil] at hma0; rw [hr2, ha2, List.length_nil, hgl2, hma_inc]
        exact ⟨by pm_omega, by pm_omega, by pm_omega⟩
    have hnd3 : (st3.groups.map GroupDesc.groupId).Nodup := by
      have hmap_eq := map_set_eq_of_eq st3.groups hpPos pg' GroupDesc.groupId hpg_gid
      rw [hgrps', List.map_append, hmap_eq, List.nodup_append] at hnd1; exact hnd1.1
    have hnew_gid3 : ∀ g3 ∈ st3.groups,
        (∀ g2 ∈ st2.groups, g3.groupId ≠ g2.groupId ∨ g3.mapPages ≠ g2.mapPages) → gid0 ≤ g3.groupId := by
      intro g3 hg3 hnot2
      have hnot0 : ∀ g0 ∈ st.groups, g3.groupId ≠ g0.groupId ∨ g3.mapPages ≠ g0.mapPages := fun g0 hg0 => by
        obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
        obtain ⟨e1, _, _, e4, _, _⟩ := hg2.2 i (hg2.1.symm ▸ hi0) hi0
        rcases hnot2 _ (List.getElem_mem _) with h1 | h2
        · exact Or.inl fun h => h1 (h.trans e1.symm)
        · exact Or.inr fun h => h2 (h.trans e4.symm)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg3
      by_cases hjp : j = pPos
      · subst hjp
        have hpg_in1 : pg' ∈ st'.groups := by
          rw [hgrps']; exact List.mem_append_left _ (by simpa using List.getElem_mem (show j < (st3.groups.set j pg').length by simp [hpPos]))
        have hg_pg' := hnew_gid pg' hpg_in1 fun g0 hg0 => by
          rcases hnot0 g0 hg0 with h1 | h2
          · exact Or.inl (hpg_gid.symm ▸ h1)
          · exact Or.inr (hpg_mp.symm ▸ h2)
        rwa [hpg_gid] at hg_pg'
      · have hj' : j < (st3.groups.set pPos pg').length := by simp [hj]
        have hm := List.getElem_mem hj'; rw [List.getElem_set_ne (Ne.symm hjp) hj'] at hm
        exact hnew_gid _ (by rw [hgrps']; exact List.mem_append_left _ hm) hnot0
    obtain ⟨hsc_ok3, hwf3, hnsb3, hcaps3, hlow_nc3, hop3, hom3, hog3, hm63l3, hm63p3,
        hma3_lo, hma3_hi, htm3, hnest_keep3⟩ :=
      ih (inFlight := inFlight + 1) (by pm_omega) (by pm_omega) (by rw [hm63l20]; exact hextra_cap)
        (by rw [hm63l20]; exact hm63_ge) hsc_ok2 hz2 (hwf20 hwf0) hnsb2 hcaps2
        (hog20 ▸ hog0) hma2 hnd3 hnew_gid3
    obtain ⟨hmin_cnt, hpSc_med⟩ := nested_step_props
      ⟨hsc_bounds.1, hsc_bounds.2.1, hsc_bounds.2.2.1⟩ hcnt_bds.1 hcnt_eq hfit2048 hpreq
    obtain ⟨hch_u0, hch_n0⟩ := replicate_free_user_nested_zero cnt
    have hgid_ch : gid0 ≤ childG.groupId := by
      have hmap_eq := map_set_eq_of_eq st3.groups hpPos pg' GroupDesc.groupId hpg_gid
      rw [hgrps', List.map_append, hmap_eq, List.map_singleton, List.nodup_append] at hnd1
      refine hnew_gid childG (by rw [hgrps']; exact List.mem_append_right _ (List.mem_singleton_self _))
        fun g0 hg0 => Or.inl fun heq => ?_
      obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
      obtain ⟨g3, hg3, hgid3⟩ := allocSlotStepTrace_gid_sub hrec _ (List.getElem_mem (hg2.1.symm ▸ hi0))
      exact hnd1.2.2 _ (List.mem_map_of_mem hg3) _ (List.mem_singleton.mpr rfl)
        (hgid3.trans ((hg2.2 i _ hi0).1.trans heq.symm))
    have hpSlot_eq : (st3.groups[pPos]'hpPos).slots[pIdx]'hpIdx_lt = .free pHdr3 := by
      rw [List.getElem?_eq_getElem hpIdx_lt] at hpSlot; injection hpSlot
    obtain ⟨hpg_u_eq, hpg_n_inc⟩ := filter_len_set_free_to_nested hpIdx_lt hpSlot_eq
      (v := .nestedGroup st3.nextGroupId ((st3.groups[pPos]'hpPos).stride - 4) 0) rfl rfl
    have hpg_gu : groupUserSlots pg' = groupUserSlots (st3.groups[pPos]'hpPos) := by
      unfold groupUserSlots; rw [hpg_slots]; exact hpg_u_eq
    have hpg_gn : groupNestedSlots pg' = groupNestedSlots (st3.groups[pPos]'hpPos) + 1 := by
      unfold groupNestedSlots; rw [hpg_slots]; exact hpg_n_inc
    have hold_ch : isOldGrp gid0 childG = false := decide_eq_false (Nat.not_lt.mpr hgid_ch)
    have hnew_ch : isNewGrp gid0 childG = true := decide_eq_true hgid_ch
    have hne63 : (childG.sc == MMAP_SC) = false := by rw [hch_sc]; unfold MMAP_SC; simp; pm_omega
    have hu0 : groupUserSlots childG = 0 := by unfold groupUserSlots; rw [hch_slots]; exact hch_u0
    have hn0 : groupNestedSlots childG = 0 := by unfold groupNestedSlots; rw [hch_slots]; exact hch_n0
    have hsc_ok1 : ∀ g ∈ st'.groups, g.sc < 48 ∨ g.sc = MMAP_SC := fun g hg => by
      rw [hgrps', List.mem_append] at hg
      rcases hg with hs | hc
      · rcases List.mem_or_eq_of_mem_set hs with hm | rfl
        · exact hsc_ok3 g hm
        · rw [hpg_sc', hpg_sc]; exact Or.inl (by pm_omega)
      · rw [List.mem_singleton.mp hc, hch_sc]; exact Or.inl hsc48
    have hwf1 : AllNewSlottedWf gid0 st' := fun g hg hnew hlt => by
      rw [hgrps', List.mem_append] at hg
      rcases hg with hs | hc
      · rcases List.mem_or_eq_of_mem_set hs with hm | rfl
        · exact hwf3 g hm hnew hlt
        · have hpG_wf := hwf3 _ (List.getElem_mem hpPos) (by unfold isNewGrp at hnew ⊢; rwa [← hpg_gid]) (by pm_omega)
          refine ⟨by rw [hpg_slots, List.length_set]; exact hpG_wf.1,
            fun h0 => by rw [hpg_sc', hpg_slots, List.length_set]; exact hpG_wf.2.1 (hpg_mp ▸ h0),
            fun hpos => by unfold GroupDesc.physBytes; rw [hpg_mp, hpg_sc', hpg_slots, List.length_set]; exact hpG_wf.2.2.1 (hpg_mp ▸ hpos),
            fun _ _ _ => by rw [hpg_sc', hpg_sc]; exact hpSc_med⟩
      · rw [List.mem_singleton.mp hc]
        refine ⟨by rw [hch_slots, List.length_replicate]; pm_omega,
          fun _ => ⟨by rw [hch_sc]; exact hsc_bounds.1, by rw [hch_sc]; exact hsc_bounds.2.1,
            by rw [hch_sc]; exact hsc_bounds.2.2.1, by rw [hch_sc, hch_slots, List.length_replicate]; exact hmin_cnt⟩,
          fun _ => by pm_omega,
          fun sl hsl hn => by rw [hch_slots] at hsl; rw [(List.mem_replicate.mp hsl).2] at hn; cases hn⟩
    have hop1 : oldSlottedPhys gid0 st' = oldSlottedPhys gid0 st := by
      unfold oldSlottedPhys; rw [hgrps', List.filter_append, filter_singleton, List.map_append, List.sum_append,
        set_filter_sum_eq st3.groups hpPos pg' _ _ (by unfold isOldGrp; rw [hpg_sc', hpg_gid])
          (by unfold GroupDesc.physBytes; rw [hpg_mp])]; simp [hold_ch]; exact hop3.trans hop20
    have hom1 : oldMappedSlottedCnt gid0 st' = oldMappedSlottedCnt gid0 st := by
      unfold oldMappedSlottedCnt; rw [hgrps', List.filter_append, filter_singleton, List.length_append,
        set_filter_len_eq st3.groups hpPos pg' _ (by unfold isOldGrp; rw [hpg_sc', hpg_mp, hpg_gid])]
      simp [hold_ch]; exact hom3.trans hom20
    have hog1 : oldSlottedGroupsLen gid0 st' = oldSlottedGroupsLen gid0 st := by
      unfold oldSlottedGroupsLen; rw [hgrps', List.filter_append, filter_singleton, List.length_append,
        set_filter_len_eq st3.groups hpPos pg' _ (by unfold isOldGrp; rw [hpg_sc', hpg_gid])]
      simp [hold_ch]; exact hog3.trans hog20
    have hm63l1 : mmap63GroupsLen st' = mmap63GroupsLen st := by
      unfold mmap63GroupsLen; rw [hgrps', List.filter_append, filter_singleton, List.length_append,
        set_filter_len_eq st3.groups hpPos pg' _ (by rw [hpg_sc'])]
      simp [hne63]; exact hm63l3.trans hm63l20
    have hm63p1 : mmap63PhysUsed st' = mmap63PhysUsed st := by
      unfold mmap63PhysUsed; rw [hgrps', List.filter_append, filter_singleton, List.map_append, List.sum_append,
        set_filter_sum_eq st3.groups hpPos pg' _ _ (by rw [hpg_sc']) (by unfold GroupDesc.physBytes; rw [hpg_mp])]
      simp [hne63]; exact hm63p3.trans hm63p20
    have htu3' : newTotalSlottedUser gid0 st' = newTotalSlottedUser gid0 st3 := by
      unfold newTotalSlottedUser; rw [hgrps', List.filter_append, filter_singleton, List.map_append, List.sum_append,
        set_filter_sum_eq st3.groups hpPos pg' _ _ (by unfold isNewGrp; rw [hpg_sc', hpg_gid]) hpg_gu]
      cases decide (childG.sc < 48) && isNewGrp gid0 childG <;> simp [hu0]
    have hcu3' : ∀ c, newClassUserAt gid0 c st' = newClassUserAt gid0 c st3 := fun c => by
      unfold newClassUserAt; rw [hgrps', List.filter_append, filter_singleton, List.map_append, List.sum_append,
        set_filter_sum_eq st3.groups hpPos pg' _ _ (by unfold isNewGrp; rw [hpg_sc', hpg_gid]) hpg_gu]
      cases (childG.sc == c) && isNewGrp gid0 childG <;> simp [hu0]
    have hrp3' : ∀ c, newRootPhysAt gid0 c st' = newRootPhysAt gid0 c st3 := fun c => by
      unfold newRootPhysAt; rw [hgrps', List.filter_append, filter_singleton, List.map_append, List.sum_append,
        set_filter_sum_eq st3.groups hpPos pg' _ _ (by unfold isNewGrp; rw [hpg_mp, hpg_sc', hpg_gid])
          (by unfold GroupDesc.physBytes; rw [hpg_mp])]; simp [hch_mp]
    have hrm3' : ∀ c, newRootMappedAt gid0 c st' = newRootMappedAt gid0 c st3 := fun c => by
      unfold newRootMappedAt; rw [hgrps', List.filter_append, filter_singleton, List.length_append,
        set_filter_len_eq st3.groups hpPos pg' _ (by unfold isNewGrp; rw [hpg_mp, hpg_sc', hpg_gid])]; simp [hch_mp]
    have hnc3' : ∀ c, newNestedCountAt gid0 c st' = newNestedCountAt gid0 c st3 + (if c = sc then 1 else 0) := fun c => by
      unfold newNestedCountAt; rw [hgrps', List.filter_append, filter_singleton, List.length_append,
        set_filter_len_eq st3.groups hpPos pg' _ (by unfold isNewGrp; rw [hpg_mp, hpg_sc', hpg_gid])]
      by_cases hc : c = sc
      · subst hc; simp [hch_mp, hch_sc, hnew_ch]
      · simp [hc, hch_mp, hch_sc, beq_false_of_ne (Ne.symm hc)]
    have hnsb1 : NestedSlotBoundOk gid0 st' := fun c hc48 => by
      have hcn_le : newClassNestedSlotsAt gid0 c st' ≤ newClassNestedSlotsAt gid0 c st3 + (if pSc = c then 1 else 0) := by
        unfold newClassNestedSlotsAt; rw [hgrps', List.filter_append, filter_singleton, List.map_append, List.sum_append]
        have hset := set_nested_step gid0 st3.groups hpPos pg' c hpg_gid hpg_sc' hpg_gn
        rw [hpg_sc] at hset
        cases (childG.sc == c) && isNewGrp gid0 childG <;>
          simp only [Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil,
            List.map_singleton, List.sum_singleton, hn0, Nat.add_zero] <;>
          (by_cases heq : pSc = c <;> simp [heq] at hset ⊢ <;> pm_omega)
      have h3 := hnsb3 c hc48
      by_cases heq : pSc = c
      · subst heq
        have := range_sum_inc_at (fun d => newNestedCountAt gid0 d st3) (fun d => newNestedCountAt gid0 d st')
          (n := min pSc 20) (sc := sc) (by pm_omega) (by rw [hnc3' sc]; simp) (fun d hd => by rw [hnc3' d]; simp [hd])
        simp only [↓reduceIte] at hcn_le; pm_omega
      · have := sum_le_of_pt (List.range (min c 20)) (fun d => newNestedCountAt gid0 d st3)
          (fun d => newNestedCountAt gid0 d st') fun d _ => by rw [hnc3' d]; pm_omega
        simp only [heq, ↓reduceIte, Nat.add_zero] at hcn_le; pm_omega
    have hnest_sc_bd : newNestedCountAt gid0 sc st3 + 1 ≤ maxNestedCount uCap sc := by
      rw [hlow_nc3 sc hsc_bounds.2.2.2.1, hnc20 sc]
      exact nested_full_count_lt ⟨hsc_bounds.1, hsc_bounds.2.1, hsc_bounds.2.2.1⟩
        (hz0 sc hsc48 hfull_sc) hwf0 hnsb0 hcaps0
    have hcaps1 : DeserClassCapsOk gid0 uCap cumW cumCnt st' := by
      obtain ⟨l1, l2, u1, u2, n1, n2, r1, r2⟩ := hcaps3
      refine ⟨l1, l2, htu3' ▸ u1, fun c hc => by rw [hcu3' c]; exact u2 c hc,
        fun c hc => by
          rw [hnc3' c]
          by_cases heq : c = sc
          · subst heq; simpa using hnest_sc_bd
          · simp [heq]; exact n1 c hc,
        fun c hlo hhi => by rw [hnc3' c]; simp [show c ≠ sc by pm_omega]; exact n2 c hlo hhi,
        fun c hc hf => by rw [hrp3' c, hrm3' c]; exact r1 c hc hf,
        fun c hc ht => by rw [hrp3' c, hrm3' c]; exact r2 c hc ht⟩
    have htm1 : totalMetaWithInFlight inFlight st' = tm0 + 101 * (st'.metaAreas.length - ma0) := by
      unfold totalMetaWithInFlight freeMetaSupply at htm3 ⊢
      have : st'.groups.length = st3.groups.length + 1 := by rw [hgrps', List.length_append, List.length_set]; simp
      rw [this, hma']; pm_omega
    refine ⟨hsc_ok1, hwf1, hnsb1, hcaps1,
      fun c hc => by rw [hnc3' c]; simp [show c ≠ sc by pm_omega, hlow_nc3 c (by pm_omega), hnc20 c],
      hop1, hom1, hog1, hm63l1, hm63p1, hma' ▸ hma3_lo, hma' ▸ hma3_hi, htm1,
      fun g0 hg0 k hk0 cgid preq' off' hsl => ?_⟩
    obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
    have hi2 := hg2.1.symm ▸ hi0; obtain ⟨e1, _, _, _, _, e6⟩ := hg2.2 i hi2 hi0
    obtain ⟨g3, hg3, hgid3, hk3, hsl3⟩ := hnest_keep3 _ (List.getElem_mem hi2) k (e6.symm ▸ hk0)
      cgid preq' off' (by simpa [e6] using hsl)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg3
    by_cases hjp : j = pPos
    · subst hjp
      have hne_k : k ≠ pIdx := fun heq => by subst heq; rw [hpSlot_eq] at hsl3; cases hsl3
      have hj' : j < (st3.groups.set j pg').length := by simp [hj]
      have hm := List.getElem_mem hj'; rw [List.getElem_set_self hj'] at hm
      exact ⟨pg', by rw [hgrps']; exact List.mem_append_left _ hm, hpg_gid.trans (hgid3.trans e1),
        by rw [hpg_slots, List.length_set]; exact hk3, by simp [hpg_slots, List.getElem_set_ne (Ne.symm hne_k), hsl3]⟩
    · have hj' : j < (st3.groups.set pPos pg').length := by simp [hj]
      have hm := List.getElem_mem hj'; rw [List.getElem_set_ne (Ne.symm hjp) hj'] at hm
      exact ⟨st3.groups[j]'hj, by rw [hgrps']; exact List.mem_append_left _ hm, hgid3.trans e1, hk3, hsl3⟩

/-! ## 3. `DeserPoolPred`, Monotonicity, Floor Bound, & Initialization -/

private theorem phys_deser_partition {gid0 : Nat} {st : MallocngState}
    (hsc_ok : ∀ g ∈ st.groups, g.sc < 48 ∨ g.sc = MMAP_SC) :
    (st.groups.map GroupDesc.physBytes).sum =
      oldSlottedPhys gid0 st + newSlottedPhysSum gid0 st + mmap63PhysUsed st := by
  unfold oldSlottedPhys newSlottedPhysSum mmap63PhysUsed
  generalize st.groups = gs at hsc_ok ⊢
  induction gs with
  | nil => rfl
  | cons g _ ih =>
    have iht := ih fun x hx => hsc_ok x (List.mem_cons_of_mem _ hx)
    rcases hsc_ok g List.mem_cons_self with hlt | h63
    · have hn63 : (g.sc == MMAP_SC) = false := beq_false_of_ne (by unfold MMAP_SC; pm_omega)
      by_cases hold : g.groupId < gid0
      · simp [hlt, show isOldGrp gid0 g = true from decide_eq_true hold,
          show isNewGrp gid0 g = false from decide_eq_false (by pm_omega), hn63]; pm_omega
      · by_cases hmp : 0 < g.mapPages
        · simp [hlt, hmp, show isOldGrp gid0 g = false from decide_eq_false hold,
            show isNewGrp gid0 g = true from decide_eq_true (by pm_omega), hn63]; pm_omega
        · have hpb0 : g.physBytes = 0 := by unfold GroupDesc.physBytes; pm_omega
          simp [hlt, hmp, show isOldGrp gid0 g = false from decide_eq_false hold,
            show isNewGrp gid0 g = true from decide_eq_true (by pm_omega), hn63, hpb0]; pm_omega
    · simp [h63, (by decide : decide (MMAP_SC < 48) = false)]; pm_omega

private theorem mapped_deser_le {gid0 : Nat} {st : MallocngState}
    (hsc_ok : ∀ g ∈ st.groups, g.sc < 48 ∨ g.sc = MMAP_SC) :
    mappedGroupCount st ≤ oldMappedSlottedCnt gid0 st + newSlottedRootsLen gid0 st + mmap63GroupsLen st := by
  unfold mappedGroupCount oldMappedSlottedCnt newSlottedRootsLen mmap63GroupsLen
  generalize st.groups = gs at hsc_ok ⊢
  induction gs with
  | nil => exact Nat.le_refl 0
  | cons g _ ih =>
    have iht := ih fun x hx => hsc_ok x (List.mem_cons_of_mem _ hx)
    rcases hsc_ok g List.mem_cons_self with hlt | h63
    · have hn63 : (g.sc == MMAP_SC) = false := beq_false_of_ne (by unfold MMAP_SC; pm_omega)
      by_cases hmp : 0 < g.mapPages
      · by_cases hold : g.groupId < gid0
        · simp [hlt, hmp, show isOldGrp gid0 g = true from decide_eq_true hold,
            show isNewGrp gid0 g = false from decide_eq_false (by pm_omega), hn63]; pm_omega
        · simp [hlt, hmp, show isOldGrp gid0 g = false from decide_eq_false hold,
            show isNewGrp gid0 g = true from decide_eq_true (by pm_omega), hn63]; pm_omega
      · simp [hmp, hn63]; pm_omega
    · by_cases hmp : 0 < g.mapPages <;> simp [hmp, h63, (by decide : decide (MMAP_SC < 48) = false)] <;> pm_omega

private theorem mapped_deser_eq_of_inv {gid0 : Nat} {st : MallocngState} (hinv : MallocngStateInv st) :
    mappedGroupCount st = oldMappedSlottedCnt gid0 st + newSlottedRootsLen gid0 st + mmap63GroupsLen st := by
  have hgw := (mallocngStateInv_group_props hinv).1
  unfold mappedGroupCount oldMappedSlottedCnt newSlottedRootsLen mmap63GroupsLen
  suffices ∀ gs : List GroupDesc, (∀ g ∈ gs, g ∈ st.groups) →
      (gs.filter (fun g => decide (0 < g.mapPages))).length =
        (gs.filter (fun g => decide (g.sc < 48) && decide (0 < g.mapPages) && isOldGrp gid0 g)).length +
        (gs.filter (fun g => decide (0 < g.mapPages) && isNewGrp gid0 g && decide (g.sc < 48))).length +
        (gs.filter (fun g => g.sc == MMAP_SC)).length from this st.groups fun _ h => h
  intro gs hsub; induction gs with
  | nil => rfl
  | cons g _ ih =>
    have iht := ih fun x hx => hsub x (List.mem_cons_of_mem _ hx)
    have hg_wf := hgw g (hsub g List.mem_cons_self)
    rcases hg_wf.2.2.2.2.2.2.2.2.1 with hlt | h63
    · have hn63 : (g.sc == MMAP_SC) = false := beq_false_of_ne (by unfold MMAP_SC; pm_omega)
      by_cases hmp : 0 < g.mapPages
      · by_cases hold : g.groupId < gid0
        · simp [hlt, hmp, show isOldGrp gid0 g = true from decide_eq_true hold,
            show isNewGrp gid0 g = false from decide_eq_false (by pm_omega), hn63]; pm_omega
        · simp [hlt, hmp, show isOldGrp gid0 g = false from decide_eq_false hold,
            show isNewGrp gid0 g = true from decide_eq_true (by pm_omega), hn63]; pm_omega
      · simp [hmp, hn63]; pm_omega
    · have hmp : 0 < g.mapPages := (hg_wf.2.2.2.2.2.2.2.2.2.1 h63).2.1
      simp [hmp, h63, (by decide : decide (MMAP_SC < 48) = false)]; pm_omega

@[expose] def DeserPoolPred (gid0 uCap wCap maxExtra paFloor saFloor
    remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt : Nat) :
    HeapStatePred :=
  fun st pa pe sa se =>
    Gib2IfacePred st pa pe sa se ∧
    gid0 ≤ st.nextGroupId ∧
    (∀ g ∈ st.groups, g.sc < 48 ∨ g.sc = MMAP_SC) ∧
    OldParentClosed gid0 st ∧
    AllNewSlottedWf gid0 st ∧
    ∃ (ma0 tm0 g0Sl0 oldPhys0 oldMap0 m63Phys0 m63Cnt0 usedSlack : Nat)
      (cumW cumCnt : List Nat),
      g0Sl0 + m63Cnt0 ≤ tm0 ∧
      ma0 ≤ st.metaAreas.length ∧
      st.metaAreas.length ≤ ma0 + 1 + maxExtra / 101 ∧
      totalMetaSlots st = tm0 + 101 * (st.metaAreas.length - ma0) ∧
      oldSlottedGroupsLen gid0 st ≤ g0Sl0 ∧
      oldSlottedPhys gid0 st ≤ oldPhys0 ∧
      oldMappedSlottedCnt gid0 st ≤ oldMap0 ∧
      mmap63PhysUsed st ≤ m63Phys0 + liveMmapPhys + usedSlack ∧
      mmap63GroupsLen st ≤ m63Cnt0 + liveMmapCnt ∧
      maxNewSlottedGroups uCap + (liveMmapCnt + remMmapCnt) + 6 ≤ maxExtra ∧
      cumW.sum + remW ≤ wCap ∧
      cumCnt.sum + remCnt ≤ uCap ∧
      DeserClassCapsOk gid0 uCap cumW cumCnt st ∧
      (4096 * ma0 + oldPhys0 + m63Phys0) + paFloor +
        (4096 * (1 + maxExtra / 101) + maxNewSlottedPhys uCap wCap +
          liveMmapPhys + remMmapPhys + usedSlack + remSlack) ≤
        heapPhysUsed st + pa + pe ∧
      (2 * ma0 + 2 * oldMap0 + 2 * m63Cnt0) + saFloor +
        (2 * (1 + maxExtra / 101) + 2 * maxNewSlottedRoots uCap +
          2 * (liveMmapCnt + remMmapCnt)) ≤
        heapSlotsUsed st + sa + se

theorem deserPoolPred_slot_bound {gid0 uCap wCap maxExtra paFloor saFloor
    remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt : Nat}
    {st : MallocngState} {pa pe sa se : Nat}
    (hP : DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt st pa pe sa se) :
    pa ≤ VaGranularity.slotBytes .gib2 := gib2IfacePred_slot_bound hP.1

theorem deserPoolPred_shiftMono (gid0 uCap wCap maxExtra paFloor saFloor
    remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt : Nat) :
    (DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt).ShiftMono := by
  refine HeapStatePred.ShiftMono.mk ?_
  intro st pa1 pa2 pe1 sa1 sa2 se1 hpa hsa ⟨hgib, hgid, hsc, hopc, hwf,
    ma0, tm0, g0Sl0, oldPhys0, oldMap0, m63Phys0, m63Cnt0, usedSlack, cumW, cumCnt,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hc, hp, hs⟩
  exact ⟨by unfold Gib2IfacePred at hgib ⊢; pm_omega, hgid, hsc, hopc, hwf,
    ma0, tm0, g0Sl0, oldPhys0, oldMap0, m63Phys0, m63Cnt0, usedSlack,
    cumW, cumCnt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hc, by pm_omega, by pm_omega⟩

theorem deserPoolPred_mono {gid0 uCap wCap maxExtra paFloor1 paFloor2 saFloor1 saFloor2
    remW1 remW2 remCnt1 remCnt2 remSlack1 remSlack2
    liveMmapPhys remMmapPhys1 remMmapPhys2 liveMmapCnt remMmapCnt1 remMmapCnt2 : Nat}
    {st : MallocngState} {pa pe sa se : Nat}
    (hpfl : paFloor2 ≤ paFloor1) (hsfl : saFloor2 ≤ saFloor1)
    (hw : remW2 ≤ remW1) (hcnt : remCnt2 ≤ remCnt1) (hsl : remSlack2 ≤ remSlack1)
    (hmp : remMmapPhys2 ≤ remMmapPhys1) (hmc : remMmapCnt2 ≤ remMmapCnt1)
    (hP : DeserPoolPred gid0 uCap wCap maxExtra paFloor1 saFloor1
      remW1 remCnt1 remSlack1 liveMmapPhys remMmapPhys1 liveMmapCnt remMmapCnt1 st pa pe sa se) :
    DeserPoolPred gid0 uCap wCap maxExtra paFloor2 saFloor2
      remW2 remCnt2 remSlack2 liveMmapPhys remMmapPhys2 liveMmapCnt remMmapCnt2 st pa pe sa se := by
  obtain ⟨hgib, hgid, hsc, hopc, hwf, ma0, tm0, g0Sl0, oldPhys0, oldMap0, m63Phys0, m63Cnt0, usedSlack,
    cumW, cumCnt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hc, hp, hs⟩ := hP
  exact ⟨hgib, hgid, hsc, hopc, hwf, ma0, tm0, g0Sl0, oldPhys0, oldMap0, m63Phys0, m63Cnt0, usedSlack,
    cumW, cumCnt, h1, h2, h3, h4, h5, h6, h7, h8, h9, by pm_omega, by pm_omega, by pm_omega, hc, by pm_omega, by pm_omega⟩

theorem deserPoolPred_pe_se_floor {gid0 uCap wCap maxExtra paFloor saFloor
    remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt : Nat}
    {st : MallocngState} {pa pe sa se : Nat}
    (hP : DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt st pa pe sa se) :
    paFloor + remMmapPhys + remSlack ≤ pa + pe ∧ saFloor + 2 * remMmapCnt ≤ sa + se := by
  obtain ⟨_, _, hsc_ok, _, _, ma0, _, _, oldPhys0, oldMap0, m63Phys0, m63Cnt0, usedSlack,
    cumW, cumCnt, _, _, hma_hi, _, _, hop_le, hom_le, hm63p_le, hm63c_le, _, hw_sum, hcnt_sum,
    hcaps, hp, hs⟩ := hP
  obtain ⟨hnp_le, hnr_le, _⟩ := deserClassCapsOk_sums (wCap := wCap) hcaps (by pm_omega) (by pm_omega)
  have hphys_eq : heapPhysUsed st =
      4096 * st.metaAreas.length + (oldSlottedPhys gid0 st + newSlottedPhysSum gid0 st + mmap63PhysUsed st) := by
    unfold heapPhysUsed; rw [phys_deser_partition hsc_ok]
  have hslots_le : heapSlotsUsed st ≤
      2 * st.metaAreas.length + 2 * (oldMappedSlottedCnt gid0 st + newSlottedRootsLen gid0 st + mmap63GroupsLen st) := by
    have := mapped_deser_le (gid0 := gid0) hsc_ok; unfold heapSlotsUsed; pm_omega
  exact ⟨by pm_omega, by pm_omega⟩

theorem deserPoolPred_init (uCap wCap maxExtra paFloor saFloor remSlack remMmapPhys remMmapCnt : Nat)
    {st : MallocngState} {pa pe sa se : Nat}
    (hinv : MallocngStateInv st) (hgib : Gib2IfacePred st pa pe sa se)
    (hextra : maxNewSlottedGroups uCap + remMmapCnt + 6 ≤ maxExtra)
    (hphys_in : paFloor + (4096 * (1 + maxExtra / 101) + maxNewSlottedPhys uCap wCap + remMmapPhys + remSlack) ≤ pa + pe)
    (hslots_in : saFloor + (2 * (1 + maxExtra / 101) + 2 * maxNewSlottedRoots uCap + 2 * remMmapCnt) ≤ sa + se) :
    DeserPoolPred st.nextGroupId uCap wCap maxExtra paFloor saFloor
      wCap uCap remSlack 0 remMmapPhys 0 remMmapCnt st pa pe sa se := by
  let gid0 := st.nextGroupId
  have hgw := (mallocngStateInv_group_props hinv).1
  have hlt_gid0 : ∀ g ∈ st.groups, g.groupId < gid0 := fun g hg => (hgw g hg).1
  have hnew_f : ∀ g ∈ st.groups, isNewGrp gid0 g = false := fun g hg => decide_eq_false (Nat.not_le.mpr (hlt_gid0 g hg))
  have hsc_ok : ∀ g ∈ st.groups, g.sc < 48 ∨ g.sc = MMAP_SC := fun g hg => (hgw g hg).2.2.2.2.2.2.2.2.1
  have hopc : OldParentClosed gid0 st := fun g hg _ pid pidx hps => by
    obtain ⟨pg, hpg, hpg_id, _⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g hg pid pidx hps
    rw [← hpg_id]; exact hlt_gid0 pg hpg
  have hflt_nil : ∀ p : GroupDesc → Bool, (∀ g ∈ st.groups, p g = false) → st.groups.filter p = [] :=
    fun p hp => List.filter_eq_nil_iff.mpr fun g hg => by simp [hp g hg]
  have htu0 : newTotalSlottedUser gid0 st = 0 := by unfold newTotalSlottedUser; rw [hflt_nil _ fun g hg => by simp [hnew_f g hg]]; rfl
  have hcu0 : ∀ c, newClassUserAt gid0 c st = 0 := fun c => by unfold newClassUserAt; rw [hflt_nil _ fun g hg => by simp [hnew_f g hg]]; rfl
  have hnc0 : ∀ c, newNestedCountAt gid0 c st = 0 := fun c => by unfold newNestedCountAt; rw [hflt_nil _ fun g hg => by simp [hnew_f g hg]]; rfl
  have hrp0 : ∀ c, newRootPhysAt gid0 c st = 0 := fun c => by unfold newRootPhysAt; rw [hflt_nil _ fun g hg => by simp [hnew_f g hg]]; rfl
  have hrm0 : ∀ c, newRootMappedAt gid0 c st = 0 := fun c => by unfold newRootMappedAt; rw [hflt_nil _ fun g hg => by simp [hnew_f g hg]]; rfl
  have hnp0 : newSlottedPhysSum gid0 st = 0 := by unfold newSlottedPhysSum; rw [hflt_nil _ fun g hg => by simp [hnew_f g hg]]; rfl
  have hnr0 : newSlottedRootsLen gid0 st = 0 := by unfold newSlottedRootsLen; rw [hflt_nil _ fun g hg => by simp [hnew_f g hg]]; rfl
  have hng0 : newSlottedGroupsLen gid0 st = 0 := by unfold newSlottedGroupsLen; rw [hflt_nil _ fun g hg => by simp [hnew_f g hg]]; rfl
  have hgl_part : oldSlottedGroupsLen gid0 st + mmap63GroupsLen st ≤ totalMetaSlots st := by
    unfold totalMetaSlots freeMetaSupply; have := groups_len_deser_partition (gid0 := gid0) hsc_ok; pm_omega
  refine ⟨hgib, Nat.le_refl _, hsc_ok, hopc, (fun g hg hnew _ => by rw [hnew_f g hg] at hnew; cases hnew),
    st.metaAreas.length, totalMetaSlots st, oldSlottedGroupsLen gid0 st,
    oldSlottedPhys gid0 st, oldMappedSlottedCnt gid0 st, mmap63PhysUsed st, mmap63GroupsLen st, 0,
    List.replicate 48 0, List.replicate 48 0, hgl_part, Nat.le_refl _, by pm_omega, by pm_omega,
    Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by pm_omega, by pm_omega, by pm_omega, by simp, by simp, ?_, ?_, ?_⟩
  · exact ⟨by simp, by simp, by rw [htu0]; exact Nat.zero_le _,
      fun c _ => by rw [hcu0 c]; simp, fun c _ => by rw [hnc0 c]; exact Nat.zero_le _,
      fun c _ _ => hnc0 c, fun c _ _ => by rw [hrp0 c, hrm0 c]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩,
      fun c _ _ => by rw [hrp0 c, hrm0 c]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩⟩
  · have : heapPhysUsed st = 4096 * st.metaAreas.length +
        (oldSlottedPhys gid0 st + newSlottedPhysSum gid0 st + mmap63PhysUsed st) := by
      unfold heapPhysUsed; rw [phys_deser_partition hsc_ok]
    pm_omega
  · have := mapped_deser_eq_of_inv (gid0 := gid0) hinv; unfold heapSlotsUsed; pm_omega

/-! ## 4. Slotted Growth, `MMAP_SC`, `free`, In-Place, & `mremap` Conservation -/

theorem oldParentClosed_of_commit_trace {gid0 gPos req off : Nat} {st0 st' st1 : MallocngState}
    {hdr3 : Option (BitVec 8 × BitVec 16)}
    (hgPos : gPos < st'.groups.length)
    (hidx : ctz32Pure (st'.groups[gPos]'hgPos).availMask < (st'.groups[gPos]'hgPos).slots.length)
    (hsl_free : (st'.groups[gPos]'hgPos).slots[ctz32Pure (st'.groups[gPos]'hgPos).availMask]'hidx = .free hdr3)
    (hinv0 : MallocngStateInv st0) (hinv1 : MallocngStateInv st1) (hgid0 : gid0 ≤ st0.nextGroupId)
    (hopc0 : OldParentClosed gid0 st0)
    (hgrel : ∀ g1 ∈ st'.groups, (∃ g0 ∈ st0.groups, g1.groupId = g0.groupId ∧ g1.mapPages = g0.mapPages) ∨
      st0.nextGroupId ≤ g1.groupId)
    (hnest_keep : ∀ g0 ∈ st0.groups, ∀ k (hk0 : k < g0.slots.length) cgid preq off0,
      g0.slots[k]'hk0 = .nestedGroup cgid preq off0 →
      ∃ g1 ∈ st'.groups, g1.groupId = g0.groupId ∧
        ∃ hk1 : k < g1.slots.length, g1.slots[k]'hk1 = .nestedGroup cgid preq off0)
    (hst1 : st1 = commitUserAllocState st' gPos { st'.groups[gPos]'hgPos with
      availMask := popLowestBit32 (st'.groups[gPos]'hgPos).availMask
      slots := (st'.groups[gPos]'hgPos).slots.set (ctz32Pure (st'.groups[gPos]'hgPos).availMask)
        (.userAlloc st'.nextAllocId req off) }) :
    OldParentClosed gid0 st1 := fun g'' hg'' hlt_id pid pidx hps => by
  have hg''_mp0 : g''.mapPages = 0 := by
    have hiff := ((mallocngStateInv_group_props hinv1).1 g'' hg'').2.2.2.2.2.2.2.2.2.2.1
    rw [hps] at hiff; simp at hiff; pm_omega
  have hg'_in : ∃ g1 ∈ st'.groups, g1.groupId = g''.groupId ∧ g1.mapPages = g''.mapPages := by
    rw [hst1] at hg''; dsimp only [commitUserAllocState] at hg''
    rcases List.mem_or_eq_of_mem_set hg'' with hm | rfl
    · exact ⟨g'', hm, rfl, rfl⟩
    · exact ⟨st'.groups[gPos]'hgPos, List.getElem_mem hgPos, rfl, rfl⟩
  obtain ⟨g1, hg1, hid1, hmp1⟩ := hg'_in
  rcases hgrel g1 hg1 with ⟨g0, hg0, e1, e4⟩ | hge
  · have hps0_ne : g0.parentSlot ≠ none := fun hn => by
      have := ((mallocngStateInv_group_props hinv0).1 g0 hg0).2.2.2.2.2.2.2.2.2.2.1.mp hn; pm_omega
    obtain ⟨⟨pid0, pidx0⟩, hps0⟩ := Option.ne_none_iff_exists'.mp hps0_ne
    have hpid0_lt := hopc0 g0 hg0 (by pm_omega) pid0 pidx0 hps0
    obtain ⟨pg0, hpg0, hpg0_id, hk0, preq0, off0, hsl0⟩ :=
      hinv0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g0 hg0 pid0 pidx0 hps0
    obtain ⟨pg1, hpg1, hpg1_id, hk1, hsl1⟩ := hnest_keep pg0 hpg0 pidx0 hk0 g0.groupId preq0 off0 hsl0
    obtain ⟨j1, hj1, rfl⟩ := List.getElem_of_mem hpg1
    have hj2 : j1 < st1.groups.length := by rw [hst1]; dsimp only [commitUserAllocState]; rw [List.length_set]; exact hj1
    have hpg2_info : (st1.groups[j1]'hj2).groupId = pid0 ∧
        ∃ hk2 : pidx0 < (st1.groups[j1]'hj2).slots.length,
          (st1.groups[j1]'hj2).slots[pidx0]'hk2 = .nestedGroup g''.groupId preq0 off0 := by
      have hcg_eq : g0.groupId = g''.groupId := by pm_omega
      by_cases hjp : j1 = gPos
      · subst hjp
        have hne_idx : pidx0 ≠ ctz32Pure (st'.groups[j1]'hgPos).availMask := fun heq => by
          subst heq; rw [hsl_free] at hsl1; cases hsl1
        simp only [hst1, commitUserAllocState, List.getElem_set_self]
        exact ⟨hpg1_id.trans hpg0_id, by rw [List.length_set]; exact hk1,
          by rw [List.getElem_set_ne (Ne.symm hne_idx), ← hcg_eq]; exact hsl1⟩
      · simp only [hst1, commitUserAllocState, List.getElem_set_ne (Ne.symm hjp)]
        exact ⟨hpg1_id.trans hpg0_id, hk1, hcg_eq ▸ hsl1⟩
    obtain ⟨hpg2_id, hk2, hsl2⟩ := hpg2_info
    have hsl_wf2 := ((mallocngStateInv_group_props hinv1).1 _ (List.getElem_mem hj2)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 pidx0 hk2
    dsimp only at hsl_wf2; rw [hsl2] at hsl_wf2
    obtain ⟨cg'', hcg'', hcg''_id, _, _, hcg''_ps, _⟩ := hsl_wf2.2.2.2.2
    have hcg_eq := mem_eq_of_gid (inv_groupId_nodup hinv1) hcg'' hg'' hcg''_id
    subst hcg_eq; rw [hpg2_id, hps] at hcg''_ps; injection hcg''_ps with hp; have := (Prod.mk.inj hp).1; pm_omega
  · pm_omega

private theorem list_set_add_props :
    ∀ (xs : List Nat) (i d : Nat), i < xs.length →
      (xs.set i (xs.getD i 0 + d)).length = xs.length ∧
      (xs.set i (xs.getD i 0 + d)).sum = xs.sum + d ∧
      (∀ j < xs.length, (xs.set i (xs.getD i 0 + d)).getD j 0 = xs.getD j 0 + (if j = i then d else 0))
  | [], _, _, hi => nomatch hi
  | x :: tl, 0, d, _ =>
    ⟨rfl, by change (x + d) + tl.sum = x + tl.sum + d; pm_omega,
     fun j _ => by cases j with | zero => rfl | succ m => change tl.getD m 0 = _; simp⟩
  | x :: tl, k + 1, d, hi => by
    obtain ⟨hl, hs, hg⟩ := list_set_add_props tl k d (Nat.lt_of_succ_lt_succ hi)
    refine ⟨by change (tl.set k (tl.getD k 0 + d)).length + 1 = tl.length + 1; rw [hl],
      by change x + (tl.set k (tl.getD k 0 + d)).sum = x + tl.sum + d; rw [hs]; pm_omega,
      fun j hj => by cases j with
        | zero => rfl
        | succ m =>
          have hm := hg m (Nat.lt_of_succ_lt_succ hj)
          change (tl.set k (tl.getD k 0 + d)).getD m 0 = tl.getD m 0 + if m + 1 = k + 1 then d else 0
          rw [hm]; split <;> split <;> pm_omega⟩

theorem deserPoolPred_slotted_grow {gid0 uCap wCap maxExtra paFloor saFloor
    remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt : Nat}
    {st st'' : MallocngState} {pa pe sa se req physRem slotsRem : Nat}
    (h1 : 1 ≤ req) (hlt : req < MMAP_THRESHOLD)
    (hw_ok : slotReqWeight req ≤ remW) (hc_ok : slotReqCnt req ≤ remCnt)
    (hinv : MallocngStateInv st)
    (hP : DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt st pa pe sa se)
    (hstep : SlottedOpenStepAt .gib2 false req (pa + pe) (sa + se) st st'' physRem slotsRem) :
    DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor
      (remW - slotReqWeight req) (remCnt - slotReqCnt req) remSlack
      liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt st'' 0 physRem 0 slotsRem := by
  obtain ⟨hgib0, hgid0, hsc_ok0, hopc0, hwf0, ma0, tm0, g0Sl0, oldPhys0, oldMap0, m63Phys0, m63Cnt0,
    usedSlack, cumW, cumCnt, hg0_tm, hma_lo, hma_hi, htm0, hog0, hop0, hom0, hm63p0, hm63c0,
    hextra0, hw_sum0, hcnt_sum0, hcaps0, hp0, hs0⟩ := hP
  obtain ⟨hinv'', _, _, _, sc, gPos, st', hgPos, off, hsc48, hch, hpostOk, hextra, _, _, hst''⟩ := hstep
  have hgid_le := hextra.2.2.2.2.1; have hgrel := hextra.2.2.2.2.2.1
  obtain ⟨hphys_std, hslots_std, _, hphys_tr, _, htr⟩ := hextra.2.2.2.2.2.2
  obtain ⟨_, hidx, hdr3, hsl_free, hg_sc, _⟩ := hpostOk.slot_free_props hsc48
  let g := st'.groups[gPos]'hgPos
  let g' : GroupDesc := { g with
    availMask := popLowestBit32 g.availMask
    slots := g.slots.set (ctz32Pure g.availMask) (.userAlloc st'.nextAllocId req off) }
  have hnd1 : (st'.groups.map GroupDesc.groupId).Nodup := by
    have hnd'' := inv_groupId_nodup hinv''; rw [hst''] at hnd''; dsimp only [commitUserAllocState] at hnd''
    rwa [map_set_eq_of_eq st'.groups hgPos g' GroupDesc.groupId rfl] at hnd''
  have hnew_gid : ∀ g1 ∈ st'.groups,
      (∀ g0 ∈ st.groups, g1.groupId ≠ g0.groupId ∨ g1.mapPages ≠ g0.mapPages) → gid0 ≤ g1.groupId :=
    fun g1 hg1 hnot => by
      rcases hgrel.1 g1 hg1 with ⟨g0, hg0, e1, _, _, e4, _⟩ | ⟨hge, _⟩
      · rcases hnot g0 hg0 with h1' | h4'
        · exact absurd e1 h1'
        · exact absurd e4 h4'
      · pm_omega
  obtain ⟨_, hwf', _, hcaps', _, hop', hom', hog', hm63l', hm63p', hma'_lo, hma'_hi, htm', hnest_keep⟩ :=
    allocSlotStepTrace_deser_step gid0 uCap wCap ma0 tm0 g0Sl0 m63Cnt0 maxExtra cumW cumCnt
      (inFlight := 0) hsc48 htr (by have := allocSlotMaxDepth_le_6 sc; pm_omega) hg0_tm
      (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega) hsc_ok0 (zeroMaskNoFree_of_inv hinv)
      hwf0 (nestedSlotBound_of_inv hinv hopc0 hwf0) hcaps0 hog0
      ⟨hma_lo, hma_hi, by unfold totalMetaWithInFlight; unfold totalMetaSlots at htm0; pm_omega⟩ hnd1 hnew_gid
  have hopc'' := oldParentClosed_of_commit_trace hgPos hidx hsl_free hinv hinv'' hgid0 hopc0
    (fun g1 hg1 => (hgrel.1 g1 hg1).imp (fun ⟨g0, hg0, e1, _, _, e4, _⟩ => ⟨g0, hg0, e1, e4⟩) And.left)
    hnest_keep hst''
  have hsc_ok'' : ∀ x ∈ st''.groups, x.sc < 48 ∨ x.sc = MMAP_SC := fun x hx =>
    ((mallocngStateInv_group_props hinv'').1 x hx).2.2.2.2.2.2.2.2.1
  have hwf'' : AllNewSlottedWf gid0 st'' := fun x hx hnx hltx => by
    rw [hst''] at hx; dsimp only [commitUserAllocState] at hx
    rcases List.mem_or_eq_of_mem_set hx with hm | rfl
    · exact hwf' x hm hnx hltx
    · have hw := hwf' g (List.getElem_mem hgPos) hnx hltx
      exact ⟨by dsimp [g']; rw [List.length_set]; exact hw.1,
        fun h0 => by dsimp [g']; rw [List.length_set]; exact hw.2.1 h0,
        fun hp => by dsimp [g']; rw [List.length_set]; exact hw.2.2.1 hp,
        fun sl hsl hn => by
          dsimp [g'] at hsl
          rcases List.mem_or_eq_of_mem_set hsl with hm | rfl
          · exact hw.2.2.2 sl hm hn
          · cases hn⟩
  have hhp'' : heapPhysUsed st'' = heapPhysUsed st' := by
    have hms := map_sum_set_eq st'.groups hgPos g' GroupDesc.physBytes
    unfold heapPhysUsed; rw [hst'']; dsimp only [commitUserAllocState, g', g, GroupDesc.physBytes] at hms ⊢; pm_omega
  have hhs'' : heapSlotsUsed st'' = heapSlotsUsed st' := by
    unfold heapSlotsUsed mappedGroupCount; rw [hst'']; dsimp only [commitUserAllocState]; rw [set_filter_len_eq st'.groups hgPos g' _ rfl]
  have hop'' : oldSlottedPhys gid0 st'' = oldSlottedPhys gid0 st' := by
    unfold oldSlottedPhys; rw [hst'']; exact set_filter_sum_eq st'.groups hgPos g' _ _ rfl rfl
  have hom'' : oldMappedSlottedCnt gid0 st'' = oldMappedSlottedCnt gid0 st' := by
    unfold oldMappedSlottedCnt; rw [hst'']; exact set_filter_len_eq st'.groups hgPos g' _ rfl
  have hog'' : oldSlottedGroupsLen gid0 st'' = oldSlottedGroupsLen gid0 st' := by
    unfold oldSlottedGroupsLen; rw [hst'']; exact set_filter_len_eq st'.groups hgPos g' _ rfl
  have hm63l'' : mmap63GroupsLen st'' = mmap63GroupsLen st' := by
    unfold mmap63GroupsLen; rw [hst'']; exact set_filter_len_eq st'.groups hgPos g' _ rfl
  have hm63p'' : mmap63PhysUsed st'' = mmap63PhysUsed st' := by
    unfold mmap63PhysUsed; rw [hst'']; exact set_filter_sum_eq st'.groups hgPos g' _ _ rfl rfl
  have hnc'' : ∀ c, newNestedCountAt gid0 c st'' = newNestedCountAt gid0 c st' := fun c => by
    unfold newNestedCountAt; rw [hst'']; exact set_filter_len_eq st'.groups hgPos g' _ rfl
  have hrp'' : ∀ c, newRootPhysAt gid0 c st'' = newRootPhysAt gid0 c st' := fun c => by
    unfold newRootPhysAt; rw [hst'']; exact set_filter_sum_eq st'.groups hgPos g' _ _ rfl rfl
  have hrm'' : ∀ c, newRootMappedAt gid0 c st'' = newRootMappedAt gid0 c st' := fun c => by
    unfold newRootMappedAt; rw [hst'']; exact set_filter_len_eq st'.groups hgPos g' _ rfl
  have hg'_gu : groupUserSlots g' = groupUserSlots (st'.groups[gPos]'hgPos) + 1 :=
    (filter_len_set_free_to_user hidx hsl_free (v := .userAlloc st'.nextAllocId req off) rfl rfl).1
  have htu'' : newTotalSlottedUser gid0 st'' =
      newTotalSlottedUser gid0 st' + (if isNewGrp gid0 (st'.groups[gPos]'hgPos) then 1 else 0) := by
    unfold newTotalSlottedUser; rw [hst'']
    have hs := filter_map_set_bump1 st'.groups hgPos g' (fun x => decide (x.sc < 48) && isNewGrp gid0 x) groupUserSlots rfl hg'_gu
    rw [decide_eq_true (hg_sc ▸ hsc48), Bool.true_and] at hs; exact hs
  have hcu'' : ∀ c, newClassUserAt gid0 c st'' =
      newClassUserAt gid0 c st' + (if c = sc ∧ isNewGrp gid0 (st'.groups[gPos]'hgPos) = true then 1 else 0) := fun c => by
    unfold newClassUserAt; rw [hst'']
    have hs := filter_map_set_bump1 st'.groups hgPos g' (fun x => (x.sc == c) && isNewGrp gid0 x) groupUserSlots rfl hg'_gu
    rw [hg_sc] at hs
    by_cases hc : c = sc
    · subst hc; cases hng : isNewGrp gid0 (st'.groups[gPos]'hgPos) <;> simp [hng] at hs ⊢ <;> exact hs
    · simp [hc, beq_false_of_ne (Ne.symm hc)] at hs ⊢; exact hs
  obtain ⟨hw_ge, hc_eq1⟩ := slotReqWeight_ge_choice h1 hlt hsc48 hch
  obtain ⟨hlW, hlC, htu_c, hcu_c, hn1_c, hn2_c, hr1_c, hr2_c⟩ := hcaps'
  let cumW'' := cumW.set sc (cumW.getD sc 0 + (sizeClassStride sc + 4112))
  let cumCnt'' := cumCnt.set sc (cumCnt.getD sc 0 + 1)
  obtain ⟨hlW'', hsW'', hgW''⟩ := list_set_add_props cumW sc (sizeClassStride sc + 4112) (hlW ▸ hsc48)
  obtain ⟨hlC'', hsC'', hgC''⟩ := list_set_add_props cumCnt sc 1 (hlC ▸ hsc48)
  have hcaps'' : DeserClassCapsOk gid0 uCap cumW'' cumCnt'' st'' := by
    have htu_sum : newTotalSlottedUser gid0 st' ≤ cumCnt.sum := by
      have hpart : newTotalSlottedUser gid0 st' = ((List.range 48).map (fun c => newClassUserAt gid0 c st')).sum := by
        unfold newTotalSlottedUser newClassUserAt
        have h := partition_sc_sum st'.groups (isNewGrp gid0) groupUserSlots 48
        have hfl : st'.groups.filter (fun g => decide (g.sc < 48) && isNewGrp gid0 g) =
            st'.groups.filter (fun g => isNewGrp gid0 g && decide (g.sc < 48)) :=
          List.filter_congr fun g _ => Bool.and_comm _ _
        rw [hfl, h]; congr 1; congr 1; funext c; congr 2
        exact List.filter_congr fun g _ => Bool.and_comm _ _
      have := sum_le_of_pt (List.range 48) _ (fun c => cumCnt.getD c 0) fun c hc => (hcu_c c (List.mem_range.mp hc)).1
      have := sum_range_getD_le_sum 48 cumCnt; pm_omega
    refine ⟨hlW''.trans hlW, hlC''.trans hlC, by rw [htu'']; split <;> pm_omega, fun c hc => ?_,
      fun c hc => by rw [hnc'' c]; exact hn1_c c hc, fun c hlo hhi => by rw [hnc'' c]; exact hn2_c c hlo hhi,
      fun c hc hf => ?_, fun c hc ht => by rw [hrp'' c, hrm'' c]; exact hr2_c c hc ht⟩
    · dsimp only [cumCnt'', cumW'']; rw [hcu'' c, hgC'' c (hlC ▸ hc), hgW'' c (hlW ▸ hc)]
      obtain ⟨hu_le, hw_le⟩ := hcu_c c hc
      by_cases heq : c = sc
      · subst heq; cases isNewGrp gid0 (st'.groups[gPos]'hgPos)
        · simp only [Bool.false_eq_true, and_false, ↓reduceIte, Nat.add_zero]
          exact ⟨Nat.le_trans hu_le (Nat.le_add_right _ _), Nat.le_trans hw_le (Nat.le_add_right _ _)⟩
        · simp only [and_self, ↓reduceIte, Nat.add_mul, Nat.one_mul]
          exact ⟨Nat.add_le_add_right hu_le 1, Nat.add_le_add_right hw_le _⟩
      · simp only [heq, false_and, ↓reduceIte, Nat.add_zero]; exact ⟨hu_le, hw_le⟩
    · dsimp only [cumCnt'', cumW'']; rw [hrp'' c, hrm'' c, hgW'' c (hlW ▸ hc), hgC'' c (hlC ▸ hc)]
      obtain ⟨hrp_le, hrm_le⟩ := hr1_c c hc hf
      refine ⟨by split <;> pm_omega, ?_⟩
      by_cases hc7 : c < 7
      · simp only [hc7, ↓reduceIte] at hrm_le ⊢; pm_omega
      · simp only [hc7, ↓reduceIte] at hrm_le ⊢; split <;> pm_omega
  have hma'' : st''.metaAreas.length = st'.metaAreas.length := by rw [hst'']; rfl
  have htm'' : totalMetaSlots st'' = tm0 + 101 * (st''.metaAreas.length - ma0) := by
    unfold totalMetaWithInFlight at htm'
    have hts : totalMetaSlots st'' = st'.groups.length + freeMetaSupply st' := by
      unfold totalMetaSlots freeMetaSupply; rw [hst'']; dsimp only [commitUserAllocState]; rw [List.length_set]
    rw [hts, hma'']; pm_omega
  have hgib'' : Gib2IfacePred st'' 0 physRem 0 slotsRem := by
    unfold Gib2IfacePred at hgib0 ⊢; unfold heapPhysUsed at hphys_tr hhp''; pm_omega
  exact ⟨hgib'', by rw [hst'']; dsimp only [commitUserAllocState]; pm_omega, hsc_ok'', hopc'', hwf'',
    ma0, tm0, g0Sl0, oldPhys0, oldMap0, m63Phys0, m63Cnt0, usedSlack, cumW'', cumCnt'',
    hg0_tm, hma'' ▸ hma'_lo, hma'' ▸ hma'_hi, htm'', by pm_omega, by pm_omega, by pm_omega, by pm_omega, by pm_omega, by pm_omega,
    by dsimp only [cumW'']; rw [hsW'']; pm_omega, by dsimp only [cumCnt'']; rw [hsC'']; pm_omega,
    hcaps'', by pm_omega, by pm_omega⟩

theorem deserPoolPred_mmap_step {gid0 uCap wCap maxExtra paFloor saFloor
    remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt : Nat}
    {st st' : MallocngState} {newG : GroupDesc} {pa pe sa se req physRem slotsRem : Nat}
    (hge : MMAP_THRESHOLD ≤ req) (hmp_ok : freePhysRefund req ≤ remMmapPhys) (hmc_ok : 1 ≤ remMmapCnt)
    (hP : DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt st pa pe sa se)
    (hstep : Mmap63OpenStepAt .gib2 false req (pa + pe) (sa + se) st st' newG physRem slotsRem) :
    DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor remW remCnt remSlack
      (liveMmapPhys + freePhysRefund req) (remMmapPhys - freePhysRefund req)
      (liveMmapCnt + 1) (remMmapCnt - 1) st' 0 physRem 0 slotsRem := by
  obtain ⟨hgib0, hgid0, hsc_ok0, hopc0, hwf0, ma0, tm0, g0Sl0, oldPhys0, oldMap0, m63Phys0, m63Cnt0,
    usedSlack, cumW, cumCnt, hg0_tm, hma_lo, hma_hi, htm0, hog0, hop0, hom0, hm63p0, hm63c0,
    hextra0, hw_sum0, hcnt_sum0, hcaps0, hp0, hs0⟩ := hP
  obtain ⟨hinv', _, _, _, hngid, _, hsc63, _, _, hpb_eq, _, hgrps', _, _, hout⟩ := hstep
  have hsc_ok' : ∀ g ∈ st'.groups, g.sc < 48 ∨ g.sc = MMAP_SC := fun g hg =>
    ((mallocngStateInv_group_props hinv').1 g hg).2.2.2.2.2.2.2.2.1
  have hn48 : decide (newG.sc < 48) = false := decide_eq_false (by rw [hsc63]; unfold MMAP_SC; pm_omega)
  have hne_c : ∀ c < 48, (newG.sc == c) = false := fun c hc => beq_false_of_ne (by rw [hsc63]; unfold MMAP_SC; pm_omega)
  have hgw_ng := (mallocngStateInv_group_props hinv').1 newG (by rw [hgrps']; exact List.mem_append_right _ (List.mem_singleton_self _))
  have hmp_pos : 0 < newG.mapPages := (hgw_ng.2.2.2.2.2.2.2.2.2.1 hsc63).2.1
  have hopc' : OldParentClosed gid0 st' := fun g hg hlt pid pidx hps => by
    rw [hgrps', List.mem_append] at hg
    rcases hg with h0 | hn1
    · exact hopc0 g h0 hlt pid pidx hps
    · rw [List.mem_singleton.mp hn1, (hgw_ng.2.2.2.2.2.2.2.2.2.1 hsc63).2.2] at hps; cases hps
  have hwf' : AllNewSlottedWf gid0 st' := fun g hg hnw hlt => by
    rw [hgrps', List.mem_append] at hg
    rcases hg with h0 | hn1
    · exact hwf0 g h0 hnw hlt
    · rw [List.mem_singleton.mp hn1, hsc63] at hlt; unfold MMAP_SC at hlt; pm_omega
  have hop' : oldSlottedPhys gid0 st' = oldSlottedPhys gid0 st := by
    unfold oldSlottedPhys; rw [hgrps', List.filter_append, filter_singleton]; simp [hn48]
  have hom' : oldMappedSlottedCnt gid0 st' = oldMappedSlottedCnt gid0 st := by
    unfold oldMappedSlottedCnt; rw [hgrps', List.filter_append, filter_singleton]; simp [hn48]
  have hog' : oldSlottedGroupsLen gid0 st' = oldSlottedGroupsLen gid0 st := by
    unfold oldSlottedGroupsLen; rw [hgrps', List.filter_append, filter_singleton]; simp [hn48]
  have hm63l' : mmap63GroupsLen st' = mmap63GroupsLen st + 1 := by
    unfold mmap63GroupsLen; rw [hgrps', List.filter_append, filter_singleton, List.length_append]; simp [hsc63]
  have hm63p' : mmap63PhysUsed st' = mmap63PhysUsed st + newG.physBytes := by
    unfold mmap63PhysUsed; rw [hgrps', List.filter_append, filter_singleton, List.map_append, List.sum_append]; simp [hsc63]
  have hpb_sum' : (st'.groups.map GroupDesc.physBytes).sum = (st.groups.map GroupDesc.physBytes).sum + newG.physBytes := by
    rw [hgrps', List.map_append, List.sum_append]; simp
  have hmc_sum' : mappedGroupCount st' = mappedGroupCount st + 1 := by
    unfold mappedGroupCount; rw [hgrps', List.filter_append, filter_singleton, List.length_append]; simp [hmp_pos]
  have hcaps' : DeserClassCapsOk gid0 uCap cumW cumCnt st' := by
    obtain ⟨l1, l2, u1, u2, n1, n2, r1, r2⟩ := hcaps0
    have htu' : newTotalSlottedUser gid0 st' = newTotalSlottedUser gid0 st := by
      unfold newTotalSlottedUser; rw [hgrps', List.filter_append, filter_singleton]; simp [hn48]
    have hcu' : ∀ c < 48, newClassUserAt gid0 c st' = newClassUserAt gid0 c st := fun c hc => by
      unfold newClassUserAt; rw [hgrps', List.filter_append, filter_singleton]; simp [hne_c c hc]
    have hnc' : ∀ c < 48, newNestedCountAt gid0 c st' = newNestedCountAt gid0 c st := fun c hc => by
      unfold newNestedCountAt; rw [hgrps', List.filter_append, filter_singleton]; simp [hne_c c hc]
    have hrp' : ∀ c < 48, newRootPhysAt gid0 c st' = newRootPhysAt gid0 c st := fun c hc => by
      unfold newRootPhysAt; rw [hgrps', List.filter_append, filter_singleton]; simp [hne_c c hc]
    have hrm' : ∀ c < 48, newRootMappedAt gid0 c st' = newRootMappedAt gid0 c st := fun c hc => by
      unfold newRootMappedAt; rw [hgrps', List.filter_append, filter_singleton]; simp [hne_c c hc]
    exact ⟨l1, l2, htu' ▸ u1, fun c hc => by rw [hcu' c hc]; exact u2 c hc,
      fun c hc => by rw [hnc' c (by pm_omega)]; exact n1 c hc,
      fun c hlo hhi => by rw [hnc' c hhi]; exact n2 c hlo hhi,
      fun c hc hf => by rw [hrp' c hc, hrm' c hc]; exact r1 c hc hf,
      fun c hc ht => by rw [hrp' c hc, hrm' c hc]; exact r2 c hc ht⟩
  have href_eq : freePhysRefund req = Arm64.pageAlignUp (req + 20) := by
    unfold freePhysRefund; simp only [Nat.not_lt.mpr hge, ↓reduceIte]; rfl
  have hgl' : st'.groups.length = st.groups.length + 1 := by rw [hgrps', List.length_append]; simp
  obtain ⟨hnp_le, hnr_le, hng_le⟩ := deserClassCapsOk_sums (wCap := wCap) hcaps0 (by pm_omega) (by pm_omega)
  have hgrps_bd : st.groups.length ≤ tm0 + maxExtra - 1 := by
    have := groups_len_deser_partition (gid0 := gid0) hsc_ok0; pm_omega
  have hpp_st := phys_deser_partition (gid0 := gid0) hsc_ok0
  have hml_st := mapped_deser_le (gid0 := gid0) hsc_ok0
  rw [href_eq] at hmp_ok ⊢; rw [hpb_eq] at hm63p' hpb_sum'
  generalize Arm64.pageAlignUp (req + 20) = pgB at hmp_ok hm63p' hpb_sum' hout ⊢
  unfold totalMetaSlots freeMetaSupply at htm0
  unfold heapPhysUsed at hp0; unfold heapSlotsUsed at hs0
  have hmeta_out : ma0 ≤ st'.metaAreas.length ∧ st'.metaAreas.length ≤ ma0 + 1 + maxExtra / 101 ∧
      totalMetaSlots st' = tm0 + 101 * (st'.metaAreas.length - ma0) ∧
      heapPhysUsed st' + physRem = heapPhysUsed st + pa + pe ∧
      heapSlotsUsed st + sa + se ≤ heapSlotsUsed st' + slotsRem := by
    unfold totalMetaSlots freeMetaSupply heapPhysUsed heapSlotsUsed; rw [hpb_sum', hmc_sum']
    rcases hout with ⟨hma, hfms, _, hpr, hsr⟩ | ⟨_, hf0, ha0, hma, hf', ha', _, _, hpr, hsr⟩
    · exact ⟨by pm_omega, by pm_omega, by pm_omega, by pm_omega, by pm_omega⟩
    · rw [hf0, ha0, List.length_nil] at htm0; rw [hf', ha', List.length_nil]
      exact ⟨by pm_omega, by pm_omega, by pm_omega, by pm_omega, by pm_omega⟩
  obtain ⟨hma'_lo, hma'_hi, htm', hp_eq, hs_out⟩ := hmeta_out
  unfold heapPhysUsed at hp_eq; unfold heapSlotsUsed at hs_out
  exact ⟨by unfold Gib2IfacePred at hgib0 ⊢; pm_omega, by pm_omega, hsc_ok', hopc', hwf',
    ma0, tm0, g0Sl0, oldPhys0, oldMap0, m63Phys0, m63Cnt0, usedSlack, cumW, cumCnt, hg0_tm,
    hma'_lo, hma'_hi, htm', by pm_omega, by pm_omega, by pm_omega, by pm_omega, by pm_omega, by pm_omega,
    hw_sum0, hcnt_sum0, hcaps', by unfold heapPhysUsed; pm_omega, by unfold heapSlotsUsed; pm_omega⟩

theorem deserPoolPred_free_step {gid0 uCap wCap maxExtra paFloor saFloor
    remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt : Nat}
    {st st2 : MallocngState} {pa pe sa se gPos idx allocId req off unmapPages : Nat}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hinv : MallocngStateInv st)
    (hP : DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt st pa pe sa se)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hpost : FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages) :
    let dPhys := if MMAP_THRESHOLD ≤ req then min liveMmapPhys (freePhysRefund req) else 0
    let dCnt := if MMAP_THRESHOLD ≤ req then min liveMmapCnt 1 else 0
    DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack (liveMmapPhys - dPhys) (remMmapPhys + dPhys)
      (liveMmapCnt - dCnt) (remMmapCnt + dCnt)
      st2 (pa + freePhysRefund req) (pe + (unmapPages * 4096 - freePhysRefund req))
      sa (se + (if 0 < unmapPages then 2 else 0)) := by
  dsimp only
  obtain ⟨hgib0, hgid0, _, hopc0, hwf0, ma0, tm0, g0Sl0, oldPhys0, oldMap0, m63Phys0, m63Cnt0,
    usedSlack, cumW, cumCnt, hg0_tm, hma_lo, hma_hi, htm0, hog0, hop0, hom0, hm63p0, hm63c0,
    hextra0, hw_sum0, hcnt_sum0, hcaps0, hp0, hs0⟩ := hP
  obtain ⟨hcons_hp, _, hcons_hs, _, _, hcons_m63p, hcons_m63l, _, _, hcons_mm, _⟩ :=
    hpost.openPoolConservation hinv hidx hsl
  have hmatch := freeBlockOpenPost_group_match hgPos hidx hinv hpost
  have hnd_st := inv_groupId_nodup hinv; have hnd_st2 := inv_groupId_nodup hpost.inv
  have hgw_st := (mallocngStateInv_group_props hinv).1; have hgw_st2 := (mallocngStateInv_group_props hpost.inv).1
  have hsc_ok2 : ∀ x ∈ st2.groups, x.sc < 48 ∨ x.sc = MMAP_SC := fun x hx => (hgw_st2 x hx).2.2.2.2.2.2.2.2.1
  have hopc2 : OldParentClosed gid0 st2 := fun x hx hlt pid pidx hps => by
    obtain ⟨g, hg, hid, _, _, hps0, _⟩ := hmatch x hx
    exact hopc0 g hg (hid ▸ hlt) pid pidx (hps0.symm.trans hps)
  have hwf2 : AllNewSlottedWf gid0 st2 := fun x hx hnx hltx => by
    obtain ⟨g, hg, hid, hsc, hmp, _, hlen, _, _, _, _, _, hnest⟩ := hmatch x hx
    have hw := hwf0 g hg (by unfold isNewGrp at hnx ⊢; rwa [← hid]) (hsc ▸ hltx)
    refine ⟨hlen ▸ hw.1, fun h0 => by rw [hsc, hlen]; exact hw.2.1 (hmp ▸ h0),
      fun hp => by unfold GroupDesc.physBytes; rw [hmp, hsc, hlen]; exact hw.2.2.1 (hmp ▸ hp),
      fun sl hsl_in hn => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hsl_in
    cases h_eq : x.slots[k]'hk with
    | free _ => simp [h_eq, isNestedSlot] at hn
    | userAlloc _ _ _ => simp [h_eq, isNestedSlot] at hn
    | nestedGroup cgid' preq' off' =>
      obtain ⟨preq0, off0, h0⟩ := hnest k hk cgid' preq' off' h_eq
      rw [hsc]; exact hw.2.2.2 _ (h0 ▸ List.getElem_mem (hlen ▸ hk)) rfl
  have hlen_le : ∀ p : GroupDesc → Bool,
      (∀ x y : GroupDesc, x.groupId = y.groupId → x.sc = y.sc → x.mapPages = y.mapPages → p x = p y) →
      (st2.groups.filter p).length ≤ (st.groups.filter p).length := fun p hp =>
    nodup_filter_len_le p st2.groups st.groups hnd_st2 hnd_st fun x hx => by
      obtain ⟨y, hy, e1, e2, e3, _⟩ := hmatch x hx; exact ⟨y, hy, e1, fun hpx => (hp x y e1 e2 e3) ▸ hpx⟩
  have husr_le : ∀ p : GroupDesc → Bool,
      (∀ x y : GroupDesc, x.groupId = y.groupId → x.sc = y.sc → x.mapPages = y.mapPages → p x = p y) →
      ((st2.groups.filter p).map groupUserSlots).sum ≤ ((st.groups.filter p).map groupUserSlots).sum := fun p hp =>
    nodup_filter_sum_le p groupUserSlots st2.groups st.groups hnd_st2 hnd_st fun x hx => by
      obtain ⟨y, hy, e1, e2, e3, _, _, hu, _⟩ := hmatch x hx
      exact ⟨y, hy, e1, fun hpx => ⟨(hp x y e1 e2 e3) ▸ hpx, hu⟩⟩
  have hpb_le : ∀ p : GroupDesc → Bool,
      (∀ x y : GroupDesc, x.groupId = y.groupId → x.sc = y.sc → x.mapPages = y.mapPages → p x = p y) →
      ((st2.groups.filter p).map GroupDesc.physBytes).sum ≤ ((st.groups.filter p).map GroupDesc.physBytes).sum := fun p hp =>
    nodup_filter_sum_le p GroupDesc.physBytes st2.groups st.groups hnd_st2 hnd_st fun x hx => by
      obtain ⟨y, hy, e1, e2, e3, _⟩ := hmatch x hx
      exact ⟨y, hy, e1, fun hpx => ⟨(hp x y e1 e2 e3) ▸ hpx, by unfold GroupDesc.physBytes; rw [e3]; exact Nat.le_refl _⟩⟩
  have hog2 : oldSlottedGroupsLen gid0 st2 ≤ oldSlottedGroupsLen gid0 st := hlen_le _ fun _ _ e1 e2 _ => by unfold isOldGrp; rw [e1, e2]
  have hop2 : oldSlottedPhys gid0 st2 ≤ oldSlottedPhys gid0 st := hpb_le _ fun _ _ e1 e2 _ => by unfold isOldGrp; rw [e1, e2]
  have hom2 : oldMappedSlottedCnt gid0 st2 ≤ oldMappedSlottedCnt gid0 st := hlen_le _ fun _ _ e1 e2 e3 => by unfold isOldGrp; rw [e1, e2, e3]
  have hcaps2 : DeserClassCapsOk gid0 uCap cumW cumCnt st2 := by
    obtain ⟨l1, l2, u1, u2, n1, n2, r1, r2⟩ := hcaps0
    have hcu2 : ∀ c, newClassUserAt gid0 c st2 ≤ newClassUserAt gid0 c st := fun c => husr_le _ fun _ _ e1 e2 _ => by unfold isNewGrp; rw [e1, e2]
    have hnc2 : ∀ c, newNestedCountAt gid0 c st2 ≤ newNestedCountAt gid0 c st := fun c => hlen_le _ fun _ _ e1 e2 e3 => by unfold isNewGrp; rw [e1, e2, e3]
    have hrp2 : ∀ c, newRootPhysAt gid0 c st2 ≤ newRootPhysAt gid0 c st := fun c => hpb_le _ fun _ _ e1 e2 e3 => by unfold isNewGrp; rw [e1, e2, e3]
    have hrm2 : ∀ c, newRootMappedAt gid0 c st2 ≤ newRootMappedAt gid0 c st := fun c => hlen_le _ fun _ _ e1 e2 e3 => by unfold isNewGrp; rw [e1, e2, e3]
    exact ⟨l1, l2, Nat.le_trans (husr_le _ fun _ _ e1 e2 _ => by unfold isNewGrp; rw [e1, e2]) u1,
      fun c hc => ⟨Nat.le_trans (hcu2 c) (u2 c hc).1, Nat.le_trans (Nat.mul_le_mul_right _ (hcu2 c)) (u2 c hc).2⟩,
      fun c hc => Nat.le_trans (hnc2 c) (n1 c hc),
      fun c hlo hhi => Nat.eq_zero_of_le_zero ((n2 c hlo hhi) ▸ hnc2 c),
      fun c hc hf => ⟨Nat.le_trans (hrp2 c) (r1 c hc hf).1, Nat.le_trans (hrm2 c) (r1 c hc hf).2⟩,
      fun c hc ht => ⟨Nat.le_trans (hrp2 c) (r2 c hc ht).1, Nat.le_trans (hrm2 c) (r2 c hc ht).2⟩⟩
  obtain ⟨hma_eq, hngid_eq⟩ := hpost.meta_next
  have htm2 : totalMetaSlots st2 = tm0 + 101 * (st2.metaAreas.length - ma0) := by
    have := hpost.meta_budget_eq; unfold totalMetaSlots freeMetaSupply at htm0 ⊢; pm_omega
  have href_le := hpost.mmap_and_refund.2
  have hmm_eq : MMAP_THRESHOLD ≤ req → mmap63PhysUsed st2 + freePhysRefund req ≤ mmap63PhysUsed st ∧
      mmap63GroupsLen st2 + 1 = mmap63GroupsLen st := fun hge => by
    have hsl_wf := (hgw_st _ (List.getElem_mem hgPos)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
    rw [hsl] at hsl_wf; obtain ⟨_, _, hp_m, hc_m, _, _⟩ := hcons_mm (hsl_wf.2.2.2.2.1 hge)
    exact ⟨by pm_omega, hc_m⟩
  change mmap63GroupsLen st2 ≤ mmap63GroupsLen st at hcons_m63l
  refine ⟨gib2IfacePred_free hgib0 hpost, hngid_eq ▸ hgid0, hsc_ok2, hopc2, hwf2, ma0, tm0, g0Sl0, oldPhys0, oldMap0,
    m63Phys0, m63Cnt0, usedSlack, cumW, cumCnt, hg0_tm, hma_eq ▸ hma_lo, hma_eq ▸ hma_hi, htm2,
    Nat.le_trans hog2 hog0, Nat.le_trans hop2 hop0, Nat.le_trans hom2 hom0,
    ?_, ?_, ?_, hw_sum0, hcnt_sum0, hcaps2, ?_, ?_⟩ <;>
  (by_cases hge : MMAP_THRESHOLD ≤ req <;> simp only [hge, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
   · obtain ⟨_, _⟩ := hmm_eq hge
     have := Nat.min_le_left liveMmapPhys (freePhysRefund req); have := Nat.min_le_right liveMmapPhys (freePhysRefund req)
     have := Nat.min_le_left liveMmapCnt 1; have := Nat.min_le_right liveMmapCnt 1; pm_omega
   · pm_omega)

private theorem filter_set_same_user :
    ∀ (sls : List SlotStatus) {idx : Nat} (hidx : idx < sls.length) {a1 r1 o1 a2 r2 o2},
      sls[idx]'hidx = .userAlloc a1 r1 o1 →
      ((sls.set idx (.userAlloc a2 r2 o2)).filter isUserSlot).length = (sls.filter isUserSlot).length
  | [], _, hidx, _, _, _, _, _, _, _ => nomatch hidx
  | _ :: _, 0, _, _, _, _, _, _, _, hs => by simp only [List.getElem_cons_zero] at hs; subst hs; rfl
  | s :: tl, _ + 1, hidx, _, _, _, a2, r2, o2, hs => by
    simp only [List.getElem_cons_succ] at hs
    have ih := filter_set_same_user tl (Nat.lt_of_succ_lt_succ hidx) (a2 := a2) (r2 := r2) (o2 := o2) hs
    dsimp only [List.set, List.filter]; cases isUserSlot s <;> simp [ih]

theorem deserPoolPred_inplace_step {gid0 uCap wCap maxExtra paFloor saFloor
    remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt : Nat}
    {st : MallocngState} {pa pe sa se allocId oldReq newReq gPos idx off : Nat}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hle : oldReq ≤ newReq) (h131 : newReq ≤ 131051)
    (_hpc : reallocPhysCost newReq ≤ pa) (_hsc_cost : reallocSlotsCost newReq ≤ sa)
    (hP : DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt st pa pe sa se) :
    DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt
      (inPlaceResizeState st gPos idx allocId newReq off)
      (pa - reallocPhysCost newReq + freePhysRefund oldReq)
      (pa - (pa - reallocPhysCost newReq + freePhysRefund oldReq) + pe)
      (sa - reallocSlotsCost newReq)
      (sa - (sa - reallocSlotsCost newReq) + se) := by
  obtain ⟨hgib0, hgid0, hsc_ok0, hopc0, hwf0, ma0, tm0, g0Sl0, oldPhys0, oldMap0, m63Phys0, m63Cnt0,
    usedSlack, cumW, cumCnt, hg0_tm, hma_lo, hma_hi, htm0, hog0, hop0, hom0, hm63p0, hm63c0,
    hextra0, hw_sum0, hcnt_sum0, hcaps0, hp0, hs0⟩ := hP
  let st' := inPlaceResizeState st gPos idx allocId newReq off
  let g0 := st.groups[gPos]'hgPos
  let g' : GroupDesc := { g0 with slots := g0.slots.set idx (.userAlloc allocId newReq off) }
  have hst'_grps : st'.groups = st.groups.set gPos g' := by
    dsimp only [st']; unfold inPlaceResizeState; rw [List.getElem?_eq_getElem hgPos]
  have hmeta : st'.metaAreas = st.metaAreas ∧ st'.nextGroupId = st.nextGroupId ∧ totalMetaSlots st' = totalMetaSlots st := by
    dsimp only [st']; unfold inPlaceResizeState totalMetaSlots freeMetaSupply; rw [List.getElem?_eq_getElem hgPos]
    exact ⟨rfl, rfl, by dsimp only; rw [List.length_set]⟩
  have hg'_gu : groupUserSlots g' = groupUserSlots g0 := filter_set_same_user g0.slots hidx hsl
  have hhp_eq : heapPhysUsed st' = heapPhysUsed st := by
    have hms := map_sum_set_eq st.groups hgPos g' GroupDesc.physBytes
    unfold heapPhysUsed; rw [hmeta.1, hst'_grps]; dsimp only [g', g0, GroupDesc.physBytes] at hms ⊢; pm_omega
  have hhs_eq : heapSlotsUsed st' = heapSlotsUsed st := by
    unfold heapSlotsUsed mappedGroupCount; rw [hmeta.1, hst'_grps, set_filter_len_eq st.groups hgPos g' _ rfl]
  have href0 : freePhysRefund oldReq = 0 := by unfold freePhysRefund MMAP_THRESHOLD; simp [show oldReq < 131052 by pm_omega]
  have hsc_ok' : ∀ x ∈ st'.groups, x.sc < 48 ∨ x.sc = MMAP_SC := fun x hx => by
    rw [hst'_grps] at hx
    rcases List.mem_or_eq_of_mem_set hx with hm | rfl
    · exact hsc_ok0 x hm
    · exact hsc_ok0 g0 (List.getElem_mem hgPos)
  have hopc' : OldParentClosed gid0 st' := fun x hx hlt pid pidx hps => by
    rw [hst'_grps] at hx
    rcases List.mem_or_eq_of_mem_set hx with hm | rfl
    · exact hopc0 x hm hlt pid pidx hps
    · exact hopc0 g0 (List.getElem_mem hgPos) hlt pid pidx hps
  have hwf' : AllNewSlottedWf gid0 st' := fun x hx hnx hltx => by
    rw [hst'_grps] at hx; rcases List.mem_or_eq_of_mem_set hx with hm | rfl
    · exact hwf0 x hm hnx hltx
    · have hw := hwf0 g0 (List.getElem_mem hgPos) hnx hltx
      exact ⟨by dsimp [g']; rw [List.length_set]; exact hw.1, fun h0 => by dsimp [g']; rw [List.length_set]; exact hw.2.1 h0,
        fun hp => by dsimp [g']; rw [List.length_set]; exact hw.2.2.1 hp,
        fun sl hsl_in hn => by
          dsimp [g'] at hsl_in
          rcases List.mem_or_eq_of_mem_set hsl_in with hm | rfl
          · exact hw.2.2.2 sl hm hn
          · cases hn⟩
  have hcaps' : DeserClassCapsOk gid0 uCap cumW cumCnt st' := by
    obtain ⟨l1, l2, u1, u2, n1, n2, r1, r2⟩ := hcaps0
    exact ⟨l1, l2, by unfold newTotalSlottedUser; rw [hst'_grps, set_filter_sum_eq st.groups hgPos g' _ _ rfl hg'_gu]; exact u1,
      fun c hc => by unfold newClassUserAt; rw [hst'_grps, set_filter_sum_eq st.groups hgPos g' _ _ rfl hg'_gu]; exact u2 c hc,
      fun c hc => by unfold newNestedCountAt; rw [hst'_grps, set_filter_len_eq st.groups hgPos g' _ rfl]; exact n1 c hc,
      fun c hlo hhi => by unfold newNestedCountAt; rw [hst'_grps, set_filter_len_eq st.groups hgPos g' _ rfl]; exact n2 c hlo hhi,
      fun c hc hf => by unfold newRootPhysAt newRootMappedAt; rw [hst'_grps, set_filter_sum_eq st.groups hgPos g' _ _ rfl rfl, set_filter_len_eq st.groups hgPos g' _ rfl]; exact r1 c hc hf,
      fun c hc ht => by unfold newRootPhysAt newRootMappedAt; rw [hst'_grps, set_filter_sum_eq st.groups hgPos g' _ _ rfl rfl, set_filter_len_eq st.groups hgPos g' _ rfl]; exact r2 c hc ht⟩
  change DeserPoolPred _ _ _ _ _ _ _ _ _ _ _ _ _ st' _ _ _ _
  exact ⟨by unfold Gib2IfacePred at hgib0 ⊢; unfold heapPhysUsed at hhp_eq; rw [href0]; pm_omega,
    hmeta.2.1 ▸ hgid0, hsc_ok', hopc', hwf', ma0, tm0, g0Sl0, oldPhys0, oldMap0, m63Phys0, m63Cnt0,
    usedSlack, cumW, cumCnt, hg0_tm, hmeta.1 ▸ hma_lo, hmeta.1 ▸ hma_hi, by rw [hmeta.2.2, hmeta.1]; exact htm0,
    by unfold oldSlottedGroupsLen; rw [hst'_grps, set_filter_len_eq st.groups hgPos g' _ rfl]; exact hog0,
    by unfold oldSlottedPhys; rw [hst'_grps, set_filter_sum_eq st.groups hgPos g' _ _ rfl rfl]; exact hop0,
    by unfold oldMappedSlottedCnt; rw [hst'_grps, set_filter_len_eq st.groups hgPos g' _ rfl]; exact hom0,
    by unfold mmap63PhysUsed; rw [hst'_grps, set_filter_sum_eq st.groups hgPos g' _ _ rfl rfl]; exact hm63p0,
    by unfold mmap63GroupsLen; rw [hst'_grps, set_filter_len_eq st.groups hgPos g' _ rfl]; exact hm63c0,
    hextra0, hw_sum0, hcnt_sum0, hcaps', by rw [hhp_eq, href0]; pm_omega, by rw [hhs_eq]; pm_omega⟩

private theorem mmapAllocPageBytes_le_refund_plus_8192 {req off : Nat}
    (hge : MMAP_THRESHOLD ≤ req) (hoff : off < 256) :
    mmapAllocPageBytes req (16 * off) ≤ freePhysRefund req + 8192 := by
  unfold mmapAllocPageBytes freePhysRefund
  simp only [Nat.not_lt.mpr hge, ↓reduceIte, proc_pageAlignUp_eq]
  have h1 := Nat.div_add_mod (req + 20 + 4095) 4096; have h2 := Nat.mod_lt (req + 20 + 4095) (by decide : 0 < 4096)
  have h3 := Nat.div_add_mod (req + 16 * off + 20 + 4095) 4096; have h4 := Nat.mod_lt (req + 16 * off + 20 + 4095) (by decide : 0 < 4096)
  pm_omega

private theorem set_filter_phys_delta (p : GroupDesc → Bool) :
    ∀ (gs : List GroupDesc) {i : Nat} (hi : i < gs.length) (g' : GroupDesc),
      p (gs[i]'hi) = true → p g' = true →
      (((gs.set i g').filter p).map GroupDesc.physBytes).sum + (gs[i]'hi).physBytes =
        ((gs.filter p).map GroupDesc.physBytes).sum + g'.physBytes
  | [], _, hi, _, _, _ => nomatch hi
  | _ :: _, 0, _, _, h0, h' => by simp only [List.getElem_cons_zero] at h0 ⊢; simp [h0, h']; pm_omega
  | g0 :: tl, _ + 1, hi, g', h0, h' => by
    simp only [List.getElem_cons_succ] at h0 ⊢
    have ih := set_filter_phys_delta p tl (Nat.lt_of_succ_lt_succ hi) g' h0 h'
    dsimp only [List.set, List.filter]; cases p g0 <;> simp <;> pm_omega

theorem deserPoolPred_mremap_step {gid0 uCap wCap maxExtra paFloor saFloor
    remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt : Nat}
    {st : MallocngState} {pa pe sa se allocId oldReq newReq gPos off newPages : Nat}
    {newBase : BitVec 64}
    (hgPos : gPos < st.groups.length) (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hinv : MallocngStateInv st)
    (hsl0 : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off)
    (hsc63 : (st.groups[gPos]'hgPos).sc = MMAP_SC)
    (hmp_le : (st.groups[gPos]'hgPos).mapPages ≤ newPages)
    (hnp_eq : newPages * 4096 = mmapAllocPageBytes newReq (16 * off))
    (hle : oldReq ≤ newReq) (hge : MMAP_THRESHOLD ≤ newReq)
    (hpc : reallocPhysCost newReq ≤ pa)
    (hmp_ok : freePhysRefund newReq - freePhysRefund oldReq ≤ remMmapPhys) (hsl_ok : 8192 ≤ remSlack)
    (hP : DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt st pa pe sa se) :
    let dPhys := freePhysRefund newReq - freePhysRefund oldReq
    DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt (remSlack - 8192) (liveMmapPhys + dPhys) (remMmapPhys - dPhys)
      liveMmapCnt remMmapCnt
      (mremapResizeState st gPos newBase newPages allocId newReq off)
      (pa - (newPages * 4096 - (st.groups[gPos]'hgPos).mapPages * 4096)) pe sa se := by
  dsimp only
  obtain ⟨hgib0, hgid0, hsc_ok0, hopc0, hwf0, ma0, tm0, g0Sl0, oldPhys0, oldMap0, m63Phys0, m63Cnt0,
    usedSlack, cumW, cumCnt, hg0_tm, hma_lo, hma_hi, htm0, hog0, hop0, hom0, hm63p0, hm63c0,
    hextra0, hw_sum0, hcnt_sum0, hcaps0, hp0, hs0⟩ := hP
  let st' := mremapResizeState st gPos newBase newPages allocId newReq off
  let g' := mremapResizeGroup (st.groups[gPos]'hgPos) newBase newPages allocId newReq off
  have hst'_grps : st'.groups = st.groups.set gPos g' := by
    dsimp only [st']; unfold mremapResizeState; rw [List.getElem?_eq_getElem hgPos]
  have hmeta : st'.metaAreas = st.metaAreas ∧ st'.nextGroupId = st.nextGroupId ∧ totalMetaSlots st' = totalMetaSlots st := by
    dsimp only [st']; unfold mremapResizeState totalMetaSlots freeMetaSupply; rw [List.getElem?_eq_getElem hgPos]
    exact ⟨rfl, rfl, by dsimp only; rw [List.length_set]⟩
  have hg0_wf := (mallocngStateInv_group_props hinv).1 _ (List.getElem_mem hgPos)
  have hg0_mp_pos : 0 < (st.groups[gPos]'hgPos).mapPages := (hg0_wf.2.2.2.2.2.2.2.2.2.1 hsc63).2.1
  have hoff256 : off < 256 := by
    have h := hg0_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0 hidx0; rw [hsl0] at h; pm_omega
  have href_old_le := freePhysRefund_le_unmap hinv hgPos hidx0 hsl0 (fun _ => rfl)
  have hnp_slack : newPages * 4096 ≤ freePhysRefund newReq + 8192 :=
    hnp_eq ▸ mmapAllocPageBytes_le_refund_plus_8192 hge hoff256
  have href_mono : freePhysRefund oldReq ≤ freePhysRefund newReq := by
    unfold freePhysRefund; simp only [Nat.not_lt.mpr hge, ↓reduceIte, proc_pageAlignUp_eq]
    by_cases ho : oldReq < MMAP_THRESHOLD
    · simp [ho]
    · simp only [ho, ↓reduceIte]; exact Nat.mul_le_mul_right 4096 (Nat.div_le_div_right (by pm_omega))
  have hnp_le_pa : newPages * 4096 ≤ pa := by
    have hr_le : freePhysRefund newReq + 8192 ≤ reallocPhysCost newReq := by
      unfold reallocPhysCost mallocPhysCost freePhysRefund
      simp only [Nat.not_lt.mpr hge, ↓reduceIte, proc_pageAlignUp_eq]; exact Nat.add_le_add_left (by decide) _
    pm_omega
  have hn48_g0 : decide ((st.groups[gPos]'hgPos).sc < 48) = false := decide_eq_false (by rw [hsc63]; unfold MMAP_SC; pm_omega)
  have hne_c : ∀ c < 48, ((st.groups[gPos]'hgPos).sc == c) = false := fun c hc => beq_false_of_ne (by rw [hsc63]; unfold MMAP_SC; pm_omega)
  have hsc_ok' : ∀ x ∈ st'.groups, x.sc < 48 ∨ x.sc = MMAP_SC := fun x hx => by
    rw [hst'_grps] at hx
    rcases List.mem_or_eq_of_mem_set hx with hm | rfl
    · exact hsc_ok0 x hm
    · exact Or.inr hsc63
  have hopc' : OldParentClosed gid0 st' := fun x hx hlt pid pidx hps => by
    rw [hst'_grps] at hx
    rcases List.mem_or_eq_of_mem_set hx with hm | rfl
    · exact hopc0 x hm hlt pid pidx hps
    · exact hopc0 _ (List.getElem_mem hgPos) hlt pid pidx hps
  have hwf' : AllNewSlottedWf gid0 st' := fun x hx hnx hltx => by
    rw [hst'_grps] at hx; rcases List.mem_or_eq_of_mem_set hx with hm | rfl
    · exact hwf0 x hm hnx hltx
    · change (st.groups[gPos]'hgPos).sc < 48 at hltx; rw [hsc63] at hltx; unfold MMAP_SC at hltx; pm_omega
  have hcaps' : DeserClassCapsOk gid0 uCap cumW cumCnt st' := by
    obtain ⟨l1, l2, u1, u2, n1, n2, r1, r2⟩ := hcaps0
    have htu' : newTotalSlottedUser gid0 st' = newTotalSlottedUser gid0 st := by
      unfold newTotalSlottedUser; rw [hst'_grps]
      exact congrArg List.sum (filter_map_set_eq_cond st.groups hgPos g' _ _ rfl (fun hb => by rw [hn48_g0, Bool.false_and] at hb; cases hb))
    have hcu' : ∀ c < 48, newClassUserAt gid0 c st' = newClassUserAt gid0 c st := fun c hc => by
      unfold newClassUserAt; rw [hst'_grps]
      exact congrArg List.sum (filter_map_set_eq_cond st.groups hgPos g' _ _ rfl (fun hb => by rw [hne_c c hc, Bool.false_and] at hb; cases hb))
    have hnc' : ∀ c < 48, newNestedCountAt gid0 c st' = newNestedCountAt gid0 c st := fun c hc => by
      unfold newNestedCountAt; rw [hst'_grps]; exact set_filter_len_eq st.groups hgPos g' _ (by change ((g'.mapPages == 0) && ((st.groups[gPos]'hgPos).sc == c) && _) = _; rw [hne_c c hc]; simp)
    have hrp' : ∀ c < 48, newRootPhysAt gid0 c st' = newRootPhysAt gid0 c st := fun c hc => by
      unfold newRootPhysAt; rw [hst'_grps]
      exact congrArg List.sum (filter_map_set_eq_cond st.groups hgPos g' _ _
        (by change (decide (0 < g'.mapPages) && ((st.groups[gPos]'hgPos).sc == c) && _) = _; rw [hne_c c hc]; simp)
        (fun hb => by rw [hne_c c hc] at hb; simp at hb))
    have hrm' : ∀ c < 48, newRootMappedAt gid0 c st' = newRootMappedAt gid0 c st := fun c hc => by
      unfold newRootMappedAt; rw [hst'_grps]; exact set_filter_len_eq st.groups hgPos g' _ (by change (decide (0 < g'.mapPages) && ((st.groups[gPos]'hgPos).sc == c) && _) = _; rw [hne_c c hc]; simp)
    exact ⟨l1, l2, htu' ▸ u1, fun c hc => by rw [hcu' c hc]; exact u2 c hc,
      fun c hc => by rw [hnc' c (by pm_omega)]; exact n1 c hc,
      fun c hlo hhi => by rw [hnc' c hhi]; exact n2 c hlo hhi,
      fun c hc hf => by rw [hrp' c hc, hrm' c hc]; exact r1 c hc hf,
      fun c hc ht => by rw [hrp' c hc, hrm' c hc]; exact r2 c hc ht⟩
  have hm63p_delta : mmap63PhysUsed st' + (st.groups[gPos]'hgPos).mapPages * 4096 = mmap63PhysUsed st + newPages * 4096 := by
    unfold mmap63PhysUsed; rw [hst'_grps]
    have hd := set_filter_phys_delta (·.sc == MMAP_SC) st.groups hgPos g' (beq_iff_eq.mpr hsc63) (beq_iff_eq.mpr hsc63)
    exact hd
  have hhp_delta : heapPhysUsed st' + (st.groups[gPos]'hgPos).mapPages * 4096 = heapPhysUsed st + newPages * 4096 := by
    unfold heapPhysUsed; rw [hmeta.1, hst'_grps]
    have hd := set_filter_phys_delta (fun _ => true) st.groups hgPos g' rfl rfl
    have hfl : ∀ l : List GroupDesc, l.filter (fun _ => true) = l := fun l => by induction l with | nil => rfl | cons _ _ ih => simp [ih]
    rw [hfl, hfl] at hd
    change ((st.groups.set gPos g').map GroupDesc.physBytes).sum + (st.groups[gPos]'hgPos).mapPages * 4096 =
      (st.groups.map GroupDesc.physBytes).sum + newPages * 4096 at hd
    pm_omega
  have hhs_eq : heapSlotsUsed st' = heapSlotsUsed st := by
    unfold heapSlotsUsed mappedGroupCount; rw [hmeta.1, hst'_grps]
    exact congrArg (2 * st.metaAreas.length + 2 * ·) (set_filter_len_eq st.groups hgPos g' _ (by
      change decide (0 < newPages) = decide (0 < (st.groups[gPos]'hgPos).mapPages)
      rw [decide_eq_true (by pm_omega), decide_eq_true hg0_mp_pos]))
  have hop' : oldSlottedPhys gid0 st' = oldSlottedPhys gid0 st := by
    unfold oldSlottedPhys; rw [hst'_grps]
    exact congrArg List.sum (filter_map_set_eq_cond st.groups hgPos g'
      (fun g => decide (g.sc < 48) && isOldGrp gid0 g) GroupDesc.physBytes rfl
      (fun hb => by rw [hn48_g0, Bool.false_and] at hb; cases hb))
  change DeserPoolPred _ _ _ _ _ _ _ _ _ _ _ _ _ st' _ _ _ _
  exact ⟨by unfold Gib2IfacePred at hgib0 ⊢; unfold heapPhysUsed at hhp_delta; pm_omega,
    hmeta.2.1 ▸ hgid0, hsc_ok', hopc', hwf', ma0, tm0, g0Sl0, oldPhys0, oldMap0, m63Phys0, m63Cnt0,
    usedSlack + 8192, cumW, cumCnt, hg0_tm, hmeta.1 ▸ hma_lo, hmeta.1 ▸ hma_hi, by rw [hmeta.2.2, hmeta.1]; exact htm0,
    by unfold oldSlottedGroupsLen; rw [hst'_grps, set_filter_len_eq st.groups hgPos g' _ rfl]; exact hog0,
    hop' ▸ hop0,
    by unfold oldMappedSlottedCnt; rw [hst'_grps, set_filter_len_eq st.groups hgPos g' _ (by change (decide ((st.groups[gPos]'hgPos).sc < 48) && _ && _) = _; rw [hn48_g0]; simp)]; exact hom0,
    by pm_omega, by unfold mmap63GroupsLen; rw [hst'_grps, set_filter_len_eq st.groups hgPos g' _ rfl]; exact hm63c0,
    by pm_omega, hw_sum0, hcnt_sum0, hcaps', by pm_omega, by pm_omega⟩

end LibsignalBinary.Proofs.Protocol.PoolAlloc4b1
