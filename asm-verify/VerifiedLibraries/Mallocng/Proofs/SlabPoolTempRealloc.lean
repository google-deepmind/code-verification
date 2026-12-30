/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.SlabPoolTempReallocBase

import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolProfileTransitions
import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolTransitions
import VerifiedLibraries.Mallocng.Proofs.Pure.FreePure
import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolIds
import VerifiedLibraries.Mallocng.Proofs.Pure.ReallocPure
import VerifiedLibraries.Mallocng.Proofs.Pure.ReallocSlackPure
import VerifiedLibraries.Mallocng.Proofs.Malloc
import VerifiedLibraries.Mallocng.Proofs.MallocImplMmap
import VerifiedLibraries.Mallocng.Proofs.MallocImplMmapBase
import VerifiedLibraries.Mallocng.Proofs.Free
import VerifiedLibraries.Mallocng.Proofs.Realloc
import VerifiedLibraries.Mallocng.Proofs.V5Helpers

/-!
# `.temp`-Kind Growing `realloc` Over `SlabPoolAt` & `SlabPool`

Proves `.temp`-kind growing `realloc(ptr, newReq)` over both `SlabPoolAt cfg` (parametric in
`cfg : Pure.SlabPoolProfile`) and `SlabPool cfg` (parametric in `cfg : Pure.SlabPoolBounds`),
charging zero `.perm` and zero `.struct`, preserving `tempUsed` (briefly peaking at `tempUsed + 1`
on the out-of-place fallback path), and updating `mmapPhysCapSum` / `mmapCount` by the exact delta
`recordTempRealloc`.

Built purely by shadow-`γ'` ghost-table cloning over `libc_realloc_grow_req_pqr_sym_ok_at`,
`libc_malloc_impl_{slotted,mmap}_id_open_ok_at`, and `libc_free_block_pq_sym_ok_at`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-! ## 1. Ghost-Table Cloning, Exclusivity, & Prefix-Agreement Helpers -/

/-- Two full fragments for the same key `k` against an authoritative ghost map are contradictory. -/
theorem ghostNatMap_auth_two_frags_false {γ : GName}
    {m : Nat → Option (List (BitVec 8))} {k : Nat} {bs1 bs2 : List (BitVec 8)} :
    (ghostNatMapAuth γ m ∗ ghostNatMapFrag γ k .full bs1 ∗ ghostNatMapFrag γ k .full bs2) ⊢
    |==> ⌜False⌝ := by
  have hupd : (ghostNatMapAuth γ m ∗ ghostNatMapFrag γ k .full bs1) ⊢
      |==> (ghostNatMapAuth γ (fun j => if j = k then some (bs2 ++ [0#8]) else m j) ∗
        ghostNatMapFrag γ k .full (bs2 ++ [0#8])) :=
    ghostNatMap_update (k := k) bs1 (bs2 ++ [0#8])
  have h1 : (ghostNatMapAuth γ m ∗ ghostNatMapFrag γ k .full bs1 ∗ ghostNatMapFrag γ k .full bs2) ⊢
      |==> ((ghostNatMapAuth γ (fun j => if j = k then some (bs2 ++ [0#8]) else m j) ∗
        ghostNatMapFrag γ k .full (bs2 ++ [0#8])) ∗ ghostNatMapFrag γ k .full bs2) :=
    Entails.trans (by sep_frame) (Entails.trans (sepConj_mono hupd .rfl) (bupd_frame_r _ _))
  refine Entails.trans h1 (bupd_mono ?_)
  have hlk : (ghostNatMapAuth γ (fun j => if j = k then some (bs2 ++ [0#8]) else m j) ∗
      ghostNatMapFrag γ k .full bs2) ⊢
      ⌜(if k = k then some (bs2 ++ [0#8]) else m k) = some bs2⌝ :=
    ghostNatMap_lookup
  refine Entails.trans ?_ (Entails.trans hlk (pure_elim fun h => ?_))
  · sep_cancel
  · simp only [↓reduceIte] at h
    have hlen := congrArg (Option.map List.length) h
    simp at hlen

/-- Allocate a fresh shadow ghost map `γ'` containing an exact clone of `m` on `[0, n)`
    together with all full fragments for keys `k < n` where `m k = some bs`. -/
theorem ghostNatMap_clone_table_prefix (m : Nat → Option (List (BitVec 8))) (n : Nat) :
    emp ⊢ |==> ∃ₛ γ' : GName,
      ghostNatMapAuth γ' (fun k => if k < n then m k else none) ∗
      sepList
        (fun k => match m k with | some bs => ghostNatMapFrag γ' k .full bs | none => emp)
        (List.range n) := by
  induction n with
  | zero =>
    refine Entails.trans ghostNatMap_alloc_empty (bupd_mono (sepExists_mono fun γ' => ?_))
    have hfn : (fun _ : Nat => (none : Option (List (BitVec 8)))) =
        (fun k => if k < 0 then m k else none) := by
      funext k; simp
    rw [hfn, List.range_zero]
    simp only [sepList_nil, sepConj_emp]
    exact .rfl
  | succ n ih =>
    refine Entails.trans ih (Entails.trans (bupd_mono ?_) (by rw [bupd_trans]; exact .rfl))
    refine sepExists_elim fun γ' => ?_
    refine Entails.trans ?_ (bupd_mono (sepExists_intro _ γ'))
    rw [List.range_succ, sepList_append]
    simp only [sepList_cons, sepList_nil, sepConj_emp]
    cases hmn : m n with
    | none =>
      have hfn : (fun k => if k < n then m k else none) =
          (fun k => if k < n + 1 then m k else none) := by
        funext k
        by_cases hkn : k < n
        · simp [hkn, show k < n + 1 by omega]
        · by_cases hkeq : k = n
          · subst hkeq; simp [hmn]
          · simp [hkn, show ¬ k < n + 1 by omega]
      rw [hfn, sepConj_emp]
      exact bupd_intro _
    | some bs =>
      have hfresh : (fun k => if k < n then m k else none) n = none := by simp
      have hins := ghostNatMap_insert (γ := γ') (m := fun k => if k < n then m k else none)
        (k := n) bs hfresh
      have hfn : (fun k' => if k' = n then some bs else if k' < n then m k' else none) =
          (fun k => if k < n + 1 then m k else none) := by
        funext k
        by_cases hkeq : k = n
        · subst hkeq; simp [hmn]
        · by_cases hkn : k < n
          · simp [hkeq, hkn, show k < n + 1 by omega]
          · simp [hkeq, hkn, show ¬ k < n + 1 by omega]
      rw [hfn] at hins
      refine Entails.trans (sepConj_mono hins .rfl) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      dsimp only
      sep_frame

private theorem ghostNatMap_insert_tombstones {γ : GName}
    (m : Nat → Option (List (BitVec 8))) (lo d : Nat)
    (hnone : ∀ k, lo ≤ k → m k = none) :
    ghostNatMapAuth γ m ⊢
      |==> ghostNatMapAuth γ (fun k => if lo ≤ k ∧ k < lo + d then some [] else m k) := by
  induction d with
  | zero =>
    have hfn : (fun k => if lo ≤ k ∧ k < lo + 0 then some [] else m k) = m := by
      funext k; simp; intro h1 h2; omega
    rw [hfn]; exact bupd_intro _
  | succ d ih =>
    refine Entails.trans ih (Entails.trans (bupd_mono ?_) (by rw [bupd_trans]; exact .rfl))
    have hfresh : (fun k => if lo ≤ k ∧ k < lo + d then some [] else m k) (lo + d) = none := by
      simp [hnone (lo + d) (by omega)]
    have hins := ghostNatMap_insert (γ := γ)
      (m := fun k => if lo ≤ k ∧ k < lo + d then some [] else m k) (k := lo + d) [] hfresh
    have hfn : (fun k' => if k' = lo + d then some [] else
        if lo ≤ k' ∧ k' < lo + d then some [] else m k') =
        (fun k => if lo ≤ k ∧ k < lo + (d + 1) then some [] else m k) := by
      funext k
      by_cases hk1 : k = lo + d
      · subst hk1; simp
      · by_cases hk2 : lo ≤ k ∧ k < lo + d
        · simp [hk1, hk2, show lo ≤ k ∧ k < lo + (d + 1) by omega]
        · simp [hk1, hk2, show ¬(lo ≤ k ∧ k < lo + (d + 1)) by omega]
    rw [hfn] at hins
    exact Entails.trans hins (bupd_mono (sepConj_elim_left _ _))

private theorem sepList_range_agree_lt {γ' : GName}
    {oldTable newTable : Nat → Option (List (BitVec 8))} {N0 : Nat}
    (hdom : ∀ k < N0, (oldTable k).isSome = true) :
    (ghostNatMapAuth γ' newTable ∗
      sepList (fun k => match oldTable k with | some bs => ghostNatMapFrag γ' k .full bs | none => emp)
        (List.range N0)) ⊢
      ⌜∀ k < N0, newTable k = oldTable k⌝ := by
  refine slab_entails_pure_forall fun k => slab_entails_pure_forall fun hk => ?_
  have hsome := hdom k hk
  cases hok : oldTable k with
  | none => simp [hok] at hsome
  | some bs =>
    have hlen : k < (List.range N0).length := by simp [hk]
    have hget : (List.range N0)[k]'hlen = k := List.getElem_range hlen
    rw [sepList_extract _ (List.range N0) k hlen, hget, hok]
    dsimp only
    refine Entails.trans (by sep_cancel : _ ⊢ ghostNatMapAuth γ' newTable ∗ ghostNatMapFrag γ' k .full bs) ?_
    exact ghostNatMap_lookup

private theorem sepList_range_erase_lookup {γ' : GName}
    {oldTable : Nat → Option (List (BitVec 8))} {N0 allocId0 k : Nat} {bs : List (BitVec 8)}
    (h0 : allocId0 < N0) (hk : k < N0) (hne : k ≠ allocId0) (hlk : oldTable k = some bs) :
    sepList (fun j => match oldTable j with | some b => ghostNatMapFrag γ' j .full b | none => emp)
      ((List.range N0).take allocId0 ++ (List.range N0).drop (allocId0 + 1)) ⊢
      ghostNatMapFrag γ' k .full bs := by
  let xs := (List.range N0).take allocId0 ++ (List.range N0).drop (allocId0 + 1)
  have hmem : k ∈ xs := by
    dsimp only [xs]
    rw [List.mem_append]
    by_cases hlt : k < allocId0
    · left
      rw [List.mem_iff_getElem]
      have hl : k < ((List.range N0).take allocId0).length := by simp; omega
      refine ⟨k, hl, ?_⟩
      simp
    · right
      rw [List.mem_iff_getElem]
      have hl : k - (allocId0 + 1) < ((List.range N0).drop (allocId0 + 1)).length := by simp; omega
      refine ⟨k - (allocId0 + 1), hl, ?_⟩
      simp; omega
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
  rw [sepList_extract _ xs idx hidx, hget, hlk]
  exact sepConj_elim_left _ _

private theorem allocTable_eq_tombstone_of_not_live {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) {k : Nat}
    (hlt : k < st.nextAllocId) (hn : k ∉ Pure.allUserAllocIds st) :
    st.allocTable k = some [] := by
  unfold Pure.MallocngState.allocTable
  cases hfind : st.groups.findSome? (Pure.groupAllocHit · k) with
  | none => simp [hlt]
  | some bs =>
    exfalso; apply hn
    rw [(Pure.allocTable_live_iff hinv k).1]
    refine ⟨bs, by unfold Pure.MallocngState.allocTable; rw [hfind], ?_⟩
    obtain ⟨g, _, hhit⟩ := List.exists_of_findSome?_eq_some hfind
    unfold Pure.groupAllocHit at hhit
    obtain ⟨⟨sl, idx⟩, _, hmatch⟩ := List.exists_of_findSome?_eq_some hhit
    cases sl with
    | free _ => simp at hmatch
    | nestedGroup _ _ _ => simp at hmatch
    | userAlloc aid req off =>
      dsimp only at hmatch
      split at hmatch
      · cases hmatch; exact Pure.encodeBlockInfo_length _
      · cases hmatch

private theorem allocTable_post_malloc_eq {st0 st1 : Pure.MallocngState}
    {oldTable : Nat → Option (List (BitVec 8))} {N0 allocId1 : Nat} {info1 : Pure.BlockInfo}
    (hinv0 : Pure.MallocngStateInv st0) (hinv1 : Pure.MallocngStateInv st1)
    (hna0 : st0.nextAllocId = N0)
    (haid_ge : N0 ≤ allocId1) (hna1 : st1.nextAllocId = allocId1 + 1)
    (hagree_lt : ∀ k < N0, st1.allocTable k = oldTable k)
    (hlk1 : st1.allocTable allocId1 = some (Pure.encodeBlockInfo info1))
    (hall_sub : ∀ x ∈ Pure.allUserAllocIds st1, x = allocId1 ∨ x ∈ Pure.allUserAllocIds st0) :
    st1.allocTable = fun k =>
      if k < N0 then oldTable k
      else if k < allocId1 then some []
      else if k = allocId1 then some (Pure.encodeBlockInfo info1)
      else none := by
  funext k
  by_cases hk0 : k < N0
  · simp [hk0, hagree_lt k hk0]
  · by_cases hk1 : k < allocId1
    · simp only [hk0, hk1, ↓reduceIte]
      refine allocTable_eq_tombstone_of_not_live hinv1 (by omega) fun hm => ?_
      rcases hall_sub k hm with hEq | hm0
      · omega
      · obtain ⟨bs, hbs, _⟩ := (Pure.allocTable_live_iff hinv0 k).1.mp hm0
        have hlt0 : k < st0.nextAllocId := (Pure.allocTable_isSome_iff_lt_nextAllocId hinv0 k).1 (by simp [hbs])
        omega
    · by_cases hkeq : k = allocId1
      · subst hkeq; simp [hk0, hk1, hlk1]
      · simp only [hk0, hk1, hkeq, ↓reduceIte]
        cases hk_val : st1.allocTable k with
        | none => rfl
        | some bs =>
          have hlt1 : k < st1.nextAllocId := (Pure.allocTable_isSome_iff_lt_nextAllocId hinv1 k).1 (by simp [hk_val])
          omega

/-! ## 2. Unified Shadow-`γ'` `.temp` Growth `realloc` Core -/

private structure TempPoolOps where
  Inv : SlabPoolBudget → (Nat → Option (List (BitVec 8))) → HeapStatePred
  BudgetOk : SlabPoolBudget → Prop
  RegOk : SlabPoolBudget → Nat → Prop
  inv_budget : ∀ {b t st pa pe sa se}, Inv b t st pa pe sa se → BudgetOk b
  shiftMono : ∀ {b t st pa1 pa2 pe sa1 sa2 se}, pa2 ≤ pa1 → sa2 ≤ sa1 →
    Inv b t st pa1 pe sa1 se → Inv b t st pa2 (pa1 - pa2 + pe) sa2 (sa1 - sa2 + se)
  rebudget_zero : ∀ {b t st pa pe sa se}, Inv b t st pa pe sa se → Inv b t st 0 (pa + pe) 0 (sa + se)
  of_budget_sum_le : ∀ {b t st pa1 pe1 sa1 se1 pa2 pe2 sa2 se2},
    Inv b t st pa1 pe1 sa1 se1 → pa1 + pe1 ≤ pa2 + pe2 → sa1 + se1 ≤ sa2 + se2 →
    Inv b t st pa2 pe2 sa2 se2
  tempTable_none_of_ge : ∀ {b t st pa pe sa se aid},
    Inv b t st pa pe sa se → st.nextAllocId ≤ aid → t aid = none
  headroom : ∀ {b t st pa pe sa se req},
    Inv b t st pa pe sa se → RegOk b req →
    req ≤ 2 ^ 30 ∧ req ≤ Pure.MAX_MALLOC_REQ ∧ Pure.mmapAllocPageBytes req 4080 ≤ Pure.GIB2_SLOT_BYTES ∧
    Pure.mallocPhysCost req ≤ Pure.reallocPhysCost req ∧
    Pure.mallocSlotsCost req ≤ Pure.reallocSlotsCost req ∧
    Pure.reallocPhysCost req ≤ pa + pe ∧ Pure.reallocSlotsCost req ≤ sa + se
  alloc_slotted : ∀ {b t st st'' req allocId pe se physRem slotsRem},
    Inv b t st pe 0 se 0 → BudgetOk (b.recordAlloc .temp req) →
    1 ≤ req → req < Pure.MMAP_THRESHOLD →
    SlottedOpenIdStepAt .gib2 false req pe se st st'' allocId physRem slotsRem →
    Inv (b.recordAlloc .temp req) (Pure.tempTableAlloc t .temp allocId) st'' 0 physRem 0 slotsRem
  alloc_mmap63 : ∀ {b t st st' newG req pe se physRem slotsRem},
    Inv b t st pe 0 se 0 → BudgetOk (b.recordAlloc .temp req) →
    Pure.MMAP_THRESHOLD ≤ req → req ≤ Pure.MAX_MALLOC_REQ →
    Pure.mallocPhysCost req ≤ pe → Pure.mallocSlotsCost req ≤ se →
    Mmap63OpenStepAt .gib2 false req pe se st st' newG physRem slotsRem →
    Inv (b.recordAlloc .temp req) (Pure.tempTableAlloc t .temp st.nextAllocId) st' 0 physRem 0 slotsRem
  free_temp : ∀ {b t st st2 pe se pa sa gPos idx allocId req off unmapPages}
    {hgPos : gPos < st.groups.length} {hidx : idx < (st.groups[gPos]'hgPos).slots.length},
    Inv b t st pa pe sa se → t allocId = some [1#8] →
    (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
    FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages →
    Inv (b.recordFree .temp req) (Pure.tempTableRetire t allocId) st2
      (pa + Pure.freePhysRefund req) (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
      sa (se + if 0 < unmapPages then 2 else 0)
  realloc_in_place_temp : ∀ {b t st gPos idx allocId oldReq newReq off pa pe sa se}
    {hgPos : gPos < st.groups.length} {hidx : idx < (st.groups[gPos]'hgPos).slots.length},
    Inv b t st pa pe sa se →
    (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off →
    (st.groups[gPos]'hgPos).sc < 48 → oldReq ≤ newReq →
    newReq ≤ ((st.groups[gPos]'hgPos).stride - 4) - 16 * off → newReq < Pure.MMAP_THRESHOLD →
    Inv (recordTempRealloc b oldReq newReq) t (Pure.inPlaceResizeState st gPos idx allocId newReq off)
      (pa - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
      (pa - (pa - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq) + pe)
      (sa - Pure.reallocSlotsCost newReq)
      (sa - (sa - Pure.reallocSlotsCost newReq) + se)
  realloc_mremap_temp : ∀ {b t st newBase gPos allocId oldReq newReq off newPages pa pe sa se}
    {hgPos : gPos < st.groups.length} {hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length},
    Inv b t st pa pe sa se → BudgetOk (b.recordAlloc .temp newReq) →
    4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pa + pe ≤
      Pure.MAX_HEAP_PHYS_INIT →
    (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off →
    (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC → (st.groups[gPos]'hgPos).mapPages ≤ newPages →
    newPages * 4096 = Pure.mmapAllocPageBytes newReq (16 * off) → Pure.MMAP_THRESHOLD ≤ newReq →
    Pure.reallocPhysCost newReq ≤ pa →
    Pure.PURE_MMAP_MIN_ADDR ≤ newBase.toNat → newBase.toNat % 4096 = 0 →
    newBase.toNat + newPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT →
    Inv (recordTempRealloc b oldReq newReq) t
      (Pure.mremapResizeState st gPos newBase newPages allocId newReq off)
      (pa - (newPages * 4096 - (st.groups[gPos]'hgPos).mapPages * 4096)) pe sa se

private def TempPoolOps.heap (ops : TempPoolOps) (γ γTemp : GName) (pl : LinkPlacement)
    (b : SlabPoolBudget) : SepProp :=
  ∃ₛ tempTable : Nat → Option (List (BitVec 8)),
    ghostNatMapAuth γTemp tempTable ∗ MallocngHeapPAt .gib2 (ops.Inv b tempTable) γ pl 0 0

private theorem libc_realloc_tempPoolOps_grow_ok (ops : TempPoolOps)
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat) (b : SlabPoolBudget) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocCustomSpec 4960
        (fun p newReq =>
          ⌜p = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ 1 ≤ oldReq ∧ oldReq ≤ newReq ∧
            1 ≤ newReq ∧ (ops.BudgetOk b → ops.BudgetOk (b.recordAlloc .temp newReq)) ∧
            ops.RegOk b newReq⌝ ∗
          ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          SlabBlock γ γTemp .temp ptr oldReq ∗
          ops.heap γ γTemp pl b)
        (fun _ newReq newPtr =>
          ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
          ptsTo newPtr .full bs ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
          SlabBlock γ γTemp .temp newPtr newReq ∗
          ops.heap γ γTemp pl (recordTempRealloc b oldReq newReq))) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [reallocCustomSpec]
  let newReq := rb0.x1.toNat
  refine Reaches.assert_pure
    (φ := rb0.x0 = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ 1 ≤ oldReq ∧ oldReq ≤ newReq ∧
      1 ≤ newReq ∧ (ops.BudgetOk b → ops.BudgetOk (b.recordAlloc .temp newReq)) ∧ ops.RegOk b newReq)
    (by sep_frame)
    fun ⟨hp_eq, hptr_nz, hlen_bs, hold1, hle_grow, hnew1, hbb, hreg⟩ => ?_
  rw [SlabBlock_temp]; unfold TempPoolOps.heap MallocngBlockWithId MallocngHeapPAt
  conv => lhs; simp only [sepExists_sepConj_right, sepExists_sepConj_left]
  refine Reaches.exists_left fun tempTable => Reaches.exists_left fun st0 =>
    Reaches.exists_left fun pe0 => Reaches.exists_left fun se0 =>
    Reaches.exists_left fun retired0 => Reaches.exists_left fun allocId0 =>
    Reaches.exists_left fun info0 => ?_
  refine Reaches.assert_pure
    (φ := oldReq ≤ Pure.MAX_MALLOC_REQ ∧
      (ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + oldReq ≤ 2 ^ 64 ∧
        info0.ptr = ptr ∧ info0.reqSize = oldReq) ∧
      (Pure.MallocngStateInv st0 ∧
        4096 * st0.metaAreas.length + (st0.groups.map Pure.GroupDesc.physBytes).sum +
          0 + pe0 ≤ maxHeapPhysInit .gib2 ∧
        ops.Inv b tempTable st0 0 pe0 0 se0))
    (by sep_frame)
    fun ⟨hold_max, ⟨_, hptr_al0, hptr_640, hinfo0_ptr, hinfo0_req⟩, ⟨hinv0, hcap0, hP0⟩⟩ => ?_
  refine Reaches.assert_pure (φ := tempTable allocId0 = some [1#8])
    (Entails.trans (by sep_cancel) ghostNatMap_lookup) fun htemp_hit => ?_
  refine Reaches.assert_pure (φ := st0.allocTable allocId0 = some (Pure.encodeBlockInfo info0))
    (Entails.trans (by sep_cancel) ghostNatMap_lookup) fun htbl0_hit => ?_
  let N0 := st0.nextAllocId
  let oldTable := st0.allocTable
  have haid0_lt : allocId0 < N0 :=
    (Pure.allocTable_isSome_iff_lt_nextAllocId hinv0 allocId0).1 (by simp [htbl0_hit])
  have hdom0 : ∀ k < N0, (oldTable k).isSome = true := fun k hk =>
    (Pure.allocTable_isSome_iff_lt_nextAllocId hinv0 k).2 hk
  have hnone0 : ∀ k, N0 ≤ k → oldTable k = none := fun k hk => by
    cases hv : oldTable k with
    | none => rfl
    | some bs =>
      have := (Pure.allocTable_isSome_iff_lt_nextAllocId hinv0 k).1
        (by dsimp only [oldTable] at hv; simp [hv]); omega
  have hold_req64 : info0.reqSize < 2 ^ 64 := by
    rw [hinfo0_req]; unfold Pure.MAX_MALLOC_REQ at hold_max; omega
  obtain ⟨gPos0, idx0, hg0, hi0, off0, _, hsl0, hp0, _⟩ :=
    Pure.lookupUserAlloc hinv0 hold_req64 htbl0_hit
  have hp0' : ptr = (st0.groups[gPos0]'hg0).slotAddr idx0 + BitVec.ofNat 64 (16 * off0) := by
    rw [← hinfo0_ptr]; exact hp0
  have huniq0_ent : sepList (groupSepAt .gib2) st0.groups ⊢
      ⌜∀ (gPos idx aid r off : Nat) (hg : gPos < st0.groups.length)
        (hi : idx < (st0.groups[gPos]'hg).slots.length),
        (st0.groups[gPos]'hg).slots[idx]'hi = .userAlloc aid r off →
        ptr = (st0.groups[gPos]'hg).slotAddr idx + BitVec.ofNat 64 (16 * off) →
        aid = allocId0⌝ :=
    slab_entails_pure_forall fun gPos => slab_entails_pure_forall fun idx =>
      slab_entails_pure_forall fun aid => slab_entails_pure_forall fun r =>
        slab_entails_pure_forall fun off => slab_entails_pure_forall fun hg =>
          slab_entails_pure_forall fun hi => slab_entails_pure_forall fun hsl =>
            slab_entails_pure_forall fun hp =>
              userAlloc_allocId_eq_of_groupsSep hg hi hsl hp hg0 hi0 hsl0 hp0'
  refine Reaches.assert_pure
    (φ := ∀ (gPos idx aid r off : Nat) (hg : gPos < st0.groups.length)
      (hi : idx < (st0.groups[gPos]'hg).slots.length),
      (st0.groups[gPos]'hg).slots[idx]'hi = .userAlloc aid r off →
      ptr = (st0.groups[gPos]'hg).slotAddr idx + BitVec.ofNat 64 (16 * off) →
      aid = allocId0)
    (Entails.trans (by sep_cancel) huniq0_ent) fun huniq0 => ?_
  have hbOut_temp : ops.BudgetOk (b.recordAlloc .temp newReq) := hbb (ops.inv_budget hP0)
  obtain ⟨hnew_1g, hnew_max, hnew_gib2, hm_p, hm_s, hrc_p, hrc_s⟩ := ops.headroom hP0 hreg
  let pa0 := Pure.reallocPhysCost newReq
  let sa0 := Pure.reallocSlotsCost newReq
  have hnew_slot : Pure.mmapAllocPageBytes newReq 4080 ≤ VaGranularity.gib2.maxLargeVmaBytes := by
    unfold VaGranularity.maxLargeVmaBytes; dsimp only; exact hnew_gib2
  have hnew_mslot : newReq ≤ maxMmapSlotReqAt .gib2 := by
    unfold maxMmapSlotReqAt; dsimp only; omega
  -- Clone `oldTable` on `[0, N0)` to shadow `γ'` via `Reaches.bupd_left`:
  refine Reaches.bupd_left
    (Q := ∃ₛ γ' : GName,
      ghostNatMapAuth γ' oldTable ∗
      sepList (fun k => match oldTable k with | some b => ghostNatMapFrag γ' k .full b | none => emp)
        (List.range N0) ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4960 ∗
        ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        ghostNatMapFrag γ allocId0 .full (Pure.encodeBlockInfo info0) ∗
        ghostNatMapFrag γTemp allocId0 .full [1#8] ∗
        ghostNatMapAuth γTemp tempTable ∗
        ghostNatMapAuth γ st0.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retired0 ∗
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st0 ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        brkOwn st0.brkStart st0.brkCur ∗ ErrnoOwn ∗
        protNoneRange st0.availMetaAreaBrk (4096 * st0.availMetaAreas) ∗
        sepList (metaAreaSep st0.secret) st0.metaAreas ∗
        sepList (freeMetaNodeSep st0.freeMetaRing) st0.freeMetaRing.zipIdx ∗
        sepList (groupSepAt .gib2) st0.groups ∗
        physMem (0 + pe0) ∗ vaSlotsAt .gib2 (0 + se0)))
    (by
      have hfn : (fun k => if k < N0 then oldTable k else none) = oldTable := by
        funext k; by_cases hk : k < N0
        · simp [hk]
        · simp [hk, hnone0 k (by omega)]
      refine Entails.trans (by rw [emp_sepConj]; exact .rfl)
        (Entails.trans (sepConj_mono (ghostNatMap_clone_table_prefix oldTable N0) .rfl) ?_)
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      rw [sepExists_sepConj_left]; refine sepExists_mono fun γ' => ?_
      rw [hfn]; sep_frame) ?_
  refine Reaches.exists_left fun γ' => ?_
  -- Define pure `P`, `Q`, `R : HeapStatePred`:
  let P : HeapStatePred := fun st pa pe sa se =>
    ops.Inv b tempTable st pa pe sa se ∧
    st.nextAllocId = N0 ∧ st.allocTable = oldTable ∧
    ∀ (gPos idx aid r off : Nat) (hg : gPos < st.groups.length)
      (hi : idx < (st.groups[gPos]'hg).slots.length),
      (st.groups[gPos]'hg).slots[idx]'hi = .userAlloc aid r off →
      ptr = (st.groups[gPos]'hg).slotAddr idx + BitVec.ofNat 64 (16 * off) →
      aid = allocId0
  let Q : HeapStatePred := fun st pa pe sa se =>
    ∃ (allocId1 : Nat) (info1 : Pure.BlockInfo),
      N0 ≤ allocId1 ∧ st.nextAllocId = allocId1 + 1 ∧
      ops.Inv (b.recordAlloc .temp newReq) (Pure.tempTableAlloc tempTable .temp allocId1) st pa pe sa se ∧
      st.allocTable = (fun k =>
        if k < N0 then oldTable k
        else if k < allocId1 then some []
        else if k = allocId1 then some (Pure.encodeBlockInfo info1)
        else none)
  let R : HeapStatePred := fun st pa pe sa se =>
    (st.nextAllocId = N0 ∧
      ops.Inv (recordTempRealloc b oldReq newReq) tempTable st pa pe sa se ∧
      ∃ info' : Pure.BlockInfo,
        st.allocTable = fun k => if k = allocId0 then some (Pure.encodeBlockInfo info') else oldTable k) ∨
    (∃ (allocId1 : Nat) (info1 : Pure.BlockInfo),
      N0 ≤ allocId1 ∧ st.nextAllocId = allocId1 + 1 ∧
      ops.Inv (recordTempRealloc b oldReq newReq)
        (Pure.tempTableRetire (Pure.tempTableAlloc tempTable .temp allocId1) allocId0) st pa pe sa se ∧
      st.allocTable = fun k =>
        if k = allocId0 then some []
        else if k < N0 then oldTable k
        else if k < allocId1 then some []
        else if k = allocId1 then some (Pure.encodeBlockInfo info1)
        else none)
  have hR_mono : R.ShiftMono := HeapStatePred.ShiftMono.mk fun hp hs h => by
    rcases h with ⟨hna, hinv, htbl⟩ | ⟨aid1, inf1, hge, hna, hinv, htbl⟩
    · exact Or.inl ⟨hna, ops.shiftMono hp hs hinv, htbl⟩
    · exact Or.inr ⟨aid1, inf1, hge, hna, ops.shiftMono hp hs hinv, htbl⟩
  have hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_cancel)
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_cancel)
  have hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_cancel)
  have hdeps_ctx : ctx ⊢ deps.Ctx :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_cancel)
  have hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_cancel)
  have hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_cancel)
  have hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
    Entails.trans hctx (Entails.trans (by unfold MallocngCodeRodataCtx MallocngLibcAuxvCtx; sep_cancel)
      need_locks_zero_of_libcCtx)
  -- Build `h_malloc` (`P → Q`) using a fresh checker ghost map `γ_chk` to extract exact `allocTable`:
  have h_malloc : AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocReqStepSpec (MallocngHeapPAt .gib2 P γ' pl) (MallocngHeapPAt .gib2 Q γ' pl)
        (MallocngBlock γ') newReq pa0 sa0 4880) := by
    apply AbiCallOk.of_exact_stack; intro rbm hspm
    dsimp only [mallocReqStepSpec, mallocNonOomSpec]
    refine Reaches.assert_pure
      (φ := rbm.x0.toNat = newReq ∧ 1 ≤ newReq ∧ newReq ≤ Pure.MAX_MALLOC_REQ ∧
        Pure.mallocPhysCost newReq ≤ pa0 ∧ Pure.mallocSlotsCost newReq ≤ sa0)
      (by sep_frame) fun ⟨hx0_m, _, _, hm_pa0, hm_sa0⟩ => ?_
    unfold MallocngHeapPAt
    conv => lhs; simp only [sepExists_sepConj_right, sepExists_sepConj_left]
    refine Reaches.exists_left fun st_m => Reaches.exists_left fun pe_m =>
      Reaches.exists_left fun se_m => Reaches.exists_left fun ret_m => ?_
    refine Reaches.assert_pure
      (φ := Pure.MallocngStateInv st_m ∧
        4096 * st_m.metaAreas.length + (st_m.groups.map Pure.GroupDesc.physBytes).sum +
          pa0 + pe_m ≤ maxHeapPhysInit .gib2 ∧ P st_m pa0 pe_m sa0 se_m)
      (by sep_frame) fun ⟨hinv_m, hcap_m, hP_m, hna_m, htbl_m, _⟩ => ?_
    have hP_m_open : ops.Inv b tempTable st_m (pa0 + pe_m) 0 (sa0 + se_m) 0 :=
      ops.of_budget_sum_le hP_m (by omega) (by omega)
    -- Allocate temporary `γ_chk` cloned from `oldTable` on `[0, N0)` to witness `st1.allocTable` on `< N0`:
    refine Reaches.bupd_left
      (Q := ∃ₛ γ_chk : GName,
        ghostNatMapAuth γ_chk oldTable ∗
        sepList (fun k => match oldTable k with | some b => ghostNatMapFrag γ_chk k .full b | none => emp)
          (List.range N0) ∗
        (ctx ∗ regsOwn rbm ∗ StackBelow rbm.sp 4880 ∗
          ghostNatMapAuth γ' st_m.allocTable ∗
          sepList (fun aid => ghostNatMapFrag γ' aid .full []) ret_m ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st_m ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          brkOwn st_m.brkStart st_m.brkCur ∗ ErrnoOwn ∗
          protNoneRange st_m.availMetaAreaBrk (4096 * st_m.availMetaAreas) ∗
          sepList (metaAreaSep st_m.secret) st_m.metaAreas ∗
          sepList (freeMetaNodeSep st_m.freeMetaRing) st_m.freeMetaRing.zipIdx ∗
          sepList (groupSepAt .gib2) st_m.groups ∗
          physMem (pa0 + pe_m) ∗ vaSlotsAt .gib2 (sa0 + se_m)))
      (by
        have hfn : (fun k => if k < N0 then oldTable k else none) = oldTable := by
          funext k; by_cases hk : k < N0
          · simp [hk]
          · simp [hk, hnone0 k (by omega)]
        refine Entails.trans (by rw [emp_sepConj]; exact .rfl)
          (Entails.trans (sepConj_mono (ghostNatMap_clone_table_prefix oldTable N0) .rfl) ?_)
        refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
        rw [sepExists_sepConj_left]; refine sepExists_mono fun γ_chk => ?_
        rw [hfn]; sep_frame) ?_
    refine Reaches.exists_left fun γ_chk => ?_
    let frame_m : SepProp :=
      sepList (fun k => match oldTable k with | some b => ghostNatMapFrag γ_chk k .full b | none => emp)
        (List.range N0) ∗
      ghostNatMapAuth γ' oldTable ∗
      sepList (fun aid => ghostNatMapFrag γ' aid .full []) ret_m
    -- Shared postcondition transfer from `γ_chk` back to `γ'`:
    have hfinish_m : ∀ (st1 : Pure.MallocngState) (allocId1 physRem slotsRem : Nat) (newPtr : BitVec 64),
        Pure.MallocngStateInv st1 →
        4096 * st1.metaAreas.length + (st1.groups.map Pure.GroupDesc.physBytes).sum +
          physRem ≤ maxHeapPhysInit .gib2 →
        N0 ≤ allocId1 → st1.nextAllocId = allocId1 + 1 →
        (∀ x ∈ Pure.allUserAllocIds st1, x = allocId1 ∨ x ∈ Pure.allUserAllocIds st_m) →
        ops.Inv (b.recordAlloc .temp newReq) (Pure.tempTableAlloc tempTable .temp allocId1)
          st1 0 physRem 0 slotsRem →
        (pa0 - Pure.mallocPhysCost newReq) ≤ physRem →
        (sa0 - Pure.mallocSlotsCost newReq) ≤ slotsRem →
        (ptsToUninit newPtr newReq ∗ MallocngBlockWithId γ_chk allocId1 newPtr newReq ∗
          mmapOpenHeapSepAt .gib2 γ_chk pl st1 [] physRem slotsRem ∗ frame_m) ⊢
          |==> (ptsToUninit newPtr newReq ∗ MallocngBlock γ' newPtr newReq ∗
            MallocngHeapPAt .gib2 Q γ' pl
              (pa0 - Pure.mallocPhysCost newReq) (sa0 - Pure.mallocSlotsCost newReq)) := by
      intro st1 aid1 physRem slotsRem newPtr hinv1 hcap1 haid_ge hna1 hall_sub hQinv hpr hsr
      unfold MallocngBlockWithId mmapOpenHeapSepAt allocMetaStateSepAt
      simp only [sepList_nil, sepExists_sepConj_left, sepExists_sepConj_right]
      refine sepExists_elim fun info1 => ?_
      refine Entails.trans
        (sepAnd_intro (by sep_cancel : _ ⊢
          ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newReq ≤ 2 ^ 64 ∧
            info1.ptr = newPtr ∧ info1.reqSize = newReq⌝) .rfl) ?_
      rw [pers_and_eq_sepConj]
      refine pure_sepConj_elim_left fun ⟨hnz1, hal1, h641, hip1, hir1⟩ => ?_
      have hlk1_ent : (ghostNatMapAuth γ_chk st1.allocTable ∗
          ghostNatMapFrag γ_chk aid1 .full (Pure.encodeBlockInfo info1)) ⊢
          ⌜st1.allocTable aid1 = some (Pure.encodeBlockInfo info1)⌝ := ghostNatMap_lookup
      refine Entails.trans (sepAnd_intro (Entails.trans (by sep_cancel) hlk1_ent) .rfl) ?_
      rw [pers_and_eq_sepConj]; refine pure_sepConj_elim_left fun hlk1 => ?_
      have hlt_ent := sepList_range_agree_lt (γ' := γ_chk) (newTable := st1.allocTable) hdom0
      refine Entails.trans (sepAnd_intro (Entails.trans (by dsimp only [frame_m]; sep_cancel) hlt_ent) .rfl) ?_
      rw [pers_and_eq_sepConj]; refine pure_sepConj_elim_left fun hagree_lt => ?_
      have htbl1 : st1.allocTable = fun k =>
          if k < N0 then oldTable k else if k < aid1 then some []
          else if k = aid1 then some (Pure.encodeBlockInfo info1) else none :=
        allocTable_post_malloc_eq hinv_m hinv1 hna_m haid_ge hna1 hagree_lt hlk1 hall_sub
      -- Update `ghostNatMapAuth γ' oldTable` with tombstones `[N0, aid1)` and `aid1 ↦ encodeBlockInfo info1`:
      have htomb := ghostNatMap_insert_tombstones (γ := γ') oldTable N0 (aid1 - N0) hnone0
      have hmid_eq : (fun k => if N0 ≤ k ∧ k < N0 + (aid1 - N0) then some [] else oldTable k) =
          (fun k => if k < N0 then oldTable k else if k < aid1 then some [] else none) := by
        funext k
        by_cases hk0 : k < N0
        · simp [hk0, show ¬(N0 ≤ k ∧ k < N0 + (aid1 - N0)) by omega]
        · by_cases hk1 : k < aid1
          · simp [hk0, hk1, show N0 ≤ k ∧ k < N0 + (aid1 - N0) by omega]
          · simp [hk0, hk1, show ¬(N0 ≤ k ∧ k < N0 + (aid1 - N0)) by omega, hnone0 k (by omega)]
      rw [hmid_eq] at htomb
      have hfresh1 : (fun k => if k < N0 then oldTable k else if k < aid1 then some [] else none) aid1 = none := by
        simp [show ¬ aid1 < N0 by omega]
      have hins1 := ghostNatMap_insert (γ := γ')
        (m := fun k => if k < N0 then oldTable k else if k < aid1 then some [] else none)
        (k := aid1) (Pure.encodeBlockInfo info1) hfresh1
      have hfin_eq : (fun k' => if k' = aid1 then some (Pure.encodeBlockInfo info1) else
          if k' < N0 then oldTable k' else if k' < aid1 then some [] else none) = st1.allocTable := by
        rw [htbl1]; funext k
        by_cases hk0 : k < N0
        · simp [hk0, show k ≠ aid1 by omega]
        · by_cases hk1 : k < aid1
          · simp [hk0, hk1, show k ≠ aid1 by omega]
          · by_cases hkeq : k = aid1
            · subst hkeq; simp [hk0, hk1]
            · simp [hk0, hk1, hkeq]
      rw [hfin_eq] at hins1
      have hupd_g' : ghostNatMapAuth γ' oldTable ⊢
          |==> (ghostNatMapAuth γ' st1.allocTable ∗
            ghostNatMapFrag γ' aid1 .full (Pure.encodeBlockInfo info1)) :=
        Entails.trans htomb (Entails.trans (bupd_mono hins1) (by rw [bupd_trans]; exact .rfl))
      have hQ_at : Q st1 (pa0 - Pure.mallocPhysCost newReq) (physRem - (pa0 - Pure.mallocPhysCost newReq))
          (sa0 - Pure.mallocSlotsCost newReq) (slotsRem - (sa0 - Pure.mallocSlotsCost newReq)) :=
        ⟨aid1, info1, haid_ge, hna1,
          ops.of_budget_sum_le hQinv (by omega) (by omega), htbl1⟩
      refine Entails.trans
        (by dsimp only [frame_m]; sep_cancel : _ ⊢
          ghostNatMapAuth γ' oldTable ∗
          (ptsToUninit newPtr newReq ∗ sepList (fun aid => ghostNatMapFrag γ' aid .full []) ret_m ∗
            mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st1 ∗
            ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
            ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
            brkOwn st1.brkStart st1.brkCur ∗ ErrnoOwn ∗
            protNoneRange st1.availMetaAreaBrk (4096 * st1.availMetaAreas) ∗
            sepList (metaAreaSep st1.secret) st1.metaAreas ∗
            sepList (freeMetaNodeSep st1.freeMetaRing) st1.freeMetaRing.zipIdx ∗
            sepList (groupSepAt .gib2) st1.groups ∗
            physMem physRem ∗ vaSlotsAt .gib2 slotsRem)) ?_
      refine Entails.trans (sepConj_mono hupd_g' .rfl) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
      have hblk' : ghostNatMapFrag γ' aid1 .full (Pure.encodeBlockInfo info1) ⊢
          MallocngBlock γ' newPtr newReq := by
        unfold MallocngBlock
        refine Entails.trans ?_ (sepExists_intro _ aid1)
        refine Entails.trans ?_ (sepExists_intro _ info1)
        exact pure_sepConj_intro_left ⟨hnz1, hal1, h641, hip1, hir1⟩ .rfl
      have hheap' :
          (ghostNatMapAuth γ' st1.allocTable ∗
            sepList (fun aid => ghostNatMapFrag γ' aid .full []) ret_m ∗
            mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st1 ∗
            ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
            ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
            brkOwn st1.brkStart st1.brkCur ∗ ErrnoOwn ∗
            protNoneRange st1.availMetaAreaBrk (4096 * st1.availMetaAreas) ∗
            sepList (metaAreaSep st1.secret) st1.metaAreas ∗
            sepList (freeMetaNodeSep st1.freeMetaRing) st1.freeMetaRing.zipIdx ∗
            sepList (groupSepAt .gib2) st1.groups ∗
            physMem physRem ∗ vaSlotsAt .gib2 slotsRem) ⊢
          MallocngHeapPAt .gib2 Q γ' pl
            (pa0 - Pure.mallocPhysCost newReq) (sa0 - Pure.mallocSlotsCost newReq) := by
        unfold MallocngHeapPAt
        refine Entails.trans ?_ (sepExists_intro _ st1)
        refine Entails.trans ?_ (sepExists_intro _ (physRem - (pa0 - Pure.mallocPhysCost newReq)))
        refine Entails.trans ?_ (sepExists_intro _ (slotsRem - (sa0 - Pure.mallocSlotsCost newReq)))
        refine Entails.trans ?_ (sepExists_intro _ ret_m)
        have hpeq : (pa0 - Pure.mallocPhysCost newReq) + (physRem - (pa0 - Pure.mallocPhysCost newReq)) = physRem := by omega
        have hseq : (sa0 - Pure.mallocSlotsCost newReq) + (slotsRem - (sa0 - Pure.mallocSlotsCost newReq)) = slotsRem := by omega
        rw [hpeq, hseq]
        exact pure_sepConj_intro_left ⟨hinv1, by omega, hQ_at⟩ .rfl
      refine Entails.trans ?_ (sepConj_mono .rfl (sepConj_mono hblk' hheap'))
      sep_frame
    apply slab_reaches_abi_bupd_post
    by_cases hlt : newReq < Pure.MMAP_THRESHOLD
    · have hopen := AbiCallOk.frame frame_m
        (libc_malloc_impl_slotted_id_open_ok_at (vg := .gib2) (γ := γ_chk) hpl deps hctx
          st_m [] (pa0 + pe_m) (sa0 + se_m) 4880 false (by decide)) rbm 4880 hspm (Nat.le_refl _)
      refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
      · dsimp only [AbiSpec.frame, mallocImplSlottedOpenIdSpecAt, frame_m]
        unfold mmapOpenHeapSepAt allocMetaStateSepAt
        rw [hx0_m, htbl_m, sepList_nil]
        have hp_in : 1 ≤ newReq ∧ newReq < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st_m ∧
            Pure.mallocPhysCost newReq ≤ pa0 + pe_m ∧ Pure.mallocSlotsCost newReq ≤ sa0 + se_m ∧
            4096 * st_m.metaAreas.length + (st_m.groups.map Pure.GroupDesc.physBytes).sum +
              (pa0 + pe_m) ≤ maxHeapPhysInit .gib2 ∧
            metaShiftGuardAt .gib2 st_m 25 :=
          ⟨hnew1, hlt, hinv_m, by omega, by omega, by omega, trivial⟩
        sep_frame
      · intro _
        refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
        dsimp only [AbiSpec.frame, mallocImplSlottedOpenIdSpecAt]
        rw [hx0_m]; simp only [sepExists_sepConj_left]
        refine sepExists_elim fun aid1 => sepExists_elim fun st1 =>
          sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hnz, hal, hva, h64, hstep⟩ => ?_
        have hQinv := ops.alloc_slotted hP_m_open hbOut_temp hnew1 hlt hstep
        obtain ⟨hinv1, hcap1, _, _, haid_ge, hna1, sc, gPos, stMid, hgPos, off, haid_mid, hsc48,
          hch, hok_s, hex_all, _, _, hstOut⟩ := hstep
        have hall_sub : ∀ x ∈ Pure.allUserAllocIds st1, x = aid1 ∨ x ∈ Pure.allUserAllocIds st_m := by
          intro x hx
          obtain ⟨_, hidx_f, hdr3, hfree_f⟩ := Pure.allocSlotPostOk_free_slot hgPos hok_s
          let g0 := stMid.groups[gPos]'hgPos
          let g' : Pure.GroupDesc :=
            { g0 with
              availMask := Pure.popLowestBit32 g0.availMask
              slots := g0.slots.set (Pure.ctz32Pure g0.availMask) (.userAlloc aid1 newReq off) }
          have hgrps_eq : st1.groups = stMid.groups.set gPos g' := by
            rw [hstOut, ← haid_mid]; rfl
          have hiff := Pure.commitUserAlloc_ids_iff (g' := g') hgPos hidx_f hfree_f rfl rfl hgrps_eq
            (Pure.inv_allUserAllocIds_nodup hinv1)
          have htr_eq := (Pure.AllocSlotStepTrace_userAllocIds_eq hex_all.2.2.2.2.2.2.2.2.2.2.2).1
          rw [← htr_eq]; exact (hiff.2.1 x).1 hx
        have hpr : pa0 - Pure.mallocPhysCost newReq ≤ physRem := by
          have := hex_all.2.2.2.2.2.2.1
          have hle_c := Pure.allocSlotPhysNeed_le_mallocPhysCost hnew1 hlt hsc48 hch.to_or
          omega
        have hsr : sa0 - Pure.mallocSlotsCost newReq ≤ slotsRem := by
          have := hex_all.2.2.2.2.2.2.2.1
          have hle_s := Pure.allocSlotSlotsNeed_le_mallocSlotsCost sc newReq hlt
          omega
        refine Entails.trans ?_ (bupd_mono (pure_sepConj_intro_left ⟨hnz, hal, hva, h64⟩ .rfl))
        refine Entails.trans ?_ (hfinish_m st1 aid1 physRem slotsRem rb'.x0 hinv1 hcap1
          (by omega) hna1 hall_sub hQinv hpr hsr)
        sep_frame
    · have hge_thr : Pure.MMAP_THRESHOLD ≤ newReq := by omega
      have hreq_slot : newReq ≤ maxMmapSlotReqAtBudget .gib2 (sa0 + se_m) := by
        rw [maxMmapSlotReqAtBudget_gib2]; exact hnew_mslot
      have hopen := AbiCallOk.frame frame_m
        (libc_malloc_impl_mmap_id_open_ok_at (vg := .gib2) (γ := γ_chk) hpl deps hctx
          st_m [] (pa0 + pe_m) (sa0 + se_m) 4880 false (by decide)) rbm 4880 hspm (Nat.le_refl _)
      refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
      · dsimp only [AbiSpec.frame, mallocImplMmapOpenIdSpecAt, frame_m]
        unfold mmapOpenHeapSepAt allocMetaStateSepAt
        rw [hx0_m, htbl_m, sepList_nil]
        have hp_in : Pure.MMAP_THRESHOLD ≤ newReq ∧ newReq ≤ maxMmapSlotReqAtBudget .gib2 (sa0 + se_m) ∧
            Pure.MallocngStateInv st_m ∧
            Pure.mallocPhysCost newReq ≤ pa0 + pe_m ∧ Pure.mallocSlotsCost newReq ≤ sa0 + se_m ∧
            4096 * st_m.metaAreas.length + (st_m.groups.map Pure.GroupDesc.physBytes).sum +
              (pa0 + pe_m) ≤ maxHeapPhysInit .gib2 ∧
            metaShiftGuardAt .gib2 st_m 0 :=
          ⟨hge_thr, hreq_slot, hinv_m, by omega, by omega, by omega, trivial⟩
        sep_frame
      · intro _
        refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
        dsimp only [AbiSpec.frame, mallocImplMmapOpenIdSpecAt]
        rw [hx0_m]; simp only [sepExists_sepConj_left]
        refine sepExists_elim fun st1 => sepExists_elim fun newG =>
          sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hnz, hal, hva, h64, hstep⟩ => ?_
        have hQinv := ops.alloc_mmap63 hP_m_open hbOut_temp hge_thr hnew_max (by omega) (by omega) hstep
        obtain ⟨hinv1, hcap1, _, _, _, hna1, hsc63, _, _, _, ⟨off, hsl⟩, hgrps, _, _, hma_cases⟩ := hstep
        have hall_sub : ∀ x ∈ Pure.allUserAllocIds st1, x = N0 ∨ x ∈ Pure.allUserAllocIds st_m := by
          intro x hx
          have hsl' : newG.slots = [.userAlloc N0 newReq off] := by rw [← hna_m]; exact hsl
          have hiff := Pure.insertMmap63_ids_iff hsc63 hsl' hgrps
            (Pure.inv_allUserAllocIds_nodup hinv1)
          exact (hiff.2.1 x).1 hx
        have hmc : Pure.mallocPhysCost newReq = Arm64.pageAlignUp (newReq + 20) + 16384 := by
          unfold Pure.mallocPhysCost Pure.MMAP_THRESHOLD
          simp only [show ¬ newReq < 131052 by unfold Pure.MMAP_THRESHOLD at hge_thr; omega, ↓reduceIte]
          rfl
        have hms : Pure.mallocSlotsCost newReq = 12 := by
          unfold Pure.mallocSlotsCost Pure.MMAP_THRESHOLD
          simp only [show ¬ newReq < 131052 by unfold Pure.MMAP_THRESHOLD at hge_thr; omega, ↓reduceIte]
        have hpr : pa0 - Pure.mallocPhysCost newReq ≤ physRem := by
          rcases hma_cases with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, _, _, h1, _, _, _⟩ <;> omega
        have hsr : sa0 - Pure.mallocSlotsCost newReq ≤ slotsRem := by
          rcases hma_cases with ⟨_, _, _, _, h1⟩ | ⟨_, _, _, _, _, _, _, _, h1, _⟩ <;> omega
        rw [hna_m] at hQinv hna1
        refine Entails.trans ?_ (bupd_mono (pure_sepConj_intro_left ⟨hnz, hal, hva, h64⟩ .rfl))
        refine Entails.trans ?_ (hfinish_m st1 N0 physRem slotsRem rb'.x0 hinv1 hcap1
          (Nat.le_refl _) hna1 hall_sub hQinv hpr hsr)
        rw [hna_m]; sep_frame
  -- Build `h_free` (`Q → R` Case 2) by enriching `Q` with `ptr`-uniqueness via `userAlloc_allocId_eq_of_groupsSep`:
  have h_free : AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockStepSpec (MallocngHeapPAt .gib2 Q γ' pl) (MallocngHeapPAt .gib2 R γ' pl)
        (MallocngBlock γ') ptr oldReq
        (pa0 - Pure.mallocPhysCost newReq) (sa0 - Pure.mallocSlotsCost newReq) 1680) := by
    let Q' : HeapStatePred := fun st pa pe sa se =>
      Q st pa pe sa se ∧
      ∀ (gPos idx aid r off : Nat) (hg : gPos < st.groups.length)
        (hi : idx < (st.groups[gPos]'hg).slots.length),
        (st.groups[gPos]'hg).slots[idx]'hi = .userAlloc aid r off →
        ptr = (st.groups[gPos]'hg).slotAddr idx + BitVec.ofNat 64 (16 * off) →
        aid = allocId0
    have hQ_to_Q' : MallocngHeapPAt .gib2 Q γ' pl
        (pa0 - Pure.mallocPhysCost newReq) (sa0 - Pure.mallocSlotsCost newReq) ⊢
        MallocngHeapPAt .gib2 Q' γ' pl
        (pa0 - Pure.mallocPhysCost newReq) (sa0 - Pure.mallocSlotsCost newReq) := by
      unfold MallocngHeapPAt
      refine sepExists_mono fun st1 => sepExists_mono fun pe1 =>
        sepExists_mono fun se1 => sepExists_mono fun ret1 => ?_
      refine pure_sepConj_elim_left fun ⟨hinv1, hcap1, hQ1⟩ => ?_
      obtain ⟨aid1, info1, hge1, hna1, hinvQ1, htbl1⟩ := hQ1
      have htbl1_0 : st1.allocTable allocId0 = some (Pure.encodeBlockInfo info0) := by
        rw [htbl1]; dsimp only [oldTable]; simp [haid0_lt, htbl0_hit]
      obtain ⟨g1, i1, hg1, hi1, o1, _, hsl1, hp1, _⟩ :=
        Pure.lookupUserAlloc hinv1 hold_req64 htbl1_0
      have hp1' : ptr = (st1.groups[g1]'hg1).slotAddr i1 + BitVec.ofNat 64 (16 * o1) := by
        rw [← hinfo0_ptr]; exact hp1
      have huniq1_ent : sepList (groupSepAt .gib2) st1.groups ⊢
          ⌜∀ (gPos idx aid r off : Nat) (hg : gPos < st1.groups.length)
            (hi : idx < (st1.groups[gPos]'hg).slots.length),
            (st1.groups[gPos]'hg).slots[idx]'hi = .userAlloc aid r off →
            ptr = (st1.groups[gPos]'hg).slotAddr idx + BitVec.ofNat 64 (16 * off) →
            aid = allocId0⌝ :=
        slab_entails_pure_forall fun gPos => slab_entails_pure_forall fun idx =>
          slab_entails_pure_forall fun aid => slab_entails_pure_forall fun r =>
            slab_entails_pure_forall fun off => slab_entails_pure_forall fun hg =>
              slab_entails_pure_forall fun hi => slab_entails_pure_forall fun hsl =>
                slab_entails_pure_forall fun hp =>
                  userAlloc_allocId_eq_of_groupsSep hg hi hsl hp hg1 hi1 hsl1 hp1'
      refine Entails.trans (sepAnd_intro (Entails.trans (by sep_cancel) huniq1_ent) .rfl) ?_
      rw [pers_and_eq_sepConj]; refine pure_sepConj_elim_left fun huniq1 => ?_
      exact pure_sepConj_intro_left ⟨hinv1, hcap1, ⟨aid1, info1, hge1, hna1, hinvQ1, htbl1⟩, huniq1⟩ .rfl
    have hf_ok := libc_free_block_pq_sym_ok_at (vg := .gib2) (γ := γ')
      (P := Q') (Q := R) hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
      ptr oldReq (pa0 - Pure.mallocPhysCost newReq) (sa0 - Pure.mallocSlotsCost newReq)
      (fun st1 st2 pe1 se1 gPos idx aid off unmapPages hgPos hidx hinv1 _ ⟨hQ1, huniq1⟩ hsl hp hpost => by
        have haid_eq : aid = allocId0 := huniq1 gPos idx aid oldReq off hgPos hidx hsl hp
        subst aid
        obtain ⟨aid1, info1, hge1, hna1, hinvQ1, htbl1⟩ := hQ1
        have htemp1 : Pure.tempTableAlloc tempTable .temp aid1 allocId0 = some [1#8] := by
          simp [Pure.tempTableAlloc_temp, show allocId0 ≠ aid1 by omega, htemp_hit]
        have hinv2 := ops.free_temp hinvQ1 htemp1 hsl hpost
        rw [recordAlloc_temp_recordFree_eq_recordTempRealloc] at hinv2
        have hna2 : st2.nextAllocId = aid1 + 1 := by
          have hdom_iff : ∀ k, k < st2.nextAllocId ↔ k < st1.nextAllocId := fun k => by
            rw [← Pure.allocTable_isSome_iff_lt_nextAllocId hpost.inv k,
                ← Pure.allocTable_isSome_iff_lt_nextAllocId hinv1 k, hpost.allocTable_eq]
            by_cases hkeq : k = allocId0
            · subst hkeq; rw [htbl1]; dsimp only [oldTable]; simp [haid0_lt, htbl0_hit]
            · simp [hkeq]
          have h1 : st2.nextAllocId ≤ st1.nextAllocId := Classical.byContradiction fun hlt => by
            have hlt' : st1.nextAllocId < st2.nextAllocId := Nat.lt_of_not_le hlt
            have := (hdom_iff st1.nextAllocId).1 hlt'; omega
          have h2 : st1.nextAllocId ≤ st2.nextAllocId := Classical.byContradiction fun hlt => by
            have hlt' : st2.nextAllocId < st1.nextAllocId := Nat.lt_of_not_le hlt
            have := (hdom_iff st2.nextAllocId).2 hlt'; omega
          omega
        have htbl2 : st2.allocTable = fun k =>
            if k = allocId0 then some []
            else if k < N0 then oldTable k
            else if k < aid1 then some []
            else if k = aid1 then some (Pure.encodeBlockInfo info1)
            else none := by
          rw [hpost.allocTable_eq, htbl1]
        exact Or.inr ⟨aid1, info1, hge1, hna2, by simpa [vmaTokenSlotCost] using hinv2, htbl2⟩)
    apply AbiCallOk.of_exact_stack; intro rbf hspf
    refine Reaches.mono_pre ?_ (hf_ok rbf 1680 hspf (Nat.le_refl _))
    dsimp only [freeBlockStepSpec, freeBlockBudgetSpec]
    refine sepConj_mono .rfl (sepConj_mono .rfl (sepConj_mono .rfl
      (sepConj_mono .rfl (sepConj_mono .rfl (sepConj_mono .rfl hQ_to_Q')))))
  -- Build `hPR_inplace` and `hPR_mremap` (`P → R` Case 1):
  have hPR_inplace : ReallocInplaceReqStepAt .gib2 P R ptr oldReq newReq pa0 sa0 := by
    intro st pe se aid info gPos idx off hgPos hidx hinv _ ⟨hP_s, hna_s, htbl_s, huniq_s⟩
      _ _ _ hp hsl hsc48 hle hfit hnew131 _ _
    have haid_eq : aid = allocId0 := huniq_s gPos idx aid oldReq off hgPos hidx hsl hp
    subst aid
    have hnew_lt : newReq < Pure.MMAP_THRESHOLD := by unfold Pure.MMAP_THRESHOLD; omega
    have hsf := Pure.reallocSlotFacts_of_userAlloc
      (Pure.inv_group_wf hinv _ (List.getElem_mem hgPos)) hidx hsl
    have hfit_new : 16 * off + newReq + 4 ≤ (st.groups[gPos]'hgPos).stride := by
      have := hsf.fit_stride; omega
    have hinv_ip := Pure.inPlaceResize_inv hinv hgPos hidx hsl hsc48 hnew_lt hfit_new
    refine Or.inl ⟨?_, ops.realloc_in_place_temp hP_s hsl hsc48 hle hfit hnew_lt,
      ⟨_, by rw [hinv_ip.2.1, htbl_s]⟩⟩
    simp [Pure.inPlaceResizeState, hgPos, hna_s]
  have hPR_mremap : ReallocMremapReqStepAt .gib2 P R ptr oldReq newReq pa0 sa0 := by
    intro st pe se aid info gPos off hgPos hidx0 newBase newPages hinv hcap ⟨hP_s, hna_s, htbl_s, huniq_s⟩
      _ _ _ hp hsl_m hsc63 hmp_le hnp_eq _ hthr _ _ hpa_ge _ hmin hal hva
    have haid_eq : aid = allocId0 := huniq_s gPos 0 aid oldReq off hgPos hidx0 hsl_m hp
    subst aid
    have hsf := Pure.reallocSlotFacts_of_userAlloc
      (Pure.inv_group_wf hinv _ (List.getElem_mem hgPos)) hidx0 hsl_m
    have hoff_le : off ≤ 255 := hsf.off_ok.1 hsc63
    have hnp_le : newPages * 4096 ≤ pa0 := by
      rw [hnp_eq]
      exact Nat.le_trans (Pure.mmapAllocPageBytes_le_reallocPhysCost hthr hoff_le) hpa_ge
    have hcap_new : 4096 * st.metaAreas.length +
        ((st.groups.map Pure.GroupDesc.physBytes).sum + newPages * 4096 -
          (st.groups[gPos]'hgPos).mapPages * 4096) ≤ Pure.MAX_HEAP_PHYS_INIT := by
      rw [maxHeapPhysInit_gib2] at hcap; omega
    have hinv_mr := Pure.mremapResize_inv hinv hgPos hidx0 hsl_m hsc63 hnp_eq hmin hal hva hcap_new
    have hP_mr := ops.realloc_mremap_temp hP_s hbOut_temp (by rw [maxHeapPhysInit_gib2] at hcap; exact hcap)
      hsl_m hsc63 hmp_le hnp_eq hthr hpa_ge hmin hal hva
    refine Or.inl ⟨?_, by simpa [vmaTokenSlotCost] using hP_mr,
      ⟨_, by rw [hinv_mr.2.1, htbl_s]⟩⟩
    simp [Pure.mremapResizeState, hgPos, hna_s]
  -- Frame `γ`, `γTemp`, `retired0`, and `eraseAt (List.range N0) allocId0` of `γ'` outside `libc_realloc_grow_req_pqr_sym_ok_at`:
  let restShadow : SepProp :=
    sepList (fun k => match oldTable k with | some b => ghostNatMapFrag γ' k .full b | none => emp)
      ((List.range N0).take allocId0 ++ (List.range N0).drop (allocId0 + 1))
  let outerFrame : SepProp :=
    ghostNatMapAuth γ oldTable ∗
    ghostNatMapFrag γ allocId0 .full (Pure.encodeBlockInfo info0) ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retired0 ∗
    ghostNatMapAuth γTemp tempTable ∗
    ghostNatMapFrag γTemp allocId0 .full [1#8] ∗
    restShadow
  have hrealloc_ok := AbiCallOk.frame outerFrame
    (libc_realloc_grow_req_pqr_sym_ok_at (vg := .gib2) (γ := γ')
      (P := P) (Q := Q) (R := R) hpl deps hR_mono hcode_lr hsc_ro hdeb_ro hdeps_ctx
      ptr bs oldReq newReq pa0 sa0 h_malloc h_free hPR_inplace hPR_mremap
      (fun _ _ _ _ _ _ => by simp))
    rb0 4960 hsp0 (Nat.le_refl _)
  apply slab_reaches_abi_bupd_post
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hrealloc_ok)
  · dsimp only [AbiSpec.frame, reallocGrowReqStepSpecAt, outerFrame, restShadow]
    have hlen_r : allocId0 < (List.range N0).length := by simp [haid0_lt]
    have hget_r : (List.range N0)[allocId0]'hlen_r = allocId0 := List.getElem_range hlen_r
    have hpeel : sepList (fun k => match oldTable k with | some b => ghostNatMapFrag γ' k .full b | none => emp)
        (List.range N0) =
        (ghostNatMapFrag γ' allocId0 .full (Pure.encodeBlockInfo info0) ∗
          sepList (fun k => match oldTable k with | some b => ghostNatMapFrag γ' k .full b | none => emp)
            ((List.range N0).take allocId0 ++ (List.range N0).drop (allocId0 + 1))) := by
      rw [sepList_extract _ (List.range N0) allocId0 hlen_r, hget_r]
      dsimp only [oldTable]; rw [htbl0_hit]
    rw [hpeel]
    have hblk' : ghostNatMapFrag γ' allocId0 .full (Pure.encodeBlockInfo info0) ⊢
        MallocngBlock γ' ptr oldReq := by
      unfold MallocngBlock
      refine Entails.trans ?_ (sepExists_intro _ allocId0)
      refine Entails.trans ?_ (sepExists_intro _ info0)
      exact pure_sepConj_intro_left ⟨hptr_nz, hptr_al0, hptr_640, hinfo0_ptr, hinfo0_req⟩ .rfl
    have hP0_pa : P st0 pa0 (pe0 - pa0) sa0 (se0 - sa0) :=
      ⟨ops.of_budget_sum_le hP0 (by dsimp [pa0]; omega) (by dsimp [sa0]; omega), rfl, rfl, huniq0⟩
    have hheap' :
        (ghostNatMapAuth γ' oldTable ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st0 ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          brkOwn st0.brkStart st0.brkCur ∗ ErrnoOwn ∗
          protNoneRange st0.availMetaAreaBrk (4096 * st0.availMetaAreas) ∗
          sepList (metaAreaSep st0.secret) st0.metaAreas ∗
          sepList (freeMetaNodeSep st0.freeMetaRing) st0.freeMetaRing.zipIdx ∗
          sepList (groupSepAt .gib2) st0.groups ∗
          physMem (0 + pe0) ∗ vaSlotsAt .gib2 (0 + se0)) ⊢
        MallocngHeapPAt .gib2 P γ' pl pa0 sa0 := by
      unfold MallocngHeapPAt
      refine Entails.trans ?_ (sepExists_intro _ st0)
      refine Entails.trans ?_ (sepExists_intro _ (pe0 - pa0))
      refine Entails.trans ?_ (sepExists_intro _ (se0 - sa0))
      refine Entails.trans ?_ (sepExists_intro _ [])
      have hp_eq' : pa0 + (pe0 - pa0) = 0 + pe0 := by dsimp [pa0]; omega
      have hs_eq' : sa0 + (se0 - sa0) = 0 + se0 := by dsimp [sa0]; omega
      rw [hp_eq', hs_eq', sepList_nil]
      refine pure_sepConj_intro_left ⟨hinv0, by omega, hP0_pa⟩ ?_
      sep_frame
    have hpre_p : rb0.x0 = ptr ∧ rb0.x1.toNat = newReq ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧
        oldReq ≤ newReq ∧ 1 ≤ newReq ∧ newReq ≤ Pure.MAX_MALLOC_REQ ∧
        Pure.mmapAllocPageBytes newReq 4080 ≤ VaGranularity.gib2.maxLargeVmaBytes ∧
        Pure.reallocPhysCost newReq ≤ pa0 ∧ Pure.reallocSlotsCost newReq ≤ sa0 :=
      ⟨hp_eq, rfl, hptr_nz, hlen_bs, hle_grow, hnew1, hnew_max, hnew_slot, Nat.le_refl _, Nat.le_refl _⟩
    refine Entails.trans
      (by sep_frame : _ ⊢
        ghostNatMapFrag γ' allocId0 .full (Pure.encodeBlockInfo info0) ∗
        (ghostNatMapAuth γ' oldTable ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st0 ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          brkOwn st0.brkStart st0.brkCur ∗ ErrnoOwn ∗
          protNoneRange st0.availMetaAreaBrk (4096 * st0.availMetaAreas) ∗
          sepList (metaAreaSep st0.secret) st0.metaAreas ∗
          sepList (freeMetaNodeSep st0.freeMetaRing) st0.freeMetaRing.zipIdx ∗
          sepList (groupSepAt .gib2) st0.groups ∗
          physMem (0 + pe0) ∗ vaSlotsAt .gib2 (0 + se0)) ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4960 ∗
          ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          ghostNatMapAuth γ oldTable ∗
          ghostNatMapFrag γ allocId0 .full (Pure.encodeBlockInfo info0) ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) retired0 ∗
          ghostNatMapAuth γTemp tempTable ∗
          ghostNatMapFrag γTemp allocId0 .full [1#8] ∗
          sepList (fun k => match oldTable k with | some b => ghostNatMapFrag γ' k .full b | none => emp)
            ((List.range N0).take allocId0 ++ (List.range N0).drop (allocId0 + 1))))
      (Entails.trans (sepConj_mono hblk' (sepConj_mono hheap' .rfl)) (by sep_frame))
  · -- Unified return bridge: resolve `newAllocId` in Case 1 (InPlace/Mremap) and Case 2 (Fallback):
    intro _
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [AbiSpec.frame, reallocGrowReqStepSpecAt, reallocGrowSpec, outerFrame, restShadow]
    let newPtr := rb'.x0
    conv => lhs; unfold MallocngBlock MallocngHeapPAt; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine sepExists_elim fun stOut => sepExists_elim fun peOut =>
      sepExists_elim fun seOut => sepExists_elim fun retOut =>
      sepExists_elim fun newAllocId => sepExists_elim fun newInfo => ?_
    refine Entails.trans
      (sepAnd_intro (by sep_cancel : _ ⊢
        ⌜(newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧
            newPtr.toNat + newReq ≤ 2 ^ 64) ∧
          (newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newReq ≤ 2 ^ 64 ∧
            newInfo.ptr = newPtr ∧ newInfo.reqSize = newReq) ∧
          (Pure.MallocngStateInv stOut ∧
            4096 * stOut.metaAreas.length + (stOut.groups.map Pure.GroupDesc.physBytes).sum +
              (pa0 - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq) + peOut ≤
              maxHeapPhysInit .gib2 ∧
            R stOut (pa0 - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq) peOut
              (sa0 - Pure.reallocSlotsCost newReq) seOut)⌝) .rfl) ?_
    rw [pers_and_eq_sepConj]
    refine pure_sepConj_elim_left fun ⟨hret_bds, ⟨hnz', hal', h64', hip', hir'⟩, ⟨hinvOut, hcapOut, hR⟩⟩ => ?_
    have hlk_new : (ghostNatMapAuth γ' stOut.allocTable ∗
        ghostNatMapFrag γ' newAllocId .full (Pure.encodeBlockInfo newInfo)) ⊢
        ⌜stOut.allocTable newAllocId = some (Pure.encodeBlockInfo newInfo)⌝ := ghostNatMap_lookup
    refine Entails.trans (sepAnd_intro (Entails.trans (by sep_cancel) hlk_new) .rfl) ?_
    rw [pers_and_eq_sepConj]; refine pure_sepConj_elim_left fun htbl_new => ?_
    -- Exclude `newAllocId < N0 ∧ newAllocId ≠ allocId0` using the framed shadow fragments:
    by_cases hother : newAllocId < N0 ∧ newAllocId ≠ allocId0
    · have hsome := hdom0 newAllocId hother.1
      cases hok : oldTable newAllocId with
      | none => simp [hok] at hsome
      | some bsOld =>
        have hfrag_old := sepList_range_erase_lookup (γ' := γ') haid0_lt hother.1 hother.2 hok
        refine Entails.trans
          (Entails.trans
            (by sep_cancel : _ ⊢
              ghostNatMapAuth γ' stOut.allocTable ∗
              ghostNatMapFrag γ' newAllocId .full (Pure.encodeBlockInfo newInfo) ∗
              sepList (fun k => match oldTable k with | some b => ghostNatMapFrag γ' k .full b | none => emp)
                ((List.range N0).take allocId0 ++ (List.range N0).drop (allocId0 + 1)))
            (sepConj_mono .rfl (sepConj_mono .rfl hfrag_old)))
          (Entails.trans ghostNatMap_auth_two_frags_false (bupd_mono (pure_elim False.elim)))
    · -- Pack helper for final `SlabBlock` + `ops.heap`:
      have hpack_final : ∀ (tOut : Nat → Option (List (BitVec 8))) (aidOut : Nat),
          ops.Inv (recordTempRealloc b oldReq newReq) tOut stOut
            0 ((pa0 - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq) + peOut)
            0 ((sa0 - Pure.reallocSlotsCost newReq) + seOut) →
          (ptsTo newPtr .full bs ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
            ghostNatMapFrag γ aidOut .full (Pure.encodeBlockInfo newInfo) ∗
            ghostNatMapFrag γTemp aidOut .full [1#8] ∗
            ghostNatMapAuth γTemp tOut ∗
            ghostNatMapAuth γ stOut.allocTable ∗
            sepList (fun aid => ghostNatMapFrag γ aid .full []) retired0 ∗
            mallocCtxSep (pl.atomAddr malloc_contextAtom.id) stOut ∗
            ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
            ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
            brkOwn stOut.brkStart stOut.brkCur ∗ ErrnoOwn ∗
            protNoneRange stOut.availMetaAreaBrk (4096 * stOut.availMetaAreas) ∗
            sepList (metaAreaSep stOut.secret) stOut.metaAreas ∗
            sepList (freeMetaNodeSep stOut.freeMetaRing) stOut.freeMetaRing.zipIdx ∗
            sepList (groupSepAt .gib2) stOut.groups ∗
            physMem ((pa0 - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq) + peOut) ∗
            vaSlotsAt .gib2 ((sa0 - Pure.reallocSlotsCost newReq) + seOut)) ⊢
          (⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
              newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
            ptsTo newPtr .full bs ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
            SlabBlock γ γTemp .temp newPtr newReq ∗
            ops.heap γ γTemp pl (recordTempRealloc b oldReq newReq)) := by
        intro tOut aidOut hInvOut
        rw [SlabBlock_temp]; unfold TempPoolOps.heap MallocngBlockWithId MallocngHeapPAt
        refine pure_sepConj_intro_left hret_bds ?_
        have hblk_out :
            (ghostNatMapFrag γ aidOut .full (Pure.encodeBlockInfo newInfo) ∗
              ghostNatMapFrag γTemp aidOut .full [1#8]) ⊢
            (⌜newReq ≤ Pure.MAX_MALLOC_REQ⌝ ∗
              ∃ₛ allocId : Nat,
                (∃ₛ info : Pure.BlockInfo,
                  ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newReq ≤ 2 ^ 64 ∧
                    info.ptr = newPtr ∧ info.reqSize = newReq⌝ ∗
                  ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info)) ∗
                ghostNatMapFrag γTemp allocId .full [1#8]) := by
          refine pure_sepConj_intro_left hnew_max (Entails.trans ?_ (sepExists_intro _ aidOut))
          refine sepConj_mono ?_ .rfl
          refine Entails.trans ?_ (sepExists_intro _ newInfo)
          exact pure_sepConj_intro_left ⟨hnz', hal', h64', hip', hir'⟩ .rfl
        have hheap_out :
            (ghostNatMapAuth γTemp tOut ∗
              ghostNatMapAuth γ stOut.allocTable ∗
              sepList (fun aid => ghostNatMapFrag γ aid .full []) retired0 ∗
              mallocCtxSep (pl.atomAddr malloc_contextAtom.id) stOut ∗
              ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
              ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
              brkOwn stOut.brkStart stOut.brkCur ∗ ErrnoOwn ∗
              protNoneRange stOut.availMetaAreaBrk (4096 * stOut.availMetaAreas) ∗
              sepList (metaAreaSep stOut.secret) stOut.metaAreas ∗
              sepList (freeMetaNodeSep stOut.freeMetaRing) stOut.freeMetaRing.zipIdx ∗
              sepList (groupSepAt .gib2) stOut.groups ∗
              physMem ((pa0 - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq) + peOut) ∗
              vaSlotsAt .gib2 ((sa0 - Pure.reallocSlotsCost newReq) + seOut)) ⊢
            ∃ₛ t : Nat → Option (List (BitVec 8)),
              ghostNatMapAuth γTemp t ∗
              ∃ₛ (st : Pure.MallocngState) (pe se : Nat) (ret : List Nat),
                ⌜Pure.MallocngStateInv st ∧
                  4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
                    0 + pe ≤ maxHeapPhysInit .gib2 ∧
                  ops.Inv (recordTempRealloc b oldReq newReq) t st 0 pe 0 se⌝ ∗
                ghostNatMapAuth γ st.allocTable ∗
                sepList (fun aid => ghostNatMapFrag γ aid .full []) ret ∗
                mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
                ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
                ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
                brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
                protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
                sepList (metaAreaSep st.secret) st.metaAreas ∗
                sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
                sepList (groupSepAt .gib2) st.groups ∗
                physMem (0 + pe) ∗ vaSlotsAt .gib2 (0 + se) := by
          refine Entails.trans ?_ (sepExists_intro _ tOut)
          refine sepConj_mono .rfl ?_
          refine Entails.trans ?_ (sepExists_intro _ stOut)
          refine Entails.trans ?_ (sepExists_intro _ ((pa0 - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq) + peOut))
          refine Entails.trans ?_ (sepExists_intro _ ((sa0 - Pure.reallocSlotsCost newReq) + seOut))
          refine Entails.trans ?_ (sepExists_intro _ retired0)
          simp only [Nat.zero_add]
          exact pure_sepConj_intro_left ⟨hinvOut, by omega, hInvOut⟩ .rfl
        refine Entails.trans ?_ (sepConj_mono .rfl (sepConj_mono .rfl (sepConj_mono hblk_out hheap_out)))
        sep_frame
      rcases hR with ⟨hna_out, hInvOut, ⟨info', htbl_out⟩⟩ | ⟨aid1, info1, hge1, hna_out, hInvOut, htbl_out⟩
      · -- Case 1 (InPlace / Mremap): `newAllocId = allocId0`.
        have hlt_out : newAllocId < N0 := by
          rw [← hna_out]
          exact (Pure.allocTable_isSome_iff_lt_nextAllocId hinvOut newAllocId).1 (by simp [htbl_new])
        have haid_eq : newAllocId = allocId0 := Classical.byContradiction fun hne => hother ⟨hlt_out, hne⟩
        subst newAllocId
        have hinfo_eq : Pure.encodeBlockInfo info' = Pure.encodeBlockInfo newInfo := by
          rw [htbl_out] at htbl_new; simp at htbl_new; exact htbl_new
        have hupd_g : (ghostNatMapAuth γ oldTable ∗
            ghostNatMapFrag γ allocId0 .full (Pure.encodeBlockInfo info0)) ⊢
            |==> (ghostNatMapAuth γ stOut.allocTable ∗
              ghostNatMapFrag γ allocId0 .full (Pure.encodeBlockInfo newInfo)) := by
          rw [htbl_out, hinfo_eq]
          exact ghostNatMap_update (k := allocId0) (Pure.encodeBlockInfo info0) (Pure.encodeBlockInfo newInfo)
        refine Entails.trans
          (by sep_cancel : _ ⊢
            (ghostNatMapAuth γ oldTable ∗
              ghostNatMapFrag γ allocId0 .full (Pure.encodeBlockInfo info0)) ∗
            (ptsTo newPtr .full bs ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
              ghostNatMapFrag γTemp allocId0 .full [1#8] ∗
              ghostNatMapAuth γTemp tempTable ∗
              sepList (fun aid => ghostNatMapFrag γ aid .full []) retired0 ∗
              mallocCtxSep (pl.atomAddr malloc_contextAtom.id) stOut ∗
              ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
              ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
              brkOwn stOut.brkStart stOut.brkCur ∗ ErrnoOwn ∗
              protNoneRange stOut.availMetaAreaBrk (4096 * stOut.availMetaAreas) ∗
              sepList (metaAreaSep stOut.secret) stOut.metaAreas ∗
              sepList (freeMetaNodeSep stOut.freeMetaRing) stOut.freeMetaRing.zipIdx ∗
              sepList (groupSepAt .gib2) stOut.groups ∗
              physMem ((pa0 - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq) + peOut) ∗
              vaSlotsAt .gib2 ((sa0 - Pure.reallocSlotsCost newReq) + seOut))) ?_
        refine Entails.trans (sepConj_mono hupd_g .rfl) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
        refine Entails.trans ?_ (hpack_final tempTable allocId0 (ops.rebudget_zero hInvOut))
        sep_frame
      · -- Case 2 (Fallback): `newAllocId = aid1`.
        have haid_eq : newAllocId = aid1 := by
          rw [htbl_out] at htbl_new
          by_cases h1 : newAllocId = allocId0
          · simp only [h1, ↓reduceIte, Option.some.injEq] at htbl_new
            have hlen := congrArg List.length htbl_new; simp at hlen
          · by_cases h2 : newAllocId < N0
            · exact absurd ⟨h2, h1⟩ hother
            · by_cases h3 : newAllocId < aid1
              · simp only [h1, h2, h3, ↓reduceIte, Option.some.injEq] at htbl_new
                have hlen := congrArg List.length htbl_new; simp at hlen
              · by_cases h4 : newAllocId = aid1
                · exact h4
                · simp [h1, h2, h3, h4] at htbl_new
        subst newAllocId
        have hinfo_eq : Pure.encodeBlockInfo info1 = Pure.encodeBlockInfo newInfo := by
          rw [htbl_out] at htbl_new
          simp [show aid1 ≠ allocId0 by omega, show ¬ aid1 < N0 by omega] at htbl_new
          exact htbl_new
        -- Update real `γ`: retire `allocId0 ↦ []`, insert tombstones `[N0, aid1)`, insert `aid1 ↦ newInfo`:
        have hupd_g0 := ghostNatMap_update (γ := γ) (m := oldTable) (k := allocId0)
          (Pure.encodeBlockInfo info0) []
        let m1 := fun k => if k = allocId0 then some [] else oldTable k
        have hnone_m1 : ∀ k, N0 ≤ k → m1 k = none := fun k hk => by
          dsimp only [m1]; simp [show k ≠ allocId0 by omega, hnone0 k hk]
        have htomb_g := ghostNatMap_insert_tombstones (γ := γ) m1 N0 (aid1 - N0) hnone_m1
        let m2 := fun k => if N0 ≤ k ∧ k < N0 + (aid1 - N0) then some [] else m1 k
        have hfresh_g : m2 aid1 = none := by
          dsimp only [m2]
          simp [show ¬(N0 ≤ aid1 ∧ aid1 < N0 + (aid1 - N0)) by omega, hnone_m1 aid1 hge1]
        have hins_g := ghostNatMap_insert (γ := γ) (m := m2) (k := aid1)
          (Pure.encodeBlockInfo newInfo) hfresh_g
        have htbl_g_eq : (fun k' => if k' = aid1 then some (Pure.encodeBlockInfo newInfo) else m2 k') =
            stOut.allocTable := by
          rw [htbl_out, hinfo_eq]; funext k
          dsimp only [m2, m1]
          by_cases h1 : k = allocId0
          · subst k; simp [show allocId0 ≠ aid1 by omega, show ¬(N0 ≤ allocId0 ∧ allocId0 < N0 + (aid1 - N0)) by omega]
          · by_cases h2 : k < N0
            · simp [h1, h2, show k ≠ aid1 by omega, show ¬(N0 ≤ k ∧ k < N0 + (aid1 - N0)) by omega]
            · by_cases h3 : k < aid1
              · simp [h1, h2, h3, show k ≠ aid1 by omega, show N0 ≤ k ∧ k < N0 + (aid1 - N0) by omega]
              · by_cases h4 : k = aid1
                · subst k; simp [h1, h2]
                · simp [h1, h2, h3, h4, show ¬(N0 ≤ k ∧ k < N0 + (aid1 - N0)) by omega, hnone0 k (by omega)]
        rw [htbl_g_eq] at hins_g
        have hupd_g : (ghostNatMapAuth γ oldTable ∗
            ghostNatMapFrag γ allocId0 .full (Pure.encodeBlockInfo info0)) ⊢
            |==> (ghostNatMapAuth γ stOut.allocTable ∗
              ghostNatMapFrag γ aid1 .full (Pure.encodeBlockInfo newInfo)) := by
          refine Entails.trans hupd_g0 (Entails.trans (bupd_mono ?_) (by rw [bupd_trans]; exact .rfl))
          refine Entails.trans (sepConj_elim_left _ _) ?_
          exact Entails.trans htomb_g (Entails.trans (bupd_mono hins_g) (by rw [bupd_trans]; exact .rfl))
        -- Update `γTemp`: insert `aid1 ↦ [1#8]`, retire `allocId0 ↦ []`:
        have hfresh_t : tempTable aid1 = none := ops.tempTable_none_of_ge hP0 hge1
        have hins_t := ghostNatMap_insert (γ := γTemp) (m := tempTable) (k := aid1) [1#8] hfresh_t
        have hupd_t0 := ghostNatMap_update (γ := γTemp)
          (m := Pure.tempTableAlloc tempTable .temp aid1) (k := allocId0) [1#8] []
        have hupd_t : (ghostNatMapAuth γTemp tempTable ∗ ghostNatMapFrag γTemp allocId0 .full [1#8]) ⊢
            |==> (ghostNatMapAuth γTemp (Pure.tempTableRetire (Pure.tempTableAlloc tempTable .temp aid1) allocId0) ∗
              ghostNatMapFrag γTemp aid1 .full [1#8]) := by
          refine Entails.trans (sepConj_mono hins_t .rfl) (Entails.trans (bupd_frame_r _ _) ?_)
          refine Entails.trans (bupd_mono ?_) (by rw [bupd_trans]; exact .rfl)
          simp only [← Pure.tempTableAlloc_temp]
          refine Entails.trans (by sep_frame : _ ⊢
            (ghostNatMapAuth γTemp (Pure.tempTableAlloc tempTable .temp aid1) ∗
              ghostNatMapFrag γTemp allocId0 .full [1#8]) ∗
            ghostNatMapFrag γTemp aid1 .full [1#8]) ?_
          refine Entails.trans (sepConj_mono hupd_t0 .rfl) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
          unfold Pure.tempTableRetire; sep_cancel
        refine Entails.trans
          (by sep_cancel : _ ⊢
            (ghostNatMapAuth γ oldTable ∗
              ghostNatMapFrag γ allocId0 .full (Pure.encodeBlockInfo info0)) ∗
            (ghostNatMapAuth γTemp tempTable ∗ ghostNatMapFrag γTemp allocId0 .full [1#8]) ∗
            (ptsTo newPtr .full bs ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
              sepList (fun aid => ghostNatMapFrag γ aid .full []) retired0 ∗
              mallocCtxSep (pl.atomAddr malloc_contextAtom.id) stOut ∗
              ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
              ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
              brkOwn stOut.brkStart stOut.brkCur ∗ ErrnoOwn ∗
              protNoneRange stOut.availMetaAreaBrk (4096 * stOut.availMetaAreas) ∗
              sepList (metaAreaSep stOut.secret) stOut.metaAreas ∗
              sepList (freeMetaNodeSep stOut.freeMetaRing) stOut.freeMetaRing.zipIdx ∗
              sepList (groupSepAt .gib2) stOut.groups ∗
              physMem ((pa0 - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq) + peOut) ∗
              vaSlotsAt .gib2 ((sa0 - Pure.reallocSlotsCost newReq) + seOut))) ?_
        refine Entails.trans (sepConj_mono hupd_g (sepConj_mono hupd_t .rfl)) ?_
        refine Entails.trans (sepConj_mono .rfl (bupd_frame_r _ _)) ?_
        refine Entails.trans (bupd_frame_r _ _) ?_
        refine Entails.trans (bupd_mono (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)))
          (by rw [bupd_trans]; exact .rfl)
        refine Entails.trans ?_
          (hpack_final (Pure.tempTableRetire (Pure.tempTableAlloc tempTable .temp aid1) allocId0)
            aid1 (ops.rebudget_zero hInvOut))
        sep_frame

/-! ## 3. `TempPoolOps` Instantiations & Exported `.temp` `realloc` Theorems -/

private def TempPoolOps.ofProfile (cfg : Pure.SlabPoolProfile) : TempPoolOps where
  Inv := SlabPoolStatePredAt cfg
  BudgetOk := fun b => b.BudgetBoundsAt cfg
  RegOk := fun b req =>
    (req ≤ Pure.SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 240) ∨
    (req ≤ Pure.SLAB_REGIME2_MAX_REQ ∧ b.mmapPhysCapSum ≤ 570000000 ∧ b.mmapCount ≤ 240)
  inv_budget := fun h => h.budget_bounds
  shiftMono := fun hp hs h => Pure.SlabPoolStateInvAt.shiftMono _ _ _ _ _ _ _ _ _ hp hs h
  rebudget_zero := fun h => h.rebudget_zero
  of_budget_sum_le := fun h hp hs => h.of_budget_sum_le hp hs
  tempTable_none_of_ge := fun h hge => h.tempTable_none_of_ge_nextAllocId hge
  headroom := fun h hreg => h.pre_call_headroom.1 _ hreg
  alloc_slotted := fun hP hbOut hreq1 hlt hstep => by
    obtain ⟨hinvOut, _, _, _, haid_ge, hna_out, sc, gPos, stMid, hgPos, off,
      haid_mid, hsc48, hch, hok_s, hex_all, _, _, hstOut⟩ := hstep
    exact (Pure.SlabPoolStateInvAt_alloc_slotted .temp hP hbOut hreq1 hlt hsc48 hch hinvOut
      haid_ge hna_out haid_mid hgPos hok_s hex_all.1 hex_all.2.2.2.2.2.2.2.2.2 hstOut).rebudget_zero
  alloc_mmap63 := fun {_ _ st st' newG req pe se physRem slotsRem} hP hbOut hge_thr _ hm_p hm_s hstep => by
    have hpoolOut := (hstep.poolStructInv hP.pool_inv).2.1
    obtain ⟨hinvOut, _, _, _, _, hna_out, hsc63, _, hmp_eq, hpb_eq, ⟨off, hsl⟩, hgrps, _, _, hma_cases⟩ := hstep
    have hmp_pos : 0 < newG.mapPages := by rw [hmp_eq]; unfold Arm64.pageAlignUp PAGE_SIZE; omega
    have hpa_ge : Arm64.Process.pageAlignUp (req + 20) + 4096 ≤ pe := by
      have hmc : Pure.mallocPhysCost req = Arm64.Process.pageAlignUp (req + 20) + 16384 := by
        unfold Pure.mallocPhysCost Pure.MMAP_THRESHOLD
        simp only [show ¬ req < 131052 by unfold Pure.MMAP_THRESHOLD at hge_thr; omega, ↓reduceIte]
      omega
    have hsa_ge : 4 ≤ se := by
      have hms : Pure.mallocSlotsCost req = 12 := by
        unfold Pure.mallocSlotsCost Pure.MMAP_THRESHOLD
        simp only [show ¬ req < 131052 by unfold Pure.MMAP_THRESHOLD at hge_thr; omega, ↓reduceIte]
      omega
    have hma_p :
        (st'.metaAreas.length = st.metaAreas.length ∧
          physRem = pe - Arm64.Process.pageAlignUp (req + 20) ∧ slotsRem = se - 2) ∨
        (st.freeMetaRing = [] ∧ st.availMetaCount = 0 ∧
          st'.metaAreas.length = st.metaAreas.length + 1 ∧
          pe - Arm64.Process.pageAlignUp (req + 20) - 4096 ≤ physRem ∧ se - 4 ≤ slotsRem) := by
      rcases hma_cases with ⟨_, h1, _, h2, h3⟩ | ⟨_, h1, h2, h3, _, _, h4, _, h5, _⟩
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr ⟨h1, h2, h3, h4, h5⟩
    exact (Pure.SlabPoolStateInvAt_alloc_mmap63 .temp hP hbOut hge_thr hpa_ge hsa_ge
      hinvOut hpoolOut hna_out hsc63 hmp_pos hpb_eq hsl hgrps hma_p).rebudget_zero
  free_temp := fun hP htemp_hit hsl hpost =>
    Pure.SlabPoolStateInvAt_free_temp hP htemp_hit _ _ hsl
      hpost.inv (hpost.pool_inv hP.pool_inv) hpost.allocTable_eq hpost.meta_next.1
      hpost.phys_sum hpost.mapped_count_eq hpost.mmap_and_refund.2
      (groupsSubPreserved_to_pure hpost.vac_counts_sub.2)
  realloc_in_place_temp := fun hP hsl hsc48 hle hfit hnew_lt =>
    Pure.SlabPoolStateInvAt_realloc_in_place_temp hP _ _ hsl hsc48 hle hfit hnew_lt
  realloc_mremap_temp := fun hP hbOut hcap hsl0 hsc63 hmp_le hnp_eq hthr hpa_ge hmin hal hva =>
    Pure.SlabPoolStateInvAt_realloc_mremap_temp hP
      (Pure.tempRealloc_budgetBoundsAt_of_reqOk hP.budget_bounds fun _ => hbOut)
      hcap _ _ hsl0 hsc63 hmp_le hnp_eq hthr hpa_ge hmin hal hva

private def TempPoolOps.ofBounds {cfg : Pure.SlabPoolBounds} (hcfg : SlabPoolBoundsOk cfg) :
    TempPoolOps where
  Inv := SlabPoolStatePred cfg
  BudgetOk := fun b => b.BudgetBounds
  RegOk := fun b req =>
    (req ≤ Pure.SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 120) ∨
    (req ≤ Pure.SLAB_REGIME2_MAX_REQ ∧ b.mmapPhysCapSum ≤ 570000000 ∧ b.mmapCount ≤ 240)
  inv_budget := fun h => h.budget_bounds
  shiftMono := fun hp hs h => Pure.SlabPoolStateInv.shiftMono cfg _ _ _ _ _ _ _ _ _ hp hs h
  rebudget_zero := fun h => h.rebudget_zero
  of_budget_sum_le := fun h hp hs => h.of_budget_sum_le hp hs
  tempTable_none_of_ge := fun h hge => h.tempTable_none_of_ge_nextAllocId hge
  headroom := fun h hreg => (slabPoolStateInv_pre_call_headroom_of_cfg hcfg h).1 _ hreg
  alloc_slotted := fun hP hbOut hreq1 hlt hstep => by
    obtain ⟨hinvOut, _, _, _, haid_ge, hna_out, sc, gPos, stMid, hgPos, off,
      haid_mid, hsc48, hch, hok_s, hex_all, _, _, hstOut⟩ := hstep
    exact (Pure.SlabPoolStateInv_alloc_slotted .temp hP hbOut hreq1 hlt hsc48 hch hinvOut
      haid_ge hna_out haid_mid hgPos hok_s hex_all.1 hex_all.2.2.2.2.2.2.2.2.2 hstOut).rebudget_zero
  alloc_mmap63 := fun {_ _ st st' newG req pe se physRem slotsRem} hP hbOut hge_thr _ hm_p hm_s hstep => by
    have hpoolOut := (hstep.poolStructInv hP.pool_inv).2.1
    obtain ⟨hinvOut, _, _, _, _, hna_out, hsc63, _, hmp_eq, hpb_eq, ⟨off, hsl⟩, hgrps, _, _, hma_cases⟩ := hstep
    have hmp_pos : 0 < newG.mapPages := by rw [hmp_eq]; unfold Arm64.pageAlignUp PAGE_SIZE; omega
    have hpa_ge : Arm64.Process.pageAlignUp (req + 20) + 4096 ≤ pe := by
      have hmc : Pure.mallocPhysCost req = Arm64.Process.pageAlignUp (req + 20) + 16384 := by
        unfold Pure.mallocPhysCost Pure.MMAP_THRESHOLD
        simp only [show ¬ req < 131052 by unfold Pure.MMAP_THRESHOLD at hge_thr; omega, ↓reduceIte]
      omega
    have hsa_ge : 4 ≤ se := by
      have hms : Pure.mallocSlotsCost req = 12 := by
        unfold Pure.mallocSlotsCost Pure.MMAP_THRESHOLD
        simp only [show ¬ req < 131052 by unfold Pure.MMAP_THRESHOLD at hge_thr; omega, ↓reduceIte]
      omega
    have hma_p :
        (st'.metaAreas.length = st.metaAreas.length ∧
          physRem = pe - Arm64.Process.pageAlignUp (req + 20) ∧ slotsRem = se - 2) ∨
        (st.freeMetaRing = [] ∧ st.availMetaCount = 0 ∧
          st'.metaAreas.length = st.metaAreas.length + 1 ∧
          pe - Arm64.Process.pageAlignUp (req + 20) - 4096 ≤ physRem ∧ se - 4 ≤ slotsRem) := by
      rcases hma_cases with ⟨_, h1, _, h2, h3⟩ | ⟨_, h1, h2, h3, _, _, h4, _, h5, _⟩
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr ⟨h1, h2, h3, h4, h5⟩
    exact (Pure.SlabPoolStateInv_alloc_mmap63 .temp hP hbOut hge_thr hpa_ge hsa_ge
      hinvOut hpoolOut hna_out hsc63 hmp_pos hpb_eq hsl hgrps hma_p).rebudget_zero
  free_temp := fun hP htemp_hit hsl hpost =>
    Pure.SlabPoolStateInv_free_temp hP htemp_hit _ _ hsl
      hpost.inv (hpost.pool_inv hP.pool_inv) hpost.allocTable_eq hpost.meta_next.1
      hpost.phys_sum hpost.mapped_count_eq hpost.mmap_and_refund.2
      (groupsSubPreserved_to_pure hpost.vac_counts_sub.2)
  realloc_in_place_temp := fun hP hsl hsc48 hle hfit hnew_lt =>
    Pure.SlabPoolStateInv_realloc_in_place_temp hP _ _ hsl hsc48 hle hfit hnew_lt
  realloc_mremap_temp := fun hP hbOut hcap hsl0 hsc63 hmp_le hnp_eq hthr hpa_ge hmin hal hva =>
    Pure.SlabPoolStateInv_realloc_mremap_temp hP
      (Pure.tempRealloc_budgetBounds_of_reqOk hP.budget_bounds fun _ => hbOut)
      hcap _ _ hsl0 hsc63 hmp_le hnp_eq hthr hpa_ge hmin hal hva

private theorem realloc_wrap_custom_errno_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {stackNeed : Nat} {heapPre : BitVec 64 → Nat → SepProp}
    {heapPost : BitVec 64 → Nat → BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hPreErrno : ∀ p n, heapPre p n ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ heapPre p n)
    (hok : AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocCustomSpec stackNeed heapPre heapPost)) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocCustomSpec stackNeed heapPre heapPost) :=
  realloc_wrap_v4_ok hpl hcode_wrap
    (fun rb => hPreErrno rb.x0 rb.x1.toNat)
    (fun rb1 rb2 h0 h1 => by dsimp only [reallocCustomSpec]; rw [h0, h1]; exact .rfl)
    (fun rb1 rb2 rb1' rb2' h0 h1 h0' => by dsimp only [reallocCustomSpec]; rw [h0, h1, h0']; exact .rfl)
    hok

/-- Growing `__libc_realloc(ptr, newReq)` over `SlabPoolAt cfg γ γTemp pl b` for a `.temp` block
    (widened Regime 1 `mmapCount ≤ 240` and Regime 2 `newReq ≤ SLAB_REGIME2_MAX_REQ = 200 MiB`). -/
theorem libc_realloc_slabPoolAt_grow_temp_sym_ok_wide {cfg : Pure.SlabPoolProfile}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat) (b : SlabPoolBudget) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocCustomSpec 4960
        (fun p newReq =>
          ⌜SlabReallocGrowTempReqOkWideAt cfg b ptr bs oldReq p newReq⌝ ∗
          ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          SlabBlock γ γTemp .temp ptr oldReq ∗
          SlabPoolAt cfg γ γTemp pl b)
        (fun _ newReq newPtr =>
          ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
          ptsTo newPtr .full bs ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
          SlabBlock γ γTemp .temp newPtr newReq ∗
          SlabPoolAt cfg γ γTemp pl (recordTempRealloc b oldReq newReq))) := by
  have hcore := libc_realloc_tempPoolOps_grow_ok (TempPoolOps.ofProfile cfg) (γ := γ) (γTemp := γTemp)
    hpl deps hctx ptr bs oldReq b
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hcore rb0 4960 hsp0 (Nat.le_refl _)))
  · dsimp only [reallocCustomSpec, TempPoolOps.heap, TempPoolOps.ofProfile, SlabReallocGrowTempReqOkWideAt]
    rw [SlabPoolAt_eq_exists_heap]; exact .rfl
  · intro _
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [reallocCustomSpec, TempPoolOps.heap, TempPoolOps.ofProfile]
    rw [SlabPoolAt_eq_exists_heap]; exact .rfl

/-- Growing `realloc(ptr, newReq)` wrapper over `SlabPoolAt cfg γ γTemp pl b` for a `.temp` block
    (widened Regime 1 `mmapCount ≤ 240` and Regime 2 `newReq ≤ SLAB_REGIME2_MAX_REQ`). -/
theorem realloc_slabPoolAt_grow_temp_sym_ok_wide {cfg : Pure.SlabPoolProfile}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat) (b : SlabPoolBudget) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocCustomSpec 4960
        (fun p newReq =>
          ⌜SlabReallocGrowTempReqOkWideAt cfg b ptr bs oldReq p newReq⌝ ∗
          ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          SlabBlock γ γTemp .temp ptr oldReq ∗
          SlabPoolAt cfg γ γTemp pl b)
        (fun _ newReq newPtr =>
          ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
          ptsTo newPtr .full bs ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
          SlabBlock γ γTemp .temp newPtr newReq ∗
          SlabPoolAt cfg γ γTemp pl (recordTempRealloc b oldReq newReq))) :=
  realloc_wrap_custom_errno_ok hpl
    (Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_cancel))
    (fun _ _ => by
      rw [SlabPoolAt_eq_errno_sep]
      refine Entails.trans (sepConj_mono .rfl (sepConj_mono .rfl (sepConj_mono .rfl
        (sepConj_mono .rfl (sepConj_mono V5Helpers.errnoOwn_dup_tpidr .rfl))))) ?_
      simp only [sepExists_sepConj_right, sepExists_sepConj_left]
      refine sepExists_mono fun tp => ?_; sep_frame)
    (libc_realloc_slabPoolAt_grow_temp_sym_ok_wide hpl deps hctx ptr bs oldReq b)

/-- Growing `__libc_realloc(ptr, newReq)` over `SlabPoolAt cfg γ γTemp pl b` for a `.temp` block
    using `SlabReallocGrowTempReqOkAt cfg`. -/
theorem libc_realloc_slabPoolAt_grow_temp_sym_ok {cfg : Pure.SlabPoolProfile}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat) (b : SlabPoolBudget) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocCustomSpec 4960
        (fun p newReq =>
          ⌜SlabReallocGrowTempReqOkAt cfg b ptr bs oldReq p newReq⌝ ∗
          ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          SlabBlock γ γTemp .temp ptr oldReq ∗
          SlabPoolAt cfg γ γTemp pl b)
        (fun _ newReq newPtr =>
          ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
          ptsTo newPtr .full bs ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
          SlabBlock γ γTemp .temp newPtr newReq ∗
          SlabPoolAt cfg γ γTemp pl (recordTempRealloc b oldReq newReq))) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  refine Reaches.mono_pre ?_
    (libc_realloc_slabPoolAt_grow_temp_sym_ok_wide (cfg := cfg) hpl deps hctx
      ptr bs oldReq b rb0 4960 hsp0 (Nat.le_refl _))
  dsimp only [reallocCustomSpec]
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine pure_sepConj_elim_left fun hok => ?_
  exact pure_sepConj_intro_left hok.toWideAt .rfl

/-- Growing `realloc(ptr, newReq)` wrapper over `SlabPoolAt cfg γ γTemp pl b` for a `.temp` block
    using `SlabReallocGrowTempReqOkAt cfg`. -/
theorem realloc_slabPoolAt_grow_temp_sym_ok {cfg : Pure.SlabPoolProfile}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat) (b : SlabPoolBudget) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocCustomSpec 4960
        (fun p newReq =>
          ⌜SlabReallocGrowTempReqOkAt cfg b ptr bs oldReq p newReq⌝ ∗
          ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          SlabBlock γ γTemp .temp ptr oldReq ∗
          SlabPoolAt cfg γ γTemp pl b)
        (fun _ newReq newPtr =>
          ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
          ptsTo newPtr .full bs ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
          SlabBlock γ γTemp .temp newPtr newReq ∗
          SlabPoolAt cfg γ γTemp pl (recordTempRealloc b oldReq newReq))) :=
  realloc_wrap_custom_errno_ok hpl
    (Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_cancel))
    (fun _ _ => by
      rw [SlabPoolAt_eq_errno_sep]
      refine Entails.trans (sepConj_mono .rfl (sepConj_mono .rfl (sepConj_mono .rfl
        (sepConj_mono .rfl (sepConj_mono V5Helpers.errnoOwn_dup_tpidr .rfl))))) ?_
      simp only [sepExists_sepConj_right, sepExists_sepConj_left]
      refine sepExists_mono fun tp => ?_; sep_frame)
    (libc_realloc_slabPoolAt_grow_temp_sym_ok hpl deps hctx ptr bs oldReq b)

/-- Growing `__libc_realloc(ptr, newReq)` over `SlabPool cfg γ γTemp pl b` (`cfg : Pure.SlabPoolBounds`)
    for a `.temp` block. -/
theorem libc_realloc_slabPool_grow_temp_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat) (b : SlabPoolBudget)
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide)) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocCustomSpec 4960
        (fun p newReq =>
          ⌜SlabReallocGrowTempReqOk b ptr bs oldReq p newReq⌝ ∗
          ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          SlabBlock γ γTemp .temp ptr oldReq ∗
          SlabPool cfg γ γTemp pl b)
        (fun _ newReq newPtr =>
          ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
          ptsTo newPtr .full bs ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
          SlabBlock γ γTemp .temp newPtr newReq ∗
          SlabPool cfg γ γTemp pl (recordTempRealloc b oldReq newReq))) := by
  have hcore := libc_realloc_tempPoolOps_grow_ok (TempPoolOps.ofBounds hcfg) (γ := γ) (γTemp := γTemp)
    hpl deps hctx ptr bs oldReq b
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hcore rb0 4960 hsp0 (Nat.le_refl _)))
  · dsimp only [reallocCustomSpec, TempPoolOps.heap, TempPoolOps.ofBounds, SlabReallocGrowTempReqOk,
      SlabAllocReqOk]
    rw [SlabPool_eq_exists_heap]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, ha1, ha2, hreg⟩ => ?_
    exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, ha1, ha2,
      hreg.imp id fun ⟨hr, hp, hc⟩ => ⟨by unfold Pure.SLAB_REGIME2_MAX_REQ; omega, hp, hc⟩⟩ .rfl
  · intro _
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [reallocCustomSpec, TempPoolOps.heap, TempPoolOps.ofBounds]
    rw [SlabPool_eq_exists_heap]; exact .rfl

/-- Growing `realloc(ptr, newReq)` wrapper over `SlabPool cfg γ γTemp pl b` (`cfg : Pure.SlabPoolBounds`)
    for a `.temp` block. -/
theorem realloc_slabPool_grow_temp_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat) (b : SlabPoolBudget)
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide)) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocCustomSpec 4960
        (fun p newReq =>
          ⌜SlabReallocGrowTempReqOk b ptr bs oldReq p newReq⌝ ∗
          ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          SlabBlock γ γTemp .temp ptr oldReq ∗
          SlabPool cfg γ γTemp pl b)
        (fun _ newReq newPtr =>
          ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
          ptsTo newPtr .full bs ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
          SlabBlock γ γTemp .temp newPtr newReq ∗
          SlabPool cfg γ γTemp pl (recordTempRealloc b oldReq newReq))) :=
  realloc_wrap_custom_errno_ok hpl
    (Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_cancel))
    (fun _ _ => by
      rw [SlabPool_eq_errno_sep]
      refine Entails.trans (sepConj_mono .rfl (sepConj_mono .rfl (sepConj_mono .rfl
        (sepConj_mono .rfl (sepConj_mono V5Helpers.errnoOwn_dup_tpidr .rfl))))) ?_
      simp only [sepExists_sepConj_right, sepExists_sepConj_left]
      refine sepExists_mono fun tp => ?_; sep_frame)
    (libc_realloc_slabPool_grow_temp_sym_ok hpl deps hctx ptr bs oldReq b hcfg)

end VerifiedLibraries.Mallocng

end
