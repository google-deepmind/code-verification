/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeSetDefs
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.IPM

/-!
# Budget Predicates, Pure Split Lemmas, & Spatial Helpers for `BTreeSet<usize>::insert`

Provides the V5-free budget predicates (`BTreeAllocReachUsize`, `BTreeCanAllocInternalsUsize`,
`BTreeInsertUsizeBudget`, `btreeInsertUsizeMaxNodes`), pure descent/split-insert arithmetic lemmas,
`btreeLayoutUsizeSet` node/zipper/children open-close lemmas, and V2 `CallSpec` wrappers for
`memmove` and `memcpy` used by `BTreeInsertUsize.lean`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Collections

open Arm64 Arm64.Obj Arm64.Process AsmCore.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.BTree

/-! ## 1. Allocation Reachability & Budget Predicates -/

/-- Reflexive-transitive closure of single-node B-tree allocations, threading pool state
    across `0` to `h + 2` allocations during `BTreeMap<usize, SetValZST>::insert`. -/
inductive BTreeAllocReachUsize {B : Type} (allocStep : B → Nat → B → Prop) : B → B → Prop where
  | refl (b : B) : BTreeAllocReachUsize allocStep b b
  | step {b b' b'' : B} {sz : Nat} :
      allocStep b sz b' → BTreeAllocReachUsize allocStep b' b'' →
      BTreeAllocReachUsize allocStep b b''

theorem BTreeAllocReachUsize.single {B : Type} {step : B → Nat → B → Prop}
    {b b' : B} {sz : Nat} (h : step b sz b') : BTreeAllocReachUsize step b b' :=
  .step h (.refl b')

theorem BTreeAllocReachUsize.trans {B : Type} {step : B → Nat → B → Prop}
    {b1 b2 b3 : B} (h12 : BTreeAllocReachUsize step b1 b2)
    (h23 : BTreeAllocReachUsize step b2 b3) : BTreeAllocReachUsize step b1 b3 := by
  induction h12 with
  | refl => exact h23
  | step hs _ ih => exact .step hs (ih h23)

/-- Budget sufficient to allocate up to `n` `200`-byte `InternalNode<usize, SetValZST>` nodes
    sequentially from pool state `b`. -/
@[expose] def BTreeCanAllocInternalsUsize {B : Type} (canAlloc : B → Nat → Prop)
    (allocStep : B → Nat → B → Prop) : Nat → B → Prop
  | 0, _ => True
  | n + 1, b =>
      canAlloc b 200 ∧
      ∀ b', allocStep b 200 b' → BTreeCanAllocInternalsUsize canAlloc allocStep n b'

theorem btreeCanAllocInternalsUsize_of_uniform {B : Type} {canAlloc : B → Nat → Prop}
    {allocStep : B → Nat → B → Prop} (hunif : ∀ b, canAlloc b 200) :
    ∀ (n : Nat) (b : B), BTreeCanAllocInternalsUsize canAlloc allocStep n b
  | 0, _ => trivial
  | n + 1, b => ⟨hunif b, fun b' _ => btreeCanAllocInternalsUsize_of_uniform hunif n b'⟩

theorem btreeCanAllocInternalsUsize_of_count {B : Type} {canAlloc : B → Nat → Prop}
    {allocStep : B → Nat → B → Prop} (P : Nat → B → Prop)
    (hstep : ∀ n b, 0 < n → P n b →
      canAlloc b 200 ∧ ∀ b', allocStep b 200 b' → P (n - 1) b') :
    ∀ (n : Nat) (b : B), P n b → BTreeCanAllocInternalsUsize canAlloc allocStep n b
  | 0, _, _ => trivial
  | n + 1, b, hp =>
      let ⟨hcan, hnext⟩ := hstep (n + 1) b (Nat.succ_pos n) hp
      ⟨hcan, fun b' hs => btreeCanAllocInternalsUsize_of_count P hstep n b' (hnext b' hs)⟩

/-- Upper bound on the number of node allocations performed by `BTreeMap<usize, SetValZST>::insert`:
    `1` leaf (`104` B) for an empty tree, or at most `1` leaf (`104` B) + `h + 1` internal nodes
    (`200` B each) for a tree of height `h`. -/
@[expose] def btreeInsertUsizeMaxNodes {K V : Type} : BTreeRoot K V → Nat
  | .empty => 1
  | .root h _ => h + 2

/-- Allocation budget for `BTreeMap<usize, SetValZST>::insert`:
    - empty tree: can allocate one `104`-byte leaf;
    - height-`h` tree: can allocate one `104`-byte leaf followed by up to `h + 1` `200`-byte
      internal nodes along the split path (up to `h` internal splits plus `1` new root). -/
@[expose] def BTreeInsertUsizeBudget {B : Type} (canAlloc : B → Nat → Prop)
    (allocStep : B → Nat → B → Prop) (b0 : B) : BTreeRoot (BitVec 64) Unit → Prop
  | .empty => canAlloc b0 104
  | .root h _ =>
      canAlloc b0 104 ∧
      ∀ b1, allocStep b0 104 b1 → BTreeCanAllocInternalsUsize canAlloc allocStep (h + 1) b1

/-- Turnkey budget constructor when `canAlloc` holds uniformly for `{104, 200}`. -/
theorem BTreeInsertUsizeBudget.of_uniform {B : Type} {canAlloc : B → Nat → Prop}
    {allocStep : B → Nat → B → Prop}
    (hunif : ∀ b sz, (sz = 104 ∨ sz = 200) → canAlloc b sz)
    (b0 : B) (root : BTreeRoot (BitVec 64) Unit) :
    BTreeInsertUsizeBudget canAlloc allocStep b0 root := by
  cases root with
  | empty => exact hunif b0 104 (.inl rfl)
  | root h _ =>
      exact ⟨hunif b0 104 (.inl rfl), fun b1 _ =>
        btreeCanAllocInternalsUsize_of_uniform (fun b => hunif b 200 (.inr rfl)) (h + 1) b1⟩

/-- Turnkey budget constructor from a remaining node-count invariant `P n b`. -/
theorem BTreeInsertUsizeBudget.of_count {B : Type} {canAlloc : B → Nat → Prop}
    {allocStep : B → Nat → B → Prop} (P : Nat → B → Prop)
    (hstep : ∀ n b sz, 0 < n → P n b → (sz = 104 ∨ sz = 200) →
      canAlloc b sz ∧ ∀ b', allocStep b sz b' → P (n - 1) b')
    {b0 : B} {root : BTreeRoot (BitVec 64) Unit}
    (h0 : P (btreeInsertUsizeMaxNodes root) b0) :
    BTreeInsertUsizeBudget canAlloc allocStep b0 root := by
  cases root with
  | empty =>
      exact (hstep 1 b0 104 (by omega) h0 (.inl rfl)).1
  | root h _ =>
      have ⟨hcan, hnext⟩ := hstep (h + 2) b0 104 (by omega) h0 (.inl rfl)
      refine ⟨hcan, fun b1 hs => ?_⟩
      exact btreeCanAllocInternalsUsize_of_count P
        (fun n b hn hp => hstep n b 200 hn hp (.inr rfl)) (h + 1) b1 (hnext b1 hs)

/-! ## 2. Pure B-Tree Descent, Split, & Spatial Helpers (`BTreeInsertUsizeAux`) -/

namespace BTreeInsertUsizeAux

theorem btreeHeightWf_le_size {K V : Type} :
    ∀ {h : Nat} {isRoot : Bool} {t : BTreeNode K V},
      BTreeHeightWf h t → BTreeLenWf isRoot t → h ≤ t.size
  | 0, _, _, _, _ => Nat.zero_le _
  | h + 1, _, .leaf _, hh, _ => False.elim (btreeHeightWf_succ_leaf hh)
  | h + 1, isRoot, .internal es cs, hh, hlen => by
      rw [btreeHeightWf_internal_iff] at hh
      rw [btreeLenWf_internal_iff] at hlen
      rcases hlen with ⟨hmin, _, hcsLen, hchLen⟩
      have hesPos : 1 ≤ es.length := by
        cases isRoot <;> simp [BTREE_MIN_LEN, BTREE_B] at hmin <;> omega
      cases cs with
      | nil => simp at hcsLen
      | cons c0 rest =>
          have hc0H : BTreeHeightWf h c0 := hh c0 (List.mem_cons_self ..)
          have hc0L : BTreeLenWf false c0 := hchLen c0 (List.mem_cons_self ..)
          have ih := btreeHeightWf_le_size hc0H hc0L
          rw [BTreeNode.size_internal es (c0 :: rest) hcsLen]
          simp only [List.map_cons, List.sum_cons]
          omega

private theorem interleaveEntries_length_eq_aux {K V : Type} :
    ∀ (es : List (K × V)) (cs : List (BTreeNode K V)),
      cs.length = es.length + 1 →
      (∀ c ∈ cs, c.toList.length = c.size) →
      (interleaveEntries es (cs.map BTreeNode.toList)).length =
        es.length + (cs.map BTreeNode.size).sum
  | [], [c], _, hcs => by
      simp [interleaveEntries, hcs c (List.mem_cons_self ..)]
  | _ :: es, c :: cs, hlen, hcs => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hc := hcs c (List.mem_cons_self ..)
      have ih := interleaveEntries_length_eq_aux es cs hlen
        (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, interleaveEntries, List.length_append, List.length_cons,
        List.sum_cons, hc, ih]
      omega
  | [], [], hlen, _ => by simp at hlen
  | [], _ :: _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

theorem btreeNode_toList_length_eq_size {K V : Type} :
    ∀ {isRoot : Bool} {t : BTreeNode K V}, BTreeLenWf isRoot t → t.toList.length = t.size
  | _, .leaf es, _ => by simp [BTreeNode.toList_leaf, BTreeNode.size_leaf]
  | _, .internal es cs, hlen => by
      rw [btreeLenWf_internal_iff] at hlen
      rcases hlen with ⟨_, _, hcsLen, hchLen⟩
      rw [BTreeNode.toList_internal es cs, BTreeNode.size_internal es cs hcsLen]
      exact interleaveEntries_length_eq_aux es cs hcsLen
        (fun c hc => btreeNode_toList_length_eq_size (hchLen c hc))

theorem isStrictSorted_split {K : Type} {ord : StrictOrder K} {xs ys : List K}
    (h : IsStrictSorted ord (xs ++ ys)) :
    IsStrictSorted ord xs ∧ IsStrictSorted ord ys ∧ ∀ x ∈ xs, ∀ y ∈ ys, ord.lt x y :=
  (listStrictSorted_split ord xs ys).mp h

theorem lookupList_unit_some_of_mem {K : Type} {ord : StrictOrder K}
    {xs : List (K × Unit)} (hsort : IsStrictSorted ord (xs.map Prod.fst))
    {k : K} (hmem : (k, ()) ∈ xs) : lookupList ord xs k = some () := by
  induction xs with
  | nil => cases hmem
  | cons hd tl ih =>
      rcases hd with ⟨k', u⟩
      cases u
      simp only [List.map_cons, isStrictSorted_cons_iff] at hsort
      rcases List.mem_cons.mp hmem with hhead | htail
      · have hk : k = k' := (Prod.mk.inj hhead).1
        subst hk
        simp [lookupList, ord.cmp_refl]
      · have hlt : ord.lt k' k := hsort.1 k (List.mem_map.mpr ⟨(k, ()), htail, rfl⟩)
        have hne : ord.cmp k k' ≠ .eq := fun heq => by
          have hk : k = k' := (ord.cmp_eq_iff k k').mp heq
          subst hk; exact ord.lt_irrefl _ hlt
        simp only [lookupList, hne, ↓reduceIte]
        exact ih hsort.2 htail

theorem insertListSorted_unit_of_some {K : Type} {ord : StrictOrder K}
    {xs : List (K × Unit)} (hsort : IsStrictSorted ord (xs.map Prod.fst))
    {k : K} (hsome : lookupList ord xs k = some ()) :
    insertListSorted ord xs k () = xs := by
  induction xs with
  | nil => cases hsome
  | cons hd tl ih =>
      rcases hd with ⟨k', u⟩
      cases u
      simp only [List.map_cons, isStrictSorted_cons_iff] at hsort
      simp only [lookupList] at hsome
      cases hcmp : ord.cmp k k' with
      | eq =>
          have hk : k = k' := (ord.cmp_eq_iff k k').mp hcmp
          subst hk
          simp [insertListSorted, hcmp]
      | lt =>
          simp only [hcmp, reduceCtorEq, ↓reduceIte] at hsome
          exfalso
          have hnone : lookupList ord tl k = none :=
            lookupList_none_of_all_gt ord fun p hp =>
              ord.lt_trans hcmp (hsort.1 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩))
          rw [hnone] at hsome; cases hsome
      | gt =>
          simp only [hcmp, reduceCtorEq, ↓reduceIte] at hsome
          simp only [insertListSorted, hcmp]
          rw [ih hsort.2 hsome]

private theorem btreeZipper_toList_plug {K V : Type} :
    ∀ (z : BTreeZipper K V) (cur : BTreeNode K V),
      (∀ f ∈ z, f.leftChildren.length = f.leftEntries.length) →
      (z.plug cur).toList = z.leftToList ++ cur.toList ++ z.rightToList
  | [], cur, _ => by simp [BTreeZipper.plug, BTreeZipper.leftToList, BTreeZipper.rightToList]
  | f :: rest, cur, hlen => by
      have hf : f.leftChildren.length = f.leftEntries.length := hlen f (List.mem_cons_self ..)
      have ih := btreeZipper_toList_plug rest (f.plug cur)
        (fun g hg => hlen g (List.mem_cons_of_mem _ hg))
      simp only [BTreeZipper.plug, BTreeZipper.leftToList, BTreeZipper.rightToList]
      rw [ih, f.toList_plug cur hf]
      simp [List.append_assoc]

private def btreeChildrenLenEq {K V : Type} : BTreeNode K V → Prop
  | .leaf _ => True
  | .internal es cs => cs.length = es.length + 1

private theorem entry_mem_toList_of_mem_entries {K V : Type} :
    ∀ (t : BTreeNode K V) (e : K × V),
      btreeChildrenLenEq t →
      e ∈ t.entries → e ∈ t.toList
  | .leaf es, e, _, hmem => by simpa [BTreeNode.toList_leaf, BTreeNode.entries] using hmem
  | .internal es cs, e, hcs, hmem => by
      simp only [btreeChildrenLenEq] at hcs
      simp only [BTreeNode.entries] at hmem
      rw [BTreeNode.toList_internal]
      suffices h : ∀ (es' : List (K × V)) (cs' : List (List (K × V))),
          cs'.length = es'.length + 1 → e ∈ es' → e ∈ interleaveEntries es' cs' from
        h es (cs.map BTreeNode.toList) (by simp [hcs]) hmem
      intro es'
      induction es' with
      | nil => intro _ _ h; cases h
      | cons a rest ih =>
          intro cs' hlen hm
          cases cs' with
          | nil => simp at hlen
          | cons c0 csRest =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
              simp only [interleaveEntries]
              rcases List.mem_cons.mp hm with rfl | htail
              · exact List.mem_append_right _ (List.mem_cons_self ..)
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (ih csRest hlen htail))

private theorem cs_len_of_lenWf_branch {K V : Type} {b : Bool} {cur : BTreeNode K V}
    (h : if b then BTreeLenWf true cur else BTreeLenWf false cur) :
    btreeChildrenLenEq cur := by
  cases cur with
  | leaf _ => trivial
  | internal es cs =>
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact (btreeLenWf_internal_iff false es cs).mp h |>.2.2.1
      · simp only [↓reduceIte] at h
        exact (btreeLenWf_internal_iff true es cs).mp h |>.2.2.1

theorem descent_found_lookup_some {K : Type} {ord : StrictOrder K}
    {z : BTreeZipper K Unit} {cur : BTreeNode K Unit} {key : K}
    (hLenZ : BTreeZipper.LenWf z)
    (hCurLen : if z.isEmpty then BTreeLenWf true cur else BTreeLenWf false cur)
    (hSort : BTreeSorted ord (z.plug cur))
    (hFound : (searchLinear ord (cur.entries.map Prod.fst) key).2 = true) :
    lookupList ord (z.plug cur).toList key = some () := by
  have hfl : ∀ f ∈ z, f.leftChildren.length = f.leftEntries.length :=
    fun f hf => (BTreeZipper.frame_lengths_of_lenWf hLenZ f hf).1
  have hplug := btreeZipper_toList_plug z cur hfl
  have hget := searchLinear_found ord (cur.entries.map Prod.fst) key hFound
  have hmemKey : key ∈ cur.entries.map Prod.fst := List.mem_of_getElem? hget
  rcases List.mem_map.mp hmemKey with ⟨⟨k', u⟩, hmemE, hfst⟩
  cases u; simp only at hfst; subst k'
  have hcsCur := cs_len_of_lenWf_branch hCurLen
  have hmemCur : (key, ()) ∈ cur.toList := entry_mem_toList_of_mem_entries cur (key, ()) hcsCur hmemE
  have hmemPlug : (key, ()) ∈ (z.plug cur).toList := by
    rw [hplug]
    exact List.mem_append_left _ (List.mem_append_right _ hmemCur)
  exact lookupList_unit_some_of_mem hSort hmemPlug

theorem descent_leaf_not_found_insert {K : Type} {ord : StrictOrder K}
    {z : BTreeZipper K Unit} {es : List (K × Unit)} {key : K}
    (hLenZ : BTreeZipper.LenWf z)
    (hSort : BTreeSorted ord (z.plug (.leaf es)))
    (hLeftLt : ∀ p ∈ z.leftToList, ord.lt p.1 key)
    (hRightGt : ∀ p ∈ z.rightToList, ord.lt key p.1)
    (hNotFound : (searchLinear ord (es.map Prod.fst) key).2 = false) :
    let idx := (searchLinear ord (es.map Prod.fst) key).1
    let es' := es.take idx ++ (key, ()) :: es.drop idx
    idx ≤ es.length ∧
    lookupList ord (z.plug (.leaf es)).toList key = none ∧
    IsStrictSorted ord (es'.map Prod.fst) ∧
    (∀ p ∈ z.leftToList, ∀ q ∈ es', ord.lt p.1 q.1) ∧
    (∀ q ∈ es', ∀ r ∈ z.rightToList, ord.lt q.1 r.1) ∧
    z.leftToList ++ es' ++ z.rightToList =
      insertListSorted ord (z.plug (.leaf es)).toList key () := by
  intro idx es'
  have hidxLe : idx ≤ es.length := by
    simpa [idx] using searchLinear_le_length ord (es.map Prod.fst) key
  have hfl : ∀ f ∈ z, f.leftChildren.length = f.leftEntries.length :=
    fun f hf => (BTreeZipper.frame_lengths_of_lenWf hLenZ f hf).1
  have hplug : (z.plug (.leaf es)).toList = z.leftToList ++ es ++ z.rightToList := by
    simpa [BTreeNode.toList_leaf] using btreeZipper_toList_plug z (.leaf es) hfl
  have hSortPlug : IsStrictSorted ord ((z.leftToList ++ es ++ z.rightToList).map Prod.fst) := by
    simpa [BTreeSorted, hplug] using hSort
  simp only [List.map_append] at hSortPlug
  have ⟨hLR, hRSort, hLRGt⟩ := isStrictSorted_split hSortPlug
  have ⟨hLSort, hEsSort, hLEsLt⟩ := isStrictSorted_split hLR
  have hTakeLt : ∀ p ∈ es.take idx, ord.lt p.1 key := by
    intro p hp
    rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
    have hjIdx : j < idx := by simp [List.length_take] at hj; omega
    have hjEs : j < es.length := by omega
    have hlt := searchLinear_prefix_lt ord (es.map Prod.fst) key hjIdx
    simpa [List.getElem_take] using hlt
  have hDropGt : ∀ p ∈ es.drop idx, ord.lt key p.1 := by
    intro p hp
    rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
    have hltIdx : idx < es.length := by simp [List.length_drop] at hj; omega
    have h0 := searchLinear_not_found_next_gt ord (es.map Prod.fst) key hNotFound (by simpa using hltIdx)
    have hDropSort : IsStrictSorted ord ((es.drop idx).map Prod.fst) := by
      simpa [List.map_drop] using listStrictSorted_drop ord hEsSort idx
    rw [List.drop_eq_getElem_cons hltIdx] at hDropSort
    simp only [List.map_cons, isStrictSorted_cons_iff] at hDropSort
    cases j with
    | zero => simpa [List.getElem_drop] using h0
    | succ j' =>
        have hmemTail : ((es.drop idx)[j' + 1]'hj).1 ∈ (es.drop (idx + 1)).map Prod.fst := by
          refine List.mem_map.mpr ⟨(es.drop idx)[j' + 1]'hj, ?_, rfl⟩
          rw [List.mem_iff_getElem]
          refine ⟨j', by simp at hj ⊢; omega, ?_⟩
          simp only [List.getElem_drop]
          congr 1; omega
        exact ord.lt_trans (by simpa using h0) (hDropSort.1 _ hmemTail)
  have hEsIns : insertListSorted ord es key () = es' := by
    calc insertListSorted ord es key ()
        = insertListSorted ord (es.take idx ++ es.drop idx) key () := by rw [List.take_append_drop]
      _ = es.take idx ++ insertListSorted ord (es.drop idx) key () :=
            insertListSorted_eq_append_of_lt ord () hTakeLt
      _ = es' := by rw [insertListSorted_eq_cons_of_gt ord () hDropGt]
  have hNoneEs : lookupList ord es key = none := by
    rw [← List.take_append_drop idx es, lookupList_append,
      lookupList_none_of_all_lt ord hTakeLt, lookupList_none_of_all_gt ord hDropGt]
    rfl
  have hNonePlug : lookupList ord (z.plug (.leaf es)).toList key = none := by
    rw [hplug, lookupList_append, lookupList_append,
      lookupList_none_of_all_lt ord hLeftLt, hNoneEs, lookupList_none_of_all_gt ord hRightGt]
    rfl
  have hEs'Sort : IsStrictSorted ord (es'.map Prod.fst) := by
    rw [← hEsIns]
    exact insertListSorted_sorted ord hEsSort key ()
  have hLeftEs' : ∀ p ∈ z.leftToList, ∀ q ∈ es', ord.lt p.1 q.1 := by
    intro p hp q hq
    rcases List.mem_append.mp hq with hqT | hqC
    · exact hLEsLt p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩) q.1
        (List.mem_map.mpr ⟨q, List.mem_of_mem_take hqT, rfl⟩)
    · rcases List.mem_cons.mp hqC with rfl | hqD
      · exact hLeftLt p hp
      · exact hLEsLt p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩) q.1
          (List.mem_map.mpr ⟨q, List.mem_of_mem_drop hqD, rfl⟩)
  have hEs'Right : ∀ q ∈ es', ∀ r ∈ z.rightToList, ord.lt q.1 r.1 := by
    intro q hq r hr
    rcases List.mem_append.mp hq with hqT | hqC
    · exact hLRGt q.1 (List.mem_append_right _ (List.mem_map.mpr ⟨q, List.mem_of_mem_take hqT, rfl⟩))
        r.1 (List.mem_map.mpr ⟨r, hr, rfl⟩)
    · rcases List.mem_cons.mp hqC with rfl | hqD
      · exact hRightGt r hr
      · exact hLRGt q.1 (List.mem_append_right _ (List.mem_map.mpr ⟨q, List.mem_of_mem_drop hqD, rfl⟩))
          r.1 (List.mem_map.mpr ⟨r, hr, rfl⟩)
  have hInsPlug : z.leftToList ++ es' ++ z.rightToList =
      insertListSorted ord (z.plug (.leaf es)).toList key () := by
    rw [hplug, List.append_assoc (z.leftToList) es z.rightToList,
      insertListSorted_eq_append_of_lt ord () hLeftLt]
    rw [← List.take_append_drop idx es]
    rw [List.append_assoc (es.take idx)]
    rw [insertListSorted_eq_append_of_lt ord () hTakeLt]
    rw [insertListSorted_eq_cons_of_gt ord () (fun p hp => by
      rcases List.mem_append.mp hp with hpD | hpR
      · exact hDropGt p hpD
      · exact hRightGt p hpR)]
    simp [es', List.append_assoc]
  exact ⟨hidxLe, hNonePlug, hEs'Sort, hLeftEs', hEs'Right, hInsPlug⟩

theorem descent_internal_unplug_wf {K : Type} {ord : StrictOrder K}
    {z : BTreeZipper K Unit} {es : List (K × Unit)} {cs : List (BTreeNode K Unit)}
    {remH : Nat} {key : K}
    (hLenZ : BTreeZipper.LenWf z)
    (hHeightZ : BTreeZipper.HeightWf (remH + 1) z)
    (hCurLen : if z.isEmpty then BTreeLenWf true (.internal es cs) else BTreeLenWf false (.internal es cs))
    (hCurH : BTreeHeightWf (remH + 1) (.internal es cs))
    (hSort : BTreeSorted ord (z.plug (.internal es cs)))
    (hLeftLt : ∀ p ∈ z.leftToList, ord.lt p.1 key)
    (hRightGt : ∀ p ∈ z.rightToList, ord.lt key p.1)
    (hNotFound : (searchLinear ord (es.map Prod.fst) key).2 = false) :
    let idx := (searchLinear ord (es.map Prod.fst) key).1
    ∃ (hidx : idx < cs.length) (f : BTreeZipFrame K Unit),
      BTreeZipFrame.unplugChild es cs idx = some (f, cs[idx]'hidx) ∧
      f.holeIdx = idx ∧
      BTreeZipper.LenWf (f :: z) ∧
      BTreeZipper.HeightWf remH (f :: z) ∧
      BTreeLenWf false (cs[idx]'hidx) ∧
      BTreeHeightWf remH (cs[idx]'hidx) ∧
      BTreeSorted ord (BTreeZipper.plug (f :: z) (cs[idx]'hidx)) ∧
      (∀ p ∈ BTreeZipper.leftToList (f :: z), ord.lt p.1 key) ∧
      (∀ p ∈ BTreeZipper.rightToList (f :: z), ord.lt key p.1) := by
  intro idx
  have hidxLe : idx ≤ es.length := by
    simpa [idx] using searchLinear_le_length ord (es.map Prod.fst) key
  have hcsLen : cs.length = es.length + 1 := by
    cases hz : z.isEmpty <;> simp only [hz, ↓reduceIte] at hCurLen <;>
      exact (btreeLenWf_internal_iff _ es cs).mp hCurLen |>.2.2.1
  have hidxLt : idx < cs.length := by omega
  let f : BTreeZipFrame K Unit :=
    { leftEntries := es.take idx
      rightEntries := es.drop idx
      leftChildren := cs.take idx
      rightChildren := cs.drop (idx + 1) }
  have hu : BTreeZipFrame.unplugChild es cs idx = some (f, cs[idx]'hidxLt) := by
    simp [BTreeZipFrame.unplugChild, f, List.getElem?_eq_getElem hidxLt]
  have hhole : f.holeIdx = idx := by simp [BTreeZipFrame.holeIdx, f]; omega
  have ⟨hfLen, hcLen⟩ : f.LenWf z.isEmpty ∧ BTreeLenWf false (cs[idx]'hidxLt) := by
    cases hz : z.isEmpty
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hCurLen
      exact BTreeZipFrame.unplugChild_lenWf hCurLen hu
    · simp only [hz, ↓reduceIte] at hCurLen
      exact BTreeZipFrame.unplugChild_lenWf hCurLen hu
  have ⟨hfH, hcH⟩ := BTreeZipFrame.unplugChild_heightWf hCurH hu
  have hLenZ' : BTreeZipper.LenWf (f :: z) := BTreeZipper.lenWf_cons hLenZ hfLen
  have hHeightZ' : BTreeZipper.HeightWf remH (f :: z) := ⟨hfH, hHeightZ⟩
  have hPlugEq : BTreeZipper.plug (f :: z) (cs[idx]'hidxLt) = z.plug (.internal es cs) :=
    BTreeZipper.unplug_plug z hu
  have hSort' : BTreeSorted ord (BTreeZipper.plug (f :: z) (cs[idx]'hidxLt)) := by
    rw [hPlugEq]; exact hSort
  -- Bounds on `f.leftToList` and `f.rightToList` via `hSort` + `searchLinear`.
  have hfl : ∀ g ∈ f :: z, g.leftChildren.length = g.leftEntries.length :=
    fun g hg => (BTreeZipper.frame_lengths_of_lenWf hLenZ' g hg).1
  have hplugList := btreeZipper_toList_plug (f :: z) (cs[idx]'hidxLt) hfl
  have hSortAll : IsStrictSorted ord
      ((BTreeZipper.leftToList (f :: z) ++ (cs[idx]'hidxLt).toList ++ BTreeZipper.rightToList (f :: z)).map Prod.fst) := by
    simpa [BTreeSorted, hplugList] using hSort'
  simp only [List.map_append] at hSortAll
  have ⟨hLmid, hRAll, _⟩ := isStrictSorted_split hSortAll
  have ⟨hLAll, _, _⟩ := isStrictSorted_split hLmid
  have hLeftLt' : ∀ p ∈ BTreeZipper.leftToList (f :: z), ord.lt p.1 key := by
    intro p hp
    simp only [BTreeZipper.leftToList] at hp
    rcases List.mem_append.mp hp with hpZ | hpF
    · exact hLeftLt p hpZ
    · by_cases hpos : 0 < idx
      · -- `f.leftToList` ends with `es[idx - 1] < key`.
        have hlast : ∃ pre', f.leftToList = pre' ++ [es[idx - 1]'(by omega)] := by
          simp only [BTreeZipFrame.leftToList, f]
          have h1 : es.take idx = es.take (idx - 1) ++ [es[idx - 1]'(by omega)] := by
            have := List.take_succ_eq_append_getElem (l := es) (i := idx - 1) (by omega)
            rw [Nat.sub_add_cancel hpos] at this; exact this
          have h2 : (cs.take idx).map BTreeNode.toList =
              (cs.take (idx - 1)).map BTreeNode.toList ++ [(cs[idx - 1]'(by omega)).toList] := by
            have := List.take_succ_eq_append_getElem (l := cs) (i := idx - 1) (by omega)
            rw [Nat.sub_add_cancel hpos] at this
            rw [this, List.map_append, List.map_singleton]
          rw [h1, h2]
          refine ⟨interleaveEntries (es.take (idx - 1))
            ((cs.take (idx - 1)).map BTreeNode.toList ++ [(cs[idx - 1]'(by omega)).toList]), ?_⟩
          have hsnocLen : ((cs.take (idx - 1)).map BTreeNode.toList ++ [(cs[idx - 1]'(by omega)).toList]).length =
              (es.take (idx - 1)).length + 1 := by
            simp only [List.length_append, List.length_map, List.length_take, List.length_singleton]
            omega
          exact interleaveEntries_snoc _ _ _ [] hsnocLen
        rcases hlast with ⟨pre', hpre'⟩
        have hLastLt : ord.lt (es[idx - 1]'(by omega)).1 key := by
          have hlt := searchLinear_prefix_lt ord (es.map Prod.fst) key (by omega : idx - 1 < idx)
          simpa using hlt
        have hfSort : IsStrictSorted ord (f.leftToList.map Prod.fst) := by
          simp only [BTreeZipper.leftToList, List.map_append] at hLAll
          exact (isStrictSorted_split hLAll).2.1
        rw [hpre'] at hpF hfSort
        rcases List.mem_append.mp hpF with hpPre | hpSing
        · simp only [List.map_append, List.map_singleton] at hfSort
          have hlt := (isStrictSorted_split hfSort).2.2 p.1 (List.mem_map.mpr ⟨p, hpPre, rfl⟩)
            (es[idx - 1]'(by omega)).1 (List.mem_singleton_self _)
          exact ord.lt_trans hlt hLastLt
        · rcases List.mem_singleton.mp hpSing with rfl
          exact hLastLt
      · have hidx0 : idx = 0 := by omega
        simp [BTreeZipFrame.leftToList, f, hidx0, interleaveEntries] at hpF
  have hRightGt' : ∀ p ∈ BTreeZipper.rightToList (f :: z), ord.lt key p.1 := by
    intro p hp
    simp only [BTreeZipper.rightToList] at hp
    rcases List.mem_append.mp hp with hpF | hpZ
    · by_cases hlt : idx < es.length
      · have hhead : f.rightToList =
            (es[idx]'hlt) :: interleaveEntries (es.drop (idx + 1)) ((cs.drop (idx + 1)).map BTreeNode.toList) := by
          simp only [BTreeZipFrame.rightToList, f]
          rw [List.drop_eq_getElem_cons hlt]
          simp [interleaveEntries]
        have hFirstGt : ord.lt key (es[idx]'hlt).1 := by
          have h0 := searchLinear_not_found_next_gt ord (es.map Prod.fst) key hNotFound (by simpa using hlt)
          simpa using h0
        have hfSort : IsStrictSorted ord (f.rightToList.map Prod.fst) := by
          simp only [BTreeZipper.rightToList, List.map_append] at hRAll
          exact (isStrictSorted_split hRAll).1
        rw [hhead] at hpF hfSort
        simp only [List.map_cons, isStrictSorted_cons_iff] at hfSort
        rcases List.mem_cons.mp hpF with rfl | hpTail
        · exact hFirstGt
        · exact ord.lt_trans hFirstGt (hfSort.1 p.1 (List.mem_map.mpr ⟨p, hpTail, rfl⟩))
      · have hdrop : es.drop idx = [] := List.drop_eq_nil_of_le (by omega)
        have hcdrop : cs.drop (idx + 1) = [] := List.drop_eq_nil_of_le (by omega)
        simp [BTreeZipFrame.rightToList, f, hdrop, hcdrop, interleaveEntries] at hpF
    · exact hRightGt p hpZ
  exact ⟨hidxLt, f, hu, hhole, hLenZ', hHeightZ', hcLen, hcH, hSort', hLeftLt', hRightGt'⟩

/-! ### Rust `split_and_insert` Parameters & Pure Specification -/

/-- Exact Rust 1.98.1 `split_and_insert` parameters `(goRight, splitIdx, insertIdx)` for
    inserting at index `idx ≤ 11` into a full (`len = 11`) node (`BTREE_B = 6`):
    - `idx < 5` → `(false, 4, idx)`
    - `idx = 5` → `(false, 5, 5)`
    - `idx = 6` → `(true, 5, 0)`
    - `idx > 6` → `(true, 6, idx - 7)`. -/
@[expose] def rustSplitParams (idx : Nat) : Bool × Nat × Nat :=
  if idx < 5 then (false, 4, idx)
  else if idx == 5 then (false, 5, 5)
  else if idx == 6 then (true, 5, 0)
  else (true, 6, idx - 7)

/-- Resulting left-half length (`splitIdx + (if goRight then 0 else 1)`) after `split_and_insert`:
    always `5` (`idx ≤ 6`) or `6` (`idx ≥ 7`), matching `BTREE_MIN_LEN = 5` and `BTREE_CAPACITY = 11`. -/
@[expose] def rustSplitMid (idx : Nat) : Nat :=
  let (goRight, splitIdx, _) := rustSplitParams idx
  if goRight then splitIdx else splitIdx + 1

theorem rustSplitMid_bounds (idx : Nat) : rustSplitMid idx = 5 ∨ rustSplitMid idx = 6 := by
  unfold rustSplitMid rustSplitParams
  by_cases h1 : idx < 5
  · simp [h1]
  · by_cases h2 : idx = 5
    · subst h2; decide
    · by_cases h3 : idx = 6
      · subst h3; decide
      · simp [h1, h2, h3]

theorem rustSplitParams_splitIdx_lt (idx : Nat) : (rustSplitParams idx).2.1 < 11 := by
  unfold rustSplitParams
  by_cases h1 : idx < 5
  · simp [h1]
  · by_cases h2 : idx = 5
    · subst h2; decide
    · by_cases h3 : idx = 6
      · subst h3; decide
      · simp [h1, h2, h3]

theorem list_insert_at_split_children {α : Type} (cs : List α) (idx : Nat) (rChild : α)
    (hlen : cs.length = 12) (hidx : idx ≤ 11) :
    let p := rustSplitParams idx
    let goRight := p.1
    let splitIdx := p.2.1
    let insIdx := p.2.2
    let lc0 := cs.take (splitIdx + 1)
    let rc0 := cs.drop (splitIdx + 1)
    let lc := if goRight then lc0 else lc0.take (insIdx + 1) ++ rChild :: lc0.drop (insIdx + 1)
    let rc := if goRight then rc0.take (insIdx + 1) ++ rChild :: rc0.drop (insIdx + 1) else rc0
    lc ++ rc = cs.take (idx + 1) ++ rChild :: cs.drop (idx + 1) ∧
    lc.length = (if goRight then splitIdx + 1 else splitIdx + 2) ∧
    rc.length = (if goRight then 12 - splitIdx else 11 - splitIdx) ∧
    (if goRight then insIdx + 1 ≤ rc0.length else insIdx + 1 ≤ lc0.length) := by
  rcases cs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5,
    _ | ⟨c6, _ | ⟨c7, _ | ⟨c8, _ | ⟨c9, _ | ⟨c10, _ | ⟨c11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hlen)
  have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨
      idx = 6 ∨ idx = 7 ∨ idx = 8 ∨ idx = 9 ∨ idx = 10 ∨ idx = 11 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [rustSplitParams]

theorem rustLeafSplitInsert_spec {K V : Type} (es : List (K × V)) (idx : Nat) (e : K × V)
    (hlen : es.length = 11) (hidx : idx ≤ 11) :
    let p := rustSplitParams idx
    let goRight := p.1
    let splitIdx := p.2.1
    let insIdx := p.2.2
    let le0 := es.take splitIdx
    let med := es[splitIdx]'(by have hsp : splitIdx < 11 := rustSplitParams_splitIdx_lt idx; omega)
    let re0 := es.drop (splitIdx + 1)
    let le := if goRight then le0 else le0.take insIdx ++ e :: le0.drop insIdx
    let re := if goRight then re0.take insIdx ++ e :: re0.drop insIdx else re0
    le ++ med :: re = es.take idx ++ e :: es.drop idx ∧
    BTreeLenWf false (.leaf le) ∧
    BTreeLenWf false (.leaf re) ∧
    le.length = (if goRight then splitIdx else splitIdx + 1) ∧
    re.length = (if goRight then 11 - splitIdx else 10 - splitIdx) ∧
    (if goRight then insIdx ≤ re0.length else insIdx ≤ le0.length) := by
  rcases es with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | ⟨e5,
    _ | ⟨e6, _ | ⟨e7, _ | ⟨e8, _ | ⟨e9, _ | ⟨e10, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hlen)
  have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨
      idx = 6 ∨ idx = 7 ∨ idx = 8 ∨ idx = 9 ∨ idx = 10 ∨ idx = 11 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [rustSplitParams, btreeLenWf_leaf_iff, BTREE_MIN_LEN, BTREE_CAPACITY, BTREE_B]

theorem rustInternalSplitInsert_spec {K V : Type} (childH : Nat)
    (es : List (K × V)) (cs : List (BTreeNode K V)) (idx : Nat)
    (sepIn : K × V) (rChild : BTreeNode K V)
    (hlen : es.length = 11) (hcsLen : cs.length = 12) (hidx : idx ≤ 11)
    (hchLen : ∀ c ∈ cs, BTreeLenWf false c) (hrLen : BTreeLenWf false rChild)
    (hchH : ∀ c ∈ cs, BTreeHeightWf childH c) (hrH : BTreeHeightWf childH rChild) :
    let p := rustSplitParams idx
    let goRight := p.1
    let splitIdx := p.2.1
    let insIdx := p.2.2
    let le0 := es.take splitIdx
    let med := es[splitIdx]'(by have hsp : splitIdx < 11 := rustSplitParams_splitIdx_lt idx; omega)
    let re0 := es.drop (splitIdx + 1)
    let le := if goRight then le0 else le0.take insIdx ++ sepIn :: le0.drop insIdx
    let re := if goRight then re0.take insIdx ++ sepIn :: re0.drop insIdx else re0
    let lc0 := cs.take (splitIdx + 1)
    let rc0 := cs.drop (splitIdx + 1)
    let lc := if goRight then lc0 else lc0.take (insIdx + 1) ++ rChild :: lc0.drop (insIdx + 1)
    let rc := if goRight then rc0.take (insIdx + 1) ++ rChild :: rc0.drop (insIdx + 1) else rc0
    let leftNode := BTreeNode.internal le lc
    let rightNode := BTreeNode.internal re rc
    leftNode.toList ++ med :: rightNode.toList =
      interleaveEntries (es.take idx ++ sepIn :: es.drop idx)
        ((cs.take (idx + 1) ++ rChild :: cs.drop (idx + 1)).map BTreeNode.toList) ∧
    BTreeLenWf false leftNode ∧
    BTreeLenWf false rightNode ∧
    BTreeHeightWf (childH + 1) leftNode ∧
    BTreeHeightWf (childH + 1) rightNode := by
  have hleaf := rustLeafSplitInsert_spec es idx sepIn hlen hidx
  have hch := list_insert_at_split_children cs idx rChild hcsLen hidx
  dsimp only at hleaf hch ⊢
  rcases hleaf with ⟨hesEq, hleWf, hreWf, hleLen, hreLen, _⟩
  rcases hch with ⟨hcsEq, hlcLen, hrcLen, _⟩
  have hspLt : (rustSplitParams idx).2.1 < 11 := rustSplitParams_splitIdx_lt idx
  let goRight := (rustSplitParams idx).1
  let splitIdx := (rustSplitParams idx).2.1
  let insIdx := (rustSplitParams idx).2.2
  have hlcLen' : (if goRight then cs.take (splitIdx + 1)
      else (cs.take (splitIdx + 1)).take (insIdx + 1) ++
        rChild :: (cs.take (splitIdx + 1)).drop (insIdx + 1)).length =
      (if goRight then es.take splitIdx
       else (es.take splitIdx).take insIdx ++ sepIn :: (es.take splitIdx).drop insIdx).length + 1 := by
    change _ = _ at hlcLen hleLen
    rw [hlcLen, hleLen]
    cases (rustSplitParams idx).1 <;> simp
  have hrcLen' : (if goRight then (cs.drop (splitIdx + 1)).take (insIdx + 1) ++
        rChild :: (cs.drop (splitIdx + 1)).drop (insIdx + 1)
      else cs.drop (splitIdx + 1)).length =
      (if goRight then (es.drop (splitIdx + 1)).take insIdx ++
        sepIn :: (es.drop (splitIdx + 1)).drop insIdx
       else es.drop (splitIdx + 1)).length + 1 := by
    change _ = _ at hrcLen hreLen
    rw [hrcLen, hreLen]
    cases (rustSplitParams idx).1 <;> simp <;> omega
  have hmemLc : ∀ c ∈ (if goRight then cs.take (splitIdx + 1)
      else (cs.take (splitIdx + 1)).take (insIdx + 1) ++
        rChild :: (cs.take (splitIdx + 1)).drop (insIdx + 1)), c = rChild ∨ c ∈ cs := by
    intro c hc
    split at hc
    · exact .inr (List.mem_of_mem_take hc)
    · rcases List.mem_append.mp hc with h1 | h2
      · exact .inr (List.mem_of_mem_take (List.mem_of_mem_take h1))
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact .inl rfl
        · exact .inr (List.mem_of_mem_take (List.mem_of_mem_drop h3))
  have hmemRc : ∀ c ∈ (if goRight then (cs.drop (splitIdx + 1)).take (insIdx + 1) ++
        rChild :: (cs.drop (splitIdx + 1)).drop (insIdx + 1)
      else cs.drop (splitIdx + 1)), c = rChild ∨ c ∈ cs := by
    intro c hc
    split at hc
    · rcases List.mem_append.mp hc with h1 | h2
      · exact .inr (List.mem_of_mem_drop (List.mem_of_mem_take h1))
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact .inl rfl
        · exact .inr (List.mem_of_mem_drop (List.mem_of_mem_drop h3))
    · exact .inr (List.mem_of_mem_drop hc)
  have htoList :
      (BTreeNode.internal
        (if goRight then es.take splitIdx
         else (es.take splitIdx).take insIdx ++ sepIn :: (es.take splitIdx).drop insIdx)
        (if goRight then cs.take (splitIdx + 1)
         else (cs.take (splitIdx + 1)).take (insIdx + 1) ++
           rChild :: (cs.take (splitIdx + 1)).drop (insIdx + 1))).toList ++
      (es[splitIdx]'(by have := rustSplitParams_splitIdx_lt idx; omega)) ::
      (BTreeNode.internal
        (if goRight then (es.drop (splitIdx + 1)).take insIdx ++
          sepIn :: (es.drop (splitIdx + 1)).drop insIdx
         else es.drop (splitIdx + 1))
        (if goRight then (cs.drop (splitIdx + 1)).take (insIdx + 1) ++
          rChild :: (cs.drop (splitIdx + 1)).drop (insIdx + 1)
         else cs.drop (splitIdx + 1))).toList =
      interleaveEntries (es.take idx ++ sepIn :: es.drop idx)
        ((cs.take (idx + 1) ++ rChild :: cs.drop (idx + 1)).map BTreeNode.toList) := by
    rw [← hesEq, ← hcsEq, List.map_append]
    simp only [BTreeNode.toList_internal]
    have hInter : ∀ (a1 a2 : List (K × V)) (m : K × V) (b1 b2 : List (List (K × V))),
        b1.length = a1.length + 1 →
        interleaveEntries (a1 ++ m :: a2) (b1 ++ b2) =
          interleaveEntries a1 b1 ++ m :: interleaveEntries a2 b2 := by
      intro a1
      induction a1 with
      | nil =>
          intro a2 m b1 b2 hb1
          cases b1 with
          | nil => simp at hb1
          | cons x xs =>
              cases xs with
              | nil => simp [interleaveEntries]
              | cons _ _ => simp at hb1
      | cons e1 a1' ih =>
          intro a2 m b1 b2 hb1
          cases b1 with
          | nil => simp at hb1
          | cons x xs =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hb1
              simp only [List.cons_append, interleaveEntries]
              rw [ih a2 m xs b2 hb1]
              simp only [List.cons_append, List.append_assoc]
    have hmapLen : ((if goRight then cs.take (splitIdx + 1)
        else (cs.take (splitIdx + 1)).take (insIdx + 1) ++
          rChild :: (cs.take (splitIdx + 1)).drop (insIdx + 1)).map BTreeNode.toList).length =
        (if goRight then es.take splitIdx
         else (es.take splitIdx).take insIdx ++ sepIn :: (es.take splitIdx).drop insIdx).length + 1 := by
      rw [List.length_map]; exact hlcLen'
    exact (hInter _ _ _ _ _ hmapLen).symm
  rw [btreeLenWf_leaf_iff] at hleWf hreWf
  refine ⟨htoList, ?_, ?_, ?_, ?_⟩
  · rw [btreeLenWf_internal_iff]
    refine ⟨hleWf.1, hleWf.2, hlcLen', fun c hc => ?_⟩
    rcases hmemLc c hc with rfl | hm
    · exact hrLen
    · exact hchLen c hm
  · rw [btreeLenWf_internal_iff]
    refine ⟨hreWf.1, hreWf.2, hrcLen', fun c hc => ?_⟩
    rcases hmemRc c hc with rfl | hm
    · exact hrLen
    · exact hchLen c hm
  · rw [btreeHeightWf_internal_iff]
    intro c hc
    rcases hmemLc c hc with rfl | hm
    · exact hrH
    · exact hchH c hm
  · rw [btreeHeightWf_internal_iff]
    intro c hc
    rcases hmemRc c hc with rfl | hm
    · exact hrH
    · exact hchH c hm

/-! ### Spatial Helpers for `btreeLayoutUsizeSet` -/

theorem ptsTo_usizeListBytes_split (p : BitVec 64) (ps : List (BitVec 64)) (i : Nat)
    (hi : i < ps.length) (h264 : 8 * ps.length ≤ 2 ^ 64) :
    ptsTo p .full (usizeListBytes ps) =
      (ptsTo p .full (usizeListBytes (ps.take i)) ∗
       ptsToU64 (p + BitVec.ofNat 64 (8 * i)) .full (ps[i]'hi) ∗
       ptsTo (p + BitVec.ofNat 64 (8 * (i + 1))) .full (usizeListBytes (ps.drop (i + 1)))) := by
  have hdecomp : ps = ps.take i ++ (ps[i]'hi) :: ps.drop (i + 1) := by
    have h := List.take_append_drop i ps
    rw [List.drop_eq_getElem_cons hi] at h
    exact h.symm
  have hlen1 : (usizeListBytes (ps.take i)).length = 8 * i := by
    rw [usizeListBytes_length, List.length_take_of_le (by omega)]
  have hlen2 : (Arm64.leBytes64 (ps[i]'hi)).length = 8 := by simp [Arm64.leBytes64]
  have hlen3 : (usizeListBytes (ps.drop (i + 1))).length = 8 * (ps.length - (i + 1)) := by
    rw [usizeListBytes_length, List.length_drop]
  have hbytes : usizeListBytes ps =
      usizeListBytes (ps.take i) ++ Arm64.leBytes64 (ps[i]'hi) ++
        usizeListBytes (ps.drop (i + 1)) := by
    have h1 : usizeListBytes (ps.take i ++ (ps[i]'hi) :: ps.drop (i + 1)) =
        usizeListBytes (ps.take i) ++ Arm64.leBytes64 (ps[i]'hi) ++
          usizeListBytes (ps.drop (i + 1)) := by
      rw [usizeListBytes_append, usizeListBytes_cons, List.append_assoc]
    rwa [← hdecomp] at h1
  calc ptsTo p .full (usizeListBytes ps)
      = ptsTo p .full (usizeListBytes (ps.take i) ++
          (Arm64.leBytes64 (ps[i]'hi) ++ usizeListBytes (ps.drop (i + 1)))) := by
            rw [hbytes, List.append_assoc]
    _ = (ptsTo p .full (usizeListBytes (ps.take i)) ∗
         ptsTo (p + BitVec.ofNat 64 (8 * i)) .full
           (Arm64.leBytes64 (ps[i]'hi) ++ usizeListBytes (ps.drop (i + 1)))) := by
            rw [ptsTo_append (addr := p) (dq := .full) (by rw [hlen1, List.length_append, hlen2, hlen3]; omega),
              hlen1]
    _ = (ptsTo p .full (usizeListBytes (ps.take i)) ∗
         ptsToU64 (p + BitVec.ofNat 64 (8 * i)) .full (ps[i]'hi) ∗
         ptsTo (p + BitVec.ofNat 64 (8 * (i + 1))) .full (usizeListBytes (ps.drop (i + 1)))) := by
            rw [ptsTo_append (addr := p + BitVec.ofNat 64 (8 * i)) (dq := .full) (by rw [hlen2, hlen3]; omega),
              hlen2, BitVec.add_assoc, ← BitVec.ofNat_add]
            have hadd : 8 * i + 8 = 8 * (i + 1) := by omega
            rw [hadd]; rfl

theorem ptsTo_usizeListBytes_split_at (p : BitVec 64) (ps : List (BitVec 64)) (i : Nat)
    (hi : i ≤ ps.length) (h264 : 8 * ps.length ≤ 2 ^ 64) :
    ptsTo p .full (usizeListBytes ps) =
      (ptsTo p .full (usizeListBytes (ps.take i)) ∗
       ptsTo (p + BitVec.ofNat 64 (8 * i)) .full (usizeListBytes (ps.drop i))) := by
  have hdecomp : ps = ps.take i ++ ps.drop i := (List.take_append_drop i ps).symm
  have hlen1 : (usizeListBytes (ps.take i)).length = 8 * i := by
    rw [usizeListBytes_length, List.length_take_of_le hi]
  have hlen2 : (usizeListBytes (ps.drop i)).length = 8 * (ps.length - i) := by
    rw [usizeListBytes_length, List.length_drop]
  have hbytes : usizeListBytes ps = usizeListBytes (ps.take i) ++ usizeListBytes (ps.drop i) := by
    have h1 := usizeListBytes_append (ps.take i) (ps.drop i)
    rwa [← hdecomp] at h1
  calc ptsTo p .full (usizeListBytes ps)
      = ptsTo p .full (usizeListBytes (ps.take i) ++ usizeListBytes (ps.drop i)) := by rw [hbytes]
    _ = (ptsTo p .full (usizeListBytes (ps.take i)) ∗
         ptsTo (p + BitVec.ofNat 64 (8 * i)) .full (usizeListBytes (ps.drop i))) := by
            rw [ptsTo_append (addr := p) (dq := .full) (by rw [hlen1, hlen2]; omega), hlen1]

/-- Split a freshly allocated `200`-byte `ptsToUninit` into the exact `btreeLayoutUsizeSet`
    internal-node slots (`+0:8, +8:88, +96:2, +98:2, +100:4, +104:96`). -/
theorem ptsToUninit_200_split_usizeInternal (nodePtr : BitVec 64) :
    ptsToUninit nodePtr 200 =
      (ptsToUninit nodePtr 8 ∗
       ptsToUninit (nodePtr + 8#64) 88 ∗
       ptsToUninit (nodePtr + 96#64) 2 ∗
       ptsToUninit (nodePtr + 98#64) 2 ∗
       ptsToUninit (nodePtr + 100#64) 4 ∗
       ptsToUninit (nodePtr + 104#64) 96) := by
  have h1 := ptsToUninit_split nodePtr 104 96 (by decide)
  rw [h1, ptsToUninit_104_split_usizeLeaf]
  apply Entails.antisymm <;> sep_perm

/-- Ownership of a list of child subtrees whose `parent` and `parent_idx` header fields may
    hold arbitrary values (used while fixing parent pointers/indices after a split or shift). -/
@[expose] def RustBTreeChildrenAnyHdrUsize (block : BitVec 64 → Nat → SepProp) :
    List (BitVec 64) → List (BTreeNode (BitVec 64) Unit) → SepProp
  | [], [] => emp
  | cp :: cps, c :: cs =>
      (∃ₛ (par : BitVec 64) (pIdx? : Option Nat),
        RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) cp par pIdx? c) ∗
      RustBTreeChildrenAnyHdrUsize block cps cs
  | _, _ => ⌜False⌝

theorem rustBTreeChildrenAnyHdrUsize_append (block : BitVec 64 → Nat → SepProp) :
    ∀ (ps1 ps2 : List (BitVec 64)) (cs1 cs2 : List (BTreeNode (BitVec 64) Unit)),
      ps1.length = cs1.length →
      RustBTreeChildrenAnyHdrUsize block (ps1 ++ ps2) (cs1 ++ cs2) =
        (RustBTreeChildrenAnyHdrUsize block ps1 cs1 ∗
         RustBTreeChildrenAnyHdrUsize block ps2 cs2)
  | [], _, [], _, _ => by simp [RustBTreeChildrenAnyHdrUsize]
  | _ :: _, _, [], _, h => by simp at h
  | [], _, _ :: _, _, h => by simp at h
  | p :: ps1, ps2, c :: cs1, cs2, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.cons_append, RustBTreeChildrenAnyHdrUsize,
        rustBTreeChildrenAnyHdrUsize_append block ps1 ps2 cs1 cs2 h]
      apply Entails.antisymm <;> sep_perm

theorem rustBTreeChildrenAt_usize_to_anyHdr (block : BitVec 64 → Nat → SepProp) (par : BitVec 64) :
    ∀ (startIdx : Nat) (ps : List (BitVec 64)) (cs : List (BTreeNode (BitVec 64) Unit)),
      ps.length = cs.length →
      RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) par startIdx ps cs ⊢
        RustBTreeChildrenAnyHdrUsize block ps cs
  | _, [], [], _ => by
      simp only [rustBTreeChildrenAt_nil, RustBTreeChildrenAnyHdrUsize]; exact Entails.rfl
  | _, _ :: _, [], h => by simp at h
  | _, [], _ :: _, h => by simp at h
  | startIdx, cp :: cps, c :: cs, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [rustBTreeChildrenAt_cons, RustBTreeChildrenAnyHdrUsize]
      refine sepConj_mono ?_ (rustBTreeChildrenAt_usize_to_anyHdr block par (startIdx + 1) cps cs h)
      refine Entails.trans ?_ (sepExists_intro (fun par' => ∃ₛ pIdx? : Option Nat,
        RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) cp par' pIdx? c) par)
      exact sepExists_intro (fun pIdx? =>
        RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) cp par pIdx? c)
        (some startIdx)

private theorem btreeNodeDataAt_usize_open_hdr (nodePtr par : BitVec 64)
    (pIdx? : Option Nat) (entries : List (BitVec 64 × Unit)) :
    BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) nodePtr par pIdx? entries ⊢
      |==> (ptsToUninit nodePtr 8 ∗ ptsToUninit (nodePtr + 96#64) 2 ∗
        ∀ₛ (par' : BitVec 64) (pIdx' : Nat),
          (ptsToU64 nodePtr .full par' ∗ ptsToU16 (nodePtr + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
            BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              nodePtr par' (some pIdx') entries) := by
  rw [btreeNodeDataAt_usize_eq]
  refine pure_sepConj_elim_left fun hwf => ?_
  have hpar : ptsToU64 nodePtr .full par ⊢ |==> ptsToUninit nodePtr 8 :=
    AtomSep.ptsToU64_to_uninit nodePtr par
  cases pIdx? with
  | none =>
      dsimp only
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 nodePtr .full par ∗ ptsToUninit (nodePtr + 96#64) 2) ∗
        (ptsToU16 (nodePtr + 98#64) .full (BitVec.ofNat 16 entries.length) ∗
         ptsToUninit (nodePtr + 100#64) 4 ∗
         ptsTo (nodePtr + 8#64) .full (usizeListBytes (entries.map Prod.fst)) ∗
         ptsToUninit (nodePtr + BitVec.ofNat 64 (8 + 8 * entries.length))
           (8 * (BTREE_CAPACITY - entries.length)))) ?_
      refine Entails.trans (sepConj_mono (Entails.trans (sepConj_mono hpar (bupd_intro _)) (bupd_sepConj _ _))
        (bupd_intro _)) ?_
      refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToUninit nodePtr 8 ∗ ptsToUninit (nodePtr + 96#64) 2 ∗ _) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
      refine sepForall_intro fun par' => sepForall_intro fun pIdx' => sepImp_intro ?_
      rw [btreeNodeDataAt_usize_eq]
      dsimp only
      refine pure_sepConj_intro_left hwf ?_
      sep_perm
  | some idx =>
      dsimp only
      have hpi : ptsToU16 (nodePtr + 96#64) .full (BitVec.ofNat 16 idx) ⊢ |==> ptsToUninit (nodePtr + 96#64) 2 := by
        have h := ptsTo_uninit_of_full (nodePtr + 96#64) (Arm64.leBytes16 (BitVec.ofNat 16 idx))
        simpa [ptsToU16] using h
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 nodePtr .full par ∗ ptsToU16 (nodePtr + 96#64) .full (BitVec.ofNat 16 idx)) ∗
        (ptsToU16 (nodePtr + 98#64) .full (BitVec.ofNat 16 entries.length) ∗
         ptsToUninit (nodePtr + 100#64) 4 ∗
         ptsTo (nodePtr + 8#64) .full (usizeListBytes (entries.map Prod.fst)) ∗
         ptsToUninit (nodePtr + BitVec.ofNat 64 (8 + 8 * entries.length))
           (8 * (BTREE_CAPACITY - entries.length)))) ?_
      refine Entails.trans (sepConj_mono (Entails.trans (sepConj_mono hpar hpi) (bupd_sepConj _ _))
        (bupd_intro _)) ?_
      refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToUninit nodePtr 8 ∗ ptsToUninit (nodePtr + 96#64) 2 ∗ _) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
      refine sepForall_intro fun par' => sepForall_intro fun pIdx' => sepImp_intro ?_
      rw [btreeNodeDataAt_usize_eq]
      dsimp only
      refine pure_sepConj_intro_left hwf ?_
      sep_perm

/-- Open `parent` (`+0x00`) and `parent_idx` (`+0x60`) of any `usize` B-tree node (leaf or
    internal) as `ptsToUninit`, returning a closing wand for arbitrary `(par', some pIdx')`. -/
theorem rustBTreeNodeAt_usize_open_hdr (block : BitVec 64 → Nat → SepProp)
    (nodePtr par : BitVec 64) (pIdx? : Option Nat) (t : BTreeNode (BitVec 64) Unit) :
    RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) nodePtr par pIdx? t ⊢
      |==> (ptsToUninit nodePtr 8 ∗ ptsToUninit (nodePtr + 96#64) 2 ∗
        ∀ₛ (par' : BitVec 64) (pIdx' : Nat),
          (ptsToU64 nodePtr .full par' ∗ ptsToU16 (nodePtr + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
            RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              nodePtr par' (some pIdx') t) := by
  cases t with
  | leaf entries =>
      rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_usize_eq]
      refine Entails.trans (sepConj_mono (bupd_intro _)
        (btreeNodeDataAt_usize_open_hdr nodePtr par pIdx? entries)) ?_
      refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToUninit nodePtr 8 ∗ ptsToUninit (nodePtr + 96#64) 2 ∗ _) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
      refine sepForall_intro fun par' => sepForall_intro fun pIdx' => sepImp_intro ?_
      rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_usize_eq]
      refine Entails.trans (by sep_perm : _ ⊢ block nodePtr 104 ∗
        ((∀ₛ (par' : BitVec 64) (pIdx' : Nat),
          (ptsToU64 nodePtr .full par' ∗ ptsToU16 (nodePtr + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
            BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              nodePtr par' (some pIdx') entries) ∗
          (ptsToU64 nodePtr .full par' ∗ ptsToU16 (nodePtr + 96#64) .full (BitVec.ofNat 16 pIdx')))) ?_
      refine sepConj_mono_right _ ?_
      exact Entails.trans (sepConj_mono_left _
        (Entails.trans (sepForall_elim _ par') (sepForall_elim _ pIdx'))) (sepImp_mp _ _)
  | internal entries children =>
      rw [rustBTreeNodeAt_internal_eq]
      refine sepExists_elim fun childPtrs => ?_
      rw [rustBTreeInternalAt_usize_eq]
      refine pure_sepConj_elim_left fun hwf => ?_
      refine Entails.trans (by sep_perm : _ ⊢
        BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) nodePtr par pIdx? entries ∗
        (block nodePtr 200 ∗
         ptsTo (nodePtr + 104#64) .full (usizeListBytes childPtrs) ∗
         ptsToUninit (nodePtr + BitVec.ofNat 64 (104 + 8 * childPtrs.length))
           (8 * (BTREE_MAX_EDGES - childPtrs.length)) ∗
         RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
           nodePtr 0 childPtrs children)) ?_
      refine Entails.trans (sepConj_mono (btreeNodeDataAt_usize_open_hdr nodePtr par pIdx? entries)
        (bupd_intro _)) ?_
      refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToUninit nodePtr 8 ∗ ptsToUninit (nodePtr + 96#64) 2 ∗ _) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
      refine sepForall_intro fun par' => sepForall_intro fun pIdx' => sepImp_intro ?_
      rw [rustBTreeNodeAt_internal_eq]
      refine Entails.trans ?_ (sepExists_intro
        (fun cps => RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          nodePtr par' (some pIdx') entries cps children) childPtrs)
      rw [rustBTreeInternalAt_usize_eq]
      refine pure_sepConj_intro_left hwf ?_
      refine Entails.trans (by sep_perm : _ ⊢
        block nodePtr 200 ∗
        ((∀ₛ (par' : BitVec 64) (pIdx' : Nat),
          (ptsToU64 nodePtr .full par' ∗ ptsToU16 (nodePtr + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
            BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              nodePtr par' (some pIdx') entries) ∗
          (ptsToU64 nodePtr .full par' ∗ ptsToU16 (nodePtr + 96#64) .full (BitVec.ofNat 16 pIdx'))) ∗
        ptsTo (nodePtr + 104#64) .full (usizeListBytes childPtrs) ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (104 + 8 * childPtrs.length))
          (8 * (BTREE_MAX_EDGES - childPtrs.length)) ∗
        RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          nodePtr 0 childPtrs children) ?_
      refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
      exact Entails.trans (sepConj_mono_left _
        (Entails.trans (sepForall_elim _ par') (sepForall_elim _ pIdx'))) (sepImp_mp _ _)

/-- Focus `parent` (`+0x00`) and `parent_idx` (`+0x60`) of any `usize` B-tree node read-only,
    returning a closing wand restoring the exact node ownership. -/
theorem rustBTreeNodeAt_usize_focus_hdr (block : BitVec 64 → Nat → SepProp)
    (nodePtr par : BitVec 64) (pIdx? : Option Nat) (t : BTreeNode (BitVec 64) Unit) :
    RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) nodePtr par pIdx? t ⊢
      (ptsToU64 nodePtr .full par ∗
       (match pIdx? with
        | none => ptsToUninit (nodePtr + 96#64) 2
        | some idx => ptsToU16 (nodePtr + 96#64) .full (BitVec.ofNat 16 idx)) ∗
       ((ptsToU64 nodePtr .full par ∗
         (match pIdx? with
          | none => ptsToUninit (nodePtr + 96#64) 2
          | some idx => ptsToU16 (nodePtr + 96#64) .full (BitVec.ofNat 16 idx))) -∗
          RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            nodePtr par pIdx? t)) := by
  cases t with
  | leaf entries =>
      rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_usize_eq, btreeNodeDataAt_usize_eq]
      cases pIdx? with
      | none =>
          dsimp only
          refine Entails.trans (by sep_perm : _ ⊢
            ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧ nodePtr.toNat + 104 ≤ 2 ^ 64 ∧
              entries.length ≤ BTREE_CAPACITY⌝ ∗
            (ptsToU64 nodePtr .full par ∗ ptsToUninit (nodePtr + 96#64) 2 ∗
             (block nodePtr 104 ∗
              ptsToU16 (nodePtr + 98#64) .full (BitVec.ofNat 16 entries.length) ∗
              ptsToUninit (nodePtr + 100#64) 4 ∗
              ptsTo (nodePtr + 8#64) .full (usizeListBytes (entries.map Prod.fst)) ∗
              ptsToUninit (nodePtr + BitVec.ofNat 64 (8 + 8 * entries.length))
                (8 * (BTREE_CAPACITY - entries.length))))) ?_
          refine pure_sepConj_elim_left fun hwf => ?_
          refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
          refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hwf Entails.rfl))
          sep_perm
      | some idx =>
          dsimp only
          refine Entails.trans (by sep_perm : _ ⊢
            ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧ nodePtr.toNat + 104 ≤ 2 ^ 64 ∧
              entries.length ≤ BTREE_CAPACITY⌝ ∗
            (ptsToU64 nodePtr .full par ∗ ptsToU16 (nodePtr + 96#64) .full (BitVec.ofNat 16 idx) ∗
             (block nodePtr 104 ∗
              ptsToU16 (nodePtr + 98#64) .full (BitVec.ofNat 16 entries.length) ∗
              ptsToUninit (nodePtr + 100#64) 4 ∗
              ptsTo (nodePtr + 8#64) .full (usizeListBytes (entries.map Prod.fst)) ∗
              ptsToUninit (nodePtr + BitVec.ofNat 64 (8 + 8 * entries.length))
                (8 * (BTREE_CAPACITY - entries.length))))) ?_
          refine pure_sepConj_elim_left fun hwf => ?_
          refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
          refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hwf Entails.rfl))
          sep_perm
  | internal entries children =>
      rw [rustBTreeNodeAt_internal_eq]
      refine sepExists_elim fun childPtrs => ?_
      rw [rustBTreeInternalAt_usize_eq, btreeNodeDataAt_usize_eq]
      cases pIdx? with
      | none =>
          dsimp only
          refine Entails.trans (by sep_perm : _ ⊢
            ⌜childPtrs.length = children.length ∧ children.length = entries.length + 1 ∧
              nodePtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
            ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧ nodePtr.toNat + 104 ≤ 2 ^ 64 ∧
              entries.length ≤ BTREE_CAPACITY⌝ ∗
            (ptsToU64 nodePtr .full par ∗ ptsToUninit (nodePtr + 96#64) 2 ∗
             (block nodePtr 200 ∗
              ptsToU16 (nodePtr + 98#64) .full (BitVec.ofNat 16 entries.length) ∗
              ptsToUninit (nodePtr + 100#64) 4 ∗
              ptsTo (nodePtr + 8#64) .full (usizeListBytes (entries.map Prod.fst)) ∗
              ptsToUninit (nodePtr + BitVec.ofNat 64 (8 + 8 * entries.length))
                (8 * (BTREE_CAPACITY - entries.length)) ∗
              ptsTo (nodePtr + 104#64) .full (usizeListBytes childPtrs) ∗
              ptsToUninit (nodePtr + BitVec.ofNat 64 (104 + 8 * childPtrs.length))
                (8 * (BTREE_MAX_EDGES - childPtrs.length)) ∗
              RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                nodePtr 0 childPtrs children))) ?_
          refine pure_sepConj_elim_left fun hwf1 => pure_sepConj_elim_left fun hwf2 => ?_
          refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
          refine Entails.trans ?_ (sepExists_intro
            (fun cps => RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              nodePtr par none entries cps children) childPtrs)
          rw [rustBTreeInternalAt_usize_eq, btreeNodeDataAt_usize_eq]
          dsimp only
          refine pure_sepConj_intro_left hwf1 ?_
          refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hwf2 Entails.rfl)))
          sep_perm
      | some idx =>
          dsimp only
          refine Entails.trans (by sep_perm : _ ⊢
            ⌜childPtrs.length = children.length ∧ children.length = entries.length + 1 ∧
              nodePtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
            ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧ nodePtr.toNat + 104 ≤ 2 ^ 64 ∧
              entries.length ≤ BTREE_CAPACITY⌝ ∗
            (ptsToU64 nodePtr .full par ∗ ptsToU16 (nodePtr + 96#64) .full (BitVec.ofNat 16 idx) ∗
             (block nodePtr 200 ∗
              ptsToU16 (nodePtr + 98#64) .full (BitVec.ofNat 16 entries.length) ∗
              ptsToUninit (nodePtr + 100#64) 4 ∗
              ptsTo (nodePtr + 8#64) .full (usizeListBytes (entries.map Prod.fst)) ∗
              ptsToUninit (nodePtr + BitVec.ofNat 64 (8 + 8 * entries.length))
                (8 * (BTREE_CAPACITY - entries.length)) ∗
              ptsTo (nodePtr + 104#64) .full (usizeListBytes childPtrs) ∗
              ptsToUninit (nodePtr + BitVec.ofNat 64 (104 + 8 * childPtrs.length))
                (8 * (BTREE_MAX_EDGES - childPtrs.length)) ∗
              RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                nodePtr 0 childPtrs children))) ?_
          refine pure_sepConj_elim_left fun hwf1 => pure_sepConj_elim_left fun hwf2 => ?_
          refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
          refine Entails.trans ?_ (sepExists_intro
            (fun cps => RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              nodePtr par (some idx) entries cps children) childPtrs)
          rw [rustBTreeInternalAt_usize_eq, btreeNodeDataAt_usize_eq]
          dsimp only
          refine pure_sepConj_intro_left hwf1 ?_
          refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hwf2 Entails.rfl)))
          sep_perm

/-- Open/close equality for `RustBTreeZipFrameAt` on `btreeLayoutUsizeSet` (`200` B, edges at `+104`). -/
theorem rustBTreeZipFrameAt_usize_eq (block : BitVec 64 → Nat → SepProp)
    (parentPtr : BitVec 64) (parentIdx? : Option Nat) (holePtr : BitVec 64)
    (f : BTreeZipPtrFrame (BitVec 64) Unit) :
    RustBTreeZipFrameAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      parentPtr parentIdx? holePtr f =
    (⌜f.leftChildPtrs.length = f.leftChildren.length ∧
      f.leftChildren.length = f.leftEntries.length ∧
      f.rightChildPtrs.length = f.rightChildren.length ∧
      f.rightChildren.length = f.rightEntries.length ∧
      f.nodePtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
     block f.nodePtr 200 ∗
     BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       f.nodePtr parentPtr parentIdx? (f.leftEntries ++ f.rightEntries) ∗
     ptsTo (f.nodePtr + 104#64) .full (usizeListBytes (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs)) ∗
     ptsToUninit
       (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs).length))
       (8 * (BTREE_MAX_EDGES - (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs).length)) ∗
     RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
     RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       f.nodePtr (f.holeIdx + 1) f.rightChildPtrs f.rightChildren) := by
  by_cases hcap : (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs).length ≤ BTREE_MAX_EDGES
  · unfold RustBTreeZipFrameAt
    have hpad : btreeLayoutUsizeSet.internalPadOwn f.nodePtr = emp := by
      simp [BTreeNodeLayout.internalPadOwn, btreeLayoutUsizeSet]
    rw [hpad, rustElemsAt_edges_eq_ptsTo _ _ (by simp [BTREE_MAX_EDGES, BTREE_B] at hcap ⊢; omega)]
    simp only [btreeLayoutUsizeSet, emp_sepConj]
  · apply Entails.antisymm
    · unfold RustBTreeZipFrameAt
      refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, _⟩ => ?_
      unfold BTreeNodeDataAt
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜f.nodePtr ≠ 0#64 ∧ f.nodePtr.toNat % btreeLayoutUsizeSet.nodeAlign = 0 ∧
          f.nodePtr.toNat + btreeLayoutUsizeSet.leafBytes ≤ 2 ^ 64 ∧
          (f.leftEntries ++ f.rightEntries).length ≤ BTREE_CAPACITY⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun hdata => ?_
      exfalso; simp [BTREE_CAPACITY, BTREE_MAX_EDGES, BTREE_B] at hcap hdata; omega
    · refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, _⟩ => ?_
      unfold BTreeNodeDataAt
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜f.nodePtr ≠ 0#64 ∧ f.nodePtr.toNat % btreeLayoutUsizeSet.nodeAlign = 0 ∧
          f.nodePtr.toNat + btreeLayoutUsizeSet.leafBytes ≤ 2 ^ 64 ∧
          (f.leftEntries ++ f.rightEntries).length ≤ BTREE_CAPACITY⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun hdata => ?_
      exfalso; simp [BTREE_CAPACITY, BTREE_MAX_EDGES, BTREE_B] at hcap hdata; omega

/-! ### V2 `CallSpec` Wrappers for `memmove` & `memcpy` -/

/-- V2 `CallSpec` for right-shifting `memmove(base + shift, base, srcBs.length)` into `shift`
    trailing uninitialized bytes (matching `ccId = 3`: 3 GPR args, 0 returns). -/
@[expose] def btreeMemmoveShiftRightCallSpec (base : BitVec 64)
    (srcBs : List (BitVec 8)) (shift : Nat) : CallSpec :=
  CallSpec.fn3_void 0
    (pre := fun x0 x1 x2 =>
      ⌜x0 = base + BitVec.ofNat 64 shift ∧
        x1 = base ∧
        x2.toNat = srcBs.length ∧
        srcBs.length < 2 ^ 63 ∧
        base.toNat + (srcBs.length + shift) ≤ 2 ^ 64⌝ ∗
      ptsTo base .full srcBs ∗
      ptsToUninit (base + BitVec.ofNat 64 srcBs.length) shift)
    (post := fun _ _ _ =>
      ∃ₛ stale : List (BitVec 8),
        ⌜stale.length = shift⌝ ∗
        ptsTo base .full stale ∗
        ptsTo (base + BitVec.ofNat 64 shift) .full srcBs)

theorem BTreeMemOps.memmove_shift_right_fnSpecAt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMemOps onExit pl)
    (base : BitVec 64) (srcBs : List (BitVec 8)) (shift : Nat) :
    ops.Ctx ⊢ FnSpecAt onExit (pl.symAddr ops.memmoveSym)
      (btreeMemmoveShiftRightCallSpec base srcBs shift) := by
  refine fnSpecAt_of_abiCallOk (AbiCallOk.conseq
    (spec := btreeMemmoveShiftRightSpec base srcBs shift) (Nat.le_refl _)
    (fun _ => Entails.rfl)
    (fun _ _ => by dsimp only [btreeMemmoveShiftRightSpec, btreeMemmoveShiftRightCallSpec, CallSpec.toAbiSpec, CallSpec.fn3_void]; exact sepConj_elim_right _ _)
    (ops.memmove_shift_right_ok base srcBs shift))

/-- V2 `CallSpec` for `memcpy(dst, src, srcBs.length)` into `ptsToUninit dst srcBs.length`
    (matching `ccId = 3`: 3 GPR args, 0 returns). -/
@[expose] def btreeMemcpyUninitCallSpec (srcBs : List (BitVec 8)) : CallSpec :=
  CallSpec.fn3_void 0
    (pre := fun x0 x1 x2 =>
      ⌜srcBs.length = x2.toNat ∧
        x0.toNat + x2.toNat ≤ 2 ^ 64 ∧
        x1.toNat + x2.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit x0 x2.toNat ∗
      ptsTo x1 .full srcBs)
    (post := fun x0 x1 _ =>
      ptsTo x0 .full srcBs ∗
      ptsTo x1 .full srcBs)

theorem BTreeMemOps.memcpy_uninit_fnSpecAt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMemOps onExit pl) (srcBs : List (BitVec 8)) :
    ops.Ctx ⊢ FnSpecAt onExit (pl.symAddr ops.memcpySym)
      (btreeMemcpyUninitCallSpec srcBs) := by
  refine fnSpecAt_of_abiCallOk (AbiCallOk.conseq
    (spec := memcpyUninitSpec .full srcBs) (Nat.le_refl _)
    (fun _ => Entails.rfl)
    (fun rb rb' => by
      dsimp only [memcpyUninitSpec, btreeMemcpyUninitCallSpec, CallSpec.toAbiSpec, CallSpec.fn3_void,
        CallSig.c, CallSig.readArgs, CallSpec.a64, CallSpec.listGetD, RegLoc.gprs, RegLoc.read,
        AbiVal.as64, List.map]
      exact Entails.trans (by sep_perm : _ ⊢ ⌜rb'.x0 = rb.x0⌝ ∗ (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 .full srcBs))
        (sepConj_elim_right _ _))
    (ops.memcpy_uninit_ok .full srcBs))

/-- Repack a `usize` array after inserting `v` at index `idx ≤ xs.length` (assuming `8 * (xs.length + 1) ≤ 2^64`). -/
theorem ptsTo_usizeListBytes_insert_at (p : BitVec 64) (xs : List (BitVec 64))
    (idx : Nat) (v : BitVec 64) (hidx : idx ≤ xs.length) (h264 : 8 * (xs.length + 1) ≤ 2 ^ 64) :
    (ptsTo p .full (usizeListBytes (xs.take idx)) ∗
     ptsToU64 (p + BitVec.ofNat 64 (8 * idx)) .full v ∗
     ptsTo (p + BitVec.ofNat 64 (8 * (idx + 1))) .full (usizeListBytes (xs.drop idx))) ⊢
      ptsTo p .full (usizeListBytes (xs.take idx ++ v :: xs.drop idx)) := by
  have hlen1 : (usizeListBytes (xs.take idx)).length = 8 * idx := by
    rw [usizeListBytes_length, List.length_take_of_le hidx]
  have hlen2 : (Arm64.leBytes64 v).length = 8 := by simp [Arm64.leBytes64]
  have hlen3 : (usizeListBytes (xs.drop idx)).length = 8 * (xs.length - idx) := by
    rw [usizeListBytes_length, List.length_drop]
  rw [usizeListBytes_append, usizeListBytes_cons]
  rw [ptsTo_append (addr := p) (dq := .full) (by rw [hlen1, List.length_append, hlen2, hlen3]; omega)]
  rw [hlen1]
  rw [ptsTo_append (addr := p + BitVec.ofNat 64 (8 * idx)) (dq := .full) (by rw [hlen2, hlen3]; omega)]
  rw [hlen2, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hadd : 8 * idx + 8 = 8 * (idx + 1) := by omega
  rw [hadd]
  exact Entails.rfl

/-- Convert an arbitrary `8`-byte `ptsTo` slice into `ptsToUninit addr 8` via `bupd`. -/
theorem ptsTo_stale8_to_uninit (p : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 8) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p 8 := by
  have h := ptsTo_uninit_of_full p bs
  rwa [hlen] at h

end BTreeInsertUsizeAux

end VerifiedLibraries.RustStd.Collections

end
