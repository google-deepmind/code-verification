/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeSetDefs
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.Pure.Bytes

/-!
# Pure & Spatial Helpers for `BTreeMap<u16, SetValZST>::insert` (`BTreeInsertU16Leaf`)

V5-free pure and separation-logic building blocks imported by `BTreeInsertU16`:
1. **Allocation reachability & insert budget**: `BTreeAllocReach`, `BTreeCanAllocInternals`,
   `BTreeInsertU16Budget` with turnkey uniform, node-count, and byte-budget constructors.
2. **Transparent uniform height**: `BTreeNodeUniformHeight`, `BTreeRootUniformHeight`,
   `BTreeZipFrameUniformHeight`, `BTreeZipperUniformHeight`, bridging to `BTreeHeightWf` and
   deriving `height ≤ size`.
3. **Rust `split_point` algebra**: `rustSplitMid`, leaf/internal overfull split-and-insert
   theorems preserving `toList`, `size`, `BTreeLenWf`, `BTreeNodeUniformHeight`, and `BTreeSorted`.
4. **Spatial slice & reparenting bridges**: flat `u16ListBytes` / `usizeListBytes` element access
   and right-shift helpers, `RustBTreeChildrenAnyHdr`, and `rustBTreeNodeAt_reparent`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Collections

open Arm64 AtomSep AtomSep.Pure
open VerifiedLibraries.RustStd.Pure.BTree

/-! ## 1. Allocation Reachability & Insert Budget -/

/-- Reflexive-transitive closure of single-node B-tree allocations, threading pool state across
    allocating `0` or more nodes during `BTreeMap::insert`. -/
inductive BTreeAllocReach {B : Type} (allocStep : B → Nat → B → Prop) : B → B → Prop where
  | refl (b : B) : BTreeAllocReach allocStep b b
  | step {b b' b'' : B} {sz : Nat} :
      allocStep b sz b' → BTreeAllocReach allocStep b' b'' → BTreeAllocReach allocStep b b''

theorem BTreeAllocReach.single {B : Type} {step : B → Nat → B → Prop} {b b' : B} {sz : Nat}
    (h : step b sz b') : BTreeAllocReach step b b' :=
  .step h (.refl b')

theorem BTreeAllocReach.trans {B : Type} {step : B → Nat → B → Prop} {b1 b2 b3 : B}
    (h12 : BTreeAllocReach step b1 b2) (h23 : BTreeAllocReach step b2 b3) :
    BTreeAllocReach step b1 b3 := by
  induction h12 with
  | refl => exact h23
  | step hs _ ih => exact .step hs (ih h23)

/-- Feasibility of allocating up to `n` internal nodes (`136` B each) along any `allocStep` path
    starting from pool state `b`. -/
@[expose] def BTreeCanAllocInternals {B : Type}
    (canAlloc : B → Nat → Prop) (allocStep : B → Nat → B → Prop) : Nat → B → Prop
  | 0, _ => True
  | n + 1, b =>
      canAlloc b 136 ∧ ∀ b', allocStep b 136 b' → BTreeCanAllocInternals canAlloc allocStep n b'

theorem btreeCanAllocInternals_of_uniform {B : Type}
    {canAlloc : B → Nat → Prop} {allocStep : B → Nat → B → Prop}
    (hunif : ∀ b, canAlloc b 136) :
    ∀ (n : Nat) (b : B), BTreeCanAllocInternals canAlloc allocStep n b
  | 0, _ => trivial
  | n + 1, b => ⟨hunif b, fun b' _ => btreeCanAllocInternals_of_uniform hunif n b'⟩

theorem btreeCanAllocInternals_of_count {B : Type}
    {canAlloc : B → Nat → Prop} {allocStep : B → Nat → B → Prop}
    (P : Nat → B → Prop)
    (hstep : ∀ n b, 0 < n → P n b →
      canAlloc b 136 ∧ ∀ b', allocStep b 136 b' → P (n - 1) b') :
    ∀ (n : Nat) (b : B), P n b → BTreeCanAllocInternals canAlloc allocStep n b
  | 0, _, _ => trivial
  | n + 1, b, hp =>
      let ⟨hcan, hnext⟩ := hstep (n + 1) b (Nat.succ_pos n) hp
      ⟨hcan, fun b' hs => btreeCanAllocInternals_of_count P hstep n b' (by simpa using hnext b' hs)⟩

/-- Allocation budget for `BTreeMap<u16, SetValZST>::insert`:
    - When `root = .empty`: permits `1` leaf allocation (`40` B).
    - When `root = .root h _`: permits `1` leaf allocation (`40` B) followed by up to `h + 1`
      internal-node allocations (`136` B each: `h` internal splits plus `1` root split). -/
@[expose] def BTreeInsertU16Budget {B : Type}
    (canAlloc : B → Nat → Prop) (allocStep : B → Nat → B → Prop)
    (b0 : B) : BTreeRoot (BitVec 16) Unit → Prop
  | .empty => canAlloc b0 40
  | .root h _ =>
      canAlloc b0 40 ∧
      ∀ b1, allocStep b0 40 b1 → BTreeCanAllocInternals canAlloc allocStep (h + 1) b1

/-- Turnkey budget constructor when `canAlloc` holds uniformly for `{40, 136}`. -/
theorem BTreeInsertU16Budget.of_uniform {B : Type}
    {canAlloc : B → Nat → Prop} {allocStep : B → Nat → B → Prop}
    (hunif : ∀ b sz, (sz = 40 ∨ sz = 136) → canAlloc b sz)
    (b0 : B) (root : BTreeRoot (BitVec 16) Unit) :
    BTreeInsertU16Budget canAlloc allocStep b0 root := by
  cases root with
  | empty => exact hunif b0 40 (Or.inl rfl)
  | root h _ =>
      exact ⟨hunif b0 40 (Or.inl rfl), fun b1 _ =>
        btreeCanAllocInternals_of_uniform (fun b => hunif b 136 (Or.inr rfl)) (h + 1) b1⟩

/-- Maximum number of nodes allocated by `BTreeMap<u16, SetValZST>::insert` on `root`. -/
@[expose] def btreeInsertMaxNodes {K V : Type} : BTreeRoot K V → Nat
  | .empty => 1
  | .root h _ => h + 2

/-- Turnkey budget constructor from a remaining node-count invariant `P n b`. -/
theorem BTreeInsertU16Budget.of_count {B : Type}
    {canAlloc : B → Nat → Prop} {allocStep : B → Nat → B → Prop}
    (P : Nat → B → Prop)
    (hstep : ∀ n b sz, 0 < n → P n b → (sz = 40 ∨ sz = 136) →
      canAlloc b sz ∧ ∀ b', allocStep b sz b' → P (n - 1) b')
    {b0 : B} {root : BTreeRoot (BitVec 16) Unit}
    (h0 : P (btreeInsertMaxNodes root) b0) :
    BTreeInsertU16Budget canAlloc allocStep b0 root := by
  cases root with
  | empty =>
      exact (hstep 1 b0 40 (by omega) h0 (Or.inl rfl)).1
  | root h _ =>
      have ⟨hcan40, hnext40⟩ := hstep (h + 2) b0 40 (by omega) h0 (Or.inl rfl)
      refine ⟨hcan40, fun b1 hs => ?_⟩
      exact btreeCanAllocInternals_of_count P
        (fun n b hn hp => hstep n b 136 hn hp (Or.inr rfl))
        (h + 1) b1 (by simpa using hnext40 b1 hs)

/-! ## 2. Pure Height, Size, Descent, & Zipper Helpers -/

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
      | cons c0 cs' =>
          have hc0Mem : c0 ∈ c0 :: cs' := List.mem_cons_self
          have ih := btreeHeightWf_le_size (hh c0 hc0Mem) (hchLen c0 hc0Mem)
          rw [BTreeNode.size_internal es (c0 :: cs') hcsLen]
          simp only [List.map_cons, List.sum_cons]
          omega

private theorem interleaveEntries_length_eq {K V : Type} :
    ∀ (es : List (K × V)) (cs : List (BTreeNode K V)),
      cs.length = es.length + 1 →
      (∀ c ∈ cs, c.toList.length = c.size) →
      (interleaveEntries es (cs.map BTreeNode.toList)).length = es.length + (cs.map BTreeNode.size).sum
  | [], [c], _, hch => by
      have := hch c List.mem_cons_self
      simp [interleaveEntries, this]
  | [], [], hcs, _ => by simp at hcs
  | [], _ :: _ :: _, hcs, _ => by simp at hcs
  | _ :: _, [], hcs, _ => by simp at hcs
  | _ :: es', c :: rest, hcs, hch => by
      have hc := hch c List.mem_cons_self
      have hrest := interleaveEntries_length_eq es' rest (by simp at hcs; omega)
        (fun c' hc' => hch c' (List.mem_cons_of_mem _ hc'))
      simp only [List.map_cons, interleaveEntries, List.length_append, List.length_cons,
        List.sum_cons] at hrest ⊢
      omega

theorem btreeNode_toList_length_eq_size {K V : Type} :
    ∀ {isRoot : Bool} {t : BTreeNode K V}, BTreeLenWf isRoot t → t.toList.length = t.size
  | _, .leaf es, _ => by simp [BTreeNode.toList_leaf, BTreeNode.size_leaf]
  | _, .internal es cs, hlen => by
      rw [btreeLenWf_internal_iff] at hlen
      rcases hlen with ⟨_, _, hcsLen, hchLen⟩
      rw [BTreeNode.toList_internal es cs, BTreeNode.size_internal es cs hcsLen]
      exact interleaveEntries_length_eq es cs hcsLen (fun c hc => btreeNode_toList_length_eq_size (hchLen c hc))

theorem isStrictSorted_split {K : Type} {ord : StrictOrder K} {xs ys : List K}
    (h : IsStrictSorted ord (xs ++ ys)) :
    IsStrictSorted ord xs ∧ IsStrictSorted ord ys ∧ ∀ x ∈ xs, ∀ y ∈ ys, ord.lt x y :=
  List.pairwise_append.mp h

theorem lookupList_unit_some_of_mem {K : Type} {ord : StrictOrder K} {xs : List (K × Unit)}
    (hsort : IsStrictSorted ord (xs.map Prod.fst)) {k : K} (hmem : (k, ()) ∈ xs) :
    lookupList ord xs k = some () := by
  induction xs with
  | nil => cases hmem
  | cons p rest ih =>
      rcases p with ⟨k0, ⟨⟩⟩
      simp only [IsStrictSorted, List.map_cons, List.pairwise_cons] at hsort
      rcases hsort with ⟨hall, hrest⟩
      simp only [List.mem_cons] at hmem
      rcases hmem with heq | hmem'
      · cases heq
        simp [lookupList, ord.cmp_refl]
      · have hlt : ord.lt k0 k := hall k (List.mem_map_of_mem (f := Prod.fst) hmem')
        have hgt : ord.cmp k k0 = .gt := (ord.gt_iff_lt k k0).mpr hlt
        simp [lookupList, hgt, ih hrest hmem']

theorem insertListSorted_unit_of_some {K : Type} {ord : StrictOrder K} {xs : List (K × Unit)}
    (hsort : IsStrictSorted ord (xs.map Prod.fst)) {k : K}
    (hsome : lookupList ord xs k = some ()) :
    insertListSorted ord xs k () = xs := by
  have hmap := insertListSorted_map_fst_of_some ord hsort () hsome
  have hlen : (insertListSorted ord xs k ()).length = xs.length := by
    have := congrArg List.length hmap; simpa using this
  apply List.ext_getElem hlen
  intro i h1 h2
  have hfst : ((insertListSorted ord xs k ())[i]'h1).1 = (xs[i]'h2).1 := by
    have := congrArg (fun l => l[i]?) hmap
    simpa [List.getElem?_eq_getElem, h1, h2] using this
  cases hL : (insertListSorted ord xs k ())[i]'h1 with
  | mk k1 u1 =>
      cases hR : xs[i]'h2 with
      | mk k2 u2 =>
          cases u1; cases u2
          simp only [hL, hR] at hfst
          subst hfst; rfl

private theorem mem_interleaveEntries_of_mem_entries {K V : Type} :
    ∀ (es : List (K × V)) (cs : List (List (K × V))) (e : K × V),
      cs.length = es.length + 1 → e ∈ es → e ∈ interleaveEntries es cs
  | [], _, _, _, hm => by cases hm
  | _ :: _, [], _, hcs, _ => by simp at hcs
  | e0 :: es', c :: rest, e, hcs, hm => by
      simp only [List.mem_cons] at hm
      simp only [interleaveEntries, List.mem_append, List.mem_cons]
      rcases hm with rfl | hm'
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (mem_interleaveEntries_of_mem_entries es' rest e (by simp at hcs; omega) hm'))

/-- If `searchLinear` finds `key` in `cur.entries`, then `key` is present in `(z.plug cur).toList`. -/
theorem descent_found_lookup_some {K : Type} {ord : StrictOrder K}
    {z : BTreeZipper K Unit} {cur : BTreeNode K Unit} {key : K}
    (hLenZ : BTreeZipper.LenWf z)
    (hCurLen : if z.isEmpty then BTreeLenWf true cur else BTreeLenWf false cur)
    (hSort : BTreeSorted ord (z.plug cur))
    (hFound : (searchLinear ord (cur.entries.map Prod.fst) key).2 = true) :
    lookupList ord (z.plug cur).toList key = some () := by
  have hfrm := BTreeZipper.frame_lengths_of_lenWf hLenZ
  have hPlug := BTreeZipper.toList_plug z cur (fun f hf => (hfrm f hf).1)
  have hsr := searchLinear_found ord (cur.entries.map Prod.fst) key hFound
  have hmemKey : key ∈ cur.entries.map Prod.fst := List.mem_of_getElem? hsr
  have hmemCur : (key, ()) ∈ cur.entries := by
    rcases List.mem_map.mp hmemKey with ⟨⟨k0, ⟨⟩⟩, hmem, hfst⟩
    dsimp only at hfst; subst hfst; exact hmem
  have hmemList : (key, ()) ∈ cur.toList := by
    cases cur with
    | leaf es => simpa [BTreeNode.toList_leaf, BTreeNode.entries] using hmemCur
    | internal es cs =>
        have hlenC : BTreeLenWf (if z.isEmpty then true else false) (.internal es cs) := by
          split at hCurLen <;> simp_all
        rw [btreeLenWf_internal_iff] at hlenC
        rw [BTreeNode.toList_internal es cs]
        exact mem_interleaveEntries_of_mem_entries es (cs.map BTreeNode.toList) (key, ())
          (by simp [hlenC.2.2.1]) hmemCur
  have hmemPlug : (key, ()) ∈ (z.plug cur).toList := by
    rw [hPlug]
    exact List.mem_append_left _ (List.mem_append_right _ hmemList)
  exact lookupList_unit_some_of_mem hSort hmemPlug

/-- When `searchLinear` reaches a leaf without finding `key`, `lookupList` is `none` and
    `insertListSorted` inserts `(key, ())` at `idx` inside the leaf's entries. -/
theorem descent_leaf_not_found_insert {K : Type} {ord : StrictOrder K}
    {z : BTreeZipper K Unit} {es : List (K × Unit)} {key : K}
    (hLenZ : BTreeZipper.LenWf z)
    (hSort : BTreeSorted ord (z.plug (.leaf es)))
    (hLeftLt : ∀ p ∈ z.leftToList, ord.lt p.1 key)
    (hRightGt : ∀ p ∈ z.rightToList, ord.lt key p.1)
    (hNotFound : (searchLinear ord (es.map Prod.fst) key).2 = false) :
    let idx := (searchLinear ord (es.map Prod.fst) key).1
    idx ≤ es.length ∧
    lookupList ord (z.plug (.leaf es)).toList key = none ∧
    insertListSorted ord (z.plug (.leaf es)).toList key () =
      z.leftToList ++ (es.take idx ++ (key, ()) :: es.drop idx) ++ z.rightToList := by
  dsimp only
  let idx := (searchLinear ord (es.map Prod.fst) key).1
  have hfrm := BTreeZipper.frame_lengths_of_lenWf hLenZ
  have hPlug := BTreeZipper.toList_plug z (.leaf es) (fun f hf => (hfrm f hf).1)
  have hidxLe : idx ≤ es.length := by
    simpa [idx] using searchLinear_le_length ord (es.map Prod.fst) key
  have hPreLt : ∀ p ∈ es.take idx, ord.lt p.1 key := by
    intro p hp
    rcases List.mem_iff_getElem.mp hp with ⟨i, hi, rfl⟩
    have hiIdx : i < idx := by simp [List.length_take] at hi; omega
    have hiEs : i < es.length := by omega
    have hlt := searchLinear_prefix_lt ord (es.map Prod.fst) key hiIdx
    simpa [List.getElem_take] using hlt
  have hSufGt : ∀ p ∈ es.drop idx, ord.lt key p.1 := by
    cases hdrop : es.drop idx with
    | nil => intro _ hm; cases hm
    | cons hd tl =>
        have hidxLt : idx < es.length := by
          have hlenD : (es.drop idx).length = (hd :: tl).length := congrArg List.length hdrop
          simp at hlenD; omega
        have hhdEq : es[idx]'hidxLt = hd := by
          have h1 := List.drop_eq_getElem_cons hidxLt
          rw [hdrop] at h1
          exact (List.cons.inj h1).1.symm
        have hhdGt : ord.lt key hd.1 := by
          have h1 := searchLinear_not_found_next_gt ord (es.map Prod.fst) key hNotFound (by simpa [idx] using hidxLt)
          simpa [idx, hhdEq] using h1
        have hLeafSort : IsStrictSorted ord (es.map Prod.fst) := by
          rw [BTreeSorted, hPlug, BTreeNode.toList_leaf] at hSort
          simp only [List.map_append] at hSort
          exact (isStrictSorted_split (isStrictSorted_split hSort).1).2.1
        have hDropSort : IsStrictSorted ord ((es.drop idx).map Prod.fst) := by
          have hsp : es.map Prod.fst = (es.take idx).map Prod.fst ++ (es.drop idx).map Prod.fst := by
            rw [← List.map_append, List.take_append_drop]
          rw [hsp] at hLeafSort
          exact (isStrictSorted_split hLeafSort).2.1
        rw [hdrop] at hDropSort
        simp only [IsStrictSorted, List.map_cons, List.pairwise_cons] at hDropSort
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact hhdGt
        · exact ord.lt_trans hhdGt (hDropSort.1 p.1 (List.mem_map_of_mem (f := Prod.fst) hp'))
  have hPlugSplit : (z.plug (.leaf es)).toList =
      (z.leftToList ++ es.take idx) ++ (es.drop idx ++ z.rightToList) := by
    conv => lhs; rw [hPlug, BTreeNode.toList_leaf, ← List.take_append_drop idx es]
    simp only [List.append_assoc]
  have hAllPre : ∀ p ∈ z.leftToList ++ es.take idx, ord.lt p.1 key := by
    intro p hp; simp only [List.mem_append] at hp
    rcases hp with h1 | h2
    · exact hLeftLt p h1
    · exact hPreLt p h2
  have hAllSuf : ∀ p ∈ es.drop idx ++ z.rightToList, ord.lt key p.1 := by
    intro p hp; simp only [List.mem_append] at hp
    rcases hp with h1 | h2
    · exact hSufGt p h1
    · exact hRightGt p h2
  refine ⟨hidxLe, ?_, ?_⟩
  · rw [hPlugSplit, lookupList_append]
    rw [lookupList_none_of_all_lt ord hAllPre, lookupList_none_of_all_gt ord hAllSuf]
    rfl
  · rw [hPlugSplit, insertListSorted_eq_append_of_lt ord () hAllPre,
      insertListSorted_eq_cons_of_gt ord () hAllSuf]
    simp only [List.cons_append, List.append_assoc, idx]

/-- Unplugging child `idx` from an internal node during descent preserves all zipper invariants
    and updates the `leftToList < key < rightToList` ordering bounds. -/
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
    idx ≤ es.length ∧
    idx < cs.length ∧
    ∀ (child : BTreeNode K Unit),
      cs[idx]'(by
        have hlenC : BTreeLenWf (if z.isEmpty then true else false) (.internal es cs) := by
          split at hCurLen <;> simp_all
        rw [btreeLenWf_internal_iff] at hlenC
        have := searchLinear_le_length ord (es.map Prod.fst) key
        simp at this; omega) = child →
      let f : BTreeZipFrame K Unit :=
        { leftEntries := es.take idx
          rightEntries := es.drop idx
          leftChildren := cs.take idx
          rightChildren := cs.drop (idx + 1) }
      BTreeZipper.plug (f :: z) child = z.plug (.internal es cs) ∧
      BTreeZipper.LenWf (f :: z) ∧
      BTreeZipper.HeightWf remH (f :: z) ∧
      BTreeLenWf false child ∧
      BTreeHeightWf remH child ∧
      (∀ p ∈ BTreeZipper.leftToList (f :: z), ord.lt p.1 key) ∧
      (∀ p ∈ BTreeZipper.rightToList (f :: z), ord.lt key p.1) := by
  dsimp only
  let idx := (searchLinear ord (es.map Prod.fst) key).1
  have hlenC : BTreeLenWf (if z.isEmpty then true else false) (.internal es cs) := by
    split at hCurLen <;> simp_all
  rw [btreeLenWf_internal_iff] at hlenC
  rcases hlenC with ⟨hmin, hmax, hcsLen, hchLen⟩
  rw [btreeHeightWf_internal_iff] at hCurH
  have hidxLe : idx ≤ es.length := by simpa [idx] using searchLinear_le_length ord (es.map Prod.fst) key
  have hidxLtCs : idx < cs.length := by omega
  refine ⟨hidxLe, hidxLtCs, fun child hchildEq => ?_⟩
  let f : BTreeZipFrame K Unit :=
    { leftEntries := es.take idx
      rightEntries := es.drop idx
      leftChildren := cs.take idx
      rightChildren := cs.drop (idx + 1) }
  have hfPlug : f.plug child = .internal es cs := by
    simp only [BTreeZipFrame.plug, f, List.take_append_drop]
    congr 1
    have h1 := List.take_append_drop idx cs
    rw [List.drop_eq_getElem_cons hidxLtCs, hchildEq] at h1
    exact h1
  have hPlugEq : BTreeZipper.plug (f :: z) child = z.plug (.internal es cs) := by
    simp only [BTreeZipper.plug, hfPlug]
  have hfLen : f.LenWf (if z.isEmpty then true else false) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [BTreeZipFrame.totalEntries, f, List.length_take, List.length_drop]
      have : min idx es.length + (es.length - idx) = es.length := by omega
      rw [this]; exact hmin
    · simp only [BTreeZipFrame.totalEntries, f, List.length_take, List.length_drop]
      have : min idx es.length + (es.length - idx) = es.length := by omega
      rw [this]; exact hmax
    · simp [f, List.length_take]; omega
    · simp [f, List.length_drop]; omega
    · intro c hc; exact hchLen c (List.mem_of_mem_take hc)
    · intro c hc; exact hchLen c (List.mem_of_mem_drop hc)
  have hLenZ' : BTreeZipper.LenWf (f :: z) := by
    cases z with
    | nil => simpa [BTreeZipper.LenWf] using hfLen
    | cons g rest =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hfLen
        exact ⟨hfLen, hLenZ⟩
  have hfH : f.HeightWf remH :=
    ⟨fun c hc => hCurH c (List.mem_of_mem_take hc), fun c hc => hCurH c (List.mem_of_mem_drop hc)⟩
  have hChildMem : child ∈ cs := by rw [← hchildEq]; exact List.getElem_mem hidxLtCs
  -- Ordering bounds for f.leftToList and f.rightToList
  have hNodeSort : IsStrictSorted ord ((BTreeNode.internal es cs).toList.map Prod.fst) := by
    have hfrm := BTreeZipper.frame_lengths_of_lenWf hLenZ
    have hPlug := BTreeZipper.toList_plug z (.internal es cs) (fun g hg => (hfrm g hg).1)
    rw [BTreeSorted, hPlug] at hSort
    simp only [List.map_append] at hSort
    exact (isStrictSorted_split (isStrictSorted_split hSort).1).2.1
  have hfToList : (BTreeNode.internal es cs).toList = f.leftToList ++ child.toList ++ f.rightToList := by
    rw [← hfPlug]
    exact f.toList_plug child (by simp [f, List.length_take]; omega)
  have hFlLt : ∀ p ∈ f.leftToList, ord.lt p.1 key := by
    cases hidx0 : idx with
    | zero =>
        intro p hp
        simp [BTreeZipFrame.leftToList, f, hidx0, interleaveEntries] at hp
    | succ k =>
        have hkLt : k < es.length := by omega
        have hkLtKey : ord.lt (es[k]'hkLt).1 key := by
          have := searchLinear_prefix_lt ord (es.map Prod.fst) key (by omega : k < (searchLinear ord (es.map Prod.fst) key).1)
          simpa using this
        have hflEq : f.leftToList =
            interleaveEntries (es.take k) ((cs.take (k + 1)).map BTreeNode.toList) ++ [es[k]'hkLt] := by
          have htakeE : es.take (k + 1) = es.take k ++ [es[k]'hkLt] := List.take_succ_eq_append_getElem hkLt
          have hcsK : ((cs.take (k + 1)).map BTreeNode.toList).length = (es.take k).length + 1 := by
            simp [List.length_take]; omega
          simp only [BTreeZipFrame.leftToList, f, hidx0, htakeE]
          have hgo : ∀ (a : List (K × Unit)) (b : List (List (K × Unit))) (e : K × Unit),
              b.length = a.length + 1 →
              interleaveEntries (a ++ [e]) (b ++ [[]]) =
                interleaveEntries a b ++ [e] := by
            intro a
            induction a with
            | nil =>
                intro b e hb
                cases b with
                | nil => simp at hb
                | cons c rest =>
                    cases rest with
                    | nil => simp [interleaveEntries]
                    | cons _ _ => simp at hb
            | cons e0 a' iha =>
                intro b e hb
                cases b with
                | nil => simp at hb
                | cons c rest =>
                    simp only [List.cons_append, interleaveEntries, List.append_assoc]
                    rw [iha rest e (by simp at hb; omega)]
          have hmapTake : (cs.take (k + 1)).map BTreeNode.toList =
              (cs.take k).map BTreeNode.toList ++ [(cs[k]'(by omega)).toList] := by
            rw [List.take_succ_eq_append_getElem (by omega : k < cs.length), List.map_append, List.map_singleton]
          have hgo2 := hgo (es.take k) ((cs.take (k + 1)).map BTreeNode.toList) (es[k]'hkLt) hcsK
          -- Wait: `f.leftToList` uses `leftChildren = cs.take (k+1)`!
          simpa using hgo2
        have hFlSort : IsStrictSorted ord (f.leftToList.map Prod.fst) := by
          rw [hfToList] at hNodeSort
          simp only [List.map_append] at hNodeSort
          exact (isStrictSorted_split (isStrictSorted_split hNodeSort).1).1
        rw [hflEq] at hFlSort ⊢
        simp only [List.map_append, List.map_cons, List.map_nil] at hFlSort
        have hcross := (isStrictSorted_split hFlSort).2.2
        intro p hp
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with hp' | rfl
        · exact ord.lt_trans (hcross p.1 (List.mem_map_of_mem (f := Prod.fst) hp') (es[k]'hkLt).1 List.mem_cons_self) hkLtKey
        · exact hkLtKey
  have hFrGt : ∀ p ∈ f.rightToList, ord.lt key p.1 := by
    cases hdropE : es.drop idx with
    | nil =>
        intro p hp
        have hlenE : es.length ≤ idx := by
          have h1 := congrArg List.length hdropE; simp at h1; omega
        have hdropC : cs.drop (idx + 1) = [] := List.drop_eq_nil_of_le (by omega)
        simp [BTreeZipFrame.rightToList, f, hdropE, hdropC, interleaveEntries] at hp
    | cons e0 esR =>
        have hidxLt : idx < es.length := by
          have h1 := congrArg List.length hdropE; simp at h1; omega
        have he0Eq : es[idx]'hidxLt = e0 := by
          have h1 := List.drop_eq_getElem_cons hidxLt
          rw [hdropE] at h1
          exact (List.cons.inj h1).1.symm
        have he0Gt : ord.lt key e0.1 := by
          have h1 := searchLinear_not_found_next_gt ord (es.map Prod.fst) key hNotFound (by simpa [idx] using hidxLt)
          simpa [idx, he0Eq] using h1
        have hfrEq : f.rightToList = e0 :: interleaveEntries esR ((cs.drop (idx + 1)).map BTreeNode.toList) := by
          simp [BTreeZipFrame.rightToList, f, hdropE, interleaveEntries]
        have hFrSort : IsStrictSorted ord (f.rightToList.map Prod.fst) := by
          rw [hfToList] at hNodeSort
          simp only [List.map_append] at hNodeSort
          exact (isStrictSorted_split hNodeSort).2.1
        rw [hfrEq] at hFrSort ⊢
        simp only [IsStrictSorted, List.map_cons, List.pairwise_cons] at hFrSort
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact he0Gt
        · exact ord.lt_trans he0Gt (hFrSort.1 p.1 (List.mem_map_of_mem (f := Prod.fst) hp'))
  refine ⟨hPlugEq, hLenZ', ⟨hfH, hHeightZ⟩, hchLen child hChildMem, hCurH child hChildMem, ?_, ?_⟩
  · intro p hp
    simp only [BTreeZipper.leftToList, List.mem_append] at hp
    rcases hp with h1 | h2
    · exact hLeftLt p h1
    · exact hFlLt p h2
  · intro p hp
    simp only [BTreeZipper.rightToList, List.mem_append] at hp
    rcases hp with h1 | h2
    · exact hFrGt p h1
    · exact hRightGt p h2

/-! ## 3. Rust `split_point` & Pure Overfull Split-Insert Algebra -/

/-- Exact Rust 1.98.1 `split_point` parameters `(goRight, splitIdx, newIdx)` for inserting at
    edge `idx ≤ 11` into a full (`len = 11`) node (`BTREE_CAPACITY = 11`, `B = 6`). -/
@[expose] def rustSplitParams (idx : Nat) : Bool × Nat × Nat :=
  if idx < 5 then (false, 4, idx)
  else if idx = 5 then (false, 5, 5)
  else if idx = 6 then (true, 5, 0)
  else (true, 6, idx - 7)

/-- Corresponding split midpoint `mid ∈ {5, 6}` on the `12`-entry overfull node. -/
@[expose] def rustSplitMid (idx : Nat) : Nat :=
  if idx < 5 ∨ idx = 6 then 5 else 6

theorem rustSplitMid_bounds (idx : Nat) :
    rustSplitMid idx = 5 ∨ rustSplitMid idx = 6 := by
  unfold rustSplitMid; split <;> simp

private theorem take_take_min {α : Type} (xs : List α) (a b : Nat) :
    (xs.take b).take a = xs.take (min a b) := List.take_take

theorem rustSplitParams_splitIdx_lt (idx : Nat) : (rustSplitParams idx).2.1 < 11 := by
  unfold rustSplitParams
  by_cases h1 : idx < 5
  · simp [h1]
  · by_cases h2 : idx = 5
    · simp [h2]
    · by_cases h3 : idx = 6 <;> simp [h1, h2, h3]

private theorem list_insert_at_split_entries {α : Type} (es : List α) (idx : Nat) (x : α)
    (hlen : es.length = 11) (hidx : idx ≤ 11) :
    let goRight := (rustSplitParams idx).1
    let splitIdx := (rustSplitParams idx).2.1
    let newIdx := (rustSplitParams idx).2.2
    let mid := rustSplitMid idx
    let over := es.take idx ++ x :: es.drop idx
    let lRaw := es.take splitIdx
    let rRaw := es.drop (splitIdx + 1)
    let sep := es[splitIdx]'(by rw [hlen]; exact rustSplitParams_splitIdx_lt idx)
    let lFin := if goRight then lRaw else lRaw.take newIdx ++ x :: lRaw.drop newIdx
    let rFin := if goRight then rRaw.take newIdx ++ x :: rRaw.drop newIdx else rRaw
    over.take mid = lFin ∧
    over[mid]'(by
      have hm := rustSplitMid_bounds idx
      simp only [over, List.length_append, List.length_cons, List.length_take, List.length_drop, hlen]
      omega) = sep ∧
    over.drop (mid + 1) = rFin := by
  dsimp only [rustSplitParams, rustSplitMid]
  by_cases h1 : idx < 5
  · simp only [h1, true_or, ↓reduceIte, Bool.false_eq_true]
    have htake : (es.take idx ++ x :: es.drop idx).take 5 =
        es.take idx ++ x :: (es.take 4).drop idx := by
      rw [List.take_append, List.take_take, Nat.min_eq_right (by omega : idx ≤ 5),
        List.length_take, Nat.min_eq_left (by omega : idx ≤ es.length)]
      have hsub : 5 - idx = (4 - idx) + 1 := by omega
      rw [hsub, List.take_succ_cons, List.drop_take]
    have hget : (es.take idx ++ x :: es.drop idx)[5]'(by simp [List.length_take, List.length_drop]; omega) =
        es[4]'(by omega) := by
      rw [List.getElem_append_right (by simp [List.length_take]; omega)]
      simp only [List.length_take, Nat.min_eq_left (by omega : idx ≤ es.length)]
      have hpos : 5 - idx = (4 - idx) + 1 := by omega
      simp only [hpos, List.getElem_cons_succ, List.getElem_drop]
      congr 1; omega
    have hdrop : (es.take idx ++ x :: es.drop idx).drop 6 = es.drop 5 := by
      rw [List.drop_append, List.drop_eq_nil_of_le (by simp [List.length_take]; omega),
        List.nil_append, List.length_take, Nat.min_eq_left (by omega : idx ≤ es.length)]
      have hpos : 6 - idx = (5 - idx) + 1 := by omega
      rw [hpos, List.drop_succ_cons, List.drop_drop]
      congr 1; omega
    have hl : (es.take 4).take idx = es.take idx := by rw [List.take_take, Nat.min_eq_left (by omega)]
    exact ⟨by rw [htake, hl], hget, hdrop⟩
  · by_cases h2 : idx = 5
    · subst h2
      simp only [Nat.lt_irrefl, ↓reduceIte, show (5 = 6) = False by decide, or_self,
        Bool.false_eq_true]
      have htake : (es.take 5 ++ x :: es.drop 5).take 6 = es.take 5 ++ [x] := by
        rw [List.take_append, List.take_take, Nat.min_eq_right (by omega : 5 ≤ 6),
          List.length_take, Nat.min_eq_left (by omega : 5 ≤ es.length)]
        simp
      have hget : (es.take 5 ++ x :: es.drop 5)[6]'(by simp [List.length_take, List.length_drop]; omega) =
          es[5]'(by omega) := by
        rw [List.getElem_append_right (by simp [List.length_take]; omega)]
        simp [List.length_take, hlen]
      have hdrop : (es.take 5 ++ x :: es.drop 5).drop 7 = es.drop 6 := by
        rw [List.drop_append, List.drop_eq_nil_of_le (by simp [List.length_take]; omega),
          List.nil_append, List.length_take, Nat.min_eq_left (by omega : 5 ≤ es.length)]
        simp [List.drop_drop]
      have hl1 : (es.take 5).take 5 = es.take 5 := by rw [List.take_take]; simp
      have hl2 : (es.take 5).drop 5 = [] := List.drop_eq_nil_of_le (by simp [List.length_take]; omega)
      exact ⟨by rw [htake, hl1, hl2], hget, hdrop⟩
    · by_cases h3 : idx = 6
      · subst h3
        simp only [show ¬(6 < 5) by omega, show ¬(6 = 5) by omega, ↓reduceIte, or_true]
        have htake : (es.take 6 ++ x :: es.drop 6).take 5 = es.take 5 := by
          rw [List.take_append_of_le_length (by simp [List.length_take]; omega)]
          rw [List.take_take, Nat.min_eq_left (by omega)]
        have hget : (es.take 6 ++ x :: es.drop 6)[5]'(by simp [List.length_take, List.length_drop]; omega) =
            es[5]'(by omega) := by
          rw [List.getElem_append_left (by simp [List.length_take]; omega)]
          simp
        have hdrop : (es.take 6 ++ x :: es.drop 6).drop 6 = x :: es.drop 6 := by
          rw [List.drop_append, List.drop_eq_nil_of_le (by simp [List.length_take]; omega),
            List.nil_append, List.length_take, Nat.min_eq_left (by omega : 6 ≤ es.length)]
          simp
        exact ⟨htake, hget, by simpa using hdrop⟩
      · have hge7 : 7 ≤ idx := by omega
        simp only [h1, h2, h3, or_self, ↓reduceIte]
        have htake : (es.take idx ++ x :: es.drop idx).take 6 = es.take 6 := by
          rw [List.take_append_of_le_length (by simp [List.length_take]; omega)]
          rw [List.take_take, Nat.min_eq_left (by omega)]
        have hget : (es.take idx ++ x :: es.drop idx)[6]'(by simp [List.length_take, List.length_drop]; omega) =
            es[6]'(by omega) := by
          rw [List.getElem_append_left (by simp [List.length_take]; omega)]
          simp
        have hdrop : (es.take idx ++ x :: es.drop idx).drop 7 =
            (es.drop 7).take (idx - 7) ++ x :: (es.drop 7).drop (idx - 7) := by
          rw [List.drop_append, List.length_take, Nat.min_eq_left (by omega : idx ≤ es.length)]
          have hsub : 7 - idx = 0 := by omega
          rw [hsub, List.drop_zero, List.drop_take, List.drop_drop]
          have h1' : 7 + (idx - 7) = idx := by omega
          rw [h1']
        exact ⟨htake, hget, hdrop⟩

/-- Same 4-way split identity on the `13`-child edge list `cs` (`cs.length = 12`) when inserting
    `rightChild` at edge `idx + 1` (immediately after `cs[idx]`). -/
theorem list_insert_at_split_children {α : Type} (cs : List α) (idx : Nat) (rChild : α)
    (hlen : cs.length = 12) (hidx : idx ≤ 11) :
    let goRight := (rustSplitParams idx).1
    let splitIdx := (rustSplitParams idx).2.1
    let newIdx := (rustSplitParams idx).2.2
    let mid := rustSplitMid idx
    let over := cs.take (idx + 1) ++ rChild :: cs.drop (idx + 1)
    let lRaw := cs.take (splitIdx + 1)
    let rRaw := cs.drop (splitIdx + 1)
    let lFin := if goRight then lRaw else lRaw.take (newIdx + 1) ++ rChild :: lRaw.drop (newIdx + 1)
    let rFin := if goRight then rRaw.take (newIdx + 1) ++ rChild :: rRaw.drop (newIdx + 1) else rRaw
    over.take (mid + 1) = lFin ∧ over.drop (mid + 1) = rFin := by
  dsimp only [rustSplitParams, rustSplitMid]
  by_cases h1 : idx < 5
  · simp only [h1, true_or, ↓reduceIte, Bool.false_eq_true]
    have htake : (cs.take (idx + 1) ++ rChild :: cs.drop (idx + 1)).take 6 =
        cs.take (idx + 1) ++ rChild :: (cs.take 5).drop (idx + 1) := by
      rw [List.take_append, List.take_take, Nat.min_eq_right (by omega : idx + 1 ≤ 6),
        List.length_take, Nat.min_eq_left (by omega : idx + 1 ≤ cs.length)]
      have hsub : 6 - (idx + 1) = (5 - (idx + 1)) + 1 := by omega
      rw [hsub, List.take_succ_cons, List.drop_take]
    have hdrop : (cs.take (idx + 1) ++ rChild :: cs.drop (idx + 1)).drop 6 = cs.drop 5 := by
      rw [List.drop_append, List.drop_eq_nil_of_le (by simp [List.length_take]; omega),
        List.nil_append, List.length_take, Nat.min_eq_left (by omega : idx + 1 ≤ cs.length)]
      have hpos : 6 - (idx + 1) = (5 - (idx + 1)) + 1 := by omega
      rw [hpos, List.drop_succ_cons, List.drop_drop]
      congr 1; omega
    have hl : (cs.take 5).take (idx + 1) = cs.take (idx + 1) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    exact ⟨by rw [htake, hl], hdrop⟩
  · by_cases h2 : idx = 5
    · subst h2
      simp only [Nat.lt_irrefl, ↓reduceIte, show (5 = 6) = False by decide, or_self,
        Bool.false_eq_true]
      have htake : (cs.take 6 ++ rChild :: cs.drop 6).take 7 = cs.take 6 ++ [rChild] := by
        rw [List.take_append, List.take_take, Nat.min_eq_right (by omega : 6 ≤ 7),
          List.length_take, Nat.min_eq_left (by omega : 6 ≤ cs.length)]
        simp
      have hdrop : (cs.take 6 ++ rChild :: cs.drop 6).drop 7 = cs.drop 6 := by
        rw [List.drop_append, List.drop_eq_nil_of_le (by simp [List.length_take]; omega),
          List.nil_append, List.length_take, Nat.min_eq_left (by omega : 6 ≤ cs.length)]
        simp
      have hl1 : (cs.take 6).take 6 = cs.take 6 := by rw [List.take_take]; simp
      have hl2 : (cs.take 6).drop 6 = [] := List.drop_eq_nil_of_le (by simp [List.length_take]; omega)
      exact ⟨by rw [htake, hl1, hl2], hdrop⟩
    · by_cases h3 : idx = 6
      · subst h3
        simp only [show ¬(6 < 5) by omega, show ¬(6 = 5) by omega, ↓reduceIte, or_true]
        have htake : (cs.take 7 ++ rChild :: cs.drop 7).take 6 = cs.take 6 := by
          rw [List.take_append_of_le_length (by simp [List.length_take]; omega)]
          rw [List.take_take, Nat.min_eq_left (by omega)]
        have hdrop : (cs.take 7 ++ rChild :: cs.drop 7).drop 6 =
            (cs.drop 6).take 1 ++ rChild :: (cs.drop 6).drop 1 := by
          rw [List.drop_append, List.length_take, Nat.min_eq_left (by omega : 7 ≤ cs.length)]
          simp [List.drop_take, List.drop_drop]
        exact ⟨htake, hdrop⟩
      · have hge7 : 7 ≤ idx := by omega
        simp only [h1, h2, h3, or_self, ↓reduceIte]
        have htake : (cs.take (idx + 1) ++ rChild :: cs.drop (idx + 1)).take 7 = cs.take 7 := by
          rw [List.take_append_of_le_length (by simp [List.length_take]; omega)]
          rw [List.take_take, Nat.min_eq_left (by omega)]
        have hdrop : (cs.take (idx + 1) ++ rChild :: cs.drop (idx + 1)).drop 7 =
            (cs.drop 7).take (idx - 7 + 1) ++ rChild :: (cs.drop 7).drop (idx - 7 + 1) := by
          rw [List.drop_append, List.length_take, Nat.min_eq_left (by omega : idx + 1 ≤ cs.length)]
          have hsub : 7 - (idx + 1) = 0 := by omega
          rw [hsub, List.drop_zero, List.drop_take, List.drop_drop]
          have h1' : 7 + (idx - 7 + 1) = idx + 1 := by omega
          have h2' : idx + 1 - 7 = idx - 7 + 1 := by omega
          rw [h1', h2']
        exact ⟨htake, hdrop⟩

/-- Leaf split-and-insert correctness for Rust 1.98.1 `split_point` on a full `11`-entry leaf. -/
theorem rustLeafSplitInsert_spec {K V : Type} (es : List (K × V)) (idx : Nat) (e : K × V)
    (hlen : es.length = 11) (hidx : idx ≤ 11) :
    let goRight := (rustSplitParams idx).1
    let splitIdx := (rustSplitParams idx).2.1
    let newIdx := (rustSplitParams idx).2.2
    let lRaw := es.take splitIdx
    let rRaw := es.drop (splitIdx + 1)
    let sep := es[splitIdx]'(by rw [hlen]; exact rustSplitParams_splitIdx_lt idx)
    let lFin := if goRight then lRaw else lRaw.take newIdx ++ e :: lRaw.drop newIdx
    let rFin := if goRight then rRaw.take newIdx ++ e :: rRaw.drop newIdx else rRaw
    (BTreeNode.leaf lFin).toList ++ sep :: (BTreeNode.leaf rFin).toList =
      es.take idx ++ e :: es.drop idx ∧
    BTreeLenWf false (BTreeNode.leaf lFin) ∧
    BTreeLenWf false (BTreeNode.leaf rFin) ∧
    BTreeHeightWf 0 (BTreeNode.leaf lFin) ∧
    BTreeHeightWf 0 (BTreeNode.leaf rFin) := by
  have hsp := list_insert_at_split_entries es idx e hlen hidx
  dsimp only at hsp ⊢
  rcases hsp with ⟨hl, hsep, hr⟩
  let over := es.take idx ++ e :: es.drop idx
  let mid := rustSplitMid idx
  have hoverLen : over.length = 12 := by simp [over, List.length_take, List.length_drop, hlen]; omega
  have hmidB : mid = 5 ∨ mid = 6 := rustSplitMid_bounds idx
  have hmidLt : mid < over.length := by omega
  have htoList : over.take mid ++ over[mid]'hmidLt :: over.drop (mid + 1) = over := by
    have h1 := List.take_append_drop mid over
    rw [List.drop_eq_getElem_cons hmidLt] at h1
    exact h1
  refine ⟨?_, ?_, ?_, btreeHeightWf_leaf _, btreeHeightWf_leaf _⟩
  · simp only [BTreeNode.toList_leaf, ← hl, ← hr, ← hsep]
    exact htoList
  · rw [btreeLenWf_leaf_iff, ← hl, List.length_take, hoverLen]
    simp only [Bool.false_eq_true, ↓reduceIte, BTREE_MIN_LEN, BTREE_CAPACITY, BTREE_B]
    omega
  · rw [btreeLenWf_leaf_iff, ← hr, List.length_drop, hoverLen]
    simp only [Bool.false_eq_true, ↓reduceIte, BTREE_MIN_LEN, BTREE_CAPACITY, BTREE_B]
    omega

/-- Internal-node split-and-insert correctness for Rust 1.98.1 `split_point` on a full `11`-entry
    internal node receiving `(sepIn, rightChild)` at edge `idx ≤ 11`. -/
theorem rustInternalSplitInsert_spec {K V : Type} (childH : Nat)
    (es : List (K × V)) (cs : List (BTreeNode K V)) (idx : Nat)
    (sepIn : K × V) (rChild : BTreeNode K V)
    (hlen : es.length = 11) (hcsLen : cs.length = 12) (hidx : idx ≤ 11)
    (hchLen : ∀ c ∈ cs, BTreeLenWf false c) (hrLen : BTreeLenWf false rChild)
    (hchH : ∀ c ∈ cs, BTreeHeightWf childH c)
    (hrH : BTreeHeightWf childH rChild) :
    let goRight := (rustSplitParams idx).1
    let splitIdx := (rustSplitParams idx).2.1
    let newIdx := (rustSplitParams idx).2.2
    let lRawEs := es.take splitIdx
    let rRawEs := es.drop (splitIdx + 1)
    let sepOut := es[splitIdx]'(by rw [hlen]; exact rustSplitParams_splitIdx_lt idx)
    let lFinEs := if goRight then lRawEs else lRawEs.take newIdx ++ sepIn :: lRawEs.drop newIdx
    let rFinEs := if goRight then rRawEs.take newIdx ++ sepIn :: rRawEs.drop newIdx else rRawEs
    let lRawCs := cs.take (splitIdx + 1)
    let rRawCs := cs.drop (splitIdx + 1)
    let lFinCs := if goRight then lRawCs else lRawCs.take (newIdx + 1) ++ rChild :: lRawCs.drop (newIdx + 1)
    let rFinCs := if goRight then rRawCs.take (newIdx + 1) ++ rChild :: rRawCs.drop (newIdx + 1) else rRawCs
    let leftNode := BTreeNode.internal lFinEs lFinCs
    let rightNode := BTreeNode.internal rFinEs rFinCs
    leftNode.toList ++ sepOut :: rightNode.toList =
      (BTreeNode.internal (es.take idx ++ sepIn :: es.drop idx)
        (cs.take (idx + 1) ++ rChild :: cs.drop (idx + 1))).toList ∧
    BTreeLenWf false leftNode ∧
    BTreeLenWf false rightNode ∧
    BTreeHeightWf (childH + 1) leftNode ∧
    BTreeHeightWf (childH + 1) rightNode := by
  have hspE := list_insert_at_split_entries es idx sepIn hlen hidx
  have hspC := list_insert_at_split_children cs idx rChild hcsLen hidx
  dsimp only at hspE hspC ⊢
  rcases hspE with ⟨hlE, hsep, hrE⟩
  rcases hspC with ⟨hlC, hrC⟩
  let overEs := es.take idx ++ sepIn :: es.drop idx
  let overCs := cs.take (idx + 1) ++ rChild :: cs.drop (idx + 1)
  let mid := rustSplitMid idx
  have hoverELen : overEs.length = 12 := by simp [overEs, List.length_take, List.length_drop, hlen]; omega
  have hoverCLen : overCs.length = 13 := by simp [overCs, List.length_take, List.length_drop, hcsLen]; omega
  have hmidB : mid = 5 ∨ mid = 6 := rustSplitMid_bounds idx
  have hmidLt : mid < overEs.length := by omega
  have hsplit : splitNodeAt mid (BTreeNode.internal overEs overCs) =
      some (BTreeNode.internal (overEs.take mid) (overCs.take (mid + 1)),
            overEs[mid]'hmidLt,
            BTreeNode.internal (overEs.drop (mid + 1)) (overCs.drop (mid + 1))) := by
    simp [splitNodeAt, List.getElem?_eq_getElem hmidLt]
  have htoList := splitNodeAt_toList hsplit (by omega)
  have hoverMem : ∀ c ∈ overCs, BTreeLenWf false c ∧ BTreeHeightWf childH c := by
    intro c hc
    simp only [overCs, List.mem_append, List.mem_cons] at hc
    rcases hc with h1 | rfl | h2
    · exact ⟨hchLen c (List.mem_of_mem_take h1), hchH c (List.mem_of_mem_take h1)⟩
    · exact ⟨hrLen, hrH⟩
    · exact ⟨hchLen c (List.mem_of_mem_drop h2), hchH c (List.mem_of_mem_drop h2)⟩
  rw [← hlE, ← hrE, ← hlC, ← hrC, ← hsep]
  refine ⟨htoList, ?_, ?_, ?_, ?_⟩
  · rw [btreeLenWf_internal_iff]
    refine ⟨?_, ?_, ?_, fun c hc => (hoverMem c (List.mem_of_mem_take hc)).1⟩ <;>
      simp [List.length_take, BTREE_MIN_LEN, BTREE_CAPACITY, BTREE_B] <;> omega
  · rw [btreeLenWf_internal_iff]
    refine ⟨?_, ?_, ?_, fun c hc => (hoverMem c (List.mem_of_mem_drop hc)).1⟩ <;>
      simp [List.length_drop, BTREE_MIN_LEN, BTREE_CAPACITY, BTREE_B] <;> omega
  · rw [btreeHeightWf_internal_iff]
    intro c hc; exact (hoverMem c (List.mem_of_mem_take hc)).2
  · rw [btreeHeightWf_internal_iff]
    intro c hc; exact (hoverMem c (List.mem_of_mem_drop hc)).2

/-! ## 4. Spatial Flat-Byte Slice & Child Reparenting Helpers -/

/-- Focus the `i`-th `u16` inside `ptsTo p .full (u16ListBytes ks)`. -/
theorem ptsTo_u16ListBytes_split (p : BitVec 64) (ks : List (BitVec 16)) (i : Nat)
    (hi : i < ks.length) (h264 : 2 * ks.length ≤ 2 ^ 64) :
    ptsTo p .full (u16ListBytes ks) =
      (ptsTo p .full (u16ListBytes (ks.take i)) ∗
       ptsToU16 (p + BitVec.ofNat 64 (2 * i)) .full (ks[i]'hi) ∗
       ptsTo (p + BitVec.ofNat 64 (2 * (i + 1))) .full (u16ListBytes (ks.drop (i + 1)))) := by
  have hks : ks = ks.take i ++ (ks[i]'hi) :: ks.drop (i + 1) := by
    have h1 := List.take_append_drop i ks
    rw [List.drop_eq_getElem_cons hi] at h1
    exact h1.symm
  conv => lhs; rw [hks]
  simp only [u16ListBytes_append, u16ListBytes_cons]
  have hl1 : (u16ListBytes (ks.take i)).length = 2 * i := by
    rw [u16ListBytes_length, List.length_take_of_le (Nat.le_of_lt hi)]
  have hl2 : (Arm64.leBytes16 (ks[i]'hi)).length = 2 := by simp
  have hl3 : (u16ListBytes (ks.drop (i + 1))).length = 2 * (ks.length - (i + 1)) := by
    rw [u16ListBytes_length, List.length_drop]
  rw [ptsTo_append (by rw [hl1, List.length_append, hl2, hl3]; omega), hl1]
  rw [ptsTo_append (by rw [hl2, hl3]; omega), hl2, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hadd : 2 * i + 2 = 2 * (i + 1) := by omega
  rw [hadd]
  rfl

/-- Focus the `i`-th `u64` inside `ptsTo p .full (usizeListBytes ps)`. -/
theorem ptsTo_usizeListBytes_split (p : BitVec 64) (ps : List (BitVec 64)) (i : Nat)
    (hi : i < ps.length) (h264 : 8 * ps.length ≤ 2 ^ 64) :
    ptsTo p .full (usizeListBytes ps) =
      (ptsTo p .full (usizeListBytes (ps.take i)) ∗
       ptsToU64 (p + BitVec.ofNat 64 (8 * i)) .full (ps[i]'hi) ∗
       ptsTo (p + BitVec.ofNat 64 (8 * (i + 1))) .full (usizeListBytes (ps.drop (i + 1)))) := by
  have hps : ps = ps.take i ++ (ps[i]'hi) :: ps.drop (i + 1) := by
    have h1 := List.take_append_drop i ps
    rw [List.drop_eq_getElem_cons hi] at h1
    exact h1.symm
  conv => lhs; rw [hps]
  simp only [usizeListBytes_append, usizeListBytes_cons]
  have hl1 : (usizeListBytes (ps.take i)).length = 8 * i := by
    rw [usizeListBytes_length, List.length_take_of_le (Nat.le_of_lt hi)]
  have hl2 : (Arm64.leBytes64 (ps[i]'hi)).length = 8 := by simp
  have hl3 : (usizeListBytes (ps.drop (i + 1))).length = 8 * (ps.length - (i + 1)) := by
    rw [usizeListBytes_length, List.length_drop]
  rw [ptsTo_append (by rw [hl1, List.length_append, hl2, hl3]; omega), hl1]
  rw [ptsTo_append (by rw [hl2, hl3]; omega), hl2, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hadd : 8 * i + 8 = 8 * (i + 1) := by omega
  rw [hadd]
  rfl

/-- Split `ptsTo p .full (u16ListBytes ks)` at index `i ≤ ks.length`. -/
theorem ptsTo_u16ListBytes_split_at (p : BitVec 64) (ks : List (BitVec 16)) (i : Nat)
    (hi : i ≤ ks.length) (h264 : 2 * ks.length ≤ 2 ^ 64) :
    ptsTo p .full (u16ListBytes ks) =
      (ptsTo p .full (u16ListBytes (ks.take i)) ∗
       ptsTo (p + BitVec.ofNat 64 (2 * i)) .full (u16ListBytes (ks.drop i))) := by
  have hks : ks = ks.take i ++ ks.drop i := (List.take_append_drop i ks).symm
  conv => lhs; rw [hks]
  rw [u16ListBytes_append]
  have hl1 : (u16ListBytes (ks.take i)).length = 2 * i := by
    rw [u16ListBytes_length, List.length_take_of_le hi]
  have hl2 : (u16ListBytes (ks.drop i)).length = 2 * (ks.length - i) := by
    rw [u16ListBytes_length, List.length_drop]
  rw [ptsTo_append (by rw [hl1, hl2]; omega), hl1]

/-- Split `ptsTo p .full (usizeListBytes ps)` at index `i ≤ ps.length`. -/
theorem ptsTo_usizeListBytes_split_at (p : BitVec 64) (ps : List (BitVec 64)) (i : Nat)
    (hi : i ≤ ps.length) (h264 : 8 * ps.length ≤ 2 ^ 64) :
    ptsTo p .full (usizeListBytes ps) =
      (ptsTo p .full (usizeListBytes (ps.take i)) ∗
       ptsTo (p + BitVec.ofNat 64 (8 * i)) .full (usizeListBytes (ps.drop i))) := by
  have hps : ps = ps.take i ++ ps.drop i := (List.take_append_drop i ps).symm
  conv => lhs; rw [hps]
  rw [usizeListBytes_append]
  have hl1 : (usizeListBytes (ps.take i)).length = 8 * i := by
    rw [usizeListBytes_length, List.length_take_of_le hi]
  have hl2 : (usizeListBytes (ps.drop i)).length = 8 * (ps.length - i) := by
    rw [usizeListBytes_length, List.length_drop]
  rw [ptsTo_append (by rw [hl1, hl2]; omega), hl1]

/-- Open/split a `136`-byte freshly allocated `ptsToUninit` into the exact `btreeLayoutU16Set`
    internal-node header/keys/pad/edges slots. -/
theorem ptsToUninit_136_split_u16Internal (nodePtr : BitVec 64) :
    ptsToUninit nodePtr 136 =
      (ptsToUninit nodePtr 8 ∗
       ptsToUninit (nodePtr + 8#64) 2 ∗
       ptsToUninit (nodePtr + 10#64) 2 ∗
       ptsToUninit (nodePtr + 12#64) 22 ∗
       ptsToUninit (nodePtr + 34#64) 6 ∗
       ptsToUninit (nodePtr + 40#64) 96) := by
  rw [ptsToUninit_split nodePtr 40 96 (by decide), ptsToUninit_40_split_u16Leaf nodePtr]
  apply Entails.antisymm <;> sep_perm

/-- Ownership of a list of `BTreeNode (BitVec 16) Unit` children whose `(parent, parent_idx)`
    header fields are arbitrary (used across internal-node parent-fixup loops). -/
@[expose] def RustBTreeChildrenAnyHdr (block : BitVec 64 → Nat → SepProp) :
    List (BitVec 64) → List (BTreeNode (BitVec 16) Unit) → SepProp
  | [], [] => emp
  | cp :: cps, c :: cs =>
      (∃ₛ (par : BitVec 64) (pIdx? : Option Nat),
        RustBTreeNodeAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) cp par pIdx? c) ∗
      RustBTreeChildrenAnyHdr block cps cs
  | _, _ => ⌜False⌝

theorem rustBTreeChildrenAnyHdr_append (block : BitVec 64 → Nat → SepProp) :
    ∀ (ps1 ps2 : List (BitVec 64)) (cs1 cs2 : List (BTreeNode (BitVec 16) Unit)),
      ps1.length = cs1.length →
      RustBTreeChildrenAnyHdr block (ps1 ++ ps2) (cs1 ++ cs2) =
        (RustBTreeChildrenAnyHdr block ps1 cs1 ∗ RustBTreeChildrenAnyHdr block ps2 cs2)
  | [], _, [], _, _ => by simp [RustBTreeChildrenAnyHdr]
  | _ :: _, _, [], _, h => by simp at h
  | [], _, _ :: _, _, h => by simp at h
  | p :: ps1, ps2, c :: cs1, cs2, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.cons_append, RustBTreeChildrenAnyHdr,
        rustBTreeChildrenAnyHdr_append block ps1 ps2 cs1 cs2 h]
      sep_perm

theorem rustBTreeChildrenAt_to_anyHdr (block : BitVec 64 → Nat → SepProp) (par : BitVec 64) :
    ∀ (startIdx : Nat) (ps : List (BitVec 64)) (cs : List (BTreeNode (BitVec 16) Unit)),
      ps.length = cs.length →
      RustBTreeChildrenAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) par startIdx ps cs ⊢
        RustBTreeChildrenAnyHdr block ps cs
  | _, [], [], _ => by simp only [rustBTreeChildrenAt_nil, RustBTreeChildrenAnyHdr]; exact Entails.rfl
  | _, _ :: _, [], h => by simp at h
  | _, [], _ :: _, h => by simp at h
  | startIdx, cp :: cps, c :: cs, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [rustBTreeChildrenAt_cons, RustBTreeChildrenAnyHdr]
      refine sepConj_mono ?_ (rustBTreeChildrenAt_to_anyHdr block par (startIdx + 1) cps cs h)
      refine Entails.trans ?_ (sepExists_intro
        (fun p => ∃ₛ pIdx?, RustBTreeNodeAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) cp p pIdx? c) par)
      exact sepExists_intro
        (fun pIdx? => RustBTreeNodeAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) cp par pIdx? c)
        (some startIdx)

private theorem btree_hdr_reclaim (nodePtr par : BitVec 64) (pIdx? : Option Nat) :
    (ptsToU64 nodePtr .full par ∗
      (match pIdx? with
       | none => ptsToUninit (nodePtr + 8#64) 2
       | some idx => ptsToU16 (nodePtr + 8#64) .full (BitVec.ofNat 16 idx))) ⊢
      |==> (ptsToUninit nodePtr 8 ∗ ptsToUninit (nodePtr + 8#64) 2) := by
  have hpi_rec : (match pIdx? with
      | none => ptsToUninit (nodePtr + 8#64) 2
      | some idx => ptsToU16 (nodePtr + 8#64) .full (BitVec.ofNat 16 idx)) ⊢
      |==> ptsToUninit (nodePtr + 8#64) 2 := by
    cases pIdx? with
    | none => exact bupd_intro _
    | some idx => simpa [ptsToU16] using ptsTo_uninit_of_full (nodePtr + 8#64) (Arm64.leBytes16 (BitVec.ofNat 16 idx))
  exact Entails.trans (sepConj_mono (AtomSep.ptsToU64_to_uninit nodePtr par) hpi_rec) (bupd_sepConj _ _)

/-- Expose the `(parent, parent_idx)` header slots of any `u16` `RustBTreeNodeAt` (leaf or
    internal) as uninitialized `8` B + `2` B slots plus a wand to re-close under any new
    `(par', pIdx?')`. -/
theorem rustBTreeNodeAt_u16_open_hdr (block : BitVec 64 → Nat → SepProp)
    (nodePtr par : BitVec 64) (pIdx? : Option Nat) (t : BTreeNode (BitVec 16) Unit) :
    RustBTreeNodeAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) nodePtr par pIdx? t ⊢
      |==> (ptsToUninit nodePtr 8 ∗ ptsToUninit (nodePtr + 8#64) 2 ∗
            ∀ₛ (par' : BitVec 64) (pIdx' : Nat),
              (ptsToU64 nodePtr .full par' ∗ ptsToU16 (nodePtr + 8#64) .full (BitVec.ofNat 16 pIdx')) -∗
              RustBTreeNodeAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                nodePtr par' (some pIdx') t) := by
  cases t with
  | leaf es =>
      conv => lhs; rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_u16_eq, btreeNodeDataAt_u16_eq]
      let body : SepProp :=
        block nodePtr 40 ∗
        ptsToU16 (nodePtr + 10#64) .full (BitVec.ofNat 16 es.length) ∗
        ptsToUninit (nodePtr + 34#64) 6 ∗
        ptsTo (nodePtr + 12#64) .full (u16ListBytes (es.map Prod.fst)) ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (12 + 2 * es.length)) (2 * (BTREE_CAPACITY - es.length))
      refine Entails.trans (Q :=
        ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧ nodePtr.toNat + 40 ≤ 2 ^ 64 ∧
          es.length ≤ BTREE_CAPACITY⌝ ∗
        ((ptsToU64 nodePtr .full par ∗
          (match pIdx? with
           | none => ptsToUninit (nodePtr + 8#64) 2
           | some idx => ptsToU16 (nodePtr + 8#64) .full (BitVec.ofNat 16 idx))) ∗ body))
        (by cases pIdx? <;> dsimp only [body] <;> sep_perm) ?_
      refine pure_sepConj_elim_left fun hmeta => ?_
      refine Entails.trans (sepConj_mono_left body (btree_hdr_reclaim nodePtr par pIdx?)) ?_
      refine Entails.trans (bupd_frame_r _ body) (bupd_mono ?_)
      refine Entails.trans (Q := ptsToUninit nodePtr 8 ∗ ptsToUninit (nodePtr + 8#64) 2 ∗ body)
        (by sep_perm) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _
        (sepForall_intro fun par' => sepForall_intro fun pIdx' => sepImp_intro ?_))
      rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_u16_eq, btreeNodeDataAt_u16_eq]
      refine Entails.trans (pure_sepConj_intro_left hmeta Entails.rfl) ?_
      dsimp only [body]; sep_perm
  | internal es cs =>
      conv => lhs; rw [rustBTreeNodeAt_internal_eq]
      refine sepExists_elim fun cps => ?_
      conv => lhs; rw [rustBTreeInternalAt_u16_eq, btreeNodeDataAt_u16_eq]
      let body : SepProp :=
        block nodePtr 136 ∗
        ptsToU16 (nodePtr + 10#64) .full (BitVec.ofNat 16 es.length) ∗
        ptsToUninit (nodePtr + 34#64) 6 ∗
        ptsTo (nodePtr + 12#64) .full (u16ListBytes (es.map Prod.fst)) ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (12 + 2 * es.length)) (2 * (BTREE_CAPACITY - es.length)) ∗
        ptsTo (nodePtr + 40#64) .full (usizeListBytes cps) ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (40 + 8 * cps.length)) (8 * (BTREE_MAX_EDGES - cps.length)) ∗
        RustBTreeChildrenAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) nodePtr 0 cps cs
      refine Entails.trans (Q :=
        ⌜cps.length = cs.length ∧ cs.length = es.length + 1 ∧ nodePtr.toNat + 136 ≤ 2 ^ 64⌝ ∗
        ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧ nodePtr.toNat + 40 ≤ 2 ^ 64 ∧
          es.length ≤ BTREE_CAPACITY⌝ ∗
        ((ptsToU64 nodePtr .full par ∗
          (match pIdx? with
           | none => ptsToUninit (nodePtr + 8#64) 2
           | some idx => ptsToU16 (nodePtr + 8#64) .full (BitVec.ofNat 16 idx))) ∗ body))
        (by cases pIdx? <;> dsimp only [body] <;> sep_perm) ?_
      refine pure_sepConj_elim_left fun hmeta1 => pure_sepConj_elim_left fun hmeta2 => ?_
      refine Entails.trans (sepConj_mono_left body (btree_hdr_reclaim nodePtr par pIdx?)) ?_
      refine Entails.trans (bupd_frame_r _ body) (bupd_mono ?_)
      refine Entails.trans (Q := ptsToUninit nodePtr 8 ∗ ptsToUninit (nodePtr + 8#64) 2 ∗ body)
        (by sep_perm) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _
        (sepForall_intro fun par' => sepForall_intro fun pIdx' => sepImp_intro ?_))
      rw [rustBTreeNodeAt_internal_eq]
      refine Entails.trans ?_ (sepExists_intro _ cps)
      rw [rustBTreeInternalAt_u16_eq, btreeNodeDataAt_u16_eq]
      refine Entails.trans (pure_sepConj_intro_left hmeta1 (pure_sepConj_intro_left hmeta2 Entails.rfl)) ?_
      dsimp only [body]; sep_perm

/-- Read the `(parent, parent_idx)` header fields of any `u16` `RustBTreeNodeAt` (leaf or internal)
    while keeping the rest of the node in a closing wand. -/
theorem rustBTreeNodeAt_u16_focus_hdr (block : BitVec 64 → Nat → SepProp)
    (nodePtr par : BitVec 64) (pIdx? : Option Nat) (t : BTreeNode (BitVec 16) Unit) :
    RustBTreeNodeAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) nodePtr par pIdx? t ⊢
      (ptsToU64 nodePtr .full par ∗
       (match pIdx? with
        | none => ptsToUninit (nodePtr + 8#64) 2
        | some idx => ptsToU16 (nodePtr + 8#64) .full (BitVec.ofNat 16 idx)) ∗
       ((ptsToU64 nodePtr .full par ∗
         (match pIdx? with
          | none => ptsToUninit (nodePtr + 8#64) 2
          | some idx => ptsToU16 (nodePtr + 8#64) .full (BitVec.ofNat 16 idx))) -∗
        RustBTreeNodeAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) nodePtr par pIdx? t)) := by
  cases t with
  | leaf es =>
      conv => lhs; rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_u16_eq, btreeNodeDataAt_u16_eq]
      let body : SepProp :=
        block nodePtr 40 ∗
        ptsToU16 (nodePtr + 10#64) .full (BitVec.ofNat 16 es.length) ∗
        ptsToUninit (nodePtr + 34#64) 6 ∗
        ptsTo (nodePtr + 12#64) .full (u16ListBytes (es.map Prod.fst)) ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (12 + 2 * es.length)) (2 * (BTREE_CAPACITY - es.length))
      refine Entails.trans (Q :=
        ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧ nodePtr.toNat + 40 ≤ 2 ^ 64 ∧
          es.length ≤ BTREE_CAPACITY⌝ ∗
        ptsToU64 nodePtr .full par ∗
        (match pIdx? with
         | none => ptsToUninit (nodePtr + 8#64) 2
         | some idx => ptsToU16 (nodePtr + 8#64) .full (BitVec.ofNat 16 idx)) ∗ body)
        (by cases pIdx? <;> dsimp only [body] <;> sep_perm) ?_
      refine pure_sepConj_elim_left fun hmeta => ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
      rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_u16_eq, btreeNodeDataAt_u16_eq]
      refine Entails.trans (pure_sepConj_intro_left hmeta Entails.rfl) ?_
      cases pIdx? <;> dsimp only [body] <;> sep_perm
  | internal es cs =>
      conv => lhs; rw [rustBTreeNodeAt_internal_eq]
      refine sepExists_elim fun cps => ?_
      conv => lhs; rw [rustBTreeInternalAt_u16_eq, btreeNodeDataAt_u16_eq]
      let body : SepProp :=
        block nodePtr 136 ∗
        ptsToU16 (nodePtr + 10#64) .full (BitVec.ofNat 16 es.length) ∗
        ptsToUninit (nodePtr + 34#64) 6 ∗
        ptsTo (nodePtr + 12#64) .full (u16ListBytes (es.map Prod.fst)) ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (12 + 2 * es.length)) (2 * (BTREE_CAPACITY - es.length)) ∗
        ptsTo (nodePtr + 40#64) .full (usizeListBytes cps) ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (40 + 8 * cps.length)) (8 * (BTREE_MAX_EDGES - cps.length)) ∗
        RustBTreeChildrenAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) nodePtr 0 cps cs
      refine Entails.trans (Q :=
        ⌜cps.length = cs.length ∧ cs.length = es.length + 1 ∧ nodePtr.toNat + 136 ≤ 2 ^ 64⌝ ∗
        ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧ nodePtr.toNat + 40 ≤ 2 ^ 64 ∧
          es.length ≤ BTREE_CAPACITY⌝ ∗
        ptsToU64 nodePtr .full par ∗
        (match pIdx? with
         | none => ptsToUninit (nodePtr + 8#64) 2
         | some idx => ptsToU16 (nodePtr + 8#64) .full (BitVec.ofNat 16 idx)) ∗ body)
        (by cases pIdx? <;> dsimp only [body] <;> sep_perm) ?_
      refine pure_sepConj_elim_left fun hmeta1 => pure_sepConj_elim_left fun hmeta2 => ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
      rw [rustBTreeNodeAt_internal_eq]
      refine Entails.trans ?_ (sepExists_intro _ cps)
      rw [rustBTreeInternalAt_u16_eq, btreeNodeDataAt_u16_eq]
      refine Entails.trans (pure_sepConj_intro_left hmeta1 (pure_sepConj_intro_left hmeta2 Entails.rfl)) ?_
      cases pIdx? <;> dsimp only [body] <;> sep_perm

/-- Open/close equality for `RustBTreeZipFrameAt` on `btreeLayoutU16Set` (`136` B, edges at `+40`). -/
theorem rustBTreeZipFrameAt_u16_eq (block : BitVec 64 → Nat → SepProp)
    (parentPtr : BitVec 64) (parentIdx? : Option Nat) (holePtr : BitVec 64)
    (f : BTreeZipPtrFrame (BitVec 16) Unit) :
    RustBTreeZipFrameAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
      parentPtr parentIdx? holePtr f =
    (⌜f.leftChildPtrs.length = f.leftChildren.length ∧
      f.leftChildren.length = f.leftEntries.length ∧
      f.rightChildPtrs.length = f.rightChildren.length ∧
      f.rightChildren.length = f.rightEntries.length ∧
      f.nodePtr.toNat + 136 ≤ 2 ^ 64⌝ ∗
     block f.nodePtr 136 ∗
     BTreeNodeDataAt btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
       f.nodePtr parentPtr parentIdx? (f.leftEntries ++ f.rightEntries) ∗
     ptsTo (f.nodePtr + 40#64) .full (usizeListBytes (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs)) ∗
     ptsToUninit
       (f.nodePtr + BitVec.ofNat 64 (40 + 8 * (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs).length))
       (8 * (BTREE_MAX_EDGES - (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs).length)) ∗
     RustBTreeChildrenAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
       f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
     RustBTreeChildrenAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
       f.nodePtr (f.holeIdx + 1) f.rightChildPtrs f.rightChildren) := by
  by_cases hcap : (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs).length ≤ BTREE_MAX_EDGES
  · unfold RustBTreeZipFrameAt
    have hpad : btreeLayoutU16Set.internalPadOwn f.nodePtr = emp := by
      simp [BTreeNodeLayout.internalPadOwn, btreeLayoutU16Set]
    rw [hpad, rustElemsAt_edges_eq_ptsTo _ _ (by simp [BTREE_MAX_EDGES, BTREE_B] at hcap ⊢; omega)]
    simp only [btreeLayoutU16Set, emp_sepConj]
  · apply Entails.antisymm
    · unfold RustBTreeZipFrameAt
      refine pure_sepConj_elim_left fun ⟨hlp, hlc, hrp, hrc, _⟩ => ?_
      unfold BTreeNodeDataAt
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜f.nodePtr ≠ 0#64 ∧ f.nodePtr.toNat % btreeLayoutU16Set.nodeAlign = 0 ∧
          f.nodePtr.toNat + btreeLayoutU16Set.leafBytes ≤ 2 ^ 64 ∧
          (f.leftEntries ++ f.rightEntries).length ≤ BTREE_CAPACITY⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun hdata => ?_
      exfalso; simp [BTREE_CAPACITY, BTREE_MAX_EDGES, BTREE_B] at hcap hdata; omega
    · refine pure_sepConj_elim_left fun ⟨hlp, hlc, hrp, hrc, _⟩ => ?_
      unfold BTreeNodeDataAt
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜f.nodePtr ≠ 0#64 ∧ f.nodePtr.toNat % btreeLayoutU16Set.nodeAlign = 0 ∧
          f.nodePtr.toNat + btreeLayoutU16Set.leafBytes ≤ 2 ^ 64 ∧
          (f.leftEntries ++ f.rightEntries).length ≤ BTREE_CAPACITY⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun hdata => ?_
      exfalso; simp [BTREE_CAPACITY, BTREE_MAX_EDGES, BTREE_B] at hcap hdata; omega

end VerifiedLibraries.RustStd.Collections

end
