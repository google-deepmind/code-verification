/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Pure.BTreePure
public import VerifiedLibraries.RustStd.Proofs.Pure.BTreeRemovePure

/-!
# Pure Byte-Chunk, Rebalance-Splice, & Zipper Algebra (`VerifiedLibraries.RustStd.Proofs.Pure.BTreeMapZipPure`)

ISA-agnostic pure algebra supporting generic `BTreeMap<K, V>` rebalancing and leaf removal:
1. Fixed-stride raw byte-chunk algebra (`AllLen`, closure, `flatten`, `readSlice`/`writeSlice`).
2. Generic list-splice operations (`bslNew*`, `bsrNew*`, `mtNew*`) matching Rust's
   `BalancingContext::{bulk_steal_left, bulk_steal_right, merge_tracking_child_edge}` with
   length, `AllLen`, `List.zip`, `List.map` (`Prod.fst`/`Prod.snd`), and `flatten` theorems.
3. Exact bridge to `VerifiedLibraries.RustStd.Pure.BTree.{stealFromLeft, stealFromRight,
   mergeNodes, mergeTrackingChildEdge}`.
4. Pure zipper-rebalance `BTreeZipper.plug` preservation (`toList`, `size`, `BTreeSorted`,
   `nodeCount`, `BTreeInv`), tracked-edge index & leaf-split transformations, and leaf-removal
   connection to `btreeRemoveLeafKv` / `removeListKey`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.BTreeMap

open VerifiedLibraries.RustStd.Pure.BTree
open AtomSep.Pure

/-! ## 1. Fixed-Stride Raw Byte-Chunk Algebra (`AllLen`) -/

/-- Every byte chunk in `xs` has fixed byte length `stride`. -/
@[expose] def AllLen (stride : Nat) (xs : List (List (BitVec 8))) : Prop :=
  ∀ b ∈ xs, b.length = stride

theorem allLen_nil (stride : Nat) : AllLen stride [] := fun _ h => by cases h

theorem allLen_cons {stride : Nat} {b : List (BitVec 8)} {xs : List (List (BitVec 8))} :
    AllLen stride (b :: xs) ↔ b.length = stride ∧ AllLen stride xs :=
  ⟨fun h => ⟨h b (List.mem_cons_self ..), fun y hy => h y (List.mem_cons_of_mem _ hy)⟩,
   fun ⟨hb, hxs⟩ y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ hb) (hxs y)⟩

theorem allLen_singleton {stride : Nat} {b : List (BitVec 8)} :
    AllLen stride [b] ↔ b.length = stride := by simp [allLen_cons, allLen_nil]

theorem allLen_append {stride : Nat} {xs ys : List (List (BitVec 8))} :
    AllLen stride (xs ++ ys) ↔ AllLen stride xs ∧ AllLen stride ys :=
  ⟨fun h => ⟨fun b hb => h b (List.mem_append_left _ hb),
             fun b hb => h b (List.mem_append_right _ hb)⟩,
   fun ⟨hx, hy⟩ b hb => (List.mem_append.mp hb).elim (hx b) (hy b)⟩

theorem allLen_take {stride : Nat} {xs : List (List (BitVec 8))} (h : AllLen stride xs) (n : Nat) :
    AllLen stride (xs.take n) := fun b hb => h b (List.mem_of_mem_take hb)

theorem allLen_drop {stride : Nat} {xs : List (List (BitVec 8))} (h : AllLen stride xs) (n : Nat) :
    AllLen stride (xs.drop n) := fun b hb => h b (List.mem_of_mem_drop hb)

theorem allLen_set {stride : Nat} {xs : List (List (BitVec 8))} (h : AllLen stride xs)
    {i : Nat} {v : List (BitVec 8)} (hv : v.length = stride) :
    AllLen stride (xs.set i v) := by
  intro b hb
  rcases List.mem_iff_getElem.mp hb with ⟨j, _, rfl⟩
  by_cases hji : j = i
  · subst hji; simp [hv]
  · simp [List.getElem_set_ne (Ne.symm hji)]; exact h _ (List.getElem_mem _)

theorem allLen_getElem {stride : Nat} {xs : List (List (BitVec 8))} (h : AllLen stride xs)
    {i : Nat} (hi : i < xs.length) : xs[i].length = stride := h _ (List.getElem_mem hi)

theorem allLen_getElem? {stride : Nat} {xs : List (List (BitVec 8))} (h : AllLen stride xs)
    {i : Nat} {b : List (BitVec 8)} (hb : xs[i]? = some b) : b.length = stride :=
  h b (List.mem_of_getElem? hb)

theorem allLen_map_leBytes64 (es : List (BitVec 64)) : AllLen 8 (es.map AsmCore.leBytes64) := by
  intro b hb; rcases List.mem_map.mp hb with ⟨e, _, rfl⟩; exact leBytes64_length e

theorem allLen_flatten_length {stride : Nat} {xs : List (List (BitVec 8))}
    (h : AllLen stride xs) : xs.flatten.length = stride * xs.length := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
      rcases allLen_cons.mp h with ⟨hb, hxs⟩
      simp only [List.flatten_cons, List.length_append, List.length_cons, hb, ih hxs]
      rw [Nat.mul_add, Nat.mul_one]; omega

theorem allLen_flatten_take {stride : Nat} {xs : List (List (BitVec 8))}
    (h : AllLen stride xs) (n : Nat) :
    (xs.take n).flatten = xs.flatten.take (stride * n) := by
  induction xs generalizing n with
  | nil => simp
  | cons b xs ih =>
      cases n with
      | zero => simp
      | succ n =>
          rcases allLen_cons.mp h with ⟨hb, hxs⟩
          have hmul : stride * (n + 1) = stride + stride * n := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
          have htb : b.take (stride + stride * n) = b := List.take_of_length_le (by omega)
          rw [List.take_succ_cons, List.flatten_cons, List.flatten_cons, hmul,
              List.take_append, htb, hb, Nat.add_sub_cancel_left, ih hxs]

theorem allLen_flatten_drop {stride : Nat} {xs : List (List (BitVec 8))}
    (h : AllLen stride xs) (n : Nat) :
    (xs.drop n).flatten = xs.flatten.drop (stride * n) := by
  induction xs generalizing n with
  | nil => simp
  | cons b xs ih =>
      cases n with
      | zero => simp
      | succ n =>
          rcases allLen_cons.mp h with ⟨hb, hxs⟩
          have hmul : stride * (n + 1) = stride + stride * n := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
          rw [List.drop_succ_cons, List.flatten_cons, hmul, List.drop_append]
          simp [hb, ih hxs]

theorem allLen_flatten_append (xs ys : List (List (BitVec 8))) :
    (xs ++ ys).flatten = xs.flatten ++ ys.flatten := List.flatten_append

theorem allLen_flatten_cons (b : List (BitVec 8)) (xs : List (List (BitVec 8))) :
    (b :: xs).flatten = b ++ xs.flatten := List.flatten_cons

theorem allLen_flatten_singleton (b : List (BitVec 8)) : [b].flatten = b := by simp

theorem allLen_flatten_set {stride : Nat} {xs : List (List (BitVec 8))} (h : AllLen stride xs)
    {i : Nat} (hi : i < xs.length) {v : List (BitVec 8)} :
    (xs.set i v).flatten =
      xs.flatten.take (stride * i) ++ v ++ xs.flatten.drop (stride * (i + 1)) := by
  rw [List.set_eq_take_append_cons_drop]
  simp only [hi, ↓reduceIte, List.flatten_append, List.flatten_cons, allLen_flatten_take h i,
      allLen_flatten_drop h (i + 1), List.append_assoc]

theorem allLen_flatten_slice {stride : Nat} {xs : List (List (BitVec 8))}
    (h : AllLen stride xs) (lo count : Nat) :
    (xs.flatten.drop (stride * lo)).take (stride * count) =
      ((xs.drop lo).take count).flatten := by
  rw [← allLen_flatten_drop h lo, ← allLen_flatten_take (allLen_drop h lo) count]

theorem allLen_readSlice {stride : Nat} {xs : List (List (BitVec 8))}
    (h : AllLen stride xs) (lo count : Nat) :
    readSlice xs.flatten (stride * lo) (stride * count) = ((xs.drop lo).take count).flatten :=
  allLen_flatten_slice h lo count

theorem allLen_writeSlice {stride : Nat} {xs ys : List (List (BitVec 8))}
    (hx : AllLen stride xs) (hy : AllLen stride ys) (lo : Nat) :
    writeSlice xs.flatten (stride * lo) ys.flatten =
      (xs.take lo ++ ys ++ xs.drop (lo + ys.length)).flatten := by
  simp only [writeSlice, allLen_flatten_length hy, ← allLen_flatten_take hx lo, ← Nat.mul_add,
      ← allLen_flatten_drop hx (lo + ys.length), List.flatten_append]

/-! ## 2. Generic List-Splice Operations (`bslNew*`, `bsrNew*`, `mtNew*`)

Matches Rust `alloc::collections::btree::node::BalancingContext`:
- `bulk_steal_left(count)` (`stealFromLeft`): steals `count` entries from `left` into `right`.
- `bulk_steal_right(count)` (`stealFromRight`): steals `count` entries from `right` into `left`.
- `merge_tracking_child_edge`: merges `left ++ sep :: right` and removes `parent[idx]` / `pe[idx+1]`.
-/

/-- New left-child entries after `bulk_steal_left(count)` (stealing `count` entries from left). -/
@[expose] def bslNewLeft {α : Type} (l : List α) (count : Nat) : List α := l.take (l.length - count)
/-- New right-child entries after `bulk_steal_left(count)`. -/
@[expose] def bslNewRight {α : Type} (l : List α) (sep : α) (r : List α) (count : Nat) : List α :=
  l.drop (l.length - count + 1) ++ sep :: r
/-- New left-child edges after `bulk_steal_left(count)`. -/
@[expose] def bslNewLeftEdges {α : Type} (le : List α) (count : Nat) : List α := le.take (le.length - count)
/-- New right-child edges after `bulk_steal_left(count)`. -/
@[expose] def bslNewRightEdges {α : Type} (le re : List α) (count : Nat) : List α :=
  le.drop (le.length - count) ++ re

/-- New left-child entries after `bulk_steal_right(count)` (stealing `count` entries from right). -/
@[expose] def bsrNewLeft {α : Type} (l : List α) (sep : α) (r : List α) (count : Nat) : List α :=
  l ++ sep :: r.take (count - 1)
/-- New right-child entries after `bulk_steal_right(count)`. -/
@[expose] def bsrNewRight {α : Type} (r : List α) (count : Nat) : List α := r.drop count
/-- New left-child edges after `bulk_steal_right(count)`. -/
@[expose] def bsrNewLeftEdges {α : Type} (le re : List α) (count : Nat) : List α := le ++ re.take count
/-- New right-child edges after `bulk_steal_right(count)`. -/
@[expose] def bsrNewRightEdges {α : Type} (re : List α) (count : Nat) : List α := re.drop count

/-- New merged-child entries after `merge_tracking_child_edge`. -/
@[expose] def mtNewLeft {α : Type} (l : List α) (sep : α) (r : List α) : List α := l ++ sep :: r
/-- New parent entries after `merge_tracking_child_edge` removes separator `idx`. -/
@[expose] def mtNewParent {α : Type} (p : List α) (idx : Nat) : List α := p.take idx ++ p.drop (idx + 1)
/-- New merged-child edges after `merge_tracking_child_edge`. -/
@[expose] def mtNewLeftEdges {α : Type} (le re : List α) : List α := le ++ re
/-- New parent edges after `merge_tracking_child_edge` removes right-child edge `idx + 1`. -/
@[expose] def mtNewParentEdges {α : Type} (pe : List α) (idx : Nat) : List α :=
  pe.take (idx + 1) ++ pe.drop (idx + 2)

theorem mtNewParent_eq_eraseIdx {α : Type} (p : List α) (idx : Nat) :
    mtNewParent p idx = p.eraseIdx idx := by simp [mtNewParent, List.eraseIdx_eq_take_drop_succ]
theorem mtNewParentEdges_eq_eraseIdx {α : Type} (pe : List α) (idx : Nat) :
    mtNewParentEdges pe idx = pe.eraseIdx (idx + 1) := by
  simp [mtNewParentEdges, List.eraseIdx_eq_take_drop_succ]

/-! ### Length, `AllLen`, `map` (`Prod.fst`/`Prod.snd`), `zip`, & `flatten` Lemmas -/

theorem bslNewLeft_length {α : Type} (l : List α) (c : Nat) :
    (bslNewLeft l c).length = l.length - c := by simp [bslNewLeft]
theorem bslNewRight_length {α : Type} (l : List α) (sep : α) (r : List α) {c : Nat}
    (h1 : 1 ≤ c) (h2 : c ≤ l.length) :
    (bslNewRight l sep r c).length = r.length + c := by simp [bslNewRight]; omega
theorem bslNewLeftEdges_length {α : Type} (le : List α) (c : Nat) :
    (bslNewLeftEdges le c).length = le.length - c := by simp [bslNewLeftEdges]
theorem bslNewRightEdges_length {α : Type} (le re : List α) {c : Nat} (h : c ≤ le.length) :
    (bslNewRightEdges le re c).length = re.length + c := by simp [bslNewRightEdges]; omega
theorem bsrNewLeft_length {α : Type} (l : List α) (sep : α) (r : List α) {c : Nat}
    (h1 : 1 ≤ c) (h2 : c ≤ r.length) :
    (bsrNewLeft l sep r c).length = l.length + c := by simp [bsrNewLeft]; omega
theorem bsrNewRight_length {α : Type} (r : List α) (c : Nat) :
    (bsrNewRight r c).length = r.length - c := by simp [bsrNewRight]
theorem bsrNewLeftEdges_length {α : Type} (le re : List α) {c : Nat} (h : c ≤ re.length) :
    (bsrNewLeftEdges le re c).length = le.length + c := by simp [bsrNewLeftEdges]; omega
theorem bsrNewRightEdges_length {α : Type} (re : List α) (c : Nat) :
    (bsrNewRightEdges re c).length = re.length - c := by simp [bsrNewRightEdges]
theorem mtNewLeft_length {α : Type} (l : List α) (sep : α) (r : List α) :
    (mtNewLeft l sep r).length = l.length + 1 + r.length := by simp [mtNewLeft]; omega
theorem mtNewParent_length {α : Type} (p : List α) {idx : Nat} (h : idx < p.length) :
    (mtNewParent p idx).length = p.length - 1 := by simp [mtNewParent]; omega
theorem mtNewLeftEdges_length {α : Type} (le re : List α) :
    (mtNewLeftEdges le re).length = le.length + re.length := by simp [mtNewLeftEdges]
theorem mtNewParentEdges_length {α : Type} (pe : List α) {idx : Nat} (h : idx + 1 < pe.length) :
    (mtNewParentEdges pe idx).length = pe.length - 1 := by simp [mtNewParentEdges]; omega

theorem allLen_bslNewLeft {s : Nat} {l : List (List (BitVec 8))} (hl : AllLen s l) (c : Nat) :
    AllLen s (bslNewLeft l c) := allLen_take hl _
theorem allLen_bslNewRight {s : Nat} {l r : List (List (BitVec 8))} {sep : List (BitVec 8)}
    (hl : AllLen s l) (hs : sep.length = s) (hr : AllLen s r) (c : Nat) :
    AllLen s (bslNewRight l sep r c) := allLen_append.mpr ⟨allLen_drop hl _, allLen_cons.mpr ⟨hs, hr⟩⟩
theorem allLen_bslNewLeftEdges {s : Nat} {le : List (List (BitVec 8))} (hle : AllLen s le) (c : Nat) :
    AllLen s (bslNewLeftEdges le c) := allLen_take hle _
theorem allLen_bslNewRightEdges {s : Nat} {le re : List (List (BitVec 8))}
    (hle : AllLen s le) (hre : AllLen s re) (c : Nat) :
    AllLen s (bslNewRightEdges le re c) := allLen_append.mpr ⟨allLen_drop hle _, hre⟩
theorem allLen_bsrNewLeft {s : Nat} {l r : List (List (BitVec 8))} {sep : List (BitVec 8)}
    (hl : AllLen s l) (hs : sep.length = s) (hr : AllLen s r) (c : Nat) :
    AllLen s (bsrNewLeft l sep r c) := allLen_append.mpr ⟨hl, allLen_cons.mpr ⟨hs, allLen_take hr _⟩⟩
theorem allLen_bsrNewRight {s : Nat} {r : List (List (BitVec 8))} (hr : AllLen s r) (c : Nat) :
    AllLen s (bsrNewRight r c) := allLen_drop hr _
theorem allLen_bsrNewLeftEdges {s : Nat} {le re : List (List (BitVec 8))}
    (hle : AllLen s le) (hre : AllLen s re) (c : Nat) :
    AllLen s (bsrNewLeftEdges le re c) := allLen_append.mpr ⟨hle, allLen_take hre _⟩
theorem allLen_bsrNewRightEdges {s : Nat} {re : List (List (BitVec 8))} (hre : AllLen s re) (c : Nat) :
    AllLen s (bsrNewRightEdges re c) := allLen_drop hre _
theorem allLen_mtNewLeft {s : Nat} {l r : List (List (BitVec 8))} {sep : List (BitVec 8)}
    (hl : AllLen s l) (hs : sep.length = s) (hr : AllLen s r) :
    AllLen s (mtNewLeft l sep r) := allLen_append.mpr ⟨hl, allLen_cons.mpr ⟨hs, hr⟩⟩
theorem allLen_mtNewParent {s : Nat} {p : List (List (BitVec 8))} (hp : AllLen s p) (idx : Nat) :
    AllLen s (mtNewParent p idx) := allLen_append.mpr ⟨allLen_take hp _, allLen_drop hp _⟩
theorem allLen_mtNewLeftEdges {s : Nat} {le re : List (List (BitVec 8))}
    (hle : AllLen s le) (hre : AllLen s re) :
    AllLen s (mtNewLeftEdges le re) := allLen_append.mpr ⟨hle, hre⟩
theorem allLen_mtNewParentEdges {s : Nat} {pe : List (List (BitVec 8))} (hpe : AllLen s pe) (idx : Nat) :
    AllLen s (mtNewParentEdges pe idx) := allLen_append.mpr ⟨allLen_take hpe _, allLen_drop hpe _⟩

private theorem list_zip_take {α β : Type} (xs : List α) (ys : List β) (n : Nat) :
    (xs.take n).zip (ys.take n) = (xs.zip ys).take n := by
  induction xs generalizing ys n with
  | nil => simp
  | cons _ _ ih => cases ys <;> cases n <;> simp [ih]

private theorem list_zip_drop {α β : Type} (xs : List α) (ys : List β) (n : Nat) :
    (xs.drop n).zip (ys.drop n) = (xs.zip ys).drop n := by
  induction xs generalizing ys n with
  | nil => simp
  | cons _ _ ih => cases ys <;> cases n <;> simp [ih]

theorem map_bslNewLeft {α β : Type} (f : α → β) (l : List α) (c : Nat) :
    (bslNewLeft l c).map f = bslNewLeft (l.map f) c := by simp [bslNewLeft, List.map_take]
theorem map_bslNewRight {α β : Type} (f : α → β) (l : List α) (sep : α) (r : List α) (c : Nat) :
    (bslNewRight l sep r c).map f = bslNewRight (l.map f) (f sep) (r.map f) c := by
  simp [bslNewRight, List.map_drop]
theorem map_bslNewLeftEdges {α β : Type} (f : α → β) (le : List α) (c : Nat) :
    (bslNewLeftEdges le c).map f = bslNewLeftEdges (le.map f) c := by simp [bslNewLeftEdges, List.map_take]
theorem map_bslNewRightEdges {α β : Type} (f : α → β) (le re : List α) (c : Nat) :
    (bslNewRightEdges le re c).map f = bslNewRightEdges (le.map f) (re.map f) c := by
  simp [bslNewRightEdges, List.map_drop]
theorem map_bsrNewLeft {α β : Type} (f : α → β) (l : List α) (sep : α) (r : List α) (c : Nat) :
    (bsrNewLeft l sep r c).map f = bsrNewLeft (l.map f) (f sep) (r.map f) c := by
  simp [bsrNewLeft, List.map_take]
theorem map_bsrNewRight {α β : Type} (f : α → β) (r : List α) (c : Nat) :
    (bsrNewRight r c).map f = bsrNewRight (r.map f) c := by simp [bsrNewRight, List.map_drop]
theorem map_bsrNewLeftEdges {α β : Type} (f : α → β) (le re : List α) (c : Nat) :
    (bsrNewLeftEdges le re c).map f = bsrNewLeftEdges (le.map f) (re.map f) c := by
  simp [bsrNewLeftEdges, List.map_take]
theorem map_bsrNewRightEdges {α β : Type} (f : α → β) (re : List α) (c : Nat) :
    (bsrNewRightEdges re c).map f = bsrNewRightEdges (re.map f) c := by
  simp [bsrNewRightEdges, List.map_drop]
theorem map_mtNewLeft {α β : Type} (f : α → β) (l : List α) (sep : α) (r : List α) :
    (mtNewLeft l sep r).map f = mtNewLeft (l.map f) (f sep) (r.map f) := by simp [mtNewLeft]
theorem map_mtNewParent {α β : Type} (f : α → β) (p : List α) (idx : Nat) :
    (mtNewParent p idx).map f = mtNewParent (p.map f) idx := by
  simp [mtNewParent, List.map_take, List.map_drop]
theorem map_mtNewLeftEdges {α β : Type} (f : α → β) (le re : List α) :
    (mtNewLeftEdges le re).map f = mtNewLeftEdges (le.map f) (re.map f) := by simp [mtNewLeftEdges]
theorem map_mtNewParentEdges {α β : Type} (f : α → β) (pe : List α) (idx : Nat) :
    (mtNewParentEdges pe idx).map f = mtNewParentEdges (pe.map f) idx := by
  simp [mtNewParentEdges, List.map_take, List.map_drop]

theorem bslNewLeft_map_fst {K V : Type} (l : List (K × V)) (c : Nat) :
    (bslNewLeft l c).map Prod.fst = bslNewLeft (l.map Prod.fst) c := map_bslNewLeft Prod.fst l c
theorem bslNewLeft_map_snd {K V : Type} (l : List (K × V)) (c : Nat) :
    (bslNewLeft l c).map Prod.snd = bslNewLeft (l.map Prod.snd) c := map_bslNewLeft Prod.snd l c
theorem bslNewRight_map_fst {K V : Type} (l : List (K × V)) (s : K × V) (r : List (K × V)) (c : Nat) :
    (bslNewRight l s r c).map Prod.fst = bslNewRight (l.map Prod.fst) s.1 (r.map Prod.fst) c :=
  map_bslNewRight Prod.fst l s r c
theorem bslNewRight_map_snd {K V : Type} (l : List (K × V)) (s : K × V) (r : List (K × V)) (c : Nat) :
    (bslNewRight l s r c).map Prod.snd = bslNewRight (l.map Prod.snd) s.2 (r.map Prod.snd) c :=
  map_bslNewRight Prod.snd l s r c
theorem bsrNewLeft_map_fst {K V : Type} (l : List (K × V)) (s : K × V) (r : List (K × V)) (c : Nat) :
    (bsrNewLeft l s r c).map Prod.fst = bsrNewLeft (l.map Prod.fst) s.1 (r.map Prod.fst) c :=
  map_bsrNewLeft Prod.fst l s r c
theorem bsrNewLeft_map_snd {K V : Type} (l : List (K × V)) (s : K × V) (r : List (K × V)) (c : Nat) :
    (bsrNewLeft l s r c).map Prod.snd = bsrNewLeft (l.map Prod.snd) s.2 (r.map Prod.snd) c :=
  map_bsrNewLeft Prod.snd l s r c
theorem bsrNewRight_map_fst {K V : Type} (r : List (K × V)) (c : Nat) :
    (bsrNewRight r c).map Prod.fst = bsrNewRight (r.map Prod.fst) c := map_bsrNewRight Prod.fst r c
theorem bsrNewRight_map_snd {K V : Type} (r : List (K × V)) (c : Nat) :
    (bsrNewRight r c).map Prod.snd = bsrNewRight (r.map Prod.snd) c := map_bsrNewRight Prod.snd r c
theorem mtNewLeft_map_fst {K V : Type} (l : List (K × V)) (s : K × V) (r : List (K × V)) :
    (mtNewLeft l s r).map Prod.fst = mtNewLeft (l.map Prod.fst) s.1 (r.map Prod.fst) :=
  map_mtNewLeft Prod.fst l s r
theorem mtNewLeft_map_snd {K V : Type} (l : List (K × V)) (s : K × V) (r : List (K × V)) :
    (mtNewLeft l s r).map Prod.snd = mtNewLeft (l.map Prod.snd) s.2 (r.map Prod.snd) :=
  map_mtNewLeft Prod.snd l s r
theorem mtNewParent_map_fst {K V : Type} (p : List (K × V)) (idx : Nat) :
    (mtNewParent p idx).map Prod.fst = mtNewParent (p.map Prod.fst) idx := map_mtNewParent Prod.fst p idx
theorem mtNewParent_map_snd {K V : Type} (p : List (K × V)) (idx : Nat) :
    (mtNewParent p idx).map Prod.snd = mtNewParent (p.map Prod.snd) idx := map_mtNewParent Prod.snd p idx

theorem zip_bslNewLeft {α β : Type} {la : List α} {lb : List β} (h : la.length = lb.length) (c : Nat) :
    (bslNewLeft la c).zip (bslNewLeft lb c) = bslNewLeft (la.zip lb) c := by
  simp only [bslNewLeft, list_zip_take, List.length_zip, h, Nat.min_self]
theorem zip_bslNewRight {α β : Type} {la ra : List α} {lb rb : List β} {sa : α} {sb : β}
    (hl : la.length = lb.length) (c : Nat) :
    (bslNewRight la sa ra c).zip (bslNewRight lb sb rb c) =
      bslNewRight (la.zip lb) (sa, sb) (ra.zip rb) c := by
  simp only [bslNewRight, hl]
  rw [List.zip_append (by simp [hl]), List.zip_cons_cons, list_zip_drop, List.length_zip, hl, Nat.min_self]
theorem zip_bslNewLeftEdges {α β : Type} {la : List α} {lb : List β}
    (h : la.length = lb.length) (c : Nat) :
    (bslNewLeftEdges la c).zip (bslNewLeftEdges lb c) = bslNewLeftEdges (la.zip lb) c := by
  simp only [bslNewLeftEdges, list_zip_take, List.length_zip, h, Nat.min_self]
theorem zip_bslNewRightEdges {α β : Type} {la ra : List α} {lb rb : List β}
    (hl : la.length = lb.length) (c : Nat) :
    (bslNewRightEdges la ra c).zip (bslNewRightEdges lb rb c) =
      bslNewRightEdges (la.zip lb) (ra.zip rb) c := by
  simp only [bslNewRightEdges, hl]
  rw [List.zip_append (by simp [hl]), list_zip_drop, List.length_zip, hl, Nat.min_self]
theorem zip_bsrNewLeft {α β : Type} {la ra : List α} {lb rb : List β} {sa : α} {sb : β}
    (hl : la.length = lb.length) (c : Nat) :
    (bsrNewLeft la sa ra c).zip (bsrNewLeft lb sb rb c) =
      bsrNewLeft (la.zip lb) (sa, sb) (ra.zip rb) c := by
  simp only [bsrNewLeft]; rw [List.zip_append hl, List.zip_cons_cons, list_zip_take]
theorem zip_bsrNewRight {α β : Type} (ra : List α) (rb : List β) (c : Nat) :
    (bsrNewRight ra c).zip (bsrNewRight rb c) = bsrNewRight (ra.zip rb) c := by
  simp only [bsrNewRight, list_zip_drop]
theorem zip_bsrNewLeftEdges {α β : Type} {la ra : List α} {lb rb : List β}
    (hl : la.length = lb.length) (c : Nat) :
    (bsrNewLeftEdges la ra c).zip (bsrNewLeftEdges lb rb c) =
      bsrNewLeftEdges (la.zip lb) (ra.zip rb) c := by
  simp only [bsrNewLeftEdges]; rw [List.zip_append hl, list_zip_take]
theorem zip_bsrNewRightEdges {α β : Type} (ra : List α) (rb : List β) (c : Nat) :
    (bsrNewRightEdges ra c).zip (bsrNewRightEdges rb c) = bsrNewRightEdges (ra.zip rb) c := by
  simp only [bsrNewRightEdges, list_zip_drop]
theorem zip_mtNewLeft {α β : Type} {la ra : List α} {lb rb : List β} {sa : α} {sb : β}
    (hl : la.length = lb.length) :
    (mtNewLeft la sa ra).zip (mtNewLeft lb sb rb) = mtNewLeft (la.zip lb) (sa, sb) (ra.zip rb) := by
  simp only [mtNewLeft]; rw [List.zip_append hl, List.zip_cons_cons]
theorem zip_mtNewParent {α β : Type} {pa : List α} {pb : List β}
    (hp : pa.length = pb.length) (idx : Nat) :
    (mtNewParent pa idx).zip (mtNewParent pb idx) = mtNewParent (pa.zip pb) idx := by
  simp only [mtNewParent]; rw [List.zip_append (by simp [hp]), list_zip_take, list_zip_drop]
theorem zip_mtNewLeftEdges {α β : Type} {la ra : List α} {lb rb : List β}
    (hl : la.length = lb.length) :
    (mtNewLeftEdges la ra).zip (mtNewLeftEdges lb rb) = mtNewLeftEdges (la.zip lb) (ra.zip rb) :=
  List.zip_append hl
theorem zip_mtNewParentEdges {α β : Type} {pa : List α} {pb : List β}
    (hp : pa.length = pb.length) (idx : Nat) :
    (mtNewParentEdges pa idx).zip (mtNewParentEdges pb idx) = mtNewParentEdges (pa.zip pb) idx := by
  simp only [mtNewParentEdges]; rw [List.zip_append (by simp [hp]), list_zip_take, list_zip_drop]

theorem flatten_bslNewLeft {s : Nat} {l : List (List (BitVec 8))} (hl : AllLen s l) (c : Nat) :
    (bslNewLeft l c).flatten = l.flatten.take (s * (l.length - c)) := allLen_flatten_take hl _
theorem flatten_bslNewRight {s : Nat} {l r : List (List (BitVec 8))} {sep : List (BitVec 8)}
    (hl : AllLen s l) (c : Nat) :
    (bslNewRight l sep r c).flatten = l.flatten.drop (s * (l.length - c + 1)) ++ sep ++ r.flatten := by
  simp [bslNewRight, allLen_flatten_drop hl, List.append_assoc]
theorem flatten_bslNewLeftEdges {s : Nat} {le : List (List (BitVec 8))} (hle : AllLen s le) (c : Nat) :
    (bslNewLeftEdges le c).flatten = le.flatten.take (s * (le.length - c)) := allLen_flatten_take hle _
theorem flatten_bslNewRightEdges {s : Nat} {le re : List (List (BitVec 8))}
    (hle : AllLen s le) (c : Nat) :
    (bslNewRightEdges le re c).flatten = le.flatten.drop (s * (le.length - c)) ++ re.flatten := by
  simp [bslNewRightEdges, allLen_flatten_drop hle]
theorem flatten_bsrNewLeft {s : Nat} {l r : List (List (BitVec 8))} {sep : List (BitVec 8)}
    (hr : AllLen s r) (c : Nat) :
    (bsrNewLeft l sep r c).flatten = l.flatten ++ sep ++ r.flatten.take (s * (c - 1)) := by
  simp [bsrNewLeft, allLen_flatten_take hr, List.append_assoc]
theorem flatten_bsrNewRight {s : Nat} {r : List (List (BitVec 8))} (hr : AllLen s r) (c : Nat) :
    (bsrNewRight r c).flatten = r.flatten.drop (s * c) := allLen_flatten_drop hr _
theorem flatten_bsrNewLeftEdges {s : Nat} {le re : List (List (BitVec 8))}
    (hre : AllLen s re) (c : Nat) :
    (bsrNewLeftEdges le re c).flatten = le.flatten ++ re.flatten.take (s * c) := by
  simp [bsrNewLeftEdges, allLen_flatten_take hre]
theorem flatten_bsrNewRightEdges {s : Nat} {re : List (List (BitVec 8))}
    (hre : AllLen s re) (c : Nat) :
    (bsrNewRightEdges re c).flatten = re.flatten.drop (s * c) := allLen_flatten_drop hre _
theorem flatten_mtNewLeft (l r : List (List (BitVec 8))) (sep : List (BitVec 8)) :
    (mtNewLeft l sep r).flatten = l.flatten ++ sep ++ r.flatten := by simp [mtNewLeft, List.append_assoc]
theorem flatten_mtNewParent {s : Nat} {p : List (List (BitVec 8))} (hp : AllLen s p) (idx : Nat) :
    (mtNewParent p idx).flatten = p.flatten.take (s * idx) ++ p.flatten.drop (s * (idx + 1)) := by
  simp [mtNewParent, allLen_flatten_take hp, allLen_flatten_drop hp]
theorem flatten_mtNewLeftEdges (le re : List (List (BitVec 8))) :
    (mtNewLeftEdges le re).flatten = le.flatten ++ re.flatten := List.flatten_append
theorem flatten_mtNewParentEdges {s : Nat} {pe : List (List (BitVec 8))}
    (hpe : AllLen s pe) (idx : Nat) :
    (mtNewParentEdges pe idx).flatten =
      pe.flatten.take (s * (idx + 1)) ++ pe.flatten.drop (s * (idx + 2)) := by
  simp [mtNewParentEdges, allLen_flatten_take hpe, allLen_flatten_drop hpe]

/-! ## 3. Bridge to `BTreePure` & `BTreeRemovePure` -/

theorem stealFromLeft_leaf_eq_bsl {K V : Type} {es1 es2 : List (K × V)} {sep : K × V}
    {count : Nat} (h1 : 1 ≤ count) (h2 : count ≤ es1.length) :
    stealFromLeft count (.leaf es1) sep (.leaf es2) =
      some (.leaf (bslNewLeft es1 count), es1[es1.length - count]'(by omega),
            .leaf (bslNewRight es1 sep es2 count)) := by
  have hne : ¬ (count = 0 ∨ es1.length < count) := by omega
  have hget : es1[es1.length - count]? = some (es1[es1.length - count]'(by omega)) :=
    List.getElem?_eq_getElem (by omega)
  simp [stealFromLeft, hne, hget, bslNewLeft, bslNewRight]

theorem stealFromLeft_internal_eq_bsl {K V : Type}
    {es1 es2 : List (K × V)} {cs1 cs2 : List (BTreeNode K V)} {sep : K × V}
    {count : Nat} (h1 : 1 ≤ count) (h2 : count ≤ es1.length) (hcs1 : cs1.length = es1.length + 1) :
    stealFromLeft count (.internal es1 cs1) sep (.internal es2 cs2) =
      some (.internal (bslNewLeft es1 count) (bslNewLeftEdges cs1 count),
            es1[es1.length - count]'(by omega),
            .internal (bslNewRight es1 sep es2 count) (bslNewRightEdges cs1 cs2 count)) := by
  have hne : ¬ (count = 0 ∨ es1.length < count) := by omega
  have hget : es1[es1.length - count]? = some (es1[es1.length - count]'(by omega)) :=
    List.getElem?_eq_getElem (by omega)
  have hidx : cs1.length - count = es1.length - count + 1 := by omega
  simp [stealFromLeft, hne, hget, bslNewLeft, bslNewRight, bslNewLeftEdges, bslNewRightEdges, hidx]

theorem stealFromRight_leaf_eq_bsr {K V : Type} {es1 es2 : List (K × V)} {sep : K × V}
    {count : Nat} (h1 : 1 ≤ count) (h2 : count ≤ es2.length) :
    stealFromRight count (.leaf es1) sep (.leaf es2) =
      some (.leaf (bsrNewLeft es1 sep es2 count), es2[count - 1]'(by omega),
            .leaf (bsrNewRight es2 count)) := by
  have hne : count ≠ 0 := by omega
  have hget : es2[count - 1]? = some (es2[count - 1]'(by omega)) :=
    List.getElem?_eq_getElem (by omega)
  simp [stealFromRight, hne, hget, bsrNewLeft, bsrNewRight]

theorem stealFromRight_internal_eq_bsr {K V : Type}
    {es1 es2 : List (K × V)} {cs1 cs2 : List (BTreeNode K V)} {sep : K × V}
    {count : Nat} (h1 : 1 ≤ count) (h2 : count ≤ es2.length) :
    stealFromRight count (.internal es1 cs1) sep (.internal es2 cs2) =
      some (.internal (bsrNewLeft es1 sep es2 count) (bsrNewLeftEdges cs1 cs2 count),
            es2[count - 1]'(by omega),
            .internal (bsrNewRight es2 count) (bsrNewRightEdges cs2 count)) := by
  have hne : count ≠ 0 := by omega
  have hget : es2[count - 1]? = some (es2[count - 1]'(by omega)) :=
    List.getElem?_eq_getElem (by omega)
  simp [stealFromRight, hne, hget, bsrNewLeft, bsrNewRight, bsrNewLeftEdges, bsrNewRightEdges]

theorem mergeNodes_leaf_eq_mt {K V : Type} (es1 es2 : List (K × V)) (sep : K × V) :
    mergeNodes (.leaf es1) sep (.leaf es2) = some (.leaf (mtNewLeft es1 sep es2)) := rfl

theorem mergeNodes_internal_eq_mt {K V : Type} (es1 es2 : List (K × V))
    (cs1 cs2 : List (BTreeNode K V)) (sep : K × V) :
    mergeNodes (.internal es1 cs1) sep (.internal es2 cs2) =
      some (.internal (mtNewLeft es1 sep es2) (mtNewLeftEdges cs1 cs2)) := rfl

theorem mergeTrackingChildEdge_leaf_eq_mt {K V : Type} (es1 es2 : List (K × V)) (sep : K × V)
    (isRight : Bool) (childIdx : Nat) :
    mergeTrackingChildEdge (.leaf es1) sep (.leaf es2) isRight childIdx =
      some (.leaf (mtNewLeft es1 sep es2),
            if isRight then es1.length + 1 + childIdx else childIdx) := by
  simp [mergeTrackingChildEdge, mergeNodes, mtNewLeft, BTreeNode.keys, BTreeNode.entries]

theorem mergeTrackingChildEdge_internal_eq_mt {K V : Type} (es1 es2 : List (K × V))
    (cs1 cs2 : List (BTreeNode K V)) (sep : K × V) (isRight : Bool) (childIdx : Nat) :
    mergeTrackingChildEdge (.internal es1 cs1) sep (.internal es2 cs2) isRight childIdx =
      some (.internal (mtNewLeft es1 sep es2) (mtNewLeftEdges cs1 cs2),
            if isRight then es1.length + 1 + childIdx else childIdx) := by
  simp [mergeTrackingChildEdge, mergeNodes, mtNewLeft, mtNewLeftEdges,
        BTreeNode.keys, BTreeNode.entries]

theorem mtNewParent_split {α : Type} (lEs rEs : List α) (sep : α) :
    mtNewParent (lEs ++ sep :: rEs) lEs.length = lEs ++ rEs := by
  simp [mtNewParent, List.drop_append]

theorem mtNewParentEdges_split_set {α : Type} (lCs rCs : List α) (left right merged : α) :
    (mtNewParentEdges (lCs ++ left :: right :: rCs) lCs.length).set lCs.length merged =
      lCs ++ merged :: rCs := by
  have h1 : mtNewParentEdges (lCs ++ left :: right :: rCs) lCs.length = lCs ++ left :: rCs := by
    simp only [mtNewParentEdges]
    have htk : (lCs ++ left :: right :: rCs).take (lCs.length + 1) = lCs ++ [left] := by
      rw [List.take_append, List.take_of_length_le (by omega)]; simp [Nat.add_sub_cancel_left]
    have hdp : (lCs ++ left :: right :: rCs).drop (lCs.length + 2) = rCs := by
      rw [List.drop_append]; simp
    rw [htk, hdp, List.append_assoc]; rfl
  rw [h1, List.set_append]; simp

/-! ## 4. Pure Zipper-Rebalance & Tracked-Edge Theorems -/

private theorem interleaveEntries_repack {K V : Type}
    (lEs rEs : List (K × V)) (sep : K × V)
    (lCs : List (List (K × V))) (a b : List (K × V)) (rCs : List (List (K × V)))
    (hl : lCs.length = lEs.length) :
    interleaveEntries (lEs ++ sep :: rEs) (lCs ++ a :: b :: rCs) =
      interleaveEntries lEs (lCs ++ [[]]) ++ (a ++ sep :: b) ++
        interleaveEntries rEs ([] :: rCs) := by
  have hre : lCs ++ a :: b :: rCs = (lCs ++ [a]) ++ (b :: rCs) := by simp [List.append_assoc]
  rw [hre, interleaveEntries_merge lEs rEs sep (lCs ++ [a]) (b :: rCs) (by simp [hl])]
  have hL := interleaveEntries_split_hole lEs [] lCs a [] hl
  have hR := interleaveEntries_split_hole [] rEs [] b rCs rfl
  simp only [List.append_nil, List.nil_append, interleaveEntries] at hL hR
  rw [hL, hR]; simp [List.append_assoc]

private theorem zipper_plug_congr {K V : Type} (ord : StrictOrder K)
    {z : BTreeZipper K V} {p p' : BTreeNode K V}
    (hz : ∀ g ∈ z, g.leftChildren.length = g.leftEntries.length) (hp : p'.toList = p.toList) :
    (BTreeZipper.plug z p').toList = (BTreeZipper.plug z p).toList ∧
    (BTreeZipper.plug z p').size = (BTreeZipper.plug z p).size ∧
    (BTreeSorted ord (BTreeZipper.plug z p) → BTreeSorted ord (BTreeZipper.plug z p')) := by
  have htl : (BTreeZipper.plug z p').toList = (BTreeZipper.plug z p).toList := by
    rw [BTreeZipper.toList_plug z p' hz, BTreeZipper.toList_plug z p hz, hp]
  exact ⟨htl, by simp [BTreeNode.size, htl], fun hs => by simpa [BTreeSorted, htl] using hs⟩

private theorem nodeCount_mergeNodes {K V : Type} {left right merged : BTreeNode K V} {sep : K × V}
    (hm : mergeNodes left sep right = some merged) :
    merged.nodeCount + 1 = left.nodeCount + right.nodeCount := by
  cases left <;> cases right <;> simp [mergeNodes] at hm
  · subst hm; simp
  · subst hm; simp [List.sum_append]; omega

private theorem nodeCount_stealFromLeft {K V : Type} {k : Nat}
    {left right left' right' : BTreeNode K V} {sep sep' : K × V}
    (hs : stealFromLeft k left sep right = some (left', sep', right')) :
    left'.nodeCount + right'.nodeCount = left.nodeCount + right.nodeCount := by
  cases left with
  | leaf es1 =>
      cases right with
      | leaf es2 =>
          simp only [stealFromLeft] at hs; split at hs; · cases hs
          split at hs; · cases hs
          simp only [Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, _, rfl⟩; simp
      | internal _ _ => simp [stealFromLeft] at hs
  | internal es1 cs1 =>
      cases right with
      | leaf _ => simp [stealFromLeft] at hs
      | internal es2 cs2 =>
          simp only [stealFromLeft] at hs; split at hs; · cases hs
          split at hs; · cases hs
          simp only [Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, _, rfl⟩
          have hsum : ((cs1.take (es1.length - k + 1)).map BTreeNode.nodeCount).sum +
              ((cs1.drop (es1.length - k + 1)).map BTreeNode.nodeCount).sum =
              (cs1.map BTreeNode.nodeCount).sum := by
            rw [← List.sum_append, ← List.map_append, List.take_append_drop]
          simp only [BTreeNode.nodeCount_internal, List.map_append, List.sum_append]; omega

private theorem nodeCount_stealFromRight {K V : Type} {k : Nat}
    {left right left' right' : BTreeNode K V} {sep sep' : K × V}
    (hs : stealFromRight k left sep right = some (left', sep', right')) :
    left'.nodeCount + right'.nodeCount = left.nodeCount + right.nodeCount := by
  cases left with
  | leaf es1 =>
      cases right with
      | leaf es2 =>
          simp only [stealFromRight] at hs; split at hs; · cases hs
          split at hs; · cases hs
          simp only [Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, _, rfl⟩; simp
      | internal _ _ => simp [stealFromRight] at hs
  | internal es1 cs1 =>
      cases right with
      | leaf _ => simp [stealFromRight] at hs
      | internal es2 cs2 =>
          simp only [stealFromRight] at hs; split at hs; · cases hs
          split at hs; · cases hs
          simp only [Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, _, rfl⟩
          have hsum : ((cs2.take k).map BTreeNode.nodeCount).sum +
              ((cs2.drop k).map BTreeNode.nodeCount).sum = (cs2.map BTreeNode.nodeCount).sum := by
            rw [← List.sum_append, ← List.map_append, List.take_append_drop]
          simp only [BTreeNode.nodeCount_internal, List.map_append, List.sum_append]; omega

/-- Lift any `toList`-preserving zipper transformation with valid lengths and heights to `BTreeInv`. -/
theorem zipper_inv_of_toList {K V : Type} (ord : StrictOrder K) {h : Nat}
    {z z' : BTreeZipper K V} {c c' : BTreeNode K V}
    (hLenZ' : BTreeZipper.LenWf z') (hHeightZ' : BTreeZipper.HeightWf h z')
    (hLenC' : if z'.isEmpty then BTreeLenWf true c' else BTreeLenWf false c')
    (hHeightC' : BTreeHeightWf h c')
    (hSort : BTreeSorted ord (BTreeZipper.plug z c))
    (htoList : (BTreeZipper.plug z' c').toList = (BTreeZipper.plug z c).toList) :
    BTreeInv ord true (h + z'.length) (BTreeZipper.plug z' c') :=
  ⟨BTreeZipper.lenWf_plug z' c' hLenZ' hLenC',
   BTreeZipper.heightWf_plug z' h c' hHeightZ' hHeightC',
   by simpa [BTreeSorted, htoList] using hSort⟩

/-- Rebalancing a child with its left sibling via `stealFromLeft` at frame `f` preserves
    `BTreeZipper.plug`'s `toList`, `size`, `BTreeSorted`, and `nodeCount`. -/
theorem zipper_stealFromLeft_plug {K V : Type} (ord : StrictOrder K)
    {z : BTreeZipper K V} {lEs rEs : List (K × V)} {sep sep' : K × V}
    {lCs rCs : List (BTreeNode K V)} {leftSib child left' child' : BTreeNode K V} {k : Nat}
    (hz : ∀ g ∈ z, g.leftChildren.length = g.leftEntries.length) (hl : lCs.length = lEs.length)
    (hcsL : match leftSib with | .leaf _ => True | .internal es cs => cs.length = es.length + 1)
    (hs : stealFromLeft k leftSib sep child = some (left', sep', child')) :
    let f  : BTreeZipFrame K V := ⟨lEs ++ [sep], rEs, lCs ++ [leftSib], rCs⟩
    let f' : BTreeZipFrame K V := ⟨lEs ++ [sep'], rEs, lCs ++ [left'], rCs⟩
    (BTreeZipper.plug (f' :: z) child').toList = (BTreeZipper.plug (f :: z) child).toList ∧
    (BTreeZipper.plug (f' :: z) child').size = (BTreeZipper.plug (f :: z) child).size ∧
    (BTreeSorted ord (BTreeZipper.plug (f :: z) child) →
      BTreeSorted ord (BTreeZipper.plug (f' :: z) child')) ∧
    (BTreeZipper.plug (f' :: z) child').nodeCount = (BTreeZipper.plug (f :: z) child).nodeCount := by
  intro f f'
  have hf : (f'.plug child').toList = (f.plug child).toList := by
    simp only [f, f', BTreeZipFrame.plug, List.append_assoc, List.singleton_append,
               BTreeNode.toList_internal, List.map_append, List.map_cons]
    rw [interleaveEntries_repack lEs rEs sep' (lCs.map BTreeNode.toList) left'.toList child'.toList
          (rCs.map BTreeNode.toList) (by simp [hl]),
        interleaveEntries_repack lEs rEs sep (lCs.map BTreeNode.toList) leftSib.toList child.toList
          (rCs.map BTreeNode.toList) (by simp [hl]),
        stealFromLeft_toList hs (by cases leftSib <;> exact hcsL)]
  have ⟨h1, h2, h3⟩ := zipper_plug_congr ord hz hf
  refine ⟨h1, h2, h3, ?_⟩
  simp only [BTreeZipper.plug, BTreeZipper.nodeCount_plug, BTreeZipFrame.plug,
             BTreeNode.nodeCount_internal, f, f', List.append_assoc, List.singleton_append,
             List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  have hnc := nodeCount_stealFromLeft hs; omega

/-- Rebalancing a child with its right sibling via `stealFromRight` at frame `f` preserves
    `BTreeZipper.plug`'s `toList`, `size`, `BTreeSorted`, and `nodeCount`. -/
theorem zipper_stealFromRight_plug {K V : Type} (ord : StrictOrder K)
    {z : BTreeZipper K V} {lEs rEs : List (K × V)} {sep sep' : K × V}
    {lCs rCs : List (BTreeNode K V)} {child rightSib child' right' : BTreeNode K V} {k : Nat}
    (hz : ∀ g ∈ z, g.leftChildren.length = g.leftEntries.length) (hl : lCs.length = lEs.length)
    (hcsL : match child with | .leaf _ => True | .internal es cs => cs.length = es.length + 1)
    (hcsR : match rightSib with | .leaf _ => True | .internal es cs => cs.length = es.length + 1)
    (hs : stealFromRight k child sep rightSib = some (child', sep', right')) :
    let f  : BTreeZipFrame K V := ⟨lEs, sep :: rEs, lCs, rightSib :: rCs⟩
    let f' : BTreeZipFrame K V := ⟨lEs, sep' :: rEs, lCs, right' :: rCs⟩
    (BTreeZipper.plug (f' :: z) child').toList = (BTreeZipper.plug (f :: z) child).toList ∧
    (BTreeZipper.plug (f' :: z) child').size = (BTreeZipper.plug (f :: z) child).size ∧
    (BTreeSorted ord (BTreeZipper.plug (f :: z) child) →
      BTreeSorted ord (BTreeZipper.plug (f' :: z) child')) ∧
    (BTreeZipper.plug (f' :: z) child').nodeCount = (BTreeZipper.plug (f :: z) child).nodeCount := by
  intro f f'
  have hf : (f'.plug child').toList = (f.plug child).toList := by
    simp only [f, f', BTreeZipFrame.plug, BTreeNode.toList_internal, List.map_append, List.map_cons]
    rw [interleaveEntries_repack lEs rEs sep' (lCs.map BTreeNode.toList) child'.toList right'.toList
          (rCs.map BTreeNode.toList) (by simp [hl]),
        interleaveEntries_repack lEs rEs sep (lCs.map BTreeNode.toList) child.toList rightSib.toList
          (rCs.map BTreeNode.toList) (by simp [hl]),
        stealFromRight_toList hs (by cases child <;> exact hcsL) (by cases rightSib <;> exact hcsR)]
  have ⟨h1, h2, h3⟩ := zipper_plug_congr ord hz hf
  refine ⟨h1, h2, h3, ?_⟩
  simp only [BTreeZipper.plug, BTreeZipper.nodeCount_plug, BTreeZipFrame.plug,
             BTreeNode.nodeCount_internal, f, f', List.map_append, List.map_cons,
             List.sum_append, List.sum_cons]
  have hnc := nodeCount_stealFromRight hs; omega

/-- Merging a child with its left sibling at frame `f` preserves `BTreeZipper.plug`'s `toList`,
    `size`, and `BTreeSorted`, and reduces `nodeCount` by `1`. -/
theorem zipper_merge_left_plug {K V : Type} (ord : StrictOrder K)
    {z : BTreeZipper K V} {lEs rEs : List (K × V)} {sep : K × V}
    {lCs rCs : List (BTreeNode K V)} {leftSib child merged : BTreeNode K V}
    (hz : ∀ g ∈ z, g.leftChildren.length = g.leftEntries.length) (hl : lCs.length = lEs.length)
    (hcsL : match leftSib with | .leaf _ => True | .internal es cs => cs.length = es.length + 1)
    (hm : mergeNodes leftSib sep child = some merged) :
    let f  : BTreeZipFrame K V := ⟨lEs ++ [sep], rEs, lCs ++ [leftSib], rCs⟩
    let f' : BTreeZipFrame K V := ⟨lEs, rEs, lCs, rCs⟩
    (BTreeZipper.plug (f' :: z) merged).toList = (BTreeZipper.plug (f :: z) child).toList ∧
    (BTreeZipper.plug (f' :: z) merged).size = (BTreeZipper.plug (f :: z) child).size ∧
    (BTreeSorted ord (BTreeZipper.plug (f :: z) child) →
      BTreeSorted ord (BTreeZipper.plug (f' :: z) merged)) ∧
    (BTreeZipper.plug (f' :: z) merged).nodeCount + 1 = (BTreeZipper.plug (f :: z) child).nodeCount := by
  intro f f'
  have hf : (f'.plug merged).toList = (f.plug child).toList := by
    simp only [f, f', BTreeZipFrame.plug, List.append_assoc, List.singleton_append,
               BTreeNode.toList_internal, List.map_append, List.map_cons]
    rw [interleaveEntries_split_hole lEs rEs (lCs.map BTreeNode.toList) merged.toList
          (rCs.map BTreeNode.toList) (by simp [hl]),
        interleaveEntries_repack lEs rEs sep (lCs.map BTreeNode.toList) leftSib.toList child.toList
          (rCs.map BTreeNode.toList) (by simp [hl]),
        mergeNodes_toList hm (by cases leftSib <;> exact hcsL)]
  have ⟨h1, h2, h3⟩ := zipper_plug_congr ord hz hf
  refine ⟨h1, h2, h3, ?_⟩
  simp only [BTreeZipper.plug, BTreeZipper.nodeCount_plug, BTreeZipFrame.plug,
             BTreeNode.nodeCount_internal, f, f', List.append_assoc, List.singleton_append,
             List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  have hnc := nodeCount_mergeNodes hm; omega

/-- Merging a child with its right sibling at frame `f` preserves `BTreeZipper.plug`'s `toList`,
    `size`, and `BTreeSorted`, and reduces `nodeCount` by `1`. -/
theorem zipper_merge_right_plug {K V : Type} (ord : StrictOrder K)
    {z : BTreeZipper K V} {lEs rEs : List (K × V)} {sep : K × V}
    {lCs rCs : List (BTreeNode K V)} {child rightSib merged : BTreeNode K V}
    (hz : ∀ g ∈ z, g.leftChildren.length = g.leftEntries.length) (hl : lCs.length = lEs.length)
    (hcsL : match child with | .leaf _ => True | .internal es cs => cs.length = es.length + 1)
    (hm : mergeNodes child sep rightSib = some merged) :
    let f  : BTreeZipFrame K V := ⟨lEs, sep :: rEs, lCs, rightSib :: rCs⟩
    let f' : BTreeZipFrame K V := ⟨lEs, rEs, lCs, rCs⟩
    (BTreeZipper.plug (f' :: z) merged).toList = (BTreeZipper.plug (f :: z) child).toList ∧
    (BTreeZipper.plug (f' :: z) merged).size = (BTreeZipper.plug (f :: z) child).size ∧
    (BTreeSorted ord (BTreeZipper.plug (f :: z) child) →
      BTreeSorted ord (BTreeZipper.plug (f' :: z) merged)) ∧
    (BTreeZipper.plug (f' :: z) merged).nodeCount + 1 = (BTreeZipper.plug (f :: z) child).nodeCount := by
  intro f f'
  have hf : (f'.plug merged).toList = (f.plug child).toList := by
    simp only [f, f', BTreeZipFrame.plug, BTreeNode.toList_internal, List.map_append, List.map_cons]
    rw [interleaveEntries_split_hole lEs rEs (lCs.map BTreeNode.toList) merged.toList
          (rCs.map BTreeNode.toList) (by simp [hl]),
        interleaveEntries_repack lEs rEs sep (lCs.map BTreeNode.toList) child.toList rightSib.toList
          (rCs.map BTreeNode.toList) (by simp [hl]),
        mergeNodes_toList hm (by cases child <;> exact hcsL)]
  have ⟨h1, h2, h3⟩ := zipper_plug_congr ord hz hf
  refine ⟨h1, h2, h3, ?_⟩
  simp only [BTreeZipper.plug, BTreeZipper.nodeCount_plug, BTreeZipFrame.plug,
             BTreeNode.nodeCount_internal, f, f', List.map_append, List.map_cons,
             List.sum_append, List.sum_cons]
  have hnc := nodeCount_mergeNodes hm; omega

/-- Tracked-edge index map for `bulk_steal_left(count)`: maps `(isRight, trackedIdx)` inside
    `(left, right)` (with `left.entries.length = lLen`) to `(isRight', newIdx)` in `(left', right')`. -/
@[expose] def stealFromLeftTrackEdge (lLen count : Nat) (isRight : Bool) (trackedIdx : Nat) :
    Bool × Nat :=
  if isRight then (true, trackedIdx + count)
  else if trackedIdx ≤ lLen - count then (false, trackedIdx)
  else (true, trackedIdx - (lLen - count + 1))

/-- Tracked-edge index map for `bulk_steal_right(count)`: maps `(isRight, trackedIdx)` inside
    `(left, right)` (with `left.entries.length = lLen`) to `(isRight', newIdx)` in `(left', right')`. -/
@[expose] def stealFromRightTrackEdge (lLen count : Nat) (isRight : Bool) (trackedIdx : Nat) :
    Bool × Nat :=
  if isRight then
    if trackedIdx < count then (false, lLen + 1 + trackedIdx) else (true, trackedIdx - count)
  else (false, trackedIdx)

/-- Internal child-edge tracking across `stealFromLeft`: preserves the tracked child subtree. -/
theorem stealFromLeft_track_internal_child {K V : Type}
    {es1 : List (K × V)} {cs1 cs2 : List (BTreeNode K V)}
    {count : Nat} {isRight : Bool} {trackedIdx : Nat}
    (h1 : 1 ≤ count) (h2 : count ≤ es1.length) (hcs1 : cs1.length = es1.length + 1)
    (hbound : if isRight then trackedIdx < cs2.length else trackedIdx < cs1.length) :
    let (isR', idx') := stealFromLeftTrackEdge es1.length count isRight trackedIdx
    (if isR' then (bslNewRightEdges cs1 cs2 count)[idx']? else (bslNewLeftEdges cs1 count)[idx']?) =
      (if isRight then cs2[trackedIdx]? else cs1[trackedIdx]?) := by
  have hsplit : cs1.length - count = es1.length - count + 1 := by omega
  cases isRight
  · simp only [Bool.false_eq_true, ↓reduceIte] at hbound
    by_cases hle : trackedIdx ≤ es1.length - count
    · simp only [stealFromLeftTrackEdge, Bool.false_eq_true, ↓reduceIte, hle, bslNewLeftEdges, hsplit]
      rw [List.getElem?_take_of_lt (by omega)]
    · simp only [stealFromLeftTrackEdge, Bool.false_eq_true, ↓reduceIte, hle, bslNewRightEdges, hsplit]
      have hdl : (cs1.drop (es1.length - count + 1)).length = count := by simp [hcs1]; omega
      rw [List.getElem?_append_left (by omega), List.getElem?_drop]; congr 1; omega
  · simp only [stealFromLeftTrackEdge, ↓reduceIte, bslNewRightEdges, hsplit]
    have hdl : (cs1.drop (es1.length - count + 1)).length = count := by simp [hcs1]; omega
    rw [List.getElem?_append_right (by omega), hdl]; congr 1; omega

/-- Internal child-edge tracking across `stealFromRight`: preserves the tracked child subtree. -/
theorem stealFromRight_track_internal_child {K V : Type}
    {es1 : List (K × V)} {cs1 cs2 : List (BTreeNode K V)}
    {count : Nat} {isRight : Bool} {trackedIdx : Nat}
    (hcs1 : cs1.length = es1.length + 1)
    (hbound : if isRight then trackedIdx < cs2.length else trackedIdx < cs1.length) :
    let (isR', idx') := stealFromRightTrackEdge es1.length count isRight trackedIdx
    (if isR' then (bsrNewRightEdges cs2 count)[idx']? else (bsrNewLeftEdges cs1 cs2 count)[idx']?) =
      (if isRight then cs2[trackedIdx]? else cs1[trackedIdx]?) := by
  cases isRight
  · simp only [Bool.false_eq_true, ↓reduceIte] at hbound
    simp only [stealFromRightTrackEdge, Bool.false_eq_true, ↓reduceIte, bsrNewLeftEdges]
    rw [List.getElem?_append_left hbound]
  · simp only [↓reduceIte] at hbound
    by_cases hlt : trackedIdx < count
    · simp only [stealFromRightTrackEdge, ↓reduceIte, hlt, Bool.false_eq_true, bsrNewLeftEdges]
      rw [List.getElem?_append_right (by omega), hcs1, Nat.add_sub_cancel_left,
          List.getElem?_take_of_lt hlt]
    · simp only [stealFromRightTrackEdge, ↓reduceIte, hlt, bsrNewRightEdges]
      rw [List.getElem?_drop]; congr 1; omega

/-- Leaf edge-split tracking across `mergeTrackingChildEdge`: splitting `merged` at `newIdx`
    preserves the exact in-order prefix and suffix around the tracked edge. -/
theorem mergeTrackingChildEdge_leaf_edge_split {K V : Type}
    (es1 es2 : List (K × V)) (sep : K × V) (isRight : Bool) (trackedIdx : Nat)
    (hbound : if isRight then trackedIdx ≤ es2.length else trackedIdx ≤ es1.length) :
    let merged := mtNewLeft es1 sep es2
    let newIdx := if isRight then es1.length + 1 + trackedIdx else trackedIdx
    (merged.take newIdx, merged.drop newIdx) =
      if isRight then (es1 ++ sep :: es2.take trackedIdx, es2.drop trackedIdx)
      else (es1.take trackedIdx, es1.drop trackedIdx ++ sep :: es2) := by
  cases isRight
  · simp only [Bool.false_eq_true, ↓reduceIte] at hbound ⊢
    simp only [mtNewLeft, List.take_append_of_le_length hbound, List.drop_append]
    have h0 : trackedIdx - es1.length = 0 := by omega
    simp [h0]
  · simp only [↓reduceIte] at hbound ⊢
    simp only [mtNewLeft, List.take_append, List.drop_append]
    have htk1 : es1.take (es1.length + 1 + trackedIdx) = es1 := List.take_of_length_le (by omega)
    have hdp1 : es1.drop (es1.length + 1 + trackedIdx) = [] := List.drop_of_length_le (by omega)
    have hsub : es1.length + 1 + trackedIdx - es1.length = trackedIdx + 1 := by omega
    simp [htk1, hdp1, hsub]

/-- Leaf edge-split tracking across `bulk_steal_left(count)` for `trackedIdx` in the right leaf. -/
theorem stealFromLeft_leaf_edge_split {K V : Type}
    (es1 es2 : List (K × V)) (sep : K × V) {count trackedIdx : Nat}
    (h1 : 1 ≤ count) (h2 : count ≤ es1.length) :
    let newRight := bslNewRight es1 sep es2 count
    newRight.take (trackedIdx + count) =
      es1.drop (es1.length - count + 1) ++ sep :: es2.take trackedIdx ∧
    newRight.drop (trackedIdx + count) = es2.drop trackedIdx := by
  have hdl : (es1.drop (es1.length - count + 1)).length = count - 1 := by simp; omega
  have hsub : trackedIdx + count - (count - 1) = trackedIdx + 1 := by omega
  constructor
  · simp only [bslNewRight, List.take_append, hdl]; rw [List.take_of_length_le (by omega), hsub]; rfl
  · simp only [bslNewRight, List.drop_append, hdl]; rw [List.drop_of_length_le (by omega), List.nil_append, hsub]; rfl

/-- Leaf edge-split tracking across `bulk_steal_right(count)` for `trackedIdx` in the left leaf. -/
theorem stealFromRight_leaf_edge_split {K V : Type}
    (es1 es2 : List (K × V)) (sep : K × V) {count trackedIdx : Nat}
    (hbound : trackedIdx ≤ es1.length) :
    let newLeft := bsrNewLeft es1 sep es2 count
    newLeft.take trackedIdx = es1.take trackedIdx ∧
    newLeft.drop trackedIdx = es1.drop trackedIdx ++ sep :: es2.take (count - 1) := by
  simp only [bsrNewLeft, List.take_append_of_le_length hbound, List.drop_append]
  have h0 : trackedIdx - es1.length = 0 := by omega
  simp [h0]

/-- Removing entry `idx` from focused leaf `es` in zipper `z` yields `removeListKey` on the
    plugged tree's in-order entry list. -/
theorem zipper_leaf_eraseIdx_removeListKey {K V : Type} (ord : StrictOrder K)
    {z : BTreeZipper K V} {es : List (K × V)} {idx : Nat} {k : K} {v : V}
    (hzLen : ∀ f ∈ z, f.leftChildren.length = f.leftEntries.length)
    (hSort : BTreeSorted ord (BTreeZipper.plug z (.leaf es)))
    (hget : es[idx]? = some (k, v)) :
    (BTreeZipper.plug z (.leaf (es.eraseIdx idx))).toList =
      removeListKey ord (BTreeZipper.plug z (.leaf es)).toList k ∧
    BTreeZipper.leftToList z ++ es.take idx ++ es.drop (idx + 1) ++ BTreeZipper.rightToList z =
      removeListKey ord (BTreeZipper.plug z (.leaf es)).toList k := by
  have hlt : idx < es.length := (List.getElem?_eq_some_iff.mp hget).1
  have hPlugSort := hSort; unfold BTreeSorted at hPlugSort
  rw [BTreeZipper.toList_plug z (.leaf es) hzLen, BTreeNode.toList_leaf,
      List.map_append, List.map_append, listStrictSorted_split, listStrictSorted_split] at hPlugSort
  have hkMem : k ∈ es.map Prod.fst := List.mem_map.mpr ⟨(k, v), List.mem_of_getElem? hget, rfl⟩
  have hLeftNone : lookupList ord (BTreeZipper.leftToList z) k = none :=
    lookupList_none_of_all_lt ord fun p hp => hPlugSort.1.2.2 p.1 (List.mem_map_of_mem hp) k hkMem
  have hEraseEq : es.eraseIdx idx = removeListKey ord es k :=
    (removeListKey_eraseIdx ord hPlugSort.1.2.1 hget).symm
  have hEsSome : lookupList ord es k = some v := by
    have h1 := List.take_append_drop idx es
    rw [List.drop_eq_getElem_cons hlt, (List.getElem?_eq_some_iff.mp hget).2] at h1
    have hsortEs := hPlugSort.1.2.1
    rw [← h1, List.map_append, List.map_cons, listStrictSorted_append_cons] at hsortEs
    rw [← h1, lookupList_append,
        lookupList_none_of_all_lt ord fun p hp => hsortEs.2.2.1 p.1 (List.mem_map_of_mem hp)]
    simp [lookupList, ord.cmp_refl]
  have h1 : (BTreeZipper.plug z (.leaf (es.eraseIdx idx))).toList =
      removeListKey ord (BTreeZipper.plug z (.leaf es)).toList k := by
    rw [BTreeZipper.toList_plug z (.leaf (es.eraseIdx idx)) hzLen,
        BTreeZipper.toList_plug z (.leaf es) hzLen, BTreeNode.toList_leaf, BTreeNode.toList_leaf,
        hEraseEq, List.append_assoc, ← removeListKey_append_of_some_left ord hEsSome,
        ← removeListKey_append_of_none_left ord hLeftNone, List.append_assoc]
  have h2 : BTreeZipper.leftToList z ++ es.take idx ++ es.drop (idx + 1) ++
      BTreeZipper.rightToList z = (BTreeZipper.plug z (.leaf (es.eraseIdx idx))).toList := by
    rw [BTreeZipper.toList_plug z (.leaf (es.eraseIdx idx)) hzLen,
        BTreeNode.toList_leaf, List.eraseIdx_eq_take_drop_succ]
    simp [List.append_assoc]
  exact ⟨h1, h2.trans h1⟩

/-- Any root `r'` whose in-order list equals the post-removal list of `z` agrees with
    `BTreeRemovePure.btreeRemoveLeafKv` and `removeListKey` on `toList`, `size`, and `lookupList`. -/
theorem btreeRemoveLeafKv_of_rebalance_toList {K V : Type} (ord : StrictOrder K)
    {z : BTreeZipper K V} {es : List (K × V)} {idx : Nat} {k : K} {v : V} {r' : BTreeRoot K V}
    (hLenZ : BTreeZipper.LenWf z) (hHeightZ : BTreeZipper.ExactHeight 0 z)
    (hLenL : if z.isEmpty then BTreeLenWf true (.leaf es) else BTreeLenWf false (.leaf es))
    (hSort : BTreeSorted ord (BTreeZipper.plug z (.leaf es)))
    (hget : es[idx]? = some (k, v))
    (htoList : r'.toList = (BTreeZipper.plug z (.leaf (es.eraseIdx idx))).toList) :
    r'.toList = removeListKey ord (BTreeZipper.plug z (.leaf es)).toList k ∧
    r'.toList = (btreeRemoveLeafKv z es idx).toList ∧
    r'.size + 1 = (BTreeZipper.plug z (.leaf es)).size ∧
    lookupList ord r'.toList k = none ∧
    ∀ k2, k2 ≠ k → lookupList ord r'.toList k2 =
      lookupList ord (BTreeZipper.plug z (.leaf es)).toList k2 := by
  have hzLen : ∀ f ∈ z, f.leftChildren.length = f.leftEntries.length :=
    fun f hf => (BTreeZipper.frame_lengths_of_lenWf hLenZ f hf).1
  have h1 := (zipper_leaf_eraseIdx_removeListKey ord hzLen hSort hget).1
  have hrem := btreeRemoveLeafKv_toList ord hLenZ hHeightZ hLenL hSort hget
  have hsz := btreeRemoveLeafKv_size hLenZ hHeightZ hLenL hget
  have htl_rem : r'.toList = removeListKey ord (BTreeZipper.plug z (.leaf es)).toList k :=
    htoList.trans h1
  have htl_eq : r'.toList = (btreeRemoveLeafKv z es idx).toList := htl_rem.trans hrem.symm
  refine ⟨htl_rem, htl_eq, by simpa [BTreeRoot.size, htl_eq] using hsz, ?_, ?_⟩
  · rw [htl_rem]; exact lookupList_removeListKey_self ord hSort k
  · intro k2 hne; rw [htl_rem]; exact lookupList_removeListKey_ne ord _ hne

end VerifiedLibraries.RustStd.BTreeMap
