/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Pure
public import VerifiedLibraries.RustStd.Proofs.Pure.BTreePure
public import VerifiedLibraries.RustStd.Proofs.Pure.BTreeMapZipPure

/-!
# Pure Insert, Split, Lexicographic Key-Order, & Subtree-Clone Theory (`BTreeMapInsertPure`)

ISA-free, layout-parametric pure theory extending `VerifiedLibraries.RustStd.Pure.BTree` and
`VerifiedLibraries.RustStd.Proofs.Pure.BTreeMapZipPure` for generic `BTreeMap<K, V>` insertion,
node splitting, key-collision overwrite, and recursive subtree cloning:

1. Fixed-stride raw byte-chunk insert (`listInsertAt`), overwrite (`listOverwriteAt` / `List.set`),
   shift-right `writeSlice` equations, and parametric 11-entry split-and-insert algebra
   (`splitInsertEntries`, `splitInsertEdges`, `splitInsertMidEntries`, `splitInsertMidEdges`).
2. Pure `BTreeNode`/`BTreeZipper` insertion, leaf/internal split, new-root height growth,
   `nodeCount` accounting (`ascendInsertAllocCount`), exponential size lower bounds
   (`5 * 6 ^ h ≤ t.size`, `h < 32`, `z.length < 64`), key-collision overwrite, and
   lexicographic byte-list `StrictOrder` (`lexBytesOrder`) connected to `memcmp` + length tiebreak.
3. Layout-parametric recursive subtree-cloning theory: `BTreeSameShape`, `btreeCloneNodeSizes` /
   `btreeCloneNodeSizesList`, `BTreeUniformHeight`, and incremental internal-node `toList` /
   `flatten` step lemmas.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.BTreeMap

open VerifiedLibraries.RustStd.Pure.BTree
open AtomSep.Pure

private theorem list_zip_take {α β : Type} :
    ∀ (n : Nat) (la : List α) (lb : List β), (la.take n).zip (lb.take n) = (la.zip lb).take n
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | _ + 1, _ :: _, [] => by simp
  | n + 1, _ :: as, _ :: bs => by simp [list_zip_take n as bs]

private theorem list_zip_drop {α β : Type} :
    ∀ (n : Nat) (la : List α) (lb : List β), (la.drop n).zip (lb.drop n) = (la.zip lb).drop n
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | _ + 1, _ :: _, [] => by simp
  | n + 1, _ :: as, _ :: bs => by simp [list_zip_drop n as bs]

private theorem list_set_eq_take_cons_drop {α : Type} :
    ∀ (xs : List α) (i : Nat) (v : α),
      i < xs.length → xs.set i v = xs.take i ++ v :: xs.drop (i + 1)
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, i + 1, v, h => by
    simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    rw [list_set_eq_take_cons_drop xs i v (by simp at h; omega)]

private theorem nat_compare_self (a : Nat) : compare a a = .eq := by
  simp [compare, compareOfLessAndEq]

private theorem nat_compare_eq_lt {a b : Nat} : compare a b = .lt ↔ a < b := by
  simp only [compare, compareOfLessAndEq]
  by_cases h1 : a < b
  · simp [h1]
  · by_cases h2 : a = b <;> simp [h1, h2]

private theorem nat_compare_eq_eq {a b : Nat} : compare a b = .eq ↔ a = b := by
  simp only [compare, compareOfLessAndEq]
  by_cases h1 : a < b
  · simp [h1]; omega
  · by_cases h2 : a = b <;> simp [h1, h2]

private theorem nat_compare_eq_gt {a b : Nat} : compare a b = .gt ↔ b < a := by
  simp only [compare, compareOfLessAndEq]
  by_cases h1 : a < b
  · simp [h1]; omega
  · by_cases h2 : a = b
    · simp [h2]
    · simp [h1, h2]; omega

public section

/-! ## Section 1: Raw Byte-Chunk Insert, Overwrite, Shift-Right, & Split Algebra -/

/-- Insert `x` into `xs` at position `idx` (clamped to `xs.length`). -/
@[expose] def listInsertAt {α : Type} (xs : List α) (idx : Nat) (x : α) : List α :=
  xs.take idx ++ x :: xs.drop idx

/-- Overwrite slot `idx` of `xs` with `x` (alias for `List.set`). -/
@[expose] def listOverwriteAt {α : Type} (xs : List α) (idx : Nat) (x : α) : List α :=
  xs.set idx x

theorem listInsertAt_length {α : Type} (xs : List α) (idx : Nat) (x : α)
    (hidx : idx ≤ xs.length) : (listInsertAt xs idx x).length = xs.length + 1 := by
  simp only [listInsertAt, List.length_append, List.length_cons, List.length_take, List.length_drop]; omega

theorem listInsertAt_getElem_lt {α : Type} (xs : List α) {idx j : Nat} (x : α)
    (hj : j < idx) (hidx : idx ≤ xs.length) :
    (listInsertAt xs idx x)[j]'(by rw [listInsertAt_length xs idx x hidx]; omega) = xs[j]'(by omega) := by
  have htl : (xs.take idx).length = idx := by simp [List.length_take]; omega
  simp only [listInsertAt]; rw [List.getElem_append_left (by omega)]; exact List.getElem_take

theorem listInsertAt_getElem_eq {α : Type} (xs : List α) {idx : Nat} (x : α)
    (hidx : idx ≤ xs.length) :
    (listInsertAt xs idx x)[idx]'(by rw [listInsertAt_length xs idx x hidx]; omega) = x := by
  have htl : (xs.take idx).length = idx := by simp [List.length_take]; omega
  simp only [listInsertAt]; rw [List.getElem_append_right (by omega)]; simp [htl]

theorem listInsertAt_getElem_gt {α : Type} (xs : List α) {idx j : Nat} (x : α)
    (hj : idx < j) (hjLen : j ≤ xs.length) :
    (listInsertAt xs idx x)[j]'(by rw [listInsertAt_length xs idx x (by omega)]; omega) =
      xs[j - 1]'(by omega) := by
  have htl : (xs.take idx).length = idx := by simp [List.length_take]; omega
  simp only [listInsertAt]; rw [List.getElem_append_right (by omega)]
  have hsub : j - (xs.take idx).length = (j - idx - 1) + 1 := by omega
  simp only [hsub, List.getElem_cons_succ, List.getElem_drop]; congr 1; omega

theorem allLen_listInsertAt {s : Nat} {xs : List (List (BitVec 8))} {x : List (BitVec 8)}
    (hxs : AllLen s xs) (hx : x.length = s) (idx : Nat) : AllLen s (listInsertAt xs idx x) := by
  rw [listInsertAt, allLen_append, allLen_cons]; exact ⟨allLen_take hxs idx, hx, allLen_drop hxs idx⟩

theorem map_listInsertAt {α β : Type} (f : α → β) (xs : List α) (idx : Nat) (x : α) :
    (listInsertAt xs idx x).map f = listInsertAt (xs.map f) idx (f x) := by
  simp [listInsertAt, List.map_take, List.map_drop]

theorem listInsertAt_map_fst {K V : Type} (xs : List (K × V)) (idx : Nat) (kv : K × V) :
    (listInsertAt xs idx kv).map Prod.fst = listInsertAt (xs.map Prod.fst) idx kv.1 :=
  map_listInsertAt Prod.fst xs idx kv

theorem listInsertAt_map_snd {K V : Type} (xs : List (K × V)) (idx : Nat) (kv : K × V) :
    (listInsertAt xs idx kv).map Prod.snd = listInsertAt (xs.map Prod.snd) idx kv.2 :=
  map_listInsertAt Prod.snd xs idx kv

theorem zip_listInsertAt {α β : Type} {la : List α} {lb : List β}
    (hlen : la.length = lb.length) (idx : Nat) (a : α) (b : β) :
    (listInsertAt la idx a).zip (listInsertAt lb idx b) = listInsertAt (la.zip lb) idx (a, b) := by
  simp only [listInsertAt]
  rw [List.zip_append (by simp [List.length_take, hlen]), List.zip_cons_cons, list_zip_take, list_zip_drop]

theorem flatten_listInsertAt {s : Nat} {xs : List (List (BitVec 8))}
    (hxs : AllLen s xs) (idx : Nat) (x : List (BitVec 8)) :
    (listInsertAt xs idx x).flatten = xs.flatten.take (s * idx) ++ x ++ xs.flatten.drop (s * idx) := by
  simp only [listInsertAt, List.flatten_append, List.flatten_cons, List.append_assoc]
  rw [allLen_flatten_take hxs idx, allLen_flatten_drop hxs idx]

theorem allLen_flatten_take_succ {s : Nat} {xs : List (List (BitVec 8))}
    (_hxs : AllLen s xs) {i : Nat} (hi : i < xs.length) :
    (xs.take (i + 1)).flatten = (xs.take i).flatten ++ xs[i] := by
  rw [List.take_succ_eq_append_getElem hi, List.flatten_append, allLen_flatten_singleton]

theorem writeSlice_shiftRight_direct_pad {s : Nat} {xs : List (List (BitVec 8))}
    {x pad : List (BitVec 8)} {idx : Nat}
    (hxs : AllLen s xs) (hx : x.length = s) (hidx : idx ≤ xs.length) (hpad : s ≤ pad.length) :
    writeSlice (writeSlice (xs.flatten ++ pad) (s * (idx + 1)) (xs.drop idx).flatten) (s * idx) x =
      (listInsertAt xs idx x).flatten ++ pad.drop s := by
  have hfl : xs.flatten.length = s * xs.length := allLen_flatten_length hxs
  have hdropLen : (xs.drop idx).flatten.length = s * (xs.length - idx) := by
    rw [allLen_flatten_length (allLen_drop hxs idx), List.length_drop]
  have hmul : s * (idx + 1) + s * (xs.length - idx) = s * xs.length + s := by
    have : (idx + 1) + (xs.length - idx) = xs.length + 1 := by omega
    rw [← Nat.mul_add, this, Nat.mul_add, Nat.mul_one]
  have h1Len : ((xs.flatten ++ pad).take (s * (idx + 1))).length = s * (idx + 1) := by
    rw [List.length_take, List.length_append, hfl]
    exact Nat.min_eq_left (by have := Nat.mul_le_mul_left s hidx; rw [Nat.mul_add, Nat.mul_one]; omega)
  have hstep1 :
      writeSlice (xs.flatten ++ pad) (s * (idx + 1)) (xs.drop idx).flatten =
        (xs.flatten ++ pad).take (s * (idx + 1)) ++ (xs.drop idx).flatten ++ pad.drop s := by
    unfold writeSlice
    have hdz : xs.flatten.drop (s * xs.length + s) = [] := List.drop_of_length_le (by omega)
    rw [hdropLen, hmul, List.drop_append, hfl, hdz, List.nil_append,
      show s * xs.length + s - s * xs.length = s by omega]
  rw [hstep1]; unfold writeSlice
  have htake2 : ((xs.flatten ++ pad).take (s * (idx + 1)) ++ (xs.drop idx).flatten ++ pad.drop s).take
      (s * idx) = xs.flatten.take (s * idx) := by
    rw [List.append_assoc, List.take_append_of_le_length (by
      rw [h1Len]; exact Nat.mul_le_mul_left s (Nat.le_succ idx)),
      List.take_take, Nat.min_eq_left (Nat.mul_le_mul_left s (Nat.le_succ idx)),
      List.take_append_of_le_length (by rw [hfl]; exact Nat.mul_le_mul_left s hidx)]
  have hdrop2 : ((xs.flatten ++ pad).take (s * (idx + 1)) ++ (xs.drop idx).flatten ++ pad.drop s).drop
      (s * idx + x.length) = (xs.drop idx).flatten ++ pad.drop s := by
    have hsum : s * idx + x.length = s * (idx + 1) := by rw [hx, Nat.mul_add, Nat.mul_one]
    have hdz2 : ((xs.flatten ++ pad).take (s * (idx + 1))).drop (s * (idx + 1)) = [] :=
      List.drop_of_length_le (by omega)
    rw [hsum, List.append_assoc, List.drop_append, h1Len, hdz2, List.nil_append, Nat.sub_self, List.drop_zero]
  rw [htake2, hdrop2, flatten_listInsertAt hxs idx x, allLen_flatten_drop hxs idx]
  simp [List.append_assoc]

theorem writeSlice_shiftRight_insert_pad {s : Nat} {xs : List (List (BitVec 8))}
    {x pad : List (BitVec 8)} {idx : Nat}
    (hxs : AllLen s xs) (hx : x.length = s) (hidx : idx ≤ xs.length) (hpad : s ≤ pad.length) :
    writeSlice
      (writeSlice (xs.flatten ++ pad) (s * (idx + 1))
        (readSlice (xs.flatten ++ pad) (s * idx) (s * (xs.length - idx))))
      (s * idx) x = (listInsertAt xs idx x).flatten ++ pad.drop s := by
  have hfl : xs.flatten.length = s * xs.length := allLen_flatten_length hxs
  have hle : s * idx + s * (xs.length - idx) ≤ xs.flatten.length := by
    rw [hfl, ← Nat.mul_add]; exact Nat.mul_le_mul_left s (by omega)
  rw [readSlice_append_left hle, allLen_readSlice hxs idx (xs.length - idx),
    List.take_of_length_le (by simp [List.length_drop])]
  exact writeSlice_shiftRight_direct_pad hxs hx hidx hpad

theorem readSlice_shiftRight_insert {s : Nat} {xs : List (List (BitVec 8))}
    {x buf : List (BitVec 8)} {idx : Nat}
    (hxs : AllLen s xs) (hx : x.length = s) (hidx : idx ≤ xs.length)
    (hbufLen : s * (xs.length + 1) ≤ buf.length)
    (hprefix : buf.take (s * xs.length) = xs.flatten) :
    readSlice
      (writeSlice
        (writeSlice buf (s * (idx + 1)) (readSlice buf (s * idx) (s * (xs.length - idx))))
        (s * idx) x)
      0 (s * (xs.length + 1)) = (listInsertAt xs idx x).flatten := by
  have hsplit : buf = xs.flatten ++ buf.drop (s * xs.length) := by rw [← hprefix, List.take_append_drop]
  have hpadLen : s ≤ (buf.drop (s * xs.length)).length := by
    rw [List.length_drop]; have : s * (xs.length + 1) = s * xs.length + s := by rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [hsplit, writeSlice_shiftRight_insert_pad hxs hx hidx hpadLen]
  have hlenIns : (listInsertAt xs idx x).flatten.length = s * (xs.length + 1) := by
    rw [allLen_flatten_length (allLen_listInsertAt hxs hx idx), listInsertAt_length xs idx x hidx]
  rw [readSlice_append_left (by omega), ← hlenIns, readSlice_full]

theorem allLen_listOverwriteAt {s : Nat} {xs : List (List (BitVec 8))} {x : List (BitVec 8)}
    (hxs : AllLen s xs) (hx : x.length = s) (idx : Nat) : AllLen s (listOverwriteAt xs idx x) :=
  allLen_set hxs hx

theorem allLen_writeSlice_set {s : Nat} {xs : List (List (BitVec 8))} {x : List (BitVec 8)}
    {idx : Nat} (hxs : AllLen s xs) (hx : x.length = s) (hidx : idx < xs.length) :
    writeSlice xs.flatten (s * idx) x = (xs.set idx x).flatten := by
  unfold writeSlice; rw [allLen_flatten_set hxs hidx, hx, Nat.mul_add, Nat.mul_one]

theorem allLen_writeSlice_set_pad {s : Nat} {xs : List (List (BitVec 8))}
    {x pad : List (BitVec 8)} {idx : Nat}
    (hxs : AllLen s xs) (hx : x.length = s) (hidx : idx < xs.length) :
    writeSlice (xs.flatten ++ pad) (s * idx) x = (xs.set idx x).flatten ++ pad := by
  have hfit : s * idx + x.length ≤ xs.flatten.length := by
    rw [allLen_flatten_length hxs, hx, ← Nat.mul_succ]; exact Nat.mul_le_mul_left s hidx
  rw [writeSlice_append_left hfit, allLen_writeSlice_set hxs hx hidx]

theorem readSlice_writeSlice_set {s : Nat} {xs : List (List (BitVec 8))}
    {x buf : List (BitVec 8)} {idx : Nat}
    (hxs : AllLen s xs) (hx : x.length = s) (hidx : idx < xs.length)
    (hprefix : buf.take (s * xs.length) = xs.flatten) :
    readSlice (writeSlice buf (s * idx) x) 0 (s * xs.length) = (xs.set idx x).flatten := by
  have hsplit : buf = xs.flatten ++ buf.drop (s * xs.length) := by rw [← hprefix, List.take_append_drop]
  rw [hsplit, allLen_writeSlice_set_pad hxs hx hidx]
  have hlen : (xs.set idx x).flatten.length = s * xs.length := by
    rw [allLen_flatten_length (allLen_set hxs hx), List.length_set]
  rw [readSlice_append_left (by omega), ← hlen, readSlice_full]

theorem allLen_readSlice_slot {s : Nat} {xs : List (List (BitVec 8))}
    (hxs : AllLen s xs) {idx : Nat} (hidx : idx < xs.length) :
    readSlice xs.flatten (s * idx) s = xs[idx] := by
  have h1 := allLen_readSlice hxs idx 1
  rw [Nat.mul_one] at h1
  rw [h1, List.drop_eq_getElem_cons hidx, List.take_succ_cons, List.take_zero, allLen_flatten_singleton]

/-- Canonical Rust 11-entry split parameters `(goRight, splitIdx, insIdx)` for `idx ≤ 11`. -/
@[expose] def btreeSplitParams11 (idx : Nat) : Bool × Nat × Nat :=
  if idx < 5 then (false, 4, idx)
  else if idx = 5 then (false, 5, 5)
  else if idx = 6 then (true, 5, 0)
  else (true, 6, idx - 7)

/-- Parametric split-then-insert on an entry list (`keys`, `vals`, or `K × V` pairs). -/
@[expose] def splitInsertEntries {α : Type} (goRight : Bool) (splitIdx insIdx : Nat)
    (xs : List α) (x : α) : List α × List α :=
  if goRight then (xs.take splitIdx, listInsertAt (xs.drop (splitIdx + 1)) insIdx x)
  else (listInsertAt (xs.take splitIdx) insIdx x, xs.drop (splitIdx + 1))

/-- Parametric split-then-insert on an internal node's edge list (`cs.length = es.length + 1`). -/
@[expose] def splitInsertEdges {α : Type} (goRight : Bool) (splitIdx insIdx : Nat)
    (cs : List α) (rChild : α) : List α × List α :=
  if goRight then (cs.take (splitIdx + 1), listInsertAt (cs.drop (splitIdx + 1)) (insIdx + 1) rChild)
  else (listInsertAt (cs.take (splitIdx + 1)) (insIdx + 1) rChild, cs.drop (splitIdx + 1))

/-- Middle-promotion split (`idx = splitIdx`, promoting the inserted element itself). -/
@[expose] def splitInsertMidEntries {α : Type} (splitIdx : Nat) (xs : List α) : List α × List α :=
  (xs.take splitIdx, xs.drop splitIdx)

@[expose] def splitInsertMidEdges {α : Type} (splitIdx : Nat) (cs : List α) (rChild : α) :
    List α × List α :=
  (cs.take (splitIdx + 1), rChild :: cs.drop (splitIdx + 1))

theorem splitInsertEntries_reconstruct {α : Type} {goRight : Bool} {splitIdx insIdx idx : Nat}
    (xs : List α) (x : α) (hsplit : splitIdx < xs.length)
    (hidx : if goRight then splitIdx + 1 ≤ idx ∧ idx ≤ xs.length ∧ insIdx = idx - (splitIdx + 1)
            else idx ≤ splitIdx ∧ insIdx = idx) :
    (splitInsertEntries goRight splitIdx insIdx xs x).1 ++
      xs[splitIdx] :: (splitInsertEntries goRight splitIdx insIdx xs x).2 =
      listInsertAt xs idx x := by
  cases goRight with
  | false =>
    rcases hidx with ⟨hle, hins⟩; rw [hins]
    simp only [splitInsertEntries, Bool.false_eq_true, ↓reduceIte, listInsertAt]
    have h1 : (xs.take splitIdx).take idx = xs.take idx := by rw [List.take_take, Nat.min_eq_left hle]
    have h2 : (xs.take splitIdx).drop idx ++ xs[splitIdx] :: xs.drop (splitIdx + 1) = xs.drop idx := by
      rw [← List.drop_eq_getElem_cons hsplit, List.drop_take]
      have h := List.take_append_drop (splitIdx - idx) (xs.drop idx)
      rw [List.drop_drop, show idx + (splitIdx - idx) = splitIdx by omega] at h; exact h
    rw [h1, List.append_assoc, List.cons_append, h2]
  | true =>
    rcases hidx with ⟨hge, _hle, hins⟩; rw [hins]
    simp only [splitInsertEntries, ↓reduceIte, listInsertAt]
    have hhead : xs.take splitIdx ++ [xs[splitIdx]] = xs.take (splitIdx + 1) :=
      (List.take_succ_eq_append_getElem hsplit).symm
    have htake : xs.take (splitIdx + 1) ++ (xs.drop (splitIdx + 1)).take (idx - (splitIdx + 1)) =
        xs.take idx := by
      have h := List.take_append_drop (splitIdx + 1) (xs.take idx)
      rw [List.take_take, Nat.min_eq_left hge, List.drop_take] at h; exact h
    have hdrop : (xs.drop (splitIdx + 1)).drop (idx - (splitIdx + 1)) = xs.drop idx := by
      rw [List.drop_drop]; congr 1; omega
    have hcons : xs.take splitIdx ++ xs[splitIdx] ::
        ((xs.drop (splitIdx + 1)).take (idx - (splitIdx + 1)) ++
          x :: (xs.drop (splitIdx + 1)).drop (idx - (splitIdx + 1))) =
        (xs.take splitIdx ++ [xs[splitIdx]]) ++
          (xs.drop (splitIdx + 1)).take (idx - (splitIdx + 1)) ++
          x :: (xs.drop (splitIdx + 1)).drop (idx - (splitIdx + 1)) := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hcons, hhead, htake, hdrop]

theorem splitInsertEdges_reconstruct {α : Type} {goRight : Bool} {splitIdx insIdx idx : Nat}
    (cs : List α) (rChild : α) (_hsplit : splitIdx + 1 ≤ cs.length)
    (hidx : if goRight then splitIdx + 1 ≤ idx ∧ idx + 1 ≤ cs.length ∧ insIdx = idx - (splitIdx + 1)
            else idx ≤ splitIdx ∧ insIdx = idx) :
    (splitInsertEdges goRight splitIdx insIdx cs rChild).1 ++
      (splitInsertEdges goRight splitIdx insIdx cs rChild).2 = listInsertAt cs (idx + 1) rChild := by
  cases goRight with
  | false =>
    rcases hidx with ⟨hle, hins⟩; rw [hins]
    simp only [splitInsertEdges, Bool.false_eq_true, ↓reduceIte, listInsertAt]
    have h1 : (cs.take (splitIdx + 1)).take (idx + 1) = cs.take (idx + 1) := by
      rw [List.take_take, Nat.min_eq_left (Nat.add_le_add_right hle 1)]
    have h2 : (cs.take (splitIdx + 1)).drop (idx + 1) ++ cs.drop (splitIdx + 1) = cs.drop (idx + 1) := by
      rw [List.drop_take]
      have h := List.take_append_drop (splitIdx + 1 - (idx + 1)) (cs.drop (idx + 1))
      rw [List.drop_drop, show idx + 1 + (splitIdx + 1 - (idx + 1)) = splitIdx + 1 by omega] at h; exact h
    rw [h1, List.append_assoc, List.cons_append, h2]
  | true =>
    rcases hidx with ⟨hge, _hle, hins⟩; rw [hins]
    simp only [splitInsertEdges, ↓reduceIte, listInsertAt]
    rw [show idx - (splitIdx + 1) + 1 = idx + 1 - (splitIdx + 1) by omega]
    have h1 : cs.take (splitIdx + 1) ++ (cs.drop (splitIdx + 1)).take (idx + 1 - (splitIdx + 1)) =
        cs.take (idx + 1) := by
      have h := List.take_append_drop (splitIdx + 1) (cs.take (idx + 1))
      rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take] at h; exact h
    have h2 : (cs.drop (splitIdx + 1)).drop (idx + 1 - (splitIdx + 1)) = cs.drop (idx + 1) := by
      rw [List.drop_drop]; congr 1; omega
    rw [← List.append_assoc, h1, h2]

theorem splitInsertMidEntries_reconstruct {α : Type} (splitIdx : Nat) (xs : List α) (x : α) :
    (splitInsertMidEntries splitIdx xs).1 ++ x :: (splitInsertMidEntries splitIdx xs).2 =
      listInsertAt xs splitIdx x := rfl

theorem splitInsertMidEdges_reconstruct {α : Type} (splitIdx : Nat) (cs : List α) (rChild : α) :
    (splitInsertMidEdges splitIdx cs rChild).1 ++ (splitInsertMidEdges splitIdx cs rChild).2 =
      listInsertAt cs (splitIdx + 1) rChild := rfl

theorem splitInsertEntries_lengths {α : Type} {goRight : Bool} {splitIdx insIdx : Nat}
    (xs : List α) (x : α) (hsplit : splitIdx < xs.length)
    (hins : if goRight then insIdx ≤ xs.length - (splitIdx + 1) else insIdx ≤ splitIdx) :
    (splitInsertEntries goRight splitIdx insIdx xs x).1.length =
      (if goRight then splitIdx else splitIdx + 1) ∧
    (splitInsertEntries goRight splitIdx insIdx xs x).2.length =
      (if goRight then xs.length - splitIdx else xs.length - (splitIdx + 1)) := by
  cases goRight with
  | false =>
    simp only [splitInsertEntries, Bool.false_eq_true, ↓reduceIte] at hins ⊢
    have htl : (xs.take splitIdx).length = splitIdx := by simp [List.length_take]; omega
    rw [listInsertAt_length _ _ _ (by omega), htl, List.length_drop]; exact ⟨rfl, rfl⟩
  | true =>
    simp only [splitInsertEntries, ↓reduceIte] at hins ⊢
    have hdl : (xs.drop (splitIdx + 1)).length = xs.length - (splitIdx + 1) := List.length_drop
    rw [listInsertAt_length _ _ _ (by omega), hdl, List.length_take]; exact ⟨by omega, by omega⟩

theorem splitInsertEdges_lengths {α : Type} {goRight : Bool} {splitIdx insIdx : Nat}
    (cs : List α) (rChild : α) (hsplit : splitIdx + 1 < cs.length)
    (hins : if goRight then insIdx + 1 ≤ cs.length - (splitIdx + 1) else insIdx ≤ splitIdx) :
    (splitInsertEdges goRight splitIdx insIdx cs rChild).1.length =
      (if goRight then splitIdx + 1 else splitIdx + 2) ∧
    (splitInsertEdges goRight splitIdx insIdx cs rChild).2.length =
      (if goRight then cs.length - splitIdx else cs.length - (splitIdx + 1)) := by
  cases goRight with
  | false =>
    simp only [splitInsertEdges, Bool.false_eq_true, ↓reduceIte] at hins ⊢
    have htl : (cs.take (splitIdx + 1)).length = splitIdx + 1 := by simp [List.length_take]; omega
    rw [listInsertAt_length _ _ _ (by omega), htl, List.length_drop]; exact ⟨rfl, rfl⟩
  | true =>
    simp only [splitInsertEdges, ↓reduceIte] at hins ⊢
    have hdl : (cs.drop (splitIdx + 1)).length = cs.length - (splitIdx + 1) := List.length_drop
    rw [listInsertAt_length _ _ _ (by omega), hdl, List.length_take]; exact ⟨by omega, by omega⟩

theorem allLen_splitInsertEntries {s : Nat} {goRight : Bool} {splitIdx insIdx : Nat}
    {xs : List (List (BitVec 8))} {x : List (BitVec 8)}
    (hxs : AllLen s xs) (hx : x.length = s) :
    AllLen s (splitInsertEntries goRight splitIdx insIdx xs x).1 ∧
    AllLen s (splitInsertEntries goRight splitIdx insIdx xs x).2 := by
  cases goRight <;> simp only [splitInsertEntries, Bool.false_eq_true, ↓reduceIte]
  · exact ⟨allLen_listInsertAt (allLen_take hxs splitIdx) hx insIdx, allLen_drop hxs (splitIdx + 1)⟩
  · exact ⟨allLen_take hxs splitIdx, allLen_listInsertAt (allLen_drop hxs (splitIdx + 1)) hx insIdx⟩

theorem allLen_splitInsertEdges {s : Nat} {goRight : Bool} {splitIdx insIdx : Nat}
    {cs : List (List (BitVec 8))} {rChild : List (BitVec 8)}
    (hcs : AllLen s cs) (hr : rChild.length = s) :
    AllLen s (splitInsertEdges goRight splitIdx insIdx cs rChild).1 ∧
    AllLen s (splitInsertEdges goRight splitIdx insIdx cs rChild).2 := by
  cases goRight <;> simp only [splitInsertEdges, Bool.false_eq_true, ↓reduceIte]
  · exact ⟨allLen_listInsertAt (allLen_take hcs (splitIdx + 1)) hr (insIdx + 1), allLen_drop hcs (splitIdx + 1)⟩
  · exact ⟨allLen_take hcs (splitIdx + 1), allLen_listInsertAt (allLen_drop hcs (splitIdx + 1)) hr (insIdx + 1)⟩

theorem map_splitInsertEntries {α β : Type} (f : α → β) (goRight : Bool) (splitIdx insIdx : Nat)
    (xs : List α) (x : α) :
    ((splitInsertEntries goRight splitIdx insIdx xs x).1.map f,
     (splitInsertEntries goRight splitIdx insIdx xs x).2.map f) =
      splitInsertEntries goRight splitIdx insIdx (xs.map f) (f x) := by
  cases goRight <;> simp [splitInsertEntries, map_listInsertAt, List.map_take, List.map_drop]

theorem map_splitInsertEdges {α β : Type} (f : α → β) (goRight : Bool) (splitIdx insIdx : Nat)
    (cs : List α) (rChild : α) :
    ((splitInsertEdges goRight splitIdx insIdx cs rChild).1.map f,
     (splitInsertEdges goRight splitIdx insIdx cs rChild).2.map f) =
      splitInsertEdges goRight splitIdx insIdx (cs.map f) (f rChild) := by
  cases goRight <;> simp [splitInsertEdges, map_listInsertAt, List.map_take, List.map_drop]

theorem zip_splitInsertEntries {α β : Type} (goRight : Bool) (splitIdx insIdx : Nat)
    {la : List α} {lb : List β} (hlen : la.length = lb.length) (a : α) (b : β) :
    ((splitInsertEntries goRight splitIdx insIdx la a).1.zip
      (splitInsertEntries goRight splitIdx insIdx lb b).1,
     (splitInsertEntries goRight splitIdx insIdx la a).2.zip
      (splitInsertEntries goRight splitIdx insIdx lb b).2) =
      splitInsertEntries goRight splitIdx insIdx (la.zip lb) (a, b) := by
  cases goRight <;> simp only [splitInsertEntries, Bool.false_eq_true, ↓reduceIte]
  · rw [zip_listInsertAt (by simp [List.length_take, hlen]), list_zip_take, list_zip_drop]
  · rw [zip_listInsertAt (by simp [List.length_drop, hlen]), list_zip_take, list_zip_drop]

theorem writeSlice_copyRightHalf {s : Nat} {xs : List (List (BitVec 8))} {rBuf : List (BitVec 8)}
    {splitIdx : Nat} (hxs : AllLen s xs) :
    writeSlice rBuf 0 (readSlice xs.flatten (s * (splitIdx + 1)) (s * (xs.length - (splitIdx + 1)))) =
      (xs.drop (splitIdx + 1)).flatten ++ rBuf.drop (s * (xs.length - (splitIdx + 1))) := by
  rw [allLen_readSlice hxs (splitIdx + 1) (xs.length - (splitIdx + 1)),
    List.take_of_length_le (by simp [List.length_drop])]
  unfold writeSlice
  have hlen : (xs.drop (splitIdx + 1)).flatten.length = s * (xs.length - (splitIdx + 1)) := by
    rw [allLen_flatten_length (allLen_drop hxs (splitIdx + 1)), List.length_drop]
  simp [hlen]

theorem flatten_splitInsertEntries {s : Nat} {goRight : Bool} {splitIdx insIdx : Nat}
    {xs : List (List (BitVec 8))} {x : List (BitVec 8)} (hxs : AllLen s xs) :
    (splitInsertEntries goRight splitIdx insIdx xs x).1.flatten =
      (if goRight then xs.flatten.take (s * splitIdx)
       else (xs.take splitIdx).flatten.take (s * insIdx) ++ x ++
            (xs.take splitIdx).flatten.drop (s * insIdx)) ∧
    (splitInsertEntries goRight splitIdx insIdx xs x).2.flatten =
      (if goRight then
         (xs.drop (splitIdx + 1)).flatten.take (s * insIdx) ++ x ++
           (xs.drop (splitIdx + 1)).flatten.drop (s * insIdx)
       else xs.flatten.drop (s * (splitIdx + 1))) := by
  cases goRight <;> simp only [splitInsertEntries, Bool.false_eq_true, ↓reduceIte]
  · exact ⟨flatten_listInsertAt (allLen_take hxs splitIdx) insIdx x, allLen_flatten_drop hxs (splitIdx + 1)⟩
  · exact ⟨allLen_flatten_take hxs splitIdx, flatten_listInsertAt (allLen_drop hxs (splitIdx + 1)) insIdx x⟩

theorem splitNodeAt_listInsertAt_leaf {K V : Type} {goRight : Bool} {splitIdx insIdx idx : Nat}
    (es : List (K × V)) (kv : K × V) (hsplit : splitIdx < es.length)
    (hidx : if goRight then splitIdx + 1 ≤ idx ∧ idx ≤ es.length ∧ insIdx = idx - (splitIdx + 1)
            else idx ≤ splitIdx ∧ insIdx = idx) :
    splitNodeAt (if goRight then splitIdx else splitIdx + 1) (.leaf (listInsertAt es idx kv)) =
      some (.leaf (splitInsertEntries goRight splitIdx insIdx es kv).1, es[splitIdx],
            .leaf (splitInsertEntries goRight splitIdx insIdx es kv).2) := by
  have hrec := splitInsertEntries_reconstruct es kv hsplit hidx
  have hlen := splitInsertEntries_lengths (goRight := goRight) (insIdx := insIdx) es kv hsplit (by
    cases goRight <;> simp at hidx ⊢ <;> omega)
  let l := (splitInsertEntries goRight splitIdx insIdx es kv).1
  let r := (splitInsertEntries goRight splitIdx insIdx es kv).2
  let mid := if goRight then splitIdx else splitIdx + 1
  have hlLen : l.length = mid := hlen.1
  rw [← hrec]; simp only [splitNodeAt]
  have hget : (l ++ es[splitIdx] :: r)[mid]? = some es[splitIdx] := by
    rw [List.getElem?_append_right (by omega), hlLen, Nat.sub_self]; rfl
  change (match (l ++ es[splitIdx] :: r)[mid]? with
    | none => none
    | some sep => some (BTreeNode.leaf ((l ++ es[splitIdx] :: r).take mid), sep,
                        BTreeNode.leaf ((l ++ es[splitIdx] :: r).drop (mid + 1)))) = _
  rw [hget]
  have htake : (l ++ es[splitIdx] :: r).take mid = l := by
    rw [List.take_append_of_le_length (by omega), ← hlLen, List.take_length]
  have hdrop : (l ++ es[splitIdx] :: r).drop (mid + 1) = r := by
    rw [List.drop_append, hlLen, List.drop_of_length_le (by omega), List.nil_append,
      show mid + 1 - mid = 1 by omega, List.drop_succ_cons, List.drop_zero]
  simp only [htake, hdrop]; rfl

theorem splitNodeAt_listInsertAt_internal {K V : Type} {goRight : Bool} {splitIdx insIdx idx : Nat}
    (es : List (K × V)) (cs : List (BTreeNode K V)) (kv : K × V) (rChild : BTreeNode K V)
    (hcs : cs.length = es.length + 1) (hsplit : splitIdx < es.length)
    (hidx : if goRight then splitIdx + 1 ≤ idx ∧ idx ≤ es.length ∧ insIdx = idx - (splitIdx + 1)
            else idx ≤ splitIdx ∧ insIdx = idx) :
    splitNodeAt (if goRight then splitIdx else splitIdx + 1)
      (.internal (listInsertAt es idx kv) (listInsertAt cs (idx + 1) rChild)) =
      some (.internal (splitInsertEntries goRight splitIdx insIdx es kv).1
              (splitInsertEdges goRight splitIdx insIdx cs rChild).1,
            es[splitIdx],
            .internal (splitInsertEntries goRight splitIdx insIdx es kv).2
              (splitInsertEdges goRight splitIdx insIdx cs rChild).2) := by
  have hrecE := splitInsertEntries_reconstruct es kv hsplit hidx
  have hrecC := splitInsertEdges_reconstruct (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx) (idx := idx) cs rChild (by omega) (by
    cases goRight <;> simp at hidx ⊢ <;> omega)
  have hlenE := splitInsertEntries_lengths (goRight := goRight) (insIdx := insIdx) es kv hsplit (by
    cases goRight <;> simp at hidx ⊢ <;> omega)
  have hlenC := splitInsertEdges_lengths (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx) cs rChild (by omega) (by
    cases goRight <;> simp at hidx ⊢ <;> omega)
  let lEs := (splitInsertEntries goRight splitIdx insIdx es kv).1
  let rEs := (splitInsertEntries goRight splitIdx insIdx es kv).2
  let lCs := (splitInsertEdges goRight splitIdx insIdx cs rChild).1
  let rCs := (splitInsertEdges goRight splitIdx insIdx cs rChild).2
  let mid := if goRight then splitIdx else splitIdx + 1
  have hlEs : lEs.length = mid := hlenE.1
  have hlCs : lCs.length = mid + 1 := by
    cases goRight <;> simp [mid] at hlenC ⊢ <;> exact hlenC.1
  rw [← hrecE, ← hrecC]; simp only [splitNodeAt]
  have hget : (lEs ++ es[splitIdx] :: rEs)[mid]? = some es[splitIdx] := by
    rw [List.getElem?_append_right (by omega), hlEs, Nat.sub_self]; rfl
  change (match (lEs ++ es[splitIdx] :: rEs)[mid]? with
    | none => none
    | some sep => some (BTreeNode.internal ((lEs ++ es[splitIdx] :: rEs).take mid) ((lCs ++ rCs).take (mid + 1)),
                        sep,
                        BTreeNode.internal ((lEs ++ es[splitIdx] :: rEs).drop (mid + 1)) ((lCs ++ rCs).drop (mid + 1)))) = _
  rw [hget]
  have htE : (lEs ++ es[splitIdx] :: rEs).take mid = lEs := by
    rw [List.take_append_of_le_length (by omega), ← hlEs, List.take_length]
  have hdE : (lEs ++ es[splitIdx] :: rEs).drop (mid + 1) = rEs := by
    rw [List.drop_append, hlEs, List.drop_of_length_le (by omega), List.nil_append,
      show mid + 1 - mid = 1 by omega, List.drop_succ_cons, List.drop_zero]
  have htC : (lCs ++ rCs).take (mid + 1) = lCs := by
    rw [List.take_append_of_le_length (by omega), ← hlCs, List.take_length]
  have hdC : (lCs ++ rCs).drop (mid + 1) = rCs := by
    rw [List.drop_append, hlCs, List.drop_of_length_le (by omega), List.nil_append, Nat.sub_self, List.drop_zero]
  simp only [htE, hdE, htC, hdC]; rfl

theorem splitNodeAt_listInsertAt_mid_leaf {K V : Type} (es : List (K × V)) (kv : K × V)
    {splitIdx : Nat} (hsplit : splitIdx ≤ es.length) :
    splitNodeAt splitIdx (.leaf (listInsertAt es splitIdx kv)) =
      some (.leaf (es.take splitIdx), kv, .leaf (es.drop splitIdx)) := by
  have htl : (es.take splitIdx).length = splitIdx := by simp [List.length_take]; omega
  simp only [listInsertAt, splitNodeAt]
  have hget : (es.take splitIdx ++ kv :: es.drop splitIdx)[splitIdx]? = some kv := by
    rw [List.getElem?_append_right (by omega), htl, Nat.sub_self]; rfl
  rw [hget]
  have ht : (es.take splitIdx ++ kv :: es.drop splitIdx).take splitIdx = es.take splitIdx := by
    rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_self]
  have hd : (es.take splitIdx ++ kv :: es.drop splitIdx).drop (splitIdx + 1) = es.drop splitIdx := by
    rw [List.drop_append, htl, List.drop_of_length_le (by omega), List.nil_append,
      show splitIdx + 1 - splitIdx = 1 by omega, List.drop_succ_cons, List.drop_zero]
  simp only [ht, hd]

theorem splitNodeAt_listInsertAt_mid_internal {K V : Type}
    (es : List (K × V)) (cs : List (BTreeNode K V)) (kv : K × V) (rChild : BTreeNode K V)
    (hcs : cs.length = es.length + 1) {splitIdx : Nat} (hsplit : splitIdx ≤ es.length) :
    splitNodeAt splitIdx
      (.internal (listInsertAt es splitIdx kv) (listInsertAt cs (splitIdx + 1) rChild)) =
      some (.internal (es.take splitIdx) (cs.take (splitIdx + 1)), kv,
            .internal (es.drop splitIdx) (rChild :: cs.drop (splitIdx + 1))) := by
  have htlE : (es.take splitIdx).length = splitIdx := by simp [List.length_take]; omega
  have htlC : (cs.take (splitIdx + 1)).length = splitIdx + 1 := by simp [List.length_take]; omega
  simp only [listInsertAt, splitNodeAt]
  have hget : (es.take splitIdx ++ kv :: es.drop splitIdx)[splitIdx]? = some kv := by
    rw [List.getElem?_append_right (by omega), htlE, Nat.sub_self]; rfl
  rw [hget]
  have htE : (es.take splitIdx ++ kv :: es.drop splitIdx).take splitIdx = es.take splitIdx := by
    rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_self]
  have hdE : (es.take splitIdx ++ kv :: es.drop splitIdx).drop (splitIdx + 1) = es.drop splitIdx := by
    rw [List.drop_append, htlE, List.drop_of_length_le (by omega), List.nil_append,
      show splitIdx + 1 - splitIdx = 1 by omega, List.drop_succ_cons, List.drop_zero]
  have htC : (cs.take (splitIdx + 1) ++ rChild :: cs.drop (splitIdx + 1)).take (splitIdx + 1) =
      cs.take (splitIdx + 1) := by
    rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_self]
  have hdC : (cs.take (splitIdx + 1) ++ rChild :: cs.drop (splitIdx + 1)).drop (splitIdx + 1) =
      rChild :: cs.drop (splitIdx + 1) := by
    rw [List.drop_append, htlC, List.drop_of_length_le (by omega), List.nil_append, Nat.sub_self, List.drop_zero]
  simp only [htE, hdE, htC, hdC]

/-! ## Section 2: `BTreeNode` / `BTreeZipper` Insertion, Split, Bounds, Overwrite, & `lexBytes` -/

/-- Exact number of fresh internal/root nodes allocated by `ascendInsert z left sep right`. -/
@[expose] def ascendInsertAllocCount {K V : Type} : BTreeZipper K V → Nat
  | [] => 1
  | f :: rest =>
      if f.totalEntries + 1 ≤ BTREE_CAPACITY then 0 else 1 + ascendInsertAllocCount rest

theorem ascendInsertAllocCount_le {K V : Type} :
    ∀ z : BTreeZipper K V, ascendInsertAllocCount z ≤ z.length + 1
  | [] => by simp [ascendInsertAllocCount]
  | _ :: rest => by
    simp only [ascendInsertAllocCount, List.length_cons]
    split
    · omega
    · have := ascendInsertAllocCount_le rest; omega

theorem splitNodeAt_nodeCount {K V : Type} {mid : Nat} {t left right : BTreeNode K V}
    {sep : K × V} (hsplit : splitNodeAt mid t = some (left, sep, right)) :
    left.nodeCount + right.nodeCount = t.nodeCount + 1 := by
  cases t with
  | leaf es =>
    simp only [splitNodeAt] at hsplit
    cases hget : es[mid]? with
    | none => simp [hget] at hsplit
    | some _ =>
      simp only [hget, Option.some.injEq, Prod.mk.injEq] at hsplit
      rcases hsplit with ⟨rfl, rfl, rfl⟩; simp
  | internal es cs =>
    simp only [splitNodeAt] at hsplit
    cases hget : es[mid]? with
    | none => simp [hget] at hsplit
    | some _ =>
      simp only [hget, Option.some.injEq, Prod.mk.injEq] at hsplit
      rcases hsplit with ⟨rfl, rfl, rfl⟩
      simp only [BTreeNode.nodeCount_internal]
      have hsum : ((cs.take (mid + 1)).map BTreeNode.nodeCount).sum +
          ((cs.drop (mid + 1)).map BTreeNode.nodeCount).sum = (cs.map BTreeNode.nodeCount).sum := by
        rw [← List.sum_append, ← List.map_append, List.take_append_drop]
      omega

theorem plug_nodeCount_leaf_same {K V : Type} (z : BTreeZipper K V) (es es' : List (K × V)) :
    (BTreeZipper.plug z (.leaf es')).nodeCount = (BTreeZipper.plug z (.leaf es)).nodeCount := by
  rw [BTreeZipper.nodeCount_plug, BTreeZipper.nodeCount_plug]; simp

theorem frame_nodeCount_insert_split {K V : Type} (f : BTreeZipFrame K V)
    (left right : BTreeNode K V) (sep : K × V) :
    (BTreeNode.internal (f.leftEntries ++ sep :: f.rightEntries)
      (f.leftChildren ++ left :: right :: f.rightChildren)).nodeCount =
      f.nodeCount + left.nodeCount + right.nodeCount := by
  have h1 := f.nodeCount_plug left
  simp only [BTreeZipFrame.plug, BTreeNode.nodeCount_internal, List.map_append, List.map_cons,
    List.sum_append, List.sum_cons] at h1 ⊢
  omega

theorem ascendInsert_nodeCount {K V : Type} :
    ∀ (z : BTreeZipper K V) (left : BTreeNode K V) (sep : K × V) (right : BTreeNode K V),
      BTreeZipper.LenWf z →
      (ascendInsert z left sep right).2.nodeCount =
        BTreeZipper.nodeCount z + left.nodeCount + right.nodeCount + ascendInsertAllocCount z
  | [], left, sep, right, _ => by
    have h0 : BTreeZipper.nodeCount ([] : BTreeZipper K V) = 0 := by
      have h := BTreeZipper.nodeCount_plug ([] : BTreeZipper K V) (.leaf ([] : List (K × V)))
      simp [BTreeZipper.plug] at h; omega
    simp only [ascendInsert, ascendInsertAllocCount, BTreeNode.nodeCount_internal,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  | f :: rest, left, sep, right, hz => by
    have htot : (f.leftEntries ++ sep :: f.rightEntries).length = f.totalEntries + 1 := by
      simp [BTreeZipFrame.totalEntries]; omega
    have hzCons : BTreeZipper.nodeCount (f :: rest) = f.nodeCount + BTreeZipper.nodeCount rest := by
      have h1 := BTreeZipper.nodeCount_plug (f :: rest) (.leaf ([] : List (K × V)))
      have h2 := BTreeZipper.nodeCount_plug rest (f.plug (.leaf ([] : List (K × V))))
      have h3 := f.nodeCount_plug (.leaf ([] : List (K × V)))
      simp only [BTreeZipper.plug, BTreeNode.nodeCount_leaf] at h1 h2 h3; omega
    have hrestWf : BTreeZipper.LenWf rest := by
      cases rest with | nil => exact BTreeZipper.LenWf_init | cons _ _ => exact hz.2
    simp only [ascendInsert, ascendInsertAllocCount, htot]
    split
    · rw [BTreeZipper.nodeCount_plug, frame_nodeCount_insert_split f left right sep]; omega
    · have hge : BTREE_MIN_LEN < (f.leftEntries ++ sep :: f.rightEntries).length := by
        rw [htot]; simp [BTREE_CAPACITY, BTREE_MIN_LEN, BTREE_B] at *; omega
      rcases (⟨_, List.getElem?_eq_getElem hge⟩ :
          ∃ s, (f.leftEntries ++ sep :: f.rightEntries)[BTREE_MIN_LEN]? = some s) with ⟨s, hs⟩
      let pLeft : BTreeNode K V :=
        .internal ((f.leftEntries ++ sep :: f.rightEntries).take BTREE_MIN_LEN)
          ((f.leftChildren ++ left :: right :: f.rightChildren).take (BTREE_MIN_LEN + 1))
      let pRight : BTreeNode K V :=
        .internal ((f.leftEntries ++ sep :: f.rightEntries).drop (BTREE_MIN_LEN + 1))
          ((f.leftChildren ++ left :: right :: f.rightChildren).drop (BTREE_MIN_LEN + 1))
      have hsp : splitNodeAt BTREE_MIN_LEN
          (.internal (f.leftEntries ++ sep :: f.rightEntries)
            (f.leftChildren ++ left :: right :: f.rightChildren)) = some (pLeft, s, pRight) := by
        simp [splitNodeAt, hs, pLeft, pRight]
      rw [hsp]
      dsimp only
      have hih := ascendInsert_nodeCount rest pLeft s pRight hrestWf
      have hnc := splitNodeAt_nodeCount hsp
      have hins := frame_nodeCount_insert_split f left right sep
      omega

theorem ascendInsert_leaf_split_nodeCount {K V : Type} {z : BTreeZipper K V}
    {es lEs rEs : List (K × V)} {sep : K × V} (hz : BTreeZipper.LenWf z) :
    (ascendInsert z (.leaf lEs) sep (.leaf rEs)).2.nodeCount =
      (BTreeZipper.plug z (.leaf es)).nodeCount + 1 + ascendInsertAllocCount z := by
  rw [ascendInsert_nodeCount z (.leaf lEs) sep (.leaf rEs) hz, BTreeZipper.nodeCount_plug]
  simp only [BTreeNode.nodeCount_leaf]

/-- Exponential size lower bound for non-root nodes: `5 * 6 ^ h ≤ t.size`. -/
theorem nonRoot_size_ge_pow6 {K V : Type} :
    ∀ {h : Nat} {t : BTreeNode K V}, BTreeLenWf false t → BTreeHeightWf h t → 5 * 6 ^ h ≤ t.size
  | 0, .leaf es, hlen, _ => by
    rw [btreeLenWf_leaf_iff] at hlen; rw [BTreeNode.size_leaf]
    simp [BTREE_MIN_LEN, BTREE_B] at hlen ⊢; omega
  | 0, .internal _ _, _, hh => False.elim (btreeHeightWf_zero_internal hh)
  | _ + 1, .leaf _, _, hh => False.elim (btreeHeightWf_succ_leaf hh)
  | h + 1, .internal es cs, hlen, hh => by
    rw [btreeLenWf_internal_iff] at hlen; rw [btreeHeightWf_internal_iff] at hh
    rcases hlen with ⟨hmin, _, hcsLen, hchLen⟩
    rw [BTreeNode.size_internal es cs hcsLen]
    have hsum : cs.length * (5 * 6 ^ h) ≤ (cs.map BTreeNode.size).sum := by
      have haux : ∀ (l : List (BTreeNode K V)),
          (∀ c ∈ l, 5 * 6 ^ h ≤ c.size) → l.length * (5 * 6 ^ h) ≤ (l.map BTreeNode.size).sum := by
        intro l hl; induction l with
        | nil => simp
        | cons c rest ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
          have := hl c (List.mem_cons_self ..)
          have := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)); omega
      exact haux cs (fun c hc => nonRoot_size_ge_pow6 (hchLen c hc) (hh c hc))
    have hcsGe6 : 6 ≤ cs.length := by simp [BTREE_MIN_LEN, BTREE_B] at hmin; omega
    have hmul : 6 * (5 * 6 ^ h) ≤ cs.length * (5 * 6 ^ h) := Nat.mul_le_mul_right (5 * 6 ^ h) hcsGe6
    have hpow : 5 * 6 ^ (h + 1) = 6 * (5 * 6 ^ h) := by rw [Nat.pow_succ]; omega
    omega

/-- Exponential size lower bound for root nodes of positive height: `6 ^ h ≤ t.size`. -/
theorem root_size_ge_pow6 {K V : Type} {h : Nat} {t : BTreeNode K V}
    (hlen : BTreeLenWf true t) (hh : BTreeHeightWf h t) (hpos : 1 ≤ h) : 6 ^ h ≤ t.size := by
  cases h with
  | zero => omega
  | succ h' =>
    cases t with
    | leaf _ => exact False.elim (btreeHeightWf_succ_leaf hh)
    | internal es cs =>
      rw [btreeLenWf_internal_iff] at hlen; rw [btreeHeightWf_internal_iff] at hh
      rcases hlen with ⟨hmin, _, hcsLen, hchLen⟩
      rw [BTreeNode.size_internal es cs hcsLen]
      cases cs with
      | nil => simp at hcsLen
      | cons c0 rest =>
        cases rest with
        | nil => simp only [↓reduceIte, List.length_singleton] at hmin hcsLen; omega
        | cons c1 _ =>
          have h0 := nonRoot_size_ge_pow6 (hchLen c0 (by simp)) (hh c0 (by simp))
          have h1 := nonRoot_size_ge_pow6 (hchLen c1 (by simp)) (hh c1 (by simp))
          rw [Nat.pow_succ, Nat.mul_comm]
          simp only [List.map_cons, List.sum_cons]; omega

theorem btree_height_lt_32_of_wf {K V : Type} {h : Nat} {t : BTreeNode K V}
    (hlen : BTreeLenWf true t) (hh : BTreeHeightWf h t) (hsz : t.size < 2 ^ 64) : h < 32 := by
  match Nat.lt_or_ge h 32 with
  | .inl hlt => exact hlt
  | .inr hge =>
    have hgePow := root_size_ge_pow6 hlen hh (by omega)
    have hmono : 6 ^ 25 ≤ 6 ^ h := Nat.pow_le_pow_right (by omega) (by omega)
    have hbig : 2 ^ 64 ≤ 6 ^ 25 := by decide
    exact False.elim (Nat.not_lt.mpr (Nat.le_trans hbig (Nat.le_trans hmono hgePow)) hsz)

theorem zipper_length_lt_64 {K V : Type} {childH : Nat} {z : BTreeZipper K V}
    {child : BTreeNode K V} (hLenZ : BTreeZipper.LenWf z) (hHeightZ : BTreeZipper.HeightWf childH z)
    (hLenC : if z.isEmpty then BTreeLenWf true child else BTreeLenWf false child)
    (hHeightC : BTreeHeightWf childH child) (hsz : (BTreeZipper.plug z child).size < 2 ^ 64) :
    childH + z.length < 32 ∧ z.length < 64 := by
  have hlt := btree_height_lt_32_of_wf
    (BTreeZipper.lenWf_plug z child hLenZ hLenC)
    (BTreeZipper.heightWf_plug z childH child hHeightZ hHeightC) hsz
  exact ⟨hlt, by omega⟩

private theorem insertListSorted_at_split {K V : Type} (ord : StrictOrder K)
    {L es R : List (K × V)} {idx : Nat} {k : K} (v : V)
    (hL : ∀ p ∈ L, ord.lt p.1 k) (hPre : ∀ p ∈ es.take idx, ord.lt p.1 k)
    (hPost : ∀ p ∈ es.drop idx, ord.lt k p.1) (hR : ∀ p ∈ R, ord.lt k p.1) :
    L ++ listInsertAt es idx (k, v) ++ R = insertListSorted ord (L ++ es ++ R) k v := by
  have h1 : L ++ es ++ R = (L ++ es.take idx) ++ (es.drop idx ++ R) := by
    rw [List.append_assoc, List.append_assoc, ← List.append_assoc (es.take idx), List.take_append_drop]
  rw [h1, insertListSorted_eq_append_of_lt ord v (fun p hp => (List.mem_append.mp hp).elim (hL p) (hPre p)),
    insertListSorted_eq_cons_of_gt ord v (fun p hp => (List.mem_append.mp hp).elim (hPost p) (hR p))]
  simp [listInsertAt, List.append_assoc]

/-- Non-full leaf insertion in a zipper. -/
theorem zipper_leaf_insert_nonFull {K V : Type} (ord : StrictOrder K)
    {z : BTreeZipper K V} {es : List (K × V)} {idx : Nat} {k : K} {v : V}
    (hLenZ : BTreeZipper.LenWf z) (hHeightZ : BTreeZipper.HeightWf 0 z)
    (hLenL : if z.isEmpty then BTreeLenWf true (.leaf es) else BTreeLenWf false (.leaf es))
    (hSort : BTreeSorted ord (BTreeZipper.plug z (.leaf es)))
    (hNotFull : es.length < BTREE_CAPACITY) (hidx : idx ≤ es.length)
    (hLeftLt : ∀ p ∈ BTreeZipper.leftToList z, ord.lt p.1 k)
    (hPreLt : ∀ p ∈ es.take idx, ord.lt p.1 k)
    (hPostGt : ∀ p ∈ es.drop idx, ord.lt k p.1)
    (hRightGt : ∀ p ∈ BTreeZipper.rightToList z, ord.lt k p.1) :
    let root' := BTreeZipper.plug z (.leaf (listInsertAt es idx (k, v)))
    BTreeInv ord true z.length root' ∧ BTreeEdgeCountWf root' ∧
    root'.toList = insertListSorted ord (BTreeZipper.plug z (.leaf es)).toList k v ∧
    root'.size = (BTreeZipper.plug z (.leaf es)).size + 1 ∧
    root'.nodeCount = (BTreeZipper.plug z (.leaf es)).nodeCount := by
  dsimp only
  have hFL1 : ∀ f ∈ z, f.leftChildren.length = f.leftEntries.length :=
    fun f hf => (BTreeZipper.frame_lengths_of_lenWf hLenZ f hf).1
  have htoOld := BTreeZipper.toList_plug z (.leaf es) hFL1
  have htoNew := BTreeZipper.toList_plug z (.leaf (listInsertAt es idx (k, v))) hFL1
  simp only [BTreeNode.toList_leaf] at htoOld htoNew
  have htoEq : (BTreeZipper.plug z (.leaf (listInsertAt es idx (k, v)))).toList =
      insertListSorted ord (BTreeZipper.plug z (.leaf es)).toList k v := by
    rw [htoOld, htoNew]; exact insertListSorted_at_split ord v hLeftLt hPreLt hPostGt hRightGt
  have hLenL' : if z.isEmpty then BTreeLenWf true (.leaf (listInsertAt es idx (k, v)))
      else BTreeLenWf false (.leaf (listInsertAt es idx (k, v))) := by
    cases hE : z.isEmpty <;>
      simp [hE, btreeLenWf_leaf_iff, listInsertAt_length es idx (k, v) hidx] at hLenL ⊢ <;> omega
  have hInv : BTreeInv ord true z.length (BTreeZipper.plug z (.leaf (listInsertAt es idx (k, v)))) := by
    refine ⟨BTreeZipper.lenWf_plug z _ hLenZ hLenL',
      by simpa [Nat.zero_add] using BTreeZipper.heightWf_plug z 0 _ hHeightZ (btreeHeightWf_leaf _), ?_⟩
    unfold BTreeSorted at hSort ⊢; rw [htoEq]; exact insertListSorted_sorted ord hSort k v
  refine ⟨hInv, btreeEdgeCountWf_of_lenWf hInv.1, htoEq, ?_, plug_nodeCount_leaf_same z es _⟩
  rw [BTreeZipper.size_plug z _ hFL1, BTreeZipper.size_plug z _ hFL1,
    BTreeNode.size_leaf, BTreeNode.size_leaf, listInsertAt_length es idx (k, v) hidx]; omega

/-- Full leaf split followed by `ascendInsert` (parametric over `(goRight, splitIdx, insIdx)`). -/
theorem zipper_leaf_split_ascendInsert {K V : Type} (ord : StrictOrder K)
    {goRight : Bool} {splitIdx insIdx idx : Nat}
    {z : BTreeZipper K V} {es : List (K × V)} {k : K} {v : V}
    (hLenZ : BTreeZipper.LenWf z) (hHeightZ : BTreeZipper.HeightWf 0 z)
    (hFull : es.length = BTREE_CAPACITY)
    (hSplitValid : if goRight then (splitIdx = 5 ∨ splitIdx = 6) ∧
                                   splitIdx + 1 ≤ idx ∧ idx ≤ BTREE_CAPACITY ∧
                                   insIdx = idx - (splitIdx + 1)
                   else (splitIdx = 4 ∨ splitIdx = 5) ∧ idx ≤ splitIdx ∧ insIdx = idx)
    (hSort : BTreeSorted ord (BTreeZipper.plug z (.leaf es)))
    (hLeftLt : ∀ p ∈ BTreeZipper.leftToList z, ord.lt p.1 k)
    (hPreLt : ∀ p ∈ es.take idx, ord.lt p.1 k)
    (hPostGt : ∀ p ∈ es.drop idx, ord.lt k p.1)
    (hRightGt : ∀ p ∈ BTreeZipper.rightToList z, ord.lt k p.1) :
    let lEs := (splitInsertEntries goRight splitIdx insIdx es (k, v)).1
    let rEs := (splitInsertEntries goRight splitIdx insIdx es (k, v)).2
    let sep := es[splitIdx]'(by
      cases goRight <;> simp [BTREE_CAPACITY, BTREE_B] at hSplitValid hFull ⊢ <;> omega)
    let res := ascendInsert z (.leaf lEs) sep (.leaf rEs)
    BTreeLenWf false (.leaf lEs) ∧ BTreeLenWf false (.leaf rEs) ∧
    BTreeInv ord true (z.length + res.1) res.2 ∧ BTreeEdgeCountWf res.2 ∧
    res.2.toList = insertListSorted ord (BTreeZipper.plug z (.leaf es)).toList k v ∧
    res.2.size = (BTreeZipper.plug z (.leaf es)).size + 1 ∧
    res.2.nodeCount = (BTreeZipper.plug z (.leaf es)).nodeCount + 1 + ascendInsertAllocCount z := by
  have hsplitLt : splitIdx < es.length := by
    cases goRight <;> simp [BTREE_CAPACITY, BTREE_B] at hSplitValid hFull ⊢ <;> omega
  have hidxCond : if goRight then splitIdx + 1 ≤ idx ∧ idx ≤ es.length ∧ insIdx = idx - (splitIdx + 1)
                  else idx ≤ splitIdx ∧ insIdx = idx := by
    cases goRight <;> simp at hSplitValid ⊢ <;> omega
  have hrec := splitInsertEntries_reconstruct es (k, v) hsplitLt hidxCond
  have hlens := splitInsertEntries_lengths (goRight := goRight) (insIdx := insIdx) es (k, v) hsplitLt (by
    cases goRight <;> simp [BTREE_CAPACITY, BTREE_B] at hSplitValid hFull ⊢ <;> omega)
  let lEs := (splitInsertEntries goRight splitIdx insIdx es (k, v)).1
  let rEs := (splitInsertEntries goRight splitIdx insIdx es (k, v)).2
  let sep := es[splitIdx]'hsplitLt
  have hlLenEq : lEs.length = if goRight then splitIdx else splitIdx + 1 := hlens.1
  have hrLenEq : rEs.length = if goRight then es.length - splitIdx else es.length - (splitIdx + 1) := hlens.2
  have hlWf : BTreeLenWf false (.leaf lEs) := by
    rw [btreeLenWf_leaf_iff, hlLenEq]
    cases goRight <;> simp [BTREE_MIN_LEN, BTREE_CAPACITY, BTREE_B] at hSplitValid hFull ⊢ <;> omega
  have hrWf : BTreeLenWf false (.leaf rEs) := by
    rw [btreeLenWf_leaf_iff, hrLenEq]
    cases goRight <;> simp [BTREE_MIN_LEN, BTREE_CAPACITY, BTREE_B] at hSplitValid hFull ⊢ <;> omega
  have hFL := BTreeZipper.frame_lengths_of_lenWf hLenZ
  have hFL1 : ∀ f ∈ z, f.leftChildren.length = f.leftEntries.length := fun f hf => (hFL f hf).1
  have htoOld := BTreeZipper.toList_plug z (.leaf es) hFL1
  have htoAsc := ascendInsert_toList z (.leaf lEs) sep (.leaf rEs) hFL
  simp only [BTreeNode.toList_leaf] at htoOld htoAsc
  have hrec' : lEs ++ sep :: rEs = listInsertAt es idx (k, v) := hrec
  have htoList : (ascendInsert z (.leaf lEs) sep (.leaf rEs)).2.toList =
      insertListSorted ord (BTreeZipper.plug z (.leaf es)).toList k v := by
    rw [htoAsc, htoOld,
      show BTreeZipper.leftToList z ++ lEs ++ sep :: rEs ++ BTreeZipper.rightToList z =
          BTreeZipper.leftToList z ++ (lEs ++ sep :: rEs) ++ BTreeZipper.rightToList z by
        simp [List.append_assoc], hrec']
    exact insertListSorted_at_split ord v hLeftLt hPreLt hPostGt hRightGt
  have hSortNew : IsStrictSorted ord
      ((BTreeZipper.leftToList z ++ (.leaf lEs : BTreeNode K V).toList ++
        sep :: (.leaf rEs : BTreeNode K V).toList ++ BTreeZipper.rightToList z).map Prod.fst) := by
    simp only [BTreeNode.toList_leaf]; rw [← htoAsc, htoList]; exact insertListSorted_sorted ord hSort k v
  have hInv : BTreeInv ord true (z.length + (ascendInsert z (.leaf lEs) sep (.leaf rEs)).1)
      (ascendInsert z (.leaf lEs) sep (.leaf rEs)).2 := by
    simpa [Nat.zero_add] using ascendInsert_inv ord hLenZ hHeightZ hlWf hrWf
      (btreeHeightWf_leaf lEs) (btreeHeightWf_leaf rEs) hSortNew
  refine ⟨hlWf, hrWf, hInv, btreeEdgeCountWf_of_lenWf hInv.1, htoList, ?_,
    ascendInsert_leaf_split_nodeCount hLenZ⟩
  rw [ascendInsert_size z (.leaf lEs) sep (.leaf rEs) hFL, BTreeZipper.size_plug z (.leaf es) hFL1]
  simp only [BTreeNode.size_leaf]
  have hidxLe : idx ≤ es.length := by cases goRight <;> simp at hidxCond <;> omega
  have hsumLen := congrArg List.length hrec'
  simp only [List.length_append, List.length_cons, listInsertAt_length es idx (k, v) hidxLe] at hsumLen
  omega

/-- Non-full internal insertion of `(left, sep, right)` into parent frame `f :: rest`. -/
theorem zipper_internal_insert_nonFull {K V : Type} (ord : StrictOrder K)
    {childH : Nat} {f : BTreeZipFrame K V} {rest : BTreeZipper K V}
    {left right : BTreeNode K V} {sep : K × V}
    (hLenZ : BTreeZipper.LenWf (f :: rest)) (hHeightZ : BTreeZipper.HeightWf childH (f :: rest))
    (hNotFull : f.totalEntries < BTREE_CAPACITY)
    (hLeftLen : BTreeLenWf false left) (hRightLen : BTreeLenWf false right)
    (hLeftH : BTreeHeightWf childH left) (hRightH : BTreeHeightWf childH right)
    (hSort : IsStrictSorted ord
      ((BTreeZipper.leftToList (f :: rest) ++ left.toList ++ sep :: right.toList ++
        BTreeZipper.rightToList (f :: rest)).map Prod.fst)) :
    let root' := BTreeZipper.plug rest (.internal (f.leftEntries ++ sep :: f.rightEntries)
      (f.leftChildren ++ left :: right :: f.rightChildren))
    BTreeInv ord true (childH + (f :: rest).length) root' ∧ BTreeEdgeCountWf root' ∧
    root'.toList = BTreeZipper.leftToList (f :: rest) ++ left.toList ++ sep :: right.toList ++
      BTreeZipper.rightToList (f :: rest) ∧
    root'.size = BTreeZipper.outerSize (f :: rest) + left.size + 1 + right.size ∧
    root'.nodeCount = BTreeZipper.nodeCount (f :: rest) + left.nodeCount + right.nodeCount := by
  have hFL := BTreeZipper.frame_lengths_of_lenWf hLenZ
  have hAscEq : ascendInsert (f :: rest) left sep right =
      (0, BTreeZipper.plug rest (.internal (f.leftEntries ++ sep :: f.rightEntries)
        (f.leftChildren ++ left :: right :: f.rightChildren))) := by
    have hlen : (f.leftEntries ++ sep :: f.rightEntries).length ≤ BTREE_CAPACITY := by
      simp [BTreeZipFrame.totalEntries] at hNotFull ⊢; omega
    simp only [ascendInsert, hlen, ↓reduceIte]
  have hAlloc0 : ascendInsertAllocCount (f :: rest) = 0 := by simp [ascendInsertAllocCount]; omega
  have hInv := ascendInsert_inv ord hLenZ hHeightZ hLeftLen hRightLen hLeftH hRightH hSort
  have hTo := ascendInsert_toList (f :: rest) left sep right hFL
  have hSz := ascendInsert_size (f :: rest) left sep right hFL
  have hNc := ascendInsert_nodeCount (f :: rest) left sep right hLenZ
  rw [hAscEq] at hInv hTo hSz hNc; rw [hAlloc0] at hNc
  simp only [Nat.add_zero] at hInv hNc
  exact ⟨hInv, btreeEdgeCountWf_of_lenWf hInv.1, hTo, hSz, hNc⟩

/-- Full internal split (parametric over `(goRight, splitIdx, insIdx)`). -/
theorem split_full_internal_insert {K V : Type} {goRight : Bool} {splitIdx insIdx idx : Nat}
    {h : Nat} {es : List (K × V)} {cs : List (BTreeNode K V)}
    {sep : K × V} {rChild : BTreeNode K V}
    (hFull : es.length = BTREE_CAPACITY) (hcsLen : cs.length = es.length + 1)
    (hChLen : ∀ c ∈ cs, BTreeLenWf false c) (hChH : ∀ c ∈ cs, BTreeHeightWf h c)
    (hRLen : BTreeLenWf false rChild) (hRH : BTreeHeightWf h rChild)
    (hSplitValid : if goRight then (splitIdx = 5 ∨ splitIdx = 6) ∧
                                   splitIdx + 1 ≤ idx ∧ idx ≤ BTREE_CAPACITY ∧
                                   insIdx = idx - (splitIdx + 1)
                   else (splitIdx = 4 ∨ splitIdx = 5) ∧ idx ≤ splitIdx ∧ insIdx = idx) :
    let pLeft : BTreeNode K V := .internal (splitInsertEntries goRight splitIdx insIdx es sep).1
      (splitInsertEdges goRight splitIdx insIdx cs rChild).1
    let pRight : BTreeNode K V := .internal (splitInsertEntries goRight splitIdx insIdx es sep).2
      (splitInsertEdges goRight splitIdx insIdx cs rChild).2
    let pSep := es[splitIdx]'(by
      cases goRight <;> simp [BTREE_CAPACITY, BTREE_B] at hSplitValid hFull ⊢ <;> omega)
    BTreeLenWf false pLeft ∧ BTreeLenWf false pRight ∧
    BTreeHeightWf (h + 1) pLeft ∧ BTreeHeightWf (h + 1) pRight ∧
    BTreeEdgeCountWf pLeft ∧ BTreeEdgeCountWf pRight ∧
    pLeft.toList ++ pSep :: pRight.toList =
      (BTreeNode.internal (listInsertAt es idx sep) (listInsertAt cs (idx + 1) rChild)).toList ∧
    pLeft.size + 1 + pRight.size =
      (BTreeNode.internal (listInsertAt es idx sep) (listInsertAt cs (idx + 1) rChild)).size ∧
    pLeft.nodeCount + pRight.nodeCount =
      (BTreeNode.internal es cs).nodeCount + rChild.nodeCount + 1 := by
  have hsplitLt : splitIdx < es.length := by
    cases goRight <;> simp [BTREE_CAPACITY, BTREE_B] at hSplitValid hFull ⊢ <;> omega
  have hidxCond : if goRight then splitIdx + 1 ≤ idx ∧ idx ≤ es.length ∧ insIdx = idx - (splitIdx + 1)
                  else idx ≤ splitIdx ∧ insIdx = idx := by
    cases goRight <;> simp at hSplitValid ⊢ <;> omega
  have hsp := splitNodeAt_listInsertAt_internal es cs sep rChild hcsLen hsplitLt hidxCond
  have hlenE := splitInsertEntries_lengths (goRight := goRight) (insIdx := insIdx) es sep hsplitLt (by
    cases goRight <;> simp [BTREE_CAPACITY, BTREE_B] at hSplitValid hFull ⊢ <;> omega)
  have hlenC := splitInsertEdges_lengths (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx) cs rChild (by omega) (by
    cases goRight <;> simp [BTREE_CAPACITY, BTREE_B] at hSplitValid hFull ⊢ <;> omega)
  let lEs := (splitInsertEntries goRight splitIdx insIdx es sep).1
  let rEs := (splitInsertEntries goRight splitIdx insIdx es sep).2
  let lCs := (splitInsertEdges goRight splitIdx insIdx cs rChild).1
  let rCs := (splitInsertEdges goRight splitIdx insIdx cs rChild).2
  have hidxLe : idx ≤ es.length := by cases goRight <;> simp at hidxCond <;> omega
  have hcsInsLen : (listInsertAt cs (idx + 1) rChild).length = (listInsertAt es idx sep).length + 1 := by
    rw [listInsertAt_length cs (idx + 1) rChild (by omega), listInsertAt_length es idx sep hidxLe, hcsLen]
  have hMemIns : ∀ c ∈ listInsertAt cs (idx + 1) rChild, c = rChild ∨ c ∈ cs := by
    intro c hc; simp only [listInsertAt, List.mem_append, List.mem_cons] at hc
    rcases hc with h1 | rfl | h2
    · exact Or.inr (List.mem_of_mem_take h1)
    · exact Or.inl rfl
    · exact Or.inr (List.mem_of_mem_drop h2)
  have hInsH : BTreeHeightWf (h + 1)
      (.internal (listInsertAt es idx sep) (listInsertAt cs (idx + 1) rChild)) :=
    (btreeHeightWf_internal_iff ..).mpr fun c hc => (hMemIns c hc).elim (· ▸ hRH) (hChH c)
  have ⟨hLH, hRH'⟩ := splitNodeAt_heightWf hsp hInsH
  have hlEL : lEs.length = if goRight then splitIdx else splitIdx + 1 := hlenE.1
  have hrEL : rEs.length = if goRight then es.length - splitIdx else es.length - (splitIdx + 1) := hlenE.2
  have hlCL : lCs.length = if goRight then splitIdx + 1 else splitIdx + 2 := hlenC.1
  have hrCL : rCs.length = if goRight then cs.length - splitIdx else cs.length - (splitIdx + 1) := hlenC.2
  have hMemSplit : ∀ c ∈ lCs ++ rCs, c = rChild ∨ c ∈ cs := by
    have hrecC : lCs ++ rCs = listInsertAt cs (idx + 1) rChild :=
      splitInsertEdges_reconstruct (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx) (idx := idx) cs rChild (by omega) (by
        cases goRight <;> simp at hidxCond ⊢ <;> omega)
    rw [hrecC]; exact hMemIns
  have hLLen : BTreeLenWf false (.internal lEs lCs) := by
    rw [btreeLenWf_internal_iff, hlEL, hlCL]
    refine ⟨?_, ?_, ?_, fun c hc => (hMemSplit c (List.mem_append_left rCs hc)).elim (· ▸ hRLen) (hChLen c)⟩
    · cases goRight <;> simp [BTREE_MIN_LEN, BTREE_B] at hSplitValid ⊢ <;> omega
    · cases goRight <;> simp [BTREE_CAPACITY, BTREE_B] at hSplitValid ⊢ <;> omega
    · cases goRight <;> simp <;> omega
  have hRLen' : BTreeLenWf false (.internal rEs rCs) := by
    rw [btreeLenWf_internal_iff, hrEL, hrCL]
    refine ⟨?_, ?_, ?_, fun c hc => (hMemSplit c (List.mem_append_right lCs hc)).elim (· ▸ hRLen) (hChLen c)⟩
    · cases goRight <;> simp [BTREE_MIN_LEN, BTREE_CAPACITY, BTREE_B] at hSplitValid hFull ⊢ <;> omega
    · cases goRight <;> simp [BTREE_CAPACITY, BTREE_B] at hSplitValid hFull ⊢ <;> omega
    · cases goRight <;> simp <;> omega
  have hNc : (BTreeNode.internal lEs lCs).nodeCount + (BTreeNode.internal rEs rCs).nodeCount =
      (BTreeNode.internal es cs).nodeCount + rChild.nodeCount + 1 := by
    have hspNc : (BTreeNode.internal lEs lCs).nodeCount + (BTreeNode.internal rEs rCs).nodeCount =
        (BTreeNode.internal (listInsertAt es idx sep) (listInsertAt cs (idx + 1) rChild)).nodeCount + 1 :=
      splitNodeAt_nodeCount hsp
    simp only [BTreeNode.nodeCount_internal] at hspNc ⊢
    have hInsSum : ((listInsertAt cs (idx + 1) rChild).map BTreeNode.nodeCount).sum =
        (cs.map BTreeNode.nodeCount).sum + rChild.nodeCount := by
      simp only [listInsertAt, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      have htd : ((cs.take (idx + 1)).map BTreeNode.nodeCount).sum +
          ((cs.drop (idx + 1)).map BTreeNode.nodeCount).sum = (cs.map BTreeNode.nodeCount).sum := by
        rw [← List.sum_append, ← List.map_append, List.take_append_drop]
      omega
    omega
  exact ⟨hLLen, hRLen', hLH, hRH', btreeEdgeCountWf_of_lenWf hLLen,
    btreeEdgeCountWf_of_lenWf hRLen', splitNodeAt_toList hsp hcsInsLen,
    splitNodeAt_size hsp hcsInsLen, hNc⟩

/-- Root height growth: creating a new 1-entry internal root `.internal [sep] [left, right]`. -/
theorem btree_new_root_growth {K V : Type} (ord : StrictOrder K) {h : Nat}
    {left right : BTreeNode K V} {sep : K × V}
    (hLeftLen : BTreeLenWf false left) (hRightLen : BTreeLenWf false right)
    (hLeftH : BTreeHeightWf h left) (hRightH : BTreeHeightWf h right)
    (hSort : IsStrictSorted ord ((left.toList ++ sep :: right.toList).map Prod.fst)) :
    let root' : BTreeNode K V := .internal [sep] [left, right]
    BTreeInv ord true (h + 1) root' ∧ BTreeEdgeCountWf root' ∧
    root'.toList = left.toList ++ sep :: right.toList ∧
    root'.size = left.size + 1 + right.size ∧
    root'.nodeCount = 1 + left.nodeCount + right.nodeCount := by
  have hInv : BTreeInv ord true (h + 1) (.internal [sep] [left, right]) := by
    simpa [ascendInsert] using ascendInsert_inv ord (z := []) BTreeZipper.LenWf_init
      (BTreeZipper.HeightWf_init h) hLeftLen hRightLen hLeftH hRightH
      (by simpa [BTreeZipper.leftToList, BTreeZipper.rightToList] using hSort)
  refine ⟨hInv, btreeEdgeCountWf_of_lenWf hInv.1,
    by simp [BTreeNode.toList_internal, interleaveEntries],
    by rw [BTreeNode.size_internal [sep] [left, right] rfl]; simp; omega,
    by simp [BTreeNode.nodeCount_internal]; omega⟩

/-- Lexicographic comparison on byte sequences `List (BitVec 8)` (matching Rust `Ord for [u8]` / `str`). -/
@[expose] def lexBytesCmp : List (BitVec 8) → List (BitVec 8) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
      match compare a.toNat b.toNat with
      | .eq => lexBytesCmp as bs
      | ord => ord

/-- Strict lexicographic order on byte sequences `List (BitVec 8)`. -/
@[expose] def lexBytesLt (a b : List (BitVec 8)) : Prop := lexBytesCmp a b = .lt

theorem lexBytesCmp_refl : ∀ a : List (BitVec 8), lexBytesCmp a a = .eq
  | [] => rfl
  | a :: as => by simp only [lexBytesCmp, nat_compare_self]; exact lexBytesCmp_refl as

theorem lexBytesCmp_eq_iff : ∀ a b : List (BitVec 8), lexBytesCmp a b = .eq ↔ a = b
  | [], [] => by simp [lexBytesCmp]
  | [], _ :: _ => by simp [lexBytesCmp]
  | _ :: _, [] => by simp [lexBytesCmp]
  | a :: as, b :: bs => by
    simp only [lexBytesCmp]
    cases h : compare a.toNat b.toNat with
    | lt => have := nat_compare_eq_lt.mp h; exact ⟨by simp, fun heq => by cases heq; omega⟩
    | gt => have := nat_compare_eq_gt.mp h; exact ⟨by simp, fun heq => by cases heq; omega⟩
    | eq =>
      have hab : a = b := BitVec.eq_of_toNat_eq (nat_compare_eq_eq.mp h)
      subst hab; simp [lexBytesCmp_eq_iff as bs]

theorem lexBytesCmp_antisymm :
    ∀ a b : List (BitVec 8), lexBytesCmp a b = .gt ↔ lexBytesCmp b a = .lt
  | [], [] => by simp [lexBytesCmp]
  | [], _ :: _ => by simp [lexBytesCmp]
  | _ :: _, [] => by simp [lexBytesCmp]
  | a :: as, b :: bs => by
    simp only [lexBytesCmp]
    cases h : compare a.toNat b.toNat with
    | lt => simp [nat_compare_eq_gt.mpr (nat_compare_eq_lt.mp h)]
    | gt => simp [nat_compare_eq_lt.mpr (nat_compare_eq_gt.mp h)]
    | eq => simp [nat_compare_eq_eq.mpr (nat_compare_eq_eq.mp h).symm, lexBytesCmp_antisymm as bs]

theorem lexBytesCmp_trans_lt :
    ∀ a b c : List (BitVec 8),
      lexBytesCmp a b = .lt → lexBytesCmp b c = .lt → lexBytesCmp a c = .lt
  | [], [], _, h1, _ => by simp [lexBytesCmp] at h1
  | [], _ :: _, [], _, h2 => by simp [lexBytesCmp] at h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by simp [lexBytesCmp] at h1
  | _ :: _, _ :: _, [], _, h2 => by simp [lexBytesCmp] at h2
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [lexBytesCmp] at h1 h2 ⊢
    cases hab : compare a.toNat b.toNat <;> rw [hab] at h1
    · cases hbc : compare b.toNat c.toNat <;> rw [hbc] at h2
      · rw [nat_compare_eq_lt.mpr (Nat.lt_trans (nat_compare_eq_lt.mp hab) (nat_compare_eq_lt.mp hbc))]
      · rw [nat_compare_eq_lt.mpr (nat_compare_eq_eq.mp hbc ▸ nat_compare_eq_lt.mp hab)]
      · simp at h2
    · cases hbc : compare b.toNat c.toNat <;> rw [hbc] at h2
      · rw [nat_compare_eq_lt.mpr ((nat_compare_eq_eq.mp hab).symm ▸ nat_compare_eq_lt.mp hbc)]
      · rw [nat_compare_eq_eq.mpr ((nat_compare_eq_eq.mp hab).trans (nat_compare_eq_eq.mp hbc))]
        exact lexBytesCmp_trans_lt as bs cs h1 h2
      · simp at h2
    · simp at h1

/-- `StrictOrder` instance for lexicographic `List (BitVec 8)` keys (Rust `String` / `[u8]`). -/
def lexBytesOrder : StrictOrder (List (BitVec 8)) where
  cmp := lexBytesCmp
  cmp_refl := lexBytesCmp_refl
  cmp_eq_iff := lexBytesCmp_eq_iff
  cmp_antisymm := lexBytesCmp_antisymm
  cmp_trans_lt := lexBytesCmp_trans_lt

@[simp] theorem lexBytesOrder_cmp (a b : List (BitVec 8)) :
    lexBytesOrder.cmp a b = lexBytesCmp a b := by simp [lexBytesOrder]

theorem lexBytesOrder_lt_iff (a b : List (BitVec 8)) :
    lexBytesOrder.lt a b ↔ lexBytesLt a b := by simp [StrictOrder.lt, lexBytesLt]

theorem lexBytesLt_irrefl (a : List (BitVec 8)) : ¬ lexBytesLt a a :=
  fun h => lexBytesOrder.lt_irrefl a ((lexBytesOrder_lt_iff a a).mpr h)

theorem lexBytesLt_trans {a b c : List (BitVec 8)} (h1 : lexBytesLt a b) (h2 : lexBytesLt b c) :
    lexBytesLt a c := lexBytesCmp_trans_lt a b c h1 h2

theorem lexBytesLt_trichotomy (a b : List (BitVec 8)) :
    lexBytesLt a b ∨ a = b ∨ lexBytesLt b a := by
  simpa [lexBytesOrder_lt_iff] using StrictOrder.lt_or_eq_or_gt lexBytesOrder a b

/-- `memcmp`-style prefix-equality characterization: equal prefixes reduce to length comparison. -/
theorem lexBytesCmp_of_prefix_eq :
    ∀ (a b : List (BitVec 8)),
      (∀ i (hi : i < min a.length b.length),
        a[i]'(Nat.lt_of_lt_of_le hi (Nat.min_le_left ..)) =
        b[i]'(Nat.lt_of_lt_of_le hi (Nat.min_le_right ..))) →
      lexBytesCmp a b = compare a.length b.length
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: as, b :: bs, h => by
    have h0 : a = b := h 0 (by simp); subst h0
    simp only [lexBytesCmp, nat_compare_self, List.length_cons]
    rw [lexBytesCmp_of_prefix_eq as bs (fun i hi => by simpa using h (i + 1) (by simp; omega))]
    cases hc : compare as.length bs.length with
    | lt => exact (nat_compare_eq_lt.mpr (Nat.add_lt_add_right (nat_compare_eq_lt.mp hc) 1)).symm
    | eq => exact (nat_compare_eq_eq.mpr (congrArg (· + 1) (nat_compare_eq_eq.mp hc))).symm
    | gt => exact (nat_compare_eq_gt.mpr (Nat.add_lt_add_right (nat_compare_eq_gt.mp hc) 1)).symm

/-- `memcmp`-style first-difference characterization. -/
theorem lexBytesCmp_of_first_diff :
    ∀ (a b : List (BitVec 8)) (i : Nat) (ha : i < a.length) (hb : i < b.length),
      (∀ j (hj : j < i), a[j]'(by omega) = b[j]'(by omega)) →
      a[i] ≠ b[i] → lexBytesCmp a b = compare a[i].toNat b[i].toNat
  | [], _, _, ha, _, _, _ => by simp at ha
  | _, [], _, _, hb, _, _ => by simp at hb
  | a :: _, b :: _, 0, _, _, _, hne => by
    simp only [List.getElem_cons_zero] at hne ⊢; simp only [lexBytesCmp]
    cases hcmp : compare a.toNat b.toNat with
    | eq => exact False.elim (hne (BitVec.eq_of_toNat_eq (nat_compare_eq_eq.mp hcmp)))
    | lt => rfl
    | gt => rfl
  | a :: as, b :: bs, i + 1, ha, hb, hpre, hne => by
    have h0 : a = b := hpre 0 (by omega); subst h0
    simp only [lexBytesCmp, nat_compare_self, List.getElem_cons_succ] at hne ⊢
    exact lexBytesCmp_of_first_diff as bs i (by simp at ha; omega) (by simp at hb; omega)
      (fun j hj => by simpa using hpre (j + 1) (by omega)) hne

/-- Prefix-then-length decomposition matching `memcmp` on `min a.len b.len` + length tiebreak. -/
theorem lexBytesCmp_eq_prefix_then_len :
    ∀ a b : List (BitVec 8),
      lexBytesCmp a b =
        match lexBytesCmp (a.take (min a.length b.length)) (b.take (min a.length b.length)) with
        | .eq => compare a.length b.length
        | ord => ord
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    rw [show min (a :: as).length (b :: bs).length = min as.length bs.length + 1 by simp]
    simp only [List.take_succ_cons, lexBytesCmp, List.length_cons]
    cases compare a.toNat b.toNat with
    | lt => rfl
    | gt => rfl
    | eq =>
      rw [lexBytesCmp_eq_prefix_then_len as bs]
      cases lexBytesCmp (as.take (min as.length bs.length)) (bs.take (min as.length bs.length)) with
      | lt => rfl
      | gt => rfl
      | eq =>
        cases hc : compare as.length bs.length with
        | lt => exact (nat_compare_eq_lt.mpr (Nat.add_lt_add_right (nat_compare_eq_lt.mp hc) 1)).symm
        | eq => exact (nat_compare_eq_eq.mpr (congrArg (· + 1) (nat_compare_eq_eq.mp hc))).symm
        | gt => exact (nat_compare_eq_gt.mpr (Nat.add_lt_add_right (nat_compare_eq_gt.mp hc) 1)).symm

theorem insertListSorted_eq_updateListVal_of_some {K V : Type} (ord : StrictOrder K) :
    ∀ {xs : List (K × V)} {k : K} {vOld : V} (vNew : V),
      lookupList ord xs k = some vOld → IsStrictSorted ord (xs.map Prod.fst) →
      insertListSorted ord xs k vNew = updateListVal ord xs k vNew
  | [], _, _, _, hget, _ => by simp [lookupList] at hget
  | (k', _) :: rest, k, _, vNew, hget, hsort => by
    simp only [lookupList] at hget; simp only [insertListSorted, updateListVal]
    cases hcmp : ord.cmp k k' with
    | eq => have hk := (ord.cmp_eq_iff k k').mp hcmp; subst hk; simp
    | gt =>
      rw [hcmp] at hget; simp only [reduceCtorEq, ↓reduceIte] at hget ⊢
      rw [insertListSorted_eq_updateListVal_of_some ord vNew hget
        ((isStrictSorted_cons_iff ord k' (rest.map Prod.fst)).mp hsort).2]
    | lt =>
      rw [hcmp] at hget; simp only [reduceCtorEq, ↓reduceIte] at hget
      have hgt : ∀ p ∈ rest, ord.lt k p.1 := fun p hp =>
        ord.lt_trans hcmp (((isStrictSorted_cons_iff ord k' (rest.map Prod.fst)).mp hsort).1 p.1
          (List.mem_map_of_mem hp))
      rw [lookupList_none_of_all_gt ord hgt] at hget; simp at hget

private theorem updateListVal_append_of_none_left {K V : Type} (ord : StrictOrder K) :
    ∀ {xs ys : List (K × V)} {k : K} (vNew : V),
      lookupList ord xs k = none → updateListVal ord (xs ++ ys) k vNew = xs ++ updateListVal ord ys k vNew
  | [], _, _, _, _ => rfl
  | (_, _) :: rest, _, _, vNew, hnone => by
    simp only [lookupList] at hnone
    split at hnone
    · simp at hnone
    · next hne => simp only [List.cons_append, updateListVal, hne, ↓reduceIte]; rw [updateListVal_append_of_none_left ord vNew hnone]

private theorem overwrite_at_split {K V : Type} (ord : StrictOrder K)
    {pre suf : List (K × V)} {k : K} {vOld : V} (vNew : V)
    (hSort : IsStrictSorted ord ((pre ++ (k, vOld) :: suf).map Prod.fst)) :
    pre ++ (k, vNew) :: suf = updateListVal ord (pre ++ (k, vOld) :: suf) k vNew ∧
    pre ++ (k, vNew) :: suf = insertListSorted ord (pre ++ (k, vOld) :: suf) k vNew := by
  have hSortPS : IsStrictSorted ord (pre.map Prod.fst ++ k :: suf.map Prod.fst) := by
    simpa [List.map_append, List.map_cons] using hSort
  have hNonePre : lookupList ord pre k = none :=
    lookupList_none_of_all_lt ord fun p hp =>
      ((listStrictSorted_append_cons ord ..).mp hSortPS).2.2.1 p.1 (List.mem_map_of_mem hp)
  have hUpd : pre ++ (k, vNew) :: suf = updateListVal ord (pre ++ (k, vOld) :: suf) k vNew := by
    rw [updateListVal_append_of_none_left ord vNew hNonePre]; simp [updateListVal, ord.cmp_refl]
  have hSome : lookupList ord (pre ++ (k, vOld) :: suf) k = some vOld := by
    rw [lookupList_append, hNonePre]; simp [lookupList, ord.cmp_refl]
  exact ⟨hUpd, hUpd.trans (insertListSorted_eq_updateListVal_of_some ord vNew hSome hSort).symm⟩

/-- Key-collision overwrite in a leaf inside a zipper. -/
theorem zipper_leaf_overwrite {K V : Type} (ord : StrictOrder K)
    {z : BTreeZipper K V} {es : List (K × V)} {idx : Nat} {k : K} {vOld : V} (vNew : V)
    (hLenZ : BTreeZipper.LenWf z) (hHeightZ : BTreeZipper.HeightWf 0 z)
    (hLenL : if z.isEmpty then BTreeLenWf true (.leaf es) else BTreeLenWf false (.leaf es))
    (hSort : BTreeSorted ord (BTreeZipper.plug z (.leaf es)))
    (hget : es[idx]? = some (k, vOld)) :
    let rootOld := BTreeZipper.plug z (.leaf es)
    let rootNew := BTreeZipper.plug z (.leaf (es.set idx (k, vNew)))
    BTreeInv ord true z.length rootNew ∧ BTreeEdgeCountWf rootNew ∧
    rootNew.toList = updateListVal ord rootOld.toList k vNew ∧
    rootNew.toList = insertListSorted ord rootOld.toList k vNew ∧
    rootNew.size = rootOld.size ∧ rootNew.nodeCount = rootOld.nodeCount := by
  dsimp only
  have hFL1 : ∀ f ∈ z, f.leftChildren.length = f.leftEntries.length :=
    fun f hf => (BTreeZipper.frame_lengths_of_lenWf hLenZ f hf).1
  have ⟨hlt, hk⟩ := List.getElem?_eq_some_iff.mp hget
  have hEsSplit : es = es.take idx ++ (k, vOld) :: es.drop (idx + 1) := by
    have h1 := List.take_append_drop idx es; rw [List.drop_eq_getElem_cons hlt, hk] at h1; exact h1.symm
  let pre := BTreeZipper.leftToList z ++ es.take idx
  let suf := es.drop (idx + 1) ++ BTreeZipper.rightToList z
  have hOld : (BTreeZipper.plug z (.leaf es)).toList = pre ++ (k, vOld) :: suf := by
    rw [BTreeZipper.toList_plug z _ hFL1, BTreeNode.toList_leaf, hEsSplit]; simp [pre, suf, List.append_assoc]
  have hNew : (BTreeZipper.plug z (.leaf (es.set idx (k, vNew)))).toList = pre ++ (k, vNew) :: suf := by
    rw [BTreeZipper.toList_plug z _ hFL1, BTreeNode.toList_leaf,
      list_set_eq_take_cons_drop es idx (k, vNew) hlt]
    simp [pre, suf, List.append_assoc]
  have ⟨hUpd, hIns⟩ := overwrite_at_split ord (pre := pre) (suf := suf) (k := k) (vOld := vOld) vNew
    (by unfold BTreeSorted at hSort; rw [hOld] at hSort; exact hSort)
  have htoUpd : (BTreeZipper.plug z (.leaf (es.set idx (k, vNew)))).toList =
      updateListVal ord (BTreeZipper.plug z (.leaf es)).toList k vNew := by rw [hNew, hOld]; exact hUpd
  have htoIns : (BTreeZipper.plug z (.leaf (es.set idx (k, vNew)))).toList =
      insertListSorted ord (BTreeZipper.plug z (.leaf es)).toList k vNew := by rw [hNew, hOld]; exact hIns
  have hLenL' : if z.isEmpty then BTreeLenWf true (.leaf (es.set idx (k, vNew)))
      else BTreeLenWf false (.leaf (es.set idx (k, vNew))) := by
    cases hE : z.isEmpty <;> simp [hE, btreeLenWf_leaf_iff] at hLenL ⊢ <;> exact hLenL
  have hInv : BTreeInv ord true z.length (BTreeZipper.plug z (.leaf (es.set idx (k, vNew)))) := by
    refine ⟨BTreeZipper.lenWf_plug z _ hLenZ hLenL',
      by simpa [Nat.zero_add] using BTreeZipper.heightWf_plug z 0 _ hHeightZ (btreeHeightWf_leaf _), ?_⟩
    unfold BTreeSorted at hSort ⊢; rw [htoUpd, updateListVal_map_fst]; exact hSort
  refine ⟨hInv, btreeEdgeCountWf_of_lenWf hInv.1, htoUpd, htoIns, ?_, plug_nodeCount_leaf_same z es _⟩
  rw [BTreeZipper.size_plug z _ hFL1, BTreeZipper.size_plug z _ hFL1]; simp [BTreeNode.size_leaf]

/-- Key-collision overwrite in an internal node inside a zipper. -/
theorem zipper_internal_overwrite {K V : Type} (ord : StrictOrder K)
    {childH : Nat} {z : BTreeZipper K V} {es : List (K × V)} {cs : List (BTreeNode K V)}
    {idx : Nat} {k : K} {vOld : V} (vNew : V)
    (hLenZ : BTreeZipper.LenWf z) (hHeightZ : BTreeZipper.HeightWf (childH + 1) z)
    (hLenN : if z.isEmpty then BTreeLenWf true (.internal es cs) else BTreeLenWf false (.internal es cs))
    (hHeightN : BTreeHeightWf (childH + 1) (.internal es cs))
    (hSort : BTreeSorted ord (BTreeZipper.plug z (.internal es cs)))
    (hget : es[idx]? = some (k, vOld)) :
    let rootOld := BTreeZipper.plug z (.internal es cs)
    let rootNew := BTreeZipper.plug z (.internal (es.set idx (k, vNew)) cs)
    BTreeInv ord true (childH + 1 + z.length) rootNew ∧ BTreeEdgeCountWf rootNew ∧
    rootNew.toList = updateListVal ord rootOld.toList k vNew ∧
    rootNew.toList = insertListSorted ord rootOld.toList k vNew ∧
    rootNew.size = rootOld.size ∧ rootNew.nodeCount = rootOld.nodeCount := by
  dsimp only
  have hFL1 : ∀ f ∈ z, f.leftChildren.length = f.leftEntries.length :=
    fun f hf => (BTreeZipper.frame_lengths_of_lenWf hLenZ f hf).1
  have hcsLen : cs.length = es.length + 1 := by
    cases hE : z.isEmpty <;> simp [hE, btreeLenWf_internal_iff] at hLenN <;> exact hLenN.2.2.1
  have ⟨hlt, hk⟩ := List.getElem?_eq_some_iff.mp hget
  have hEsSplit : es = es.take idx ++ (k, vOld) :: es.drop (idx + 1) := by
    have h1 := List.take_append_drop idx es; rw [List.drop_eq_getElem_cons hlt, hk] at h1; exact h1.symm
  have hCsSplit : cs = cs.take (idx + 1) ++ cs.drop (idx + 1) := (List.take_append_drop ..).symm
  have hcsTakeLen : (cs.take (idx + 1)).length = (es.take idx).length + 1 := by
    simp [List.length_take]; omega
  have hNodeOld : (BTreeNode.internal es cs).toList =
      interleaveEntries (es.take idx) ((cs.take (idx + 1)).map BTreeNode.toList) ++
        (k, vOld) :: interleaveEntries (es.drop (idx + 1)) ((cs.drop (idx + 1)).map BTreeNode.toList) := by
    calc (BTreeNode.internal es cs).toList
      _ = interleaveEntries (es.take idx ++ (k, vOld) :: es.drop (idx + 1))
            ((cs.take (idx + 1) ++ cs.drop (idx + 1)).map BTreeNode.toList) := by
          rw [BTreeNode.toList_internal, ← hEsSplit, ← hCsSplit]
      _ = _ := by rw [List.map_append]; exact interleaveEntries_merge _ _ _ _ _ (by rw [List.length_map]; exact hcsTakeLen)
  have hNodeNew : (BTreeNode.internal (es.set idx (k, vNew)) cs).toList =
      interleaveEntries (es.take idx) ((cs.take (idx + 1)).map BTreeNode.toList) ++
        (k, vNew) :: interleaveEntries (es.drop (idx + 1)) ((cs.drop (idx + 1)).map BTreeNode.toList) := by
    calc (BTreeNode.internal (es.set idx (k, vNew)) cs).toList
      _ = interleaveEntries (es.take idx ++ (k, vNew) :: es.drop (idx + 1))
            ((cs.take (idx + 1) ++ cs.drop (idx + 1)).map BTreeNode.toList) := by
          rw [BTreeNode.toList_internal, list_set_eq_take_cons_drop es idx (k, vNew) hlt, ← hCsSplit]
      _ = _ := by rw [List.map_append]; exact interleaveEntries_merge _ _ _ _ _ (by rw [List.length_map]; exact hcsTakeLen)
  let pre := BTreeZipper.leftToList z ++
    interleaveEntries (es.take idx) ((cs.take (idx + 1)).map BTreeNode.toList)
  let suf := interleaveEntries (es.drop (idx + 1)) ((cs.drop (idx + 1)).map BTreeNode.toList) ++
    BTreeZipper.rightToList z
  have hOld : (BTreeZipper.plug z (.internal es cs)).toList = pre ++ (k, vOld) :: suf := by
    rw [BTreeZipper.toList_plug z _ hFL1, hNodeOld]; simp [pre, suf, List.append_assoc]
  have hNew : (BTreeZipper.plug z (.internal (es.set idx (k, vNew)) cs)).toList = pre ++ (k, vNew) :: suf := by
    rw [BTreeZipper.toList_plug z _ hFL1, hNodeNew]; simp [pre, suf, List.append_assoc]
  have ⟨hUpd, hIns⟩ := overwrite_at_split ord (pre := pre) (suf := suf) (k := k) (vOld := vOld) vNew
    (by unfold BTreeSorted at hSort; rw [hOld] at hSort; exact hSort)
  have htoUpd : (BTreeZipper.plug z (.internal (es.set idx (k, vNew)) cs)).toList =
      updateListVal ord (BTreeZipper.plug z (.internal es cs)).toList k vNew := by rw [hNew, hOld]; exact hUpd
  have htoIns : (BTreeZipper.plug z (.internal (es.set idx (k, vNew)) cs)).toList =
      insertListSorted ord (BTreeZipper.plug z (.internal es cs)).toList k vNew := by rw [hNew, hOld]; exact hIns
  have hLenN' : if z.isEmpty then BTreeLenWf true (.internal (es.set idx (k, vNew)) cs)
      else BTreeLenWf false (.internal (es.set idx (k, vNew)) cs) := by
    cases hE : z.isEmpty <;> simp [hE, btreeLenWf_internal_iff] at hLenN ⊢ <;> exact hLenN
  have hHeightN' : BTreeHeightWf (childH + 1) (.internal (es.set idx (k, vNew)) cs) := by
    rw [btreeHeightWf_internal_iff] at hHeightN ⊢; exact hHeightN
  have hInv : BTreeInv ord true (childH + 1 + z.length)
      (BTreeZipper.plug z (.internal (es.set idx (k, vNew)) cs)) := by
    refine ⟨BTreeZipper.lenWf_plug z _ hLenZ hLenN',
      BTreeZipper.heightWf_plug z (childH + 1) _ hHeightZ hHeightN', ?_⟩
    unfold BTreeSorted at hSort ⊢; rw [htoUpd, updateListVal_map_fst]; exact hSort
  refine ⟨hInv, btreeEdgeCountWf_of_lenWf hInv.1, htoUpd, htoIns, ?_, ?_⟩
  · rw [BTreeZipper.size_plug z _ hFL1, BTreeZipper.size_plug z _ hFL1,
      BTreeNode.size_internal _ cs (by simp [hcsLen]), BTreeNode.size_internal _ cs hcsLen]; simp
  · rw [BTreeZipper.nodeCount_plug, BTreeZipper.nodeCount_plug]; simp [BTreeNode.nodeCount_internal]

/-! ## Section 3: Recursive Subtree-Cloning Pure Theory (Layout-Parametric) -/

mutual
/-- Structural shape equality between two `BTreeNode`s. -/
@[expose] def BTreeSameShape {K V : Type} : BTreeNode K V → BTreeNode K V → Prop
  | .leaf es1, .leaf es2 => es1.length = es2.length
  | .internal es1 cs1, .internal es2 cs2 =>
      es1.length = es2.length ∧ cs1.length = cs2.length ∧ BTreeSameShapeList cs1 cs2
  | _, _ => False

/-- Pointwise `BTreeSameShape` on child lists. -/
@[expose] def BTreeSameShapeList {K V : Type} : List (BTreeNode K V) → List (BTreeNode K V) → Prop
  | [], [] => True
  | c1 :: r1, c2 :: r2 => BTreeSameShape c1 c2 ∧ BTreeSameShapeList r1 r2
  | _, _ => False
end

@[simp] theorem btreeSameShape_leaf_iff {K V : Type} (es1 es2 : List (K × V)) :
    BTreeSameShape (.leaf es1) (.leaf es2) ↔ es1.length = es2.length := Iff.rfl

@[simp] theorem btreeSameShape_internal_iff {K V : Type}
    (es1 es2 : List (K × V)) (cs1 cs2 : List (BTreeNode K V)) :
    BTreeSameShape (.internal es1 cs1) (.internal es2 cs2) ↔
      es1.length = es2.length ∧ cs1.length = cs2.length ∧ BTreeSameShapeList cs1 cs2 := Iff.rfl

theorem btreeSameShapeList_iff_getElem {K V : Type} :
    ∀ (cs1 cs2 : List (BTreeNode K V)),
      BTreeSameShapeList cs1 cs2 ↔
        ∃ hlen : cs1.length = cs2.length,
          ∀ i (hi : i < cs1.length), BTreeSameShape cs1[i] (cs2[i]'(hlen ▸ hi))
  | [], [] => ⟨fun _ => ⟨rfl, fun _ hi => by simp at hi⟩, fun _ => trivial⟩
  | [], _ :: _ => ⟨False.elim, fun ⟨h, _⟩ => by simp at h⟩
  | _ :: _, [] => ⟨False.elim, fun ⟨h, _⟩ => by simp at h⟩
  | c1 :: r1, c2 :: r2 => by
    simp only [BTreeSameShapeList, btreeSameShapeList_iff_getElem r1 r2]
    constructor
    · rintro ⟨hc, ⟨hlen, hr⟩⟩
      refine ⟨by simp [hlen], fun i hi => ?_⟩
      cases i with | zero => exact hc | succ j => exact hr j (by simp at hi; omega)
    · rintro ⟨hlen, h⟩
      refine ⟨h 0 (by simp), by simp at hlen; exact hlen, fun j hj => h (j + 1) (by simp; omega)⟩

mutual
theorem BTreeSameShape.refl {K V : Type} : ∀ t : BTreeNode K V, BTreeSameShape t t
  | .leaf _ => rfl
  | .internal _ cs => ⟨rfl, rfl, BTreeSameShapeList.refl cs⟩

theorem BTreeSameShapeList.refl {K V : Type} : ∀ cs : List (BTreeNode K V), BTreeSameShapeList cs cs
  | [] => trivial
  | c :: rest => ⟨BTreeSameShape.refl c, BTreeSameShapeList.refl rest⟩
end

mutual
theorem BTreeSameShape.symm {K V : Type} :
    ∀ (t1 t2 : BTreeNode K V), BTreeSameShape t1 t2 → BTreeSameShape t2 t1
  | .leaf _, .leaf _, h => Eq.symm h
  | .internal _ cs1, .internal _ cs2, ⟨he, hc, hcs⟩ =>
      ⟨he.symm, hc.symm, BTreeSameShapeList.symm cs1 cs2 hcs⟩
  | .leaf _, .internal _ _, h => False.elim h
  | .internal _ _, .leaf _, h => False.elim h

theorem BTreeSameShapeList.symm {K V : Type} :
    ∀ (cs1 cs2 : List (BTreeNode K V)), BTreeSameShapeList cs1 cs2 → BTreeSameShapeList cs2 cs1
  | [], [], _ => trivial
  | c1 :: r1, c2 :: r2, ⟨h, hr⟩ => ⟨BTreeSameShape.symm c1 c2 h, BTreeSameShapeList.symm r1 r2 hr⟩
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
end

mutual
theorem BTreeSameShape.nodeCount_eq {K V : Type} :
    ∀ (t1 t2 : BTreeNode K V), BTreeSameShape t1 t2 → t1.nodeCount = t2.nodeCount
  | .leaf _, .leaf _, _ => by simp [BTreeNode.nodeCount_leaf]
  | .internal _ cs1, .internal _ cs2, ⟨_, _, hcs⟩ => by
    simp only [BTreeNode.nodeCount_internal]; rw [BTreeSameShapeList.nodeCount_sum_eq cs1 cs2 hcs]
  | .leaf _, .internal _ _, h => False.elim h
  | .internal _ _, .leaf _, h => False.elim h

theorem BTreeSameShapeList.nodeCount_sum_eq {K V : Type} :
    ∀ (cs1 cs2 : List (BTreeNode K V)), BTreeSameShapeList cs1 cs2 →
      (cs1.map BTreeNode.nodeCount).sum = (cs2.map BTreeNode.nodeCount).sum
  | [], [], _ => rfl
  | c1 :: r1, c2 :: r2, ⟨hc, hr⟩ => by
    simp only [List.map_cons, List.sum_cons]
    rw [BTreeSameShape.nodeCount_eq c1 c2 hc, BTreeSameShapeList.nodeCount_sum_eq r1 r2 hr]
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
end

mutual
theorem BTreeSameShape.edgeCountWf_iff {K V : Type} :
    ∀ (t1 t2 : BTreeNode K V), BTreeSameShape t1 t2 → (BTreeEdgeCountWf t1 ↔ BTreeEdgeCountWf t2)
  | .leaf _, .leaf _, _ => by simp [btreeEdgeCountWf_leaf]
  | .internal _ cs1, .internal _ cs2, ⟨he, hc, hcs⟩ => by
    simp only [btreeEdgeCountWf_internal_iff]; rw [he, hc, BTreeSameShapeList.edgeCountWf_iff cs1 cs2 hcs]
  | .leaf _, .internal _ _, h => False.elim h
  | .internal _ _, .leaf _, h => False.elim h

theorem BTreeSameShapeList.edgeCountWf_iff {K V : Type} :
    ∀ (cs1 cs2 : List (BTreeNode K V)), BTreeSameShapeList cs1 cs2 →
      ((∀ c ∈ cs1, BTreeEdgeCountWf c) ↔ (∀ c ∈ cs2, BTreeEdgeCountWf c))
  | [], [], _ => by simp
  | c1 :: r1, c2 :: r2, ⟨hc, hr⟩ => by
    simp only [List.mem_cons, forall_eq_or_imp]
    rw [BTreeSameShape.edgeCountWf_iff c1 c2 hc, BTreeSameShapeList.edgeCountWf_iff r1 r2 hr]
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
end

mutual
theorem BTreeSameShape.size_eq {K V : Type} :
    ∀ (t1 t2 : BTreeNode K V), BTreeSameShape t1 t2 → BTreeEdgeCountWf t1 → t1.size = t2.size
  | .leaf _, .leaf _, he, _ => by simp only [BTreeSameShape] at he; simp [BTreeNode.size_leaf, he]
  | .internal es1 cs1, .internal es2 cs2, ⟨he, hc, hcs⟩, hwf => by
    rw [btreeEdgeCountWf_internal_iff] at hwf
    rw [BTreeNode.size_internal es1 cs1 hwf.1, BTreeNode.size_internal es2 cs2 (by omega), he,
      BTreeSameShapeList.size_sum_eq cs1 cs2 hcs hwf.2]
  | .leaf _, .internal _ _, h, _ => False.elim h
  | .internal _ _, .leaf _, h, _ => False.elim h

theorem BTreeSameShapeList.size_sum_eq {K V : Type} :
    ∀ (cs1 cs2 : List (BTreeNode K V)), BTreeSameShapeList cs1 cs2 →
      (∀ c ∈ cs1, BTreeEdgeCountWf c) →
      (cs1.map BTreeNode.size).sum = (cs2.map BTreeNode.size).sum
  | [], [], _, _ => rfl
  | c1 :: r1, c2 :: r2, ⟨hc, hr⟩, hwf => by
    simp only [List.map_cons, List.sum_cons]
    rw [BTreeSameShape.size_eq c1 c2 hc (hwf c1 (List.mem_cons_self ..)),
      BTreeSameShapeList.size_sum_eq r1 r2 hr (fun c h => hwf c (List.mem_cons_of_mem _ h))]
  | [], _ :: _, h, _ => False.elim h
  | _ :: _, [], h, _ => False.elim h
end

mutual
theorem BTreeSameShape.lenWf_iff {K V : Type} :
    ∀ (isRoot : Bool) (t1 t2 : BTreeNode K V),
      BTreeSameShape t1 t2 → (BTreeLenWf isRoot t1 ↔ BTreeLenWf isRoot t2)
  | isRoot, .leaf _, .leaf _, he => by simp only [BTreeSameShape] at he; simp [btreeLenWf_leaf_iff, he]
  | isRoot, .internal _ cs1, .internal _ cs2, ⟨he, hc, hcs⟩ => by
    simp only [btreeLenWf_internal_iff]; rw [he, hc, BTreeSameShapeList.lenWf_iff cs1 cs2 hcs]
  | _, .leaf _, .internal _ _, h => False.elim h
  | _, .internal _ _, .leaf _, h => False.elim h

theorem BTreeSameShapeList.lenWf_iff {K V : Type} :
    ∀ (cs1 cs2 : List (BTreeNode K V)), BTreeSameShapeList cs1 cs2 →
      ((∀ c ∈ cs1, BTreeLenWf false c) ↔ (∀ c ∈ cs2, BTreeLenWf false c))
  | [], [], _ => by simp
  | c1 :: r1, c2 :: r2, ⟨hc, hr⟩ => by
    simp only [List.mem_cons, forall_eq_or_imp]
    rw [BTreeSameShape.lenWf_iff false c1 c2 hc, BTreeSameShapeList.lenWf_iff r1 r2 hr]
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
end

mutual
theorem BTreeSameShape.heightWf_iff {K V : Type} :
    ∀ (h : Nat) (t1 t2 : BTreeNode K V),
      BTreeSameShape t1 t2 → (BTreeHeightWf h t1 ↔ BTreeHeightWf h t2)
  | 0, .leaf _, .leaf _, _ => by simp [btreeHeightWf_leaf]
  | 0, .internal _ _, .internal _ _, _ =>
    ⟨fun hh => False.elim (btreeHeightWf_zero_internal hh),
     fun hh => False.elim (btreeHeightWf_zero_internal hh)⟩
  | _ + 1, .leaf _, .leaf _, _ =>
    ⟨fun hh => False.elim (btreeHeightWf_succ_leaf hh),
     fun hh => False.elim (btreeHeightWf_succ_leaf hh)⟩
  | h + 1, .internal _ cs1, .internal _ cs2, ⟨_, _, hcs⟩ => by
    simp only [btreeHeightWf_internal_iff]; exact BTreeSameShapeList.heightWf_iff h cs1 cs2 hcs
  | _, .leaf _, .internal _ _, h => False.elim h
  | _, .internal _ _, .leaf _, h => False.elim h

theorem BTreeSameShapeList.heightWf_iff {K V : Type} :
    ∀ (h : Nat) (cs1 cs2 : List (BTreeNode K V)), BTreeSameShapeList cs1 cs2 →
      ((∀ c ∈ cs1, BTreeHeightWf h c) ↔ (∀ c ∈ cs2, BTreeHeightWf h c))
  | _, [], [], _ => by simp
  | h, c1 :: r1, c2 :: r2, ⟨hc, hr⟩ => by
    simp only [List.mem_cons, forall_eq_or_imp]
    rw [BTreeSameShape.heightWf_iff h c1 c2 hc, BTreeSameShapeList.heightWf_iff h r1 r2 hr]
  | _, [], _ :: _, h => False.elim h
  | _, _ :: _, [], h => False.elim h
end

mutual
/-- Layout-parametric pre-order allocation-size sequence for Rust's `clone_subtree`. -/
@[expose] def btreeCloneNodeSizes {K V : Type} (leafSz intSz : Nat) : BTreeNode K V → List Nat
  | .leaf _ => [leafSz]
  | .internal _ [] => [intSz]
  | .internal _ (c0 :: cs) =>
      btreeCloneNodeSizes leafSz intSz c0 ++ intSz :: btreeCloneNodeSizesList leafSz intSz cs

/-- Concatenated `btreeCloneNodeSizes` across a list of child subtrees. -/
@[expose] def btreeCloneNodeSizesList {K V : Type} (leafSz intSz : Nat) :
    List (BTreeNode K V) → List Nat
  | [] => []
  | c :: rest =>
      btreeCloneNodeSizes leafSz intSz c ++ btreeCloneNodeSizesList leafSz intSz rest
end

@[simp] theorem btreeCloneNodeSizes_leaf {K V : Type} (leafSz intSz : Nat) (es : List (K × V)) :
    btreeCloneNodeSizes leafSz intSz (.leaf es) = [leafSz] := rfl

@[simp] theorem btreeCloneNodeSizes_internal_nil {K V : Type} (leafSz intSz : Nat) (es : List (K × V)) :
    btreeCloneNodeSizes leafSz intSz (.internal es []) = [intSz] := rfl

@[simp] theorem btreeCloneNodeSizes_internal_cons {K V : Type} (leafSz intSz : Nat)
    (es : List (K × V)) (c0 : BTreeNode K V) (cs : List (BTreeNode K V)) :
    btreeCloneNodeSizes leafSz intSz (.internal es (c0 :: cs)) =
      btreeCloneNodeSizes leafSz intSz c0 ++ intSz :: btreeCloneNodeSizesList leafSz intSz cs := rfl

@[simp] theorem btreeCloneNodeSizesList_nil {K V : Type} (leafSz intSz : Nat) :
    btreeCloneNodeSizesList leafSz intSz ([] : List (BTreeNode K V)) = [] := rfl

@[simp] theorem btreeCloneNodeSizesList_cons {K V : Type} (leafSz intSz : Nat)
    (c : BTreeNode K V) (cs : List (BTreeNode K V)) :
    btreeCloneNodeSizesList leafSz intSz (c :: cs) =
      btreeCloneNodeSizes leafSz intSz c ++ btreeCloneNodeSizesList leafSz intSz cs := rfl

theorem btreeCloneNodeSizesList_append {K V : Type} (leafSz intSz : Nat) :
    ∀ cs1 cs2 : List (BTreeNode K V),
      btreeCloneNodeSizesList leafSz intSz (cs1 ++ cs2) =
        btreeCloneNodeSizesList leafSz intSz cs1 ++ btreeCloneNodeSizesList leafSz intSz cs2
  | [], _ => by simp
  | _ :: rest, cs2 => by
    simp only [List.cons_append, btreeCloneNodeSizesList_cons,
      btreeCloneNodeSizesList_append leafSz intSz rest cs2, List.append_assoc]

mutual
theorem btreeCloneNodeSizes_length {K V : Type} (leafSz intSz : Nat) :
    ∀ t : BTreeNode K V, (btreeCloneNodeSizes leafSz intSz t).length = t.nodeCount
  | .leaf _ => by simp [BTreeNode.nodeCount_leaf]
  | .internal _ [] => by simp [BTreeNode.nodeCount_internal]
  | .internal _ (c0 :: cs) => by
    simp only [btreeCloneNodeSizes_internal_cons, BTreeNode.nodeCount_internal,
      List.length_append, List.length_cons, List.map_cons, List.sum_cons]
    rw [btreeCloneNodeSizes_length leafSz intSz c0, btreeCloneNodeSizesList_length leafSz intSz cs]; omega

theorem btreeCloneNodeSizesList_length {K V : Type} (leafSz intSz : Nat) :
    ∀ cs : List (BTreeNode K V),
      (btreeCloneNodeSizesList leafSz intSz cs).length = (cs.map BTreeNode.nodeCount).sum
  | [] => rfl
  | c :: rest => by
    simp only [btreeCloneNodeSizesList_cons, List.length_append, List.map_cons, List.sum_cons]
    rw [btreeCloneNodeSizes_length leafSz intSz c, btreeCloneNodeSizesList_length leafSz intSz rest]
end

mutual
theorem btreeCloneNodeSizes_mem {K V : Type} (leafSz intSz : Nat) :
    ∀ (t : BTreeNode K V) {sz : Nat},
      sz ∈ btreeCloneNodeSizes leafSz intSz t → sz = leafSz ∨ sz = intSz
  | .leaf _, _, h => by simp at h; exact Or.inl h
  | .internal _ [], _, h => by simp at h; exact Or.inr h
  | .internal _ (c0 :: cs), _, h => by
    simp only [btreeCloneNodeSizes_internal_cons, List.mem_append, List.mem_cons] at h
    rcases h with h0 | rfl | hr
    · exact btreeCloneNodeSizes_mem leafSz intSz c0 h0
    · exact Or.inr rfl
    · exact btreeCloneNodeSizesList_mem leafSz intSz cs hr

theorem btreeCloneNodeSizesList_mem {K V : Type} (leafSz intSz : Nat) :
    ∀ (cs : List (BTreeNode K V)) {sz : Nat},
      sz ∈ btreeCloneNodeSizesList leafSz intSz cs → sz = leafSz ∨ sz = intSz
  | [], _, h => by simp at h
  | c :: rest, _, h => by
    simp only [btreeCloneNodeSizesList_cons, List.mem_append] at h
    rcases h with hc | hr
    · exact btreeCloneNodeSizes_mem leafSz intSz c hc
    · exact btreeCloneNodeSizesList_mem leafSz intSz rest hr
end

mutual
theorem btreeCloneNodeSizes_eq_of_sameShape {K V : Type} (leafSz intSz : Nat) :
    ∀ (t1 t2 : BTreeNode K V), BTreeSameShape t1 t2 →
      btreeCloneNodeSizes leafSz intSz t1 = btreeCloneNodeSizes leafSz intSz t2
  | .leaf _, .leaf _, _ => rfl
  | .internal _ [], .internal _ [], _ => rfl
  | .internal _ (c0 :: cs), .internal _ (d0 :: ds), ⟨_, _, ⟨h0, hrs⟩⟩ => by
    simp only [btreeCloneNodeSizes_internal_cons]
    rw [btreeCloneNodeSizes_eq_of_sameShape leafSz intSz c0 d0 h0,
      btreeCloneNodeSizesList_eq_of_sameShape leafSz intSz cs ds hrs]
  | .internal _ [], .internal _ (_ :: _), ⟨_, hc, _⟩ => by simp at hc
  | .internal _ (_ :: _), .internal _ [], ⟨_, hc, _⟩ => by simp at hc
  | .leaf _, .internal _ _, h => False.elim h
  | .internal _ _, .leaf _, h => False.elim h

theorem btreeCloneNodeSizesList_eq_of_sameShape {K V : Type} (leafSz intSz : Nat) :
    ∀ (cs1 cs2 : List (BTreeNode K V)), BTreeSameShapeList cs1 cs2 →
      btreeCloneNodeSizesList leafSz intSz cs1 = btreeCloneNodeSizesList leafSz intSz cs2
  | [], [], _ => rfl
  | c1 :: r1, c2 :: r2, ⟨hc, hr⟩ => by
    simp only [btreeCloneNodeSizesList_cons]
    rw [btreeCloneNodeSizes_eq_of_sameShape leafSz intSz c1 c2 hc,
      btreeCloneNodeSizesList_eq_of_sameShape leafSz intSz r1 r2 hr]
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
end

/-- Transparent uniform-height predicate on `BTreeNode` (equivalent to `BTreeHeightWf`). -/
@[expose] def BTreeUniformHeight {K V : Type} : Nat → BTreeNode K V → Prop
  | 0, .leaf _ => True
  | 0, .internal _ _ => False
  | _ + 1, .leaf _ => False
  | h + 1, .internal _ cs => ∀ c ∈ cs, BTreeUniformHeight h c

theorem BTreeUniformHeight.toBTreeHeightWf {K V : Type} :
    ∀ {h : Nat} {t : BTreeNode K V}, BTreeUniformHeight h t → BTreeHeightWf h t
  | 0, .leaf es, _ => btreeHeightWf_leaf es
  | 0, .internal _ _, hh => False.elim hh
  | _ + 1, .leaf _, hh => False.elim hh
  | h + 1, .internal es cs, hh =>
      (btreeHeightWf_internal_iff h es cs).mpr fun c hc => (hh c hc).toBTreeHeightWf

theorem BTreeUniformHeight.of_heightWf {K V : Type} :
    ∀ {h : Nat} {t : BTreeNode K V}, BTreeHeightWf h t → BTreeUniformHeight h t
  | 0, .leaf _, _ => trivial
  | 0, .internal _ _, hh => False.elim (btreeHeightWf_zero_internal hh)
  | _ + 1, .leaf _, hh => False.elim (btreeHeightWf_succ_leaf hh)
  | h + 1, .internal es cs, hh => fun c hc =>
      BTreeUniformHeight.of_heightWf ((btreeHeightWf_internal_iff h es cs).mp hh c hc)

theorem btree_internal_height_le_32 {K V : Type} {h : Nat} {t : BTreeNode K V}
    (hlen : BTreeLenWf true t) (hh : BTreeUniformHeight h t) (hsz : t.size < 2 ^ 64) : h ≤ 32 :=
  Nat.le_of_lt (btree_height_lt_32_of_wf hlen hh.toBTreeHeightWf hsz)

/-- Incremental step for `interleaveEntries` when cloning an internal node one slot at a time. -/
theorem interleaveEntries_take_succ {K V : Type}
    (es : List (K × V)) (cs : List (List (K × V))) (hcs : cs.length = es.length + 1)
    {i : Nat} (hi : i < es.length) :
    interleaveEntries (es.take (i + 1)) (cs.take (i + 2)) =
      interleaveEntries (es.take i) (cs.take (i + 1)) ++ es[i] :: cs[i + 1]'(by omega) := by
  rw [List.take_succ_eq_append_getElem hi,
    List.take_succ_eq_append_getElem (by omega : i + 1 < cs.length)]
  exact interleaveEntries_snoc (es.take i) (cs.take (i + 1)) es[i] (cs[i + 1]'(by omega))
    (by simp [List.length_take]; omega)

/-- Incremental `toList` step for an internal-node clone loop over `i < es.length`. -/
theorem toList_internal_take_succ {K V : Type}
    (es : List (K × V)) (cs : List (BTreeNode K V)) (hcs : cs.length = es.length + 1)
    {i : Nat} (hi : i < es.length) :
    (BTreeNode.internal (es.take (i + 1)) (cs.take (i + 2))).toList =
      (BTreeNode.internal (es.take i) (cs.take (i + 1))).toList ++
        es[i] :: (cs[i + 1]'(by omega)).toList := by
  simp only [BTreeNode.toList_internal]
  simpa [List.map_take] using interleaveEntries_take_succ es (cs.map BTreeNode.toList) (by simp [hcs]) hi

theorem toList_internal_take_zero {K V : Type}
    (es : List (K × V)) (c0 : BTreeNode K V) (cs : List (BTreeNode K V)) :
    (BTreeNode.internal (es.take 0) ((c0 :: cs).take 1)).toList = c0.toList := by
  simp [BTreeNode.toList_internal, interleaveEntries]

end

end VerifiedLibraries.RustStd.BTreeMap
