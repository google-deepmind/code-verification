/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Pure.BTreeMapZipPure
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeAt

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.Focus

/-!
# Layout-Parametric Header/Body-Split B-Tree Ownership & Tracked-Edge Zipper (`VerifiedLibraries.RustStd.Proofs.Collections.BTreeMapZipperAt`)

ISA-level AtomSep separation-logic algebra (independent of ProofLib V2/V5) supporting generic
`alloc::collections::btree::BTreeMap<K, V>` rebalancing and removal over arbitrary
`L : BTreeNodeLayout`, allocator ownership `block : BitVec 64 → Nat → SepProp`, and detached
heap payload predicates `keyHeap : List (BitVec 8) → K → SepProp`,
`valHeap : List (BitVec 8) → V → SepProp`:

1. **Relocatable element representations & fixed-stride byte-slot algebra**:
   `relocRep`, `HeapElemsOwn` (`_nil`, `_cons`, `_append`, `_split_at`, `_bsl`, `_bsr`, `_mt`),
   `rustElemsAt_relocRep_equiv`, and fixed-stride `ptsTo` / `ptsToUninit` split/join/repack lemmas.
2. **Header/body-split raw slots & node/children ownership**:
   `BTreeParentHdrAt`, `BTreeParentHdrsAt`, `BTreeRawNodeSlotsAt`, `BTreeRawEdgesSlotsAt`,
   `BTreeNodeBodyKV`, `BTreeChildrenOwnKV`, `BTreeNodeOwnKV`, `BTreeChildrenBodyKV`,
   header-splitting (`btreeNodeOwnKV_eq_hdr_body`, `btreeChildrenOwnKV_split_hdrs`),
   raw-slot open/close equivalences, and exact bridge `btreeNodeOwnKV_equiv_rustBTreeNodeAt`
   to `RustBTreeNodeAt`.
3. **Header/body-split zipper frames, segments, & reparenting-invariant tracked leaf-edge zipper**:
   `BTreeFrameBodyKV`, `BTreeFrameOwnKV`, `BTreeZipSegOwnKV`, `BTreeEdgeZipBodyKV`,
   `BTreeEdgeZipOwnKV`, `BTreeChildrenFocusBodyKV`, and `BTreeChildrenFocusOwnKV`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.BTreeMap

open Arm64 Arm64.Process AtomSep VerifiedLibraries.RustStd VerifiedLibraries.RustStd.Pure
  VerifiedLibraries.RustStd.Pure.BTree VerifiedLibraries.RustStd.Collections

/-! ## 1. Detached-Bytes Relocatable Representation & Fixed-Stride Byte-Slot Helpers -/

/-- Relocatable element representation separating the `sz`-byte inline slot at `p` from
    out-of-line heap ownership `heap bs a`. -/
@[expose] def relocRep {α : Type} (sz : Nat) (heap : List (BitVec 8) → α → SepProp)
    (p : BitVec 64) (a : α) : SepProp :=
  ∃ₛ bs : List (BitVec 8), ⌜bs.length = sz⌝ ∗ ptsTo p .full bs ∗ heap bs a

/-- Pointwise heap-payload ownership pairing detached byte chunks `bss` with elements `xs`. -/
@[expose] def HeapElemsOwn {α : Type} (elemHeap : List (BitVec 8) → α → SepProp) :
    List (List (BitVec 8)) → List α → SepProp
  | [], [] => emp
  | bs :: bss, x :: xs => elemHeap bs x ∗ HeapElemsOwn elemHeap bss xs
  | _, _ => ⌜False⌝

section HeapElems
variable {α : Type} (elemHeap : List (BitVec 8) → α → SepProp)

@[simp] theorem HeapElemsOwn_nil : HeapElemsOwn elemHeap [] [] = emp := rfl

@[simp] theorem HeapElemsOwn_cons (bs : List (BitVec 8)) (bss : List (List (BitVec 8)))
    (x : α) (xs : List α) :
    HeapElemsOwn elemHeap (bs :: bss) (x :: xs) = (elemHeap bs x ∗ HeapElemsOwn elemHeap bss xs) := rfl

@[simp] theorem HeapElemsOwn_singleton (bs : List (BitVec 8)) (x : α) :
    HeapElemsOwn elemHeap [bs] [x] = elemHeap bs x := by simp [HeapElemsOwn, sepConj_emp]

theorem HeapElemsOwn_length_eq :
    ∀ (bss : List (List (BitVec 8))) (xs : List α),
      HeapElemsOwn elemHeap bss xs ⊢ ⌜bss.length = xs.length⌝ ∗ HeapElemsOwn elemHeap bss xs
  | [], [] => pure_sepConj_intro_left rfl Entails.rfl
  | [], _ :: _ => pure_elim False.elim
  | _ :: _, [] => pure_elim False.elim
  | bs :: bss, x :: xs => by
      simp only [HeapElemsOwn_cons, List.length_cons]
      refine Entails.trans (sepConj_mono Entails.rfl (HeapElemsOwn_length_eq bss xs)) ?_
      refine Entails.trans (by sep_perm :
        (elemHeap bs x ∗ ⌜bss.length = xs.length⌝ ∗ HeapElemsOwn elemHeap bss xs) ⊢
        (⌜bss.length = xs.length⌝ ∗ elemHeap bs x ∗ HeapElemsOwn elemHeap bss xs)) ?_
      exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left (by omega) Entails.rfl

theorem HeapElemsOwn_append :
    ∀ (bss1 bss2 : List (List (BitVec 8))) (xs1 xs2 : List α), bss1.length = xs1.length →
      HeapElemsOwn elemHeap (bss1 ++ bss2) (xs1 ++ xs2) =
        (HeapElemsOwn elemHeap bss1 xs1 ∗ HeapElemsOwn elemHeap bss2 xs2)
  | [], _, [], _, _ => by simp [emp_sepConj]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h
  | bs :: bss1, bss2, x :: xs1, xs2, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.cons_append, HeapElemsOwn_cons]
      rw [HeapElemsOwn_append bss1 bss2 xs1 xs2 h]; sep_perm

theorem HeapElemsOwn_split_at {bss : List (List (BitVec 8))} {xs : List α}
    (hlen : bss.length = xs.length) (i : Nat) :
    HeapElemsOwn elemHeap bss xs =
      (HeapElemsOwn elemHeap (bss.take i) (xs.take i) ∗
        HeapElemsOwn elemHeap (bss.drop i) (xs.drop i)) := by
  conv => lhs; rw [← List.take_append_drop i bss, ← List.take_append_drop i xs]
  exact HeapElemsOwn_append elemHeap _ _ _ _ (by simp [hlen])

theorem HeapElemsOwn_split_slot {bss : List (List (BitVec 8))} {xs : List α}
    (hlen : bss.length = xs.length) {i : Nat} (hi : i < xs.length) :
    HeapElemsOwn elemHeap bss xs =
      (HeapElemsOwn elemHeap (bss.take i) (xs.take i) ∗
        elemHeap (bss[i]'(by omega)) (xs[i]'hi) ∗
        HeapElemsOwn elemHeap (bss.drop (i + 1)) (xs.drop (i + 1))) := by
  rw [HeapElemsOwn_split_at elemHeap hlen i,
      List.drop_eq_getElem_cons (by omega : i < bss.length),
      List.drop_eq_getElem_cons hi, HeapElemsOwn_cons]

/-- `HeapElemsOwn` rearrangement for `BalancingContext::bulk_steal_left(count)`. -/
theorem HeapElemsOwn_bsl {lb rb : List (List (BitVec 8))} {l r : List α}
    {sepB : List (BitVec 8)} {sep : α} {count : Nat}
    (h1 : 1 ≤ count) (h2 : count ≤ l.length) (hl : lb.length = l.length) :
    (HeapElemsOwn elemHeap lb l ∗ elemHeap sepB sep ∗ HeapElemsOwn elemHeap rb r) =
      (HeapElemsOwn elemHeap (bslNewLeft lb count) (bslNewLeft l count) ∗
        elemHeap (lb[lb.length - count]'(by omega)) (l[l.length - count]'(by omega)) ∗
        HeapElemsOwn elemHeap (bslNewRight lb sepB rb count) (bslNewRight l sep r count)) := by
  simp only [bslNewLeft, bslNewRight, hl]
  rw [HeapElemsOwn_split_slot elemHeap hl (i := l.length - count) (by omega),
      HeapElemsOwn_append elemHeap _ _ _ _ (by simp [hl]), HeapElemsOwn_cons]; sep_perm

/-- `HeapElemsOwn` rearrangement for `BalancingContext::bulk_steal_right(count)`. -/
theorem HeapElemsOwn_bsr {lb rb : List (List (BitVec 8))} {l r : List α}
    {sepB : List (BitVec 8)} {sep : α} {count : Nat}
    (h1 : 1 ≤ count) (h2 : count ≤ r.length)
    (hl : lb.length = l.length) (hr : rb.length = r.length) :
    (HeapElemsOwn elemHeap lb l ∗ elemHeap sepB sep ∗ HeapElemsOwn elemHeap rb r) =
      (HeapElemsOwn elemHeap (bsrNewLeft lb sepB rb count) (bsrNewLeft l sep r count) ∗
        elemHeap (rb[count - 1]'(by omega)) (r[count - 1]'(by omega)) ∗
        HeapElemsOwn elemHeap (bsrNewRight rb count) (bsrNewRight r count)) := by
  have hsucc : count - 1 + 1 = count := by omega
  simp only [bsrNewLeft, bsrNewRight]
  rw [HeapElemsOwn_split_slot elemHeap hr (i := count - 1) (by omega), hsucc,
      HeapElemsOwn_append elemHeap lb _ l _ hl, HeapElemsOwn_cons]; sep_perm

/-- `HeapElemsOwn` rearrangement for `BalancingContext::merge_tracking_child_edge` (merged child). -/
theorem HeapElemsOwn_mt {lb rb : List (List (BitVec 8))} {l r : List α}
    {sepB : List (BitVec 8)} {sep : α} (hl : lb.length = l.length) :
    (HeapElemsOwn elemHeap lb l ∗ elemHeap sepB sep ∗ HeapElemsOwn elemHeap rb r) =
      HeapElemsOwn elemHeap (mtNewLeft lb sepB rb) (mtNewLeft l sep r) := by
  simp only [mtNewLeft]; rw [HeapElemsOwn_append elemHeap lb _ l _ hl, HeapElemsOwn_cons]

/-- `HeapElemsOwn` rearrangement for removing separator `idx` from a parent node (`mtNewParent`). -/
theorem HeapElemsOwn_mt_parent {pb : List (List (BitVec 8))} {p : List α}
    (hp : pb.length = p.length) {idx : Nat} (hidx : idx < p.length) :
    HeapElemsOwn elemHeap pb p =
      (elemHeap (pb[idx]'(by omega)) (p[idx]'hidx) ∗
        HeapElemsOwn elemHeap (mtNewParent pb idx) (mtNewParent p idx)) := by
  simp only [mtNewParent]
  rw [HeapElemsOwn_split_slot elemHeap hp hidx,
      HeapElemsOwn_append elemHeap _ _ _ _ (by simp [hp])]; sep_perm

/-- Bridge between `RustElemsAt sz (relocRep sz elemHeap)` and a contiguous byte slice plus
    detached `HeapElemsOwn`. -/
theorem rustElemsAt_relocRep_equiv (sz : Nat) (p : BitVec 64) (xs : List α)
    (h264 : sz * xs.length ≤ 2 ^ 64) :
    RustElemsAt sz (relocRep sz elemHeap) p xs =
      ∃ₛ bss : List (List (BitVec 8)),
        ⌜bss.length = xs.length ∧ AllLen sz bss⌝ ∗
        ptsTo p .full bss.flatten ∗
        HeapElemsOwn elemHeap bss xs := by
  induction xs generalizing p with
  | nil =>
      apply Entails.antisymm
      · refine Entails.trans ?_ (sepExists_intro _ [])
        refine pure_sepConj_intro_left ⟨rfl, allLen_nil sz⟩ ?_
        simp only [List.flatten_nil, ptsTo_nil, HeapElemsOwn_nil, emp_sepConj, RustElemsAt_nil]
        exact Entails.rfl
      · refine sepExists_elim fun bss => pure_sepConj_elim_left fun ⟨hlen, _⟩ => ?_
        cases bss with
        | nil => simp only [List.flatten_nil, ptsTo_nil, HeapElemsOwn_nil, emp_sepConj, RustElemsAt_nil]; exact Entails.rfl
        | cons _ _ => simp at hlen
  | cons x xs ih =>
      simp only [List.length_cons] at h264
      have hmul : sz + sz * xs.length = sz * (xs.length + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      simp only [RustElemsAt_cons, relocRep]
      rw [ih (p + BitVec.ofNat 64 sz) (by omega)]
      apply Entails.antisymm
      · rw [sepExists_sepConj_left]; refine sepExists_elim fun b => ?_
        rw [sepExists_sepConj_right]; refine sepExists_elim fun bss => ?_
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hb => ?_)
        refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun ⟨hlen, hall⟩ => ?_)
        refine Entails.trans ?_ (sepExists_intro _ (b :: bss))
        have hsum : b.length + bss.flatten.length ≤ 2 ^ 64 := by rw [hb, allLen_flatten_length hall, hlen]; omega
        rw [List.flatten_cons, ptsTo_append hsum, hb, HeapElemsOwn_cons]
        sep_frame; exact ⟨by simp [hlen], allLen_cons.mpr ⟨hb, hall⟩⟩
      · refine sepExists_elim fun bss => pure_sepConj_elim_left fun ⟨hlen, hall⟩ => ?_
        cases bss with
        | nil => simp at hlen
        | cons b rest =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            rcases allLen_cons.mp hall with ⟨hb, hrest⟩
            have hsum : b.length + rest.flatten.length ≤ 2 ^ 64 := by rw [hb, allLen_flatten_length hrest, hlen]; omega
            rw [List.flatten_cons, ptsTo_append hsum, hb, HeapElemsOwn_cons]
            refine Entails.trans ?_ (sepConj_mono (sepExists_intro _ b) (sepExists_intro _ rest))
            refine Entails.trans ?_
              (sepConj_mono (pure_sepConj_intro_left hb Entails.rfl)
                (pure_sepConj_intro_left ⟨hlen, hrest⟩ Entails.rfl))
            sep_perm
end HeapElems

private theorem bv64_add_add_ofNat (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

section ByteSlots
variable {base : BitVec 64} {stride : Nat}

/-- Join two contiguous fixed-stride `ptsTo` chunks into one flattened `ptsTo`. -/
theorem ptsTo_allLen_append {xs ys : List (List (BitVec 8))}
    (hx : AllLen stride xs) (hy : AllLen stride ys)
    (h64 : stride * (xs.length + ys.length) ≤ 2 ^ 64) :
    ptsTo base .full (xs ++ ys).flatten =
      (ptsTo base .full xs.flatten ∗
        ptsTo (base + BitVec.ofNat 64 (stride * xs.length)) .full ys.flatten) := by
  have hlx := allLen_flatten_length hx
  have hly := allLen_flatten_length hy
  rw [List.flatten_append, ptsTo_append (by rw [hlx, hly, ← Nat.mul_add]; exact h64), hlx]

/-- Split a fixed-stride `ptsTo` array at element index `i`. -/
theorem ptsTo_allLen_split_at {xs : List (List (BitVec 8))}
    (h : AllLen stride xs) {i : Nat} (hi : i ≤ xs.length) (h64 : stride * xs.length ≤ 2 ^ 64) :
    ptsTo base .full xs.flatten =
      (ptsTo base .full (xs.take i).flatten ∗
        ptsTo (base + BitVec.ofNat 64 (stride * i)) .full (xs.drop i).flatten) := by
  have hlen : (xs.take i).length = i := List.length_take_of_le hi
  have htot : (xs.take i).length + (xs.drop i).length = xs.length := by rw [hlen, List.length_drop]; omega
  conv => lhs; rw [← List.take_append_drop i xs]
  rw [ptsTo_allLen_append (allLen_take h i) (allLen_drop h i) (by rw [htot]; exact h64), hlen]

/-- Split a fixed-stride `ptsTo` array into prefix `[0, i)`, middle `[i, i + k)`, and suffix `[i + k, n)`. -/
theorem ptsTo_allLen_split_range {xs : List (List (BitVec 8))}
    (h : AllLen stride xs) {i k : Nat} (hik : i + k ≤ xs.length)
    (h64 : stride * xs.length ≤ 2 ^ 64) :
    ptsTo base .full xs.flatten =
      (ptsTo base .full (xs.take i).flatten ∗
        ptsTo (base + BitVec.ofNat 64 (stride * i)) .full ((xs.drop i).take k).flatten ∗
        ptsTo (base + BitVec.ofNat 64 (stride * (i + k))) .full (xs.drop (i + k)).flatten) := by
  rw [ptsTo_allLen_split_at h (i := i) (by omega) h64]
  have hdrop64 : stride * (xs.drop i).length ≤ 2 ^ 64 := by
    rw [List.length_drop]; exact Nat.le_trans (Nat.mul_le_mul_left stride (Nat.sub_le _ _)) h64
  rw [ptsTo_allLen_split_at (allLen_drop h i) (i := k) (by rw [List.length_drop]; omega) hdrop64,
      List.drop_drop, bv64_add_add_ofNat, ← Nat.mul_add]

/-- Focus a single fixed-stride slot `xs[i]` out of a contiguous `ptsTo` byte array. -/
theorem ptsTo_allLen_split_slot {xs : List (List (BitVec 8))}
    (h : AllLen stride xs) {i : Nat} (hi : i < xs.length) (h64 : stride * xs.length ≤ 2 ^ 64) :
    ptsTo base .full xs.flatten =
      (ptsTo base .full (xs.take i).flatten ∗
        ptsTo (base + BitVec.ofNat 64 (stride * i)) .full (xs[i]'hi) ∗
        ptsTo (base + BitVec.ofNat 64 (stride * (i + 1))) .full (xs.drop (i + 1)).flatten) := by
  have h1 := ptsTo_allLen_split_range (base := base) h (i := i) (k := 1) (by omega) h64
  have hd : (xs.drop i).take 1 = [xs[i]'hi] := by rw [List.drop_eq_getElem_cons hi]; rfl
  simpa [hd] using h1

/-- Rejoin a modified fixed-stride slot `v` back into `xs.set i v`. -/
theorem ptsTo_allLen_rejoin_slot {xs : List (List (BitVec 8))}
    (h : AllLen stride xs) {i : Nat} (hi : i < xs.length) {v : List (BitVec 8)}
    (hv : v.length = stride) (h64 : stride * xs.length ≤ 2 ^ 64) :
    (ptsTo base .full (xs.take i).flatten ∗
      ptsTo (base + BitVec.ofNat 64 (stride * i)) .full v ∗
      ptsTo (base + BitVec.ofNat 64 (stride * (i + 1))) .full (xs.drop (i + 1)).flatten) =
      ptsTo base .full (xs.set i v).flatten := by
  have hs := ptsTo_allLen_split_slot (base := base) (allLen_set h (i := i) hv) (i := i)
    (by simpa using hi) (by simpa using h64)
  have ht : (xs.set i v).take i = xs.take i := by
    apply List.ext_getElem (by simp); intro j hj _; simp only [List.length_take] at hj
    simp [List.getElem_take, List.getElem_set_ne (show i ≠ j by omega)]
  have hd : (xs.set i v).drop (i + 1) = xs.drop (i + 1) := by
    apply List.ext_getElem (by simp); intro j _ _
    simp [List.getElem_drop, List.getElem_set_ne (show i ≠ i + 1 + j by omega)]
  rw [hs, ht, hd]; simp

/-- Rejoin a spliced middle chunk `mid` of length `k` into `newXs = xs.take i ++ mid ++ xs.drop (i + k)`. -/
theorem ptsTo_allLen_join_splice {xs mid newXs : List (List (BitVec 8))} {i k : Nat}
    (hx : AllLen stride xs) (hm : AllLen stride mid)
    (hik : i + k ≤ xs.length) (hmid : mid.length = k) (h64 : stride * xs.length ≤ 2 ^ 64)
    (heq : xs.take i ++ mid ++ xs.drop (i + k) = newXs) :
    (ptsTo base .full (xs.take i).flatten ∗
      ptsTo (base + BitVec.ofNat 64 (stride * i)) .full mid.flatten ∗
      ptsTo (base + BitVec.ofNat 64 (stride * (i + k))) .full (xs.drop (i + k)).flatten) =
      ptsTo base .full newXs.flatten := by
  have h1 : (xs.take i ++ mid).length = i + k := by simp [List.length_take, hmid]; omega
  have h2 : (xs.take i).length = i := List.length_take_of_le (by omega)
  rw [← heq, ptsTo_allLen_append (allLen_append.mpr ⟨allLen_take hx i, hm⟩) (allLen_drop hx (i + k))
        (by rw [h1, List.length_drop, Nat.add_sub_of_le hik]; exact h64),
      h1, ptsTo_allLen_append (allLen_take hx i) hm
        (by rw [h2, hmid]; exact Nat.le_trans (Nat.mul_le_mul_left stride hik) h64), h2]
  sep_perm

/-- Demote a fixed-stride `ptsTo` byte array to `ptsToUninit` via `bupd`. -/
theorem ptsTo_allLen_to_uninit {xs : List (List (BitVec 8))} (h : AllLen stride xs) :
    ptsTo base .full xs.flatten ⊢ |==> ptsToUninit base (stride * xs.length) := by
  simpa [allLen_flatten_length h] using ptsTo_uninit_of_full base xs.flatten

/-- Demote the suffix `[len, cap)` of a full-capacity `ptsTo` array back into `ptsToUninit`. -/
theorem ptsTo_uninit_repack {cap len : Nat} {xs : List (List (BitVec 8))}
    (h : AllLen stride xs) (hcap : xs.length = cap) (hle : len ≤ cap)
    (h64 : stride * cap ≤ 2 ^ 64) :
    ptsTo base .full xs.flatten ⊢
      |==> (ptsTo base .full (xs.take len).flatten ∗
            ptsToUninit (base + BitVec.ofNat 64 (stride * len)) (stride * (cap - len))) := by
  rw [ptsTo_allLen_split_at h (i := len) (by omega) (by rw [hcap]; exact h64)]
  refine Entails.trans (sepConj_mono Entails.rfl (ptsTo_allLen_to_uninit (allLen_drop h len))) ?_
  rw [show (xs.drop len).length = cap - len by simp [hcap]]
  exact Entails.trans (Entails.of_eq (sepConj_comm _ _))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono (Entails.of_eq (sepConj_comm _ _))))
end ByteSlots

/-- Bridge `RustElemsAt 8 (fun p c => ptsToU64 p .full c)` to a flattened `leBytes64` byte slice. -/
theorem rustElemsAt_edges_eq_ptsTo (base : BitVec 64) (es : List (BitVec 64))
    (h64 : 8 * es.length ≤ 2 ^ 64) :
    RustElemsAt 8 (fun p c => ptsToU64 p .full c) base es =
      ptsTo base .full (es.map AsmCore.leBytes64).flatten := by
  have heq : (fun (p : BitVec 64) (c : BitVec 64) => ptsToU64 p .full c) =
      (fun p c => ptsTo p .full (AsmCore.leBytes64 c)) := rfl
  have hfm : ∀ xs : List (BitVec 64), xs.flatMap AsmCore.leBytes64 = (xs.map AsmCore.leBytes64).flatten := by
    intro xs; induction xs with | nil => rfl | cons _ _ ih => simp [List.flatMap_cons, ih]
  rw [heq, RustElemsAt_flatBytes_eq_ptsTo (fun c => by simp [AsmCore.leBytes64]) base es h64, hfm es]

/-- Demote the trailing edge slots `[liveLen, cap)` into `ptsToUninit`. -/
theorem ptsTo_uninit_repack_edges {base : BitVec 64} {cap liveLen : Nat}
    {es : List (BitVec 64)} (hcap : es.length = cap) (hle : liveLen ≤ cap)
    (h64 : 8 * cap ≤ 2 ^ 64) :
    ptsTo base .full (es.map AsmCore.leBytes64).flatten ⊢
      |==> (ptsTo base .full ((es.take liveLen).map AsmCore.leBytes64).flatten ∗
            ptsToUninit (base + BitVec.ofNat 64 (8 * liveLen)) (8 * (cap - liveLen))) := by
  simpa [List.map_take] using
    ptsTo_uninit_repack (base := base) (stride := 8) (cap := cap) (len := liveLen)
      (allLen_map_leBytes64 es) (by simpa using hcap) hle h64

/-! ## 2. Header/Body-Split Raw Slots & Node/Children Ownership -/

/-- Ownership of a node's `parent_idx` slot (`uninit(2)` for root, `ptsToU16 idx` for child). -/
@[expose] def BTreeParentIdxAt (L : BTreeNodeLayout) (nodePtr : BitVec 64) : Option Nat → SepProp
  | none => ptsToUninit (L.parentIdxPtr nodePtr) 2
  | some idx => ptsToU16 (L.parentIdxPtr nodePtr) .full (BitVec.ofNat 16 idx)

/-- Parent-backpointer header ownership for one B-tree node (`parent` + `parent_idx`). -/
@[expose] def BTreeParentHdrAt (L : BTreeNodeLayout) (nodePtr parentPtr : BitVec 64)
    (parentIdx? : Option Nat) : SepProp :=
  ptsToU64 (L.parentPtr nodePtr) .full parentPtr ∗ BTreeParentIdxAt L nodePtr parentIdx?

/-- Contiguous list of child parent-backpointer headers belonging to `parentPtr` starting at `startIdx`. -/
@[expose] def BTreeParentHdrsAt (L : BTreeNodeLayout) (parentPtr : BitVec 64) (startIdx : Nat) :
    List (BitVec 64) → SepProp
  | [] => emp
  | cp :: cps =>
      BTreeParentHdrAt L cp parentPtr (some startIdx) ∗
      BTreeParentHdrsAt L parentPtr (startIdx + 1) cps

section ParentHdrs
variable (L : BTreeNodeLayout) (parentPtr : BitVec 64)

@[simp] theorem BTreeParentHdrsAt_nil (startIdx : Nat) :
    BTreeParentHdrsAt L parentPtr startIdx [] = emp := rfl

@[simp] theorem BTreeParentHdrsAt_cons (startIdx : Nat) (cp : BitVec 64) (cps : List (BitVec 64)) :
    BTreeParentHdrsAt L parentPtr startIdx (cp :: cps) =
      (BTreeParentHdrAt L cp parentPtr (some startIdx) ∗
        BTreeParentHdrsAt L parentPtr (startIdx + 1) cps) := rfl

theorem BTreeParentHdrsAt_append :
    ∀ (startIdx : Nat) (xs ys : List (BitVec 64)),
      BTreeParentHdrsAt L parentPtr startIdx (xs ++ ys) =
        (BTreeParentHdrsAt L parentPtr startIdx xs ∗
          BTreeParentHdrsAt L parentPtr (startIdx + xs.length) ys)
  | _, [], _ => by simp [emp_sepConj]
  | startIdx, x :: xs, ys => by
      simp only [List.cons_append, BTreeParentHdrsAt_cons, List.length_cons]
      rw [BTreeParentHdrsAt_append (startIdx + 1) xs ys,
          show startIdx + 1 + xs.length = startIdx + (xs.length + 1) by omega]; sep_perm

theorem BTreeParentHdrsAt_split_at (startIdx : Nat) (xs : List (BitVec 64))
    {i : Nat} (hi : i ≤ xs.length) :
    BTreeParentHdrsAt L parentPtr startIdx xs =
      (BTreeParentHdrsAt L parentPtr startIdx (xs.take i) ∗
        BTreeParentHdrsAt L parentPtr (startIdx + i) (xs.drop i)) := by
  conv => lhs; rw [← List.take_append_drop i xs]
  rw [BTreeParentHdrsAt_append, List.length_take_of_le hi]
end ParentHdrs

/-- Raw body slots of a `LeafNode<K, V>` (live `keys` and `vals` byte slices, trailing uninit
    slots up to `BTREE_CAPACITY`, `len` field, and leaf padding). Excludes `parent`/`parent_idx`. -/
@[expose] def BTreeRawNodeSlotsAt (L : BTreeNodeLayout) (nodePtr : BitVec 64)
    (valsBs keysBs : List (List (BitVec 8))) (len : Nat) : SepProp :=
  ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % L.nodeAlign = 0 ∧
    nodePtr.toNat + L.leafBytes ≤ 2 ^ 64 ∧ len ≤ BTREE_CAPACITY ∧
    keysBs.length = len ∧ AllLen L.keySize keysBs ∧
    valsBs.length = len ∧ AllLen L.valSize valsBs⌝ ∗
  ptsTo (nodePtr + BitVec.ofNat 64 L.keysOff) .full keysBs.flatten ∗
  ptsToUninit (nodePtr + BitVec.ofNat 64 (L.keysOff + L.keySize * len))
    (L.keySize * (BTREE_CAPACITY - len)) ∗
  ptsTo (nodePtr + BitVec.ofNat 64 L.valsOff) .full valsBs.flatten ∗
  ptsToUninit (nodePtr + BitVec.ofNat 64 (L.valsOff + L.valSize * len))
    (L.valSize * (BTREE_CAPACITY - len)) ∗
  ptsToU16 (L.lenPtr nodePtr) .full (BitVec.ofNat 16 len) ∗
  L.leafPadOwn nodePtr

/-- Raw edge-pointer slots of an `InternalNode<K, V>` (live `edgePtrs`, trailing uninit slots
    up to `BTREE_MAX_EDGES`, and internal alignment padding). -/
@[expose] def BTreeRawEdgesSlotsAt (L : BTreeNodeLayout) (nodePtr : BitVec 64)
    (edgePtrs : List (BitVec 64)) : SepProp :=
  ⌜nodePtr.toNat + L.internalBytes ≤ 2 ^ 64 ∧ edgePtrs.length ≤ BTREE_MAX_EDGES⌝ ∗
  L.internalPadOwn nodePtr ∗
  ptsTo (nodePtr + BitVec.ofNat 64 L.edgesOff) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
  ptsToUninit (nodePtr + BitVec.ofNat 64 (L.edgesOff + 8 * edgePtrs.length))
    (8 * (BTREE_MAX_EDGES - edgePtrs.length))

section NodeKV

variable {K V : Type} (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout)
  (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)

mutual
  /-- Body ownership of a B-tree node (everything except `parent` and `parent_idx`),
      invariant under reparenting the node. -/
  @[expose] def BTreeNodeBodyKV (nodePtr : BitVec 64) : BTreeNode K V → SepProp
    | .leaf entries =>
        ∃ₛ (valsBs keysBs : List (List (BitVec 8))),
          block nodePtr L.leafBytes ∗
          BTreeRawNodeSlotsAt L nodePtr valsBs keysBs entries.length ∗
          HeapElemsOwn keyHeap keysBs (entries.map Prod.fst) ∗
          HeapElemsOwn valHeap valsBs (entries.map Prod.snd)
    | .internal entries children =>
        ∃ₛ (valsBs keysBs : List (List (BitVec 8))) (edgePtrs : List (BitVec 64)),
          ⌜edgePtrs.length = children.length ∧ children.length = entries.length + 1⌝ ∗
          block nodePtr L.internalBytes ∗
          BTreeRawNodeSlotsAt L nodePtr valsBs keysBs entries.length ∗
          BTreeRawEdgesSlotsAt L nodePtr edgePtrs ∗
          HeapElemsOwn keyHeap keysBs (entries.map Prod.fst) ∗
          HeapElemsOwn valHeap valsBs (entries.map Prod.snd) ∗
          BTreeChildrenOwnKV nodePtr 0 edgePtrs children

  /-- Full ownership (header + body) of a contiguous slice of child subtrees starting at `startIdx`. -/
  @[expose] def BTreeChildrenOwnKV (parentPtr : BitVec 64) (startIdx : Nat) :
      List (BitVec 64) → List (BTreeNode K V) → SepProp
    | [], [] => emp
    | cp :: cps, c :: cs =>
        (BTreeParentHdrAt L cp parentPtr (some startIdx) ∗ BTreeNodeBodyKV cp c) ∗
        BTreeChildrenOwnKV parentPtr (startIdx + 1) cps cs
    | _, _ => ⌜False⌝
end

/-- Full ownership (`BTreeParentHdrAt ∗ BTreeNodeBodyKV`) of a B-tree node and its subtree. -/
@[expose] def BTreeNodeOwnKV (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (t : BTreeNode K V) : SepProp :=
  BTreeParentHdrAt L nodePtr parentPtr parentIdx? ∗ BTreeNodeBodyKV block L keyHeap valHeap nodePtr t

/-- Body-only ownership of a slice of child subtrees (excluding every child's `parent`/`parent_idx`). -/
@[expose] def BTreeChildrenBodyKV : List (BitVec 64) → List (BTreeNode K V) → SepProp
  | [], [] => emp
  | cp :: cps, c :: cs => BTreeNodeBodyKV block L keyHeap valHeap cp c ∗ BTreeChildrenBodyKV cps cs
  | _, _ => ⌜False⌝

theorem btreeNodeOwnKV_eq_hdr_body (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (t : BTreeNode K V) :
    BTreeNodeOwnKV block L keyHeap valHeap nodePtr parentPtr parentIdx? t =
      (BTreeParentHdrAt L nodePtr parentPtr parentIdx? ∗
        BTreeNodeBodyKV block L keyHeap valHeap nodePtr t) := rfl

theorem btreeNodeBodyKV_leaf_eq (nodePtr : BitVec 64) (entries : List (K × V)) :
    BTreeNodeBodyKV block L keyHeap valHeap nodePtr (.leaf entries) =
      ∃ₛ (valsBs keysBs : List (List (BitVec 8))),
        block nodePtr L.leafBytes ∗
        BTreeRawNodeSlotsAt L nodePtr valsBs keysBs entries.length ∗
        HeapElemsOwn keyHeap keysBs (entries.map Prod.fst) ∗
        HeapElemsOwn valHeap valsBs (entries.map Prod.snd) := by simp [BTreeNodeBodyKV]

theorem btreeNodeBodyKV_internal_eq (nodePtr : BitVec 64)
    (entries : List (K × V)) (children : List (BTreeNode K V)) :
    BTreeNodeBodyKV block L keyHeap valHeap nodePtr (.internal entries children) =
      ∃ₛ (valsBs keysBs : List (List (BitVec 8))) (edgePtrs : List (BitVec 64)),
        ⌜edgePtrs.length = children.length ∧ children.length = entries.length + 1⌝ ∗
        block nodePtr L.internalBytes ∗
        BTreeRawNodeSlotsAt L nodePtr valsBs keysBs entries.length ∗
        BTreeRawEdgesSlotsAt L nodePtr edgePtrs ∗
        HeapElemsOwn keyHeap keysBs (entries.map Prod.fst) ∗
        HeapElemsOwn valHeap valsBs (entries.map Prod.snd) ∗
        BTreeChildrenOwnKV block L keyHeap valHeap nodePtr 0 edgePtrs children := by simp [BTreeNodeBodyKV]

/-- Raw-slot open/close equivalence for a leaf node body (unfolding `BTreeRawNodeSlotsAt`). -/
theorem btreeNodeBodyKV_leaf_raw (nodePtr : BitVec 64) (entries : List (K × V)) :
    BTreeNodeBodyKV block L keyHeap valHeap nodePtr (.leaf entries) =
      ∃ₛ (valsBs keysBs : List (List (BitVec 8))),
        ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % L.nodeAlign = 0 ∧
          nodePtr.toNat + L.leafBytes ≤ 2 ^ 64 ∧ entries.length ≤ BTREE_CAPACITY ∧
          keysBs.length = entries.length ∧ AllLen L.keySize keysBs ∧
          valsBs.length = entries.length ∧ AllLen L.valSize valsBs⌝ ∗
        block nodePtr L.leafBytes ∗
        ptsTo (nodePtr + BitVec.ofNat 64 L.keysOff) .full keysBs.flatten ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (L.keysOff + L.keySize * entries.length))
          (L.keySize * (BTREE_CAPACITY - entries.length)) ∗
        ptsTo (nodePtr + BitVec.ofNat 64 L.valsOff) .full valsBs.flatten ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (L.valsOff + L.valSize * entries.length))
          (L.valSize * (BTREE_CAPACITY - entries.length)) ∗
        ptsToU16 (L.lenPtr nodePtr) .full (BitVec.ofNat 16 entries.length) ∗
        L.leafPadOwn nodePtr ∗
        HeapElemsOwn keyHeap keysBs (entries.map Prod.fst) ∗
        HeapElemsOwn valHeap valsBs (entries.map Prod.snd) := by
  rw [btreeNodeBodyKV_leaf_eq]
  refine sepExists_congr fun _ => sepExists_congr fun _ => ?_
  unfold BTreeRawNodeSlotsAt; apply Entails.antisymm <;> sep_perm

/-- Raw-slot open/close equivalence for an internal node body (unfolding raw node & edge slots). -/
theorem btreeNodeBodyKV_internal_raw (nodePtr : BitVec 64)
    (entries : List (K × V)) (children : List (BTreeNode K V)) :
    BTreeNodeBodyKV block L keyHeap valHeap nodePtr (.internal entries children) =
      ∃ₛ (valsBs keysBs : List (List (BitVec 8))) (edgePtrs : List (BitVec 64)),
        ⌜edgePtrs.length = children.length ∧ children.length = entries.length + 1⌝ ∗
        ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % L.nodeAlign = 0 ∧
          nodePtr.toNat + L.leafBytes ≤ 2 ^ 64 ∧ entries.length ≤ BTREE_CAPACITY ∧
          keysBs.length = entries.length ∧ AllLen L.keySize keysBs ∧
          valsBs.length = entries.length ∧ AllLen L.valSize valsBs⌝ ∗
        ⌜nodePtr.toNat + L.internalBytes ≤ 2 ^ 64 ∧ edgePtrs.length ≤ BTREE_MAX_EDGES⌝ ∗
        block nodePtr L.internalBytes ∗
        ptsTo (nodePtr + BitVec.ofNat 64 L.keysOff) .full keysBs.flatten ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (L.keysOff + L.keySize * entries.length))
          (L.keySize * (BTREE_CAPACITY - entries.length)) ∗
        ptsTo (nodePtr + BitVec.ofNat 64 L.valsOff) .full valsBs.flatten ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (L.valsOff + L.valSize * entries.length))
          (L.valSize * (BTREE_CAPACITY - entries.length)) ∗
        ptsToU16 (L.lenPtr nodePtr) .full (BitVec.ofNat 16 entries.length) ∗
        L.leafPadOwn nodePtr ∗ L.internalPadOwn nodePtr ∗
        ptsTo (nodePtr + BitVec.ofNat 64 L.edgesOff) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (L.edgesOff + 8 * edgePtrs.length))
          (8 * (BTREE_MAX_EDGES - edgePtrs.length)) ∗
        HeapElemsOwn keyHeap keysBs (entries.map Prod.fst) ∗
        HeapElemsOwn valHeap valsBs (entries.map Prod.snd) ∗
        BTreeChildrenOwnKV block L keyHeap valHeap nodePtr 0 edgePtrs children := by
  rw [btreeNodeBodyKV_internal_eq]
  refine sepExists_congr fun _ => sepExists_congr fun _ => sepExists_congr fun _ => ?_
  unfold BTreeRawNodeSlotsAt BTreeRawEdgesSlotsAt; apply Entails.antisymm <;> sep_perm

@[simp] theorem btreeChildrenOwnKV_nil (parentPtr : BitVec 64) (startIdx : Nat) :
    BTreeChildrenOwnKV block L keyHeap valHeap parentPtr startIdx [] [] = emp := by
  simp [BTreeChildrenOwnKV]

@[simp] theorem btreeChildrenOwnKV_cons (parentPtr : BitVec 64) (startIdx : Nat)
    (cp : BitVec 64) (cps : List (BitVec 64)) (c : BTreeNode K V) (cs : List (BTreeNode K V)) :
    BTreeChildrenOwnKV block L keyHeap valHeap parentPtr startIdx (cp :: cps) (c :: cs) =
      (BTreeNodeOwnKV block L keyHeap valHeap cp parentPtr (some startIdx) c ∗
        BTreeChildrenOwnKV block L keyHeap valHeap parentPtr (startIdx + 1) cps cs) := by
  simp [BTreeChildrenOwnKV, BTreeNodeOwnKV]

theorem btreeChildrenOwnKV_append (parentPtr : BitVec 64) :
    ∀ (startIdx : Nat) (cps1 cps2 : List (BitVec 64)) (cs1 cs2 : List (BTreeNode K V)),
      cps1.length = cs1.length →
      BTreeChildrenOwnKV block L keyHeap valHeap parentPtr startIdx (cps1 ++ cps2) (cs1 ++ cs2) =
        (BTreeChildrenOwnKV block L keyHeap valHeap parentPtr startIdx cps1 cs1 ∗
          BTreeChildrenOwnKV block L keyHeap valHeap parentPtr (startIdx + cps1.length) cps2 cs2)
  | _, [], _, [], _, _ => by simp [emp_sepConj]
  | _, [], _, _ :: _, _, h => by simp at h
  | _, _ :: _, _, [], _, h => by simp at h
  | startIdx, cp :: cps1, cps2, c :: cs1, cs2, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.cons_append, btreeChildrenOwnKV_cons, List.length_cons]
      rw [btreeChildrenOwnKV_append parentPtr (startIdx + 1) cps1 cps2 cs1 cs2 h,
          show startIdx + 1 + cps1.length = startIdx + (cps1.length + 1) by omega]; sep_perm

theorem btreeChildrenOwnKV_split_at (parentPtr : BitVec 64) (startIdx : Nat)
    {cps : List (BitVec 64)} {cs : List (BTreeNode K V)}
    (hlen : cps.length = cs.length) {i : Nat} (hi : i ≤ cs.length) :
    BTreeChildrenOwnKV block L keyHeap valHeap parentPtr startIdx cps cs =
      (BTreeChildrenOwnKV block L keyHeap valHeap parentPtr startIdx (cps.take i) (cs.take i) ∗
        BTreeChildrenOwnKV block L keyHeap valHeap parentPtr (startIdx + i) (cps.drop i) (cs.drop i)) := by
  conv => lhs; rw [← List.take_append_drop i cps, ← List.take_append_drop i cs]
  rw [btreeChildrenOwnKV_append block L keyHeap valHeap parentPtr startIdx _ _ _ _ (by simp [hlen]),
      List.length_take_of_le (by omega)]

@[simp] theorem btreeChildrenBodyKV_nil : BTreeChildrenBodyKV block L keyHeap valHeap [] [] = emp := rfl

@[simp] theorem btreeChildrenBodyKV_cons
    (cp : BitVec 64) (cps : List (BitVec 64)) (c : BTreeNode K V) (cs : List (BTreeNode K V)) :
    BTreeChildrenBodyKV block L keyHeap valHeap (cp :: cps) (c :: cs) =
      (BTreeNodeBodyKV block L keyHeap valHeap cp c ∗
        BTreeChildrenBodyKV block L keyHeap valHeap cps cs) := rfl

theorem btreeChildrenBodyKV_append :
    ∀ (cps1 cps2 : List (BitVec 64)) (cs1 cs2 : List (BTreeNode K V)),
      cps1.length = cs1.length →
      BTreeChildrenBodyKV block L keyHeap valHeap (cps1 ++ cps2) (cs1 ++ cs2) =
        (BTreeChildrenBodyKV block L keyHeap valHeap cps1 cs1 ∗
          BTreeChildrenBodyKV block L keyHeap valHeap cps2 cs2)
  | [], _, [], _, _ => by simp [emp_sepConj]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h
  | cp :: cps1, cps2, c :: cs1, cs2, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.cons_append, btreeChildrenBodyKV_cons]
      rw [btreeChildrenBodyKV_append cps1 cps2 cs1 cs2 h]; sep_perm

/-- Separate every child's parent-backpointer header from its reparenting-invariant body. -/
theorem btreeChildrenOwnKV_split_hdrs (parentPtr : BitVec 64) :
    ∀ (startIdx : Nat) (cps : List (BitVec 64)) (cs : List (BTreeNode K V)),
      cps.length = cs.length →
      BTreeChildrenOwnKV block L keyHeap valHeap parentPtr startIdx cps cs =
        (BTreeParentHdrsAt L parentPtr startIdx cps ∗
          BTreeChildrenBodyKV block L keyHeap valHeap cps cs)
  | _, [], [], _ => by simp
  | _, [], _ :: _, h => by simp at h
  | _, _ :: _, [], h => by simp at h
  | startIdx, cp :: cps, c :: cs, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [btreeChildrenOwnKV_cons, btreeNodeOwnKV_eq_hdr_body,
          BTreeParentHdrsAt_cons, btreeChildrenBodyKV_cons]
      rw [btreeChildrenOwnKV_split_hdrs parentPtr (startIdx + 1) cps cs h]; sep_perm

private theorem btreeNodeHdrAt_eq_parentHdr (nodePtr parentPtr : BitVec 64)
    (parentIdx? : Option Nat) (len : Nat) :
    BTreeNodeHdrAt L nodePtr parentPtr parentIdx? len =
      (BTreeParentHdrAt L nodePtr parentPtr parentIdx? ∗
        ptsToU16 (L.lenPtr nodePtr) .full (BitVec.ofNat 16 len) ∗ L.leafPadOwn nodePtr) := by
  cases parentIdx? <;> simp [BTreeNodeHdrAt, BTreeParentHdrAt, BTreeParentIdxAt, sepConj_assoc]

private theorem layout_keys_vals_264 {L : BTreeNodeLayout} (hL : L.Valid)
    {nodePtr : BitVec 64} {n : Nat}
    (hlb : nodePtr.toNat + L.leafBytes ≤ 2 ^ 64) (hlen : n ≤ BTREE_CAPACITY) :
    L.keySize * n ≤ 2 ^ 64 ∧ L.valSize * n ≤ 2 ^ 64 := by
  rcases hL with ⟨_, _, _, _, _, hkeys, hvals, _, _⟩
  have hk := Nat.mul_le_mul_left L.keySize hlen
  have hv := Nat.mul_le_mul_left L.valSize hlen
  rw [Nat.mul_comm] at hkeys hvals; exact ⟨by omega, by omega⟩

private theorem sep_pull_ex_pair {α β : Type} (P : α → SepProp) (Q : β → SepProp) (R : SepProp) :
    ((∃ₛ a, P a) ∗ (∃ₛ b, Q b) ∗ R) = ∃ₛ a b, P a ∗ Q b ∗ R := by
  rw [sepExists_sepConj_left]
  refine sepExists_congr fun a => ?_
  rw [sepExists_sepConj_left, sepExists_sepConj_right]

private theorem sep_pull_ex2 {α β : Type} (P : α → β → SepProp) (R : SepProp) :
    ((∃ₛ a b, P a b) ∗ R) = ∃ₛ a b, P a b ∗ R := by
  rw [sepExists_sepConj_left]; exact sepExists_congr fun _ => sepExists_sepConj_left _ _

private theorem sep_pull_ex2_r {α β : Type} (L : SepProp) (P : α → β → SepProp) :
    (L ∗ ∃ₛ a b, P a b) = ∃ₛ a b, L ∗ P a b := by
  rw [sepExists_sepConj_right]; exact sepExists_congr fun _ => sepExists_sepConj_right _ _

private theorem btreeNodeDataAt_reloc_equiv {L : BTreeNodeLayout} (hL : L.Valid)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat) (entries : List (K × V)) :
    BTreeNodeDataAt L (relocRep L.keySize keyHeap) (relocRep L.valSize valHeap)
      nodePtr parentPtr parentIdx? entries =
    (BTreeParentHdrAt L nodePtr parentPtr parentIdx? ∗
      ∃ₛ (valsBs keysBs : List (List (BitVec 8))),
        BTreeRawNodeSlotsAt L nodePtr valsBs keysBs entries.length ∗
        HeapElemsOwn keyHeap keysBs (entries.map Prod.fst) ∗
        HeapElemsOwn valHeap valsBs (entries.map Prod.snd)) := by
  unfold BTreeNodeDataAt BTreeRawNodeSlotsAt
  rw [btreeNodeHdrAt_eq_parentHdr]
  have hpull :
      ((BTreeParentHdrAt L nodePtr parentPtr parentIdx? ∗
          ptsToU16 (L.lenPtr nodePtr) .full (BitVec.ofNat 16 entries.length) ∗ L.leafPadOwn nodePtr) ∗
        (∃ₛ kbs, ⌜kbs.length = (entries.map Prod.fst).length ∧ AllLen L.keySize kbs⌝ ∗
          ptsTo (nodePtr + BitVec.ofNat 64 L.keysOff) .full kbs.flatten ∗
          HeapElemsOwn keyHeap kbs (entries.map Prod.fst)) ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (L.keysOff + L.keySize * entries.length))
          (L.keySize * (BTREE_CAPACITY - entries.length)) ∗
        (∃ₛ vbs, ⌜vbs.length = (entries.map Prod.snd).length ∧ AllLen L.valSize vbs⌝ ∗
          ptsTo (nodePtr + BitVec.ofNat 64 L.valsOff) .full vbs.flatten ∗
          HeapElemsOwn valHeap vbs (entries.map Prod.snd)) ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (L.valsOff + L.valSize * entries.length))
          (L.valSize * (BTREE_CAPACITY - entries.length))) =
      ∃ₛ kbs vbs,
        (⌜kbs.length = (entries.map Prod.fst).length ∧ AllLen L.keySize kbs⌝ ∗
          ptsTo (nodePtr + BitVec.ofNat 64 L.keysOff) .full kbs.flatten ∗
          HeapElemsOwn keyHeap kbs (entries.map Prod.fst)) ∗
        (⌜vbs.length = (entries.map Prod.snd).length ∧ AllLen L.valSize vbs⌝ ∗
          ptsTo (nodePtr + BitVec.ofNat 64 L.valsOff) .full vbs.flatten ∗
          HeapElemsOwn valHeap vbs (entries.map Prod.snd)) ∗
        (BTreeParentHdrAt L nodePtr parentPtr parentIdx? ∗
          ptsToU16 (L.lenPtr nodePtr) .full (BitVec.ofNat 16 entries.length) ∗ L.leafPadOwn nodePtr ∗
          ptsToUninit (nodePtr + BitVec.ofNat 64 (L.keysOff + L.keySize * entries.length))
            (L.keySize * (BTREE_CAPACITY - entries.length)) ∗
          ptsToUninit (nodePtr + BitVec.ofNat 64 (L.valsOff + L.valSize * entries.length))
            (L.valSize * (BTREE_CAPACITY - entries.length))) := by
    rw [← sep_pull_ex_pair]; sep_perm
  apply Entails.antisymm
  · refine pure_sepConj_elim_left fun ⟨hnz, hal, hlb, hlen⟩ => ?_
    obtain ⟨hk264, hv264⟩ := layout_keys_vals_264 hL hlb hlen
    rw [rustElemsAt_relocRep_equiv keyHeap L.keySize _ _ (by simpa using hk264),
        rustElemsAt_relocRep_equiv valHeap L.valSize _ _ (by simpa using hv264), hpull]
    refine sepExists_elim fun keysBs => sepExists_elim fun valsBs => ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun ⟨hkl, hka⟩ => ?_)
    refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun ⟨hvl, hva⟩ => ?_)
    simp only [List.length_map] at hkl hvl
    refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepExists_intro _ valsBs))
    refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepExists_intro _ keysBs))
    sep_frame; exact ⟨hnz, hal, hlb, hlen, hkl, hka, hvl, hva⟩
  · rw [sepExists_sepConj_right]; refine sepExists_elim fun valsBs => ?_
    rw [sepExists_sepConj_right]; refine sepExists_elim fun keysBs => ?_
    refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
    refine pure_sepConj_elim_left fun ⟨hnz, hal, hlb, hlen, hkl, hka, hvl, hva⟩ => ?_
    obtain ⟨hk264, hv264⟩ := layout_keys_vals_264 hL hlb hlen
    rw [rustElemsAt_relocRep_equiv keyHeap L.keySize _ _ (by simpa using hk264),
        rustElemsAt_relocRep_equiv valHeap L.valSize _ _ (by simpa using hv264), hpull]
    refine pure_sepConj_intro_left ⟨hnz, hal, hlb, hlen⟩ ?_
    refine Entails.trans ?_ (sepExists_intro _ keysBs)
    refine Entails.trans ?_ (sepExists_intro _ valsBs)
    sep_frame

mutual
  /-- Exact equivalence between header/body-split `BTreeNodeOwnKV` and `BTreeAt.RustBTreeNodeAt`
      instantiated with `relocRep`. -/
  theorem btreeNodeOwnKV_equiv_rustBTreeNodeAt {L : BTreeNodeLayout} (hL : L.Valid)
      (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat) :
      ∀ (t : BTreeNode K V),
        BTreeNodeOwnKV block L keyHeap valHeap nodePtr parentPtr parentIdx? t =
          RustBTreeNodeAt block L (relocRep L.keySize keyHeap) (relocRep L.valSize valHeap)
            nodePtr parentPtr parentIdx? t
    | .leaf entries => by
        rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_leaf_eq,
            rustBTreeNodeAt_leaf_eq, RustBTreeLeafAt, btreeNodeDataAt_reloc_equiv keyHeap valHeap hL]
        conv => lhs; rw [sep_pull_ex2_r]
        conv => rhs; rw [← sepConj_assoc, sep_pull_ex2_r]
        refine sepExists_congr fun _ => sepExists_congr fun _ => by sep_perm
    | .internal entries children => by
        rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_internal_eq, rustBTreeNodeAt_internal_eq]
        have hch : ∀ edgePtrs, edgePtrs.length = children.length →
            BTreeChildrenOwnKV block L keyHeap valHeap nodePtr 0 edgePtrs children =
              RustBTreeChildrenAt block L (relocRep L.keySize keyHeap) (relocRep L.valSize valHeap)
                nodePtr 0 edgePtrs children :=
          fun edgePtrs hlen => btreeChildrenOwnKV_equiv_rustBTreeChildrenAt hL nodePtr 0 edgePtrs children hlen
        apply Entails.antisymm
        · rw [sepExists_sepConj_right]; refine sepExists_elim fun valsBs => ?_
          rw [sepExists_sepConj_right]; refine sepExists_elim fun keysBs => ?_
          rw [sepExists_sepConj_right]; refine sepExists_elim fun edgePtrs => ?_
          refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
          refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun ⟨he1, he2⟩ => ?_)
          unfold BTreeRawEdgesSlotsAt
          refine Entails.trans (Entails.of_eq (by sep_perm : _ =
            (⌜nodePtr.toNat + L.internalBytes ≤ 2 ^ 64 ∧ edgePtrs.length ≤ BTREE_MAX_EDGES⌝ ∗
              (block nodePtr L.internalBytes ∗ BTreeParentHdrAt L nodePtr parentPtr parentIdx? ∗
                BTreeRawNodeSlotsAt L nodePtr valsBs keysBs entries.length ∗ L.internalPadOwn nodePtr ∗
                ptsTo (nodePtr + BitVec.ofNat 64 L.edgesOff) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
                ptsToUninit (nodePtr + BitVec.ofNat 64 (L.edgesOff + 8 * edgePtrs.length))
                  (8 * (BTREE_MAX_EDGES - edgePtrs.length)) ∗
                HeapElemsOwn keyHeap keysBs (entries.map Prod.fst) ∗
                HeapElemsOwn valHeap valsBs (entries.map Prod.snd) ∗
                BTreeChildrenOwnKV block L keyHeap valHeap nodePtr 0 edgePtrs children)))) ?_
          refine pure_sepConj_elim_left fun ⟨hib, hmax⟩ => ?_
          refine Entails.trans ?_ (sepExists_intro _ edgePtrs)
          unfold RustBTreeInternalAt
          rw [btreeNodeDataAt_reloc_equiv keyHeap valHeap hL, ← hch edgePtrs he1,
              rustElemsAt_edges_eq_ptsTo _ edgePtrs (by have := btree_constants_eq; omega)]
          refine pure_sepConj_intro_left ⟨he1, he2, hib⟩ ?_
          rw [sep_pull_ex2_r (BTreeParentHdrAt L nodePtr parentPtr parentIdx?),
              sep_pull_ex2, sep_pull_ex2_r (block nodePtr L.internalBytes)]
          refine Entails.trans ?_ (sepExists_intro _ valsBs)
          refine Entails.trans ?_ (sepExists_intro _ keysBs)
          sep_perm
        · refine sepExists_elim fun edgePtrs => ?_
          unfold RustBTreeInternalAt
          rw [btreeNodeDataAt_reloc_equiv keyHeap valHeap hL]
          refine pure_sepConj_elim_left fun ⟨he1, he2, hib⟩ => ?_
          rw [← hch edgePtrs he1,
              sep_pull_ex2_r (BTreeParentHdrAt L nodePtr parentPtr parentIdx?),
              sep_pull_ex2, sep_pull_ex2_r (block nodePtr L.internalBytes)]
          refine sepExists_elim fun valsBs => sepExists_elim fun keysBs => ?_
          unfold BTreeRawNodeSlotsAt
          refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
          refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
          refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
          refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
          refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
          refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
          refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hraw => ?_)
          have hmax : edgePtrs.length ≤ BTREE_MAX_EDGES := by have := btree_constants_eq; omega
          rw [rustElemsAt_edges_eq_ptsTo _ edgePtrs (by have := btree_constants_eq; omega)]
          refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepExists_intro _ valsBs))
          refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepExists_intro _ keysBs))
          refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepExists_intro _ edgePtrs))
          unfold BTreeRawEdgesSlotsAt; sep_frame

  /-- Exact equivalence between `BTreeChildrenOwnKV` and `BTreeAt.RustBTreeChildrenAt`
      instantiated with `relocRep`. -/
  theorem btreeChildrenOwnKV_equiv_rustBTreeChildrenAt {L : BTreeNodeLayout} (hL : L.Valid)
      (parentPtr : BitVec 64) :
      ∀ (startIdx : Nat) (cps : List (BitVec 64)) (cs : List (BTreeNode K V)),
        cps.length = cs.length →
        BTreeChildrenOwnKV block L keyHeap valHeap parentPtr startIdx cps cs =
          RustBTreeChildrenAt block L (relocRep L.keySize keyHeap) (relocRep L.valSize valHeap)
            parentPtr startIdx cps cs
    | _, [], [], _ => by simp [rustBTreeChildrenAt_nil]
    | _, [], _ :: _, h => by simp at h
    | _, _ :: _, [], h => by simp at h
    | startIdx, cp :: cps, c :: cs, h => by
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        rw [btreeChildrenOwnKV_cons, rustBTreeChildrenAt_cons,
            btreeNodeOwnKV_equiv_rustBTreeNodeAt hL cp parentPtr (some startIdx) c,
            btreeChildrenOwnKV_equiv_rustBTreeChildrenAt hL parentPtr (startIdx + 1) cps cs h]
end

/-! ## 3. Header/Body-Split Zipper Frames, Segments, & Tracked Leaf-Edge Zipper -/

/-- Body ownership of one upward internal-node zipper frame (excluding `f.nodePtr`'s own
    `parent` and `parent_idx` header slots), invariant under reparenting `f.nodePtr`. -/
@[expose] def BTreeFrameBodyKV (holePtr : BitVec 64) (f : BTreeZipPtrFrame K V) : SepProp :=
  ∃ₛ (valsBs keysBs : List (List (BitVec 8))),
    ⌜f.leftChildPtrs.length = f.leftChildren.length ∧
      f.leftChildren.length = f.leftEntries.length ∧
      f.rightChildPtrs.length = f.rightChildren.length ∧
      f.rightChildren.length = f.rightEntries.length⌝ ∗
    block f.nodePtr L.internalBytes ∗
    BTreeRawNodeSlotsAt L f.nodePtr valsBs keysBs (f.leftEntries ++ f.rightEntries).length ∗
    BTreeRawEdgesSlotsAt L f.nodePtr (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs) ∗
    HeapElemsOwn keyHeap keysBs ((f.leftEntries ++ f.rightEntries).map Prod.fst) ∗
    HeapElemsOwn valHeap valsBs ((f.leftEntries ++ f.rightEntries).map Prod.snd) ∗
    BTreeChildrenOwnKV block L keyHeap valHeap f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
    BTreeChildrenOwnKV block L keyHeap valHeap f.nodePtr (f.holeIdx + 1) f.rightChildPtrs f.rightChildren

/-- Full ownership (header + body) of one upward internal-node zipper frame. -/
@[expose] def BTreeFrameOwnKV (parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (holePtr : BitVec 64) (f : BTreeZipPtrFrame K V) : SepProp :=
  BTreeParentHdrAt L f.nodePtr parentPtr parentIdx? ∗
  BTreeFrameBodyKV block L keyHeap valHeap holePtr f

theorem btreeFrameOwnKV_eq_hdr_body (parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (holePtr : BitVec 64) (f : BTreeZipPtrFrame K V) :
    BTreeFrameOwnKV block L keyHeap valHeap parentPtr parentIdx? holePtr f =
      (BTreeParentHdrAt L f.nodePtr parentPtr parentIdx? ∗
        BTreeFrameBodyKV block L keyHeap valHeap holePtr f) := rfl

/-- Plug a child subtree into a single `BTreeFrameOwnKV` frame. -/
theorem btreeFrameOwnKV_plug (parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (holePtr : BitVec 64) (f : BTreeZipPtrFrame K V) (child : BTreeNode K V) :
    (BTreeFrameOwnKV block L keyHeap valHeap parentPtr parentIdx? holePtr f ∗
      BTreeNodeOwnKV block L keyHeap valHeap holePtr f.nodePtr (some f.holeIdx) child) ⊢
      BTreeNodeOwnKV block L keyHeap valHeap f.nodePtr parentPtr parentIdx? (f.toPure.plug child) := by
  simp only [BTreeZipPtrFrame.toPure, BTreeZipFrame.plug]
  rw [btreeFrameOwnKV_eq_hdr_body]
  conv => rhs; rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_internal_eq]
  unfold BTreeFrameBodyKV; rw [sepConj_assoc]; refine sepConj_mono Entails.rfl ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun valsBs => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun keysBs => ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun ⟨hlp, hlc, hrp, hrc⟩ => ?_)
  refine Entails.trans ?_ (sepExists_intro _ valsBs)
  refine Entails.trans ?_ (sepExists_intro _ keysBs)
  refine Entails.trans ?_ (sepExists_intro _ (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs))
  rw [btreeChildrenOwnKV_append block L keyHeap valHeap f.nodePtr 0 _ _ _ _ hlp,
      Nat.zero_add, hlp, hlc, show f.leftEntries.length = f.holeIdx from rfl, btreeChildrenOwnKV_cons]
  sep_frame

/-- Unplug child `idx` from an internal `BTreeNodeOwnKV` into a `BTreeFrameOwnKV` plus the child. -/
theorem btreeNodeOwnKV_unplug_child (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (entries : List (K × V)) (children : List (BTreeNode K V))
    {idx : Nat} (hidx : idx < children.length) :
    BTreeNodeOwnKV block L keyHeap valHeap nodePtr parentPtr parentIdx? (.internal entries children) ⊢
      ∃ₛ (cp : BitVec 64) (f : BTreeZipPtrFrame K V),
        ⌜f.nodePtr = nodePtr ∧ f.holeIdx = idx ∧ f.leftChildren.length = idx ∧
          f.toPure.plug (children[idx]'hidx) = .internal entries children⌝ ∗
        BTreeFrameOwnKV block L keyHeap valHeap parentPtr parentIdx? cp f ∗
        BTreeNodeOwnKV block L keyHeap valHeap cp nodePtr (some idx) (children[idx]'hidx) := by
  rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_internal_eq]
  rw [sepExists_sepConj_right]; refine sepExists_elim fun valsBs => ?_
  rw [sepExists_sepConj_right]; refine sepExists_elim fun keysBs => ?_
  rw [sepExists_sepConj_right]; refine sepExists_elim fun edgePtrs => ?_
  refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun ⟨helen, hclen⟩ => ?_)
  have hidxE : idx < edgePtrs.length := by omega
  let cp : BitVec 64 := edgePtrs[idx]'hidxE
  let f : BTreeZipPtrFrame K V :=
    { nodePtr := nodePtr, leftEntries := entries.take idx, rightEntries := entries.drop idx,
      leftChildPtrs := edgePtrs.take idx, rightChildPtrs := edgePtrs.drop (idx + 1),
      leftChildren := children.take idx, rightChildren := children.drop (idx + 1) }
  have hfHole : f.holeIdx = idx := by simp [f, BTreeZipPtrFrame.holeIdx]; omega
  have hfEs : f.leftEntries ++ f.rightEntries = entries := List.take_append_drop idx entries
  have hfPs : f.leftChildPtrs ++ cp :: f.rightChildPtrs = edgePtrs := by
    simp only [f, cp, ← List.drop_eq_getElem_cons hidxE, List.take_append_drop]
  have hfCs : f.leftChildren ++ (children[idx]'hidx) :: f.rightChildren = children := by
    simp only [f, ← List.drop_eq_getElem_cons hidx, List.take_append_drop]
  refine Entails.trans ?_ (sepExists_intro _ cp)
  refine Entails.trans ?_ (sepExists_intro _ f)
  refine pure_sepConj_intro_left
    ⟨rfl, hfHole, by simp [f]; omega, by simp [BTreeZipPtrFrame.toPure, BTreeZipFrame.plug, hfEs, hfCs]⟩ ?_
  rw [btreeFrameOwnKV_eq_hdr_body]; unfold BTreeFrameBodyKV
  rw [hfEs, hfPs, hfHole,
      btreeChildrenOwnKV_split_at block L keyHeap valHeap nodePtr 0 helen (by omega : idx ≤ children.length),
      Nat.zero_add, List.drop_eq_getElem_cons hidxE, List.drop_eq_getElem_cons hidx, btreeChildrenOwnKV_cons,
      sep_pull_ex2_r (BTreeParentHdrAt L nodePtr parentPtr parentIdx?), sep_pull_ex2]
  refine Entails.trans ?_ (sepExists_intro _ valsBs)
  refine Entails.trans ?_ (sepExists_intro _ keysBs)
  sep_frame; exact ⟨by simp [f]; omega, by simp [f]; omega, by simp [f]; omega, by simp [f]; omega⟩

/-- Ownership of a zipper segment from `(curPtr, curP, curI)` up to `(topPtr, topP, topI)`
    (innermost frame at head, outermost frame at tail). -/
@[expose] def BTreeZipSegOwnKV (curPtr curP : BitVec 64) (curI : Option Nat)
    (topPtr topP : BitVec 64) (topI : Option Nat) :
    List (BTreeZipPtrFrame K V) → SepProp
  | [] => ⌜curPtr = topPtr ∧ curP = topP ∧ curI = topI⌝
  | f :: rest =>
      ∃ₛ (fP : BitVec 64) (fI : Option Nat),
        ⌜curP = f.nodePtr ∧ curI = some f.holeIdx⌝ ∗
        BTreeFrameOwnKV block L keyHeap valHeap fP fI curPtr f ∗
        BTreeZipSegOwnKV f.nodePtr fP fI topPtr topP topI rest

@[simp] theorem btreeZipSegOwnKV_nil (curPtr curP : BitVec 64) (curI : Option Nat)
    (topPtr topP : BitVec 64) (topI : Option Nat) :
    BTreeZipSegOwnKV block L keyHeap valHeap curPtr curP curI topPtr topP topI [] =
      ⌜curPtr = topPtr ∧ curP = topP ∧ curI = topI⌝ := rfl

@[simp] theorem btreeZipSegOwnKV_cons (curPtr curP : BitVec 64) (curI : Option Nat)
    (topPtr topP : BitVec 64) (topI : Option Nat)
    (f : BTreeZipPtrFrame K V) (rest : List (BTreeZipPtrFrame K V)) :
    BTreeZipSegOwnKV block L keyHeap valHeap curPtr curP curI topPtr topP topI (f :: rest) =
      ∃ₛ (fP : BitVec 64) (fI : Option Nat),
        ⌜curP = f.nodePtr ∧ curI = some f.holeIdx⌝ ∗
        BTreeFrameOwnKV block L keyHeap valHeap fP fI curPtr f ∗
        BTreeZipSegOwnKV block L keyHeap valHeap f.nodePtr fP fI topPtr topP topI rest := rfl

theorem btreeZipSegOwnKV_append (topPtr topP : BitVec 64) (topI : Option Nat) :
    ∀ (seg1 seg2 : List (BTreeZipPtrFrame K V))
      (curPtr curP : BitVec 64) (curI : Option Nat),
      BTreeZipSegOwnKV block L keyHeap valHeap curPtr curP curI topPtr topP topI (seg1 ++ seg2) =
        ∃ₛ (midPtr midP : BitVec 64) (midI : Option Nat),
          BTreeZipSegOwnKV block L keyHeap valHeap curPtr curP curI midPtr midP midI seg1 ∗
          BTreeZipSegOwnKV block L keyHeap valHeap midPtr midP midI topPtr topP topI seg2
  | [], seg2, curPtr, curP, curI => by
      simp only [List.nil_append, btreeZipSegOwnKV_nil]
      apply Entails.antisymm
      · refine Entails.trans ?_ (sepExists_intro _ curPtr)
        refine Entails.trans ?_ (sepExists_intro _ curP)
        refine Entails.trans ?_ (sepExists_intro _ curI)
        exact pure_sepConj_intro_left ⟨rfl, rfl, rfl⟩ Entails.rfl
      · refine sepExists_elim fun _ => sepExists_elim fun _ => sepExists_elim fun _ =>
          pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ => ?_
        subst h1; subst h2; subst h3; exact Entails.rfl
  | f :: rest, seg2, curPtr, curP, curI => by
      simp only [List.cons_append, btreeZipSegOwnKV_cons]
      apply Entails.antisymm
      · refine sepExists_elim fun fP => sepExists_elim fun fI => pure_sepConj_elim_left fun hcur => ?_
        rw [btreeZipSegOwnKV_append topPtr topP topI rest seg2 f.nodePtr fP fI, sepExists_sepConj_right]
        refine sepExists_elim fun mPtr => ?_; rw [sepExists_sepConj_right]
        refine sepExists_elim fun mP => ?_; rw [sepExists_sepConj_right]
        refine sepExists_elim fun mI => ?_
        refine Entails.trans ?_ (sepExists_intro _ mPtr)
        refine Entails.trans ?_ (sepExists_intro _ mP)
        refine Entails.trans ?_ (sepExists_intro _ mI)
        refine Entails.trans ?_ (sepConj_mono (sepExists_intro _ fP) Entails.rfl)
        refine Entails.trans ?_ (sepConj_mono (sepExists_intro _ fI) Entails.rfl)
        sep_frame
      · refine sepExists_elim fun mPtr => sepExists_elim fun mP => sepExists_elim fun mI => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun fP => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun fI => ?_
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hcur => ?_)
        refine Entails.trans ?_ (sepExists_intro _ fP)
        refine Entails.trans ?_ (sepExists_intro _ fI)
        refine pure_sepConj_intro_left hcur ?_
        rw [btreeZipSegOwnKV_append topPtr topP topI rest seg2 f.nodePtr fP fI]
        refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepExists_intro _ mPtr))
        refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepExists_intro _ mP))
        refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepExists_intro _ mI))
        sep_perm

/-- Split the outermost frame `fTop` off the top of a zipper segment. -/
theorem btreeZipSegOwnKV_snoc (fs : List (BTreeZipPtrFrame K V)) (fTop : BTreeZipPtrFrame K V)
    (curPtr curP : BitVec 64) (curI : Option Nat) (topPtr topP : BitVec 64) (topI : Option Nat) :
    BTreeZipSegOwnKV block L keyHeap valHeap curPtr curP curI topPtr topP topI (fs ++ [fTop]) =
      ∃ₛ midPtr : BitVec 64,
        ⌜fTop.nodePtr = topPtr⌝ ∗
        BTreeZipSegOwnKV block L keyHeap valHeap curPtr curP curI midPtr topPtr (some fTop.holeIdx) fs ∗
        BTreeFrameOwnKV block L keyHeap valHeap topP topI midPtr fTop := by
  rw [btreeZipSegOwnKV_append]
  apply Entails.antisymm
  · refine sepExists_elim fun mPtr => sepExists_elim fun mP => sepExists_elim fun mI => ?_
    simp only [btreeZipSegOwnKV_cons, btreeZipSegOwnKV_nil]
    rw [sepExists_sepConj_right]; refine sepExists_elim fun fP => ?_
    rw [sepExists_sepConj_right]; refine sepExists_elim fun fI => ?_
    refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun ⟨hmP, hmI⟩ => ?_)
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
    refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun ⟨ht1, ht2, ht3⟩ => ?_)
    subst hmP; subst hmI; subst ht1; subst ht2; subst ht3
    refine Entails.trans ?_ (sepExists_intro _ mPtr); sep_frame
  · refine sepExists_elim fun mPtr => pure_sepConj_elim_left fun htop => ?_
    subst htop
    refine Entails.trans ?_ (sepExists_intro _ mPtr)
    refine Entails.trans ?_ (sepExists_intro _ fTop.nodePtr)
    refine Entails.trans ?_ (sepExists_intro _ (some fTop.holeIdx))
    simp only [btreeZipSegOwnKV_cons, btreeZipSegOwnKV_nil]
    refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepExists_intro _ topP))
    refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepExists_intro _ topI))
    refine sepConj_mono Entails.rfl (by sep_frame)

/-- Plug a child subtree through an entire `BTreeZipSegOwnKV` segment up to `topPtr`. -/
theorem btreeZipSegOwnKV_plug (topPtr topP : BitVec 64) (topI : Option Nat) :
    ∀ (seg : List (BTreeZipPtrFrame K V))
      (curPtr curP : BitVec 64) (curI : Option Nat) (child : BTreeNode K V),
      (BTreeNodeOwnKV block L keyHeap valHeap curPtr curP curI child ∗
        BTreeZipSegOwnKV block L keyHeap valHeap curPtr curP curI topPtr topP topI seg) ⊢
        BTreeNodeOwnKV block L keyHeap valHeap topPtr topP topI
          (BTreeZipper.plug (seg.map BTreeZipPtrFrame.toPure) child)
  | [], _, _, _, _ => by
      simp only [btreeZipSegOwnKV_nil, List.map_nil, BTreeZipper.plug]
      refine pure_sepConj_elim_right fun ⟨h1, h2, h3⟩ => ?_
      subst h1; subst h2; subst h3; exact Entails.rfl
  | f :: rest, curPtr, curP, curI, child => by
      simp only [btreeZipSegOwnKV_cons, List.map_cons, BTreeZipper.plug]
      rw [sepExists_sepConj_right]; refine sepExists_elim fun fP => ?_
      rw [sepExists_sepConj_right]; refine sepExists_elim fun fI => ?_
      refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
      refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun ⟨hp, hi⟩ => ?_)
      subst hp; subst hi
      refine Entails.trans (Entails.of_eq (by sep_perm : _ =
        ((BTreeFrameOwnKV block L keyHeap valHeap fP fI curPtr f ∗
            BTreeNodeOwnKV block L keyHeap valHeap curPtr f.nodePtr (some f.holeIdx) child) ∗
          BTreeZipSegOwnKV block L keyHeap valHeap f.nodePtr fP fI topPtr topP topI rest))) ?_
      exact Entails.trans
        (sepConj_mono (btreeFrameOwnKV_plug block L keyHeap valHeap fP fI curPtr f child) Entails.rfl)
        (btreeZipSegOwnKV_plug topPtr topP topI rest f.nodePtr fP fI (f.toPure.plug child))

/-- Auxiliary body definition for `BTreeEdgeZipBodyKV` matched on `lowerSeg.reverse`. -/
@[expose] def BTreeEdgeZipBodyKVRev (edgeNode : BitVec 64) (leafLeft leafRight : List (K × V))
    (topPtr : BitVec 64) : List (BTreeZipPtrFrame K V) → SepProp
  | [] =>
      ⌜edgeNode = topPtr⌝ ∗
      BTreeNodeBodyKV block L keyHeap valHeap topPtr (.leaf (leafLeft ++ leafRight))
  | fTop :: revInit =>
      ∃ₛ (eP : BitVec 64) (eI : Option Nat) (midPtr : BitVec 64),
        ⌜fTop.nodePtr = topPtr⌝ ∗
        BTreeNodeOwnKV block L keyHeap valHeap edgeNode eP eI (.leaf (leafLeft ++ leafRight)) ∗
        BTreeZipSegOwnKV block L keyHeap valHeap edgeNode eP eI
          midPtr topPtr (some fTop.holeIdx) revInit.reverse ∗
        BTreeFrameBodyKV block L keyHeap valHeap midPtr fTop

/-- Tracked leaf edge `(edgeNode, leafLeft, leafRight)` nested inside a subtree rooted at `topPtr`,
    EXCLUDING `topPtr`'s own parent header (`BTreeParentHdrAt`), so it stays invariant when
    `topPtr` is reparented during upward rebalancing. -/
@[expose] def BTreeEdgeZipBodyKV (edgeNode : BitVec 64) (leafLeft leafRight : List (K × V))
    (topPtr : BitVec 64) (lowerSeg : List (BTreeZipPtrFrame K V)) : SepProp :=
  BTreeEdgeZipBodyKVRev block L keyHeap valHeap edgeNode leafLeft leafRight topPtr lowerSeg.reverse

/-- Tracked leaf edge `(edgeNode, leafLeft, leafRight)` nested inside a subtree rooted at `topPtr`,
    INCLUDING `topPtr`'s parent header `(topP, topI)`. -/
@[expose] def BTreeEdgeZipOwnKV (edgeNode : BitVec 64) (leafLeft leafRight : List (K × V))
    (topPtr topP : BitVec 64) (topI : Option Nat)
    (lowerSeg : List (BTreeZipPtrFrame K V)) : SepProp :=
  ∃ₛ (eP : BitVec 64) (eI : Option Nat),
    BTreeNodeOwnKV block L keyHeap valHeap edgeNode eP eI (.leaf (leafLeft ++ leafRight)) ∗
    BTreeZipSegOwnKV block L keyHeap valHeap edgeNode eP eI topPtr topP topI lowerSeg

theorem btreeEdgeZipOwnKV_eq_hdr_body (edgeNode : BitVec 64) (leafLeft leafRight : List (K × V))
    (topPtr topP : BitVec 64) (topI : Option Nat) (lowerSeg : List (BTreeZipPtrFrame K V)) :
    BTreeEdgeZipOwnKV block L keyHeap valHeap edgeNode leafLeft leafRight topPtr topP topI lowerSeg =
      (BTreeParentHdrAt L topPtr topP topI ∗
        BTreeEdgeZipBodyKV block L keyHeap valHeap edgeNode leafLeft leafRight topPtr lowerSeg) := by
  unfold BTreeEdgeZipOwnKV BTreeEdgeZipBodyKV
  cases hrev : lowerSeg.reverse with
  | nil =>
      have hnil : lowerSeg = [] := List.reverse_eq_nil_iff.mp hrev; subst hnil
      simp only [BTreeEdgeZipBodyKVRev, btreeZipSegOwnKV_nil]
      apply Entails.antisymm
      · refine sepExists_elim fun _ => sepExists_elim fun _ => pure_sepConj_elim_right fun ⟨h1, h2, h3⟩ => ?_
        subst h1; subst h2; subst h3; rw [btreeNodeOwnKV_eq_hdr_body]; sep_frame
      · refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun h1 => ?_)
        subst h1
        refine Entails.trans ?_ (sepExists_intro _ topP)
        refine Entails.trans ?_ (sepExists_intro _ topI)
        rw [btreeNodeOwnKV_eq_hdr_body]; sep_frame
  | cons fTop revInit =>
      have hseg : lowerSeg = revInit.reverse ++ [fTop] := by have := congrArg List.reverse hrev; simpa using this
      simp only [BTreeEdgeZipBodyKVRev]; rw [hseg]
      apply Entails.antisymm
      · refine sepExists_elim fun eP => sepExists_elim fun eI => ?_
        rw [btreeZipSegOwnKV_snoc, sepExists_sepConj_right]; refine sepExists_elim fun midPtr => ?_
        rw [btreeFrameOwnKV_eq_hdr_body]
        refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun htop => ?_)
        subst htop
        refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepExists_intro _ eP))
        refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepExists_intro _ eI))
        refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepExists_intro _ midPtr))
        sep_frame
      · rw [sepExists_sepConj_right]; refine sepExists_elim fun eP => ?_
        rw [sepExists_sepConj_right]; refine sepExists_elim fun eI => ?_
        rw [sepExists_sepConj_right]; refine sepExists_elim fun midPtr => ?_
        refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun htop => ?_)
        subst htop
        refine Entails.trans ?_ (sepExists_intro _ eP)
        refine Entails.trans ?_ (sepExists_intro _ eI)
        rw [btreeZipSegOwnKV_snoc]
        refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepExists_intro _ midPtr))
        rw [btreeFrameOwnKV_eq_hdr_body]; sep_frame

/-- Height-0 base case of `BTreeEdgeZipOwnKV`. -/
theorem btreeEdgeZipOwnKV_base (edgeNode topP : BitVec 64) (topI : Option Nat)
    (leafLeft leafRight : List (K × V)) :
    BTreeNodeOwnKV block L keyHeap valHeap edgeNode topP topI (.leaf (leafLeft ++ leafRight)) =
      BTreeEdgeZipOwnKV block L keyHeap valHeap edgeNode leafLeft leafRight edgeNode topP topI [] := by
  rw [btreeEdgeZipOwnKV_eq_hdr_body, btreeNodeOwnKV_eq_hdr_body]
  simp only [BTreeEdgeZipBodyKV, List.reverse_nil, BTreeEdgeZipBodyKVRev]
  apply Entails.antisymm <;> sep_frame

/-- Extend a tracked leaf-edge zipper upward by one parent frame `fTop`. -/
theorem btreeEdgeZipOwnKV_extend (edgeNode : BitVec 64) (leafLeft leafRight : List (K × V))
    (childPtr : BitVec 64) (lowerSeg : List (BTreeZipPtrFrame K V))
    (fTop : BTreeZipPtrFrame K V) (parentPtr : BitVec 64) (parentIdx? : Option Nat) :
    (BTreeEdgeZipOwnKV block L keyHeap valHeap edgeNode leafLeft leafRight
        childPtr fTop.nodePtr (some fTop.holeIdx) lowerSeg ∗
      BTreeFrameOwnKV block L keyHeap valHeap parentPtr parentIdx? childPtr fTop) ⊢
      BTreeEdgeZipOwnKV block L keyHeap valHeap edgeNode leafLeft leafRight
        fTop.nodePtr parentPtr parentIdx? (lowerSeg ++ [fTop]) := by
  unfold BTreeEdgeZipOwnKV
  rw [sepExists_sepConj_left]; refine sepExists_elim fun eP => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun eI => ?_
  refine Entails.trans ?_ (sepExists_intro _ eP)
  refine Entails.trans ?_ (sepExists_intro _ eI)
  rw [btreeZipSegOwnKV_snoc]
  refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepExists_intro _ childPtr)); sep_frame

/-- Plug a tracked leaf-edge zipper into a regular `BTreeNodeOwnKV`. -/
theorem btreeEdgeZipOwnKV_plug (edgeNode : BitVec 64) (leafLeft leafRight : List (K × V))
    (topPtr topP : BitVec 64) (topI : Option Nat) (lowerSeg : List (BTreeZipPtrFrame K V)) :
    BTreeEdgeZipOwnKV block L keyHeap valHeap edgeNode leafLeft leafRight topPtr topP topI lowerSeg ⊢
      BTreeNodeOwnKV block L keyHeap valHeap topPtr topP topI
        (BTreeZipper.plug (lowerSeg.map BTreeZipPtrFrame.toPure) (.leaf (leafLeft ++ leafRight))) := by
  unfold BTreeEdgeZipOwnKV
  exact sepExists_elim fun eP => sepExists_elim fun eI =>
    btreeZipSegOwnKV_plug block L keyHeap valHeap topPtr topP topI lowerSeg edgeNode eP eI _

/-- Replace one child at `focusIdx` in `BTreeChildrenOwnKV` with `BTreeEdgeZipOwnKV`. -/
@[expose] def BTreeChildrenFocusOwnKV (edgeNode : BitVec 64) (leafLeft leafRight : List (K × V))
    (lowerSeg : List (BTreeZipPtrFrame K V)) (parentPtr : BitVec 64) (startIdx : Nat)
    (edgePtrs : List (BitVec 64)) (cs : List (BTreeNode K V)) (focusIdx : Nat) : SepProp :=
  ⌜edgePtrs.length = cs.length ∧ focusIdx < cs.length ∧
    cs[focusIdx]? = some (BTreeZipper.plug (lowerSeg.map BTreeZipPtrFrame.toPure) (.leaf (leafLeft ++ leafRight)))⌝ ∗
  BTreeChildrenOwnKV block L keyHeap valHeap parentPtr startIdx (edgePtrs.take focusIdx) (cs.take focusIdx) ∗
  BTreeEdgeZipOwnKV block L keyHeap valHeap edgeNode leafLeft leafRight
    (edgePtrs.getD focusIdx 0#64) parentPtr (some (startIdx + focusIdx)) lowerSeg ∗
  BTreeChildrenOwnKV block L keyHeap valHeap parentPtr (startIdx + focusIdx + 1)
    (edgePtrs.drop (focusIdx + 1)) (cs.drop (focusIdx + 1))

/-- Reparenting-invariant body version of `BTreeChildrenFocusOwnKV` (all child headers
    separated into `BTreeParentHdrsAt L parentPtr startIdx edgePtrs`). -/
@[expose] def BTreeChildrenFocusBodyKV (edgeNode : BitVec 64) (leafLeft leafRight : List (K × V))
    (lowerSeg : List (BTreeZipPtrFrame K V))
    (edgePtrs : List (BitVec 64)) (cs : List (BTreeNode K V)) (focusIdx : Nat) : SepProp :=
  ⌜edgePtrs.length = cs.length ∧ focusIdx < cs.length ∧
    cs[focusIdx]? = some (BTreeZipper.plug (lowerSeg.map BTreeZipPtrFrame.toPure) (.leaf (leafLeft ++ leafRight)))⌝ ∗
  BTreeChildrenBodyKV block L keyHeap valHeap (edgePtrs.take focusIdx) (cs.take focusIdx) ∗
  BTreeEdgeZipBodyKV block L keyHeap valHeap edgeNode leafLeft leafRight
    (edgePtrs.getD focusIdx 0#64) lowerSeg ∗
  BTreeChildrenBodyKV block L keyHeap valHeap (edgePtrs.drop (focusIdx + 1)) (cs.drop (focusIdx + 1))

private theorem list_getD_eq_getElem {α : Type} (xs : List α) (i : Nat) (d : α) (hi : i < xs.length) :
    xs.getD i d = xs[i]'hi := by simp [List.getD_eq_getElem?_getD, hi]

/-- Separate all child parent-backpointer headers out of `BTreeChildrenFocusOwnKV` so sibling
    reparenting leaves `BTreeChildrenFocusBodyKV` untouched. -/
theorem btreeChildrenFocusOwnKV_split_hdrs (edgeNode : BitVec 64) (leafLeft leafRight : List (K × V))
    (lowerSeg : List (BTreeZipPtrFrame K V)) (parentPtr : BitVec 64) (startIdx : Nat)
    (edgePtrs : List (BitVec 64)) (cs : List (BTreeNode K V)) (focusIdx : Nat) :
    BTreeChildrenFocusOwnKV block L keyHeap valHeap edgeNode leafLeft leafRight
        lowerSeg parentPtr startIdx edgePtrs cs focusIdx =
      (BTreeParentHdrsAt L parentPtr startIdx edgePtrs ∗
        BTreeChildrenFocusBodyKV block L keyHeap valHeap edgeNode leafLeft leafRight
          lowerSeg edgePtrs cs focusIdx) := by
  unfold BTreeChildrenFocusOwnKV BTreeChildrenFocusBodyKV
  have hhdr : edgePtrs.length = cs.length → focusIdx < cs.length →
      BTreeParentHdrsAt L parentPtr startIdx edgePtrs =
        (BTreeParentHdrsAt L parentPtr startIdx (edgePtrs.take focusIdx) ∗
          BTreeParentHdrAt L (edgePtrs.getD focusIdx 0#64) parentPtr (some (startIdx + focusIdx)) ∗
          BTreeParentHdrsAt L parentPtr (startIdx + focusIdx + 1) (edgePtrs.drop (focusIdx + 1))) := by
    intro hlen hfi
    rw [BTreeParentHdrsAt_split_at L parentPtr startIdx edgePtrs (by omega : focusIdx ≤ edgePtrs.length),
        List.drop_eq_getElem_cons (by omega : focusIdx < edgePtrs.length),
        BTreeParentHdrsAt_cons, list_getD_eq_getElem edgePtrs focusIdx 0#64 (by omega)]
  apply Entails.antisymm
  · refine pure_sepConj_elim_left fun ⟨hlen, hfi, hcs⟩ => ?_
    rw [btreeChildrenOwnKV_split_hdrs block L keyHeap valHeap parentPtr startIdx _ _ (by simp [hlen]),
        btreeEdgeZipOwnKV_eq_hdr_body,
        btreeChildrenOwnKV_split_hdrs block L keyHeap valHeap parentPtr (startIdx + focusIdx + 1) _ _ (by simp [hlen]),
        hhdr hlen hfi]
    sep_frame
  · refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun ⟨hlen, hfi, hcs⟩ => ?_)
    rw [btreeChildrenOwnKV_split_hdrs block L keyHeap valHeap parentPtr startIdx _ _ (by simp [hlen]),
        btreeEdgeZipOwnKV_eq_hdr_body,
        btreeChildrenOwnKV_split_hdrs block L keyHeap valHeap parentPtr (startIdx + focusIdx + 1) _ _ (by simp [hlen]),
        hhdr hlen hfi]
    sep_frame

/-- Prepend non-focused children `(cpsPre, csPre)` to the left of `BTreeChildrenFocusBodyKV`. -/
theorem btreeChildrenFocusBodyKV_prepend (edgeNode : BitVec 64) (leafLeft leafRight : List (K × V))
    (lowerSeg : List (BTreeZipPtrFrame K V))
    (cpsPre edgePtrs : List (BitVec 64)) (csPre cs : List (BTreeNode K V)) (focusIdx : Nat)
    (hpre : cpsPre.length = csPre.length) :
    (BTreeChildrenBodyKV block L keyHeap valHeap cpsPre csPre ∗
      BTreeChildrenFocusBodyKV block L keyHeap valHeap edgeNode leafLeft leafRight
        lowerSeg edgePtrs cs focusIdx) ⊢
      BTreeChildrenFocusBodyKV block L keyHeap valHeap edgeNode leafLeft leafRight
        lowerSeg (cpsPre ++ edgePtrs) (csPre ++ cs) (cpsPre.length + focusIdx) := by
  unfold BTreeChildrenFocusBodyKV
  refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun ⟨hlen, hfi, hcs⟩ => ?_)
  have htkE : (cpsPre ++ edgePtrs).take (cpsPre.length + focusIdx) = cpsPre ++ edgePtrs.take focusIdx := by
    rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
  have htkC : (csPre ++ cs).take (cpsPre.length + focusIdx) = csPre ++ cs.take focusIdx := by
    rw [hpre, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
  have hdrE : (cpsPre ++ edgePtrs).drop (cpsPre.length + focusIdx + 1) = edgePtrs.drop (focusIdx + 1) := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
        show cpsPre.length + focusIdx + 1 - cpsPre.length = focusIdx + 1 by omega]
  have hdrC : (csPre ++ cs).drop (cpsPre.length + focusIdx + 1) = cs.drop (focusIdx + 1) := by
    rw [hpre, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
        show csPre.length + focusIdx + 1 - csPre.length = focusIdx + 1 by omega]
  have hgd : (cpsPre ++ edgePtrs).getD (cpsPre.length + focusIdx) 0#64 = edgePtrs.getD focusIdx 0#64 := by
    rw [list_getD_eq_getElem _ _ _ (by simp; omega), list_getD_eq_getElem _ _ _ (by omega)]
    simp [List.getElem_append_right]
  have hcsAt : (csPre ++ cs)[cpsPre.length + focusIdx]? = cs[focusIdx]? := by
    rw [hpre, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  rw [htkE, htkC, hdrE, hdrC, hgd, btreeChildrenBodyKV_append block L keyHeap valHeap cpsPre _ csPre _ hpre]
  sep_frame; exact ⟨by simp [hpre, hlen], by simp [hpre]; omega, by rw [hcsAt]; exact hcs⟩

/-- Append non-focused children `(cpsPost, csPost)` to the right of `BTreeChildrenFocusBodyKV`. -/
theorem btreeChildrenFocusBodyKV_append (edgeNode : BitVec 64) (leafLeft leafRight : List (K × V))
    (lowerSeg : List (BTreeZipPtrFrame K V))
    (edgePtrs cpsPost : List (BitVec 64)) (cs csPost : List (BTreeNode K V)) (focusIdx : Nat)
    (hpost : cpsPost.length = csPost.length) :
    (BTreeChildrenFocusBodyKV block L keyHeap valHeap edgeNode leafLeft leafRight
        lowerSeg edgePtrs cs focusIdx ∗
      BTreeChildrenBodyKV block L keyHeap valHeap cpsPost csPost) ⊢
      BTreeChildrenFocusBodyKV block L keyHeap valHeap edgeNode leafLeft leafRight
        lowerSeg (edgePtrs ++ cpsPost) (cs ++ csPost) focusIdx := by
  unfold BTreeChildrenFocusBodyKV
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun ⟨hlen, hfi, hcs⟩ => ?_)
  have htkE : (edgePtrs ++ cpsPost).take focusIdx = edgePtrs.take focusIdx := List.take_append_of_le_length (by omega)
  have htkC : (cs ++ csPost).take focusIdx = cs.take focusIdx := List.take_append_of_le_length (by omega)
  have hdrE : (edgePtrs ++ cpsPost).drop (focusIdx + 1) = edgePtrs.drop (focusIdx + 1) ++ cpsPost :=
    List.drop_append_of_le_length (by omega)
  have hdrC : (cs ++ csPost).drop (focusIdx + 1) = cs.drop (focusIdx + 1) ++ csPost :=
    List.drop_append_of_le_length (by omega)
  have hgd : (edgePtrs ++ cpsPost).getD focusIdx 0#64 = edgePtrs.getD focusIdx 0#64 := by
    rw [list_getD_eq_getElem _ _ _ (by simp; omega), list_getD_eq_getElem _ _ _ (by omega),
        List.getElem_append_left (by omega)]
  have hcsAt : (cs ++ csPost)[focusIdx]? = cs[focusIdx]? := List.getElem?_append_left hfi
  rw [htkE, htkC, hdrE, hdrC, hgd,
      btreeChildrenBodyKV_append block L keyHeap valHeap
        (edgePtrs.drop (focusIdx + 1)) cpsPost (cs.drop (focusIdx + 1)) csPost (by simp [hlen])]
  refine pure_sepConj_intro_left ⟨by simp [hlen, hpost], by simp; omega, by rw [hcsAt]; exact hcs⟩ ?_
  sep_perm

/-- Plug the focused tracked leaf-edge zipper back into `BTreeChildrenOwnKV`. -/
theorem btreeChildrenFocusOwnKV_plug (edgeNode : BitVec 64) (leafLeft leafRight : List (K × V))
    (lowerSeg : List (BTreeZipPtrFrame K V)) (parentPtr : BitVec 64) (startIdx : Nat)
    (edgePtrs : List (BitVec 64)) (cs : List (BTreeNode K V)) (focusIdx : Nat) :
    BTreeChildrenFocusOwnKV block L keyHeap valHeap edgeNode leafLeft leafRight
        lowerSeg parentPtr startIdx edgePtrs cs focusIdx ⊢
      BTreeChildrenOwnKV block L keyHeap valHeap parentPtr startIdx edgePtrs cs := by
  unfold BTreeChildrenFocusOwnKV
  refine pure_sepConj_elim_left fun ⟨hlen, hfi, hcs⟩ => ?_
  have hcsAt : cs[focusIdx]'hfi =
      BTreeZipper.plug (lowerSeg.map BTreeZipPtrFrame.toPure) (.leaf (leafLeft ++ leafRight)) := by
    rw [List.getElem?_eq_getElem hfi] at hcs; exact Option.some.inj hcs
  rw [btreeChildrenOwnKV_split_at block L keyHeap valHeap parentPtr startIdx hlen (by omega : focusIdx ≤ cs.length),
      List.drop_eq_getElem_cons (by omega : focusIdx < edgePtrs.length),
      List.drop_eq_getElem_cons hfi, btreeChildrenOwnKV_cons, hcsAt,
      ← list_getD_eq_getElem edgePtrs focusIdx 0#64 (by omega)]
  exact sepConj_mono Entails.rfl (sepConj_mono (btreeEdgeZipOwnKV_plug ..) Entails.rfl)

end NodeKV

end VerifiedLibraries.RustStd.BTreeMap

end
