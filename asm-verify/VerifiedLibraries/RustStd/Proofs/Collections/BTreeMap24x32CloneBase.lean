/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertDefs
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertAtoms
public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32CloneSubtreeDecomp

/-!
# Shared V5 `MidProg` Setup & Pure/SL Helpers for `BTreeMap<K, TaggedVal32>::clone_subtree`

Shared infrastructure for `BTreeMap24x32CloneLeaf`, `BTreeMap24x32CloneInt`, and
`BTreeMap24x32CloneSubtree`:
1. Pure B-tree size, `toList`, `BTreeSameShape`, and `BTreeLenWf` helpers.
2. Separation-logic helpers for freshly allocated `632` B / `728` B nodes, `32`-byte tagged
   value slot splitting, `30`-byte unaligned scratch-buffer writes, and `32`-byte destination
   value assembly.
3. Depth-indexed `MidProg` (`clone24x32Prog`), external call environment (`clone24x32Ext`),
   `Arm64ProgLinkedDepth` (`clone24x32_linked`), and the shared recursive contract
   `Clone24x32CallOk`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.BTreeMap

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.BTree VerifiedLibraries.RustStd.Collections
open VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32CloneSubtreeDecomp

public section

/-! ## 1. Pure B-Tree & Byte-Slice Helpers -/

theorem btreeLenWf_nonRoot_to_root {K V : Type} :
    ∀ {t : BTreeNode K V}, BTreeLenWf false t → BTreeLenWf true t
  | .leaf es, h => by
      rw [btreeLenWf_leaf_iff] at h ⊢
      exact ⟨trivial, h.2⟩
  | .internal es cs, h => by
      rw [btreeLenWf_internal_iff] at h ⊢
      simp only [BTREE_MIN_LEN, BTREE_B, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact ⟨by omega, h.2.1, h.2.2.1, h.2.2.2⟩

theorem interleaveEntries_mem_left {K V : Type} :
    ∀ (es : List (K × V)) (cs : List (List (K × V))) {p : K × V},
      cs.length = es.length + 1 →
      p ∈ es →
      p ∈ interleaveEntries es cs
  | [], _, _, _, h => by simp at h
  | e :: es, c :: cs, p, hlen, hmem => by
      simp only [interleaveEntries, List.mem_append, List.mem_cons]
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · exact .inr (.inl rfl)
      · exact .inr (.inr (interleaveEntries_mem_left es cs (by simp at hlen; omega) hrest))
  | _ :: _, [], _, hlen, _ => by simp at hlen

theorem interleaveEntries_mem_right {K V : Type} :
    ∀ (es : List (K × V)) (cs : List (List (K × V))) {l : List (K × V)} {p : K × V},
      cs.length = es.length + 1 →
      l ∈ cs →
      p ∈ l →
      p ∈ interleaveEntries es cs
  | [], [c], _, _, _, hl, hp => by
      simp only [List.mem_singleton] at hl; subst hl
      simpa [interleaveEntries] using hp
  | [], [], _, _, hlen, _, _ => by simp at hlen
  | [], _ :: _ :: _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen
  | e :: es, c :: cs, l, p, hlen, hl, hp => by
      simp only [interleaveEntries, List.mem_append, List.mem_cons]
      simp only [List.mem_cons] at hl
      rcases hl with rfl | hrest
      · exact .inl hp
      · exact .inr (.inr (interleaveEntries_mem_right es cs (by simp at hlen; omega) hrest hp))

theorem btree_toList_mem_of_mem_entries {K V : Type} {es : List (K × V)}
    {cs : List (BTreeNode K V)} {p : K × V}
    (hcs : cs.length = es.length + 1) (hp : p ∈ es) :
    p ∈ (BTreeNode.internal es cs).toList := by
  rw [BTreeNode.toList_internal]
  exact interleaveEntries_mem_left es (cs.map BTreeNode.toList) (by simp [hcs]) hp

theorem btree_toList_mem_of_mem_child {K V : Type} {es : List (K × V)}
    {cs : List (BTreeNode K V)} {c : BTreeNode K V} {p : K × V}
    (hcs : cs.length = es.length + 1) (hc : c ∈ cs) (hp : p ∈ c.toList) :
    p ∈ (BTreeNode.internal es cs).toList := by
  rw [BTreeNode.toList_internal]
  exact interleaveEntries_mem_right es (cs.map BTreeNode.toList) (by simp [hcs])
    (List.mem_map.mpr ⟨c, hc, rfl⟩) hp

theorem list_le_sum_of_mem {xs : List Nat} {x : Nat} (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
      simp only [List.mem_cons] at hx
      simp only [List.sum_cons]
      rcases hx with rfl | hrest
      · omega
      · have := ih hrest; omega

theorem btree_child_size_le {K V : Type} {es : List (K × V)} {cs : List (BTreeNode K V)}
    {c : BTreeNode K V} (hcs : cs.length = es.length + 1) (hc : c ∈ cs) :
    c.size ≤ (BTreeNode.internal es cs).size := by
  rw [BTreeNode.size_internal es cs hcs]
  have h1 : c.size ≤ (cs.map BTreeNode.size).sum :=
    list_le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)
  omega

theorem list_take_sum_le {xs : List Nat} (k : Nat) : (xs.take k).sum ≤ xs.sum := by
  conv => rhs; rw [← List.take_append_drop k xs]
  rw [List.sum_append]; omega

theorem list_take_succ_sum {xs : List Nat} {k : Nat} (hk : k < xs.length) :
    (xs.take (k + 1)).sum = (xs.take k).sum + xs[k] := by
  rw [List.take_succ_eq_append_getElem hk, List.sum_append, List.sum_singleton]

theorem btreeSameShapeList_append_singleton {K V : Type} :
    ∀ {cs1 cs2 : List (BTreeNode K V)} {c1 c2 : BTreeNode K V},
      BTreeSameShapeList cs1 cs2 →
      BTreeSameShape c1 c2 →
      BTreeSameShapeList (cs1 ++ [c1]) (cs2 ++ [c2])
  | [], [], _, _, _, hc => ⟨hc, trivial⟩
  | _ :: _, _ :: _, _, _, ⟨h1, hr⟩, hc => ⟨h1, btreeSameShapeList_append_singleton hr hc⟩
  | [], _ :: _, _, _, h, _ => False.elim h
  | _ :: _, [], _, _, h, _ => False.elim h

theorem interleaveEntries_append_singleton {K V : Type} :
    ∀ {es : List (K × V)} {cs : List (List (K × V))} (e : K × V) (c : List (K × V)),
      cs.length = es.length + 1 →
      interleaveEntries (es ++ [e]) (cs ++ [c]) =
        interleaveEntries es cs ++ e :: c
  | [], [c0], e, c, _ => by simp [interleaveEntries]
  | [], [], _, _, h => by simp at h
  | [], _ :: _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | e0 :: es, c0 :: cs, e, c, h => by
      simp only [List.cons_append, interleaveEntries]
      rw [interleaveEntries_append_singleton e c (by simp at h; omega), List.append_assoc]
      rfl

theorem allLen_append_singleton {stride : Nat} {xs : List (List (BitVec 8))}
    {x : List (BitVec 8)} (hxs : AllLen stride xs) (hx : x.length = stride) :
    AllLen stride (xs ++ [x]) := by
  intro y hy
  simp only [List.mem_append, List.mem_singleton] at hy
  rcases hy with hy | rfl
  · exact hxs y hy
  · exact hx

theorem leBytes128_take_14_append_word128_14 {buf : List (BitVec 8)} (hlen : buf.length = 30) :
    (AsmCore.leBytes128 (AsmCore.word128OfBytesLE buf 0)).take 14 ++
      AsmCore.leBytes128 (AsmCore.word128OfBytesLE buf 14) = buf := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
  simp only [List.drop_zero, List.take_take, show Nat.min 14 16 = 14 by decide]
  rw [List.take_of_length_le (l := buf.drop 14) (by simp [hlen])]
  exact List.take_append_drop 14 buf

theorem word64OfBytesLE_append_left {xs ys : List (BitVec 8)} (hxs : 8 ≤ xs.length) :
    AsmCore.word64OfBytesLE (xs ++ ys) 0 = AsmCore.word64OfBytesLE xs 0 := by
  unfold AsmCore.word64OfBytesLE AsmCore.word32OfBytesLE
  have hg : ∀ i, i < 8 → (xs ++ ys).getD i 0#8 = xs.getD i 0#8 := fun i hi => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < xs.length)]
  simp only [hg 0 (by omega), hg 1 (by omega), hg 2 (by omega), hg 3 (by omega),
    hg 4 (by omega), hg 5 (by omega), hg 6 (by omega), hg 7 (by omega)]

theorem word64OfBytesLE_append_right {xs ys : List (BitVec 8)} {k : Nat} (hk : xs.length ≤ k) :
    AsmCore.word64OfBytesLE (xs ++ ys) k = AsmCore.word64OfBytesLE ys (k - xs.length) := by
  unfold AsmCore.word64OfBytesLE AsmCore.word32OfBytesLE
  have hg : ∀ d, (xs ++ ys).getD (k + d) 0#8 = ys.getD (k - xs.length + d) 0#8 := fun d => by
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega : xs.length ≤ k + d)]
    congr 2; omega
  have hg0 : (xs ++ ys).getD k 0#8 = ys.getD (k - xs.length) 0#8 := by
    simpa using hg 0
  simp only [hg0, hg 1, hg 2, hg 3, hg 4, hg 5, hg 6, hg 7,
    show k + 4 + 1 = k + 5 by omega, show k + 4 + 2 = k + 6 by omega,
    show k + 4 + 3 = k + 7 by omega,
    show k - xs.length + 4 + 1 = k - xs.length + 5 by omega,
    show k - xs.length + 4 + 2 = k - xs.length + 6 by omega,
    show k - xs.length + 4 + 3 = k - xs.length + 7 by omega]

theorem word64OfBytesLE_of_leBytes128_leBytes64_0 (q : BitVec 128) (x : BitVec 64) :
    AsmCore.word64OfBytesLE (AsmCore.leBytes128 q ++ AsmCore.leBytes64 x) 0 = q.extractLsb' 0 64 :=
  AtomSep.Pure.word64OfBytesLE_leBytes128_append_lo q (AsmCore.leBytes64 x)

theorem word64OfBytesLE_of_leBytes128_leBytes64_16 (q : BitVec 128) (x : BitVec 64) :
    AsmCore.word64OfBytesLE (AsmCore.leBytes128 q ++ AsmCore.leBytes64 x) 16 = x := by
  rw [word64OfBytesLE_append_right (by simp)]
  simp

theorem word64OfBytesLE_tag_b1_buf_8 (tag b1 : BitVec 8) (buf : List (BitVec 8)) :
    AsmCore.word64OfBytesLE (tag :: b1 :: buf) 8 = AsmCore.word64OfBytesLE buf 6 := by
  change AsmCore.word64OfBytesLE ([tag, b1] ++ buf) 8 = AsmCore.word64OfBytesLE buf 6
  rw [word64OfBytesLE_append_right (by simp)]
  rfl

theorem word64OfBytesLE_tag_b1_buf_24 (tag b1 : BitVec 8) (buf : List (BitVec 8)) :
    AsmCore.word64OfBytesLE (tag :: b1 :: buf) 24 = AsmCore.word64OfBytesLE buf 22 := by
  change AsmCore.word64OfBytesLE ([tag, b1] ++ buf) 24 = AsmCore.word64OfBytesLE buf 22
  rw [word64OfBytesLE_append_right (by simp)]
  rfl

theorem extract_tag_b1_buf_8_24 (tag b1 : BitVec 8) (buf : List (BitVec 8)) :
    (tag :: b1 :: buf).extract 8 24 = buf.extract 6 22 := by
  simp []

theorem extract_tag_b1_buf_8_32 (tag b1 : BitVec 8) (buf : List (BitVec 8)) :
    (tag :: b1 :: buf).extract 8 32 = buf.extract 6 30 := by
  simp []

theorem extract_buf_update16_6_22 {buf : List (BitVec 8)} (hlen : buf.length = 30)
    (q0 : BitVec 128) :
    (buf.take 6 ++ AsmCore.leBytes128 q0 ++ buf.drop 22).extract 6 22 = AsmCore.leBytes128 q0 := by
  simp only [List.extract_eq_take_drop, List.append_assoc, List.drop_append]
  have ht : (buf.take 6).length = 6 := by simp [hlen]
  rw [ht, Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le (by omega), List.nil_append,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]

theorem extract_buf_update24_6_30 {buf : List (BitVec 8)} (hlen : buf.length = 30)
    (q0 : BitVec 128) (x8 : BitVec 64) :
    (buf.take 6 ++ AsmCore.leBytes128 q0 ++ AsmCore.leBytes64 x8).extract 6 30 =
      AsmCore.leBytes128 q0 ++ AsmCore.leBytes64 x8 := by
  simp only [List.extract_eq_take_drop, List.append_assoc, List.drop_append]
  have ht : (buf.take 6).length = 6 := by simp [hlen]
  rw [ht, Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le (by omega), List.nil_append,
      List.take_of_length_le (by simp)]
  simp

theorem word64OfBytesLE_buf_update24_6 {buf : List (BitVec 8)} (hlen : buf.length = 30)
    (q0 : BitVec 128) (x8 : BitVec 64) :
    AsmCore.word64OfBytesLE (buf.take 6 ++ AsmCore.leBytes128 q0 ++ AsmCore.leBytes64 x8) 6 =
      q0.extractLsb' 0 64 := by
  rw [List.append_assoc, word64OfBytesLE_append_right (by simp [hlen])]
  simp [hlen]

theorem word64OfBytesLE_buf_update24_22 {buf : List (BitVec 8)} (hlen : buf.length = 30)
    (q0 : BitVec 128) (x8 : BitVec 64) :
    AsmCore.word64OfBytesLE (buf.take 6 ++ AsmCore.leBytes128 q0 ++ AsmCore.leBytes64 x8) 22 = x8 := by
  rw [word64OfBytesLE_append_right (by simp [hlen])]
  simp [hlen]

/-! ## 2. Separation-Logic Helpers for `btreeLayout24x32` & `TaggedVal32` -/

/-- Split a freshly allocated `632`-byte leaf block into the raw header/slot regions of
    `btreeLayout24x32`. -/
theorem ptsToUninit_632_split_empty_leaf (p : BitVec 64) :
    ptsToUninit p 632 =
      (ptsToUninit p 352 ∗
       ptsToUninit (p + 0x160#64) 8 ∗
       ptsToUninit (p + 0x168#64) 264 ∗
       ptsToUninit (p + 0x270#64) 2 ∗
       ptsToUninit (p + 0x272#64) 2 ∗
       ptsToUninit (p + 0x274#64) 4) := by
  rw [ptsToUninit_split p 352 280 (by decide),
      ptsToUninit_split (p + 0x160#64) 8 272 (by decide),
      show (p + 0x160#64) + BitVec.ofNat 64 8 = p + 0x168#64 by bv_omega,
      ptsToUninit_split (p + 0x168#64) 264 8 (by decide),
      show (p + 0x168#64) + BitVec.ofNat 64 264 = p + 0x270#64 by bv_omega,
      ptsToUninit_split (p + 0x270#64) 2 6 (by decide),
      show (p + 0x270#64) + BitVec.ofNat 64 2 = p + 0x272#64 by bv_omega,
      ptsToUninit_split (p + 0x272#64) 2 4 (by decide),
      show (p + 0x272#64) + BitVec.ofNat 64 2 = p + 0x274#64 by bv_omega]

/-- Split a freshly allocated `728`-byte internal block into the raw header/slot/edge regions
    of `btreeLayout24x32`. -/
theorem ptsToUninit_728_split_empty_int (p : BitVec 64) :
    ptsToUninit p 728 =
      (ptsToUninit p 352 ∗
       ptsToUninit (p + 0x160#64) 8 ∗
       ptsToUninit (p + 0x168#64) 264 ∗
       ptsToUninit (p + 0x270#64) 2 ∗
       ptsToUninit (p + 0x272#64) 2 ∗
       ptsToUninit (p + 0x274#64) 4 ∗
       ptsToUninit (p + 0x278#64) 96) := by
  rw [ptsToUninit_split p 632 96 (by decide),
      show p + BitVec.ofNat 64 632 = p + 0x278#64 by bv_omega,
      ptsToUninit_632_split_empty_leaf p]
  sep_perm

/-- Unpack the parent header of a root-owned node (`parent = 0, parentIdx = none`) so its
    `parent` (`+0x160`) and `parent_idx` (`+0x270`) fields can be overwritten when attaching it
    as a child of a new internal node. -/
theorem btreeNodeOwnKV_open_root_hdr {K V : Type}
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (nodePtr : BitVec 64) (t : BTreeNode K V) :
    BTreeNodeOwnKV block btreeLayout24x32 keyHeap valHeap nodePtr 0#64 none t =
      (ptsToU64 (nodePtr + 0x160#64) .full 0#64 ∗
       ptsToUninit (nodePtr + 0x270#64) 2 ∗
       BTreeNodeBodyKV block btreeLayout24x32 keyHeap valHeap nodePtr t) := by
  simp [BTreeNodeOwnKV, BTreeParentHdrAt, BTreeParentIdxAt, sepConj_assoc]

/-- Re-pack a child's header and body into `BTreeNodeOwnKV ... newParent (some idx)`. -/
theorem btreeNodeOwnKV_close_child_hdr {K V : Type}
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (nodePtr newParent : BitVec 64) (idx : Nat) (t : BTreeNode K V) :
    (ptsToU64 (nodePtr + 0x160#64) .full newParent ∗
     ptsToU16 (nodePtr + 0x270#64) .full (BitVec.ofNat 16 idx) ∗
     BTreeNodeBodyKV block btreeLayout24x32 keyHeap valHeap nodePtr t) =
      BTreeNodeOwnKV block btreeLayout24x32 keyHeap valHeap nodePtr newParent (some idx) t := by
  simp [BTreeNodeOwnKV, BTreeParentHdrAt, BTreeParentIdxAt, sepConj_assoc]

/-- Split a `32`-byte source value slot to expose byte `0` (`tag`). -/
theorem ptsTo_32_split_tag {p : BitVec 64} {bs : List (BitVec 8)} (h : bs.length = 32) :
    ptsTo p .full bs =
      (ptsToU8 p .full (bs.getD 0 0#8) ∗ ptsTo (p + 1#64) .full (bs.drop 1)) := by
  rw [ptsTo_split_prefix (n := 1) (by omega) (by omega)]
  have h0 : bs.take 1 = [bs.getD 0 0#8] := by
    cases bs with
    | nil => simp at h
    | cons b _ => simp
  rw [h0]; rfl

/-- Split a `32`-byte source value slot to expose bytes `0` and `1` (for `tag = 1`). -/
theorem ptsTo_32_split_tag1 {p : BitVec 64} {bs : List (BitVec 8)} (h : bs.length = 32) :
    ptsTo p .full bs =
      (ptsToU8 p .full (bs.getD 0 0#8) ∗
       ptsToU8 (p + 1#64) .full (bs.getD 1 0#8) ∗
       ptsTo (p + 2#64) .full (bs.drop 2)) := by
  rw [ptsTo_32_split_tag h,
      ptsTo_split_prefix (addr := p + 1#64) (bs := bs.drop 1) (n := 1) (by simp [h]) (by simp [h]),
      show (p + 1#64) + BitVec.ofNat 64 1 = p + 2#64 by bv_omega,
      List.drop_drop]
  have h1 : (bs.drop 1).take 1 = [bs.getD 1 0#8] := by
    rcases bs with _ | ⟨_, _ | ⟨b1, _⟩⟩ <;> simp at h ⊢
  rw [h1]; rfl

/-- Split a `32`-byte source value slot to expose the `16`-byte inline payload at `+8` (`tag = 2`). -/
theorem ptsTo_32_split_tag2 {p : BitVec 64} {bs : List (BitVec 8)} (h : bs.length = 32) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 8) ∗
       ptsToU128 (p + 8#64) .full (AsmCore.word128OfBytesLE bs 8) ∗
       ptsTo (p + 24#64) .full (bs.drop 24)) := by
  rw [ptsTo_split_prefix (n := 8) (by omega) (by omega),
      ptsTo_split_prefix (addr := p + 8#64) (bs := bs.drop 8) (n := 16) (by simp [h]) (by simp [h]),
      show (p + 8#64) + BitVec.ofNat 64 16 = p + 24#64 by bv_omega,
      List.drop_drop,
      ← AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 8) (by omega)]
  rfl

/-- Split a `32`-byte source value slot to expose the `24`-byte payload at `+8` (`tag = 3`). -/
theorem ptsTo_32_split_tag3 {p : BitVec 64} {bs : List (BitVec 8)} (h : bs.length = 32) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 8) ∗
       ptsTo (p + 8#64) .full (bs.extract 8 32)) := by
  rw [ptsTo_split_prefix (n := 8) (by omega) (by omega)]
  have hex : bs.extract 8 32 = bs.drop 8 := by
    rw [List.extract_eq_take_drop, show 32 - 8 = 24 by decide,
        List.take_of_length_le (by simp [h])]
  rw [hex]

/-- Split a `32`-byte source value slot into `+0..+16`, `u64@+16`, `u64@+24` (`tag = 4`). -/
theorem ptsTo_32_split_tag4 {p : BitVec 64} {bs : List (BitVec 8)} (h : bs.length = 32) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗
       ptsToU64 (p + 16#64) .full (AsmCore.word64OfBytesLE bs 16) ∗
       ptsToU64 (p + 24#64) .full (AsmCore.word64OfBytesLE bs 24)) := by
  rw [ptsTo_split_prefix (n := 16) (by omega) (by omega),
      ptsTo_split_prefix (addr := p + 16#64) (bs := bs.drop 16) (n := 8) (by simp [h]) (by simp [h]),
      show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 by bv_omega,
      List.drop_drop,
      ← AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 16) (by omega),
      show bs.drop 24 = (bs.drop 24).take 8 by rw [List.take_of_length_le (by simp [h])],
      ← AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 24) (by omega)]
  rfl

/-- Split a `32`-byte source value slot into `+0..+8`, `u64@+8`, `u64@+16`, `u64@+24` (`tag = 5`). -/
theorem ptsTo_32_split_tag5 {p : BitVec 64} {bs : List (BitVec 8)} (h : bs.length = 32) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 8) ∗
       ptsToU64 (p + 8#64) .full (AsmCore.word64OfBytesLE bs 8) ∗
       ptsToU64 (p + 16#64) .full (AsmCore.word64OfBytesLE bs 16) ∗
       ptsToU64 (p + 24#64) .full (AsmCore.word64OfBytesLE bs 24)) := by
  rw [ptsTo_32_split_tag4 h,
      ptsTo_split_prefix (addr := p) (bs := bs.take 16) (n := 8) (by simp [h]) (by simp [h]),
      List.take_take, show min 8 16 = 8 by decide,
      List.drop_take,
      ← AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 8) (by omega)]
  unfold ptsToU64; sep_perm

/-- Split a `30`-byte scratch buffer into `[0..6]`, `[6..22]` (`16` B uninit-updateable), and
    `[22..30]` (`8` B). -/
theorem scratch30_split_6_16_8 {s : BitVec 64} {buf : List (BitVec 8)} (h : buf.length = 30) :
    ptsTo s .full buf ⊢
      |==> (ptsTo s .full (buf.take 6) ∗
            ptsToUninit (s + 6#64) 16 ∗
            ptsTo (s + 22#64) .full (buf.drop 22)) := by
  rw [ptsTo_split_prefix (n := 6) (by omega) (by omega),
      ptsTo_split_prefix (addr := s + 6#64) (bs := buf.drop 6) (n := 16) (by simp [h]) (by simp [h]),
      show (s + 6#64) + BitVec.ofNat 64 16 = s + 22#64 by bv_omega,
      List.drop_drop]
  have h16 : ptsTo (s + 6#64) .full ((buf.drop 6).take 16) ⊢ |==> ptsToUninit (s + 6#64) 16 :=
    spatial_ptsTo_bupd_uninit_0 Entails.rfl (by simp [h]) rfl
  exact Entails.trans (bupd_pair (bupd_intro _) (bupd_pair h16 (bupd_intro _)))
    (bupd_mono (by sep_perm))

/-- Rejoin a `30`-byte scratch buffer after writing `q0` at `+6`. -/
theorem scratch30_join_write16 {s : BitVec 64} {buf : List (BitVec 8)} (h : buf.length = 30)
    (q0 : BitVec 128) :
    (ptsTo s .full (buf.take 6) ∗
     ptsToU128 (s + 6#64) .full q0 ∗
     ptsTo (s + 22#64) .full (buf.drop 22)) =
      ptsTo s .full (buf.take 6 ++ AsmCore.leBytes128 q0 ++ buf.drop 22) := by
  have hlen1 : (buf.take 6 ++ AsmCore.leBytes128 q0).length + (buf.drop 22).length ≤ 2 ^ 64 := by
    simp [h]
  have hlen2 : (buf.take 6).length + (AsmCore.leBytes128 q0).length ≤ 2 ^ 64 := by
    simp [h]
  rw [ptsTo_append hlen1, ptsTo_append hlen2,
      show (buf.take 6 ++ AsmCore.leBytes128 q0).length = 22 by simp [h],
      show (buf.take 6).length = 6 by simp [h]]
  unfold ptsToU128; sep_perm

/-- Split a `30`-byte scratch buffer into `[0..6]`, `uninit 16 @ +6`, `uninit 8 @ +22` for
    writing `(q0, x8)` (`24` B). -/
theorem scratch30_split_6_24_uninit {s : BitVec 64} {buf : List (BitVec 8)} (h : buf.length = 30) :
    ptsTo s .full buf ⊢
      |==> (ptsTo s .full (buf.take 6) ∗
            ptsToUninit (s + 6#64) 16 ∗
            ptsToUninit (s + 22#64) 8) := by
  have h8 : ptsTo (s + 22#64) .full (buf.drop 22) ⊢ |==> ptsToUninit (s + 22#64) 8 :=
    spatial_ptsTo_bupd_uninit_0 Entails.rfl (by simp [h]) rfl
  exact goal_bupd_trans _ _ _ (scratch30_split_6_16_8 h)
    (Entails.trans (bupd_pair (bupd_intro _) (bupd_pair (bupd_intro _) h8))
      (bupd_mono (by sep_perm)))

/-- Rejoin a `30`-byte scratch buffer after writing `q0` at `+6` and `x8` at `+22`. -/
theorem scratch30_join_write24 {s : BitVec 64} {buf : List (BitVec 8)} (h : buf.length = 30)
    (q0 : BitVec 128) (x8 : BitVec 64) :
    (ptsTo s .full (buf.take 6) ∗
     ptsToU128 (s + 6#64) .full q0 ∗
     ptsToU64 (s + 22#64) .full x8) =
      ptsTo s .full (buf.take 6 ++ AsmCore.leBytes128 q0 ++ AsmCore.leBytes64 x8) := by
  have hlen1 : (buf.take 6 ++ AsmCore.leBytes128 q0).length + (AsmCore.leBytes64 x8).length ≤ 2 ^ 64 := by
    simp [h]
  have hlen2 : (buf.take 6).length + (AsmCore.leBytes128 q0).length ≤ 2 ^ 64 := by
    simp [h]
  rw [ptsTo_append hlen1, ptsTo_append hlen2,
      show (buf.take 6 ++ AsmCore.leBytes128 q0).length = 22 by simp [h],
      show (buf.take 6).length = 6 by simp [h]]
  unfold ptsToU128 ptsToU64; sep_perm

/-- Split a `30`-byte scratch buffer to load `qA` at `+0` (`16` B). -/
theorem scratch30_split_lo16 {s : BitVec 64} {buf : List (BitVec 8)} (h : buf.length = 30) :
    ptsTo s .full buf =
      (ptsToU128 s .full (AsmCore.word128OfBytesLE buf 0) ∗
       ptsTo (s + 16#64) .full (buf.drop 16)) := by
  rw [ptsTo_split_prefix (n := 16) (by omega) (by omega),
      show buf.take 16 = AsmCore.leBytes128 (AsmCore.word128OfBytesLE buf 0) by
        rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero]]
  rfl

/-- Split a `30`-byte scratch buffer to load `qB` at `+14` (`16` B). -/
theorem scratch30_split_hi16 {s : BitVec 64} {buf : List (BitVec 8)} (h : buf.length = 30) :
    ptsTo s .full buf =
      (ptsTo s .full (buf.take 14) ∗
       ptsToU128 (s + 14#64) .full (AsmCore.word128OfBytesLE buf 14)) := by
  rw [ptsTo_split_prefix (n := 14) (by omega) (by omega),
      show buf.drop 14 = AsmCore.leBytes128 (AsmCore.word128OfBytesLE buf 14) by
        rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
            List.take_of_length_le (by simp [h])]]
  rfl

/-- Split a `32`-byte destination value slot for the overlapping write sequence
    (`stur qA, [dst+2]`, `strb tag, [dst]`, `strb b1, [dst+1]`, `str qB, [dst+16]`). -/
theorem dstVal32_split_unaligned (dst : BitVec 64) :
    ptsToUninit dst 32 =
      (ptsToUninit dst 1 ∗
       ptsToUninit (dst + 1#64) 1 ∗
       ptsToUninit (dst + 2#64) 16 ∗
       ptsToUninit (dst + 18#64) 14) := by
  rw [ptsToUninit_split dst 1 31 (by decide),
      ptsToUninit_split (dst + 1#64) 1 30 (by decide),
      show (dst + 1#64) + BitVec.ofNat 64 1 = dst + 2#64 by bv_omega,
      ptsToUninit_split (dst + 2#64) 16 14 (by decide),
      show (dst + 2#64) + BitVec.ofNat 64 16 = dst + 18#64 by bv_omega]

/-- Convert the `16`-byte write at `dst + 2` plus trailing `14` uninit bytes at `dst + 18` into
    `14` bytes at `dst + 2` plus `16` uninit bytes at `dst + 16` ready for `str qB, [dst+16]`. -/
theorem dstVal32_prep_hi16 (dst : BitVec 64) (qA : BitVec 128) :
    (ptsToU128 (dst + 2#64) .full qA ∗ ptsToUninit (dst + 18#64) 14) ⊢
      |==> (ptsTo (dst + 2#64) .full ((AsmCore.leBytes128 qA).take 14) ∗
            ptsToUninit (dst + 16#64) 16) := by
  unfold ptsToU128
  rw [ptsTo_split_prefix (addr := dst + 2#64) (bs := AsmCore.leBytes128 qA) (n := 14)
        (by simp) (by simp),
      show (dst + 2#64) + BitVec.ofNat 64 14 = dst + 16#64 by bv_omega,
      sepConj_assoc]
  have h2 : ptsTo (dst + 16#64) .full ((AsmCore.leBytes128 qA).drop 14) ⊢
      |==> ptsToUninit (dst + 16#64) 2 :=
    spatial_ptsTo_bupd_uninit_0 Entails.rfl (by simp) rfl
  refine Entails.trans (bupd_pair (bupd_intro _) (bupd_pair h2 (bupd_intro _))) (bupd_mono ?_)
  rw [ptsToUninit_remerge_eq (base := dst + 16#64) (addr2 := dst + 18#64)
        (m := 2) (n := 14) (outCap := 16) (by decide) (by bv_omega) rfl]
  exact Entails.rfl

/-- Split a `32`-byte destination value slot for the L2-coalesced overlapping write sequence
    (`stur qA, [dst+2]`, coalesced `strh (tag | b1<<8), [dst]`, `str qB, [dst+16]`). -/
theorem dstVal32_split_u16_unaligned (dst : BitVec 64) :
    ptsToUninit dst 32 =
      (ptsToUninit dst 2 ∗
       ptsToUninit (dst + 2#64) 16 ∗
       ptsToUninit (dst + 18#64) 14) := by
  rw [ptsToUninit_split dst 2 30 (by decide),
      ptsToUninit_split (dst + 2#64) 16 14 (by decide),
      show (dst + 2#64) + BitVec.ofNat 64 16 = dst + 18#64 by bv_omega]

theorem leBytes16_bvInsertBits_8_8 (tag b1 : BitVec 8) :
    AsmCore.leBytes16
        (ProofLib.V4.bvInsertBits 8 8 (BitVec.zeroExtend 16 tag) (BitVec.zeroExtend 16 b1)) =
      [tag, b1] := by
  unfold AsmCore.leBytes16 ProofLib.V4.bvInsertBits
  simp only [List.cons.injEq, and_true]
  have h255 : ∀ i, i < 8 → (255#16).getLsbD i = true := by
    intro i hi
    have hlt : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  constructor
  · apply BitVec.eq_of_getElem_eq
    intro i hi
    simp [BitVec.getElem_extractLsb', hi, show i < 16 by omega, h255 i hi]
  · apply BitVec.eq_of_getElem_eq
    intro i hi
    simp [BitVec.getElem_extractLsb', hi, show 8 + i < 16 by omega, show i < 16 by omega,
      show ¬(8 + i < 8) by omega, h255 i hi]

/-- Assemble the complete `32`-byte destination value `tag :: b1 :: buf` from the L2-coalesced
    `u16` write at `dst`, the `14`-byte slice at `dst + 2`, and `qB` at `dst + 16`. -/
theorem dstVal32_join_u16 {dst : BitVec 64} {buf : List (BitVec 8)} (h : buf.length = 30)
    (tag b1 : BitVec 8) :
    (ptsToU16 dst .full
        (ProofLib.V4.bvInsertBits 8 8 (BitVec.zeroExtend 16 tag) (BitVec.zeroExtend 16 b1)) ∗
     ptsTo (dst + 2#64) .full ((AsmCore.leBytes128 (AsmCore.word128OfBytesLE buf 0)).take 14) ∗
     ptsToU128 (dst + 16#64) .full (AsmCore.word128OfBytesLE buf 14)) =
      ptsTo dst .full (tag :: b1 :: buf) := by
  have htail :
      (ptsTo (dst + 2#64) .full ((AsmCore.leBytes128 (AsmCore.word128OfBytesLE buf 0)).take 14) ∗
       ptsToU128 (dst + 16#64) .full (AsmCore.word128OfBytesLE buf 14)) =
        ptsTo (dst + 2#64) .full buf := by
    conv => rhs; rw [← leBytes128_take_14_append_word128_14 h]
    rw [ptsTo_append (by simp)]
    simp only [List.length_take, AtomSep.Pure.leBytes128_length, show min 14 16 = 14 by decide,
      show (dst + 2#64) + BitVec.ofNat 64 14 = dst + 16#64 by bv_omega]
    rfl
  rw [htail]
  unfold ptsToU16
  rw [leBytes16_bvInsertBits_8_8, show tag :: b1 :: buf = [tag, b1] ++ buf from rfl,
      ptsTo_append (by simp [h])]
  rfl

/-- Assemble the complete `32`-byte destination value `tag :: b1 :: buf` from the four writes. -/
theorem dstVal32_join {dst : BitVec 64} {buf : List (BitVec 8)} (h : buf.length = 30)
    (tag b1 : BitVec 8) :
    (ptsToU8 dst .full tag ∗
     ptsToU8 (dst + 1#64) .full b1 ∗
     ptsTo (dst + 2#64) .full ((AsmCore.leBytes128 (AsmCore.word128OfBytesLE buf 0)).take 14) ∗
     ptsToU128 (dst + 16#64) .full (AsmCore.word128OfBytesLE buf 14)) =
      ptsTo dst .full (tag :: b1 :: buf) := by
  have htail :
      (ptsTo (dst + 2#64) .full ((AsmCore.leBytes128 (AsmCore.word128OfBytesLE buf 0)).take 14) ∗
       ptsToU128 (dst + 16#64) .full (AsmCore.word128OfBytesLE buf 14)) =
        ptsTo (dst + 2#64) .full buf := by
    conv => rhs; rw [← leBytes128_take_14_append_word128_14 h]
    rw [ptsTo_append (by simp)]
    simp only [List.length_take, AtomSep.Pure.leBytes128_length, show min 14 16 = 14 by decide,
      show (dst + 2#64) + BitVec.ofNat 64 14 = dst + 16#64 by bv_omega]
    rfl
  have h1 : (ptsToU8 (dst + 1#64) .full b1 ∗ ptsTo (dst + 2#64) .full buf) =
      ptsTo (dst + 1#64) .full (b1 :: buf) := by
    rw [show b1 :: buf = [b1] ++ buf from rfl,
        ptsTo_append (by simp [h]), show ([b1] : List (BitVec 8)).length = 1 by rfl,
        show (dst + 1#64) + BitVec.ofNat 64 1 = dst + 2#64 by bv_omega]
    rfl
  have h0 : (ptsToU8 dst .full tag ∗ ptsTo (dst + 1#64) .full (b1 :: buf)) =
      ptsTo dst .full (tag :: b1 :: buf) := by
    rw [show tag :: b1 :: buf = [tag] ++ (b1 :: buf) from rfl,
        ptsTo_append (by simp [h]), show ([tag] : List (BitVec 8)).length = 1 by rfl]
    rfl
  calc
    (ptsToU8 dst .full tag ∗ ptsToU8 (dst + 1#64) .full b1 ∗
      ptsTo (dst + 2#64) .full ((AsmCore.leBytes128 (AsmCore.word128OfBytesLE buf 0)).take 14) ∗
      ptsToU128 (dst + 16#64) .full (AsmCore.word128OfBytesLE buf 14))
      = ptsToU8 dst .full tag ∗ (ptsToU8 (dst + 1#64) .full b1 ∗
          (ptsTo (dst + 2#64) .full ((AsmCore.leBytes128 (AsmCore.word128OfBytesLE buf 0)).take 14) ∗
           ptsToU128 (dst + 16#64) .full (AsmCore.word128OfBytesLE buf 14))) := by sep_perm
    _ = ptsToU8 dst .full tag ∗ (ptsToU8 (dst + 1#64) .full b1 ∗ ptsTo (dst + 2#64) .full buf) := by
          rw [htail]
    _ = ptsToU8 dst .full tag ∗ ptsTo (dst + 1#64) .full (b1 :: buf) := by rw [h1]
    _ = ptsTo dst .full (tag :: b1 :: buf) := h0

/-- Convert `RustBTreeCloneOutAt s newRoot h sz` into a `16`-byte `ptsToU128` at `s` plus an
    `8`-byte `ptsToU64` at `s + 16`, witnessing `leBytes128 q0 = leBytes64 newRoot ++ leBytes64 h`. -/
theorem rustBTreeCloneOutAt_split_q0_x8 (s newRoot : BitVec 64) (h sz : Nat) :
    RustBTreeCloneOutAt s newRoot h sz =
      (⌜newRoot ≠ 0#64⌝ ∗
       ptsToU128 s .full (AsmCore.word128OfBytesLE
         (AsmCore.leBytes64 newRoot ++ AsmCore.leBytes64 (BitVec.ofNat 64 h)) 0) ∗
       ptsToU64 (s + 16#64) .full (BitVec.ofNat 64 sz)) := by
  unfold RustBTreeCloneOutAt
  have h16 : (ptsToU64 s .full newRoot ∗ ptsToU64 (s + 8#64) .full (BitVec.ofNat 64 h)) =
      ptsToU128 s .full (AsmCore.word128OfBytesLE
        (AsmCore.leBytes64 newRoot ++ AsmCore.leBytes64 (BitVec.ofNat 64 h)) 0) := by
    unfold ptsToU64 ptsToU128
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
        List.take_of_length_le (by simp), ptsTo_append (by simp)]
    simp
  rw [← sepConj_assoc, sepConj_assoc ⌜newRoot ≠ 0#64⌝, ← sepConj_assoc (ptsToU64 s .full newRoot),
      h16]

/-- Uninit `24`-byte buffer split into `8 + 8 + 8` for `tag = 5` empty writes (`[s]=0, [s+16]=0`)
    followed by `ldur q0, [s]` and `ldr x8, [s+16]`. -/
theorem ptsToUninit_24_split_8_8_8 (s : BitVec 64) :
    ptsToUninit s 24 =
      (ptsToUninit s 8 ∗ ptsToUninit (s + 8#64) 8 ∗ ptsToUninit (s + 16#64) 8) := by
  rw [ptsToUninit_split s 8 16 (by decide),
      ptsToUninit_split (s + 8#64) 8 8 (by decide),
      show (s + 8#64) + BitVec.ofNat 64 8 = s + 16#64 by bv_omega]

/-- Combine `ptsToU64 s .full 0#64` and arbitrary `8` bytes at `s + 8` into `ptsToU128 s .full q0`
    whose low `64` bits are `0#64`. -/
theorem ptsToU64_zero_join_u128 (s : BitVec 64) {mid : List (BitVec 8)} (hmid : mid.length = 8) :
    (ptsToU64 s .full 0#64 ∗ ptsTo (s + 8#64) .full mid) =
      ptsToU128 s .full (AsmCore.word128OfBytesLE (AsmCore.leBytes64 0#64 ++ mid) 0) := by
  unfold ptsToU64 ptsToU128
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hmid]), List.drop_zero,
      List.take_of_length_le (by simp [hmid]), ptsTo_append (by simp [hmid]),
      AtomSep.Pure.leBytes64_length]

theorem word64OfBytesLE_zero_mid_0 {mid : List (BitVec 8)} (hmid : mid.length = 8) :
    (AsmCore.word128OfBytesLE (AsmCore.leBytes64 0#64 ++ mid) 0).extractLsb' 0 64 = 0#64 := by
  have h1 := AtomSep.Pure.word64OfBytesLE_leBytes128_lo
    (AsmCore.word128OfBytesLE (AsmCore.leBytes64 0#64 ++ mid) 0)
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hmid]), List.drop_zero,
      List.take_of_length_le (by simp [hmid]),
      word64OfBytesLE_append_left (by simp), AtomSep.Pure.word64OfBytesLE_leBytes64] at h1
  exact h1.symm

theorem ptsTo_24_bupd_uninit (s : BitVec 64) (q0 : BitVec 128) (x8 : BitVec 64) :
    (ptsToU128 s .full q0 ∗ ptsToU64 (s + 16#64) .full x8) ⊢ |==> ptsToUninit s 24 := by
  refine Entails.trans (bupd_pair (ptsToU128_to_uninit s q0) (ptsToU64_to_uninit (s + 16#64) x8))
    (bupd_mono ?_)
  rw [ptsToUninit_remerge_eq (base := s) (addr2 := s + 16#64) (m := 16) (n := 8) (outCap := 24)
        (by decide) rfl rfl]
  exact Entails.rfl

/-! ## 3. Depth-Indexed `MidProg`, External Env, & `Arm64ProgLinkedDepth` -/

/-- Maximum callee stack need among the five external callees of `clone_subtree`. -/
@[expose] def clone24x32MaxOtherStack {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl) : Nat :=
  Nat.max ops.allocOps.allocStackNeed
    (Nat.max ops.keyCloneStackNeed
      (Nat.max ops.strValCloneStackNeed ops.vecValCloneStackNeed))

@[expose] def clone24x32StackOf (maxOtherStack d : Nat) : SymId → Nat
  | 0 => 288 * d + maxOtherStack
  | 1 => 0
  | 2 => maxOtherStack
  | 3 => maxOtherStack
  | 4 => maxOtherStack
  | 5 => maxOtherStack
  | _ => 0

theorem clone24x32StackOf_eq_stackNeed {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (depthBound height : Nat) :
    clone24x32StackOf (clone24x32MaxOtherStack ops) (depthBound * 33 + height + 1) 0 =
      btreeMap24x32CloneSubtreeStackNeed ops depthBound height := by
  simp only [clone24x32StackOf, clone24x32MaxOtherStack, btreeMap24x32CloneSubtreeStackNeed]
  omega

@[expose] def clone24x32SymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr btreeMap24x32CloneSubtreeCanonAtom.id
  | 1 => pl.symAddr btreeSymNoAllocShim
  | 2 => pl.symAddr btreeSymAlloc
  | 3 => pl.symAddr btreeSymKeyClone
  | 4 => pl.symAddr btreeSymVecValClone
  | 5 => pl.symAddr btreeSymStrValClone
  | _ => 0#64

@[expose] def clone24x32ExtCalls {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl) :
    SymId → CallConvId → V4CallSpec SepProp → Prop
  | 1, 1, spec =>
      spec = V4CallSpec.ofCallSpecExact 1 0 0 btreeNoAllocShimCallSpec
  | 2, 2, spec =>
      ∃ (b : B) (req : Nat), ops.allocOps.canAlloc b req ∧
        spec = V4CallSpec.ofCallSpecExact 2 2 1
          (btreeAllocCallSpec ops.allocOps.pool ops.allocOps.block ops.allocOps.validAlloc
            ops.allocOps.allocStep b req ops.allocOps.allocStackNeed)
  | 3, 3, spec =>
      ∃ (srcPtr dstPtr : BitVec 64) (srcBs : List (BitVec 8)) (k : K) (b : B),
        ops.canCloneKey b k ∧
        spec = V4CallSpec.ofCallSpecSret 3 1
          (btreeKeyClone24CallSpec ops.allocOps.pool ops.keyHeap ops.keyCloneStep
            ops.keyCloneStackNeed srcPtr dstPtr srcBs k b)
  | 4, 4, spec =>
      ∃ (dst24Ptr : BitVec 64) (srcBs : List (BitVec 8)) (v : V) (b : B),
        srcBs.length = 32 ∧ srcBs.getD 0 0#8 = 4#8 ∧ ops.canCloneVal b v ∧
        spec = V4CallSpec.ofCallSpecSret 4 2
          (btreeVecValClone24CallSpec ops.allocOps.pool ops.valHeap ops.valCloneStep
            ops.vecValCloneStackNeed dst24Ptr srcBs v b)
  | 5, 3, spec =>
      ∃ (srcValPtr dst24Ptr : BitVec 64) (srcBs : List (BitVec 8)) (v : V) (b : B),
        srcBs.length = 32 ∧ srcBs.getD 0 0#8 = 3#8 ∧ ops.canCloneVal b v ∧
        spec = V4CallSpec.ofCallSpecSret 3 1
          (btreeStrValClone24CallSpec ops.allocOps.pool ops.valHeap ops.valCloneStep
            ops.strValCloneStackNeed srcValPtr dst24Ptr srcBs v b)
  | _, _, _ => False

@[expose] def clone24x32Ext {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl) : Arm64EnvCtx where
  symAddr := clone24x32SymAddr pl
  calls := clone24x32ExtCalls ops
  callsInd := fun _ _ _ => False
  callConvs := btreeMap24x32CloneSubtree_ccTable

@[expose] def clone24x32Prog : MidProg :=
  MidProg.add MidProg.empty 0 { fn := btreeMap24x32CloneSubtree_l2, cc := 0 }

theorem clone24x32_callees_eq :
    btreeMap24x32CloneSubtree_hints.callees =
      [{ sym := 0, target := .atom btreeMap24x32CloneSubtreeCanonId 0, addend := 0,
         ccId := 0, stackNeed := 0, flavor := .sysv, preserveDRegs := [] },
       { sym := 1, target := .sym btreeSymNoAllocShim false, addend := 0,
         ccId := 1, stackNeed := 0, flavor := .sysv, preserveDRegs := [] },
       { sym := 2, target := .sym btreeSymAlloc false, addend := 0,
         ccId := 2, stackNeed := 0, flavor := .sysv, preserveDRegs := [] },
       { sym := 3, target := .sym btreeSymKeyClone false, addend := 0,
         ccId := 3, stackNeed := 0, flavor := .sysv, preserveDRegs := [] },
       { sym := 4, target := .sym btreeSymVecValClone false, addend := 0,
         ccId := 4, stackNeed := 0, flavor := .sysv, preserveDRegs := [] },
       { sym := 5, target := .sym btreeSymStrValClone false, addend := 0,
         ccId := 3, stackNeed := 0, flavor := .sysv, preserveDRegs := [] }] := rfl

theorem clone24x32_cc0_eq :
    btreeMap24x32CloneSubtree_ccTable.lookup 0 = some (aapcs64Sret 2) := rfl

theorem clone24x32_cc1_eq :
    btreeMap24x32CloneSubtree_ccTable.lookup 1 = some (aapcs64CallConv 0 0 0 0 false) := rfl

theorem clone24x32_cc2_eq :
    btreeMap24x32CloneSubtree_ccTable.lookup 2 = some (aapcs64CallConv 2 1 0 0 false) := rfl

theorem clone24x32_cc3_eq :
    btreeMap24x32CloneSubtree_ccTable.lookup 3 = some (aapcs64Sret 1) := rfl

theorem clone24x32_cc4_eq :
    btreeMap24x32CloneSubtree_ccTable.lookup 4 = some (aapcs64Sret 2) := rfl

theorem clone24x32_cc_eq_sret2 :
    btreeMap24x32CloneSubtree_cc = aapcs64Sret 2 := rfl

theorem clone24x32_linked {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (hCode : ctx ⊢ CodeAtomLoaded btreeMap24x32CloneSubtreeCanonAtom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded btreeMap24x32CloneSubtreeCanonAtom
      btreeMap24x32CloneSubtree_hints pl)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hNoAlloc : pl.symAddr btreeSymNoAllocShim = pl.symAddr ops.allocOps.noAllocSym)
    (hAlloc : pl.symAddr btreeSymAlloc = pl.symAddr ops.allocOps.allocSym)
    (hKeyClone : pl.symAddr btreeSymKeyClone = pl.resolveTarget ops.keyCloneSym 0)
    (hStrValClone : pl.symAddr btreeSymStrValClone = pl.resolveTarget ops.strValCloneSym 0)
    (hVecValClone : pl.symAddr btreeSymVecValClone = pl.resolveTarget ops.vecValCloneSym 0) :
    Arm64ProgLinkedDepth onExit ctx clone24x32Prog (clone24x32Ext ops)
      (clone24x32StackOf (clone24x32MaxOtherStack ops)) .sysv := by
  have hAllocCtx : ctx ⊢ ops.allocOps.Ctx := Entails.trans hOpsCtx ops.ctx_alloc
  refine arm64ProgLinkedDepth_single (sym := 0) (ccId := 0) (cc := btreeMap24x32CloneSubtree_cc)
    (fn := btreeMap24x32CloneSubtree_l2) ?_ rfl ?_
  · intro d s cId c sig sp hCall hLk hSig
    match s, cId with
    | 1, 1 =>
        subst hCall
        change btreeMap24x32CloneSubtree_ccTable.lookup 1 = some c at hLk
        rw [clone24x32_cc1_eq] at hLk; cases hLk
        have hSigEq : sig = CallSig.c 0 0 0 .sysv := by
          change callConvToCallSig? (aapcs64CallConv 0 0 0 0 false) 0 .sysv = some sig at hSig
          have h : callConvToCallSig? (aapcs64CallConv 0 0 0 0 false) 0 .sysv =
              some (CallSig.c 0 0 0 .sysv) := rfl
          rw [h] at hSig; cases hSig; rfl
        subst hSigEq
        have hFn : ctx ⊢ FnSpecAt onExit (pl.symAddr ops.allocOps.noAllocSym) btreeNoAllocShimCallSpec :=
          Entails.trans hAllocCtx ops.allocOps.no_alloc_shim_fnSpecAt
        simpa [clone24x32Ext, clone24x32SymAddr, hNoAlloc] using
          fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _) hFn
    | 2, 2 =>
        rcases hCall with ⟨b, req, hcan, rfl⟩
        change btreeMap24x32CloneSubtree_ccTable.lookup 2 = some c at hLk
        rw [clone24x32_cc2_eq] at hLk; cases hLk
        have hSigEq : sig = CallSig.c 2 1 (clone24x32MaxOtherStack ops) .sysv := by
          change callConvToCallSig? (aapcs64CallConv 2 1 0 0 false)
              (clone24x32MaxOtherStack ops) .sysv = some sig at hSig
          have h : callConvToCallSig? (aapcs64CallConv 2 1 0 0 false)
              (clone24x32MaxOtherStack ops) .sysv =
              some (CallSig.c 2 1 (clone24x32MaxOtherStack ops) .sysv) := rfl
          rw [h] at hSig; cases hSig; rfl
        subst hSigEq
        have hFn := Entails.trans hAllocCtx (ops.allocOps.rust_alloc_fnSpecAt b req hcan)
        have hLe : ops.allocOps.allocStackNeed ≤ clone24x32MaxOtherStack ops :=
          Nat.le_max_left _ _
        simpa [clone24x32Ext, clone24x32SymAddr, hAlloc] using
          fnSpecAt_ofCallSpecExact rfl hLe hFn
    | 3, 3 =>
        rcases hCall with ⟨srcPtr, dstPtr, srcBs, k, b, hcan, rfl⟩
        change btreeMap24x32CloneSubtree_ccTable.lookup 3 = some c at hLk
        rw [clone24x32_cc3_eq] at hLk; cases hLk
        have hSigEq : sig = aapcs64SretCallSig 1 (clone24x32MaxOtherStack ops) .sysv := by
          change callConvToCallSig? (aapcs64Sret 1) (clone24x32MaxOtherStack ops) .sysv =
            some sig at hSig
          rw [ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64Sret 1 _ .sysv (by decide)] at hSig
          cases hSig; rfl
        subst hSigEq
        have hFn := Entails.trans hOpsCtx (ops.keyClone_fnSpecAt srcPtr dstPtr srcBs k b hcan)
        have hLe : ops.keyCloneStackNeed ≤ clone24x32MaxOtherStack ops :=
          Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        simpa [clone24x32Ext, clone24x32SymAddr, hKeyClone] using
          fnSpecAt_ofCallSpecSret (flavor := .sysv) (ccId := 3) rfl hLe hFn
    | 4, 4 =>
        rcases hCall with ⟨dst24Ptr, srcBs, v, b, hlen, htag, hcan, rfl⟩
        change btreeMap24x32CloneSubtree_ccTable.lookup 4 = some c at hLk
        rw [clone24x32_cc4_eq] at hLk; cases hLk
        have hSigEq : sig = aapcs64SretCallSig 2 (clone24x32MaxOtherStack ops) .sysv := by
          change callConvToCallSig? (aapcs64Sret 2) (clone24x32MaxOtherStack ops) .sysv =
            some sig at hSig
          rw [ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64Sret 2 _ .sysv (by decide)] at hSig
          cases hSig; rfl
        subst hSigEq
        have hFn := Entails.trans hOpsCtx (ops.vecValClone_fnSpecAt dst24Ptr srcBs v b hlen htag hcan)
        have hLe : ops.vecValCloneStackNeed ≤ clone24x32MaxOtherStack ops :=
          Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        simpa [clone24x32Ext, clone24x32SymAddr, hVecValClone] using
          fnSpecAt_ofCallSpecSret (flavor := .sysv) (ccId := 4) rfl hLe hFn
    | 5, 3 =>
        rcases hCall with ⟨srcValPtr, dst24Ptr, srcBs, v, b, hlen, htag, hcan, rfl⟩
        change btreeMap24x32CloneSubtree_ccTable.lookup 3 = some c at hLk
        rw [clone24x32_cc3_eq] at hLk; cases hLk
        have hSigEq : sig = aapcs64SretCallSig 1 (clone24x32MaxOtherStack ops) .sysv := by
          change callConvToCallSig? (aapcs64Sret 1) (clone24x32MaxOtherStack ops) .sysv =
            some sig at hSig
          rw [ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64Sret 1 _ .sysv (by decide)] at hSig
          cases hSig; rfl
        subst hSigEq
        have hFn := Entails.trans hOpsCtx
          (ops.strValClone_fnSpecAt srcValPtr dst24Ptr srcBs v b hlen htag hcan)
        have hLe : ops.strValCloneStackNeed ≤ clone24x32MaxOtherStack ops :=
          Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        simpa [clone24x32Ext, clone24x32SymAddr, hStrValClone] using
          fnSpecAt_ofCallSpecSret (flavor := .sysv) (ccId := 3) rfl hLe hFn
    | 0, _ | 1, 0 | 1, _ + 2 | 2, 0 | 2, 1 | 2, _ + 3
    | 3, 0 | 3, 1 | 3, 2 | 3, _ + 4
    | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, _ + 5
    | 5, 0 | 5, 1 | 5, 2 | 5, _ + 4 | _ + 6, _ => cases hCall
  · intro d envCtx hSym hInd hConv hEnv
    have hStackEq :
        btreeMap24x32CloneSubtree_hints.frameSize + (288 * d + clone24x32MaxOtherStack ops) =
          clone24x32StackOf (clone24x32MaxOtherStack ops) (d + 1) 0 := by
      change 288 + (288 * d + clone24x32MaxOtherStack ops) =
        288 * (d + 1) + clone24x32MaxOtherStack ops
      omega
    rw [← hStackEq]
    have hL2 :=
      btreeMap24x32CloneSubtree_lowerSoundWith_liveVeneers onExit pl ctx envCtx
        (288 * d + clone24x32MaxOtherStack ops)
        (fun desc => clone24x32StackOf (clone24x32MaxOtherStack ops) d desc.sym)
        hCode hVen
        (by
          intro desc hmem
          rw [clone24x32_callees_eq] at hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Nat.le_refl _
          · dsimp only [clone24x32StackOf]; exact Nat.zero_le _
          · dsimp only [clone24x32StackOf]; exact Nat.le_add_left _ _
          · dsimp only [clone24x32StackOf]; exact Nat.le_add_left _ _
          · dsimp only [clone24x32StackOf]; exact Nat.le_add_left _ _
          · dsimp only [clone24x32StackOf]; exact Nat.le_add_left _ _)
        (by
          intro desc calleeCc sig spec hmem hLk hSig hCall
          rw [clone24x32_callees_eq] at hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
          · refine ⟨rfl, ?_⟩
            have hid : btreeMap24x32CloneSubtreeCanonAtom.id = btreeMap24x32CloneSubtreeCanonId := rfl
            simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, clone24x32Ext,
              clone24x32SymAddr, hid] using hEnv 0 0 calleeCc sig spec hLk hSig hCall
          · refine ⟨rfl, ?_⟩
            simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, clone24x32Ext,
              clone24x32SymAddr] using hEnv 1 1 calleeCc sig spec hLk hSig hCall
          · refine ⟨rfl, ?_⟩
            simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, clone24x32Ext,
              clone24x32SymAddr] using hEnv 2 2 calleeCc sig spec hLk hSig hCall
          · refine ⟨rfl, ?_⟩
            simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, clone24x32Ext,
              clone24x32SymAddr] using hEnv 3 3 calleeCc sig spec hLk hSig hCall
          · refine ⟨rfl, ?_⟩
            simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, clone24x32Ext,
              clone24x32SymAddr] using hEnv 4 4 calleeCc sig spec hLk hSig hCall
          · refine ⟨rfl, ?_⟩
            simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, clone24x32Ext,
              clone24x32SymAddr] using hEnv 5 3 calleeCc sig spec hLk hSig hCall)
    simpa [clone24x32Ext, clone24x32SymAddr] using hL2.forget

/-! ## 4. External Call Witnesses & Shared Recursive Contract -/

theorem clone24x32Ext_noAlloc {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl) :
    (clone24x32Ext ops).calls 1 1
      (V4CallSpec.ofCallSpecExact 1 0 0 btreeNoAllocShimCallSpec) := rfl

theorem clone24x32Ext_alloc {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (b : B) (req : Nat) (hcan : ops.allocOps.canAlloc b req) :
    (clone24x32Ext ops).calls 2 2
      (V4CallSpec.ofCallSpecExact 2 2 1
        (btreeAllocCallSpec ops.allocOps.pool ops.allocOps.block ops.allocOps.validAlloc
          ops.allocOps.allocStep b req ops.allocOps.allocStackNeed)) :=
  ⟨b, req, hcan, rfl⟩

theorem clone24x32Ext_keyClone {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (srcPtr dstPtr : BitVec 64) (srcBs : List (BitVec 8)) (k : K) (b : B)
    (hcan : ops.canCloneKey b k) :
    (clone24x32Ext ops).calls 3 3
      (V4CallSpec.ofCallSpecSret 3 1
        (btreeKeyClone24CallSpec ops.allocOps.pool ops.keyHeap ops.keyCloneStep
          ops.keyCloneStackNeed srcPtr dstPtr srcBs k b)) :=
  ⟨srcPtr, dstPtr, srcBs, k, b, hcan, rfl⟩

theorem clone24x32Ext_vecValClone {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (dst24Ptr : BitVec 64) (srcBs : List (BitVec 8)) (v : V) (b : B)
    (hlen : srcBs.length = 32) (htag : srcBs.getD 0 0#8 = 4#8) (hcan : ops.canCloneVal b v) :
    (clone24x32Ext ops).calls 4 4
      (V4CallSpec.ofCallSpecSret 4 2
        (btreeVecValClone24CallSpec ops.allocOps.pool ops.valHeap ops.valCloneStep
          ops.vecValCloneStackNeed dst24Ptr srcBs v b)) :=
  ⟨dst24Ptr, srcBs, v, b, hlen, htag, hcan, rfl⟩

theorem clone24x32Ext_strValClone {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (srcValPtr dst24Ptr : BitVec 64) (srcBs : List (BitVec 8)) (v : V) (b : B)
    (hlen : srcBs.length = 32) (htag : srcBs.getD 0 0#8 = 3#8) (hcan : ops.canCloneVal b v) :
    (clone24x32Ext ops).calls 5 3
      (V4CallSpec.ofCallSpecSret 3 1
        (btreeStrValClone24CallSpec ops.allocOps.pool ops.valHeap ops.valCloneStep
          ops.strValCloneStackNeed srcValPtr dst24Ptr srcBs v b)) :=
  ⟨srcValPtr, dst24Ptr, srcBs, v, b, hlen, htag, hcan, rfl⟩

/-- Shared postcondition of `BTreeMap<K, TaggedVal32>::clone_subtree`. -/
@[expose] def clone24x32Post {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (height : Nat) (node : BTreeNode K V) (sretPtr : BitVec 64) (b0 : B) : SepProp :=
  BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
    nodePtr parentPtr parentIdx? node ∗
  ∃ₛ (newRootPtr : BitVec 64) (newNode : BTreeNode K V) (b' : B),
    ⌜newRootPtr ≠ 0#64 ∧
      BTreeSameShape node newNode ∧
      newNode.toList = node.toList ∧
      BTreeClone24x32Reach ops.allocOps.allocStep ops.keyCloneStep ops.valCloneStep
        b0 node b'⌝ ∗
    RustBTreeCloneOutAt sretPtr newRootPtr height node.size ∗
    BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
      newRootPtr 0#64 none newNode ∗
    ops.allocOps.pool b'

/-- Depth-indexed `MidProg` recursive contract for `clone_subtree` at fuel `fuel`. -/
@[expose] def Clone24x32CallOk {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (cfg : Arm64CallCfg) (fuel depthBound height : Nat)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (node : BTreeNode K V) (sretPtr : BitVec 64) (b0 : B) : Prop :=
  BTreeUniformHeight height node →
  BTreeLenWf true node →
  node.size < 2 ^ 63 →
  (∀ p ∈ node.toList, ops.valDepth p.2 ≤ depthBound) →
  BTreeClone24x32Budget ops.allocOps.canAlloc ops.allocOps.allocStep
    ops.canCloneKey ops.keyCloneStep ops.canCloneVal ops.valCloneStep b0 node →
  (BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
      nodePtr parentPtr parentIdx? node ∗
    ptsToUninit sretPtr 24 ∗
    ops.allocOps.pool b0) ⊢
    wpProgCallN arm64V4Arch .erased clone24x32Prog (clone24x32Ext ops) cfg
      (fun o _ => onExit o) fuel 0 0
      [.int .w64 nodePtr, .int .w64 (BitVec.ofNat 64 height), .int .w64 sretPtr]
      (fun rets => ⌜rets = []⌝ ∗
        clone24x32Post ops nodePtr parentPtr parentIdx? height node sretPtr b0)

/-! ## 5. `ElimBupd` Instances for `progArchN` in Tier-0 IPM -/

instance instClone24x32ElimBupdProgNWpOpsLoad (P : MidProg) (ext ext' : Arm64EnvCtx)
    (cfg cfg' : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (d : Nat)
    (onExit' : AsmCore.Process.ProcessOutcome →
      List (AsmCore.Effect (progArchN arm64V4Arch .erased P ext cfg onExit d).DivW) → Prop)
    (w : MemW) (addrVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext' cfg' ab onExit'
        (.load w addrVar :: rest) env k) :=
  instElimBupdWpOpsLoad (progArchN arm64V4Arch .erased P ext cfg onExit d)
    ext' cfg' ab onExit' w addrVar rest env k

instance instClone24x32ElimBupdProgNWpOpsStore (P : MidProg) (ext ext' : Arm64EnvCtx)
    (cfg cfg' : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (d : Nat)
    (onExit' : AsmCore.Process.ProcessOutcome →
      List (AsmCore.Effect (progArchN arm64V4Arch .erased P ext cfg onExit d).DivW) → Prop)
    (w : MemW) (addrVar valVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext' cfg' ab onExit'
        (.store w addrVar valVar :: rest) env k) :=
  instElimBupdWpOpsStore (progArchN arm64V4Arch .erased P ext cfg onExit d)
    ext' cfg' ab onExit' w addrVar valVar rest env k

instance instClone24x32ElimBupdProgNWpOpsCall (P : MidProg) (ext ext' : Arm64EnvCtx)
    (cfg cfg' : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (d : Nat)
    (onExit' : AsmCore.Process.ProcessOutcome →
      List (AsmCore.Effect (progArchN arm64V4Arch .erased P ext cfg onExit d).DivW) → Prop)
    (sym : SymId) (cc : CallConvId) (argVars : List VarId) (rest : List Op)
    (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext' cfg' ab onExit'
        (.call sym cc argVars :: rest) env k) :=
  instElimBupdWpOpsProgCallN arm64V4Arch P ext cfg ab onExit d sym cc argVars [] env
    (fun env' => wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
      ext' cfg' ab onExit' rest env' k)

instance instClone24x32ElimBupdProgNWpOpsNil (P : MidProg) (ext ext' : Arm64EnvCtx)
    (cfg cfg' : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (d : Nat)
    (onExit' : AsmCore.Process.ProcessOutcome →
      List (AsmCore.Effect (progArchN arm64V4Arch .erased P ext cfg onExit d).DivW) → Prop)
    (env : List Val) (k : List Val → SepProp) [hK : AtomSep.IPM.ElimBupd (k env)] :
    AtomSep.IPM.ElimBupd
      (wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext' cfg' ab onExit'
        [] env k) :=
  ⟨by dsimp only [wpOps]; exact hK.elim_bupd⟩

instance instClone24x32ElimBupdProgNWpTermRet (P : MidProg) (ext ext' : Arm64EnvCtx)
    (cfg : Arm64CallCfg) (blkId : BlockId) (jump : BlockId → List Val → SepProp)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (d : Nat) (retVars : List VarId) (env : List Val)
    [hPost : AtomSep.IPM.ElimBupd (post (envGetList env retVars))] :
    AtomSep.IPM.ElimBupd
      (wpTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext' blkId jump post tailPost
        (.ret retVars) env) :=
  @instElimBupdWpTermRet SepProp (progArchN arm64V4Arch .erased P ext cfg onExit d)
    ext' blkId jump post tailPost retVars env hPost

instance instClone24x32ElimBupdProgNWpTermCondBr (P : MidProg) (ext ext' : Arm64EnvCtx)
    (cfg : Arm64CallCfg) (blkId : BlockId) (jump : BlockId → List Val → SepProp)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (d : Nat) (condVar : VarId) (tb : BlockId) (tArgs : List VarId) (eb : BlockId)
    (eArgs : List VarId) (env : List Val)
    [hT : AtomSep.IPM.ElimBupd (jump tb (envGetList env tArgs))]
    [hE : AtomSep.IPM.ElimBupd (jump eb (envGetList env eArgs))] :
    AtomSep.IPM.ElimBupd
      (wpTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext' blkId jump post tailPost
        (.condBr condVar tb tArgs eb eArgs) env) :=
  @instElimBupdWpTermCondBr SepProp (progArchN arm64V4Arch .erased P ext cfg onExit d)
    ext' blkId jump post tailPost condVar tb tArgs eb eArgs env hT hE

instance instClone24x32ElimUninitProgNWpOpsCall (P : MidProg) (ext ext' : Arm64EnvCtx)
    (cfg cfg' : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (d : Nat)
    (onExit' : AsmCore.Process.ProcessOutcome →
      List (AsmCore.Effect (progArchN arm64V4Arch .erased P ext cfg onExit d).DivW) → Prop)
    (sym : SymId) (cc : CallConvId) (argVars : List VarId) (rest : List Op)
    (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimUninit
      (wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext' cfg' ab onExit'
        (.call sym cc argVars :: rest) env k) :=
  instElimUninitWpOpsProgCallN arm64V4Arch P ext cfg ab onExit d sym cc argVars [] env
    (fun env' => wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
      ext' cfg' ab onExit' rest env' k)

instance instClone24x32ElimUninitProgNWpOpsLoad (P : MidProg) (ext ext' : Arm64EnvCtx)
    (cfg cfg' : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (d : Nat)
    (onExit' : AsmCore.Process.ProcessOutcome →
      List (AsmCore.Effect (progArchN arm64V4Arch .erased P ext cfg onExit d).DivW) → Prop)
    (w : MemW) (addrVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimUninit
      (wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext' cfg' ab onExit'
        (.load w addrVar :: rest) env k) :=
  instElimUninitWpOpsLoad (progArchN arm64V4Arch .erased P ext cfg onExit d)
    ext' cfg' ab onExit' w addrVar rest env k

end

end VerifiedLibraries.RustStd.BTreeMap
