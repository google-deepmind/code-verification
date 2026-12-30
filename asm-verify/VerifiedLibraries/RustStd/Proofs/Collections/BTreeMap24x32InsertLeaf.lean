/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeSetDefs
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMapZipperAt
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertDefs
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertBase
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertDescent
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertDescentLoop
public import VerifiedLibraries.RustStd.Proofs.Pure.BTreeMapInsertPure

import VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32InsertDecomp

/-!
# Leaf Insertion & Full-Leaf Split (`BTreeMap<String, V>::insert`, `blk 20`–`blk 40`)

Verifies:
1. `leaf_insert_nonfull_core_wp` & `leaf_insert_nonfull_wp` (`blk 22`, `23`/`27`, `28` → `17` → `18`)
2. `leaf_split_params_wp` (`blk 25`–`blk 34` → `blk 35`)
3. `leaf_split_core_wp` (`blk 35`–`blk 40` → `blk 41`)
4. `leaf_entry_wp` (`blk 20` → `blk 21` → non-full or full split)
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.BTreeMap

open Arm64 Arm64.Obj Arm64.Process AsmCore.Process
open AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.BTree
open VerifiedLibraries.RustStd.Collections
open VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32InsertDecomp

public section

/-! ## 1. Arithmetic & Raw-Slot Helpers -/

theorem bv64_mul24_small (n : Nat) (hn : n ≤ 12) :
    BitVec.ofNat 64 n * 24#64 = BitVec.ofNat 64 (24 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 24 * n < 2 ^ 64)]
  omega

theorem bv64_mul24_shl_small (n : Nat) (hn : n ≤ 12) :
    (BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) <<< 3 = BitVec.ofNat 64 (24 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 24 * n < 2 ^ 64)]
  omega

theorem bv64_shl5_small (n : Nat) (hn : n ≤ 12) :
    BitVec.ofNat 64 n <<< 5 = BitVec.ofNat 64 (32 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 32 * n < 2 ^ 64)]
  omega

theorem ptsToUninit_24_split_8_8_8 (p : BitVec 64) :
    ptsToUninit p 24 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  have a := ptsToUninit_split p 16 8 (by decide)
  have b := ptsToUninit_split p 8 8 (by decide)
  rw [a, b]; apply Entails.antisymm <;> sep_perm

theorem ptsToUninit_32_split_16_16 (p : BitVec 64) :
    ptsToUninit p 32 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16) :=
  ptsToUninit_split p 16 16 (by decide)

theorem ptsTo_encodeLE_w128 (p : BitVec 64) (dq : Dfrac) (v : BitVec 128) :
    ptsTo p dq (Val.encodeLE .w128 (.v128 v)) = ptsToU128 p dq v := rfl

theorem btreeSplitParams11_valid (idx : Nat) (hidx : idx ≤ 11) :
    let p := btreeSplitParams11 idx
    if p.1 then (p.2.1 = 5 ∨ p.2.1 = 6) ∧ p.2.1 + 1 ≤ idx ∧ idx ≤ BTREE_CAPACITY ∧
      p.2.2 = idx - (p.2.1 + 1)
    else (p.2.1 = 4 ∨ p.2.1 = 5) ∧ idx ≤ p.2.1 ∧ p.2.2 = idx := by
  rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨
      idx = 6 ∨ idx = 7 ∨ idx = 8 ∨ idx = 9 ∨ idx = 10 ∨ idx = 11) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem btree_missing_lookup_none {K V : Type} (ord : StrictOrder K)
    {z : BTreeZipper K V} {es : List (K × V)} {idx : Nat} {k : K}
    (hLenZ : BTreeZipper.LenWf z)
    (hLeftLt : ∀ p ∈ BTreeZipper.leftToList z, ord.lt p.1 k)
    (hPreLt : ∀ p ∈ es.take idx, ord.lt p.1 k)
    (hPostGt : ∀ p ∈ es.drop idx, ord.lt k p.1)
    (hRightGt : ∀ p ∈ BTreeZipper.rightToList z, ord.lt k p.1) :
    lookupList ord (BTreeZipper.plug z (.leaf es)).toList k = none := by
  have hFL1 : ∀ f ∈ z, f.leftChildren.length = f.leftEntries.length :=
    fun f hf => (BTreeZipper.frame_lengths_of_lenWf hLenZ f hf).1
  rw [BTreeZipper.toList_plug z (.leaf es) hFL1, BTreeNode.toList_leaf]
  have hEq : BTreeZipper.leftToList z ++ es ++ BTreeZipper.rightToList z =
      (BTreeZipper.leftToList z ++ es.take idx) ++ (es.drop idx ++ BTreeZipper.rightToList z) := by
    have htd : es = es.take idx ++ es.drop idx := (List.take_append_drop idx es).symm
    conv => lhs; rw [htd]
    simp only [List.append_assoc]
  rw [hEq]
  have hGo : ∀ (xs : List (K × V)),
      (∀ p ∈ xs, ord.lt p.1 k ∨ ord.lt k p.1) →
      lookupList ord xs k = none := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons p rest ih =>
      intro hxs
      simp only [lookupList]
      have hne : ord.cmp k p.1 ≠ .eq := by
        rcases hxs p (List.mem_cons_self ..) with hlt | hgt
        · rw [(ord.gt_iff_lt k p.1).mpr hlt]; decide
        · rw [show ord.cmp k p.1 = .lt from hgt]; decide
      simp [hne, ih (fun q hq => hxs q (List.mem_cons_of_mem _ hq))]
  exact hGo _ (fun p hp => by
    simp only [List.mem_append] at hp
    rcases hp with (h1 | h2) | (h3 | h4)
    · exact Or.inl (hLeftLt p h1)
    · exact Or.inl (hPreLt p h2)
    · exact Or.inr (hPostGt p h3)
    · exact Or.inr (hRightGt p h4))

theorem leaf_postGt_of_miss {K V : Type} (ord : StrictOrder K)
    {z : BTreeZipper K V} {es : List (K × V)} {idx : Nat} {k : K}
    (hLenZ : BTreeZipper.LenWf z)
    (hSort : BTreeSorted ord (BTreeZipper.plug z (.leaf es)))
    (hPostHead : ∀ (hlt : idx < es.length), ord.lt k (es[idx]'hlt).1) :
    ∀ p ∈ es.drop idx, ord.lt k p.1 := by
  intro p hp
  by_cases hlt : idx < es.length
  · have hFL1 : ∀ f ∈ z, f.leftChildren.length = f.leftEntries.length :=
      fun f hf => (BTreeZipper.frame_lengths_of_lenWf hLenZ f hf).1
    have hPlugList := BTreeZipper.toList_plug z (.leaf es) hFL1
    simp only [BTreeNode.toList_leaf] at hPlugList
    unfold BTreeSorted at hSort
    rw [hPlugList] at hSort
    have hEsSort : IsStrictSorted ord (es.map Prod.fst) := by
      have h1 : IsStrictSorted ord ((BTreeZipper.leftToList z).map Prod.fst ++
          (es.map Prod.fst ++ (BTreeZipper.rightToList z).map Prod.fst)) := by
        simpa [List.map_append, List.append_assoc] using hSort
      have hDropL : ∀ {a b : List K}, IsStrictSorted ord (a ++ b) → IsStrictSorted ord b := by
        intro a; induction a with
        | nil => intro _ h; exact h
        | cons _ _ ih => intro _ h; cases h with | cons _ hr => exact ih hr
      have hTakeL : ∀ {a b : List K}, IsStrictSorted ord (a ++ b) → IsStrictSorted ord a := by
        intro a; induction a with
        | nil => intro _ _; exact .nil
        | cons _ _ ih =>
          intro _ h; cases h with
          | cons ha hr => exact .cons (fun y hy => ha y (List.mem_append_left _ hy)) (ih hr)
      exact hTakeL (hDropL h1)
    have hDropSort : IsStrictSorted ord ((es.drop idx).map Prod.fst) := by
      have hApp : (es.take idx).map Prod.fst ++ (es.drop idx).map Prod.fst = es.map Prod.fst := by
        rw [← List.map_append, List.take_append_drop]
      rw [← hApp] at hEsSort
      have hDropL : ∀ {a b : List K}, IsStrictSorted ord (a ++ b) → IsStrictSorted ord b := by
        intro a; induction a with
        | nil => intro _ h; exact h
        | cons _ _ ih => intro _ h; cases h with | cons _ hr => exact ih hr
      exact hDropL hEsSort
    rw [List.drop_eq_getElem_cons hlt] at hp hDropSort
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hrest
    · exact hPostHead hlt
    · simp only [List.map_cons] at hDropSort
      cases hDropSort with
      | cons hall _ =>
        exact ord.lt_trans (hPostHead hlt) (hall p.1 (List.mem_map.mpr ⟨p, hrest, rfl⟩))
  · rw [List.drop_eq_nil_of_le (by omega)] at hp; simp at hp

/-! ## 2. Non-Full Leaf Insert (`blk 22` → `blk 23`/`27` → `blk 28` → `blk 17` → `blk 18`) -/

/-- Core non-full leaf insertion (`blk 22` → `blk 23`/`blk 27` → `blk 28` → `blk 17` → `blk 18`)
    with opaque outer frame `F`. -/
theorem leaf_insert_nonfull_core_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr valPtr sretPtr leafPtr : BitVec 64)
    (keyCap keyBufPtr kLenBv : BitVec 64)
    (mapSize idx : Nat)
    (keyBs newValBs : List (BitVec 8))
    (keysBs valsBs : List (List (BitVec 8)))
    (s96 s112 : Option (BitVec 128)) (F : SepProp)
    (hLeafVa : leafPtr.toNat + 632 ≤ 2 ^ 64)
    (hKeysAll : AllLen 24 keysBs) (hValsAll : AllLen 32 valsBs)
    (hLenEq : valsBs.length = keysBs.length)
    (hNotFull : keysBs.length < BTREE_CAPACITY)
    (hIdxLe : idx ≤ keysBs.length)
    (hKeyBsEq : keyBs = AsmCore.leBytes64 keyCap ++ AsmCore.leBytes64 keyBufPtr ++ AsmCore.leBytes64 kLenBv)
    (hNewValLen : newValBs.length = 32)
    (hCont :
      (ptsToU64 (ab 0 + 24#64) .full mapPtr ∗
       ptsToU64 (ab 0 + 32#64) .full valPtr ∗
       ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ptsToU128 (ab 0 + 96#64) .full (AsmCore.word128OfBytesLE newValBs 0) ∗
       ptsToU128 (ab 0 + 112#64) .full (AsmCore.word128OfBytesLE newValBs 16) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 (mapSize + 1)) ∗
       ptsTo sretPtr .full [0xff#8] ∗ ptsToUninit (sretPtr + 1#64) 31 ∗
       ptsTo valPtr .full newValBs ∗
       ptsTo (leafPtr + 0x168#64) .full (listInsertAt keysBs idx keyBs).flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * (keysBs.length + 1)))
         (24 * (BTREE_CAPACITY - (keysBs.length + 1))) ∗
       ptsTo leafPtr .full (listInsertAt valsBs idx newValBs).flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (0 + 32 * (keysBs.length + 1)))
         (32 * (BTREE_CAPACITY - (keysBs.length + 1))) ∗
       ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 (keysBs.length + 1)) ∗
       F) ⊢ post []) :
    (ptsToU64 (ab 0 + 24#64) .full mapPtr ∗
     ptsToU64 (ab 0 + 32#64) .full valPtr ∗
     ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
     ins24Slot16 (ab 0 + 96#64) s96 ∗
     ins24Slot16 (ab 0 + 112#64) s112 ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 mapSize) ∗
     ptsToUninit sretPtr 32 ∗
     ptsTo valPtr .full newValBs ∗
     ptsTo (leafPtr + 0x168#64) .full keysBs.flatten ∗
     ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * keysBs.length))
       (24 * (BTREE_CAPACITY - keysBs.length)) ∗
     ptsTo leafPtr .full valsBs.flatten ∗
     ptsToUninit (leafPtr + BitVec.ofNat 64 (0 + 32 * keysBs.length))
       (32 * (BTREE_CAPACITY - keysBs.length)) ∗
     ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 keysBs.length) ∗
     F) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 22
        [.int .w64 keyCap, .int .w64 keyBufPtr, .int .w64 leafPtr,
         .int .w64 kLenBv, .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 (BitVec.ofNat 64 keysBs.length)] := by
  have hCap11 : keysBs.length < 11 := hNotFull
  have hKeyBsLen : keyBs.length = 24 := by rw [hKeyBsEq]; simp [AsmCore.leBytes64]
  have hValAddr : leafPtr + (BitVec.ofNat 64 idx <<< 5) = leafPtr + BitVec.ofNat 64 (32 * idx) := by
    rw [bv64_shl5_small idx (by omega)]
  have hKeyAddr : (leafPtr + 0x168#64) + BitVec.ofNat 64 idx * 24#64 =
      (leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx) := by
    rw [bv64_mul24_small idx (by omega)]
  have hLen16 : BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 keysBs.length) + 1#32) =
      BitVec.ofNat 16 (keysBs.length + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : keysBs.length < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : keysBs.length + 1 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : keysBs.length + 1 < 2 ^ 16)]
  have hAb112 : (ab 0 + 96#64) + 16#64 = ab 0 + 112#64 := by rw [BitVec.add_assoc]; rfl
  -- Shared `blk 28` → `blk 17` → `blk 18` tail
  have hBlk28 : ∀ (sv0 sv1 : Option (BitVec 128)),
      (ptsToU64 (ab 0 + 24#64) .full mapPtr ∗
       ptsToU64 (ab 0 + 32#64) .full valPtr ∗
       ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ptsToU128 (ab 0 + 96#64) .full (AsmCore.word128OfBytesLE newValBs 0) ∗
       ptsToU128 (ab 0 + 112#64) .full (AsmCore.word128OfBytesLE newValBs 16) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 mapSize) ∗
       ptsToUninit sretPtr 32 ∗
       ptsTo valPtr .full newValBs ∗
       ptsTo (leafPtr + 0x168#64) .full (listInsertAt keysBs idx keyBs).flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * (keysBs.length + 1)))
         (24 * (BTREE_CAPACITY - (keysBs.length + 1))) ∗
       ptsTo leafPtr .full (valsBs.take idx).flatten ∗
       ins24Slot16 (leafPtr + BitVec.ofNat 64 (32 * idx)) sv0 ∗
       ins24Slot16 ((leafPtr + BitVec.ofNat 64 (32 * idx)) + 16#64) sv1 ∗
       ptsTo (leafPtr + BitVec.ofNat 64 (32 * (idx + 1))) .full (valsBs.drop idx).flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (0 + 32 * (keysBs.length + 1)))
         (32 * (BTREE_CAPACITY - (keysBs.length + 1))) ∗
       ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 keysBs.length) ∗
       F) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 28
        [.int .w64 leafPtr, .int .w64 (BitVec.ofNat 64 keysBs.length),
         .int .w64 (leafPtr + BitVec.ofNat 64 (32 * idx))] := by
    intro sv0 sv1
    have hStep28 :
        (ptsToU128 (leafPtr + BitVec.ofNat 64 (32 * idx)) .full (AsmCore.word128OfBytesLE newValBs 0) ∗
         ptsToU128 ((leafPtr + BitVec.ofNat 64 (32 * idx)) + 16#64) .full
           (AsmCore.word128OfBytesLE newValBs 16) ∗
         ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 (keysBs.length + 1)) ∗
         ptsToU64 (ab 0 + 24#64) .full mapPtr ∗
         ptsToU64 (ab 0 + 32#64) .full valPtr ∗
         ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
         ptsToU128 (ab 0 + 96#64) .full (AsmCore.word128OfBytesLE newValBs 0) ∗
         ptsToU128 (ab 0 + 112#64) .full (AsmCore.word128OfBytesLE newValBs 16) ∗
         ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 mapSize) ∗
         ptsToUninit sretPtr 32 ∗
         ptsTo valPtr .full newValBs ∗
         ptsTo (leafPtr + 0x168#64) .full (listInsertAt keysBs idx keyBs).flatten ∗
         ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * (keysBs.length + 1)))
           (24 * (BTREE_CAPACITY - (keysBs.length + 1))) ∗
         ptsTo leafPtr .full (valsBs.take idx).flatten ∗
         ptsTo (leafPtr + BitVec.ofNat 64 (32 * (idx + 1))) .full (valsBs.drop idx).flatten ∗
         ptsToUninit (leafPtr + BitVec.ofNat 64 (0 + 32 * (keysBs.length + 1)))
           (32 * (BTREE_CAPACITY - (keysBs.length + 1))) ∗
         F) ⊢
        (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 29 [] := by
      have hValSlot :
          (ptsToU128 (leafPtr + BitVec.ofNat 64 (32 * idx)) .full (AsmCore.word128OfBytesLE newValBs 0) ∗
           ptsToU128 ((leafPtr + BitVec.ofNat 64 (32 * idx)) + 16#64) .full
             (AsmCore.word128OfBytesLE newValBs 16)) =
          ptsTo (leafPtr + BitVec.ofNat 64 (32 * idx)) .full newValBs :=
        (ptsTo_32_split_v128_v128 hNewValLen).symm
      have hValsDone := ptsTo_allLen_finish_insert (base := leafPtr) (idx := idx) hValsAll hNewValLen
        (by omega) (by omega)
      refine Entails.trans (by
        sep_perm : _ ⊢
        (ptsTo leafPtr .full (valsBs.take idx).flatten ∗
         (ptsToU128 (leafPtr + BitVec.ofNat 64 (32 * idx)) .full (AsmCore.word128OfBytesLE newValBs 0) ∗
          ptsToU128 ((leafPtr + BitVec.ofNat 64 (32 * idx)) + 16#64) .full
            (AsmCore.word128OfBytesLE newValBs 16)) ∗
         ptsTo (leafPtr + BitVec.ofNat 64 (32 * (idx + 1))) .full (valsBs.drop idx).flatten) ∗
        (ptsToU64 (ab 0 + 24#64) .full mapPtr ∗
         ptsToU64 (ab 0 + 32#64) .full valPtr ∗
         ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
         ptsToU128 (ab 0 + 96#64) .full (AsmCore.word128OfBytesLE newValBs 0) ∗
         ptsToU128 (ab 0 + 112#64) .full (AsmCore.word128OfBytesLE newValBs 16) ∗
         ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 mapSize) ∗
         ptsToUninit sretPtr 32 ∗
         ptsTo valPtr .full newValBs ∗
         ptsTo (leafPtr + 0x168#64) .full (listInsertAt keysBs idx keyBs).flatten ∗
         ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * (keysBs.length + 1)))
           (24 * (BTREE_CAPACITY - (keysBs.length + 1))) ∗
         ptsToUninit (leafPtr + BitVec.ofNat 64 (0 + 32 * (keysBs.length + 1)))
           (32 * (BTREE_CAPACITY - (keysBs.length + 1))) ∗
         ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 (keysBs.length + 1)) ∗
         F)) ?_
      rw [hValSlot, hValsDone]
      refine Entails.trans (by sep_perm)
        (ret_none_reload_wp allocOps strDeallocOps memcmpOps cfg ab post sretPtr mapPtr mapSize _ ?_)
      exact Entails.trans (by sep_perm) hCont
    cases sv0 <;> cases sv1 <;> (
      dsimp only [ins24Slot16]
      rw [← hAb112]
      prog_steps_block
      rw [hAb112, hLen16]
      refine Entails.trans ?_ hStep28
      change (ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 (keysBs.length + 1)) ∗
        ptsToU128 ((leafPtr + BitVec.ofNat 64 (32 * idx)) + 16#64) .full (AsmCore.word128OfBytesLE newValBs 16) ∗
        ptsToU128 (leafPtr + BitVec.ofNat 64 (32 * idx)) .full (AsmCore.word128OfBytesLE newValBs 0) ∗ _) ⊢ _
      sep_perm)
  -- Step `blk 22`
  prog_steps_block
  rw [hValAddr, hKeyAddr]
  by_cases hEnd : keysBs.length ≤ idx
  · -- Append at end (`idx = keysBs.length`): `blk 27` → `blk 28`
    have hIdxEq : idx = keysBs.length := by omega
    have hUleT : (BitVec.ofNat 64 keysBs.length).ule (BitVec.ofNat 64 idx) = true := by
      simp [BitVec.ule, hIdxEq]
    rw [hUleT]
    simp only [↓reduceIte]
    have hKPrep := ptsTo_allLen_prepare_append (base := leafPtr + 0x168#64) (stride := 24)
      (cap := BTREE_CAPACITY) (len := keysBs.length) (xs := keysBs) (by omega) (by decide)
    have hKOff1 : (leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * keysBs.length) =
        leafPtr + BitVec.ofNat 64 (360 + 24 * keysBs.length) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : 24 * keysBs.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 360 + 24 * keysBs.length < 2 ^ 64)]
    have hKOff2 : (leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * (keysBs.length + 1)) =
        leafPtr + BitVec.ofNat 64 (360 + 24 * (keysBs.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : 24 * (keysBs.length + 1) < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 360 + 24 * (keysBs.length + 1) < 2 ^ 64)]
    have hVPrep := ptsTo_allLen_prepare_append (base := leafPtr) (stride := 32)
      (cap := BTREE_CAPACITY) (len := keysBs.length) (xs := valsBs) (by omega) (by decide)
    have hVOff1 : leafPtr + BitVec.ofNat 64 (0 + 32 * keysBs.length) =
        leafPtr + BitVec.ofNat 64 (32 * keysBs.length) := by simp
    have hVOff2 : leafPtr + BitVec.ofNat 64 (0 + 32 * (keysBs.length + 1)) =
        leafPtr + BitVec.ofNat 64 (32 * (keysBs.length + 1)) := by simp
    refine Entails.trans (by
      rw [← hKOff1, hVOff1, ← hAb112]
      sep_perm : _ ⊢
      (ptsTo (leafPtr + 0x168#64) .full keysBs.flatten ∗
       ptsToUninit ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * keysBs.length))
         (24 * (BTREE_CAPACITY - keysBs.length))) ∗
      (ptsTo leafPtr .full valsBs.flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (32 * keysBs.length))
         (32 * (BTREE_CAPACITY - keysBs.length))) ∗
      ins24Slot16 (ab 0 + 96#64) s96 ∗ ins24Slot16 ((ab 0 + 96#64) + 16#64) s112 ∗
      ptsToU64 (ab 0 + 24#64) .full mapPtr ∗
      ptsToU64 (ab 0 + 32#64) .full valPtr ∗
      ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
      ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 mapSize) ∗
      ptsToUninit sretPtr 32 ∗
      ptsTo valPtr .full newValBs ∗
      ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 keysBs.length) ∗
      F) ?_
    rw [hKPrep, hKOff2, hVPrep, ← hVOff2,
      ptsToUninit_24_split_8_8_8 ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * keysBs.length)),
      ptsTo_32_split_v128_v128 hNewValLen]
    refine Entails.trans (by sep_perm : _ ⊢
      (ins24Slot16 (ab 0 + 96#64) s96 ∗ ins24Slot16 ((ab 0 + 96#64) + 16#64) s112) ∗
      (ptsToU64 (ab 0 + 24#64) .full mapPtr ∗
       ptsToU64 (ab 0 + 32#64) .full valPtr ∗
       ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 mapSize) ∗
       ptsToUninit sretPtr 32 ∗
       ptsToU128 valPtr .full (AsmCore.word128OfBytesLE newValBs 0) ∗
       ptsToU128 (valPtr + 16#64) .full (AsmCore.word128OfBytesLE newValBs 16) ∗
       ptsTo (leafPtr + 0x168#64) .full keysBs.flatten ∗
       ptsToUninit ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * keysBs.length)) 8 ∗
       ptsToUninit (((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * keysBs.length)) + 8#64) 8 ∗
       ptsToUninit (((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * keysBs.length)) + 16#64) 8 ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * (keysBs.length + 1)))
         (24 * (BTREE_CAPACITY - (keysBs.length + 1))) ∗
       ptsTo leafPtr .full valsBs.flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (32 * keysBs.length)) 32 ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (0 + 32 * (keysBs.length + 1)))
         (32 * (BTREE_CAPACITY - (keysBs.length + 1))) ∗
       ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 keysBs.length) ∗
       F)) ?_
    refine ins24_wpBlk_bupd_load_left allocOps strDeallocOps memcmpOps plCanon cfg ab post 27 _ _ _ _
      (by decide)
      (Entails.trans (sepConj_mono (ins24Slot16_to_uninit _ s96) (ins24Slot16_to_uninit _ s112))
        (bupd_sepConj _ _)) ?_
    have hKIdxEq : (leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * keysBs.length) =
        (leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx) := by rw [hIdxEq]
    rw [hKIdxEq]
    prog_steps_block
    rw [hAb112]
    have hKeyNew :
        (ptsToU64 ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) .full keyCap ∗
         ptsToU64 (((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) + 8#64) .full keyBufPtr ∗
         ptsToU64 (((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) + 16#64) .full kLenBv) =
        ptsTo ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) .full keyBs := by
      rw [hKeyBsEq]
      exact ptsTo_24_join_u64_u64_u64 _ keyCap keyBufPtr kLenBv
    have hKeysDone := ptsTo_allLen_finish_append (base := leafPtr + 0x168#64) hKeysAll hKeyBsLen (by omega)
    have hValRe :
        (ptsToU128 valPtr .full (AsmCore.word128OfBytesLE newValBs 0) ∗
         ptsToU128 (valPtr + 16#64) .full (AsmCore.word128OfBytesLE newValBs 16)) =
        ptsTo valPtr .full newValBs := (ptsTo_32_split_v128_v128 hNewValLen).symm
    have hVTake : valsBs.take idx = valsBs := List.take_of_length_le (by omega)
    have hVDrop : valsBs.drop idx = [] := List.drop_eq_nil_of_le (by omega)
    have hVIdxEq : leafPtr + BitVec.ofNat 64 (32 * keysBs.length) =
        leafPtr + BitVec.ofNat 64 (32 * idx) := by rw [hIdxEq]
    change (ptsToU128 (ab 0 + 112#64) .full (AsmCore.word128OfBytesLE newValBs 16) ∗
      ptsToU128 (ab 0 + 96#64) .full (AsmCore.word128OfBytesLE newValBs 0) ∗
      ptsToU64 (((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) + 16#64) .full kLenBv ∗
      ptsToU64 (((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) + 8#64) .full keyBufPtr ∗
      ptsToU64 ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) .full keyCap ∗ _) ⊢ _
    refine Entails.trans (by
      rw [← hValRe, hVIdxEq]
      sep_perm : _ ⊢
      (ptsTo (leafPtr + 0x168#64) .full keysBs.flatten ∗
       (ptsToU64 ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) .full keyCap ∗
        ptsToU64 (((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) + 8#64) .full keyBufPtr ∗
        ptsToU64 (((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) + 16#64) .full kLenBv)) ∗
      (ptsToU64 (ab 0 + 24#64) .full mapPtr ∗
       ptsToU64 (ab 0 + 32#64) .full valPtr ∗
       ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ptsToU128 (ab 0 + 96#64) .full (AsmCore.word128OfBytesLE newValBs 0) ∗
       ptsToU128 (ab 0 + 112#64) .full (AsmCore.word128OfBytesLE newValBs 16) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 mapSize) ∗
       ptsToUninit sretPtr 32 ∗
       ptsTo valPtr .full newValBs ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * (keysBs.length + 1)))
         (24 * (BTREE_CAPACITY - (keysBs.length + 1))) ∗
       ptsTo leafPtr .full valsBs.flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (32 * idx)) 32 ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (0 + 32 * (keysBs.length + 1)))
         (32 * (BTREE_CAPACITY - (keysBs.length + 1))) ∗
       ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 keysBs.length) ∗
       F)) ?_
    rw [hKeyNew, ← hKIdxEq, hKeysDone,
      show listInsertAt keysBs keysBs.length keyBs = listInsertAt keysBs idx keyBs by rw [hIdxEq],
      ptsToUninit_32_split_16_16 (leafPtr + BitVec.ofNat 64 (32 * idx))]
    refine Entails.trans ?_ (hBlk28 none none)
    rw [hVTake, hVDrop, List.flatten_nil, ptsTo_nil]
    dsimp only [ins24Slot16]
    sep_perm
  · -- Shift right (`idx < keysBs.length`): `blk 23` (2 `memmove`s) → `blk 28`
    have hIdxLt : idx < keysBs.length := by omega
    have hUleF : (BitVec.ofNat 64 keysBs.length).ule (BitVec.ofNat 64 idx) = false := by
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : keysBs.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]; omega
    rw [hUleF]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hSubRem : BitVec.ofNat 64 keysBs.length - BitVec.ofNat 64 idx =
        BitVec.ofNat 64 (keysBs.length - idx) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : keysBs.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : keysBs.length - idx < 2 ^ 64)]; omega
    have hKOff1 : (leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * keysBs.length) =
        leafPtr + BitVec.ofNat 64 (360 + 24 * keysBs.length) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : 24 * keysBs.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 360 + 24 * keysBs.length < 2 ^ 64)]
    have hKOff2 : (leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * (keysBs.length + 1)) =
        leafPtr + BitVec.ofNat 64 (360 + 24 * (keysBs.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : 24 * (keysBs.length + 1) < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 360 + 24 * (keysBs.length + 1) < 2 ^ 64)]
    have hVOff1 : leafPtr + BitVec.ofNat 64 (0 + 32 * keysBs.length) =
        leafPtr + BitVec.ofNat 64 (32 * keysBs.length) := by simp
    have hVOff2 : leafPtr + BitVec.ofNat 64 (0 + 32 * (keysBs.length + 1)) =
        leafPtr + BitVec.ofNat 64 (32 * (keysBs.length + 1)) := by simp
    have hKPrep := ptsTo_allLen_prepare_shiftRight (base := leafPtr + 0x168#64) (cap := BTREE_CAPACITY)
      hKeysAll rfl hIdxLt hNotFull (by decide)
    have hVPrep := ptsTo_allLen_prepare_shiftRight (base := leafPtr) (cap := BTREE_CAPACITY)
      hValsAll hLenEq hIdxLt hNotFull (by decide)
    -- Convert `s96, s112` to uninit and split key/val regions before `blk 23`
    refine Entails.trans (by
      rw [← hKOff1, hVOff1, ← hAb112]
      sep_perm : _ ⊢
      (ptsTo (leafPtr + 0x168#64) .full keysBs.flatten ∗
       ptsToUninit ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * keysBs.length))
         (24 * (BTREE_CAPACITY - keysBs.length))) ∗
      (ptsTo leafPtr .full valsBs.flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (32 * keysBs.length))
         (32 * (BTREE_CAPACITY - keysBs.length))) ∗
      ins24Slot16 (ab 0 + 96#64) s96 ∗ ins24Slot16 ((ab 0 + 96#64) + 16#64) s112 ∗
      ptsToU64 (ab 0 + 24#64) .full mapPtr ∗
      ptsToU64 (ab 0 + 32#64) .full valPtr ∗
      ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
      ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 mapSize) ∗
      ptsToUninit sretPtr 32 ∗
      ptsTo valPtr .full newValBs ∗
      ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 keysBs.length) ∗
      F) ?_
    rw [hKPrep, hVPrep, hKOff2, ← hVOff2]
    refine Entails.trans (by sep_perm : _ ⊢
      (ins24Slot16 (ab 0 + 96#64) s96 ∗ ins24Slot16 ((ab 0 + 96#64) + 16#64) s112) ∗
      (ptsTo (leafPtr + 0x168#64) .full (keysBs.take idx).flatten ∗
       ptsTo ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) .full (keysBs.drop idx).flatten ∗
       ptsToUninit ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * keysBs.length)) 24 ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * (keysBs.length + 1)))
         (24 * (BTREE_CAPACITY - (keysBs.length + 1))) ∗
       ptsTo leafPtr .full (valsBs.take idx).flatten ∗
       ptsTo (leafPtr + BitVec.ofNat 64 (32 * idx)) .full (valsBs.drop idx).flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (32 * keysBs.length)) 32 ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (0 + 32 * (keysBs.length + 1)))
         (32 * (BTREE_CAPACITY - (keysBs.length + 1))) ∗
       ptsToU64 (ab 0 + 24#64) .full mapPtr ∗
       ptsToU64 (ab 0 + 32#64) .full valPtr ∗
       ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 mapSize) ∗
       ptsToUninit sretPtr 32 ∗
       ptsTo valPtr .full newValBs ∗
       ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 keysBs.length) ∗
       F)) ?_
    refine ins24_wpBlk_bupd_left allocOps strDeallocOps memcmpOps plCanon cfg ab post 23 _ _ _ _
      (by decide)
      (Entails.trans (sepConj_mono (ins24Slot16_to_uninit _ s96) (ins24Slot16_to_uninit _ s112))
        (bupd_sepConj _ _)) ?_
    rw [hSubRem]
    prog_steps_block
    -- 1st `memmove`: shift keys `[idx .. keysBs.length)` right by 24 bytes
    have hKDst : (leafPtr + 0x168#64) + (BitVec.ofNat 64 idx + 1#64) * 24#64 =
        ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) + BitVec.ofNat 64 24 := by
      rw [← BitVec.ofNat_add, bv64_mul24_small (idx + 1) (by omega),
        BitVec.add_assoc (leafPtr + 0x168#64), ← BitVec.ofNat_add,
        show 24 * idx + 24 = 24 * (idx + 1) by omega]
    have hKLen24 : (keysBs.drop idx).flatten.length = 24 * (keysBs.length - idx) := by
      rw [allLen_flatten_length (allLen_drop hKeysAll idx), List.length_drop]
    have hKBytes : (BitVec.ofNat 64 (keysBs.length - idx) +
        (BitVec.ofNat 64 (keysBs.length - idx) <<< 1)) <<< 3 =
        BitVec.ofNat 64 (keysBs.drop idx).flatten.length := by
      rw [hKLen24]; exact bv64_mul24_shl_small (keysBs.length - idx) (by omega)
    have hKUninitAddr : ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) +
        BitVec.ofNat 64 (keysBs.drop idx).flatten.length =
        (leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * keysBs.length) := by
      rw [hKLen24, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 24 * idx + 24 * (keysBs.length - idx) = 24 * keysBs.length by omega]
    have hKBase : ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) + BitVec.ofNat 64 24 =
        (leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * (idx + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * idx + 24 = 24 * (idx + 1) by omega]
    rw [← hKUninitAddr]
    refine Entails.trans (by sep_perm)
      (ins24_call_memmove allocOps strDeallocOps memcmpOps plCanon cfg ab
        ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx))
        (keysBs.drop idx).flatten 24 _ _ _ _ _
        (by simp [envGetList, hKDst, hKBytes])
        (by rw [hKLen24]; omega)
        (by rw [hKLen24]; simp [BitVec.toNat_add]; omega) ?_)
    intro kStale hkStaleLen
    rw [hKBase, ptsTo_24_split_u64_u64_u64 hkStaleLen, ptsTo_32_split_v128_v128 hNewValLen]
    prog_steps_block
    -- 2nd `memmove`: shift vals `[idx .. keysBs.length)` right by 32 bytes
    have hVDst : leafPtr + ((BitVec.ofNat 64 idx + 1#64) <<< 5) =
        (leafPtr + BitVec.ofNat 64 (32 * idx)) + BitVec.ofNat 64 32 := by
      rw [← BitVec.ofNat_add, bv64_shl5_small (idx + 1) (by omega),
        BitVec.add_assoc leafPtr, ← BitVec.ofNat_add, show 32 * idx + 32 = 32 * (idx + 1) by omega]
    have hVLen32 : (valsBs.drop idx).flatten.length = 32 * (keysBs.length - idx) := by
      rw [allLen_flatten_length (allLen_drop hValsAll idx), List.length_drop, hLenEq]
    have hVBytes : BitVec.ofNat 64 (keysBs.length - idx) <<< 5 =
        BitVec.ofNat 64 (valsBs.drop idx).flatten.length := by
      rw [hVLen32]; exact bv64_shl5_small (keysBs.length - idx) (by omega)
    have hVUninitAddr : (leafPtr + BitVec.ofNat 64 (32 * idx)) +
        BitVec.ofNat 64 (valsBs.drop idx).flatten.length =
        leafPtr + BitVec.ofNat 64 (32 * keysBs.length) := by
      rw [hVLen32, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 32 * idx + 32 * (keysBs.length - idx) = 32 * keysBs.length by omega]
    have hVBase : (leafPtr + BitVec.ofNat 64 (32 * idx)) + BitVec.ofNat 64 32 =
        leafPtr + BitVec.ofNat 64 (32 * (idx + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * idx + 32 = 32 * (idx + 1) by omega]
    rw [← hVUninitAddr]
    refine Entails.trans (by sep_perm)
      (ins24_call_memmove allocOps strDeallocOps memcmpOps plCanon cfg ab
        (leafPtr + BitVec.ofNat 64 (32 * idx))
        (valsBs.drop idx).flatten 32 _ _ _ _ _
        (by
          simp only [envGetList, List.map, envGet, List.getD, List.cons.injEq, and_true]
          exact ⟨congrArg (Val.int .w64) hVDst, rfl, congrArg (Val.int .w64) hVBytes⟩)
        (by rw [hVLen32]; omega)
        (by rw [hVLen32]; simp [BitVec.toNat_add]; omega) ?_)
    intro vStale hvStaleLen
    simp only [wpOps, wpTerm, envGetList]
    rw [hVBase, hAb112]
    have hKeyNew :
        (ptsToU64 ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) .full keyCap ∗
         ptsToU64 (((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) + 8#64) .full keyBufPtr ∗
         ptsToU64 (((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) + 16#64) .full kLenBv) =
        ptsTo ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) .full keyBs := by
      rw [hKeyBsEq]
      exact ptsTo_24_join_u64_u64_u64 _ keyCap keyBufPtr kLenBv
    have hKeysDone := ptsTo_allLen_finish_insert (base := leafPtr + 0x168#64) (idx := idx) hKeysAll hKeyBsLen hIdxLe (by omega)
    have hValRe :
        (ptsToU128 valPtr .full (AsmCore.word128OfBytesLE newValBs 0) ∗
         ptsToU128 (valPtr + 16#64) .full (AsmCore.word128OfBytesLE newValBs 16)) =
        ptsTo valPtr .full newValBs := (ptsTo_32_split_v128_v128 hNewValLen).symm
    change (ptsTo (leafPtr + BitVec.ofNat 64 (32 * idx)) .full vStale ∗
      ptsTo (leafPtr + BitVec.ofNat 64 (32 * (idx + 1))) .full (valsBs.drop idx).flatten ∗
      ptsToU128 (ab 0 + 112#64) .full (AsmCore.word128OfBytesLE newValBs 16) ∗
      ptsToU128 (ab 0 + 96#64) .full (AsmCore.word128OfBytesLE newValBs 0) ∗
      ptsToU64 (((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) + 16#64) .full kLenBv ∗
      ptsToU64 (((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) + 8#64) .full keyBufPtr ∗
      ptsToU64 ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) .full keyCap ∗ _) ⊢ _
    rw [ptsTo_32_split_v128_v128 hvStaleLen]
    refine Entails.trans (by
      rw [← hValRe]
      sep_perm : _ ⊢
      (ptsTo (leafPtr + 0x168#64) .full (keysBs.take idx).flatten ∗
       (ptsToU64 ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) .full keyCap ∗
        ptsToU64 (((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) + 8#64) .full keyBufPtr ∗
        ptsToU64 (((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) + 16#64) .full kLenBv) ∗
       ptsTo ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * (idx + 1))) .full (keysBs.drop idx).flatten) ∗
      (ptsToU64 (ab 0 + 24#64) .full mapPtr ∗
       ptsToU64 (ab 0 + 32#64) .full valPtr ∗
       ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ptsToU128 (ab 0 + 96#64) .full (AsmCore.word128OfBytesLE newValBs 0) ∗
       ptsToU128 (ab 0 + 112#64) .full (AsmCore.word128OfBytesLE newValBs 16) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 mapSize) ∗
       ptsToUninit sretPtr 32 ∗
       ptsTo valPtr .full newValBs ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * (keysBs.length + 1)))
         (24 * (BTREE_CAPACITY - (keysBs.length + 1))) ∗
       ptsTo leafPtr .full (valsBs.take idx).flatten ∗
       ptsToU128 (leafPtr + BitVec.ofNat 64 (32 * idx)) .full (AsmCore.word128OfBytesLE vStale 0) ∗
       ptsToU128 ((leafPtr + BitVec.ofNat 64 (32 * idx)) + 16#64) .full (AsmCore.word128OfBytesLE vStale 16) ∗
       ptsTo (leafPtr + BitVec.ofNat 64 (32 * (idx + 1))) .full (valsBs.drop idx).flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (0 + 32 * (keysBs.length + 1)))
         (32 * (BTREE_CAPACITY - (keysBs.length + 1))) ∗
       ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 keysBs.length) ∗
       F)) ?_
    rw [hKeyNew, ← sepConj_assoc, hKeysDone]
    refine Entails.trans ?_
      (hBlk28 (some (AsmCore.word128OfBytesLE vStale 0)) (some (AsmCore.word128OfBytesLE vStale 16)))
    dsimp only [ins24Slot16]
    sep_perm

/-! ## 3. Full-Leaf Split Parameters (`blk 25`–`blk 34` → `blk 35`) -/

/-- Compute `(goRight, splitIdx, insIdx) = btreeSplitParams11 idx` across `blk 25`–`blk 34` → `blk 35`. -/
theorem leaf_split_params_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (keyCap keyBufPtr leafPtr kLenBv : BitVec 64) (idx : Nat) (F : SepProp)
    (hIdx : idx ≤ 11)
    (hCont :
      let p := btreeSplitParams11 idx
      F ⊢ (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 35
        [.int .w64 keyCap, .int .w64 keyBufPtr, .int .w64 (ab 0 + 256#64),
         .int .w64 leafPtr, .int .w64 (BitVec.ofNat 64 p.2.1),
         .int .w64 kLenBv, .int .w64 (BitVec.ofNat 64 p.2.2),
         .int .w64 (if p.1 then 1#64 else 0#64)]) :
    F ⊢ (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 25
        [.int .w64 keyCap, .int .w64 keyBufPtr, .int .w64 (ab 0 + 256#64),
         .int .w64 leafPtr, .int .w64 kLenBv, .int .w64 (BitVec.ofNat 64 idx)] := by
  dsimp only at hCont
  prog_steps_block
  by_cases hLt5 : idx < 5
  · have hGe5F : (5#64 : BitVec 64).ule (BitVec.ofNat 64 idx) = false := by
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]; omega
    rw [hGe5F]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    have hp : btreeSplitParams11 idx = (false, 4, idx) := by simp [btreeSplitParams11, hLt5]
    rw [hp] at hCont
    exact hCont
  · have hGe5T : (5#64 : BitVec 64).ule (BitVec.ofNat 64 idx) = true := by
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]; omega
    rw [hGe5T]; simp only [↓reduceIte]
    prog_steps_block
    by_cases hEq5 : idx = 5
    · subst hEq5
      simp only [BEq.rfl, ↓reduceIte]
      prog_steps_block
      have hp : btreeSplitParams11 5 = (false, 5, 5) := by decide
      rw [hp] at hCont
      exact hCont
    · have hNe5 : (BitVec.ofNat 64 idx == 5#64) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h; have h1 := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)] at h1; omega
      rw [hNe5]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      by_cases hEq6 : idx = 6
      · subst hEq6
        have hNe6F : (6#64 != 6#64) = false := by decide
        rw [hNe6F]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        have hp : btreeSplitParams11 6 = (true, 5, 0) := by decide
        rw [hp] at hCont
        exact hCont
      · have hNe6T : (BitVec.ofNat 64 idx != 6#64) = true := by
          simp only [bne_iff_ne]
          intro h; have h1 := congrArg BitVec.toNat h
          simp [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)] at h1; omega
        rw [hNe6T]; simp only [↓reduceIte]
        prog_steps_block
        have hSub7 : BitVec.ofNat 64 idx - 7#64 = BitVec.ofNat 64 (idx - 7) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : idx - 7 < 2 ^ 64)]; omega
        rw [hSub7]
        have hp : btreeSplitParams11 idx = (true, 6, idx - 7) := by
          simp [btreeSplitParams11, hLt5, hEq5, hEq6]
        rw [hp] at hCont
        exact hCont

end

end VerifiedLibraries.RustStd.BTreeMap
