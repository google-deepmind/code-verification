/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.RehashPure16

/-!
# Pure In-Place Rehash Invariant & Helpers (`RehashInPlacePure16`)

Supports Path A (`rehash_in_place`, Blocks `4..6, 26..45`) of `RawTable::reserve_rehash`:
1. `tableBucketsOwn_stripDeleted` and `tableBucketsOwn_focus2` (simultaneous focus on `i ≠ j`).
2. `convertSpecialCtrlByte`, `rawGroupLaneByte16`, `mirrorCtrlBytes16_set_raw`, and
   `convertSpecial16_mirror_eq`.
3. `is_in_same_group16`, `RehashInPlaceInv16`, `rehashInPlace_probe_exists`, and the 6
   transition/finish lemmas (`init`, `skip`, `same_group`, `move_empty`, `swap_deleted`, `finish`).
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.X86

open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open CaseStudies.Hashbrown.Pure
open scoped X86.SepNotation

/-! ## 1. Two-Slot Focus & `.deleted`/`.empty` Slot Equivalence -/

@[expose] def stripDeletedSlot : Pure.BucketEntry → Pure.BucketEntry
  | .full k v => .full k v
  | .empty => .empty
  | .deleted => .empty

theorem tableBucketsOwn_stripDeleted (ctrl : BitVec 64) (entries : List Pure.BucketEntry) :
    TableBucketsOwn ctrl entries ⊢ TableBucketsOwn ctrl (entries.map stripDeletedSlot) := by
  unfold TableBucketsOwn
  rw [List.length_map]
  suffices h : ∀ n ≤ entries.length,
      TableBucketsPrefixOwn ctrl entries n ⊢
      TableBucketsPrefixOwn ctrl (entries.map stripDeletedSlot) n from h entries.length (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro _; exact X86.Entails.rfl
  | succ n' ih =>
    intro hn
    simp only [TableBucketsPrefixOwn]
    apply X86.sepConj_mono (ih (by omega))
    rw [List.getElem?_eq_getElem (by omega : n' < entries.length),
      List.getElem?_eq_getElem (by rw [List.length_map]; omega : n' < (entries.map stripDeletedSlot).length),
      List.getElem_map, Option.getD_some, Option.getD_some]
    cases entries[n']'(by omega) <;> exact X86.Entails.rfl

/-- Simultaneously focus two distinct bucket slots `i ≠ j` inside `TableBucketsOwn ctrl slots`. -/
theorem tableBucketsOwn_focus2 (ctrl : BitVec 64) (slots : List Pure.BucketEntry)
    {i j : Nat} (hi : i < slots.length) (hj : j < slots.length) (hne : i ≠ j) :
    TableBucketsOwn ctrl slots ⊢
      BucketSlotOwn (bucketSlotAddr ctrl i) slots[i] ∗
      BucketSlotOwn (bucketSlotAddr ctrl j) slots[j] ∗
      (∀ₛ ei ej : Pure.BucketEntry,
        BucketSlotOwn (bucketSlotAddr ctrl i) ei -∗
        BucketSlotOwn (bucketSlotAddr ctrl j) ej -∗
        TableBucketsOwn ctrl ((slots.set i ei).set j ej)) := by
  unfold TableBucketsOwn
  have hAux : ∀ n, i < n → j < n → n ≤ slots.length →
      TableBucketsPrefixOwn ctrl slots n ⊢
        BucketSlotOwn (bucketSlotAddr ctrl i) (slots[i]'hi) ∗
        BucketSlotOwn (bucketSlotAddr ctrl j) (slots[j]'hj) ∗
        (∀ₛ ei ej : Pure.BucketEntry,
          BucketSlotOwn (bucketSlotAddr ctrl i) ei -∗
          BucketSlotOwn (bucketSlotAddr ctrl j) ej -∗
          TableBucketsPrefixOwn ctrl ((slots.set i ei).set j ej) n) := by
    intro n
    induction n with
    | zero => intro hi0; omega
    | succ n' ih =>
      intro hin hjn hle
      simp only [TableBucketsPrefixOwn]
      by_cases hni : n' = i
      · subst hni
        have hjlt : j < n' := by omega
        have hFocJ := tableBucketsPrefixOwn_focus ctrl slots n' j hjlt (by omega)
        refine X86.Entails.trans (X86.sepConj_mono hFocJ X86.Entails.rfl) ?_
        rw [List.getElem?_eq_getElem hi, Option.getD_some]
        refine X86.Entails.trans (by sep_perm :
          (BucketSlotOwn (bucketSlotAddr ctrl j) (slots[j]'hj) ∗
            (∀ₛ ej, BucketSlotOwn (bucketSlotAddr ctrl j) ej -∗
              TableBucketsPrefixOwn ctrl (slots.set j ej) n')) ∗
          BucketSlotOwn (bucketSlotAddr ctrl n') (slots[n']'hi) ⊢
          BucketSlotOwn (bucketSlotAddr ctrl n') (slots[n']'hi) ∗
          BucketSlotOwn (bucketSlotAddr ctrl j) (slots[j]'hj) ∗
          (∀ₛ ej, BucketSlotOwn (bucketSlotAddr ctrl j) ej -∗
            TableBucketsPrefixOwn ctrl (slots.set j ej) n')) ?_
        refine X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl ?_)
        apply X86.sepForall_intro; intro ei
        apply X86.sepForall_intro; intro ej
        apply X86.sepImp_intro; apply X86.sepImp_intro
        have hTailEq : ∀ (k : Nat), k ≤ n' →
            TableBucketsPrefixOwn ctrl (slots.set j ej) k ⊢
            TableBucketsPrefixOwn ctrl ((slots.set n' ei).set j ej) k := by
          intro k
          induction k with
          | zero => intro _; exact X86.Entails.rfl
          | succ k' ihk =>
            intro hk
            simp only [TableBucketsPrefixOwn]
            apply X86.sepConj_mono (ihk (by omega))
            have hGet : ((slots.set n' ei).set j ej)[k']? = (slots.set j ej)[k']? := by
              by_cases hkj : k' = j
              · subst hkj
                rw [List.getElem?_set_self (by simp; omega), List.getElem?_set_self hj]
              · rw [List.getElem?_set_ne (Ne.symm hkj), List.getElem?_set_ne (by omega),
                  List.getElem?_set_ne (Ne.symm hkj)]
            rw [hGet]; exact X86.Entails.rfl
        have hAtN : ((slots.set n' ei).set j ej)[n']? = some ei := by
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_self hi]
        rw [hAtN, Option.getD_some]
        refine X86.Entails.trans (by sep_perm :
          ((∀ₛ e', BucketSlotOwn (bucketSlotAddr ctrl j) e' -∗
              TableBucketsPrefixOwn ctrl (slots.set j e') n') ∗
            BucketSlotOwn (bucketSlotAddr ctrl n') ei) ∗
          BucketSlotOwn (bucketSlotAddr ctrl j) ej ⊢
          ((∀ₛ e', BucketSlotOwn (bucketSlotAddr ctrl j) e' -∗
              TableBucketsPrefixOwn ctrl (slots.set j e') n') ∗
            BucketSlotOwn (bucketSlotAddr ctrl j) ej) ∗
          BucketSlotOwn (bucketSlotAddr ctrl n') ei) ?_
        refine X86.sepConj_mono ?_ X86.Entails.rfl
        refine X86.Entails.trans (X86.sepConj_mono (X86.sepForall_elim _ ej) X86.Entails.rfl) ?_
        exact X86.Entails.trans (X86.sepImp_mp _ _) (hTailEq n' (Nat.le_refl _))
      · by_cases hnj : n' = j
        · subst hnj
          have hilt : i < n' := by omega
          have hFocI := tableBucketsPrefixOwn_focus ctrl slots n' i hilt (by omega)
          refine X86.Entails.trans (X86.sepConj_mono hFocI X86.Entails.rfl) ?_
          rw [List.getElem?_eq_getElem hj, Option.getD_some]
          refine X86.Entails.trans (by sep_perm :
            (BucketSlotOwn (bucketSlotAddr ctrl i) (slots[i]'hi) ∗
              (∀ₛ ei, BucketSlotOwn (bucketSlotAddr ctrl i) ei -∗
                TableBucketsPrefixOwn ctrl (slots.set i ei) n')) ∗
            BucketSlotOwn (bucketSlotAddr ctrl n') (slots[n']'hj) ⊢
            BucketSlotOwn (bucketSlotAddr ctrl i) (slots[i]'hi) ∗
            BucketSlotOwn (bucketSlotAddr ctrl n') (slots[n']'hj) ∗
            (∀ₛ ei, BucketSlotOwn (bucketSlotAddr ctrl i) ei -∗
              TableBucketsPrefixOwn ctrl (slots.set i ei) n')) ?_
          refine X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl ?_)
          apply X86.sepForall_intro; intro ei
          apply X86.sepForall_intro; intro ej
          apply X86.sepImp_intro; apply X86.sepImp_intro
          have hTailEq : ∀ (k : Nat), k ≤ n' →
              TableBucketsPrefixOwn ctrl (slots.set i ei) k ⊢
              TableBucketsPrefixOwn ctrl ((slots.set i ei).set n' ej) k := by
            intro k
            induction k with
            | zero => intro _; exact X86.Entails.rfl
            | succ k' ihk =>
              intro hk
              simp only [TableBucketsPrefixOwn]
              apply X86.sepConj_mono (ihk (by omega))
              rw [List.getElem?_set_ne (by omega : n' ≠ k')]
              exact X86.Entails.rfl
          have hAtN : ((slots.set i ei).set n' ej)[n']? = some ej := by
            rw [List.getElem?_set_self (by simp; omega)]
          rw [hAtN, Option.getD_some]
          refine X86.sepConj_mono ?_ X86.Entails.rfl
          refine X86.Entails.trans (X86.sepConj_mono (X86.sepForall_elim _ ei) X86.Entails.rfl) ?_
          exact X86.Entails.trans (X86.sepImp_mp _ _) (hTailEq n' (Nat.le_refl _))
        · have hRec := ih (by omega) (by omega) (by omega)
          refine X86.Entails.trans (X86.sepConj_mono hRec X86.Entails.rfl) ?_
          refine X86.Entails.trans (by sep_perm :
            (BucketSlotOwn (bucketSlotAddr ctrl i) (slots[i]'hi) ∗
              BucketSlotOwn (bucketSlotAddr ctrl j) (slots[j]'hj) ∗
              (∀ₛ ei ej, BucketSlotOwn (bucketSlotAddr ctrl i) ei -∗
                BucketSlotOwn (bucketSlotAddr ctrl j) ej -∗
                TableBucketsPrefixOwn ctrl ((slots.set i ei).set j ej) n')) ∗
            BucketSlotOwn (bucketSlotAddr ctrl n') (slots[n']?.getD .empty) ⊢
            BucketSlotOwn (bucketSlotAddr ctrl i) (slots[i]'hi) ∗
            BucketSlotOwn (bucketSlotAddr ctrl j) (slots[j]'hj) ∗
            ((∀ₛ ei ej, BucketSlotOwn (bucketSlotAddr ctrl i) ei -∗
                BucketSlotOwn (bucketSlotAddr ctrl j) ej -∗
                TableBucketsPrefixOwn ctrl ((slots.set i ei).set j ej) n') ∗
              BucketSlotOwn (bucketSlotAddr ctrl n') (slots[n']?.getD .empty))) ?_
          refine X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl ?_)
          apply X86.sepForall_intro; intro ei
          apply X86.sepForall_intro; intro ej
          apply X86.sepImp_intro; apply X86.sepImp_intro
          have hAtN : ((slots.set i ei).set j ej)[n']? = slots[n']? := by
            rw [List.getElem?_set_ne (Ne.symm hnj), List.getElem?_set_ne (Ne.symm hni)]
          rw [hAtN]
          refine X86.Entails.trans (by sep_perm :
            (((∀ₛ ei' ej', BucketSlotOwn (bucketSlotAddr ctrl i) ei' -∗
                  BucketSlotOwn (bucketSlotAddr ctrl j) ej' -∗
                  TableBucketsPrefixOwn ctrl ((slots.set i ei').set j ej') n') ∗
                BucketSlotOwn (bucketSlotAddr ctrl n') (slots[n']?.getD .empty)) ∗
              BucketSlotOwn (bucketSlotAddr ctrl i) ei) ∗
            BucketSlotOwn (bucketSlotAddr ctrl j) ej ⊢
            (((∀ₛ ei' ej', BucketSlotOwn (bucketSlotAddr ctrl i) ei' -∗
                  BucketSlotOwn (bucketSlotAddr ctrl j) ej' -∗
                  TableBucketsPrefixOwn ctrl ((slots.set i ei').set j ej') n') ∗
                BucketSlotOwn (bucketSlotAddr ctrl i) ei) ∗
              BucketSlotOwn (bucketSlotAddr ctrl j) ej) ∗
            BucketSlotOwn (bucketSlotAddr ctrl n') (slots[n']?.getD .empty)) ?_
          refine X86.sepConj_mono ?_ X86.Entails.rfl
          refine X86.Entails.trans (X86.sepConj_mono (X86.sepConj_mono (X86.sepForall_elim _ ei) X86.Entails.rfl) X86.Entails.rfl) ?_
          refine X86.Entails.trans (X86.sepConj_mono (X86.sepConj_mono (X86.sepForall_elim _ ej) X86.Entails.rfl) X86.Entails.rfl) ?_
          refine X86.Entails.trans (X86.sepConj_mono (X86.sepImp_mp _ _) X86.Entails.rfl) ?_
          exact X86.sepImp_mp _ _
  have h := hAux slots.length hi hj (Nat.le_refl _)
  simpa only [List.length_set] using h

/-! ## 2. `convertSpecialCtrlByte`, Raw Mirror Control Bytes, & Disjoint `memmove` -/

@[expose] def convertSpecialCtrlByte (b : BitVec 8) : BitVec 8 :=
  if b.getLsbD 7 then Pure.TAG_EMPTY else Pure.TAG_DELETED

@[expose] def rawGroupLaneByte16 (ctrlBytes : List (BitVec 8)) (pos lane : Nat) : BitVec 8 :=
  let buckets := ctrlBytes.length
  if buckets < 16 ∧ buckets ≤ pos + lane ∧ pos + lane < 16 then Pure.TAG_EMPTY
  else ctrlBytes[(pos + lane) % buckets]?.getD Pure.TAG_EMPTY

theorem mirrorCtrlBytes16_raw_getElem {ctrlBytes : List (BitVec 8)} {pos lane : Nat}
    (hb : ctrlBytes.length = 4 ∨ ctrlBytes.length = 8 ∨ 16 ≤ ctrlBytes.length)
    (hpos : pos < ctrlBytes.length) (hlane : lane < 16) :
    (mirrorCtrlBytes16 ctrlBytes.length ctrlBytes)[pos + lane]'(by
      rw [mirrorCtrlBytes16_length rfl hb]; omega) = rawGroupLaneByte16 ctrlBytes pos lane := by
  unfold mirrorCtrlBytes16 rawGroupLaneByte16
  dsimp only
  rcases hb with h4 | h8 | h16
  · simp only [h4, ↓reduceIte]
    by_cases h1 : pos + lane < 4
    · rw [List.getElem_append_left (by simp [h4]; omega), List.getElem_append_left (by omega)]
      simp only [show ¬(4 < 16 ∧ 4 ≤ pos + lane ∧ pos + lane < 16) by omega, ↓reduceIte,
        Nat.mod_eq_of_lt h1, List.getElem?_eq_getElem (by omega : pos + lane < ctrlBytes.length), Option.getD_some]
    · by_cases h2 : pos + lane < 16
      · rw [List.getElem_append_left (by simp [h4]; omega), List.getElem_append_right (by omega)]
        have hP : 4 < 16 ∧ 4 ≤ pos + lane ∧ pos + lane < 16 := by omega
        rw [ite_eq_left hP, List.getElem_replicate]
      · rw [List.getElem_append_right (by simp [h4]; omega)]
        have hMod : (pos + lane) % 4 = pos + lane - 16 := by omega
        simp only [show ¬(4 < 16 ∧ 4 ≤ pos + lane ∧ pos + lane < 16) by omega, ↓reduceIte,
          List.length_append, List.length_replicate, h4, hMod,
          List.getElem?_eq_getElem (by omega : pos + lane - 16 < ctrlBytes.length), Option.getD_some]
  · simp only [h8, show ¬(8 = 4) by decide, ↓reduceIte]
    by_cases h1 : pos + lane < 8
    · rw [List.getElem_append_left (by simp [h8]; omega), List.getElem_append_left (by omega)]
      simp only [show ¬(8 < 16 ∧ 8 ≤ pos + lane ∧ pos + lane < 16) by omega, ↓reduceIte,
        Nat.mod_eq_of_lt h1, List.getElem?_eq_getElem (by omega : pos + lane < ctrlBytes.length), Option.getD_some]
    · by_cases h2 : pos + lane < 16
      · rw [List.getElem_append_left (by simp [h8]; omega), List.getElem_append_right (by omega)]
        have hP : 8 < 16 ∧ 8 ≤ pos + lane ∧ pos + lane < 16 := by omega
        rw [ite_eq_left hP, List.getElem_replicate]
      · rw [List.getElem_append_right (by simp [h8]; omega)]
        have hMod : (pos + lane) % 8 = pos + lane - 16 := by omega
        simp only [show ¬(8 < 16 ∧ 8 ≤ pos + lane ∧ pos + lane < 16) by omega, ↓reduceIte,
          List.length_append, List.length_replicate, h8, hMod,
          List.getElem?_eq_getElem (by omega : pos + lane - 16 < ctrlBytes.length), Option.getD_some]
  · have hNot4 : ¬(ctrlBytes.length = 4) := by omega
    have hNot8 : ¬(ctrlBytes.length = 8) := by omega
    have hNotLt16 : ¬(ctrlBytes.length < 16) := by omega
    simp only [hNot4, hNot8, hNotLt16, false_and, ↓reduceIte]
    by_cases h1 : pos + lane < ctrlBytes.length
    · rw [List.getElem_append_left h1, Nat.mod_eq_of_lt h1, List.getElem?_eq_getElem h1, Option.getD_some]
    · rw [List.getElem_append_right (by omega), List.getElem_take]
      have hMod : (pos + lane) % ctrlBytes.length = pos + lane - ctrlBytes.length := by
        have hEq : pos + lane = (pos + lane - ctrlBytes.length) + ctrlBytes.length := by omega
        calc (pos + lane) % ctrlBytes.length
            = ((pos + lane - ctrlBytes.length) + ctrlBytes.length) % ctrlBytes.length := by rw [← hEq]
          _ = (pos + lane - ctrlBytes.length) % ctrlBytes.length := Nat.add_mod_right _ _
          _ = pos + lane - ctrlBytes.length := Nat.mod_eq_of_lt (by omega)
      simp only [hMod, List.getElem?_eq_getElem (by omega : pos + lane - ctrlBytes.length < ctrlBytes.length),
        Option.getD_some]

theorem mirrorCtrlBytes16_raw_slice16_getElem {ctrlBytes : List (BitVec 8)} {pos lane : Nat}
    (hb : ctrlBytes.length = 4 ∨ ctrlBytes.length = 8 ∨ 16 ≤ ctrlBytes.length)
    (hpos : pos < ctrlBytes.length) (hlane : lane < 16) :
    let mbs := mirrorCtrlBytes16 ctrlBytes.length ctrlBytes
    ((mbs.drop pos).take 16)[lane]'(by
      simp only [mbs, List.length_take, List.length_drop, mirrorCtrlBytes16_length rfl hb]
      omega) = rawGroupLaneByte16 ctrlBytes pos lane := by
  simp only [List.getElem_take, List.getElem_drop]
  exact mirrorCtrlBytes16_raw_getElem hb hpos hlane

theorem mirrorCtrlBytes16_set_raw {ctrlBytes : List (BitVec 8)} {idx : Nat} {b : BitVec 8}
    (hb : ctrlBytes.length = 4 ∨ ctrlBytes.length = 8 ∨ 16 ≤ ctrlBytes.length)
    (hidx : idx < ctrlBytes.length) :
    let mbs := mirrorCtrlBytes16 ctrlBytes.length ctrlBytes
    let mOff := mirrorWriteOffset16 ctrlBytes.length idx
    (mbs.set idx b).set mOff b =
      mirrorCtrlBytes16 ctrlBytes.length (ctrlBytes.set idx b) := by
  intro mbs mOff
  have hLen1 : mbs.length = ctrlBytes.length + 16 := mirrorCtrlBytes16_length rfl hb
  have hLen2 : (mirrorCtrlBytes16 ctrlBytes.length (ctrlBytes.set idx b)).length = ctrlBytes.length + 16 :=
    mirrorCtrlBytes16_length (by simp) hb
  apply List.ext_getElem
  · simp [hLen1, hLen2]
  · intro i hi1 hi2
    have hi : i < ctrlBytes.length + 16 := by simp [hLen1] at hi1; exact hi1
    have hSetAt : ((mbs.set idx b).set mOff b)[i]'hi1 =
        if i = mOff then b else if i = idx then b else mbs[i]'(by omega) := by
      by_cases h1 : i = mOff
      · subst h1; simp [List.getElem_set_self]
      · rw [List.getElem_set_ne (Ne.symm h1)]
        by_cases h2 : i = idx
        · subst h2; simp [h1, List.getElem_set_self]
        · rw [List.getElem_set_ne (Ne.symm h2)]; simp [h1, h2]
    rw [hSetAt]
    rcases hb with h4 | h8 | h16
    · have hmOff : mOff = idx + 16 := by unfold mOff mirrorWriteOffset16; rw [h4]; omega
      rw [hmOff]
      simp only [mbs, mirrorCtrlBytes16, h4, ↓reduceIte]
      by_cases hA : i < 4
      · rw [List.getElem_append_left (by simp [h4]; omega), List.getElem_append_left (by omega),
          List.getElem_append_left (by simp [h4]; omega), List.getElem_append_left (by simp [h4]; omega)]
        simp only [show ¬(i = idx + 16) by omega, ↓reduceIte]
        by_cases h2 : i = idx
        · subst h2; simp
        · simp [h2, List.getElem_set_ne (Ne.symm h2)]
      · by_cases hB : i < 16
        · rw [List.getElem_append_left (by simp [h4]; omega), List.getElem_append_right (by omega),
            List.getElem_append_left (by simp [h4]; omega), List.getElem_append_right (by simp [h4]; omega)]
          simp [show ¬(i = idx + 16) by omega, show ¬(i = idx) by omega]
        · rw [List.getElem_append_right (by simp [h4]; omega), List.getElem_append_right (by simp [h4]; omega)]
          simp only [List.length_append, List.length_replicate, List.length_set, h4, show ¬(i = idx) by omega, ↓reduceIte]
          by_cases h1 : i = idx + 16
          · subst h1; simp
          · simp [h1, List.getElem_set_ne (by omega : idx ≠ i - (4 + 12))]
    · have hmOff : mOff = idx + 16 := by unfold mOff mirrorWriteOffset16; rw [h8]; omega
      rw [hmOff]
      simp only [mbs, mirrorCtrlBytes16, h8, show ¬(8 = 4) by decide, ↓reduceIte]
      by_cases hA : i < 8
      · rw [List.getElem_append_left (by simp [h8]; omega), List.getElem_append_left (by omega),
          List.getElem_append_left (by simp [h8]; omega), List.getElem_append_left (by simp [h8]; omega)]
        simp only [show ¬(i = idx + 16) by omega, ↓reduceIte]
        by_cases h2 : i = idx
        · subst h2; simp
        · simp [h2, List.getElem_set_ne (Ne.symm h2)]
      · by_cases hB : i < 16
        · rw [List.getElem_append_left (by simp [h8]; omega), List.getElem_append_right (by omega),
            List.getElem_append_left (by simp [h8]; omega), List.getElem_append_right (by simp [h8]; omega)]
          simp [show ¬(i = idx + 16) by omega, show ¬(i = idx) by omega]
        · rw [List.getElem_append_right (by simp [h8]; omega), List.getElem_append_right (by simp [h8]; omega)]
          simp only [List.length_append, List.length_replicate, List.length_set, h8, show ¬(i = idx) by omega, ↓reduceIte]
          by_cases h1 : i = idx + 16
          · subst h1; simp
          · simp [h1, List.getElem_set_ne (by omega : idx ≠ i - (8 + 8))]
    · have hNot4 : ¬(ctrlBytes.length = 4) := by omega
      have hNot8 : ¬(ctrlBytes.length = 8) := by omega
      have hmOff : mOff = if idx < 16 then idx + ctrlBytes.length else idx := by
        unfold mOff mirrorWriteOffset16
        by_cases hEq16 : ctrlBytes.length = 16
        · have hidx16 : idx < 16 := by omega
          simp only [hEq16, hidx16, ↓reduceIte, Nat.mod_self, Nat.sub_zero,
            Nat.add_mod_right, Nat.mod_eq_of_lt hidx16]
        · have hMod16 : 16 % ctrlBytes.length = 16 := Nat.mod_eq_of_lt (by omega)
          rw [hMod16]
          by_cases h16' : idx < 16
          · simp only [h16', ↓reduceIte]
            rw [Nat.mod_eq_of_lt (by omega : idx + ctrlBytes.length - 16 < ctrlBytes.length)]; omega
          · simp only [h16', ↓reduceIte]
            rw [show idx + ctrlBytes.length - 16 = (idx - 16) + ctrlBytes.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : idx - 16 < ctrlBytes.length)]; omega
      simp only [mbs, mirrorCtrlBytes16, hNot4, hNot8, ↓reduceIte]
      by_cases hA : i < ctrlBytes.length
      · rw [List.getElem_append_left hA, List.getElem_append_left (by simp; exact hA)]
        by_cases h2 : i = idx
        · subst h2; simp [hmOff]
        · have hNeM : i ≠ mOff := by rw [hmOff]; split <;> omega
          simp [hNeM, h2, List.getElem_set_ne (Ne.symm h2)]
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp; omega),
          List.getElem_take, List.getElem_take]
        simp only [List.length_set]
        have hNeIdx : i ≠ idx := by omega
        by_cases h1 : i - ctrlBytes.length = idx
        · have hmEq : i = mOff := by rw [hmOff, ite_eq_left (by omega)]; omega
          simp only [hmEq, ↓reduceIte]
          have h1' : mOff - ctrlBytes.length = idx := by rw [← hmEq]; exact h1
          have hOpt : (ctrlBytes.set idx b)[mOff - ctrlBytes.length]? = some b := by
            rw [h1', List.getElem?_set_self hidx]
          rw [List.getElem?_eq_getElem (by simp; omega)] at hOpt
          exact (Option.some.inj hOpt).symm
        · have hmNe : i ≠ mOff := by rw [hmOff]; split <;> omega
          simp [hmNe, hNeIdx, List.getElem_set_ne (Ne.symm h1)]

theorem convertSpecial16_mirror_eq {primary : List (BitVec 8)} {kPow : Nat}
    (hk2 : 2 ≤ kPow) (hLen : primary.length = 2 ^ kPow) :
    let buckets := 2 ^ kPow
    let mbs := mirrorCtrlBytes16 buckets primary
    let prefixLen := max buckets 16
    let copyLen := min buckets 16
    let convPrefix := (mbs.take prefixLen).map convertSpecialCtrlByte
    convPrefix ++ convPrefix.take copyLen =
      mirrorCtrlBytes16 buckets (primary.map convertSpecialCtrlByte) := by
  intro buckets mbs prefixLen copyLen convPrefix
  rcases pow2_ge_four_cases hk2 with h4 | h8 | h16
  · have hP : prefixLen = 16 := by simp [prefixLen, buckets, h4]
    have hC : copyLen = 4 := by simp [copyLen, buckets, h4]
    have hTake : mbs.take 16 = primary ++ List.replicate 12 Pure.TAG_EMPTY := by
      simp only [mbs, mirrorCtrlBytes16, buckets, h4, ↓reduceIte]
      rw [List.take_left' (by simp [hLen, h4])]
    have hTag : convertSpecialCtrlByte Pure.TAG_EMPTY = Pure.TAG_EMPTY := by decide
    simp only [convPrefix, hP, hC, hTake, List.map_append, List.map_replicate, hTag]
    rw [List.take_left' (by simp [hLen, h4])]
    simp [mirrorCtrlBytes16, buckets, h4]
  · have hP : prefixLen = 16 := by simp [prefixLen, buckets, h8]
    have hC : copyLen = 8 := by simp [copyLen, buckets, h8]
    have hTake : mbs.take 16 = primary ++ List.replicate 8 Pure.TAG_EMPTY := by
      simp only [mbs, mirrorCtrlBytes16, buckets, h8, show ¬(8 = 4) by decide, ↓reduceIte]
      rw [List.take_left' (by simp [hLen, h8])]
    have hTag : convertSpecialCtrlByte Pure.TAG_EMPTY = Pure.TAG_EMPTY := by decide
    simp only [convPrefix, hP, hC, hTake, List.map_append, List.map_replicate, hTag]
    rw [List.take_left' (by simp [hLen, h8])]
    simp [mirrorCtrlBytes16, buckets, h8, show ¬(8 = 4) by decide]
  · have hP : prefixLen = buckets := by simp [prefixLen, buckets]; omega
    have hC : copyLen = 16 := by simp [copyLen, buckets]; omega
    have hNot4 : ¬(buckets = 4) := by omega
    have hNot8 : ¬(buckets = 8) := by omega
    have hTake : mbs.take buckets = primary := by
      simp only [mbs, mirrorCtrlBytes16, hNot4, hNot8, ↓reduceIte]
      exact List.take_left' (by omega)
    simp only [convPrefix, hP, hC, hTake, mirrorCtrlBytes16, hNot4, hNot8, ↓reduceIte]

/-! ## 3. `is_in_same_group16` & `RehashInPlaceInv16` -/

theorem is_in_same_group16 {kPow step lane i newI : Nat} {h1 : BitVec 64}
    (hk4 : 4 ≤ kPow) (hk30 : kPow ≤ 30)
    (hLane16 : lane < 16) (hiLt : i < 2 ^ kPow)
    (hNewI : newI = (probeGroupPos16 h1 (2 ^ kPow) step + lane) % 2 ^ kPow)
    (hSame : ((((BitVec.ofNat 64 i - h1) ^^^ (BitVec.ofNat 64 newI - h1)) &&&
        BitVec.ofNat 64 (2 ^ kPow - 1)).toNat < 16)) :
    ∃ lI < 16, (probeGroupPos16 h1 (2 ^ kPow) step + lI) % 2 ^ kPow = i := by
  have hPow30 : 2 ^ 30 = 1073741824 := by decide
  have hLe30 : 2 ^ kPow ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hGe16 : 16 ≤ 2 ^ kPow := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hk4
    have h16 : 2 ^ 4 = 16 := by decide
    omega
  have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  let mask := BitVec.ofNat 64 (2 ^ kPow - 1)
  let va := (BitVec.ofNat 64 i - h1) &&& mask
  let vb := (BitVec.ofNat 64 newI - h1) &&& mask
  have hXorLt : (va ^^^ vb).toNat < 16 := by
    have hDist : va ^^^ vb = ((BitVec.ofNat 64 i - h1) ^^^ (BitVec.ofNat 64 newI - h1)) &&& mask := by
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [va, vb, BitVec.getLsbD_xor, BitVec.getLsbD_and]
      cases ((BitVec.ofNat 64 i - h1).getLsbD b) <;>
        cases ((BitVec.ofNat 64 newI - h1).getLsbD b) <;>
        cases (mask.getLsbD b) <;> rfl
    rw [hDist]; exact hSame
  have hDivEq : va.toNat / 16 = vb.toNat / 16 := by
    apply Nat.eq_of_testBit_eq; intro t
    have hBit : ∀ (x : BitVec 64), (x.toNat / 16).testBit t = x.getLsbD (t + 4) := by
      intro x
      rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
        Nat.add_comm]
      by_cases h64 : t + 4 < 64
      · rw [BitVec.getLsbD_eq_getElem h64, BitVec.getElem_eq_testBit_toNat]
      · rw [BitVec.getLsbD_of_ge _ _ (by omega), Nat.testBit_eq_decide_div_mod_eq,
          Nat.div_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))]
        rfl
    rw [hBit va, hBit vb]
    by_cases h64 : t + 4 < 64
    · have hXor0 : (va ^^^ vb).getLsbD (t + 4) = false := by
        rw [BitVec.getLsbD_eq_getElem h64, BitVec.getElem_eq_testBit_toNat,
          Nat.testBit_eq_decide_div_mod_eq,
          Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hXorLt (by
            rw [show (16 : Nat) = 2 ^ 4 by decide]; exact Nat.pow_le_pow_right (by omega) (by omega)))]
        rfl
      rw [BitVec.getLsbD_xor] at hXor0
      cases h1' : va.getLsbD (t + 4) <;> cases h2' : vb.getLsbD (t + 4) <;> simp_all
    · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]
  have hAddMod : ∀ x : Nat, x < 2 ^ kPow →
      ((BitVec.ofNat 64 x - h1) &&& mask).toNat = (x + (2 ^ kPow - h1.toNat % 2 ^ kPow)) % 2 ^ kPow := by
    intro x hx
    dsimp only [mask]
    rw [and_bucketMask16_toNat _ (by omega : kPow ≤ 63), BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : x < 2 ^ 64)]
    have hDvd : 2 ^ kPow ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
    rw [Nat.mod_mod_of_dvd _ hDvd]
    obtain ⟨q, hq⟩ := hDvd
    have hMod2 : (2 ^ 64 - h1.toNat) % 2 ^ kPow = (2 ^ kPow - h1.toNat % 2 ^ kPow) % 2 ^ kPow := by
      have h1lt := h1.isLt
      have hRem := Nat.div_add_mod h1.toNat (2 ^ kPow)
      have hModLt := Nat.mod_lt h1.toNat (by omega : 0 < 2 ^ kPow)
      have hDivLt : h1.toNat / 2 ^ kPow < q := by
        refine Classical.byContradiction fun hGe => ?_
        have h1' : q ≤ h1.toNat / 2 ^ kPow := by omega
        have h2' : 2 ^ kPow * q ≤ 2 ^ kPow * (h1.toNat / 2 ^ kPow) := Nat.mul_le_mul_left _ h1'
        omega
      have hMulSub : (q - 1 - h1.toNat / 2 ^ kPow) * 2 ^ kPow + (h1.toNat / 2 ^ kPow) * 2 ^ kPow + 2 ^ kPow =
          q * 2 ^ kPow := by
        have hqPos : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) hDivLt
        rw [← Nat.add_mul, show (q - 1 - h1.toNat / 2 ^ kPow) + h1.toNat / 2 ^ kPow = q - 1 by omega,
          Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left (2 ^ kPow) hqPos)]
      have hSub : 2 ^ 64 - h1.toNat =
          (q - 1 - h1.toNat / 2 ^ kPow) * 2 ^ kPow + (2 ^ kPow - h1.toNat % 2 ^ kPow) := by
        have hqC : q * 2 ^ kPow = 2 ^ 64 := by rw [Nat.mul_comm, ← hq]
        have hMulC : (h1.toNat / 2 ^ kPow) * 2 ^ kPow = 2 ^ kPow * (h1.toNat / 2 ^ kPow) := Nat.mul_comm _ _
        omega
      rw [hSub, Nat.mul_add_mod_self_right]
    rw [Nat.add_mod, hMod2, ← Nat.add_mod, Nat.add_comm]
  have hNewLt : newI < 2 ^ kPow := by rw [hNewI]; exact Nat.mod_lt _ (by omega)
  have hVb : vb.toNat = (16 * triNum16 step + lane) % 2 ^ kPow := by
    rw [show vb = (BitVec.ofNat 64 newI - h1) &&& mask from rfl, hAddMod newI hNewLt, hNewI,
      probeGroupPos16_eq_triNum]
    have hM1 : ((h1.toNat + 16 * triNum16 step) % 2 ^ kPow + lane) % 2 ^ kPow =
        (h1.toNat + 16 * triNum16 step + lane) % 2 ^ kPow := by
      simp [Nat.add_mod]
    rw [hM1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hRem := Nat.div_add_mod h1.toNat (2 ^ kPow)
    have hModLt := Nat.mod_lt h1.toNat (by omega : 0 < 2 ^ kPow)
    have hEq : h1.toNat + 16 * triNum16 step + lane + (2 ^ kPow - h1.toNat % 2 ^ kPow) =
        (16 * triNum16 step + lane) + (h1.toNat / 2 ^ kPow + 1) * 2 ^ kPow := by
      have : (h1.toNat / 2 ^ kPow + 1) * 2 ^ kPow = 2 ^ kPow * (h1.toNat / 2 ^ kPow) + 2 ^ kPow := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    rw [hEq, Nat.add_mul_mod_self_right]
  have hDiv16K : 16 ∣ 2 ^ kPow := by rw [show (16 : Nat) = 2 ^ 4 by decide]; exact Nat.pow_dvd_pow 2 hk4
  have hBaseMod16 : (16 * triNum16 step) % 2 ^ kPow % 16 = 0 := by
    obtain ⟨q, hq⟩ := hDiv16K
    rw [hq, Nat.mul_mod_mul_left, Nat.mul_mod_right]
  have hBaseLt : (16 * triNum16 step) % 2 ^ kPow + lane < 2 ^ kPow := by
    obtain ⟨q, hq⟩ := hDiv16K
    have hLt := Nat.mod_lt (16 * triNum16 step) (by omega : 0 < 2 ^ kPow)
    omega
  have hVbSplit : vb.toNat = (16 * triNum16 step) % 2 ^ kPow + lane := by
    rw [hVb, Nat.add_mod, Nat.mod_eq_of_lt (by omega : lane < 2 ^ kPow), Nat.mod_eq_of_lt hBaseLt]
  have hVaDiv : va.toNat / 16 = (16 * triNum16 step) % 2 ^ kPow / 16 := by
    rw [hDivEq, hVbSplit]; omega
  refine ⟨va.toNat % 16, Nat.mod_lt _ (by decide), ?_⟩
  have hVaRem := Nat.div_add_mod va.toNat 16
  have hBaseRem := Nat.div_add_mod ((16 * triNum16 step) % 2 ^ kPow) 16
  have hVaEq : va.toNat = (16 * triNum16 step) % 2 ^ kPow + va.toNat % 16 := by omega
  have hVaDef : va.toNat = (i + (2 ^ kPow - h1.toNat % 2 ^ kPow)) % 2 ^ kPow := hAddMod i hiLt
  rw [probeGroupPos16_eq_triNum, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hSum : (h1.toNat + 16 * triNum16 step + va.toNat % 16) % 2 ^ kPow =
      (h1.toNat + va.toNat) % 2 ^ kPow := by
    calc (h1.toNat + 16 * triNum16 step + va.toNat % 16) % 2 ^ kPow
        = (h1.toNat + (16 * triNum16 step + va.toNat % 16)) % 2 ^ kPow := by rw [Nat.add_assoc]
      _ = (h1.toNat % 2 ^ kPow + (16 * triNum16 step + va.toNat % 16) % 2 ^ kPow) % 2 ^ kPow := Nat.add_mod _ _ _
      _ = (h1.toNat % 2 ^ kPow + ((16 * triNum16 step) % 2 ^ kPow + va.toNat % 16) % 2 ^ kPow) % 2 ^ kPow := by
            have hM : (16 * triNum16 step + va.toNat % 16) % 2 ^ kPow =
                ((16 * triNum16 step) % 2 ^ kPow + va.toNat % 16) % 2 ^ kPow := by
              simp [Nat.add_mod]
            rw [hM]
      _ = (h1.toNat % 2 ^ kPow + va.toNat % 2 ^ kPow) % 2 ^ kPow := by rw [← hVaEq]
      _ = (h1.toNat + va.toNat) % 2 ^ kPow := (Nat.add_mod _ _ _).symm
  rw [hSum, hVaDef, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hRem := Nat.div_add_mod h1.toNat (2 ^ kPow)
  have hModLt := Nat.mod_lt h1.toNat (by omega : 0 < 2 ^ kPow)
  have hEq : h1.toNat + (i + (2 ^ kPow - h1.toNat % 2 ^ kPow)) =
      i + (h1.toNat / 2 ^ kPow + 1) * 2 ^ kPow := by
    have : (h1.toNat / 2 ^ kPow + 1) * 2 ^ kPow = 2 ^ kPow * (h1.toNat / 2 ^ kPow) + 2 ^ kPow := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  rw [hEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hiLt]

/-- Loop invariant for the in-place rehash relocation loop (Blocks `41..44, 31..40`), using
    `Option` indexing (`ctrlBytes[j]?`, `slots[j]?`) so zero dependent bounds appear in the def. -/
@[expose] def RehashInPlaceInv16 (kPow i : Nat) (ctrlBytes : List (BitVec 8))
    (slots : List Pure.BucketEntry) (m : CliMap) : Prop :=
  2 ≤ kPow ∧ kPow ≤ 30 ∧
  i ≤ 2 ^ kPow ∧
  ctrlBytes.length = 2 ^ kPow ∧
  slots.length = 2 ^ kPow ∧
  (m.map Prod.fst).Nodup ∧
  slots.countP Pure.BucketEntry.isFull = m.length ∧
  m.length ≤ fullCapacity (2 ^ kPow) ∧
  (slots.filterMap Pure.BucketEntry.key?).Nodup ∧
  (∀ (k v : BitVec 64), assocLookup k m = some v ↔ ∃ (j : Nat), slots[j]? = some (Pure.BucketEntry.full k v)) ∧
  (∀ (j : Nat) (b : BitVec 8), j < 2 ^ kPow → ctrlBytes[j]? = some b →
    (b = Pure.TAG_EMPTY → slots[j]? = some .empty) ∧
    (b = Pure.TAG_DELETED →
      i ≤ j ∧ ∃ k v, slots[j]? = some (Pure.BucketEntry.full k v)) ∧
    (b ≠ Pure.TAG_EMPTY → b ≠ Pure.TAG_DELETED →
      ∃ k v, slots[j]? = some (Pure.BucketEntry.full k v) ∧
        b = Pure.h2Tag k ∧
        ∃ step < 2 ^ kPow, ∃ lane < 16,
          ¬isPadLane16 (2 ^ kPow) (probeGroupPos16 (Pure.fxHash k) (2 ^ kPow) step) lane ∧
          (probeGroupPos16 (Pure.fxHash k) (2 ^ kPow) step + lane) % 2 ^ kPow = j ∧
          ∀ s < step, ∀ l < 16,
            rawGroupLaneByte16 ctrlBytes (probeGroupPos16 (Pure.fxHash k) (2 ^ kPow) s) l ≠ Pure.TAG_EMPTY ∧
            rawGroupLaneByte16 ctrlBytes (probeGroupPos16 (Pure.fxHash k) (2 ^ kPow) s) l ≠ Pure.TAG_DELETED))

@[expose] def unplacedCount16 (ctrlBytes : List (BitVec 8)) : Nat :=
  ctrlBytes.countP (fun b => b == Pure.TAG_DELETED)

theorem rehashInPlace_probe_exists {kPow i : Nat} {ctrlBytes : List (BitVec 8)}
    {slots : List Pure.BucketEntry} {m : CliMap}
    (hInv : RehashInPlaceInv16 kPow i ctrlBytes slots m) (h1 : BitVec 64) :
    ∃ step < 2 ^ kPow,
      (∀ s < step, ∀ l < 16,
        rawGroupLaneByte16 ctrlBytes (probeGroupPos16 h1 (2 ^ kPow) s) l ≠ Pure.TAG_EMPTY ∧
        rawGroupLaneByte16 ctrlBytes (probeGroupPos16 h1 (2 ^ kPow) s) l ≠ Pure.TAG_DELETED) ∧
      ∃ l < 16, (rawGroupLaneByte16 ctrlBytes (probeGroupPos16 h1 (2 ^ kPow) step) l).getLsbD 7 = true := by
  obtain ⟨hk2, _, _, hCLen, hSLen, _, hFullCnt, hCap, _, _, hSlot⟩ := hInv
  have hCapLt : fullCapacity (2 ^ kPow) < 2 ^ kPow := fullCapacity_lt_pow2_16 hk2
  have hExEmpty : ∃ eIdx < 2 ^ kPow, ctrlBytes[eIdx]? = some Pure.TAG_EMPTY := by
    refine Classical.byContradiction fun hNo => ?_
    have hAllFull : ∀ j (hj : j < slots.length), (slots[j]'hj).isFull = true := by
      intro j hj
      have hj' : j < 2 ^ kPow := by omega
      have hGetC : ctrlBytes[j]? = some (ctrlBytes[j]'(by omega)) := List.getElem?_eq_getElem (by omega)
      have hNeEmp : ctrlBytes[j]'(by omega) ≠ Pure.TAG_EMPTY := fun hE => hNo ⟨j, hj', by rw [hGetC, hE]⟩
      have hGetS : slots[j]? = some (slots[j]'hj) := List.getElem?_eq_getElem hj
      by_cases hDel : ctrlBytes[j]'(by omega) = Pure.TAG_DELETED
      · obtain ⟨_, k, v, hv⟩ := (hSlot j _ hj' hGetC).2.1 hDel
        rw [hGetS] at hv; injection hv with hEq; rw [hEq]; rfl
      · obtain ⟨k, v, hv, _, _⟩ := (hSlot j _ hj' hGetC).2.2 hNeEmp hDel
        rw [hGetS] at hv; injection hv with hEq; rw [hEq]; rfl
    have hCntAll : slots.countP Pure.BucketEntry.isFull = slots.length := by
      rw [List.countP_eq_length]
      intro e heMem
      obtain ⟨j, hjLt, rfl⟩ := List.mem_iff_getElem.mp heMem
      exact hAllFull j hjLt
    omega
  obtain ⟨eIdx, heIdxLt, hAtEmp⟩ := hExEmpty
  have hTri : ∃ s < 2 ^ kPow, ∃ l < 16,
      (rawGroupLaneByte16 ctrlBytes (probeGroupPos16 h1 (2 ^ kPow) s) l).getLsbD 7 = true := by
    by_cases hSmall : 2 ^ kPow < 16
    · have hPosB : 0 < 2 ^ kPow := Nat.pow_pos (by omega)
      refine ⟨0, hPosB, 2 ^ kPow - probeGroupPos16 h1 (2 ^ kPow) 0, ?_, ?_⟩
      · have := probeGroupPos16_lt h1 hPosB 0; omega
      · unfold rawGroupLaneByte16
        have hg0 := probeGroupPos16_lt h1 hPosB 0
        have hPad : ctrlBytes.length < 16 ∧
            ctrlBytes.length ≤ probeGroupPos16 h1 (2 ^ kPow) 0 + (2 ^ kPow - probeGroupPos16 h1 (2 ^ kPow) 0) ∧
            probeGroupPos16 h1 (2 ^ kPow) 0 + (2 ^ kPow - probeGroupPos16 h1 (2 ^ kPow) 0) < 16 := by omega
        simp [hPad, Pure.TAG_EMPTY]
    · have hk4 : 4 ≤ kPow := by
        by_cases hlt : kPow < 4
        · have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : kPow ≤ 3)
          have h8 : 2 ^ 3 = 8 := by decide
          omega
        · omega
      let m := kPow - 4
      have hSplit : 2 ^ kPow = 16 * 2 ^ m := by
        rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_add, show 4 + m = kPow by omega]
      let target := ((eIdx + 2 ^ kPow - h1.toNat % 2 ^ kPow) % 2 ^ kPow) / 16
      have hTgtLt : target < 2 ^ m := by
        have hModLt := Nat.mod_lt (eIdx + 2 ^ kPow - h1.toNat % 2 ^ kPow) (by omega : 0 < 2 ^ kPow)
        omega
      obtain ⟨s, hsLt, hsMod⟩ := triNum16_surj_mod_pow2 m target
      rw [Nat.mod_eq_of_lt hTgtLt] at hsMod
      let l := ((eIdx + 2 ^ kPow - h1.toNat % 2 ^ kPow) % 2 ^ kPow) % 16
      have hl16 : l < 16 := Nat.mod_lt _ (by decide)
      refine ⟨s, by omega, l, hl16, ?_⟩
      unfold rawGroupLaneByte16
      simp only [hCLen]
      have hHit : (probeGroupPos16 h1 (2 ^ kPow) s + l) % 2 ^ kPow = eIdx := by
        rw [probeGroupPos16_eq_triNum, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hModStep : (16 * triNum16 s) % 2 ^ kPow = 16 * target := by
          rw [hSplit, Nat.mul_mod_mul_left, hsMod]
        have hStepL : (16 * triNum16 s + l) % 2 ^ kPow = (eIdx + 2 ^ kPow - h1.toNat % 2 ^ kPow) % 2 ^ kPow := by
          rw [Nat.add_mod, hModStep, Nat.mod_eq_of_lt (by omega : l < 2 ^ kPow)]
          have : 16 * target + l = (eIdx + 2 ^ kPow - h1.toNat % 2 ^ kPow) % 2 ^ kPow := by
            simp only [target, l]; exact Nat.div_add_mod _ 16
          rw [this, Nat.mod_mod]
        rw [Nat.add_assoc, Nat.add_mod, hStepL, ← Nat.add_mod]
        have hRem := Nat.div_add_mod h1.toNat (2 ^ kPow)
        have hModLt := Nat.mod_lt h1.toNat (by omega : 0 < 2 ^ kPow)
        have hSumEq : h1.toNat + (eIdx + 2 ^ kPow - h1.toNat % 2 ^ kPow) =
            eIdx + (h1.toNat / 2 ^ kPow + 1) * 2 ^ kPow := by
          have : (h1.toNat / 2 ^ kPow + 1) * 2 ^ kPow = 2 ^ kPow * (h1.toNat / 2 ^ kPow) + 2 ^ kPow := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
          omega
        rw [hSumEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt heIdxLt]
      rw [hHit, hAtEmp]; simp [Pure.TAG_EMPTY]
  obtain ⟨s0, hs0Lt, l0, hl0, hMsb0⟩ := hTri
  have hMin : ∀ n : Nat,
      (∃ s ≤ n, ∃ l < 16, (rawGroupLaneByte16 ctrlBytes (probeGroupPos16 h1 (2 ^ kPow) s) l).getLsbD 7 = true) →
      ∃ step ≤ n,
        (∀ s < step, ∀ l < 16, (rawGroupLaneByte16 ctrlBytes (probeGroupPos16 h1 (2 ^ kPow) s) l).getLsbD 7 = false) ∧
        (∃ l < 16, (rawGroupLaneByte16 ctrlBytes (probeGroupPos16 h1 (2 ^ kPow) step) l).getLsbD 7 = true) := by
    intro n
    induction n with
    | zero =>
      intro ⟨s, hs, hex⟩
      have hs0 : s = 0 := by omega
      subst hs0
      exact ⟨0, Nat.le_refl _, fun _ h => by omega, hex⟩
    | succ n' ih =>
      intro ⟨s, hs, hex⟩
      by_cases hPrev : ∃ s' ≤ n', ∃ l < 16,
          (rawGroupLaneByte16 ctrlBytes (probeGroupPos16 h1 (2 ^ kPow) s') l).getLsbD 7 = true
      · obtain ⟨st, hst, hno, he⟩ := ih hPrev; exact ⟨st, by omega, hno, he⟩
      · have hsEq : s = n' + 1 := by
          by_cases hle : s ≤ n'
          · exact False.elim (hPrev ⟨s, hle, hex⟩)
          · omega
        subst hsEq
        refine ⟨n' + 1, Nat.le_refl _, fun s' hs' l hl => ?_, hex⟩
        cases hB : (rawGroupLaneByte16 ctrlBytes (probeGroupPos16 h1 (2 ^ kPow) s') l).getLsbD 7 with
        | false => rfl
        | true => exact False.elim (hPrev ⟨s', by omega, l, hl, hB⟩)
  obtain ⟨step, hStepLe, hAllMsb0, hHasMsb1⟩ := hMin s0 ⟨s0, Nat.le_refl _, l0, hl0, hMsb0⟩
  refine ⟨step, by omega, fun s hs l hl => ?_, hHasMsb1⟩
  have h0 := hAllMsb0 s hs l hl
  constructor
  · intro hE; rw [hE] at h0; revert h0; decide
  · intro hD; rw [hD] at h0; revert h0; decide

/-! ## 4. Six `RehashInPlaceInv16` Transition & Finish Lemmas -/

private theorem rawGroupLaneByte16_set_preserves_placed {ctrlBytes : List (BitVec 8)}
    {idx pos lane : Nat} {b : BitVec 8}
    (hOldSpec : ctrlBytes[idx]? = some Pure.TAG_EMPTY ∨ ctrlBytes[idx]? = some Pure.TAG_DELETED)
    (hNoSpec : rawGroupLaneByte16 ctrlBytes pos lane ≠ Pure.TAG_EMPTY ∧
               rawGroupLaneByte16 ctrlBytes pos lane ≠ Pure.TAG_DELETED) :
    rawGroupLaneByte16 (ctrlBytes.set idx b) pos lane = rawGroupLaneByte16 ctrlBytes pos lane := by
  unfold rawGroupLaneByte16 at hNoSpec ⊢
  simp only [List.length_set]
  dsimp only at hNoSpec ⊢
  split at hNoSpec
  · exact False.elim (hNoSpec.1 rfl)
  · rename_i hNotPad
    simp only [hNotPad, ↓reduceIte]
    by_cases hEq : (pos + lane) % ctrlBytes.length = idx
    · exfalso
      rw [hEq] at hNoSpec
      rcases hOldSpec with hE | hD
      · rw [hE] at hNoSpec; exact hNoSpec.1 rfl
      · rw [hD] at hNoSpec; exact hNoSpec.2 rfl
    · rw [List.getElem?_set_ne (Ne.symm hEq)]

private theorem unplacedCount16_set_from_deleted {ctrlBytes : List (BitVec 8)} {idx : Nat} {b : BitVec 8}
    (hOld : ctrlBytes[idx]? = some Pure.TAG_DELETED) (hNewNe : b ≠ Pure.TAG_DELETED) :
    unplacedCount16 (ctrlBytes.set idx b) + 1 = unplacedCount16 ctrlBytes := by
  unfold unplacedCount16
  have hAux : ∀ (xs : List (BitVec 8)) (i : Nat),
      xs[i]? = some Pure.TAG_DELETED →
      (xs.set i b).countP (· == Pure.TAG_DELETED) + 1 = xs.countP (· == Pure.TAG_DELETED) := by
    intro xs
    induction xs with
    | nil => intro _ h; simp at h
    | cons a rest ih =>
      intro i hD
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hD; subst hD
        simp only [List.set_cons_zero, List.countP_cons, beq_self_eq_true,
          beq_iff_eq, hNewNe, ↓reduceIte]
      | succ i' =>
        simp only [List.getElem?_cons_succ] at hD
        simp only [List.set_cons_succ, List.countP_cons]
        have := ih i' hD; omega
  exact hAux ctrlBytes idx hOld

private theorem countP_isFull_set (xs : List Pure.BucketEntry) (idx : Nat) (x : Pure.BucketEntry)
    (hidx : idx < xs.length) :
    (xs.set idx x).countP Pure.BucketEntry.isFull + (if (xs[idx]'hidx).isFull then 1 else 0) =
      xs.countP Pure.BucketEntry.isFull + (if x.isFull then 1 else 0) := by
  induction xs generalizing idx with
  | nil => simp at hidx
  | cons a rest ih =>
    cases idx with
    | zero => simp only [List.set_cons_zero, List.countP_cons, List.getElem_cons_zero]; omega
    | succ idx' =>
      simp only [List.set_cons_succ, List.countP_cons, List.getElem_cons_succ]
      have := ih idx' (by simp at hidx; omega); omega

private theorem nodup_filterMap_key_of_unique (xs : List Pure.BucketEntry)
    (hUniq : ∀ a b (ha : a < xs.length) (hb : b < xs.length) (x : BitVec 64),
      xs[a].key? = some x → xs[b].key? = some x → a = b) :
    (xs.filterMap Pure.BucketEntry.key?).Nodup := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.filterMap_cons]
    have hTlNd : (tl.filterMap Pure.BucketEntry.key?).Nodup :=
      ih (fun a b ha hb x haK hbK => by
        have h := hUniq (a + 1) (b + 1) (by simp; omega) (by simp; omega) x haK hbK
        omega)
    cases hkh : hd.key? with
    | none => exact hTlNd
    | some x0 =>
      rw [List.nodup_cons]
      refine ⟨?_, hTlNd⟩
      intro hMem
      rw [List.mem_filterMap] at hMem
      obtain ⟨e, heMem, heK⟩ := hMem
      obtain ⟨j, hjLt, rfl⟩ := List.mem_iff_getElem.mp heMem
      have h := hUniq 0 (j + 1) (by simp) (by simp; omega) x0 hkh heK
      omega

private theorem small_buckets_step0 {kPow j : Nat} {k : BitVec 64}
    (hk2 : 2 ≤ kPow) (hSmall : 2 ^ kPow < 16) (hj : j < 2 ^ kPow) :
    ∃ step < 2 ^ kPow, ∃ lane < 16,
      ¬isPadLane16 (2 ^ kPow) (probeGroupPos16 (Pure.fxHash k) (2 ^ kPow) step) lane ∧
      (probeGroupPos16 (Pure.fxHash k) (2 ^ kPow) step + lane) % 2 ^ kPow = j ∧
      ∀ s < step, ∀ l < 16, False := by
  have hPosB : 0 < 2 ^ kPow := Nat.pow_pos (by omega)
  let g0 := probeGroupPos16 (Pure.fxHash k) (2 ^ kPow) 0
  have hg0Lt : g0 < 2 ^ kPow := probeGroupPos16_lt (Pure.fxHash k) hPosB 0
  have hDiv16 : 2 ^ kPow ∣ 16 := by
    rcases pow2_ge_four_cases hk2 with h4 | h8 | h16
    · rw [h4]; decide
    · rw [h8]; decide
    · omega
  by_cases hLe : g0 ≤ j
  · refine ⟨0, hPosB, j - g0, by omega, by simp only [isPadLane16]; omega, ?_, fun _ hs _ _ => by omega⟩
    rw [show g0 + (j - g0) = j by omega, Nat.mod_eq_of_lt hj]
  · refine ⟨0, hPosB, 16 + j - g0, by omega, by simp only [isPadLane16]; omega, ?_, fun _ hs _ _ => by omega⟩
    rw [show g0 + (16 + j - g0) = j + 16 by omega]
    obtain ⟨q, hq⟩ := hDiv16
    rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

/-- 1. Initial state (`i = 0`) right after `convert_special_to_empty_and_full_to_deleted` + `memmove`. -/
theorem rehashInPlaceInv16_init {entries : List Pure.BucketEntry} {gr it kPow : Nat} {m : CliMap}
    (hInv : SwissTableInv16 entries gr it) (hRef : Pure.RefinesAssocMap entries m)
    (hk2 : 2 ≤ kPow) (hk30 : kPow ≤ 30) (hLen : entries.length = 2 ^ kPow) :
    let ctrl0 := (entries.map Pure.BucketEntry.ctrlByte).map convertSpecialCtrlByte
    let slots0 := entries.map stripDeletedSlot
    RehashInPlaceInv16 kPow 0 ctrl0 slots0 m := by
  intro ctrl0 slots0
  rcases hInv with ⟨hNil, _, _⟩ | ⟨k', _, _, hLen', hIt, hCap, hNodup, _⟩
  · subst hNil; simp at hLen; have := Nat.pow_pos (a := 2) (n := kPow) (by omega); omega
  obtain ⟨hNodupM, hFullLenM, hLookupM⟩ := hRef
  have hCountEq : slots0.countP Pure.BucketEntry.isFull = entries.countP Pure.BucketEntry.isFull := by
    simp only [slots0, List.countP_map]; congr 1; funext e; cases e <;> rfl
  have hKeysEq : slots0.filterMap Pure.BucketEntry.key? = entries.filterMap Pure.BucketEntry.key? := by
    simp only [slots0, List.filterMap_map]; congr 1; funext e; cases e <;> rfl
  have hCapEq : fullCapacity (2 ^ k') = fullCapacity (2 ^ kPow) := by rw [← hLen', hLen]
  refine ⟨hk2, hk30, Nat.zero_le _, by simp [ctrl0, hLen], by simp [slots0, hLen],
    hNodupM, by omega, by omega, by rw [hKeysEq]; exact hNodup, ?_, ?_⟩
  · intro k v
    rw [hLookupM k v]
    constructor <;> rintro ⟨j, hj⟩ <;> refine ⟨j, ?_⟩
    · simp only [slots0, List.getElem?_map, hj]; rfl
    · simp only [slots0, List.getElem?_map] at hj
      cases hE : entries[j]? with
      | none => rw [hE] at hj; cases hj
      | some e => rw [hE] at hj; cases e <;> simp [stripDeletedSlot] at hj ⊢; exact hj
  · intro j b hj hGetC
    have hGetE : entries[j]? = some (entries[j]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have hGetC' : ctrl0[j]? = some (convertSpecialCtrlByte (entries[j]'(by omega)).ctrlByte) := by
      simp [ctrl0, hGetE]
    rw [hGetC'] at hGetC; injection hGetC with hbEq; subst hbEq
    have hGetS : slots0[j]? = some (stripDeletedSlot (entries[j]'(by omega))) := by
      simp [slots0, hGetE]
    rw [hGetS]
    cases entries[j]'(by omega) with
    | empty =>
      have hC : convertSpecialCtrlByte Pure.BucketEntry.empty.ctrlByte = Pure.TAG_EMPTY := by decide
      rw [hC]; refine ⟨fun _ => rfl, fun h => False.elim (absurd h (by decide)), fun h _ => False.elim (h rfl)⟩
    | deleted =>
      have hC : convertSpecialCtrlByte Pure.BucketEntry.deleted.ctrlByte = Pure.TAG_EMPTY := by decide
      rw [hC]; refine ⟨fun _ => rfl, fun h => False.elim (absurd h (by decide)), fun h _ => False.elim (h rfl)⟩
    | full k v =>
      have hC : convertSpecialCtrlByte (Pure.BucketEntry.full k v).ctrlByte = Pure.TAG_DELETED := by
        show (if (Pure.h2Tag k).getLsbD 7 = true then Pure.TAG_EMPTY else Pure.TAG_DELETED) = Pure.TAG_DELETED
        rw [h2Tag_msb_false]; rfl
      rw [hC]
      refine ⟨fun h => False.elim (absurd h (by decide)),
        fun _ => ⟨Nat.zero_le _, k, v, by rfl⟩,
        fun _ h => False.elim (h rfl)⟩

/-- 2. Skip branch (`ctrlBytes[i]? ≠ some TAG_DELETED`): advances `i` to `i + 1`. -/
theorem rehashInPlaceInv16_skip {kPow i : Nat} {ctrlBytes : List (BitVec 8)}
    {slots : List Pure.BucketEntry} {m : CliMap}
    (hInv : RehashInPlaceInv16 kPow i ctrlBytes slots m)
    (hiLt : i < 2 ^ kPow) (hNotDel : ctrlBytes[i]? ≠ some Pure.TAG_DELETED) :
    RehashInPlaceInv16 kPow (i + 1) ctrlBytes slots m := by
  obtain ⟨hk2, hk30, hiLe, hCLen, hSLen, hNdM, hFull, hCap, hNdS, hLk, hSlot⟩ := hInv
  refine ⟨hk2, hk30, by omega, hCLen, hSLen, hNdM, hFull, hCap, hNdS, hLk, fun j b hj hGet => ?_⟩
  obtain ⟨hE, hD, hP⟩ := hSlot j b hj hGet
  refine ⟨hE, fun hDel => ?_, hP⟩
  obtain ⟨hle, k, v, hv⟩ := hD hDel
  have hNe : j ≠ i := fun hEq => hNotDel (by subst hEq; rw [hGet, hDel])
  exact ⟨by omega, k, v, hv⟩

/-- 3. Same-group branch (Block 40). -/
theorem rehashInPlaceInv16_same_group {kPow i step lane : Nat} {ctrlBytes : List (BitVec 8)}
    {slots : List Pure.BucketEntry} {m : CliMap} {k v : BitVec 64}
    (hInv : RehashInPlaceInv16 kPow i ctrlBytes slots m)
    (hiLt : i < 2 ^ kPow)
    (hAtDel : ctrlBytes[i]? = some Pure.TAG_DELETED)
    (hAtSlot : slots[i]? = some (Pure.BucketEntry.full k v))
    (hSame : 2 ^ kPow < 16 ∨
      (step < 2 ^ kPow ∧ lane < 16 ∧
       (probeGroupPos16 (Pure.fxHash k) (2 ^ kPow) step + lane) % 2 ^ kPow = i ∧
       ∀ s < step, ∀ l < 16,
         rawGroupLaneByte16 ctrlBytes (probeGroupPos16 (Pure.fxHash k) (2 ^ kPow) s) l ≠ Pure.TAG_EMPTY ∧
         rawGroupLaneByte16 ctrlBytes (probeGroupPos16 (Pure.fxHash k) (2 ^ kPow) s) l ≠ Pure.TAG_DELETED)) :
    unplacedCount16 (ctrlBytes.set i (Pure.h2Tag k)) + 1 = unplacedCount16 ctrlBytes ∧
    RehashInPlaceInv16 kPow (i + 1) (ctrlBytes.set i (Pure.h2Tag k)) slots m := by
  obtain ⟨hk2, hk30, hiLe, hCLen, hSLen, hNdM, hFull, hCap, hNdS, hLk, hSlot⟩ := hInv
  have hDrop := unplacedCount16_set_from_deleted hAtDel (h2Tag_ne_deleted k)
  refine ⟨hDrop, hk2, hk30, by omega, by simp [hCLen], hSLen, hNdM, hFull, hCap, hNdS, hLk, fun j b hj hGet => ?_⟩
  by_cases hji : j = i
  · subst j
    rw [List.getElem?_set_self (by omega)] at hGet; injection hGet with hbEq; subst hbEq
    refine ⟨fun h => False.elim (h2Tag_ne_empty k h),
      fun h => False.elim (h2Tag_ne_deleted k h), fun _ _ => ⟨k, v, hAtSlot, rfl, ?_⟩⟩
    by_cases hSmall : 2 ^ kPow < 16
    · obtain ⟨st, hSt, ln, hLn, hPad, hHit, hNo⟩ := small_buckets_step0 (k := k) hk2 hSmall hiLt
      exact ⟨st, hSt, ln, hLn, hPad, hHit, fun s hs l hl => False.elim (hNo s hs l hl)⟩
    · rcases hSame with hSm | ⟨hSt, hLn, hHit, hNoSpec⟩
      · exact False.elim (hSmall hSm)
      · refine ⟨step, hSt, lane, hLn, by simp only [isPadLane16]; omega, hHit, fun s hs l hl => ?_⟩
        rw [rawGroupLaneByte16_set_preserves_placed (Or.inr hAtDel) (hNoSpec s hs l hl)]
        exact hNoSpec s hs l hl
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hGet
    obtain ⟨hE, hD, hP⟩ := hSlot j b hj hGet
    refine ⟨hE, fun hDel => ?_, fun hNeE hNeD => ?_⟩
    · obtain ⟨hle, k', v', hv'⟩ := hD hDel
      exact ⟨by omega, k', v', hv'⟩
    · obtain ⟨k', v', hv', hTag', st', hSt', ln', hLn', hPad', hHit', hNoSpec'⟩ := hP hNeE hNeD
      refine ⟨k', v', hv', hTag', st', hSt', ln', hLn', hPad', hHit', fun s hs l hl => ?_⟩
      rw [rawGroupLaneByte16_set_preserves_placed (Or.inr hAtDel) (hNoSpec' s hs l hl)]
      exact hNoSpec' s hs l hl

/-- 4. Move-to-empty branch (Block 44). -/
theorem rehashInPlaceInv16_move_empty {kPow i newI step lane : Nat} {ctrlBytes : List (BitVec 8)}
    {slots : List Pure.BucketEntry} {m : CliMap} {k v : BitVec 64}
    (hInv : RehashInPlaceInv16 kPow i ctrlBytes slots m)
    (hiLt : i < 2 ^ kPow) (hNewLt : newI < 2 ^ kPow)
    (hAtDel : ctrlBytes[i]? = some Pure.TAG_DELETED)
    (hAtSlot : slots[i]? = some (Pure.BucketEntry.full k v))
    (hNewEmp : ctrlBytes[newI]? = some Pure.TAG_EMPTY)
    (hProbeNew : 2 ^ kPow < 16 ∨
      (step < 2 ^ kPow ∧ lane < 16 ∧
       (probeGroupPos16 (Pure.fxHash k) (2 ^ kPow) step + lane) % 2 ^ kPow = newI ∧
       ∀ s < step, ∀ l < 16,
         rawGroupLaneByte16 ctrlBytes (probeGroupPos16 (Pure.fxHash k) (2 ^ kPow) s) l ≠ Pure.TAG_EMPTY ∧
         rawGroupLaneByte16 ctrlBytes (probeGroupPos16 (Pure.fxHash k) (2 ^ kPow) s) l ≠ Pure.TAG_DELETED)) :
    let ctrl' := (ctrlBytes.set newI (Pure.h2Tag k)).set i Pure.TAG_EMPTY
    let slots' := (slots.set i .empty).set newI (Pure.BucketEntry.full k v)
    newI ≠ i ∧
    unplacedCount16 ctrl' + 1 = unplacedCount16 ctrlBytes ∧
    RehashInPlaceInv16 kPow (i + 1) ctrl' slots' m := by
  intro ctrl' slots'
  obtain ⟨hk2, hk30, hiLe, hCLen, hSLen, hNdM, hFull, hCap, hNdS, hLk, hSlot⟩ := hInv
  have hNe : newI ≠ i := by
    intro hEq; subst hEq; rw [hAtDel] at hNewEmp; injection hNewEmp with hE; revert hE; decide
  have hNewSlotEmp : slots[newI]? = some .empty := (hSlot newI _ hNewLt hNewEmp).1 rfl
  have hCntStep1 : unplacedCount16 (ctrlBytes.set newI (Pure.h2Tag k)) = unplacedCount16 ctrlBytes := by
    unfold unplacedCount16
    have hAux : ∀ (xs : List (BitVec 8)) (idx : Nat),
        xs[idx]? = some Pure.TAG_EMPTY →
        (xs.set idx (Pure.h2Tag k)).countP (· == Pure.TAG_DELETED) = xs.countP (· == Pure.TAG_DELETED) := by
      intro xs
      induction xs with
      | nil => intro _ h; simp at h
      | cons a rest ih =>
        intro idx hE
        cases idx with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hE; subst hE
          simp only [List.set_cons_zero, List.countP_cons, beq_iff_eq, h2Tag_ne_deleted k,
            show Pure.TAG_EMPTY ≠ Pure.TAG_DELETED by decide, ↓reduceIte]
        | succ idx' =>
          simp only [List.getElem?_cons_succ] at hE
          simp only [List.set_cons_succ, List.countP_cons]
          rw [ih idx' hE]
    exact hAux ctrlBytes newI hNewEmp
  have hDrop : unplacedCount16 ctrl' + 1 = unplacedCount16 ctrlBytes := by
    rw [← hCntStep1]
    exact unplacedCount16_set_from_deleted (by rw [List.getElem?_set_ne hNe]; exact hAtDel) (by decide)
  have hFull1 := countP_isFull_set slots i .empty (by omega)
  have hSlotIVal : slots[i]'(by omega) = Pure.BucketEntry.full k v := by
    rw [List.getElem?_eq_getElem (by omega : i < slots.length)] at hAtSlot; exact Option.some.inj hAtSlot
  have hSlotNewVal : slots[newI]'(by omega) = .empty := by
    rw [List.getElem?_eq_getElem (by omega : newI < slots.length)] at hNewSlotEmp; exact Option.some.inj hNewSlotEmp
  rw [hSlotIVal] at hFull1
  have hFull2 := countP_isFull_set (slots.set i .empty) newI (Pure.BucketEntry.full k v) (by simp [hSLen]; omega)
  rw [List.getElem_set_ne (Ne.symm hNe), hSlotNewVal] at hFull2
  have hFull' : slots'.countP Pure.BucketEntry.isFull = m.length := by
    simp only [slots', Pure.BucketEntry.isFull] at hFull1 hFull2 ⊢; omega
  have hMemEquiv : ∀ (k' v' : BitVec 64),
      (∃ j : Nat, slots[j]? = some (Pure.BucketEntry.full k' v')) ↔
      (∃ j : Nat, slots'[j]? = some (Pure.BucketEntry.full k' v')) := by
    intro k' v'
    constructor
    · rintro ⟨j, hj⟩
      by_cases hji : j = i
      · subst j; rw [hAtSlot] at hj; injection hj with hE; injection hE with hkE hvE; subst hkE; subst hvE
        exact ⟨newI, by rw [show slots' = (slots.set i .empty).set newI (Pure.BucketEntry.full k v) from rfl,
          List.getElem?_set_self (by simp [hSLen]; omega)]⟩
      · have hjNeNew : j ≠ newI := by
          intro hEq; subst hEq; rw [hNewSlotEmp] at hj; cases hj
        exact ⟨j, by rw [show slots' = (slots.set i .empty).set newI (Pure.BucketEntry.full k v) from rfl,
          List.getElem?_set_ne (Ne.symm hjNeNew), List.getElem?_set_ne (Ne.symm hji), hj]⟩
    · rintro ⟨j, hj⟩
      dsimp only [slots'] at hj
      by_cases hjNew : j = newI
      · subst j; rw [List.getElem?_set_self (by simp [hSLen]; omega)] at hj
        injection hj with hE; injection hE with hkE hvE; subst hkE; subst hvE
        exact ⟨i, hAtSlot⟩
      · rw [List.getElem?_set_ne (Ne.symm hjNew)] at hj
        by_cases hji : j = i
        · subst j; rw [List.getElem?_set_self (by omega : i < slots.length)] at hj; cases hj
        · rw [List.getElem?_set_ne (Ne.symm hji)] at hj; exact ⟨j, hj⟩
  have hNdS' : (slots'.filterMap Pure.BucketEntry.key?).Nodup := by
    apply nodup_filterMap_key_of_unique
    intro a b ha hb x haK hbK
    have hGetK : ∀ idx (hidx : idx < slots'.length), slots'[idx].key? = some x →
        ∃ srcIdx : Nat, (srcIdx = if idx = newI then i else idx) ∧ idx ≠ i ∧
          ∃ vx, slots[srcIdx]? = some (Pure.BucketEntry.full x vx) := by
      intro idx hidx hK
      dsimp only [slots'] at hK
      by_cases h1 : idx = newI
      · subst h1; rw [List.getElem_set_self (by simp [hSLen]; omega)] at hK
        simp only [Pure.BucketEntry.key?, Option.some.injEq] at hK; subst hK
        exact ⟨i, by simp, hNe, v, hAtSlot⟩
      · rw [List.getElem_set_ne (Ne.symm h1)] at hK
        by_cases h2 : idx = i
        · subst idx; rw [List.getElem_set_self] at hK
          simp [Pure.BucketEntry.key?] at hK
        · rw [List.getElem_set_ne (Ne.symm h2)] at hK
          have hidx' : idx < slots.length := by simp [slots'] at hidx; exact hidx
          cases hE : slots[idx]'hidx' with
          | empty => simp [hE, Pure.BucketEntry.key?] at hK
          | deleted => simp [hE, Pure.BucketEntry.key?] at hK
          | full kx vx =>
            simp only [hE, Pure.BucketEntry.key?, Option.some.injEq] at hK; subst hK
            exact ⟨idx, by simp [h1], h2, vx, by rw [List.getElem?_eq_getElem hidx', hE]⟩
    obtain ⟨sa, hsaDef, haNeI, va, hsaGet⟩ := hGetK a ha haK
    obtain ⟨sb, hsbDef, hbNeI, vb, hsbGet⟩ := hGetK b hb hbK
    have hEqS := unique_full_idx_of_nodup hNdS hsaGet hsbGet
    rw [hsaDef, hsbDef] at hEqS
    by_cases ha1 : a = newI <;> by_cases hb1 : b = newI <;>
      simp only [ha1, hb1, ↓reduceIte] at hEqS <;> omega
  have hLanePres : ∀ p l,
      (rawGroupLaneByte16 ctrlBytes p l ≠ Pure.TAG_EMPTY ∧
       rawGroupLaneByte16 ctrlBytes p l ≠ Pure.TAG_DELETED) →
      rawGroupLaneByte16 ctrl' p l = rawGroupLaneByte16 ctrlBytes p l := by
    intro p l hNo
    have h1 := rawGroupLaneByte16_set_preserves_placed (idx := newI) (b := Pure.h2Tag k) (Or.inl hNewEmp) hNo
    have hNo1 : rawGroupLaneByte16 (ctrlBytes.set newI (Pure.h2Tag k)) p l ≠ Pure.TAG_EMPTY ∧
                rawGroupLaneByte16 (ctrlBytes.set newI (Pure.h2Tag k)) p l ≠ Pure.TAG_DELETED := by
      rwa [h1]
    have hAtDel1 : (ctrlBytes.set newI (Pure.h2Tag k))[i]? = some Pure.TAG_DELETED := by
      rw [List.getElem?_set_ne hNe]; exact hAtDel
    have h2 := rawGroupLaneByte16_set_preserves_placed (idx := i) (b := Pure.TAG_EMPTY) (Or.inr hAtDel1) hNo1
    rw [show ctrl' = (ctrlBytes.set newI (Pure.h2Tag k)).set i Pure.TAG_EMPTY from rfl, h2, h1]
  refine ⟨hNe, hDrop, hk2, hk30, by omega, by simp [ctrl', hCLen], by simp [slots', hSLen],
    hNdM, hFull', hCap, hNdS', fun k' v' => by rw [hLk k' v', hMemEquiv k' v'], fun j b hj hGet => ?_⟩
  by_cases hji : j = i
  · subst j
    rw [List.getElem?_set_self (by simp [hCLen]; omega)] at hGet; injection hGet with hbEq; subst hbEq
    have hSlotJ : slots'[i]? = some .empty := by
      rw [show slots' = (slots.set i .empty).set newI (Pure.BucketEntry.full k v) from rfl,
        List.getElem?_set_ne hNe, List.getElem?_set_self (by omega : i < slots.length)]
    rw [hSlotJ]
    refine ⟨fun _ => rfl, fun h => False.elim (absurd h (by decide)), fun h _ => False.elim (h rfl)⟩
  · by_cases hjNew : j = newI
    · subst j
      simp only [ctrl', List.getElem?_set_ne (Ne.symm hji),
        List.getElem?_set_self (by omega : newI < ctrlBytes.length), Option.some.injEq] at hGet
      subst hGet
      have hSlotJ : slots'[newI]? = some (Pure.BucketEntry.full k v) := by
        rw [show slots' = (slots.set i .empty).set newI (Pure.BucketEntry.full k v) from rfl,
          List.getElem?_set_self (by simp [hSLen]; omega)]
      rw [hSlotJ]
      refine ⟨fun h => False.elim (h2Tag_ne_empty k h),
        fun h => False.elim (h2Tag_ne_deleted k h), fun _ _ => ⟨k, v, rfl, rfl, ?_⟩⟩
      by_cases hSmall : 2 ^ kPow < 16
      · obtain ⟨st, hSt, ln, hLn, hPad, hHit, hNo⟩ := small_buckets_step0 (k := k) hk2 hSmall hNewLt
        exact ⟨st, hSt, ln, hLn, hPad, hHit, fun s hs l hl => False.elim (hNo s hs l hl)⟩
      · rcases hProbeNew with hSm | ⟨hSt, hLn, hHit, hNoSpec⟩
        · exact False.elim (hSmall hSm)
        · refine ⟨step, hSt, lane, hLn, by simp only [isPadLane16]; omega, hHit, fun s hs l hl => ?_⟩
          rw [hLanePres _ _ (hNoSpec s hs l hl)]; exact hNoSpec s hs l hl
    · simp only [ctrl', List.getElem?_set_ne (Ne.symm hji), List.getElem?_set_ne (Ne.symm hjNew)] at hGet
      have hSlotJ : slots'[j]? = slots[j]? := by
        simp [slots', List.getElem?_set_ne (Ne.symm hjNew), List.getElem?_set_ne (Ne.symm hji)]
      rw [hSlotJ]
      obtain ⟨hE, hD, hP⟩ := hSlot j b hj hGet
      refine ⟨hE, fun hDel => ?_, fun hNeE hNeD => ?_⟩
      · obtain ⟨hle, k', v', hv'⟩ := hD hDel; exact ⟨by omega, k', v', hv'⟩
      · obtain ⟨k', v', hv', hTag', st', hSt', ln', hLn', hPad', hHit', hNoSpec'⟩ := hP hNeE hNeD
        refine ⟨k', v', hv', hTag', st', hSt', ln', hLn', hPad', hHit', fun s hs l hl => ?_⟩
        rw [hLanePres _ _ (hNoSpec' s hs l hl)]; exact hNoSpec' s hs l hl

/-- 5. Swap-with-deleted branch (Block 35). -/
theorem rehashInPlaceInv16_swap_deleted {kPow i newI step lane : Nat} {ctrlBytes : List (BitVec 8)}
    {slots : List Pure.BucketEntry} {m : CliMap} {k v k2 v2 : BitVec 64}
    (hInv : RehashInPlaceInv16 kPow i ctrlBytes slots m)
    (hiLt : i < 2 ^ kPow) (hNewLt : newI < 2 ^ kPow) (hNe : newI ≠ i)
    (hAtDel : ctrlBytes[i]? = some Pure.TAG_DELETED)
    (hAtSlot : slots[i]? = some (Pure.BucketEntry.full k v))
    (hNewDel : ctrlBytes[newI]? = some Pure.TAG_DELETED)
    (hNewSlot : slots[newI]? = some (Pure.BucketEntry.full k2 v2))
    (hProbeNew : 2 ^ kPow < 16 ∨
      (step < 2 ^ kPow ∧ lane < 16 ∧
       (probeGroupPos16 (Pure.fxHash k) (2 ^ kPow) step + lane) % 2 ^ kPow = newI ∧
       ∀ s < step, ∀ l < 16,
         rawGroupLaneByte16 ctrlBytes (probeGroupPos16 (Pure.fxHash k) (2 ^ kPow) s) l ≠ Pure.TAG_EMPTY ∧
         rawGroupLaneByte16 ctrlBytes (probeGroupPos16 (Pure.fxHash k) (2 ^ kPow) s) l ≠ Pure.TAG_DELETED)) :
    let ctrl' := ctrlBytes.set newI (Pure.h2Tag k)
    let slots' := (slots.set i (Pure.BucketEntry.full k2 v2)).set newI (Pure.BucketEntry.full k v)
    unplacedCount16 ctrl' + 1 = unplacedCount16 ctrlBytes ∧
    RehashInPlaceInv16 kPow i ctrl' slots' m := by
  intro ctrl' slots'
  obtain ⟨hk2, hk30, hiLe, hCLen, hSLen, hNdM, hFull, hCap, hNdS, hLk, hSlot⟩ := hInv
  have hDrop := unplacedCount16_set_from_deleted hNewDel (h2Tag_ne_deleted k)
  have hSlotIVal : slots[i]'(by omega) = Pure.BucketEntry.full k v := by
    rw [List.getElem?_eq_getElem (by omega : i < slots.length)] at hAtSlot; exact Option.some.inj hAtSlot
  have hSlotNewVal : slots[newI]'(by omega) = Pure.BucketEntry.full k2 v2 := by
    rw [List.getElem?_eq_getElem (by omega : newI < slots.length)] at hNewSlot; exact Option.some.inj hNewSlot
  have hFull1 := countP_isFull_set slots i (Pure.BucketEntry.full k2 v2) (by omega)
  rw [hSlotIVal] at hFull1
  have hFull2 := countP_isFull_set (slots.set i (Pure.BucketEntry.full k2 v2)) newI
    (Pure.BucketEntry.full k v) (by simp [hSLen]; omega)
  rw [List.getElem_set_ne (Ne.symm hNe), hSlotNewVal] at hFull2
  have hFull' : slots'.countP Pure.BucketEntry.isFull = m.length := by
    simp only [slots', Pure.BucketEntry.isFull] at hFull1 hFull2 ⊢; omega
  have hMemEquiv : ∀ (k' v' : BitVec 64),
      (∃ j : Nat, slots[j]? = some (Pure.BucketEntry.full k' v')) ↔
      (∃ j : Nat, slots'[j]? = some (Pure.BucketEntry.full k' v')) := by
    intro k' v'
    constructor
    · rintro ⟨j, hj⟩
      by_cases hji : j = i
      · subst j; rw [hAtSlot] at hj; injection hj with hE; injection hE with hkE hvE; subst hkE; subst hvE
        exact ⟨newI, by rw [show slots' = (slots.set i (Pure.BucketEntry.full k2 v2)).set newI (Pure.BucketEntry.full k v) from rfl,
          List.getElem?_set_self (by simp [hSLen]; omega)]⟩
      · by_cases hjNew : j = newI
        · subst j; rw [hNewSlot] at hj; injection hj with hE; injection hE with hkE hvE; subst hkE; subst hvE
          exact ⟨i, by rw [show slots' = (slots.set i (Pure.BucketEntry.full k2 v2)).set newI (Pure.BucketEntry.full k v) from rfl,
            List.getElem?_set_ne hNe, List.getElem?_set_self (by omega : i < slots.length)]⟩
        · exact ⟨j, by rw [show slots' = (slots.set i (Pure.BucketEntry.full k2 v2)).set newI (Pure.BucketEntry.full k v) from rfl,
            List.getElem?_set_ne (Ne.symm hjNew), List.getElem?_set_ne (Ne.symm hji), hj]⟩
    · rintro ⟨j, hj⟩
      dsimp only [slots'] at hj
      by_cases hjNew : j = newI
      · subst j; rw [List.getElem?_set_self (by simp [hSLen]; omega)] at hj
        injection hj with hE; injection hE with hkE hvE; subst hkE; subst hvE
        exact ⟨i, hAtSlot⟩
      · rw [List.getElem?_set_ne (Ne.symm hjNew)] at hj
        by_cases hji : j = i
        · subst j; rw [List.getElem?_set_self (by omega : i < slots.length)] at hj
          injection hj with hE; injection hE with hkE hvE; subst hkE; subst hvE
          exact ⟨newI, hNewSlot⟩
        · rw [List.getElem?_set_ne (Ne.symm hji)] at hj; exact ⟨j, hj⟩
  have hNdS' : (slots'.filterMap Pure.BucketEntry.key?).Nodup := by
    apply nodup_filterMap_key_of_unique
    intro a b ha hb x haK hbK
    have hGetK : ∀ idx (hidx : idx < slots'.length), slots'[idx].key? = some x →
        ∃ srcIdx : Nat, (srcIdx = if idx = newI then i else if idx = i then newI else idx) ∧
          ∃ vx, slots[srcIdx]? = some (Pure.BucketEntry.full x vx) := by
      intro idx hidx hK
      dsimp only [slots'] at hK
      by_cases h1 : idx = newI
      · subst h1; rw [List.getElem_set_self (by simp [hSLen]; omega)] at hK
        simp only [Pure.BucketEntry.key?, Option.some.injEq] at hK; subst hK
        exact ⟨i, by simp, v, hAtSlot⟩
      · rw [List.getElem_set_ne (Ne.symm h1)] at hK
        by_cases h2 : idx = i
        · subst idx; rw [List.getElem_set_self] at hK
          simp only [Pure.BucketEntry.key?, Option.some.injEq] at hK; subst hK
          exact ⟨newI, by simp [h1], v2, hNewSlot⟩
        · rw [List.getElem_set_ne (Ne.symm h2)] at hK
          have hidx' : idx < slots.length := by simp [slots'] at hidx; exact hidx
          cases hE : slots[idx]'hidx' with
          | empty => simp [hE, Pure.BucketEntry.key?] at hK
          | deleted => simp [hE, Pure.BucketEntry.key?] at hK
          | full kx vx =>
            simp only [hE, Pure.BucketEntry.key?, Option.some.injEq] at hK; subst hK
            exact ⟨idx, by simp [h1, h2], vx, by rw [List.getElem?_eq_getElem hidx', hE]⟩
    obtain ⟨sa, hsaDef, va, hsaGet⟩ := hGetK a ha haK
    obtain ⟨sb, hsbDef, vb, hsbGet⟩ := hGetK b hb hbK
    have hEqS := unique_full_idx_of_nodup hNdS hsaGet hsbGet
    rw [hsaDef, hsbDef] at hEqS
    by_cases ha1 : a = newI <;> by_cases ha2 : a = i <;>
      by_cases hb1 : b = newI <;> by_cases hb2 : b = i <;> simp_all
  refine ⟨hDrop, hk2, hk30, hiLe, by simp [ctrl', hCLen], by simp [slots', hSLen],
    hNdM, hFull', hCap, hNdS', fun k' v' => by rw [hLk k' v', hMemEquiv k' v'], fun j b hj hGet => ?_⟩
  by_cases hjNew : j = newI
  · subst j
    rw [List.getElem?_set_self (by omega : newI < ctrlBytes.length)] at hGet
    injection hGet with hbEq; subst hbEq
    have hSlotJ : slots'[newI]? = some (Pure.BucketEntry.full k v) := by
      rw [show slots' = (slots.set i (Pure.BucketEntry.full k2 v2)).set newI (Pure.BucketEntry.full k v) from rfl,
        List.getElem?_set_self (by simp [hSLen]; omega)]
    rw [hSlotJ]
    refine ⟨fun h => False.elim (h2Tag_ne_empty k h),
      fun h => False.elim (h2Tag_ne_deleted k h), fun _ _ => ⟨k, v, rfl, rfl, ?_⟩⟩
    by_cases hSmall : 2 ^ kPow < 16
    · obtain ⟨st, hSt, ln, hLn, hPad, hHit, hNo⟩ := small_buckets_step0 (k := k) hk2 hSmall hNewLt
      exact ⟨st, hSt, ln, hLn, hPad, hHit, fun s hs l hl => False.elim (hNo s hs l hl)⟩
    · rcases hProbeNew with hSm | ⟨hSt, hLn, hHit, hNoSpec⟩
      · exact False.elim (hSmall hSm)
      · refine ⟨step, hSt, lane, hLn, by simp only [isPadLane16]; omega, hHit, fun s hs l hl => ?_⟩
        rw [rawGroupLaneByte16_set_preserves_placed (Or.inr hNewDel) (hNoSpec s hs l hl)]
        exact hNoSpec s hs l hl
  · by_cases hji : j = i
    · subst j
      simp only [ctrl', List.getElem?_set_ne hNe, hAtDel, Option.some.injEq] at hGet; subst hGet
      have hSlotJ : slots'[i]? = some (Pure.BucketEntry.full k2 v2) := by
        rw [show slots' = (slots.set i (Pure.BucketEntry.full k2 v2)).set newI (Pure.BucketEntry.full k v) from rfl,
          List.getElem?_set_ne hNe, List.getElem?_set_self (by omega : i < slots.length)]
      rw [hSlotJ]
      refine ⟨fun h => False.elim (absurd h (by decide)),
        fun _ => ⟨Nat.le_refl _, k2, v2, rfl⟩,
        fun _ h => False.elim (h rfl)⟩
    · simp only [ctrl', List.getElem?_set_ne (Ne.symm hjNew)] at hGet
      have hSlotJ : slots'[j]? = slots[j]? := by
        simp [slots', List.getElem?_set_ne (Ne.symm hjNew), List.getElem?_set_ne (Ne.symm hji)]
      rw [hSlotJ]
      obtain ⟨hE, hD, hP⟩ := hSlot j b hj hGet
      refine ⟨hE, hD, fun hNeE hNeD => ?_⟩
      obtain ⟨k', v', hv', hTag', st', hSt', ln', hLn', hPad', hHit', hNoSpec'⟩ := hP hNeE hNeD
      refine ⟨k', v', hv', hTag', st', hSt', ln', hLn', hPad', hHit', fun s hs l hl => ?_⟩
      rw [rawGroupLaneByte16_set_preserves_placed (Or.inr hNewDel) (hNoSpec' s hs l hl)]
      exact hNoSpec' s hs l hl

/-- 6. Finish (`i = 2^kPow`): zero `TAG_DELETED` remain, `ctrlBytes = slots.map ctrlByte`,
    and `SwissTableInv16 slots (fullCapacity (2^kPow) - m.length) m.length ∧ RefinesAssocMap slots m`. -/
theorem rehashInPlaceInv16_finish {kPow : Nat} {ctrlBytes : List (BitVec 8)}
    {slots : List Pure.BucketEntry} {m : CliMap}
    (hInv : RehashInPlaceInv16 kPow (2 ^ kPow) ctrlBytes slots m) :
    ctrlBytes = slots.map Pure.BucketEntry.ctrlByte ∧
    slots.countP Pure.BucketEntry.isDeleted = 0 ∧
    SwissTableInv16 slots (fullCapacity (2 ^ kPow) - m.length) m.length ∧
    Pure.RefinesAssocMap slots m := by
  obtain ⟨hk2, hk30, _, hCLen, hSLen, hNdM, hFull, hCap, hNdS, hLk, hSlot⟩ := hInv
  have hCtrlEq : ctrlBytes = slots.map Pure.BucketEntry.ctrlByte := by
    apply List.ext_getElem (by simp [hCLen, hSLen])
    intro j hj1 hj2
    have hj : j < 2 ^ kPow := by omega
    rw [List.getElem_map]
    have hGetC : ctrlBytes[j]? = some (ctrlBytes[j]'hj1) := List.getElem?_eq_getElem hj1
    have hGetS : slots[j]? = some (slots[j]'(by omega)) := List.getElem?_eq_getElem (by omega)
    obtain ⟨hE, hD, hP⟩ := hSlot j _ hj hGetC
    by_cases hEmp : ctrlBytes[j]'hj1 = Pure.TAG_EMPTY
    · have hs := hE hEmp; rw [hGetS] at hs; injection hs with hsEq; rw [hEmp, hsEq]; rfl
    · by_cases hDel : ctrlBytes[j]'hj1 = Pure.TAG_DELETED
      · obtain ⟨hle, _⟩ := hD hDel; omega
      · obtain ⟨k, v, hv, hTag, _⟩ := hP hEmp hDel
        rw [hGetS] at hv; injection hv with hsEq; rw [hsEq, hTag]; rfl
  have hNoDel : slots.countP Pure.BucketEntry.isDeleted = 0 := by
    rw [List.countP_eq_zero]
    intro e heMem
    obtain ⟨j, hjLt, rfl⟩ := List.mem_iff_getElem.mp heMem
    have hj : j < 2 ^ kPow := by omega
    have hGetC : ctrlBytes[j]? = some (ctrlBytes[j]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have hGetS : slots[j]? = some (slots[j]'hjLt) := List.getElem?_eq_getElem hjLt
    obtain ⟨hE, hD, hP⟩ := hSlot j _ hj hGetC
    by_cases hEmp : ctrlBytes[j]'(by omega) = Pure.TAG_EMPTY
    · have hs := hE hEmp; rw [hGetS] at hs; injection hs with hsEq; rw [hsEq]; simp [Pure.BucketEntry.isDeleted]
    · by_cases hDel : ctrlBytes[j]'(by omega) = Pure.TAG_DELETED
      · obtain ⟨hle, _⟩ := hD hDel; omega
      · obtain ⟨k, v, hv, _, _⟩ := hP hEmp hDel
        rw [hGetS] at hv; injection hv with hsEq; rw [hsEq]; simp [Pure.BucketEntry.isDeleted]
  have hLaneEq : ∀ pos l, rawGroupLaneByte16 ctrlBytes pos l = groupLaneByte16 slots pos l := by
    intro pos l
    unfold rawGroupLaneByte16 groupLaneByte16
    rw [hCtrlEq, List.length_map]
    dsimp only; split
    · rfl
    · rw [List.getElem?_map]
  refine ⟨hCtrlEq, hNoDel, Or.inr ⟨kPow, hk2, hk30, hSLen, hFull.symm, by omega, hNdS, ?_⟩,
    hNdM, hFull, hLk⟩
  intro j k v hGet
  have hj : j < 2 ^ kPow := by
    by_cases h : j < slots.length
    · omega
    · rw [List.getElem?_eq_none (by omega)] at hGet; cases hGet
  have hGetC : ctrlBytes[j]? = some (ctrlBytes[j]'(by omega)) := List.getElem?_eq_getElem (by omega)
  obtain ⟨hE, hD, hP⟩ := hSlot j _ hj hGetC
  have hNeE : ctrlBytes[j]'(by omega) ≠ Pure.TAG_EMPTY := by
    intro hEmp; have hs := hE hEmp; rw [hGet] at hs; cases hs
  have hNeD : ctrlBytes[j]'(by omega) ≠ Pure.TAG_DELETED := by
    intro hDel; obtain ⟨hle, _⟩ := hD hDel; omega
  obtain ⟨k', v', hv', _, st, hSt, ln, hLn, hPad, hHit, hNoSpec⟩ := hP hNeE hNeD
  rw [hGet] at hv'; injection hv' with hEq; injection hEq with hkEq hvEq; subst hkEq; subst hvEq
  refine ⟨st, by omega, ln, hLn, by simpa [hSLen] using hPad, by simpa [hSLen] using hHit,
    fun s hs l hl hEmp => (hNoSpec s hs l hl).1 (by rw [hLaneEq, ← hSLen]; exact hEmp)⟩

end CaseStudies.Hashbrown.X86
