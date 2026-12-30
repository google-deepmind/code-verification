/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Pure
public import CaseStudies.Hashbrown.Proofs.Pure.Defs

/-!
# Pure 16-Byte SSE2 `SwissTable` Geometry & Invariant (`CaseStudies.Hashbrown.Proofs.X86.SwissTable16`)

Pure mathematical theory for `hashbrown` v0.17.1 on x86-64 SSE2 (`Group::WIDTH = 16`, `__m128i`
control groups), reusing all ISA-independent definitions (`FX_SEED`, `fxState`, `fxHash`, `h2Tag`,
`TAG_EMPTY`, `TAG_DELETED`, `BucketEntry`, `fullCapacity`, `capacityToBuckets`, `assocLookup`,
`RefinesAssocMap`) verbatim from `CaseStudies.Hashbrown.Proofs.Pure.Defs`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.X86

open CaseStudies.Hashbrown.Pure

/-! ## 1. 16-Byte SSE2 Control-Group Geometry -/

/-- `Group::WIDTH` on x86-64 SSE2 in `hashbrown` v0.17.1 (`16`-byte `__m128i` groups). -/
@[expose] def GROUP_WIDTH_SSE2 : Nat := 16

/-- Exact allocation byte size `16 * buckets + buckets + 16 = 17 * buckets + 16` for an allocated
    x86-64 `RawTable<(u64, u64)>` (`buckets = 2^k ≥ 4`, alignment `16`). -/
@[expose] def tableAllocBytes16 (buckets : Nat) : Nat :=
  17 * buckets + 16

/-- Exact `(buckets + 16)`-byte control slice `[ctrl, ctrl + buckets + 16)` maintained by
    `memset(ctrl, 0xff, buckets + 16)` and `set_ctrl(idx, b)` (`ctrl[idx] = b` and
    `ctrl[((idx - 16) & bucket_mask) + 16] = b`):
    - `buckets = 4`: `primary` (`[0..4)`) ++ `[0xff; 12]` (`[4..16)`) ++ `primary` (`[16..20)`),
    - `buckets = 8`: `primary` (`[0..8)`) ++ `[0xff; 8]` (`[8..16)`) ++ `primary` (`[16..24)`),
    - `buckets ≥ 16`: `primary` (`[0..buckets)`) ++ `primary.take 16` (`[buckets..buckets+16)`). -/
@[expose] def mirrorCtrlBytes16 (buckets : Nat) (primary : List (BitVec 8)) : List (BitVec 8) :=
  if buckets = 4 then
    primary ++ List.replicate 12 TAG_EMPTY ++ primary
  else if buckets = 8 then
    primary ++ List.replicate 8 TAG_EMPTY ++ primary
  else
    primary ++ primary.take 16

/-- Starting index of the `step`-th 16-byte probe group (`0, 16, 48, 96, ...`) in a table of size
    `buckets = 2^k`: `(hash.toNat + 8 * step * (step + 1)) % buckets`. -/
@[expose] def probeGroupPos16 (hash : BitVec 64) (buckets step : Nat) : Nat :=
  (hash.toNat + 8 * step * (step + 1)) % buckets

/-- Whether lane `lane < 16` of the 16-byte group starting at `pos < buckets` reads the static
    `TAG_EMPTY` padding gap `[buckets..16)` (only possible when `buckets ∈ {4, 8}`). -/
@[expose] def isPadLane16 (buckets pos lane : Nat) : Prop :=
  buckets < 16 ∧ buckets ≤ pos + lane ∧ pos + lane < 16

/-- Control byte read at lane `lane < 16` of the 16-byte group starting at `pos < buckets` in
    `mirrorCtrlBytes16 buckets (entries.map BucketEntry.ctrlByte)`. -/
@[expose] def groupLaneByte16 (entries : List BucketEntry) (pos lane : Nat) : BitVec 8 :=
  let buckets := entries.length
  if buckets < 16 ∧ buckets ≤ pos + lane ∧ pos + lane < 16 then
    TAG_EMPTY
  else
    (entries[(pos + lane) % buckets]?.map BucketEntry.ctrlByte).getD TAG_EMPTY

/-- Mirror write offset `((idx - 16) & (buckets - 1)) + 16` used by `set_ctrl` on x86-64 SSE2. -/
@[expose] def mirrorWriteOffset16 (buckets idx : Nat) : Nat :=
  ((idx + buckets - 16 % buckets) % buckets) + 16

/-- Group-before offset `(idx - 16) & (buckets - 1)` used by `remove` on x86-64 SSE2. -/
@[expose] def groupBeforeOffset16 (buckets idx : Nat) : Nat :=
  (idx + buckets - 16 % buckets) % buckets

/-- Pure data-structure invariant for x86-64 SSE2 `RawTable<(u64, u64)>` (`Group::WIDTH = 16`). -/
@[expose] def SwissTableInv16 (entries : List BucketEntry) (growthLeft items : Nat) : Prop :=
  (entries = [] ∧ growthLeft = 0 ∧ items = 0) ∨
  (∃ k : Nat, 2 ≤ k ∧ k ≤ 30 ∧
    entries.length = 2 ^ k ∧
    items = entries.countP BucketEntry.isFull ∧
    items + entries.countP BucketEntry.isDeleted + growthLeft = fullCapacity (2 ^ k) ∧
    (entries.filterMap BucketEntry.key?).Nodup ∧
    ∀ idx : Nat, ∀ key val : BitVec 64,
      entries[idx]? = some (.full key val) →
      ∃ step < entries.length, ∃ lane < 16,
        ¬ isPadLane16 entries.length (probeGroupPos16 (fxHash key) entries.length step) lane ∧
        (probeGroupPos16 (fxHash key) entries.length step + lane) % entries.length = idx ∧
        ∀ s < step, ∀ l < 16,
          groupLaneByte16 entries (probeGroupPos16 (fxHash key) entries.length s) l ≠ TAG_EMPTY)

/-! ## 2. Basic Properties & Invariant Preservation -/

theorem SwissTableInv16_empty : SwissTableInv16 [] 0 0 :=
  Or.inl ⟨rfl, rfl, rfl⟩

theorem SwissTableInv16_init : SwissTableInv16 [] 0 0 :=
  SwissTableInv16_empty

theorem mirrorCtrlBytes16_length {buckets : Nat} {primary : List (BitVec 8)}
    (hp : primary.length = buckets) (hb : buckets = 4 ∨ buckets = 8 ∨ 16 ≤ buckets) :
    (mirrorCtrlBytes16 buckets primary).length = buckets + 16 := by
  unfold mirrorCtrlBytes16
  rcases hb with rfl | rfl | h16
  · simp [hp]
  · simp [hp]
  · have h4 : buckets ≠ 4 := by omega
    have h8 : buckets ≠ 8 := by omega
    simp [h4, h8, hp]; omega

private theorem replicate_append_x86 {α : Type _} :
    ∀ (m n : Nat) (x : α), List.replicate m x ++ List.replicate n x = List.replicate (m + n) x
  | 0, _, _ => by simp
  | m + 1, n, x => by
    rw [List.replicate_succ, Nat.succ_add, List.replicate_succ, List.cons_append,
        replicate_append_x86 m n x]

theorem mirrorCtrlBytes16_replicate_empty {buckets : Nat}
    (hb : buckets = 4 ∨ buckets = 8 ∨ 16 ≤ buckets) :
    mirrorCtrlBytes16 buckets (List.replicate buckets TAG_EMPTY) =
      List.replicate (buckets + 16) TAG_EMPTY := by
  unfold mirrorCtrlBytes16
  rcases hb with rfl | rfl | h16
  · decide
  · decide
  · have h4 : buckets ≠ 4 := by omega
    have h8 : buckets ≠ 8 := by omega
    simp only [h4, h8, ↓reduceIte, List.take_replicate, Nat.min_eq_left h16]
    exact replicate_append_x86 buckets 16 TAG_EMPTY

theorem pow2_ge_four_cases {k : Nat} (hk2 : 2 ≤ k) :
    2 ^ k = 4 ∨ 2 ^ k = 8 ∨ 16 ≤ 2 ^ k := by
  by_cases h2 : k = 2
  · left; subst h2; rfl
  · by_cases h3 : k = 3
    · right; left; subst h3; rfl
    · right; right
      have h4 : 4 ≤ k := by omega
      exact Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) h4)

theorem fullCapacity_of_buckets_x86 {k : Nat} (hk2 : 2 ≤ k) :
    fullCapacity (2 ^ k) =
      if 2 ^ k < 9 then 2 ^ k - 1 else (2 ^ k / 8) * 8 - (2 ^ k / 8) := by
  unfold fullCapacity
  have hge4 : 4 ≤ 2 ^ k := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hk2)
  by_cases hlt9 : 2 ^ k < 9
  · have hle8 : 2 ^ k ≤ 8 := by omega
    simp [hle8, hlt9]
  · have hne0 : 2 ^ k ≠ 0 := by omega
    have hnle8 : ¬ (2 ^ k ≤ 8) := by omega
    simp only [hne0, hnle8, hlt9, ↓reduceIte]
    omega

theorem SwissTableInv16_replicate_empty {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    SwissTableInv16 (List.replicate (2 ^ k) .empty) (fullCapacity (2 ^ k)) 0 := by
  right
  refine ⟨k, hk2, hk30, List.length_replicate, ?_, ?_, ?_, ?_⟩
  · simp [List.countP_replicate, BucketEntry.isFull]
  · simp [List.countP_replicate, BucketEntry.isDeleted]
  · have hfm : (List.replicate (2 ^ k) BucketEntry.empty).filterMap BucketEntry.key? = [] := by
      induction (2 ^ k) with
      | zero => rfl
      | succ n _ => simp [List.replicate_succ, BucketEntry.key?]
    rw [hfm]; exact List.nodup_nil
  · intro idx key val hget
    rw [List.getElem?_replicate] at hget
    split at hget <;> simp at hget

theorem RefinesAssocMap_replicate_empty (n : Nat) :
    RefinesAssocMap (List.replicate n .empty) [] := by
  refine ⟨List.nodup_nil, ?_, ?_⟩
  · simp [List.countP_replicate, BucketEntry.isFull]
  · intro k v
    constructor
    · intro hv; simp [assocLookup] at hv
    · rintro ⟨idx, hget⟩
      rw [List.getElem?_replicate] at hget
      split at hget <;> simp at hget

theorem SwissTableInv16_items_eq_length {entries : List BucketEntry} {growthLeft items : Nat}
    {m : List (BitVec 64 × BitVec 64)}
    (hInv : SwissTableInv16 entries growthLeft items)
    (hRef : RefinesAssocMap entries m) :
    items = m.length := by
  rcases hInv with ⟨rfl, _, rfl⟩ | ⟨_, _, _, _, hItems, _, _, _⟩
  · have h0 := hRef.2.1
    simp at h0; exact h0
  · rw [hItems, hRef.2.1]

theorem SwissTableInv16_buckets_zero_iff {entries : List BucketEntry} {growthLeft items : Nat}
    (hInv : SwissTableInv16 entries growthLeft items) :
    entries = [] ↔ entries.length = 0 := by
  constructor
  · intro h; subst h; rfl
  · exact List.eq_nil_of_length_eq_zero

theorem SwissTableInv16_items_zero_of_empty {entries : List BucketEntry} {growthLeft items : Nat}
    (hInv : SwissTableInv16 entries growthLeft items) (hNil : entries = []) :
    growthLeft = 0 ∧ items = 0 := by
  subst hNil
  rcases hInv with ⟨_, hg, hi⟩ | ⟨k, hk2, _, hlen, _, _, _, _⟩
  · exact ⟨hg, hi⟩
  · have h4 : 4 ≤ 2 ^ k := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hk2)
    simp at hlen; omega

theorem SwissTableInv16_clear_empty_items {entries : List BucketEntry} {growthLeft : Nat}
    {m : List (BitVec 64 × BitVec 64)}
    (hInv : SwissTableInv16 entries growthLeft 0) (hRef : RefinesAssocMap entries m) :
    m = [] := by
  have hLen := SwissTableInv16_items_eq_length hInv hRef
  exact List.eq_nil_of_length_eq_zero hLen.symm

theorem mirrorCtrlBytes16_getElem_groupLaneByte16 {entries : List BucketEntry} {pos lane : Nat}
    (hb : entries.length = 4 ∨ entries.length = 8 ∨ 16 ≤ entries.length)
    (hpos : pos < entries.length) (hlane : lane < 16) :
    (mirrorCtrlBytes16 entries.length (entries.map BucketEntry.ctrlByte))[pos + lane]'(by
      rw [mirrorCtrlBytes16_length (List.length_map _) hb]; omega) =
      groupLaneByte16 entries pos lane := by
  unfold mirrorCtrlBytes16 groupLaneByte16
  rcases hb with hb4 | hb8 | hb16
  · simp only [hb4, ↓reduceIte]
    have h4 : (4 : Nat) < 16 := by decide
    by_cases hlt4 : pos + lane < 4
    · have hnot : ¬ (4 < 16 ∧ 4 ≤ pos + lane ∧ pos + lane < 16) := by omega
      simp only [hnot, ↓reduceIte]
      rw [List.getElem_append_left (by simp [hb4]; omega)]
      rw [List.getElem_append_left (by simp [hb4]; omega)]
      rw [List.getElem_map]
      have hmod : (pos + lane) % 4 = pos + lane := Nat.mod_eq_of_lt hlt4
      simp [hmod, List.getElem?_eq_getElem (by omega : pos + lane < entries.length)]
    · by_cases hlt16 : pos + lane < 16
      · have hpad : 4 < 16 ∧ 4 ≤ pos + lane ∧ pos + lane < 16 := by omega
        simp only [hpad, and_self, ↓reduceIte]
        rw [List.getElem_append_left (by simp [hb4]; omega)]
        rw [List.getElem_append_right (by simp [hb4]; omega)]
        exact List.getElem_replicate _
      · have hnot : ¬ (4 < 16 ∧ 4 ≤ pos + lane ∧ pos + lane < 16) := by omega
        simp only [hnot, ↓reduceIte]
        rw [List.getElem_append_right (by simp [hb4]; omega)]
        have hidx : pos + lane - (entries.map BucketEntry.ctrlByte ++ List.replicate 12 TAG_EMPTY).length =
            pos + lane - 16 := by simp [hb4]
        simp only [hidx, List.getElem_map]
        have hmod : (pos + lane) % 4 = pos + lane - 16 := by omega
        simp [hmod, List.getElem?_eq_getElem (by omega : pos + lane - 16 < entries.length)]
  · simp only [hb8, (by decide : (8 : Nat) ≠ 4), ↓reduceIte]
    by_cases hlt8 : pos + lane < 8
    · have hnot : ¬ (8 < 16 ∧ 8 ≤ pos + lane ∧ pos + lane < 16) := by omega
      simp only [hnot, ↓reduceIte]
      rw [List.getElem_append_left (by simp [hb8]; omega)]
      rw [List.getElem_append_left (by simp [hb8]; omega)]
      rw [List.getElem_map]
      have hmod : (pos + lane) % 8 = pos + lane := Nat.mod_eq_of_lt hlt8
      simp [hmod, List.getElem?_eq_getElem (by omega : pos + lane < entries.length)]
    · by_cases hlt16 : pos + lane < 16
      · have hpad : 8 < 16 ∧ 8 ≤ pos + lane ∧ pos + lane < 16 := by omega
        simp only [hpad, and_self, ↓reduceIte]
        rw [List.getElem_append_left (by simp [hb8]; omega)]
        rw [List.getElem_append_right (by simp [hb8]; omega)]
        exact List.getElem_replicate _
      · have hnot : ¬ (8 < 16 ∧ 8 ≤ pos + lane ∧ pos + lane < 16) := by omega
        simp only [hnot, ↓reduceIte]
        rw [List.getElem_append_right (by simp [hb8]; omega)]
        have hidx : pos + lane - (entries.map BucketEntry.ctrlByte ++ List.replicate 8 TAG_EMPTY).length =
            pos + lane - 16 := by simp [hb8]
        simp only [hidx, List.getElem_map]
        have hmod : (pos + lane) % 8 = pos + lane - 16 := by omega
        simp [hmod, List.getElem?_eq_getElem (by omega : pos + lane - 16 < entries.length)]
  · have hne4 : entries.length ≠ 4 := by omega
    have hne8 : entries.length ≠ 8 := by omega
    have hnlt16 : ¬ (entries.length < 16 ∧ entries.length ≤ pos + lane ∧ pos + lane < 16) := by omega
    simp only [hne4, hne8, hnlt16, ↓reduceIte]
    by_cases hlt : pos + lane < entries.length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_map]
      have hmod : (pos + lane) % entries.length = pos + lane := Nat.mod_eq_of_lt hlt
      simp [hmod, List.getElem?_eq_getElem hlt]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.getElem_take, List.getElem_map]
      have hmod : (pos + lane) % entries.length = pos + lane - entries.length := by
        have hsub : pos + lane = (pos + lane - entries.length) + entries.length := by omega
        conv => lhs; rw [hsub]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp [hmod, List.getElem?_eq_getElem (by omega : pos + lane - entries.length < entries.length)]

/-! ## 3. Exact `capacityToBuckets` / `hashbrown_with_capacity` Hardware Equivalence (`bsr`) -/

/-- Exact `bsr` / `(cap * 8) / 7` bit-arithmetic helper for `capacity_to_buckets(cap)` on x86-64:
    for `cap ≤ 4096` (actually all `cap < 2^28`), `capacityToBuckets cap` is either `0` (`cap = 0`)
    or `2^k` with `2 ≤ k ≤ 30` and `cap ≤ fullCapacity (2^k)`. -/
theorem capacityToBuckets_spec_x86 {cap : Nat} (hcap : cap ≤ 7 * 2 ^ 27) :
    (cap = 0 ∧ capacityToBuckets cap = 0) ∨
    (∃ k : Nat, 2 ≤ k ∧ k ≤ 30 ∧ capacityToBuckets cap = 2 ^ k ∧
      cap ≤ fullCapacity (2 ^ k)) := by
  by_cases h0 : cap = 0
  · left; exact ⟨h0, by simp [capacityToBuckets, h0]⟩
  · right
    by_cases h4 : cap < 4
    · refine ⟨2, by omega, by omega, by simp [capacityToBuckets, h0, h4], by simp [fullCapacity]; omega⟩
    · by_cases h8 : cap < 8
      · refine ⟨3, by omega, by omega, by simp [capacityToBuckets, h0, h4, h8], by simp [fullCapacity]; omega⟩
      · by_cases h15 : cap < 15
        · refine ⟨4, by omega, by omega, by simp [capacityToBuckets, h0, h4, h8, h15], by simp [fullCapacity]; omega⟩
        · have hge15 : 15 ≤ cap := by omega
          have hstep : ∀ (fuel j : Nat), 5 ≤ j → j + fuel ≤ 30 →
              cap ≤ (2 ^ (j + fuel) / 8) * 7 →
              ∃ k, j ≤ k ∧ k ≤ j + fuel ∧
                nextPow2BucketsAux fuel (2 ^ j) cap = 2 ^ k ∧
                cap ≤ fullCapacity (2 ^ k) := by
            intro fuel
            induction fuel with
            | zero =>
              intro j hj _ hle
              refine ⟨j, Nat.le_refl _, Nat.le_refl _, rfl, ?_⟩
              unfold fullCapacity
              have hgt8 : 8 < 2 ^ j := Nat.lt_of_lt_of_le (by decide : 8 < 2 ^ 5) (Nat.pow_le_pow_right (by omega) hj)
              simp only [show 2 ^ j ≠ 0 by omega, show ¬ (2 ^ j ≤ 8) by omega, ↓reduceIte]
              simpa using hle
            | succ f ih =>
              intro j hj hjf hle
              simp only [nextPow2BucketsAux]
              split
              · rename_i hok
                refine ⟨j, Nat.le_refl _, by omega, rfl, ?_⟩
                unfold fullCapacity
                have hgt8 : 8 < 2 ^ j := Nat.lt_of_lt_of_le (by decide : 8 < 2 ^ 5) (Nat.pow_le_pow_right (by omega) hj)
                simp only [show 2 ^ j ≠ 0 by omega, show ¬ (2 ^ j ≤ 8) by omega, ↓reduceIte]
                exact hok
              · have hpow : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
                rw [hpow]
                have ⟨k, hjk, hkf, hEq, hCap⟩ := ih (j + 1) (by omega) (by omega) (by
                  rw [show j + 1 + f = j + (f + 1) by omega]; exact hle)
                exact ⟨k, by omega, by omega, hEq, hCap⟩
          have ⟨k, hk5, hk30, hEq, hCap⟩ := hstep 25 5 (Nat.le_refl _) (by omega) (by
            have : 2 ^ (5 + 25) / 8 = 2 ^ 27 := by decide
            omega)
          refine ⟨k, by omega, by omega, ?_, hCap⟩
          have h32 : (32 : Nat) = 2 ^ 5 := rfl
          simp only [capacityToBuckets, h0, h4, h8, h15, ↓reduceIte]
          -- nextPow2BucketsAux 30 32 cap = nextPow2BucketsAux 25 32 cap since cap ≤ (2^30/8)*7
          have hFuelEq : ∀ (f1 f2 a : Nat), f1 ≤ f2 →
              (∃ k', k' ≤ f1 ∧ cap ≤ (2 ^ k' * a / 8) * 7) →
              nextPow2BucketsAux f1 a cap = nextPow2BucketsAux f2 a cap := by
            intro f1
            induction f1 with
            | zero =>
              intro f2 a _ ⟨k', hk', hle⟩
              have hk0 : k' = 0 := by omega
              subst hk0
              cases f2 with
              | zero => rfl
              | succ f2' =>
                simp only [nextPow2BucketsAux]
                have : cap ≤ (a / 8) * 7 := by simpa using hle
                simp [this]
            | succ f1' ih1 =>
              intro f2 a hleF ⟨k', hk', hle⟩
              cases f2 with
              | zero => omega
              | succ f2' =>
                simp only [nextPow2BucketsAux]
                split
                · rfl
                · rename_i hnot
                  cases k' with
                  | zero =>
                    exfalso; exact hnot (by simpa using hle)
                  | succ k'' =>
                    apply ih1 f2' (2 * a) (by omega)
                    refine ⟨k'', by omega, ?_⟩
                    have hmul : 2 ^ (k'' + 1) * a = 2 ^ k'' * (2 * a) := by
                      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 a]
                    rwa [← hmul]
          have hEq30 : nextPow2BucketsAux 25 (2 ^ 5) cap = nextPow2BucketsAux 30 (2 ^ 5) cap :=
            hFuelEq 25 30 (2 ^ 5) (by omega) ⟨25, Nat.le_refl _, by
              have : 2 ^ 25 * 2 ^ 5 / 8 = 2 ^ 27 := by decide
              omega⟩
          rw [h32, ← hEq30, hEq]

end CaseStudies.Hashbrown.X86
