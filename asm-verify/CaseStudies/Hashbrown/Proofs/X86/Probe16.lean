/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.Simd

/-!
# Shared 16-Byte SSE2 Probe Geometry & Lookup Soundness (`CaseStudies.Hashbrown.Proofs.X86.Probe16`)

Self-contained pure 16-byte SSE2 SwissTable probe-sequence lemmas shared by `ContainsKey`, `Get`,
`Remove`, `ReserveRehash`, and `Insert`:
- Triangular probe recurrence (`probeGroupPos16_zero`, `probeGroupPos16_succ_bv`),
- Guaranteed empty-group termination (`SwissTableInv16_first_empty_group`),
- Tag-match entry classification (`entry_full_of_groupLaneByte16_eq_h2Tag`),
- Lookup hit/miss soundness (`lookup16_hit_sound`, `lookup16_miss_sound`),
- Bucket slot address arithmetic (`bucketSlotAddr_x86_key`, `bucketSlotAddr_x86_val`).
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.X86

open CaseStudies.Hashbrown.Pure

/-! ## 1. Self-Contained `Nat` & Bitmask Helpers -/

@[expose] def triNum16 (s : Nat) : Nat := s * (s + 1) / 2

theorem two_mul_triNum16 (s : Nat) : 2 * triNum16 s = s * (s + 1) := by
  unfold triNum16
  have hEven : 2 ∣ s * (s + 1) := by
    by_cases h : s % 2 = 0
    · refine ⟨(s / 2) * (s + 1), ?_⟩
      have hs : s = 2 * (s / 2) := by omega
      calc s * (s + 1) = (2 * (s / 2)) * (s + 1) := congrArg (· * (s + 1)) hs
        _ = 2 * ((s / 2) * (s + 1)) := Nat.mul_assoc _ _ _
    · refine ⟨s * ((s + 1) / 2), ?_⟩
      have hs : s + 1 = 2 * ((s + 1) / 2) := by omega
      calc s * (s + 1) = s * (2 * ((s + 1) / 2)) := congrArg (s * ·) hs
        _ = 2 * (s * ((s + 1) / 2)) := Nat.mul_left_comm _ _ _
  exact Nat.mul_div_cancel' hEven

theorem triNum16_succ (s : Nat) : triNum16 (s + 1) = triNum16 s + (s + 1) := by
  have h1 := two_mul_triNum16 (s + 1)
  have h2 := two_mul_triNum16 s
  have h3 : (s + 1) * (s + 1 + 1) = s * (s + 1) + 2 * (s + 1) := by
    rw [show s + 1 + 1 = s + 2 by omega, Nat.mul_add, Nat.mul_comm (s + 1) s, Nat.mul_comm (s + 1) 2]
  omega

private theorem triNum16_mirror (s a : Nat) :
    triNum16 (s + 2 * a + 1) = triNum16 s + (s + a + 1) * (2 * a + 1) := by
  have h1 := two_mul_triNum16 (s + 2 * a + 1)
  have h2 := two_mul_triNum16 s
  have h3 : (s + 2 * a + 1) * (s + 2 * a + 1 + 1) =
      s * (s + 1) + 2 * ((s + a + 1) * (2 * a + 1)) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    have hc1 : a * s = s * a := Nat.mul_comm a s
    have hc2 : (2 * a) * s = 2 * (s * a) := by rw [Nat.mul_assoc, hc1]
    have hc3 : s * (2 * a) = 2 * (s * a) := by rw [← Nat.mul_assoc, Nat.mul_comm s 2, Nat.mul_assoc]
    have hc4 : (2 * a) * (2 * a) = 4 * (a * a) := by
      calc (2 * a) * (2 * a) = 2 * (a * (2 * a)) := Nat.mul_assoc _ _ _
        _ = 2 * (2 * (a * a)) := by rw [Nat.mul_left_comm a 2 a]
        _ = 4 * (a * a) := by rw [← Nat.mul_assoc]
    have hc5 : 2 * (a * (2 * a)) = 4 * (a * a) := by
      rw [Nat.mul_left_comm a 2 a, ← Nat.mul_assoc]
    have hc6 : 2 * (s * (2 * a)) = 4 * (s * a) := by
      rw [hc3, ← Nat.mul_assoc]
    omega
  omega

private theorem mod_two_mul16 (x P : Nat) (hP : 0 < P) :
    x % (2 * P) = (x / P) % 2 * P + x % P := by
  have hdiv : x = (x / P / 2) * (2 * P) + ((x / P) % 2 * P + x % P) := by
    have h1 := Nat.div_add_mod x P
    have h2 := Nat.div_add_mod (x / P) 2
    have h3 : P * (x / P) = P * (2 * (x / P / 2)) + P * ((x / P) % 2) := by
      rw [← Nat.mul_add, h2]
    have h4 : P * (2 * (x / P / 2)) = (x / P / 2) * (2 * P) := by
      rw [← Nat.mul_assoc, Nat.mul_comm P 2, Nat.mul_comm (2 * P)]
    calc x = P * (x / P) + x % P := h1.symm
      _ = (P * (2 * (x / P / 2)) + P * ((x / P) % 2)) + x % P := by rw [h3]
      _ = ((x / P / 2) * (2 * P) + (x / P) % 2 * P) + x % P := by rw [h4, Nat.mul_comm P]
      _ = (x / P / 2) * (2 * P) + ((x / P) % 2 * P + x % P) := Nat.add_assoc _ _ _
  have hlt : (x / P) % 2 * P + x % P < 2 * P := by
    have hm1 : (x / P) % 2 ≤ 1 := by omega
    have hm2 : x % P < P := Nat.mod_lt x hP
    have hle : (x / P) % 2 * P ≤ 1 * P := Nat.mul_le_mul_right P hm1
    omega
  conv => lhs; rw [hdiv]
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]

theorem triNum16_surj_mod_pow2 :
    ∀ (n r : Nat), ∃ s : Nat, s < 2 ^ n ∧ triNum16 s % 2 ^ n = r % 2 ^ n
  | 0, r => ⟨0, by omega, by simp [Nat.mod_one]⟩
  | n + 1, r => by
    obtain ⟨s₀, hs₀, hmod₀⟩ := triNum16_surj_mod_pow2 n r
    let P := 2 ^ n
    have hP_pos : 0 < P := Nat.pow_pos (by omega)
    have hpow_succ : 2 ^ (n + 1) = 2 * P := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow_succ]
    by_cases hpar : (triNum16 s₀ / P) % 2 = (r / P) % 2
    · refine ⟨s₀, by omega, ?_⟩
      rw [mod_two_mul16 (triNum16 s₀) P hP_pos, mod_two_mul16 r P hP_pos, hpar, hmod₀]
    · let a := P - 1 - s₀
      have hP_eq : P = s₀ + a + 1 := by omega
      let s₁ := s₀ + 2 * a + 1
      have htri₁ : triNum16 s₁ = triNum16 s₀ + P * (2 * a + 1) := by
        simpa [← hP_eq] using triNum16_mirror s₀ a
      have hmod₁_P : triNum16 s₁ % P = r % P := by
        rw [htri₁, Nat.add_mul_mod_self_left, hmod₀]
      have hdiv₁ : triNum16 s₁ / P = triNum16 s₀ / P + (2 * a + 1) := by
        rw [htri₁, Nat.add_comm (triNum16 s₀), Nat.mul_add_div hP_pos, Nat.add_comm]
      refine ⟨s₁, by omega, ?_⟩
      rw [mod_two_mul16 (triNum16 s₁) P hP_pos, mod_two_mul16 r P hP_pos, hmod₁_P, hdiv₁]
      have hpar₁ : (triNum16 s₀ / P + (2 * a + 1)) % 2 = (r / P) % 2 := by omega
      rw [hpar₁]

theorem and_bucketMask16_toNat (x : BitVec 64) {k : Nat} (hk : k ≤ 63) :
    (x &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  have hEq : x &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (x.toNat % 2 ^ k) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat,
        Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
    exact Bool.and_comm _ _
  rw [hEq, BitVec.toNat_ofNat]
  have hlt : x.toNat % 2 ^ k < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by omega)))
      (Nat.pow_le_pow_right (by omega) (by omega))
  exact Nat.mod_eq_of_lt hlt

theorem countP_bucketEntry_partition16 (entries : List BucketEntry) :
    entries.countP BucketEntry.isFull + entries.countP BucketEntry.isDeleted +
      entries.countP BucketEntry.isEmpty = entries.length := by
  induction entries with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp [List.countP_cons, BucketEntry.isFull, BucketEntry.isDeleted,
      BucketEntry.isEmpty] <;> omega

theorem fullCapacity_lt_pow2_16 {k : Nat} (hk2 : 2 ≤ k) :
    fullCapacity (2 ^ k) < 2 ^ k := by
  have hge4 : 4 ≤ 2 ^ k := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hk2)
  unfold fullCapacity
  split
  · omega
  · split <;> omega

/-! ## 2. Triangular Probe Recurrence (`Group::WIDTH = 16`) -/

theorem probeGroupPos16_eq_triNum (hash : BitVec 64) (buckets step : Nat) :
    probeGroupPos16 hash buckets step = (hash.toNat + 16 * triNum16 step) % buckets := by
  unfold probeGroupPos16
  have h2 := two_mul_triNum16 step
  have h16 : 8 * step * (step + 1) = 16 * triNum16 step := by
    rw [Nat.mul_assoc 8 step (step + 1), ← h2, ← Nat.mul_assoc]
  rw [h16]

theorem probeGroupPos16_zero (hash : BitVec 64) {k : Nat} (hk : k ≤ 63) :
    (hash &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = probeGroupPos16 hash (2 ^ k) 0 := by
  rw [and_bucketMask16_toNat hash hk]
  simp [probeGroupPos16]

theorem probeGroupPos16_succ (hash : BitVec 64) (buckets step : Nat) :
    probeGroupPos16 hash buckets (step + 1) =
      (probeGroupPos16 hash buckets step + 16 * step + 16) % buckets := by
  rw [probeGroupPos16_eq_triNum, probeGroupPos16_eq_triNum, triNum16_succ]
  have hadd : hash.toNat + 16 * (triNum16 step + (step + 1)) =
      (hash.toNat + 16 * triNum16 step) + (16 * step + 16) := by omega
  rw [hadd, Nat.add_assoc ((hash.toNat + 16 * triNum16 step) % buckets),
      Nat.mod_add_mod]

theorem probeGroupPos16_succ_bv (hash : BitVec 64) {k step : Nat}
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hs : step < 2 ^ k) :
    let b := 2 ^ k
    let mask := BitVec.ofNat 64 (b - 1)
    let pos := BitVec.ofNat 64 (probeGroupPos16 hash b step)
    let stride := BitVec.ofNat 64 (16 * step)
    (((pos + stride) + 16#64) &&& mask) = BitVec.ofNat 64 (probeGroupPos16 hash b (step + 1)) := by
  intro b mask pos stride
  have hle30 : b ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have h30_64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hpow30 : 2 ^ 30 = 1073741824 := by decide
  have hlt_pos : probeGroupPos16 hash b step < b := Nat.mod_lt _ (Nat.pow_pos (by omega))
  have hlt_next : probeGroupPos16 hash b (step + 1) < b := Nat.mod_lt _ (Nat.pow_pos (by omega))
  have h16b_lt64 : 17 * b + 16 < 2 ^ 64 := by
    have h35_64 : 2 ^ 35 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    have h35 : 2 ^ 35 = 32 * 2 ^ 30 := by
      rw [show (32 : Nat) = 2 ^ 5 from rfl, ← Nat.pow_add]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [and_bucketMask16_toNat _ (by omega)]
  have hsum : ((pos + stride) + 16#64).toNat = probeGroupPos16 hash b step + 16 * step + 16 := by
    dsimp only [pos, stride]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : probeGroupPos16 hash b step < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 16 * step < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : probeGroupPos16 hash b step + 16 * step < 2 ^ 64),
        show (16 : Nat) % 2 ^ 64 = 16 by decide,
        Nat.mod_eq_of_lt (by omega : probeGroupPos16 hash b step + 16 * step + 16 < 2 ^ 64)]
  rw [hsum, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : probeGroupPos16 hash b (step + 1) < 2 ^ 64)]
  exact (probeGroupPos16_succ hash b step).symm

theorem probeGroupPos16_lt (hash : BitVec 64) {buckets : Nat} (hb : 0 < buckets) (step : Nat) :
    probeGroupPos16 hash buckets step < buckets :=
  Nat.mod_lt _ hb

/-! ## 3. Guaranteed Empty-Group Termination (`Group::WIDTH = 16`) -/

private theorem small_window_has_empty16 {entries : List BucketEntry} {pos : Nat}
    (hb : entries.length = 4 ∨ entries.length = 8) (hpos : pos < entries.length) :
    ∃ l < 16, groupLaneByte16 entries pos l = TAG_EMPTY := by
  refine ⟨entries.length - pos, by omega, ?_⟩
  unfold groupLaneByte16
  have hpad : entries.length < 16 ∧ entries.length ≤ pos + (entries.length - pos) ∧
      pos + (entries.length - pos) < 16 := by omega
  simp [hpad]

private theorem ge_sixteen_covers_bucket16 (hash : BitVec 64) {k idx : Nat}
    (hk4 : 4 ≤ k) (hidx : idx < 2 ^ k) :
    ∃ s < 2 ^ (k - 4), ∃ l < 16,
      (probeGroupPos16 hash (2 ^ k) s + l) % 2 ^ k = idx := by
  have hpowk : 2 ^ k = 16 * 2 ^ (k - 4) := by
    rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add, show 4 + (k - 4) = k by omega]
  have hposk : 0 < 2 ^ k := Nat.pow_pos (by omega)
  let delta := (idx + 2 ^ k - hash.toNat % 2 ^ k) % 2 ^ k
  have hdelta_lt : delta < 2 ^ k := Nat.mod_lt _ hposk
  let q := delta / 16
  let l := delta % 16
  have hl16 : l < 16 := Nat.mod_lt _ (by omega)
  obtain ⟨s, hs, htri⟩ := triNum16_surj_mod_pow2 (k - 4) q
  refine ⟨s, hs, l, hl16, ?_⟩
  rw [probeGroupPos16_eq_triNum, Nat.mod_add_mod]
  have hmul16 : (16 * triNum16 s) % (2 ^ k) = (16 * q) % (2 ^ k) := by
    rw [hpowk, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, htri]
  have hmod1 : (hash.toNat + 16 * triNum16 s + l) % 2 ^ k = (hash.toNat % 2 ^ k + delta) % 2 ^ k := by
    have hstep1 : (hash.toNat + 16 * triNum16 s) % 2 ^ k = (hash.toNat + 16 * q) % 2 ^ k := by
      rw [Nat.add_mod, hmul16, ← Nat.add_mod]
    have hdiv : 16 * q + l = delta := Nat.div_add_mod delta 16
    calc (hash.toNat + 16 * triNum16 s + l) % 2 ^ k
        = ((hash.toNat + 16 * triNum16 s) % 2 ^ k + l) % 2 ^ k := (Nat.mod_add_mod _ _ _).symm
      _ = ((hash.toNat + 16 * q) % 2 ^ k + l) % 2 ^ k := by rw [hstep1]
      _ = (hash.toNat + 16 * q + l) % 2 ^ k := Nat.mod_add_mod _ _ _
      _ = (hash.toNat + (16 * q + l)) % 2 ^ k := by rw [Nat.add_assoc]
      _ = (hash.toNat + delta) % 2 ^ k := by rw [hdiv]
      _ = (hash.toNat % 2 ^ k + delta) % 2 ^ k := (Nat.mod_add_mod _ _ _).symm
  rw [hmod1]
  have hltH : hash.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ hposk
  dsimp only [delta]
  rw [Nat.add_mod_mod,
      show hash.toNat % 2 ^ k + (idx + 2 ^ k - hash.toNat % 2 ^ k) = idx + 2 ^ k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hidx]

private theorem exists_empty_of_countP_pos :
    ∀ (entries : List BucketEntry), 0 < entries.countP BucketEntry.isEmpty →
      ∃ idx < entries.length, entries[idx]? = some .empty
  | [], h => by simp at h
  | e :: es, h => by
    cases e with
    | empty => exact ⟨0, by simp, rfl⟩
    | deleted =>
      simp only [List.countP_cons, BucketEntry.isEmpty] at h
      obtain ⟨idx, hlt, hget⟩ := exists_empty_of_countP_pos es (by simpa using h)
      exact ⟨idx + 1, by simp; omega, hget⟩
    | full _ _ =>
      simp only [List.countP_cons, BucketEntry.isEmpty] at h
      obtain ⟨idx, hlt, hget⟩ := exists_empty_of_countP_pos es (by simpa using h)
      exact ⟨idx + 1, by simp; omega, hget⟩

/-- Every allocated valid 16-byte SwissTable (`SwissTableInv16`) hits a group containing `TAG_EMPTY`
    within `< entries.length` probe steps. -/
theorem SwissTableInv16_first_empty_group {entries : List BucketEntry} {growthLeft items : Nat}
    (hInv : SwissTableInv16 entries growthLeft items) (hNe : entries ≠ []) (hash : BitVec 64) :
    ∃ s < entries.length, ∃ l < 16,
      groupLaneByte16 entries (probeGroupPos16 hash entries.length s) l = TAG_EMPTY := by
  rcases hInv with ⟨hNil, _, _⟩ | ⟨k, hk2, _, hLen, hItems, hCap, _, _⟩
  · exact False.elim (hNe hNil)
  rcases pow2_ge_four_cases hk2 with h4 | h8 | h16
  · have hpos0 : probeGroupPos16 hash entries.length 0 < entries.length :=
      probeGroupPos16_lt hash (by omega) 0
    exact ⟨0, by omega, small_window_has_empty16 (Or.inl (by omega)) hpos0⟩
  · have hpos0 : probeGroupPos16 hash entries.length 0 < entries.length :=
      probeGroupPos16_lt hash (by omega) 0
    exact ⟨0, by omega, small_window_has_empty16 (Or.inr (by omega)) hpos0⟩
  · have hk4 : 4 ≤ k := by
      by_cases hlt : k < 4
      · have : k = 2 ∨ k = 3 := by omega
        rcases this with rfl | rfl <;> omega
      · omega
    have hPart := countP_bucketEntry_partition16 entries
    have hFullLt := fullCapacity_lt_pow2_16 hk2
    have hEmptyPos : 0 < entries.countP BucketEntry.isEmpty := by omega
    obtain ⟨eIdx, heIdxLt, heIdxGet⟩ := exists_empty_of_countP_pos entries hEmptyPos
    obtain ⟨s, hs, l, hl16, hcov⟩ := ge_sixteen_covers_bucket16 hash hk4 (by omega : eIdx < 2 ^ k)
    have hsLt : s < entries.length := by
      have : 2 ^ (k - 4) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    refine ⟨s, hsLt, l, hl16, ?_⟩
    unfold groupLaneByte16
    have hnlt16 : ¬ (entries.length < 16 ∧ entries.length ≤ probeGroupPos16 hash entries.length s + l ∧
        probeGroupPos16 hash entries.length s + l < 16) := by omega
    dsimp only
    rw [ite_eq_right (fun h => False.elim (hnlt16 h)), hLen, hcov, heIdxGet]
    rfl

/-! ## 4. Tag Match & Lookup Hit / Miss Soundness (`Group::WIDTH = 16`) -/

/-- If lane `lane < 16` of group `pos` has control byte `h2Tag key`, it is NOT a padding lane
    and bucket `(pos + lane) % entries.length` is `.full k' v'`. -/
theorem entry_full_of_groupLaneByte16_eq_h2Tag {entries : List BucketEntry}
    {pos lane : Nat} {key : BitVec 64}
    (hNe : entries ≠ [])
    (hEq : groupLaneByte16 entries pos lane = h2Tag key) :
    ¬ isPadLane16 entries.length pos lane ∧
    ∃ k' v', entries[(pos + lane) % entries.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hNe)) =
      .full k' v' := by
  unfold groupLaneByte16 isPadLane16 at *
  dsimp only at hEq
  split at hEq
  · exact False.elim (h2Tag_ne_empty key hEq.symm)
  · rename_i hNotPad
    refine ⟨hNotPad, ?_⟩
    have hlt : (pos + lane) % entries.length < entries.length :=
      Nat.mod_lt _ (List.length_pos_iff.mpr hNe)
    rw [List.getElem?_eq_getElem hlt] at hEq
    simp only [Option.map_some, Option.getD_some] at hEq
    cases he : entries[(pos + lane) % entries.length]'hlt with
    | empty => rw [he] at hEq; exact False.elim (h2Tag_ne_empty key hEq.symm)
    | deleted => rw [he] at hEq; exact False.elim (h2Tag_ne_deleted key hEq.symm)
    | full k' v' => exact ⟨k', v', rfl⟩

/-- A full bucket `(k, v)` guarantees `assocLookup k m = some v`. -/
theorem lookup16_hit_sound {entries : List BucketEntry} {m : CliMap}
    {idx : Nat} {k v : BitVec 64}
    (hRef : RefinesAssocMap entries m)
    (hGet : entries[idx]? = some (.full k v)) :
    assocLookup k m = some v :=
  (hRef.2.2 k v).mpr ⟨idx, hGet⟩

/-- If `step` has a `TAG_EMPTY` lane and no non-padding lane in groups `0 .. step` holds key `k`,
    then `assocLookup k m = none`. -/
theorem lookup16_miss_sound {entries : List BucketEntry} {growthLeft items step : Nat}
    {m : CliMap} {k : BitVec 64}
    (hInv : SwissTableInv16 entries growthLeft items)
    (hRef : RefinesAssocMap entries m)
    (hHasEmpty : ∃ l < 16, groupLaneByte16 entries (probeGroupPos16 (fxHash k) entries.length step) l = TAG_EMPTY)
    (hNoMatch : ∀ s ≤ step, ∀ l < 16,
      ¬ isPadLane16 entries.length (probeGroupPos16 (fxHash k) entries.length s) l →
      ∀ v, entries[(probeGroupPos16 (fxHash k) entries.length s + l) % entries.length]? ≠ some (.full k v)) :
    assocLookup k m = none := by
  cases hLk : assocLookup k m with
  | none => rfl
  | some v =>
    exfalso
    obtain ⟨idx, hIdx⟩ := (hRef.2.2 k v).mp hLk
    rcases hInv with ⟨rfl, _, _⟩ | ⟨_, _, _, _, _, _, _, hProbe⟩
    · simp at hIdx
    obtain ⟨s0, _, l0, hl0, hNotPad0, hIdxEq, hNoEmptyBefore⟩ := hProbe idx k v hIdx
    by_cases hle : s0 ≤ step
    · exact hNoMatch s0 hle l0 hl0 hNotPad0 v (by rwa [hIdxEq])
    · rcases hHasEmpty with ⟨le, hle16, hEmp⟩
      exact hNoEmptyBefore step (by omega) le hle16 hEmp

/-! ## 5. Bucket Slot Address Arithmetic (`ctrl - ((idx <<< 4)) - 16 / - 8`) -/

theorem bucketSlotAddr_x86_key (ctrl : BitVec 64) {idx : Nat} (hidx : idx < 2 ^ 30) :
    (ctrl - (BitVec.ofNat 64 idx <<< 4)) + 0xfffffffffffffff0#64 = bucketSlotAddr ctrl idx := by
  unfold bucketSlotAddr
  have hshl : BitVec.ofNat 64 idx <<< 4 = BitVec.ofNat 64 (16 * idx) := by
    apply BitVec.eq_of_toNat_eq
    have h35_64 : 2 ^ 35 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    have h35 : 2 ^ 35 = 32 * 2 ^ 30 := by rw [show (32 : Nat) = 2 ^ 5 from rfl, ← Nat.pow_add]
    have hlt64_idx : idx < 2 ^ 64 := by omega
    have hlt64_16 : 16 * idx < 2 ^ 64 := by omega
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hlt64_idx, Nat.shiftLeft_eq, show (2 : Nat) ^ 4 = 16 by decide,
        Nat.mul_comm, Nat.mod_eq_of_lt hlt64_16]
  have h16 : BitVec.ofNat 64 (16 * (idx + 1)) = BitVec.ofNat 64 (16 * idx) + 16#64 := by
    rw [show 16 * (idx + 1) = 16 * idx + 16 by omega, BitVec.ofNat_add]
  rw [hshl, h16]
  bv_omega

theorem bucketSlotAddr_x86_val (ctrl : BitVec 64) {idx : Nat} (hidx : idx < 2 ^ 30) :
    (ctrl - (BitVec.ofNat 64 idx <<< 4)) + 0xfffffffffffffff8#64 = bucketSlotAddr ctrl idx + 8#64 := by
  have hk := bucketSlotAddr_x86_key ctrl hidx
  rw [← hk]
  bv_omega

theorem bucket_idx_x86_eq {k pos lane : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30)
    (hpos : pos < 2 ^ k) (hlane : lane < 16) :
    ((BitVec.ofNat 64 pos + BitVec.ofNat 64 lane) &&& BitVec.ofNat 64 (2 ^ k - 1)) =
      BitVec.ofNat 64 ((pos + lane) % 2 ^ k) := by
  have hle30 : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have h35_64 : 2 ^ 35 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have h35 : 2 ^ 35 = 32 * 2 ^ 30 := by rw [show (32 : Nat) = 2 ^ 5 from rfl, ← Nat.pow_add]
  have hpow30 : 2 ^ 30 = 1073741824 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [and_bucketMask16_toNat _ (by omega)]
  have hsum : (BitVec.ofNat 64 pos + BitVec.ofNat 64 lane).toNat = pos + lane := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : lane < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : pos + lane < 2 ^ 64)]
  have hmod_lt : (pos + lane) % 2 ^ k < 2 ^ 64 := by
    have := Nat.mod_lt (pos + lane) (Nat.pow_pos (n := k) (a := 2) (by omega)); omega
  rw [hsum, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmod_lt]

end CaseStudies.Hashbrown.X86
