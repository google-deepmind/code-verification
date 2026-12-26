/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableControl
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableControlOps
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableModel
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableRehashPure

/-!
# Pure SwissTable Resize, Capacity, & Bitmask Scan Theory (`SwissTableResizePure`)

Layout- and hasher-parametric, ISA-free pure theory for `hashbrown::raw::RawTableInner::reserve_rehash`
and `resize` over arbitrary `SwissTableState K V` and `hash : K → BitVec 64`:

1. Generic `lookupKey` over `List (BucketEntry K V)`, `RehashInPlaceInv_finish` lookup preservation,
   and `fxHash64` (`FxHasher64`).
2. AArch64 hardware `capacity_to_buckets`, `bucket_mask_to_capacity`, half-capacity in-place vs.
   resize dispatch, and shift-add allocation-size arithmetic (`elemSize = 8, 16, 24`).
3. Generic `ResizeScanInv` over `oldEntries.take scanned` with `init`, `step_skip`,
   `step_skip_range`, `step_insert`, and `finish`.
4. NEON/bitmask `cmgeZero8b` / `cmltZero8b` + `rbit` / `clz` full-slot and empty-slot scan bridges.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure.SwissTable

/-! ## 1. Generic `lookupKey` & `fxHash64` -/

/-- Linear lookup of key `k` in a SwissTable bucket array `entries`.
    When full keys are unique (as ensured by `SwissTableState.Inv`), `lookupKey k entries = some v`
    iff `∃ i, entries[i]? = some (.full k v)`. -/
@[expose] def lookupKey {K V : Type} [DecidableEq K] (k : K) :
    List (BucketEntry K V) → Option V
  | [] => none
  | .full k' v :: rest => if k' = k then some v else lookupKey k rest
  | .empty :: rest => lookupKey k rest
  | .deleted :: rest => lookupKey k rest

@[simp] theorem lookupKey_nil {K V : Type} [DecidableEq K] (k : K) :
    lookupKey k ([] : List (BucketEntry K V)) = none := rfl

@[simp] theorem lookupKey_cons_full {K V : Type} [DecidableEq K]
    (k k' : K) (v : V) (rest : List (BucketEntry K V)) :
    lookupKey k (.full k' v :: rest) = if k' = k then some v else lookupKey k rest := rfl

@[simp] theorem lookupKey_cons_empty {K V : Type} [DecidableEq K]
    (k : K) (rest : List (BucketEntry K V)) :
    lookupKey k (.empty :: rest) = lookupKey k rest := rfl

@[simp] theorem lookupKey_cons_deleted {K V : Type} [DecidableEq K]
    (k : K) (rest : List (BucketEntry K V)) :
    lookupKey k (.deleted :: rest) = lookupKey k rest := rfl

theorem exists_getElem?_of_lookupKey_eq_some {K V : Type} [DecidableEq K] {k : K} {v : V} :
    ∀ {entries : List (BucketEntry K V)},
      lookupKey k entries = some v → ∃ i : Nat, entries[i]? = some (.full k v)
  | [], h => by simp at h
  | .empty :: rest, h | .deleted :: rest, h => by
    obtain ⟨i, hi⟩ := exists_getElem?_of_lookupKey_eq_some (entries := rest) h
    exact ⟨i + 1, hi⟩
  | .full k' v' :: rest, h => by
    simp only [lookupKey_cons_full] at h
    split at h
    · subst_vars; injection h with hv; subst hv; exact ⟨0, rfl⟩
    · obtain ⟨i, hi⟩ := exists_getElem?_of_lookupKey_eq_some (entries := rest) h
      exact ⟨i + 1, hi⟩

theorem lookupKey_eq_none_iff {K V : Type} [DecidableEq K] {k : K} :
    ∀ {entries : List (BucketEntry K V)},
      lookupKey k entries = none ↔ ∀ (i : Nat) (v : V), entries[i]? ≠ some (.full k v)
  | [] => by simp
  | .empty :: rest | .deleted :: rest => by
    simp only [lookupKey_cons_empty, lookupKey_cons_deleted, lookupKey_eq_none_iff]
    exact ⟨fun h i v => by cases i with | zero => simp | succ i => exact h i v,
           fun h i v => h (i + 1) v⟩
  | .full k' v' :: rest => by
    simp only [lookupKey_cons_full]
    by_cases heq : k' = k
    · subst heq
      exact ⟨fun h => by simp at h, fun h => False.elim (h 0 v' rfl)⟩
    · simp only [heq, ↓reduceIte, lookupKey_eq_none_iff]
      exact ⟨fun h i v => by cases i with | zero => simp [heq] | succ i => exact h i v,
             fun h i v => h (i + 1) v⟩

theorem lookupKey_eq_some_iff_of_val_unique {K V : Type} [DecidableEq K]
    {entries : List (BucketEntry K V)}
    (huniq : ∀ {i j : Nat} {k : K} {v₁ v₂ : V},
      entries[i]? = some (.full k v₁) → entries[j]? = some (.full k v₂) → v₁ = v₂)
    (k : K) (v : V) :
    lookupKey k entries = some v ↔ ∃ i : Nat, entries[i]? = some (.full k v) := by
  refine ⟨exists_getElem?_of_lookupKey_eq_some, fun ⟨i, hi⟩ => ?_⟩
  cases hlk : lookupKey k entries with
  | none => exact False.elim ((lookupKey_eq_none_iff.mp hlk) i v hi)
  | some v' =>
    obtain ⟨j, hj⟩ := exists_getElem?_of_lookupKey_eq_some hlk
    rw [huniq hj hi]

theorem lookupKey_eq_some_iff {K V : Type} [DecidableEq K]
    {entries : List (BucketEntry K V)} (hnd : (entries.filterMap BucketEntry.key?).Nodup)
    (k : K) (v : V) :
    lookupKey k entries = some v ↔ ∃ i : Nat, entries[i]? = some (.full k v) :=
  lookupKey_eq_some_iff_of_val_unique
    (fun hi hj => (nodup_filterMap_key?_unique hnd hi hj).2) k v

theorem lookupKey_congr_mem {K V : Type} [DecidableEq K]
    {e₁ e₂ : List (BucketEntry K V)}
    (huniq₂ : ∀ {i j : Nat} {k : K} {v₁ v₂ : V},
      e₂[i]? = some (.full k v₁) → e₂[j]? = some (.full k v₂) → v₁ = v₂)
    (hmem : ∀ (k : K) (v : V),
      (∃ i : Nat, e₁[i]? = some (.full k v)) ↔ (∃ i : Nat, e₂[i]? = some (.full k v)))
    (k : K) :
    lookupKey k e₁ = lookupKey k e₂ := by
  cases h₁ : lookupKey k e₁ with
  | none =>
    cases h₂ : lookupKey k e₂ with
    | none => rfl
    | some v =>
      obtain ⟨i, hi⟩ := (hmem k v).mpr (exists_getElem?_of_lookupKey_eq_some h₂)
      exact False.elim ((lookupKey_eq_none_iff.mp h₁) i v hi)
  | some v =>
    exact ((lookupKey_eq_some_iff_of_val_unique huniq₂ k v).mpr
      ((hmem k v).mp (exists_getElem?_of_lookupKey_eq_some h₁))).symm

/-- `RehashInPlaceInv_finish` preserves `lookupKey` for every key `k : K`. -/
theorem RehashInPlaceInv_finish_lookupKey {K V : Type} [DecidableEq K] {hash : K → BitVec 64}
    {k : Nat} {ctrlEntries physEntries origEntries : List (BucketEntry K V)}
    (hinv : RehashInPlaceInv hash k ctrlEntries physEntries origEntries (2 ^ k)) :
    ∀ key : K, lookupKey key ctrlEntries = lookupKey key origEntries := by
  have hfin := RehashInPlaceInv_finish hinv
  have hnd_phys := hinv.2.2.2.2.2.2.2.1
  have hkv_phys := hinv.2.2.2.2.2.2.2.2.1
  have huniq_orig : ∀ {i j : Nat} {key : K} {v₁ v₂ : V},
      origEntries[i]? = some (.full key v₁) → origEntries[j]? = some (.full key v₂) → v₁ = v₂ := by
    intro i j key v₁ v₂ hi hj
    obtain ⟨i', hi'⟩ := (hkv_phys key v₁).mpr ⟨i, hi⟩
    obtain ⟨j', hj'⟩ := (hkv_phys key v₂).mpr ⟨j, hj⟩
    exact (nodup_filterMap_key?_unique hnd_phys hi' hj').2
  exact lookupKey_congr_mem huniq_orig hfin.2.2.2

/-- `FxHasher64` 64-bit polynomial multiplier (`0x517cc1b727220a95`). -/
@[expose] def FX_SEED64 : BitVec 64 := 0x517cc1b727220a95#64

/-- Finished 64-bit `FxHasher64::finish` hash for a single `u64` key `k`. -/
@[expose] def fxHash64 (k : BitVec 64) : BitVec 64 :=
  let h := k * 0x517cc1b727220a95#64
  h ^^^ (h >>> 32)

theorem fxHash64_comm (k : BitVec 64) :
    ((k * FX_SEED64) >>> 32) ^^^ (k * FX_SEED64) = fxHash64 k :=
  BitVec.xor_comm _ _

theorem fxHash64_ushiftRight_57 (k : BitVec 64) :
    fxHash64 k >>> 57 = (k * FX_SEED64) >>> 57 := by
  unfold fxHash64 FX_SEED64
  apply BitVec.eq_of_getLsbD_eq
  intro i _hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]
  rw [BitVec.getLsbD_of_ge _ _ (by omega : 64 ≤ 32 + (57 + i)), Bool.xor_false]

theorem h2Tag_fxHash64 (k : BitVec 64) :
    h2Tag (fxHash64 k) = ((k * FX_SEED64) >>> 57).truncate 8 := by
  unfold h2Tag; rw [fxHash64_ushiftRight_57]

/-! ## 2. Hardware Capacity, Dispatch, & Allocation Arithmetic -/

theorem pow2_inj {a b : Nat} (h : 2 ^ a = 2 ^ b) : a = b := by
  by_cases hlt : a < b
  · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt; omega
  · by_cases hgt : b < a
    · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hgt; omega
    · omega

/-- Exact 64-bit `UMULH` identity matching AArch64 `UMULH Xd, Xn, Xm`. -/
theorem umulh64_eq (a b : BitVec 64) :
    ((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64 =
      BitVec.ofNat 64 ((a.toNat * b.toNat) / 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hb : b.toNat < 2 ^ 64 := b.isLt
  have hprod : a.toNat * b.toNat < 2 ^ 128 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt ha hb) (by decide)
  have hq : (a.toNat * b.toNat) / 2 ^ 64 < 2 ^ 64 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)).mpr hprod
  simp only [BitVec.zeroExtend, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt hprod, Nat.mod_eq_of_lt hq]

/-- Exact 64-bit magic-multiply division `(8 * x) / 7` emitted by LLVM for `capacity_to_buckets`
    (`UMULH` by `0x2492492492492493`, `SUB`, `ADD LSR #1`, `LSR #2`), for `x.toNat < 2 ^ 60`. -/
theorem div7_magic_u64 (x : BitVec 64) (hx : x.toNat < 2 ^ 60) :
    let x8 := x <<< 3
    let q := (((x8.zeroExtend 128 * (0x2492492492492493#64).zeroExtend 128) >>> 64).truncate 64)
    ((q + ((x8 - q) >>> 1)) >>> 2) = BitVec.ofNat 64 ((8 * x.toNat) / 7) := by
  intro x8 q
  have hx8 : x8.toNat = 8 * x.toNat := by
    dsimp only [x8]; rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    change (x.toNat * 8) % 2 ^ 64 = 8 * x.toNat; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hq_eq : q = BitVec.ofNat 64 ((x8.toNat * 0x2492492492492493) / 2 ^ 64) := by
    simpa [q] using umulh64_eq x8 0x2492492492492493#64
  have hq_nat : q.toNat = (x8.toNat * 0x2492492492492493) / 2 ^ 64 := by
    rw [hq_eq, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hq_le : q ≤ x8 := by rw [BitVec.le_def]; omega
  have hsub : ((x8 - q) >>> 1).toNat = (x8.toNat - q.toNat) / 2 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub_of_le hq_le, Nat.shiftRight_eq_div_pow]
  have hadd : (q + ((x8 - q) >>> 1)).toNat = q.toNat + (x8.toNat - q.toNat) / 2 := by
    rw [BitVec.toNat_add, hsub]; exact Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, hadd, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  change (q.toNat + (x8.toNat - q.toNat) / 2) / 4 = (8 * x.toNat) / 7
  omega

/-- Unified AArch64 hardware `capacity_to_buckets` for `1 ≤ cap ≤ 7 * 2^27`. -/
@[expose] def hwCapacityToBuckets (cap : BitVec 64) : BitVec 64 :=
  if BitVec.ult cap 15#64 then hwCapacityToBucketsSmall cap else hwCapacityToBucketsLarge cap

theorem hwCapacityToBuckets_eq {cap : Nat} (hlo : 1 ≤ cap) (hmax : cap ≤ 7 * 2 ^ 27) :
    hwCapacityToBuckets (BitVec.ofNat 64 cap) = BitVec.ofNat 64 (capacityToBuckets cap) := by
  unfold hwCapacityToBuckets
  by_cases h15 : cap < 15
  · have hult : BitVec.ult (BitVec.ofNat 64 cap) 15#64 = true := by
      simp [BitVec.ult, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64), h15]
    simp only [hult, ↓reduceIte]
    exact hwCapacityToBucketsSmall_eq hlo h15
  · have hult : BitVec.ult (BitVec.ofNat 64 cap) 15#64 = false := by
      simp [BitVec.ult, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64), h15]
    simp only [hult, Bool.false_eq_true, ↓reduceIte]
    exact hwCapacityToBucketsLarge_eq (by omega) hmax

/-- Hardware `capacity_to_buckets` specification returning power-of-2 bucket count `2^k ≥ 4`,
    `bucketMask = 2^k - 1`, and `cap ≤ bucketToGrowthLeft (2^k)`. -/
theorem hwCapacityToBuckets_spec {cap : BitVec 64} (hlo : 1 ≤ cap.toNat)
    (hmax : cap.toNat ≤ 7 * 2 ^ 27) :
    ∃ k : Nat,
      2 ≤ k ∧ k ≤ 30 ∧
      capacityToBuckets cap.toNat = 2 ^ k ∧
      4 ≤ 2 ^ k ∧
      hwCapacityToBuckets cap = BitVec.ofNat 64 (2 ^ k) ∧
      hwCapacityToBuckets cap - 1#64 = BitVec.ofNat 64 (2 ^ k - 1) ∧
      cap.toNat ≤ bucketToGrowthLeft (2 ^ k) := by
  obtain ⟨k, hk2, hk30, hcap, hle, _⟩ := capacityToBuckets_spec hlo hmax
  have hge4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk2
  have hle30 : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) hk30
  have hbv : BitVec.ofNat 64 cap.toNat = cap := by
    apply BitVec.eq_of_toNat_eq; simp
  have hhw : hwCapacityToBuckets cap = BitVec.ofNat 64 (2 ^ k) := by
    rw [← hbv, hwCapacityToBuckets_eq hlo hmax, hcap]
  refine ⟨k, hk2, hk30, hcap, hge4, hhw, ?_, hle⟩
  rw [hhw]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by
    rw [BitVec.le_def, BitVec.toNat_ofNat]
    simp [Nat.mod_eq_of_lt (by omega : 2 ^ k < 2 ^ 64)]; omega)]
  simp [Nat.mod_eq_of_lt (by omega : 2 ^ k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ 64)]

/-- AArch64 `UMULH + CLZ + LSR(-1)` formula yields `bucketMask = capacityToBuckets cap - 1`
    directly for `15 ≤ cap ≤ 7 * 2^27`. -/
theorem hwCapacityToBucketsLarge_mask_eq {cap : Nat} (h15 : 15 ≤ cap) (hmax : cap ≤ 7 * 2 ^ 27) :
    let x := BitVec.ofNat 64 cap
    let x8 := x <<< 3
    let q := (((x8.zeroExtend 128 * (0x2492492492492493#64).zeroExtend 128) >>> 64).truncate 64)
    let d := ((q + ((x8 - q) >>> 1)) >>> 2) - 1#64
    (0xffffffffffffffff#64 >>> clz64 d) = BitVec.ofNat 64 (capacityToBuckets cap - 1) ∧
    (0xffffffffffffffff#64 >>> ((BitVec.ofNat 64 (clz64 d)).toNat % 64)) =
      BitVec.ofNat 64 (capacityToBuckets cap - 1) := by
  intro x x8 q d
  have hq_eq : q = BitVec.ofNat 64 ((x8.toNat * 0x2492492492492493) / 2 ^ 64) := by
    simpa [q] using umulh64_eq x8 0x2492492492492493#64
  have hlarge : (0xffffffffffffffff#64 >>> clz64 d) + 1#64 =
      BitVec.ofNat 64 (capacityToBuckets cap) := by
    have h := hwCapacityToBucketsLarge_eq h15 hmax
    unfold hwCapacityToBucketsLarge at h
    simpa [x, x8, d, hq_eq] using h
  obtain ⟨k, hk2, hk30, hcap, _, _⟩ := capacityToBuckets_spec (by omega) hmax
  have hge4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk2
  have hle30 : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) hk30
  have hmask : (0xffffffffffffffff#64 >>> clz64 d) = BitVec.ofNat 64 (capacityToBuckets cap - 1) := by
    have hsub := congrArg (· - 1#64) hlarge
    rw [BitVec.add_sub_cancel] at hsub
    rw [hsub, hcap]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, BitVec.toNat_ofNat]
      simp [Nat.mod_eq_of_lt (by omega : 2 ^ k < 2 ^ 64)]; omega)]
    simp [Nat.mod_eq_of_lt (by omega : 2 ^ k < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ 64)]
  refine ⟨hmask, ?_⟩
  have hx_nat : x.toNat = cap := by
    dsimp only [x]; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hd_val : d = BitVec.ofNat 64 ((8 * cap) / 7 - 1) := by
    have hdiv := div7_magic_u64 x (by omega)
    dsimp only [d]; rw [show ((q + ((x8 - q) >>> 1)) >>> 2) = BitVec.ofNat 64 ((8 * cap) / 7) by
      simpa [x8, q, hx_nat] using hdiv]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, BitVec.toNat_ofNat]
      simp [Nat.mod_eq_of_lt (by omega : (8 * cap) / 7 < 2 ^ 64)]; omega)]
    simp [Nat.mod_eq_of_lt (by omega : (8 * cap) / 7 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (8 * cap) / 7 - 1 < 2 ^ 64)]
  have hclz_lt : clz64 d < 64 := by
    rw [hd_val]
    have hn_pos : 1 ≤ (8 * cap) / 7 - 1 := by omega
    have hn_lt : (8 * cap) / 7 - 1 < 2 ^ 63 := by omega
    have hlog : Nat.log2 ((8 * cap) / 7 - 1) < 63 := (Nat.log2_lt (by omega)).mpr hn_lt
    have hlo_p : 2 ^ ((Nat.log2 ((8 * cap) / 7 - 1) + 1) - 1) ≤ (8 * cap) / 7 - 1 := by
      simpa using Nat.log2_self_le (by omega)
    have hhi_p : (8 * cap) / 7 - 1 < 2 ^ (Nat.log2 ((8 * cap) / 7 - 1) + 1) :=
      (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
    rw [clz64_of_sandwiched (by omega) (by omega) hlo_p hhi_p]
    omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : clz64 d < 2 ^ 64), Nat.mod_eq_of_lt hclz_lt]
  exact hmask

/-- Doubling hardware mask for `4 ≤ k ≤ 29`: `cap = fullCapacity (2^k) + 1` produces
    `bucketMask = 2^(k + 1) - 1`. -/
theorem hwCapacityToBuckets_double_mask {k : Nat} (hk4 : 4 ≤ k) (hk29 : k ≤ 29) :
    let cap := BitVec.ofNat 64 (fullCapacity (2 ^ k) + 1)
    let x8 := cap <<< 3
    let q := (((x8.zeroExtend 128 * (0x2492492492492493#64).zeroExtend 128) >>> 64).truncate 64)
    let d := ((q + ((x8 - q) >>> 1)) >>> 2) - 1#64
    (0xffffffffffffffff#64 >>> ((BitVec.ofNat 64 (clz64 d)).toNat % 64)) =
      BitVec.ofNat 64 (2 ^ (k + 1) - 1) := by
  have h16 : 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk4
  have h29 : 2 ^ k ≤ 2 ^ 29 := Nat.pow_le_pow_right (by decide : 0 < 2) hk29
  have hfc : fullCapacity (2 ^ k) = (2 ^ k / 8) * 8 - 2 ^ k / 8 := by
    change bucketToGrowthLeft (2 ^ k) = _
    rw [bucketToGrowthLeft_of_buckets (by omega)]
    simp only [show ¬ 2 ^ k < 9 by omega, ↓reduceIte]
  have h := (hwCapacityToBucketsLarge_mask_eq (cap := fullCapacity (2 ^ k) + 1)
    (by omega) (by omega)).2
  rw [capacityToBuckets_double (by omega) hk29] at h
  exact h

/-- AArch64 hardware `bucket_mask_to_capacity(mask)`:
    `if mask < 8 then mask else (((mask + 1) >>> 3) <<< 3) - ((mask + 1) >>> 3)`. -/
@[expose] def hwFullCapacityOfMask (mask : BitVec 64) : BitVec 64 :=
  if BitVec.ult mask 8#64 then mask
  else
    let b := mask + 1#64
    ((b >>> 3) <<< 3) - (b >>> 3)

private theorem hwPow2Arith_fin31 :
    ∀ k : Fin 31, 2 ≤ k.val →
      let mask := BitVec.ofNat 64 (2 ^ k.val - 1)
      let b := BitVec.ofNat 64 (2 ^ k.val)
      mask + 1#64 = b ∧
      hwFullCapacityOfMask mask = BitVec.ofNat 64 (fullCapacity (2 ^ k.val)) ∧
      (if mask < 8#64 then mask else (((mask + 1#64) >>> 3) <<< 3) - ((mask + 1#64) >>> 3)) =
        BitVec.ofNat 64 (fullCapacity (2 ^ k.val)) ∧
      (if b < 9#64 then b - 1#64 else b - (b >>> 3)) =
        BitVec.ofNat 64 (fullCapacity (2 ^ k.val)) ∧
      hwFullCapacityOfMask mask >>> 1 = BitVec.ofNat 64 (fullCapacity (2 ^ k.val) / 2) ∧
      (b <<< 3) + b + 8#64 = BitVec.ofNat 64 (9 * 2 ^ k.val + 8) ∧
      (b <<< 4) + b + 8#64 = BitVec.ofNat 64 (17 * 2 ^ k.val + 8) ∧
      (b <<< 4) + (b <<< 3) + b + 8#64 = BitVec.ofNat 64 (25 * 2 ^ k.val + 8) := by
  decide

private theorem fullCapacity_double_gt_fin30 :
    ∀ k : Fin 30, 2 ≤ k.val → fullCapacity (2 ^ k.val) < fullCapacity (2 ^ (k.val + 1)) := by
  decide

theorem hwFullCapacityOfMask_eq {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    let mask := BitVec.ofNat 64 (2 ^ k - 1)
    mask + 1#64 = BitVec.ofNat 64 (2 ^ k) ∧
    hwFullCapacityOfMask mask = BitVec.ofNat 64 (fullCapacity (2 ^ k)) ∧
    (if mask < 8#64 then mask else (((mask + 1#64) >>> 3) <<< 3) - ((mask + 1#64) >>> 3)) =
      BitVec.ofNat 64 (fullCapacity (2 ^ k)) := by
  have h := hwPow2Arith_fin31 ⟨k, by omega⟩ hk2
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem hwFullCapacity_pow2 {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    let b := BitVec.ofNat 64 (2 ^ k)
    (if b < 9#64 then b - 1#64 else b - (b >>> 3)) = BitVec.ofNat 64 (fullCapacity (2 ^ k)) :=
  (hwPow2Arith_fin31 ⟨k, by omega⟩ hk2).2.2.2.1

/-- Exact half-capacity threshold `(fullCapacity (2^k)) >>> 1` used by `reserve_rehash` to decide
    between in-place rehash (`items + additional ≤ fullCap / 2`) and resize. -/
theorem hwFullCapacityHalf_eq {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    hwFullCapacityOfMask (BitVec.ofNat 64 (2 ^ k - 1)) >>> 1 =
      BitVec.ofNat 64 (fullCapacity (2 ^ k) / 2) :=
  (hwPow2Arith_fin31 ⟨k, by omega⟩ hk2).2.2.2.2.1

theorem fullCapacity_double_gt {k : Nat} (hk2 : 2 ≤ k) (hk29 : k ≤ 29) :
    fullCapacity (2 ^ k) < fullCapacity (2 ^ (k + 1)) :=
  fullCapacity_double_gt_fin30 ⟨k, by omega⟩ hk2

/-- AArch64 `CSINC` max helper when `a ≤ fc`: `max (fc + 1) (a + 1) = fc + 1`. -/
theorem csinc_max_fullCapacity {a fc : Nat} (hle : a ≤ fc) (hfc : fc + 1 < 2 ^ 64) :
    let x20 := BitVec.ofNat 64 fc
    let x8 := x20 + 1#64
    let x9 := BitVec.ofNat 64 a + 1#64
    (if x8 ≤ x9 then x9 else x20 + 1#64) = BitVec.ofNat 64 (fc + 1) := by
  intro x20 x8 x9
  have hx8 : x8 = BitVec.ofNat 64 (fc + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [x8, x20, Nat.mod_eq_of_lt (by omega : fc < 2 ^ 64)]
  have hx9 : x9 = BitVec.ofNat 64 (a + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [x9, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
  by_cases hcond : x8 ≤ x9
  · simp only [hcond, ↓reduceIte]
    rw [hx8, hx9, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hfc, Nat.mod_eq_of_lt (by omega)] at hcond
    rw [hx9, show a = fc by omega]
  · simp only [hcond, ↓reduceIte]; exact hx8

/-- Arithmetic consequences when `reserve_rehash` dispatches to **in-place rehash**
    (`items + additional ≤ fullCapacity (2^k) / 2`): `buckets ≥ 4` and `growthLeft' ≥ additional`. -/
theorem dispatch_rehash_in_place_arith {k items additional : Nat}
    (hk2 : 2 ≤ k) (_hk30 : k ≤ 30) (hle : items + additional ≤ fullCapacity (2 ^ k) / 2) :
    4 ≤ 2 ^ k ∧
    items + additional ≤ fullCapacity (2 ^ k) ∧
    additional ≤ bucketToGrowthLeft (2 ^ k) - items := by
  have hge4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk2
  exact ⟨hge4, by omega, by change additional ≤ fullCapacity (2 ^ k) - items; omega⟩

/-- Combined in-place rehash dispatch theorem: after `RehashInPlaceInv_finish` under
    `items + additional ≤ fullCapacity (2^k) / 2`, the table has zero tombstones, `buckets ≥ 4`,
    `growthLeft' = bucketToGrowthLeft (2^k) - items ≥ additional`, and preserves `lookupKey`. -/
theorem RehashInPlaceInv_finish_reserve {K V : Type} [DecidableEq K] {hash : K → BitVec 64}
    {k additional : Nat} {ctrlEntries physEntries origEntries : List (BucketEntry K V)}
    (hinv : RehashInPlaceInv hash k ctrlEntries physEntries origEntries (2 ^ k))
    (hle : origEntries.countP BucketEntry.isFull + additional ≤ fullCapacity (2 ^ k) / 2) :
    let items := origEntries.countP BucketEntry.isFull
    let st' : SwissTableState K V :=
      { entries := ctrlEntries
        growthLeft := bucketToGrowthLeft (2 ^ k) - items
        items := items }
    4 ≤ st'.buckets ∧
    ctrlEntries.countP BucketEntry.isDeleted = 0 ∧
    additional ≤ st'.growthLeft ∧
    st'.Inv hash ∧
    (∀ key : K, lookupKey key st'.entries = lookupKey key origEntries) := by
  have hfin := RehashInPlaceInv_finish hinv
  have hdis := dispatch_rehash_in_place_arith hinv.1 hinv.2.1 hle
  refine ⟨?_, hfin.1, hdis.2.2, hfin.2.2.1, RehashInPlaceInv_finish_lookupKey hinv⟩
  change 4 ≤ ctrlEntries.length; rw [hinv.2.2.1]; exact hdis.1

/-- Arithmetic consequences when `reserve_rehash` dispatches to **resize** with requested capacity
    `newCap ≥ items + additional` (`1 ≤ newCap ≤ 7 * 2^27`): `newBuckets = 2^newK ≥ 4` and
    `bucketToGrowthLeft newBuckets - items ≥ additional`. -/
theorem dispatch_resize_arith {items additional newCap : Nat}
    (hpos : 1 ≤ newCap) (hreq : items + additional ≤ newCap) (hmax : newCap ≤ 7 * 2 ^ 27) :
    ∃ newK : Nat,
      2 ≤ newK ∧ newK ≤ 30 ∧
      capacityToBuckets newCap = 2 ^ newK ∧
      4 ≤ 2 ^ newK ∧
      items + additional ≤ bucketToGrowthLeft (2 ^ newK) ∧
      additional ≤ bucketToGrowthLeft (2 ^ newK) - items := by
  obtain ⟨newK, hk2, hk30, hcap, hle, _⟩ := capacityToBuckets_spec hpos hmax
  exact ⟨newK, hk2, hk30, hcap, Nat.pow_le_pow_right (by decide : 0 < 2) hk2, by omega, by omega⟩

/-- Growth arithmetic for `newCap = max (items + additional) (fullCapacity (2^k) + 1)`:
    `newBuckets = 2^newK` strictly grows (`k + 1 ≤ newK ≤ 30`) and satisfies `growthLeft' ≥ additional`. -/
theorem dispatch_resize_grow_arith {k items additional : Nat}
    (hk2 : 2 ≤ k)
    (hmax : max (items + additional) (fullCapacity (2 ^ k) + 1) ≤ 7 * 2 ^ 27) :
    let newCap := max (items + additional) (fullCapacity (2 ^ k) + 1)
    ∃ newK : Nat,
      k + 1 ≤ newK ∧ newK ≤ 30 ∧
      capacityToBuckets newCap = 2 ^ newK ∧
      4 ≤ 2 ^ newK ∧
      items + additional ≤ bucketToGrowthLeft (2 ^ newK) ∧
      additional ≤ bucketToGrowthLeft (2 ^ newK) - items := by
  intro newCap
  have hpos : 1 ≤ newCap := by omega
  obtain ⟨newK, hnk2, hnk30, hcap, hcap_le, _⟩ := capacityToBuckets_spec hpos hmax
  have hgrow : k + 1 ≤ newK := by
    apply Classical.byContradiction; intro hlt
    have hp : 2 ^ newK ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hmono : bucketToGrowthLeft (2 ^ newK) ≤ bucketToGrowthLeft (2 ^ k) := by
      rw [bucketToGrowthLeft_of_buckets hnk2, bucketToGrowthLeft_of_buckets hk2]
      by_cases h1 : 2 ^ newK < 9 <;> by_cases h2 : 2 ^ k < 9
      · simp [h1, h2]; omega
      · simp only [h1, h2, ↓reduceIte]; omega
      · omega
      · simp only [h1, h2, ↓reduceIte]
        have := Nat.div_le_div_right (c := 8) hp; omega
    have hgt : bucketToGrowthLeft (2 ^ k) + 1 ≤ newCap := Nat.le_max_right _ _
    omega
  exact ⟨newK, hgrow, hnk30, hcap, Nat.pow_le_pow_right (by decide : 0 < 2) hnk2,
    Nat.le_trans (Nat.le_max_left _ _) hcap_le,
    by have := Nat.le_trans (Nat.le_max_left _ _) hcap_le; omega⟩

theorem tableAllocBytes_8_8 (buckets : Nat) :
    tableAllocBytes 8 8 buckets = 9 * buckets + 8 := by
  rw [tableAllocBytes_of_dvd (by show 8 ∣ 8 * buckets; exact ⟨buckets, rfl⟩)]

theorem tableAllocBytes_24_8 (buckets : Nat) :
    tableAllocBytes 24 8 buckets = 25 * buckets + 8 := by
  rw [tableAllocBytes_of_dvd (by show 8 ∣ 24 * buckets; exact ⟨3 * buckets, by omega⟩)]

/-- General 64-bit no-overflow bound on `tableAllocBytes elemSize align (2^k)`. -/
theorem tableAllocBytes_lt_u64 {elemSize align k : Nat}
    (he : elemSize ≤ 2 ^ 32) (ha : align ≤ 2 ^ 16) (hk : k ≤ 30) :
    tableAllocBytes elemSize align (2 ^ k) < 2 ^ 64 := by
  unfold tableAllocBytes tableCtrlOffset tableCtrlAlign alignUp GROUP_WIDTH
  have hp : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hne : align.max 8 ≠ 0 := by
    have : 8 ≤ align.max 8 := Nat.le_max_right align 8
    omega
  simp only [hne, ↓reduceIte]
  have hmul_le : elemSize * 2 ^ k ≤ 2 ^ 62 :=
    Nat.le_trans (Nat.mul_le_mul he hp) (by decide)
  have hmax_le : align.max 8 ≤ 2 ^ 16 := Nat.max_le.mpr ⟨ha, by decide⟩
  have hdiv_le :
      ((elemSize * 2 ^ k + align.max 8 - 1) / align.max 8) * align.max 8 ≤
        elemSize * 2 ^ k + align.max 8 - 1 := by
    rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
  omega

/-- Exact AArch64 shift-add formula for `tableAllocBytes 8 8 (2^k)` (`(b <<< 3) + b + 8`). -/
theorem hwTableAllocBytes_8 {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    let b := BitVec.ofNat 64 (2 ^ k)
    (b <<< 3) + b + 8#64 = BitVec.ofNat 64 (tableAllocBytes 8 8 (2 ^ k)) ∧
    tableAllocBytes 8 8 (2 ^ k) < 2 ^ 64 := by
  rw [tableAllocBytes_8_8]
  have hp : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) hk30
  exact ⟨(hwPow2Arith_fin31 ⟨k, by omega⟩ hk2).2.2.2.2.2.1, by omega⟩

/-- Exact AArch64 shift-add formula for `tableAllocBytes 16 8 (2^k)` (`(b <<< 4) + b + 8`). -/
theorem hwTableAllocBytes_16 {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    let b := BitVec.ofNat 64 (2 ^ k)
    (b <<< 4) + b + 8#64 = BitVec.ofNat 64 (tableAllocBytes 16 8 (2 ^ k)) ∧
    tableAllocBytes 16 8 (2 ^ k) < 2 ^ 64 := by
  rw [tableAllocBytes_16_8]
  have hp : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) hk30
  exact ⟨(hwPow2Arith_fin31 ⟨k, by omega⟩ hk2).2.2.2.2.2.2.1, by omega⟩

/-- Exact AArch64 shift-add formula for `tableAllocBytes 24 8 (2^k)` (`(b <<< 4) + (b <<< 3) + b + 8`). -/
theorem hwTableAllocBytes_24 {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    let b := BitVec.ofNat 64 (2 ^ k)
    (b <<< 4) + (b <<< 3) + b + 8#64 = BitVec.ofNat 64 (tableAllocBytes 24 8 (2 ^ k)) ∧
    tableAllocBytes 24 8 (2 ^ k) < 2 ^ 64 := by
  rw [tableAllocBytes_24_8]
  have hp : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) hk30
  exact ⟨(hwPow2Arith_fin31 ⟨k, by omega⟩ hk2).2.2.2.2.2.2.2, by omega⟩

/-! ## 3. Generic `ResizeScanInv` & Migration Transitions -/

/-- Generic migration loop invariant for resizing `oldEntries` into a fresh `newSt` after scanning
    the prefix `oldEntries.take scanned`. Parametric over key/value types `(K, V)` and `hash`. -/
@[expose] def ResizeScanInv {K V : Type} (hash : K → BitVec 64)
    (oldEntries : List (BucketEntry K V)) (scanned : Nat) (newSt : SwissTableState K V) : Prop :=
  newSt.Inv hash ∧
  newSt.entries ≠ [] ∧
  scanned ≤ oldEntries.length ∧
  (oldEntries.filterMap BucketEntry.key?).Nodup ∧
  oldEntries.countP BucketEntry.isFull ≤ bucketToGrowthLeft newSt.buckets ∧
  newSt.items = (oldEntries.take scanned).countP BucketEntry.isFull ∧
  newSt.entries.countP BucketEntry.isDeleted = 0 ∧
  newSt.growthLeft = bucketToGrowthLeft newSt.buckets - newSt.items ∧
  (∀ (k : K) (v : V),
    (∃ i : Nat, newSt.entries[i]? = some (.full k v)) ↔
    (∃ i : Nat, (oldEntries.take scanned)[i]? = some (.full k v)))

private theorem nodup_filterMap_key?_take {K V : Type} {xs : List (BucketEntry K V)}
    (hnd : (xs.filterMap BucketEntry.key?).Nodup) (n : Nat) :
    ((xs.take n).filterMap BucketEntry.key?).Nodup := by
  have hsplit : xs = xs.take n ++ xs.drop n := (List.take_append_drop n xs).symm
  rw [hsplit, List.filterMap_append, List.nodup_append] at hnd
  exact hnd.1

private theorem countP_take_le {α : Type} (p : α → Bool) (xs : List α) (n : Nat) :
    (xs.take n).countP p ≤ xs.countP p := by
  have hsplit : xs = xs.take n ++ xs.drop n := (List.take_append_drop n xs).symm
  conv => rhs; rw [hsplit, List.countP_append]
  omega

private theorem mem_filterMap_key?_iff {K V : Type} (xs : List (BucketEntry K V)) (x : K) :
    x ∈ xs.filterMap BucketEntry.key? ↔ ∃ (i : Nat) (v' : V), xs[i]? = some (.full x v') := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hkey⟩
    cases e with
    | empty | deleted => simp [BucketEntry.key?] at hkey
    | full kx vx =>
      simp [BucketEntry.key?] at hkey; subst hkey
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem he
      exact ⟨i, vx, by rw [List.getElem?_eq_getElem hi, hget]⟩
  · rintro ⟨i, v', hi⟩
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hi
    exact ⟨.full x v', heq ▸ List.getElem_mem hlt, rfl⟩

private theorem nodup_filterMap_key?_set_nonfull {K V : Type}
    {entries : List (BucketEntry K V)} {dst : Nat} {k : K} {v : V}
    (hnd : (entries.filterMap BucketEntry.key?).Nodup)
    (hdst : dst < entries.length)
    (hnot_full : (entries[dst]'hdst).isFull = false)
    (hmiss : ∀ (i : Nat) (v' : V), entries[i]? ≠ some (.full k v')) :
    ((entries.set dst (.full k v)).filterMap BucketEntry.key?).Nodup := by
  induction entries generalizing dst with
  | nil => simp at hdst
  | cons hd tl ih =>
    cases dst with
    | zero =>
      simp only [List.set_cons_zero, List.filterMap_cons, BucketEntry.key?, List.nodup_cons]
      have hnd_tl : (tl.filterMap BucketEntry.key?).Nodup := by
        cases hd <;> simp [List.filterMap_cons, BucketEntry.key?] at hnd ⊢
        · exact hnd
        · exact hnd
        · exact hnd.2
      exact ⟨fun hm => by obtain ⟨i, v', hi⟩ := (mem_filterMap_key?_iff tl k).mp hm; exact hmiss (i + 1) v' hi,
             hnd_tl⟩
    | succ d =>
      simp only [List.length_cons] at hdst
      simp only [List.getElem_cons_succ] at hnot_full
      simp only [List.set_cons_succ, List.filterMap_cons]
      have hmiss_tl : ∀ (i : Nat) (v' : V), tl[i]? ≠ some (.full k v') := fun i v' => hmiss (i + 1) v'
      cases hd with
      | empty | deleted =>
        simp only [BucketEntry.key?] at hnd ⊢
        exact ih hnd (by omega) hnot_full hmiss_tl
      | full kh vh =>
        simp only [List.filterMap_cons, BucketEntry.key?, List.nodup_cons] at hnd ⊢
        refine ⟨fun hm => ?_, ih hnd.2 (by omega) hnot_full hmiss_tl⟩
        obtain ⟨i, v', hi⟩ := (mem_filterMap_key?_iff (tl.set d (.full k v)) kh).mp hm
        by_cases hid : i = d
        · subst hid; rw [List.getElem?_set_self (by omega)] at hi
          injection hi with heq; injection heq with hkeq _; subst hkeq
          exact hmiss 0 vh rfl
        · rw [List.getElem?_set_ne (Ne.symm hid)] at hi
          exact hnd.1 ((mem_filterMap_key?_iff tl kh).mpr ⟨i, v', hi⟩)

/-- Initialize `ResizeScanInv` at `scanned = 0` from a freshly allocated `replicateEmpty (2^newK)`. -/
theorem ResizeScanInv.init {K V : Type} {hash : K → BitVec 64}
    {oldEntries : List (BucketEntry K V)} {newK : Nat}
    (hk2 : 2 ≤ newK) (hk30 : newK ≤ 30)
    (hnd : (oldEntries.filterMap BucketEntry.key?).Nodup)
    (hfit : oldEntries.countP BucketEntry.isFull ≤ bucketToGrowthLeft (2 ^ newK)) :
    ResizeScanInv hash oldEntries 0 (SwissTableState.replicateEmpty (2 ^ newK)) := by
  have hne : (List.replicate (2 ^ newK) (BucketEntry.empty : BucketEntry K V)) ≠ [] := by
    intro h; have := congrArg List.length h; simp at this
  refine ⟨SwissTableState.Inv_replicateEmpty hash hk2 hk30, hne, Nat.zero_le _, hnd,
    by simpa [SwissTableState.replicateEmpty, SwissTableState.buckets] using hfit,
    rfl, by simp [SwissTableState.replicateEmpty, BucketEntry.isDeleted],
    by simp [SwissTableState.replicateEmpty, SwissTableState.buckets], fun k v => ?_⟩
  simp only [SwissTableState.replicateEmpty, List.take_zero, List.getElem?_nil, reduceCtorEq,
    exists_false, iff_false, not_exists]
  intro i hi; rw [List.getElem?_replicate] at hi; split at hi <;> simp at hi

/-- Initialize `ResizeScanInv` directly from `oldSt.Inv hash`. -/
theorem ResizeScanInv.init_of_tableInv {K V : Type} {hash : K → BitVec 64}
    {oldSt : SwissTableState K V} {newK : Nat}
    (hold : oldSt.Inv hash) (hk2 : 2 ≤ newK) (hk30 : newK ≤ 30)
    (hfit : oldSt.items ≤ bucketToGrowthLeft (2 ^ newK)) :
    ResizeScanInv hash oldSt.entries 0 (SwissTableState.replicateEmpty (2 ^ newK)) := by
  have hitems := SwissTableState.Inv_items_eq_countP_full hold
  have hnd : (oldSt.entries.filterMap BucketEntry.key?).Nodup := by
    rcases hold with ⟨hnil, _, _⟩ | ⟨_, _, _, _, _, _, hnd, _⟩
    · simp [hnil]
    · exact hnd
  exact ResizeScanInv.init hk2 hk30 hnd (hitems ▸ hfit)

/-- Concrete non-vacuity witness for `ResizeScanInv` (for `inv-audit`). -/
theorem ResizeScanInv_init_witness :
    ResizeScanInv fxHash64 ([.full 0#64 0#64, .empty, .empty, .empty] :
      List (BucketEntry (BitVec 64) (BitVec 64))) 0 (SwissTableState.replicateEmpty 8) :=
  ResizeScanInv.init (newK := 3) (by decide) (by decide) (by decide) (by decide)

/-- `ResizeScanInv` implies `lookupKey` agreement between `newSt.entries` and
    `oldEntries.take scanned`. -/
theorem ResizeScanInv.lookupKey_eq {K V : Type} [DecidableEq K] {hash : K → BitVec 64}
    {oldEntries : List (BucketEntry K V)} {scanned : Nat} {newSt : SwissTableState K V}
    (hinv : ResizeScanInv hash oldEntries scanned newSt) (k : K) :
    lookupKey k newSt.entries = lookupKey k (oldEntries.take scanned) :=
  lookupKey_congr_mem
    (fun hi hj => (nodup_filterMap_key?_unique (nodup_filterMap_key?_take hinv.2.2.2.1 scanned) hi hj).2)
    hinv.2.2.2.2.2.2.2.2 k

/-- Skip step: when `oldEntries[scanned]` is `.empty` or `.deleted`, advance `scanned → scanned + 1`. -/
theorem ResizeScanInv.step_skip {K V : Type} {hash : K → BitVec 64}
    {oldEntries : List (BucketEntry K V)} {scanned : Nat} {newSt : SwissTableState K V}
    (hinv : ResizeScanInv hash oldEntries scanned newSt)
    (hscan : scanned < oldEntries.length)
    (hnot_full : (oldEntries[scanned]'hscan).isFull = false) :
    ResizeScanInv hash oldEntries (scanned + 1) newSt := by
  rcases hinv with ⟨hnew, hne, _, hnd, hfit, hitems, hdel0, hgl, hkv⟩
  have htake := List.take_succ_eq_append_getElem hscan
  refine ⟨hnew, hne, by omega, hnd, hfit, ?_, hdel0, hgl, fun k v => ?_⟩
  · rw [htake, List.countP_append, List.countP_cons, List.countP_nil, hnot_full]
    simpa using hitems
  · rw [hkv k v, htake]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi⟩
    · rintro ⟨i, hi⟩
      by_cases hlt : i < (oldEntries.take scanned).length
      · rw [List.getElem?_append_left hlt] at hi; exact ⟨i, hi⟩
      · rw [List.getElem?_append_right (by omega)] at hi
        cases hidx : i - (oldEntries.take scanned).length with
        | zero =>
          rw [hidx] at hi; simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          rw [hi] at hnot_full; simp [BucketEntry.isFull] at hnot_full
        | succ _ => rw [hidx] at hi; simp at hi

/-- Multi-slot skip step: advance `scanned` to `target` across any range of non-full slots. -/
theorem ResizeScanInv.step_skip_range {K V : Type} {hash : K → BitVec 64}
    {oldEntries : List (BucketEntry K V)} {scanned target : Nat} {newSt : SwissTableState K V}
    (hinv : ResizeScanInv hash oldEntries scanned newSt)
    (hle : scanned ≤ target) (htarget : target ≤ oldEntries.length)
    (hskip : ∀ i : Nat, scanned ≤ i → i < target →
      (oldEntries[i]?.map BucketEntry.isFull).getD false = false) :
    ResizeScanInv hash oldEntries target newSt := by
  obtain ⟨d, rfl⟩ : ∃ d, target = scanned + d := ⟨target - scanned, by omega⟩
  induction d with
  | zero => simpa using hinv
  | succ d ih =>
    have hprev := ih (by omega) (by omega) (fun i h1 h2 => hskip i h1 (by omega))
    have hlt : scanned + d < oldEntries.length := by omega
    have hnf : (oldEntries[scanned + d]'hlt).isFull = false := by
      have h := hskip (scanned + d) (by omega) (by omega)
      rwa [List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some] at h
    simpa [Nat.add_assoc] using hprev.step_skip hlt hnf

/-- Insert step: when `oldEntries[scanned] = .full k v` and triangular probing reaches an empty
    (special) slot `dst < newSt.buckets`, inserting `.full k v` at `dst` advances
    `scanned → scanned + 1`, increments `items`, decrements `growthLeft`, updates the mirrored
    control bytes via `setCtrl`, and preserves `ResizeScanInv`. -/
theorem ResizeScanInv.step_insert {K V : Type} {hash : K → BitVec 64}
    {oldEntries : List (BucketEntry K V)} {scanned dst : Nat} {k : K} {v : V}
    {newSt : SwissTableState K V}
    (hinv : ResizeScanInv hash oldEntries scanned newSt)
    (hscan : scanned < oldEntries.length)
    (hsrc : oldEntries[scanned]'hscan = .full k v)
    (hdst : dst < newSt.buckets)
    (hspec : (newSt.entries[dst]'hdst).isSpecial = true)
    (hreach :
      newSt.buckets = 4 ∨
      ∃ step lane : Nat,
        step < newSt.buckets ∧ lane < 8 ∧
        (probeGroupPos (hash k) newSt.buckets step + lane) % newSt.buckets = dst ∧
        (∀ s l : Nat, s < step → l < 8 →
          newSt.laneByte hash (probeGroupPos (hash k) newSt.buckets s) l ≠ TAG_EMPTY)) :
    let newSt' : SwissTableState K V :=
      { entries := newSt.entries.set dst (.full k v)
        growthLeft := newSt.growthLeft - 1
        items := newSt.items + 1 }
    0 < newSt.growthLeft ∧
    newSt.entries[dst]'hdst = .empty ∧
    newSt'.mirroredCtrl hash =
      setCtrl newSt.buckets (newSt.mirroredCtrl hash) dst (h2Tag (hash k)) ∧
    ResizeScanInv hash oldEntries (scanned + 1) newSt' := by
  rcases hinv with ⟨hnew, hne, _, hnd_old, hfit, hitems, hdel0, hgl, hkv⟩
  rcases hnew with ⟨hnil, _, _⟩ | ⟨newK, hk2, hk30, hlen, hitems_cnt, hsum, hnd_new, hprobe⟩
  · exact False.elim (hne hnil)
  have htake : oldEntries.take (scanned + 1) = oldEntries.take scanned ++ [.full k v] := by
    rw [List.take_succ_eq_append_getElem hscan, hsrc]
  have hcnt_succ : (oldEntries.take (scanned + 1)).countP BucketEntry.isFull = newSt.items + 1 := by
    rw [htake, List.countP_append, hitems]; simp [BucketEntry.isFull]
  have hgl_pos : 0 < newSt.growthLeft := by
    have hle := countP_take_le BucketEntry.isFull oldEntries (scanned + 1)
    change oldEntries.countP BucketEntry.isFull ≤ bucketToGrowthLeft newSt.entries.length at hfit
    change newSt.growthLeft = bucketToGrowthLeft newSt.entries.length - newSt.items at hgl
    omega
  have hdst_empty : newSt.entries[dst]'hdst = .empty := by
    cases hcur : newSt.entries[dst]'hdst with
    | empty => rfl
    | full _ _ => rw [hcur] at hspec; exact Bool.noConfusion hspec
    | deleted => exact False.elim (List.countP_eq_zero.mp hdel0 .deleted (hcur ▸ List.getElem_mem hdst) rfl)
  have hmiss : ∀ (i : Nat) (v' : V), newSt.entries[i]? ≠ some (.full k v') := by
    intro i v' hi
    obtain ⟨j, hj⟩ := (hkv k v').mp ⟨i, hi⟩
    have hj_scan : j < scanned := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      rw [List.length_take_of_le (by omega)] at this; exact this
    rw [List.getElem?_take_of_lt hj_scan] at hj
    have hscan_old : oldEntries[scanned]? = some (.full k v) := by
      rw [List.getElem?_eq_getElem hscan, hsrc]
    have huniq := nodup_filterMap_key?_unique hnd_old hj hscan_old
    omega
  let newSt' : SwissTableState K V :=
    { entries := newSt.entries.set dst (.full k v)
      growthLeft := newSt.growthLeft - 1
      items := newSt.items + 1 }
  have hlen' : (newSt.entries.set dst (.full k v)).length = 2 ^ newK := by simp [hlen]
  have hdst_get : newSt.entries[dst]? = some .empty := by rw [List.getElem?_eq_getElem hdst, hdst_empty]
  have hfull' : (newSt.entries.set dst (.full k v)).countP BucketEntry.isFull = newSt.items + 1 := by
    have h := countP_set BucketEntry.isFull newSt.entries hdst_get (new := .full k v)
    simp only [BucketEntry.isFull, Bool.false_eq_true, ↓reduceIte] at h
    omega
  have hdel' : (newSt.entries.set dst (.full k v)).countP BucketEntry.isDeleted = 0 := by
    have h := countP_set BucketEntry.isDeleted newSt.entries hdst_get (new := .full k v)
    simp only [BucketEntry.isDeleted, Bool.false_eq_true, ↓reduceIte] at h
    omega
  have hnd' : ((newSt.entries.set dst (.full k v)).filterMap BucketEntry.key?).Nodup :=
    nodup_filterMap_key?_set_nonfull hnd_new hdst (by rw [hdst_empty]; rfl) hmiss
  have hlane_ne : ∀ (pos lane : Nat),
      newSt.laneByte hash pos lane ≠ TAG_EMPTY → newSt'.laneByte hash pos lane ≠ TAG_EMPTY := by
    intro pos lane hne_tag
    change groupLaneByte ((newSt.entries.set dst (.full k v)).map (BucketEntry.ctrlByte hash)) pos lane ≠ TAG_EMPTY
    rw [List.map_set, groupLaneByte_set _ (by simp; exact hdst)]
    split
    · rename_i hpad; exfalso; apply hne_tag
      exact groupLaneByte_of_four_pad hpad.1 hpad.2.1 hpad.2.2
    · split
      · exact h2Tag_ne_tagEmpty (hash k)
      · exact hne_tag
  have hprobe' : ∀ (idx : Nat) (key : K) (val : V),
      (newSt.entries.set dst (.full k v))[idx]? = some (.full key val) →
      ∃ step lane : Nat,
        step < (newSt.entries.set dst (.full k v)).length ∧ lane < 8 ∧
        ¬ ((newSt.entries.set dst (.full k v)).length = 4 ∧
            4 ≤ probeGroupPos (hash key) (newSt.entries.set dst (.full k v)).length step + lane ∧
            probeGroupPos (hash key) (newSt.entries.set dst (.full k v)).length step + lane < 8) ∧
        (probeGroupPos (hash key) (newSt.entries.set dst (.full k v)).length step + lane) %
          (newSt.entries.set dst (.full k v)).length = idx ∧
        (∀ s l : Nat, s < step → l < 8 →
          newSt'.laneByte hash (probeGroupPos (hash key) (newSt.entries.set dst (.full k v)).length s) l ≠
            TAG_EMPTY) := by
    intro idx key val hget
    have hlen_eq : (newSt.entries.set dst (.full k v)).length = newSt.entries.length := List.length_set
    by_cases hidx : idx = dst
    · subst idx
      rw [List.getElem?_set_self hdst] at hget
      injection hget with heq; injection heq with hk' hv'; subst hk' hv'
      by_cases hlen4 : newSt.entries.length = 4
      · have hpos4 : probeGroupPos (hash k) 4 0 < 4 := by
          rw [probeGroupPos_zero]; exact Nat.mod_lt _ (by decide)
        have hcov := four_window_covers_bucket
          (primary := (newSt.entries.set dst (.full k v)).map (BucketEntry.ctrlByte hash))
          (pos := probeGroupPos (hash k) 4 0) (idx := dst)
          (by simp [hlen4]) hpos4 (by change dst < newSt.entries.length at hdst; omega)
        exact ⟨0, _, by rw [hlen_eq, hlen4]; decide, hcov.1,
          fun h => hcov.2.1 (by rw [hlen_eq, hlen4] at h; exact h.2),
          by rw [hlen_eq, hlen4]; exact hcov.2.2.1, fun _ _ hs => by omega⟩
      · rcases hreach with hb4 | ⟨step, lane, hst, hln, hmod, hnoemp⟩
        · exact False.elim (hlen4 hb4)
        · refine ⟨step, lane, hlen_eq ▸ hst, hln, fun h => hlen4 (hlen_eq ▸ h.1), hlen_eq ▸ hmod, ?_⟩
          intro s l hs hl; rw [hlen_eq]; exact hlane_ne _ _ (hnoemp s l hs hl)
    · rw [List.getElem?_set_ne (Ne.symm hidx)] at hget
      obtain ⟨step, lane, hst, hln, hnotpad, hmod, hnoemp⟩ := hprobe idx key val hget
      exact ⟨step, lane, hlen_eq ▸ hst, hln, hlen_eq ▸ hnotpad, hlen_eq ▸ hmod,
        fun s l hs hl => hlen_eq ▸ hlane_ne _ _ (hnoemp s l hs hl)⟩
  have hinv' : newSt'.Inv hash := Or.inr ⟨newK, hk2, hk30, hlen', hfull'.symm, by dsimp only [newSt']; omega, hnd', hprobe'⟩
  have hmir' : newSt'.mirroredCtrl hash =
      setCtrl newSt.buckets (newSt.mirroredCtrl hash) dst (h2Tag (hash k)) := by
    change mirrorCtrlBytes (newSt.entries.set dst (.full k v)).length
        ((newSt.entries.set dst (.full k v)).map (BucketEntry.ctrlByte hash)) =
      setCtrl newSt.entries.length
        (mirrorCtrlBytes newSt.entries.length (newSt.entries.map (BucketEntry.ctrlByte hash)))
        dst (h2Tag (hash k))
    rw [hlen', hlen, List.map_set,
        setCtrl_mirrorCtrlBytes (h2Tag (hash k)) hk2 hk30 (by simp [hlen]) (by rw [← hlen]; exact hdst)]
    rfl
  have hne' : newSt.entries.set dst (.full k v) ≠ [] := by
    intro h; have := congrArg List.length h; simp [hlen'] at this
  have hkv' : ∀ (kq : K) (vq : V),
      (∃ i : Nat, (newSt.entries.set dst (.full k v))[i]? = some (.full kq vq)) ↔
      (∃ i : Nat, (oldEntries.take (scanned + 1))[i]? = some (.full kq vq)) := by
    intro kq vq; rw [htake]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hid : i = dst
      · subst i; rw [List.getElem?_set_self hdst] at hi
        injection hi with heq; injection heq with hk' hv'; subst hk' hv'
        exact ⟨(oldEntries.take scanned).length, by rw [List.getElem?_append_right (Nat.le_refl _)]; simp⟩
      · rw [List.getElem?_set_ne (Ne.symm hid)] at hi
        obtain ⟨j, hj⟩ := (hkv kq vq).mp ⟨i, hi⟩
        exact ⟨j, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]; exact hj⟩
    · rintro ⟨i, hi⟩
      by_cases hlt : i < (oldEntries.take scanned).length
      · rw [List.getElem?_append_left hlt] at hi
        obtain ⟨j, hj⟩ := (hkv kq vq).mpr ⟨i, hi⟩
        have hne_j : j ≠ dst := fun heq => by subst heq; rw [hdst_get] at hj; simp at hj
        exact ⟨j, by rw [List.getElem?_set_ne (Ne.symm hne_j)]; exact hj⟩
      · rw [List.getElem?_append_right (by omega)] at hi
        cases hidx : i - (oldEntries.take scanned).length with
        | zero =>
          rw [hidx] at hi; simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          injection hi with hk' hv'; subst hk' hv'
          exact ⟨dst, List.getElem?_set_self hdst⟩
        | succ _ => rw [hidx] at hi; simp at hi
  refine ⟨hgl_pos, hdst_empty, hmir', hinv', hne', by omega, hnd_old,
    by simpa [SwissTableState.buckets] using hfit, hcnt_succ.symm, hdel', ?_, hkv'⟩
  change newSt.growthLeft - 1 = bucketToGrowthLeft (newSt.entries.set dst (.full k v)).length - (newSt.items + 1)
  change newSt.growthLeft = bucketToGrowthLeft newSt.entries.length - newSt.items at hgl
  rw [List.length_set]; omega

/-- Completion theorem at `scanned = oldEntries.length`: `newSt` satisfies `SwissTableState.Inv`,
    has zero tombstones, `items = oldEntries.countP isFull`, `growthLeft = bucketToGrowthLeft
    newSt.buckets - items`, and exact key-value preservation. -/
theorem ResizeScanInv.finish {K V : Type} {hash : K → BitVec 64}
    {oldEntries : List (BucketEntry K V)} {newSt : SwissTableState K V}
    (hinv : ResizeScanInv hash oldEntries oldEntries.length newSt) :
    newSt.Inv hash ∧
    newSt.items = oldEntries.countP BucketEntry.isFull ∧
    newSt.entries.countP BucketEntry.isDeleted = 0 ∧
    newSt.growthLeft = bucketToGrowthLeft newSt.buckets - newSt.items ∧
    (∀ (k : K) (v : V),
      (∃ i : Nat, newSt.entries[i]? = some (.full k v)) ↔
      (∃ i : Nat, oldEntries[i]? = some (.full k v))) := by
  rcases hinv with ⟨hnew, _, _, _, _, hitems, hdel0, hgl, hkv⟩
  rw [List.take_length] at hitems hkv
  exact ⟨hnew, hitems, hdel0, hgl, hkv⟩

/-- Completion corollary with `lookupKey`: at `scanned = oldEntries.length`,
    `∀ k, lookupKey k newSt.entries = lookupKey k oldEntries`. -/
theorem ResizeScanInv.finish_lookupKey {K V : Type} [DecidableEq K] {hash : K → BitVec 64}
    {oldEntries : List (BucketEntry K V)} {newSt : SwissTableState K V}
    (hinv : ResizeScanInv hash oldEntries oldEntries.length newSt) :
    ∀ k : K, lookupKey k newSt.entries = lookupKey k oldEntries := by
  intro k; have h := hinv.lookupKey_eq k; rwa [List.take_length] at h

/-! ## 4. NEON / Bitmask Resize Scan Helpers -/

/-- 8-bit mask of `.full` (bit 7 = 0) lanes in the 8-byte control group starting at `pos`. -/
@[expose] def groupFullMask {K V : Type} (hash : K → BitVec 64)
    (entries : List (BucketEntry K V)) (pos : Nat) : BitVec 8 :=
  packMask8 (fun l => !(groupLaneByte (entries.map (BucketEntry.ctrlByte hash)) pos l).getLsbD 7)

/-- 8-bit mask of special (`TAG_EMPTY` or `TAG_DELETED`, bit 7 = 1) lanes at `pos`. -/
@[expose] def groupSpecialMask {K V : Type} (hash : K → BitVec 64)
    (entries : List (BucketEntry K V)) (pos : Nat) : BitVec 8 :=
  packMask8 (fun l => (groupLaneByte (entries.map (BucketEntry.ctrlByte hash)) pos l).getLsbD 7)

private theorem pow2_ge4_shape {k : Nat} (hk2 : 2 ≤ k) : 2 ^ k = 4 ∨ 8 ≤ 2 ^ k := by
  by_cases h2 : k = 2
  · left; subst h2; rfl
  · right; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k)

theorem cmgeZero8b_mirrorCtrlBytes_and_bitmask {K V : Type} {hash : K → BitVec 64}
    {entries : List (BucketEntry K V)} {k pos : Nat}
    (hk2 : 2 ≤ k) (hlen : entries.length = 2 ^ k) (hpos : pos < 2 ^ k) :
    ((pureCmgeZero8b ((leWord64 (mirrorCtrlBytes (2 ^ k)
        (entries.map (BucketEntry.ctrlByte hash))) pos).zeroExtend 128)).truncate 64) &&&
      BITMASK_MASK = expandHighBitMask (groupFullMask hash entries pos) := by
  rw [pureCmgeZero8b_eq_expandByteMask, truncate64_zeroExtend128, expandByteMask_and_bitmask]
  congr 1; apply BitVec.eq_of_getLsbD_eq; intro l hl
  unfold groupFullMask
  rw [matchFull_getLsbD _ hl, packMask8_getLsbD _ hl, truncate64_zeroExtend128]
  have hbyte := byteLane64_leWord64_mirrorCtrlBytes
    (primary := entries.map (BucketEntry.ctrlByte hash))
    (by simp only [List.length_map, hlen]; exact pow2_ge4_shape hk2) (by simp [hlen]; exact hpos) hl
  simp only [List.length_map, hlen] at hbyte
  rw [hbyte]

theorem cmltZero8b_mirrorCtrlBytes {K V : Type} {hash : K → BitVec 64}
    {entries : List (BucketEntry K V)} {k pos : Nat}
    (hk2 : 2 ≤ k) (hlen : entries.length = 2 ^ k) (hpos : pos < 2 ^ k) :
    (pureCmltZero8b ((leWord64 (mirrorCtrlBytes (2 ^ k)
        (entries.map (BucketEntry.ctrlByte hash))) pos).zeroExtend 128)).truncate 64 =
      expandByteMask (groupSpecialMask hash entries pos) := by
  rw [pureCmltZero8b_eq_expandByteMask, truncate64_zeroExtend128]
  congr 1; apply BitVec.eq_of_getLsbD_eq; intro l hl
  unfold groupSpecialMask
  rw [matchEmptyOrDeleted_getLsbD _ hl, packMask8_getLsbD _ hl, truncate64_zeroExtend128]
  have hbyte := byteLane64_leWord64_mirrorCtrlBytes
    (primary := entries.map (BucketEntry.ctrlByte hash))
    (by simp only [List.length_map, hlen]; exact pow2_ge4_shape hk2) (by simp [hlen]; exact hpos) hl
  simp only [List.length_map, hlen] at hbyte
  rw [hbyte]

theorem cmltZero8b_mirrorCtrlBytes_and_bitmask {K V : Type} {hash : K → BitVec 64}
    {entries : List (BucketEntry K V)} {k pos : Nat}
    (hk2 : 2 ≤ k) (hlen : entries.length = 2 ^ k) (hpos : pos < 2 ^ k) :
    ((pureCmltZero8b ((leWord64 (mirrorCtrlBytes (2 ^ k)
        (entries.map (BucketEntry.ctrlByte hash))) pos).zeroExtend 128)).truncate 64) &&&
      BITMASK_MASK = expandHighBitMask (groupSpecialMask hash entries pos) := by
  rw [cmltZero8b_mirrorCtrlBytes hk2 hlen hpos, expandByteMask_and_bitmask]

private theorem clz64_loop_le (bv : BitVec 64) : ∀ k : Nat, k ≤ 64 → clz64.loop bv k ≤ 64
  | 0, _ => Nat.le_refl 64
  | k + 1, hk => by
    unfold clz64.loop
    split
    · omega
    · exact clz64_loop_le bv k (by omega)

theorem clz64_le_64 (bv : BitVec 64) : clz64 bv ≤ 64 :=
  clz64_loop_le bv 64 (Nat.le_refl 64)

theorem clz64_rbit64_expandHighBitMask_div8 (m8 : BitVec 8) :
    clz64 (rbit64 (expandHighBitMask m8)) / 8 = lowestSetBit8 m8 := by
  have h := congrArg BitVec.toNat (clz64_rbit64_expandHighBitMask_shr3 m8)
  have hclz := clz64_le_64 (rbit64 (expandHighBitMask m8))
  have hlow := lowestSetBit8_le_eight m8
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at h
  rw [Nat.mod_eq_of_lt (by omega : clz64 (rbit64 (expandHighBitMask m8)) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : lowestSetBit8 m8 < 2 ^ 64)] at h
  exact h

@[simp] theorem expandHighBitMask_and_sub_one (m8 : BitVec 8) :
    expandHighBitMask m8 &&& (expandHighBitMask m8 - 1#64) =
      expandHighBitMask ((m8 - 1#8) &&& m8) := by
  rw [BitVec.and_comm, clearLowest_expandHighBitMask]

theorem expandHighBitMask_xor_lowest (m8 : BitVec 8) (hne : m8 ≠ 0#8) :
    expandHighBitMask m8 ^^^ (0x80#64 <<< (8 * lowestSetBit8 m8)) =
      expandHighBitMask ((m8 - 1#8) &&& m8) := by
  revert m8 hne; decide +kernel

/-- Exact characterization of full lanes in an aligned control group at `base`. -/
theorem groupFullMask_lane_iff {K V : Type} (hash : K → BitVec 64)
    {entries : List (BucketEntry K V)} {base l : Nat}
    (hb : entries.length = 4 ∨ 8 ≤ entries.length)
    (h4_base : entries.length = 4 → base = 0)
    (h8_base : 8 ≤ entries.length → base + 8 ≤ entries.length)
    (hl : l < 8) :
    (groupFullMask hash entries base).getLsbD l = true ↔
      ∃ hlt : base + l < entries.length, (entries[base + l]'hlt).isFull = true := by
  unfold groupFullMask
  rw [packMask8_getLsbD _ hl]
  rcases hb with h4 | h8
  · have hb0 : base = 0 := h4_base h4; subst hb0
    by_cases hl4 : l < 4
    · rw [groupLaneByte_of_four_bucket (by simp [h4]) (by omega)]
      simp only [Nat.zero_add, Nat.mod_eq_of_lt hl4, List.getElem_map, BucketEntry.ctrlByte_getLsbD_7]
      have hlt : l < entries.length := by omega
      cases he : entries[l]'hlt <;> simp [he, BucketEntry.isSpecial, BucketEntry.isFull, hlt]
    · rw [groupLaneByte_of_four_pad (by simp [h4]) (by omega) (by omega)]
      simp only [tagEmpty_getLsbD_7, Bool.not_true, Bool.false_eq_true, false_iff, not_exists]
      intro hlt; omega
  · have hlt : base + l < entries.length := by have := h8_base h8; omega
    rw [groupLaneByte_of_ge_eight (by simp [h8])]
    simp only [List.length_map, Nat.mod_eq_of_lt hlt, List.getElem_map, BucketEntry.ctrlByte_getLsbD_7]
    cases he : entries[base + l]'hlt <;> simp [he, BucketEntry.isSpecial, BucketEntry.isFull, hlt]

/-- Alignment invariant connecting the current NEON bitmask `m8` in group `base` to `scanned` in
    `ResizeScanInv`. -/
@[expose] def GroupMaskAligned {K V : Type} (oldEntries : List (BucketEntry K V))
    (base scanned : Nat) (m8 : BitVec 8) : Prop :=
  base ≤ scanned ∧
  scanned ≤ min (base + 8) oldEntries.length ∧
  (∀ l : Nat, l < 8 →
    (m8.getLsbD l = true ↔
      scanned ≤ base + l ∧ ∃ hlt : base + l < oldEntries.length,
        (oldEntries[base + l]'hlt).isFull = true))

theorem GroupMaskAligned.of_groupFullMask {K V : Type} (hash : K → BitVec 64)
    {oldEntries : List (BucketEntry K V)} {base : Nat}
    (hb : oldEntries.length = 4 ∨ 8 ≤ oldEntries.length)
    (h4_base : oldEntries.length = 4 → base = 0)
    (h8_base : 8 ≤ oldEntries.length → base + 8 ≤ oldEntries.length) :
    GroupMaskAligned oldEntries base base (groupFullMask hash oldEntries base) := by
  refine ⟨Nat.le_refl _, ?_, fun l hl => ?_⟩
  · rcases hb with h4 | h8
    · have := h4_base h4; omega
    · have := h8_base h8; omega
  · rw [groupFullMask_lane_iff hash hb h4_base h8_base hl]
    exact ⟨fun h => ⟨Nat.le_add_right _ _, h⟩, fun h => h.2⟩

/-- Stepping a non-zero NEON bitmask `m8` to `lane = lowestSetBit8 m8` yields:
    all slots in `[scanned, base + lane)` are non-full (ready for `ResizeScanInv.step_skip_range`),
    `oldEntries[base + lane]` is `.full`, and clearing the lowest bit preserves `GroupMaskAligned`
    at `base + lane + 1`. -/
theorem GroupMaskAligned.step_lowest {K V : Type} {oldEntries : List (BucketEntry K V)}
    {base scanned : Nat} {m8 : BitVec 8}
    (hal : GroupMaskAligned oldEntries base scanned m8) (hne : m8 ≠ 0#8) :
    let lane := lowestSetBit8 m8
    lane < 8 ∧
    scanned ≤ base + lane ∧
    (∃ hlt : base + lane < oldEntries.length, (oldEntries[base + lane]'hlt).isFull = true) ∧
    (∀ i : Nat, scanned ≤ i → i < base + lane →
      (oldEntries[i]?.map BucketEntry.isFull).getD false = false) ∧
    GroupMaskAligned oldEntries base (base + lane + 1) ((m8 - 1#8) &&& m8) := by
  obtain ⟨hlane, hbit, hfirst⟩ := lowestSetBit8_spec hne
  obtain ⟨hscan_ge, hscan_le, hbits⟩ := hal
  obtain ⟨hge_lane, hlt_lane, hfull_lane⟩ := (hbits _ hlane).mp hbit
  refine ⟨hlane, hge_lane, ⟨hlt_lane, hfull_lane⟩, ?_, ?_⟩
  · intro i hi1 hi2
    have hl : i - base < 8 := by omega
    have hilt : i < oldEntries.length := by omega
    rw [List.getElem?_eq_getElem hilt, Option.map_some, Option.getD_some]
    cases hf : (oldEntries[i]'hilt).isFull
    · rfl
    · exfalso
      have htrue := (hbits (i - base) hl).mpr
        ⟨by omega, by omega, by simpa [show base + (i - base) = i by omega] using hf⟩
      rw [hfirst (i - base) (by omega)] at htrue
      exact Bool.noConfusion htrue
  · obtain ⟨_, hclr⟩ := clearLowest8_spec hne
    refine ⟨by omega, by omega, fun l hl => ?_⟩
    rw [hclr l hl]
    by_cases hll : l = lowestSetBit8 m8
    · subst hll; simp; omega
    · rw [decide_eq_true (show l ≠ lowestSetBit8 m8 from hll), Bool.true_and, hbits l hl]
      constructor
      · rintro ⟨_, hlt, hf⟩
        refine ⟨?_, hlt, hf⟩
        apply Classical.byContradiction; intro hle'
        have htrue := (hbits l hl).mpr ⟨by omega, hlt, hf⟩
        rw [hfirst l (by omega)] at htrue; exact Bool.noConfusion htrue
      · rintro ⟨hge', hlt, hf⟩
        exact ⟨by omega, hlt, hf⟩

/-- When `m8 = 0#8`, all remaining slots in `[scanned, min (base + 8) oldEntries.length)` are
    non-full, ready for `ResizeScanInv.step_skip_range`. -/
theorem GroupMaskAligned.finish_group {K V : Type} {oldEntries : List (BucketEntry K V)}
    {base scanned : Nat} (hal : GroupMaskAligned oldEntries base scanned 0#8) :
    ∀ i : Nat, scanned ≤ i → i < min (base + 8) oldEntries.length →
      (oldEntries[i]?.map BucketEntry.isFull).getD false = false := by
  obtain ⟨hscan_ge, _, hbits⟩ := hal
  intro i hi1 hi2
  have hl : i - base < 8 := by omega
  have hilt : i < oldEntries.length := by omega
  rw [List.getElem?_eq_getElem hilt, Option.map_some, Option.getD_some]
  cases hf : (oldEntries[i]'hilt).isFull
  · rfl
  · exfalso
    have htrue := (hbits (i - base) hl).mpr
      ⟨by omega, by omega, by simpa [show base + (i - base) = i by omega] using hf⟩
    simp at htrue

end VerifiedLibraries.RustStd.Pure.SwissTable
