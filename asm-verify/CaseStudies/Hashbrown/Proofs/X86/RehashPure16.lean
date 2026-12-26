/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.MapSpecs
public import CaseStudies.Hashbrown.Proofs.X86.Erase16

/-!
# Pure Contracts, Capacity Arithmetic, & Resize Invariant for `RawTable::reserve_rehash` (`RehashPure16`)

Provides:
1. `memmoveDisjointV4Spec` / `memmoveDisjointFnSpec` and `reserveRehashOneV4Spec` /
   `reserveRehashOneFnSpec` (System V AMD64 V4/V5 contracts).
2. x86-64 `fullCapacity`, `capacityToBuckets` (small `< 15` and large `≥ 15` magic-div7 + `bsr64`),
   and allocation-size no-overflow lemmas.
3. `SwissTableInv16_insert_empty` and the 16-byte `ResizeScanInv16` migration invariant.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.X86

open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open CaseStudies.Hashbrown.Pure
open scoped X86.SepNotation

/-! ## 1. `memmove` (Disjoint) & `reserve_rehash(map, 1, _, 1)` Contracts -/

/-- Disjoint `memmove(dst, src, n)` copying `srcBs` (`srcBs.length = n`) into `dst`. -/
@[expose] def memmoveDisjointV4Spec (dst src : BitVec 64) (dstOld srcBs : List (BitVec 8)) :
    V4CallSpec X86.SepProp where
  cc := ccSysv6
  pre := fun args => match args with
    | [.int .w64 d, .int .w64 s, .int .w64 n, _, _, _] =>
      ⌜d = dst ∧ s = src ∧ n.toNat = srcBs.length ∧ dstOld.length = srcBs.length⌝ ∗
      X86.ptsTo dst .full dstOld ∗ X86.ptsTo src .full srcBs
    | _ => ⌜False⌝
  post := fun _ rets =>
    ⌜rets = [.int .w64 dst]⌝ ∗ X86.ptsTo dst .full srcBs ∗ X86.ptsTo src .full srcBs

@[expose] def memmoveDisjointFnSpec (dst src : BitVec 64) (dstOld srcBs : List (BitVec 8))
    (stackNeed : Nat := 32) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec := memmoveDisjointV4Spec dst src dstOld srcBs

/-- Whether `reserve_rehash(entries, additional=1)` allocates a new backing table (rather than
    rehashing in place). -/
@[expose] def reserveRehashWillResize (entries : List Pure.BucketEntry) : Bool :=
  entries.isEmpty ||
    decide (fullCapacity entries.length / 2 < entries.countP Pure.BucketEntry.isFull + 1)

/-- Target bucket count after `reserve_rehash(entries, additional=1)`. -/
@[expose] def reserveRehashNextBuckets (entries : List Pure.BucketEntry) : Nat :=
  if entries.isEmpty then 4
  else if entries.countP Pure.BucketEntry.isFull + 1 ≤ fullCapacity entries.length / 2 then
    entries.length
  else
    capacityToBuckets (max (fullCapacity entries.length + 1) (entries.countP Pure.BucketEntry.isFull + 1))

/-- Live-used pool cost after `reserve_rehash(entries, additional=1)`. -/
@[expose] def reserveRehashPostLiveUsed (M : HbAllocModel) (entries : List Pure.BucketEntry)
    (liveUsed : Nat) : Nat :=
  if reserveRehashWillResize entries then
    liveUsed + M.cost (tableAllocBytes16 (reserveRehashNextBuckets entries)) - M.liveCost entries
  else
    liveUsed

/-- System V AMD64 V4 contract for `RawTable::reserve_rehash(mapPtr, 1, _, Infallible=1)`. -/
@[expose] def reserveRehashOneV4Spec (M : HbAllocModel) (mapPtr : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool) : V4CallSpec X86.SepProp where
  cc := ccSysv6
  pre := fun args => match args with
    | [.int .w64 p, .int .w64 add, _, .int .w64 fall, _, _] =>
      ⌜p = mapPtr ∧ add = 1#64 ∧ fall.truncate 8 = 1#8 ∧
        M.liveCost entries ≤ liveUsed ∧
        liveUsed ≤ netBudget ∧
        (reserveRehashWillResize entries = true →
          entries.length ≤ 2 ^ 29 ∧
          liveUsed + M.cost (tableAllocBytes16 (reserveRehashNextBuckets entries)) ≤ netBudget)⌝ ∗
      U64MapOwn M.Block mapPtr entries m ∗
      M.Pool netBudget liveUsed (liveTableCount entries) sc
    | _ => ⌜False⌝
  post := fun _ rets =>
    ∃ₛ (entries₁ : List Pure.BucketEntry) (h₁ : RawMapHdr),
      ⌜rets = [.int .w64 0xffffffffffffffff#64] ∧
        entries₁.length = reserveRehashNextBuckets entries ∧
        entries₁ ≠ [] ∧
        0 < h₁.growthLeft.toNat ∧
        entries₁.countP Pure.BucketEntry.isDeleted = 0 ∧
        mapPtr ≠ 0#64 ∧
        mapPtr.toNat % 8 = 0 ∧
        mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
        SwissTableInv16 entries₁ h₁.growthLeft.toNat h₁.items.toNat ∧
        Pure.RefinesAssocMap entries₁ m⌝ ∗
      rawMapHdrOwn mapPtr .full h₁ ∗
      TableBackingOwn M.Block h₁ entries₁ ∗
      M.Pool netBudget (reserveRehashPostLiveUsed M entries liveUsed) 1 sc

@[expose] def reserveRehashOneFnSpec (M : HbAllocModel) (mapPtr : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool)
    (stackNeed : Nat := 2560) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec := reserveRehashOneV4Spec M mapPtr entries m netBudget liveUsed sc

/-! ## 2. x86-64 `fullCapacity` & `capacityToBuckets` Hardware Arithmetic -/

theorem fullCapacity_pow2_eq {k : Nat} (hk2 : 2 ≤ k) :
    fullCapacity (2 ^ k) = if k = 2 then 3 else 7 * 2 ^ (k - 3) := by
  unfold fullCapacity
  by_cases h2 : k = 2
  · subst h2; decide
  · by_cases h3eq : k = 3
    · subst h3eq; decide
    · have h4 : 4 ≤ k := by omega
      have hGe16 : 16 ≤ 2 ^ k := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) h4
        have h16 : 2 ^ 4 = 16 := by decide
        omega
      have hNot0 : ¬(2 ^ k = 0) := by omega
      have hNotLe8 : ¬(2 ^ k ≤ 8) := by omega
      simp only [h2, hNot0, hNotLe8, ↓reduceIte]
      have hMul : 2 ^ k = 2 ^ (k - 3) * 8 := by
        rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      rw [hMul, Nat.mul_div_left _ (by omega)]; omega

theorem fullCapacity16_x86_mask {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    let bMask : BitVec 64 := BitVec.ofNat 64 (2 ^ k - 1)
    let b : BitVec 64 := bMask + 1#64
    let r : BitVec 64 := (b &&& 0xfffffffffffffff8#64) - (b >>> 3)
    (if bMask < 8#64 then bMask else r) = BitVec.ofNat 64 (fullCapacity (2 ^ k)) := by
  have hLe30 : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hPow30 : 2 ^ 30 = 1073741824 := by decide
  have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hPos : 0 < 2 ^ k := Nat.pow_pos (by omega)
  by_cases h2 : k = 2
  · subst h2; decide
  · by_cases h3eq : k = 3
    · subst h3eq; decide
    · have h3 : 3 ≤ k := by omega
      have hGe16 : 16 ≤ 2 ^ k := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ k)
        have h16 : 2 ^ 4 = 16 := by decide
        omega
      have hNotLt : ¬(BitVec.ofNat 64 (2 ^ k - 1) < 8#64) := by
        intro hlt
        have hN : (BitVec.ofNat 64 (2 ^ k - 1)).toNat < (8#64 : BitVec 64).toNat := hlt
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hN
        have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
        omega
      dsimp only
      simp only [hNotLt, ↓reduceIte]
      have hbEq : BitVec.ofNat 64 (2 ^ k - 1) + 1#64 = BitVec.ofNat 64 (2 ^ k) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
          Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ k),
          Nat.mod_eq_of_lt (by omega : 2 ^ k < 2 ^ 64)]
      rw [hbEq]
      have hAnd8 : (BitVec.ofNat 64 (2 ^ k) &&& 0xfffffffffffffff8#64) = BitVec.ofNat 64 (2 ^ k) := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and]
        by_cases hi3 : i < 3
        · have h0 : (BitVec.ofNat 64 (2 ^ k)).getLsbD i = false := by
            simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
              Nat.testBit_eq_decide_div_mod_eq]
            have hEven : 2 ∣ 2 ^ k / 2 ^ i := by
              rw [Nat.pow_div (by omega) (by omega)]
              exact Nat.pow_dvd_pow 2 (by omega : 1 ≤ k - i)
            simp [Nat.mod_eq_zero_of_dvd hEven]
          simp [h0]
        · have h1 : (0xfffffffffffffff8#64 : BitVec 64).getLsbD i = true := by
            have hAll : ∀ j : Fin 64, ¬(j.val < 3) → (0xfffffffffffffff8#64 : BitVec 64).getLsbD j.val = true := by
              decide
            exact hAll ⟨i, hi⟩ hi3
          simp [h1]
      rw [hAnd8]
      have hPowSub : 2 ^ (k - 3) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have hShr3 : (BitVec.ofNat 64 (2 ^ k) >>> 3) = BitVec.ofNat 64 (2 ^ (k - 3)) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
        have hEq : 2 ^ k = 2 ^ (k - 3) * 2 ^ 3 := by rw [← Nat.pow_add, Nat.sub_add_cancel h3]
        rw [hEq, Nat.mul_div_left _ (by decide)]
      rw [hShr3, fullCapacity_pow2_eq hk2, ite_eq_right h2]
      apply BitVec.eq_of_toNat_eq
      have hMul8 : 2 ^ k = 8 * 2 ^ (k - 3) := by
        rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add, Nat.add_sub_cancel' h3]
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 2 ^ k < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 2 ^ (k - 3) < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 7 * 2 ^ (k - 3) < 2 ^ 64)]
      have hSubEq : 2 ^ 64 - 2 ^ (k - 3) + 2 ^ k = 7 * 2 ^ (k - 3) + 2 ^ 64 := by omega
      rw [hSubEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem capacityToBuckets_small_x86 {c : BitVec 64} (hPos : 0 < c.toNat) (hLt15 : c.toNat < 15) :
    let rax : BitVec 64 := ((c.truncate 32).zeroExtend 64 &&& 8#64) + 8#64
    (if c < 4#64 then 4#64 else rax) = BitVec.ofNat 64 (capacityToBuckets c.toNat) := by
  have hcEq : c = BitVec.ofNat 64 c.toNat := by simp
  dsimp only
  rw [hcEq]
  revert hPos hLt15
  generalize c.toNat = n
  intro hPos hLt15
  have hAll : ∀ m : Fin 15, 0 < m.val →
      (if BitVec.ofNat 64 m.val < 4#64 then (4#64 : BitVec 64)
       else (((BitVec.ofNat 64 m.val).truncate 32).zeroExtend 64 &&& 8#64) + 8#64) =
      BitVec.ofNat 64 (capacityToBuckets m.val) := by decide
  have hEq := hAll ⟨n, hLt15⟩ hPos
  have hMod : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hMod]
  exact hEq

theorem magic_div7_eq {x : Nat} (hx : x < 2 ^ 33) :
    let mulHi : Nat := (x * 0x2492492492492493) / 2 ^ 64
    (((x - mulHi) / 2) + mulHi) / 4 = x / 7 := by
  have hM : 0x2492492492492493 = 2635249153387078803 := rfl
  have h232 : 2 ^ 32 = 4294967296 := by decide
  have h264 : 2 ^ 64 = 18446744073709551616 := by
    rw [show (64 : Nat) = 32 + 32 by decide, Nat.pow_add, h232]
  have h233 : 2 ^ 33 = 8589934592 := by decide
  dsimp only
  rw [hM, h264]
  omega

theorem capacityToBuckets_large_pow2 {c : Nat} (hGe15 : 15 ≤ c) (hLe : c ≤ 7 * 2 ^ 27) :
    ∃ k : Nat, 5 ≤ k ∧ k ≤ 30 ∧ capacityToBuckets c = 2 ^ k ∧
      c ≤ fullCapacity (2 ^ k) ∧
      2 ^ (k - 1) ≤ (8 * c) / 7 - 1 ∧ (8 * c) / 7 - 1 < 2 ^ k := by
  unfold capacityToBuckets
  have hNot0 : ¬(c = 0) := by omega
  have hNot4 : ¬(c < 4) := by omega
  have hNot8 : ¬(c < 8) := by omega
  have hNot15 : ¬(c < 15) := by omega
  simp only [hNot0, hNot4, hNot8, hNot15, ↓reduceIte]
  let req := (8 * c) / 7
  have hReqGe : 17 ≤ req := by omega
  have hReqLe : req ≤ 2 ^ 30 := by
    have h27 : 2 ^ 27 = 134217728 := by decide
    have h30 : 2 ^ 30 = 1073741824 := by decide
    omega
  let h := Nat.log2 (req - 1)
  have hNe0 : req - 1 ≠ 0 := by omega
  have hLo : 2 ^ h ≤ req - 1 := Nat.log2_self_le hNe0
  have hHi : req - 1 < 2 ^ (h + 1) := Nat.lt_log2_self
  have hh4 : 4 ≤ h := by
    by_cases hlt : h < 4
    · exfalso
      have : 2 ^ (h + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      have h16 : 2 ^ 4 = 16 := by decide
      omega
    · omega
  have hh29 : h ≤ 29 := by
    by_cases hgt : 29 < h
    · exfalso
      have : 2 ^ 30 ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · omega
  have hCondIff : ∀ m, 3 ≤ m → (c ≤ (2 ^ m / 8) * 7 ↔ req ≤ 2 ^ m) := by
    intro m hm
    have hMul8 : 2 ^ m = 2 ^ (m - 3) * 8 := by
      rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add, Nat.sub_add_cancel hm]
    rw [hMul8, Nat.mul_div_left _ (by omega)]
    show c ≤ 2 ^ (m - 3) * 7 ↔ (8 * c) / 7 ≤ 2 ^ (m - 3) * 8
    omega
  have hNext : Pure.nextPow2BucketsAux 30 32 c = 2 ^ (h + 1) := by
    have hAux : ∀ (fuel m : Nat), 5 ≤ m → m ≤ h + 1 → (h + 1) - m < fuel →
        Pure.nextPow2BucketsAux fuel (2 ^ m) c = 2 ^ (h + 1) := by
      intro fuel
      induction fuel with
      | zero => intro m _ _ hlt; omega
      | succ fuel' ih =>
        intro m hm5 hmLe hlt
        unfold Pure.nextPow2BucketsAux
        simp only [hCondIff m (by omega)]
        by_cases hEq : m = h + 1
        · subst hEq; simp [show req ≤ 2 ^ (h + 1) by omega]
        · have hLeH : 2 ^ m ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) (by omega)
          have hNotLe : ¬(req ≤ 2 ^ m) := by omega
          simp only [hNotLe, ↓reduceIte]
          rw [show 2 * 2 ^ m = 2 ^ (m + 1) by rw [Nat.pow_succ, Nat.mul_comm]]
          exact ih (m + 1) (by omega) (by omega) (by omega)
    exact hAux 30 5 (Nat.le_refl _) (by omega) (by omega)
  refine ⟨h + 1, by omega, by omega, hNext, ?_, hLo, hHi⟩
  rw [fullCapacity_pow2_eq (by omega), ite_eq_right (by omega)]
  have h8 : 2 ^ (h + 1) = 8 * 2 ^ (h + 1 - 3) := by
    rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
  omega

theorem bsr64_shift_pow2 {y : BitVec 64} {h : Nat} (hh4 : 4 ≤ h) (hh29 : h ≤ 29)
    (hLo : 2 ^ h ≤ y.toNat) (hHi : y.toNat < 2 ^ (h + 1)) :
    let clz := bvClz y
    let bsr := 63#64 - BitVec.ofNat 64 clz
    let cl : BitVec 64 := (~~~(bsr.truncate 32)).zeroExtend 64
    ((0xffffffffffffffff#64 : BitVec 64) >>> (cl &&& 63#64)) + 1#64 = BitVec.ofNat 64 (2 ^ (h + 1)) := by
  have hPow30 : 2 ^ 30 = 1073741824 := by decide
  have hLe30 : 2 ^ (h + 1) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) (by omega)
  have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hyClz : bvClz y = 63 - h := by
    have hBitH : y.getLsbD h = true := by
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
          Nat.testBit_eq_decide_div_mod_eq]
      have hDiv1 : y.toNat / 2 ^ h = 1 := by
        have h2 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
        have hPos : 0 < 2 ^ h := Nat.pow_pos (by omega)
        have hGe1 : 1 ≤ y.toNat / 2 ^ h := Nat.le_div_iff_mul_le hPos |>.mpr (by omega)
        have hLt2 : y.toNat / 2 ^ h < 2 := Nat.div_lt_iff_lt_mul hPos |>.mpr (by omega)
        omega
      simp [hDiv1]
    have hAbove : ∀ j, h < j → j < 64 → y.getLsbD j = false := by
      intro j hj hj64
      rw [BitVec.getLsbD_eq_getElem hj64, BitVec.getElem_eq_testBit_toNat,
          Nat.testBit_eq_decide_div_mod_eq]
      have hPow : 2 ^ (h + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      have hDiv0 : y.toNat / 2 ^ j = 0 := Nat.div_eq_of_lt (by omega)
      simp [hDiv0]
    have hGo : ∀ k, h < k → k ≤ 64 → bvClz.go y k = 63 - h := by
      intro k
      induction k with
      | zero => intro hlt _; omega
      | succ k' ih =>
        intro hlt hle
        simp only [bvClz.go]
        by_cases heq : k' = h
        · subst heq; simp [hBitH]
        · have hgt : h < k' := by omega
          simp [hAbove k' hgt (by omega)]
          exact ih hgt (by omega)
    exact hGo 64 (by omega) (Nat.le_refl _)
  dsimp only
  rw [hyClz]
  have hBsr : (63#64 : BitVec 64) - BitVec.ofNat 64 (63 - h) = BitVec.ofNat 64 h := by
    apply BitVec.eq_of_toNat_eq
    have h232 : 2 ^ 32 = 4294967296 := by decide
    have h264 : 2 ^ 64 = 18446744073709551616 := by
      rw [show (64 : Nat) = 32 + 32 by decide, Nat.pow_add, h232]
    have h63 : (63#64 : BitVec 64).toNat = 63 := rfl
    rw [BitVec.toNat_sub, h63, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 63 - h < 2 ^ 64), Nat.mod_eq_of_lt (by omega : h < 2 ^ 64)]
    have hSub : 2 ^ 64 - (63 - h) + 63 = h + 2 ^ 64 := by omega
    rw [hSub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hCl : (((~~~((BitVec.ofNat 64 h).truncate 32)).zeroExtend 64) &&& 63#64) =
      BitVec.ofNat 64 (63 - h) := by
    apply BitVec.eq_of_toNat_eq
    have h232 : 2 ^ 32 = 4294967296 := by decide
    have h264 : 2 ^ 64 = 18446744073709551616 := by
      rw [show (64 : Nat) = 32 + 32 by decide, Nat.pow_add, h232]
    have hNot : (~~~((BitVec.ofNat 64 h).truncate 32)).toNat = 2 ^ 32 - 1 - h := by
      rw [BitVec.toNat_not, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : h < 2 ^ 64), Nat.mod_eq_of_lt (by omega : h < 2 ^ 32)]
    have hAnd63 : ∀ x : BitVec 64, (x &&& 63#64).toNat = x.toNat % 64 := by
      intro x
      have hEq : x &&& 63#64 = BitVec.ofNat 64 (x.toNat % 64) := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        have h63b : (63#64 : BitVec 64).getLsbD b = decide (b < 6) := by
          have hAll : ∀ j : Fin 64, (63#64 : BitVec 64).getLsbD j.val = decide (j.val < 6) := by decide
          exact hAll ⟨b, hb⟩
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and, h63b,
          show (64 : Nat) = 2 ^ 6 by decide, Nat.testBit_mod_two_pow]
        by_cases h6 : b < 6
        · simp [h6, BitVec.getLsbD_eq_getElem hb, BitVec.getElem_eq_testBit_toNat]
        · simp [h6]
      rw [hEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by omega))]
    rw [hAnd63, BitVec.zeroExtend, BitVec.toNat_setWidth, hNot,
      Nat.mod_eq_of_lt (by omega : 2 ^ 32 - 1 - h < 2 ^ 64),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 63 - h < 2 ^ 64)]
    omega
  rw [hBsr, hCl]
  apply BitVec.eq_of_toNat_eq
  have h232 : 2 ^ 32 = 4294967296 := by decide
  have h264 : 2 ^ 64 = 18446744073709551616 := by
    rw [show (64 : Nat) = 32 + 32 by decide, Nat.pow_add, h232]
  have hF64 : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by
    rw [BitVec.toNat_ofNat, h264]
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  have hShrNat : ((0xffffffffffffffff#64 : BitVec 64) >>> BitVec.ofNat 64 (63 - h)).toNat =
      (2 ^ 64 - 1) / 2 ^ (63 - h) := by
    change ((0xffffffffffffffff#64 : BitVec 64) >>> (BitVec.ofNat 64 (63 - h)).toNat).toNat = _
    rw [BitVec.toNat_ushiftRight, hF64, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 63 - h < 2 ^ 64), Nat.shiftRight_eq_div_pow]
  rw [BitVec.toNat_add, h1, hShrNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 2 ^ (h + 1) < 2 ^ 64)]
  have hProd : 2 ^ 64 = 2 ^ (h + 1) * 2 ^ (63 - h) := by
    rw [← Nat.pow_add, show (h + 1) + (63 - h) = 64 by omega]
  have hDiv : (2 ^ 64 - 1) / 2 ^ (63 - h) = 2 ^ (h + 1) - 1 := by
    have hPos1 : 0 < 2 ^ (h + 1) := Nat.pow_pos (by omega)
    have hPos2 : 0 < 2 ^ (63 - h) := Nat.pow_pos (by omega)
    have hEq : 2 ^ 64 - 1 = 2 ^ (63 - h) * (2 ^ (h + 1) - 1) + (2 ^ (63 - h) - 1) := by
      have hMulSub : 2 ^ (63 - h) * (2 ^ (h + 1) - 1) + 2 ^ (63 - h) = 2 ^ (h + 1) * 2 ^ (63 - h) := by
        rw [Nat.mul_comm, Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel]
        exact Nat.le_mul_of_pos_left _ hPos1
      omega
    rw [hEq, Nat.mul_add_div hPos2, Nat.div_eq_of_lt (by omega : 2 ^ (63 - h) - 1 < 2 ^ (63 - h)), Nat.add_zero]
  have hPos1 : 0 < 2 ^ (h + 1) := Nat.pow_pos (by omega)
  rw [hDiv, Nat.sub_add_cancel hPos1, Nat.mod_eq_of_lt (by omega)]

/-! ## 3. Pure 16-Byte Insert into Tombstone-Free Table & `ResizeScanInv16` -/

theorem probe_first_empty16_exists {entries : List Pure.BucketEntry} {gr it : Nat}
    (hInv : SwissTableInv16 entries gr it) (hNe : entries ≠ [])
    (hNoDel : entries.countP Pure.BucketEntry.isDeleted = 0)
    (h1 : BitVec 64) :
    ∃ step < entries.length,
      (∀ s < step, ∀ l < 16, groupLaneByte16 entries (probeGroupPos16 h1 entries.length s) l ≠ Pure.TAG_EMPTY ∧
        groupLaneByte16 entries (probeGroupPos16 h1 entries.length s) l ≠ Pure.TAG_DELETED) ∧
      ∃ l < 16, groupLaneByte16 entries (probeGroupPos16 h1 entries.length step) l = Pure.TAG_EMPTY := by
  obtain ⟨s0, hs0Lt, l0, hl016, hEmp0⟩ := SwissTableInv16_first_empty_group hInv hNe h1
  have hMin : ∀ n : Nat,
      (∃ s ≤ n, ∃ l < 16, groupLaneByte16 entries (probeGroupPos16 h1 entries.length s) l = Pure.TAG_EMPTY) →
      ∃ step ≤ n,
        (∀ s < step, ∀ l < 16, groupLaneByte16 entries (probeGroupPos16 h1 entries.length s) l ≠ Pure.TAG_EMPTY) ∧
        (∃ l < 16, groupLaneByte16 entries (probeGroupPos16 h1 entries.length step) l = Pure.TAG_EMPTY) := by
    intro n
    induction n with
    | zero =>
      intro ⟨s, hs, hex⟩
      have : s = 0 := by omega
      subst this; exact ⟨0, Nat.le_refl _, fun _ h => by omega, hex⟩
    | succ n' ih =>
      intro ⟨s, hs, hex⟩
      by_cases hPrev : ∃ s' ≤ n', ∃ l < 16, groupLaneByte16 entries (probeGroupPos16 h1 entries.length s') l = Pure.TAG_EMPTY
      · obtain ⟨st, hst, hno, he⟩ := ih hPrev
        exact ⟨st, by omega, hno, he⟩
      · have hsEq : s = n' + 1 := by
          by_cases hle : s ≤ n'
          · exact False.elim (hPrev ⟨s, hle, hex⟩)
          · omega
        subst hsEq
        refine ⟨n' + 1, Nat.le_refl _, fun s' hs' l hl he => hPrev ⟨s', by omega, l, hl, he⟩, hex⟩
  obtain ⟨step, hStepLe, hNoEmp, hHasEmp⟩ := hMin s0 ⟨s0, Nat.le_refl _, l0, hl016, hEmp0⟩
  have hNoDelAny : ∀ j : Nat, entries[j]? ≠ some Pure.BucketEntry.deleted := by
    intro j hj
    have hMem : Pure.BucketEntry.deleted ∈ entries := List.mem_of_getElem? hj
    have hPos : 0 < entries.countP Pure.BucketEntry.isDeleted :=
      List.countP_pos_iff.mpr ⟨.deleted, hMem, rfl⟩
    omega
  refine ⟨step, by omega, fun s hs l hl => ⟨hNoEmp s hs l hl, ?_⟩, hHasEmp⟩
  intro hDel
  unfold groupLaneByte16 at hDel
  dsimp only at hDel
  split at hDel
  · simp [Pure.TAG_EMPTY, Pure.TAG_DELETED] at hDel
  · cases hE : entries[(probeGroupPos16 h1 entries.length s + l) % entries.length]? with
    | none => simp [hE, Pure.TAG_EMPTY, Pure.TAG_DELETED] at hDel
    | some e =>
      cases e with
      | empty => simp [hE, Pure.BucketEntry.ctrlByte, Pure.TAG_EMPTY, Pure.TAG_DELETED] at hDel
      | deleted => exact hNoDelAny _ hE
      | full k' v' =>
        simp only [hE, Option.map_some, Option.getD_some, Pure.BucketEntry.ctrlByte] at hDel
        exact h2Tag_ne_deleted k' hDel

/-- Inserting a fresh key `(k, v)` into a tombstone-free table at an empty slot `newIdx` found by
    the first-empty probe (`step` with all prior steps having no `TAG_EMPTY`, OR `buckets < 16`
    pad-wrap fallback) preserves `SwissTableInv16` with `gr - 1`, `it + 1`, and `0` deleted. -/
theorem SwissTableInv16_insert_empty {entries : List Pure.BucketEntry} {gr it newIdx step lane : Nat}
    {k v : BitVec 64}
    (hInv : SwissTableInv16 entries gr it)
    (hNoDel : entries.countP Pure.BucketEntry.isDeleted = 0)
    (hGrPos : 0 < gr)
    (hFresh : ∀ (j : Nat) v', entries[j]? ≠ some (Pure.BucketEntry.full k v'))
    (hIdxLt : newIdx < entries.length)
    (hAtEmpty : entries[newIdx] = .empty)
    (hProbeNew :
      entries.length < 16 ∨
      (step < entries.length ∧ lane < 16 ∧
       (probeGroupPos16 (Pure.fxHash k) entries.length step + lane) % entries.length = newIdx ∧
       ∀ s < step, ∀ l < 16, groupLaneByte16 entries (probeGroupPos16 (Pure.fxHash k) entries.length s) l ≠ Pure.TAG_EMPTY)) :
    (entries.set newIdx (.full k v)).countP Pure.BucketEntry.isDeleted = 0 ∧
      SwissTableInv16 (entries.set newIdx (.full k v)) (gr - 1) (it + 1) := by
  rcases hInv with ⟨hNil, _, _⟩ | ⟨kPow, hk2, hk30, hLenK, hItems, hCap, hNodup, hProbe⟩
  · subst hNil; simp at hIdxLt
  have hCountSet : ∀ (p : Pure.BucketEntry → Bool),
      (entries.set newIdx (.full k v)).countP p + (if p .empty then 1 else 0) =
        entries.countP p + (if p (.full k v) then 1 else 0) := by
    intro p
    have hAux : ∀ (xs : List Pure.BucketEntry) (i : Nat) (x : Pure.BucketEntry) (hi : i < xs.length),
        (xs.set i x).countP p + (if p xs[i] then 1 else 0) = xs.countP p + (if p x then 1 else 0) := by
      intro xs
      induction xs with
      | nil => intro _ _ hi; simp at hi
      | cons a rest ih =>
        intro i x hi
        cases i with
        | zero => simp only [List.set_cons_zero, List.countP_cons, List.getElem_cons_zero]; omega
        | succ i' =>
          simp only [List.set_cons_succ, List.countP_cons, List.getElem_cons_succ]
          have := ih i' x (by simp at hi; omega); omega
    have h := hAux entries newIdx (.full k v) hIdxLt
    rwa [hAtEmpty] at h
  have hFullCnt : (entries.set newIdx (.full k v)).countP Pure.BucketEntry.isFull =
      entries.countP Pure.BucketEntry.isFull + 1 := by
    have h := hCountSet Pure.BucketEntry.isFull
    simp [Pure.BucketEntry.isFull] at h; omega
  have hDelCnt : (entries.set newIdx (.full k v)).countP Pure.BucketEntry.isDeleted = 0 := by
    have h := hCountSet Pure.BucketEntry.isDeleted
    simp [Pure.BucketEntry.isDeleted] at h; omega
  have hNodupNew : ((entries.set newIdx (.full k v)).filterMap Pure.BucketEntry.key?).Nodup := by
    have hKeyFresh : k ∉ entries.filterMap Pure.BucketEntry.key? := by
      intro hMem
      rw [List.mem_filterMap] at hMem
      obtain ⟨e, heMem, heKey⟩ := hMem
      obtain ⟨j, hjLt, rfl⟩ := List.mem_iff_getElem.mp heMem
      cases hE : entries[j] with
      | empty => simp [hE, Pure.BucketEntry.key?] at heKey
      | deleted => simp [hE, Pure.BucketEntry.key?] at heKey
      | full k' v' =>
        simp only [hE, Pure.BucketEntry.key?, Option.some.injEq] at heKey
        subst heKey
        exact hFresh j v' (by rw [List.getElem?_eq_getElem hjLt, hE])
    have hInsNodup : ∀ (xs : List Pure.BucketEntry) (i : Nat) (hi : i < xs.length),
        xs[i] = .empty → (xs.filterMap Pure.BucketEntry.key?).Nodup →
        k ∉ xs.filterMap Pure.BucketEntry.key? →
        ((xs.set i (.full k v)).filterMap Pure.BucketEntry.key?).Nodup := by
      intro xs
      induction xs with
      | nil => intro _ hi; simp at hi
      | cons a rest ih =>
        intro i hi hEmp hNd hFr
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero] at hEmp; subst hEmp
          simp only [List.set_cons_zero, List.filterMap_cons, Pure.BucketEntry.key?] at hNd hFr ⊢
          exact List.nodup_cons.mpr ⟨hFr, hNd⟩
        | succ i' =>
          simp only [List.getElem_cons_succ] at hEmp
          simp only [List.set_cons_succ, List.filterMap_cons]
          simp only [List.filterMap_cons] at hNd hFr
          cases hka : Pure.BucketEntry.key? a with
          | none =>
            simp only [hka] at hNd hFr ⊢
            exact ih i' (by simp at hi; omega) hEmp hNd hFr
          | some k0 =>
            simp only [hka, List.nodup_cons, List.mem_cons, not_or] at hNd hFr ⊢
            refine ⟨?_, ih i' (by simp at hi; omega) hEmp hNd.2 hFr.2⟩
            intro hMem
            rw [List.mem_filterMap] at hMem
            obtain ⟨e, heMem, heKey⟩ := hMem
            obtain ⟨j, hjLt, rfl⟩ := List.mem_iff_getElem.mp heMem
            by_cases hji : j = i'
            · subst hji
              rw [List.getElem_set_self (by simp at hi; omega)] at heKey
              simp only [Pure.BucketEntry.key?, Option.some.injEq] at heKey
              exact hFr.1 heKey
            · rw [List.getElem_set_ne (Ne.symm hji)] at heKey
              apply hNd.1
              rw [List.mem_filterMap]
              exact ⟨rest[j]'(by simp at hjLt; exact hjLt), List.getElem_mem _, heKey⟩
    exact hInsNodup entries newIdx hIdxLt hAtEmpty hNodup hKeyFresh
  -- Helper: setting `.empty` -> `.full` NEVER creates a `TAG_EMPTY` lane anywhere!
  have hNoNewEmpty : ∀ p l,
      groupLaneByte16 (entries.set newIdx (.full k v)) p l = Pure.TAG_EMPTY →
      groupLaneByte16 entries p l = Pure.TAG_EMPTY := by
    intro p l hEmp'
    unfold groupLaneByte16 at hEmp' ⊢
    simp only [List.length_set] at hEmp'
    split at hEmp'
    · rename_i hPad; simp [hPad]
    · rename_i hNotPad
      simp only [hNotPad, ↓reduceIte]
      by_cases hEq : (p + l) % entries.length = newIdx
      · rw [hEq, List.getElem?_set_self hIdxLt] at hEmp'
        simp only [Option.map_some, Option.getD_some, Pure.BucketEntry.ctrlByte] at hEmp'
        exact False.elim (h2Tag_ne_empty k hEmp')
      · rwa [List.getElem?_set_ne (Ne.symm hEq)] at hEmp'
  refine ⟨hDelCnt, Or.inr ⟨kPow, hk2, hk30, by simp [hLenK], by omega, by omega, hNodupNew, ?_⟩⟩
  intro j k' v' hGet'
  by_cases hji : j = newIdx
  · subst j
    rw [List.getElem?_set_self hIdxLt] at hGet'
    injection hGet' with hEq; injection hEq with hkEq hvEq
    subst hkEq; subst hvEq
    by_cases hSmall : entries.length < 16
    · -- `buckets < 16` (`buckets ∈ {4, 8}`): reachable at `step = 0` with non-pad lane `l < 16`!
      have hPosB : 0 < entries.length := by omega
      let g0 := probeGroupPos16 (Pure.fxHash k) entries.length 0
      have hg0Lt : g0 < entries.length := probeGroupPos16_lt (Pure.fxHash k) hPosB 0
      have hDiv16 : entries.length ∣ 16 := by
        have hCases := pow2_ge_four_cases hk2
        rw [← hLenK] at hCases
        rcases hCases with h4 | h8 | h16
        · rw [h4]; decide
        · rw [h8]; decide
        · omega
      by_cases hLe : g0 ≤ newIdx
      · refine ⟨0, by simp [hPosB], newIdx - g0, by omega, ?_, ?_, fun _ hs => by omega⟩
        · simp only [List.length_set, isPadLane16]; omega
        · simp only [List.length_set]
          rw [show g0 + (newIdx - g0) = newIdx by omega, Nat.mod_eq_of_lt hIdxLt]
      · refine ⟨0, by simp [hPosB], 16 + newIdx - g0, by omega, ?_, ?_, fun _ hs => by omega⟩
        · simp only [List.length_set, isPadLane16]; omega
        · simp only [List.length_set]
          rw [show g0 + (16 + newIdx - g0) = newIdx + 16 by omega]
          obtain ⟨q, hq⟩ := hDiv16
          rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hIdxLt]
    · rcases hProbeNew with hSm | ⟨hStLt, hLn16, hHit, hNoEmp⟩
      · exact False.elim (hSmall hSm)
      · refine ⟨step, by simpa using hStLt, lane, hLn16, ?_, by simpa using hHit,
          fun s hs l hl hE => hNoEmp s hs l hl (hNoNewEmpty _ _ (by simpa using hE))⟩
        simp only [List.length_set, isPadLane16]; omega
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hGet'
    obtain ⟨st, hStLt, ln, hLn16, hNoPad, hHit, hNoEmp⟩ := hProbe j k' v' hGet'
    exact ⟨st, by simpa using hStLt, ln, hLn16, by simpa using hNoPad, by simpa using hHit,
      fun s hs l hl hE => hNoEmp s hs l hl (hNoNewEmpty _ _ (by simpa using hE))⟩

/-! ## 4. 16-Byte Resize Scan Invariant (`ResizeScanInv16`) -/

/-- Whether bucket `i` of `oldEntries` is a `.full` entry not yet copied at scan position
    `(base, m16)` (`base` is a multiple of `16`, `m16 : BitVec 16` is the remaining bitmask of
    `.full` lanes in group `[base, base + 16)`). -/
@[expose] def resizePending16 (oldEntries : List Pure.BucketEntry) (base : Nat) (m16 : BitVec 16)
    (i : Nat) : Bool :=
  if i < base then false
  else if i < base + 16 then m16.getLsbD (i - base)
  else (oldEntries[i]?.map Pure.BucketEntry.isFull).getD false

/-- Number of remaining `.full` entries in `oldEntries` yet to be migrated at `(base, m16)`. -/
@[expose] def resizePendingCount16 (oldEntries : List Pure.BucketEntry) (base : Nat)
    (m16 : BitVec 16) : Nat :=
  (List.range oldEntries.length).countP (resizePending16 oldEntries base m16)

/-- Complete loop invariant for the `reserve_rehash` resize migration loop (Blocks 14..25). -/
@[expose] def ResizeScanInv16 (oldEntries newEntries : List Pure.BucketEntry)
    (base remItems newGr newIt : Nat) (m16 : BitVec 16) : Prop :=
  (∀ l < 16, m16.getLsbD l = true →
    base + l < oldEntries.length ∧
    ∃ k v, oldEntries[base + l]? = some (Pure.BucketEntry.full k v)) ∧
  remItems = resizePendingCount16 oldEntries base m16 ∧
  newIt + remItems = oldEntries.countP Pure.BucketEntry.isFull ∧
  newEntries.countP Pure.BucketEntry.isDeleted = 0 ∧
  SwissTableInv16 newEntries newGr newIt ∧
  (∀ (k v : BitVec 64),
    (∃ idx < oldEntries.length,
      oldEntries[idx]? = some (Pure.BucketEntry.full k v) ∧ resizePending16 oldEntries base m16 idx = false) ↔
    ∃ (j : Nat), newEntries[j]? = some (Pure.BucketEntry.full k v))

/-- Group-level full-slot mask (`!(pmovmskb grp)`) over `mirrorCtrlBytes16` at 16-byte-aligned
    `base < oldEntries.length` when `oldEntries.length = 2 ^ kPow` (`kPow ≥ 2`). -/
theorem groupFullMask16_getLsbD {oldEntries : List Pure.BucketEntry} {kPow base : Nat}
    (hk2 : 2 ≤ kPow) (hLen : oldEntries.length = 2 ^ kPow)
    (hBase : base < oldEntries.length) (hMod16 : base % 16 = 0) :
    let mbs := mirrorCtrlBytes16 oldEntries.length (oldEntries.map Pure.BucketEntry.ctrlByte)
    let grpBs := (mbs.drop base).take 16
    let grp128 := AsmCore.word128OfBytesLE grpBs 0
    let mask64 := _root_.X86.computePmovmskbAux grp128 16 0#64
    ∀ l < 16, (~~~(mask64.truncate 16)).getLsbD l = true ↔
      (base + l < oldEntries.length ∧ ∃ k v, oldEntries[base + l]? = some (Pure.BucketEntry.full k v)) := by
  intro mbs grpBs grp128 mask64 l hl
  have hb : oldEntries.length = 4 ∨ oldEntries.length = 8 ∨ 16 ≤ oldEntries.length := by
    rw [hLen]; exact pow2_ge_four_cases hk2
  have hmbsLen : mbs.length = oldEntries.length + 16 :=
    mirrorCtrlBytes16_length (List.length_map _) hb
  have hGrpLen : grpBs.length = 16 := by
    simp only [grpBs, List.length_take, List.length_drop, hmbsLen]
    exact Nat.min_eq_left (Nat.le_sub_of_add_le' (Nat.add_le_add_right (Nat.le_of_lt hBase) 16))
  have hBit : mask64.getLsbD l = (grpBs[l]'(by omega)).getLsbD 7 := by
    have h1 := pmovmskb_getLsbD grp128 (i := l) (by omega)
    rw [h1]; simp only [hl, ↓reduceIte]
    rw [show grp128 = AsmCore.word128OfBytesLE grpBs 0 from rfl,
        word128OfBytesLE_getLsbD hGrpLen hl (by omega : 7 < 8)]
  have hByte : grpBs[l]'(by omega) = groupLaneByte16 oldEntries base l :=
    mirrorCtrlBytes16_slice16_getElem hb hBase hl
  simp only [BitVec.getLsbD_not, BitVec.truncate, BitVec.getLsbD_setWidth, hl, decide_true,
    Bool.true_and, hBit, hByte]
  unfold groupLaneByte16
  rcases hb with h4 | h8 | h16
  · have hBase0 : base = 0 := by omega
    subst hBase0; simp only [Nat.zero_add]
    by_cases hl4 : l < 4
    · have hNotPad : ¬(oldEntries.length < 16 ∧ oldEntries.length ≤ l ∧ l < 16) := by omega
      simp only [hNotPad, ↓reduceIte, Nat.mod_eq_of_lt (by omega : l < oldEntries.length),
        List.getElem?_eq_getElem (by omega : l < oldEntries.length), Option.map_some, Option.getD_some]
      cases hE : oldEntries[l]'(by omega) with
      | empty => simp [Pure.BucketEntry.ctrlByte, Pure.TAG_EMPTY]
      | deleted => simp [Pure.BucketEntry.ctrlByte, Pure.TAG_DELETED]
      | full k v =>
        simp only [Pure.BucketEntry.ctrlByte, h2Tag_msb_false, Bool.not_false, true_iff]
        exact ⟨by omega, k, v, rfl⟩
    · have hPad : oldEntries.length < 16 ∧ oldEntries.length ≤ l ∧ l < 16 := by omega
      simp [hPad, Pure.TAG_EMPTY, show ¬(l < oldEntries.length) by omega]
  · have hBase0 : base = 0 := by omega
    subst hBase0; simp only [Nat.zero_add]
    by_cases hl8 : l < 8
    · have hNotPad : ¬(oldEntries.length < 16 ∧ oldEntries.length ≤ l ∧ l < 16) := by omega
      simp only [hNotPad, ↓reduceIte, Nat.mod_eq_of_lt (by omega : l < oldEntries.length),
        List.getElem?_eq_getElem (by omega : l < oldEntries.length), Option.map_some, Option.getD_some]
      cases hE : oldEntries[l]'(by omega) with
      | empty => simp [Pure.BucketEntry.ctrlByte, Pure.TAG_EMPTY]
      | deleted => simp [Pure.BucketEntry.ctrlByte, Pure.TAG_DELETED]
      | full k v =>
        simp only [Pure.BucketEntry.ctrlByte, h2Tag_msb_false, Bool.not_false, true_iff]
        exact ⟨by omega, k, v, rfl⟩
    · have hPad : oldEntries.length < 16 ∧ oldEntries.length ≤ l ∧ l < 16 := by omega
      simp [hPad, Pure.TAG_EMPTY, show ¬(l < oldEntries.length) by omega]
  · have hk4 : 4 ≤ kPow := by
      by_cases hlt : kPow < 4
      · have : 2 ^ kPow ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        have h8 : 2 ^ 3 = 8 := by decide
        omega
      · omega
    have hDiv16 : 16 ∣ oldEntries.length := by
      rw [hLen, show (16 : Nat) = 2 ^ 4 by decide]; exact Nat.pow_dvd_pow 2 hk4
    have hBlLt : base + l < oldEntries.length := by
      obtain ⟨q, hq⟩ := hDiv16
      have hbq : base / 16 < q := by omega
      omega
    have hNotPad : ¬(oldEntries.length < 16 ∧ oldEntries.length ≤ base + l ∧ base + l < 16) := by omega
    simp only [hNotPad, ↓reduceIte, Nat.mod_eq_of_lt hBlLt,
      List.getElem?_eq_getElem hBlLt, Option.map_some, Option.getD_some]
    cases hE : oldEntries[base + l]'hBlLt with
    | empty => simp [Pure.BucketEntry.ctrlByte, Pure.TAG_EMPTY]
    | deleted => simp [Pure.BucketEntry.ctrlByte, Pure.TAG_DELETED]
    | full k v =>
      simp only [Pure.BucketEntry.ctrlByte, h2Tag_msb_false, Bool.not_false, true_iff]
      exact ⟨hBlLt, k, v, rfl⟩

private theorem countP_range_eq_countP {α : Type} (xs : List α) (p : α → Bool) :
    (List.range xs.length).countP (fun i => (xs[i]?.map p).getD false) = xs.countP p := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map]
    simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some, List.countP_cons]
    have hEq : (fun i => ((a :: rest)[i + 1]?.map p).getD false) =
        (fun i => (rest[i]?.map p).getD false) := by
      funext i; rfl
    rw [show ((fun i => ((a :: rest)[i]?.map p).getD false) ∘ Nat.succ) =
        (fun i => (rest[i]?.map p).getD false) from hEq, ih]

private theorem countP_congr_range {n : Nat} {p q : Nat → Bool}
    (h : ∀ i < n, p i = q i) :
    (List.range n).countP p = (List.range n).countP q := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    rw [List.range_succ, List.countP_append, List.countP_append, List.countP_cons, List.countP_cons,
      List.countP_nil, List.countP_nil, h n' (by omega), ih (fun i hi => h i (by omega))]

private theorem countP_range_point_flip {n idx : Nat} {p q : Nat → Bool}
    (hIdx : idx < n) (hp : p idx = true) (hq : q idx = false)
    (hOther : ∀ i < n, i ≠ idx → p i = q i) :
    (List.range n).countP p = (List.range n).countP q + 1 := by
  induction n with
  | zero => simp at hIdx
  | succ n' ih =>
    rw [List.range_succ, List.countP_append, List.countP_append, List.countP_cons, List.countP_cons,
      List.countP_nil, List.countP_nil]
    by_cases hEq : idx = n'
    · subst hEq
      have hPre := countP_congr_range (n := idx) (fun i hi => hOther i (by omega) (by omega))
      rw [hPre, hp, hq]; simp
    · have hRec := ih (by omega) (fun i hi hne => hOther i (by omega) hne)
      rw [hOther n' (by omega) (Ne.symm hEq), hRec]; omega

theorem resizeScanInv16_init {oldEntries : List Pure.BucketEntry}
    {kOld kNew oldGr oldIt : Nat} {m16 : BitVec 16}
    (hOldInv : SwissTableInv16 oldEntries oldGr oldIt)
    (hkOld2 : 2 ≤ kOld) (hOldLen : oldEntries.length = 2 ^ kOld)
    (hkNew2 : 2 ≤ kNew) (hkNew30 : kNew ≤ 30)
    (hMask : ∀ l < 16, m16.getLsbD l = true ↔
      (l < oldEntries.length ∧ ∃ k v, oldEntries[l]? = some (Pure.BucketEntry.full k v))) :
    ResizeScanInv16 oldEntries (List.replicate (2 ^ kNew) .empty)
      0 oldIt (fullCapacity (2 ^ kNew)) 0 m16 := by
  have _ := hkOld2
  have hOldFull : oldEntries.countP Pure.BucketEntry.isFull = oldIt := by
    rcases hOldInv with ⟨hNil, _, _⟩ | ⟨_, _, _, _, hItems, _, _, _⟩
    · subst hNil; simp at hOldLen; have := Nat.pow_pos (a := 2) (n := kOld) (by omega); omega
    · exact hItems.symm
  have hPend : ∀ i < oldEntries.length,
      resizePending16 oldEntries 0 m16 i = (oldEntries[i]?.map Pure.BucketEntry.isFull).getD false := by
    intro i hi
    unfold resizePending16
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.zero_add, Nat.sub_zero]
    split
    · rename_i hi16
      cases hm : m16.getLsbD i with
      | true =>
        obtain ⟨_, k, v, hget⟩ := (hMask i hi16).mp hm
        simp [hget, Pure.BucketEntry.isFull]
      | false =>
        rw [List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
        cases hE : oldEntries[i]'hi with
        | empty => rfl
        | deleted => rfl
        | full k v =>
          exfalso
          have hT := (hMask i hi16).mpr ⟨hi, k, v, by rw [List.getElem?_eq_getElem hi, hE]⟩
          rw [hm] at hT; cases hT
    · rfl
  have hCnt : resizePendingCount16 oldEntries 0 m16 = oldIt := by
    unfold resizePendingCount16
    rw [countP_congr_range hPend, countP_range_eq_countP, hOldFull]
  refine ⟨fun l hl hm => by simpa using (hMask l hl).mp hm, hCnt.symm, by omega,
    by simp [List.countP_replicate, Pure.BucketEntry.isDeleted],
    SwissTableInv16_replicate_empty hkNew2 hkNew30, ?_⟩
  intro k v
  constructor
  · rintro ⟨idx, hIdxLt, hGet, hNotPend⟩
    rw [hPend idx hIdxLt, hGet] at hNotPend
    simp [Pure.BucketEntry.isFull] at hNotPend
  · rintro ⟨j, hGet⟩
    cases hLt : decide (j < 2 ^ kNew) with
    | true =>
      have hj : j < 2 ^ kNew := of_decide_eq_true hLt
      rw [List.getElem?_eq_getElem (by simp [hj]), List.getElem_replicate] at hGet
      cases hGet
    | false =>
      have hj : ¬(j < 2 ^ kNew) := of_decide_eq_false hLt
      rw [List.getElem?_eq_none (by simp; omega)] at hGet
      cases hGet

private theorem blsr16_getLsbD (m16 : BitVec 16) (lane : Nat) (hLane : lane < 16)
    (hBitOn : m16.getLsbD lane = true) (hLoZero : ∀ l < lane, m16.getLsbD l = false) :
    ∀ l < 16, (m16 &&& (m16 - 1#16)).getLsbD l = if l = lane then false else m16.getLsbD l := by
  have hMod0 : m16.toNat % 2 ^ lane = 0 := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_mod_two_pow]
    by_cases hjl : j < lane
    · have h0 := hLoZero j hjl
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat] at h0
      simp [hjl, h0]
    · simp [hjl]
  have hDivOdd : (m16.toNat / 2 ^ lane) % 2 = 1 := by
    rw [BitVec.getLsbD_eq_getElem hLane, BitVec.getElem_eq_testBit_toNat,
      Nat.testBit_eq_decide_div_mod_eq] at hBitOn
    exact of_decide_eq_true hBitOn
  have hPosPow : 0 < 2 ^ lane := Nat.pow_pos (by omega)
  have hRem := Nat.div_add_mod m16.toNat (2 ^ lane)
  have hmDecomp : m16.toNat = (m16.toNat / 2 ^ (lane + 1)) * 2 ^ (lane + 1) + 2 ^ lane := by
    have hSplit : m16.toNat / 2 ^ lane = 2 * (m16.toNat / 2 ^ (lane + 1)) + 1 := by
      have hDiv2 := Nat.div_add_mod (m16.toNat / 2 ^ lane) 2
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ, Nat.succ_eq_add_one] at hDiv2
      omega
    have hPowSucc : 2 ^ (lane + 1) = 2 ^ lane * 2 := Nat.pow_succ 2 lane
    rw [hPowSucc]
    calc m16.toNat = 2 ^ lane * (m16.toNat / 2 ^ lane) := by omega
      _ = 2 ^ lane * (2 * (m16.toNat / 2 ^ (lane + 1)) + 1) := by rw [hSplit]
      _ = (m16.toNat / 2 ^ (lane + 1)) * (2 ^ lane * 2) + 2 ^ lane := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (2 ^ lane) 2,
          Nat.mul_comm (2 * 2 ^ lane) _, Nat.mul_comm 2 (2 ^ lane)]
  have hmPos : 0 < m16.toNat := by omega
  have hSubNat : (m16 - 1#16).toNat = m16.toNat - 1 := by
    rw [BitVec.toNat_sub]
    have h1 : (1#16 : BitVec 16).toNat = 1 := rfl
    have hLt := m16.isLt
    rw [h1, show 2 ^ 16 - 1 + m16.toNat = (m16.toNat - 1) + 2 ^ 16 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hSubDecomp : (m16 - 1#16).toNat = (m16.toNat / 2 ^ (lane + 1)) * 2 ^ (lane + 1) + (2 ^ lane - 1) := by
    omega
  intro l hl
  rw [BitVec.getLsbD_and]
  by_cases hll : l = lane
  · subst hll
    simp only [↓reduceIte]
    have hZero : (m16 - 1#16).getLsbD l = false := by
      rw [BitVec.getLsbD_eq_getElem hl, BitVec.getElem_eq_testBit_toNat,
        Nat.testBit_eq_decide_div_mod_eq, hSubDecomp]
      have hMul : (m16.toNat / 2 ^ (l + 1)) * 2 ^ (l + 1) = 2 ^ l * (2 * (m16.toNat / 2 ^ (l + 1))) := by
        rw [Nat.pow_succ, Nat.mul_comm _ (2 ^ l * 2), Nat.mul_assoc]
      rw [hMul, Nat.mul_add_div hPosPow, Nat.div_eq_of_lt (by omega : 2 ^ l - 1 < 2 ^ l), Nat.add_zero]
      simp
    simp [hZero]
  · simp only [hll, ↓reduceIte]
    by_cases hlt : l < lane
    · simp [hLoZero l hlt]
    · have hGe : lane + 1 ≤ l := by omega
      have hDivEq : (m16 - 1#16).toNat / 2 ^ l = m16.toNat / 2 ^ l := by
        have hPowSplit : 2 ^ l = 2 ^ (lane + 1) * 2 ^ (l - (lane + 1)) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' hGe]
        have hPosK : 0 < 2 ^ (lane + 1) := Nat.pow_pos (by omega)
        have hA : (m16 - 1#16).toNat / 2 ^ (lane + 1) = m16.toNat / 2 ^ (lane + 1) := by
          rw [hSubDecomp, Nat.mul_comm _ (2 ^ (lane + 1)), Nat.mul_add_div hPosK,
            Nat.div_eq_of_lt (by rw [Nat.pow_succ]; omega : 2 ^ lane - 1 < 2 ^ (lane + 1)), Nat.add_zero]
        rw [hPowSplit, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hA]
      have hBitEq : (m16 - 1#16).getLsbD l = m16.getLsbD l := by
        rw [BitVec.getLsbD_eq_getElem hl, BitVec.getLsbD_eq_getElem hl,
          BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat,
          Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hDivEq]
      rw [hBitEq, Bool.and_self]

theorem resizeScanInv16_step {oldEntries newEntries : List Pure.BucketEntry}
    {base remItems newGr newIt lane newIdx step pLane : Nat}
    {m16 : BitVec 16} {k v : BitVec 64}
    (hInv : ResizeScanInv16 oldEntries newEntries base remItems newGr newIt m16)
    (hOldNodup : (oldEntries.filterMap Pure.BucketEntry.key?).Nodup)
    (hGrPos : 0 < newGr)
    (hLane16 : lane < 16)
    (hBitOn : m16.getLsbD lane = true)
    (hAtOld : oldEntries[base + lane]? = some (Pure.BucketEntry.full k v))
    (hNewIdxLt : newIdx < newEntries.length)
    (hAtEmpty : newEntries[newIdx] = .empty)
    (hProbeNew :
      newEntries.length < 16 ∨
      (step < newEntries.length ∧ pLane < 16 ∧
       (probeGroupPos16 (Pure.fxHash k) newEntries.length step + pLane) % newEntries.length = newIdx ∧
       ∀ s < step, ∀ l < 16,
         groupLaneByte16 newEntries (probeGroupPos16 (Pure.fxHash k) newEntries.length s) l ≠ Pure.TAG_EMPTY)) :
    let m16' : BitVec 16 := m16 &&& (m16 - 1#16)
    (∀ l < lane, m16.getLsbD l = false) →
    0 < remItems ∧
    ResizeScanInv16 oldEntries (newEntries.set newIdx (Pure.BucketEntry.full k v))
      base (remItems - 1) (newGr - 1) (newIt + 1) m16' := by
  intro m16' hLoZero
  obtain ⟨hMaskOk, hRemEq, hSum, hNoDel, hSw, hEquiv⟩ := hInv
  have hBlLt : base + lane < oldEntries.length := (hMaskOk lane hLane16 hBitOn).1
  have hm16'_bit := blsr16_getLsbD m16 lane hLane16 hBitOn hLoZero
  have hPendAt : resizePending16 oldEntries base m16 (base + lane) = true := by
    unfold resizePending16
    simp only [show ¬(base + lane < base) by omega, show base + lane < base + 16 by omega,
      ↓reduceIte, show base + lane - base = lane by omega, hBitOn]
  have hPendAt' : resizePending16 oldEntries base m16' (base + lane) = false := by
    unfold resizePending16
    simp only [m16', show ¬(base + lane < base) by omega, show base + lane < base + 16 by omega,
      ↓reduceIte, show base + lane - base = lane by omega, hm16'_bit lane hLane16, ↓reduceIte]
  have hPendOther : ∀ i < oldEntries.length, i ≠ base + lane →
      resizePending16 oldEntries base m16 i = resizePending16 oldEntries base m16' i := by
    intro i hi hne
    unfold resizePending16
    by_cases h1 : i < base
    · simp [h1]
    · by_cases h2 : i < base + 16
      · simp only [m16', h1, h2, ↓reduceIte]
        rw [hm16'_bit (i - base) (by omega), ite_eq_right (by omega)]
      · simp [h1, h2]
  have hCntDrop : resizePendingCount16 oldEntries base m16 =
      resizePendingCount16 oldEntries base m16' + 1 :=
    countP_range_point_flip hBlLt hPendAt hPendAt' hPendOther
  have hRemPos : 0 < remItems := by omega
  have hFresh : ∀ (j : Nat) v', newEntries[j]? ≠ some (Pure.BucketEntry.full k v') := by
    intro j v' hGetNew
    obtain ⟨idx, hIdxLt, hGetOld, hNotPend⟩ := (hEquiv k v').mpr ⟨j, hGetNew⟩
    have hIdxEq : idx = base + lane := unique_full_idx_of_nodup hOldNodup hGetOld hAtOld
    subst hIdxEq; rw [hPendAt] at hNotPend; cases hNotPend
  obtain ⟨hNoDel', hSw'⟩ :=
    SwissTableInv16_insert_empty hSw hNoDel hGrPos hFresh hNewIdxLt hAtEmpty hProbeNew
  refine ⟨hRemPos, ?_, by omega, by omega, hNoDel', hSw', ?_⟩
  · intro l hl hm'
    simp only [m16'] at hm'
    rw [hm16'_bit l hl] at hm'
    by_cases hll : l = lane
    · subst hll; simp at hm'
    · simp only [hll, ↓reduceIte] at hm'; exact hMaskOk l hl hm'
  · intro k' v'
    constructor
    · rintro ⟨idx, hIdxLt, hGetOld, hNotPend'⟩
      by_cases hIdxEq : idx = base + lane
      · subst hIdxEq
        rw [hAtOld] at hGetOld
        injection hGetOld with hE; injection hE with hkE hvE
        subst hkE; subst hvE
        exact ⟨newIdx, by rw [List.getElem?_set_self hNewIdxLt]⟩
      · have hNotPend : resizePending16 oldEntries base m16 idx = false := by
          rw [hPendOther idx hIdxLt hIdxEq]; exact hNotPend'
        obtain ⟨j, hGetJ⟩ := (hEquiv k' v').mp ⟨idx, hIdxLt, hGetOld, hNotPend⟩
        have hjNe : j ≠ newIdx := by
          intro hEq; subst hEq
          rw [List.getElem?_eq_getElem hNewIdxLt, hAtEmpty] at hGetJ; cases hGetJ
        exact ⟨j, by rw [List.getElem?_set_ne (Ne.symm hjNe)]; exact hGetJ⟩
    · rintro ⟨j, hGetNew'⟩
      by_cases hjEq : j = newIdx
      · subst hjEq
        rw [List.getElem?_set_self hNewIdxLt] at hGetNew'
        injection hGetNew' with hE; injection hE with hkE hvE
        subst hkE; subst hvE
        exact ⟨base + lane, hBlLt, hAtOld, hPendAt'⟩
      · rw [List.getElem?_set_ne (Ne.symm hjEq)] at hGetNew'
        obtain ⟨idx, hIdxLt, hGetOld, hNotPend⟩ := (hEquiv k' v').mpr ⟨j, hGetNew'⟩
        have hIdxNe : idx ≠ base + lane := by
          intro hEq; subst hEq; rw [hPendAt] at hNotPend; cases hNotPend
        exact ⟨idx, hIdxLt, hGetOld, by rw [← hPendOther idx hIdxLt hIdxNe]; exact hNotPend⟩

theorem resizeScanInv16_next_base_lt {oldEntries newEntries : List Pure.BucketEntry}
    {base remItems newGr newIt : Nat}
    (hInv : ResizeScanInv16 oldEntries newEntries base remItems newGr newIt 0#16)
    (hRemPos : 0 < remItems) :
    base + 16 < oldEntries.length := by
  obtain ⟨_, hRemEq, _, _, _, _⟩ := hInv
  by_cases hGe : oldEntries.length ≤ base + 16
  · exfalso
    have hZero : resizePendingCount16 oldEntries base 0#16 = 0 := by
      unfold resizePendingCount16
      have hAllF : ∀ i < oldEntries.length, resizePending16 oldEntries base 0#16 i = false := by
        intro i hi
        unfold resizePending16
        by_cases h1 : i < base
        · simp [h1]
        · have h2 : i < base + 16 := by omega
          simp [h1, h2]
      rw [countP_congr_range hAllF]
      simp
    omega
  · omega

theorem resizeScanInv16_advance {oldEntries newEntries : List Pure.BucketEntry}
    {base remItems newGr newIt : Nat} {m16Next : BitVec 16}
    (hInv : ResizeScanInv16 oldEntries newEntries base remItems newGr newIt 0#16)
    (hMaskNext : ∀ l < 16, m16Next.getLsbD l = true ↔
      (base + 16 + l < oldEntries.length ∧ ∃ k v, oldEntries[base + 16 + l]? = some (Pure.BucketEntry.full k v))) :
    ResizeScanInv16 oldEntries newEntries (base + 16) remItems newGr newIt m16Next := by
  obtain ⟨_, hRemEq, hSum, hNoDel, hSw, hEquiv⟩ := hInv
  have hPendEq : ∀ i < oldEntries.length,
      resizePending16 oldEntries base 0#16 i = resizePending16 oldEntries (base + 16) m16Next i := by
    intro i hi
    unfold resizePending16
    by_cases h1 : i < base
    · simp [h1, show i < base + 16 by omega]
    · by_cases h2 : i < base + 16
      · simp [h1, h2]
      · by_cases h3 : i < base + 16 + 16
        · simp only [h1, h2, h3, ↓reduceIte]
          cases hm : m16Next.getLsbD (i - (base + 16)) with
          | true =>
            obtain ⟨_, k, v, hGet⟩ := (hMaskNext (i - (base + 16)) (by omega)).mp hm
            rw [show base + 16 + (i - (base + 16)) = i by omega] at hGet
            simp [hGet, Pure.BucketEntry.isFull]
          | false =>
            rw [List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
            cases hE : oldEntries[i]'hi with
            | empty => rfl
            | deleted => rfl
            | full k v =>
              exfalso
              have hT := (hMaskNext (i - (base + 16)) (by omega)).mpr
                ⟨by omega, k, v, by
                  rw [show base + 16 + (i - (base + 16)) = i by omega, List.getElem?_eq_getElem hi, hE]⟩
              rw [hm] at hT; cases hT
        · simp [h1, h2, h3]
  have hCntEq : resizePendingCount16 oldEntries base 0#16 =
      resizePendingCount16 oldEntries (base + 16) m16Next :=
    countP_congr_range hPendEq
  refine ⟨fun l hl hm => (hMaskNext l hl).mp hm, by omega, hSum, hNoDel, hSw, ?_⟩
  intro k v
  rw [← hEquiv k v]
  constructor
  · rintro ⟨idx, hIdxLt, hGet, hNP⟩
    exact ⟨idx, hIdxLt, hGet, by rw [hPendEq idx hIdxLt]; exact hNP⟩
  · rintro ⟨idx, hIdxLt, hGet, hNP⟩
    exact ⟨idx, hIdxLt, hGet, by rw [← hPendEq idx hIdxLt]; exact hNP⟩

theorem resizeScanInv16_finish {oldEntries newEntries : List Pure.BucketEntry}
    {m : List (BitVec 64 × BitVec 64)}
    {base newGr newIt : Nat} {m16 : BitVec 16}
    (hInv : ResizeScanInv16 oldEntries newEntries base 0 newGr newIt m16)
    (hRefOld : Pure.RefinesAssocMap oldEntries m) :
    SwissTableInv16 newEntries newGr newIt ∧
      newIt = oldEntries.countP Pure.BucketEntry.isFull ∧
      Pure.RefinesAssocMap newEntries m := by
  obtain ⟨_, hRemEq, hSum, _, hSw, hEquiv⟩ := hInv
  obtain ⟨hNodupM, hOldLenM, hLookupOld⟩ := hRefOld
  have hAllNotPend : ∀ idx < oldEntries.length, resizePending16 oldEntries base m16 idx = false := by
    intro idx hIdxLt
    cases hP : resizePending16 oldEntries base m16 idx with
    | false => rfl
    | true =>
      exfalso
      have hPos : 0 < resizePendingCount16 oldEntries base m16 := by
        unfold resizePendingCount16
        exact List.countP_pos_iff.mpr ⟨idx, List.mem_range.mpr hIdxLt, hP⟩
      omega
  have hNewCnt : newEntries.countP Pure.BucketEntry.isFull = newIt := by
    rcases hSw with ⟨hNil, _, hIt0⟩ | ⟨_, _, _, _, hItems, _, _, _⟩
    · subst hNil; simp [hIt0]
    · exact hItems.symm
  refine ⟨hSw, by omega, hNodupM, by omega, ?_⟩
  intro k v
  rw [hLookupOld k v, ← hEquiv k v]
  constructor
  · rintro ⟨idx, hGet⟩
    have hLt : idx < oldEntries.length := by
      by_cases h : idx < oldEntries.length
      · exact h
      · rw [List.getElem?_eq_none (by omega)] at hGet; cases hGet
    exact ⟨idx, hLt, hGet, hAllNotPend idx hLt⟩
  · rintro ⟨idx, _, hGet, _⟩
    exact ⟨idx, hGet⟩

theorem tableAllocBytes16_no_overflow {k : Nat} (hk30 : k ≤ 30) :
    tableAllocBytes16 (2 ^ k) = 17 * 2 ^ k + 16 ∧
      tableAllocBytes16 (2 ^ k) < 2 ^ 36 ∧
      16 * 2 ^ k + (2 ^ k + 16) = tableAllocBytes16 (2 ^ k) := by
  unfold tableAllocBytes16
  have hLe : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have h30 : 2 ^ 30 = 1073741824 := by decide
  have h36 : 2 ^ 36 = 68719476736 := by decide
  omega

end CaseStudies.Hashbrown.X86
