/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.MapSpecs

import CaseStudies.Hashbrown.Generated.X86.HbWithCapacityCerts
import ProofLib.X86.Program.Tiers

/-!
# ProofLib V5 Proof of `hashbrown_with_capacity` (`CaseStudies.Hashbrown.Proofs.X86.WithCapacity`)

Verifies `hbWithCapacityAtom` directly from `hashbrown_with_capacityLowerCert` (including
GOT-indirect `memset`, `__rust_no_alloc_shim_is_unstable_v2`, and `__rust_alloc`):
- `cap = 0`: writes `[emptyCtrl, 0, 0, 0]` to `mapPtr` without allocating.
- `0 < cap ≤ 7 * 2^27`: computes `buckets = capacityToBuckets cap` (`4`/`8`/`16` for `cap < 15`,
  magic-multiplier `((cap * 8) / 7)` + `bsr` next-power-of-two for `cap ≥ 15`), allocates
  `17 * buckets + 16` bytes aligned to `16`, fills control tags with `0xff` via `memset`, and
  initializes `[ctrl, buckets - 1, fullCapacity buckets, 0]` at `mapPtr`.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded GotSlotFrozen)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering CaseStudies.Hashbrown.Generated.X86.HbWithCapacityCerts
open CaseStudies.Hashbrown.Pure
open scoped X86.SepNotation

local macro "norm_l2_alias" : tactic =>
  `(tactic| simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte])

/-! ## 1. Pure `capacity_to_buckets` & `fullCapacity` Bit-Arithmetic Helpers -/

private theorem withCap_small_buckets {cap : BitVec 64} (hPos : 0 < cap.toNat) (hLt15 : cap.toNat < 15) :
    let rax := ((cap.truncate 32 &&& 8#32).zeroExtend 64) + 8#64
    (if cap.ult 4#64 then 4#64 else rax) = BitVec.ofNat 64 (capacityToBuckets cap.toNat) := by
  have hAll : ∀ n : Fin 15, 0 < n.val →
      let c := BitVec.ofNat 64 n.val
      let rax := ((c.truncate 32 &&& 8#32).zeroExtend 64) + 8#64
      (if c.ult 4#64 then 4#64 else rax) = BitVec.ofNat 64 (capacityToBuckets n.val) := by decide
  have hEq : cap = BitVec.ofNat 64 cap.toNat := BitVec.eq_of_toNat_eq (by simp)
  have h := hAll ⟨cap.toNat, hLt15⟩ hPos
  simpa [← hEq] using h

private theorem withCap_magic_div7 {x : Nat} (hx : x < 2 ^ 33) :
    let mulHi := (x * 0x2492492492492493) / 2 ^ 64
    (((x - mulHi) / 2) + mulHi) / 4 = x / 7 := by
  intro mulHi
  have h2 : 7 * 0x2492492492492493 = 2 ^ 64 + 5 := by decide
  have hpos64 : 0 < 2 ^ 64 := Nat.pow_pos (by omega)
  have hlo : 7 * mulHi * 2 ^ 64 ≤ x * (2 ^ 64 + 5) := by
    have hm : mulHi * 2 ^ 64 ≤ x * 0x2492492492492493 := Nat.div_mul_le_self _ _
    have h7 := Nat.mul_le_mul_left 7 hm
    rw [← Nat.mul_assoc 7 mulHi, ← Nat.mul_assoc 7 x, Nat.mul_comm 7 x, Nat.mul_assoc x 7, h2] at h7
    exact h7
  have hhi : x * (2 ^ 64 + 5) < 7 * (mulHi + 1) * 2 ^ 64 := by
    have hm : x * 0x2492492492492493 < (mulHi + 1) * 2 ^ 64 := by
      have := Nat.lt_mul_div_succ (x * 0x2492492492492493) hpos64
      rwa [Nat.mul_comm (2 ^ 64)] at this
    have h7 := Nat.mul_lt_mul_of_pos_left hm (by omega : 0 < 7)
    rw [← Nat.mul_assoc 7 (mulHi + 1), ← Nat.mul_assoc 7 x, Nat.mul_comm 7 x, Nat.mul_assoc x 7, h2] at h7
    exact h7
  have h5x : 5 * x < 2 ^ 64 := by
    have hpow33 : 2 ^ 33 = 8589934592 := by decide
    have hpow64 : 2 ^ 64 = 18446744073709551616 := by decide
    omega
  have hUpper : 7 * (x + mulHi) ≤ 8 * x := by
    have hstep1 : 7 * (x + mulHi) * 2 ^ 64 = 7 * x * 2 ^ 64 + 7 * mulHi * 2 ^ 64 := by
      rw [Nat.mul_add, Nat.add_mul]
    have hstep2 : 7 * x * 2 ^ 64 + x * (2 ^ 64 + 5) = 8 * x * 2 ^ 64 + 5 * x := by
      rw [Nat.mul_add, ← Nat.add_assoc]
      have : 7 * x * 2 ^ 64 + x * 2 ^ 64 = 8 * x * 2 ^ 64 := by
        rw [show 8 = 7 + 1 from rfl, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      rw [this, Nat.mul_comm x 5]
    have hstep3 : 7 * (x + mulHi) * 2 ^ 64 < (8 * x + 1) * 2 ^ 64 := by
      calc 7 * (x + mulHi) * 2 ^ 64
          = 7 * x * 2 ^ 64 + 7 * mulHi * 2 ^ 64 := hstep1
        _ ≤ 7 * x * 2 ^ 64 + x * (2 ^ 64 + 5) := Nat.add_le_add_left hlo _
        _ = 8 * x * 2 ^ 64 + 5 * x := hstep2
        _ < 8 * x * 2 ^ 64 + 2 ^ 64 := Nat.add_lt_add_left h5x _
        _ = (8 * x + 1) * 2 ^ 64 := by rw [Nat.add_mul, Nat.one_mul]
    have hlt := Nat.lt_of_mul_lt_mul_right hstep3
    omega
  have hLower : 8 * x < 7 * (x + mulHi + 1) := by
    have hstep1 : 8 * x * 2 ^ 64 ≤ 7 * x * 2 ^ 64 + x * (2 ^ 64 + 5) := by
      rw [Nat.mul_add, ← Nat.add_assoc, show 8 = 7 + 1 from rfl, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      exact Nat.le_add_right _ _
    have hstep2 : 7 * x * 2 ^ 64 + 7 * (mulHi + 1) * 2 ^ 64 = 7 * (x + mulHi + 1) * 2 ^ 64 := by
      rw [← Nat.add_mul, ← Nat.mul_add, Nat.add_assoc]
    have hstep3 : 8 * x * 2 ^ 64 < 7 * (x + mulHi + 1) * 2 ^ 64 := by
      calc 8 * x * 2 ^ 64
          ≤ 7 * x * 2 ^ 64 + x * (2 ^ 64 + 5) := hstep1
        _ < 7 * x * 2 ^ 64 + 7 * (mulHi + 1) * 2 ^ 64 := Nat.add_lt_add_left hhi _
        _ = 7 * (x + mulHi + 1) * 2 ^ 64 := hstep2
    exact Nat.lt_of_mul_lt_mul_right hstep3
  omega

private theorem withCap_bsr_nextPow2 {cap h : Nat} (hGe15 : 15 ≤ cap) (hLe : cap ≤ 7 * 2 ^ 27)
    (hLo : 2 ^ h ≤ (8 * cap) / 7 - 1) (hHi : (8 * cap) / 7 - 1 < 2 ^ (h + 1)) :
    2 ^ (h + 1) = capacityToBuckets cap ∧ 4 ≤ h ∧ h ≤ 29 := by
  have hYGe16 : 16 ≤ (8 * cap) / 7 - 1 := by omega
  have hYLt30 : (8 * cap) / 7 - 1 < 2 ^ 30 := by
    have hpow27 : 2 ^ 27 = 134217728 := by decide
    have hpow30 : 2 ^ 30 = 1073741824 := by decide
    omega
  have hGe4 : 4 ≤ h := by
    by_cases hlt : h < 4
    · have : 2 ^ (h + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      have : 2 ^ 4 = 16 := by decide
      omega
    · omega
  have hLe29 : h ≤ 29 := by
    by_cases hgt : 29 < h
    · have : 2 ^ 30 ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · omega
  have hne0 : cap ≠ 0 := by omega
  have hn4 : ¬ cap < 4 := by omega
  have hn8 : ¬ cap < 8 := by omega
  have hn15 : ¬ cap < 15 := by omega
  have hdiv8 : ∀ j : Nat, 4 ≤ j → (2 ^ j / 8) * 8 = 2 ^ j := by
    intro j hj
    have hsp : 2 ^ j = 2 ^ (j - 3) * 8 := by
      rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add, show j - 3 + 3 = j by omega]
    rw [hsp, Nat.mul_div_cancel _ (by omega)]
  have hCapLe : cap ≤ (2 ^ (h + 1) / 8) * 7 := by
    have hd := hdiv8 (h + 1) (by omega)
    omega
  have hCapGt : (2 ^ h / 8) * 7 < cap := by
    have hd := hdiv8 h hGe4
    omega
  -- Show `nextPow2BucketsAux (30 - (j - 5)) (2^j) cap = 2^(h+1)` for `5 ≤ j ≤ h + 1`
  have hAux : ∀ (d j : Nat), 5 ≤ j → j + d = h + 1 →
      nextPow2BucketsAux (30 - (j - 5)) (2 ^ j) cap = 2 ^ (h + 1) := by
    intro d
    induction d with
    | zero =>
      intro j hj hjd
      have hjeq : j = h + 1 := by omega
      subst hjeq
      have hpos : 0 < 30 - (h + 1 - 5) := by omega
      rw [show 30 - (h + 1 - 5) = (30 - (h + 1 - 5) - 1) + 1 by omega]
      simp only [nextPow2BucketsAux, hCapLe, ↓reduceIte]
    | succ d' ih =>
      intro j hj hjd
      have hpos : 0 < 30 - (j - 5) := by omega
      have hnot : ¬ (cap ≤ (2 ^ j / 8) * 7) := by
        have hlePow : 2 ^ j ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) (by omega)
        have hd1 := hdiv8 j (by omega)
        have hd2 := hdiv8 h hGe4
        omega
      rw [show 30 - (j - 5) = (30 - (j + 1 - 5)) + 1 by omega]
      simp only [nextPow2BucketsAux, hnot, ↓reduceIte]
      have hmul : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hmul]
      exact ih (j + 1) (by omega) (by omega)
  refine ⟨?_, hGe4, hLe29⟩
  simp only [capacityToBuckets, hne0, hn4, hn8, hn15, ↓reduceIte]
  have h := hAux (h + 1 - 5) 5 (Nat.le_refl _) (by omega)
  simpa using h.symm

private theorem withCap_growthLeft_arith {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    let b := BitVec.ofNat 64 (2 ^ k)
    let mask := b + 0xffffffffffffffff#64
    let g := (b &&& 0xfffffffffffffff8#64) - (b >>> 3)
    (if b.ult 9#64 then mask else g) = BitVec.ofNat 64 (fullCapacity (2 ^ k)) := by
  intro b mask g
  have hlt64 : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hult : (b.ult 9#64 = true) ↔ (2 ^ k < 9) := by
    simp only [BitVec.ult_iff_lt, BitVec.lt_def, b, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt (by omega : 9 < 2 ^ 64)]
  by_cases hlt : 2 ^ k < 9
  · have hk23 : k = 2 ∨ k = 3 := by
      by_cases h4 : 4 ≤ k
      · have := Nat.pow_le_pow_right (by omega : 0 < 2) h4
        have : 2 ^ 4 = 16 := by decide
        omega
      · omega
    rcases hk23 with rfl | rfl <;> decide
  · have hk4 : 4 ≤ k := by
      by_cases hlt4 : k < 4
      · have : k = 2 ∨ k = 3 := by omega
        rcases this with rfl | rfl <;> omega
      · omega
    have hbn : b.ult 9#64 = false := by
      cases hu : b.ult 9#64
      · rfl
      · exfalso; exact hlt (hult.mp hu)
    rw [fullCapacity_of_buckets_x86 hk2]
    simp only [hbn, Bool.false_eq_true, hlt, ↓reduceIte]
    have hAnd : b &&& 0xfffffffffffffff8#64 = b := by
      dsimp only [b]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
        Nat.testBit_two_pow]
      by_cases hik : k = i
      · subst hik
        have hmask : (0xfffffffffffffff8 : Nat) = 2 ^ 3 * (2 ^ 61 - 1) := by
          have : 2 ^ 3 = 8 := by decide
          have : 2 ^ 61 = 2305843009213693952 := by decide
          omega
        have htb : Nat.testBit 0xfffffffffffffff8 k = true := by
          rw [hmask, Nat.testBit_two_pow_mul]
          simp only [show 3 ≤ k by omega, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
          exact decide_eq_true (by omega)
        simp [htb]
      · simp [hik]
    have hShr : b >>> 3 = BitVec.ofNat 64 (2 ^ k / 8) := by
      dsimp only [b]
      have hdivLt : 2 ^ k / 8 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlt64
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hlt64, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 3 = 8 from rfl,
          Nat.mod_eq_of_lt hdivLt]
    dsimp only [g]
    rw [hAnd, hShr]
    dsimp only [b]
    have hq : 2 ^ k = 8 * 2 ^ (k - 3) := by
      rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add, show 3 + (k - 3) = k by omega]
    have hq8 : 2 ^ k / 8 = 2 ^ (k - 3) := by rw [hq, Nat.mul_div_cancel_left _ (by omega)]
    have hdivLt : 2 ^ k / 8 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlt64
    have h7Lt : 2 ^ k / 8 * 7 < 2 ^ 64 := by omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by
      simp only [BitVec.le_def, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt hdivLt]; omega)]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt hdivLt,
        Nat.mod_eq_of_lt (by omega : 2 ^ k / 8 * 8 - 2 ^ k / 8 < 2 ^ 64), hq8]; omega

private theorem withCap_bsr_pow2_shift {h : Nat} (hGe4 : 4 ≤ h) (hLe29 : h ≤ 29) :
    let cl := (~~~(BitVec.ofNat 64 h).truncate 32).zeroExtend 64
    (0xffffffffffffffff#64 >>> (cl.toNat % 64)) + 1#64 = BitVec.ofNat 64 (2 ^ (h + 1)) := by
  have hAll : ∀ j : Fin 30, 4 ≤ j.val →
      let cl := (~~~(BitVec.ofNat 64 j.val).truncate 32).zeroExtend 64
      (0xffffffffffffffff#64 >>> (cl.toNat % 64)) + 1#64 = BitVec.ofNat 64 (2 ^ (j.val + 1)) := by
    decide
  exact hAll ⟨h, by omega⟩ hGe4

private theorem bv64_bvClz_bounds {y : BitVec 64} (hy : y ≠ 0#64) :
    let h := 63 - bvClz y
    2 ^ h ≤ y.toNat ∧ y.toNat < 2 ^ (h + 1) ∧ bvClz y < 64 := by
  have hGo : ∀ n : Nat, n ≤ 64 → y.toNat < 2 ^ n →
      ∃ h, bvClz.go y n = 63 - h ∧ 2 ^ h ≤ y.toNat ∧ y.toNat < 2 ^ (h + 1) ∧ h < n := by
    intro n
    induction n with
    | zero =>
      intro _ hlt
      exfalso; exact hy (BitVec.eq_of_toNat_eq (by simp; omega))
    | succ n' ih =>
      intro hle hlt
      simp only [bvClz.go]
      by_cases hbit : y.getLsbD n' = true
      · refine ⟨n', by simp [hbit], ?_, hlt, by omega⟩
        rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq] at hbit
        have hdiv : y.toNat / 2 ^ n' % 2 = 1 := of_decide_eq_true hbit
        have hpos : 1 ≤ y.toNat / 2 ^ n' := by
          generalize y.toNat / 2 ^ n' = q at hdiv ⊢; omega
        have := Nat.div_mul_le_self y.toNat (2 ^ n')
        have hmul : 2 ^ n' ≤ y.toNat / 2 ^ n' * 2 ^ n' := Nat.le_mul_of_pos_left _ hpos
        omega
      · have hbitF : y.getLsbD n' = false := by
          cases hb : y.getLsbD n'
          · rfl
          · exact False.elim (hbit hb)
        simp only [hbitF, Bool.false_eq_true, ↓reduceIte]
        have hlt' : y.toNat < 2 ^ n' := by
          rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq] at hbitF
          have hne1 : y.toNat / 2 ^ n' % 2 ≠ 1 := of_decide_eq_false hbitF
          have hdivLt2 : y.toNat / 2 ^ n' < 2 := by
            rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))]
            rw [Nat.pow_succ, Nat.mul_comm] at hlt; exact hlt
          have hdivEq0 : y.toNat / 2 ^ n' = 0 := by
            generalize y.toNat / 2 ^ n' = q at hne1 hdivLt2 ⊢; omega
          exact (Nat.div_eq_zero_iff_lt (Nat.pow_pos (by omega))).mp hdivEq0
        obtain ⟨h, heq, hlo, hhi, hhn⟩ := ih (by omega) hlt'
        exact ⟨h, heq, hlo, hhi, by omega⟩
  obtain ⟨h, heq, hlo, hhi, hlt64⟩ := hGo 64 (Nat.le_refl _) y.isLt
  have hclz : bvClz y = 63 - h := heq
  have hsub : 63 - bvClz y = h := by omega
  exact ⟨by rw [hsub]; exact hlo, by rw [hsub]; exact hhi, by omega⟩

private theorem withCap_large_y {c : BitVec 64} (hGe15 : 15 ≤ c.toNat) (hCapLe : c.toNat ≤ 7 * 2 ^ 27) :
    let mulHi := evalBinOp .mulhU .w64 (c <<< 3) 0x2492492492492493#64
    let step1 := evalBinOp .lshr .w64
      (((c <<< 3 - mulHi) >>> 1) + mulHi) (BitVec.ofNat 64 (2#8).toNat)
    step1 = BitVec.ofNat 64 ((8 * c.toNat) / 7) ∧
    step1 - 1#64 = BitVec.ofNat 64 ((8 * c.toNat) / 7 - 1) ∧
    (step1 == 1#64) = false := by
  intro mulHi step1
  have hPow27 : 2 ^ 27 = 134217728 := by decide
  have hPow33 : 2 ^ 33 = 8589934592 := by decide
  have h33Lt64 : 2 ^ 33 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have h8cLt33 : 8 * c.toNat < 2 ^ 33 := by omega
  have h8cLt64 : 8 * c.toNat < 2 ^ 64 := Nat.lt_trans h8cLt33 h33Lt64
  have h1Lt64 : 1 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega : 0 < 64)
  have hShl3 : (c <<< 3).toNat = 8 * c.toNat := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rw [show (2 : Nat) ^ 3 = 8 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt h8cLt64]
  have hDiv7 := withCap_magic_div7 (x := 8 * c.toNat) h8cLt33
  have hMagicLt64 : 0x2492492492492493 < 2 ^ 64 := by
    have h7 : 7 * 0x2492492492492493 = 2 ^ 64 + 5 := by decide
    have hpos : 6 ≤ 0x2492492492492493 := by decide
    omega
  have hMulLe : (8 * c.toNat * 0x2492492492492493) / 2 ^ 64 ≤ 8 * c.toNat := by
    have hmul := Nat.mul_le_mul_left (8 * c.toNat) (Nat.le_of_lt hMagicLt64)
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm (2 ^ 64)]; exact hmul)
  have hMulLt64 : (8 * c.toNat * 0x2492492492492493) / 2 ^ 64 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hMulLe h8cLt64
  have hMulHi : mulHi.toNat = (8 * c.toNat * 0x2492492492492493) / 2 ^ 64 := by
    dsimp only [mulHi, evalBinOp]
    simp only [W.bits, BitVec.toNat_ofNat, hShl3]
    rw [Nat.mod_eq_of_lt hMagicLt64, Nat.mod_eq_of_lt hMulLt64]
  have hSubLe : mulHi ≤ c <<< 3 := by
    simp only [BitVec.le_def, hMulHi, hShl3]; exact hMulLe
  have hSumLt64 : (8 * c.toNat - (8 * c.toNat * 0x2492492492492493) / 2 ^ 64) / 2 +
      (8 * c.toNat * 0x2492492492492493) / 2 ^ 64 < 2 ^ 64 := by
    have h1 : (8 * c.toNat - (8 * c.toNat * 0x2492492492492493) / 2 ^ 64) / 2 ≤ 8 * c.toNat :=
      Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
    have h2 : 8 * c.toNat + 8 * c.toNat < 2 ^ 34 := by
      have : 2 ^ 34 = 2 * 2 ^ 33 := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    exact Nat.lt_of_le_of_lt (Nat.add_le_add h1 hMulLe)
      (Nat.lt_trans h2 (Nat.pow_lt_pow_right (by omega) (by omega)))
  have hDivLt64 : (8 * c.toNat) / 7 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h8cLt64
  have hStep1 : step1 = BitVec.ofNat 64 ((8 * c.toNat) / 7) := by
    have hShift2 : (BitVec.ofNat 64 (2#8).toNat).toNat % W.w64.bits = 2 := rfl
    have hDiff : (c <<< 3 - mulHi).toNat = 8 * c.toNat - mulHi.toNat := by
      rw [BitVec.toNat_sub_of_le hSubLe, hShl3]
    have hHalf : ((c <<< 3 - mulHi) >>> 1).toNat = (8 * c.toNat - mulHi.toNat) / 2 := by
      rw [BitVec.toNat_ushiftRight, hDiff, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 1 = 2 from rfl]
    have hAdd : (((c <<< 3 - mulHi) >>> 1) + mulHi).toNat =
        (8 * c.toNat - mulHi.toNat) / 2 + mulHi.toNat := by
      rw [BitVec.toNat_add, hHalf, hMulHi, Nat.mod_eq_of_lt hSumLt64]
    apply BitVec.eq_of_toNat_eq
    dsimp only [step1, evalBinOp]
    rw [hShift2, BitVec.toNat_ushiftRight, hAdd, hMulHi, Nat.shiftRight_eq_div_pow,
        show (2 : Nat) ^ 2 = 4 from rfl, hDiv7, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDivLt64]
  have hSub1 : step1 - 1#64 = BitVec.ofNat 64 ((8 * c.toNat) / 7 - 1) := by
    rw [hStep1]
    apply BitVec.eq_of_toNat_eq
    have hDivGe1 : 1 ≤ (8 * c.toNat) / 7 := by omega
    have hSubLt64 : (8 * c.toNat) / 7 - 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hDivLt64
    rw [BitVec.toNat_sub_of_le (by
      simp only [BitVec.le_def, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hDivLt64, Nat.mod_eq_of_lt h1Lt64]; exact hDivGe1)]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hDivLt64, Nat.mod_eq_of_lt h1Lt64, Nat.mod_eq_of_lt hSubLt64]
  have hNe1 : (step1 == 1#64) = false := by
    rw [hStep1]
    refine beq_eq_false_iff_ne.mpr fun h => ?_
    have hNat := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at hNat
    rw [Nat.mod_eq_of_lt hDivLt64, Nat.mod_eq_of_lt h1Lt64] at hNat
    omega
  exact ⟨hStep1, hSub1, hNe1⟩

private theorem withCap_large_bsr_pow2 {c : BitVec 64} {k : Nat}
    (hGe15 : 15 ≤ c.toNat) (hCapLe : c.toNat ≤ 7 * 2 ^ 27) (hBucketsEq : capacityToBuckets c.toNat = 2 ^ k) :
    let y := BitVec.ofNat 64 ((8 * c.toNat) / 7 - 1)
    let bsrVal : BitVec 64 := 63#64 - BitVec.ofNat 64 (bvClz y)
    let cl := (~~~bsrVal.truncate 32).zeroExtend 64
    let rbp := 0xffffffffffffffff#64 >>> (cl.toNat % 64)
    rbp = BitVec.ofNat 64 (2 ^ k - 1) ∧
    rbp + 1#64 = BitVec.ofNat 64 (2 ^ k) ∧
    rbp.ule 0xffffffffffffffe#64 = true := by
  intro y bsrVal cl rbp
  have hPow27 : 2 ^ 27 = 134217728 := by decide
  have hPow30 : 2 ^ 30 = 1073741824 := by decide
  have hPow64 : 2 ^ 64 = 18446744073709551616 := by decide
  have hYPos : 16 ≤ (8 * c.toNat) / 7 - 1 := by omega
  have hYLt64 : (8 * c.toNat) / 7 - 1 < 2 ^ 64 := by omega
  have hYNat : y.toNat = (8 * c.toNat) / 7 - 1 := by
    dsimp only [y]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hYLt64]
  have hYNe0 : y ≠ 0#64 := fun h0 => by
    have hNat := congrArg BitVec.toNat h0
    rw [hYNat] at hNat; simp at hNat; omega
  have hBsrBounds := bv64_bvClz_bounds hYNe0
  rw [hYNat] at hBsrBounds
  have ⟨hPowEq, hH4, hH29⟩ := withCap_bsr_nextPow2 hGe15 hCapLe hBsrBounds.1 hBsrBounds.2.1
  have hClzLt : bvClz y < 64 := hBsrBounds.2.2
  have hBsrEq : bsrVal = BitVec.ofNat 64 (63 - bvClz y) := by
    dsimp only [bsrVal]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by
      simp only [BitVec.le_def, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : bvClz y < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 63 < 2 ^ 64)]; omega)]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 63 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : bvClz y < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 63 - bvClz y < 2 ^ 64)]
  have hKeq : (63 - bvClz y) + 1 = k := by
    have h2eq : 2 ^ ((63 - bvClz y) + 1) = 2 ^ k := hPowEq.trans hBucketsEq
    cases Nat.lt_trichotomy ((63 - bvClz y) + 1) k with
    | inl hlt => have := Nat.pow_lt_pow_right (by omega : 1 < 2) hlt; omega
    | inr hge => cases hge with
      | inl heq => exact heq
      | inr hgt => have := Nat.pow_lt_pow_right (by omega : 1 < 2) hgt; omega
  have hShiftPow := withCap_bsr_pow2_shift hH4 hH29
  rw [hKeq] at hShiftPow
  have hRbpPlus1 : rbp + 1#64 = BitVec.ofNat 64 (2 ^ k) := by
    dsimp only [rbp, cl]; rw [hBsrEq]; exact hShiftPow
  have hlt64 : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hle30 : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) (by omega)
  have hge1 : 1 ≤ 2 ^ k := Nat.pow_pos (by omega)
  have hRbpEq : rbp = BitVec.ofNat 64 (2 ^ k - 1) := by
    have hSub : BitVec.ofNat 64 (2 ^ k) - 1#64 = BitVec.ofNat 64 (2 ^ k - 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by
        simp only [BitVec.le_def, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64)]; exact hge1)]
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    rw [← hSub, ← hRbpPlus1, BitVec.add_sub_cancel]
  have hUle : rbp.ule 0xffffffffffffffe#64 = true := by
    rw [hRbpEq]
    simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0xffffffffffffffe < 2 ^ 64)]
    omega
  exact ⟨hRbpEq, hRbpPlus1, hUle⟩

/-! ## 2. Shared Environment & Separated Block Lemmas (Blocks 7–13 and Blocks 4–6) -/

private def hbWithCapEnv (pl : LinkPlacement) (ctx : X86.SepProp) [X86.SepPersistent ctx]
    (M : HbAllocModel) (netBudget liveUsed : Nat) (sc : Bool)
    (allocStackNeed memsetStackNeed : Nat)
    (tls : Option (BitVec 64)) : ProofLib.X86.Program.X86EnvCtx where
  symAddr := fun s =>
    if s = 0 then pl.atomAddr hbWithCapacityAtom.id
    else if s = 1 then pl.atomAddr hbEmptyCtrlDataAtom.id
    else if s = 2 then pl.symAddr "_RNvMNtCsdEy6oEZRVJs_9hashbrown3rawNtB2_11Fallibility17capacity_overflow"
    else if s = 3 then pl.symAddr rustNoAllocShimSym
    else if s = 4 then pl.symAddr rustAllocSym
    else if s = 5 then pl.symAddr "memset"
    else pl.symAddr "_RNvMNtCsdEy6oEZRVJs_9hashbrown3rawNtB2_11Fallibility9alloc_err"
  calls := fun s cId sp =>
    (s = 3 ∧ cId = ccSysv6 ∧ sp = rustNoAllocShimV4Spec) ∨
    (s = 4 ∧ cId = ccSysv6 ∧ ∃ sz : BitVec 64, sp = rustAllocV4Spec M sz 16#64 netBudget liveUsed 0 sc) ∨
    (s = 5 ∧ cId = ccSysv6 ∧ ∃ (dst : BitVec 64) (n : Nat), sp = memsetUninitV4Spec dst Pure.TAG_EMPTY n)
  callsInd := fun _ _ _ => False
  callConvs := x86CertCallConvTable
  ctx := ctx
  ctxPers := inferInstance
  stackOf := fun s =>
    if s = 0 then 2112
    else if s = 3 then 2048
    else if s = 4 then allocStackNeed
    else if s = 5 then memsetStackNeed
    else 0
  tls := tls

private def hbWithCapProg : MidProg :=
  MidProg.empty.add 0 hashbrown_with_capacityCert.toMidFn

private def hbWithCapPost (M : HbAllocModel) (p c : BitVec 64)
    (netBudget liveUsed : Nat) (sc : Bool) : List Val → X86.SepProp :=
  fun rets =>
    let b := capacityToBuckets c.toNat
    let entries' := List.replicate b Pure.BucketEntry.empty
    ⌜rets = [.int .w64 p]⌝ ∗ U64MapOwn M.Block p entries' [] ∗
      M.Pool netBudget (liveUsed + M.liveCost entries') (liveTableCount entries') sc

set_option maxRecDepth 8000 in
/-- Shared allocation path from merged block 7 (`215fa1`, `rbp = 2^k`) through blocks 9, 10, 13. -/
private theorem hbWithCapacity_allocBlock {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (M : HbAllocModel) (p c : BitVec 64) (netBudget liveUsed : Nat) (sc : Bool)
    (allocStackNeed memsetStackNeed k : Nat)
    (ab : AllocaId → BitVec 64)
    (hNe : p ≠ 0#64) (hAl : p.toNat % 8 = 0) (hBd : p.toNat + 32 ≤ 2 ^ 64)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30)
    (hBucketsEq : capacityToBuckets c.toNat = 2 ^ k)
    (hCostLe : liveUsed + M.cost (tableAllocBytes16 (2 ^ k)) ≤ netBudget)
    (vRax vRdx vRsi vRdi vR8 vR9 : Val) :
    let env := hbWithCapEnv pl ctx M netBudget liveUsed sc allocStackNeed memsetStackNeed tls
    let A := progArch x86V4Arch .erased hbWithCapProg env.toV4 env.callCfg (fun o _ => runCfg.onExit o)
    let Post := hbWithCapPost M p c netBudget liveUsed sc
    (X86.ptsTo (pl.atomAddr hbEmptyCtrlDataAtom.id) .discarded (List.replicate 16 Pure.TAG_EMPTY) ∗
     X86.ptsToUninit p 8 ∗ X86.ptsToUninit (p + 8#64) 8 ∗
     X86.ptsToUninit (p + 16#64) 8 ∗ X86.ptsToUninit (p + 24#64) 8 ∗
     M.Pool netBudget liveUsed 0 sc) ⊢
    wpBlockTerm A .erased env.toV4 env.callCfg hashbrown_with_capacityCert.toMidFn.fn ab
      Post Post (fun o _ => runCfg.onExit o) 7
      [vRax, vRdx, .int .w64 p, .int .w64 (BitVec.ofNat 64 (2 ^ k)), vRsi, vRdi, vR8, vR9] := by
  intro env A Post
  let ctrlAddr := pl.atomAddr hbEmptyCtrlDataAtom.id
  have hge4 : 4 ≤ 2 ^ k := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hk2)
  have hle30 : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hpow30 : 2 ^ 30 = 1073741824 := by decide
  prog_steps
  let req := tableAllocBytes16 (2 ^ k)
  have hReqLt : req < 2 ^ 64 := by dsimp [req, tableAllocBytes16]; omega
  have hShl : (BitVec.ofNat 64 (2 ^ k) <<< 4) = BitVec.ofNat 64 (16 * 2 ^ k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), show (2 : Nat) ^ 4 = 16 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hAdd16 : BitVec.ofNat 64 (2 ^ k) + 16#64 = BitVec.ofNat 64 (2 ^ k + 16) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), show 16 % 2 ^ 64 = 16 by decide,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hReqBv : BitVec.ofNat 64 (2 ^ k + 16) + BitVec.ofNat 64 (16 * 2 ^ k) = BitVec.ofNat 64 req := by
    dsimp [req, tableAllocBytes16]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hReqNat : (BitVec.ofNat 64 req).toNat = req := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hReqLt]
  have hNoCarry : evalOvfPred .addU .w64 (BitVec.ofNat 64 (2 ^ k + 16)) (BitVec.ofNat 64 (16 * 2 ^ k)) = false := by
    simp only [evalOvfPred, W.bits, BitVec.toNat_ofNat, decide_eq_false_iff_not]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hUle : (BitVec.ofNat 64 req).ule 0x7ffffffffffffff0#64 = true := by
    simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hReqLt, show 0x7ffffffffffffff0 % 2 ^ 64 = 0x7ffffffffffffff0 by decide]
    dsimp [req, tableAllocBytes16]; omega
  rw [hShl, hAdd16, hReqBv, ← L2.evalCmpPred_invert]
  simp only [evalCmpPred, hUle, hNoCarry, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp only [show (BitVec.truncate W.w8.bits 0#64 ||| BitVec.truncate W.w8.bits 0#64 == 0#8) = true by rfl, ↓reduceIte]
  prog_steps
  -- Call `__rust_no_alloc_shim_is_unstable_v2` (sym 3)
  refine wpProgOps_call_ext (A := x86V4Arch) (P := hbWithCapProg) (ext := env.toV4) (sym := 3) (cc := ccSysv6)
    (spec := rustNoAllocShimV4Spec)
    (F := X86.ptsTo ctrlAddr .discarded (List.replicate 16 Pure.TAG_EMPTY) ∗
          X86.ptsToUninit p 8 ∗ X86.ptsToUninit (p + 8#64) 8 ∗
          X86.ptsToUninit (p + 16#64) 8 ∗ X86.ptsToUninit (p + 24#64) 8 ∗
          M.Pool netBudget liveUsed 0 sc)
    (by simp [hbWithCapProg, MidProg.lookup_add_ne, MidProg.lookup_empty])
    (Or.inl ⟨rfl, rfl, rfl⟩)
    (by change _ ⊢ (X86.emp ∗ _); sep_perm) ?_
  intro rets3
  change (⌜∃ v, rets3 = [v]⌝ ∗ _) ⊢ _
  refine X86.pure_sepConj_elim_left fun ⟨v3, hv3⟩ => ?_
  subst hv3
  prog_steps
  -- Call `__rust_alloc(req, 16)` (sym 4)
  have hSwissReq : IsSwissTableReq16 req := ⟨k, hk2, hk30, rfl⟩
  refine wpProgOps_call_ext (A := x86V4Arch) (P := hbWithCapProg) (ext := env.toV4) (sym := 4) (cc := ccSysv6)
    (spec := rustAllocV4Spec M (BitVec.ofNat 64 req) 16#64 netBudget liveUsed 0 sc)
    (F := X86.ptsTo ctrlAddr .discarded (List.replicate 16 Pure.TAG_EMPTY) ∗
          X86.ptsToUninit p 8 ∗ X86.ptsToUninit (p + 8#64) 8 ∗
          X86.ptsToUninit (p + 16#64) 8 ∗ X86.ptsToUninit (p + 24#64) 8)
    (by simp [hbWithCapProg, MidProg.lookup_add_ne, MidProg.lookup_empty])
    (Or.inr (Or.inl ⟨rfl, rfl, BitVec.ofNat 64 req, rfl⟩)) ?_ ?_
  · change _ ⊢ (_ ∗ _)
    dsimp only [rustAllocV4Spec, envGetList, envGet]
    simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hReqNat]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (M.Pool netBudget liveUsed 0 sc ∗
       (X86.ptsTo ctrlAddr .discarded (List.replicate 16 Pure.TAG_EMPTY) ∗
        X86.ptsToUninit p 8 ∗ X86.ptsToUninit (p + 8#64) 8 ∗
        X86.ptsToUninit (p + 16#64) 8 ∗ X86.ptsToUninit (p + 24#64) 8))) ?_
    refine X86.sepConj_mono_left _ ?_
    refine X86.pure_sepConj_intro_left ⟨trivial, trivial, trivial, hSwissReq, by omega, hCostLe⟩ X86.Entails.rfl
  · intro rets4
    change (_ ∗ _) ⊢ _
    dsimp only [rustAllocV4Spec]
    rw [hReqNat]
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.sepExists_elim fun allocBase => ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (⌜rets4 = [.int .w64 allocBase] ∧ allocBase ≠ 0#64 ∧ allocBase.toNat % 16 = 0 ∧
        allocBase.toNat + req ≤ X86.X86_USER_VA_LIMIT.toNat ∧ allocBase.toNat + req ≤ 2 ^ 64⌝ ∗
       (M.Block allocBase req ∗ X86.ptsToUninit allocBase req ∗
        M.Pool netBudget (liveUsed + M.cost req) 1 sc ∗
        X86.ptsTo ctrlAddr .discarded (List.replicate 16 Pure.TAG_EMPTY) ∗
        X86.ptsToUninit p 8 ∗ X86.ptsToUninit (p + 8#64) 8 ∗
        X86.ptsToUninit (p + 16#64) 8 ∗ X86.ptsToUninit (p + 24#64) 8))) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hRets4, hBaseNe, hBaseAl, hVa, hBd64⟩ => ?_
    subst hRets4
    prog_steps_block
    have hBaseNe0 : (allocBase == 0#64) = false := beq_eq_false_iff_ne.mpr hBaseNe
    simp only [BitVec.and_self, hBaseNe0, Bool.false_eq_true, ↓reduceIte]
    -- Split `ptsToUninit allocBase req` BEFORE entering block 10
    let newCtrl := allocBase + BitVec.ofNat 64 (16 * 2 ^ k)
    have hReqSplit : req = 16 * 2 ^ k + (2 ^ k + 16) := by dsimp [req, tableAllocBytes16]; omega
    have hSplitAlloc : X86.ptsToUninit allocBase req =
        (X86.ptsToUninit allocBase (16 * 2 ^ k) ∗ X86.ptsToUninit newCtrl (2 ^ k + 16)) := by
      rw [hReqSplit, X86.ptsToUninit_add (by omega)]
    rw [hSplitAlloc]
    have hCtrlLenNat : (BitVec.ofNat 64 (2 ^ k + 16)).toNat = 2 ^ k + 16 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    prog_steps_block
    -- Call `memset(newCtrl, 0xff, 2^k + 16)` (sym 5)
    refine wpProgOps_call_ext (A := x86V4Arch) (P := hbWithCapProg) (ext := env.toV4) (sym := 5) (cc := ccSysv6)
      (spec := memsetUninitV4Spec newCtrl Pure.TAG_EMPTY (2 ^ k + 16))
      (F := M.Block allocBase req ∗ X86.ptsToUninit allocBase (16 * 2 ^ k) ∗
            M.Pool netBudget (liveUsed + M.cost req) 1 sc ∗
            X86.ptsTo ctrlAddr .discarded (List.replicate 16 Pure.TAG_EMPTY) ∗
            X86.ptsToUninit p 8 ∗ X86.ptsToUninit (p + 8#64) 8 ∗
            X86.ptsToUninit (p + 16#64) 8 ∗ X86.ptsToUninit (p + 24#64) 8)
      (by simp [hbWithCapProg, MidProg.lookup_add_ne, MidProg.lookup_empty])
      (Or.inr (Or.inr ⟨rfl, rfl, newCtrl, 2 ^ k + 16, rfl⟩)) ?_ ?_
    · change _ ⊢ (_ ∗ _)
      dsimp only [memsetUninitV4Spec, envGetList, envGet]
      simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (X86.ptsToUninit newCtrl (2 ^ k + 16) ∗
         (M.Block allocBase req ∗ X86.ptsToUninit allocBase (16 * 2 ^ k) ∗
          M.Pool netBudget (liveUsed + M.cost req) 1 sc ∗
          X86.ptsTo ctrlAddr .discarded (List.replicate 16 Pure.TAG_EMPTY) ∗
          X86.ptsToUninit p 8 ∗ X86.ptsToUninit (p + 8#64) 8 ∗
          X86.ptsToUninit (p + 16#64) 8 ∗ X86.ptsToUninit (p + 24#64) 8))) ?_
      refine X86.sepConj_mono_left _ ?_
      refine X86.pure_sepConj_intro_left (by simp [TAG_EMPTY, newCtrl, hCtrlLenNat]) X86.Entails.rfl
    · intro rets5
      change (_ ∗ _) ⊢ _
      dsimp only [memsetUninitV4Spec]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (⌜rets5 = [.int .w64 newCtrl]⌝ ∗
         (X86.ptsTo newCtrl .full (List.replicate (2 ^ k + 16) Pure.TAG_EMPTY) ∗
          M.Block allocBase req ∗ X86.ptsToUninit allocBase (16 * 2 ^ k) ∗
          M.Pool netBudget (liveUsed + M.cost req) 1 sc ∗
          X86.ptsTo ctrlAddr .discarded (List.replicate 16 Pure.TAG_EMPTY) ∗
          X86.ptsToUninit p 8 ∗ X86.ptsToUninit (p + 8#64) 8 ∗
          X86.ptsToUninit (p + 16#64) 8 ∗ X86.ptsToUninit (p + 24#64) 8))) ?_
      refine X86.pure_sepConj_elim_left fun hRets5 => ?_; subst hRets5
      prog_steps_block
      dsimp only [Val.encodeLE, Val.asInt]
      let newMask := BitVec.ofNat 64 (2 ^ k - 1)
      let newGl := BitVec.ofNat 64 (fullCapacity (2 ^ k))
      let entries' := List.replicate (2 ^ k) Pure.BucketEntry.empty
      let hdr' : RawMapHdr := { ctrl := newCtrl, bucketMask := newMask, growthLeft := newGl, items := 0#64 }
      have hMaskEq : BitVec.ofNat 64 (2 ^ k) + 0xffffffffffffffff#64 = newMask := by
        dsimp only [newMask]
        rw [show (0xffffffffffffffff#64 : BitVec 64) = -1#64 from rfl, ← BitVec.sub_eq_add_neg]
        have hlt64 : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
        have h1Lt64 : 1 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega : 0 < 64)
        have hlt64' : 2 ^ k - 1 < 2 ^ 64 := by omega
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by
          simp only [BitVec.le_def, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt h1Lt64]; omega)]
        simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt h1Lt64, Nat.mod_eq_of_lt hlt64']
      have hGlEq : (if (BitVec.ofNat 64 (2 ^ k)).ult 9#64 = true then
            newMask
          else (BitVec.ofNat 64 (2 ^ k) &&& 0xfffffffffffffff8#64) -
            (BitVec.ofNat 64 (2 ^ k) >>> ((BitVec.ofNat 64 (3#8).toNat).toNat % W.w64.bits))) = newGl := by
        rw [← hMaskEq, show ((BitVec.ofNat 64 (3#8).toNat).toNat % W.w64.bits) = 3 from rfl]
        exact withCap_growthLeft_arith hk2 hk30
      have hNewGlNat : newGl.toNat = fullCapacity (2 ^ k) := by
        dsimp only [newGl]
        have hlt64 : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
        have hfc : fullCapacity (2 ^ k) < 2 ^ k := by
          unfold fullCapacity; split
          · omega
          · split <;> omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hAllocBaseEq : newCtrl - BitVec.ofNat 64 (16 * 2 ^ k) = allocBase := by
        dsimp only [newCtrl]; rw [BitVec.add_sub_cancel]
      have hCtrlNat : newCtrl.toNat = allocBase.toNat + 16 * 2 ^ k := by
        dsimp only [newCtrl]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by dsimp [req, tableAllocBytes16] at hBd64; omega)]
      have hBucketsFromUninit : X86.ptsToUninit allocBase (16 * 2 ^ k) ⊢
          TableBucketsOwn newCtrl entries' := by
        unfold TableBucketsOwn; dsimp only [entries']; rw [List.length_replicate, ← hAllocBaseEq]
        exact tableBucketsPrefixOwn_of_uninit newCtrl (2 ^ k) (2 ^ k) (by omega)
      have hCtrlBytesEq : List.replicate (2 ^ k + 16) Pure.TAG_EMPTY =
          mirrorCtrlBytes16 (2 ^ k) (entries'.map Pure.BucketEntry.ctrlByte) := by
        have hmap : entries'.map Pure.BucketEntry.ctrlByte = List.replicate (2 ^ k) Pure.TAG_EMPTY := by
          simp [entries', List.map_replicate, Pure.BucketEntry.ctrlByte]
        rw [hmap]; exact (mirrorCtrlBytes16_replicate_empty (pow2_ge_four_cases hk2)).symm
      have hE'Empty : entries'.isEmpty = false := by
        dsimp only [entries']
        have hpos : 0 < 2 ^ k := by omega
        cases hn : 2 ^ k with | zero => omega | succ _ => rfl
      dsimp only [Post, hbWithCapPost]
      rw [hBucketsEq]
      have hLiveCost : M.liveCost entries' = M.cost req := by
        simp only [HbAllocModel.liveCost, hE'Empty, Bool.false_eq_true, ↓reduceIte, entries', List.length_replicate, req]
      have hLiveCnt : liveTableCount entries' = 1 := by
        simp only [liveTableCount, hE'Empty, Bool.false_eq_true, ↓reduceIte]
      change _ ⊢ (⌜_⌝ ∗ U64MapOwn M.Block p entries' [] ∗
        M.Pool netBudget (liveUsed + M.liveCost entries') (liveTableCount entries') sc)
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hLiveCost, hLiveCnt, hMaskEq, hGlEq]
      refine X86.pure_sepConj_intro_left trivial ?_
      unfold U64MapOwn rawMapHdrOwn TableBackingOwn X86.ptsToU64
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.ptsTo p .full (AsmCore.leBytes64 newCtrl) ∗
          X86.ptsTo (p + 8#64) .full (AsmCore.leBytes64 newMask) ∗
          X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 newGl) ∗
          X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 0#64) ∗
          M.Block allocBase req ∗ X86.ptsToUninit allocBase (16 * 2 ^ k) ∗
          X86.ptsTo newCtrl .full (List.replicate (2 ^ k + 16) Pure.TAG_EMPTY)) ∗
         M.Pool netBudget (liveUsed + M.cost req) 1 sc ∗
         X86.ptsTo ctrlAddr .discarded (List.replicate 16 Pure.TAG_EMPTY))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_elim_left _ _)) ?_
      refine X86.sepConj_mono_left _ ?_
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ hdr')
      refine X86.pure_sepConj_intro_left
        ⟨hNe, hAl, hBd, by dsimp [hdr']; rw [hNewGlNat]; exact SwissTableInv16_replicate_empty hk2 hk30,
         RefinesAssocMap_replicate_empty (2 ^ k)⟩ ?_
      simp only [hE'Empty, Bool.false_eq_true, ↓reduceIte, hdr', entries', List.length_replicate,
        hAllocBaseEq, ← hCtrlBytesEq]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.ptsTo p .full (AsmCore.leBytes64 newCtrl) ∗
          X86.ptsTo (p + 8#64) .full (AsmCore.leBytes64 newMask) ∗
          X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 newGl) ∗
          X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 0#64)) ∗
         (M.Block allocBase req ∗ X86.ptsToUninit allocBase (16 * 2 ^ k) ∗
          X86.ptsTo newCtrl .full (List.replicate (2 ^ k + 16) Pure.TAG_EMPTY)))) ?_
      refine X86.sepConj_mono_right _ ?_
      refine X86.pure_sepConj_intro_left ⟨rfl, hBaseNe, hBaseAl, hCtrlNat, hVa, hBd64⟩ ?_
      refine X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hBucketsFromUninit)

set_option maxRecDepth 8000 in
/-- Large-capacity branch (`15 ≤ cap ≤ 7 * 2^27`, blocks 4 → 5 → 6 → 7). -/
private theorem hbWithCapacity_largeCap {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (M : HbAllocModel) (p c : BitVec 64) (netBudget liveUsed : Nat) (sc : Bool)
    (allocStackNeed memsetStackNeed k : Nat)
    (ab : AllocaId → BitVec 64) (a2 a3 a4 a5 : Val)
    (hNe : p ≠ 0#64) (hAl : p.toNat % 8 = 0) (hBd : p.toNat + 32 ≤ 2 ^ 64)
    (hGe15 : 15 ≤ c.toNat) (hCapLe : c.toNat ≤ 7 * 2 ^ 27)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30)
    (hBucketsEq : capacityToBuckets c.toNat = 2 ^ k)
    (hCostLe : liveUsed + M.cost (tableAllocBytes16 (2 ^ k)) ≤ netBudget) :
    let env := hbWithCapEnv pl ctx M netBudget liveUsed sc allocStackNeed memsetStackNeed tls
    let A := progArch x86V4Arch .erased hbWithCapProg env.toV4 env.callCfg (fun o _ => runCfg.onExit o)
    let Post := hbWithCapPost M p c netBudget liveUsed sc
    (X86.ptsTo (pl.atomAddr hbEmptyCtrlDataAtom.id) .discarded (List.replicate 16 Pure.TAG_EMPTY) ∗
     X86.ptsToUninit p 8 ∗ X86.ptsToUninit (p + 8#64) 8 ∗
     X86.ptsToUninit (p + 16#64) 8 ∗ X86.ptsToUninit (p + 24#64) 8 ∗
     M.Pool netBudget liveUsed 0 sc) ⊢
    wpBlockTerm A .erased env.toV4 env.callCfg hashbrown_with_capacityCert.toMidFn.fn ab
      Post Post (fun o _ => runCfg.onExit o) 4 [a3, a2, .int .w64 p, .int .w64 c, .int .w64 p, a4, a5] := by
  intro env A Post
  prog_steps_block
  have hShr61 : c >>> 61 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    have hpow27 : 2 ^ 27 = 134217728 := by decide
    have hpow61 : 2 ^ 61 = 2305843009213693952 := by decide
    exact Nat.div_eq_of_lt (by omega)
  rw [← L2.evalCmpPred_invert]
  simp only [evalBinOp, evalCmpPred, Bool.false_eq_true, ↓reduceIte]
  rw [show ((BitVec.ofNat 64 (61#8).toNat).toNat % W.w64.bits) = 61 from rfl, hShr61]
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  obtain ⟨_, hSub1, hNe1⟩ := withCap_large_y hGe15 hCapLe
  obtain ⟨_, hRbpPlus1, hUle⟩ := withCap_large_bsr_pow2 hGe15 hCapLe hBucketsEq
  rw [← L2.evalCmpPred_invert]
  simp only [evalCmpPred, W.bits, Bool.false_eq_true, ↓reduceIte, hSub1, hNe1, hUle, Bool.not_true]
  prog_steps_block
  have hGoal := hbWithCapacity_allocBlock (runCfg := runCfg) (tls := tls) (pl := pl) (ctx := ctx)
    M p c netBudget liveUsed sc allocStackNeed memsetStackNeed k ab hNe hAl hBd hk2 hk30 hBucketsEq hCostLe
    (.int .w64 0xffffffffffffffe#64)
    (.int .w64 (evalBinOp .mulhU .w64 (c <<< 3) 0x2492492492492493#64))
    (.int .w64 (BitVec.ofNat 64 ((8 * c.toNat) / 7 - 1)))
    (.int .w64 p) a4 a5
  rw [← hRbpPlus1] at hGoal
  exact hGoal

public section

set_option maxRecDepth 8000 in
/-- Whole-atom ProofLib V5 proof of `hashbrown_with_capacity`. -/
theorem hbWithCapacity_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (M : HbAllocModel) (mapPtr cap : BitVec 64) (netBudget liveUsed : Nat) (sc : Bool)
    (allocStackNeed memsetStackNeed : Nat)
    (hAllocStack : allocStackNeed + 64 ≤ 2112)
    (hMemsetStack : memsetStackNeed + 64 ≤ 2112)
    (hCode : ctx ⊢ CodeAtomLoaded hbWithCapacityAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hEmptyCtrlDef : pl.isUndefWeakTarget (.atom hbEmptyCtrlDataAtom.id 0) = false)
    (hEmptyCtrl : ctx ⊢ X86.ptsTo (pl.atomAddr hbEmptyCtrlDataAtom.id) .discarded
      (List.replicate 16 Pure.TAG_EMPTY))
    (hCtrlNe : pl.atomAddr hbEmptyCtrlDataAtom.id ≠ 0#64)
    (hCtrlAl : (pl.atomAddr hbEmptyCtrlDataAtom.id).toNat % 16 = 0)
    (hCtrlBd : (pl.atomAddr hbEmptyCtrlDataAtom.id).toNat + 16 ≤ 2 ^ 64)
    (hOvfDef : pl.isUndefWeakTarget
      (.sym "_RNvMNtCsdEy6oEZRVJs_9hashbrown3rawNtB2_11Fallibility17capacity_overflow" false) = false)
    (hNoAllocDef : pl.isUndefWeakTarget (.sym rustNoAllocShimSym false) = false)
    (hAllocDef : pl.isUndefWeakTarget (.sym rustAllocSym false) = false)
    (hMemsetDef : pl.isUndefWeakTarget (.sym "memset" false) = false)
    (hAllocErrDef : pl.isUndefWeakTarget
      (.sym "_RNvMNtCsdEy6oEZRVJs_9hashbrown3rawNtB2_11Fallibility9alloc_err" false) = false)
    (hMemsetGot : ctx ⊢ GotSlotFrozen pl (.sym "memset" false))
    (hNoAlloc : FnSpecAt runCfg (pl.symAddr rustNoAllocShimSym) ctx
      { cc := sysv6Cc, stackNeed := 2048, tls := tls, spec := rustNoAllocShimV4Spec })
    (hAlloc : ∀ size : BitVec 64,
      FnSpecAt runCfg (pl.symAddr rustAllocSym) ctx
        (rustAllocFnSpec M size 16#64 netBudget liveUsed 0 sc allocStackNeed tls))
    (hMemset : ∀ (dst : BitVec 64) (n : Nat),
      FnSpecAt runCfg (pl.symAddr "memset") ctx
        (memsetUninitFnSpec dst Pure.TAG_EMPTY n memsetStackNeed tls)) :
    FnSpecAt runCfg (pl.atomAddr hbWithCapacityAtom.id) ctx
      (hbWithCapacityFnSpec M mapPtr cap netBudget liveUsed sc 2048 2048 tls) := by
  let ctrlAddr := pl.atomAddr hbEmptyCtrlDataAtom.id
  let env := hbWithCapEnv pl ctx M netBudget liveUsed sc allocStackNeed memsetStackNeed tls
  have hLinked : X86ProgLinked runCfg .erased hbWithCapProg env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_cert_sysv6Cc
      (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, sz, rfl⟩ | ⟨rfl, rfl, dst, n, rfl⟩
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_cert_sysv6Cc] at hLk; cases hLk; exact hNoAlloc
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_cert_sysv6Cc] at hLk; cases hLk; exact hAlloc sz
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_cert_sysv6Cc] at hLk; cases hLk; exact hMemset dst n
    · exact hashbrown_with_capacityLowerCert (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [hashbrown_with_capacityCert, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl | rfl
            · exact ⟨hOvfDef, by rw [hSym]; simp [env, hbWithCapEnv]; rfl⟩
            · exact ⟨hNoAllocDef, by rw [hSym]; simp [env, hbWithCapEnv]; rfl⟩
            · exact ⟨hAllocDef, by rw [hSym]; simp [env, hbWithCapEnv]; rfl⟩
            · exact ⟨hMemsetDef, by rw [hSym]; simp [env, hbWithCapEnv]; rfl⟩
            · exact ⟨hAllocErrDef, by rw [hSym]; simp [env, hbWithCapEnv]; rfl⟩
          calleeSound := fun c _ cc' sp hLk hCall => by rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeGotSlots := fun c hc hGot => by
            simp only [hashbrown_with_capacityCert, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl | rfl
            · cases hGot
            · cases hGot
            · cases hGot
            · have hBytes : AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym "memset" false)) =
                  AsmCore.leBytes64 (envCtx.symAddr 5) := by
                rw [hSym]; simp [env, hbWithCapEnv, X86.ObjLink.LinkPlacement.targetBase]; rfl
              have hG : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym "memset" false)) .discarded
                  (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym "memset" false))) := hMemsetGot
              rw [hBytes] at hG; exact hG
            · cases hGot
          calleeStacks := fun c hc => by
            simp only [hashbrown_with_capacityCert, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl | rfl
            · simp [env, hbWithCapEnv, hashbrown_with_capacityCert]
            · simp [env, hbWithCapEnv, hashbrown_with_capacityCert]
            · simpa [env, hbWithCapEnv, hashbrown_with_capacityCert] using hAllocStack
            · simpa [env, hbWithCapEnv, hashbrown_with_capacityCert] using hMemsetStack
            · simp [env, hbWithCapEnv, hashbrown_with_capacityCert]
          dataRefAddrs := fun d hd => by
            simp only [hashbrown_with_capacityCert, List.mem_singleton] at hd
            subst hd
            exact ⟨hEmptyCtrlDef, by
              rw [hSym]
              simp only [env, hbWithCapEnv, X86DataRefSite.effAddend, X86.ObjLink.LinkPlacement.targetBase,
                hbEmptyCtrlDataAtom, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
              rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]; rfl⟩
          dataRefGotSlots := fun d hd hGot => by
            simp only [hashbrown_with_capacityCert, List.mem_singleton] at hd
            subst hd; simp at hGot
          callIndSound := fun h => by simp [hashbrown_with_capacityCert] at h
          switchTables := fun _ hsw => by simp [hashbrown_with_capacityCert] at hsw }
  refine x86_fnSpec_of_midProg_ctx (sym := 0) hLinked lookup_cert_sysv6Cc fun args => ?_
  dsimp only [hbWithCapacityV4Spec]; split
  · rename_i p c a2 a3 a4 a5
    refine X86.Entails.trans (X86.sepConj_mono_left _ hEmptyCtrl) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (⌜p = mapPtr ∧ c = cap ∧ mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
        cap.toNat ≤ 7 * 2 ^ 27 ∧
        liveUsed + M.liveCost (List.replicate (capacityToBuckets c.toNat) Pure.BucketEntry.empty) ≤ netBudget⌝ ∗
       (X86.ptsTo ctrlAddr .discarded (List.replicate 16 Pure.TAG_EMPTY) ∗
        X86.ptsToUninit mapPtr 32 ∗ M.Pool netBudget liveUsed 0 sc))) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hp, hc, hNe, hAl, hBd, hCapLe, hBudOk⟩ => ?_
    subst hp; subst hc
    refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
    have hSplit32 : X86.ptsToUninit p 32 =
        (X86.ptsToUninit p 8 ∗ X86.ptsToUninit (p + 8#64) 8 ∗
         X86.ptsToUninit (p + 16#64) 8 ∗ X86.ptsToUninit (p + 24#64) 8) := by
      rw [show (32 : Nat) = 8 + 24 from rfl, X86.ptsToUninit_add (by omega)]
      rw [show (24 : Nat) = 8 + 16 from rfl, X86.ptsToUninit_add (by omega)]
      rw [show (16 : Nat) = 8 + 8 from rfl, X86.ptsToUninit_add (by omega)]
      simp only [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
        show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl]
    rw [hSplit32]
    prog_steps
    norm_l2_alias
    simp only [BitVec.and_self]
    by_cases hCap0 : c = 0#64
    · -- Case `cap = 0`: no allocation, stores `[ctrlAddr, 0, 0, 0]` at `p`
      subst hCap0
      simp only [beq_self_eq_true, ↓reduceIte]
      prog_steps
      rw [show (progArch x86V4Arch .erased hbWithCapProg env.toV4 env.callCfg (fun o _ => runCfg.onExit o)).symAddr env.toV4 1 = ctrlAddr from rfl]
      dsimp only [Val.encodeLE, Val.asInt]
      let hdr : RawMapHdr := { ctrl := ctrlAddr, bucketMask := 0#64, growthLeft := 0#64, items := 0#64 }
      have hB0 : capacityToBuckets (0#64 : BitVec 64).toNat = 0 := rfl
      simp only [hB0, List.replicate_zero, HbAllocModel.liveCost, liveTableCount_nil, List.isEmpty_nil, ↓reduceIte, Nat.add_zero]
      refine X86.pure_sepConj_intro_left trivial ?_
      unfold U64MapOwn rawMapHdrOwn TableBackingOwn X86.ptsToU64
      simp only [List.isEmpty_nil, ↓reduceIte]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.ptsTo p .full (AsmCore.leBytes64 ctrlAddr) ∗
          X86.ptsTo (p + 8#64) .full (AsmCore.leBytes64 0#64) ∗
          X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 0#64) ∗
          X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 0#64) ∗
          X86.ptsTo ctrlAddr .discarded (List.replicate 16 Pure.TAG_EMPTY)) ∗
         M.Pool netBudget liveUsed 0 sc)) ?_
      refine X86.sepConj_mono_left _ ?_
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ hdr)
      refine X86.pure_sepConj_intro_left ⟨hNe, hAl, hBd, SwissTableInv16_empty, RefinesAssocMap_replicate_empty 0⟩ ?_
      dsimp only [hdr]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.ptsTo p .full (AsmCore.leBytes64 ctrlAddr) ∗
          X86.ptsTo (p + 8#64) .full (AsmCore.leBytes64 0#64) ∗
          X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 0#64) ∗
          X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 0#64)) ∗
         X86.ptsTo ctrlAddr .discarded (List.replicate 16 Pure.TAG_EMPTY))) ?_
      refine X86.sepConj_mono_right _ ?_
      exact X86.pure_sepConj_intro_left ⟨trivial, rfl, rfl, rfl, hCtrlNe, hCtrlAl, hCtrlBd⟩ X86.Entails.rfl
    · -- Case `0 < cap ≤ 7 * 2^27`: dispatch `cap < 15` (block 2) vs `cap ≥ 15` (block 4)
      have hCapPos : 0 < c.toNat := Nat.pos_of_ne_zero fun h0 => hCap0 (BitVec.eq_of_toNat_eq (by simpa using h0))
      have hSpec := capacityToBuckets_spec_x86 hCapLe
      rcases hSpec with ⟨h0, _⟩ | ⟨k, hk2, hk30, hBucketsEq, _⟩
      · omega
      have hge4 : 4 ≤ 2 ^ k := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hk2)
      have hCostLe : liveUsed + M.cost (tableAllocBytes16 (2 ^ k)) ≤ netBudget := by
        rw [hBucketsEq] at hBudOk
        have hNotEmp : (List.replicate (2 ^ k) Pure.BucketEntry.empty).isEmpty = false := by
          have hpos : 0 < 2 ^ k := by omega
          cases hn : 2 ^ k with | zero => omega | succ _ => rfl
        simpa [HbAllocModel.liveCost, hNotEmp, List.length_replicate] using hBudOk
      have hCapNe : (c == 0#64) = false := beq_eq_false_iff_ne.mpr hCap0
      rw [hCapNe]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps
      by_cases hLt15 : c.toNat < 15
      · have hUlt15 : c.ult 15#64 = true := by
          simp only [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat]
          rw [show 15 % 2 ^ 64 = 15 by decide]; exact hLt15
        rw [← L2.evalCmpPred_invert]
        simp only [evalCmpPred, hUlt15, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        norm_l2_alias
        rw [← L2.evalCmpPred_invert]
        simp only [evalCmpPred, W.bits]
        have hSmall := withCap_small_buckets hCapPos hLt15
        rw [hBucketsEq] at hSmall
        have hBranchSmall :
            (if (!c.ult 4#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 c &&& 8#32) + 8#64 else 4#64) =
            BitVec.ofNat 64 (2 ^ k) := by
          cases hu : c.ult 4#64 <;> simpa [hu] using hSmall
        refine X86.Entails.trans (by sep_perm) ?_
        have hGoal := hbWithCapacity_allocBlock (runCfg := runCfg) (tls := tls) (pl := pl) (ctx := ctx)
          M p c netBudget liveUsed sc allocStackNeed memsetStackNeed k ab hNe hAl hBd hk2 hk30 hBucketsEq hCostLe
          (.int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 c &&& 8#32) + 8#64))
          a2 (.int .w64 c) (.int .w64 p) a4 a5
        rw [← hBranchSmall] at hGoal
        exact hGoal
      · have hGe15 : 15 ≤ c.toNat := by omega
        have hUlt15F : c.ult 15#64 = false := by
          cases hu : c.ult 15#64
          · rfl
          · exfalso
            rw [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat,
                show 15 % 2 ^ 64 = 15 by decide] at hu
            omega
        rw [← L2.evalCmpPred_invert]
        simp only [evalCmpPred, hUlt15F, Bool.not_false, ↓reduceIte]
        refine X86.Entails.trans (by sep_perm) ?_
        exact hbWithCapacity_largeCap (runCfg := runCfg) (tls := tls) (pl := pl) (ctx := ctx)
          M p c netBudget liveUsed sc allocStackNeed memsetStackNeed k ab a2 a3 a4 a5 hNe hAl hBd hGe15 hCapLe hk2 hk30 hBucketsEq hCostLe
  · exact X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.pure_elim False.elim)

end

end CaseStudies.Hashbrown.X86
