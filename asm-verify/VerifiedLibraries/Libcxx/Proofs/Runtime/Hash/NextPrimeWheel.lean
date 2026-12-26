/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashTable

/-!
# ProofLib V5 Wheel-210 Trial-Division Loop & Pure Number-Theory Bridges (`NextPrimeWheel`)

Verifies the 48-divisor unrolled wheel-210 trial-division loop (blocks `14..109`,
offsets `+0x00f8..+0x06ec`) of LLVM 22 `libc++` `std::__1::__next_prime(unsigned long)` on
**ProofLib V5 Tier 0 (`MidProg`)** via a reflection-checked block-pair template (`checkWheelBlocks`).

Also provides reusable arithmetic bridges (`evalBinOp_mulhU_div210`, `wheel_prime_of_q_lt_d`,
`wheel_comp_of_dvd`, `wheel_not_dvd_of_mul_ne`, `coprime_210_noDiv_lt_11`,
`noDiv_advance_smallPrime`) imported privately by `NextPrime.lean`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Hash

open Arm64 Arm64.Process AtomSep
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4
open ProofLib.Core.V5 ProofLib.Arm64.V5

/-! ## 1. Pure Arithmetic & Number-Theory Bridges -/

public section

/-- Exact division by `210` via AArch64 `UMULH x0, 0x4e04e04e04e04e05; LSR #6`. -/
theorem evalBinOp_mulhU_div210 (x : BitVec 64) :
    evalBinOp .mulhU .w64 x 0x4e04e04e04e04e05#64 >>> 6 =
      BitVec.ofNat 64 (x.toNat / 210) := by
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hprod : 210 * 5621864860559101445 = 2 ^ 70 + 26 := by decide
  have hdivEq : (x.toNat * 5621864860559101445) / 2 ^ 70 = x.toNat / 210 := by
    let q := x.toNat / 210
    let r := x.toNat % 210
    have hqr : x.toNat = 210 * q + r := by have := Nat.div_add_mod x.toNat 210; omega
    have hr : r < 210 := Nat.mod_lt x.toNat (by decide)
    have hnum : 210 * (x.toNat * 5621864860559101445) =
        210 * (q * 2 ^ 70) + (r * 2 ^ 70 + 26 * x.toNat) := by
      calc 210 * (x.toNat * 5621864860559101445)
          = x.toNat * (210 * 5621864860559101445) := by
              rw [← Nat.mul_assoc, Nat.mul_comm 210 x.toNat, Nat.mul_assoc]
        _ = x.toNat * (2 ^ 70 + 26) := by rw [hprod]
        _ = (210 * q + r) * 2 ^ 70 + 26 * x.toNat := by
              rw [Nat.mul_add, Nat.mul_comm x.toNat 26, ← hqr]
        _ = 210 * (q * 2 ^ 70) + (r * 2 ^ 70 + 26 * x.toNat) := by
              rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    have hremLt : r * 2 ^ 70 + 26 * x.toNat < 210 * 2 ^ 70 := by
      have h1 : r * 2 ^ 70 ≤ 209 * 2 ^ 70 := Nat.mul_le_mul_right (2 ^ 70) (Nat.le_of_lt_succ hr)
      have h26 : 26 * 2 ^ 64 ≤ 2 ^ 70 := by decide
      have h2 : 26 * x.toNat < 2 ^ 70 :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hx (by decide)) h26
      calc r * 2 ^ 70 + 26 * x.toNat
          < 209 * 2 ^ 70 + 2 ^ 70 := Nat.add_lt_add_of_le_of_lt h1 h2
        _ = 210 * 2 ^ 70 := by rw [← Nat.succ_mul]
    have hlo : q * 2 ^ 70 ≤ x.toNat * 5621864860559101445 :=
      Nat.le_of_mul_le_mul_left (by rw [hnum]; exact Nat.le_add_right _ _) (by decide : 0 < 210)
    have hhi : x.toNat * 5621864860559101445 < (q + 1) * 2 ^ 70 := by
      refine Nat.lt_of_mul_lt_mul_left (a := 210) ?_
      rw [hnum, Nat.add_mul, Nat.one_mul, Nat.mul_add]
      exact Nat.add_lt_add_left hremLt _
    have hge : q ≤ (x.toNat * 5621864860559101445) / 2 ^ 70 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 70)).mpr hlo
    have hlt : (x.toNat * 5621864860559101445) / 2 ^ 70 < q + 1 :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 70)).mpr hhi
    exact Nat.le_antisymm (Nat.le_of_lt_succ hlt) hge
  have hlt128 : x.toNat * 5621864860559101445 < 2 ^ 64 * 2 ^ 64 :=
    Nat.mul_lt_mul_of_lt_of_lt hx (by decide)
  have hdivLt64 : (x.toNat * 5621864860559101445) / 2 ^ 64 < 2 ^ 64 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)).mpr hlt128
  have hcEq : (0x4e04e04e04e04e05#64 : BitVec 64).toNat = 5621864860559101445 := by decide
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 64 (x.toNat * (0x4e04e04e04e04e05#64).toNat / 2 ^ 64) >>> 6).toNat =
    (BitVec.ofNat 64 (x.toNat / 210)).toNat
  rw [hcEq, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hdivLt64, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
    show 2 ^ 64 * 2 ^ 6 = 2 ^ 70 by decide, hdivEq,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]

theorem wheel_prime_of_q_lt_d {c dk : Nat} (hc2 : 2 ≤ c) (hdk : 1 ≤ dk)
    (hnoDiv : ∀ k, 2 ≤ k → k < dk → c % k ≠ 0) (hq : c / dk < dk) : Pure.IsPrime c := by
  refine Pure.isPrime_of_no_small_div hc2 fun t ht htt => ?_
  have hlt : t < dk := Classical.byContradiction fun hge => by
    have hdkle : dk ≤ t := Nat.le_of_not_lt hge
    have hdk2 : dk * dk ≤ t * t := Nat.mul_le_mul hdkle hdkle
    have hdkc : dk * dk ≤ c := Nat.le_trans hdk2 htt
    have hleQ : dk ≤ c / dk := (Nat.le_div_iff_mul_le (by omega)).mpr hdkc
    omega
  exact hnoDiv t ht hlt

theorem wheel_comp_of_dvd {c dk : Nat} (hdk : 2 ≤ dk) (hqge : dk ≤ c / dk)
    (hdvd : (c / dk) * dk = c) : ¬ Pure.IsPrime c := by
  intro hp
  have h2dk : 2 * dk ≤ dk * dk := Nat.mul_le_mul_right dk hdk
  have hdkc : dk * dk ≤ (c / dk) * dk := Nat.mul_le_mul_right dk hqge
  have hlt : dk < c := by omega
  have hmod : c % dk = 0 := by rw [← hdvd, Nat.mul_mod_left]
  exact hp.2 dk hdk hlt hmod

theorem wheel_not_dvd_of_mul_ne {c dk : Nat} (hne : (c / dk) * dk ≠ c) : c % dk ≠ 0 := by
  intro hmod
  have := Nat.div_add_mod c dk
  have hmul : c / dk * dk = c := by rw [Nat.mul_comm]; omega
  exact hne hmul

theorem wheel_dk_lt_u32 {c dk : Nat} (hc : c < 2 ^ 64) (hqge : dk ≤ c / dk) : dk < 2 ^ 32 := by
  by_cases h0 : dk = 0
  · omega
  · have hmul : dk * dk ≤ c := (Nat.le_div_iff_mul_le (by omega : 0 < dk)).mp hqge
    exact Classical.byContradiction fun hge => by
      have h1 : 2 ^ 32 ≤ dk := Nat.le_of_not_lt hge
      have h2 : 2 ^ 32 * 2 ^ 32 ≤ dk * dk := Nat.mul_le_mul h1 h1
      omega

private theorem exists_prime_dvd_np : ∀ k, 2 ≤ k → ∃ q, Pure.IsPrime q ∧ k % q = 0 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases hp : Pure.IsPrime k
    · exact ⟨k, hp, Nat.mod_self k⟩
    · have hex : ∃ d, 2 ≤ d ∧ d < k ∧ k % d = 0 :=
        Classical.byContradiction fun hno =>
          hp ⟨hk, fun d hd1 hd2 hmod => hno ⟨d, hd1, hd2, hmod⟩⟩
      rcases hex with ⟨d, hd1, hd2, hmod⟩
      rcases ih d hd2 hd1 with ⟨q, hqp, hqmod⟩
      refine ⟨q, hqp, ?_⟩
      rcases Nat.dvd_of_mod_eq_zero hmod with ⟨m, hm⟩
      rcases Nat.dvd_of_mod_eq_zero hqmod with ⟨t, ht⟩
      rw [hm, ht, Nat.mul_assoc, Nat.mul_mod_right]

private theorem smallPrimesTable_gap_composite {j k : Nat}
    (hj1 : 5 ≤ j) (hj2 : j < 47)
    (hk1 : Pure.smallPrimesTable.getD j 0 < k) (hk2 : k < Pure.smallPrimesTable.getD (j + 1) 0) :
    ¬ Pure.IsPrime k := by
  intro hpk
  have hle : k ≤ 211 := by
    have h47 : Pure.smallPrimesTable.getD 47 0 = 211 := rfl
    by_cases h46 : j + 1 = 47
    · rw [h46, h47] at hk2; omega
    · have := Pure.smallPrimesTable_sorted (j + 1) 47 (by omega) (by omega)
      rw [h47] at this; omega
  rcases Pure.smallPrimesTable_complete hpk hle with ⟨i, hi1, hi2, hieq⟩
  by_cases hle' : i ≤ j
  · by_cases heq' : i = j
    · subst heq'; omega
    · have := Pure.smallPrimesTable_sorted i j (by omega) (by omega); omega
  · by_cases heq' : i = j + 1
    · subst heq'; omega
    · have := Pure.smallPrimesTable_sorted (j + 1) i (by omega) hi2; omega

theorem noDiv_advance_smallPrime {c j : Nat}
    (hj1 : 5 ≤ j) (hj2 : j < 47)
    (hprev : ∀ k, 2 ≤ k → k < Pure.smallPrimesTable.getD j 0 → c % k ≠ 0)
    (hcur : c % Pure.smallPrimesTable.getD j 0 ≠ 0) :
    ∀ k, 2 ≤ k → k < Pure.smallPrimesTable.getD (j + 1) 0 → c % k ≠ 0 := by
  intro k hk hlt hmod
  by_cases h1 : k < Pure.smallPrimesTable.getD j 0
  · exact hprev k hk h1 hmod
  · by_cases h2 : k = Pure.smallPrimesTable.getD j 0
    · subst h2; exact hcur hmod
    · rcases exists_prime_dvd_np k hk with ⟨q, hqp, hqmod⟩
      have hqLeK : q ≤ k := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hqmod)
      have hqDvdC : c % q = 0 := by
        rcases Nat.dvd_of_mod_eq_zero hmod with ⟨m, hm⟩
        rcases Nat.dvd_of_mod_eq_zero hqmod with ⟨t, ht⟩
        rw [hm, ht, Nat.mul_assoc, Nat.mul_mod_right]
      by_cases hqLt : q < Pure.smallPrimesTable.getD j 0
      · exact hprev q hqp.1 hqLt hqDvdC
      · by_cases hqEq : q = Pure.smallPrimesTable.getD j 0
        · rw [hqEq] at hqDvdC; exact hcur hqDvdC
        · exact absurd hqp (smallPrimesTable_gap_composite hj1 hj2 (by omega) (by omega))

theorem coprime_210_noDiv_lt_11 {c : Nat} (hcop : Nat.gcd c 210 = 1) :
    ∀ k, 2 ≤ k → k < 11 → c % k ≠ 0 := by
  intro k hk hlt hmod
  rcases exists_prime_dvd_np k hk with ⟨q, hqp, hqmod⟩
  have hqLe : q ≤ k := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hqmod)
  have hqDvdC : c % q = 0 := by
    rcases Nat.dvd_of_mod_eq_zero hmod with ⟨m, hm⟩
    rcases Nat.dvd_of_mod_eq_zero hqmod with ⟨t, ht⟩
    rw [hm, ht, Nat.mul_assoc, Nat.mul_mod_right]
  have hqDvd210 : 210 % q = 0 := by
    have hq2 := hqp.1
    have hqNot4 : q ≠ 4 := fun h => by rw [h] at hqp; exact hqp.2 2 (by omega) (by omega) (by decide)
    have hqNot6 : q ≠ 6 := fun h => by rw [h] at hqp; exact hqp.2 2 (by omega) (by omega) (by decide)
    have hqNot8 : q ≠ 8 := fun h => by rw [h] at hqp; exact hqp.2 2 (by omega) (by omega) (by decide)
    have hqNot9 : q ≠ 9 := fun h => by rw [h] at hqp; exact hqp.2 3 (by omega) (by omega) (by decide)
    have hqNot10 : q ≠ 10 := fun h => by rw [h] at hqp; exact hqp.2 2 (by omega) (by omega) (by decide)
    have hcases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  have hgDvd : q ∣ Nat.gcd c 210 :=
    Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hqDvdC) (Nat.dvd_of_mod_eq_zero hqDvd210)
  rw [hcop] at hgDvd
  have := Nat.le_of_dvd (by omega) hgDvd
  have := hqp.1
  omega

end

/-! ## 2. Reflection-Checked Wheel-210 Block Templates (`Blocks 14..109`) -/

public section

theorem bv64_add_ofNat_plain (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

theorem bv64_mul_ofNat_plain (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]

theorem bv64_udiv_ofNat_plain {c dk : Nat} (hc : c < 2 ^ 64) (hdk : dk < 2 ^ 64) :
    BitVec.ofNat 64 c / BitVec.ofNat 64 dk = BitVec.ofNat 64 (c / dk) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_udiv, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hdk,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hc)]

theorem bv64_ult_ofNat_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem bv64_beq_ofNat_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
  cases h : decide (a = b)
  · refine beq_false_of_ne fun heq => of_decide_eq_false h ?_
    have ht := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at ht
    exact ht
  · rw [of_decide_eq_true h, beq_self_eq_true]

theorem bv64_bne_ofNat_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a != BitVec.ofNat 64 b) = decide (a ≠ b) := by
  simp only [bne, bv64_beq_ofNat_eq ha hb]
  by_cases h : a = b <;> simp [h]

theorem evalBinOp_udiv_ofNat {c dk : Nat}
    (hc : c < 2 ^ 64) (hdk1 : 1 ≤ dk) (hdk64 : dk < 2 ^ 64) :
    evalBinOp .udiv .w64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 dk) = BitVec.ofNat 64 (c / dk) := by
  have hne : ((BitVec.ofNat 64 dk).toNat == 0) = false := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdk64]
    exact beq_false_of_ne (by omega)
  simp only [evalBinOp, hne, Bool.false_eq_true, ↓reduceIte]
  exact bv64_udiv_ofNat_plain hc hdk64

end

/-- The 45 middle wheel-210 offset pairs `(c1, c2)` for blocks `18..107`. -/
@[expose] public def wheelMidOffs : List (Nat × Nat) :=
  [(12, 2), (16, 4), (18, 2), (22, 4), (28, 6), (30, 2), (36, 6), (40, 4), (42, 2),
   (46, 4), (52, 6), (58, 6), (60, 2), (66, 6), (70, 4), (72, 2), (78, 6), (82, 4),
   (88, 6), (96, 8), (100, 4), (102, 2), (106, 4), (108, 2), (112, 4), (120, 8),
   (126, 6), (130, 4), (136, 6), (138, 2), (142, 4), (148, 6), (150, 2), (156, 6),
   (162, 6), (166, 4), (168, 2), (172, 4), (178, 6), (180, 2), (186, 6), (190, 4),
   (192, 2), (196, 4), (198, 2)]

/-- Offset `a` entering middle pair `k` (`0..44`) or block `108` (`k = 45`): `prevOff 0 = 10`,
    `prevOff (k + 1) = (wheelMidOffs.getD k _).1`, `prevOff 45 = 198`. -/
private def wheelPrevOff (k : Nat) : Nat :=
  if k = 0 then 10 else (wheelMidOffs.getD (k - 1) (0, 0)).1

/-- Target offset `a` checked by middle pair `k` (`0..44`), or `208` at `k = 45`. -/
private def wheelCurOff (k : Nat) : Nat :=
  if k < 45 then (wheelMidOffs.getD k (0, 0)).1 else 208

private def wheelGapCheck (a b : Nat) : Bool :=
  decide (a < b) && decide (b ≤ 210) &&
  (List.range (b - a - 1)).all (fun j => decide (Nat.gcd ((1 + (a + 1 + j)) % 210) 210 ≠ 1))

private theorem wheel_gap_of_check {a b : Nat} (h : wheelGapCheck a b = true) :
    a < b ∧ b ≤ 210 ∧ ∀ r, a < r → r < b → Nat.gcd ((1 + r) % 210) 210 ≠ 1 := by
  unfold wheelGapCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1.1, h.1.2, fun r hr1 hr2 => ?_⟩
  have hr := h.2 (r - a - 1) (by omega)
  rwa [show a + 1 + (r - a - 1) = r by omega] at hr

private theorem wheel_mid_table_ok :
    (List.range 45).all (fun k =>
      let (c1, c2) := wheelMidOffs.getD k (0, 0)
      decide (wheelPrevOff k + c2 = c1) &&
      decide (wheelCurOff k = c1) &&
      decide (wheelPrevOff (k + 1) = c1) &&
      wheelGapCheck c1 (wheelCurOff (k + 1))) = true := by decide

private theorem wheel_gap_0_10 : wheelGapCheck 0 10 = true := by decide
private theorem wheel_gap_10_12 : wheelGapCheck 10 12 = true := by decide
private theorem wheel_gap_208_210 : wheelGapCheck 208 210 = true := by decide

public section

/-- Field-wise boolean matcher for a `V4Block` (avoids materialized IR literals in `Proofs/`). -/
@[expose] def matchV4Block (b : Option V4Block)
    (ps : List Ty) (os : List Op) (t : Term) : Bool :=
  match b with
  | none => false
  | some blk => (blk.params == ps) && (blk.ops == os) && (blk.term == t)

private theorem eq_some_of_matchV4Block {b : Option V4Block}
    {ps : List Ty} {os : List Op} {t : Term}
    (h : matchV4Block b ps os t = true) : b = some ⟨ps, os, t⟩ := by
  cases b with
  | none => cases h
  | some blk =>
    cases blk with
    | mk p o tm =>
      simp only [matchV4Block, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      rfl

/-- Decidable checker (`by decide`) validating all 96 wheel-210 blocks (`14..109`) of a `V4Fn`. -/
@[expose] def checkWheelBlocks (fn : V4Fn) : Bool :=
  matchV4Block fn.blocks[14]?
    (List.replicate 7 (.int .w64))
    [.pure (.bin .udiv .w64) [6, 1], .pure (.cmp .ult .w64) [0, 2]]
    (.condBr 0 4 [8] 15 [8, 7, 6, 5, 4, 3, 1, 2]) &&
  matchV4Block fn.blocks[15]?
    (List.replicate 8 (.int .w64))
    [.pure (.bin .mul .w64) [1, 2], .pure (.cmp .eq .w64) [8, 0]]
    (.condBr 0 110 [8, 7, 6, 5, 2] 16 [9, 8, 7, 6, 5, 4, 2]) &&
  matchV4Block fn.blocks[16]?
    (List.replicate 7 (.int .w64))
    [.pure (.const .w64 0xa#64) [], .pure (.bin .add .w64) [2, 0],
     .pure (.bin .udiv .w64) [8, 0], .pure (.cmp .ult .w64) [0, 1]]
    (.condBr 0 4 [10] 17 [10, 9, 8, 7, 6, 5, 2, 4, 1]) &&
  matchV4Block fn.blocks[17]?
    (List.replicate 9 (.int .w64))
    [.pure (.bin .mul .w64) [0, 2], .pure (.cmp .eq .w64) [9, 0]]
    (.condBr 0 110 [9, 8, 7, 6, 3] 18 [10, 9, 8, 7, 6, 5, 4, 3]) &&
  ((List.range 45).all fun k =>
    let (c1, c2) := wheelMidOffs.getD k (0, 0)
    matchV4Block fn.blocks[18 + 2 * k]?
      (List.replicate 8 (.int .w64))
      [.pure (.const .w64 (BitVec.ofNat 64 c1)) [], .pure (.bin .add .w64) [3, 0],
       .pure (.const .w64 (BitVec.ofNat 64 c2)) [], .pure (.bin .add .w64) [4, 0],
       .pure (.bin .udiv .w64) [11, 2], .pure (.cmp .ult .w64) [0, 1]]
      (.condBr 0 4 [13] (19 + 2 * k) [13, 12, 11, 10, 9, 8, 2, 6, 4, 1]) &&
    matchV4Block fn.blocks[19 + 2 * k]?
      (List.replicate 10 (.int .w64))
      [.pure (.bin .mul .w64) [0, 1], .pure (.cmp .eq .w64) [10, 0]]
      (.condBr 0 110 [10, 9, 8, 7, 4] (20 + 2 * k) [11, 10, 9, 8, 7, 6, 5, 4])) &&
  matchV4Block fn.blocks[108]?
    (List.replicate 8 (.int .w64))
    [.pure (.const .w64 0xd0#64) [], .pure (.bin .add .w64) [3, 0],
     .pure (.const .w64 0xa#64) [], .pure (.bin .add .w64) [4, 0],
     .pure (.bin .udiv .w64) [11, 2], .pure (.cmp .ult .w64) [0, 1]]
    (.condBr 0 4 [13] 109 [13, 12, 11, 10, 9, 2, 6, 4, 1]) &&
  matchV4Block fn.blocks[109]?
    (List.replicate 9 (.int .w64))
    [.pure (.bin .mul .w64) [0, 1], .pure (.const .w64 0x2#64) [],
     .pure (.bin .add .w64) [5, 0], .pure (.cmp .ne .w64) [11, 2]]
    (.condBr 0 14 [12, 11, 10, 9, 8, 1, 6] 110 [11, 10, 9, 8, 6])

end

/-! ## 3. Generic V5 Tier-0 Wheel-210 Step & Loop Theorems -/

section WheelProof

variable (ctx : MidBlockCtx arm64V4Arch .erased)
  (r1 r2 r3 r4 r5 : BitVec 64) (F : SepProp)

private theorem wp_wheel_mid_pair {k c d : Nat}
    (hk : k < 45)
    (hBlkA : matchV4Block ctx.fn.blocks[18 + 2 * k]?
      (List.replicate 8 (.int .w64))
      [.pure (.const .w64 (BitVec.ofNat 64 (wheelMidOffs.getD k (0, 0)).1)) [], .pure (.bin .add .w64) [3, 0],
       .pure (.const .w64 (BitVec.ofNat 64 (wheelMidOffs.getD k (0, 0)).2)) [], .pure (.bin .add .w64) [4, 0],
       .pure (.bin .udiv .w64) [11, 2], .pure (.cmp .ult .w64) [0, 1]]
      (.condBr 0 4 [13] (19 + 2 * k) [13, 12, 11, 10, 9, 8, 2, 6, 4, 1]) = true)
    (hBlkB : matchV4Block ctx.fn.blocks[19 + 2 * k]?
      (List.replicate 10 (.int .w64))
      [.pure (.bin .mul .w64) [0, 1], .pure (.cmp .eq .w64) [10, 0]]
      (.condBr 0 110 [10, 9, 8, 7, 4] (20 + 2 * k) [11, 10, 9, 8, 7, 6, 5, 4]) = true)
    (hc2 : 2 ≤ c) (hc64 : c < 2 ^ 64) (hcop : Nat.gcd c 210 = 1)
    (hd11 : 11 ≤ d) (hdmod : d % 210 = 1) (hd32 : d < 2 ^ 32)
    (hnoDiv : ∀ t, 2 ≤ t → t < d + wheelCurOff k → c % t ≠ 0)
    (hPrime : Pure.IsPrime c → F ⊢ ctx.wpBlk 4 [.int .w64 (BitVec.ofNat 64 c)])
    (hComp : ¬ Pure.IsPrime c → F ⊢ ctx.wpBlk 110 [.int .w64 r1, .int .w64 r2, .int .w64 r3, .int .w64 r4, .int .w64 r5])
    (hNext : (∀ t, 2 ≤ t → t < d + wheelCurOff (k + 1) → c % t ≠ 0) →
      F ⊢ ctx.wpBlk (20 + 2 * k)
        [.int .w64 (BitVec.ofNat 64 c), .int .w64 r1, .int .w64 r2, .int .w64 r3, .int .w64 r4,
         .int .w64 (BitVec.ofNat 64 d), .int .w64 (BitVec.ofNat 64 (d + wheelPrevOff (k + 1))), .int .w64 r5]) :
    F ⊢ ctx.wpBlk (18 + 2 * k)
      [.int .w64 (BitVec.ofNat 64 c), .int .w64 r1, .int .w64 r2, .int .w64 r3, .int .w64 r4,
       .int .w64 (BitVec.ofNat 64 d), .int .w64 (BitVec.ofNat 64 (d + wheelPrevOff k)), .int .w64 r5] := by
  have hRow := List.all_eq_true.mp wheel_mid_table_ok k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hRow
  obtain ⟨⟨⟨hPrevAdd, hCurEq⟩, hPrevNext⟩, hGapChk⟩ := hRow
  obtain ⟨hab, hb210, hgap⟩ := wheel_gap_of_check hGapChk
  let c1 := (wheelMidOffs.getD k (0, 0)).1
  let c2 := (wheelMidOffs.getD k (0, 0)).2
  have hc1Lt : d + c1 < 2 ^ 64 := by omega
  have hPrevEq : d + wheelPrevOff k + c2 = d + c1 := by omega
  dsimp only [MidBlockCtx.wpBlk]
  refine wpBlockTerm_enter_erased_eq
    (A := progArch arm64V4Arch .erased ctx.prog ctx.ext ctx.cfg ctx.onExit)
    (eq_some_of_matchV4Block hBlkA) rfl ?_
  prog_pure_n 6; prog_term; prog_term
  rw [bv64_add_ofNat_plain d c1, bv64_add_ofNat_plain (d + wheelPrevOff k) c2, hPrevEq,
    evalBinOp_udiv_ofNat hc64 (by omega) hc1Lt,
    bv64_ult_ofNat_eq (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hc64) hc1Lt]
  have hnoDivC1 : ∀ t, 2 ≤ t → t < d + c1 → c % t ≠ 0 :=
    fun t ht hlt => hnoDiv t ht (by dsimp [c1] at hlt; omega)
  by_cases hq : c / (d + c1) < d + c1
  · simp only [hq, decide_true, ↓reduceIte]
    exact hPrime (wheel_prime_of_q_lt_d hc2 (by omega) hnoDivC1 hq)
  · simp only [hq, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine wpBlockTerm_enter_erased_eq
      (A := progArch arm64V4Arch .erased ctx.prog ctx.ext ctx.cfg ctx.onExit)
      (eq_some_of_matchV4Block hBlkB) rfl ?_
    prog_pure_n 2; prog_term; prog_term
    have hmulLt : c / (d + c1) * (d + c1) < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) hc64
    rw [bv64_mul_ofNat_plain, bv64_beq_ofNat_eq hc64 hmulLt]
    by_cases hdvd : c = c / (d + c1) * (d + c1)
    · rw [decide_eq_true hdvd]; simp only [↓reduceIte]
      exact hComp (wheel_comp_of_dvd (by omega) (Nat.le_of_not_lt hq) hdvd.symm)
    · rw [decide_eq_false hdvd]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hnotDvd : c % (d + c1) ≠ 0 := wheel_not_dvd_of_mul_ne (Ne.symm hdvd)
      have hnoDivNext := Pure.wheel_noDiv_advance hcop hdmod hab hb210 hgap hnoDivC1 hnotDvd
      simpa only [hPrevNext] using hNext hnoDivNext

private theorem wp_wheel_blk108_109 {c d : Nat}
    (hBlk108 : matchV4Block ctx.fn.blocks[108]?
      (List.replicate 8 (.int .w64))
      [.pure (.const .w64 0xd0#64) [], .pure (.bin .add .w64) [3, 0],
       .pure (.const .w64 0xa#64) [], .pure (.bin .add .w64) [4, 0],
       .pure (.bin .udiv .w64) [11, 2], .pure (.cmp .ult .w64) [0, 1]]
      (.condBr 0 4 [13] 109 [13, 12, 11, 10, 9, 2, 6, 4, 1]) = true)
    (hBlk109 : matchV4Block ctx.fn.blocks[109]?
      (List.replicate 9 (.int .w64))
      [.pure (.bin .mul .w64) [0, 1], .pure (.const .w64 0x2#64) [],
       .pure (.bin .add .w64) [5, 0], .pure (.cmp .ne .w64) [11, 2]]
      (.condBr 0 14 [12, 11, 10, 9, 8, 1, 6] 110 [11, 10, 9, 8, 6]) = true)
    (hc2 : 2 ≤ c) (hc64 : c < 2 ^ 64) (hcop : Nat.gcd c 210 = 1)
    (hd11 : 11 ≤ d) (hdmod : d % 210 = 1) (hd32 : d < 2 ^ 32)
    (hnoDiv : ∀ t, 2 ≤ t → t < d + 208 → c % t ≠ 0)
    (hPrime : Pure.IsPrime c → F ⊢ ctx.wpBlk 4 [.int .w64 (BitVec.ofNat 64 c)])
    (hComp : ¬ Pure.IsPrime c → F ⊢ ctx.wpBlk 110 [.int .w64 r1, .int .w64 r2, .int .w64 r3, .int .w64 r4, .int .w64 r5])
    (hLoop : (∀ t, 2 ≤ t → t < d + 210 → c % t ≠ 0) →
      F ⊢ ctx.wpBlk 14
        [.int .w64 (BitVec.ofNat 64 c), .int .w64 r1, .int .w64 r2, .int .w64 r3, .int .w64 r4,
         .int .w64 (BitVec.ofNat 64 (d + 210)), .int .w64 r5]) :
    F ⊢ ctx.wpBlk 108
      [.int .w64 (BitVec.ofNat 64 c), .int .w64 r1, .int .w64 r2, .int .w64 r3, .int .w64 r4,
       .int .w64 (BitVec.ofNat 64 d), .int .w64 (BitVec.ofNat 64 (d + 198)), .int .w64 r5] := by
  obtain ⟨hab, hb210, hgap⟩ := wheel_gap_of_check wheel_gap_208_210
  have hd208Lt : d + 208 < 2 ^ 64 := by omega
  dsimp only [MidBlockCtx.wpBlk]
  refine wpBlockTerm_enter_erased_eq
    (A := progArch arm64V4Arch .erased ctx.prog ctx.ext ctx.cfg ctx.onExit)
    (eq_some_of_matchV4Block hBlk108) rfl ?_
  prog_pure_n 6; prog_term; prog_term
  rw [show (0xd0#64 : BitVec 64) = BitVec.ofNat 64 208 from rfl,
    show (0xa#64 : BitVec 64) = BitVec.ofNat 64 10 from rfl,
    bv64_add_ofNat_plain d 208, bv64_add_ofNat_plain (d + 198) 10,
    show d + 198 + 10 = d + 208 by omega,
    evalBinOp_udiv_ofNat hc64 (by omega) hd208Lt,
    bv64_ult_ofNat_eq (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hc64) hd208Lt]
  by_cases hq : c / (d + 208) < d + 208
  · simp only [hq, decide_true, ↓reduceIte]
    exact hPrime (wheel_prime_of_q_lt_d hc2 (by omega) hnoDiv hq)
  · simp only [hq, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine wpBlockTerm_enter_erased_eq
      (A := progArch arm64V4Arch .erased ctx.prog ctx.ext ctx.cfg ctx.onExit)
      (eq_some_of_matchV4Block hBlk109) rfl ?_
    prog_pure_n 4; prog_term; prog_term
    have hmulLt : c / (d + 208) * (d + 208) < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) hc64
    rw [bv64_mul_ofNat_plain, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
      bv64_add_ofNat_plain (d + 208) 2, show d + 208 + 2 = d + 210 by omega,
      bv64_bne_ofNat_eq hc64 hmulLt]
    by_cases hne : c ≠ c / (d + 208) * (d + 208)
    · rw [decide_eq_true hne]; simp only [↓reduceIte]
      have hnotDvd : c % (d + 208) ≠ 0 := wheel_not_dvd_of_mul_ne (Ne.symm hne)
      exact hLoop (Pure.wheel_noDiv_advance hcop hdmod hab hb210 hgap hnoDiv hnotDvd)
    · rw [decide_eq_false hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact hComp (wheel_comp_of_dvd (by omega) (Nat.le_of_not_lt hq) (Classical.not_not.mp hne).symm)

private theorem wp_wheel_mid_chain {c d : Nat}
    (hMid : ∀ k < 45,
      matchV4Block ctx.fn.blocks[18 + 2 * k]?
        (List.replicate 8 (.int .w64))
        [.pure (.const .w64 (BitVec.ofNat 64 (wheelMidOffs.getD k (0, 0)).1)) [], .pure (.bin .add .w64) [3, 0],
         .pure (.const .w64 (BitVec.ofNat 64 (wheelMidOffs.getD k (0, 0)).2)) [], .pure (.bin .add .w64) [4, 0],
         .pure (.bin .udiv .w64) [11, 2], .pure (.cmp .ult .w64) [0, 1]]
        (.condBr 0 4 [13] (19 + 2 * k) [13, 12, 11, 10, 9, 8, 2, 6, 4, 1]) = true ∧
      matchV4Block ctx.fn.blocks[19 + 2 * k]?
        (List.replicate 10 (.int .w64))
        [.pure (.bin .mul .w64) [0, 1], .pure (.cmp .eq .w64) [10, 0]]
        (.condBr 0 110 [10, 9, 8, 7, 4] (20 + 2 * k) [11, 10, 9, 8, 7, 6, 5, 4]) = true)
    (hBlk108 : matchV4Block ctx.fn.blocks[108]?
      (List.replicate 8 (.int .w64))
      [.pure (.const .w64 0xd0#64) [], .pure (.bin .add .w64) [3, 0],
       .pure (.const .w64 0xa#64) [], .pure (.bin .add .w64) [4, 0],
       .pure (.bin .udiv .w64) [11, 2], .pure (.cmp .ult .w64) [0, 1]]
      (.condBr 0 4 [13] 109 [13, 12, 11, 10, 9, 2, 6, 4, 1]) = true)
    (hBlk109 : matchV4Block ctx.fn.blocks[109]?
      (List.replicate 9 (.int .w64))
      [.pure (.bin .mul .w64) [0, 1], .pure (.const .w64 0x2#64) [],
       .pure (.bin .add .w64) [5, 0], .pure (.cmp .ne .w64) [11, 2]]
      (.condBr 0 14 [12, 11, 10, 9, 8, 1, 6] 110 [11, 10, 9, 8, 6]) = true)
    (hc2 : 2 ≤ c) (hc64 : c < 2 ^ 64) (hcop : Nat.gcd c 210 = 1)
    (hd11 : 11 ≤ d) (hdmod : d % 210 = 1) (hd32 : d < 2 ^ 32)
    (hPrime : Pure.IsPrime c → F ⊢ ctx.wpBlk 4 [.int .w64 (BitVec.ofNat 64 c)])
    (hComp : ¬ Pure.IsPrime c → F ⊢ ctx.wpBlk 110 [.int .w64 r1, .int .w64 r2, .int .w64 r3, .int .w64 r4, .int .w64 r5])
    (hLoop : (∀ t, 2 ≤ t → t < d + 210 → c % t ≠ 0) →
      F ⊢ ctx.wpBlk 14
        [.int .w64 (BitVec.ofNat 64 c), .int .w64 r1, .int .w64 r2, .int .w64 r3, .int .w64 r4,
         .int .w64 (BitVec.ofNat 64 (d + 210)), .int .w64 r5]) :
    ∀ rem, rem ≤ 45 →
      (∀ t, 2 ≤ t → t < d + wheelCurOff (45 - rem) → c % t ≠ 0) →
      F ⊢ ctx.wpBlk (18 + 2 * (45 - rem))
        [.int .w64 (BitVec.ofNat 64 c), .int .w64 r1, .int .w64 r2, .int .w64 r3, .int .w64 r4,
         .int .w64 (BitVec.ofNat 64 d), .int .w64 (BitVec.ofNat 64 (d + wheelPrevOff (45 - rem))), .int .w64 r5] := by
  intro rem
  induction rem with
  | zero =>
    intro _ hnoDiv
    have h1 : 18 + 2 * (45 - 0) = 108 := rfl
    have h2 : wheelPrevOff (45 - 0) = 198 := rfl
    have h3 : wheelCurOff (45 - 0) = 208 := rfl
    rw [h1, h2]
    rw [h3] at hnoDiv
    exact wp_wheel_blk108_109 ctx r1 r2 r3 r4 r5 F hBlk108 hBlk109 hc2 hc64 hcop hd11 hdmod hd32
      hnoDiv hPrime hComp hLoop
  | succ rem ih =>
    intro hrem hnoDiv
    let k := 45 - (rem + 1)
    have hk : k < 45 := by dsimp [k]; omega
    have hsucc : 45 - rem = k + 1 := by dsimp [k]; omega
    obtain ⟨hA, hB⟩ := hMid k hk
    refine wp_wheel_mid_pair ctx r1 r2 r3 r4 r5 F hk hA hB hc2 hc64 hcop hd11 hdmod hd32
      hnoDiv hPrime hComp fun hnoDivNext => ?_
    have ih' := ih (by omega) (by rw [hsucc]; exact hnoDivNext)
    rw [hsucc] at ih'
    simpa only [show 18 + 2 * (k + 1) = 20 + 2 * k by omega] using ih'

public theorem wp_wheel_loop
    (hChk : checkWheelBlocks ctx.fn = true)
    {c : Nat} (hc2 : 2 ≤ c) (hc64 : c < 2 ^ 64) (hcop : Nat.gcd c 210 = 1)
    (hPrime : Pure.IsPrime c → F ⊢ ctx.wpBlk 4 [.int .w64 (BitVec.ofNat 64 c)])
    (hComp : ¬ Pure.IsPrime c → F ⊢ ctx.wpBlk 110 [.int .w64 r1, .int .w64 r2, .int .w64 r3, .int .w64 r4, .int .w64 r5]) :
    ∀ (d : Nat), 11 ≤ d → d % 210 = 1 → d < 2 ^ 32 + 210 →
      (∀ t, 2 ≤ t → t < d → c % t ≠ 0) →
      F ⊢ ctx.wpBlk 14
        [.int .w64 (BitVec.ofNat 64 c), .int .w64 r1, .int .w64 r2, .int .w64 r3, .int .w64 r4,
         .int .w64 (BitVec.ofNat 64 d), .int .w64 r5] := by
  unfold checkWheelBlocks at hChk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hChk
  obtain ⟨⟨⟨⟨⟨⟨hBlk14, hBlk15⟩, hBlk16⟩, hBlk17⟩, hMid⟩, hBlk108⟩, hBlk109⟩ := hChk
  obtain ⟨hab0, hb0, hgap0⟩ := wheel_gap_of_check wheel_gap_0_10
  obtain ⟨hab10, hb10, hgap10⟩ := wheel_gap_of_check wheel_gap_10_12
  suffices hGen : ∀ (fuel d : Nat), 2 ^ 32 + 210 - d ≤ fuel →
      11 ≤ d → d % 210 = 1 → d < 2 ^ 32 + 210 →
      (∀ t, 2 ≤ t → t < d → c % t ≠ 0) →
      F ⊢ ctx.wpBlk 14
        [.int .w64 (BitVec.ofNat 64 c), .int .w64 r1, .int .w64 r2, .int .w64 r3, .int .w64 r4,
         .int .w64 (BitVec.ofNat 64 d), .int .w64 r5] by
    intro d hd11 hdmod hdBnd hnoDiv
    exact hGen (2 ^ 32 + 210 - d) d (Nat.le_refl _) hd11 hdmod hdBnd hnoDiv
  intro fuel
  induction fuel with
  | zero =>
    intro d hfuel _ _ hdBnd _
    omega
  | succ fuel ih =>
    intro d hfuel hd11 hdmod hdBnd hnoDiv
    have hd64 : d < 2 ^ 64 := by omega
    dsimp only [MidBlockCtx.wpBlk]
    refine wpBlockTerm_enter_erased_eq
      (A := progArch arm64V4Arch .erased ctx.prog ctx.ext ctx.cfg ctx.onExit)
      (eq_some_of_matchV4Block hBlk14) rfl ?_
    prog_pure_n 2; prog_term; prog_term
    rw [evalBinOp_udiv_ofNat hc64 (by omega) hd64,
      bv64_ult_ofNat_eq (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hc64) hd64]
    by_cases hq0 : c / d < d
    · simp only [hq0, decide_true, ↓reduceIte]
      exact hPrime (wheel_prime_of_q_lt_d hc2 (by omega) hnoDiv hq0)
    · simp only [hq0, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hd32 : d < 2 ^ 32 := wheel_dk_lt_u32 hc64 (Nat.le_of_not_lt hq0)
      refine wpBlockTerm_enter_erased_eq
        (A := progArch arm64V4Arch .erased ctx.prog ctx.ext ctx.cfg ctx.onExit)
        (eq_some_of_matchV4Block hBlk15) rfl ?_
      prog_pure_n 2; prog_term; prog_term
      have hmul0Lt : c / d * d < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) hc64
      rw [bv64_mul_ofNat_plain, bv64_beq_ofNat_eq hc64 hmul0Lt]
      by_cases hdvd0 : c = c / d * d
      · rw [decide_eq_true hdvd0]; simp only [↓reduceIte]
        exact hComp (wheel_comp_of_dvd (by omega) (Nat.le_of_not_lt hq0) hdvd0.symm)
      · rw [decide_eq_false hdvd0]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hnoDiv10 : ∀ t, 2 ≤ t → t < d + 10 → c % t ≠ 0 :=
          Pure.wheel_noDiv_advance hcop hdmod hab0 hb0 hgap0
            (by simpa using hnoDiv) (by simpa using wheel_not_dvd_of_mul_ne (Ne.symm hdvd0))
        refine wpBlockTerm_enter_erased_eq
          (A := progArch arm64V4Arch .erased ctx.prog ctx.ext ctx.cfg ctx.onExit)
          (eq_some_of_matchV4Block hBlk16) rfl ?_
        prog_pure_n 4; prog_term; prog_term
        have hd10Lt : d + 10 < 2 ^ 64 := by omega
        rw [show (0xa#64 : BitVec 64) = BitVec.ofNat 64 10 from rfl,
          bv64_add_ofNat_plain d 10, evalBinOp_udiv_ofNat hc64 (by omega) hd10Lt,
          bv64_ult_ofNat_eq (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hc64) hd10Lt]
        by_cases hq10 : c / (d + 10) < d + 10
        · simp only [hq10, decide_true, ↓reduceIte]
          exact hPrime (wheel_prime_of_q_lt_d hc2 (by omega) hnoDiv10 hq10)
        · simp only [hq10, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine wpBlockTerm_enter_erased_eq
            (A := progArch arm64V4Arch .erased ctx.prog ctx.ext ctx.cfg ctx.onExit)
            (eq_some_of_matchV4Block hBlk17) rfl ?_
          prog_pure_n 2; prog_term; prog_term
          have hmul10Lt : c / (d + 10) * (d + 10) < 2 ^ 64 :=
            Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) hc64
          rw [bv64_mul_ofNat_plain, bv64_beq_ofNat_eq hc64 hmul10Lt]
          by_cases hdvd10 : c = c / (d + 10) * (d + 10)
          · rw [decide_eq_true hdvd10]; simp only [↓reduceIte]
            exact hComp (wheel_comp_of_dvd (by omega) (Nat.le_of_not_lt hq10) hdvd10.symm)
          · rw [decide_eq_false hdvd10]; simp only [Bool.false_eq_true, ↓reduceIte]
            have hnoDiv12 : ∀ t, 2 ≤ t → t < d + 12 → c % t ≠ 0 :=
              Pure.wheel_noDiv_advance hcop hdmod hab10 hb10 hgap10 hnoDiv10
                (wheel_not_dvd_of_mul_ne (Ne.symm hdvd10))
            have hChain := wp_wheel_mid_chain ctx r1 r2 r3 r4 r5 F hMid hBlk108 hBlk109
              hc2 hc64 hcop hd11 hdmod hd32 hPrime hComp
              (fun hnoDiv210 => ih (d + 210) (by omega) (by omega) (by omega) (by omega) hnoDiv210)
              45 (Nat.le_refl 45) (by simpa [wheelCurOff, wheelMidOffs] using hnoDiv12)
            simpa [wheelPrevOff] using hChain

end WheelProof

end VerifiedLibraries.Libcxx.Hash
