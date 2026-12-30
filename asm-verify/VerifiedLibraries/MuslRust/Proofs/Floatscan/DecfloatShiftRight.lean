/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.ScanFloatPure
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.DecfloatPure
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.DecfloatRound
import VerifiedLibraries.MuslRust.Proofs.Floatscan.DecfloatShiftRightPure
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

set_option autoImplicit false

/-!
# Musl `decfloat` Shift-Right Machine Proof (`+0524..+0698`)

Verifies the shift-right normalization loop (`+0524..+0698`) of `decfloatAtom`,
matching `decfloatShiftRightFuel ... 60000` and chaining into `decfloat_round_69c_ok`,
and exports shared `p10s_4036` rodata and ring-buffer BitVec helpers for
`DecfloatShiftLeft`, `DecfloatShift`, and `DecfloatAfterExp`.
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure
open VerifiedLibraries.MuslRust

namespace VerifiedLibraries.MuslRust

/-! ## 1. Rodata & Ring-Buffer BitVec Helpers -/

public section

/-- Materialized rodata points-to for `p10s_4036` (`[10, 100, ..., 10^8]`). -/
@[expose] def decfloatP10sBytes : List (BitVec 8) :=
  (List.ofFn fun i : Fin 8 => decfloatP10s i.val).flatMap leBytes32

/-- Opaque persistent points-to for `p10s_4036Atom` (keeps `MuslRustAtoms` private). -/
@[expose] def decfloatP10sRodata (pl : LinkPlacement) : SepProp :=
  ptsTo (pl.atomAddr p10s_4036Atom.id) .discarded decfloatP10sBytes

instance instSepPersistentDecfloatP10sRodata (pl : LinkPlacement) :
    SepPersistent (decfloatP10sRodata pl) := by
  unfold decfloatP10sRodata; infer_instance

/-- Persistent code context for the shift/align core of `decfloatAtom` (`+03f4..+0698`, `+0c28..+0cd8`). -/
@[expose] def decfloatShiftCode (pl : LinkPlacement) : SepProp :=
  decfloatRoundCode pl ∗ CodeAtomLoaded decfloatAtom pl

instance instSepPersistentDecfloatShiftCode (pl : LinkPlacement) :
    SepPersistent (decfloatShiftCode pl) := by
  unfold decfloatShiftCode; infer_instance

/-- Persistent rodata atom wrapper for `p10s_4036Atom`. -/
@[expose] def decfloatP10sCodeCtx (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded p10s_4036Atom pl

instance instSepPersistentDecfloatP10sCodeCtx (pl : LinkPlacement) :
    SepPersistent (decfloatP10sCodeCtx pl) := by
  unfold decfloatP10sCodeCtx; infer_instance

/-- Materialize `decfloatP10sRodata pl` from `decfloatP10sCodeCtx pl`. -/
theorem decfloatP10sCodeCtx_to_rodata (pl : LinkPlacement) :
    decfloatP10sCodeCtx pl ⊢ decfloatP10sRodata pl := by
  have hp10 : p10s_4036Atom.relocs = [] ∧ p10s_4036Atom.bytes = decfloatP10sBytes := by decide +kernel
  unfold decfloatP10sCodeCtx decfloatP10sRodata
  rw [← hp10.2]
  exact roDataAtomLoaded_noRelocs hp10.1 rfl

theorem ptsTo_focus_p10s (base : BitVec 64) (idx : Nat) (hidx : idx < 8) :
    ptsTo base .discarded decfloatP10sBytes ⊢
      ptsTo (base + BitVec.ofNat 64 (4 * idx)) .discarded (leBytes32 (decfloatP10s idx)) := by
  have hOrig : decfloatP10sBytes =
      decfloatP10sBytes.take (4 * idx) ++
      (leBytes32 (decfloatP10s idx) ++ decfloatP10sBytes.drop (4 * idx + 4)) := by
    have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hLenTake : (decfloatP10sBytes.take (4 * idx)).length = 4 * idx := by
    have : decfloatP10sBytes.length = 32 := by decide
    rw [List.length_take]; omega
  have hLenMid : (leBytes32 (decfloatP10s idx)).length = 4 := by simp [leBytes32]
  have h1 : ptsTo base .discarded decfloatP10sBytes =
      ptsTo base .discarded (decfloatP10sBytes.take (4 * idx)) ∗
      ptsTo (base + BitVec.ofNat 64 (4 * idx)) .discarded (leBytes32 (decfloatP10s idx)) ∗
      ptsTo (base + BitVec.ofNat 64 (4 * idx + 4)) .discarded (decfloatP10sBytes.drop (4 * idx + 4)) := by
    have hLenDrop : (decfloatP10sBytes.drop (4 * idx + 4)).length ≤ 32 := by
      have : decfloatP10sBytes.length = 32 := by decide
      rw [List.length_drop]; omega
    conv => lhs; rw [hOrig]
    rw [ptsTo_append (by rw [hLenTake, List.length_append, hLenMid]; omega), hLenTake,
        ptsTo_append (by rw [hLenMid]; omega), hLenMid,
        show base + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 4 = base + BitVec.ofNat 64 (4 * idx + 4) by bv_omega]
  rw [h1]
  exact Entails.trans (by sep_perm) (sepConj_elim_left _ _)

theorem add_k_and_7ff_w_nat (a k : Nat) (ha : a < 2048) (hk : k ≤ 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 a + BitVec.ofNat 32 k) &&& 0x7ff000007ff#64) =
    BitVec.ofNat 32 ((a + k) % 2048) := by
  have hEq : BitVec.ofNat 32 k = BitVec.truncate 32 (BitVec.ofNat 64 k) := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hEq]
  exact add_k_and_7ff_w_eq a k ha hk

theorem trunc32_mov_w (x : BitVec 64) :
    BitVec.truncate 32
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 x)))) =
    BitVec.truncate 32 x := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]

theorem sxtw_raw_eq (x : BitVec 64) (n : Nat) (hn : n < 2 ^ 31)
    (h : BitVec.truncate 32 x = BitVec.ofNat 32 n) :
    (x &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if x.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = BitVec.ofNat 64 n := by
  have hlo : x.toNat % 2 ^ 32 = n := by
    have := congrArg BitVec.toNat h
    simpa [BitVec.truncate, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)] using this
  have hbit : x.getLsbD 31 = false := by
    have hget : (BitVec.truncate 32 x).getLsbD 31 = (BitVec.ofNat 32 n).getLsbD 31 := congrArg (fun v => v.getLsbD 31) h
    rw [BitVec.truncate, BitVec.getLsbD_setWidth] at hget
    simp only [show (31 : Nat) < 32 by decide, decide_true, Bool.true_and] at hget
    rw [hget, BitVec.getLsbD_ofNat]
    simp only [show (31 : Nat) < 32 by decide, decide_true, Bool.true_and]
    exact Nat.testBit_lt_two_pow hn
  rw [hbit]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_and, BitVec.or_zero]
  have hmask : BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) = 0xffffffff#64 := by decide
  rw [hmask]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, hlo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem sxtw_raw_lsl2 (x : BitVec 64) (n : Nat) (hn : n < 2048)
    (h : BitVec.truncate 32 x = BitVec.ofNat 32 n) :
    (x &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if x.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) <<< 2 = BitVec.ofNat 64 (4 * n) := by
  rw [sxtw_raw_eq x n (by omega) h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem sub1_and_7ff_w (n : Nat) (hn : n < 2048) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 n - 1#32) &&& 0x7ff000007ff#64) =
    BitVec.ofNat 32 ((n + 2047) % 2048) := by
  apply BitVec.eq_of_toNat_eq
  have hmod : (BitVec.ofNat 32 n - 1#32).toNat = if n = 0 then 2 ^ 32 - 1 else n - 1 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; split <;> omega
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_and, hmod]
  split
  · subst_vars; decide
  · have hlt64 : n - 1 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt64]
    have h3 : (0x7ff000007ff#64 : BitVec 64).toNat = 0x7ff * 2 ^ 32 + 2047 := by decide
    rw [h3]
    have hmask : (n - 1) &&& (0x7ff * 2 ^ 32 + 2047) = (n - 1) &&& 2047 := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and]
      by_cases hi : i < 11
      · have h1 : (0x7ff * 2 ^ 32 + 2047).testBit i = true := by
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have h2 : (2047 : Nat).testBit i = true := by
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [h1, h2]
      · have h0 : (n - 1).testBit i = false := Nat.testBit_lt_two_pow (by
          have : 2 ^ 11 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          have : 2 ^ 11 = 2048 := by decide
          omega)
        rw [h0]; simp
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod (n - 1) 11]
    have hpow : 2 ^ 11 = 2048 := by decide
    rw [hpow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem sub1_and_7ff_64 (n : Nat) (hn : n < 2048) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 n - 1#32) &&& 0x7ff#64 =
    BitVec.ofNat 64 ((n + 2047) % 2048) := by
  apply BitVec.eq_of_toNat_eq
  have hmod : (BitVec.ofNat 32 n - 1#32).toNat = if n = 0 then 2 ^ 32 - 1 else n - 1 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; split <;> omega
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_and, hmod]
  have h3 : (0x7ff#64 : BitVec 64).toNat = 2047 := by decide
  rw [h3]
  split
  · subst_vars; decide
  · rw [Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64)]
    have hand : (n - 1) &&& 2047 = (n - 1) % 2048 := by
      have := Nat.and_two_pow_sub_one_eq_mod (n - 1) 11
      have hpow : 2 ^ 11 = 2048 := by decide
      rwa [hpow] at this
    rw [hand, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem sub1_and_7ff_64_t (n : Nat) (hn : n < 2048) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 n - BitVec.truncate 32 1#64) &&& 0x7ff#64 =
    BitVec.ofNat 64 ((n + 2047) % 2048) :=
  sub1_and_7ff_64 n hn

theorem sub1_and_7ff_w_t (n : Nat) (hn : n < 2048) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 n - BitVec.truncate 32 1#64) &&& 0x7ff000007ff#64) =
    BitVec.ofNat 32 ((n + 2047) % 2048) :=
  sub1_and_7ff_w n hn

theorem ringSet_self_eq (arr : List (BitVec 32)) (hlen : arr.length = 2048) (i : Nat) :
    ringSet arr i (ringGet arr i) = arr := by
  unfold ringSet ringGet
  have hlt : i % 2048 < arr.length := by omega
  simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some, List.set_getElem_self]

theorem trunc32_zext64 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]

theorem trunc32_mov_w32 (x : BitVec 32) :
    BitVec.truncate 32
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 x))) = x := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]

theorem ofNat64_lsl2 (n : Nat) :
    BitVec.ofNat 64 n <<< 2 = BitVec.ofNat 64 (4 * n) := by bv_omega

theorem ofNat32_add_one (n : Nat) :
    BitVec.ofNat 32 (n + 1) = BitVec.ofNat 32 n + 1#32 := by bv_omega

theorem ofNat32_add_one_t (n : Nat) :
    BitVec.ofNat 32 n + BitVec.truncate 32 1#64 = BitVec.ofNat 32 (n + 1) := by bv_omega

theorem calleeSavedSimd_of_eq {rb0 rb1 rb2 : MachineRegs}
    (h : CalleeSavedSimd rb0 rb1)
    (h8 : rb1.simd.v8 = rb2.simd.v8 := by rfl) (h9 : rb1.simd.v9 = rb2.simd.v9 := by rfl)
    (h10 : rb1.simd.v10 = rb2.simd.v10 := by rfl) (h11 : rb1.simd.v11 = rb2.simd.v11 := by rfl)
    (h12 : rb1.simd.v12 = rb2.simd.v12 := by rfl) (h13 : rb1.simd.v13 = rb2.simd.v13 := by rfl)
    (h14 : rb1.simd.v14 = rb2.simd.v14 := by rfl) (h15 : rb1.simd.v15 = rb2.simd.v15 := by rfl) :
    CalleeSavedSimd rb0 rb2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h8]; exact h.1
  · rw [← h9]; exact h.2.1
  · rw [← h10]; exact h.2.2.1
  · rw [← h11]; exact h.2.2.2.1
  · rw [← h12]; exact h.2.2.2.2.1
  · rw [← h13]; exact h.2.2.2.2.2.1
  · rw [← h14]; exact h.2.2.2.2.2.2.1
  · rw [← h15]; exact h.2.2.2.2.2.2.2

theorem cond_ne_ccmp_eq (x a b : BitVec 32) :
    ConditionHolds CondCode.NE
      (if (x == 0#32) = true then subPState a b else PState.ofBits4 0#4) =
      !(decide (x = 0#32 ∧ a = b)) := by
  by_cases hx : x = 0#32
  · subst hx
    simp only [beq_self_eq_true, ↓reduceIte, true_and, ConditionHolds, subPState, AddWithCarry]
    by_cases hab : a = b
    · subst hab; simp only [decide_true, Bool.not_true, Bool.not_eq_false', beq_iff_eq]; bv_omega
    · simp only [hab, decide_false, Bool.not_false, Bool.not_eq_true']
      rw [beq_eq_false_iff_ne]; bv_omega
  · simp [hx, ConditionHolds, PState.ofBits4]

end

private theorem decfloatAtom_id_eq : (⟨"floatscan", 4⟩ : AtomId) = decfloatAtom.id := rfl

private theorem trunc32_and_zext64 (a b : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 a &&& BitVec.zeroExtend 64 b) = a &&& b := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]

private theorem trunc32_orr_one_w (a : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 a ||| 0x100000001#64) = a ||| 1#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    hi, decide_true, Bool.true_and]
  have hbit : (0x100000001#64 : BitVec 64).getLsbD i = (1#32 : BitVec 32).getLsbD i := by
    cases i with
    | zero => decide
    | succ j =>
      have h1 : (1#32 : BitVec 32).getLsbD (j + 1) = false := by
        rw [BitVec.getLsbD_ofNat]; simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, show j + 1 < 32 by omega, decide_true, Bool.true_and]
        have hlt : 1 < 2 ^ (j + 1) := by
          have : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        rw [Nat.div_eq_of_lt hlt]; rfl
      have h2 : (0x100000001#64 : BitVec 64).getLsbD (j + 1) = false := by
        rw [BitVec.getLsbD_ofNat]; simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, show j + 1 < 64 by omega, decide_true, Bool.true_and]
        have hpow : 2 ^ 32 = 2 ^ (j + 1) * 2 ^ (31 - j) := by rw [← Nat.pow_add]; congr 1; omega
        have hlt : 1 < 2 ^ (j + 1) := by
          have : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hdiv : (4294967297 : Nat) / 2 ^ (j + 1) = 2 ^ (31 - j) := by
          have hpos : 0 < 2 ^ (j + 1) := Nat.pow_pos (by omega)
          have : (4294967297 : Nat) = 1 + 2 ^ (j + 1) * 2 ^ (31 - j) := by
            have : (4294967296 : Nat) = 2 ^ 32 := by decide
            omega
          rw [this, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]
        rw [hdiv]
        have heven : 2 ^ (31 - j) = 2 * 2 ^ (30 - j) := by
          rw [show 31 - j = 1 + (30 - j) by omega, Nat.pow_add, Nat.pow_one]
        rw [heven, Nat.and_comm, Nat.and_one_is_mod, Nat.mul_mod_right]; rfl
      rw [h1, h2]
  rw [hbit]; simp [show i < 64 by omega]

/-- Opaque finish-of-iteration helper so `sym_steps` never reduces `if carryF = 0` to `Bool.rec`. -/
private def dfSrFinish (zC sh : Nat) (e2C : BitVec 32)
    (st : List (BitVec 32) × Nat × BitVec 32 × BitVec 32) :
    List (BitVec 32) × Nat × Nat × BitVec 32 × BitVec 32 :=
  let (arr1, a1, rp1, carryF) := st
  if carryF = 0#32 then (arr1, a1, zC, rp1, e2C + BitVec.ofNat 32 sh)
  else if (zC + 1) % 2048 = a1 then
    let prev := (zC + 2047) % 2048
    (ringSet arr1 prev (ringGet arr1 prev ||| 1#32), a1, zC, rp1, e2C + BitVec.ofNat 32 sh)
  else (ringSet arr1 zC carryF, a1, (zC + 1) % 2048, rp1, e2C + BitVec.ofNat 32 sh)

/-- Opaque postcondition wrapper so `whnf`/`simp` never unfold `decfloatRound` inside shift loops. -/
private def dfRoundPost (ops : F128Ops) (arr : List (BitVec 32)) (a z : Nat)
    (bits emin sign e2 oldErrno : BitVec 32) (tp : BitVec 64) (rb0 : MachineRegs)
    (cap : Nat) (RPost : SepProp) (pc' : BitVec 64) : SepProp :=
  let (rv, eo) := decfloatRound ops arr a z bits emin sign e2
  ⌜pc' = rb0.x30⌝ ∗
  sepExists fun rb' =>
    ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = rv⌝ ∗
    regsOwn rb' ∗ StackBelow rb0.sp cap ∗
    tpidrOwn .discarded tp ∗
    ptsTo (tp - 0xa4#64) .full (leBytes32 (eo.getD oldErrno)) ∗ RPost

/-! ## 2. Shift-Right Proof (`+0524..+0698` -> `decfloat_round_69c_ok`) -/

private structure SrConsts (rb0 : MachineRegs) (emin : BitVec 32) (rb : MachineRegs) : Prop where
  hsp  : rb.sp = rb0.sp - 0x20b0#64
  hx22 : rb.x22 = rb0.sp - 0x2000#64
  hw11 : BitVec.truncate 32 rb.x11 = 10384592#32
  hw12 : BitVec.truncate 32 rb.x12 = 10384593#32
  hw13 : BitVec.truncate 32 rb.x13 = 717069654#32
  hw14 : BitVec.truncate 32 rb.x14 = 717069655#32
  hw15 : BitVec.truncate 32 rb.x15 = 257060991#32
  hw16 : BitVec.truncate 32 rb.x16 = 257060992#32
  hw17 : BitVec.truncate 32 rb.x17 = 658440191#32
  hw18 : BitVec.truncate 32 rb.x18 = 500000000#32
  hw19 : BitVec.truncate 32 rb.x19 = emin
  hw25 : BitVec.truncate 32 rb.x25 = 1953125#32
  hSimd : CalleeSavedSimd rb0 rb

/-- Extracted inner loop `+0640..+0680` + carry finish `+0580..+0598` -> `+059c`, with opaque frame `F`. -/
private theorem decfloat_sr_inner_640_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 : MachineRegs) (emin : BitVec 32) (zC sh : Nat) (mask mul e2C : BitVec 32)
    (arr' : List (BitVec 32)) (a' z' : Nat) (rp' e2' : BitVec 32)
    (F : SepProp) (post : BitVec 64 → SepProp)
    (hArrBd : (rb0.sp - 0x2000#64).toNat + 8192 ≤ 2 ^ 64)
    (hzC : zC < 2048)
    (hSh : (sh = 1 ∧ mask = 1#32 ∧ mul = 500000000#32) ∨
           (sh = 9 ∧ mask = 511#32 ∧ mul = 1953125#32))
    (hCont : ∀ rbN : MachineRegs,
      SrConsts rb0 emin rbN →
      BitVec.truncate 32 rbN.x10 = BitVec.ofNat 32 (a' + 1) →
      BitVec.truncate 32 rbN.x20 = BitVec.ofNat 32 z' →
      BitVec.truncate 32 rbN.x23 = BitVec.ofNat 32 a' →
      BitVec.truncate 32 rbN.x24 = rp' →
      BitVec.truncate 32 rbN.x28 = e2' →
      Reaches onExit (pl.atomAddr decfloatAtom.id + 0x59c#64)
        (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rbN ∗
          ptsToWords32 (rb0.sp - 0x2000#64) arr' ∗ F) post) :
    ∀ (steps : Nat) (arrM : List (BitVec 32)) (aM cur : Nat) (rpM carryM : BitVec 32)
      (rbM : MachineRegs),
      arrM.length = 2048 → aM < 2048 → cur < 2048 →
      steps = (zC + 2048 - cur) % 2048 →
      (steps = 0 → cur = zC) →
      (0 < steps → cur ≠ zC) →
      SrConsts rb0 emin rbM →
      BitVec.truncate 32 rbM.x1 = BitVec.ofNat 32 cur →
      BitVec.truncate 32 rbM.x3 = carryM →
      BitVec.truncate 32 rbM.x7 = BitVec.ofNat 32 sh →
      BitVec.truncate 32 rbM.x8 = mask →
      BitVec.truncate 32 rbM.x9 = mul →
      BitVec.truncate 32 rbM.x10 = BitVec.ofNat 32 (aM + 1) →
      BitVec.truncate 32 rbM.x20 = BitVec.ofNat 32 zC →
      BitVec.truncate 32 rbM.x23 = BitVec.ofNat 32 aM →
      BitVec.truncate 32 rbM.x24 = rpM →
      BitVec.truncate 32 rbM.x28 = e2C + BitVec.ofNat 32 sh →
      dfSrFinish zC sh e2C (decfloatShiftRightInner arrM aM zC sh mask mul steps cur rpM carryM) =
        (arr', a', z', rp', e2') →
      Reaches onExit (pl.atomAddr decfloatAtom.id + 0x640#64)
        (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rbM ∗
          ptsToWords32 (rb0.sp - 0x2000#64) arrM ∗ F) post := by
  have hzMod : zC % 2048 = zC := Nat.mod_eq_of_lt hzC
  have hShMod : (BitVec.ofNat 32 sh).toNat % 32 = sh := by
    rcases hSh with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> rfl
  intro steps
  induction steps with
  | zero =>
    intro arrM aM cur rpM carryM rbM hlenM haM _ _ hcurZ _ hC hw1M hw3M _ _ _ hw10M hw20M hw23M hw24M hw28M hEqOut
    have hcz : cur = zC := hcurZ rfl; subst cur
    have hrbM : rbM = { rbM with sp := rb0.sp - 0x20b0#64, x22 := rb0.sp - 0x2000#64 } := by
      cases rbM; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hC.hx22, hC.hsp⟩
    sep_apply (Entails.of_eq (congrArg regsOwn hrbM))
    sym_steps 3
    rw [hw1M, hw20M]
    sym_steps 1
    sym_branch hC0
    · rw [hw3M] at hC0
      have hcEq0 : carryM = 0#32 := by simpa using hC0
      unfold dfSrFinish decfloatShiftRightInner at hEqOut
      simp only [hcEq0, ↓reduceIte, Prod.mk.injEq] at hEqOut
      rcases hEqOut with ⟨rfl, rfl, rfl, rfl, rfl⟩
      sym_bind_regs rbN
      exact Reaches.mono_pre (by sep_perm)
        (hCont rbN ⟨rfl, rfl, hC.hw11, hC.hw12, hC.hw13, hC.hw14, hC.hw15, hC.hw16, hC.hw17, hC.hw18, hC.hw19, hC.hw25, hC.hSimd⟩
          hw10M hw20M hw23M hw24M hw28M)
    · rw [hw3M] at hC0
      have hcNe0 : carryM ≠ 0#32 := by simpa using hC0
      unfold dfSrFinish decfloatShiftRightInner at hEqOut
      simp only [hcNe0, ↓reduceIte] at hEqOut
      sym_steps 3
      rw [hw20M, hw23M, add_k_and_7ff_w_eq zC 1 hzC (by omega)]
      sym_branch hWrap
      · have hWEq : (zC + 1) % 2048 = aM := by
          have h1 : BitVec.ofNat 32 ((zC + 1) % 2048) = BitVec.ofNat 32 aM := by simpa using hWrap
          have := congrArg BitVec.toNat h1; simp at this; omega
        simp only [hWEq, ↓reduceIte, Prod.mk.injEq] at hEqOut
        rcases hEqOut with ⟨rfl, rfl, rfl, rfl, rfl⟩
        sym_steps 2
        rw [hw20M, sub1_and_7ff_64_t zC hzC]
        sep_apply (ptsTo_focus_u32_ring ((zC + 2047) % 2048) hlenM hArrBd)
        sym_open_inv as ⟨Rp, hRestP⟩
        have hpMod : (zC + 2047) % 2048 % 2048 = (zC + 2047) % 2048 := Nat.mod_eq_of_lt (by omega)
        rw [hpMod] at hRestP ⊢
        have hpSh := ofNat64_lsl2 ((zC + 2047) % 2048)
        rw [← hpSh]
        sym_steps 4
        rw [hpSh, trunc32_orr_one_w]
        sep_apply (hRestP (ringGet arrM ((zC + 2047) % 2048) ||| 1#32))
        sym_bind_regs rbN
        exact Reaches.mono_pre (by sep_perm)
          (hCont rbN ⟨rfl, rfl, hC.hw11, hC.hw12, hC.hw13, hC.hw14, hC.hw15, hC.hw16, hC.hw17, hC.hw18, hC.hw19, hC.hw25, calleeSavedSimd_of_eq hC.hSimd⟩
            hw10M hw20M hw23M hw24M hw28M)
      · have hWNe : (zC + 1) % 2048 ≠ aM := by
          intro heq; rw [heq] at hWrap; exact absurd hWrap (by simp)
        simp only [hWNe, ↓reduceIte, Prod.mk.injEq] at hEqOut
        rcases hEqOut with ⟨rfl, rfl, rfl, rfl, rfl⟩
        sep_apply (ptsTo_focus_u32_ring zC hlenM hArrBd)
        sym_open_inv as ⟨Rz, hRestZ⟩
        rw [hzMod] at hRestZ ⊢
        rw [← sxtw_lsl2_of_lt2048 zC hzC, ← hw20M]
        sym_steps 2
        rw [hw20M, sxtw_lsl2_of_lt2048 zC hzC, hw3M]
        sep_apply (hRestZ carryM)
        sym_bind_regs rbN
        exact Reaches.mono_pre (by sep_perm)
          (hCont rbN ⟨rfl, rfl, hC.hw11, hC.hw12, hC.hw13, hC.hw14, hC.hw15, hC.hw16, hC.hw17, hC.hw18, hC.hw19, hC.hw25, hC.hSimd⟩
            hw10M (by dsimp only [rbN]; exact trunc32_mov_w32 _) hw23M hw24M hw28M)
  | succ s ihS =>
    intro arrM aM cur rpM carryM rbM hlenM haM hcurM hSteps _ hNeZ hC hw1M hw3M hw7M hw8M hw9M hw10M hw20M hw23M hw24M hw28M hEqOut
    have hcurNeZ : cur ≠ zC := hNeZ (by omega)
    have hrbM : rbM = { rbM with sp := rb0.sp - 0x20b0#64, x22 := rb0.sp - 0x2000#64 } := by
      cases rbM; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hC.hx22, hC.hsp⟩
    sep_apply (Entails.of_eq (congrArg regsOwn hrbM))
    sym_steps 3
    rw [hw1M, hw20M]
    sym_branch hCurEqZ
    · exfalso
      have h1 : BitVec.ofNat 32 cur = BitVec.ofNat 32 zC := by simpa using hCurEqZ
      have := congrArg BitVec.toNat h1; simp at this; omega
    · sep_apply (ptsTo_focus_u32_ring cur hlenM hArrBd)
      sym_open_inv as ⟨Rc, hRestC⟩
      have hcurMod : cur % 2048 = cur := Nat.mod_eq_of_lt hcurM
      rw [hcurMod] at hRestC ⊢
      rw [← sxtw_raw_lsl2 rbM.x1 cur hcurM hw1M]
      sym_steps 5
      rw [sxtw_raw_lsl2 rbM.x1 cur hcurM hw1M, hw7M, hw8M, hw3M]
      let curVal := ringGet arrM cur
      let nv := (curVal >>> sh) + carryM
      let carry' := (curVal &&& mask) * mul
      rw [hShMod, trunc32_and_zext64]
      sep_apply (hRestC nv)
      sym_steps! 3
      rw [hw23M, hw9M, hw1M]
      sym_branch hNotAdv
      · rw [cond_ne_ccmp_eq] at hNotAdv
        have hNA : ¬ (ringGet arrM cur >>> sh + carryM = 0#32 ∧ cur = aM) := by
          intro ⟨h0, hca⟩; subst hca; simp [h0] at hNotAdv
        simp only [decfloatShiftRightInner, hNA, ↓reduceIte] at hEqOut
        sym_bind_regs rbM'
        exact Reaches.mono_pre (by sep_perm)
          (ihS (ringSet arrM cur nv) aM ((cur + 1) % 2048) rpM carry' rbM'
            (by rw [ringSet_length]; exact hlenM) haM (by omega) (by omega) (by omega) (by omega)
            ⟨rfl, rfl, hC.hw11, hC.hw12, hC.hw13, hC.hw14, hC.hw15, hC.hw16, hC.hw17, hC.hw18, hC.hw19, hC.hw25, calleeSavedSimd_of_eq hC.hSimd⟩
            (by dsimp only [rbM']; rw [trunc32_zext64, add_k_and_7ff_w_eq cur 1 hcurM (by omega)])
            (by dsimp only [rbM']; rw [trunc32_zext64]; exact BitVec.zero_add _)
            hw7M hw8M hw9M hw10M hw20M hw23M hw24M hw28M hEqOut)
      · rw [cond_ne_ccmp_eq] at hNotAdv
        have hAdv : ringGet arrM cur >>> sh + carryM = 0#32 ∧ cur = aM := by
          have h1 : ringGet arrM cur >>> sh + carryM = 0#32 ∧ BitVec.ofNat 32 cur = BitVec.ofNat 32 aM := by
            simpa using hNotAdv
          refine ⟨h1.1, ?_⟩
          have := congrArg BitVec.toNat h1.2; simp at this; omega
        rw [decfloatShiftRightInner] at hEqOut
        dsimp only at hEqOut
        rw [ite_eq_left_iff.mpr (fun h => absurd hAdv h)] at hEqOut
        sym_steps 4
        sym_bind_regs rbM'
        exact Reaches.mono_pre (by sep_perm)
          (ihS (ringSet arrM cur nv) ((aM + 1) % 2048) ((cur + 1) % 2048) (rpM - 9#32) carry' rbM'
            (by rw [ringSet_length]; exact hlenM) (by omega) (by omega) (by omega) (by omega) (by omega)
            ⟨rfl, rfl, hC.hw11, hC.hw12, hC.hw13, hC.hw14, hC.hw15, hC.hw16, hC.hw17, hC.hw18, hC.hw19, hC.hw25, hC.hSimd⟩
            (by dsimp only [rbM']; rw [trunc32_zext64, add_k_and_7ff_w_eq cur 1 hcurM (by omega)])
            (by dsimp only [rbM']; rw [trunc32_zext64]; exact BitVec.zero_add _)
            hw7M hw8M hw9M
            (by dsimp only [rbM']; rw [trunc32_zext64, hw10M, ofNat32_add_one aM,
              add_k_and_7ff_w_nat aM 1 haM (by omega), ofNat32_add_one_t])
            hw20M
            (by dsimp only [rbM']; rw [trunc32_zext64, hw10M, ofNat32_add_one aM,
              add_k_and_7ff_w_nat aM 1 haM (by omega)])
            (by dsimp only [rbM']; rw [hw24M, trunc32_zext64]; rfl)
            hw28M hEqOut)

/-- Extracted single shift-right iteration `+0620..+063c` -> `decfloat_sr_inner_640_ok` -> `+059c`. -/
private theorem decfloat_sr_once_620_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 : MachineRegs) (emin : BitVec 32)
    (arrC : List (BitVec 32)) (aC zC : Nat) (rpC e2C : BitVec 32) (rb6 : MachineRegs)
    (arr' : List (BitVec 32)) (a' z' : Nat) (rp' e2' : BitVec 32)
    (F : SepProp) (post : BitVec 64 → SepProp)
    (hArrBd : (rb0.sp - 0x2000#64).toNat + 8192 ≤ 2 ^ 64)
    (hInvC : RingInv arrC aC zC rpC)
    (hC : SrConsts rb0 emin rb6)
    (hw10_6 : BitVec.truncate 32 rb6.x10 = BitVec.ofNat 32 (aC + 1))
    (hw20_6 : BitVec.truncate 32 rb6.x20 = BitVec.ofNat 32 zC)
    (hw23_6 : BitVec.truncate 32 rb6.x23 = BitVec.ofNat 32 aC)
    (hw24_6 : BitVec.truncate 32 rb6.x24 = rpC)
    (hw28_6 : BitVec.truncate 32 rb6.x28 = e2C)
    (hOnceRes : decfloatShiftRightOnce arrC aC zC rpC e2C = (arr', a', z', rp', e2'))
    (hCont : ∀ rbN : MachineRegs,
      SrConsts rb0 emin rbN →
      BitVec.truncate 32 rbN.x10 = BitVec.ofNat 32 (a' + 1) →
      BitVec.truncate 32 rbN.x20 = BitVec.ofNat 32 z' →
      BitVec.truncate 32 rbN.x23 = BitVec.ofNat 32 a' →
      BitVec.truncate 32 rbN.x24 = rp' →
      BitVec.truncate 32 rbN.x28 = e2' →
      Reaches onExit (pl.atomAddr decfloatAtom.id + 0x59c#64)
        (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rbN ∗
          ptsToWords32 (rb0.sp - 0x2000#64) arr' ∗ F) post) :
    Reaches onExit (pl.atomAddr decfloatAtom.id + 0x620#64)
      (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rb6 ∗
        ptsToWords32 (rb0.sp - 0x2000#64) arrC ∗ F) post := by
  have haMod : aC % 2048 = aC := Nat.mod_eq_of_lt hInvC.ha
  have hzMod : zC % 2048 = zC := Nat.mod_eq_of_lt hInvC.hz
  have hrb6 : rb6 = { rb6 with sp := rb0.sp - 0x20b0#64, x22 := rb0.sp - 0x2000#64 } := by
    cases rb6; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hC.hx22, hC.hsp⟩
  sep_apply (Entails.of_eq (congrArg regsOwn hrb6))
  have hAt634 : ∀ (rbI0 : MachineRegs) (sh : Nat) (mask mul : BitVec 32),
      (sh = 1 ∧ mask = 1#32 ∧ mul = 500000000#32 ∧ rpC.toInt ≤ 45) ∨
      (sh = 9 ∧ mask = 511#32 ∧ mul = 1953125#32 ∧ ¬ (rpC.toInt ≤ 45)) →
      SrConsts rb0 emin rbI0 →
      BitVec.truncate 32 rbI0.x7 = BitVec.ofNat 32 sh →
      BitVec.truncate 32 rbI0.x8 = mask →
      BitVec.truncate 32 rbI0.x9 = mul →
      BitVec.truncate 32 rbI0.x10 = BitVec.ofNat 32 (aC + 1) →
      BitVec.truncate 32 rbI0.x20 = BitVec.ofNat 32 zC →
      BitVec.truncate 32 rbI0.x23 = BitVec.ofNat 32 aC →
      BitVec.truncate 32 rbI0.x24 = rpC →
      BitVec.truncate 32 rbI0.x28 = e2C →
      Reaches onExit (pl.atomAddr decfloatAtom.id + 0x634#64)
        (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rbI0 ∗
          ptsToWords32 (rb0.sp - 0x2000#64) arrC ∗ F) post := by
    intro rbI0 sh mask mul hSh hCI hw7I hw8I hw9I hw10I hw20I hw23I hw24I hw28I
    have hrbI0 : rbI0 = { rbI0 with sp := rb0.sp - 0x20b0#64, x22 := rb0.sp - 0x2000#64 } := by
      cases rbI0; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hCI.hx22, hCI.hsp⟩
    sep_apply (Entails.of_eq (congrArg regsOwn hrbI0))
    sym_steps 3
    sym_bind_regs rbM0
    have hEqOut0 :
        dfSrFinish zC sh e2C (decfloatShiftRightInner arrC aC zC sh mask mul ((zC + 2048 - aC) % 2048) aC rpC 0#32) =
          (arr', a', z', rp', e2') := by
      rw [← hOnceRes]
      unfold decfloatShiftRightOnce dfSrFinish; simp only [haMod, hzMod]
      rcases hSh with ⟨rfl, rfl, rfl, hle⟩ | ⟨rfl, rfl, rfl, hgt⟩
      · simp [hle]
      · simp [hgt]
    have hSh' : (sh = 1 ∧ mask = 1#32 ∧ mul = 500000000#32) ∨
        (sh = 9 ∧ mask = 511#32 ∧ mul = 1953125#32) := by
      rcases hSh with ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr ⟨h1, h2, h3⟩
    exact Reaches.mono_pre (by sep_perm)
      (decfloat_sr_inner_640_ok onExit pl rb0 emin zC sh mask mul e2C arr' a' z' rp' e2' F post
        hArrBd hInvC.hz hSh' hCont ((zC + 2048 - aC) % 2048) arrC aC aC rpC 0#32 rbM0
        hInvC.hlen hInvC.ha hInvC.ha rfl
        (by intro h0; have := hInvC.ha; have := hInvC.hz; have := hInvC.hne; omega)
        (fun _ => hInvC.hne)
        ⟨rfl, rfl, hCI.hw11, hCI.hw12, hCI.hw13, hCI.hw14, hCI.hw15, hCI.hw16, hCI.hw17, hCI.hw18, hCI.hw19, hCI.hw25, hCI.hSimd⟩
        (by dsimp only [rbM0]; rw [trunc32_mov_w, hw23I]) (by dsimp only [rbM0]; rfl)
        hw7I hw8I hw9I hw10I hw20I hw23I hw24I
        (by dsimp only [rbM0]; rw [trunc32_zext64, hw28I, hw7I]) hEqOut0)
  sym_steps 1
  rw [hw24_6]
  sym_branch hRpLe45
  · have hLe : rpC.toInt ≤ 45 := by
      have := (BitVec.sle_iff_toInt_le (x := rpC) (y := 45#32)).mp hRpLe45
      simpa using this
    sym_steps 4
    sym_bind_regs rbI0
    exact Reaches.mono_pre (by sep_perm)
      (hAt634 rbI0 1 1#32 500000000#32 (Or.inl ⟨rfl, rfl, rfl, hLe⟩)
        ⟨rfl, rfl, hC.hw11, hC.hw12, hC.hw13, hC.hw14, hC.hw15, hC.hw16, hC.hw17, hC.hw18, hC.hw19, hC.hw25, hC.hSimd⟩
        (by dsimp only [rbI0]; rfl) (by dsimp only [rbI0]; rfl) (by dsimp only [rbI0]; rw [trunc32_mov_w, hC.hw18])
        hw10_6 hw20_6 hw23_6 hw24_6 hw28_6)
  · have hGt : ¬ (rpC.toInt ≤ 45) := by
      intro h; apply Bool.false_ne_true
      rw [← hRpLe45, BitVec.sle_iff_toInt_le]; simpa using h
    sym_steps 3
    sym_bind_regs rbI0
    exact Reaches.mono_pre (by sep_perm)
      (hAt634 rbI0 9 511#32 1953125#32 (Or.inr ⟨rfl, rfl, rfl, hGt⟩)
        ⟨rfl, rfl, hC.hw11, hC.hw12, hC.hw13, hC.hw14, hC.hw15, hC.hw16, hC.hw17, hC.hw18, hC.hw19, hC.hw25, hC.hSimd⟩
        (by dsimp only [rbI0]; rfl) (by dsimp only [rbI0]; rfl) (by dsimp only [rbI0]; rw [trunc32_mov_w, hC.hw25])
        hw10_6 hw20_6 hw23_6 hw24_6 hw28_6)

/-- Extracted 4-limb `2^113` comparison ladder `+059c..+061c` -> `+0620` (exceeds) or `+069c` (done). -/
private theorem decfloat_sr_check_59c_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 : MachineRegs) (emin : BitVec 32)
    (arrC : List (BitVec 32)) (aC zC : Nat) (rpC e2C : BitVec 32) (rbL : MachineRegs)
    (F : SepProp) (post : BitVec 64 → SepProp)
    (hArrBd : (rb0.sp - 0x2000#64).toNat + 8192 ≤ 2 ^ 64)
    (hInvC : RingInv arrC aC zC rpC)
    (hC : SrConsts rb0 emin rbL)
    (hw10L : BitVec.truncate 32 rbL.x10 = BitVec.ofNat 32 (aC + 1))
    (hw20L : BitVec.truncate 32 rbL.x20 = BitVec.ofNat 32 zC)
    (hw23L : BitVec.truncate 32 rbL.x23 = BitVec.ofNat 32 aC)
    (hw24L : BitVec.truncate 32 rbL.x24 = rpC)
    (hw28L : BitVec.truncate 32 rbL.x28 = e2C)
    (hCont620 : ∀ rb6 : MachineRegs,
      decfloatExceeds2_113 arrC aC zC rpC = true →
      SrConsts rb0 emin rb6 →
      BitVec.truncate 32 rb6.x10 = BitVec.ofNat 32 (aC + 1) →
      BitVec.truncate 32 rb6.x20 = BitVec.ofNat 32 zC →
      BitVec.truncate 32 rb6.x23 = BitVec.ofNat 32 aC →
      BitVec.truncate 32 rb6.x24 = rpC →
      BitVec.truncate 32 rb6.x28 = e2C →
      Reaches onExit (pl.atomAddr decfloatAtom.id + 0x620#64)
        (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rb6 ∗
          ptsToWords32 (rb0.sp - 0x2000#64) arrC ∗ F) post)
    (hCont69c : ∀ rbR : MachineRegs,
      decfloatExceeds2_113 arrC aC zC rpC = false →
      rpC = 36#32 →
      rbR.sp = rb0.sp - 0x20b0#64 →
      BitVec.truncate 32 rbR.x19 = emin →
      BitVec.truncate 32 rbR.x20 = BitVec.ofNat 32 zC →
      rbR.x22 = rb0.sp - 0x2000#64 →
      BitVec.truncate 32 rbR.x23 = BitVec.ofNat 32 aC →
      BitVec.truncate 32 rbR.x10 = BitVec.ofNat 32 (aC + 1) →
      BitVec.truncate 32 rbR.x28 = e2C →
      CalleeSavedSimd rb0 rbR →
      Reaches onExit (pl.atomAddr decfloatAtom.id + 0x69c#64)
        (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rbR ∗
          ptsToWords32 (rb0.sp - 0x2000#64) arrC ∗ F) post) :
    Reaches onExit (pl.atomAddr decfloatAtom.id + 0x59c#64)
      (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rbL ∗
        ptsToWords32 (rb0.sp - 0x2000#64) arrC ∗ F) post := by
  have haMod : aC % 2048 = aC := Nat.mod_eq_of_lt hInvC.ha
  have hzMod : zC % 2048 = zC := Nat.mod_eq_of_lt hInvC.hz
  have hrbL : rbL = { rbL with sp := rb0.sp - 0x20b0#64, x22 := rb0.sp - 0x2000#64 } := by
    cases rbL; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hC.hx22, hC.hsp⟩
  sep_apply (Entails.of_eq (congrArg regsOwn hrbL))
  have hAt618 : ∀ (rb18 : MachineRegs),
      decfloatExceeds2_113 arrC aC zC rpC = decide (rpC ≠ 36#32) →
      SrConsts rb0 emin rb18 →
      BitVec.truncate 32 rb18.x10 = BitVec.ofNat 32 (aC + 1) →
      BitVec.truncate 32 rb18.x20 = BitVec.ofNat 32 zC →
      BitVec.truncate 32 rb18.x23 = BitVec.ofNat 32 aC →
      BitVec.truncate 32 rb18.x24 = rpC →
      BitVec.truncate 32 rb18.x28 = e2C →
      Reaches onExit (pl.atomAddr decfloatAtom.id + 0x618#64)
        (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rb18 ∗
          ptsToWords32 (rb0.sp - 0x2000#64) arrC ∗ F) post := by
    intro rb18 hExEq hC18 hw10_18 hw20_18 hw23_18 hw24_18 hw28_18
    have hrb18 : rb18 = { rb18 with sp := rb0.sp - 0x20b0#64, x22 := rb0.sp - 0x2000#64 } := by
      cases rb18; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hC18.hx22, hC18.hsp⟩
    sep_apply (Entails.of_eq (congrArg regsOwn hrb18))
    sym_steps 1
    rw [hw24_18]
    sym_branch hRp36Eq
    · have hrpEq : rpC = 36#32 := by simpa using hRp36Eq
      have hExF : decfloatExceeds2_113 arrC aC zC rpC = false := by rw [hExEq, hrpEq]; rfl
      sym_bind_regs rbR
      exact Reaches.mono_pre (by sep_perm)
        (hCont69c rbR hExF hrpEq rfl hC18.hw19 hw20_18 rfl hw23_18 hw10_18 hw28_18 hC18.hSimd)
    · have hrpNe : rpC ≠ 36#32 := by simpa using hRp36Eq
      have hExT : decfloatExceeds2_113 arrC aC zC rpC = true := by rw [hExEq]; exact decide_eq_true hrpNe
      sym_bind_regs rb6
      exact Reaches.mono_pre (by sep_perm)
        (hCont620 rb6 hExT ⟨rfl, rfl, hC18.hw11, hC18.hw12, hC18.hw13, hC18.hw14, hC18.hw15, hC18.hw16, hC18.hw17, hC18.hw18, hC18.hw19, hC18.hw25, hC18.hSimd⟩
          hw10_18 hw20_18 hw23_18 hw24_18 hw28_18)
  sym_steps 1
  rw [hw23L, hw20L]
  sym_branch hAEqZ
  · exfalso
    have h1 : BitVec.ofNat 32 aC = BitVec.ofNat 32 zC := by simpa using hAEqZ
    have := congrArg BitVec.toNat h1; simp at this; have := hInvC.ha; have := hInvC.hz; exact hInvC.hne (by omega)
  · sep_apply (ptsTo_focus_u32_ring aC hInvC.hlen hArrBd)
    sym_open_inv as ⟨R0, hRest0⟩
    rw [haMod] at hRest0 ⊢
    rw [← sxtw_lsl2_of_lt2048 aC hInvC.ha, ← hw23L]
    sym_steps 1
    rw [hw23L, sxtw_lsl2_of_lt2048 aC hInvC.ha]
    sep_apply (hRest0 (ringGet arrC aC))
    rw [ringSet_self_eq arrC hInvC.hlen aC]
    sym_steps 1
    rw [hC.hw11]
    sym_branch hW0Le
    · have h0Le : (ringGet arrC aC).toNat ≤ 10384592 := by simpa [BitVec.le_def] using hW0Le
      have hExEq : decfloatExceeds2_113 arrC aC zC rpC = decide (rpC ≠ 36#32) := by
        unfold decfloatExceeds2_113; simp [haMod, hzMod, hInvC.hne, h0Le]
      sym_bind_regs rb18
      exact Reaches.mono_pre (by sep_perm)
        (hAt618 rb18 hExEq ⟨rfl, rfl, hC.hw11, hC.hw12, hC.hw13, hC.hw14, hC.hw15, hC.hw16, hC.hw17, hC.hw18, hC.hw19, hC.hw25, hC.hSimd⟩
          hw10L hw20L hw23L hw24L hw28L)
    · have h0Gt : ¬ ((ringGet arrC aC).toNat ≤ 10384592) := by simpa [BitVec.le_def] using hW0Le
      sym_steps 1
      rw [hC.hw12]
      sym_branch hW0Ne
      · have h0Ne : (ringGet arrC aC).toNat ≠ 10384593 := by
          intro h; have hbv : ringGet arrC aC = 10384593#32 := BitVec.eq_of_toNat_eq (by rw [h]; rfl)
          simp [hbv] at hW0Ne
        have hExT : decfloatExceeds2_113 arrC aC zC rpC = true := by
          unfold decfloatExceeds2_113; simp [haMod, hzMod, hInvC.hne, h0Gt, h0Ne]
        sym_bind_regs rb6
        exact Reaches.mono_pre (by sep_perm)
          (hCont620 rb6 hExT ⟨rfl, rfl, hC.hw11, hC.hw12, hC.hw13, hC.hw14, hC.hw15, hC.hw16, hC.hw17, hC.hw18, hC.hw19, hC.hw25, hC.hSimd⟩
            hw10L hw20L hw23L hw24L hw28L)
      · have h0Eq : (ringGet arrC aC).toNat = 10384593 := by
          have h1 : ringGet arrC aC = 10384593#32 := by simpa using hW0Ne
          rw [h1]; rfl
        sym_steps 2
        rw [hw10L, hw20L, ofNat32_add_one aC, add_k_and_7ff_w_nat aC 1 hInvC.ha (by omega)]
        sym_branch hI1Eq
        · have h1Eq : (aC + 1) % 2048 = zC := by
            have h1 : BitVec.ofNat 32 zC = BitVec.ofNat 32 ((aC + 1) % 2048) := by simpa using hI1Eq
            have := congrArg BitVec.toNat h1; simp at this; omega
          have hExEq : decfloatExceeds2_113 arrC aC zC rpC = decide (rpC ≠ 36#32) := by
            unfold decfloatExceeds2_113; simp [haMod, hzMod, hInvC.hne, h0Eq, h1Eq]
          sym_bind_regs rb18
          exact Reaches.mono_pre (by sep_perm)
            (hAt618 rb18 hExEq ⟨rfl, rfl, hC.hw11, hC.hw12, hC.hw13, hC.hw14, hC.hw15, hC.hw16, hC.hw17, hC.hw18, hC.hw19, hC.hw25, hC.hSimd⟩
              hw10L hw20L hw23L hw24L hw28L)
        · have h1Ne : (aC + 1) % 2048 ≠ zC := by
            intro h; rw [h] at hI1Eq; exact absurd hI1Eq (by simp)
          sep_apply (ptsTo_focus_u32_ring ((aC + 1) % 2048) hInvC.hlen hArrBd)
          sym_open_inv as ⟨R1, hRest1⟩
          have h1Mod : (aC + 1) % 2048 % 2048 = (aC + 1) % 2048 := Nat.mod_eq_of_lt (by omega)
          rw [h1Mod] at hRest1 ⊢
          rw [← sxtw_lsl2_of_lt2048 _ (by omega)]
          sym_steps 1
          rw [sxtw_lsl2_of_lt2048 _ (by omega)]
          sep_apply (hRest1 (ringGet arrC ((aC + 1) % 2048)))
          rw [ringSet_self_eq arrC hInvC.hlen ((aC + 1) % 2048)]
          sym_steps 1
          rw [hC.hw13]
          sym_branch hW1Le
          · have h1Le : (ringGet arrC ((aC + 1) % 2048)).toNat ≤ 717069654 := by simpa [BitVec.le_def] using hW1Le
            have hExEq : decfloatExceeds2_113 arrC aC zC rpC = decide (rpC ≠ 36#32) := by
              unfold decfloatExceeds2_113; simp [haMod, hzMod, hInvC.hne, h0Eq, h1Ne, h1Le]
            sym_bind_regs rb18
            exact Reaches.mono_pre (by sep_perm)
              (hAt618 rb18 hExEq ⟨rfl, rfl, hC.hw11, hC.hw12, hC.hw13, hC.hw14, hC.hw15, hC.hw16, hC.hw17, hC.hw18, hC.hw19, hC.hw25, hC.hSimd⟩
                hw10L hw20L hw23L hw24L hw28L)
          · have h1Gt : ¬ ((ringGet arrC ((aC + 1) % 2048)).toNat ≤ 717069654) := by simpa [BitVec.le_def] using hW1Le
            sym_steps 1
            rw [hC.hw14]
            sym_branch hW1Ne
            · have h1NeV : (ringGet arrC ((aC + 1) % 2048)).toNat ≠ 717069655 := by
                intro h; have hbv : ringGet arrC ((aC + 1) % 2048) = 717069655#32 := BitVec.eq_of_toNat_eq (by rw [h]; rfl)
                simp [hbv] at hW1Ne
              have hExT : decfloatExceeds2_113 arrC aC zC rpC = true := by
                unfold decfloatExceeds2_113; simp [haMod, hzMod, hInvC.hne, h0Eq, h1Ne, h1Gt, h1NeV]
              sym_bind_regs rb6
              exact Reaches.mono_pre (by sep_perm)
                (hCont620 rb6 hExT ⟨rfl, rfl, hC.hw11, hC.hw12, hC.hw13, hC.hw14, hC.hw15, hC.hw16, hC.hw17, hC.hw18, hC.hw19, hC.hw25, hC.hSimd⟩
                  hw10L hw20L hw23L hw24L hw28L)
            · have h1EqV : (ringGet arrC ((aC + 1) % 2048)).toNat = 717069655 := by
                have h1 : ringGet arrC ((aC + 1) % 2048) = 717069655#32 := by simpa using hW1Ne
                rw [h1]; rfl
              sym_steps 3
              rw [hw23L, hw20L, add_k_and_7ff_w_eq aC 2 hInvC.ha (by omega)]
              sym_branch hI2Eq
              · have h2Eq : (aC + 2) % 2048 = zC := by
                  have h1 : BitVec.ofNat 32 zC = BitVec.ofNat 32 ((aC + 2) % 2048) := by simpa using hI2Eq
                  have := congrArg BitVec.toNat h1; simp at this; omega
                have hExEq : decfloatExceeds2_113 arrC aC zC rpC = decide (rpC ≠ 36#32) := by
                  unfold decfloatExceeds2_113; simp [haMod, hzMod, hInvC.hne, h0Eq, h1Ne, h1EqV, h2Eq]
                sym_bind_regs rb18
                exact Reaches.mono_pre (by sep_perm)
                  (hAt618 rb18 hExEq ⟨rfl, rfl, hC.hw11, hC.hw12, hC.hw13, hC.hw14, hC.hw15, hC.hw16, hC.hw17, hC.hw18, hC.hw19, hC.hw25, hC.hSimd⟩
                    hw10L hw20L hw23L hw24L hw28L)
              · have h2Ne : (aC + 2) % 2048 ≠ zC := by
                  intro h; rw [h] at hI2Eq; exact absurd hI2Eq (by simp)
                sep_apply (ptsTo_focus_u32_ring ((aC + 2) % 2048) hInvC.hlen hArrBd)
                sym_open_inv as ⟨R2, hRest2⟩
                have h2Mod : (aC + 2) % 2048 % 2048 = (aC + 2) % 2048 := Nat.mod_eq_of_lt (by omega)
                rw [h2Mod] at hRest2 ⊢
                rw [← sxtw_lsl2_of_lt2048 _ (by omega)]
                sym_steps 1
                rw [sxtw_lsl2_of_lt2048 _ (by omega)]
                sep_apply (hRest2 (ringGet arrC ((aC + 2) % 2048)))
                rw [ringSet_self_eq arrC hInvC.hlen ((aC + 2) % 2048)]
                sym_steps 1
                rw [hC.hw15]
                sym_branch hW2Le
                · have h2Le : (ringGet arrC ((aC + 2) % 2048)).toNat ≤ 257060991 := by simpa [BitVec.le_def] using hW2Le
                  have hExEq : decfloatExceeds2_113 arrC aC zC rpC = decide (rpC ≠ 36#32) := by
                    unfold decfloatExceeds2_113; simp [haMod, hzMod, hInvC.hne, h0Eq, h1Ne, h1EqV, h2Ne, h2Le]
                  sym_bind_regs rb18
                  exact Reaches.mono_pre (by sep_perm)
                    (hAt618 rb18 hExEq ⟨rfl, rfl, hC.hw11, hC.hw12, hC.hw13, hC.hw14, hC.hw15, hC.hw16, hC.hw17, hC.hw18, hC.hw19, hC.hw25, hC.hSimd⟩
                      hw10L hw20L hw23L hw24L hw28L)
                · have h2Gt : ¬ ((ringGet arrC ((aC + 2) % 2048)).toNat ≤ 257060991) := by simpa [BitVec.le_def] using hW2Le
                  sym_steps 1
                  rw [hC.hw16]
                  sym_branch hW2Ne
                  · have h2NeV : (ringGet arrC ((aC + 2) % 2048)).toNat ≠ 257060992 := by
                      intro h; have hbv : ringGet arrC ((aC + 2) % 2048) = 257060992#32 := BitVec.eq_of_toNat_eq (by rw [h]; rfl)
                      simp [hbv] at hW2Ne
                    have hExT : decfloatExceeds2_113 arrC aC zC rpC = true := by
                      unfold decfloatExceeds2_113; simp [haMod, hzMod, hInvC.hne, h0Eq, h1Ne, h1EqV, h2Ne, h2Gt, h2NeV]
                    sym_bind_regs rb6
                    exact Reaches.mono_pre (by sep_perm)
                      (hCont620 rb6 hExT ⟨rfl, rfl, hC.hw11, hC.hw12, hC.hw13, hC.hw14, hC.hw15, hC.hw16, hC.hw17, hC.hw18, hC.hw19, hC.hw25, hC.hSimd⟩
                        hw10L hw20L hw23L hw24L hw28L)
                  · have h2EqV : (ringGet arrC ((aC + 2) % 2048)).toNat = 257060992 := by
                      have h1 : ringGet arrC ((aC + 2) % 2048) = 257060992#32 := by simpa using hW2Ne
                      rw [h1]; rfl
                    sym_steps 3
                    rw [hw23L, hw20L, add_k_and_7ff_w_eq aC 3 hInvC.ha (by omega)]
                    sym_branch hI3Eq
                    · have h3Eq : (aC + 3) % 2048 = zC := by
                        have h1 : BitVec.ofNat 32 zC = BitVec.ofNat 32 ((aC + 3) % 2048) := by simpa using hI3Eq
                        have := congrArg BitVec.toNat h1; simp at this; omega
                      have hExEq : decfloatExceeds2_113 arrC aC zC rpC = decide (rpC ≠ 36#32) := by
                        unfold decfloatExceeds2_113; simp [haMod, hzMod, hInvC.hne, h0Eq, h1Ne, h1EqV, h2Ne, h2EqV, h3Eq]
                      sym_bind_regs rb18
                      exact Reaches.mono_pre (by sep_perm)
                        (hAt618 rb18 hExEq ⟨rfl, rfl, hC.hw11, hC.hw12, hC.hw13, hC.hw14, hC.hw15, hC.hw16, hC.hw17, hC.hw18, hC.hw19, hC.hw25, hC.hSimd⟩
                          hw10L hw20L hw23L hw24L hw28L)
                    · have h3Ne : (aC + 3) % 2048 ≠ zC := by
                        intro h; rw [h] at hI3Eq; exact absurd hI3Eq (by simp)
                      sep_apply (ptsTo_focus_u32_ring ((aC + 3) % 2048) hInvC.hlen hArrBd)
                      sym_open_inv as ⟨R3, hRest3⟩
                      have h3Mod : (aC + 3) % 2048 % 2048 = (aC + 3) % 2048 := Nat.mod_eq_of_lt (by omega)
                      rw [h3Mod] at hRest3 ⊢
                      rw [← sxtw_lsl2_of_lt2048 _ (by omega)]
                      sym_steps 1
                      rw [sxtw_lsl2_of_lt2048 _ (by omega)]
                      sep_apply (hRest3 (ringGet arrC ((aC + 3) % 2048)))
                      rw [ringSet_self_eq arrC hInvC.hlen ((aC + 3) % 2048)]
                      sym_steps 1
                      rw [hC.hw17]
                      sym_branch hW3Hi
                      · have h3Gt : (ringGet arrC ((aC + 3) % 2048)).toNat > 658440191 := by simpa [BitVec.lt_def] using hW3Hi
                        have hExT : decfloatExceeds2_113 arrC aC zC rpC = true := by
                          unfold decfloatExceeds2_113; simp [haMod, hzMod, hInvC.hne, h0Eq, h1Ne, h1EqV, h2Ne, h2EqV, h3Ne, h3Gt]
                        sym_bind_regs rb6
                        exact Reaches.mono_pre (by sep_perm)
                          (hCont620 rb6 hExT ⟨rfl, rfl, hC.hw11, hC.hw12, hC.hw13, hC.hw14, hC.hw15, hC.hw16, hC.hw17, hC.hw18, hC.hw19, hC.hw25, hC.hSimd⟩
                            hw10L hw20L hw23L hw24L hw28L)
                      · have h3Le : ¬ ((ringGet arrC ((aC + 3) % 2048)).toNat > 658440191) := by simpa [BitVec.lt_def] using hW3Hi
                        have hExEq : decfloatExceeds2_113 arrC aC zC rpC = decide (rpC ≠ 36#32) := by
                          unfold decfloatExceeds2_113; simp [haMod, hzMod, hInvC.hne, h0Eq, h1Ne, h1EqV, h2Ne, h2EqV, h3Ne, h3Le]
                        sym_bind_regs rb18
                        exact Reaches.mono_pre (by sep_perm)
                          (hAt618 rb18 hExEq ⟨rfl, rfl, hC.hw11, hC.hw12, hC.hw13, hC.hw14, hC.hw15, hC.hw16, hC.hw17, hC.hw18, hC.hw19, hC.hw25, hC.hSimd⟩
                            hw10L hw20L hw23L hw24L hw28L)

/-- Outer shift-right loop induction at `+059c` with opaque frame `F`. -/
private theorem decfloat_sr_loop_59c_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 : MachineRegs) (emin : BitVec 32)
    (F : SepProp) (postOf : List (BitVec 32) → Nat → Nat → BitVec 32 → BitVec 64 → SepProp)
    (hArrBd : (rb0.sp - 0x2000#64).toNat + 8192 ≤ 2 ^ 64)
    (hExit : ∀ (arrC : List (BitVec 32)) (aC zC : Nat) (e2C : BitVec 32) (rbR : MachineRegs),
      RingInv arrC aC zC 36#32 →
      rbR.sp = rb0.sp - 0x20b0#64 →
      BitVec.truncate 32 rbR.x19 = emin →
      BitVec.truncate 32 rbR.x20 = BitVec.ofNat 32 zC →
      rbR.x22 = rb0.sp - 0x2000#64 →
      BitVec.truncate 32 rbR.x23 = BitVec.ofNat 32 aC →
      BitVec.truncate 32 rbR.x10 = BitVec.ofNat 32 (aC + 1) →
      BitVec.truncate 32 rbR.x28 = e2C →
      CalleeSavedSimd rb0 rbR →
      Reaches onExit (pl.atomAddr decfloatAtom.id + 0x69c#64)
        (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rbR ∗
          ptsToWords32 (rb0.sp - 0x2000#64) arrC ∗ F) (postOf arrC aC zC e2C)) :
    ∀ (fuel : Nat) (arrC : List (BitVec 32)) (aC zC : Nat) (rpC e2C : BitVec 32) (rbL : MachineRegs),
      RingInv arrC aC zC rpC → 36 ≤ rpC.toInt → rpC.toInt ≤ 8509 →
      shiftRightMeasure arrC aC rpC ≤ fuel →
      SrConsts rb0 emin rbL →
      BitVec.truncate 32 rbL.x10 = BitVec.ofNat 32 (aC + 1) →
      BitVec.truncate 32 rbL.x20 = BitVec.ofNat 32 zC →
      BitVec.truncate 32 rbL.x23 = BitVec.ofNat 32 aC →
      BitVec.truncate 32 rbL.x24 = rpC →
      BitVec.truncate 32 rbL.x28 = e2C →
      let (arrR, aR, zR, _, e2R) := decfloatShiftRightFuel arrC aC zC rpC e2C fuel
      Reaches onExit (pl.atomAddr decfloatAtom.id + 0x59c#64)
        (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rbL ∗
          ptsToWords32 (rb0.sp - 0x2000#64) arrC ∗ F) (postOf arrR aR zR e2R) := by
  intro fuel
  induction fuel with
  | zero =>
    intro arrC aC _ rpC _ _ _ _ _ hMeas
    unfold shiftRightMeasure at hMeas; omega
  | succ fuel ih =>
    intro arrC aC zC rpC e2C rbL hInvC hRp36C hRpHiC hMeas hC hw10L hw20L hw23L hw24L hw28L
    rcases hFuelRes : decfloatShiftRightFuel arrC aC zC rpC e2C (fuel + 1) with ⟨arrR, aR, zR, rpR, e2R⟩
    exact decfloat_sr_check_59c_ok onExit pl rb0 emin arrC aC zC rpC e2C rbL F (postOf arrR aR zR e2R)
      hArrBd hInvC hC hw10L hw20L hw23L hw24L hw28L
      (fun rb6 hExT hC6 hw10_6 hw20_6 hw23_6 hw24_6 hw28_6 => by
        have hStep := decfloatShiftRightOnce_inv (e2 := e2C) hInvC hRp36C hRpHiC hExT
        rcases hOnceRes : decfloatShiftRightOnce arrC aC zC rpC e2C with ⟨arr', a', z', rp', e2'⟩
        rw [hOnceRes] at hStep
        have hFuelStep : decfloatShiftRightFuel arr' a' z' rp' e2' fuel = (arrR, aR, zR, rpR, e2R) := by
          have h := hFuelRes
          rw [decfloatShiftRightFuel, hExT] at h
          simp only [↓reduceIte, hOnceRes] at h
          exact h
        exact decfloat_sr_once_620_ok onExit pl rb0 emin arrC aC zC rpC e2C rb6 arr' a' z' rp' e2' F _
          hArrBd hInvC hC6 hw10_6 hw20_6 hw23_6 hw24_6 hw28_6 hOnceRes fun rbN hCN hw10N hw20N hw23N hw24N hw28N => by
            have hRec := ih arr' a' z' rp' e2' rbN hStep.1 hStep.2.1 hStep.2.2.1 (by have := hStep.2.2.2; omega)
              hCN hw10N hw20N hw23N hw24N hw28N
            rw [hFuelStep] at hRec
            exact hRec)
      (fun rbR hExF hrpEq hspR hw19R hw20R hx22R hw23R hw10R hw28R hSimdR => by
        rw [decfloatShiftRightFuel, hExF] at hFuelRes
        simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hFuelRes
        rcases hFuelRes with ⟨rfl, rfl, rfl, rfl, rfl⟩
        exact hExit arrC aC zC e2C rbR (hrpEq ▸ hInvC) hspR hw19R hw20R hx22R hw23R hw10R hw28R hSimdR)

/-- Verifies `+0524..+0698` of `decfloatAtom`, executing `decfloatShiftRightFuel ... 60000`
    and chaining into `decfloat_round_69c_ok`. -/
public theorem decfloat_shift_right_524_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk shStk : Nat}
    (hPl : DecfloatPlacement pl) (C : DecfloatCallees onExit pl ops addStk subStk mulStk divStk fmodStk)
    (tp : BitVec 64) (arr : List (BitVec 32)) (a z : Nat)
    (bits emin sign rp e2 oldErrno : BitVec 32)
    (rb0 rbE : MachineRegs) (cap : Nat) (RPost : SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0x20b0 ≤ rb0.sp.toNat)
    (hCap : decfloatStackNeed addStk subStk mulStk divStk fmodStk shStk ≤ cap)
    (hInv : RingInv arr a z rp) (hRp36 : 36 ≤ rp.toInt) (hRpHi : rp.toInt ≤ 8509)
    (hspE : rbE.sp = rb0.sp - 0x20b0#64)
    (hw19E : BitVec.truncate 32 rbE.x19 = emin)
    (hw20E : BitVec.truncate 32 rbE.x20 = BitVec.ofNat 32 z)
    (hx22E : rbE.x22 = rb0.sp - 0x2000#64)
    (hw23E : BitVec.truncate 32 rbE.x23 = BitVec.ofNat 32 a)
    (hw24E : BitVec.truncate 32 rbE.x24 = rp)
    (hw28E : BitVec.truncate 32 rbE.x28 = e2)
    (hSimd : CalleeSavedSimd rb0 rbE) :
    let (arrR, aR, zR, _, e2R) := decfloatShiftRightFuel arr a z rp e2 60000
    let (rv, eo) := decfloatRound ops arrR aR zR bits emin sign e2R
    Reaches onExit (decfloatAddr pl + 0x524#64)
      (decfloatShiftCode pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx ∗
        regsOwn rbE ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
        DecfloatSavedRegs rb0.sp rb0 ∗
        ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
        ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
        ptsTo (rb0.sp - 0x2030#64) .full (leBytes128 (f128OfInt32 sign)) ∗
        ptsToUninit (rb0.sp - 0x2020#64) 16 ∗
        ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
        ptsToWords32 (rb0.sp - 0x2000#64) arr ∗
        tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = rv⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 (eo.getD oldErrno)) ∗ RPost := by
  change let (arrR, aR, zR, _, e2R) := decfloatShiftRightFuel arr a z rp e2 60000
    Reaches onExit (decfloatAddr pl + 0x524#64) _
      (dfRoundPost ops arrR aR zR bits emin sign e2R oldErrno tp rb0 cap RPost)
  unfold decfloatShiftCode decfloatAddr
  rw [decfloatAtom_id_eq]
  have hArrBd : (rb0.sp - 0x2000#64).toNat + 8192 ≤ 2 ^ 64 := by bv_omega
  let F : SepProp :=
    decfloatRoundCode pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx ∗
    StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
    DecfloatSavedRegs rb0.sp rb0 ∗
    ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
    ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
    ptsTo (rb0.sp - 0x2030#64) .full (leBytes128 (f128OfInt32 sign)) ∗
    ptsToUninit (rb0.sp - 0x2020#64) 16 ∗
    ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
    tpidrOwn .discarded tp ∗
    ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost
  have hrbE : rbE = { rbE with sp := rb0.sp - 0x20b0#64, x22 := rb0.sp - 0x2000#64 } := by
    cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22E, hspE⟩
  refine Reaches.mono_pre (by dsimp only [F]; rw [hrbE]; sep_perm : _ ⊢
    CodeAtomLoaded decfloatAtom pl ∗ regsOwn { rbE with sp := rb0.sp - 0x20b0#64, x22 := rb0.sp - 0x2000#64 } ∗
    ptsToWords32 (rb0.sp - 0x2000#64) arr ∗ F) ?_
  sym_steps 19
  sym_bind_regs rbL0
  have hMeas0 : shiftRightMeasure arr a rp ≤ 60000 := by
    have := shiftRightMeasure_le_60000 hInv hRpHi; omega
  exact Reaches.mono_pre (by sep_perm)
    (decfloat_sr_loop_59c_ok onExit pl rb0 emin F
      (fun arrR aR zR e2R => dfRoundPost ops arrR aR zR bits emin sign e2R oldErrno tp rb0 cap RPost)
      hArrBd
      (fun arrC aC zC e2C rbR hInvC hspR hw19R hw20R hx22R hw23R hw10R hw28R hSimdR => by
        unfold dfRoundPost
        exact Reaches.mono_pre (Entails.trans (by dsimp only [F]; sep_perm) (sepConj_elim_right (CodeAtomLoaded decfloatAtom pl) _))
          (decfloat_round_69c_ok onExit pl hPl C tp arrC aC zC bits emin sign e2C oldErrno rb0 rbR cap RPost
            hsp0 hsp_le hCap hInvC hspR hw19R hw20R hx22R hw23R hw10R hw28R hSimdR))
      60000 arr a z rp e2 rbL0 hInv hRp36 hRpHi hMeas0
      ⟨rfl, rfl, (by dsimp only [rbL0]; rfl), (by dsimp only [rbL0]; rfl),
        (by dsimp only [rbL0]; rfl), (by dsimp only [rbL0]; rfl),
        (by dsimp only [rbL0]; rfl), (by dsimp only [rbL0]; rfl),
        (by dsimp only [rbL0]; rfl), (by dsimp only [rbL0]; rfl),
        hw19E, (by dsimp only [rbL0]; rfl), hSimd⟩
      (by dsimp only [rbL0]; rw [hw23E, ofNat32_add_one_t, trunc32_zext64])
      hw20E hw23E hw24E hw28E)

end VerifiedLibraries.MuslRust
