/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Intscan.IntscanEnv

import ProofLib.Arm64.Sep.Tactics

/-!
# Digit Accumulation Fast-Path Loops for `__intscan` (`B30..B78`)

Verifies all three two-stage (`u32` then `u64`) digit-accumulation paths of stock Zig 0.17.1 /
musl 1.2.5 `__intscan` against the unified `intscanAccum` + `intscanFinish` pure model:
1. Base-10 path (`B31..B47`)
2. General base path (`B51..B63`, using `umulh` + `mul` + `cmn` overflow detection)
3. Power-of-2 shift path (`B64..B78`, using the 9-byte `.rodata..L.str` shift table)
and the dispatch entry blocks `B30`, `B49`, `B50`, and `B64`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Intscan

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Floatscan
open VerifiedLibraries.Musl.Generated.IntscanIntscanV4

section PureLoopHelpers

private theorem zext64_toNat (x : BitVec 32) : (x.zeroExtend 64).toNat = x.toNat := by
  have := x.isLt; rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

private theorem zext64_ofNat32 (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [zext64_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

private theorem ofNat64_trunc32 (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate, Nat.mod_eq_of_lt hn]

private theorem bv8_zext32_toNat (b : BitVec 8) : (b.zeroExtend 32).toNat = b.toNat := by
  have := b.isLt; rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

private theorem digitVal_zext32_toNat (b : BitVec 8) :
    ((BitVec.ofNat 8 (intscanDigitVal b)).zeroExtend 32).toNat = intscanDigitVal b := by
  have hd : intscanDigitVal b < 256 := by have := intscanDigitVal_le_255 b; omega
  rw [bv8_zext32_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]

private theorem bv8_zext64_toNat (b : BitVec 8) : (b.zeroExtend 64).toNat = b.toNat := by
  have := b.isLt; rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

private theorem digit_sub30_u32_toNat (b : BitVec 8) (hd : intscanDigitVal b < 10) :
    (b.zeroExtend 32 - 0x30#32).toNat = intscanDigitVal b := by
  rw [← intscanDigitVal_eq_sub30_u32 b hd, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]

private theorem digit_sub30_ult9 (b : BitVec 8) :
    BitVec.ult 9#32 (b.zeroExtend 32 - 0x30#32) = !decide (intscanDigitVal b < 10) := by
  revert b; decide

private theorem digit_sub30_ule9 (b : BitVec 8) :
    BitVec.ule (b.zeroExtend 32 - 0x30#32) 9#32 = decide (intscanDigitVal b < 10) := by
  revert b; decide

private theorem mul10_add_u32 (x : BitVec 32) (b : BitVec 8)
    (hx : x.toNat ≤ 0x19999998) (hd : intscanDigitVal b < 10) :
    (((b.zeroExtend 32 - 0x30#32) + x * 10#32).zeroExtend 64) =
      BitVec.ofNat 64 (x.toNat * 10 + intscanDigitVal b) := by
  have hdEq := digit_sub30_u32_toNat b hd
  have h32 : x.toNat * 10 + intscanDigitVal b < 2 ^ 32 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [zext64_toNat, BitVec.toNat_add, BitVec.toNat_mul, hdEq,
      show (10#32 : BitVec 32).toNat = 10 from rfl,
      Nat.mod_eq_of_lt (by omega : x.toNat * 10 < 2 ^ 32),
      Nat.add_comm (intscanDigitVal b) (x.toNat * 10),
      Nat.mod_eq_of_lt h32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem ten_mul_eq_add_lsl (y : BitVec 64) :
    ((y + (y <<< 2)) <<< 1) = 10#64 * y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul,
    show (10#64 : BitVec 64).toNat = 10 from rfl, Nat.shiftLeft_eq]
  have h2 : (2 : Nat) ^ 2 = 4 := rfl
  have h1 : (2 : Nat) ^ 1 = 2 := rfl
  rw [h2, h1]; omega

private theorem uaddOverflow_iff_gt_not (a b : BitVec 64) :
    BitVec.uaddOverflow a b = false ↔ b ≤ ~~~a := by
  rw [BitVec.uaddOverflow, BitVec.le_def, BitVec.toNat_not]
  have ha := a.isLt; have hb := b.isLt
  constructor <;> intro h <;> simp_all <;> omega

private theorem mul_u32_step (x : BitVec 32) (base : Nat) (d : BitVec 8)
    (hbase : base ≤ 36) (hx : x.toNat ≤ 0x071c71c6) (hd : d.toNat < base) :
    ((d.zeroExtend 32 + x * BitVec.ofNat 32 base).zeroExtend 64) =
      BitVec.ofNat 64 (x.toNat * base + d.toNat) := by
  have h32 : x.toNat * base + d.toNat < 2 ^ 32 := by
    have := Nat.mul_le_mul hx hbase; omega
  apply BitVec.eq_of_toNat_eq
  rw [zext64_toNat, BitVec.toNat_add, BitVec.toNat_mul, bv8_zext32_toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : base < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : x.toNat * base < 2 ^ 32),
      Nat.add_comm d.toNat (x.toNat * base),
      Nat.mod_eq_of_lt h32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem evalBinOp_mulhU_eq (a b : BitVec 64) :
    evalBinOp .mulhU .w64 a b = BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64) := rfl

private theorem umulh_zero_iff (a b : BitVec 64) :
    (0#64 != evalBinOp .mulhU .w64 a b) = !decide (a.toNat * b.toNat / 2 ^ 64 = 0) := by
  rw [evalBinOp_mulhU_eq]
  have hdiv : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 := by
    have ha := a.isLt; have hb := b.isLt
    exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_lt ha hb)
  by_cases h : a.toNat * b.toNat / 2 ^ 64 = 0
  · rw [h, decide_eq_true rfl]; rfl
  · rw [decide_eq_false h, Bool.not_false, bne_iff_ne]
    intro heq
    have hto := congrArg BitVec.toNat heq.symm
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv] at hto
    exact h hto

private theorem pow2_u32_lsr27_zero_iff (x : BitVec 32) (shift : Nat) (d : BitVec 8)
    (hd : d.toNat < 32) :
    ((x <<< shift) >>> 27 == 0#32) = decide (((x <<< shift) ||| d.zeroExtend 32).toNat ≤ 0x07ffffff) := by
  have hdLt : (d.zeroExtend 32).toNat < 2 ^ 27 := by rw [bv8_zext32_toNat]; omega
  have hsh : (x <<< shift).toNat < 2 ^ 32 := (x <<< shift).isLt
  have hOrShr : (((x <<< shift) ||| d.zeroExtend 32).toNat) / 2 ^ 27 = (x <<< shift).toNat / 2 ^ 27 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
        Nat.testBit_shiftRight, Nat.testBit_shiftRight, BitVec.toNat_or, Nat.testBit_or]
    have hdi : (d.zeroExtend 32).toNat.testBit (27 + i) = false := by
      have hpow : 2 ^ 27 ≤ 2 ^ (27 + i) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hdLt hpow)]; rfl
    rw [hdi, Bool.or_false]
  have hdiv0 : (((x <<< shift) >>> 27) = 0#32) ↔ (x <<< shift).toNat / 2 ^ 27 = 0 := by
    constructor
    · intro h; have := congrArg BitVec.toNat h
      simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using this
    · intro h; apply BitVec.eq_of_toNat_eq
      simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using h
  by_cases hle : ((x <<< shift) ||| d.zeroExtend 32).toNat ≤ 0x07ffffff
  · have hq : (x <<< shift).toNat / 2 ^ 27 = 0 := by
      rw [← hOrShr]; exact Nat.div_eq_of_lt (by omega)
    have hz : (x <<< shift) >>> 27 = 0#32 := hdiv0.mpr hq
    rw [hz, decide_eq_true hle]; rfl
  · have hq : (x <<< shift).toNat / 2 ^ 27 ≠ 0 := by
      rw [← hOrShr]; intro hz
      have := Nat.div_add_mod ((x <<< shift) ||| d.zeroExtend 32).toNat (2 ^ 27)
      have := Nat.mod_lt ((x <<< shift) ||| d.zeroExtend 32).toNat (by omega : 0 < 2 ^ 27)
      omega
    have hne : (x <<< shift) >>> 27 ≠ 0#32 := fun h => hq (hdiv0.mp h)
    rw [decide_eq_false hle, beq_eq_false_iff_ne.mpr hne]

private theorem shift_ubfx_eq (base : BitVec 32)
    (hPow : base.toNat = 2 ∨ base.toNat = 4 ∨ base.toNat = 8 ∨ base.toNat = 16 ∨ base.toNat = 32) :
    (((base * 0x17#32).zeroExtend 64 >>> 5) &&& 7#64) =
      BitVec.ofNat 64 (((0x17 * base.toNat) >>> 5) &&& 7) := by
  have hb : base = BitVec.ofNat 32 base.toNat := BitVec.eq_of_toNat_eq (by simp)
  rcases hPow with h | h | h | h | h <;> (rw [hb, h]; decide)

private theorem shift_table_getElem (base : Nat)
    (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32) :
    intscanShiftCanonAtom.bytes[((0x17 * base) >>> 5) &&& 7]'(by
      rw [intscanShiftCanonAtom_bytes_eq, intscanShiftTableList_length]
      rcases hPow with rfl | rfl | rfl | rfl | rfl <;> decide) =
      BitVec.ofNat 8 (intscanPow2Shift base) := by
  rcases hPow with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem pow2_shift_lt64 (base : Nat)
    (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32) :
    intscanPow2Shift base ≤ 5 := by
  rcases hPow with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem pow2_base_and_sub1_eq_zero_iff (base : BitVec 32)
    (hLo : 2 ≤ base.toNat) (hHi : base.toNat ≤ 36) :
    ((base &&& (base - 1#32)) == 0#32) =
      decide (base.toNat = 2 ∨ base.toNat = 4 ∨ base.toNat = 8 ∨ base.toNat = 16 ∨ base.toNat = 32) := by
  have hb : base = BitVec.ofNat 32 base.toNat := BitVec.eq_of_toNat_eq (by simp)
  rw [hb]
  match h : base.toNat with
  | 2 | 4 | 8 | 16 | 32 => decide
  | 3 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24
  | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 33 | 34 | 35 | 36 => decide
  | 0 | 1 | _ + 37 => omega

end PureLoopHelpers

public section

/-! ## 1. Base-10 Accumulation Path (`B31..B47`) -/

/-- `B41` (`0x284`): 64-bit base-10 accumulation loop.
    Invariant: `bs[idx]` has already been read (`rpos = idx + 1`), `intscanDigitVal bs[idx] < 10`,
    and `y.toNat * 10 + intscanDigitVal bs[idx] < 2^64`. -/
theorem wp_b41 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {pos : Nat}
    (hValid : ShStringValid bufPtr bs pos) {ab : AllocaId → BitVec 64}
    {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac} (neg : Bool) (lim : BitVec 64) :
    ∀ (rem idx : Nat) (y : BitVec 64), bs.length - idx = rem → (hlt : idx < bs.length) →
      intscanDigitVal bs[idx] < 10 →
      y.toNat * 10 + intscanDigitVal bs[idx] < 2 ^ 64 →
      let r := intscanAccum bs idx 10 y false
      let fin := intscanFinish neg r.1 r.2.1 lim
      intscanState symAddr fPtr bufPtr tp bs (idx + 1) shcnt oldErrno dq ⊢
        IntscanWpBlk onExit symAddr fPtr tp ab
          (intscanRetPost symAddr fPtr bufPtr tp bs fin.1 r.2.2 shcnt (fin.2.getD oldErrno) dq)
          41 [.int .w64 lim, .int .w64 ((bs[idx].zeroExtend 32 - 0x30#32).zeroExtend 64),
              .int .w64 fPtr, .int .w64 (if neg then 0xffffffff#64 else 0#64),
              .int .w64 0x1999999999999999#64, .int .w64 (10#64 * y)] := by
  intro rem
  induction rem with
  | zero => intro idx _ hrem hlt _ _; omega
  | succ rem ih =>
    intro idx y hrem hlt hd hno
    dsimp only
    have hNext : idx + 1 < bs.length :=
      next_lt_of_ne_zero hValid.1 hlt (digitVal_lt_base_ne_zero (by omega) hd)
    have hNe : bufPtr + BitVec.ofNat 64 (idx + 1) ≠ 0xffffffffffffffff#64 :=
      hValid.addr_ne_neg1 (by omega)
    have hYnext : 10#64 * y + (bs[idx].zeroExtend 32 - 0x30#32).zeroExtend 64 =
        BitVec.ofNat 64 (y.toNat * 10 + intscanDigitVal bs[idx]) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_mul, zext64_toNat, digit_sub30_u32_toNat _ hd,
          show (10#64 : BitVec 64).toNat = 10 from rfl,
          Nat.mod_eq_of_lt (by omega : 10 * y.toNat < 2 ^ 64),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hno, Nat.mul_comm 10 y.toNat, Nat.mod_eq_of_lt hno]
    rw [intscanAccum_step_ok bs idx 10 y hlt hd hno]
    generalize hY' : BitVec.ofNat 64 (y.toNat * 10 + intscanDigitVal bs[idx]) = y' at hYnext ⊢
    unfold intscanState shFileMem
    prog_steps_block
    prog_branch_false
    prog_steps_block
    rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one, hYnext]
    by_cases hd' : intscanDigitVal bs[idx + 1] < 10
    · have hDigit' : BitVec.ule (bs[idx + 1].zeroExtend 32 - 0x30#32) 9#32 = true := by
        rw [digit_sub30_ule9, decide_eq_true hd']
      prog_branch_true
      prog_steps_block
      by_cases hyLe : y' ≤ 0x1999999999999999#64
      · have hGt : BitVec.ult 0x1999999999999999#64 y' = false := by
          rw [BitVec.ult, decide_eq_false_iff_not]; rw [BitVec.le_def] at hyLe; omega
        prog_branch_false
        prog_steps_block
        rw [ten_mul_eq_add_lsl]
        have hd64 : ((bs[idx + 1].zeroExtend 32 - 0x30#32).zeroExtend 64) =
            BitVec.ofNat 64 (intscanDigitVal bs[idx + 1]) := by
          rw [← intscanDigitVal_eq_sub30_u32 _ hd', zext64_ofNat32 _ (by omega)]
        by_cases hno' : y'.toNat * 10 + intscanDigitVal bs[idx + 1] < 2 ^ 64
        · have hMulLe : 10#64 * y' ≤ ~~~((bs[idx + 1].zeroExtend 32 - 0x30#32).zeroExtend 64) := by
            rw [hd64]
            have h := (mul_add_no_ovf_u64_iff y' 10 (BitVec.ofNat 64 (intscanDigitVal bs[idx + 1]))
              (by omega) (by omega)).mp (by rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
            exact h.2
          have hOvf : BitVec.uaddOverflow ((bs[idx + 1].zeroExtend 32 - 0x30#32).zeroExtend 64)
              (10#64 * y') = false := (uaddOverflow_iff_gt_not _ _).mpr hMulLe
          prog_branch_false
          exact Entails.trans (by unfold intscanState shFileMem; sep_perm)
            (ih (idx + 1) y' (by omega) hNext hd' hno')
        · have hNotLe : ¬ (10#64 * y' ≤ ~~~((bs[idx + 1].zeroExtend 32 - 0x30#32).zeroExtend 64)) := by
            intro hMulLe; apply hno'; rw [hd64] at hMulLe
            have h := (mul_add_no_ovf_u64_iff y' 10 (BitVec.ofNat 64 (intscanDigitVal bs[idx + 1]))
              (by omega) (by omega)).mpr ⟨hyLe, hMulLe⟩
            rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
          have hOvf : BitVec.uaddOverflow ((bs[idx + 1].zeroExtend 32 - 0x30#32).zeroExtend 64)
              (10#64 * y') = true := by
            cases h : BitVec.uaddOverflow ((bs[idx + 1].zeroExtend 32 - 0x30#32).zeroExtend 64) (10#64 * y')
            · exact absurd ((uaddOverflow_iff_gt_not _ _).mp h) hNotLe
            · rfl
          prog_branch_true
          prog_steps_block
          rw [intscanAccum_step_ovf bs (idx + 1) 10 y' hNext hd' hno', intscanAccum_ovf_true]
          have h80 := wp_b80 (onExit := onExit) (symAddr := symAddr) (fPtr := fPtr) (bufPtr := bufPtr)
            (tp := tp) (bs := bs) (ab := ab) (shcnt := shcnt) (oldErrno := oldErrno) (dq := dq)
            hValid neg y' lim (idx + 1) hNext
          simp only [hd', decide_true, ↓reduceIte] at h80
          exact Entails.trans (by unfold intscanState shFileMem; sep_perm) h80
      · have hGt : BitVec.ult 0x1999999999999999#64 y' = true := by
          rw [BitVec.ult, decide_eq_true_eq]; rw [BitVec.le_def] at hyLe; omega
        prog_branch_true
        have hno' : ¬ y'.toNat * 10 + intscanDigitVal bs[idx + 1] < 2 ^ 64 := fun h => by
          have h1 := (mul_add_no_ovf_u64_iff y' 10 (BitVec.ofNat 64 (intscanDigitVal bs[idx + 1]))
            (by omega) (by omega)).mp (by rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
          exact hyLe h1.1
        rw [intscanAccum_step_ovf bs (idx + 1) 10 y' hNext hd' hno', intscanAccum_ovf_true]
        have h79 := wp_b79 (onExit := onExit) (symAddr := symAddr) (fPtr := fPtr) (bufPtr := bufPtr)
          (tp := tp) (bs := bs) (ab := ab) (shcnt := shcnt) (oldErrno := oldErrno) (dq := dq)
          hValid neg y' lim (idx + 1) hNext
        simp only [hd', decide_true, ↓reduceIte] at h79
        exact Entails.trans (by unfold intscanState shFileMem; sep_perm) h79
    · have hDigit' : BitVec.ule (bs[idx + 1].zeroExtend 32 - 0x30#32) 9#32 = false := by
        rw [digit_sub30_ule9, decide_eq_false hd']
      prog_branch_false
      prog_steps_block
      rw [intscanAccum_step_stop bs (idx + 1) 10 y' false hNext hd']
      have h79 := wp_b79 (onExit := onExit) (symAddr := symAddr) (fPtr := fPtr) (bufPtr := bufPtr)
        (tp := tp) (bs := bs) (ab := ab) (shcnt := shcnt) (oldErrno := oldErrno) (dq := dq)
        hValid neg y' lim (idx + 1) hNext
      simp only [hd', decide_false, Bool.false_eq_true, ↓reduceIte] at h79
      exact Entails.trans (by unfold intscanState shFileMem; sep_perm) h79

/-- `B39` (`0x268`): entry to the 64-bit base-10 loop after the 32-bit base-10 loop stops. -/
theorem wp_b39 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {pos : Nat}
    (hValid : ShStringValid bufPtr bs pos) {ab : AllocaId → BitVec 64}
    {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac} (neg : Bool) (lim : BitVec 64)
    (idx : Nat) (hIdx : idx < bs.length) (x : BitVec 32) :
    let r := intscanAccum bs idx 10 (x.zeroExtend 64) false
    let fin := intscanFinish neg r.1 r.2.1 lim
    intscanState symAddr fPtr bufPtr tp bs (idx + 1) shcnt oldErrno dq ⊢
      IntscanWpBlk onExit symAddr fPtr tp ab
        (intscanRetPost symAddr fPtr bufPtr tp bs fin.1 r.2.2 shcnt (fin.2.getD oldErrno) dq)
        39 [.int .w64 lim, .int .w64 ((bs[idx].zeroExtend 32 - 0x30#32).zeroExtend 64),
            .int .w64 fPtr, .int .w64 (x.zeroExtend 64),
            .int .w64 (if neg then 0xffffffff#64 else 0#64)] := by
  dsimp only
  prog_steps_block
  by_cases hd : intscanDigitVal bs[idx] < 10
  · have hDigit : BitVec.ult 9#32 (bs[idx].zeroExtend 32 - 0x30#32) = false := by
      rw [digit_sub30_ult9, decide_eq_true hd]; rfl
    prog_branch_false
    prog_steps_block
    rw [ten_mul_eq_add_lsl]
    have hno : (x.zeroExtend 64).toNat * 10 + intscanDigitVal bs[idx] < 2 ^ 64 := by
      rw [zext64_toNat]; have := x.isLt; omega
    exact wp_b41 hValid neg lim (bs.length - idx) idx (x.zeroExtend 64) rfl hIdx hd hno
  · have hDigit : BitVec.ult 9#32 (bs[idx].zeroExtend 32 - 0x30#32) = true := by
      rw [digit_sub30_ult9, decide_eq_false hd]; rfl
    prog_branch_true
    rw [intscanAccum_step_stop bs idx 10 (x.zeroExtend 64) false hIdx hd]
    exact wp_b82 neg (x.zeroExtend 64) lim

/-- `B35` (`0x234`): 32-bit base-10 accumulation loop. -/
theorem wp_b35 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {pos : Nat}
    (hValid : ShStringValid bufPtr bs pos) {ab : AllocaId → BitVec 64}
    {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac} (neg : Bool) (lim : BitVec 64) :
    ∀ (rem idx : Nat) (x : BitVec 32), bs.length - idx = rem → (hlt : idx < bs.length) →
      intscanDigitVal bs[idx] < 10 → x.toNat ≤ 0x19999998 →
      let r := intscanAccum bs idx 10 (x.zeroExtend 64) false
      let fin := intscanFinish neg r.1 r.2.1 lim
      intscanState symAddr fPtr bufPtr tp bs (idx + 1) shcnt oldErrno dq ⊢
        IntscanWpBlk onExit symAddr fPtr tp ab
          (intscanRetPost symAddr fPtr bufPtr tp bs fin.1 r.2.2 shcnt (fin.2.getD oldErrno) dq)
          35 [.int .w64 lim, .int .w64 ((bs[idx].zeroExtend 32 - 0x30#32).zeroExtend 64),
              .int .w64 fPtr, .int .w64 (x.zeroExtend 64),
              .int .w64 (if neg then 0xffffffff#64 else 0#64),
              .int .w64 10#64, .int .w64 0x19999999#64] := by
  intro rem
  induction rem with
  | zero => intro idx _ hrem hlt _ _; omega
  | succ rem ih =>
    intro idx x hrem hlt hd hxLe
    dsimp only
    have hNext : idx + 1 < bs.length :=
      next_lt_of_ne_zero hValid.1 hlt (digitVal_lt_base_ne_zero (by omega) hd)
    have hNe : bufPtr + BitVec.ofNat 64 (idx + 1) ≠ 0xffffffffffffffff#64 :=
      hValid.addr_ne_neg1 (by omega)
    have hno : (x.zeroExtend 64).toNat * 10 + intscanDigitVal bs[idx] < 2 ^ 64 := by
      rw [zext64_toNat]; omega
    rw [intscanAccum_step_ok bs idx 10 (x.zeroExtend 64) hlt hd hno]
    have hStep := mul10_add_u32 x bs[idx] hxLe hd
    have hzx : (x.zeroExtend 64).toNat = x.toNat := zext64_toNat x
    rw [hzx, ← hStep]
    unfold intscanState shFileMem
    prog_steps_block
    prog_branch_false
    prog_steps_block
    rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
    generalize ((bs[idx].zeroExtend 32 - 0x30#32) + x * 10#32) = x'
    by_cases hd' : intscanDigitVal bs[idx + 1] < 10
    · have hDigit' : BitVec.ule (bs[idx + 1].zeroExtend 32 - 0x30#32) 9#32 = true := by
        rw [digit_sub30_ule9, decide_eq_true hd']
      prog_branch_true
      prog_steps_block
      by_cases hx' : x'.toNat ≤ 0x19999998
      · have hGe : BitVec.ule 0x19999999#32 x' = false := by
          rw [BitVec.ule, decide_eq_false_iff_not]
          have : (0x19999999#32 : BitVec 32).toNat = 0x19999999 := rfl; omega
        prog_branch_false
        exact Entails.trans (by unfold intscanState shFileMem; sep_perm)
          (ih (idx + 1) x' (by omega) hNext hd' hx')
      · have hGe : BitVec.ule 0x19999999#32 x' = true := by
          rw [BitVec.ule, decide_eq_true_eq]
          have : (0x19999999#32 : BitVec 32).toNat = 0x19999999 := rfl; omega
        prog_branch_true
        exact Entails.trans (by unfold intscanState shFileMem; sep_perm)
          (wp_b39 hValid neg lim (idx + 1) hNext x')
    · have hDigit' : BitVec.ule (bs[idx + 1].zeroExtend 32 - 0x30#32) 9#32 = false := by
        rw [digit_sub30_ule9, decide_eq_false hd']
      prog_branch_false
      prog_steps_block
      exact Entails.trans (by unfold intscanState shFileMem; sep_perm)
        (wp_b39 hValid neg lim (idx + 1) hNext x')

/-- `B31` (`0x1f4`): base-10 fast-path entry. -/
theorem wp_b31 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {pos : Nat}
    (hValid : ShStringValid bufPtr bs pos) {ab : AllocaId → BitVec 64}
    {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac} (neg : Bool) (lim : BitVec 64)
    (idx : Nat) (hIdx : idx < bs.length) :
    let r := intscanAccum bs idx 10 0#64 false
    let fin := intscanFinish neg r.1 r.2.1 lim
    intscanState symAddr fPtr bufPtr tp bs (idx + 1) shcnt oldErrno dq ⊢
      IntscanWpBlk onExit symAddr fPtr tp ab
        (intscanRetPost symAddr fPtr bufPtr tp bs fin.1 r.2.2 shcnt (fin.2.getD oldErrno) dq)
        31 [.int .w64 (bs[idx].zeroExtend 64), .int .w64 lim, .int .w64 fPtr,
            .int .w64 (if neg then 0xffffffff#64 else 0#64)] := by
  dsimp only
  prog_steps_block
  rw [trunc32_zext64_bv8]
  by_cases hd : intscanDigitVal bs[idx] < 10
  · have hDigit : BitVec.ult 9#32 (bs[idx].zeroExtend 32 - 0x30#32) = false := by
      rw [digit_sub30_ult9, decide_eq_true hd]; rfl
    prog_branch_false
    prog_steps_block
    exact wp_b35 hValid neg lim (bs.length - idx) idx 0#32 rfl hIdx hd (by decide)
  · have hDigit : BitVec.ult 9#32 (bs[idx].zeroExtend 32 - 0x30#32) = true := by
      rw [digit_sub30_ult9, decide_eq_false hd]; rfl
    prog_branch_true
    prog_steps_block
    exact wp_b39 hValid neg lim idx hIdx 0#32

/-! ## 2. General-Base Accumulation Path (`B51..B63`) -/

/-- `B60` (`0x3cc`): 64-bit general-base loop body after `umulh = 0` check. -/
theorem wp_b60 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {pos : Nat}
    (hValid : ShStringValid bufPtr bs pos) {ab : AllocaId → BitVec 64}
    {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac}
    (base : Nat) (hBaseLo : 2 ≤ base) (hBaseHi : base ≤ 36)
    (neg : Bool) (lim : BitVec 64) :
    ∀ (rem idx : Nat) (y : BitVec 64), bs.length - idx = rem → (hlt : idx < bs.length) →
      intscanDigitVal bs[idx] < base → y.toNat * base / 2 ^ 64 = 0 →
      let r := intscanAccum bs idx base y false
      let fin := intscanFinish neg r.1 r.2.1 lim
      intscanState symAddr fPtr bufPtr tp bs (idx + 1) shcnt oldErrno dq ⊢
        IntscanWpBlk onExit symAddr fPtr tp ab
          (intscanRetPost symAddr fPtr bufPtr tp bs fin.1 r.2.2 shcnt (fin.2.getD oldErrno) dq)
          60 [.int .w64 (bs[idx].zeroExtend 64), .int .w64 lim, .int .w64 (BitVec.ofNat 64 base),
              .int .w64 fPtr, .int .w64 y, .int .w64 (if neg then 0xffffffff#64 else 0#64),
              .int .w64 (symAddr symTable),
              .int .w64 ((BitVec.ofNat 8 (intscanDigitVal bs[idx])).zeroExtend 64),
              .int .w64 (BitVec.ofNat 64 base)] := by
  intro rem
  induction rem with
  | zero => intro idx _ hrem hlt _ _; omega
  | succ rem ih =>
    intro idx y hrem hlt hd hUmul0
    dsimp only
    have hdLt8 : intscanDigitVal bs[idx] < 256 := by have := intscanDigitVal_le_255 bs[idx]; omega
    have hdToNat : ((BitVec.ofNat 8 (intscanDigitVal bs[idx])).zeroExtend 64).toNat =
        intscanDigitVal bs[idx] := by
      rw [bv8_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdLt8]
    have hMulToNat : (y * BitVec.ofNat 64 base).toNat = (y.toNat * base) % 2 ^ 64 := by
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 64)]
    have hMulExact : y.toNat * base < 2 ^ 64 := by
      have := Nat.div_add_mod (y.toNat * base) (2 ^ 64)
      rw [hUmul0, Nat.mul_zero, Nat.zero_add] at this
      have := Nat.mod_lt (y.toNat * base) (by omega : 0 < 2 ^ 64); omega
    prog_steps_block
    by_cases hno : y.toNat * base + intscanDigitVal bs[idx] < 2 ^ 64
    · have hOvf : BitVec.uaddOverflow ((BitVec.ofNat 8 (intscanDigitVal bs[idx])).zeroExtend 64)
          (y * BitVec.ofNat 64 base) = false := by
        rw [BitVec.uaddOverflow, hdToNat, hMulToNat, Nat.mod_eq_of_lt hMulExact, decide_eq_false_iff_not]
        omega
      prog_branch_false
      have hNext : idx + 1 < bs.length :=
        next_lt_of_ne_zero hValid.1 hlt (digitVal_lt_base_ne_zero hBaseHi hd)
      have hNe : bufPtr + BitVec.ofNat 64 (idx + 1) ≠ 0xffffffffffffffff#64 :=
        hValid.addr_ne_neg1 (by omega)
      have hYnext : y * BitVec.ofNat 64 base + (BitVec.ofNat 8 (intscanDigitVal bs[idx])).zeroExtend 64 =
          BitVec.ofNat 64 (y.toNat * base + intscanDigitVal bs[idx]) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, hMulToNat, hdToNat, Nat.mod_eq_of_lt hMulExact,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hno]
      rw [intscanAccum_step_ok bs idx base y hlt hd hno]
      generalize hY' : BitVec.ofNat 64 (y.toNat * base + intscanDigitVal bs[idx]) = y' at hYnext ⊢
      unfold intscanState shFileMem intscanRodataMem
      prog_steps_block
      prog_branch_false
      prog_steps_block
      rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one, table_addr_eq_direct]
      have hTLen : bs[idx + 1].toNat + 1 < intscanTableCanonAtom.bytes.length := by
        rw [intscanTableCanonAtom_bytes_eq, intscanTableBytes_length]; omega
      prog_steps_block
      rw [table_getElem, hYnext, ofNat64_trunc32 base (by omega)]
      by_cases hd' : intscanDigitVal bs[idx + 1] < base
      · have hCond : BitVec.ult ((BitVec.ofNat 8 (intscanDigitVal bs[idx + 1])).zeroExtend 32)
            (BitVec.ofNat 32 base) = true := by
          rw [u32_lt_iff_digitVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)]
          exact decide_eq_true hd'
        prog_branch_true
        prog_steps_block
        -- B59: `umulh x8, x26, x22; cmp xzr, x8; b.ne B81`
        by_cases hUmul' : y'.toNat * base / 2 ^ 64 = 0
        · have hUmulNe : (0#64 != evalBinOp .mulhU .w64 (BitVec.ofNat 64 base) y') = false := by
            rw [umulh_zero_iff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 64),
                Nat.mul_comm base y'.toNat, decide_eq_true hUmul']; rfl
          prog_branch_false
          exact Entails.trans (by unfold intscanState shFileMem intscanRodataMem; sep_perm)
            (ih (idx + 1) y' (by omega) hNext hd' hUmul')
        · have hUmulNe : (0#64 != evalBinOp .mulhU .w64 (BitVec.ofNat 64 base) y') = true := by
            rw [umulh_zero_iff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 64),
                Nat.mul_comm base y'.toNat, decide_eq_false hUmul']; rfl
          prog_branch_true
          have hno' : ¬ y'.toNat * base + intscanDigitVal bs[idx + 1] < 2 ^ 64 := by
            intro hlt64; exact hUmul' (Nat.div_eq_of_lt (by omega))
          rw [intscanAccum_step_ovf bs (idx + 1) base y' hNext hd' hno', intscanAccum_ovf_true]
          have h81 := wp_b81 (onExit := onExit) (symAddr := symAddr) (fPtr := fPtr) (bufPtr := bufPtr)
            (tp := tp) (bs := bs) (ab := ab) (shcnt := shcnt) (oldErrno := oldErrno) (dq := dq)
            hValid base hBaseLo hBaseHi neg y' lim (idx + 1) hNext
          simp only [hd', decide_true, ↓reduceIte] at h81
          exact Entails.trans (by unfold intscanState shFileMem intscanRodataMem; sep_perm) h81
      · have hCond : BitVec.ult ((BitVec.ofNat 8 (intscanDigitVal bs[idx + 1])).zeroExtend 32)
            (BitVec.ofNat 32 base) = false := by
          rw [u32_lt_iff_digitVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)]
          exact decide_eq_false hd'
        prog_branch_false
        prog_steps_block
        rw [intscanAccum_step_stop bs (idx + 1) base y' false hNext hd']
        have h81 := wp_b81 (onExit := onExit) (symAddr := symAddr) (fPtr := fPtr) (bufPtr := bufPtr)
          (tp := tp) (bs := bs) (ab := ab) (shcnt := shcnt) (oldErrno := oldErrno) (dq := dq)
          hValid base hBaseLo hBaseHi neg y' lim (idx + 1) hNext
        simp only [hd', decide_false, Bool.false_eq_true, ↓reduceIte] at h81
        exact Entails.trans (by unfold intscanState shFileMem intscanRodataMem; sep_perm) h81
    · have hOvf : BitVec.uaddOverflow ((BitVec.ofNat 8 (intscanDigitVal bs[idx])).zeroExtend 64)
          (y * BitVec.ofNat 64 base) = true := by
        rw [BitVec.uaddOverflow, hdToNat, hMulToNat, Nat.mod_eq_of_lt hMulExact, decide_eq_true_eq]
        omega
      prog_branch_true
      rw [intscanAccum_step_ovf bs idx base y hlt hd hno, intscanAccum_ovf_true]
      have h81 := wp_b81 (onExit := onExit) (symAddr := symAddr) (fPtr := fPtr) (bufPtr := bufPtr)
        (tp := tp) (bs := bs) (ab := ab) (shcnt := shcnt) (oldErrno := oldErrno) (dq := dq)
        hValid base hBaseLo hBaseHi neg y lim idx hlt
      simp only [hd, decide_true, ↓reduceIte] at h81
      exact h81

/-- `B56` (`0x394`): transition from 32-bit general-base loop to 64-bit general-base loop. -/
theorem wp_b56 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {pos : Nat}
    (hValid : ShStringValid bufPtr bs pos) {ab : AllocaId → BitVec 64}
    {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac}
    (base : Nat) (hBaseLo : 2 ≤ base) (hBaseHi : base ≤ 36)
    (neg : Bool) (lim : BitVec 64) (idx : Nat) (hIdx : idx < bs.length) (x : BitVec 32) :
    let r := intscanAccum bs idx base (x.zeroExtend 64) false
    let fin := intscanFinish neg r.1 r.2.1 lim
    intscanState symAddr fPtr bufPtr tp bs (idx + 1) shcnt oldErrno dq ⊢
      IntscanWpBlk onExit symAddr fPtr tp ab
        (intscanRetPost symAddr fPtr bufPtr tp bs fin.1 r.2.2 shcnt (fin.2.getD oldErrno) dq)
        56 [.int .w64 (bs[idx].zeroExtend 64), .int .w64 lim, .int .w64 (BitVec.ofNat 64 base),
            .int .w64 fPtr, .int .w64 (x.zeroExtend 64),
            .int .w64 (if neg then 0xffffffff#64 else 0#64), .int .w64 (symAddr symTable),
            .int .w64 ((BitVec.ofNat 8 (intscanDigitVal bs[idx])).zeroExtend 64)] := by
  dsimp only
  prog_steps_block
  rw [ofNat64_trunc32 base (by omega), trunc32_zext64_bv8]
  by_cases hd : intscanDigitVal bs[idx] < base
  · have hCond : BitVec.ule (BitVec.ofNat 32 base)
        ((BitVec.ofNat 8 (intscanDigitVal bs[idx])).zeroExtend 32) = false := by
      rw [u32_le_iff_not_digitVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)]
      simp [hd]
    prog_branch_false
    prog_steps_block
    rw [ofNat64_trunc32 base (by omega), zext64_ofNat32 base (by omega)]
    have hUmul0 : (x.zeroExtend 64).toNat * base / 2 ^ 64 = 0 := by
      rw [zext64_toNat]
      have hx := x.isLt
      have hmul := Nat.mul_le_mul (Nat.le_of_lt hx) hBaseHi
      exact Nat.div_eq_of_lt (by omega)
    exact wp_b60 hValid base hBaseLo hBaseHi neg lim (bs.length - idx) idx (x.zeroExtend 64)
      rfl hIdx hd hUmul0
  · have hCond : BitVec.ule (BitVec.ofNat 32 base)
        ((BitVec.ofNat 8 (intscanDigitVal bs[idx])).zeroExtend 32) = true := by
      rw [u32_le_iff_not_digitVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)]
      simp [hd]
    prog_branch_true
    rw [intscanAccum_step_stop bs idx base (x.zeroExtend 64) false hIdx hd]
    have h81 := wp_b81 (onExit := onExit) (symAddr := symAddr) (fPtr := fPtr) (bufPtr := bufPtr)
      (tp := tp) (bs := bs) (ab := ab) (shcnt := shcnt) (oldErrno := oldErrno) (dq := dq)
      hValid base hBaseLo hBaseHi neg (x.zeroExtend 64) lim idx hIdx
    simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte] at h81
    exact h81

/-- `B54` (`0x360`): 32-bit general-base accumulation loop. -/
theorem wp_b54 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {pos : Nat}
    (hValid : ShStringValid bufPtr bs pos) {ab : AllocaId → BitVec 64}
    {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac}
    (base : Nat) (hBaseLo : 2 ≤ base) (hBaseHi : base ≤ 36)
    (neg : Bool) (lim : BitVec 64) :
    ∀ (rem idx : Nat) (x : BitVec 32), bs.length - idx = rem → (hlt : idx < bs.length) →
      intscanDigitVal bs[idx] < base → x.toNat ≤ 0x071c71c6 →
      let r := intscanAccum bs idx base (x.zeroExtend 64) false
      let fin := intscanFinish neg r.1 r.2.1 lim
      intscanState symAddr fPtr bufPtr tp bs (idx + 1) shcnt oldErrno dq ⊢
        IntscanWpBlk onExit symAddr fPtr tp ab
          (intscanRetPost symAddr fPtr bufPtr tp bs fin.1 r.2.2 shcnt (fin.2.getD oldErrno) dq)
          54 [.int .w64 lim, .int .w64 (BitVec.ofNat 64 base), .int .w64 fPtr,
              .int .w64 (x.zeroExtend 64), .int .w64 (if neg then 0xffffffff#64 else 0#64),
              .int .w64 (symAddr symTable),
              .int .w64 ((BitVec.ofNat 8 (intscanDigitVal bs[idx])).zeroExtend 64),
              .int .w64 0x071c71c7#64] := by
  intro rem
  induction rem with
  | zero => intro idx _ hrem hlt _ _; omega
  | succ rem ih =>
    intro idx x hrem hlt hd hxLe
    dsimp only
    have hNext : idx + 1 < bs.length :=
      next_lt_of_ne_zero hValid.1 hlt (digitVal_lt_base_ne_zero hBaseHi hd)
    have hNe : bufPtr + BitVec.ofNat 64 (idx + 1) ≠ 0xffffffffffffffff#64 :=
      hValid.addr_ne_neg1 (by omega)
    have hno : (x.zeroExtend 64).toNat * base + intscanDigitVal bs[idx] < 2 ^ 64 := by
      rw [zext64_toNat]; have := Nat.mul_le_mul hxLe hBaseHi; omega
    rw [intscanAccum_step_ok bs idx base (x.zeroExtend 64) hlt hd hno]
    have hdLt8 : intscanDigitVal bs[idx] < 256 := by have := intscanDigitVal_le_255 bs[idx]; omega
    have hStep := mul_u32_step x base (BitVec.ofNat 8 (intscanDigitVal bs[idx])) hBaseHi hxLe
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdLt8]; exact hd)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdLt8] at hStep
    rw [zext64_toNat x, ← hStep]
    unfold intscanState shFileMem intscanRodataMem
    prog_steps_block
    prog_branch_false
    prog_steps_block
    rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one, table_addr_eq_direct]
    have hTLen : bs[idx + 1].toNat + 1 < intscanTableCanonAtom.bytes.length := by
      rw [intscanTableCanonAtom_bytes_eq, intscanTableBytes_length]; omega
    prog_steps_block
    rw [table_getElem, ofNat64_trunc32 base (by omega), trunc32_zext64_bv8]
    generalize ((BitVec.ofNat 8 (intscanDigitVal bs[idx])).zeroExtend 32 + x * BitVec.ofNat 32 base) = x'
    by_cases hd' : intscanDigitVal bs[idx + 1] < base
    · have hLtBase : ((BitVec.ofNat 8 (intscanDigitVal bs[idx + 1])).zeroExtend 32).toNat <
          (BitVec.ofNat 32 base).toNat := by
        rw [digitVal_zext32_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)]
        exact hd'
      by_cases hx' : x'.toNat ≤ 0x071c71c6
      · have hxLt : x'.toNat < (0x071c71c7#32 : BitVec 32).toNat := by
          have : (0x071c71c7#32 : BitVec 32).toNat = 0x071c71c7 := rfl; omega
        prog_branch_false
        exact Entails.trans (by unfold intscanState shFileMem intscanRodataMem; sep_perm)
          (ih (idx + 1) x' (by omega) hNext hd' hx')
      · have hxGe : ¬ x'.toNat < (0x071c71c7#32 : BitVec 32).toNat := by
          have : (0x071c71c7#32 : BitVec 32).toNat = 0x071c71c7 := rfl; omega
        prog_branch_true
        exact Entails.trans (by unfold intscanState shFileMem intscanRodataMem; sep_perm)
          (wp_b56 hValid base hBaseLo hBaseHi neg lim (idx + 1) hNext x')
    · have hNotLtBase : ¬ ((BitVec.ofNat 8 (intscanDigitVal bs[idx + 1])).zeroExtend 32).toNat <
          (BitVec.ofNat 32 base).toNat := by
        rw [digitVal_zext32_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)]
        exact hd'
      prog_branch_true
      exact Entails.trans (by unfold intscanState shFileMem intscanRodataMem; sep_perm)
        (wp_b56 hValid base hBaseLo hBaseHi neg lim (idx + 1) hNext x')

/-- `B51` (`0x320`): general-base fast-path entry. -/
theorem wp_b51 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {pos : Nat}
    (hValid : ShStringValid bufPtr bs pos) {ab : AllocaId → BitVec 64}
    {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac}
    (base : Nat) (hBaseLo : 2 ≤ base) (hBaseHi : base ≤ 36)
    (neg : Bool) (lim : BitVec 64) (idx : Nat) (hIdx : idx < bs.length) :
    let r := intscanAccum bs idx base 0#64 false
    let fin := intscanFinish neg r.1 r.2.1 lim
    intscanState symAddr fPtr bufPtr tp bs (idx + 1) shcnt oldErrno dq ⊢
      IntscanWpBlk onExit symAddr fPtr tp ab
        (intscanRetPost symAddr fPtr bufPtr tp bs fin.1 r.2.2 shcnt (fin.2.getD oldErrno) dq)
        51 [.int .w64 (bs[idx].zeroExtend 64), .int .w64 lim, .int .w64 (BitVec.ofNat 64 base),
            .int .w64 fPtr, .int .w64 (if neg then 0xffffffff#64 else 0#64),
            .int .w64 (symAddr symTable)] := by
  dsimp only
  unfold intscanState intscanRodataMem
  prog_steps_block
  rw [trunc32_zext64_bv8, table_addr_eq_direct]
  have hTLen : bs[idx].toNat + 1 < intscanTableCanonAtom.bytes.length := by
    rw [intscanTableCanonAtom_bytes_eq, intscanTableBytes_length]; omega
  prog_steps_block
  rw [table_getElem, ofNat64_trunc32 base (by omega)]
  by_cases hd : intscanDigitVal bs[idx] < base
  · have hCond : BitVec.ule (BitVec.ofNat 32 base)
        ((BitVec.ofNat 8 (intscanDigitVal bs[idx])).zeroExtend 32) = false := by
      rw [u32_le_iff_not_digitVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)]
      simp [hd]
    prog_branch_false
    prog_steps_block
    exact Entails.trans (by unfold intscanState intscanRodataMem; sep_perm)
      (wp_b54 hValid base hBaseLo hBaseHi neg lim (bs.length - idx) idx 0#32 rfl hIdx hd (by decide))
  · have hCond : BitVec.ule (BitVec.ofNat 32 base)
        ((BitVec.ofNat 8 (intscanDigitVal bs[idx])).zeroExtend 32) = true := by
      rw [u32_le_iff_not_digitVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)]
      simp [hd]
    prog_branch_true
    prog_steps_block
    rw [intscanAccum_step_stop bs idx base 0#64 false hIdx hd]
    have h81 := wp_b81 (onExit := onExit) (symAddr := symAddr) (fPtr := fPtr) (bufPtr := bufPtr)
      (tp := tp) (bs := bs) (ab := ab) (shcnt := shcnt) (oldErrno := oldErrno) (dq := dq)
      hValid base hBaseLo hBaseHi neg 0#64 lim idx hIdx
    simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte] at h81
    exact Entails.trans (by unfold intscanState intscanRodataMem; sep_perm) h81

/-! ## 3. Power-of-2 Shift Accumulation Path (`B64..B78`) -/

/-- `B77` (`0x4e4`): 64-bit power-of-2 shift accumulation loop. -/
theorem wp_b77 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {pos : Nat}
    (hValid : ShStringValid bufPtr bs pos) {ab : AllocaId → BitVec 64}
    {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac}
    (base : Nat) (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32)
    (neg : Bool) (lim : BitVec 64) :
    let s := intscanPow2Shift base
    let limit := 0xffffffffffffffff#64 >>> s
    ∀ (rem idx : Nat) (y : BitVec 64), bs.length - idx = rem → (hlt : idx < bs.length) →
      intscanDigitVal bs[idx] < base → y ≤ limit →
      let r := intscanAccum bs idx base y false
      let fin := intscanFinish neg r.1 r.2.1 lim
      intscanState symAddr fPtr bufPtr tp bs (idx + 1) shcnt oldErrno dq ⊢
        IntscanWpBlk onExit symAddr fPtr tp ab
          (intscanRetPost symAddr fPtr bufPtr tp bs fin.1 r.2.2 shcnt (fin.2.getD oldErrno) dq)
          77 [.int .w64 lim, .int .w64 (BitVec.ofNat 64 base), .int .w64 fPtr, .int .w64 y,
              .int .w64 (if neg then 0xffffffff#64 else 0#64), .int .w64 (symAddr symTable),
              .int .w64 ((BitVec.ofNat 8 (intscanDigitVal bs[idx])).zeroExtend 64),
              .int .w64 ((BitVec.ofNat 8 s).zeroExtend 64), .int .w64 limit] := by
  intro s limit rem
  have hsLe : s ≤ 5 := pow2_shift_lt64 base hPow
  have hBaseEq : 2 ^ s = base := pow2_two_pow_shift base hPow
  have hBaseLo : 2 ≤ base := by rcases hPow with rfl | rfl | rfl | rfl | rfl <;> omega
  have hBaseHi : base ≤ 36 := by rcases hPow with rfl | rfl | rfl | rfl | rfl <;> omega
  have hsMod : ((BitVec.ofNat 8 s).zeroExtend 64).toNat % 64 = s := by
    rw [bv8_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  induction rem with
  | zero => intro idx _ hrem hlt _ _; omega
  | succ rem ih =>
    intro idx y hrem hlt hd hyLe
    dsimp only
    have hNext : idx + 1 < bs.length :=
      next_lt_of_ne_zero hValid.1 hlt (digitVal_lt_base_ne_zero hBaseHi hd)
    have hNe : bufPtr + BitVec.ofNat 64 (idx + 1) ≠ 0xffffffffffffffff#64 :=
      hValid.addr_ne_neg1 (by omega)
    have hno : y.toNat * base + intscanDigitVal bs[idx] < 2 ^ 64 := by
      rw [← hBaseEq]
      exact (shift_no_ovf_iff y s (intscanDigitVal bs[idx]) (by omega) (by omega)).mpr hyLe
    have hmul : y.toNat * 2 ^ s < 2 ^ 64 := by rw [hBaseEq]; omega
    have hdLt8 : intscanDigitVal bs[idx] < 256 := by have := intscanDigitVal_le_255 bs[idx]; omega
    have hd64 : ((BitVec.ofNat 8 (intscanDigitVal bs[idx])).zeroExtend 64).toNat =
        intscanDigitVal bs[idx] := by
      rw [bv8_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdLt8]
    have hYnext : (y <<< (((BitVec.ofNat 8 s).zeroExtend 64).toNat % 64)) |||
        (BitVec.ofNat 8 (intscanDigitVal bs[idx])).zeroExtend 64 =
        BitVec.ofNat 64 (y.toNat * base + intscanDigitVal bs[idx]) := by
      rw [hsMod, shift_or_eq_mul_add y _ s (by rw [hd64, hBaseEq]; exact hd) hmul, hBaseEq, hd64]
    rw [intscanAccum_step_ok bs idx base y hlt hd hno]
    generalize hY' : BitVec.ofNat 64 (y.toNat * base + intscanDigitVal bs[idx]) = y' at hYnext ⊢
    unfold intscanState shFileMem intscanRodataMem
    prog_steps_block
    prog_branch_false
    prog_steps_block
    rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
    prog_steps_block
    rw [trunc32_zext64_bv8, table_addr_eq_direct]
    have hTLen : bs[idx + 1].toNat + 1 < intscanTableCanonAtom.bytes.length := by
      rw [intscanTableCanonAtom_bytes_eq, intscanTableBytes_length]; omega
    prog_steps_block
    rw [table_getElem, hYnext, ofNat64_trunc32 base (by omega)]
    by_cases hd' : intscanDigitVal bs[idx + 1] < base
    · have hLtBase : ((BitVec.ofNat 8 (intscanDigitVal bs[idx + 1])).zeroExtend 32).toNat <
          (BitVec.ofNat 32 base).toNat := by
        rw [digitVal_zext32_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)]
        exact hd'
      by_cases hy' : y' ≤ limit
      · have hyLe' : y'.toNat ≤ limit.toNat := BitVec.le_def.mp hy'
        prog_branch_false
        exact Entails.trans (by unfold intscanState shFileMem intscanRodataMem; sep_perm)
          (ih (idx + 1) y' (by omega) hNext hd' hy')
      · have hyGt' : limit.toNat < y'.toNat := by
          have := mt BitVec.le_def.mpr hy'; omega
        prog_branch_true
        have hno' : ¬ y'.toNat * base + intscanDigitVal bs[idx + 1] < 2 ^ 64 := fun hlt64 => by
          rw [← hBaseEq] at hlt64
          exact hy' ((shift_no_ovf_iff y' s (intscanDigitVal bs[idx + 1]) (by omega) (by omega)).mp hlt64)
        rw [intscanAccum_step_ovf bs (idx + 1) base y' hNext hd' hno', intscanAccum_ovf_true]
        have h81 := wp_b81 (onExit := onExit) (symAddr := symAddr) (fPtr := fPtr) (bufPtr := bufPtr)
          (tp := tp) (bs := bs) (ab := ab) (shcnt := shcnt) (oldErrno := oldErrno) (dq := dq)
          hValid base hBaseLo hBaseHi neg y' lim (idx + 1) hNext
        simp only [hd', decide_true, ↓reduceIte] at h81
        exact Entails.trans (by unfold intscanState shFileMem intscanRodataMem; sep_perm) h81
    · have hNotLtBase : ¬ ((BitVec.ofNat 8 (intscanDigitVal bs[idx + 1])).zeroExtend 32).toNat <
          (BitVec.ofNat 32 base).toNat := by
        rw [digitVal_zext32_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)]
        exact hd'
      prog_branch_true
      rw [intscanAccum_step_stop bs (idx + 1) base y' false hNext hd']
      have h81 := wp_b81 (onExit := onExit) (symAddr := symAddr) (fPtr := fPtr) (bufPtr := bufPtr)
        (tp := tp) (bs := bs) (ab := ab) (shcnt := shcnt) (oldErrno := oldErrno) (dq := dq)
        hValid base hBaseLo hBaseHi neg y' lim (idx + 1) hNext
      simp only [hd', decide_false, Bool.false_eq_true, ↓reduceIte] at h81
      exact Entails.trans (by unfold intscanState shFileMem intscanRodataMem; sep_perm) h81

/-- `B72` (`0x4a4`): transition from 32-bit power-of-2 loop to 64-bit power-of-2 loop. -/
theorem wp_b72 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {pos : Nat}
    (hValid : ShStringValid bufPtr bs pos) {ab : AllocaId → BitVec 64}
    {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac}
    (base : Nat) (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32)
    (neg : Bool) (lim : BitVec 64) (idx : Nat) (hIdx : idx < bs.length) (x : BitVec 32) :
    let s := intscanPow2Shift base
    let r := intscanAccum bs idx base (x.zeroExtend 64) false
    let fin := intscanFinish neg r.1 r.2.1 lim
    intscanState symAddr fPtr bufPtr tp bs (idx + 1) shcnt oldErrno dq ⊢
      IntscanWpBlk onExit symAddr fPtr tp ab
        (intscanRetPost symAddr fPtr bufPtr tp bs fin.1 r.2.2 shcnt (fin.2.getD oldErrno) dq)
        72 [.int .w64 (bs[idx].zeroExtend 64), .int .w64 lim, .int .w64 (BitVec.ofNat 64 base),
            .int .w64 fPtr, .int .w64 (x.zeroExtend 64),
            .int .w64 (if neg then 0xffffffff#64 else 0#64), .int .w64 (symAddr symTable),
            .int .w64 ((BitVec.ofNat 8 (intscanDigitVal bs[idx])).zeroExtend 64),
            .int .w64 ((BitVec.ofNat 8 s).zeroExtend 64)] := by
  dsimp only
  have hsLe : intscanPow2Shift base ≤ 5 := pow2_shift_lt64 base hPow
  have hBaseEq : 2 ^ intscanPow2Shift base = base := pow2_two_pow_shift base hPow
  have hBaseLo : 2 ≤ base := by rcases hPow with rfl | rfl | rfl | rfl | rfl <;> omega
  have hBaseHi : base ≤ 36 := by rcases hPow with rfl | rfl | rfl | rfl | rfl <;> omega
  prog_steps_block
  rw [ofNat64_trunc32 base (by omega), trunc32_zext64_bv8]
  by_cases hd : intscanDigitVal bs[idx] < base
  · have hCond : BitVec.ule (BitVec.ofNat 32 base)
        ((BitVec.ofNat 8 (intscanDigitVal bs[idx])).zeroExtend 32) = false := by
      rw [u32_le_iff_not_digitVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)]
      simp [hd]
    prog_branch_false
    prog_steps_block
    have hsMod : ((BitVec.ofNat 8 (intscanPow2Shift base)).zeroExtend 64).toNat % 64 =
        intscanPow2Shift base := by
      rw [bv8_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hLimEq : (0xffffffffffffffff#64 : BitVec 64) >>>
        (((BitVec.ofNat 8 (intscanPow2Shift base)).zeroExtend 64).toNat % 64) =
        0xffffffffffffffff#64 >>> intscanPow2Shift base := by rw [hsMod]
    have hxLe : x.zeroExtend 64 ≤ 0xffffffffffffffff#64 >>> intscanPow2Shift base := by
      have hno : (x.zeroExtend 64).toNat * 2 ^ intscanPow2Shift base + intscanDigitVal bs[idx] < 2 ^ 64 := by
        rw [zext64_toNat, hBaseEq]
        have hx := x.isLt
        have hmul := Nat.mul_le_mul (Nat.le_of_lt hx) hBaseHi
        omega
      exact (shift_no_ovf_iff _ _ _ (by omega) (by omega)).mp hno
    have hCond2 : BitVec.ule (x.zeroExtend 64)
        (0xffffffffffffffff#64 >>> (((BitVec.ofNat 8 (intscanPow2Shift base)).zeroExtend 64).toNat % 64)) = true := by
      rw [hLimEq, BitVec.ule, decide_eq_true_eq]; exact BitVec.le_def.mp hxLe
    prog_branch_true
    rw [hLimEq]
    exact wp_b77 hValid base hPow neg lim (bs.length - idx) idx (x.zeroExtend 64) rfl hIdx hd hxLe
  · have hCond : BitVec.ule (BitVec.ofNat 32 base)
        ((BitVec.ofNat 8 (intscanDigitVal bs[idx])).zeroExtend 32) = true := by
      rw [u32_le_iff_not_digitVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)]
      simp [hd]
    prog_branch_true
    rw [intscanAccum_step_stop bs idx base (x.zeroExtend 64) false hIdx hd]
    have h81 := wp_b81 (onExit := onExit) (symAddr := symAddr) (fPtr := fPtr) (bufPtr := bufPtr)
      (tp := tp) (bs := bs) (ab := ab) (shcnt := shcnt) (oldErrno := oldErrno) (dq := dq)
      hValid base hBaseLo hBaseHi neg (x.zeroExtend 64) lim idx hIdx
    simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte] at h81
    exact h81

/-- `B69` (`0x47c`): 32-bit power-of-2 shift accumulation loop. -/
theorem wp_b69 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {pos : Nat}
    (hValid : ShStringValid bufPtr bs pos) {ab : AllocaId → BitVec 64}
    {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac}
    (base : Nat) (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32)
    (neg : Bool) (lim : BitVec 64) :
    let s := intscanPow2Shift base
    ∀ (rem idx : Nat) (x : BitVec 32), bs.length - idx = rem → (hlt : idx < bs.length) →
      intscanDigitVal bs[idx] < base → x.toNat ≤ 0x07ffffff →
      let r := intscanAccum bs idx base (x.zeroExtend 64) false
      let fin := intscanFinish neg r.1 r.2.1 lim
      intscanState symAddr fPtr bufPtr tp bs (idx + 1) shcnt oldErrno dq ⊢
        IntscanWpBlk onExit symAddr fPtr tp ab
          (intscanRetPost symAddr fPtr bufPtr tp bs fin.1 r.2.2 shcnt (fin.2.getD oldErrno) dq)
          69 [.int .w64 lim, .int .w64 (BitVec.ofNat 64 base), .int .w64 fPtr,
              .int .w64 (x.zeroExtend 64), .int .w64 (if neg then 0xffffffff#64 else 0#64),
              .int .w64 (symAddr symTable),
              .int .w64 ((BitVec.ofNat 8 (intscanDigitVal bs[idx])).zeroExtend 64),
              .int .w64 ((BitVec.ofNat 8 s).zeroExtend 64)] := by
  intro s rem
  have hsLe : s ≤ 5 := pow2_shift_lt64 base hPow
  have hBaseEq : 2 ^ s = base := pow2_two_pow_shift base hPow
  have hBaseLo : 2 ≤ base := by rcases hPow with rfl | rfl | rfl | rfl | rfl <;> omega
  have hBaseHi : base ≤ 36 := by rcases hPow with rfl | rfl | rfl | rfl | rfl <;> omega
  have hBaseLe32 : base ≤ 32 := by rcases hPow with rfl | rfl | rfl | rfl | rfl <;> omega
  have hsMod32 : (((BitVec.ofNat 8 s).zeroExtend 64).truncate 32).toNat % 32 = s := by
    rw [trunc32_zext64_bv8, bv8_zext32_toNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  induction rem with
  | zero => intro idx _ hrem hlt _ _; omega
  | succ rem ih =>
    intro idx x hrem hlt hd hxLe
    dsimp only
    have hNext : idx + 1 < bs.length :=
      next_lt_of_ne_zero hValid.1 hlt (digitVal_lt_base_ne_zero hBaseHi hd)
    have hNe : bufPtr + BitVec.ofNat 64 (idx + 1) ≠ 0xffffffffffffffff#64 :=
      hValid.addr_ne_neg1 (by omega)
    have hmul32 : x.toNat * 2 ^ s < 2 ^ 32 := by
      rw [hBaseEq]; have := Nat.mul_le_mul hxLe hBaseLe32; omega
    have htot32 : x.toNat * base + intscanDigitVal bs[idx] < 2 ^ 32 := by
      have := Nat.mul_le_mul hxLe hBaseLe32; omega
    have hno : (x.zeroExtend 64).toNat * base + intscanDigitVal bs[idx] < 2 ^ 64 := by
      rw [zext64_toNat]; omega
    have hdLt8 : intscanDigitVal bs[idx] < 256 := by have := intscanDigitVal_le_255 bs[idx]; omega
    have hd32 : ((BitVec.ofNat 8 (intscanDigitVal bs[idx])).zeroExtend 32).toNat =
        intscanDigitVal bs[idx] := by
      rw [bv8_zext32_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdLt8]
    have hStep : ((BitVec.ofNat 8 (intscanDigitVal bs[idx])).zeroExtend 32 ||| (x <<< s)).zeroExtend 64 =
        BitVec.ofNat 64 (x.toNat * base + intscanDigitVal bs[idx]) := by
      rw [BitVec.or_comm, shift_or_eq_mul_add x _ s (by rw [hd32, hBaseEq]; exact hd) hmul32,
          hBaseEq, hd32, zext64_ofNat32 _ htot32]
    rw [intscanAccum_step_ok bs idx base (x.zeroExtend 64) hlt hd hno, zext64_toNat x, ← hStep]
    unfold intscanState shFileMem intscanRodataMem
    prog_steps_block
    prog_branch_false
    prog_steps_block
    rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
    prog_steps_block
    rw [trunc32_zext64_bv8, table_addr_eq_direct]
    have hTLen : bs[idx + 1].toNat + 1 < intscanTableCanonAtom.bytes.length := by
      rw [intscanTableCanonAtom_bytes_eq, intscanTableBytes_length]; omega
    prog_steps_block
    rw [table_getElem, ofNat64_trunc32 base (by omega), hsMod32, trunc32_zext64_bv8]
    have hLsr := pow2_u32_lsr27_zero_iff x s (BitVec.ofNat 8 (intscanDigitVal bs[idx]))
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdLt8]; omega)
    rw [BitVec.or_comm (x <<< s)] at hLsr
    generalize ((BitVec.ofNat 8 (intscanDigitVal bs[idx])).zeroExtend 32 ||| (x <<< s)) = x' at hLsr ⊢
    by_cases hd' : intscanDigitVal bs[idx + 1] < base
    · have hLtBase : ((BitVec.ofNat 8 (intscanDigitVal bs[idx + 1])).zeroExtend 32).toNat <
          (BitVec.ofNat 32 base).toNat := by
        rw [digitVal_zext32_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)]
        exact hd'
      by_cases hx' : x'.toNat ≤ 0x07ffffff
      · have hZero : (x <<< s) >>> 27 = 0#32 := by
          rw [decide_eq_true hx'] at hLsr; exact beq_iff_eq.mp hLsr
        prog_branch_true
        exact Entails.trans (by unfold intscanState shFileMem intscanRodataMem; sep_perm)
          (ih (idx + 1) x' (by omega) hNext hd' hx')
      · have hNonZero : (x <<< s) >>> 27 ≠ 0#32 := by
          rw [decide_eq_false hx'] at hLsr; exact beq_eq_false_iff_ne.mp hLsr
        prog_branch_false
        exact Entails.trans (by unfold intscanState shFileMem intscanRodataMem; sep_perm)
          (wp_b72 hValid base hPow neg lim (idx + 1) hNext x')
    · have hNotLtBase : ¬ ((BitVec.ofNat 8 (intscanDigitVal bs[idx + 1])).zeroExtend 32).toNat <
          (BitVec.ofNat 32 base).toNat := by
        rw [digitVal_zext32_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)]
        exact hd'
      prog_branch_false
      exact Entails.trans (by unfold intscanState shFileMem intscanRodataMem; sep_perm)
        (wp_b72 hValid base hPow neg lim (idx + 1) hNext x')

/-- `B65` (`0x424`): power-of-2 fast-path entry (`base ∈ {2, 4, 8, 16, 32}`). -/
theorem wp_b65 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {pos : Nat}
    (hValid : ShStringValid bufPtr bs pos) {ab : AllocaId → BitVec 64}
    {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac}
    (base : Nat) (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32)
    (neg : Bool) (lim : BitVec 64) (idx : Nat) (hIdx : idx < bs.length) :
    let r := intscanAccum bs idx base 0#64 false
    let fin := intscanFinish neg r.1 r.2.1 lim
    intscanState symAddr fPtr bufPtr tp bs (idx + 1) shcnt oldErrno dq ⊢
      IntscanWpBlk onExit symAddr fPtr tp ab
        (intscanRetPost symAddr fPtr bufPtr tp bs fin.1 r.2.2 shcnt (fin.2.getD oldErrno) dq)
        65 [.int .w64 (bs[idx].zeroExtend 64), .int .w64 lim, .int .w64 (BitVec.ofNat 64 base),
            .int .w64 fPtr, .int .w64 (if neg then 0xffffffff#64 else 0#64),
            .int .w64 (symAddr symTable)] := by
  dsimp only
  have hBaseLo : 2 ≤ base := by rcases hPow with rfl | rfl | rfl | rfl | rfl <;> omega
  have hBaseHi : base ≤ 36 := by rcases hPow with rfl | rfl | rfl | rfl | rfl <;> omega
  unfold intscanState intscanRodataMem
  prog_steps_block
  rw [trunc32_zext64_bv8, table_addr_eq_direct]
  have hTLen : bs[idx].toNat + 1 < intscanTableCanonAtom.bytes.length := by
    rw [intscanTableCanonAtom_bytes_eq, intscanTableBytes_length]; omega
  prog_steps_block
  rw [table_getElem, ofNat64_trunc32 base (by omega)]
  by_cases hd : intscanDigitVal bs[idx] < base
  · have hCond : BitVec.ule (BitVec.ofNat 32 base)
        ((BitVec.ofNat 8 (intscanDigitVal bs[idx])).zeroExtend 32) = false := by
      rw [u32_le_iff_not_digitVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)]
      simp [hd]
    prog_branch_false
    prog_steps_block
    rw [progArch_symAddr_intscan, show symAddr 4 = symAddr symShift from rfl,
        ofNat64_trunc32 base (by omega)]
    have hUbfx := shift_ubfx_eq (BitVec.ofNat 32 base) (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)]; exact hPow)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)] at hUbfx
    rw [hUbfx]
    have hSLen : (((0x17 * base) >>> 5) &&& 7) < intscanShiftCanonAtom.bytes.length := by
      rw [intscanShiftCanonAtom_bytes_eq, intscanShiftTableList_length]
      rcases hPow with rfl | rfl | rfl | rfl | rfl <;> decide
    prog_steps_block
    rw [shift_table_getElem base hPow]
    exact Entails.trans (by unfold intscanState intscanRodataMem; sep_perm)
      (wp_b69 hValid base hPow neg lim (bs.length - idx) idx 0#32 rfl hIdx hd (by decide))
  · have hCond : BitVec.ule (BitVec.ofNat 32 base)
        ((BitVec.ofNat 8 (intscanDigitVal bs[idx])).zeroExtend 32) = true := by
      rw [u32_le_iff_not_digitVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)]
      simp [hd]
    prog_branch_true
    prog_steps_block
    rw [intscanAccum_step_stop bs idx base 0#64 false hIdx hd]
    have h81 := wp_b81 (onExit := onExit) (symAddr := symAddr) (fPtr := fPtr) (bufPtr := bufPtr)
      (tp := tp) (bs := bs) (ab := ab) (shcnt := shcnt) (oldErrno := oldErrno) (dq := dq)
      hValid base hBaseLo hBaseHi neg 0#64 lim idx hIdx
    simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte] at h81
    exact Entails.trans (by unfold intscanState intscanRodataMem; sep_perm) h81

/-! ## 4. Unified Accumulation Dispatchers (`B64`, `B50`, `B49`, `B30`) -/

/-- `B64` (`0x40c`): octal (`base = 8`) entry after leading `'0'` with `base == 0`. -/
theorem wp_b64 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {pos : Nat}
    (hValid : ShStringValid bufPtr bs pos) {ab : AllocaId → BitVec 64}
    {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac} (neg : Bool) (lim : BitVec 64)
    (idx : Nat) (hIdx : idx < bs.length) :
    let r := intscanAccum bs idx 8 0#64 false
    let fin := intscanFinish neg r.1 r.2.1 lim
    intscanState symAddr fPtr bufPtr tp bs (idx + 1) shcnt oldErrno dq ⊢
      IntscanWpBlk onExit symAddr fPtr tp ab
        (intscanRetPost symAddr fPtr bufPtr tp bs fin.1 r.2.2 shcnt (fin.2.getD oldErrno) dq)
        64 [.int .w64 (bs[idx].zeroExtend 64), .int .w64 lim, .int .w64 fPtr,
            .int .w64 (if neg then 0xffffffff#64 else 0#64)] := by
  dsimp only
  prog_steps_block
  rw [progArch_symAddr_intscan, show symAddr 1 = symAddr symTable from rfl]
  exact wp_b65 hValid 8 (Or.inr (Or.inr (Or.inl rfl))) neg lim idx hIdx

/-- `B50` (`0x30c`): non-base-10 dispatcher (`(base & (base - 1)) == 0` → `B65`, else `B51`). -/
theorem wp_b50 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {pos : Nat}
    (hValid : ShStringValid bufPtr bs pos) {ab : AllocaId → BitVec 64}
    {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac}
    (base : Nat) (hBaseLo : 2 ≤ base) (hBaseHi : base ≤ 36)
    (neg : Bool) (lim : BitVec 64) (idx : Nat) (hIdx : idx < bs.length) :
    let r := intscanAccum bs idx base 0#64 false
    let fin := intscanFinish neg r.1 r.2.1 lim
    intscanState symAddr fPtr bufPtr tp bs (idx + 1) shcnt oldErrno dq ⊢
      IntscanWpBlk onExit symAddr fPtr tp ab
        (intscanRetPost symAddr fPtr bufPtr tp bs fin.1 r.2.2 shcnt (fin.2.getD oldErrno) dq)
        50 [.int .w64 (bs[idx].zeroExtend 64), .int .w64 lim, .int .w64 (BitVec.ofNat 64 base),
            .int .w64 fPtr, .int .w64 (if neg then 0xffffffff#64 else 0#64)] := by
  dsimp only
  prog_steps_block
  rw [progArch_symAddr_intscan, show symAddr 1 = symAddr symTable from rfl,
      ofNat64_trunc32 base (by omega)]
  have hAnd := pow2_base_and_sub1_eq_zero_iff (BitVec.ofNat 32 base)
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)]; exact hBaseLo)
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)]; exact hBaseHi)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)] at hAnd
  by_cases hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32
  · rw [decide_eq_true hPow] at hAnd
    prog_branch_true
    exact wp_b65 hValid base hPow neg lim idx hIdx
  · rw [decide_eq_false hPow] at hAnd
    prog_branch_false
    exact wp_b51 hValid base hBaseLo hBaseHi neg lim idx hIdx

/-- `B49` (`0x308`): hexadecimal (`base = 16`) entry after `"0x"` + hex digit. -/
theorem wp_b49 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {pos : Nat}
    (hValid : ShStringValid bufPtr bs pos) {ab : AllocaId → BitVec 64}
    {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac} (neg : Bool) (lim : BitVec 64)
    (idx : Nat) (hIdx : idx < bs.length) :
    let r := intscanAccum bs idx 16 0#64 false
    let fin := intscanFinish neg r.1 r.2.1 lim
    intscanState symAddr fPtr bufPtr tp bs (idx + 1) shcnt oldErrno dq ⊢
      IntscanWpBlk onExit symAddr fPtr tp ab
        (intscanRetPost symAddr fPtr bufPtr tp bs fin.1 r.2.2 shcnt (fin.2.getD oldErrno) dq)
        49 [.int .w64 (bs[idx].zeroExtend 64), .int .w64 lim, .int .w64 fPtr,
            .int .w64 (if neg then 0xffffffff#64 else 0#64)] := by
  dsimp only
  prog_steps_block
  exact wp_b50 hValid 16 (by omega) (by omega) neg lim idx hIdx

/-- `B30` (`0x1ec`): unified digit-accumulation dispatcher for any `2 ≤ base ≤ 36`. -/
theorem wp_b30 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {pos : Nat}
    (hValid : ShStringValid bufPtr bs pos) {ab : AllocaId → BitVec 64}
    {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac}
    (base : Nat) (hBaseLo : 2 ≤ base) (hBaseHi : base ≤ 36)
    (neg : Bool) (lim : BitVec 64) (idx : Nat) (hIdx : idx < bs.length) :
    let r := intscanAccum bs idx base 0#64 false
    let fin := intscanFinish neg r.1 r.2.1 lim
    intscanState symAddr fPtr bufPtr tp bs (idx + 1) shcnt oldErrno dq ⊢
      IntscanWpBlk onExit symAddr fPtr tp ab
        (intscanRetPost symAddr fPtr bufPtr tp bs fin.1 r.2.2 shcnt (fin.2.getD oldErrno) dq)
        30 [.int .w64 (bs[idx].zeroExtend 64), .int .w64 lim, .int .w64 (BitVec.ofNat 64 base),
            .int .w64 fPtr, .int .w64 (if neg then 0xffffffff#64 else 0#64)] := by
  dsimp only
  prog_steps_block
  rw [ofNat64_trunc32 base (by omega)]
  by_cases h10 : base = 10
  · subst h10
    have hNe : (BitVec.ofNat 32 10 != 10#32) = false := rfl
    prog_branch_false
    exact wp_b31 hValid neg lim idx hIdx
  · have hNe : (BitVec.ofNat 32 base != 10#32) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h; have hto := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)] at hto
      exact h10 hto
    prog_branch_true
    exact wp_b50 hValid base hBaseLo hBaseHi neg lim idx hIdx

end

end VerifiedLibraries.Musl.Intscan
