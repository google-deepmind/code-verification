/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import CaseStudies.Ryu.Proofs.V2.Format32.Join
public import CaseStudies.Ryu.Proofs.Shared.Format32.PrettyLemmas
import CaseStudies.Ryu.Proofs.V2.Format32.PrettyEpi

/-!
# `ryu::pretty::format32` Output Stage: Shared `write_mantissa` Lemmas (`CaseStudies.Ryu.Proofs.Format32.PrettyWm`)

- **Role:** `Role::Proof` (untrusted).
- **Key Exports** (namespace `CaseStudies.Ryu.Format32Pretty`):
  - Pure `writeSlice` combinators (`comb1e4`, `comb100`, `comb_pair_2`) for the 4 inlined
    `write_mantissa` copies in `format32Atom`.
  - Pure BitVec magic-division identities (`wm_div1e4`, `wm_mod1e4`, `wm_div100`, `wm_mod100`,
    `wm_div100_small`, `wm_mod100_small`) and `DIGIT_TABLE` index helpers.
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2.Format32Pretty
open CaseStudies.Ryu CaseStudies.Ryu.Format32Pretty CaseStudies.Ryu.Proofs.V2

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

/-! ## 1. `writeSlice` Digit-Assembly Combinators -/

theorem comb1e4 (bs : List (BitVec 8)) (d endOff : Nat) (hd : 10000 ≤ d)
    (hoff : decimalLength d ≤ endOff) (hbound : endOff ≤ bs.length) :
    writeSlice
      (writeSlice (writeSlice bs (endOff - 4) (pr (d % 10000 / 100)))
        (endOff - 2) (pr (d % 10000 % 100)))
      (endOff - decimalLength d) (asc (d / 10000)) =
    writeSlice bs (endOff - decimalLength d) (asc d) := by
  have hdl : decimalLength d = decimalLength (d / 10000) + 4 := dl_ge1e4 hd
  have h1 : writeSlice (writeSlice bs (endOff - 4) (pr (d % 10000 / 100)))
      (endOff - 2) (pr (d % 10000 % 100)) =
      writeSlice bs (endOff - 4) (pr (d % 10000 / 100) ++ pr (d % 10000 % 100)) := by
    have heq : endOff - 2 = (endOff - 4) + (pr (d % 10000 / 100)).length := by simp; omega
    rw [heq, write_append' _ _ _ _ (by simp; omega)]
  rw [h1]
  have h2 : endOff - 4 = (endOff - decimalLength d) + (asc (d / 10000)).length := by
    rw [asc_length]; omega
  rw [h2, write_append _ _ _ _ (by rw [asc_length]; simp; omega), ← asc_ge1e4 hd]

theorem comb100 (bs : List (BitVec 8)) (d endOff : Nat) (hd : 100 ≤ d)
    (hoff : decimalLength d ≤ endOff) (hbound : endOff ≤ bs.length) :
    writeSlice (writeSlice bs (endOff - 2) (pr (d % 100)))
      (endOff - decimalLength d) (asc (d / 100)) =
    writeSlice bs (endOff - decimalLength d) (asc d) := by
  have hdl : decimalLength d = decimalLength (d / 100) + 2 := dl_ge100 hd
  have h2 : endOff - 2 = (endOff - decimalLength d) + (asc (d / 100)).length := by
    rw [asc_length]; omega
  rw [h2, write_append _ _ _ _ (by rw [asc_length]; simp; omega), ← asc_ge100 hd]

/-! ## 2. Pointer & Offset Arithmetic -/

theorem buf_add_sub_ofNat (buf : BitVec 64) {off k : Nat} (hk : k ≤ off) (hoff : off < 2 ^ 64) :
    buf + BitVec.ofNat 64 off - BitVec.ofNat 64 k = buf + BitVec.ofNat 64 (off - k) := by
  have h : BitVec.ofNat 64 off - BitVec.ofNat 64 k = BitVec.ofNat 64 (off - k) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, h]

theorem buf_add_sub_4 (buf : BitVec 64) {off : Nat} (h4 : 4 ≤ off) (hoff : off < 2 ^ 64) :
    buf + BitVec.ofNat 64 off - 4#64 = buf + BitVec.ofNat 64 (off - 4) :=
  buf_add_sub_ofNat buf h4 hoff

theorem buf_add_sub_2 (buf : BitVec 64) {off : Nat} (h2 : 2 ≤ off) (hoff : off < 2 ^ 64) :
    buf + BitVec.ofNat 64 off - 2#64 = buf + BitVec.ofNat 64 (off - 2) :=
  buf_add_sub_ofNat buf h2 hoff

theorem buf_add_sub_1 (buf : BitVec 64) {off : Nat} (h1 : 1 ≤ off) (hoff : off < 2 ^ 64) :
    buf + BitVec.ofNat 64 off - 1#64 = buf + BitVec.ofNat 64 (off - 1) :=
  buf_add_sub_ofNat buf h1 hoff

theorem buf_add_add_ofNat (buf : BitVec 64) (a b : Nat) :
    buf + BitVec.ofNat 64 a + BitVec.ofNat 64 b = buf + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem buf_split_sub1 (buf : BitVec 64) {off : Nat} (h : 1 ≤ off) :
    buf + BitVec.ofNat 64 off = buf + BitVec.ofNat 64 (off - 1) + 1#64 := by
  rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
    ← BitVec.ofNat_add, Nat.sub_add_cancel h]

theorem buf_split_sub2 (buf : BitVec 64) {off : Nat} (h : 2 ≤ off) :
    buf + BitVec.ofNat 64 off = buf + BitVec.ofNat 64 (off - 2) + 2#64 := by
  rw [BitVec.add_assoc, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
    ← BitVec.ofNat_add, Nat.sub_add_cancel h]

theorem buf_split_sub4 (buf : BitVec 64) {off : Nat} (h : 4 ≤ off) :
    buf + BitVec.ofNat 64 off = buf + BitVec.ofNat 64 (off - 4) + 4#64 := by
  rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
    ← BitVec.ofNat_add, Nat.sub_add_cancel h]

theorem dt_lsl1_toNat {i : Nat} (hi : i < 100) :
    (BitVec.ofNat 64 i <<< 1).toNat = 2 * i := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; simp; omega

theorem dt_uxtw1_toNat {i : Nat} (hi : i < 100) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 i)) <<< 1).toNat = 2 * i := by
  have hz : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 i)) = BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [hz, dt_lsl1_toNat hi]

/-! ## 3. Magic-Division BitVec Identities -/

theorem wm_div1e4_mul {d : Nat} (hd : d < 10 ^ 9) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) *
      BitVec.zeroExtend 64 (BitVec.truncate 32 0xd1b71759#64)) >>> 45 =
    BitVec.ofNat 64 (d / 10000) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul]
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  have h1 : d % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 = d := by omega
  have h2 : 0xd1b71759 % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 = 0xd1b71759 := by omega
  have hlt : d * 0xd1b71759 < 2 ^ 64 := by omega
  rw [h1, h2, Nat.mod_eq_of_lt hlt, div1e4 (by omega), Nat.mod_eq_of_lt (by omega)]

theorem wm_mod1e4_madd {d : Nat} (hd : d < 10 ^ 9) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (d / 10000))) *
          BitVec.zeroExtend 64 (BitVec.truncate 32 0xffffd8f0#64) +
          BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)))) =
    BitVec.ofNat 64 (d % 10000) := by
  have h1 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (d / 10000))) =
      BitVec.ofNat 64 (d / 10000) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have h2 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) =
      BitVec.ofNat 64 d := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have h3 : BitVec.zeroExtend 64 (BitVec.truncate 32 0xffffd8f0#64) =
      BitVec.ofNat 64 4294957296 := rfl
  rw [h1, h2, h3, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hlt : d / 10000 * 4294957296 + d < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  have heq : d / 10000 * 4294957296 + d = d % 10000 + d / 10000 * 2 ^ 32 := by omega
  rw [heq, Nat.add_mul_mod_self_right]
  omega

theorem wm_div100_mul {c : Nat} (hc : c < 10000) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c)) *
      BitVec.zeroExtend 64 (BitVec.truncate 32 0x51eb851f#64)) >>> 37 =
    BitVec.ofNat 64 (c / 100) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul]
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  have h1 : c % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 = c := by omega
  have h2 : 0x51eb851f % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 = 0x51eb851f := by omega
  have hlt : c * 0x51eb851f < 2 ^ 64 := by omega
  rw [h1, h2, Nat.mod_eq_of_lt hlt, div100 (by omega), Nat.mod_eq_of_lt (by omega)]

theorem wm_mod100_msub {c : Nat} (hc : c < 10000) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c)) -
          BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (c / 100))) *
            BitVec.zeroExtend 64 (BitVec.truncate 32 100#64))) =
    BitVec.ofNat 64 (c % 100) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_sub,
    BitVec.toNat_mul, BitVec.toNat_ofNat]
  have h1 : c % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 = c := by omega
  have h2 : c / 100 % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 = c / 100 := by omega
  have h3 : 100 % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 = 100 := by omega
  rw [h1, h2, h3]
  have hlt : c / 100 * 100 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  have hsub : (2 ^ 64 - c / 100 * 100 + c) % 2 ^ 64 = c % 100 := by omega
  rw [hsub]
  omega

theorem wm_div100_small {d : Nat} (hd : d < 10000) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        ((BitVec.zeroExtend 64
            (BitVec.truncate 32
              (BitVec.zeroExtend 64
                (BitVec.truncate 32 (BitVec.ofNat 64 (d / 4))) *
                BitVec.zeroExtend 64 (BitVec.truncate 32 5243#64)))) >>> 17)) =
    BitVec.ofNat 64 (d / 100) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have h1 : d / 4 % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 = d / 4 := by omega
  have h2 : 5243 % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 = 5243 := by omega
  rw [h1, h2]
  have hlt1 : d / 4 * 5243 < 2 ^ 32 := by omega
  have hlt2 : d / 4 * 5243 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2,
    div100_small hd]
  omega

theorem wm_and_ffff {x : Nat} (hx : x < 100) :
    BitVec.ofNat 64 x &&& 0xffff#64 = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  change x % 2 ^ 64 &&& (2 ^ 16 - 1) = x % 2 ^ 64
  rw [Nat.and_two_pow_sub_one_eq_mod]; omega

theorem wm_lsr4_trunc32 {d : Nat} (hd : d < 10 ^ 9) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) >>> 4) =
    BitVec.ofNat 32 (d / 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem wm_orr_wzr {d : Nat} (hd : d < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) =
    BitVec.ofNat 64 d := by
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem slt_ofNat64_iff {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
      ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
  simp only [decide_eq_decide]; omega

theorem wm_lsr4_eq {d : Nat} (hd : d < 10 ^ 9) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) >>> 4)) =
    BitVec.ofNat 64 (d / 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem wm_ubfx_2_14 {d : Nat} (hd : d < 10000) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) >>> 2) &&&
          BitVec.ofNat 64 (Nat.shiftLeft 1 14 - 1))) =
    BitVec.ofNat 64 (d / 4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have h1 : d % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 = d := by omega
  have h2 : (Nat.shiftLeft 1 14 - 1) % 2 ^ 64 = 2 ^ 14 - 1 := rfl
  rw [h1, h2, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- Exact stepper output for `ubfx wq, wd, #2, #14; mov wt, #5243; mul wq, wq, wt; lsr wq, wq, #17`. -/
theorem wm_tail100_quot_raw {d : Nat} (hd : d < 10000) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32 0#64 +
        BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) >>> 2 &&&
            BitVec.ofNat 64 (Nat.shiftLeft 1 14 - 1)) *
        BitVec.truncate 32 5243#64) >>> 17 =
    BitVec.ofNat 64 (d / 100) := by
  have hubfx : BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) >>> 2 &&&
        BitVec.ofNat 64 (Nat.shiftLeft 1 14 - 1)) = BitVec.ofNat 32 (d / 4) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_and,
      BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    have h1 : d % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 = d := by omega
    have h2 : (Nat.shiftLeft 1 14 - 1) % 2 ^ 64 = 2 ^ 14 - 1 := rfl
    rw [h1, h2, Nat.and_two_pow_sub_one_eq_mod]; omega
  rw [hubfx, show BitVec.truncate 32 0#64 = 0#32 from rfl, BitVec.zero_add,
      show BitVec.truncate 32 5243#64 = BitVec.ofNat 32 5243 from rfl, ← BitVec.ofNat_mul]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hlt1 : d / 4 * 5243 < 2 ^ 32 := by omega
  have hlt2 : d / 4 * 5243 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, div100_small hd]
  omega

/-- Exact stepper output for `msub wr, wq, #100, wd; and xr, xr, #0xffff` after rewriting `wq`. -/
theorem wm_tail100_rem_raw {d : Nat} (hd : d < 10000) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.ofNat 64 d) -
        BitVec.truncate 32 (BitVec.ofNat 64 (d / 100)) * BitVec.truncate 32 100#64) &&&
      65535#64 =
    BitVec.ofNat 64 (d % 100) := by
  have hsub : BitVec.truncate 32 (BitVec.ofNat 64 d) -
      BitVec.truncate 32 (BitVec.ofNat 64 (d / 100)) * BitVec.truncate 32 100#64 =
      BitVec.ofNat 32 (d % 100) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
    have h1 : d % 2 ^ 64 % 2 ^ 32 = d := by omega
    have h2 : d / 100 % 2 ^ 64 % 2 ^ 32 = d / 100 := by omega
    have h3 : 100 % 2 ^ 64 % 2 ^ 32 = 100 := by omega
    rw [h1, h2, h3, Nat.mod_eq_of_lt (by omega : d / 100 * 100 < 2 ^ 32)]
    omega
  rw [hsub]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  change (d % 100 % 2 ^ 32 % 2 ^ 64) &&& (2 ^ 16 - 1) = d % 100 % 2 ^ 64
  rw [Nat.and_two_pow_sub_one_eq_mod]; omega

/-- Exact stepper output for `mov w15, #5977; movk w15, #53687, lsl #16` (`0xd1b71759`). -/
theorem wm_const_div1e4 :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 5977#64) &&& 18446744069414649855#64 |||
          3518431232#64)) = 0xd1b71759#64 := by decide

/-- Exact stepper output for `mov w17, #34079; movk w17, #20971, lsl #16` (`0x51eb851f`). -/
theorem wm_const_div100 :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 34079#64) &&& 18446744069414649855#64 |||
          1374355456#64)) = 0x51eb851f#64 := by decide

/-- Exact stepper output for `madd w3, wq, #-10000, wd` (32-bit `wd + wq * 0xffffd8f0`). -/
theorem wm_loop_rem1e4_raw {d : Nat} (_hd : d < 10 ^ 9) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.ofNat 64 d) +
        BitVec.truncate 32 (BitVec.ofNat 64 (d / 10000)) *
          BitVec.truncate 32 0xffffd8f0#64) =
    BitVec.ofNat 64 (d % 10000) := by
  have h1 : BitVec.truncate 32 (BitVec.ofNat 64 d) = BitVec.ofNat 32 d := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have h2 : BitVec.truncate 32 (BitVec.ofNat 64 (d / 10000)) = BitVec.ofNat 32 (d / 10000) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have h3 : BitVec.truncate 32 0xffffd8f0#64 = BitVec.ofNat 32 4294957296 := rfl
  rw [h1, h2, h3, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have heq : d + d / 10000 * 4294957296 = d % 10000 + d / 10000 * 2 ^ 32 := by omega
  rw [heq, Nat.add_mul_mod_self_right]
  have : d % 10000 < 2 ^ 32 := by omega
  omega

/-- Exact stepper output for `umull x4, w3, w17; lsr x4, x4, #37` when `w3 = BitVec.ofNat 64 c`. -/
theorem wm_div100_mul_ofNat {c : Nat} (hc : c < 10000) :
    (BitVec.ofNat 64 c * BitVec.zeroExtend 64 (BitVec.truncate 32 0x51eb851f#64)) >>> 37 =
    BitVec.ofNat 64 (c / 100) := by
  have hz : BitVec.ofNat 64 c = BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [hz]; exact wm_div100_mul hc

/-- Exact stepper output for `msub wr, wq, #100, wc` (`wc - wq * 100`). -/
theorem wm_loop_rem100_raw {c : Nat} (hc : c < 10000) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.ofNat 64 c) -
        BitVec.truncate 32 (BitVec.ofNat 64 (c / 100)) *
          BitVec.truncate 32 100#64) =
    BitVec.ofNat 64 (c % 100) := by
  have hsub : BitVec.truncate 32 (BitVec.ofNat 64 c) -
      BitVec.truncate 32 (BitVec.ofNat 64 (c / 100)) * BitVec.truncate 32 100#64 =
      BitVec.ofNat 32 (c % 100) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
    have h1 : c % 2 ^ 64 % 2 ^ 32 = c := by omega
    have h2 : c / 100 % 2 ^ 64 % 2 ^ 32 = c / 100 := by omega
    have h3 : 100 % 2 ^ 64 % 2 ^ 32 = 100 := by omega
    rw [h1, h2, h3, Nat.mod_eq_of_lt (by omega : c / 100 * 100 < 2 ^ 32)]
    omega
  rw [hsub]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

/-- Exact stepper output for `madd` followed by `msub` in the 10000-loop. -/
theorem wm_loop_rem100_madd_raw {d : Nat} (hd : d < 10 ^ 9) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.ofNat 64 d) +
        BitVec.truncate 32 (BitVec.ofNat 64 (d / 10000)) * BitVec.truncate 32 0xffffd8f0#64 -
        BitVec.truncate 32 (BitVec.ofNat 64 (d % 10000 / 100)) * BitVec.truncate 32 100#64) =
    BitVec.ofNat 64 (d % 10000 % 100) := by
  have h1 : BitVec.truncate 32 (BitVec.ofNat 64 d) +
      BitVec.truncate 32 (BitVec.ofNat 64 (d / 10000)) * BitVec.truncate 32 0xffffd8f0#64 =
      BitVec.truncate 32 (BitVec.ofNat 64 (d % 10000)) := by
    have hm := congrArg (BitVec.truncate 32) (wm_loop_rem1e4_raw hd)
    simpa [BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le] using hm
  rw [h1]
  exact wm_loop_rem100_raw (by omega)

theorem f32Hi_refl_step {rb0 rb rb1 : MachineRegs} (hhi : F32Hi rb0 rb)
    (h22 : rb1.x22 = rb.x22) (h23 : rb1.x23 = rb.x23) (h24 : rb1.x24 = rb.x24)
    (h25 : rb1.x25 = rb.x25) (h26 : rb1.x26 = rb.x26) (h27 : rb1.x27 = rb.x27)
    (h28 : rb1.x28 = rb.x28)
    (hv8 : rb1.simd.v8 = rb.simd.v8) (hv9 : rb1.simd.v9 = rb.simd.v9)
    (hv10 : rb1.simd.v10 = rb.simd.v10) (hv11 : rb1.simd.v11 = rb.simd.v11)
    (hv12 : rb1.simd.v12 = rb.simd.v12) (hv13 : rb1.simd.v13 = rb.simd.v13)
    (hv14 : rb1.simd.v14 = rb.simd.v14) (hv15 : rb1.simd.v15 = rb.simd.v15) :
    F32Hi rb0 rb1 :=
  ⟨h22.trans hhi.1, h23.trans hhi.2.1, h24.trans hhi.2.2.1, h25.trans hhi.2.2.2.1,
   h26.trans hhi.2.2.2.2.1, h27.trans hhi.2.2.2.2.2.1, h28.trans hhi.2.2.2.2.2.2.1,
   by rw [hv8]; exact hhi.2.2.2.2.2.2.2.1, by rw [hv9]; exact hhi.2.2.2.2.2.2.2.2.1,
   by rw [hv10]; exact hhi.2.2.2.2.2.2.2.2.2.1, by rw [hv11]; exact hhi.2.2.2.2.2.2.2.2.2.2.1,
   by rw [hv12]; exact hhi.2.2.2.2.2.2.2.2.2.2.2.1, by rw [hv13]; exact hhi.2.2.2.2.2.2.2.2.2.2.2.2.1,
   by rw [hv14]; exact hhi.2.2.2.2.2.2.2.2.2.2.2.2.2.1, by rw [hv15]; exact hhi.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end CaseStudies.Ryu.Proofs.V2.Format32Pretty

end
