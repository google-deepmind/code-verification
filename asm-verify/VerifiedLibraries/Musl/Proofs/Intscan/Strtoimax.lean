/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Floatscan.Defs
public import VerifiedLibraries.Musl.Proofs.Interfaces
public import VerifiedLibraries.Musl.Proofs.Intscan.Atoms
public import VerifiedLibraries.Musl.Proofs.Pure.StrtoInt
public import VerifiedLibraries.Musl.Proofs.AtomTemplate

import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import ProofLib.Arm64.Object.PlacementTransport
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.IntscanStrtoimaxV4

/-!
# Verified Zig 0.17.1 `c.stdlib.strtoimax` (`VerifiedLibraries.Musl.Proofs.Intscan.Strtoimax`)

Parametric ProofLib V5 (Tier 0 `MidProg`) verification of stock Zig 0.17.1 `c.stdlib.strtoimax`
(`strtoimaxCanonAtom`, `195` insns, `16` B frame, `3` `CALL26` relocations to `__errno_location`),
aliased to `strtol`, `strtoll`, `strtoimax`, `__strtol_internal`, `__strtoll_internal`, and
`__strtoimax_internal`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Intscan

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries.Musl
open VerifiedLibraries.Musl.Generated.IntscanStrtoimaxV4

public section

/-- Stack requirement for `c.stdlib.strtoimax`: `16` B frame (`stp x29, x30, [sp, #-16]!`)
    plus the `__errno_location` callee stack. -/
@[expose] def strtoimaxStackNeed (errnoStack : Nat := 0) : Nat :=
  16 + errnoStack

/-- Padded AAPCS64 contract for Zig 0.17.1 `c.stdlib.strtoimax` (`strtol` / `strtoll` /
    `strtoimax`) over a NUL-terminated buffer `s ++ [0#8] ++ tail` with arbitrary fraction `dq`
    and optional `endptr` (`NULL` or 8-byte writable slot). -/
@[expose] def strtoimaxPaddedSpec (dq : Dfrac) (sPtr endPtr tp : BitVec 64)
    (s tail : List (BitVec 8)) (base : BitVec 32) (oldErrno : BitVec 32)
    (stackNeed : Nat := strtoimaxStackNeed) : AbiSpec where
  stackNeed := stackNeed
  pre rb :=
    ⌜rb.x0 = sPtr ∧ rb.x1 = endPtr ∧ rb.x2.truncate 32 = base ∧
      0#8 ∉ s ∧ sPtr.toNat + s.length + 1 + tail.length ≤ 2 ^ 64⌝ ∗
    ptsTo sPtr dq (s ++ [0#8] ++ tail) ∗
    Floatscan.optEndPtrPre endPtr ∗
    tpidrOwn .discarded tp ∗
    ptsToU32 (tp - 0xa4#64) .full oldErrno
  post _ rb' :=
    let res := strtoimaxPure (s ++ [0#8]) base
    ⌜rb'.x0 = res.val⌝ ∗
    ptsTo sPtr dq (s ++ [0#8] ++ tail) ∗
    Floatscan.optEndPtrPost endPtr (sPtr + BitVec.ofNat 64 res.consumed) ∗
    tpidrOwn .discarded tp ∗
    ptsToU32 (tp - 0xa4#64) .full (res.errnoOpt.getD oldErrno)

#derive_abi_frames strtoimaxPaddedSpec

/-- Exact NUL-terminated C-string specialization of `strtoimaxPaddedSpec`. -/
@[expose] def strtoimaxSpec (dq : Dfrac) (sPtr endPtr tp : BitVec 64)
    (s : List (BitVec 8)) (base : BitVec 32) (oldErrno : BitVec 32)
    (stackNeed : Nat := strtoimaxStackNeed) : AbiSpec where
  stackNeed := stackNeed
  pre rb :=
    ⌜rb.x0 = sPtr ∧ rb.x1 = endPtr ∧ rb.x2.truncate 32 = base ∧
      0#8 ∉ s ∧ sPtr.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
    ptsTo sPtr dq (s ++ [0#8]) ∗
    Floatscan.optEndPtrPre endPtr ∗
    tpidrOwn .discarded tp ∗
    ptsToU32 (tp - 0xa4#64) .full oldErrno
  post _ rb' :=
    let res := strtoimaxPure (s ++ [0#8]) base
    ⌜rb'.x0 = res.val⌝ ∗
    ptsTo sPtr dq (s ++ [0#8]) ∗
    Floatscan.optEndPtrPost endPtr (sPtr + BitVec.ofNat 64 res.consumed) ∗
    tpidrOwn .discarded tp ∗
    ptsToU32 (tp - 0xa4#64) .full (res.errnoOpt.getD oldErrno)

#derive_abi_frames strtoimaxSpec

end

/-! ## 1. Pure Bit-Level & Buffer Helpers -/

section PureHelpers

private theorem bs_getElem_eq_s0 {s tail : List (BitVec 8)} {pos : Nat} (hpos : pos ≤ s.length) :
    (s ++ [0#8] ++ tail)[pos]'(by simp; omega) = (s ++ [0#8]).getD pos 0#8 := by
  have h1 : pos < (s ++ [0#8]).length := by simp; omega
  rw [List.getElem_append_left h1]
  simp only [List.getD, List.getElem?_eq_getElem h1, Option.getD_some]

private theorem lt_s_len_of_getD_ne_nul {s : List (BitVec 8)} {pos : Nat}
    (hpos : pos ≤ s.length) (hne : (s ++ [0#8]).getD pos 0#8 ≠ 0#8) : pos < s.length := by
  by_cases heq : pos = s.length
  · subst heq; simp [List.getD] at hne
  · omega

private theorem bv64_add_ofNat_one (a : BitVec 64) (k : Nat) :
    a + BitVec.ofNat 64 k + 1#64 = a + BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

private theorem bv64_add_ofNat_two (a : BitVec 64) (k : Nat) :
    a + BitVec.ofNat 64 k + 2#64 = a + BitVec.ofNat 64 (k + 2) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

private theorem bv64_add_succ_sub_one (a : BitVec 64) (k : Nat) :
    a + BitVec.ofNat 64 (k + 1) + 0xffffffffffffffff#64 = a + BitVec.ofNat 64 k := by
  have h : BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 k + 1#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [h]; bv_omega

private theorem bv64_add_succ_sub_one' (a : BitVec 64) (k : Nat) :
    a + BitVec.ofNat 64 (k + 1) - 1#64 = a + BitVec.ofNat 64 k := by
  have h : BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 k + 1#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [h]; bv_omega

private theorem bv32_isSpace_lo (b : BitVec 8) :
    BitVec.ult (b.zeroExtend 32 - 9#32) 5#32 = BitVec.ult (b - 9#8) 5#8 := by
  revert b; decide +kernel

private theorem bv32_eq_byte (b c : BitVec 8) :
    (b.zeroExtend 32 == c.zeroExtend 32) = (b == c) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, ← BitVec.toNat_inj, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hb := b.isLt; have hc := c.isLt
  simp [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 32)]

private theorem bv32_sub30_eq_zero (b : BitVec 8) :
    (b.zeroExtend 32 - 0x30#32 == 0#32) = (b == 0x30#8) := by
  revert b; decide +kernel

private theorem bv32_tst_base_0_16 (base : BitVec 32) (hvalid : base.toNat ≤ 36 ∧ base.toNat ≠ 1) :
    (base &&& 0xffffffef#32 == 0#32) = (base == 0#32 || base == 16#32) := by
  have h : ∀ x : Fin 37, x.val ≠ 1 →
      (BitVec.ofNat 32 x.val &&& 0xffffffef#32 == 0#32) =
        (BitVec.ofNat 32 x.val == 0#32 || BitVec.ofNat 32 x.val == 16#32) := by
    decide +kernel
  have hbase := h ⟨base.toNat, by omega⟩ hvalid.2
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using hbase

private theorem bv32_tolower_eq_x (b : BitVec 8) :
    (((if BitVec.ult (b.zeroExtend 32 - 0x41#32) 0x1a#32 then 0x20#32 else 0#32) |||
        b.zeroExtend 32) == 0x78#32) = ((b ||| 0x20#8) == 0x78#8) := by
  revert b; decide +kernel

private theorem bv32_isHex_or (b : BitVec 8) :
    (BitVec.ult (b.zeroExtend 32 - 0x30#32) 10#32 ||
      BitVec.ult ((b.zeroExtend 32 &&& 0xffffffdf#32) - 0x41#32) 6#32) = isHexDigit b := by
  revert b; decide +kernel

private theorem bv32_dec_gt9_iff (b : BitVec 8) :
    BitVec.ult 9#32 (b.zeroExtend 32 - 0x30#32) = !BitVec.ult (b - 0x30#8) 10#8 := by
  revert b; decide +kernel

private theorem bv32_dec_le9_iff (b : BitVec 8) :
    BitVec.ule (b.zeroExtend 32 - 0x30#32) 9#32 = BitVec.ult (b - 0x30#8) 10#8 := by
  revert b; decide +kernel

private theorem bv32_upper_ge26_iff (b : BitVec 8) :
    BitVec.ule 0x1a#32 (b.zeroExtend 32 - 0x41#32) = !(0x41 ≤ b.toNat && b.toNat ≤ 0x5a) := by
  revert b; decide +kernel

private theorem bv32_lower_ge26_iff (b : BitVec 8) :
    BitVec.ule 0x1a#32 (b.zeroExtend 32 - 0x61#32) = !(0x61 ≤ b.toNat && b.toNat ≤ 0x7a) := by
  revert b; decide +kernel

private theorem bv32_dec_digit_val (b : BitVec 8) (h : BitVec.ult (b - 0x30#8) 10#8 = true) :
    charDigitVal? b = some (b - 0x30#8).toNat ∧
    (b - 0x30#8).toNat < 10 ∧
    (b.zeroExtend 32 - 0x30#32).zeroExtend 64 = BitVec.ofNat 64 (b - 0x30#8).toNat ∧
    (b.zeroExtend 32 - 0x30#32) &&& 0xff#32 = BitVec.ofNat 32 (b - 0x30#8).toNat := by
  revert b h; decide +kernel

private theorem bv32_upper_digit_val (b : BitVec 8) (h : (0x41 ≤ b.toNat && b.toNat ≤ 0x5a) = true) :
    charDigitVal? b = some (b.toNat - 0x41 + 10) ∧
    b.toNat - 0x41 + 10 < 36 ∧
    (b.zeroExtend 32 - 0x37#32).zeroExtend 64 = BitVec.ofNat 64 (b.toNat - 0x41 + 10) ∧
    (b.zeroExtend 32 - 0x37#32) &&& 0xff#32 = BitVec.ofNat 32 (b.toNat - 0x41 + 10) := by
  revert b h; decide +kernel

private theorem bv32_lower_digit_val (b : BitVec 8) (h : (0x61 ≤ b.toNat && b.toNat ≤ 0x7a) = true) :
    charDigitVal? b = some (b.toNat - 0x61 + 10) ∧
    b.toNat - 0x61 + 10 < 36 ∧
    (b.zeroExtend 32 - 0x57#32).zeroExtend 64 = BitVec.ofNat 64 (b.toNat - 0x61 + 10) ∧
    (b.zeroExtend 32 - 0x57#32) &&& 0xff#32 = BitVec.ofNat 32 (b.toNat - 0x61 + 10) := by
  revert b h; decide +kernel

private theorem charDigitVal?_none_of_not_alnum (b : BitVec 8)
    (h1 : BitVec.ult (b - 0x30#8) 10#8 = false)
    (h2 : (0x41 ≤ b.toNat && b.toNat ≤ 0x5a) = false)
    (h3 : (0x61 ≤ b.toNat && b.toNat ≤ 0x7a) = false) :
    charDigitVal? b = none := by
  revert b h1 h2 h3; decide +kernel

private theorem charToDigit?_of_digitVal {b : BitVec 8} {base d : Nat}
    (hv : charDigitVal? b = some d) :
    charToDigit? b base = if d < base then some d else none := by
  simp [charToDigit?, hv]

private theorem charToDigit?_none_of_digitVal_none {b : BitVec 8} {base : Nat}
    (hv : charDigitVal? b = none) :
    charToDigit? b base = none := by
  simp [charToDigit?, hv]

private theorem bv32_and_3f_of_le36 {n : Nat} (hn : n ≤ 36) :
    BitVec.ofNat 32 n &&& 0x3f#32 = BitVec.ofNat 32 n := by
  have h : ∀ x : Fin 37, BitVec.ofNat 32 x.val &&& 0x3f#32 = BitVec.ofNat 32 x.val := by
    decide +kernel
  exact h ⟨n, by omega⟩

private theorem trunc32_zext64_bv8 (b : BitVec 8) :
    (b.zeroExtend 64).truncate 32 = b.zeroExtend 32 := by
  revert b; decide +kernel

private theorem zext64_trunc8_ofNat_lt256 {d : Nat} (hd : d < 256) :
    ((BitVec.ofNat 64 d).truncate 8).zeroExtend 64 = BitVec.ofNat 64 d := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : d < 2 ^ 64), Nat.mod_eq_of_lt (by omega : d < 2 ^ 8),
      Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]

private theorem bv64_toInt_ofNat_lt63 {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).toInt = (n : Int) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  split <;> omega

private theorem evalOvfPred_subS_64 (a b : BitVec 64) :
    evalOvfPred .subS .w64 a b = !i64Fits (a.toInt - b.toInt) := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalOvfPred, i64Fits, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  change (a.toInt - b.toInt < -(2 ^ 63 : Int) ∨ (2 ^ 63 : Int) ≤ a.toInt - b.toInt) ↔ _
  omega

private theorem evalOvfPred_addS_64 (a b : BitVec 64) :
    evalOvfPred .addS .w64 a b = !i64Fits (a.toInt + b.toInt) := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalOvfPred, i64Fits, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  change (a.toInt + b.toInt < -(2 ^ 63 : Int) ∨ (2 ^ 63 : Int) ≤ a.toInt + b.toInt) ↔ _
  omega

private theorem evalBinOp_mulhS_base_ne_sar63 (a : BitVec 64) {base : Nat} (hb : base ≤ 36) :
    (evalBinOp .mulhS .w64 a (BitVec.ofNat 64 base) !=
      (a * BitVec.ofNat 64 base).sshiftRight 63) = !i64Fits (a.toInt * (base : Int)) := by
  have hbInt : (BitVec.ofNat 64 base).toInt = (base : Int) := bv64_toInt_ofNat_lt63 (by omega)
  have ha1 := BitVec.le_toInt (x := a); have ha2 := BitVec.toInt_lt (x := a)
  have hb_nn : (0 : Int) ≤ (base : Int) := Int.natCast_nonneg base
  have hb_le : (base : Int) ≤ 36 := by omega
  have h1 := Int.mul_le_mul_of_nonneg_right ha1 hb_nn
  have h2 := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt ha2) hb_nn
  have h3 := Int.mul_le_mul_of_nonneg_left hb_le (by decide : (0 : Int) ≤ 2 ^ 63)
  have hp_lo : -(36 * (2 ^ 63 : Int)) ≤ a.toInt * (base : Int) := by
    have : -(2 ^ 63 : Int) * (base : Int) = -((2 ^ 63 : Int) * (base : Int)) := by rw [Int.neg_mul]
    omega
  have hp_hi : a.toInt * (base : Int) ≤ 36 * (2 ^ 63 : Int) := by omega
  let p : Int := a.toInt * (base : Int)
  let q : Int := p / (2 ^ 64 : Int)
  let r : Int := p % (2 ^ 64 : Int)
  have hdiv : (2 ^ 64 : Int) * q + r = p := by omega
  have hr0 : 0 ≤ r := Int.emod_nonneg p (by decide)
  have hr_lt : r < 2 ^ 64 := Int.emod_lt_of_pos p (by decide)
  have hq_lo : -(2 ^ 63 : Int) ≤ q := by omega
  have hq_hi : q < 2 ^ 63 := by omega
  have hq_toInt : (BitVec.ofInt 64 q).toInt = q := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hmul_toInt : (a * BitVec.ofNat 64 base).toInt =
      if r < 2 ^ 63 then r else r - 2 ^ 64 := by
    rw [BitVec.toInt_mul, hbInt]
    change p.bmod (2 ^ 64) = _
    rw [Int.bmod_def]
    change (if r < (2 ^ 64 + 1) / 2 then r else r - 2 ^ 64) = _
    have : ((2 ^ 64 + 1 : Nat) / 2 : Int) = 2 ^ 63 := by decide
    split <;> split <;> omega
  have hsar_toInt : ((a * BitVec.ofNat 64 base).sshiftRight 63).toInt =
      if r < 2 ^ 63 then 0 else -1 := by
    have hprod_lt := (a * BitVec.ofNat 64 base).isLt
    have hprod_nat : (a * BitVec.ofNat 64 base).toInt =
        if (a * BitVec.ofNat 64 base).toNat < 2 ^ 63 then ((a * BitVec.ofNat 64 base).toNat : Int)
        else ((a * BitVec.ofNat 64 base).toNat : Int) - 2 ^ 64 := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have hr_iff : (a * BitVec.ofNat 64 base).toNat < 2 ^ 63 ↔ r < 2 ^ 63 := by
      split at hmul_toInt <;> split at hprod_nat <;> omega
    rw [BitVec.toInt_sshiftRight, hprod_nat]
    split
    · rename_i hlt
      simp only [hr_iff.mp hlt, ↓reduceIte]
      change Int.ofNat ((a * BitVec.ofNat 64 base).toNat >>> 63) = 0
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]; rfl
    · rename_i hge
      have hnr : ¬(r < 2 ^ 63) := fun h => hge (hr_iff.mpr h)
      simp only [hnr, ↓reduceIte]
      have heq : ((a * BitVec.ofNat 64 base).toNat : Int) - 2 ^ 64 =
          Int.negSucc (2 ^ 64 - 1 - (a * BitVec.ofNat 64 base).toNat) := by omega
      rw [heq]
      change Int.negSucc ((2 ^ 64 - 1 - (a * BitVec.ofNat 64 base).toNat) >>> 63) = -1
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]; rfl
  apply Bool.eq_iff_iff.mpr
  simp only [evalBinOp, hbInt, bne_iff_ne, Bool.not_eq_true', i64Fits, decide_eq_false_iff_not]
  rw [ne_eq, ← BitVec.toInt_inj]
  change ¬((BitVec.ofInt 64 q).toInt = ((a * BitVec.ofNat 64 base).sshiftRight 63).toInt) ↔ _
  rw [hq_toInt, hsar_toInt]
  split <;> omega

end PureHelpers

/-! ## 2. ProofLib V5 (`MidProg`) Machine-Code Proof -/

section V5Proof

private def errnoV4Spec (tp : BitVec 64) : V4CallSpec SepProp where
  cc := 1
  pre
    | [] => tpidrOwn .discarded tp
    | _ => ⌜False⌝
  post
    | [], [.int .w64 r] => tpidrOwn .discarded tp ∗ ⌜r = tp - 0xa4#64⌝
    | _, _ => ⌜False⌝

private def strtoimaxMem (dq : Dfrac) (sPtr endPtr tp : BitVec 64)
    (bs : List (BitVec 8)) (oldErrno : BitVec 32) : SepProp :=
  ptsTo sPtr dq bs ∗ Floatscan.optEndPtrPre endPtr ∗
  tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno

private def strtoimaxPost (dq : Dfrac) (sPtr endPtr tp : BitVec 64)
    (bs : List (BitVec 8)) (oldErrno : BitVec 32) (res : StrtoResult) : List Val → SepProp
  | [.int .w64 rv] =>
    ⌜rv = res.val⌝ ∗
    ptsTo sPtr dq bs ∗
    Floatscan.optEndPtrPost endPtr (sPtr + BitVec.ofNat 64 res.consumed) ∗
    tpidrOwn .discarded tp ∗
    ptsToU32 (tp - 0xa4#64) .full (res.errnoOpt.getD oldErrno)
  | _ => ⌜False⌝

private def strtoimaxSym : SymId := 1

private def strtoimaxProg : MidProg :=
  MidProg.add MidProg.empty strtoimaxSym { fn := strtoimax_l2, cc := 0 }

private def strtoimaxBlockCtx (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) :
    MidBlockCtx arm64V4Arch .erased where
  prog := strtoimaxProg
  ext := ext
  cfg := cfg
  onExit := onExit
  fn := strtoimax_l2
  ab := ab
  post := post

private theorem ptsTo_encodeLE_w64_eq (a : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsTo a dq (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 a dq v := rfl

private theorem ptsTo_encodeLE_w32_eq (a : BitVec 64) (dq : Dfrac) (v : BitVec 32) :
    ptsTo a dq (Val.encodeLE .w32 (.int .w32 v)) = ptsToU32 a dq v := rfl

/-- Block 27 (`+0x120`): invalid base (`EINVAL`), sets `*endptr = sPtr`, `*errno = 22`, returns `0`. -/
private theorem wp_blk27 (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (dq : Dfrac) (sPtr endPtr tp : BitVec 64)
    (bs : List (BitVec 8)) (oldErrno : BitVec 32)
    (hErrno : ext.calls 0 1 (errnoV4Spec tp)) :
    strtoimaxMem dq sPtr endPtr tp bs oldErrno ⊢
      (strtoimaxBlockCtx ext cfg onExit ab
        (strtoimaxPost dq sPtr endPtr tp bs oldErrno ⟨0#64, 0, some errnoEinval⟩)).wpBlk 27
        [.int .w64 sPtr, .int .w64 endPtr] := by
  unfold strtoimaxMem strtoimaxBlockCtx
  prog_steps_block
  by_cases hp : endPtr = 0#64
  · subst hp
    prog_branch_true
    prog_steps
    prog_ext_call! hErrno => r0
    ipm enter as [[hTp, pure hr0], hRest]; subst hr0; ipm exit
    prog_steps
    dsimp only [strtoimaxPost, Floatscan.optEndPtrPre, Floatscan.optEndPtrPost, errnoEinval]
    rw [ptsTo_encodeLE_w32_eq]
    simp only [↓reduceIte]
    ipm enter; ipm frame!
  · prog_branch_false
    dsimp only [Floatscan.optEndPtrPre]
    simp only [hp, ↓reduceIte]
    prog_steps
    prog_ext_call! hErrno => r0
    ipm enter as [[hTp, pure hr0], hRest]; subst hr0; ipm exit
    prog_steps
    dsimp only [strtoimaxPost, Floatscan.optEndPtrPost, errnoEinval]
    rw [ptsTo_encodeLE_w64_eq, ptsTo_encodeLE_w32_eq, BitVec.add_zero]
    simp only [hp, ↓reduceIte]
    ipm enter; ipm frame!

/-- Block 51 (`+0x24c`): negative overflow (`ERANGE`), `*endptr = sPtr + (pos + 1)`, returns `INT64_MIN`. -/
private theorem wp_blk51 (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (dq : Dfrac) (sPtr endPtr tp : BitVec 64)
    (bs : List (BitVec 8)) (oldErrno : BitVec 32) (pos : Nat)
    (hErrno : ext.calls 0 1 (errnoV4Spec tp)) :
    strtoimaxMem dq sPtr endPtr tp bs oldErrno ⊢
      (strtoimaxBlockCtx ext cfg onExit ab
        (strtoimaxPost dq sPtr endPtr tp bs oldErrno ⟨int64Min, pos + 1, some errnoErange⟩)).wpBlk 51
        [.int .w64 endPtr, .int .w64 (sPtr + BitVec.ofNat 64 pos)] := by
  unfold strtoimaxMem strtoimaxBlockCtx
  prog_steps_block
  by_cases hp : endPtr = 0#64
  · subst hp
    prog_branch_true
    prog_steps
    prog_ext_call! hErrno => r0
    ipm enter as [[hTp, pure hr0], hRest]; subst hr0; ipm exit
    prog_steps
    dsimp only [strtoimaxPost, Floatscan.optEndPtrPre, Floatscan.optEndPtrPost, int64Min, errnoErange]
    rw [ptsTo_encodeLE_w32_eq]
    simp only [↓reduceIte]
    ipm enter; ipm frame!
  · prog_branch_false
    dsimp only [Floatscan.optEndPtrPre]
    simp only [hp, ↓reduceIte]
    prog_steps
    prog_ext_call! hErrno => r0
    ipm enter as [[hTp, pure hr0], hRest]; subst hr0; ipm exit
    prog_steps
    dsimp only [strtoimaxPost, Floatscan.optEndPtrPost, int64Min, errnoErange]
    rw [ptsTo_encodeLE_w64_eq, ptsTo_encodeLE_w32_eq, bv64_add_ofNat_one]
    simp only [hp, ↓reduceIte]
    ipm enter; ipm frame!

/-- Block 54 (`+0x270`): positive overflow (`ERANGE`), `*endptr = sPtr + (pos + 1)`, returns `INT64_MAX`. -/
private theorem wp_blk54 (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (dq : Dfrac) (sPtr endPtr tp : BitVec 64)
    (bs : List (BitVec 8)) (oldErrno : BitVec 32) (pos : Nat)
    (hErrno : ext.calls 0 1 (errnoV4Spec tp)) :
    strtoimaxMem dq sPtr endPtr tp bs oldErrno ⊢
      (strtoimaxBlockCtx ext cfg onExit ab
        (strtoimaxPost dq sPtr endPtr tp bs oldErrno ⟨int64Max, pos + 1, some errnoErange⟩)).wpBlk 54
        [.int .w64 endPtr, .int .w64 (sPtr + BitVec.ofNat 64 pos)] := by
  unfold strtoimaxMem strtoimaxBlockCtx
  prog_steps_block
  by_cases hp : endPtr = 0#64
  · subst hp
    prog_branch_true
    prog_steps
    prog_ext_call! hErrno => r0
    ipm enter as [[hTp, pure hr0], hRest]; subst hr0; ipm exit
    prog_steps
    dsimp only [strtoimaxPost, Floatscan.optEndPtrPre, Floatscan.optEndPtrPost, int64Max, errnoErange]
    rw [ptsTo_encodeLE_w32_eq]
    simp only [↓reduceIte]
    ipm enter; ipm frame!
  · prog_branch_false
    dsimp only [Floatscan.optEndPtrPre]
    simp only [hp, ↓reduceIte]
    prog_steps
    prog_ext_call! hErrno => r0
    ipm enter as [[hTp, pure hr0], hRest]; subst hr0; ipm exit
    prog_steps
    dsimp only [strtoimaxPost, Floatscan.optEndPtrPost, int64Max, errnoErange]
    rw [ptsTo_encodeLE_w64_eq, ptsTo_encodeLE_w32_eq, bv64_add_ofNat_one]
    simp only [hp, ↓reduceIte]
    ipm enter; ipm frame!

/-- Block 57 (`+0x294`): normal exit from negative digit loop. -/
private theorem wp_blk57 (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (dq : Dfrac) (sPtr endPtr tp : BitVec 64)
    (bs : List (BitVec 8)) (oldErrno : BitVec 32) (acc : BitVec 64) (pos : Nat) :
    strtoimaxMem dq sPtr endPtr tp bs oldErrno ⊢
      (strtoimaxBlockCtx ext cfg onExit ab
        (strtoimaxPost dq sPtr endPtr tp bs oldErrno ⟨acc, pos, none⟩)).wpBlk 57
        [.int .w64 acc, .int .w64 endPtr, .int .w64 (sPtr + BitVec.ofNat 64 pos)] := by
  unfold strtoimaxMem strtoimaxBlockCtx
  prog_steps_block
  by_cases hp : endPtr = 0#64
  · subst hp
    prog_branch_false
    prog_steps
    dsimp only [strtoimaxPost, Floatscan.optEndPtrPre, Floatscan.optEndPtrPost, Option.getD_none]
    simp only [↓reduceIte]
    ipm enter; ipm frame!
  · prog_branch_true
    dsimp only [Floatscan.optEndPtrPre]
    simp only [hp, ↓reduceIte]
    prog_steps
    dsimp only [strtoimaxPost, Floatscan.optEndPtrPost, Option.getD_none]
    rw [ptsTo_encodeLE_w64_eq]
    simp only [hp, ↓reduceIte]
    ipm enter; ipm frame!

/-- Block 59 (`+0x2a0`): normal exit from positive digit loop. -/
private theorem wp_blk59 (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (dq : Dfrac) (sPtr endPtr tp : BitVec 64)
    (bs : List (BitVec 8)) (oldErrno : BitVec 32) (acc : BitVec 64) (pos : Nat) :
    strtoimaxMem dq sPtr endPtr tp bs oldErrno ⊢
      (strtoimaxBlockCtx ext cfg onExit ab
        (strtoimaxPost dq sPtr endPtr tp bs oldErrno ⟨acc, pos, none⟩)).wpBlk 59
        [.int .w64 acc, .int .w64 endPtr, .int .w64 (sPtr + BitVec.ofNat 64 pos)] := by
  unfold strtoimaxMem strtoimaxBlockCtx
  prog_steps_block
  by_cases hp : endPtr = 0#64
  · subst hp
    prog_branch_true
    prog_steps
    dsimp only [strtoimaxPost, Floatscan.optEndPtrPre, Floatscan.optEndPtrPost, Option.getD_none]
    simp only [↓reduceIte]
    ipm enter; ipm frame!
  · prog_branch_false
    dsimp only [Floatscan.optEndPtrPre]
    simp only [hp, ↓reduceIte]
    prog_steps
    dsimp only [strtoimaxPost, Floatscan.optEndPtrPost, Option.getD_none]
    rw [ptsTo_encodeLE_w64_eq]
    simp only [hp, ↓reduceIte]
    ipm enter; ipm frame!

/-- Block 63 (`+0x2cc`): no digits found, sets `*endptr = sPtr`, leaves `errno` untouched, returns `0`. -/
private theorem wp_blk63 (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (dq : Dfrac) (sPtr endPtr tp : BitVec 64)
    (bs : List (BitVec 8)) (oldErrno : BitVec 32) :
    strtoimaxMem dq sPtr endPtr tp bs oldErrno ⊢
      (strtoimaxBlockCtx ext cfg onExit ab
        (strtoimaxPost dq sPtr endPtr tp bs oldErrno ⟨0#64, 0, none⟩)).wpBlk 63
        [.int .w64 sPtr, .int .w64 endPtr] := by
  unfold strtoimaxMem strtoimaxBlockCtx
  prog_steps_block
  by_cases hp : endPtr = 0#64
  · subst hp
    prog_branch_true
    prog_steps
    dsimp only [strtoimaxPost, Floatscan.optEndPtrPre, Floatscan.optEndPtrPost, Option.getD_none]
    simp only [↓reduceIte]
    ipm enter; ipm frame!
  · prog_branch_false
    dsimp only [Floatscan.optEndPtrPre]
    simp only [hp, ↓reduceIte]
    prog_steps
    dsimp only [strtoimaxPost, Floatscan.optEndPtrPost, Option.getD_none]
    rw [ptsTo_encodeLE_w64_eq, BitVec.add_zero]
    simp only [hp, ↓reduceIte]
    ipm enter; ipm frame!

/-- Result of a negative digit-accumulation run as a `StrtoResult`. -/
private def negLoopRes (s : List (BitVec 8)) (pos base : Nat) (acc : BitVec 64) : StrtoResult :=
  let r := zigParseDigitsNegI64 (s ++ [0#8]) pos base acc
  if r.1 then ⟨int64Min, r.2.2, some errnoErange⟩ else ⟨r.2.1, r.2.2, none⟩

/-- Result of a positive digit-accumulation run as a `StrtoResult`. -/
private def posLoopRes (s : List (BitVec 8)) (pos base : Nat) (acc : BitVec 64) : StrtoResult :=
  let r := zigParseDigitsPosI64 (s ++ [0#8]) pos base acc
  if r.1 then ⟨int64Max, r.2.2, some errnoErange⟩ else ⟨r.2.1, r.2.2, none⟩

/-- Negative digit loop (`blk 16` decimal / `blk 18` alpha-or-stop / `blk 23` accumulate). -/
private theorem wp_neg_loop (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (dq : Dfrac) (sPtr endPtr tp : BitVec 64)
    (s tail : List (BitVec 8)) (oldErrno : BitVec 32) (base : Nat)
    (hbase : 2 ≤ base ∧ base ≤ 36) (hErrno : ext.calls 0 1 (errnoV4Spec tp)) :
    ∀ (rem pos : Nat) (acc : BitVec 64),
      s.length + 1 - pos = rem → pos ≤ s.length →
      let b := (s ++ [0#8]).getD pos 0#8
      let res := negLoopRes s pos base acc
      (BitVec.ult (b - 0x30#8) 10#8 = true →
        strtoimaxMem dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno ⊢
          (strtoimaxBlockCtx ext cfg onExit ab
            (strtoimaxPost dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno res)).wpBlk 16
            [.int .w64 acc, .int .w64 endPtr, .int .w64 (BitVec.ofNat 64 base),
             .int .w64 (sPtr + BitVec.ofNat 64 pos),
             .int .w64 ((b.zeroExtend 32 - 0x30#32).zeroExtend 64),
             .int .w64 (BitVec.ofNat 64 base)]) ∧
      (BitVec.ult (b - 0x30#8) 10#8 = false →
        strtoimaxMem dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno ⊢
          (strtoimaxBlockCtx ext cfg onExit ab
            (strtoimaxPost dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno res)).wpBlk 18
            [.int .w64 acc, .int .w64 endPtr, .int .w64 (BitVec.ofNat 64 base),
             .int .w64 (sPtr + BitVec.ofNat 64 pos),
             .int .w64 (b.zeroExtend 64),
             .int .w64 (BitVec.ofNat 64 base)]) := by
  intro rem
  induction rem with
  | zero => intro pos _ hrem hpos; omega
  | succ rem ih =>
    intro pos acc hrem hpos
    dsimp only
    let b := (s ++ [0#8]).getD pos 0#8
    have hAccum : ∀ (d : Nat), charToDigit? b base = some d →
        strtoimaxMem dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno ⊢
          (strtoimaxBlockCtx ext cfg onExit ab
            (strtoimaxPost dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno
              (negLoopRes s pos base acc))).wpBlk 23
            [.int .w64 acc, .int .w64 endPtr, .int .w64 (BitVec.ofNat 64 base),
             .int .w64 (sPtr + BitVec.ofNat 64 pos),
             .int .w64 (BitVec.ofNat 64 d),
             .int .w64 (BitVec.ofNat 64 base)] := by
      intro d hd
      have hdlt : d < base := charToDigit?_lt hd
      have hbne : b ≠ 0#8 := fun h0 => by rw [h0, charToDigit?_nul] at hd; cases hd
      have hposLt : pos < s.length := lt_s_len_of_getD_ne_nul hpos hbne
      have hpos1 : pos + 1 ≤ s.length := by omega
      have hpos1Bs : pos + 1 < (s ++ [0#8] ++ tail).length := by simp; omega
      unfold strtoimaxMem strtoimaxBlockCtx
      prog_steps_block
      have hMulCond := evalBinOp_mulhS_base_ne_sar63 acc hbase.2
      by_cases hmul : i64Fits (acc.toInt * (base : Int)) = true
      · have hCond : (evalBinOp .mulhS .w64 acc (BitVec.ofNat 64 base) !=
            (acc * BitVec.ofNat 64 base).sshiftRight 63) = false := by
          rw [hMulCond, hmul]; rfl
        prog_branch_false
        prog_steps_block
        rw [zext64_trunc8_ofNat_lt256 (by omega)]
        by_cases hsub : i64Fits ((acc * BitVec.ofNat 64 base).toInt - (d : Int)) = true
        · have hSubCond : evalOvfPred .subS .w64 (acc * BitVec.ofNat 64 base)
              (BitVec.ofNat 64 d) = false := by
            rw [evalOvfPred_subS_64, bv64_toInt_ofNat_lt63 (by omega), hsub]; rfl
          prog_branch_false
          prog_enter
          prog_pure_n 2
          rw [bv64_add_ofNat_one]
          prog_steps_block
          rw [bs_getElem_eq_s0 hpos1]
          have hResEq : negLoopRes s pos base acc =
              negLoopRes s (pos + 1) base (acc * BitVec.ofNat 64 base - BitVec.ofNat 64 d) := by
            unfold negLoopRes
            rw [zigParseDigitsNegI64_step (pos := pos) (d := d) hd hmul hsub]
          rw [hResEq]
          let b' := (s ++ [0#8]).getD (pos + 1) 0#8
          by_cases hdec' : BitVec.ult (b' - 0x30#8) 10#8 = true
          · have hGt9 : BitVec.ult 9#32 (b'.zeroExtend 32 - 0x30#32) = false := by
              rw [bv32_dec_gt9_iff, hdec']; rfl
            prog_branch_false
            prog_steps_block
            exact (ih (pos + 1) (acc * BitVec.ofNat 64 base - BitVec.ofNat 64 d)
              (by omega) hpos1).1 hdec'
          · have hdec'F : BitVec.ult (b' - 0x30#8) 10#8 = false := Bool.eq_false_iff.mpr hdec'
            have hGt9 : BitVec.ult 9#32 (b'.zeroExtend 32 - 0x30#32) = true := by
              rw [bv32_dec_gt9_iff, hdec'F]; rfl
            prog_branch_true
            exact (ih (pos + 1) (acc * BitVec.ofNat 64 base - BitVec.ofNat 64 d)
              (by omega) hpos1).2 hdec'F
        · have hsubF : i64Fits ((acc * BitVec.ofNat 64 base).toInt - (d : Int)) = false :=
            Bool.eq_false_iff.mpr hsub
          have hSubCond : evalOvfPred .subS .w64 (acc * BitVec.ofNat 64 base)
              (BitVec.ofNat 64 d) = true := by
            rw [evalOvfPred_subS_64, bv64_toInt_ofNat_lt63 (by omega), hsubF]; rfl
          prog_branch_true
          have hResEq : negLoopRes s pos base acc = ⟨int64Min, pos + 1, some errnoErange⟩ := by
            unfold negLoopRes
            rw [zigParseDigitsNegI64_sub_ovf (pos := pos) (d := d) hd hmul hsubF]; rfl
          rw [hResEq]
          exact wp_blk51 ext cfg onExit ab dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno pos hErrno
      · have hmulF : i64Fits (acc.toInt * (base : Int)) = false := Bool.eq_false_iff.mpr hmul
        have hCond : (evalBinOp .mulhS .w64 acc (BitVec.ofNat 64 base) !=
            (acc * BitVec.ofNat 64 base).sshiftRight 63) = true := by
          rw [hMulCond, hmulF]; rfl
        prog_branch_true
        have hResEq : negLoopRes s pos base acc = ⟨int64Min, pos + 1, some errnoErange⟩ := by
          unfold negLoopRes
          rw [zigParseDigitsNegI64_mul_ovf (pos := pos) (d := d) hd hmulF]; rfl
        rw [hResEq]
        exact wp_blk51 ext cfg onExit ab dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno pos hErrno
    constructor
    · intro hdec
      obtain ⟨hdv, hd10, hd64, hd32⟩ := bv32_dec_digit_val b hdec
      let d := (b - 0x30#8).toNat
      unfold strtoimaxMem strtoimaxBlockCtx
      prog_steps_block
      by_cases hlt : d < base
      · have hdig : charToDigit? b base = some d := by
          rw [charToDigit?_of_digitVal hdv]; dsimp only [d] at hlt ⊢; simp only [hlt, ↓reduceIte]
        prog_branch_true
        rw [hd64]
        exact hAccum d hdig
      · have hdig : charToDigit? b base = none := by
          rw [charToDigit?_of_digitVal hdv]; dsimp only [d] at hlt ⊢; simp only [hlt, ↓reduceIte]
        prog_branch_false
        prog_steps_block
        have hResEq : negLoopRes s pos base acc = ⟨acc, pos, none⟩ := by
          unfold negLoopRes; rw [zigParseDigitsNegI64_stop (pos := pos) hdig]; rfl
        rw [hResEq]
        exact wp_blk57 ext cfg onExit ab dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno acc pos
    · intro hndec
      unfold strtoimaxMem strtoimaxBlockCtx
      prog_steps_block
      rw [trunc32_zext64_bv8]
      by_cases hup : (0x41 ≤ b.toNat && b.toNat ≤ 0x5a) = true
      · have hUpCond : BitVec.ule 0x1a#32 (b.zeroExtend 32 - 0x41#32) = false := by
          rw [bv32_upper_ge26_iff, hup]; rfl
        prog_branch_false
        prog_steps_block
        rw [trunc32_zext64_bv8]
        obtain ⟨hdv, _, hd64, hd32⟩ := bv32_upper_digit_val b hup
        let d := b.toNat - 0x41 + 10
        by_cases hlt : d < base
        · have hdig : charToDigit? b base = some d := by
            rw [charToDigit?_of_digitVal hdv]; dsimp only [d] at hlt ⊢; simp only [hlt, ↓reduceIte]
          prog_branch_true
          rw [hd64]
          exact hAccum d hdig
        · have hdig : charToDigit? b base = none := by
            rw [charToDigit?_of_digitVal hdv]; dsimp only [d] at hlt ⊢; simp only [hlt, ↓reduceIte]
          prog_branch_false
          prog_steps_block
          have hResEq : negLoopRes s pos base acc = ⟨acc, pos, none⟩ := by
            unfold negLoopRes; rw [zigParseDigitsNegI64_stop (pos := pos) hdig]; rfl
          rw [hResEq]
          exact wp_blk57 ext cfg onExit ab dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno acc pos
      · have hupF : (0x41 ≤ b.toNat && b.toNat ≤ 0x5a) = false := Bool.eq_false_iff.mpr hup
        have hUpCond : BitVec.ule 0x1a#32 (b.zeroExtend 32 - 0x41#32) = true := by
          rw [bv32_upper_ge26_iff, hupF]; rfl
        prog_branch_true
        prog_steps_block
        rw [trunc32_zext64_bv8]
        by_cases hlo : (0x61 ≤ b.toNat && b.toNat ≤ 0x7a) = true
        · have hLoCond : BitVec.ule 0x1a#32 (b.zeroExtend 32 - 0x61#32) = false := by
            rw [bv32_lower_ge26_iff, hlo]; rfl
          prog_branch_false
          prog_steps_block
          rw [trunc32_zext64_bv8]
          obtain ⟨hdv, _, hd64, hd32⟩ := bv32_lower_digit_val b hlo
          let d := b.toNat - 0x61 + 10
          by_cases hlt : d < base
          · have hdig : charToDigit? b base = some d := by
              rw [charToDigit?_of_digitVal hdv]; dsimp only [d] at hlt ⊢; simp only [hlt, ↓reduceIte]
            prog_branch_false
            rw [hd64]
            exact hAccum d hdig
          · have hdig : charToDigit? b base = none := by
              rw [charToDigit?_of_digitVal hdv]; dsimp only [d] at hlt ⊢; simp only [hlt, ↓reduceIte]
            prog_branch_true
            have hResEq : negLoopRes s pos base acc = ⟨acc, pos, none⟩ := by
              unfold negLoopRes; rw [zigParseDigitsNegI64_stop (pos := pos) hdig]; rfl
            rw [hResEq]
            exact wp_blk57 ext cfg onExit ab dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno acc pos
        · have hloF : (0x61 ≤ b.toNat && b.toNat ≤ 0x7a) = false := Bool.eq_false_iff.mpr hlo
          have hLoCond : BitVec.ule 0x1a#32 (b.zeroExtend 32 - 0x61#32) = true := by
            rw [bv32_lower_ge26_iff, hloF]; rfl
          prog_branch_true
          have hdig : charToDigit? b base = none :=
            charToDigit?_none_of_digitVal_none (charDigitVal?_none_of_not_alnum b hndec hupF hloF)
          have hResEq : negLoopRes s pos base acc = ⟨acc, pos, none⟩ := by
            unfold negLoopRes; rw [zigParseDigitsNegI64_stop (pos := pos) hdig]; rfl
          rw [hResEq]
          exact wp_blk57 ext cfg onExit ab dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno acc pos

/-- Block 15 (`+0x0a4`): entry into the negative digit loop. -/
private theorem wp_blk15 (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (dq : Dfrac) (sPtr endPtr tp : BitVec 64)
    (s tail : List (BitVec 8)) (oldErrno : BitVec 32) (base pos : Nat) (acc : BitVec 64)
    (hbase : 2 ≤ base ∧ base ≤ 36) (hpos : pos ≤ s.length)
    (hErrno : ext.calls 0 1 (errnoV4Spec tp)) :
    strtoimaxMem dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno ⊢
      (strtoimaxBlockCtx ext cfg onExit ab
        (strtoimaxPost dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno
          (negLoopRes s pos base acc))).wpBlk 15
        [.int .w64 acc, .int .w64 endPtr, .int .w64 (BitVec.ofNat 64 base),
         .int .w64 (sPtr + BitVec.ofNat 64 pos), .int .w64 (BitVec.ofNat 64 base)] := by
  have hposBs : pos < (s ++ [0#8] ++ tail).length := by simp; omega
  unfold strtoimaxMem strtoimaxBlockCtx
  prog_steps_block
  rw [bs_getElem_eq_s0 hpos]
  let b := (s ++ [0#8]).getD pos 0#8
  by_cases hdec : BitVec.ult (b - 0x30#8) 10#8 = true
  · have hGt9 : BitVec.ult 9#32 (b.zeroExtend 32 - 0x30#32) = false := by
      rw [bv32_dec_gt9_iff, hdec]; rfl
    prog_branch_false
    exact (wp_neg_loop ext cfg onExit ab dq sPtr endPtr tp s tail oldErrno base hbase hErrno
      (s.length + 1 - pos) pos acc rfl hpos).1 hdec
  · have hdecF : BitVec.ult (b - 0x30#8) 10#8 = false := Bool.eq_false_iff.mpr hdec
    have hGt9 : BitVec.ult 9#32 (b.zeroExtend 32 - 0x30#32) = true := by
      rw [bv32_dec_gt9_iff, hdecF]; rfl
    prog_branch_true
    exact (wp_neg_loop ext cfg onExit ab dq sPtr endPtr tp s tail oldErrno base hbase hErrno
      (s.length + 1 - pos) pos acc rfl hpos).2 hdecF

/-- Positive digit loop (`blk 38` decimal / `blk 40` alpha-or-stop / `blk 45` accumulate). -/
private theorem wp_pos_loop (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (dq : Dfrac) (sPtr endPtr tp : BitVec 64)
    (s tail : List (BitVec 8)) (oldErrno : BitVec 32) (base : Nat)
    (hbase : 2 ≤ base ∧ base ≤ 36) (hErrno : ext.calls 0 1 (errnoV4Spec tp)) :
    ∀ (rem pos : Nat) (acc : BitVec 64),
      s.length + 1 - pos = rem → pos ≤ s.length →
      let b := (s ++ [0#8]).getD pos 0#8
      let res := posLoopRes s pos base acc
      (BitVec.ult (b - 0x30#8) 10#8 = true →
        strtoimaxMem dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno ⊢
          (strtoimaxBlockCtx ext cfg onExit ab
            (strtoimaxPost dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno res)).wpBlk 38
            [.int .w64 acc, .int .w64 endPtr, .int .w64 (BitVec.ofNat 64 base),
             .int .w64 (sPtr + BitVec.ofNat 64 pos),
             .int .w64 ((b.zeroExtend 32 - 0x30#32).zeroExtend 64),
             .int .w64 (BitVec.ofNat 64 base)]) ∧
      (BitVec.ult (b - 0x30#8) 10#8 = false →
        strtoimaxMem dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno ⊢
          (strtoimaxBlockCtx ext cfg onExit ab
            (strtoimaxPost dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno res)).wpBlk 40
            [.int .w64 acc, .int .w64 endPtr, .int .w64 (BitVec.ofNat 64 base),
             .int .w64 (sPtr + BitVec.ofNat 64 pos),
             .int .w64 (b.zeroExtend 64),
             .int .w64 (BitVec.ofNat 64 base)]) := by
  intro rem
  induction rem with
  | zero => intro pos _ hrem hpos; omega
  | succ rem ih =>
    intro pos acc hrem hpos
    dsimp only
    let b := (s ++ [0#8]).getD pos 0#8
    have hAccum : ∀ (d : Nat), charToDigit? b base = some d →
        strtoimaxMem dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno ⊢
          (strtoimaxBlockCtx ext cfg onExit ab
            (strtoimaxPost dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno
              (posLoopRes s pos base acc))).wpBlk 45
            [.int .w64 acc, .int .w64 endPtr, .int .w64 (BitVec.ofNat 64 base),
             .int .w64 (sPtr + BitVec.ofNat 64 pos),
             .int .w64 (BitVec.ofNat 64 d),
             .int .w64 (BitVec.ofNat 64 base)] := by
      intro d hd
      have hdlt : d < base := charToDigit?_lt hd
      have hbne : b ≠ 0#8 := fun h0 => by rw [h0, charToDigit?_nul] at hd; cases hd
      have hposLt : pos < s.length := lt_s_len_of_getD_ne_nul hpos hbne
      have hpos1 : pos + 1 ≤ s.length := by omega
      have hpos1Bs : pos + 1 < (s ++ [0#8] ++ tail).length := by simp; omega
      unfold strtoimaxMem strtoimaxBlockCtx
      prog_steps_block
      have hMulCond := evalBinOp_mulhS_base_ne_sar63 acc hbase.2
      by_cases hmul : i64Fits (acc.toInt * (base : Int)) = true
      · have hCond : (evalBinOp .mulhS .w64 acc (BitVec.ofNat 64 base) !=
            (acc * BitVec.ofNat 64 base).sshiftRight 63) = false := by
          rw [hMulCond, hmul]; rfl
        prog_branch_false
        prog_steps_block
        rw [zext64_trunc8_ofNat_lt256 (by omega)]
        by_cases hadd : i64Fits ((acc * BitVec.ofNat 64 base).toInt + (d : Int)) = true
        · have hAddCond : evalOvfPred .addS .w64 (acc * BitVec.ofNat 64 base)
              (BitVec.ofNat 64 d) = false := by
            rw [evalOvfPred_addS_64, bv64_toInt_ofNat_lt63 (by omega), hadd]; rfl
          prog_branch_false
          prog_enter
          prog_pure_n 2
          rw [bv64_add_ofNat_one]
          prog_steps_block
          rw [bs_getElem_eq_s0 hpos1]
          have hResEq : posLoopRes s pos base acc =
              posLoopRes s (pos + 1) base (acc * BitVec.ofNat 64 base + BitVec.ofNat 64 d) := by
            unfold posLoopRes
            rw [zigParseDigitsPosI64_step (pos := pos) (d := d) hd hmul hadd]
          rw [hResEq]
          let b' := (s ++ [0#8]).getD (pos + 1) 0#8
          by_cases hdec' : BitVec.ult (b' - 0x30#8) 10#8 = true
          · have hGt9 : BitVec.ult 9#32 (b'.zeroExtend 32 - 0x30#32) = false := by
              rw [bv32_dec_gt9_iff, hdec']; rfl
            prog_branch_false
            prog_steps_block
            exact (ih (pos + 1) (acc * BitVec.ofNat 64 base + BitVec.ofNat 64 d)
              (by omega) hpos1).1 hdec'
          · have hdec'F : BitVec.ult (b' - 0x30#8) 10#8 = false := Bool.eq_false_iff.mpr hdec'
            have hGt9 : BitVec.ult 9#32 (b'.zeroExtend 32 - 0x30#32) = true := by
              rw [bv32_dec_gt9_iff, hdec'F]; rfl
            prog_branch_true
            exact (ih (pos + 1) (acc * BitVec.ofNat 64 base + BitVec.ofNat 64 d)
              (by omega) hpos1).2 hdec'F
        · have haddF : i64Fits ((acc * BitVec.ofNat 64 base).toInt + (d : Int)) = false :=
            Bool.eq_false_iff.mpr hadd
          have hAddCond : evalOvfPred .addS .w64 (acc * BitVec.ofNat 64 base)
              (BitVec.ofNat 64 d) = true := by
            rw [evalOvfPred_addS_64, bv64_toInt_ofNat_lt63 (by omega), haddF]; rfl
          prog_branch_true
          have hResEq : posLoopRes s pos base acc = ⟨int64Max, pos + 1, some errnoErange⟩ := by
            unfold posLoopRes
            rw [zigParseDigitsPosI64_add_ovf (pos := pos) (d := d) hd hmul haddF]; rfl
          rw [hResEq]
          exact wp_blk54 ext cfg onExit ab dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno pos hErrno
      · have hmulF : i64Fits (acc.toInt * (base : Int)) = false := Bool.eq_false_iff.mpr hmul
        have hCond : (evalBinOp .mulhS .w64 acc (BitVec.ofNat 64 base) !=
            (acc * BitVec.ofNat 64 base).sshiftRight 63) = true := by
          rw [hMulCond, hmulF]; rfl
        prog_branch_true
        have hResEq : posLoopRes s pos base acc = ⟨int64Max, pos + 1, some errnoErange⟩ := by
          unfold posLoopRes
          rw [zigParseDigitsPosI64_mul_ovf (pos := pos) (d := d) hd hmulF]; rfl
        rw [hResEq]
        exact wp_blk54 ext cfg onExit ab dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno pos hErrno
    constructor
    · intro hdec
      obtain ⟨hdv, hd10, hd64, hd32⟩ := bv32_dec_digit_val b hdec
      let d := (b - 0x30#8).toNat
      unfold strtoimaxMem strtoimaxBlockCtx
      prog_steps_block
      by_cases hlt : d < base
      · have hdig : charToDigit? b base = some d := by
          rw [charToDigit?_of_digitVal hdv]; dsimp only [d] at hlt ⊢; simp only [hlt, ↓reduceIte]
        prog_branch_true
        rw [hd64]
        exact hAccum d hdig
      · have hdig : charToDigit? b base = none := by
          rw [charToDigit?_of_digitVal hdv]; dsimp only [d] at hlt ⊢; simp only [hlt, ↓reduceIte]
        prog_branch_false
        prog_steps_block
        have hResEq : posLoopRes s pos base acc = ⟨acc, pos, none⟩ := by
          unfold posLoopRes; rw [zigParseDigitsPosI64_stop (pos := pos) hdig]; rfl
        rw [hResEq]
        exact wp_blk59 ext cfg onExit ab dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno acc pos
    · intro hndec
      unfold strtoimaxMem strtoimaxBlockCtx
      prog_steps_block
      rw [trunc32_zext64_bv8]
      by_cases hup : (0x41 ≤ b.toNat && b.toNat ≤ 0x5a) = true
      · have hUpCond : BitVec.ule 0x1a#32 (b.zeroExtend 32 - 0x41#32) = false := by
          rw [bv32_upper_ge26_iff, hup]; rfl
        prog_branch_false
        prog_steps_block
        rw [trunc32_zext64_bv8]
        obtain ⟨hdv, _, hd64, hd32⟩ := bv32_upper_digit_val b hup
        let d := b.toNat - 0x41 + 10
        by_cases hlt : d < base
        · have hdig : charToDigit? b base = some d := by
            rw [charToDigit?_of_digitVal hdv]; dsimp only [d] at hlt ⊢; simp only [hlt, ↓reduceIte]
          prog_branch_true
          rw [hd64]
          exact hAccum d hdig
        · have hdig : charToDigit? b base = none := by
            rw [charToDigit?_of_digitVal hdv]; dsimp only [d] at hlt ⊢; simp only [hlt, ↓reduceIte]
          prog_branch_false
          prog_steps_block
          have hResEq : posLoopRes s pos base acc = ⟨acc, pos, none⟩ := by
            unfold posLoopRes; rw [zigParseDigitsPosI64_stop (pos := pos) hdig]; rfl
          rw [hResEq]
          exact wp_blk59 ext cfg onExit ab dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno acc pos
      · have hupF : (0x41 ≤ b.toNat && b.toNat ≤ 0x5a) = false := Bool.eq_false_iff.mpr hup
        have hUpCond : BitVec.ule 0x1a#32 (b.zeroExtend 32 - 0x41#32) = true := by
          rw [bv32_upper_ge26_iff, hupF]; rfl
        prog_branch_true
        prog_steps_block
        rw [trunc32_zext64_bv8]
        by_cases hlo : (0x61 ≤ b.toNat && b.toNat ≤ 0x7a) = true
        · have hLoCond : BitVec.ule 0x1a#32 (b.zeroExtend 32 - 0x61#32) = false := by
            rw [bv32_lower_ge26_iff, hlo]; rfl
          prog_branch_false
          prog_steps_block
          rw [trunc32_zext64_bv8]
          obtain ⟨hdv, _, hd64, hd32⟩ := bv32_lower_digit_val b hlo
          let d := b.toNat - 0x61 + 10
          by_cases hlt : d < base
          · have hdig : charToDigit? b base = some d := by
              rw [charToDigit?_of_digitVal hdv]; dsimp only [d] at hlt ⊢; simp only [hlt, ↓reduceIte]
            prog_branch_false
            rw [hd64]
            exact hAccum d hdig
          · have hdig : charToDigit? b base = none := by
              rw [charToDigit?_of_digitVal hdv]; dsimp only [d] at hlt ⊢; simp only [hlt, ↓reduceIte]
            prog_branch_true
            have hResEq : posLoopRes s pos base acc = ⟨acc, pos, none⟩ := by
              unfold posLoopRes; rw [zigParseDigitsPosI64_stop (pos := pos) hdig]; rfl
            rw [hResEq]
            exact wp_blk59 ext cfg onExit ab dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno acc pos
        · have hloF : (0x61 ≤ b.toNat && b.toNat ≤ 0x7a) = false := Bool.eq_false_iff.mpr hlo
          have hLoCond : BitVec.ule 0x1a#32 (b.zeroExtend 32 - 0x61#32) = true := by
            rw [bv32_lower_ge26_iff, hloF]; rfl
          prog_branch_true
          have hdig : charToDigit? b base = none :=
            charToDigit?_none_of_digitVal_none (charDigitVal?_none_of_not_alnum b hndec hupF hloF)
          have hResEq : posLoopRes s pos base acc = ⟨acc, pos, none⟩ := by
            unfold posLoopRes; rw [zigParseDigitsPosI64_stop (pos := pos) hdig]; rfl
          rw [hResEq]
          exact wp_blk59 ext cfg onExit ab dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno acc pos

/-- Block 37 (`+0x1bc`): entry into the positive digit loop. -/
private theorem wp_blk37 (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (dq : Dfrac) (sPtr endPtr tp : BitVec 64)
    (s tail : List (BitVec 8)) (oldErrno : BitVec 32) (base pos : Nat) (acc : BitVec 64)
    (hbase : 2 ≤ base ∧ base ≤ 36) (hpos : pos ≤ s.length)
    (hErrno : ext.calls 0 1 (errnoV4Spec tp)) :
    strtoimaxMem dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno ⊢
      (strtoimaxBlockCtx ext cfg onExit ab
        (strtoimaxPost dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno
          (posLoopRes s pos base acc))).wpBlk 37
        [.int .w64 acc, .int .w64 endPtr, .int .w64 (BitVec.ofNat 64 base),
         .int .w64 (sPtr + BitVec.ofNat 64 pos), .int .w64 (BitVec.ofNat 64 base)] := by
  have hposBs : pos < (s ++ [0#8] ++ tail).length := by simp; omega
  unfold strtoimaxMem strtoimaxBlockCtx
  prog_steps_block
  rw [bs_getElem_eq_s0 hpos]
  let b := (s ++ [0#8]).getD pos 0#8
  by_cases hdec : BitVec.ult (b - 0x30#8) 10#8 = true
  · have hGt9 : BitVec.ult 9#32 (b.zeroExtend 32 - 0x30#32) = false := by
      rw [bv32_dec_gt9_iff, hdec]; rfl
    prog_branch_false
    exact (wp_pos_loop ext cfg onExit ab dq sPtr endPtr tp s tail oldErrno base hbase hErrno
      (s.length + 1 - pos) pos acc rfl hpos).1 hdec
  · have hdecF : BitVec.ult (b - 0x30#8) 10#8 = false := Bool.eq_false_iff.mpr hdec
    have hGt9 : BitVec.ult 9#32 (b.zeroExtend 32 - 0x30#32) = true := by
      rw [bv32_dec_gt9_iff, hdecF]; rfl
    prog_branch_true
    exact (wp_pos_loop ext cfg onExit ab dq sPtr endPtr tp s tail oldErrno base hbase hErrno
      (s.length + 1 - pos) pos acc rfl hpos).2 hdecF

/-- Unified result of the negative/positive digit loop starting at `(base, pos)` with `acc = 0`. -/
private def digitLoopRes (s : List (BitVec 8)) (neg : Bool) (base pos : Nat) : StrtoResult :=
  if neg then negLoopRes s pos base 0#64 else posLoopRes s pos base 0#64

/-- Block 14 (`+0x094`): dispatch to negative (`blk 15`) or positive (`blk 37`) digit loop. -/
private theorem wp_blk14 (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (dq : Dfrac) (sPtr endPtr tp : BitVec 64)
    (s tail : List (BitVec 8)) (oldErrno : BitVec 32) (neg : Bool) (base pos : Nat)
    (hbase : 2 ≤ base ∧ base ≤ 36) (hpos : pos ≤ s.length)
    (hErrno : ext.calls 0 1 (errnoV4Spec tp)) :
    strtoimaxMem dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno ⊢
      (strtoimaxBlockCtx ext cfg onExit ab
        (strtoimaxPost dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno
          (digitLoopRes s neg base pos))).wpBlk 14
        [.int .w64 endPtr, .int .w64 (sPtr + BitVec.ofNat 64 pos),
         .int .w64 (if neg then 1#64 else 0#64), .int .w64 (BitVec.ofNat 64 base)] := by
  have hBase32 : (BitVec.ofNat 64 base).truncate 32 = BitVec.ofNat 32 base := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)]
  have hBase64 : (BitVec.ofNat 32 base).zeroExtend 64 = BitVec.ofNat 64 base := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)]
  unfold strtoimaxMem strtoimaxBlockCtx digitLoopRes
  cases neg
  · prog_steps_block
    prog_branch_true
    rw [hBase32, bv32_and_3f_of_le36 hbase.2, hBase64]
    exact wp_blk37 ext cfg onExit ab dq sPtr endPtr tp s tail oldErrno base pos 0#64 hbase hpos hErrno
  · prog_steps_block
    prog_branch_false
    rw [hBase32, bv32_and_3f_of_le36 hbase.2, hBase64]
    exact wp_blk15 ext cfg onExit ab dq sPtr endPtr tp s tail oldErrno base pos 0#64 hbase hpos hErrno

/-- Block 36 (`+0x1a8`): dispatch to digit loop with `realBase = base64.truncate 32`. -/
private theorem wp_blk36 (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (dq : Dfrac) (sPtr endPtr tp : BitVec 64)
    (s tail : List (BitVec 8)) (oldErrno : BitVec 32) (neg : Bool) (base64 : BitVec 64) (pos : Nat)
    (hbase : 2 ≤ (base64.truncate 32).toNat ∧ (base64.truncate 32).toNat ≤ 36) (hpos : pos ≤ s.length)
    (hErrno : ext.calls 0 1 (errnoV4Spec tp)) :
    strtoimaxMem dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno ⊢
      (strtoimaxBlockCtx ext cfg onExit ab
        (strtoimaxPost dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno
          (digitLoopRes s neg (base64.truncate 32).toNat pos))).wpBlk 36
        [.int .w64 endPtr, .int .w64 base64,
         .int .w64 (sPtr + BitVec.ofNat 64 pos), .int .w64 (if neg then 1#64 else 0#64)] := by
  have hMask : (base64.truncate 32 &&& 0x3f#32).zeroExtend 64 =
      BitVec.ofNat 64 (base64.truncate 32).toNat := by
    have h1 : base64.truncate 32 = BitVec.ofNat 32 (base64.truncate 32).toNat := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [h1, bv32_and_3f_of_le36 hbase.2]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend]
  have hZext : (base64.truncate 32).zeroExtend 64 =
      BitVec.ofNat 64 (base64.truncate 32).toNat := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend]
  unfold strtoimaxMem strtoimaxBlockCtx digitLoopRes
  cases neg
  · prog_steps_block
    prog_branch_false
    rw [hMask, hZext]
    exact wp_blk37 ext cfg onExit ab dq sPtr endPtr tp s tail oldErrno
      (base64.truncate 32).toNat pos 0#64 hbase hpos hErrno
  · prog_steps_block
    prog_branch_true
    rw [hMask, hZext]
    exact wp_blk15 ext cfg onExit ab dq sPtr endPtr tp s tail oldErrno
      (base64.truncate 32).toNat pos 0#64 hbase hpos hErrno

/-- Block 66 (`+0x2f0`): octal (`base = 8`) dispatch to negative/positive digit loop. -/
private theorem wp_blk66 (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (dq : Dfrac) (sPtr endPtr tp : BitVec 64)
    (s tail : List (BitVec 8)) (oldErrno : BitVec 32) (neg : Bool) (pos : Nat)
    (hpos : pos ≤ s.length) (hErrno : ext.calls 0 1 (errnoV4Spec tp)) :
    strtoimaxMem dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno ⊢
      (strtoimaxBlockCtx ext cfg onExit ab
        (strtoimaxPost dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno
          (digitLoopRes s neg 8 pos))).wpBlk 66
        [.int .w64 endPtr, .int .w64 (sPtr + BitVec.ofNat 64 pos),
         .int .w64 (if neg then 1#64 else 0#64)] := by
  unfold strtoimaxMem strtoimaxBlockCtx digitLoopRes
  cases neg
  · prog_steps_block
    prog_branch_false
    prog_steps_block
    exact wp_blk37 ext cfg onExit ab dq sPtr endPtr tp s tail oldErrno 8 pos 0#64 (by omega) hpos hErrno
  · prog_steps_block
    prog_branch_true
    exact wp_blk15 ext cfg onExit ab dq sPtr endPtr tp s tail oldErrno 8 pos 0#64 (by omega) hpos hErrno

/-- Result after observing a leading `'0'` at `pos` with sign `neg`. -/
private def zeroPrefixRes (s : List (BitVec 8)) (base32 : BitVec 32) (neg : Bool)
    (pos : Nat) : StrtoResult :=
  if (base32 == 0#32 || base32 == 16#32) &&
      (((s ++ [0#8]).getD (pos + 1) 0#8 ||| 0x20#8) == 0x78#8) &&
      isHexDigit ((s ++ [0#8]).getD (pos + 2) 0#8) then
    digitLoopRes s neg 16 (pos + 2)
  else if base32 == 0#32 then digitLoopRes s neg 8 pos
  else digitLoopRes s neg base32.toNat pos

/-- Block 31 (`+0x154`): leading `'0'` prefix handler (`0x`/`0X`, octal, or explicit base). -/
private theorem wp_blk31 (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (dq : Dfrac) (sPtr endPtr tp : BitVec 64)
    (s tail : List (BitVec 8)) (oldErrno : BitVec 32) (neg : Bool) (base64 : BitVec 64) (pos : Nat)
    (hvalid : (base64.truncate 32).toNat ≤ 36 ∧ (base64.truncate 32).toNat ≠ 1)
    (hpos : pos ≤ s.length) (hc0 : (s ++ [0#8]).getD pos 0#8 = 0x30#8)
    (hErrno : ext.calls 0 1 (errnoV4Spec tp)) :
    strtoimaxMem dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno ⊢
      (strtoimaxBlockCtx ext cfg onExit ab
        (strtoimaxPost dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno
          (zeroPrefixRes s (base64.truncate 32) neg pos))).wpBlk 31
        [.int .w64 endPtr, .int .w64 base64,
         .int .w64 (sPtr + BitVec.ofNat 64 pos), .int .w64 (if neg then 1#64 else 0#64)] := by
  let base32 := base64.truncate 32
  have hposLt : pos < s.length := lt_s_len_of_getD_ne_nul hpos (by rw [hc0]; decide)
  have hpos1 : pos + 1 ≤ s.length := by omega
  have hpos1Bs : pos + 1 < (s ++ [0#8] ++ tail).length := by simp; omega
  have hBlk35 : ∀ (hNotHex : !((base32 == 0#32 || base32 == 16#32) &&
        (((s ++ [0#8]).getD (pos + 1) 0#8 ||| 0x20#8) == 0x78#8) &&
        isHexDigit ((s ++ [0#8]).getD (pos + 2) 0#8)) = true),
      strtoimaxMem dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno ⊢
        (strtoimaxBlockCtx ext cfg onExit ab
          (strtoimaxPost dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno
            (zeroPrefixRes s base32 neg pos))).wpBlk 35
          [.int .w64 endPtr, .int .w64 base64,
           .int .w64 (sPtr + BitVec.ofNat 64 pos), .int .w64 (if neg then 1#64 else 0#64)] := by
    intro hNotHex
    have hF : ((base32 == 0#32 || base32 == 16#32) &&
        (((s ++ [0#8]).getD (pos + 1) 0#8 ||| 0x20#8) == 0x78#8) &&
        isHexDigit ((s ++ [0#8]).getD (pos + 2) 0#8)) = false := by
      cases h : ((base32 == 0#32 || base32 == 16#32) &&
        (((s ++ [0#8]).getD (pos + 1) 0#8 ||| 0x20#8) == 0x78#8) &&
        isHexDigit ((s ++ [0#8]).getD (pos + 2) 0#8)) <;> simp_all
    unfold strtoimaxMem strtoimaxBlockCtx zeroPrefixRes
    rw [hF]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    by_cases hb0 : base32 = 0#32
    · have hb0B : (base32 == 0#32) = true := beq_iff_eq.mpr hb0
      simp only [hb0B, ↓reduceIte]
      prog_branch_true
      exact wp_blk66 ext cfg onExit ab dq sPtr endPtr tp s tail oldErrno neg pos hpos hErrno
    · have hb0B : (base32 == 0#32) = false := beq_false_of_ne hb0
      simp only [hb0B, Bool.false_eq_true, ↓reduceIte]
      prog_branch_false
      have hge2 : 2 ≤ base32.toNat := by
        have hne0 : base32.toNat ≠ 0 := fun h => hb0 (by apply BitVec.eq_of_toNat_eq; simpa using h)
        dsimp only [base32] at hne0 ⊢; omega
      exact wp_blk36 ext cfg onExit ab dq sPtr endPtr tp s tail oldErrno neg base64 pos
        ⟨hge2, hvalid.1⟩ hpos hErrno
  unfold strtoimaxMem strtoimaxBlockCtx
  prog_steps_block
  have hTst := bv32_tst_base_0_16 base32 hvalid
  by_cases hb016 : (base32 == 0#32 || base32 == 16#32) = true
  · have hTstT : (base32 &&& 0xffffffef#32 == 0#32) = true := by rw [hTst]; exact hb016
    have hTstNe : (base32 &&& 0xffffffef#32 != 0#32) = false := by
      simp only [bne, hTstT, Bool.not_true]
    prog_branch_false
    prog_enter
    prog_pure_n 2
    rw [bv64_add_ofNat_one]
    prog_steps_block
    rw [bs_getElem_eq_s0 hpos1]
    let b1 := (s ++ [0#8]).getD (pos + 1) 0#8
    by_cases hx : ((b1 ||| 0x20#8) == 0x78#8) = true
    · have hToLo : (((if BitVec.ult (b1.zeroExtend 32 - 0x41#32) 0x1a#32 then 0x20#32 else 0#32) |||
          b1.zeroExtend 32) != 0x78#32) = false := by
        simp only [bne, bv32_tolower_eq_x, hx, Bool.not_true]
      prog_branch_false
      have hb1ne : b1 ≠ 0#8 := fun h0 => by rw [h0] at hx; revert hx; decide
      have hpos1Lt : pos + 1 < s.length := lt_s_len_of_getD_ne_nul hpos1 hb1ne
      have hpos2 : pos + 2 ≤ s.length := by omega
      have hpos2Bs : pos + 2 < (s ++ [0#8] ++ tail).length := by simp; omega
      prog_enter
      prog_pure_n 4
      rw [bv64_add_ofNat_two]
      prog_steps_block
      rw [bs_getElem_eq_s0 hpos2]
      let b2 := (s ++ [0#8]).getD (pos + 2) 0#8
      by_cases hhex1 : BitVec.ult (b2.zeroExtend 32 - 0x30#32) 10#32 = true
      · prog_branch_true
        have hIsHex : isHexDigit b2 = true := by rw [← bv32_isHex_or, hhex1]; rfl
        have hResEq : zeroPrefixRes s base32 neg pos = digitLoopRes s neg 16 (pos + 2) := by
          unfold zeroPrefixRes
          dsimp only [b1, b2] at hx hIsHex
          simp only [hb016, hx, hIsHex, Bool.and_self, ↓reduceIte]
        rw [hResEq]
        exact wp_blk14 ext cfg onExit ab dq sPtr endPtr tp s tail oldErrno neg 16 (pos + 2)
          (by omega) hpos2 hErrno
      · have hhex1F : BitVec.ult (b2.zeroExtend 32 - 0x30#32) 10#32 = false :=
          Bool.eq_false_iff.mpr hhex1
        prog_branch_false
        prog_steps_block
        rw [trunc32_zext64_bv8]
        by_cases hhex2 : BitVec.ult ((b2.zeroExtend 32 &&& 0xffffffdf#32) - 0x41#32) 6#32 = true
        · prog_branch_true
          have hIsHex : isHexDigit b2 = true := by rw [← bv32_isHex_or, hhex2, Bool.or_true]
          have hResEq : zeroPrefixRes s base32 neg pos = digitLoopRes s neg 16 (pos + 2) := by
            unfold zeroPrefixRes
            dsimp only [b1, b2] at hx hIsHex
            simp only [hb016, hx, hIsHex, Bool.and_self, ↓reduceIte]
          rw [hResEq]
          exact wp_blk14 ext cfg onExit ab dq sPtr endPtr tp s tail oldErrno neg 16 (pos + 2)
            (by omega) hpos2 hErrno
        · have hhex2F : BitVec.ult ((b2.zeroExtend 32 &&& 0xffffffdf#32) - 0x41#32) 6#32 = false :=
            Bool.eq_false_iff.mpr hhex2
          prog_branch_false
          have hIsHex : isHexDigit b2 = false := by rw [← bv32_isHex_or, hhex1F, hhex2F]; rfl
          exact hBlk35 (by dsimp only [b2] at hIsHex; rw [hIsHex]; simp)
    · have hxF : ((b1 ||| 0x20#8) == 0x78#8) = false := Bool.eq_false_iff.mpr hx
      have hToLo : (((if BitVec.ult (b1.zeroExtend 32 - 0x41#32) 0x1a#32 then 0x20#32 else 0#32) |||
          b1.zeroExtend 32) != 0x78#32) = true := by
        simp only [bne, bv32_tolower_eq_x, hxF, Bool.not_false]
      prog_branch_true
      exact hBlk35 (by dsimp only [b1] at hxF; rw [hxF]; simp)
  · have hb016F : (base32 == 0#32 || base32 == 16#32) = false := Bool.eq_false_iff.mpr hb016
    have hTstNe : (base32 &&& 0xffffffef#32 != 0#32) = true := by
      simp only [bne, hTst, hb016F, Bool.not_false]
    prog_branch_true
    have hb0F : (base32 == 0#32) = false := by
      cases h : (base32 == 0#32) <;> simp_all
    have hge2 : 2 ≤ base32.toNat := by
      have hne0 : base32.toNat ≠ 0 := fun h => by
        have : base32 = 0#32 := by apply BitVec.eq_of_toNat_eq; simpa using h
        rw [this] at hb0F; revert hb0F; decide
      dsimp only [base32] at hne0 ⊢; omega
    have hResEq : zeroPrefixRes s base32 neg pos = digitLoopRes s neg base32.toNat pos := by
      unfold zeroPrefixRes; rw [hb016F]; simp only [Bool.false_and, hb0F, Bool.false_eq_true, ↓reduceIte]
    rw [hResEq]
    exact wp_blk36 ext cfg onExit ab dq sPtr endPtr tp s tail oldErrno neg base64 pos
      ⟨hge2, hvalid.1⟩ hpos hErrno

/-- Result for a non-`'0'` first byte `c0` at `pos` with sign `neg`. -/
private def nonZeroPrefixRes (s : List (BitVec 8)) (base32 : BitVec 32) (neg : Bool)
    (pos : Nat) : StrtoResult :=
  let realBase := if base32 == 0#32 then 10 else base32.toNat
  if (charToDigit? ((s ++ [0#8]).getD pos 0#8) realBase).isNone then ⟨0#64, 0, none⟩
  else digitLoopRes s neg realBase pos

/-- Block 9 (`+0x05c`): non-`'0'` first-digit check, jumping to `blk 13 -> blk 14` or `blk 63`. -/
private theorem wp_blk9 (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (dq : Dfrac) (sPtr endPtr tp : BitVec 64)
    (s tail : List (BitVec 8)) (oldErrno : BitVec 32) (neg : Bool) (base64 : BitVec 64) (pos : Nat)
    (hvalid : (base64.truncate 32).toNat ≤ 36 ∧ (base64.truncate 32).toNat ≠ 1)
    (hpos : pos ≤ s.length) (hErrno : ext.calls 0 1 (errnoV4Spec tp)) :
    let c0 := (s ++ [0#8]).getD pos 0#8
    strtoimaxMem dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno ⊢
      (strtoimaxBlockCtx ext cfg onExit ab
        (strtoimaxPost dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno
          (nonZeroPrefixRes s (base64.truncate 32) neg pos))).wpBlk 9
        [.int .w64 sPtr, .int .w64 endPtr, .int .w64 base64,
         .int .w64 (sPtr + BitVec.ofNat 64 pos),
         .int .w64 (c0.zeroExtend 64),
         .int .w64 (if neg then 1#64 else 0#64),
         .int .w64 ((c0.zeroExtend 32 - 0x30#32).zeroExtend 64)] := by
  dsimp only
  let base32 := base64.truncate 32
  let c0 := (s ++ [0#8]).getD pos 0#8
  let realBase := if base32 == 0#32 then 10 else base32.toNat
  have hrbBounds : 2 ≤ realBase ∧ realBase ≤ 36 := by
    dsimp only [realBase]; split
    · omega
    · rename_i hne
      have hne0 : base32.toNat ≠ 0 := fun h => hne (by
        rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; simpa using h)
      dsimp only [base32] at hne0 ⊢; omega
  have hCsel : (if (base32 == 0#32) = true then (10#32 : BitVec 32) else base32).zeroExtend 64 =
      BitVec.ofNat 64 realBase := by
    dsimp only [realBase]; split
    · rfl
    · apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend]
  have hBlk13 : (charToDigit? c0 realBase).isNone = false →
      strtoimaxMem dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno ⊢
        (strtoimaxBlockCtx ext cfg onExit ab
          (strtoimaxPost dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno
            (nonZeroPrefixRes s base32 neg pos))).wpBlk 13
          [.int .w64 endPtr, .int .w64 (sPtr + BitVec.ofNat 64 pos),
           .int .w64 (if neg then 1#64 else 0#64), .int .w64 (BitVec.ofNat 64 realBase)] := by
    intro hSome
    have hResEq : nonZeroPrefixRes s base32 neg pos = digitLoopRes s neg realBase pos := by
      unfold nonZeroPrefixRes; dsimp only [c0, realBase] at hSome ⊢
      simp only [hSome, Bool.false_eq_true, ↓reduceIte]
    rw [hResEq]
    have hRb32 : ((BitVec.ofNat 64 realBase).truncate 32 &&& 0x3f#32).zeroExtend 64 =
        BitVec.ofNat 64 realBase := by
      have h1 : (BitVec.ofNat 64 realBase).truncate 32 = BitVec.ofNat 32 realBase := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate, Nat.mod_eq_of_lt (by omega : realBase < 2 ^ 32)]
      rw [h1, bv32_and_3f_of_le36 hrbBounds.2]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : realBase < 2 ^ 32)]
    unfold strtoimaxMem strtoimaxBlockCtx
    prog_steps_block
    rw [hRb32]
    exact wp_blk14 ext cfg onExit ab dq sPtr endPtr tp s tail oldErrno neg realBase pos
      hrbBounds hpos hErrno
  have hBlk63 : (charToDigit? c0 realBase).isNone = true →
      strtoimaxMem dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno ⊢
        (strtoimaxBlockCtx ext cfg onExit ab
          (strtoimaxPost dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno
            (nonZeroPrefixRes s base32 neg pos))).wpBlk 63
          [.int .w64 sPtr, .int .w64 endPtr] := by
    intro hNone
    have hResEq : nonZeroPrefixRes s base32 neg pos = ⟨0#64, 0, none⟩ := by
      unfold nonZeroPrefixRes; dsimp only [c0, realBase] at hNone ⊢
      simp only [hNone, ↓reduceIte]
    rw [hResEq]
    exact wp_blk63 ext cfg onExit ab dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno
  have hBlk12 : ∀ (w12 : BitVec 32) (d : Nat),
      (w12 &&& 0xff#32) = BitVec.ofNat 32 d → d < 36 → charDigitVal? c0 = some d →
      strtoimaxMem dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno ⊢
        (strtoimaxBlockCtx ext cfg onExit ab
          (strtoimaxPost dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno
            (nonZeroPrefixRes s base32 neg pos))).wpBlk 12
          [.int .w64 sPtr, .int .w64 endPtr, .int .w64 (sPtr + BitVec.ofNat 64 pos),
           .int .w64 (if neg then 1#64 else 0#64), .int .w64 (w12.zeroExtend 64),
           .int .w64 (BitVec.ofNat 64 realBase)] := by
    intro w12 d hw12 hd36 hdv
    unfold strtoimaxMem strtoimaxBlockCtx
    prog_steps_block
    by_cases hlt : d < realBase
    · have hdig : (charToDigit? c0 realBase).isNone = false := by
        rw [charToDigit?_of_digitVal hdv]; simp only [hlt, ↓reduceIte, Option.isNone_some]
      prog_branch_false
      exact hBlk13 hdig
    · have hdig : (charToDigit? c0 realBase).isNone = true := by
        rw [charToDigit?_of_digitVal hdv]; simp only [hlt, ↓reduceIte, Option.isNone_none]
      prog_branch_true
      exact hBlk63 hdig
  unfold strtoimaxMem strtoimaxBlockCtx
  prog_steps_block
  by_cases hdec : BitVec.ult (c0 - 0x30#8) 10#8 = true
  · have hLe9 : BitVec.ule (c0.zeroExtend 32 - 0x30#32) 9#32 = true := by
      rw [bv32_dec_le9_iff]; exact hdec
    prog_branch_true
    rw [hCsel]
    obtain ⟨hdv, hd10, _, hd32⟩ := bv32_dec_digit_val c0 hdec
    exact hBlk12 (c0.zeroExtend 32 - 0x30#32) (c0 - 0x30#8).toNat hd32 (by omega) hdv
  · have hdecF : BitVec.ult (c0 - 0x30#8) 10#8 = false := Bool.eq_false_iff.mpr hdec
    have hLe9 : BitVec.ule (c0.zeroExtend 32 - 0x30#32) 9#32 = false := by
      rw [bv32_dec_le9_iff]; exact hdecF
    prog_branch_false
    rw [hCsel]
    prog_steps_block
    rw [trunc32_zext64_bv8]
    by_cases hup : (0x41 ≤ c0.toNat && c0.toNat ≤ 0x5a) = true
    · have hUpCond : BitVec.ule 0x1a#32 (c0.zeroExtend 32 - 0x41#32) = false := by
        rw [bv32_upper_ge26_iff, hup]; rfl
      prog_branch_false
      prog_steps_block
      rw [trunc32_zext64_bv8]
      obtain ⟨hdv, hd36, _, hd32⟩ := bv32_upper_digit_val c0 hup
      exact hBlk12 (c0.zeroExtend 32 - 0x37#32) (c0.toNat - 0x41 + 10) hd32 hd36 hdv
    · have hupF : (0x41 ≤ c0.toNat && c0.toNat ≤ 0x5a) = false := Bool.eq_false_iff.mpr hup
      have hUpCond : BitVec.ule 0x1a#32 (c0.zeroExtend 32 - 0x41#32) = true := by
        rw [bv32_upper_ge26_iff, hupF]; rfl
      prog_branch_true
      prog_steps_block
      rw [trunc32_zext64_bv8]
      by_cases hlo : (0x61 ≤ c0.toNat && c0.toNat ≤ 0x7a) = true
      · have hLoCond : BitVec.ule 0x1a#32 (c0.zeroExtend 32 - 0x61#32) = false := by
          rw [bv32_lower_ge26_iff, hlo]; rfl
        prog_branch_false
        prog_steps_block
        rw [trunc32_zext64_bv8]
        obtain ⟨hdv, hd36, _, hd32⟩ := bv32_lower_digit_val c0 hlo
        let d := c0.toNat - 0x61 + 10
        by_cases hlt : d < realBase
        · have hdig : (charToDigit? c0 realBase).isNone = false := by
            rw [charToDigit?_of_digitVal hdv]; dsimp only [d] at hlt; simp only [hlt, ↓reduceIte, Option.isNone_some]
          prog_branch_true
          exact hBlk13 hdig
        · have hdig : (charToDigit? c0 realBase).isNone = true := by
            rw [charToDigit?_of_digitVal hdv]; dsimp only [d] at hlt; simp only [hlt, ↓reduceIte, Option.isNone_none]
          prog_branch_false
          exact hBlk63 hdig
      · have hloF : (0x61 ≤ c0.toNat && c0.toNat ≤ 0x7a) = false := Bool.eq_false_iff.mpr hlo
        have hLoCond : BitVec.ule 0x1a#32 (c0.zeroExtend 32 - 0x61#32) = true := by
          rw [bv32_lower_ge26_iff, hloF]; rfl
        prog_branch_true
        have hdig : (charToDigit? c0 realBase).isNone = true := by
          rw [charToDigit?_none_of_digitVal_none (charDigitVal?_none_of_not_alnum c0 hdecF hupF hloF)]
          rfl
        exact hBlk63 hdig

/-- Result after skipping whitespace up to `pos0`. -/
private def afterSpacesRes (s : List (BitVec 8)) (base32 : BitVec 32) (pos0 : Nat) : StrtoResult :=
  let b0 := (s ++ [0#8]).getD pos0 0#8
  let neg := b0 == 0x2d#8
  let pos := if b0 == 0x2d#8 || b0 == 0x2b#8 then pos0 + 1 else pos0
  let c0 := (s ++ [0#8]).getD pos 0#8
  if c0 == 0x30#8 then zeroPrefixRes s base32 neg pos
  else nonZeroPrefixRes s base32 neg pos

private theorem strtoimaxPure_eq_afterSpacesRes (s : List (BitVec 8)) (base32 : BitVec 32)
    (hvalid : base32.toNat ≤ 36 ∧ base32.toNat ≠ 1) :
    strtoimaxPure (s ++ [0#8]) base32 =
      afterSpacesRes s base32 (skipSpaces (s ++ [0#8]) 0) := by
  have hInv : (base32.toNat > 36 || base32.toNat == 1) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
    exact ⟨by omega, hvalid.2⟩
  unfold strtoimaxPure
  rw [hInv]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hMatch : ∀ op : Option (Bool × Nat × Nat),
      op = parseDigitPrefix (s ++ [0#8]) base32 →
      (if hp : op.isSome then
        let t := op.get hp
        if t.1 then
          let r := zigParseDigitsNegI64 (s ++ [0#8]) t.2.2 t.2.1 0#64
          if r.1 then ⟨int64Min, r.2.2, some errnoErange⟩ else ⟨r.2.1, r.2.2, none⟩
        else
          let r := zigParseDigitsPosI64 (s ++ [0#8]) t.2.2 t.2.1 0#64
          if r.1 then ⟨int64Max, r.2.2, some errnoErange⟩ else ⟨r.2.1, r.2.2, none⟩
      else ⟨0#64, 0, none⟩) = afterSpacesRes s base32 (skipSpaces (s ++ [0#8]) 0) := by
    intro op hop
    unfold parseDigitPrefix at hop
    unfold afterSpacesRes zeroPrefixRes nonZeroPrefixRes
    dsimp only at hop ⊢
    generalize (if ((s ++ [0#8]).getD (skipSpaces (s ++ [0#8]) 0) 0#8 == 0x2d#8 ||
        (s ++ [0#8]).getD (skipSpaces (s ++ [0#8]) 0) 0#8 == 0x2b#8) = true
        then skipSpaces (s ++ [0#8]) 0 + 1 else skipSpaces (s ++ [0#8]) 0) = pos at hop ⊢
    split at hop
    · rename_i hc0; simp only [hc0, ↓reduceIte]
      split at hop
      · rename_i hhex; simp only [hhex, ↓reduceIte]; subst hop; rfl
      · rename_i hhex; simp only [hhex]
        split at hop
        · rename_i hb0; simp only [hb0, ↓reduceIte]; subst hop; rfl
        · rename_i hb0; simp only [hb0]; subst hop; rfl
    · rename_i hc0; simp only [hc0]
      generalize (if (base32 == 0#32) = true then 10 else base32.toNat) = rb at hop ⊢
      split at hop
      · rename_i hnone; simp only [hnone, ↓reduceIte]; subst hop; rfl
      · rename_i hnone; simp only [hnone]; subst hop; rfl
  exact hMatch _ rfl

/-- Block 4 (`+0x024`): skip ASCII whitespace loop + optional sign + dispatch to `blk 31` / `blk 9`. -/
private theorem wp_blk4 (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (dq : Dfrac) (sPtr endPtr tp : BitVec 64)
    (s tail : List (BitVec 8)) (oldErrno : BitVec 32) (base64 : BitVec 64)
    (hvalid : (base64.truncate 32).toNat ≤ 36 ∧ (base64.truncate 32).toNat ≠ 1)
    (hErrno : ext.calls 0 1 (errnoV4Spec tp)) :
    ∀ (rem pos : Nat), s.length + 1 - pos = rem → pos ≤ s.length →
      strtoimaxMem dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno ⊢
        (strtoimaxBlockCtx ext cfg onExit ab
          (strtoimaxPost dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno
            (afterSpacesRes s (base64.truncate 32) (skipSpaces (s ++ [0#8]) pos)))).wpBlk 4
          [.int .w64 sPtr, .int .w64 endPtr, .int .w64 base64,
           .int .w64 (sPtr + BitVec.ofNat 64 (pos + 1))] := by
  intro rem
  induction rem with
  | zero => intro pos hrem hpos; omega
  | succ rem ih =>
    intro pos hrem hpos
    have hposBs : pos < (s ++ [0#8] ++ tail).length := by simp; omega
    unfold strtoimaxMem strtoimaxBlockCtx
    prog_enter
    prog_pure_n 2
    rw [bv64_add_succ_sub_one]
    prog_steps_block
    rw [bs_getElem_eq_s0 hpos]
    let b0 := (s ++ [0#8]).getD pos 0#8
    have hSpaceLo := bv32_isSpace_lo b0
    by_cases hlo : BitVec.ult (b0 - 9#8) 5#8 = true
    · have hCond : BitVec.ult (b0.zeroExtend 32 - 9#32) 5#32 = true := by rw [hSpaceLo]; exact hlo
      have hSp : isAsciiSpace b0 = true := by simp [isAsciiSpace, hlo]
      have hbne : b0 ≠ 0#8 := fun h0 => by rw [h0, isAsciiSpace_nul] at hSp; cases hSp
      have hpos1 : pos + 1 ≤ s.length := by have := lt_s_len_of_getD_ne_nul hpos hbne; omega
      rw [skipSpaces_step_space (pos := pos) hSp]
      prog_branch_true
      prog_steps_block
      rw [bv64_add_ofNat_one]
      exact ih (pos + 1) (by omega) hpos1
    · have hloF : BitVec.ult (b0 - 9#8) 5#8 = false := Bool.eq_false_iff.mpr hlo
      have hCond : BitVec.ult (b0.zeroExtend 32 - 9#32) 5#32 = false := by rw [hSpaceLo]; exact hloF
      prog_branch_false
      prog_steps_block
      rw [trunc32_zext64_bv8]
      by_cases h20 : (b0 == 0x20#8) = true
      · have hCond20 : (b0.zeroExtend 32 == 0x20#32) = true := by
          change (b0.zeroExtend 32 == (0x20#8).zeroExtend 32) = true
          rw [bv32_eq_byte]; exact h20
        have hSp : isAsciiSpace b0 = true := by simp [isAsciiSpace, h20]
        have hbne : b0 ≠ 0#8 := fun h0 => by rw [h0, isAsciiSpace_nul] at hSp; cases hSp
        have hpos1 : pos + 1 ≤ s.length := by have := lt_s_len_of_getD_ne_nul hpos hbne; omega
        rw [skipSpaces_step_space (pos := pos) hSp]
        prog_branch_true
        prog_steps_block
        rw [bv64_add_ofNat_one]
        exact ih (pos + 1) (by omega) hpos1
      · have h20F : (b0 == 0x20#8) = false := Bool.eq_false_iff.mpr h20
        have hCond20 : (b0.zeroExtend 32 == 0x20#32) = false := by
          change (b0.zeroExtend 32 == (0x20#8).zeroExtend 32) = false
          rw [bv32_eq_byte]; exact h20F
        have hSpF : isAsciiSpace b0 = false := by simp [isAsciiSpace, hloF, h20F]
        rw [skipSpaces_step_stop (pos := pos) hSpF]
        prog_branch_false
        prog_steps_block
        rw [trunc32_zext64_bv8]
        by_cases hPlus : (b0 == 0x2b#8) = true
        · have hPlus32 : (b0.zeroExtend 32 == 0x2b#32) = true := by
            change (b0.zeroExtend 32 == (0x2b#8).zeroExtend 32) = true
            rw [bv32_eq_byte]; exact hPlus
          have hb0Eq : b0 = 0x2b#8 := beq_iff_eq.mp hPlus
          have hpos1 : pos + 1 ≤ s.length := by
            have := lt_s_len_of_getD_ne_nul hpos (by dsimp only [b0] at hb0Eq; rw [hb0Eq]; decide); omega
          have hpos1Bs : pos + 1 < (s ++ [0#8] ++ tail).length := by simp; omega
          prog_branch_true
          prog_steps_block
          rw [bs_getElem_eq_s0 hpos1]
          let c0 := (s ++ [0#8]).getD (pos + 1) 0#8
          have hAfter : afterSpacesRes s (base64.truncate 32) pos =
              if c0 == 0x30#8 then zeroPrefixRes s (base64.truncate 32) false (pos + 1)
              else nonZeroPrefixRes s (base64.truncate 32) false (pos + 1) := by
            unfold afterSpacesRes; dsimp only [b0, c0] at hb0Eq ⊢
            rw [hb0Eq]; rfl
          rw [hAfter]
          by_cases hc0 : (c0 == 0x30#8) = true
          · have hc0Ne : (c0.zeroExtend 32 - 0x30#32 != 0#32) = false := by
              simp only [bne, bv32_sub30_eq_zero, hc0, Bool.not_true]
            simp only [hc0, ↓reduceIte]
            prog_branch_false
            exact wp_blk31 ext cfg onExit ab dq sPtr endPtr tp s tail oldErrno false base64 (pos + 1)
              hvalid hpos1 (beq_iff_eq.mp hc0) hErrno
          · have hc0F : (c0 == 0x30#8) = false := Bool.eq_false_iff.mpr hc0
            have hc0Ne : (c0.zeroExtend 32 - 0x30#32 != 0#32) = true := by
              simp only [bne, bv32_sub30_eq_zero, hc0F, Bool.not_false]
            simp only [hc0F, Bool.false_eq_true, ↓reduceIte]
            prog_branch_true
            exact wp_blk9 ext cfg onExit ab dq sPtr endPtr tp s tail oldErrno false base64 (pos + 1)
              hvalid hpos1 hErrno
        · have hPlusF : (b0 == 0x2b#8) = false := Bool.eq_false_iff.mpr hPlus
          have hPlus32 : (b0.zeroExtend 32 == 0x2b#32) = false := by
            change (b0.zeroExtend 32 == (0x2b#8).zeroExtend 32) = false
            rw [bv32_eq_byte]; exact hPlusF
          prog_branch_false
          prog_steps_block
          rw [trunc32_zext64_bv8]
          by_cases hMinus : (b0 == 0x2d#8) = true
          · have hMinusEq : (b0.zeroExtend 32 == 0x2d#32) = true := by
              change (b0.zeroExtend 32 == (0x2d#8).zeroExtend 32) = true
              rw [bv32_eq_byte]; exact hMinus
            have hMinus32 : (b0.zeroExtend 32 != 0x2d#32) = false := by
              simp only [bne, hMinusEq, Bool.not_true]
            have hb0Eq : b0 = 0x2d#8 := beq_iff_eq.mp hMinus
            have hpos1 : pos + 1 ≤ s.length := by
              have := lt_s_len_of_getD_ne_nul hpos (by dsimp only [b0] at hb0Eq; rw [hb0Eq]; decide); omega
            have hpos1Bs : pos + 1 < (s ++ [0#8] ++ tail).length := by simp; omega
            prog_branch_false
            prog_steps_block
            rw [bs_getElem_eq_s0 hpos1]
            let c0 := (s ++ [0#8]).getD (pos + 1) 0#8
            have hAfter : afterSpacesRes s (base64.truncate 32) pos =
                if c0 == 0x30#8 then zeroPrefixRes s (base64.truncate 32) true (pos + 1)
                else nonZeroPrefixRes s (base64.truncate 32) true (pos + 1) := by
              unfold afterSpacesRes; dsimp only [b0, c0] at hb0Eq ⊢
              rw [hb0Eq]; rfl
            rw [hAfter]
            by_cases hc0 : (c0 == 0x30#8) = true
            · have hc0Eq : (c0.zeroExtend 32 - 0x30#32 == 0#32) = true := by
                rw [bv32_sub30_eq_zero]; exact hc0
              simp only [hc0, ↓reduceIte]
              prog_branch_true
              exact wp_blk31 ext cfg onExit ab dq sPtr endPtr tp s tail oldErrno true base64 (pos + 1)
                hvalid hpos1 (beq_iff_eq.mp hc0) hErrno
            · have hc0F : (c0 == 0x30#8) = false := Bool.eq_false_iff.mpr hc0
              have hc0Eq : (c0.zeroExtend 32 - 0x30#32 == 0#32) = false := by
                rw [bv32_sub30_eq_zero]; exact hc0F
              simp only [hc0F, Bool.false_eq_true, ↓reduceIte]
              prog_branch_false
              exact wp_blk9 ext cfg onExit ab dq sPtr endPtr tp s tail oldErrno true base64 (pos + 1)
                hvalid hpos1 hErrno
          · have hMinusF : (b0 == 0x2d#8) = false := Bool.eq_false_iff.mpr hMinus
            have hMinusEq : (b0.zeroExtend 32 == 0x2d#32) = false := by
              change (b0.zeroExtend 32 == (0x2d#8).zeroExtend 32) = false
              rw [bv32_eq_byte]; exact hMinusF
            have hMinus32 : (b0.zeroExtend 32 != 0x2d#32) = true := by
              simp only [bne, hMinusEq, Bool.not_false]
            prog_branch_true
            prog_steps_block
            rw [trunc32_zext64_bv8, bv64_add_succ_sub_one']
            have hAfter : afterSpacesRes s (base64.truncate 32) pos =
                if b0 == 0x30#8 then zeroPrefixRes s (base64.truncate 32) false pos
                else nonZeroPrefixRes s (base64.truncate 32) false pos := by
              unfold afterSpacesRes; dsimp only [b0] at hMinusF hPlusF ⊢
              simp only [hMinusF, hPlusF, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            rw [hAfter]
            by_cases hc0 : (b0 == 0x30#8) = true
            · have hc0Eq : (b0.zeroExtend 32 - 0x30#32 == 0#32) = true := by
                rw [bv32_sub30_eq_zero]; exact hc0
              simp only [hc0, ↓reduceIte]
              prog_branch_true
              exact wp_blk31 ext cfg onExit ab dq sPtr endPtr tp s tail oldErrno false base64 pos
                hvalid hpos (beq_iff_eq.mp hc0) hErrno
            · have hc0F : (b0 == 0x30#8) = false := Bool.eq_false_iff.mpr hc0
              have hc0Eq : (b0.zeroExtend 32 - 0x30#32 == 0#32) = false := by
                rw [bv32_sub30_eq_zero]; exact hc0F
              simp only [hc0F, Bool.false_eq_true, ↓reduceIte]
              prog_branch_false
              prog_steps_block
              exact wp_blk9 ext cfg onExit ab dq sPtr endPtr tp s tail oldErrno false base64 pos
                hvalid hpos hErrno

/-- Block 0 (`+0x000`): entry point, base validation (`> 36` or `= 1`), and dispatch to `blk 4`. -/
private theorem wp_blk0 (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (dq : Dfrac) (sPtr endPtr tp : BitVec 64)
    (s tail : List (BitVec 8)) (oldErrno : BitVec 32) (base64 : BitVec 64)
    (hErrno : ext.calls 0 1 (errnoV4Spec tp)) :
    strtoimaxMem dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno ⊢
      (strtoimaxBlockCtx ext cfg onExit ab
        (strtoimaxPost dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno
          (strtoimaxPure (s ++ [0#8]) (base64.truncate 32)))).wpBlk 0
        [.int .w64 sPtr, .int .w64 endPtr, .int .w64 base64] := by
  let base32 := base64.truncate 32
  unfold strtoimaxMem strtoimaxBlockCtx
  prog_steps_block
  by_cases hgt : base32.toNat > 36
  · have hUlt : BitVec.ult 36#32 base32 = true := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]; omega
    have hPure : strtoimaxPure (s ++ [0#8]) base32 = ⟨0#64, 0, some errnoEinval⟩ := by
      unfold strtoimaxPure; simp only [hgt, decide_true, Bool.true_or, ↓reduceIte]
    rw [hPure]
    prog_branch_true
    exact wp_blk27 ext cfg onExit ab dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno hErrno
  · have hUlt : BitVec.ult 36#32 base32 = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
    prog_branch_false
    prog_steps_block
    by_cases heq1 : base32.toNat = 1
    · have hEq1B : (base32 == 1#32) = true := by
        rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; simpa using heq1
      have hPure : strtoimaxPure (s ++ [0#8]) base32 = ⟨0#64, 0, some errnoEinval⟩ := by
        unfold strtoimaxPure; simp only [heq1, beq_self_eq_true, Bool.or_true, ↓reduceIte]
      rw [hPure]
      prog_branch_true
      exact wp_blk27 ext cfg onExit ab dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno hErrno
    · have hEq1B : (base32 == 1#32) = false := by
        rw [beq_eq_false_iff_ne]; intro h
        exact heq1 (by have := congrArg BitVec.toNat h; simpa using this)
      have hvalid : base32.toNat ≤ 36 ∧ base32.toNat ≠ 1 := ⟨by omega, heq1⟩
      rw [strtoimaxPure_eq_afterSpacesRes s base32 hvalid]
      prog_branch_false
      prog_steps_block
      exact wp_blk4 ext cfg onExit ab dq sPtr endPtr tp s tail oldErrno base64 hvalid hErrno
        (s.length + 1) 0 (by omega) (Nat.zero_le _)

/-! ## 3. Machine Linking & Parametric Public Theorems -/

private theorem veneers_of_remap {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {canon atom : CodeAtom}
    (hId : idMap canon.id = atom.id) (hven : ∀ off, pl.veneerAt atom.id off = none) :
    ctx ⊢ AtomVeneersLoaded canon (remapAtomPlacement idMap pl) := by
  refine Entails.trans (by sep_perm : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers fun off => ?_)
  change pl.veneerAt (idMap canon.id) off = none
  rw [hId]; exact hven off

private def strtoimaxSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "__errno_location"
  | 1 => pl.atomAddr strtoimaxCanonAtom.id
  | _ => 0#64

private def strtoimaxStackOf (errnoStack : Nat) : SymId → Nat
  | 0 => errnoStack
  | 1 => strtoimaxStackNeed errnoStack
  | _ => 0

private def strtoimaxExt (pl : LinkPlacement) (tp : BitVec 64) : Arm64EnvCtx :=
  (Arm64EnvCtx.empty (strtoimaxSymAddr pl) strtoimax_ccTable).withCall 0 1 (errnoV4Spec tp)

private def strtoimaxV4Spec (dq : Dfrac) (sPtr endPtr tp : BitVec 64)
    (s tail : List (BitVec 8)) (base : BitVec 32) (oldErrno : BitVec 32) : V4CallSpec SepProp where
  cc := 0
  pre
    | [.int .w64 x0, .int .w64 x1, .int .w64 x2] =>
      ⌜x0 = sPtr ∧ x1 = endPtr ∧ x2.truncate 32 = base ∧
        0#8 ∉ s ∧ sPtr.toNat + s.length + 1 + tail.length ≤ 2 ^ 64⌝ ∗
      strtoimaxMem dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno
    | _ => ⌜False⌝
  post
    | _, rets =>
      strtoimaxPost dq sPtr endPtr tp (s ++ [0#8] ++ tail) oldErrno
        (strtoimaxPure (s ++ [0#8]) base) rets

private theorem strtoimax_wp (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (sPtr endPtr tp : BitVec 64) (s tail : List (BitVec 8))
    (base : BitVec 32) (oldErrno : BitVec 32) (args : List Val) :
    (strtoimaxV4Spec dq sPtr endPtr tp s tail base oldErrno).pre args ⊢
      wpProgCall arm64V4Arch .erased strtoimaxProg (strtoimaxExt pl tp)
        { tlsBase := 0#64 } (fun o _ => onExit o) strtoimaxSym 0 args
        ((strtoimaxV4Spec dq sPtr endPtr tp s tail base oldErrno).post args) := by
  match args with
  | [.int .w64 x0, .int .w64 x1, .int .w64 x2] =>
    dsimp only [strtoimaxV4Spec]
    ipm enter as [pure hPre, hMem]
    rcases hPre with ⟨rfl, rfl, rfl, _, _⟩
    ipm exit
    prog_inline
    intro ab _
    dsimp only [wpFnTerm]
    refine Entails.trans (by sep_perm : _ ⊢ strtoimaxMem dq x0 x1 tp (s ++ [0#8] ++ tail) oldErrno) ?_
    exact wp_blk0 (strtoimaxExt pl tp) { tlsBase := 0#64 } (fun o _ => onExit o) ab
      dq x0 x1 tp s tail oldErrno x2 (Arm64EnvCtx.withCall_self _ 0 1 _)
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _
  | .v128 _ :: _ | .bool _ :: _ | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _
  | .int .w64 _ :: .v128 _ :: _ | .int .w64 _ :: .bool _ :: _
  | .int .w64 _ :: .int .w8 _ :: _ | .int .w64 _ :: .int .w16 _ :: _ | .int .w64 _ :: .int .w32 _ :: _
  | .int .w64 _ :: .int .w64 _ :: .v128 _ :: _ | .int .w64 _ :: .int .w64 _ :: .bool _ :: _
  | .int .w64 _ :: .int .w64 _ :: .int .w8 _ :: _ | .int .w64 _ :: .int .w64 _ :: .int .w16 _ :: _
  | .int .w64 _ :: .int .w64 _ :: .int .w32 _ :: _ =>
    simp only [strtoimaxV4Spec]; exact pure_elim False.elim

end V5Proof

public section

/-- Parametric ProofLib V5 verification of stock Zig 0.17.1 `c.stdlib.strtoimax` over any matching
    `CodeAtom` (`matchesStrtoimax atom = true`) and caller-supplied `__errno_location` contract,
    for a NUL-terminated buffer `s ++ [0#8] ++ tail` with arbitrary trailing bytes `tail`. -/
theorem strtoimaxPadded_of_callee_codeAtom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (dq : Dfrac) (sPtr endPtr tp : BitVec 64) (s tail : List (BitVec 8))
    (base : BitVec 32) (oldErrno : BitVec 32)
    (hErrno : AbiCallOk onExit (pl.symAddr "__errno_location") ctx (errnoLocationSpec tp) .sysv)
    (hMatch : matchesStrtoimax atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (strtoimaxPaddedSpec dq sPtr endPtr tp s tail base oldErrno) .sysv := by
  let idMap := strtoimaxIdMap atom.id
  let pl' := remapAtomPlacement idMap pl
  have hIdCode : idMap strtoimaxCanonAtom.id = atom.id := by
    change idMap strtoimaxCanonId = atom.id; simp [idMap, strtoimaxIdMap]
  have hCode' : ctx ⊢ CodeAtomLoaded strtoimaxCanonAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded strtoimaxCanonAtom pl' := veneers_of_remap hIdCode hven
  have hExtSound : Arm64ExtSound onExit ctx (strtoimaxExt pl' tp) (strtoimaxStackOf 0) .sysv :=
    arm64ExtSound_withCall
      (arm64ExtSound_empty (strtoimaxSymAddr pl') strtoimax_ccTable (strtoimaxStackOf 0))
      (cc := aapcs64CallConv 0 1 0 0 false)
      (sig := { argLocs := [], retLocs := [.x 0], stackNeed := 0, flavor := .sysv })
      rfl rfl (abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 0 1 0 0 false)
        (stackNeed := 0) (v4Spec := errnoV4Spec tp)
        rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hErrno)
  have hRaw := abiCallOk_of_singleMidFn_noTpidr
    (ext := strtoimaxExt pl' tp) (stackOf := strtoimaxStackOf 0)
    (sym := strtoimaxSym) (ccId := 0) (fn := strtoimax_l2)
    (spec := strtoimaxV4Spec dq sPtr endPtr tp s tail base oldErrno) (flavor := .sysv)
    hExtSound rfl rfl
    (fun envCtx _ _ _ hCalls => by
      have hL := strtoimax_lowerSoundWith onExit pl' ctx envCtx 0
        (fun d => strtoimaxStackOf 0 d.sym) hCode' hVen'
        (fun d hd => by
          simp only [strtoimax_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd; exact Nat.le_refl 0)
        (fun desc calleeCc sig spec hd hLk hSig hCall => by
          simp only [strtoimax_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          refine ⟨rfl, ?_⟩
          have hAddr : (strtoimaxExt pl' tp).symAddr 0 =
              pl'.resolveTarget (.sym "__errno_location" false) 0 := by
            change pl.symAddr "__errno_location" = pl.symAddr "__errno_location" + 0#64; bv_omega
          rw [← hAddr]; exact hCalls 0 1 calleeCc sig spec hLk hSig hCall)
      exact hL.forget)
    (strtoimax_wp onExit pl' dq sPtr endPtr tp s tail base oldErrno)
  have hAddr : pl'.atomAddr strtoimaxCanonAtom.id = pl.atomAddr atom.id := by
    change pl.atomAddr (idMap strtoimaxCanonAtom.id) = pl.atomAddr atom.id; rw [hIdCode]
  change AbiCallOk onExit (pl'.atomAddr strtoimaxCanonAtom.id) ctx _ .sysv at hRaw
  rw [hAddr] at hRaw
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hRaw

/-- Symbol-addressed wrapper for `strtoimaxPadded_of_callee_codeAtom_ok`, covering any alias
    (`"strtol"`, `"strtoll"`, `"strtoimax"`, `"__strtol_internal"`, `"__strtoll_internal"`,
    `"__strtoimax_internal"`). -/
theorem strtoimaxPadded_of_callee_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} (symName : String)
    (hSym : pl.symAddr symName = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (dq : Dfrac) (sPtr endPtr tp : BitVec 64) (s tail : List (BitVec 8))
    (base : BitVec 32) (oldErrno : BitVec 32)
    (hErrno : AbiCallOk onExit (pl.symAddr "__errno_location") ctx (errnoLocationSpec tp) .sysv)
    (hMatch : matchesStrtoimax atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr symName) ctx
      (strtoimaxPaddedSpec dq sPtr endPtr tp s tail base oldErrno) .sysv := by
  rw [hSym]
  exact strtoimaxPadded_of_callee_codeAtom_ok atom hcode hven dq sPtr endPtr tp s tail base
    oldErrno hErrno hMatch

/-- Exact NUL-terminated C-string specialization of `strtoimaxPadded_of_callee_codeAtom_ok`. -/
theorem strtoimax_of_callee_codeAtom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (dq : Dfrac) (sPtr endPtr tp : BitVec 64) (s : List (BitVec 8))
    (base : BitVec 32) (oldErrno : BitVec 32)
    (hErrno : AbiCallOk onExit (pl.symAddr "__errno_location") ctx (errnoLocationSpec tp) .sysv)
    (hMatch : matchesStrtoimax atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (strtoimaxSpec dq sPtr endPtr tp s base oldErrno) .sysv := by
  have hPad := strtoimaxPadded_of_callee_codeAtom_ok atom hcode hven dq sPtr endPtr tp s [] base
    oldErrno hErrno hMatch
  have hSpecEq : strtoimaxSpec dq sPtr endPtr tp s base oldErrno =
      strtoimaxPaddedSpec dq sPtr endPtr tp s [] base oldErrno := by
    unfold strtoimaxSpec strtoimaxPaddedSpec
    simp only [List.append_nil, List.length_nil, Nat.add_zero]
  rw [hSpecEq]; exact hPad

/-- Symbol-addressed wrapper for `strtoimax_of_callee_codeAtom_ok`, covering any alias
    (`"strtol"`, `"strtoll"`, `"strtoimax"`, `"__strtol_internal"`, `"__strtoll_internal"`,
    `"__strtoimax_internal"`). -/
theorem strtoimax_of_callee_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} (symName : String)
    (hSym : pl.symAddr symName = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (dq : Dfrac) (sPtr endPtr tp : BitVec 64) (s : List (BitVec 8))
    (base : BitVec 32) (oldErrno : BitVec 32)
    (hErrno : AbiCallOk onExit (pl.symAddr "__errno_location") ctx (errnoLocationSpec tp) .sysv)
    (hMatch : matchesStrtoimax atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr symName) ctx
      (strtoimaxSpec dq sPtr endPtr tp s base oldErrno) .sysv := by
  rw [hSym]
  exact strtoimax_of_callee_codeAtom_ok atom hcode hven dq sPtr endPtr tp s base
    oldErrno hErrno hMatch

end

end VerifiedLibraries.Musl.Intscan
