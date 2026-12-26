/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Object.ObjUnit
public import ProofLib.X86.Lowering.Placement
public import VerifiedLibraries.LibcxxX86.Proofs.Containers.StringAt
public import VerifiedLibraries.LibcxxX86.Proofs.Runtime.StringFrame
import ProofLib.X86.SymExec.StepShapes
import ProofLib.X86.Sep.Tactics
import VerifiedLibraries.CxxAbiX86.Proofs.StepHelpers
import VerifiedLibraries.LibcxxX86.Proofs.StepHelpers
import VerifiedLibraries.LibcxxX86.Proofs.SeqHelpers
import VerifiedLibraries.LibcxxX86.Proofs.Runtime.KSteps
import VerifiedLibraries.LibcxxX86.Proofs.Runtime.StringSteps

set_option autoImplicit false

/-!
# Shared Capacity-Growth, SSO-Materialization, & Stepping Helpers (`StringGrowSteps`)

Continuation-style `k_*` wrappers, 24-byte SSO word materialization (`sso_materialize_24`),
generalized `k_align_alloc_r`, and the 12-instruction `k_grow_cap` block shared across
`push_back`, `reserve`, `append`, `__grow_by_and_replace`, and `__assign_external`.
-/

public section

namespace VerifiedLibraries.LibcxxX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.X86.Lowering
open VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.CxxAbiX86.Helpers
open VerifiedLibraries.LibcxxX86.Helpers
open scoped X86.SepNotation

/-! ## 1. Arithmetic & SSO-Tag Helpers -/

theorem evalCond_ne_sub32 (a b : BitVec 32) (df : Bool) :
    evalCond .ne (computeSub .D32 (BitVec.zeroExtend 64 a) (BitVec.zeroExtend 64 b) false df).2 =
      (a != b) := by
  have ha : BitVec.zeroExtend 64 a &&& 0xffffffff#64 = BitVec.zeroExtend 64 a := by
    apply BitVec.eq_of_toNat_eq
    have hlt := a.isLt
    simp only [BitVec.zeroExtend, BitVec.toNat_and, BitVec.toNat_setWidth,
      show (0xffffffff#64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (show a.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt hlt]
  have hb : BitVec.zeroExtend 64 b &&& 0xffffffff#64 = BitVec.zeroExtend 64 b := by
    apply BitVec.eq_of_toNat_eq
    have hlt := b.isLt
    simp only [BitVec.zeroExtend, BitVec.toNat_and, BitVec.toNat_setWidth,
      show (0xffffffff#64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt hlt]
  have hsub : ((BitVec.zeroExtend 64 a - BitVec.zeroExtend 64 b) &&& 0xffffffff#64 == 0#64) = (a == b) := by
    by_cases h : a = b
    · subst h; simp
    · have hne : ((BitVec.zeroExtend 64 a - BitVec.zeroExtend 64 b) &&& 0xffffffff#64) ≠ 0#64 := by
        intro heq; apply h; apply BitVec.eq_of_toNat_eq
        have h1 := congrArg BitVec.toNat heq
        simp only [BitVec.zeroExtend, BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_setWidth,
          show (0xffffffff#64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          BitVec.toNat_ofNat] at h1
        have := a.isLt; have := b.isLt; omega
      have hne' : (BitVec.zeroExtend 64 a - BitVec.zeroExtend 64 b &&& 0xffffffff#64 == 0#64) = false :=
        beq_eq_false_iff_ne.mpr hne
      have ha' : (a == b) = false := beq_eq_false_iff_ne.mpr h
      rw [hne', ha']
  simp only [evalCond, computeSub, opSizeMask, ha, hb, Bool.false_eq_true, ↓reduceIte,
    BitVec.sub_zero, hsub, bne]

theorem evalCond_ae_sub64_neg9 (n : Nat) (hn : n ≤ 0xfffffffffffffff6) (df : Bool) :
    evalCond .ae (computeSub .Q64 (BitVec.ofNat 64 n) 0xfffffffffffffff7#64 false df).2 = false := by
  rw [evalCond_ae_sub64]
  have hlt : ¬ (0xfffffffffffffff7#64 ≤ BitVec.ofNat 64 n) := by
    rw [BitVec.le_def, show (BitVec.ofNat 64 n).toNat = n by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]]
    change ¬ (0xfffffffffffffff7 ≤ n); omega
  exact decide_eq_false hlt

theorem sso_shr1_and7f {w0 : BitVec 64} {len : Nat}
    (hlen : len ≤ 22) (hb0 : w0.truncate 8 = BitVec.ofNat 8 (len * 2)) :
    ((((((w0.truncate 32).zeroExtend 64) >>> 1).truncate 32).zeroExtend 64 &&& 0x7f#64)) =
      BitVec.ofNat 64 len := by
  have h1 := congrArg BitVec.toNat hb0
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show len * 2 < 2 ^ 8 by omega)] at h1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_and, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    show (0x7f#64).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have hw := w0.isLt
  have hmod256 : (w0.toNat % 2 ^ 32) % 2 ^ 8 = len * 2 := by omega
  have hdiv : ((w0.toNat % 2 ^ 32) / 2) % 128 = len := by omega
  have h32 : (w0.toNat % 2 ^ 32) / 2 < 2 ^ 32 := by omega
  have h64 : (w0.toNat % 2 ^ 32) / 2 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt (show w0.toNat % 2 ^ 32 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt (show len < 2 ^ 64 by omega)]
  exact hdiv

theorem sso_shr1_tag {len : Nat} (hlen : len ≤ 22) :
    (((((BitVec.ofNat 8 (len * 2)).zeroExtend 64).truncate 32).zeroExtend 64 >>> 1).truncate 32).zeroExtend 64 =
      BitVec.ofNat 64 len := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show len * 2 < 2 ^ 8 by omega),
    Nat.mod_eq_of_lt (show len * 2 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show len * 2 < 2 ^ 32 by omega),
    Nat.shiftRight_eq_div_pow, Nat.pow_one,
    Nat.mul_div_cancel _ (by decide : 0 < 2),
    Nat.mod_eq_of_lt (show len < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show len < 2 ^ 64 by omega)]

/-! ## 2. 24-Byte SSO Word Materialization -/

private def bytes8ToU64 : List (BitVec 8) → BitVec 64
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
    b0.zeroExtend 64 ||| (b1.zeroExtend 64 <<< 8) ||| (b2.zeroExtend 64 <<< 16) |||
    (b3.zeroExtend 64 <<< 24) ||| (b4.zeroExtend 64 <<< 32) ||| (b5.zeroExtend 64 <<< 40) |||
    (b6.zeroExtend 64 <<< 48) ||| (b7.zeroExtend 64 <<< 56)
  | _ => 0#64

private theorem getLsbD_byte_sh_ne (b : BitVec 8) (k j : Nat) (hne : k ≠ j) (i : Nat) (hi : i < 8) :
    ((b.zeroExtend 64) <<< (8 * j)).getLsbD (8 * k + i) = false := by
  by_cases hlt : 8 * k + i < 8 * j
  · simp [hlt]
  · have hge : 8 ≤ 8 * k + i - 8 * j := by omega
    have htb : (b.zeroExtend 64).getLsbD (8 * k + i - 8 * j) = false := by
      rw [BitVec.zeroExtend, BitVec.getLsbD_setWidth]
      by_cases h64 : 8 * k + i - 8 * j < 64
      · simp only [h64, decide_true, Bool.true_and, BitVec.getLsbD, Nat.testBit,
          Nat.shiftRight_eq_div_pow]
        rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hge))]; rfl
      · simp [h64]
    simp [hlt, htb]

private theorem getLsbD_byte_sh_eq (b : BitVec 8) (k : Nat) (hk : k < 8) (i : Nat) (hi : i < 8) :
    ((b.zeroExtend 64) <<< (8 * k)).getLsbD (8 * k + i) = b.getLsbD i := by
  have hlt : ¬ (8 * k + i < 8 * k) := by omega
  have hsub : 8 * k + i - 8 * k = i := by omega
  have h64 : 8 * k + i < 64 := by omega
  simp [BitVec.zeroExtend, hlt, hsub, h64]

private theorem leBytes64_bytes8ToU64 (xs : List (BitVec 8)) (h : xs.length = 8) :
    AsmCore.leBytes64 (bytes8ToU64 xs) = xs := by
  match xs with
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
    simp only [AsmCore.leBytes64, bytes8ToU64, List.cons.injEq, and_true]
    have hbyte : ∀ (k : Nat) (hk : k < 8),
        (BitVec.extractLsb' (8 * k) 8
          (b0.zeroExtend 64 ||| (b1.zeroExtend 64 <<< 8) ||| (b2.zeroExtend 64 <<< 16) |||
           (b3.zeroExtend 64 <<< 24) ||| (b4.zeroExtend 64 <<< 32) ||| (b5.zeroExtend 64 <<< 40) |||
           (b6.zeroExtend 64 <<< 48) ||| (b7.zeroExtend 64 <<< 56))) =
        ([b0, b1, b2, b3, b4, b5, b6, b7][k]'hk) := fun k hk => by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, hi, decide_true, Bool.true_and]
      have h0 : (b0.zeroExtend 64).getLsbD (8 * k + i) = ((b0.zeroExtend 64) <<< (8 * 0)).getLsbD (8 * k + i) := by simp
      rw [h0]
      change (((b0.zeroExtend 64 <<< (8 * 0)).getLsbD (8 * k + i) || (b1.zeroExtend 64 <<< (8 * 1)).getLsbD (8 * k + i)) ||
        (b2.zeroExtend 64 <<< (8 * 2)).getLsbD (8 * k + i) || (b3.zeroExtend 64 <<< (8 * 3)).getLsbD (8 * k + i) ||
        (b4.zeroExtend 64 <<< (8 * 4)).getLsbD (8 * k + i) || (b5.zeroExtend 64 <<< (8 * 5)).getLsbD (8 * k + i) ||
        (b6.zeroExtend 64 <<< (8 * 6)).getLsbD (8 * k + i) || (b7.zeroExtend 64 <<< (8 * 7)).getLsbD (8 * k + i)) = _
      match k with
      | 0 => rw [getLsbD_byte_sh_eq b0 0 (by omega) i hi, getLsbD_byte_sh_ne b1 0 1 (by omega) i hi,
        getLsbD_byte_sh_ne b2 0 2 (by omega) i hi, getLsbD_byte_sh_ne b3 0 3 (by omega) i hi,
        getLsbD_byte_sh_ne b4 0 4 (by omega) i hi, getLsbD_byte_sh_ne b5 0 5 (by omega) i hi,
        getLsbD_byte_sh_ne b6 0 6 (by omega) i hi, getLsbD_byte_sh_ne b7 0 7 (by omega) i hi]; simp
      | 1 => rw [getLsbD_byte_sh_ne b0 1 0 (by omega) i hi, getLsbD_byte_sh_eq b1 1 (by omega) i hi,
        getLsbD_byte_sh_ne b2 1 2 (by omega) i hi, getLsbD_byte_sh_ne b3 1 3 (by omega) i hi,
        getLsbD_byte_sh_ne b4 1 4 (by omega) i hi, getLsbD_byte_sh_ne b5 1 5 (by omega) i hi,
        getLsbD_byte_sh_ne b6 1 6 (by omega) i hi, getLsbD_byte_sh_ne b7 1 7 (by omega) i hi]; simp
      | 2 => rw [getLsbD_byte_sh_ne b0 2 0 (by omega) i hi, getLsbD_byte_sh_ne b1 2 1 (by omega) i hi,
        getLsbD_byte_sh_eq b2 2 (by omega) i hi, getLsbD_byte_sh_ne b3 2 3 (by omega) i hi,
        getLsbD_byte_sh_ne b4 2 4 (by omega) i hi, getLsbD_byte_sh_ne b5 2 5 (by omega) i hi,
        getLsbD_byte_sh_ne b6 2 6 (by omega) i hi, getLsbD_byte_sh_ne b7 2 7 (by omega) i hi]; simp
      | 3 => rw [getLsbD_byte_sh_ne b0 3 0 (by omega) i hi, getLsbD_byte_sh_ne b1 3 1 (by omega) i hi,
        getLsbD_byte_sh_ne b2 3 2 (by omega) i hi, getLsbD_byte_sh_eq b3 3 (by omega) i hi,
        getLsbD_byte_sh_ne b4 3 4 (by omega) i hi, getLsbD_byte_sh_ne b5 3 5 (by omega) i hi,
        getLsbD_byte_sh_ne b6 3 6 (by omega) i hi, getLsbD_byte_sh_ne b7 3 7 (by omega) i hi]; simp
      | 4 => rw [getLsbD_byte_sh_ne b0 4 0 (by omega) i hi, getLsbD_byte_sh_ne b1 4 1 (by omega) i hi,
        getLsbD_byte_sh_ne b2 4 2 (by omega) i hi, getLsbD_byte_sh_ne b3 4 3 (by omega) i hi,
        getLsbD_byte_sh_eq b4 4 (by omega) i hi, getLsbD_byte_sh_ne b5 4 5 (by omega) i hi,
        getLsbD_byte_sh_ne b6 4 6 (by omega) i hi, getLsbD_byte_sh_ne b7 4 7 (by omega) i hi]; simp
      | 5 => rw [getLsbD_byte_sh_ne b0 5 0 (by omega) i hi, getLsbD_byte_sh_ne b1 5 1 (by omega) i hi,
        getLsbD_byte_sh_ne b2 5 2 (by omega) i hi, getLsbD_byte_sh_ne b3 5 3 (by omega) i hi,
        getLsbD_byte_sh_ne b4 5 4 (by omega) i hi, getLsbD_byte_sh_eq b5 5 (by omega) i hi,
        getLsbD_byte_sh_ne b6 5 6 (by omega) i hi, getLsbD_byte_sh_ne b7 5 7 (by omega) i hi]; simp
      | 6 => rw [getLsbD_byte_sh_ne b0 6 0 (by omega) i hi, getLsbD_byte_sh_ne b1 6 1 (by omega) i hi,
        getLsbD_byte_sh_ne b2 6 2 (by omega) i hi, getLsbD_byte_sh_ne b3 6 3 (by omega) i hi,
        getLsbD_byte_sh_ne b4 6 4 (by omega) i hi, getLsbD_byte_sh_ne b5 6 5 (by omega) i hi,
        getLsbD_byte_sh_eq b6 6 (by omega) i hi, getLsbD_byte_sh_ne b7 6 7 (by omega) i hi]; simp
      | 7 => rw [getLsbD_byte_sh_ne b0 7 0 (by omega) i hi, getLsbD_byte_sh_ne b1 7 1 (by omega) i hi,
        getLsbD_byte_sh_ne b2 7 2 (by omega) i hi, getLsbD_byte_sh_ne b3 7 3 (by omega) i hi,
        getLsbD_byte_sh_ne b4 7 4 (by omega) i hi, getLsbD_byte_sh_ne b5 7 5 (by omega) i hi,
        getLsbD_byte_sh_ne b6 7 6 (by omega) i hi, getLsbD_byte_sh_eq b7 7 (by omega) i hi]; simp
    exact ⟨hbyte 0 (by omega), hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
      hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega)⟩

private theorem bytes8ToU64_trunc8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (bytes8ToU64 [b0, b1, b2, b3, b4, b5, b6, b7]).truncate 8 = b0 := by
  have h := leBytes64_bytes8ToU64 [b0, b1, b2, b3, b4, b5, b6, b7] rfl
  have h0 : BitVec.extractLsb' 0 8 (bytes8ToU64 [b0, b1, b2, b3, b4, b5, b6, b7]) = b0 := by
    have := congrArg List.head? h
    simpa [AsmCore.leBytes64] using this
  have hEq : (bytes8ToU64 [b0, b1, b2, b3, b4, b5, b6, b7]).truncate 8 =
      BitVec.extractLsb' 0 8 (bytes8ToU64 [b0, b1, b2, b3, b4, b5, b6, b7]) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi]
  rw [hEq, h0]

private theorem ptsTo24_eq_u64_triple (addr : BitVec 64) (xs : List (BitVec 8)) (h : xs.length = 24) :
    let w0 := bytes8ToU64 (xs.take 8)
    let w1 := bytes8ToU64 ((xs.drop 8).take 8)
    let w2 := bytes8ToU64 (xs.drop 16)
    X86.ptsTo addr .full xs =
      (X86.ptsToU64 addr .full w0 ∗ X86.ptsToU64 (addr + 8#64) .full w1 ∗
       X86.ptsToU64 (addr + 16#64) .full w2) := by
  intro w0 w1 w2
  have h1 : (xs.take 8).length = 8 := by simp [h]
  have h2 : ((xs.drop 8).take 8).length = 8 := by simp [h]
  have h3 : (xs.drop 16).length = 8 := by simp [h]
  have hxs : xs = xs.take 8 ++ ((xs.drop 8).take 8 ++ xs.drop 16) := by
    have ha := List.take_append_drop 8 (xs.drop 8)
    rw [List.drop_drop] at ha
    rw [ha, List.take_append_drop]
  have h16 : addr + 8#64 + 8#64 = addr + 16#64 := by bv_omega
  conv => lhs; rw [hxs]
  rw [X86.ptsTo_append (by simp [h1, h2, h3]), X86.ptsTo_append (by simp [h2, h3]), h1, h2, h16]
  unfold X86.ptsToU64
  rw [leBytes64_bytes8ToU64 _ h1, leBytes64_bytes8ToU64 _ h2, leBytes64_bytes8ToU64 _ h3]

/-- Materialize `LibcxxStringSsoAt strPtr bs` into 24 readable bytes (`full24`) together with
    both the 3-word `ptsToU64` view (for 64-bit loads) and the original SSO parts view. -/
theorem sso_materialize_24 {cfg : RunCfg} {pc strPtr : BitVec 64} {bs : List (BitVec 8)}
    {P : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hk : ∀ (slack : List (BitVec 8)) (w0 w1 w2 : BitVec 64),
      bs.length ≤ 22 →
      slack.length = 22 - bs.length →
      w0.truncate 8 = BitVec.ofNat 8 (bs.length * 2) →
      let full24 := [BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slack
      (X86.ptsTo strPtr .full full24 =
        (X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗
         X86.ptsToU64 (strPtr + 16#64) .full w2)) →
      (X86.ptsTo strPtr .full full24 =
        (X86.ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
         X86.ptsTo (strPtr + 1#64) .full bs ∗
         X86.ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
         X86.ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack)) →
      X86.Reaches cfg pc
        (X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗
         X86.ptsToU64 (strPtr + 16#64) .full w2 ∗ P) Q) :
    X86.Reaches cfg pc (LibcxxStringSsoAt strPtr bs ∗ P) Q := by
  unfold LibcxxStringSsoAt
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ⌜bs.length ≤ 22⌝ ∗ (X86.ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
        (X86.ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
         X86.ptsTo (strPtr + 1#64) .full bs ∗
         X86.ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗ P))) ?_
  refine X86.reaches_pure_elim fun hlen => ?_
  refine X86.Reaches.ptsToUninit_to_ptsTo _ _ fun slack hsl => ?_
  let full24 := [BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slack
  have hlen24 : full24.length = 24 := by
    simp only [full24, List.length_append, List.length_singleton]; omega
  let w0 := bytes8ToU64 (full24.take 8)
  let w1 := bytes8ToU64 ((full24.drop 8).take 8)
  let w2 := bytes8ToU64 (full24.drop 16)
  have hTrip : X86.ptsTo strPtr .full full24 =
      (X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗
       X86.ptsToU64 (strPtr + 16#64) .full w2) := ptsTo24_eq_u64_triple strPtr full24 hlen24
  have hParts : X86.ptsTo strPtr .full full24 =
      (X86.ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       X86.ptsTo (strPtr + 1#64) .full bs ∗
       X86.ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
       X86.ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) := by
    have ha1 : strPtr + 1#64 + BitVec.ofNat 64 bs.length = strPtr + BitVec.ofNat 64 (bs.length + 1) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 bs.length]
    have ha2 : strPtr + BitVec.ofNat 64 (bs.length + 1) + 1#64 = strPtr + BitVec.ofNat 64 (bs.length + 2) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hcat : full24 = [BitVec.ofNat 8 (bs.length * 2)] ++ (bs ++ ([0#8] ++ slack)) := by
      simp [full24, List.append_assoc]
    rw [hcat, X86.ptsTo_append (by simp [hsl]; omega), X86.ptsTo_append (by simp [hsl]; omega),
      X86.ptsTo_append (by simp [hsl]; omega)]
    simp only [List.length_singleton, X86.ptsToU8]
    rw [ha1, ha2]
  have hb0 : w0.truncate 8 = BitVec.ofNat 8 (bs.length * 2) := by
    have ht : (full24.take 8).length = 8 := by simp [hlen24]
    have hhd : full24.take 8 = BitVec.ofNat 8 (bs.length * 2) :: (bs ++ [0#8] ++ slack).take 7 := by
      simp [full24]
    cases htail : (bs ++ [0#8] ++ slack).take 7 with
    | nil => rw [hhd, htail] at ht; simp at ht
    | cons b1 r1 =>
      cases r1 with
      | nil => rw [hhd, htail] at ht; simp at ht
      | cons b2 r2 =>
        cases r2 with
        | nil => rw [hhd, htail] at ht; simp at ht
        | cons b3 r3 =>
          cases r3 with
          | nil => rw [hhd, htail] at ht; simp at ht
          | cons b4 r4 =>
            cases r4 with
            | nil => rw [hhd, htail] at ht; simp at ht
            | cons b5 r5 =>
              cases r5 with
              | nil => rw [hhd, htail] at ht; simp at ht
              | cons b6 r6 =>
                cases r6 with
                | nil => rw [hhd, htail] at ht; simp at ht
                | cons b7 r7 =>
                  cases r7 with
                  | nil =>
                    change (bytes8ToU64 (full24.take 8)).truncate 8 = _
                    rw [hhd, htail]; exact bytes8ToU64_trunc8 _ _ _ _ _ _ _ _
                  | cons _ _ => rw [hhd, htail] at ht; simp at ht
  refine X86.Reaches.mono_pre ?_ (hk slack w0 w1 w2 hlen hsl hb0 hTrip hParts)
  refine X86.Entails.trans (by rw [hParts]; sep_perm : _ ⊢ (X86.ptsTo strPtr .full full24 ∗ P)) ?_
  rw [hTrip]; sep_perm

/-! ## 3. `cmovcc r64, m64` & Compact `k_*` Wrappers -/

theorem step_cmovcc_reg64_mem64 {cfg : RunCfg} {pc disp v : BitVec 64} {bs : List (BitVec 8)}
    {cc : CondCode} {dst base : Reg64} {rb : X86Regs} {q : Dfrac}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.cmovcc cc .Q64 dst (.mem { base := some base, disp := disp }), bs.length)) :
    let rb' := if evalCond cc rb.rflags then rb.writeReg64 dst v else rb
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 (rb.readReg64 base + disp) q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb' ∗ X86.ptsToU64 (rb.readReg64 base + disp) q v) := by
  intro rb'
  refine X86.Reaches.conseq (by sep_perm)
    (fun _ => X86.Entails.trans (by sep_perm :
        _ ⊢ ⌜_⌝ ∗ (∃ₛ rbFinal, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
          X86.ptsToU64 (rb.readReg64 base + disp) q v)
      (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
        (X86.sepExists_elim fun _ => X86.pure_sepConj_elim_left fun hag => by
          rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl))))
    (X86.Reaches.step_mem_read (cfg := cfg) (pc := pc) (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := rb.readReg64 base + disp) (bs := bs)
      (inst := .cmovcc cc .Q64 dst (.mem { base := some base, disp := disp }))
      (rb := rb) (rb' := rb') (q := q) (memBs := AsmCore.leBytes64 v) (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hst hrip hrb hcan hmem => ?_)
  subst hrip; subst hrb
  have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
    simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
  have hcan8 : s.mem.canRead (s.readReg64 base + disp) 8 = true := hcan
  have hread : readOpSize s.mem .Q64 (s.readReg64 base + disp) = some v := by
    simp [readOpSize, OpSize.bytes, hcan8, read64_of_leBytes (addr := s.readReg64 base + disp) hmem]
  cases hc : evalCond cc s.rflags <;>
    simp [rb', hc, hst, execInstPure, execInstWithSvc, EvalResult.pure, readRmOperand,
      haddr, hread, CpuState.writeRegSize, CpuState.writeReg64, CpuState.setRip,
      X86Regs.ofState, X86Regs.writeReg64, show (OpSize.Q64 == OpSize.D32) = false from rfl]

theorem k_cmov_rm64 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {cc : CondCode} {dst baseR : Reg64} {disp vb v : BitVec 64}
    {q : Dfrac} {c : Bool} {rb : X86Regs} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.cmovcc cc .Q64 dst (.mem { base := some baseR, disp := disp }), bs.length))
    (hc : evalCond cc rb.rflags = c) (hb : rb.readReg64 baseR = vb)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗
        X86.regsOwn (if c then rb.writeReg64 dst v else rb) ∗
        X86.ptsToU64 (vb + disp) q v ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToU64 (vb + disp) q v ∗ F) Q := by
  have hst := step_cmovcc_reg64_mem64 (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := disp) (v := v) (bs := bs) (cc := cc) (dst := dst) (base := baseR) (rb := rb) (q := q)
    (hext _) hpos hle15 hdec
  dsimp only at hst; rw [hc, hb] at hst
  exact k_step_mem hreal hno hbs hoff hst hk

theorem k_cmp_ri32 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {dst : Reg64} {imm vd : BitVec 64} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .D32 (.reg dst) (.imm imm), bs.length))
    (hd : rb.readReg64 dst = vd)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗
        X86.regsOwn { rb with rflags := (computeSub .D32 ((vd.truncate 32).zeroExtend 64) (imm &&& opSizeMask .D32) false rb.rflags.df).2 } ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  have hst := step_cmp_reg32_imm (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (imm := imm) (bs := bs) (dst := dst) (rb := rb) (vd := vd) (hext _) hpos hle15 hdec hd
  exact k_step_reg hreal hno hbs hoff hst hk

theorem k_store_u32_uninit {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {baseR src : Reg64} {disp vb : BitVec 64} {vs : BitVec 32}
    {rb : X86Regs} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.mem { base := some baseR, disp := disp }) (.reg src), bs.length))
    (hb : rb.readReg64 baseR = vb) (hs : (rb.readReg64 src).truncate 32 = vs)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToU32 (vb + disp) .full vs ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToUninit (vb + disp) 4 ∗ F) Q := by
  have hst := step_mov_mem32_uninit_reg32 (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := disp) (bs := bs) (base := baseR) (src := src) (rb := rb) (hext _) hpos hle15 hdec
  dsimp only at hst; rw [hb, hs] at hst; exact k_step_mem hreal hno hbs hoff hst hk

theorem k_load_u32 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {dst baseR : Reg64} {disp vb : BitVec 64} {v : BitVec 32}
    {q : Dfrac} {rb : X86Regs} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.mem { base := some baseR, disp := disp }), bs.length))
    (hb : rb.readReg64 baseR = vb)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn (rb.writeReg64 dst (v.zeroExtend 64)) ∗
        X86.ptsToU32 (vb + disp) q v ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToU32 (vb + disp) q v ∗ F) Q := by
  have hst := step_mov_reg32_mem32 (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := disp) (v := v) (bs := bs) (dst := dst) (base := baseR) (rb := rb) (q := q)
    (hext _) hpos hle15 hdec
  dsimp only at hst; rw [hb] at hst; exact k_step_mem hreal hno hbs hoff hst hk

theorem k_mov_rr32 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {dst src : Reg64} {vs : BitVec 64} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.reg src), bs.length))
    (hs : rb.readReg64 src = vs)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗
        X86.regsOwn (rb.writeReg64 dst ((vs.truncate 32).zeroExtend 64)) ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  have hst := step_mov_reg32_reg32 (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (bs := bs) (dst := dst) (src := src) (rb := rb) (hext _) hpos hle15 hdec
  rw [hs] at hst; exact k_step_reg hreal hno hbs hoff hst hk

theorem k_shr_r32_1 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {dst : Reg64} {vd : BitVec 64} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.shift .shr .D32 (.reg dst) .one, bs.length))
    (hd : rb.readReg64 dst = vd)
    (hk : ∀ rb1 : X86Regs,
      rb1.regs = (rb.writeReg64 dst (((((vd.truncate 32).zeroExtend 64) >>> 1).truncate 32).zeroExtend 64)).regs →
      rb1.rflags.df = rb.rflags.df →
      X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
        (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb1 ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  have hc := codeAt_atom_noReloc_eq hreal hno hoff hbs
  have hst := step_shr_reg32_1 (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (bs := bs) (dst := dst) (rb := rb) (vd := vd) (hext _) hpos hle15 hdec hd
  refine step_bind hc hst (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_step_agree_elim fun rb1 hag1 => ?_
  have ⟨hregs1, _, _, hdf1, _, _, _, _⟩ := agreeExcept_af_all hag1
  exact X86.Reaches.mono_pre
    (X86.Entails.trans (by sep_perm : _ ⊢ (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.codeAt (pl.atomAddr atom.id) slice) ∗ _)
      (X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_elim_left _ _)) (by sep_perm)))
    (hk rb1 hregs1 hdf1)

theorem k_add_ri32 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {dst : Reg64} {imm vd : BitVec 64} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .add .D32 (.reg dst) (.imm imm), bs.length))
    (hd : rb.readReg64 dst = vd)
    (hk : let addRes := computeAdd .D32 ((vd.truncate 32).zeroExtend 64) (imm &&& opSizeMask .D32) false rb.rflags.df
      X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
        (X86.codeAt (pl.atomAddr atom.id) slice ∗
          X86.regsOwn { rb.writeReg64 dst ((addRes.1.truncate 32).zeroExtend 64) with rflags := addRes.2 } ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  have hst := step_add_reg32_imm (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (imm := imm) (bs := bs) (dst := dst) (rb := rb) (vd := vd) (hext _) hpos hle15 hdec hd
  exact k_step_reg hreal hno hbs hoff hst hk

theorem k_and_ri32 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {dst : Reg64} {imm vd : BitVec 64} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .and .D32 (.reg dst) (.imm imm), bs.length))
    (hd : rb.readReg64 dst = vd)
    (hk : ∀ rb1 : X86Regs,
      rb1.regs = (rb.writeReg64 dst (((((vd.truncate 32).zeroExtend 64) &&& (imm &&& opSizeMask .D32)).truncate 32).zeroExtend 64)).regs →
      rb1.rflags.df = rb.rflags.df →
      X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
        (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb1 ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  have hc := codeAt_atom_noReloc_eq hreal hno hoff hbs
  have hst := step_and_reg32_imm (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (imm := imm) (bs := bs) (dst := dst) (rb := rb) (vd := vd) (hext _) hpos hle15 hdec hd
  refine step_bind hc hst (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_step_agree_elim fun rb1 hag1 => ?_
  have ⟨hregs1, _, _, hdf1, _, _, _, _⟩ := agreeExcept_af_all hag1
  exact X86.Reaches.mono_pre
    (X86.Entails.trans (by sep_perm : _ ⊢ (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.codeAt (pl.atomAddr atom.id) slice) ∗ _)
      (X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_elim_left _ _)) (by sep_perm)))
    (hk rb1 hregs1 (by simpa [computeLogicFlags] using hdf1))

theorem k_movzx_r32_r8 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {dst : Reg64} {src8 : Reg8} {vs : BitVec 8} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movzx .D32 .B8 dst (.reg8 src8), bs.length))
    (hs : rb.readReg8 src8 = vs)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn (rb.writeReg64 dst (vs.zeroExtend 64)) ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  have hst := step_movzx_reg32_reg8 (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (bs := bs) (dst := dst) (src8 := src8) (rb := rb) (hext _) hpos hle15 hdec
  rw [hs] at hst; exact k_step_reg hreal hno hbs hoff hst hk

private theorem zf_logic8_eq (b : BitVec 8) (imm : BitVec 64) :
    (((b.zeroExtend 64 &&& (imm &&& 0xff#64)) &&& 0xff#64) == 0#64) =
      (b &&& imm.truncate 8 == 0#8) := by
  have hm : (b.zeroExtend 64 &&& (imm &&& 0xff#64)) &&& 0xff#64 = (b &&& imm.truncate 8).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h8 : i < 8
    · have hff : (0xff#64).getLsbD i = true := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
        h8, hi, decide_true, Bool.true_and, hff, Bool.and_true]
    · have hff : (0xff#64).getLsbD i = false := by
        rw [BitVec.getLsbD, show (0xff#64).toNat = 255 from rfl, Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl
      simp [BitVec.zeroExtend, h8, hff]
  rw [hm]
  by_cases h : b &&& imm.truncate 8 = 0#8
  · rw [h]; rfl
  · have hne : (b &&& imm.truncate 8).zeroExtend 64 ≠ 0#64 := by
      intro heq; apply h; apply BitVec.eq_of_toNat_eq
      have h1 := congrArg BitVec.toNat heq
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
      have hlt := (b &&& imm.truncate 8).isLt
      rw [Nat.mod_eq_of_lt (by omega)] at h1; exact h1
    rw [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr h]

theorem k_test_r8_imm {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {r : Reg8} {imm : BitVec 64} {vr : BitVec 8} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .B8 (.reg8 r) (.imm imm), bs.length))
    (hr : rb.readReg8 r = vr)
    (hk : ∀ rb1 : X86Regs,
      rb1.regs = rb.regs →
      evalCond .e rb1.rflags = (vr &&& imm.truncate 8 == 0#8) →
      evalCond .ne rb1.rflags = (vr &&& imm.truncate 8 != 0#8) →
      rb1.rflags.df = rb.rflags.df →
      X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
        (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb1 ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  have hc := codeAt_atom_noReloc_eq hreal hno hoff hbs
  have hst := step_test_reg8_imm (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (imm := imm) (bs := bs) (a := r) (rb := rb) (va := vr) (hext _) hpos hle15 hdec hr
  refine step_bind hc hst (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_step_agree_elim fun rb1 hag1 => ?_
  have ⟨hregs1, _, _, hdf1, hzf1, _, _, _⟩ := agreeExcept_af_all hag1
  have hzfEq : rb1.rflags.zf = (vr &&& imm.truncate 8 == 0#8) := by
    rw [hzf1]; simp only [computeLogicFlags, opSizeMask]; exact zf_logic8_eq vr imm
  exact X86.Reaches.mono_pre
    (X86.Entails.trans (by sep_perm : _ ⊢ (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.codeAt (pl.atomAddr atom.id) slice) ∗ _)
      (X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_elim_left _ _)) (by sep_perm)))
    (hk rb1 hregs1 (by simp [evalCond, hzfEq]) (by simp [evalCond, hzfEq, bne])
      (by simpa [computeLogicFlags] using hdf1))

theorem k_test_m8_imm {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {baseR : Reg64} {disp imm vb : BitVec 64} {b : BitVec 8}
    {q : Dfrac} {rb : X86Regs} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .B8 (.mem { base := some baseR, disp := disp }) (.imm imm), bs.length))
    (hb : rb.readReg64 baseR = vb)
    (hk : ∀ rb1 : X86Regs,
      rb1.regs = rb.regs →
      evalCond .e rb1.rflags = (b &&& imm.truncate 8 == 0#8) →
      evalCond .ne rb1.rflags = (b &&& imm.truncate 8 != 0#8) →
      rb1.rflags.df = rb.rflags.df →
      X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
        (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb1 ∗
          X86.ptsToU8 (vb + disp) q b ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToU8 (vb + disp) q b ∗ F) Q := by
  have hc := codeAt_atom_noReloc_eq hreal hno hoff hbs
  have hst := step_test_mem8_imm (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := disp) (imm := imm) (bs := bs) (base := baseR) (rb := rb) (q := q) (b := b)
    (hext _) hpos hle15 hdec
  dsimp only at hst; rw [hb] at hst
  refine step_bind hc hst (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_step_agree_mem_elim fun rb1 hag1 => ?_
  have ⟨hregs1, _, _, hdf1, hzf1, _, _, _⟩ := agreeExcept_af_all hag1
  have hzfEq : rb1.rflags.zf = (b &&& imm.truncate 8 == 0#8) := by
    rw [hzf1]; simp only [computeLogicFlags, opSizeMask]; exact zf_logic8_eq b imm
  exact X86.Reaches.mono_pre
    (X86.Entails.trans (by sep_perm : _ ⊢ (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.codeAt (pl.atomAddr atom.id) slice) ∗ _)
      (X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_elim_left _ _)) (by sep_perm)))
    (hk rb1 hregs1 (by simp [evalCond, hzfEq]) (by simp [evalCond, hzfEq, bne])
      (by simpa [computeLogicFlags] using hdf1))

theorem k_sub_rr {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {dst src : Reg64} {vd vs : BitVec 64} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .sub .Q64 (.reg dst) (.reg src), bs.length))
    (hd : rb.readReg64 dst = vd) (hs : rb.readReg64 src = vs)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗
        X86.regsOwn { rb.writeReg64 dst (vd - vs) with
          rflags := (computeSub .Q64 vd vs false rb.rflags.df).2 } ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  have hst := step_sub_reg64_reg64 (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (bs := bs) (dst := dst) (src := src) (rb := rb) (hext _) hpos hle15 hdec
  dsimp only at hst; rw [hd, hs, sub64_compute_val] at hst
  exact k_step_reg hreal hno hbs hoff hst hk

theorem k_add_rr {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {dst src : Reg64} {vd vs : BitVec 64} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .add .Q64 (.reg dst) (.reg src), bs.length))
    (hd : rb.readReg64 dst = vd) (hs : rb.readReg64 src = vs)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗
        X86.regsOwn { rb.writeReg64 dst (vd + vs) with
          rflags := (computeAdd .Q64 vd vs false rb.rflags.df).2 } ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  have hst := step_add_reg64_reg64 (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (bs := bs) (dst := dst) (src := src) (rb := rb) (vd := vd) (vs := vs) (hext _) hpos hle15 hdec hd hs
  exact k_step_reg hreal hno hbs hoff hst hk

theorem k_store_u8_sib1_r8 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {baseR idxR : Reg64} {src8 : Reg8} {disp vb vi : BitVec 64}
    {vs oldB : BitVec 8} {rb : X86Regs} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.mem { base := some baseR, index := some (idxR, .s1), disp := disp }) (.reg8 src8), bs.length))
    (hb : rb.readReg64 baseR = vb) (hi : rb.readReg64 idxR = vi) (hs : rb.readReg8 src8 = vs)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToU8 (vb + vi + disp) .full vs ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToU8 (vb + vi + disp) .full oldB ∗ F) Q := by
  have hst := step_mov_mem8_sib1_r8 (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := disp) (bs := bs) (base := baseR) (idx := idxR) (src8 := src8) (rb := rb) (old := oldB)
    (hext _) hpos hle15 hdec
  dsimp only at hst; rw [hb, hi, hs] at hst; exact k_step_mem hreal hno hbs hoff hst hk

theorem k_store_u8_sib1_uninit_imm {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {baseR idxR : Reg64} {disp imm vb vi : BitVec 64}
    {rb : X86Regs} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.mem { base := some baseR, index := some (idxR, .s1), disp := disp }) (.imm imm), bs.length))
    (hb : rb.readReg64 baseR = vb) (hi : rb.readReg64 idxR = vi)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToU8 (vb + vi + disp) .full (imm.truncate 8) ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToUninit (vb + vi + disp) 1 ∗ F) Q := by
  have hst := step_mov_mem8_sib1_uninit_imm (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := disp) (imm := imm) (bs := bs) (baseR := baseR) (idxR := idxR) (rb := rb)
    (hext _) hpos hle15 hdec
  dsimp only at hst; rw [hb, hi] at hst; exact k_step_mem hreal hno hbs hoff hst hk

theorem k_push_r64 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {src : Reg64} {sp vs : BitVec 64}
    {rb : X86Regs} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.push .Q64 (.reg src), bs.length))
    (hsp : rb.readReg64 .rsp = sp) (hs : rb.readReg64 src = vs)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn (rb.writeReg64 .rsp (sp - 8#64)) ∗
        X86.ptsToU64 (sp - 8#64) .full vs ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToUninit (sp - 8#64) 8 ∗ F) Q := by
  have hst := step_push_reg64 (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (bs := bs) (src := src) (rb := rb) (hext _) hpos hle15 hdec
  dsimp only at hst; rw [hsp, hs] at hst; exact k_step_mem hreal hno hbs hoff hst hk

/-! ## 4. Generalized `k_align_alloc_r` & Shared 12-Instruction `k_grow_cap` -/

/-- Generalized 5-instruction `alignAllocSize` block (`andq $-8, %src; addq $8, %src;
    cmpq $0x18, %src; movl $0x1a, %dst; cmovneq %src, %dst`). -/
theorem k_align_alloc_r {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {src dst : Reg64} {bsAnd bsAdd bsCmp bsMov bsCmov : List (BitVec 8)} {len : Nat}
    {rb : X86Regs} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hdstNe : dst ≠ src) (hlen : len ≤ 2 ^ 64 - 9)
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off
      (bsAnd.length + bsAdd.length + bsCmp.length + bsMov.length + bsCmov.length) = true)
    (hoff : off + (bsAnd.length + bsAdd.length + bsCmp.length + bsMov.length + bsCmov.length) ≤ atom.bytes.length)
    (hAnd : (atom.bytes.drop off).take bsAnd.length = bsAnd)
    (hAdd : (atom.bytes.drop (off + bsAnd.length)).take bsAdd.length = bsAdd)
    (hCmp : (atom.bytes.drop (off + bsAnd.length + bsAdd.length)).take bsCmp.length = bsCmp)
    (hMov : (atom.bytes.drop (off + bsAnd.length + bsAdd.length + bsCmp.length)).take bsMov.length = bsMov)
    (hCmov : (atom.bytes.drop (off + bsAnd.length + bsAdd.length + bsCmp.length + bsMov.length)).take bsCmov.length = bsCmov)
    (hAndPos : 1 ≤ bsAnd.length) (hAndLe : bsAnd.length ≤ 15)
    (hDecAnd : X86.decode bsAnd = some (.alu .and .Q64 (.reg src) (.imm 0xfffffffffffffff8#64), bsAnd.length))
    (hAddPos : 1 ≤ bsAdd.length) (hAddLe : bsAdd.length ≤ 15)
    (hDecAdd : X86.decode bsAdd = some (.alu .add .Q64 (.reg src) (.imm 8#64), bsAdd.length))
    (hCmpPos : 1 ≤ bsCmp.length) (hCmpLe : bsCmp.length ≤ 15)
    (hDecCmp : X86.decode bsCmp = some (.alu .cmp .Q64 (.reg src) (.imm 24#64), bsCmp.length))
    (hMovPos : 1 ≤ bsMov.length) (hMovLe : bsMov.length ≤ 15)
    (hDecMov : X86.decode bsMov = some (.mov .D32 (.reg dst) (.imm 26#64), bsMov.length))
    (hCmovPos : 1 ≤ bsCmov.length) (hCmovLe : bsCmov.length ≤ 15)
    (hDecCmov : X86.decode bsCmov = some (.cmovcc .ne .Q64 dst (.reg src), bsCmov.length))
    (hsrc : rb.readReg64 src = BitVec.ofNat 64 len)
    (hk : ∀ rb1 : X86Regs,
      rb1.readReg64 dst = BitVec.ofNat 64 (alignAllocSize len) →
      (∀ r, r ≠ src → r ≠ dst → rb1.readReg64 r = rb.readReg64 r) →
      rb1.rflags.df = rb.rflags.df →
      X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64
          (off + bsAnd.length + bsAdd.length + bsCmp.length + bsMov.length + bsCmov.length))
        (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb1 ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  refine k_and_ri64 (off := off) (bs := bsAnd) (dst := src) (imm := 0xfffffffffffffff8#64)
    hext hreal (sliceHasNoReloc_sub hno (by omega) (by omega)) (by omega) hAnd hAndPos hAndLe hDecAnd
    hsrc fun rb1 hregs1 hdf1 => ?_
  let m := BitVec.ofNat 64 len &&& 0xfffffffffffffff8#64
  refine k_add_ri64 (off := off + bsAnd.length) (bs := bsAdd) (r := src) (imm := 8#64) (vr := m)
    hext hreal (sliceHasNoReloc_sub hno (by omega) (by omega)) (by omega) hAdd hAddPos hAddLe hDecAdd
    (by rw [X86Regs.readReg64, hregs1]; exact readReg64_writeReg64_eq _ _ _) ?_
  let a := m + 8#64
  refine k_cmp_ri64 (off := off + bsAnd.length + bsAdd.length) (bs := bsCmp) (r := src) (imm := 24#64) (vr := a)
    hext hreal (sliceHasNoReloc_sub hno (by omega) (by omega)) (by omega) hCmp hCmpPos hCmpLe hDecCmp
    (by rw [readReg64_mk_flags, readReg64_writeReg64_eq]) ?_
  refine k_mov_ri32 (off := off + bsAnd.length + bsAdd.length + bsCmp.length) (bs := bsMov) (dst := dst) (imm := 26#64)
    hext hreal (sliceHasNoReloc_sub hno (by omega) (by omega)) (by omega) hMov hMovPos hMovLe hDecMov ?_
  refine k_cmov_rr (off := off + bsAnd.length + bsAdd.length + bsCmp.length + bsMov.length) (bs := bsCmov)
    (cc := .ne) (dst := dst) (src := src)
    hext hreal (sliceHasNoReloc_sub hno (by omega) (by omega)) (by omega) hCmov hCmovPos hCmovLe hDecCmov rfl rfl ?_
  let rb2 : X86Regs := { rb1.writeReg64 src a with rflags := (computeAdd .Q64 m 8#64 false rb1.rflags.df).2 }
  let rb3 : X86Regs := { rb2 with rflags := (computeSub .Q64 a 24#64 false rb2.rflags.df).2 }
  let rb4 : X86Regs := rb3.writeReg32 dst (BitVec.truncate 32 26#64)
  have hAlloc : (if evalCond .ne rb4.rflags then a else 26#64) = BitVec.ofNat 64 (alignAllocSize len) := by
    change (if evalCond .ne (computeSub .Q64 a 24#64 false rb2.rflags.df).2 then a else 26#64) = _
    rw [evalCond_ne_sub64]
    have hlt : (BitVec.ofNat 64 len).toNat ≤ 2 ^ 64 - 9 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have h := alignAllocSize_x86 hlt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
    dsimp only at h
    cases hEq : (a == 24#64) <;> simp [bne, a, m, hEq] at h ⊢ <;> exact h
  have hSrc : rb4.readReg64 src = a := by
    change (rb3.writeReg64 dst (BitVec.zeroExtend 64 (BitVec.truncate 32 26#64))).readReg64 src = a
    rw [readReg64_writeReg64_ne _ hdstNe]; exact readReg64_writeReg64_eq rb1 src a
  have hDst : rb4.readReg64 dst = 26#64 := by
    change (rb3.writeReg64 dst (BitVec.zeroExtend 64 (BitVec.truncate 32 26#64))).readReg64 dst = 26#64
    rw [readReg64_writeReg64_eq]; rfl
  refine hk _ ?_ ?_ ?_
  · change (if evalCond .ne rb4.rflags then rb4.writeReg64 dst (rb4.readReg64 src) else rb4).readReg64 dst = _
    by_cases hc : evalCond .ne rb4.rflags = true
    · simp only [hc, ↓reduceIte, readReg64_writeReg64_eq, hSrc]; simpa [hc] using hAlloc
    · have hcf : evalCond .ne rb4.rflags = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, hDst]; simpa [hcf] using hAlloc
  · intro r hrS hrD
    have hr3 : rb3.readReg64 r = rb.readReg64 r := by
      change (rb1.writeReg64 src a).readReg64 r = rb.readReg64 r
      rw [readReg64_writeReg64_ne _ hrS.symm, X86Regs.readReg64, hregs1]
      exact readReg64_writeReg64_ne _ hrS.symm _
    have hr4 : rb4.readReg64 r = rb.readReg64 r := by
      change (rb3.writeReg64 dst (BitVec.zeroExtend 64 (BitVec.truncate 32 26#64))).readReg64 r = rb.readReg64 r
      rw [readReg64_writeReg64_ne _ hrD.symm, hr3]
    change (if evalCond .ne rb4.rflags then rb4.writeReg64 dst (rb4.readReg64 src) else rb4).readReg64 r = _
    split
    · rw [readReg64_writeReg64_ne _ hrD.symm, hr4]
    · exact hr4
  · split <;> simp [X86Regs.writeReg64, X86Regs.writeReg32, computeSub_df, computeAdd_df, hdf1]

/-- Shared 12-instruction `recommend(max(req, 2 * curCap))` capacity-growth block emitted by
    Clang in `push_back`, `__grow_by_and_replace`, `append(n, c)`, and `__assign_external`. -/
theorem k_grow_cap {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {curR tmpR reqR limR dstR : Reg64}
    {b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : List (BitVec 8)}
    {curCap req : Nat} {rb : X86Regs} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hneCT : curR ≠ tmpR) (hneTR : tmpR ≠ reqR) (hneCL : curR ≠ limR) (hneTL : tmpR ≠ limR)
    (hneDC : dstR ≠ curR)
    (hcur : curCap ≤ 0x7ffffffffffffff3) (hreq : req ≤ 2 ^ 64 - 9)
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off
      (b0.length + b1.length + b2.length + b3.length + b4.length + b5.length +
       b6.length + b7.length + b8.length + b9.length + b10.length + b11.length) = true)
    (hoff : off + (b0.length + b1.length + b2.length + b3.length + b4.length + b5.length +
      b6.length + b7.length + b8.length + b9.length + b10.length + b11.length) ≤ atom.bytes.length)
    (hB0 : (atom.bytes.drop off).take b0.length = b0)
    (hB1 : (atom.bytes.drop (off + b0.length)).take b1.length = b1)
    (hB2 : (atom.bytes.drop (off + b0.length + b1.length)).take b2.length = b2)
    (hB3 : (atom.bytes.drop (off + b0.length + b1.length + b2.length)).take b3.length = b3)
    (hB4 : (atom.bytes.drop (off + b0.length + b1.length + b2.length + b3.length)).take b4.length = b4)
    (hB5 : (atom.bytes.drop (off + b0.length + b1.length + b2.length + b3.length + b4.length)).take b5.length = b5)
    (hB6 : (atom.bytes.drop (off + b0.length + b1.length + b2.length + b3.length + b4.length + b5.length)).take b6.length = b6)
    (hB7 : (atom.bytes.drop (off + b0.length + b1.length + b2.length + b3.length + b4.length + b5.length + b6.length)).take b7.length = b7)
    (hB8 : (atom.bytes.drop (off + b0.length + b1.length + b2.length + b3.length + b4.length + b5.length + b6.length + b7.length)).take b8.length = b8)
    (hB9 : (atom.bytes.drop (off + b0.length + b1.length + b2.length + b3.length + b4.length + b5.length + b6.length + b7.length + b8.length)).take b9.length = b9)
    (hB10 : (atom.bytes.drop (off + b0.length + b1.length + b2.length + b3.length + b4.length + b5.length + b6.length + b7.length + b8.length + b9.length)).take b10.length = b10)
    (hB11 : (atom.bytes.drop (off + b0.length + b1.length + b2.length + b3.length + b4.length + b5.length + b6.length + b7.length + b8.length + b9.length + b10.length)).take b11.length = b11)
    (hP0 : 1 ≤ b0.length) (hL0 : b0.length ≤ 15)
    (hD0 : X86.decode b0 = some (.lea .Q64 tmpR { base := some curR, index := some (curR, .s1), disp := 0#64 }, b0.length))
    (hP1 : 1 ≤ b1.length) (hL1 : b1.length ≤ 15)
    (hD1 : X86.decode b1 = some (.alu .cmp .Q64 (.reg reqR) (.reg tmpR), b1.length))
    (hP2 : 1 ≤ b2.length) (hL2 : b2.length ≤ 15)
    (hD2 : X86.decode b2 = some (.cmovcc .a .Q64 tmpR (.reg reqR), b2.length))
    (hP3 : 1 ≤ b3.length) (hL3 : b3.length ≤ 15)
    (hD3 : X86.decode b3 = some (.alu .and .Q64 (.reg tmpR) (.imm 0xfffffffffffffff8#64), b3.length))
    (hP4 : 1 ≤ b4.length) (hL4 : b4.length ≤ 15)
    (hD4 : X86.decode b4 = some (.alu .add .Q64 (.reg tmpR) (.imm 8#64), b4.length))
    (hP5 : 1 ≤ b5.length) (hL5 : b5.length ≤ 15)
    (hD5 : X86.decode b5 = some (.movabs limR 0x7ffffffffffffff3#64, b5.length))
    (hP6 : 1 ≤ b6.length) (hL6 : b6.length ≤ 15)
    (hD6 : X86.decode b6 = some (.alu .cmp .Q64 (.reg curR) (.reg limR), b6.length))
    (hP7 : 1 ≤ b7.length) (hL7 : b7.length ≤ 15)
    (hD7 : X86.decode b7 = some (.mov .Q64 (.reg curR) (.imm 0xfffffffffffffff8#64), b7.length))
    (hP8 : 1 ≤ b8.length) (hL8 : b8.length ≤ 15)
    (hD8 : X86.decode b8 = some (.cmovcc .be .Q64 curR (.reg tmpR), b8.length))
    (hP9 : 1 ≤ b9.length) (hL9 : b9.length ≤ 15)
    (hD9 : X86.decode b9 = some (.alu .cmp .Q64 (.reg curR) (.imm 24#64), b9.length))
    (hP10 : 1 ≤ b10.length) (hL10 : b10.length ≤ 15)
    (hD10 : X86.decode b10 = some (.mov .D32 (.reg dstR) (.imm 26#64), b10.length))
    (hP11 : 1 ≤ b11.length) (hL11 : b11.length ≤ 15)
    (hD11 : X86.decode b11 = some (.cmovcc .ne .Q64 dstR (.reg curR), b11.length))
    (hCurR : rb.readReg64 curR = BitVec.ofNat 64 curCap)
    (hReqR : rb.readReg64 reqR = BitVec.ofNat 64 req)
    (hk : ∀ rbOut : X86Regs,
      rbOut.readReg64 dstR = BitVec.ofNat 64 (alignAllocSize (max req (2 * curCap))) →
      (∀ r, r ≠ curR → r ≠ tmpR → r ≠ limR → r ≠ dstR → rbOut.readReg64 r = rb.readReg64 r) →
      rbOut.rflags.df = rb.rflags.df →
      X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64
          (off + b0.length + b1.length + b2.length + b3.length + b4.length + b5.length +
           b6.length + b7.length + b8.length + b9.length + b10.length + b11.length))
        (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rbOut ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  let vCur := BitVec.ofNat 64 curCap
  let vReq := BitVec.ofNat 64 req
  let dbl := vCur + vCur
  have hDbl : vCur + vCur + 0#64 = dbl := by simp [dbl]
  refine k_lea_r64_sib1 (off := off) (bs := b0) (dst := tmpR) (baseR := curR) (idxR := curR) (disp := 0#64)
    (vb := vCur) (vi := vCur) hext hreal (sliceHasNoReloc_sub hno (by omega) (by omega)) (by omega)
    hB0 hP0 hL0 hD0 hCurR hCurR ?_
  rw [hDbl]
  let rb1 := rb.writeReg64 tmpR dbl
  refine k_cmp_rr (off := off + b0.length) (bs := b1) (a := reqR) (b := tmpR) (va := vReq) (vb := dbl)
    hext hreal (sliceHasNoReloc_sub hno (by omega) (by omega)) (by omega) hB1 hP1 hL1 hD1
    (by rw [readReg64_writeReg64_ne _ hneTR, hReqR])
    (readReg64_writeReg64_eq _ _ _) ?_
  let rb2 : X86Regs := { rb1 with rflags := (computeSub .Q64 vReq dbl false rb1.rflags.df).2 }
  let cA := evalCond .a rb2.rflags
  refine k_cmov_rr (off := off + b0.length + b1.length) (bs := b2) (cc := .a) (dst := tmpR) (src := reqR)
    (vs := vReq) (c := cA) hext hreal (sliceHasNoReloc_sub hno (by omega) (by omega)) (by omega)
    hB2 hP2 hL2 hD2 rfl (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ hneTR, hReqR]) ?_
  let rb3 := if cA then rb2.writeReg64 tmpR vReq else rb2
  let mx := if vReq > dbl then vReq else dbl
  have hcAEq : cA = decide (vReq > dbl) := by
    dsimp only [cA, rb2]; exact evalCond_a_sub64 vReq dbl _
  have hTmp3 : rb3.readReg64 tmpR = mx := by
    dsimp only [rb3, mx]; rw [hcAEq]
    by_cases h : vReq > dbl
    · simp only [h, decide_true, ↓reduceIte, readReg64_writeReg64_eq]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; dsimp only [rb2, rb1]
      rw [readReg64_mk_flags, readReg64_writeReg64_eq]
  have hReg3 : ∀ r, r ≠ tmpR → rb3.readReg64 r = rb.readReg64 r := fun r hr => by
    dsimp only [rb3]; split
    · rw [readReg64_writeReg64_ne _ hr.symm]; dsimp only [rb2, rb1]
      rw [readReg64_mk_flags, readReg64_writeReg64_ne _ hr.symm]
    · dsimp only [rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ hr.symm]
  have hdf3 : rb3.rflags.df = rb.rflags.df := by
    dsimp only [rb3]; split <;> simp [rb2, rb1, computeSub_df, rflags_writeReg64]
  refine k_and_ri64 (off := off + b0.length + b1.length + b2.length) (bs := b3) (dst := tmpR)
    (imm := 0xfffffffffffffff8#64) (vd := mx) hext hreal
    (sliceHasNoReloc_sub hno (by omega) (by omega)) (by omega) hB3 hP3 hL3 hD3 hTmp3
    fun rb4 hregs4 hdf4 => ?_
  let m := mx &&& 0xfffffffffffffff8#64
  refine k_add_ri64 (off := off + b0.length + b1.length + b2.length + b3.length) (bs := b4) (r := tmpR)
    (imm := 8#64) (vr := m) hext hreal (sliceHasNoReloc_sub hno (by omega) (by omega)) (by omega)
    hB4 hP4 hL4 hD4 (by rw [X86Regs.readReg64, hregs4]; exact readReg64_writeReg64_eq _ _ _) ?_
  let a := m + 8#64
  let rb5 : X86Regs := { rb4.writeReg64 tmpR a with rflags := (computeAdd .Q64 m 8#64 false rb4.rflags.df).2 }
  refine k_movabs_ri64 (off := off + b0.length + b1.length + b2.length + b3.length + b4.length)
    (bs := b5) (dst := limR) (imm := 0x7ffffffffffffff3#64) hext hreal
    (sliceHasNoReloc_sub hno (by omega) (by omega)) (by omega) hB5 hP5 hL5 hD5 ?_
  let rb6 := rb5.writeReg64 limR 0x7ffffffffffffff3#64
  have hCur6 : rb6.readReg64 curR = vCur := by
    dsimp only [rb6, rb5]; rw [readReg64_writeReg64_ne _ hneCL.symm, readReg64_mk_flags,
      readReg64_writeReg64_ne _ hneCT.symm, readReg64_of_regs_eq hregs4,
      readReg64_writeReg64_ne _ hneCT.symm, hReg3 _ hneCT, hCurR]
  have hLim6 : rb6.readReg64 limR = 0x7ffffffffffffff3#64 := readReg64_writeReg64_eq _ _ _
  refine k_cmp_rr (off := off + b0.length + b1.length + b2.length + b3.length + b4.length + b5.length)
    (bs := b6) (a := curR) (b := limR) (va := vCur) (vb := 0x7ffffffffffffff3#64) hext hreal
    (sliceHasNoReloc_sub hno (by omega) (by omega)) (by omega) hB6 hP6 hL6 hD6 hCur6 hLim6 ?_
  let rb7 : X86Regs := { rb6 with rflags := (computeSub .Q64 vCur 0x7ffffffffffffff3#64 false rb6.rflags.df).2 }
  refine k_mov_ri64 (off := off + b0.length + b1.length + b2.length + b3.length + b4.length + b5.length + b6.length)
    (bs := b7) (dst := curR) (imm := 0xfffffffffffffff8#64) hext hreal
    (sliceHasNoReloc_sub hno (by omega) (by omega)) (by omega) hB7 hP7 hL7 hD7 ?_
  let rb8 := rb7.writeReg64 curR 0xfffffffffffffff8#64
  have hBe : evalCond .be rb8.rflags = true := by
    dsimp only [rb8, rb7]; rw [rflags_writeReg64, evalCond_be_sub64]
    have hle : vCur ≤ 0x7ffffffffffffff3#64 := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hcur
    exact decide_eq_true hle
  have hTmp8 : rb8.readReg64 tmpR = a := by
    dsimp only [rb8, rb7, rb6, rb5]
    rw [readReg64_writeReg64_ne _ hneCT, readReg64_mk_flags, readReg64_writeReg64_ne _ hneTL.symm,
      readReg64_mk_flags, readReg64_writeReg64_eq]
  refine k_cmov_rr (off := off + b0.length + b1.length + b2.length + b3.length + b4.length + b5.length + b6.length + b7.length)
    (bs := b8) (cc := .be) (dst := curR) (src := tmpR) (vs := a) (c := true) hext hreal
    (sliceHasNoReloc_sub hno (by omega) (by omega)) (by omega) hB8 hP8 hL8 hD8 hBe hTmp8 ?_
  dsimp only [↓reduceIte]
  let rb9 := rb8.writeReg64 curR a
  refine k_cmp_ri64 (off := off + b0.length + b1.length + b2.length + b3.length + b4.length + b5.length + b6.length + b7.length + b8.length)
    (bs := b9) (r := curR) (imm := 24#64) (vr := a) hext hreal
    (sliceHasNoReloc_sub hno (by omega) (by omega)) (by omega) hB9 hP9 hL9 hD9
    (readReg64_writeReg64_eq _ _ _) ?_
  let rb10 : X86Regs := { rb9 with rflags := (computeSub .Q64 a 24#64 false rb9.rflags.df).2 }
  refine k_mov_ri32 (off := off + b0.length + b1.length + b2.length + b3.length + b4.length + b5.length + b6.length + b7.length + b8.length + b9.length)
    (bs := b10) (dst := dstR) (imm := 26#64) hext hreal
    (sliceHasNoReloc_sub hno (by omega) (by omega)) (by omega) hB10 hP10 hL10 hD10 ?_
  let rb11 := rb10.writeReg32 dstR (BitVec.truncate 32 26#64)
  have hCur11 : rb11.readReg64 curR = a := by
    change (rb10.writeReg64 dstR (BitVec.zeroExtend 64 (BitVec.truncate 32 26#64))).readReg64 curR = a
    rw [readReg64_writeReg64_ne _ hneDC]; dsimp only [rb10, rb9]; rw [readReg64_mk_flags, readReg64_writeReg64_eq]
  have hDst11 : rb11.readReg64 dstR = 26#64 := by
    change (rb10.writeReg64 dstR (BitVec.zeroExtend 64 (BitVec.truncate 32 26#64))).readReg64 dstR = 26#64
    rw [readReg64_writeReg64_eq]; rfl
  refine k_cmov_rr (off := off + b0.length + b1.length + b2.length + b3.length + b4.length + b5.length + b6.length + b7.length + b8.length + b9.length + b10.length)
    (bs := b11) (cc := .ne) (dst := dstR) (src := curR) (vs := a) (c := evalCond .ne rb11.rflags) hext hreal
    (sliceHasNoReloc_sub hno (by omega) (by omega)) (by omega) hB11 hP11 hL11 hD11 rfl hCur11 ?_
  have hGrow : (if evalCond .ne rb11.rflags then a else 26#64) =
      BitVec.ofNat 64 (alignAllocSize (max req (2 * curCap))) := by
    have hfl : evalCond .ne rb11.rflags = (a != 24#64) := by
      change evalCond .ne (computeSub .Q64 a 24#64 false rb9.rflags.df).2 = _
      exact evalCond_ne_sub64 a 24#64 _
    rw [hfl]
    have hcurBv : vCur.toNat ≤ 0x7ffffffffffffff3 := by
      dsimp only [vCur]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hcur
    have hreqBv : vReq.toNat ≤ 2 ^ 64 - 9 := by
      dsimp only [vReq]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hreq
    have hg := growCap_x86 hcurBv hreqBv
    have hcurN : vCur.toNat = curCap := by dsimp only [vCur]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hreqN : vReq.toNat = req := by dsimp only [vReq]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hle : vCur ≤ 0x7ffffffffffffff3#64 := by rw [BitVec.le_def, hcurN]; exact hcur
    dsimp only at hg; simp only [hle, ↓reduceIte, hcurN, hreqN] at hg
    cases hEq : (a == 24#64) <;> simp [bne, a, m, mx, dbl, hEq] at hg ⊢ <;> exact hg
  refine hk _ ?_ ?_ ?_
  · change (if evalCond .ne rb11.rflags then rb11.writeReg64 dstR a else rb11).readReg64 dstR = _
    by_cases hc : evalCond .ne rb11.rflags = true
    · simp only [hc, ↓reduceIte, readReg64_writeReg64_eq]; simpa [hc] using hGrow
    · have hcf : evalCond .ne rb11.rflags = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, hDst11]; simpa [hcf] using hGrow
  · intro r hrC hrT hrL hrD
    have hr10 : rb10.readReg64 r = rb.readReg64 r := by
      dsimp only [rb10, rb9, rb8, rb7, rb6, rb5]
      rw [readReg64_mk_flags, readReg64_writeReg64_ne _ hrC.symm, readReg64_writeReg64_ne _ hrC.symm,
        readReg64_mk_flags, readReg64_writeReg64_ne _ hrL.symm, readReg64_mk_flags,
        readReg64_writeReg64_ne _ hrT.symm, readReg64_of_regs_eq hregs4,
        readReg64_writeReg64_ne _ hrT.symm, hReg3 _ hrT]
    have hr11 : rb11.readReg64 r = rb.readReg64 r := by
      change (rb10.writeReg64 dstR (BitVec.zeroExtend 64 (BitVec.truncate 32 26#64))).readReg64 r = rb.readReg64 r
      rw [readReg64_writeReg64_ne _ hrD.symm, hr10]
    change (if evalCond .ne rb11.rflags then rb11.writeReg64 dstR a else rb11).readReg64 r = _
    split
    · rw [readReg64_writeReg64_ne _ hrD.symm, hr11]
    · exact hr11
  · have hdf11 : rb11.rflags.df = rb.rflags.df := by
      have h1 : rb11.rflags.df = rb4.rflags.df := by
        simp [rb11, rb10, rb9, rb8, rb7, rb6, rb5, X86Regs.writeReg64, X86Regs.writeReg32,
          computeSub_df, computeAdd_df]
      exact h1.trans (hdf4.trans hdf3)
    change (if evalCond .ne rb11.rflags then rb11.writeReg64 dstR a else rb11).rflags.df = _
    split
    · rw [rflags_writeReg64, hdf11]
    · exact hdf11

end VerifiedLibraries.LibcxxX86
