/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types

/-!
# Bytewise Bitvector, Tag-Combinator & SIMD Lane Helpers (`Reloc.EvalAluBytes`)

Provides `bv64Byte` shift/logical/bitfield extraction lemmas, bytewise tag combinators
(`bfxilByte0Tag`, `andByteTag`, `orrByteTag`) with soundness proofs, `tbz` bit agreement,
and 128-bit SIMD lane identities used by `Reloc.EvalAlu`.
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluBytes

public section

set_option autoImplicit false

open Arm64 (getSimdLane mapSimdLanes)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (ByteTag RegTag bv64Byte)

private theorem bv8_and_ff (x : BitVec 8) : x &&& 0xff#8 = x := by
  change x &&& BitVec.allOnes 8 = x
  exact BitVec.and_allOnes

/-! ## Bytewise (`bv64Byte`) Shift, Logical & Bitfield Lemmas -/

theorem bv64Byte_or (a b : BitVec 64) (j : Nat) :
    bv64Byte (a ||| b) j = bv64Byte a j ||| bv64Byte b j := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [bv64Byte, BitVec.truncate, hi]

theorem bv64Byte_and (a b : BitVec 64) (j : Nat) :
    bv64Byte (a &&& b) j = bv64Byte a j &&& bv64Byte b j := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [bv64Byte, BitVec.truncate, hi]

theorem bv64Byte_trunc32 (a : BitVec 64) {j : Nat} (hj : j < 8) :
    bv64Byte ((a.truncate 32).zeroExtend 64) j = if j < 4 then bv64Byte a j else 0#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  split
  · rename_i h4
    simp [bv64Byte, BitVec.truncate, BitVec.zeroExtend, hi, show 8 * j + i < 32 by omega,
      show 8 * j + i < 64 by omega]
  · rename_i h4
    simp [bv64Byte, BitVec.truncate, BitVec.zeroExtend, hi, show ¬(8 * j + i < 32) by omega]

theorem bv64Byte_shl_bytes (a : BitVec 64) {sh j : Nat} (hj : j < 8) :
    bv64Byte (a <<< (8 * sh)) j = if j < sh then 0#8 else bv64Byte a (j - sh) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  split
  · rename_i hlt
    simp only [bv64Byte, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, hi, decide_true,
      show 8 * j + i < 8 * sh by omega, Bool.not_true, Bool.false_and, Bool.and_false]
  · rename_i hge
    have h1 : 8 * j + i < 64 := by omega
    have h2 : ¬(8 * j + i < 8 * sh) := by omega
    have h3 : 8 * j + i - 8 * sh = 8 * (j - sh) + i := by omega
    simp only [bv64Byte, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_shiftLeft, hi, h1, h2, h3, decide_true, decide_false, Bool.not_false,
      Bool.true_and]

theorem bv64Byte_ushr_bytes (a : BitVec 64) {sh j : Nat} (_hj : j < 8) :
    bv64Byte (a >>> (8 * sh)) j = if j + sh < 8 then bv64Byte a (j + sh) else 0#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  split
  · rename_i hlt
    have h1 : 8 * sh + (8 * j + i) = 8 * (j + sh) + i := by omega
    simp only [bv64Byte, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      hi, decide_true, Bool.true_and, h1]
  · rename_i hge
    have h1 : 64 ≤ 8 * sh + (8 * j + i) := by omega
    simp only [bv64Byte, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_zero, hi, decide_true, Bool.true_and, BitVec.getLsbD_of_ge a _ h1]

theorem bv64Byte_shl_bytes_w32 (a : BitVec 64) {sh j : Nat} (hj : j < 8) :
    bv64Byte (((a.truncate 32) <<< (8 * sh)).zeroExtend 64) j =
      if j < 4 then (if j < sh then 0#8 else bv64Byte a (j - sh)) else 0#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h4 : j < 4
  · simp only [h4, ↓reduceIte]
    by_cases hlt : j < sh
    · simp only [hlt, ↓reduceIte, bv64Byte, BitVec.truncate, BitVec.zeroExtend,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_zero, hi, show 8 * j + i < 8 * sh by omega, decide_true, Bool.not_true,
        Bool.false_and, Bool.and_false]
    · have h1 : 8 * j + i < 32 := by omega
      have h2 : ¬(8 * j + i < 8 * sh) := by omega
      have h3 : 8 * j + i - 8 * sh = 8 * (j - sh) + i := by omega
      have h4' : 8 * (j - sh) + i < 32 := by omega
      have h64 : 8 * j + i < 64 := by omega
      simp only [hlt, ↓reduceIte, bv64Byte, BitVec.truncate, BitVec.zeroExtend,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
        hi, h1, h2, h3, h4', h64, decide_true, decide_false, Bool.not_false, Bool.true_and]
  · simp only [h4, ↓reduceIte, bv64Byte, BitVec.truncate, BitVec.zeroExtend,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero, hi,
      decide_true,
      BitVec.getLsbD_of_ge (BitVec.setWidth 32 a <<< (8 * sh)) (8 * j + i) (by omega),
      Bool.and_false]

theorem bv64Byte_ushr_bytes_w32 (a : BitVec 64) {sh j : Nat} (hj : j < 8) :
    bv64Byte ((((a.truncate 32).zeroExtend 64 >>> (8 * sh)).truncate 32).zeroExtend 64) j =
      if j < 4 then (if j + sh < 4 then bv64Byte a (j + sh) else 0#8) else 0#8 := by
  rw [bv64Byte_trunc32 _ hj]
  by_cases h4 : j < 4
  · simp only [h4, ↓reduceIte]; rw [bv64Byte_ushr_bytes _ hj]
    by_cases hlt : j + sh < 4
    · have h8 : j + sh < 8 := by omega
      simp only [hlt, h8, ↓reduceIte]; rw [bv64Byte_trunc32 _ h8]; simp [hlt]
    · by_cases h8 : j + sh < 8
      · simp only [hlt, h8, ↓reduceIte]; rw [bv64Byte_trunc32 _ h8]; simp [hlt]
      · simp [hlt, h8]
  · simp [h4]

private theorem shiftLeft_one_eq_pow (n : Nat) : Nat.shiftLeft 1 n = 2 ^ n := by
  change 1 <<< n = 2 ^ n; rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem lowMask_getLsbD {len : Nat} (hlen : len ≤ 64) {k : Nat} (hk : k < 64) :
    (BitVec.ofNat 64 (Nat.shiftLeft 1 len - 1)).getLsbD k = decide (k < len) := by
  rw [shiftLeft_one_eq_pow, BitVec.getLsbD_eq_getElem hk, BitVec.getElem_eq_testBit_toNat,
    BitVec.toNat_ofNat]
  have hlt : 2 ^ len - 1 < 2 ^ 64 := by
    have : 2 ^ len ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hlen
    have : 0 < 2 ^ len := Nat.two_pow_pos len; omega
  rw [Nat.mod_eq_of_lt hlt, Nat.testBit_two_pow_sub_one]

theorem bv64Byte_bfi64 (dst src : BitVec 64) {posB lenB j : Nat}
    (hlen : posB + lenB ≤ 8) (hj : j < 8) :
    let lowMask : BitVec 64 := BitVec.ofNat 64 (Nat.shiftLeft 1 (8 * lenB) - 1)
    let fieldMask : BitVec 64 := lowMask <<< (8 * posB)
    bv64Byte ((dst &&& ~~~fieldMask) ||| ((src &&& lowMask) <<< (8 * posB))) j =
      if posB ≤ j ∧ j < posB + lenB then bv64Byte src (j - posB) else bv64Byte dst j := by
  intro lowMask fieldMask
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hbit_lt : 8 * j + i < 64 := by omega
  have hfm : fieldMask.getLsbD (8 * j + i) = decide (posB ≤ j ∧ j < posB + lenB) := by
    simp only [fieldMask, lowMask, BitVec.getLsbD_shiftLeft, hbit_lt, decide_true, Bool.true_and]
    by_cases hlo : posB ≤ j
    · have hge : ¬(8 * j + i < 8 * posB) := by omega
      simp only [hge, decide_false, Bool.not_false, Bool.true_and,
        lowMask_getLsbD (by omega : 8 * lenB ≤ 64) (by omega : 8 * j + i - 8 * posB < 64)]
      by_cases hhi : j < posB + lenB
      · simp [hlo, hhi, show 8 * j + i - 8 * posB < 8 * lenB by omega]
      · simp [hlo, hhi, show ¬(8 * j + i - 8 * posB < 8 * lenB) by omega]
    · have hlt : 8 * j + i < 8 * posB := by omega
      simp [hlo, hlt]
  simp only [bv64Byte, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    hi, hbit_lt, decide_true, Bool.true_and, hfm]
  split
  · rename_i hmem
    have hge : ¬(8 * j + i < 8 * posB) := by omega
    have hsub : 8 * j + i - 8 * posB = 8 * (j - posB) + i := by omega
    have hlm : lowMask.getLsbD (8 * (j - posB) + i) = true := by
      dsimp only [lowMask]
      rw [lowMask_getLsbD (by omega : 8 * lenB ≤ 64) (by omega : 8 * (j - posB) + i < 64)]
      simp [show 8 * (j - posB) + i < 8 * lenB by omega]
    simp [hmem, hge, hsub, hlm, hi]
  · rename_i hnot
    by_cases hge : 8 * posB ≤ 8 * j + i
    · have hlt_not : ¬(8 * j + i < 8 * posB) := by omega
      have hlm : lowMask.getLsbD (8 * j + i - 8 * posB) = false := by
        dsimp only [lowMask]
        rw [lowMask_getLsbD (by omega : 8 * lenB ≤ 64) (by omega : 8 * j + i - 8 * posB < 64)]
        simp [show ¬(8 * j + i - 8 * posB < 8 * lenB) by omega]
      simp [hnot, hlt_not, hlm, hi]
    · have hlt' : 8 * j + i < 8 * posB := by omega
      simp [hnot, hlt', hi]

theorem bv64Byte_bfxil32 (dst src : BitVec 64) {is_ j : Nat} (his : is_ < 8) (hj : j < 8) :
    let dstW := (dst.truncate 32).zeroExtend 64
    let srcW := (src.truncate 32).zeroExtend 64
    let fieldMask : BitVec 64 := BitVec.ofNat 64 (Nat.shiftLeft 1 (is_ + 1) - 1)
    let lowMask8 : BitVec 8 := BitVec.ofNat 8 (Nat.shiftLeft 1 (is_ + 1) - 1)
    let res := (((dstW &&& ~~~fieldMask) ||| ((srcW >>> 0) &&& fieldMask)).truncate 32).zeroExtend 64
    bv64Byte res j =
      if j = 0 then (bv64Byte dst 0 &&& ~~~lowMask8) ||| (bv64Byte src 0 &&& lowMask8)
      else if j < 4 then bv64Byte dst j
      else 0#8 := by
  intro dstW srcW fieldMask lowMask8 res
  have hlm8 : ∀ k < 8, lowMask8.getLsbD k = decide (k < is_ + 1) := by
    intro k hk
    rw [BitVec.getLsbD_eq_getElem hk, BitVec.getElem_eq_testBit_toNat]
    dsimp only [lowMask8]; rw [shiftLeft_one_eq_pow, BitVec.toNat_ofNat]
    have hlt : 2 ^ (is_ + 1) - 1 < 2 ^ 8 := by
      have : 2 ^ (is_ + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
      have : 0 < 2 ^ (is_ + 1) := Nat.two_pow_pos (is_ + 1); omega
    rw [Nat.mod_eq_of_lt hlt, Nat.testBit_two_pow_sub_one]
  rw [bv64Byte_trunc32 _ hj]
  by_cases h0 : j = 0
  · subst h0; simp only [↓reduceIte, show (0 : Nat) < 4 by decide]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hfm := lowMask_getLsbD (by omega : is_ + 1 ≤ 64) (by omega : i < 64)
    simp only [bv64Byte, BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      hi, decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add,
      show i < 32 by omega, show i < 64 by omega, fieldMask, dstW, srcW, hfm, hlm8 i hi]
  · by_cases h4 : j < 4
    · simp only [h0, h4, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hfm := lowMask_getLsbD (by omega : is_ + 1 ≤ 64) (by omega : 8 * j + i < 64)
      have hge : ¬(8 * j + i < is_ + 1) := by omega
      simp only [bv64Byte, BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
        hi, decide_true, Bool.true_and, Nat.zero_add,
        show 8 * j + i < 32 by omega, show 8 * j + i < 64 by omega, fieldMask, dstW, srcW, hfm, hge]
      simp
    · simp [h0, h4]

/-! ## Bytewise Tag Combinators & Agreement Lemmas -/

@[expose] def bfxilByte0Tag (dst0 : ByteTag) (lowMask8 : BitVec 8) : ByteTag :=
  match dst0 with
  | .concrete => .concrete
  | .masked m =>
    let m' := m ||| lowMask8
    if m' == 0xff#8 then .concrete else .masked m'
  | .ptrByte _ _ _ =>
    if lowMask8 == 0xff#8 then .concrete else .masked lowMask8

theorem bfxilByte0Tag_agrees {env : Nat → BitVec 64} {cd rd cs rs lowMask8 : BitVec 8}
    {dst0 : ByteTag} (hd : ByteTag.Agrees env cd rd dst0) (hs : rs = cs) :
    ByteTag.Agrees env
      ((cd &&& ~~~lowMask8) ||| (cs &&& lowMask8))
      ((rd &&& ~~~lowMask8) ||| (rs &&& lowMask8))
      (bfxilByte0Tag dst0 lowMask8) := by
  subst hs
  cases dst0 with
  | concrete => have h : rd = cd := hd; subst h; rfl
  | masked m =>
    have hm : (rd &&& m) = (cd &&& m) := hd
    have hcomb : (((rd &&& ~~~lowMask8) ||| (rs &&& lowMask8)) &&& (m ||| lowMask8)) =
        (((cd &&& ~~~lowMask8) ||| (rs &&& lowMask8)) &&& (m ||| lowMask8)) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hmi := congrArg (fun x : BitVec 8 => x.getLsbD i) hm
      simp only [BitVec.getLsbD_and] at hmi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true,
        Bool.true_and]
      cases hlm : lowMask8.getLsbD i <;> cases hmi' : m.getLsbD i
      · simp
      · rw [hmi', Bool.and_true, Bool.and_true] at hmi; simp [hmi]
      · simp
      · simp
    dsimp only [bfxilByte0Tag]
    split
    · rename_i hff
      rw [beq_iff_eq.mp hff, bv8_and_ff, bv8_and_ff] at hcomb; exact hcomb
    · exact hcomb
  | ptrByte r off lane =>
    have hcomb : (((rd &&& ~~~lowMask8) ||| (rs &&& lowMask8)) &&& lowMask8) =
        (((cd &&& ~~~lowMask8) ||| (rs &&& lowMask8)) &&& lowMask8) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true,
        Bool.true_and]
      cases lowMask8.getLsbD i <;> simp
    dsimp only [bfxilByte0Tag]
    split
    · rename_i hff
      have hff' : lowMask8 = 0xff#8 := beq_iff_eq.mp hff
      rw [hff', bv8_and_ff, bv8_and_ff] at hcomb
      rw [hff']; simp [ByteTag.Agrees, bv8_and_ff]
    · exact hcomb

@[expose] def andByteTag (bt : ByteTag) (mb : BitVec 8) : Option ByteTag :=
  if mb == 0#8 then some .concrete
  else if mb == 0xff#8 then some bt
  else
    match bt with
    | .concrete => some .concrete
    | .masked m => if (mb &&& ~~~m) == 0#8 then some .concrete else none
    | .ptrByte _ _ _ => none

theorem andByteTag_agrees {env : Nat → BitVec 64} {c r mb : BitVec 8} {bt bt' : ByteTag}
    (hag : ByteTag.Agrees env c r bt) (h : andByteTag bt mb = some bt') :
    ByteTag.Agrees env (c &&& mb) (r &&& mb) bt' := by
  unfold andByteTag at h
  split at h
  · rename_i h0
    injection h with h; subst h; rw [beq_iff_eq.mp h0]; simp [ByteTag.Agrees]
  · split at h
    · rename_i hff
      injection h with h; subst h; rw [beq_iff_eq.mp hff, bv8_and_ff, bv8_and_ff]; exact hag
    · cases bt with
      | concrete => injection h with h; subst h; have hr : r = c := hag; subst hr; rfl
      | masked m =>
        dsimp only at h; split at h
        · rename_i hsub
          injection h with h; subst h
          have hzero : mb &&& ~~~m = 0#8 := beq_iff_eq.mp hsub
          have hm : r &&& m = c &&& m := hag
          dsimp only [ByteTag.Agrees]
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          have hzi := congrArg (fun x : BitVec 8 => x.getLsbD i) hzero
          have hmi := congrArg (fun x : BitVec 8 => x.getLsbD i) hm
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
            BitVec.getLsbD_zero] at hzi hmi ⊢
          cases hmb : mb.getLsbD i <;> cases hmi' : m.getLsbD i
          · simp
          · simp
          · rw [hmb, hmi'] at hzi; simp at hzi
          · rw [hmi', Bool.and_true, Bool.and_true] at hmi; simp [hmi]
        · nomatch h
      | ptrByte _ _ _ => nomatch h

@[expose] def orrByteTag (bn bm : ByteTag) (cn cm : BitVec 8) : Option ByteTag :=
  match bn, bm with
  | .concrete, .concrete => some .concrete
  | .concrete, _ => if cn == 0#8 then some bm else none
  | _, .concrete => if cm == 0#8 then some bn else none
  | .ptrByte r1 o1 l1, .ptrByte r2 o2 l2 =>
    if r1 == r2 && o1 == o2 && l1 == l2 then some bn else none
  | _, _ => none

theorem orrByteTag_agrees {env : Nat → BitVec 64} {cn rn cm rm : BitVec 8} {bn bm bt' : ByteTag}
    (hn : ByteTag.Agrees env cn rn bn) (hm : ByteTag.Agrees env cm rm bm)
    (h : orrByteTag bn bm cn cm = some bt') :
    ByteTag.Agrees env (cn ||| cm) (rn ||| rm) bt' := by
  unfold orrByteTag at h
  cases bn <;> cases bm <;> dsimp only at h
  · injection h with h; subst h
    have h1 : rn = cn := hn; have h2 : rm = cm := hm; subst h1 h2; rfl
  · split at h
    · rename_i h0; injection h with h; subst h
      have hcn : cn = 0#8 := beq_iff_eq.mp h0; have hrn : rn = cn := hn
      rw [hrn, hcn, BitVec.zero_or, BitVec.zero_or]; exact hm
    · nomatch h
  · split at h
    · rename_i h0; injection h with h; subst h
      have hcn : cn = 0#8 := beq_iff_eq.mp h0; have hrn : rn = cn := hn
      rw [hrn, hcn, BitVec.zero_or, BitVec.zero_or]; exact hm
    · nomatch h
  · split at h
    · rename_i h0; injection h with h; subst h
      have hcm : cm = 0#8 := beq_iff_eq.mp h0; have hrm : rm = cm := hm
      rw [hrm, hcm, BitVec.or_zero, BitVec.or_zero]; exact hn
    · nomatch h
  · split at h
    · rename_i hcond; injection h with h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨hr, ho⟩, hl⟩; subst hr ho hl
      have h1 : rn = bv64Byte (env _ + _) _ := hn
      have h2 : rm = bv64Byte (env _ + _) _ := hm
      dsimp only [ByteTag.Agrees]; rw [h1, h2, BitVec.or_self]
    · nomatch h
  · nomatch h
  · split at h
    · rename_i h0; injection h with h; subst h
      have hcm : cm = 0#8 := beq_iff_eq.mp h0; have hrm : rm = cm := hm
      rw [hrm, hcm, BitVec.or_zero, BitVec.or_zero]; exact hn
    · nomatch h
  · nomatch h
  · nomatch h

theorem tbz_bit_eq_of_byteTag {env : Nat → BitVec 64} {canon real : BitVec 64} {t : RegTag}
    (hag : RegTag.Agrees env canon real t) {bitPos : Nat} (hlt : bitPos < 64)
    (hok : match t.getByte (bitPos / 8) with
           | .concrete => True
           | .masked m => m.getLsbD (bitPos % 8) = true
           | .ptrByte _ _ _ => False) :
    real.getLsbD bitPos = canon.getLsbD bitPos := by
  have hj : bitPos / 8 < 8 := by omega
  have hmod : bitPos % 8 < 8 := Nat.mod_lt _ (by decide)
  have hadd : 8 * (bitPos / 8) + bitPos % 8 = bitPos := by omega
  have hb := hag (bitPos / 8) hj
  cases ht : t.getByte (bitPos / 8) with
  | concrete =>
    rw [ht] at hb
    have hbit := congrArg (fun x : BitVec 8 => x.getLsbD (bitPos % 8)) hb
    simpa [bv64Byte, BitVec.truncate, hmod, hadd] using hbit
  | masked m =>
    rw [ht] at hb hok
    have hbit := congrArg (fun x : BitVec 8 => x.getLsbD (bitPos % 8)) hb
    simp only [BitVec.getLsbD_and, bv64Byte, BitVec.truncate, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, hmod, decide_true, Bool.true_and, hadd, hok, Bool.and_true] at hbit
    exact hbit
  | ptrByte _ _ _ =>
    rw [ht] at hok; exact False.elim hok

/-! ## 128-Bit SIMD Lane Identities (`fmovGprVec` & `simdInsDup`) -/

theorem bv128_zeroExtend_lo (v : BitVec 64) : (v.zeroExtend 128).truncate 64 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi,
    show i < 128 by omega, decide_true, Bool.true_and]

theorem bv128_zeroExtend_hi (v : BitVec 64) : ((v.zeroExtend 128) >>> 64).truncate 64 = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero, hi, decide_true,
    BitVec.getLsbD_of_ge v (64 + i) (by omega), Bool.and_false]

theorem bv128_append_lo (hi lo : BitVec 64) : (hi ++ lo).truncate 64 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi',
    decide_true, Bool.true_and, ↓reduceIte]

theorem bv128_append_hi (hi lo : BitVec 64) : ((hi ++ lo) >>> 64).truncate 64 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, hi', show ¬(64 + i < 64) by omega, decide_true, Bool.true_and,
    ↓reduceIte, Nat.add_sub_cancel_left]

theorem bv128_extractLsb_64 (v : BitVec 128) : v.extractLsb' 64 64 = (v >>> 64).truncate 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]

private theorem mask64_128_getLsbD {i : Nat} (hi : i < 128) :
    ((1#128 <<< 64) - 1#128).getLsbD i = decide (i < 64) := by
  have : (1#128 <<< 64) - 1#128 = BitVec.ofNat 128 (2 ^ 64 - 1) := by decide
  rw [this, BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide), Nat.testBit_two_pow_sub_one]

theorem simd_dup2d_eq (elem : BitVec 64) :
    let mask : BitVec 128 := (1#128 <<< 64) - 1#128
    mapSimdLanes true 64 0#128 (fun _ => (elem.zeroExtend 128) &&& mask) = elem ++ elem := by
  intro mask
  have hm : (elem.zeroExtend 128) &&& mask = elem.zeroExtend 128 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth, mask, mask64_128_getLsbD hi]
    by_cases h64 : i < 64
    · simp [h64]
    · simp [h64, BitVec.getLsbD_of_ge elem i (by omega)]
  have hmap : mapSimdLanes true 64 0#128 (fun _ => elem.zeroExtend 128) =
      (elem.zeroExtend 128) ||| ((elem.zeroExtend 128) <<< 64) := by
    unfold mapSimdLanes
    simp only [↓reduceIte, show (128 : Nat) / 64 = 2 by decide, Std.Legacy.Range.forIn_eq_forIn_range',
      Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, List.range',
      List.forIn_cons, List.forIn_nil, bind, pure, Id.run, Nat.zero_mul,
      BitVec.shiftLeft_zero, BitVec.zero_or]
    rw [show (0 + 1) * 64 = 64 by decide, hm]
  rw [hm, hmap]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h64 : i < 64
  · simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, h64, decide_true, Bool.true_and,
      Bool.not_true, Bool.false_and, Bool.or_false, ↓reduceIte]
  · simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, h64, show i - 64 < 128 by omega,
      decide_true, decide_false, Bool.true_and, Bool.not_false, Bool.false_or, ↓reduceIte,
      BitVec.getLsbD_of_ge elem i (by omega)]

theorem simd_getLane64_0 (v : BitVec 128) : (getSimdLane v 64 0).truncate 64 = v.truncate 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [getSimdLane, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight, Nat.zero_mul, Nat.zero_add, hi,
    mask64_128_getLsbD (show i < 128 by omega), decide_true, Bool.true_and, Bool.and_true]

theorem simd_getLane64_1 (v : BitVec 128) :
    (getSimdLane v 64 1).truncate 64 = (v >>> 64).truncate 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [getSimdLane, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight, Nat.one_mul, hi,
    mask64_128_getLsbD (show i < 128 by omega), decide_true, Bool.true_and, Bool.and_true]

theorem simd_ins64_0 (old : BitVec 128) (elem : BitVec 64) :
    let mask : BitVec 128 := (1#128 <<< 64) - 1#128
    (old &&& ~~~(mask <<< 0)) ||| (((elem.zeroExtend 128) &&& mask) <<< 0) =
      (old >>> 64).truncate 64 ++ elem := by
  intro mask
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and, Nat.sub_zero, mask,
    mask64_128_getLsbD hi, Nat.not_lt_zero, decide_false, Bool.not_false]
  by_cases h64 : i < 64
  · simp [h64]
  · simp [h64, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

theorem simd_ins64_1 (old : BitVec 128) (elem : BitVec 64) :
    let mask : BitVec 128 := (1#128 <<< 64) - 1#128
    (old &&& ~~~(mask <<< 64)) ||| (((elem.zeroExtend 128) &&& mask) <<< 64) =
      elem ++ old.truncate 64 := by
  intro mask
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    hi, decide_true, Bool.true_and, mask]
  by_cases h64 : i < 64
  · simp [h64]
  · have hlt : i - 64 < 64 := by omega
    have hlt128 : i - 64 < 128 := by omega
    have hm : ((1#128 <<< 64) - 1#128).getLsbD (i - 64) = true := by
      rw [mask64_128_getLsbD hlt128]; simp [hlt]
    have hge : ¬(i < 64) := h64
    simp only [hge, decide_false, Bool.not_false, Bool.true_and, hm, Bool.not_true,
      Bool.and_false, Bool.false_or, Bool.and_true, ↓reduceIte, hlt128, decide_true]

end

end BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluBytes
