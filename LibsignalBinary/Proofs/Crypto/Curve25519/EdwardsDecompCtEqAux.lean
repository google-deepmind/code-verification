/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSimd
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSubslice
meta import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSubslice
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompMath

/-!
# Tail Stages (`+0x330 .. +0x660`) for `<EdwardsPoint as ConstantTimeEq>::ct_eq` (`EdwardsDecompCtEqAux`)

Proves the `Y1*Z2` / `Y2*Z1` stages (`+0x330 .. +0x660`) of `<EdwardsPoint as ConstantTimeEq>::ct_eq`
in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompCtEqAux

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiCallOk Reaches CalleeSavedPreserved
  regsOwn StackBelow ptsTo ptsToUninit sepExists
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Common (EdPoint fpMul natToLeBytes)
open LibsignalBinary.Generated.Crypto (
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtomId
  rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 fe51PtsTo ptsTo_fe51Bytes_eq fe51ToFp Fe51Wide
  fe51WeakReduce fe51Quot
  subtleBlackBoxU8Spec subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30
  subtleCtEq32Spec subtleCtEq32Spec_frameX16 subtleCtEq32Spec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (
  umaddl_ushr51_19 zext64_trunc32_19
  hwByte6_bfi_sym_eq hwByte12_ubfx_sym_eq hwByte19_ubfx_sym_eq
  hwByte25_ubfx_sym_eq hwByte31_ubfx_sym_eq
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSimd (
  bv64_neg_lit bv64_add_lit ptsToUninit_32_split_off
  fold_fe51Chunk0_off fold_fe51Chunk1_off fold_fe51Chunk2_off fold_fe51Chunk3_off
  ptsTo_four_fe51Chunks_off
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSubslice (
  reaches_with_subslice shiftPl_pc_end
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes ed51PtsTo ptsTo_ed51Bytes_eq Ed51Valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec fe51MulSpec_frameX16 fe51MulSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompMath (
  ed51Valid_ct_eq
)

attribute [local simp]
  fe51MulSpec_frameX16 fe51MulSpec_frameX30
  subtleCtEq32Spec_frameX16 subtleCtEq32Spec_frameX30
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30

abbrev ctEqAtom :=
  rNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eqAtom

/-- Call-site byte offsets of `<EdwardsPoint as ConstantTimeEq>::ct_eq`. -/
@[expose] def edwardsCtEqCallOffsets : List Nat :=
  [0x28, 0x38, 0x32c, 0x340, 0x350, 0x640, 0x65c]

theorem ctEqAtom_len : ctEqAtom.bytes.length = 1632 := by decide

private def ctEqBs330 : List (BitVec 8) := slice_atom_bytes% ctEqAtom 816 16
private theorem ctEqBs330_eq : ctEqBs330 = (ctEqAtom.bytes.drop 816).take 16 := by decide
private def ctEqBs344 : List (BitVec 8) := slice_atom_bytes% ctEqAtom 836 12
private theorem ctEqBs344_eq : ctEqBs344 = (ctEqAtom.bytes.drop 836).take 12 := by decide
private def ctEqBs354 : List (BitVec 8) := slice_atom_bytes% ctEqAtom 852 164
private theorem ctEqBs354_eq : ctEqBs354 = (ctEqAtom.bytes.drop 852).take 164 := by decide
private def ctEqBs3f8 : List (BitVec 8) := slice_atom_bytes% ctEqAtom 1016 316
private theorem ctEqBs3f8_eq : ctEqBs3f8 = (ctEqAtom.bytes.drop 1016).take 316 := by decide
private def ctEqBs534 : List (BitVec 8) := slice_atom_bytes% ctEqAtom 1332 268
private theorem ctEqBs534_eq : ctEqBs534 = (ctEqAtom.bytes.drop 1332).take 268 := by decide
private def ctEqBs644 : List (BitVec 8) := slice_atom_bytes% ctEqAtom 1604 24
private theorem ctEqBs644_eq : ctEqBs644 = (ctEqAtom.bytes.drop 1604).take 24 := by decide

theorem fp_sub_104_eq (s : BitVec 64) : (s + 224#64) - 104#64 = s + 120#64 := by
  simp only [BitVec.sub_eq_add_neg, bv64_neg_lit, BitVec.add_assoc, bv64_add_lit,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod]

private theorem fp_sub_64_eq (s : BitVec 64) : (s + 224#64) - 64#64 = s + 160#64 := by
  simp only [BitVec.sub_eq_add_neg, bv64_neg_lit, BitVec.add_assoc, bv64_add_lit,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod]

private theorem fp_sub_32_eq (s : BitVec 64) : (s + 224#64) - 32#64 = s + 192#64 := by
  simp only [BitVec.sub_eq_add_neg, bv64_neg_lit, BitVec.add_assoc, bv64_add_lit,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod]

private theorem ct_mov32_ite (c : Bool) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 (if c then 1#64 else 0#64)))) =
      if c then 1#64 else 0#64 := by
  cases c <;> rfl

private theorem ct_mov32_zero_or (x : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| x = x :=
  BitVec.zero_or

private theorem ct_zext32_ite (c : Bool) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (if c then 1#64 else 0#64)) =
      if c then 1#64 else 0#64 := by
  cases c <;> rfl

private theorem ct_bb_ite (c : Bool) :
    BitVec.zeroExtend 64 (BitVec.truncate 8 (if c then 1#64 else 0#64)) =
      if c then 1#64 else 0#64 := by
  cases c <;> rfl

private theorem ct_and64_ite (c1 c2 : Bool) :
    ((if c1 then (1#64 : BitVec 64) else 0#64) &&& (if c2 then 1#64 else 0#64)) =
      if (c1 && c2) then 1#64 else 0#64 := by
  cases c1 <;> cases c2 <;> rfl

private theorem ct_and32_left_ite (c1 c2 : Bool) :
    ((if c1 then (1#64 : BitVec 64) else 0#64) &&&
      BitVec.zeroExtend 64 (BitVec.truncate 32 (if c2 then 1#64 else 0#64))) =
      if (c1 && c2) then 1#64 else 0#64 := by
  cases c1 <;> cases c2 <;> rfl

private theorem ct_and32_right_ite (c1 c2 : Bool) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (if c1 then 1#64 else 0#64)) &&&
      (if c2 then 1#64 else 0#64)) =
      if (c1 && c2) then 1#64 else 0#64 := by
  cases c1 <;> cases c2 <;> rfl

private theorem ct_and32_ite (c1 c2 : Bool) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (if c1 then 1#64 else 0#64)) &&&
          BitVec.zeroExtend 64 (BitVec.truncate 32 (if c2 then 1#64 else 0#64)))) =
      if (c1 && c2) then 1#64 else 0#64 := by
  cases c1 <;> cases c2 <;> rfl

private theorem ed51Valid_ct_eq_comm {ptA ptB : Ed51Point} {P Q : EdPoint}
    (hVA : Ed51Valid ptA P) (hVB : Ed51Valid ptB Q) :
    ((natToLeBytes 32 (fpMul (fe51ToFp ptA.Y) (fe51ToFp ptB.Z)) ==
      natToLeBytes 32 (fpMul (fe51ToFp ptB.Y) (fe51ToFp ptA.Z))) &&
     (natToLeBytes 32 (fpMul (fe51ToFp ptA.X) (fe51ToFp ptB.Z)) ==
      natToLeBytes 32 (fpMul (fe51ToFp ptB.X) (fe51ToFp ptA.Z)))) =
      decide (P = Q) := by
  rw [Bool.and_comm]
  exact ed51Valid_ct_eq hVA hVB

/-! ## 1. Stage 4 (`+0x534 .. +0x660`): `y2z1.to_bytes()`, Second `ct_eq`, & Tail Call -/

set_option maxHeartbeats 400000 in
private theorem edwards_ct_eq_from_534
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded ctEqAtom pl)
    (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (ptA ptB : Ed51Point) (P Q : EdPoint)
    (rbOrig rbMid : MachineRegs) (x1z2 x2z1 y1z2 y2z1 : Fe51) (cX : Bool)
    (hVA : Ed51Valid ptA P) (hVB : Ed51Valid ptB Q)
    (hsp_align : rbOrig.sp.toNat % 16 = 0) (hsp_bound : 288 ≤ rbOrig.sp.toNat)
    (hy2z1_w : Fe51Wide y2z1)
    (hx1z2_fp : fe51ToFp x1z2 = fpMul (fe51ToFp ptA.X) (fe51ToFp ptB.Z))
    (hx2z1_fp : fe51ToFp x2z1 = fpMul (fe51ToFp ptB.X) (fe51ToFp ptA.Z))
    (hy1z2_fp : fe51ToFp y1z2 = fpMul (fe51ToFp ptA.Y) (fe51ToFp ptB.Z))
    (hy2z1_fp : fe51ToFp y2z1 = fpMul (fe51ToFp ptB.Y) (fe51ToFp ptA.Z))
    (hcX : cX = (natToLeBytes 32 (fe51ToFp x1z2) == natToLeBytes 32 (fe51ToFp x2z1)))
    (hcsp :
      CalleeSavedPreserved
        { rbOrig with
          x19 := ptrA, x20 := ptrB,
          x21 := if cX then 1#64 else 0#64,
          x22 := 19#64, x29 := rbOrig.sp - 288#64 + 224#64, sp := rbOrig.sp - 288#64 }
        rbMid)
    (hx0 : rbMid.x0 = (rbOrig.sp - 288#64 + 224#64) - 64#64)
    (hx1 : rbMid.x1 = (rbOrig.sp - 288#64 + 224#64) - 32#64)
    (hx8 : rbMid.x8 = (fe51WeakReduce y2z1.l0 y2z1.l1 y2z1.l2 y2z1.l3 y2z1.l4).l4)
    (hx9 : rbMid.x9 = (fe51WeakReduce y2z1.l0 y2z1.l1 y2z1.l2 y2z1.l3 y2z1.l4).l3)
    (hx10 : rbMid.x10 = (fe51WeakReduce y2z1.l0 y2z1.l1 y2z1.l2 y2z1.l3 y2z1.l4).l2)
    (hx11 :
      let r := fe51WeakReduce y2z1.l0 y2z1.l1 y2z1.l2 y2z1.l3 y2z1.l4
      let u0 := r.l0 + fe51Quot r * 19#64
      rbMid.x11 = r.l1 + (u0 >>> 51))
    (hx12 :
      let r := fe51WeakReduce y2z1.l0 y2z1.l1 y2z1.l2 y2z1.l3 y2z1.l4
      rbMid.x12 = r.l0 + fe51Quot r * 19#64)
    (hx13 :
      let r := fe51WeakReduce y2z1.l0 y2z1.l1 y2z1.l2 y2z1.l3 y2z1.l4
      rbMid.x13 = (r.l0 + fe51Quot r * 19#64) >>> 8)
    (hx14 :
      let r := fe51WeakReduce y2z1.l0 y2z1.l1 y2z1.l2 y2z1.l3 y2z1.l4
      rbMid.x14 = (r.l0 + fe51Quot r * 19#64) >>> 16)
    (hx15 :
      let r := fe51WeakReduce y2z1.l0 y2z1.l1 y2z1.l2 y2z1.l3 y2z1.l4
      rbMid.x15 = (r.l0 + fe51Quot r * 19#64) >>> 48)
    (hcteq : ∀ pA pB dA dB bsA bsB,
      AbiCallOk onExit
        (pl.callTarget ctEqAtom.id 0x640
          (.atom rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtomId 0))
        ctx (subtleCtEq32Spec pA pB dA dB bsA bsB))
    (hbb :
      AbiCallOk onExit
        (pl.callTarget ctEqAtom.id 0x65c
          (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
        ctx subtleBlackBoxU8Spec) :
    let sp := rbOrig.sp
    Reaches onExit
      (pl.atomAddr ctEqAtom.id + 0x534#64)
      (ctx ∗
        regsOwn rbMid ∗
        ptsToUninit (sp - 288#64) 80 ∗
        fe51PtsTo (sp - 288#64 + 80#64) .full y1z2 ∗
        fe51PtsTo (sp - 288#64 + 120#64) .full y2z1 ∗
        ptsTo (sp - 288#64 + 160#64) .full (natToLeBytes 32 (fe51ToFp y1z2)) ∗
        ptsToUninit (sp - 288#64 + 192#64) 32 ∗
        ptsTo (sp - 288#64 + 224#64) .full (Arm64.leBytes64 rbOrig.x29 ++ Arm64.leBytes64 rbOrig.x30) ∗
        ptsTo (sp - 288#64 + 240#64) .full (Arm64.leBytes64 rbOrig.x28) ∗
        ptsToUninit (sp - 288#64 + 248#64) 8 ∗
        ptsTo (sp - 288#64 + 256#64) .full (Arm64.leBytes64 rbOrig.x22 ++ Arm64.leBytes64 rbOrig.x21) ∗
        ptsTo (sp - 288#64 + 272#64) .full (Arm64.leBytes64 rbOrig.x20 ++ Arm64.leBytes64 rbOrig.x19) ∗
        ptsTo ptrA dqA (ed51Bytes ptA) ∗
        ptsTo ptrB dqB (ed51Bytes ptB) ∗
        StackBelow (sp - 288#64) 224)
      (fun pc' =>
        ⌜pc' = rbOrig.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rbOrig rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow sp 512 ∗
          ⌜rb'.x0 = if decide (P = Q) then 1#64 else 0#64⌝ ∗
          ptsTo ptrA dqA (ed51Bytes ptA) ∗
          ptsTo ptrB dqB (ed51Bytes ptB)) := by
  dsimp only at *
  rw [fp_sub_64_eq] at hx0
  rw [fp_sub_32_eq] at hx1
  let r := fe51WeakReduce y2z1.l0 y2z1.l1 y2z1.l2 y2z1.l3 y2z1.l4
  let u0 := r.l0 + fe51Quot r * 19#64
  have hmid :
      rbMid =
        { rbMid with
          x0 := rbOrig.sp - 288#64 + 160#64
          x1 := rbOrig.sp - 288#64 + 192#64
          x8 := r.l4, x9 := r.l3, x10 := r.l2
          x11 := r.l1 + (u0 >>> 51)
          x12 := u0, x13 := u0 >>> 8, x14 := u0 >>> 16, x15 := u0 >>> 48
          x19 := ptrA, x20 := ptrB,
          x21 := if cX then 1#64 else 0#64,
          x22 := 19#64, x29 := rbOrig.sp - 288#64 + 224#64, sp := rbOrig.sp - 288#64 } := by
    cases rbMid; cases hcsp; dsimp only [r, u0] at *; subst_vars; rfl
  rw [hmid]; clear hmid hx0 hx1 hx8 hx9 hx10 hx11 hx12 hx13 hx14 hx15
  obtain ⟨sp', hsp'⟩ : ∃ sp', rbOrig.sp - 288#64 = sp' := ⟨_, rfl⟩
  have hsp'_align : sp'.toNat % 16 = 0 := by
    rw [← hsp', BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 288 ≤ _; omega)]
    change (rbOrig.sp.toNat - 288) % 16 = 0; omega
  rw [hsp']
  conv => arg 3; rw [ptsToUninit_32_split_off sp' 192]; dsimp only [Nat.reduceAdd]
  apply reaches_with_subslice (idx := 4) hcode ctEqAtom_len ctEqBs534_eq; intro hseg
  sym_block
  (conv => arg 2; rw [shiftPl_pc_end]; dsimp only [Nat.reduceAdd]); clear hseg
  simp only [hwByte6_bfi_sym_eq, hwByte12_ubfx_sym_eq, hwByte19_ubfx_sym_eq,
    hwByte25_ubfx_sym_eq, hwByte31_ubfx_sym_eq]
  have hc0 := fold_fe51Chunk0_off sp' 192 y2z1
  have hc1 := fold_fe51Chunk1_off sp' 192 y2z1
  have hc2 := fold_fe51Chunk2_off sp' 192 y2z1
  have hc3 := fold_fe51Chunk3_off sp' 192 y2z1
  have h4 := ptsTo_four_fe51Chunks_off sp' 192 y2z1 hy2z1_w
  dsimp only [fe51WeakReduce, fe51Quot, Nat.reduceAdd] at hc0 hc1 hc2 hc3 h4
  sep_rw [hc0, hc1, hc2, hc3]
  sep_rw [h4]
  clear hc0 hc1 hc2 hc3 h4
  subst hsp'
  have hb160 : (rbOrig.sp - 288#64 + 160#64).toNat + 32 ≤ 2 ^ 64 := by
    have := rbOrig.sp.isLt
    rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 288 ≤ _; omega)]
    change ((rbOrig.sp.toNat - 288 + 160) % 18446744073709551616) + 32 ≤ 18446744073709551616; omega
  have hb192 : (rbOrig.sp - 288#64 + 192#64).toNat + 32 ≤ 2 ^ 64 := by
    have := rbOrig.sp.isLt
    rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 288 ≤ _; omega)]
    change ((rbOrig.sp.toNat - 288 + 192) % 18446744073709551616) + 32 ≤ 18446744073709551616; omega
  have hlA : (natToLeBytes 32 (fe51ToFp y1z2)).length = 32 := by simp [natToLeBytes]
  have hlB : (natToLeBytes 32 (fe51ToFp y2z1)).length = 32 := by simp [natToLeBytes]
  generalize hbsA : natToLeBytes 32 (fe51ToFp y1z2) = bsA at hlA ⊢
  generalize hbsB : natToLeBytes 32 (fe51ToFp y2z1) = bsB at hlB ⊢
  sym_call (hcteq (rbOrig.sp - 288#64 + 160#64) (rbOrig.sp - 288#64 + 192#64) .full .full bsA bsB)
  sym_open_inv
  conv => arg 3; dsimp only [fe51PtsTo]
  apply reaches_with_subslice (idx := 5) hcode ctEqAtom_len ctEqBs644_eq; intro hseg
  sym_block
  (conv => arg 2; rw [shiftPl_pc_end]; dsimp only [Nat.reduceAdd]); clear hseg
  stack_frame join (rbOrig.sp - 288#64)
  sym_stack_free
  subst hbsA hbsB hcX
  sym_call hbb
  set_option linter.unusedSimpArgs false in
  all_goals (
    repeat cases ‹CalleeSavedPreserved _ _›
    try refine
      { x19_eq := ?_, x20_eq := ?_, x21_eq := ?_, x22_eq := ?_, x23_eq := ?_
        x24_eq := ?_, x25_eq := ?_, x26_eq := ?_, x27_eq := ?_, x28_eq := ?_
        x29_eq := ?_, sp_eq := ?_, d8_eq := ?_, d9_eq := ?_, d10_eq := ?_
        d11_eq := ?_, d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ }
    all_goals simp only [*, ct_mov32_zero_or, ct_zext32_ite, ct_mov32_ite,
      ct_and64_ite, ct_and32_left_ite, ct_and32_right_ite, ct_and32_ite, ct_bb_ite,
      hx1z2_fp, hx2z1_fp, hy1z2_fp, hy2z1_fp,
      ed51Valid_ct_eq_comm hVA hVB, ed51Valid_ct_eq hVA hVB])

/-! ## 2. Stage 3b (`+0x354 .. +0x534`): `y1z2.to_bytes()` & `y2z1` Reduction -/

set_option maxHeartbeats 400000 in
private theorem edwards_ct_eq_from_3f8
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded ctEqAtom pl)
    (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (ptA ptB : Ed51Point) (P Q : EdPoint)
    (rbOrig rbMid : MachineRegs) (x1z2 x2z1 y1z2 y2z1 : Fe51) (cX : Bool)
    (hVA : Ed51Valid ptA P) (hVB : Ed51Valid ptB Q)
    (hsp_align : rbOrig.sp.toNat % 16 = 0) (hsp_bound : 288 ≤ rbOrig.sp.toNat)
    (hy1z2_w : Fe51Wide y1z2) (hy2z1_w : Fe51Wide y2z1)
    (hx1z2_fp : fe51ToFp x1z2 = fpMul (fe51ToFp ptA.X) (fe51ToFp ptB.Z))
    (hx2z1_fp : fe51ToFp x2z1 = fpMul (fe51ToFp ptB.X) (fe51ToFp ptA.Z))
    (hy1z2_fp : fe51ToFp y1z2 = fpMul (fe51ToFp ptA.Y) (fe51ToFp ptB.Z))
    (hy2z1_fp : fe51ToFp y2z1 = fpMul (fe51ToFp ptB.Y) (fe51ToFp ptA.Z))
    (hcX : cX = (natToLeBytes 32 (fe51ToFp x1z2) == natToLeBytes 32 (fe51ToFp x2z1)))
    (hcsp :
      CalleeSavedPreserved
        { rbOrig with
          x19 := ptrA, x20 := ptrB,
          x21 := if cX then 1#64 else 0#64,
          x22 := 19#64, x29 := rbOrig.sp - 288#64 + 224#64, sp := rbOrig.sp - 288#64 }
        rbMid)
    (hx1 : rbMid.x1 = (rbOrig.sp - 288#64 + 224#64) - 32#64)
    (hx8 : rbMid.x8 = (fe51WeakReduce y1z2.l0 y1z2.l1 y1z2.l2 y1z2.l3 y1z2.l4).l4)
    (hx9 : rbMid.x9 = (fe51WeakReduce y1z2.l0 y1z2.l1 y1z2.l2 y1z2.l3 y1z2.l4).l3)
    (hx10 :
      let r1 := fe51WeakReduce y1z2.l0 y1z2.l1 y1z2.l2 y1z2.l3 y1z2.l4
      let u0 := r1.l0 + fe51Quot r1 * 19#64
      let u1 := r1.l1 + (u0 >>> 51)
      rbMid.x10 = r1.l2 + (u1 >>> 51))
    (hx11 :
      let r1 := fe51WeakReduce y1z2.l0 y1z2.l1 y1z2.l2 y1z2.l3 y1z2.l4
      let u0 := r1.l0 + fe51Quot r1 * 19#64
      rbMid.x11 = r1.l1 + (u0 >>> 51))
    (hx13 :
      let r1 := fe51WeakReduce y1z2.l0 y1z2.l1 y1z2.l2 y1z2.l3 y1z2.l4
      rbMid.x13 = (r1.l0 + fe51Quot r1 * 19#64) >>> 32)
    (hx14 : rbMid.x14 = y2z1.l4)
    (hx15 : rbMid.x15 = y2z1.l0)
    (hx16 : rbMid.x16 = y2z1.l1)
    (hx17 :
      let r1 := fe51WeakReduce y1z2.l0 y1z2.l1 y1z2.l2 y1z2.l3 y1z2.l4
      let u0 := r1.l0 + fe51Quot r1 * 19#64
      rbMid.x17 = (r1.l1 + (u0 >>> 51)) >>> 5)
    (hx18 :
      let r1 := fe51WeakReduce y1z2.l0 y1z2.l1 y1z2.l2 y1z2.l3 y1z2.l4
      let u0 := r1.l0 + fe51Quot r1 * 19#64
      rbMid.x18 = (r1.l1 + (u0 >>> 51)) >>> 13)
    (hcteq : ∀ pA pB dA dB bsA bsB,
      AbiCallOk onExit
        (pl.callTarget ctEqAtom.id 0x640
          (.atom rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtomId 0))
        ctx (subtleCtEq32Spec pA pB dA dB bsA bsB))
    (hbb :
      AbiCallOk onExit
        (pl.callTarget ctEqAtom.id 0x65c
          (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
        ctx subtleBlackBoxU8Spec) :
    let sp := rbOrig.sp
    let r1 := fe51WeakReduce y1z2.l0 y1z2.l1 y1z2.l2 y1z2.l3 y1z2.l4
    let u0 := r1.l0 + fe51Quot r1 * 19#64
    let u1 := r1.l1 + (u0 >>> 51)
    Reaches onExit
      (pl.atomAddr ctEqAtom.id + 0x3f8#64)
      (ctx ∗
        regsOwn rbMid ∗
        ptsToUninit (sp - 288#64) 80 ∗
        fe51PtsTo (sp - 288#64 + 80#64) .full y1z2 ∗
        fe51PtsTo (sp - 288#64 + 120#64) .full y2z1 ∗
        ptsTo (sp - 288#64 + 160#64) .full [u0.truncate 8] ∗
        ptsTo (sp - 288#64 + 161#64) .full [(u0 >>> 8).truncate 8] ∗
        ptsTo (sp - 288#64 + 162#64) .full [(u0 >>> 16).truncate 8] ∗
        ptsTo (sp - 288#64 + 163#64) .full [(u0 >>> 24).truncate 8] ∗
        ptsToUninit (sp - 288#64 + 164#64) 1 ∗
        ptsTo (sp - 288#64 + 165#64) .full [(u0 >>> 40).truncate 8] ∗
        ptsTo (sp - 288#64 + 166#64) .full [(((u0 &&& mask51) >>> 48) ||| ((u1 &&& mask51) <<< 3)).truncate 8] ∗
        ptsToUninit (sp - 288#64 + 167#64) 25 ∗
        ptsToUninit (sp - 288#64 + 192#64) 32 ∗
        ptsTo (sp - 288#64 + 224#64) .full (Arm64.leBytes64 rbOrig.x29 ++ Arm64.leBytes64 rbOrig.x30) ∗
        ptsTo (sp - 288#64 + 240#64) .full (Arm64.leBytes64 rbOrig.x28) ∗
        ptsToUninit (sp - 288#64 + 248#64) 8 ∗
        ptsTo (sp - 288#64 + 256#64) .full (Arm64.leBytes64 rbOrig.x22 ++ Arm64.leBytes64 rbOrig.x21) ∗
        ptsTo (sp - 288#64 + 272#64) .full (Arm64.leBytes64 rbOrig.x20 ++ Arm64.leBytes64 rbOrig.x19) ∗
        ptsTo ptrA dqA (ed51Bytes ptA) ∗
        ptsTo ptrB dqB (ed51Bytes ptB) ∗
        StackBelow (sp - 288#64) 224)
      (fun pc' =>
        ⌜pc' = rbOrig.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rbOrig rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow sp 512 ∗
          ⌜rb'.x0 = if decide (P = Q) then 1#64 else 0#64⌝ ∗
          ptsTo ptrA dqA (ed51Bytes ptA) ∗
          ptsTo ptrB dqB (ed51Bytes ptB)) := by
  dsimp only at *
  let r1 := fe51WeakReduce y1z2.l0 y1z2.l1 y1z2.l2 y1z2.l3 y1z2.l4
  let u0 := r1.l0 + fe51Quot r1 * 19#64
  let u1 := r1.l1 + (u0 >>> 51)
  have hmid :
      rbMid =
        { rbMid with
          x1 := (rbOrig.sp - 288#64 + 224#64) - 32#64
          x8 := r1.l4, x9 := r1.l3, x10 := r1.l2 + (u1 >>> 51), x11 := u1
          x13 := u0 >>> 32, x14 := y2z1.l4, x15 := y2z1.l0, x16 := y2z1.l1
          x17 := u1 >>> 5, x18 := u1 >>> 13
          x19 := ptrA, x20 := ptrB,
          x21 := if cX then 1#64 else 0#64,
          x22 := 19#64, x29 := rbOrig.sp - 288#64 + 224#64, sp := rbOrig.sp - 288#64 } := by
    cases rbMid; cases hcsp; dsimp only [r1, u0, u1] at *; subst_vars; rfl
  rw [hmid]; clear hmid hx1 hx8 hx9 hx10 hx11 hx13 hx14 hx15 hx16 hx17 hx18
  obtain ⟨sp', hsp'⟩ : ∃ sp', rbOrig.sp - 288#64 = sp' := ⟨_, rfl⟩
  have hsp'_align : sp'.toNat % 16 = 0 := by
    rw [← hsp', BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 288 ≤ _; omega)]
    change (rbOrig.sp.toNat - 288) % 16 = 0; omega
  rw [hsp']
  conv => arg 3; dsimp only [fe51PtsTo]
  stack_frame split (sp' + 167#64)
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  apply reaches_with_subslice (idx := 8) hcode ctEqAtom_len ctEqBs3f8_eq; intro hseg
  sym_block
  (conv => arg 2; rw [shiftPl_pc_end]; dsimp only [Nat.reduceAdd]); clear hseg
  have hm51_lit : (2251799813685247#64 : BitVec 64) = mask51 := rfl
  simp only [hm51_lit, zext64_trunc32_19, umaddl_ushr51_19,
    hwByte12_ubfx_sym_eq, hwByte19_ubfx_sym_eq,
    hwByte25_ubfx_sym_eq, hwByte31_ubfx_sym_eq]
  have hc0 := fold_fe51Chunk0_off sp' 160 y1z2
  have hc1 := fold_fe51Chunk1_off sp' 160 y1z2
  have hc2 := fold_fe51Chunk2_off sp' 160 y1z2
  have hc3 := fold_fe51Chunk3_off sp' 160 y1z2
  have h4 := ptsTo_four_fe51Chunks_off sp' 160 y1z2 hy1z2_w
  dsimp only [fe51WeakReduce, fe51Quot, Nat.reduceAdd] at hc0 hc1 hc2 hc3 h4
  sep_rw [hc0, hc1, hc2, hc3]
  sep_rw [h4]
  clear hc0 hc1 hc2 hc3 h4
  subst hsp'
  let_regs rb534
  (conv in (regsOwn _) => change regsOwn rb534)
  refine Reaches.mono_pre ?_
    (edwards_ct_eq_from_534 hcode ptrA ptrB dqA dqB ptA ptB P Q rbOrig rb534 x1z2 x2z1 y1z2 y2z1 cX
      hVA hVB hsp_align hsp_bound hy2z1_w hx1z2_fp hx2z1_fp hy1z2_fp hy2z1_fp hcX
      ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcteq hbb)
  · dsimp only [fe51PtsTo, fe51WeakReduce, fe51Quot]
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
    sep_frame
  · cases hcsp
    exact
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := ‹_›
        x24_eq := ‹_›, x25_eq := ‹_›, x26_eq := ‹_›, x27_eq := ‹_›, x28_eq := ‹_›
        x29_eq := rfl, sp_eq := rfl, d8_eq := ‹_›, d9_eq := ‹_›, d10_eq := ‹_›
        d11_eq := ‹_›, d12_eq := ‹_›, d13_eq := ‹_›, d14_eq := ‹_›, d15_eq := ‹_› }

set_option maxHeartbeats 400000 in
private theorem edwards_ct_eq_from_354
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded ctEqAtom pl)
    (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (ptA ptB : Ed51Point) (P Q : EdPoint)
    (rbOrig rbMid : MachineRegs) (x1z2 x2z1 y1z2 y2z1 : Fe51) (cX : Bool)
    (hVA : Ed51Valid ptA P) (hVB : Ed51Valid ptB Q)
    (hsp_align : rbOrig.sp.toNat % 16 = 0) (hsp_bound : 288 ≤ rbOrig.sp.toNat)
    (hy1z2_w : Fe51Wide y1z2) (hy2z1_w : Fe51Wide y2z1)
    (hx1z2_fp : fe51ToFp x1z2 = fpMul (fe51ToFp ptA.X) (fe51ToFp ptB.Z))
    (hx2z1_fp : fe51ToFp x2z1 = fpMul (fe51ToFp ptB.X) (fe51ToFp ptA.Z))
    (hy1z2_fp : fe51ToFp y1z2 = fpMul (fe51ToFp ptA.Y) (fe51ToFp ptB.Z))
    (hy2z1_fp : fe51ToFp y2z1 = fpMul (fe51ToFp ptB.Y) (fe51ToFp ptA.Z))
    (hcX : cX = (natToLeBytes 32 (fe51ToFp x1z2) == natToLeBytes 32 (fe51ToFp x2z1)))
    (hcsp :
      CalleeSavedPreserved
        { rbOrig with
          x19 := ptrA, x20 := ptrB,
          x21 := if cX then 1#64 else 0#64,
          x22 := 19#64, x29 := rbOrig.sp - 288#64 + 224#64, sp := rbOrig.sp - 288#64 }
        rbMid)
    (hcteq : ∀ pA pB dA dB bsA bsB,
      AbiCallOk onExit
        (pl.callTarget ctEqAtom.id 0x640
          (.atom rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtomId 0))
        ctx (subtleCtEq32Spec pA pB dA dB bsA bsB))
    (hbb :
      AbiCallOk onExit
        (pl.callTarget ctEqAtom.id 0x65c
          (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
        ctx subtleBlackBoxU8Spec) :
    let sp := rbOrig.sp
    Reaches onExit
      (pl.atomAddr ctEqAtom.id + 0x354#64)
      (ctx ∗
        regsOwn rbMid ∗
        ptsToUninit (sp - 288#64) 80 ∗
        ptsTo (sp - 288#64 + 80#64) .full (Field51Base.fe51Bytes y1z2) ∗
        ptsTo (sp - 288#64 + 120#64) .full (Field51Base.fe51Bytes y2z1) ∗
        ptsToUninit (sp - 288#64 + 160#64) 32 ∗
        ptsToUninit (sp - 288#64 + 192#64) 32 ∗
        ptsTo (sp - 288#64 + 224#64) .full (Arm64.leBytes64 rbOrig.x29 ++ Arm64.leBytes64 rbOrig.x30) ∗
        ptsTo (sp - 288#64 + 240#64) .full (Arm64.leBytes64 rbOrig.x28) ∗
        ptsToUninit (sp - 288#64 + 248#64) 8 ∗
        ptsTo (sp - 288#64 + 256#64) .full (Arm64.leBytes64 rbOrig.x22 ++ Arm64.leBytes64 rbOrig.x21) ∗
        ptsTo (sp - 288#64 + 272#64) .full (Arm64.leBytes64 rbOrig.x20 ++ Arm64.leBytes64 rbOrig.x19) ∗
        ptsTo ptrA dqA (ed51Bytes ptA) ∗
        ptsTo ptrB dqB (ed51Bytes ptB) ∗
        StackBelow (sp - 288#64) 224)
      (fun pc' =>
        ⌜pc' = rbOrig.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rbOrig rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow sp 512 ∗
          ⌜rb'.x0 = if decide (P = Q) then 1#64 else 0#64⌝ ∗
          ptsTo ptrA dqA (ed51Bytes ptA) ∗
          ptsTo ptrB dqB (ed51Bytes ptB)) := by
  dsimp only
  have hmid :
      rbMid =
        { rbMid with
          x19 := ptrA, x20 := ptrB,
          x21 := if cX then 1#64 else 0#64,
          x22 := 19#64, x29 := rbOrig.sp - 288#64 + 224#64, sp := rbOrig.sp - 288#64 } := by
    cases rbMid; cases hcsp; dsimp only at *; subst_vars; rfl
  rw [hmid]; clear hmid
  obtain ⟨sp', hsp'⟩ : ∃ sp', rbOrig.sp - 288#64 = sp' := ⟨_, rfl⟩
  have hsp'_align : sp'.toNat % 16 = 0 := by
    rw [← hsp', BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 288 ≤ _; omega)]
    change (rbOrig.sp.toNat - 288) % 16 = 0; omega
  rw [hsp']
  conv =>
    arg 3
    rw [ptsTo_fe51Bytes_eq (sp' + 80#64) .full y1z2,
        ptsTo_fe51Bytes_eq (sp' + 120#64) .full y2z1]
    dsimp only [fe51PtsTo]
  stack_frame split (sp' + 160#64) [1, 1, 1, 1, 1, 1, 1, 25]
  simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  apply reaches_with_subslice (idx := 3) hcode ctEqAtom_len ctEqBs354_eq; intro hseg
  sym_block
  (conv => arg 2; rw [shiftPl_pc_end]; dsimp only [Nat.reduceAdd]); clear hseg
  have hm51_lit : (2251799813685247#64 : BitVec 64) = mask51 := rfl
  simp only [hm51_lit, zext64_trunc32_19, umaddl_ushr51_19, hwByte6_bfi_sym_eq]
  subst hsp'
  let_regs rb3f8
  (conv in (regsOwn _) => change regsOwn rb3f8)
  refine Reaches.mono_pre ?_
    (edwards_ct_eq_from_3f8 hcode ptrA ptrB dqA dqB ptA ptB P Q rbOrig rb3f8 x1z2 x2z1 y1z2 y2z1 cX
      hVA hVB hsp_align hsp_bound hy1z2_w hy2z1_w hx1z2_fp hx2z1_fp hy1z2_fp hy2z1_fp hcX
      ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcteq hbb)
  · dsimp only [fe51PtsTo, fe51WeakReduce, fe51Quot]
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
    sep_frame
  · cases hcsp
    exact
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := ‹_›
        x24_eq := ‹_›, x25_eq := ‹_›, x26_eq := ‹_›, x27_eq := ‹_›, x28_eq := ‹_›
        x29_eq := rfl, sp_eq := rfl, d8_eq := ‹_›, d9_eq := ‹_›, d10_eq := ‹_›
        d11_eq := ‹_›, d12_eq := ‹_›, d13_eq := ‹_›, d14_eq := ‹_›, d15_eq := ‹_› }

/-! ## 3. Stage 3a (`+0x330 .. +0x354`): `y1z2 = Y1*Z2` & `y2z1 = Y2*Z1` -/

set_option maxHeartbeats 400000 in
theorem edwards_ct_eq_from_330
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded ctEqAtom pl)
    (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (ptA ptB : Ed51Point) (P Q : EdPoint)
    (rbOrig rbMid : MachineRegs) (x1z2 x2z1 : Fe51)
    (hVA : Ed51Valid ptA P) (hVB : Ed51Valid ptB Q)
    (hbndA : ptrA.toNat + 160 ≤ 2 ^ 64) (hbndB : ptrB.toNat + 160 ≤ 2 ^ 64)
    (hsp_align : rbOrig.sp.toNat % 16 = 0) (hsp_bound : 288 ≤ rbOrig.sp.toNat)
    (hx1z2_fp : fe51ToFp x1z2 = fpMul (fe51ToFp ptA.X) (fe51ToFp ptB.Z))
    (hx2z1_fp : fe51ToFp x2z1 = fpMul (fe51ToFp ptB.X) (fe51ToFp ptA.Z))
    (hcsp :
      CalleeSavedPreserved
        { rbOrig with
          x19 := ptrA, x20 := ptrB, x22 := 19#64,
          x29 := rbOrig.sp - 288#64 + 224#64, sp := rbOrig.sp - 288#64 }
        rbMid)
    (hx0 :
      rbMid.x0 =
        if (natToLeBytes 32 (fe51ToFp x1z2) == natToLeBytes 32 (fe51ToFp x2z1)) then 1#64 else 0#64)
    (hmul : ∀ off, off ∈ edwardsCtEqCallOffsets → ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget ctEqAtom.id off
          (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b))
    (hcteq : ∀ pA pB dA dB bsA bsB,
      AbiCallOk onExit
        (pl.callTarget ctEqAtom.id 0x640
          (.atom rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtomId 0))
        ctx (subtleCtEq32Spec pA pB dA dB bsA bsB))
    (hbb :
      AbiCallOk onExit
        (pl.callTarget ctEqAtom.id 0x65c
          (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
        ctx subtleBlackBoxU8Spec) :
    let sp := rbOrig.sp
    Reaches onExit
      (pl.atomAddr ctEqAtom.id + 0x330#64)
      (ctx ∗
        regsOwn rbMid ∗
        ptsToUninit (sp - 288#64) 80 ∗
        ptsToUninit (sp - 288#64 + 80#64) 40 ∗
        ptsToUninit (sp - 288#64 + 120#64) 40 ∗
        ptsToUninit (sp - 288#64 + 160#64) 32 ∗
        ptsToUninit (sp - 288#64 + 192#64) 32 ∗
        ptsTo (sp - 288#64 + 224#64) .full (Arm64.leBytes64 rbOrig.x29 ++ Arm64.leBytes64 rbOrig.x30) ∗
        ptsTo (sp - 288#64 + 240#64) .full (Arm64.leBytes64 rbOrig.x28) ∗
        ptsToUninit (sp - 288#64 + 248#64) 8 ∗
        ptsTo (sp - 288#64 + 256#64) .full (Arm64.leBytes64 rbOrig.x22 ++ Arm64.leBytes64 rbOrig.x21) ∗
        ptsTo (sp - 288#64 + 272#64) .full (Arm64.leBytes64 rbOrig.x20 ++ Arm64.leBytes64 rbOrig.x19) ∗
        ed51PtsTo ptrA dqA ptA ∗
        ed51PtsTo ptrB dqB ptB ∗
        StackBelow (sp - 288#64) 224)
      (fun pc' =>
        ⌜pc' = rbOrig.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rbOrig rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow sp 512 ∗
          ⌜rb'.x0 = if decide (P = Q) then 1#64 else 0#64⌝ ∗
          ptsTo ptrA dqA (ed51Bytes ptA) ∗
          ptsTo ptrB dqB (ed51Bytes ptB)) := by
  dsimp only
  rcases hVA.1 with ⟨_hXA_t, hYA_t, hZA_t, _hTA_t⟩
  rcases hVB.1 with ⟨_hXB_t, hYB_t, hZB_t, _hTB_t⟩
  have hYA_w : Fe51Wide ptA.Y := hYA_t.toWide
  have hZA_w : Fe51Wide ptA.Z := hZA_t.toWide
  have hYB_w : Fe51Wide ptB.Y := hYB_t.toWide
  have hZB_w : Fe51Wide ptB.Z := hZB_t.toWide
  generalize hcX : (natToLeBytes 32 (fe51ToFp x1z2) == natToLeBytes 32 (fe51ToFp x2z1)) = cX at hx0
  have hmid :
      rbMid =
        { rbMid with
          x0 := if cX then 1#64 else 0#64
          x19 := ptrA, x20 := ptrB, x22 := 19#64,
          x29 := rbOrig.sp - 288#64 + 224#64, sp := rbOrig.sp - 288#64 } := by
    cases rbMid; cases hcsp; dsimp only at *; subst_vars; rfl
  rw [hmid]; clear hmid hx0
  conv => arg 3; dsimp only [ed51PtsTo]
  apply reaches_with_subslice (idx := 6) hcode ctEqAtom_len ctEqBs330_eq; intro hseg0
  sym_block
  (conv => arg 2; rw [shiftPl_pc_end]; dsimp only [Nat.reduceAdd]); clear hseg0
  (conv in (regsOwn _) => simp only [ct_mov32_zero_or, ct_zext32_ite, ct_mov32_ite])
  sym_call (hmul 0x340 (by decide) (rbOrig.sp - 288#64 + 80#64) (ptrA + 40#64) (ptrB + 80#64) dqA dqB ptA.Y ptB.Z)
  sym_open_inv as ⟨y1z2, hy1z2_t, hy1z2_fp⟩
  apply reaches_with_subslice (idx := 7) hcode ctEqAtom_len ctEqBs344_eq; intro hseg1
  sym_block
  (conv => arg 2; rw [shiftPl_pc_end]; dsimp only [Nat.reduceAdd]); clear hseg1
  (conv in (regsOwn _) => rw [fp_sub_104_eq (rbOrig.sp - 288#64)])
  sym_call (hmul 0x350 (by decide) (rbOrig.sp - 288#64 + 120#64) (ptrB + 40#64) (ptrA + 80#64) dqB dqA ptB.Y ptA.Z)
  sym_open_inv as ⟨y2z1, hy2z1_t, hy2z1_fp⟩
  let_regs rb354
  (conv in (regsOwn _) => change regsOwn rb354)
  refine Reaches.mono_pre (by rw [ptsTo_ed51Bytes_eq ptrA, ptsTo_ed51Bytes_eq ptrB]; dsimp only [ed51PtsTo]; sep_frame)
    (edwards_ct_eq_from_354 hcode ptrA ptrB dqA dqB ptA ptB P Q rbOrig rb354 x1z2 x2z1 y1z2 y2z1 cX
      hVA hVB hsp_align hsp_bound hy1z2_t.toWide hy2z1_t.toWide
      hx1z2_fp hx2z1_fp hy1z2_fp hy2z1_fp hcX.symm ?_ hcteq hbb)
  repeat cases ‹CalleeSavedPreserved _ _›
  dsimp only [rb354] at *
  refine
    { x19_eq := ?_, x20_eq := ?_, x21_eq := ?_, x22_eq := ?_, x23_eq := ?_
      x24_eq := ?_, x25_eq := ?_, x26_eq := ?_, x27_eq := ?_, x28_eq := ?_
      x29_eq := ?_, sp_eq := ?_, d8_eq := ?_, d9_eq := ?_, d10_eq := ?_
      d11_eq := ?_, d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;>
  first | rfl | (set_option linter.unusedSimpArgs false in
    simp only [*, ct_mov32_zero_or, ct_zext32_ite, ct_mov32_ite])

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompCtEqAux
