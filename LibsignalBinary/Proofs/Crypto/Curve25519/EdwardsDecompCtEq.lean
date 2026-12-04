/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompCtEqAux -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSimd
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSubslice
meta import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSubslice

/-!
# Verification of `<EdwardsPoint as ConstantTimeEq>::ct_eq` (`EdwardsDecompCtEq`)

Proves `0-sorry` `AbiCallOk` contracts `edwards_ct_eq_ctx_ok`, `edwards_ct_eq_atom_ok`, and
`edwards_ct_eq_sym_ok` for `<EdwardsPoint as ConstantTimeEq>::ct_eq` in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompCtEq

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiCallOk Reaches CalleeSavedPreserved
  regsOwn StackBelow ptsTo ptsToUninit sepExists ptsToUninit_add ptsTo_uninit_of_full
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Common (EdPoint fpMul natToLeBytes)
open LibsignalBinary.Generated.Crypto (
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtomId
  rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 fe51PtsTo Fe51Wide fe51ToFp fe51WeakReduce fe51Quot
  subtleBlackBoxU8Sym fe51MulSym ctEqCallOffsets
  subtleBlackBoxU8Spec subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30
  subtleCtEq32Spec subtleCtEq32Spec_frameX16 subtleCtEq32Spec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (
  subtle_black_box_u8_atom_ok subtle_ct_eq_32_atom_ok
  umaddl_ushr51_19 zext64_trunc32_19
  hwByte6_bfi_sym_eq hwByte12_ubfx_sym_eq hwByte19_ubfx_sym_eq
  hwByte25_ubfx_sym_eq hwByte31_ubfx_sym_eq
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSimd (
  bv64_add_lit ptsToUninit_32_split_off
  fold_fe51Chunk0_off fold_fe51Chunk1_off fold_fe51Chunk2_off fold_fe51Chunk3_off
  ptsTo_four_fe51Chunks_off
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSubslice (
  reaches_with_subslice shiftPl_pc_end
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes ed51PtsTo ptsTo_ed51Bytes_eq Ed51Valid edwardsCtEqSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec fe51MulSpec_frameX16 fe51MulSpec_frameX30 edwardsCtEqSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompCtEqAux (
  ctEqAtom ctEqAtom_len fp_sub_104_eq edwards_ct_eq_from_330
)

export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompCtEqAux (edwardsCtEqCallOffsets)

attribute [local simp]
  fe51MulSpec_frameX16 fe51MulSpec_frameX30
  subtleCtEq32Spec_frameX16 subtleCtEq32Spec_frameX30
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30

abbrev mulAtom :=
  rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
abbrev sliceCtEqAtom :=
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
abbrev bbAtom :=
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom

private def ctEqBs03c : List (BitVec 8) := slice_atom_bytes% ctEqAtom 60 484
private theorem ctEqBs03c_eq : ctEqBs03c = (ctEqAtom.bytes.drop 60).take 484 := by decide
private def ctEqBs220 : List (BitVec 8) := slice_atom_bytes% ctEqAtom 544 268
private theorem ctEqBs220_eq : ctEqBs220 = (ctEqAtom.bytes.drop 544).take 268 := by decide

/-! ## 1. Stages 1b–2 (`+0x03c .. +0x330`) -/

set_option maxHeartbeats 400000 in
private theorem edwards_ct_eq_from_220
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded ctEqAtom pl)
    (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (ptA ptB : Ed51Point) (P Q : EdPoint)
    (rbOrig rbMid : MachineRegs) (x1z2 x2z1 : Fe51)
    (hVA : Ed51Valid ptA P) (hVB : Ed51Valid ptB Q)
    (hbndA : ptrA.toNat + 160 ≤ 2 ^ 64) (hbndB : ptrB.toNat + 160 ≤ 2 ^ 64)
    (hsp_align : rbOrig.sp.toNat % 16 = 0) (hsp_bound : 288 ≤ rbOrig.sp.toNat)
    (hx2z1_w : Fe51Wide x2z1)
    (hx1z2_fp : fe51ToFp x1z2 = fpMul (fe51ToFp ptA.X) (fe51ToFp ptB.Z))
    (hx2z1_fp : fe51ToFp x2z1 = fpMul (fe51ToFp ptB.X) (fe51ToFp ptA.Z))
    (hcsp :
      CalleeSavedPreserved
        { rbOrig with
          x19 := ptrA, x20 := ptrB, x22 := 19#64,
          x29 := rbOrig.sp - 288#64 + 224#64, sp := rbOrig.sp - 288#64 }
        rbMid)
    (hx0 : rbMid.x0 = rbOrig.sp - 288#64 + 80#64)
    (hx1 : rbMid.x1 = (rbOrig.sp - 288#64 + 224#64) - 104#64)
    (hx8 : rbMid.x8 = (fe51WeakReduce x2z1.l0 x2z1.l1 x2z1.l2 x2z1.l3 x2z1.l4).l4)
    (hx9 : rbMid.x9 = (fe51WeakReduce x2z1.l0 x2z1.l1 x2z1.l2 x2z1.l3 x2z1.l4).l3)
    (hx10 : rbMid.x10 = (fe51WeakReduce x2z1.l0 x2z1.l1 x2z1.l2 x2z1.l3 x2z1.l4).l2)
    (hx11 :
      let r := fe51WeakReduce x2z1.l0 x2z1.l1 x2z1.l2 x2z1.l3 x2z1.l4
      let u0 := r.l0 + fe51Quot r * 19#64
      rbMid.x11 = r.l1 + (u0 >>> 51))
    (hx12 :
      let r := fe51WeakReduce x2z1.l0 x2z1.l1 x2z1.l2 x2z1.l3 x2z1.l4
      rbMid.x12 = r.l0 + fe51Quot r * 19#64)
    (hx13 :
      let r := fe51WeakReduce x2z1.l0 x2z1.l1 x2z1.l2 x2z1.l3 x2z1.l4
      rbMid.x13 = (r.l0 + fe51Quot r * 19#64) >>> 8)
    (hx14 :
      let r := fe51WeakReduce x2z1.l0 x2z1.l1 x2z1.l2 x2z1.l3 x2z1.l4
      rbMid.x14 = (r.l0 + fe51Quot r * 19#64) >>> 16)
    (hx15 :
      let r := fe51WeakReduce x2z1.l0 x2z1.l1 x2z1.l2 x2z1.l3 x2z1.l4
      rbMid.x15 = (r.l0 + fe51Quot r * 19#64) >>> 48)
    (hmul : ∀ off, off ∈ edwardsCtEqCallOffsets → ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget ctEqAtom.id off
          (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b))
    (hcteq : ∀ off, off ∈ edwardsCtEqCallOffsets → ∀ pA pB dA dB bsA bsB,
      AbiCallOk onExit
        (pl.callTarget ctEqAtom.id off
          (.atom rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtomId 0))
        ctx (subtleCtEq32Spec pA pB dA dB bsA bsB))
    (hbb :
      AbiCallOk onExit
        (pl.callTarget ctEqAtom.id 0x65c
          (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
        ctx subtleBlackBoxU8Spec) :
    let sp := rbOrig.sp
    Reaches onExit
      (pl.atomAddr ctEqAtom.id + 0x220#64)
      (ctx ∗
        regsOwn rbMid ∗
        fe51PtsTo (sp - 288#64) .full x1z2 ∗
        fe51PtsTo (sp - 288#64 + 40#64) .full x2z1 ∗
        ptsTo (sp - 288#64 + 80#64) .full (natToLeBytes 32 (fe51ToFp x1z2)) ∗
        ptsToUninit (sp - 288#64 + 112#64) 8 ∗
        ptsToUninit (sp - 288#64 + 120#64) 32 ∗
        ptsToUninit (sp - 288#64 + 152#64) 8 ∗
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
  dsimp only at *
  rw [fp_sub_104_eq] at hx1
  let r := fe51WeakReduce x2z1.l0 x2z1.l1 x2z1.l2 x2z1.l3 x2z1.l4
  let u0 := r.l0 + fe51Quot r * 19#64
  have hmid :
      rbMid =
        { rbMid with
          x0 := rbOrig.sp - 288#64 + 80#64
          x1 := rbOrig.sp - 288#64 + 120#64
          x8 := r.l4, x9 := r.l3, x10 := r.l2
          x11 := r.l1 + (u0 >>> 51)
          x12 := u0, x13 := u0 >>> 8, x14 := u0 >>> 16, x15 := u0 >>> 48
          x19 := ptrA, x20 := ptrB, x22 := 19#64,
          x29 := rbOrig.sp - 288#64 + 224#64, sp := rbOrig.sp - 288#64 } := by
    cases rbMid; cases hcsp; dsimp only [r, u0] at *; subst_vars; rfl
  rw [hmid]; clear hmid hx0 hx1 hx8 hx9 hx10 hx11 hx12 hx13 hx14 hx15
  obtain ⟨sp', hsp'⟩ : ∃ sp', rbOrig.sp - 288#64 = sp' := ⟨_, rfl⟩
  have hsp'_align : sp'.toNat % 16 = 0 := by
    rw [← hsp', BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 288 ≤ _; omega)]
    change (rbOrig.sp.toNat - 288) % 16 = 0; omega
  rw [hsp']
  conv => arg 3; rw [ptsToUninit_32_split_off sp' 120]; dsimp only [Nat.reduceAdd]
  apply reaches_with_subslice (idx := 2) hcode ctEqAtom_len ctEqBs220_eq; intro hseg
  sym_block
  (conv => arg 2; rw [shiftPl_pc_end]; dsimp only [Nat.reduceAdd]); clear hseg
  simp only [hwByte6_bfi_sym_eq, hwByte12_ubfx_sym_eq, hwByte19_ubfx_sym_eq,
    hwByte25_ubfx_sym_eq, hwByte31_ubfx_sym_eq]
  have hc0 := fold_fe51Chunk0_off sp' 120 x2z1
  have hc1 := fold_fe51Chunk1_off sp' 120 x2z1
  have hc2 := fold_fe51Chunk2_off sp' 120 x2z1
  have hc3 := fold_fe51Chunk3_off sp' 120 x2z1
  have h4 := ptsTo_four_fe51Chunks_off sp' 120 x2z1 hx2z1_w
  dsimp only [fe51WeakReduce, fe51Quot, Nat.reduceAdd] at hc0 hc1 hc2 hc3 h4
  sep_rw [hc0, hc1, hc2, hc3]
  sep_rw [h4]
  subst hsp'
  have hb80 : (rbOrig.sp - 288#64 + 80#64).toNat + 32 ≤ 2 ^ 64 := by
    have := rbOrig.sp.isLt
    rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 288 ≤ _; omega)]
    change ((rbOrig.sp.toNat - 288 + 80) % 18446744073709551616) + 32 ≤ 18446744073709551616; omega
  have hb120 : (rbOrig.sp - 288#64 + 120#64).toNat + 32 ≤ 2 ^ 64 := by
    have := rbOrig.sp.isLt
    rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 288 ≤ _; omega)]
    change ((rbOrig.sp.toNat - 288 + 120) % 18446744073709551616) + 32 ≤ 18446744073709551616; omega
  have hlA : (natToLeBytes 32 (fe51ToFp x1z2)).length = 32 := by simp [natToLeBytes]
  have hlB : (natToLeBytes 32 (fe51ToFp x2z1)).length = 32 := by simp [natToLeBytes]
  generalize hbsA : natToLeBytes 32 (fe51ToFp x1z2) = bsA at hlA ⊢
  generalize hbsB : natToLeBytes 32 (fe51ToFp x2z1) = bsB at hlB ⊢
  sym_call (hcteq 0x32c (by decide) (rbOrig.sp - 288#64 + 80#64) (rbOrig.sp - 288#64 + 120#64) .full .full bsA bsB)
  sym_open_inv as ⟨hx0_ct⟩
  sep_rw [← Field51Base.ptsTo_fe51Bytes_eq (rbOrig.sp - 288#64) .full x1z2,
          ← Field51Base.ptsTo_fe51Bytes_eq (rbOrig.sp - 288#64 + 40#64) .full x2z1]
  sep_rw [ptsTo_uninit_of_full (rbOrig.sp - 288#64) (Field51Base.fe51Bytes x1z2),
          ptsTo_uninit_of_full (rbOrig.sp - 288#64 + 40#64) (Field51Base.fe51Bytes x2z1),
          ptsTo_uninit_of_full (rbOrig.sp - 288#64 + 80#64) bsA,
          ptsTo_uninit_of_full (rbOrig.sp - 288#64 + 120#64) bsB]
  rw [hlA, hlB, Field51Base.length_fe51Bytes]
  subst hbsA hbsB
  have hm0 :
      (ptsToUninit (rbOrig.sp - 288#64) 40 ∗ ptsToUninit (rbOrig.sp - 288#64 + 40#64) 40) =
        ptsToUninit (rbOrig.sp - 288#64) 80 :=
    (ptsToUninit_add (addr := rbOrig.sp - 288#64) (m := 40) (n := 40) (by decide)).symm
  have hm80 :
      (ptsToUninit (rbOrig.sp - 288#64 + 80#64) 32 ∗ ptsToUninit (rbOrig.sp - 288#64 + 112#64) 8) =
        ptsToUninit (rbOrig.sp - 288#64 + 80#64) 40 := by
    rw [ptsToUninit_add (addr := rbOrig.sp - 288#64 + 80#64) (m := 32) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  have hm120 :
      (ptsToUninit (rbOrig.sp - 288#64 + 120#64) 32 ∗ ptsToUninit (rbOrig.sp - 288#64 + 152#64) 8) =
        ptsToUninit (rbOrig.sp - 288#64 + 120#64) 40 := by
    rw [ptsToUninit_add (addr := rbOrig.sp - 288#64 + 120#64) (m := 32) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  sep_rw [hm0, hm80, hm120]
  let_regs rb330
  (conv in (regsOwn _) => change regsOwn rb330)
  refine Reaches.mono_pre (by sep_frame)
    (edwards_ct_eq_from_330 hcode ptrA ptrB dqA dqB ptA ptB P Q rbOrig rb330 x1z2 x2z1
      hVA hVB hbndA hbndB hsp_align hsp_bound hx1z2_fp hx2z1_fp
      ?_ hx0_ct hmul (hcteq 0x640 (by decide)) hbb)
  repeat cases ‹CalleeSavedPreserved _ _›
  refine
    { x19_eq := ?_, x20_eq := ?_, x21_eq := ?_, x22_eq := ?_, x23_eq := ?_
      x24_eq := ?_, x25_eq := ?_, x26_eq := ?_, x27_eq := ?_, x28_eq := ?_
      x29_eq := ?_, sp_eq := ?_, d8_eq := ?_, d9_eq := ?_, d10_eq := ?_
      d11_eq := ?_, d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;>
  first | rfl | (dsimp only; first | assumption | exact Eq.trans ‹_› ‹_›)

set_option maxHeartbeats 400000 in
private theorem edwards_ct_eq_from_03c
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded ctEqAtom pl)
    (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (ptA ptB : Ed51Point) (P Q : EdPoint)
    (rbOrig rbMid : MachineRegs) (x1z2 x2z1 : Fe51)
    (hVA : Ed51Valid ptA P) (hVB : Ed51Valid ptB Q)
    (hbndA : ptrA.toNat + 160 ≤ 2 ^ 64) (hbndB : ptrB.toNat + 160 ≤ 2 ^ 64)
    (hsp_align : rbOrig.sp.toNat % 16 = 0) (hsp_bound : 288 ≤ rbOrig.sp.toNat)
    (hx1z2_w : Fe51Wide x1z2) (hx2z1_w : Fe51Wide x2z1)
    (hx1z2_fp : fe51ToFp x1z2 = fpMul (fe51ToFp ptA.X) (fe51ToFp ptB.Z))
    (hx2z1_fp : fe51ToFp x2z1 = fpMul (fe51ToFp ptB.X) (fe51ToFp ptA.Z))
    (hcsp :
      CalleeSavedPreserved
        { rbOrig with
          x19 := ptrA, x20 := ptrB,
          x29 := rbOrig.sp - 288#64 + 224#64, sp := rbOrig.sp - 288#64 }
        rbMid)
    (hmul : ∀ off, off ∈ edwardsCtEqCallOffsets → ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget ctEqAtom.id off
          (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b))
    (hcteq : ∀ off, off ∈ edwardsCtEqCallOffsets → ∀ pA pB dA dB bsA bsB,
      AbiCallOk onExit
        (pl.callTarget ctEqAtom.id off
          (.atom rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtomId 0))
        ctx (subtleCtEq32Spec pA pB dA dB bsA bsB))
    (hbb :
      AbiCallOk onExit
        (pl.callTarget ctEqAtom.id 0x65c
          (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
        ctx subtleBlackBoxU8Spec) :
    let sp := rbOrig.sp
    Reaches onExit
      (pl.atomAddr ctEqAtom.id + 0x03c#64)
      (ctx ∗
        regsOwn rbMid ∗
        ptsTo (sp - 288#64) .full (Field51Base.fe51Bytes x1z2) ∗
        ptsTo (sp - 288#64 + 40#64) .full (Field51Base.fe51Bytes x2z1) ∗
        ptsToUninit (sp - 288#64 + 80#64) 32 ∗
        ptsToUninit (sp - 288#64 + 112#64) 8 ∗
        ptsToUninit (sp - 288#64 + 120#64) 32 ∗
        ptsToUninit (sp - 288#64 + 152#64) 8 ∗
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
  have hmid :
      rbMid =
        { rbMid with
          x19 := ptrA, x20 := ptrB,
          x29 := rbOrig.sp - 288#64 + 224#64, sp := rbOrig.sp - 288#64 } := by
    cases rbMid; cases hcsp; dsimp only at *; subst_vars; rfl
  rw [hmid]; clear hmid
  obtain ⟨sp', hsp'⟩ : ∃ sp', rbOrig.sp - 288#64 = sp' := ⟨_, rfl⟩
  have hsp'_align : sp'.toNat % 16 = 0 := by
    rw [← hsp', BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 288 ≤ _; omega)]
    change (rbOrig.sp.toNat - 288) % 16 = 0; omega
  rw [hsp']
  conv =>
    arg 3
    rw [Field51Base.ptsTo_fe51Bytes_eq sp' .full x1z2,
        Field51Base.ptsTo_fe51Bytes_eq (sp' + 40#64) .full x2z1,
        ptsToUninit_32_split_off sp' 80]
    dsimp only [fe51PtsTo, Nat.reduceAdd]
  apply reaches_with_subslice (idx := 1) hcode ctEqAtom_len ctEqBs03c_eq; intro hseg
  sym_block
  (conv => arg 2; rw [shiftPl_pc_end]; dsimp only [Nat.reduceAdd]); clear hseg
  have hm51_lit : (2251799813685247#64 : BitVec 64) = mask51 := rfl
  simp only [hm51_lit, zext64_trunc32_19, umaddl_ushr51_19,
    hwByte6_bfi_sym_eq, hwByte12_ubfx_sym_eq, hwByte19_ubfx_sym_eq,
    hwByte25_ubfx_sym_eq, hwByte31_ubfx_sym_eq]
  have hc0 := fold_fe51Chunk0_off sp' 80 x1z2
  have hc1 := fold_fe51Chunk1_off sp' 80 x1z2
  have hc2 := fold_fe51Chunk2_off sp' 80 x1z2
  have hc3 := fold_fe51Chunk3_off sp' 80 x1z2
  have h4 := ptsTo_four_fe51Chunks_off sp' 80 x1z2 hx1z2_w
  dsimp only [fe51WeakReduce, fe51Quot, Nat.reduceAdd] at hc0 hc1 hc2 hc3 h4
  sep_rw [hc0, hc1, hc2, hc3]
  sep_rw [h4]
  subst hsp'
  let_regs rb220
  (conv in (regsOwn _) => change regsOwn rb220)
  refine Reaches.mono_pre ?_
    (edwards_ct_eq_from_220 hcode ptrA ptrB dqA dqB ptA ptB P Q rbOrig rb220 x1z2 x2z1
      hVA hVB hbndA hbndB hsp_align hsp_bound hx2z1_w hx1z2_fp hx2z1_fp
      ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hmul hcteq hbb)
  · dsimp only [fe51PtsTo, ed51PtsTo]
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
    sep_frame
  · cases hcsp
    exact
      { x19_eq := rfl, x20_eq := rfl, x21_eq := ‹_›, x22_eq := rfl, x23_eq := ‹_›
        x24_eq := ‹_›, x25_eq := ‹_›, x26_eq := ‹_›, x27_eq := ‹_›, x28_eq := ‹_›
        x29_eq := rfl, sp_eq := rfl, d8_eq := ‹_›, d9_eq := ‹_›, d10_eq := ‹_›
        d11_eq := ‹_›, d12_eq := ‹_›, d13_eq := ‹_›, d14_eq := ‹_›, d15_eq := ‹_› }

/-! ## 2. Public `AbiCallOk` Contracts (`edwards_ct_eq_ctx_ok`, `edwards_ct_eq_atom_ok`, `edwards_ct_eq_sym_ok`) -/

set_option maxHeartbeats 400000 in
/-- Persistent-context `AbiCallOk` contract for `<EdwardsPoint as ConstantTimeEq>::ct_eq`. -/
theorem edwards_ct_eq_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (ptA ptB : Ed51Point) (P Q : EdPoint)
    (hcode : ctx ⊢ CodeAtomLoaded ctEqAtom pl)
    (hven_ct_eq :
      ∀ off ∈ edwardsCtEqCallOffsets, pl.veneerAt ctEqAtom.id off = none)
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hct_eq_ok : ∀ pA pB dA dB bsA bsB,
      AbiCallOk onExit
        (pl.atomAddr rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id)
        ctx (subtleCtEq32Spec pA pB dA dB bsA bsB))
    (hbb_ok : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit (pl.atomAddr ctEqAtom.id) ctx (edwardsCtEqSpec ptrA ptrB dqA dqB ptA ptB P Q) := by
  have hmul (off : Nat) (hm : off ∈ edwardsCtEqCallOffsets)
      (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51) :
      AbiCallOk onExit
        (pl.callTarget ctEqAtom.id off
          (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b) := by
    have hv := hven_ct_eq off hm
    unfold LinkPlacement.callTarget LinkPlacement.targetBase
    rw [hv]; dsimp only [Option.getD]; exact hmul_ok dst pA pB dA dB a b
  have hcteq (off : Nat) (hm : off ∈ edwardsCtEqCallOffsets)
      (pA pB : BitVec 64) (dA dB : Dfrac) (bsA bsB : List (BitVec 8)) :
      AbiCallOk onExit
        (pl.callTarget ctEqAtom.id off
          (.atom rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtomId 0))
        ctx (subtleCtEq32Spec pA pB dA dB bsA bsB) := by
    have hv := hven_ct_eq off hm
    unfold LinkPlacement.callTarget LinkPlacement.targetBase
    rw [hv]; dsimp only [Option.getD]; simp only [BitVec.add_zero]
    exact hct_eq_ok pA pB dA dB bsA bsB
  have hbb :
      AbiCallOk onExit
        (pl.callTarget ctEqAtom.id 0x65c
          (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
        ctx subtleBlackBoxU8Spec := by
    have hv := hven_ct_eq 0x65c (by decide)
    unfold LinkPlacement.callTarget LinkPlacement.targetBase
    rw [hv]; dsimp only [Option.getD]; exact hbb_ok
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [edwardsCtEqSpec]
  sym_open_inv as ⟨hx0, hx1, hVA, hVB, hbndA, hbndB⟩
  rcases hVA.1 with ⟨hXA_t, _hYA_t, hZA_t, _hTA_t⟩
  rcases hVB.1 with ⟨hXB_t, _hYB_t, hZB_t, _hTB_t⟩
  have hXA_w : Fe51Wide ptA.X := hXA_t.toWide
  have hZA_w : Fe51Wide ptA.Z := hZA_t.toWide
  have hXB_w : Fe51Wide ptB.X := hXB_t.toWide
  have hZB_w : Fe51Wide ptB.Z := hZB_t.toWide
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pstate, fpsr, simd⟩
  dsimp only at hx0 hx1 hsp
  subst x0 x1
  let rbOrig : MachineRegs :=
    ⟨ptrA, ptrB, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
     x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pstate, fpsr, simd⟩
  conv => arg 3; rw [ptsTo_ed51Bytes_eq ptrA, ptsTo_ed51Bytes_eq ptrB]; dsimp only [ed51PtsTo]
  sym_stack_alloc 288
  have h40_32_8 (ptr : BitVec 64) :
      ptsToUninit ptr 40 = (ptsToUninit ptr 32 ∗ ptsToUninit (ptr + 32#64) 8) :=
    ptsToUninit_add (m := 32) (n := 8) (by decide)
  stack_frame split (sp - 288#64) [40, 40, 32, 8, 32, 8, 32, 32, 16, 8, 8, 16, 16]
  sym_block
  sym_call (hmul 0x28 (by decide) (sp - 288#64) ptrA (ptrB + 80#64) dqA dqB ptA.X ptB.Z)
  sym_open_inv as ⟨x1z2, hx1z2_t, hx1z2_fp⟩
  sym_block
  sym_call (hmul 0x38 (by decide) (sp - 288#64 + 40#64) ptrB (ptrA + 80#64) dqB dqA ptB.X ptA.Z)
  sym_open_inv as ⟨x2z1, hx2z1_t, hx2z1_fp⟩
  let_regs rb03c
  (conv in (regsOwn _) => change regsOwn rb03c)
  refine Reaches.mono_pre ?_
    (edwards_ct_eq_from_03c hcode ptrA ptrB dqA dqB ptA ptB P Q rbOrig rb03c x1z2 x2z1
      hVA hVB hbndA hbndB hsp hsp_bound hx1z2_t.toWide hx2z1_t.toWide hx1z2_fp hx2z1_fp
      ?_ hmul hcteq hbb)
  · dsimp only [rbOrig, ed51PtsTo]; sep_frame
  · repeat cases ‹CalleeSavedPreserved _ _›
    dsimp only [rbOrig, rb03c] at *
    refine
      { x19_eq := ?_, x20_eq := ?_, x21_eq := ?_, x22_eq := ?_, x23_eq := ?_
        x24_eq := ?_, x25_eq := ?_, x26_eq := ?_, x27_eq := ?_, x28_eq := ?_
        x29_eq := ?_, sp_eq := ?_, d8_eq := ?_, d9_eq := ?_, d10_eq := ?_
        d11_eq := ?_, d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;>
    first | rfl | (dsimp only; first | assumption | exact Eq.trans ‹_› ‹_›)

/-- Standalone concrete `CodeAtomLoaded` `AbiCallOk` contract for `<EdwardsPoint as ConstantTimeEq>::ct_eq`. -/
theorem edwards_ct_eq_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (ptA ptB : Ed51Point) (P Q : EdPoint)
    (hven_ct_eq : ∀ off ∈ edwardsCtEqCallOffsets, pl.veneerAt ctEqAtom.id off = none)
    (hven_slice_ct_eq : ∀ off ∈ ctEqCallOffsets, pl.veneerAt sliceCtEqAtom.id off = none)
    (hsym_bb : pl.symAddr subtleBlackBoxU8Sym = pl.atomAddr bbAtom.id)
    (hmul_ok : ∀ outPtr pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) (CodeAtomLoaded mulAtom pl)
        (fe51MulSpec outPtr pA pB dA dB a b)) :
    AbiCallOk onExit (pl.atomAddr ctEqAtom.id)
      (CodeAtomLoaded ctEqAtom pl ∗ CodeAtomLoaded mulAtom pl ∗
        CodeAtomLoaded sliceCtEqAtom pl ∗ CodeAtomLoaded bbAtom pl)
      (edwardsCtEqSpec ptrA ptrB dqA dqB ptA ptB P Q) := by
  refine edwards_ct_eq_ctx_ok ptrA ptrB dqA dqB ptA ptB P Q
    (by sep_frame) hven_ct_eq
    (fun dst pA pB dA dB a b => AbiCallOk.mono_ctx (by sep_frame) (hmul_ok dst pA pB dA dB a b))
    (fun pA pB dA dB bsA bsB =>
      AbiCallOk.mono_ctx (by sep_frame)
        (subtle_ct_eq_32_atom_ok onExit pl pA pB dA dB bsA bsB hven_slice_ct_eq hsym_bb))
    (by rw [hsym_bb]; exact AbiCallOk.mono_ctx (by sep_frame) (subtle_black_box_u8_atom_ok onExit pl))

theorem edwards_ct_eq_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (ptA ptB : Ed51Point) (P Q : EdPoint)
    (hsym_ct_eq : pl.symAddr edwardsCtEqSym = pl.atomAddr ctEqAtom.id)
    (hven_ct_eq : ∀ off ∈ edwardsCtEqCallOffsets, pl.veneerAt ctEqAtom.id off = none)
    (hven_slice_ct_eq : ∀ off ∈ ctEqCallOffsets, pl.veneerAt sliceCtEqAtom.id off = none)
    (hsym_bb : pl.symAddr subtleBlackBoxU8Sym = pl.atomAddr bbAtom.id)
    (hmul_ok : ∀ outPtr pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) (CodeAtomLoaded mulAtom pl)
        (fe51MulSpec outPtr pA pB dA dB a b)) :
    AbiCallOk onExit (pl.symAddr edwardsCtEqSym)
      (CodeAtomLoaded ctEqAtom pl ∗ CodeAtomLoaded mulAtom pl ∗
        CodeAtomLoaded sliceCtEqAtom pl ∗ CodeAtomLoaded bbAtom pl)
      (edwardsCtEqSpec ptrA ptrB dqA dqB ptA ptB P Q) := by
  rw [hsym_ct_eq]
  exact edwards_ct_eq_atom_ok onExit pl ptrA ptrB dqA dqB ptA ptB P Q
    hven_ct_eq hven_slice_ct_eq hsym_bb hmul_ok

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompCtEq
