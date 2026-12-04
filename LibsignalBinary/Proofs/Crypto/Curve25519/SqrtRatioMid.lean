/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioAux -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSimd
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSubslice
meta import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSubslice

/-!
# Stage 3 (`+0x56c .. +0x88c`) for `FieldElement51::sqrt_ratio_i` (`SqrtRatioMid`)

Proves the `-u * sqrt(-1)` candidate product, byte encoding, and third `ct_eq` stage
(`+0x56c .. +0x88c`) of `FieldElement51::sqrt_ratio_i` in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMid

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiCallOk Reaches CalleeSavedPreserved
  Entails regsOwn StackBelow ptsTo ptsToUninit ptsToU32 ptsToU64
  sepConj_mono sepConj_mono_right pers_dup ptsToUninit_add ptsTo_uninit_of_full
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (p25519 fpMul fpSq fpNeg fpPow sqrtM1 natToLeBytes)
open LibsignalBinary.Generated.Crypto (
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtomId
  lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom
  cst16_off140Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 fe51Bytes fe51ToFp Fe51Tight Fe51Wide fe51WeakReduce fe51Quot
  fe51SqrtM1 fe51SqrtM1_tight fe51ToFp_sqrtM1
  sqrtRatioICallOffsets
  subtleBlackBoxU8Spec subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30
  subtleCtEq32Spec subtleCtEq32Spec_frameX16 subtleCtEq32Spec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (
  umaddl_ushr51_19 zext64_trunc32_19
  hwByte6_bfi_sym_eq hwByte12_ubfx_sym_eq hwByte19_ubfx_sym_eq
  hwByte25_ubfx_sym_eq hwByte31_ubfx_sym_eq
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath (
  roData_fe51SqrtM1 fe51Bytes_ptsToU128_lo
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSimd (
  bv64_add_lit ptsToUninit_32_split_off
  fold_fe51Chunk0_off fold_fe51Chunk1_off fold_fe51Chunk2_off fold_fe51Chunk3_off
  ptsTo_four_fe51Chunks_off
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSubslice (
  reaches_with_subslice shiftPl_pc_end
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec fe51MulSpec_frameX16 fe51MulSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioAux (
  sqrtAtom sqrtAtom_len sqrtRatioPost sqrtSavedRegs
  sqrt_fp_sub96 sqrt_fp_sub144 sqrt_fp_sub224
  ct_mov32_zero_or ct_zext32_ite ct_mov32_ite
  sqrt_ratio_from_88c
)

attribute [local simp]
  fe51MulSpec_frameX16 fe51MulSpec_frameX30
  subtleCtEq32Spec_frameX16 subtleCtEq32Spec_frameX30
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30

set_option allowUnsafeReducibility true
attribute [local irreducible] p25519 fpNeg fpMul fpSq fpPow sqrtM1 fe51ToFp

private def sqrtBs574 : List (BitVec 8) := slice_atom_bytes% sqrtAtom 1396 28
private theorem sqrtBs574_eq : sqrtBs574 = (sqrtAtom.bytes.drop 1396).take 28 := by decide

private def sqrtBs594a : List (BitVec 8) := slice_atom_bytes% sqrtAtom 1428 244
private theorem sqrtBs594a_eq : sqrtBs594a = (sqrtAtom.bytes.drop 1428).take 244 := by decide
private def sqrtBs594b : List (BitVec 8) := slice_atom_bytes% sqrtAtom 1672 244
private theorem sqrtBs594b_eq : sqrtBs594b = (sqrtAtom.bytes.drop 1672).take 244 := by decide

private def sqrtBs77c : List (BitVec 8) := slice_atom_bytes% sqrtAtom 1916 268
private theorem sqrtBs77c_eq : sqrtBs77c = (sqrtAtom.bytes.drop 1916).take 268 := by decide

/-! ## 1. Stage 3b (`+0x77c .. +0x88c`): `neg_u_i.to_bytes()` & Third `ct_eq` -/

set_option maxHeartbeats 400000 in
private theorem sqrt_ratio_from_77c
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded sqrtAtom pl)
    (hro_cst140 : ctx ⊢ RODataAtomLoaded cst16_off140Atom pl)
    (outPtr uPtr vPtr : BitVec 64) (dqU dqV : Dfrac) (u v r0 check neg_u_i : Fe51)
    (c1 c2 : Bool) (rbOrig rbMid : MachineRegs)
    (hout_bnd : outPtr.toNat + 48 ≤ 2 ^ 64)
    (hsp_align : rbOrig.sp.toNat % 16 = 0) (hsp_bound : 720 ≤ rbOrig.sp.toNat)
    (hro_sqrt_bnd : (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id).toNat + 40 ≤ 2 ^ 48)
    (hr0_t : Fe51Tight r0) (hneg_u_i_w : Fe51Wide neg_u_i)
    (hr0_eq :
      fe51ToFp r0 =
        fpMul (fpMul (fe51ToFp u) (fpMul (fpSq (fe51ToFp v)) (fe51ToFp v)))
          (fpPow (fpMul (fe51ToFp u)
            (fpMul (fpSq (fpMul (fpSq (fe51ToFp v)) (fe51ToFp v))) (fe51ToFp v)))
            ((p25519 - 5) / 8)))
    (hchk_fp : fe51ToFp check = fpMul (fe51ToFp v) (fpSq (fe51ToFp r0)))
    (hneg_u_i_fp : fe51ToFp neg_u_i = fpMul (fpNeg (fe51ToFp u)) sqrtM1)
    (hc1 : c1 = (natToLeBytes 32 (fpMul (fe51ToFp v) (fpSq (fe51ToFp r0))) == natToLeBytes 32 (fe51ToFp u)))
    (hc2 : c2 = (natToLeBytes 32 (fpMul (fe51ToFp v) (fpSq (fe51ToFp r0))) == natToLeBytes 32 (fpNeg (fe51ToFp u))))
    (hcsp :
      CalleeSavedPreserved
        { rbOrig with
          x19 := rbMid.x19, x20 := rbMid.x20,
          x21 := if c2 then 1#64 else 0#64,
          x22 := pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id,
          x23 := rbMid.x23, x24 := 19#64,
          x25 := rbMid.x25, x26 := rbMid.x26, x27 := rbMid.x27, x28 := rbMid.x28,
          x29 := rbOrig.sp - 720#64 + 624#64, sp := rbOrig.sp - 720#64 }
        rbMid)
    (hx0 : rbMid.x0 = rbOrig.sp - 720#64 + 360#64)
    (hx1 : rbMid.x1 = rbOrig.sp - 720#64 + 400#64)
    (hx8 : rbMid.x8 = (fe51WeakReduce neg_u_i.l0 neg_u_i.l1 neg_u_i.l2 neg_u_i.l3 neg_u_i.l4).l4)
    (hx9 : rbMid.x9 = (fe51WeakReduce neg_u_i.l0 neg_u_i.l1 neg_u_i.l2 neg_u_i.l3 neg_u_i.l4).l3)
    (hx10 : rbMid.x10 = (fe51WeakReduce neg_u_i.l0 neg_u_i.l1 neg_u_i.l2 neg_u_i.l3 neg_u_i.l4).l2)
    (hx11 :
      let r := fe51WeakReduce neg_u_i.l0 neg_u_i.l1 neg_u_i.l2 neg_u_i.l3 neg_u_i.l4
      let u0 := r.l0 + fe51Quot r * 19#64
      rbMid.x11 = r.l1 + (u0 >>> 51))
    (hx12 :
      let r := fe51WeakReduce neg_u_i.l0 neg_u_i.l1 neg_u_i.l2 neg_u_i.l3 neg_u_i.l4
      rbMid.x12 = r.l0 + fe51Quot r * 19#64)
    (hx13 :
      let r := fe51WeakReduce neg_u_i.l0 neg_u_i.l1 neg_u_i.l2 neg_u_i.l3 neg_u_i.l4
      rbMid.x13 = (r.l0 + fe51Quot r * 19#64) >>> 8)
    (hx14 :
      let r := fe51WeakReduce neg_u_i.l0 neg_u_i.l1 neg_u_i.l2 neg_u_i.l3 neg_u_i.l4
      rbMid.x14 = (r.l0 + fe51Quot r * 19#64) >>> 16)
    (hx15 :
      let r := fe51WeakReduce neg_u_i.l0 neg_u_i.l1 neg_u_i.l2 neg_u_i.l3 neg_u_i.l4
      rbMid.x15 = (r.l0 + fe51Quot r * 19#64) >>> 48)
    (hmul89c : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id 0x89c
          (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b))
    (hcteq888 : ∀ pA pB dA dB bsA bsB,
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id 0x888
          (.atom rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtomId 0))
        ctx (subtleCtEq32Spec pA pB dA dB bsA bsB))
    (hbb : ∀ off, off ∈ sqrtRatioICallOffsets →
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id off
          (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
        ctx subtleBlackBoxU8Spec) :
    let sp' := rbOrig.sp - 720#64
    Reaches onExit
      (pl.atomAddr sqrtAtom.id + 0x77c#64)
      (ctx ∗
        regsOwn rbMid ∗
        ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id) .discarded
          (fe51Bytes fe51SqrtM1) ∗
        ptsToUninit sp' 228 ∗
        ptsToU32 (sp' + 228#64) .full (if c1 then 1#32 else 0#32) ∗
        ptsToU64 (sp' + 232#64) .full outPtr ∗
        ptsToUninit (sp' + 240#64) 80 ∗
        ptsTo (sp' + 320#64) .full (fe51Bytes r0) ∗
        ptsTo (sp' + 360#64) .full (natToLeBytes 32 (fe51ToFp check)) ∗
        ptsToUninit (sp' + 392#64) 8 ∗
        ptsToUninit (sp' + 400#64) 32 ∗
        ptsToUninit (sp' + 432#64) 8 ∗
        ptsTo (sp' + 440#64) .full (fe51Bytes check) ∗
        ptsTo (sp' + 480#64) .full (fe51Bytes neg_u_i) ∗
        ptsToUninit (sp' + 520#64) 8 ∗
        ptsToUninit (sp' + 528#64) 40 ∗
        ptsToUninit (sp' + 568#64) 56 ∗
        sqrtSavedRegs sp' rbOrig ∗
        ptsToUninit outPtr 48 ∗
        ptsTo uPtr dqU (fe51Bytes u) ∗
        ptsTo vPtr dqV (fe51Bytes v) ∗
        StackBelow sp' 1040)
      (sqrtRatioPost rbOrig outPtr uPtr vPtr dqU dqV u v) := by
  dsimp only at *
  have hcode_ro :
      (ctx ∗ ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id) .discarded
        (fe51Bytes fe51SqrtM1)) ⊢ CodeAtomLoaded sqrtAtom pl :=
    Entails.trans (Carbon.sepConj_elim_left _ _) hcode
  let r := fe51WeakReduce neg_u_i.l0 neg_u_i.l1 neg_u_i.l2 neg_u_i.l3 neg_u_i.l4
  let u0 := r.l0 + fe51Quot r * 19#64
  have hmid :
      rbMid =
        { rbMid with
          x0 := rbOrig.sp - 720#64 + 360#64, x1 := rbOrig.sp - 720#64 + 400#64
          x8 := r.l4, x9 := r.l3, x10 := r.l2
          x11 := r.l1 + (u0 >>> 51), x12 := u0, x13 := u0 >>> 8, x14 := u0 >>> 16, x15 := u0 >>> 48
          x21 := if c2 then 1#64 else 0#64,
          x22 := pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id,
          x24 := 19#64,
          x29 := rbOrig.sp - 720#64 + 624#64, sp := rbOrig.sp - 720#64 } := by
    cases rbMid; cases hcsp; dsimp only [r, u0] at *; congr 1 <;> (first | rfl | assumption | (symm; assumption))
  rw [hmid]; clear hmid
  obtain ⟨sp', hsp'⟩ : ∃ sp', rbOrig.sp - 720#64 = sp' := ⟨_, rfl⟩
  have hsp'_align : sp'.toNat % 16 = 0 := by
    rw [← hsp', BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 720 ≤ _; omega)]
    change (rbOrig.sp.toNat - 720) % 16 = 0; omega
  rw [hsp']
  conv => arg 3; rw [ptsToUninit_32_split_off sp' 400]; dsimp only [Nat.reduceAdd]
  apply reaches_with_subslice (idx := 23) hcode sqrtAtom_len sqrtBs77c_eq; intro hseg
  sym_block
  (conv => arg 2; rw [shiftPl_pc_end]; dsimp only [Nat.reduceAdd]); clear hseg
  simp only [hwByte6_bfi_sym_eq, hwByte12_ubfx_sym_eq, hwByte19_ubfx_sym_eq,
    hwByte25_ubfx_sym_eq, hwByte31_ubfx_sym_eq]
  have hc0 := fold_fe51Chunk0_off sp' 400 neg_u_i
  have hc1' := fold_fe51Chunk1_off sp' 400 neg_u_i
  have hc2' := fold_fe51Chunk2_off sp' 400 neg_u_i
  have hc3' := fold_fe51Chunk3_off sp' 400 neg_u_i
  have h4 := ptsTo_four_fe51Chunks_off sp' 400 neg_u_i hneg_u_i_w
  dsimp only [fe51WeakReduce, fe51Quot, Nat.reduceAdd] at hc0 hc1' hc2' hc3' h4
  sep_rw [hc0, hc1', hc2', hc3']
  sep_rw [h4]
  subst hsp'
  have hb360 : (rbOrig.sp - 720#64 + 360#64).toNat + 32 ≤ 2 ^ 64 := by
    have := rbOrig.sp.isLt
    rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 720 ≤ _; omega)]
    change ((rbOrig.sp.toNat - 720 + 360) % 18446744073709551616) + 32 ≤ 18446744073709551616; omega
  have hb400 : (rbOrig.sp - 720#64 + 400#64).toNat + 32 ≤ 2 ^ 64 := by
    have := rbOrig.sp.isLt
    rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 720 ≤ _; omega)]
    change ((rbOrig.sp.toNat - 720 + 400) % 18446744073709551616) + 32 ≤ 18446744073709551616; omega
  have hlA : (natToLeBytes 32 (fe51ToFp check)).length = 32 := by simp [natToLeBytes]
  have hlB : (natToLeBytes 32 (fe51ToFp neg_u_i)).length = 32 := by simp [natToLeBytes]
  generalize hbsA : natToLeBytes 32 (fe51ToFp check) = bsA at hlA ⊢
  generalize hbsB : natToLeBytes 32 (fe51ToFp neg_u_i) = bsB at hlB ⊢
  sym_call (hcteq888 (rbOrig.sp - 720#64 + 360#64) (rbOrig.sp - 720#64 + 400#64) .full .full bsA bsB)
  sym_open_inv as ⟨hx0_ct⟩
  sep_rw [ptsTo_uninit_of_full (rbOrig.sp - 720#64 + 360#64) bsA,
          ptsTo_uninit_of_full (rbOrig.sp - 720#64 + 400#64) bsB,
          ptsTo_uninit_of_full (rbOrig.sp - 720#64 + 440#64) (fe51Bytes check),
          ptsTo_uninit_of_full (rbOrig.sp - 720#64 + 480#64) (fe51Bytes neg_u_i)]
  rw [hlA, hlB, Field51Base.length_fe51Bytes, Field51Base.length_fe51Bytes]
  subst hbsA hbsB
  have hjoin360 :
      (ptsToUninit (rbOrig.sp - 720#64 + 360#64) 32 ∗
       ptsToUninit (rbOrig.sp - 720#64 + 392#64) 8 ∗
       ptsToUninit (rbOrig.sp - 720#64 + 400#64) 32 ∗
       ptsToUninit (rbOrig.sp - 720#64 + 432#64) 8 ∗
       ptsToUninit (rbOrig.sp - 720#64 + 440#64) 40 ∗
       ptsToUninit (rbOrig.sp - 720#64 + 480#64) 40 ∗
       ptsToUninit (rbOrig.sp - 720#64 + 520#64) 8) =
        ptsToUninit (rbOrig.sp - 720#64 + 360#64) 168 := by
    symm
    rw [ptsToUninit_add (m := 32) (n := 136) (by decide),
        ptsToUninit_add (m := 8) (n := 128) (by decide),
        ptsToUninit_add (m := 32) (n := 96) (by decide),
        ptsToUninit_add (m := 8) (n := 88) (by decide),
        ptsToUninit_add (m := 40) (n := 48) (by decide),
        ptsToUninit_add (m := 40) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  sep_rw [hjoin360]
  rw [hchk_fp, hneg_u_i_fp] at hx0_ct
  let_regs rb88c
  refine Reaches.mono_pre ?_
    (sqrt_ratio_from_88c hcode hro_cst140 outPtr uPtr vPtr dqU dqV u v r0 c1 c2
      (natToLeBytes 32 (fpMul (fe51ToFp v) (fpSq (fe51ToFp r0))) ==
        natToLeBytes 32 (fpMul (fpNeg (fe51ToFp u)) sqrtM1))
      rbOrig rb88c hout_bnd hsp_align hsp_bound hro_sqrt_bnd hr0_t hr0_eq hc1 hc2 rfl hx0_ct ?_
      hmul89c hbb)
  · sep_frame
  · repeat cases ‹CalleeSavedPreserved _ _›
    dsimp only [rb88c]
    refine
      { x19_eq := ?_, x20_eq := ?_, x21_eq := ?_, x22_eq := ?_, x23_eq := ?_
        x24_eq := ?_, x25_eq := ?_, x26_eq := ?_, x27_eq := ?_, x28_eq := ?_
        x29_eq := ?_, sp_eq := ?_, d8_eq := ?_, d9_eq := ?_, d10_eq := ?_
        d11_eq := ?_, d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;>
    repeat (first | rfl | assumption | (apply Eq.trans; assumption))

/-! ## 2. Stage 3a (`+0x56c .. +0x77c`): `neg_u * fe51SqrtM1` & `check.to_bytes()` -/

set_option maxHeartbeats 400000 in
private theorem sqrt_ratio_from_594
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded sqrtAtom pl)
    (hro_cst140 : ctx ⊢ RODataAtomLoaded cst16_off140Atom pl)
    (outPtr uPtr vPtr : BitVec 64) (dqU dqV : Dfrac) (u v r0 check neg_u_i : Fe51)
    (c1 c2 : Bool) (rbOrig rbMid : MachineRegs)
    (hout_bnd : outPtr.toNat + 48 ≤ 2 ^ 64)
    (hsp_align : rbOrig.sp.toNat % 16 = 0) (hsp_bound : 720 ≤ rbOrig.sp.toNat)
    (hro_bnd : (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id).toNat + 40 ≤ 2 ^ 48)
    (hr0_t : Fe51Tight r0) (hchk_w : Fe51Wide check) (hneg_u_i_w : Fe51Wide neg_u_i)
    (hr0_eq :
      fe51ToFp r0 =
        fpMul (fpMul (fe51ToFp u) (fpMul (fpSq (fe51ToFp v)) (fe51ToFp v)))
          (fpPow (fpMul (fe51ToFp u)
            (fpMul (fpSq (fpMul (fpSq (fe51ToFp v)) (fe51ToFp v))) (fe51ToFp v)))
            ((p25519 - 5) / 8)))
    (hchk_fp : fe51ToFp check = fpMul (fe51ToFp v) (fpSq (fe51ToFp r0)))
    (hneg_u_i_fp : fe51ToFp neg_u_i = fpMul (fpNeg (fe51ToFp u)) sqrtM1)
    (hc1 : c1 = (natToLeBytes 32 (fpMul (fe51ToFp v) (fpSq (fe51ToFp r0))) == natToLeBytes 32 (fe51ToFp u)))
    (hc2 : c2 = (natToLeBytes 32 (fpMul (fe51ToFp v) (fpSq (fe51ToFp r0))) == natToLeBytes 32 (fpNeg (fe51ToFp u))))
    (hcsp :
      CalleeSavedPreserved
        { rbOrig with
          x19 := rbMid.x19, x20 := rbMid.x20,
          x21 := if c2 then 1#64 else 0#64,
          x22 := pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id,
          x23 := rbMid.x23, x24 := rbMid.x24,
          x25 := rbMid.x25, x26 := rbMid.x26, x27 := rbMid.x27, x28 := rbMid.x28,
          x29 := rbOrig.sp - 720#64 + 624#64, sp := rbOrig.sp - 720#64 }
        rbMid)
    (hmul89c : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id 0x89c
          (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b))
    (hcteq888 : ∀ pA pB dA dB bsA bsB,
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id 0x888
          (.atom rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtomId 0))
        ctx (subtleCtEq32Spec pA pB dA dB bsA bsB))
    (hbb : ∀ off, off ∈ sqrtRatioICallOffsets →
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id off
          (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
        ctx subtleBlackBoxU8Spec) :
    let sp' := rbOrig.sp - 720#64
    Reaches onExit
      (pl.atomAddr sqrtAtom.id + 0x594#64)
      (ctx ∗
        regsOwn rbMid ∗
        ptsToUninit (sp' + 360#64) 32 ∗
        ptsTo (sp' + 440#64) .full (fe51Bytes check) ∗
        ptsTo (sp' + 480#64) .full (fe51Bytes neg_u_i) ∗
        (ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id) .discarded
          (fe51Bytes fe51SqrtM1) ∗
         ptsToUninit sp' 228 ∗
         ptsToU32 (sp' + 228#64) .full (if c1 then 1#32 else 0#32) ∗
         ptsToU64 (sp' + 232#64) .full outPtr ∗
         ptsToUninit (sp' + 240#64) 80 ∗
         ptsTo (sp' + 320#64) .full (fe51Bytes r0) ∗
         ptsToUninit (sp' + 392#64) 8 ∗
         ptsToUninit (sp' + 400#64) 32 ∗
         ptsToUninit (sp' + 432#64) 8 ∗
         ptsToUninit (sp' + 520#64) 8 ∗
         ptsToUninit (sp' + 528#64) 40 ∗
         ptsToUninit (sp' + 568#64) 56 ∗
         sqrtSavedRegs sp' rbOrig ∗
         ptsToUninit outPtr 48 ∗
         ptsTo uPtr dqU (fe51Bytes u) ∗
         ptsTo vPtr dqV (fe51Bytes v) ∗
         StackBelow sp' 1040))
      (sqrtRatioPost rbOrig outPtr uPtr vPtr dqU dqV u v) := by
  dsimp only
  have hmid :
      rbMid =
        { rbMid with
          x21 := if c2 then 1#64 else 0#64,
          x22 := pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id,
          x29 := rbOrig.sp - 720#64 + 624#64, sp := rbOrig.sp - 720#64 } := by
    cases rbMid; cases hcsp; dsimp only at *; congr 1 <;> (first | rfl | assumption | (symm; assumption))
  rw [hmid]; clear hmid
  obtain ⟨sp', hsp'⟩ : ∃ sp', rbOrig.sp - 720#64 = sp' := ⟨_, rfl⟩
  have hsp'_align : sp'.toNat % 16 = 0 := by
    rw [← hsp', BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 720 ≤ _; omega)]
    change (rbOrig.sp.toNat - 720) % 16 = 0; omega
  rw [hsp']
  generalize hPost : sqrtRatioPost rbOrig outPtr uPtr vPtr dqU dqV u v = postGoal
  generalize hF :
    (ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id) .discarded
      (fe51Bytes fe51SqrtM1) ∗
     ptsToUninit sp' 228 ∗
     ptsToU32 (sp' + 228#64) .full (if c1 then 1#32 else 0#32) ∗
     ptsToU64 (sp' + 232#64) .full outPtr ∗
     ptsToUninit (sp' + 240#64) 80 ∗
     ptsTo (sp' + 320#64) .full (fe51Bytes r0) ∗
     ptsToUninit (sp' + 392#64) 8 ∗
     ptsToUninit (sp' + 400#64) 32 ∗
     ptsToUninit (sp' + 432#64) 8 ∗
     ptsToUninit (sp' + 520#64) 8 ∗
     ptsToUninit (sp' + 528#64) 40 ∗
     ptsToUninit (sp' + 568#64) 56 ∗
     sqrtSavedRegs sp' rbOrig ∗
     ptsToUninit outPtr 48 ∗
     ptsTo uPtr dqU (fe51Bytes u) ∗
     ptsTo vPtr dqV (fe51Bytes v) ∗
     StackBelow sp' 1040) = F
  have hsplit440 :
      ptsTo (sp' + 440#64) .full (fe51Bytes check) =
        (ptsToU64 (sp' + 440#64) .full check.l0 ∗
         ptsToU64 (sp' + 448#64) .full check.l1 ∗
         ptsToU64 (sp' + 456#64) .full check.l2 ∗
         ptsToU64 (sp' + 464#64) .full check.l3 ∗
         ptsToU64 (sp' + 472#64) .full check.l4) := by
    rw [Field51Base.ptsTo_fe51Bytes_eq]; dsimp only [Field51Base.fe51PtsTo]
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  have hsplit480 :
      ptsTo (sp' + 480#64) .full (fe51Bytes neg_u_i) =
        (ptsToU64 (sp' + 480#64) .full neg_u_i.l0 ∗
         ptsToU64 (sp' + 488#64) .full neg_u_i.l1 ∗
         ptsToU64 (sp' + 496#64) .full neg_u_i.l2 ∗
         ptsToU64 (sp' + 504#64) .full neg_u_i.l3 ∗
         ptsToU64 (sp' + 512#64) .full neg_u_i.l4) := by
    rw [Field51Base.ptsTo_fe51Bytes_eq]; dsimp only [Field51Base.fe51PtsTo]
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  sep_rw [hsplit440, hsplit480]
  conv => arg 3; rw [ptsToUninit_32_split_off sp' 360]; simp only [Nat.reduceAdd]
  apply reaches_with_subslice (idx := 22) hcode sqrtAtom_len sqrtBs594a_eq; intro hsegA
  sym_block
  (conv => arg 2; rw [shiftPl_pc_end]; simp only [Nat.reduceAdd]); clear hsegA
  apply reaches_with_subslice (idx := 31) hcode sqrtAtom_len sqrtBs594b_eq; intro hsegB
  sym_block
  (conv => arg 2; rw [shiftPl_pc_end]; simp only [Nat.reduceAdd]); clear hsegB
  have hm51_lit : (2251799813685247#64 : BitVec 64) = mask51 := rfl
  conv =>
    arg 3
    simp (config := { singlePass := true }) only [hm51_lit, zext64_trunc32_19]
    simp (config := { singlePass := true }) only [umaddl_ushr51_19]
    simp (config := { singlePass := true }) only [umaddl_ushr51_19]
    simp (config := { singlePass := true }) only [hwByte6_bfi_sym_eq, hwByte12_ubfx_sym_eq,
      hwByte19_ubfx_sym_eq, hwByte25_ubfx_sym_eq, hwByte31_ubfx_sym_eq]
  have hc0 := fold_fe51Chunk0_off sp' 360 check
  have hc1' := fold_fe51Chunk1_off sp' 360 check
  have hc2' := fold_fe51Chunk2_off sp' 360 check
  have hc3' := fold_fe51Chunk3_off sp' 360 check
  have h4 := ptsTo_four_fe51Chunks_off sp' 360 check hchk_w
  dsimp only [fe51WeakReduce, fe51Quot] at hc0 hc1' hc2' hc3' h4
  simp only [Nat.reduceAdd] at hc0 hc1' hc2' hc3' h4
  sep_rw [hc0, hc1', hc2', hc3']
  sep_rw [h4]
  sep_rw [← hsplit440, ← hsplit480]
  subst hF hPost hsp'
  (conv in (regsOwn _) => rw [sqrt_fp_sub224])
  let_regs rb77c
  refine Reaches.mono_pre ?_
    (sqrt_ratio_from_77c hcode hro_cst140 outPtr uPtr vPtr dqU dqV u v r0 check neg_u_i c1 c2
      rbOrig rb77c hout_bnd hsp_align hsp_bound hro_bnd hr0_t hneg_u_i_w
      hr0_eq hchk_fp hneg_u_i_fp hc1 hc2 ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hmul89c hcteq888 hbb)
  · sep_frame
  · repeat cases ‹CalleeSavedPreserved _ _›
    dsimp only [rb77c]
    refine
      { x19_eq := ?_, x20_eq := ?_, x21_eq := ?_, x22_eq := ?_, x23_eq := ?_
        x24_eq := ?_, x25_eq := ?_, x26_eq := ?_, x27_eq := ?_, x28_eq := ?_
        x29_eq := ?_, sp_eq := ?_, d8_eq := ?_, d9_eq := ?_, d10_eq := ?_
        d11_eq := ?_, d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;>
    repeat (first | rfl | assumption | (apply Eq.trans; assumption))

set_option maxHeartbeats 400000 in
theorem sqrt_ratio_from_56c
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded sqrtAtom pl)
    (hro_sqrt : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom pl)
    (hro_cst140 : ctx ⊢ RODataAtomLoaded cst16_off140Atom pl)
    (outPtr uPtr vPtr : BitVec 64) (dqU dqV : Dfrac) (u v r0 check neg_u : Fe51)
    (c1 c2 : Bool) (rbOrig rbMid : MachineRegs)
    (hout_bnd : outPtr.toNat + 48 ≤ 2 ^ 64)
    (hsp_align : rbOrig.sp.toNat % 16 = 0) (hsp_bound : 720 ≤ rbOrig.sp.toNat)
    (hr0_t : Fe51Tight r0) (hchk_w : Fe51Wide check) (hneg_u_w : Fe51Wide neg_u)
    (hr0_eq :
      fe51ToFp r0 =
        fpMul (fpMul (fe51ToFp u) (fpMul (fpSq (fe51ToFp v)) (fe51ToFp v)))
          (fpPow (fpMul (fe51ToFp u)
            (fpMul (fpSq (fpMul (fpSq (fe51ToFp v)) (fe51ToFp v))) (fe51ToFp v)))
            ((p25519 - 5) / 8)))
    (hchk_fp : fe51ToFp check = fpMul (fe51ToFp v) (fpSq (fe51ToFp r0)))
    (hneg_u_fp : fe51ToFp neg_u = fpNeg (fe51ToFp u))
    (hc1 : c1 = (natToLeBytes 32 (fpMul (fe51ToFp v) (fpSq (fe51ToFp r0))) == natToLeBytes 32 (fe51ToFp u)))
    (hc2 : c2 = (natToLeBytes 32 (fpMul (fe51ToFp v) (fpSq (fe51ToFp r0))) == natToLeBytes 32 (fpNeg (fe51ToFp u))))
    (hx0 : rbMid.x0 = if c2 then 1#64 else 0#64)
    (hcsp :
      CalleeSavedPreserved
        { rbOrig with
          x19 := rbMid.x19, x20 := rbMid.x20, x21 := rbMid.x21, x22 := rbMid.x22, x23 := rbMid.x23,
          x24 := neg_u.l3, x25 := neg_u.l4, x26 := neg_u.l0, x27 := neg_u.l1, x28 := neg_u.l2,
          x29 := rbOrig.sp - 720#64 + 624#64, sp := rbOrig.sp - 720#64 }
        rbMid)
    (hmul : ∀ off, off ∈ sqrtRatioICallOffsets → ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id off
          (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b))
    (hcteq888 : ∀ pA pB dA dB bsA bsB,
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id 0x888
          (.atom rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtomId 0))
        ctx (subtleCtEq32Spec pA pB dA dB bsA bsB))
    (hbb : ∀ off, off ∈ sqrtRatioICallOffsets →
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id off
          (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
        ctx subtleBlackBoxU8Spec) :
    let sp' := rbOrig.sp - 720#64
    Reaches onExit
      (pl.atomAddr sqrtAtom.id + 0x56c#64)
      (ctx ∗
        regsOwn rbMid ∗
        ptsToUninit sp' 228 ∗
        ptsToU32 (sp' + 228#64) .full (if c1 then 1#32 else 0#32) ∗
        ptsToU64 (sp' + 232#64) .full outPtr ∗
        ptsToUninit (sp' + 240#64) 80 ∗
        ptsTo (sp' + 320#64) .full (fe51Bytes r0) ∗
        ptsToUninit (sp' + 360#64) 32 ∗
        ptsToUninit (sp' + 392#64) 8 ∗
        ptsToUninit (sp' + 400#64) 32 ∗
        ptsToUninit (sp' + 432#64) 8 ∗
        ptsTo (sp' + 440#64) .full (fe51Bytes check) ∗
        ptsToUninit (sp' + 480#64) 40 ∗
        ptsToUninit (sp' + 520#64) 8 ∗
        ptsToUninit (sp' + 528#64) 40 ∗
        ptsToUninit (sp' + 568#64) 56 ∗
        sqrtSavedRegs sp' rbOrig ∗
        ptsToUninit outPtr 48 ∗
        ptsTo uPtr dqU (fe51Bytes u) ∗
        ptsTo vPtr dqV (fe51Bytes v) ∗
        StackBelow sp' 1040)
      (sqrtRatioPost rbOrig outPtr uPtr vPtr dqU dqV u v) := by
  dsimp only
  have hdup_ro :
      ctx ⊢ ctx ∗
        (⌜(pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id).toNat % 8 = 0 ∧
          (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
         ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id) .discarded
           (fe51Bytes fe51SqrtM1)) :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_right _ (Entails.trans hro_sqrt (roData_fe51SqrtM1 pl)))
  have hcode_ro :
      (ctx ∗ ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id) .discarded
        (fe51Bytes fe51SqrtM1)) ⊢ CodeAtomLoaded sqrtAtom pl :=
    Entails.trans (Carbon.sepConj_elim_left _ _) hcode
  refine Reaches.mono_pre (sepConj_mono hdup_ro Entails.rfl) ?_
  sym_open_inv as ⟨_hro_al, hro_bnd⟩
  have hmid :
      rbMid =
        { rbMid with
          x0 := if c2 then 1#64 else 0#64
          x24 := neg_u.l3, x25 := neg_u.l4, x26 := neg_u.l0, x27 := neg_u.l1, x28 := neg_u.l2,
          x29 := rbOrig.sp - 720#64 + 624#64, sp := rbOrig.sp - 720#64 } := by
    cases rbMid; cases hcsp; dsimp only at *; congr 1 <;> (first | rfl | assumption | (symm; assumption))
  rw [hmid]; clear hmid
  have hslot_bnd (off sz : Nat) (hoff : off + sz ≤ 720) :
      (rbOrig.sp - 720#64 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
    have := rbOrig.sp.isLt
    have hle : 720#64 ≤ rbOrig.sp := by rw [BitVec.le_def]; change 720 ≤ rbOrig.sp.toNat; omega
    simp only [BitVec.toNat_add, BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod]
    omega
  have hb480 := hslot_bnd 480 40 (by decide)
  have hb528 := hslot_bnd 528 40 (by decide)
  have hro_bnd64 : (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id).toNat + 40 ≤ 2 ^ 64 := by
    omega
  have hsqrt_w := fe51SqrtM1_tight.toWide
  stack_frame split (rbOrig.sp - 720#64 + 528#64) [16, 16, 8]
  sym_block to 0x574
  apply reaches_with_subslice (idx := 30) hcode sqrtAtom_len sqrtBs574_eq; intro hseg0
  sym_block
  (conv => arg 2; rw [shiftPl_pc_end]; dsimp only [Nat.reduceAdd]); clear hseg0
  (conv in (regsOwn _) => rw [sqrt_fp_sub144, sqrt_fp_sub96]; simp only [ct_mov32_zero_or, ct_zext32_ite])
  have hfold_neg_u :
      (ptsTo (rbOrig.sp - 720#64 + 528#64) .full (Arm64.leBytes64 neg_u.l0 ++ Arm64.leBytes64 neg_u.l1) ∗
       ptsTo (rbOrig.sp - 720#64 + 544#64) .full (Arm64.leBytes64 neg_u.l2 ++ Arm64.leBytes64 neg_u.l3) ∗
       ptsTo (rbOrig.sp - 720#64 + 560#64) .full (Arm64.leBytes64 neg_u.l4)) =
        ptsTo (rbOrig.sp - 720#64 + 528#64) .full (fe51Bytes neg_u) := by
    rw [Field51Base.ptsTo_fe51Bytes_eq]; dsimp only [Field51Base.fe51PtsTo, ptsToU64]
    rw [Carbon.ptsTo_append (by simp [Arm64.leBytes64]),
        Carbon.ptsTo_append (by simp [Arm64.leBytes64])]
    dsimp only [Arm64.leBytes64, List.length]
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod, Carbon.sepConj_assoc]
  sep_rw [hfold_neg_u]
  sym_call (hmul 0x590 (by decide) (rbOrig.sp - 720#64 + 480#64) (rbOrig.sp - 720#64 + 528#64)
    (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id) .full .discarded neg_u fe51SqrtM1)
  sym_open_inv as ⟨neg_u_i, hneg_u_i_t, hneg_u_i_fp⟩
  rw [hneg_u_fp, fe51ToFp_sqrtM1] at hneg_u_i_fp
  sep_rw [ptsTo_uninit_of_full (rbOrig.sp - 720#64 + 528#64) (fe51Bytes neg_u)]
  rw [Field51Base.length_fe51Bytes]
  let_regs rb594
  refine Reaches.mono_pre ?_
    (sqrt_ratio_from_594 hcode hro_cst140 outPtr uPtr vPtr dqU dqV u v r0 check neg_u_i c1 c2
      rbOrig rb594 hout_bnd hsp_align hsp_bound hro_bnd hr0_t hchk_w hneg_u_i_t.toWide
      hr0_eq hchk_fp hneg_u_i_fp hc1 hc2 ?_ (hmul 0x89c (by decide)) hcteq888 hbb)
  · sep_frame
  · repeat cases ‹CalleeSavedPreserved _ _›
    dsimp only [rb594]
    refine
      { x19_eq := ?_, x20_eq := ?_, x21_eq := ?_, x22_eq := ?_, x23_eq := ?_
        x24_eq := ?_, x25_eq := ?_, x26_eq := ?_, x27_eq := ?_, x28_eq := ?_
        x29_eq := ?_, sp_eq := ?_, d8_eq := ?_, d9_eq := ?_, d10_eq := ?_
        d11_eq := ?_, d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;>
    repeat (first | rfl | assumption | (apply Eq.trans; assumption))

end LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMid
