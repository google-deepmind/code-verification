/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioAuxA -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSimd
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSubslice
meta import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSubslice
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioStage2

/-!
# Stage 1b (`+0x0f8 .. +0x2cc`) of `FieldElement51::sqrt_ratio_i` (`SqrtRatioStage1b`)

Proves `sqrt_ratio_from_0f8` (`check.to_bytes()`, stack spills, `u.to_bytes()`, and first `ct_eq`)
for `FieldElement51::sqrt_ratio_i` in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioStage1b

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiCallOk Reaches CalleeSavedPreserved
  regsOwn StackBelow ptsTo ptsToUninit ptsToU64
  ptsToUninit_add ptsTo_uninit_of_full
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (p25519 fpMul fpSq fpPow natToLeBytes)
open LibsignalBinary.Generated.Crypto (
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtomId
  lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom
  cst16_off140Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 fe51Bytes fe51ToFp Fe51Tight Fe51Wide fe51WeakReduce fe51Quot
  sqrtRatioICallOffsets
  subtleBlackBoxU8Spec subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30
  subtleCtEq32Spec subtleCtEq32Spec_frameX16 subtleCtEq32Spec_frameX30
  fe51ToBytesSpec fe51ToBytesSpec_frameX16 fe51ToBytesSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (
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
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec fe51MulSpec_frameX16 fe51MulSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioAuxA (
  sqrtAtom sqrtAtom_len sqrtRatioPost sqrtSavedRegs
  sqrt_fp_sub96 sqrt_fp_sub144
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioStage2 (
  sqrtCheckSpillSlots sqrt_ratio_from_2cc
)

attribute [local simp]
  fe51MulSpec_frameX16 fe51MulSpec_frameX30
  fe51ToBytesSpec_frameX16 fe51ToBytesSpec_frameX30
  subtleCtEq32Spec_frameX16 subtleCtEq32Spec_frameX30
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30

set_option allowUnsafeReducibility true
attribute [local irreducible]
  p25519 VerifiedLibraries.Common.fpNeg fpMul fpSq fpPow
  VerifiedLibraries.Common.sqrtM1 fe51ToFp

private def sqrtBs0f8Load : List (BitVec 8) := slice_atom_bytes% sqrtAtom 248 116
private theorem sqrtBs0f8Load_eq : sqrtBs0f8Load = (sqrtAtom.bytes.drop 248).take 116 := by decide

private def sqrtBs16cA : List (BitVec 8) := slice_atom_bytes% sqrtAtom 364 168
private theorem sqrtBs16cA_eq : sqrtBs16cA = (sqrtAtom.bytes.drop 364).take 168 := by decide

private def sqrtBs16cB : List (BitVec 8) := slice_atom_bytes% sqrtAtom 532 168
private theorem sqrtBs16cB_eq : sqrtBs16cB = (sqrtAtom.bytes.drop 532).take 168 := by decide

private def sqrtBs2c0 : List (BitVec 8) := slice_atom_bytes% sqrtAtom 704 8
private theorem sqrtBs2c0_eq : sqrtBs2c0 = (sqrtAtom.bytes.drop 704).take 8 := by decide

private theorem ptsTo_pair64_eq (ptr : BitVec 64) (dq : Dfrac) (a b : BitVec 64) :
    ptsTo ptr dq (Arm64.leBytes64 a ++ Arm64.leBytes64 b) =
      (ptsToU64 ptr dq a ∗ ptsToU64 (ptr + 8#64) dq b) := by
  rw [Carbon.ptsTo_append (by simp [Arm64.leBytes64])]; rfl

private theorem trunc8_trunc32_eq_zext64 (x : BitVec 64) :
    (BitVec.truncate 32 x).truncate 8 =
      BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 x)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem list32_eq_of_chunks (fe : Fe51) (hw : Fe51Wide fe)
    {b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8}
    (h0 : [b0, b1, b2, b3, b4, b5, b6, b7] = SqrtRatioSimd.fe51Chunk0 fe)
    (h1 : [b8, b9, b10, b11, b12, b13, b14, b15] = SqrtRatioSimd.fe51Chunk1 fe)
    (h2 : [b16, b17, b18, b19, b20, b21, b22, b23] = SqrtRatioSimd.fe51Chunk2 fe)
    (h3 : [b24, b25, b26, b27, b28, b29, b30, b31] = SqrtRatioSimd.fe51Chunk3 fe) :
    [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
     b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] =
      natToLeBytes 32 (fe51ToFp fe) := by
  have happ := SqrtRatioSimd.fe51Chunks_append_eq fe hw
  rw [← h0, ← h1, ← h2, ← h3] at happ
  simpa only [List.cons_append, List.nil_append] using happ

/-! ## 1. Stage 1b-3 (`+0x2bc .. +0x2cc`): `u.to_bytes()` & First `ct_eq` -/

set_option maxHeartbeats 400000 in
private theorem sqrt_ratio_from_2bc
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded sqrtAtom pl)
    (hro_sqrt : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom pl)
    (hro_cst140 : ctx ⊢ RODataAtomLoaded cst16_off140Atom pl)
    (outPtr uPtr vPtr : BitVec 64) (dqU dqV : Dfrac) (u v r0 check : Fe51)
    (rbOrig rbMid : MachineRegs)
    {s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 : BitVec 64}
    {s19 : BitVec 32} {s20 s21 s22 s23 s24 : BitVec 64}
    {s25 : BitVec 32} {s26 s27 s28 s29 s30 s31 : BitVec 64}
    (hout_bnd : outPtr.toNat + 48 ≤ 2 ^ 64) (hu_bnd : uPtr.toNat + 40 ≤ 2 ^ 64)
    (hsp_align : rbOrig.sp.toNat % 16 = 0) (hsp_bound : 720 ≤ rbOrig.sp.toNat)
    (hu_w : Fe51Wide u) (hr0_t : Fe51Tight r0) (hchk_w : Fe51Wide check)
    (hr0_eq :
      fe51ToFp r0 =
        fpMul (fpMul (fe51ToFp u) (fpMul (fpSq (fe51ToFp v)) (fe51ToFp v)))
          (fpPow (fpMul (fe51ToFp u)
            (fpMul (fpSq (fpMul (fpSq (fe51ToFp v)) (fe51ToFp v))) (fe51ToFp v)))
            ((p25519 - 5) / 8)))
    (hchk_fp : fe51ToFp check = fpMul (fe51ToFp v) (fpSq (fe51ToFp r0)))
    (hspills_eq :
      [s0.truncate 8, s1.truncate 8, s2.truncate 8, s3.truncate 8,
       s4.truncate 8, s5.truncate 8, s6.truncate 8, s7.truncate 8,
       s8.truncate 8, s9.truncate 8, s10.truncate 8, s11.truncate 8,
       s12.truncate 8, s13.truncate 8, s14.truncate 8, s15.truncate 8,
       s16.truncate 8, s17.truncate 8, s18.truncate 8, s19.truncate 8,
       s20.truncate 8, s21.truncate 8, s22.truncate 8, s23.truncate 8,
       s24.truncate 8, s25.truncate 8, s26.truncate 8, s27.truncate 8,
       s28.truncate 8, s29.truncate 8, s30.truncate 8, s31.truncate 8] =
        natToLeBytes 32 (fe51ToFp check))
    (hx8 : rbMid.x8 = rbOrig.sp - 720#64 + 528#64)
    (hx0 : rbMid.x0 = uPtr)
    (hcsp :
      CalleeSavedPreserved
        { rbOrig with
          x19 := s28, x20 := s31, x21 := uPtr, x22 := s30, x23 := s29,
          x24 := s12, x25 := s6, x26 := s0, x27 := s10, x28 := s11,
          x29 := rbOrig.sp - 720#64 + 624#64, sp := rbOrig.sp - 720#64 }
        rbMid)
    (htobytes : ∀ dst src dIn fe,
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id 0x2bc
          (.sym "_RNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytes" false))
        ctx (fe51ToBytesSpec dst src dIn fe))
    (hmul : ∀ off, off ∈ sqrtRatioICallOffsets → ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id off
          (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b))
    (hcteq : ∀ off, off ∈ sqrtRatioICallOffsets → ∀ pA pB dA dB bsA bsB,
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id off
          (.atom rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtomId 0))
        ctx (subtleCtEq32Spec pA pB dA dB bsA bsB))
    (hbb : ∀ off, off ∈ sqrtRatioICallOffsets →
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id off
          (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
        ctx subtleBlackBoxU8Spec) :
    let sp' := rbOrig.sp - 720#64
    Reaches onExit
      (pl.atomAddr sqrtAtom.id + 0x2bc#64)
      (ctx ∗
        regsOwn rbMid ∗
        sqrtCheckSpillSlots sp' s1 s2 s3 s4 s5 s7 s8 s9 s13 s14 s15 s16 s17 s18
          s19 s20 s21 s22 s23 s24 s25 s26 s27 ∗
        ptsToUninit (sp' + 228#64) 4 ∗
        ptsToU64 (sp' + 232#64) .full outPtr ∗
        ptsToUninit (sp' + 240#64) 80 ∗
        ptsTo (sp' + 320#64) .full (fe51Bytes r0) ∗
        ptsToUninit (sp' + 360#64) 32 ∗
        ptsToUninit (sp' + 392#64) 8 ∗
        ptsToUninit (sp' + 400#64) 32 ∗
        ptsToUninit (sp' + 432#64) 8 ∗
        ptsTo (sp' + 440#64) .full (fe51Bytes check) ∗
        ptsTo (sp' + 480#64) .full (natToLeBytes 32 (fe51ToFp check)) ∗
        ptsToUninit (sp' + 512#64) 16 ∗
        ptsToUninit (sp' + 528#64) 32 ∗
        ptsToUninit (sp' + 560#64) 8 ∗
        ptsToUninit (sp' + 568#64) 56 ∗
        sqrtSavedRegs sp' rbOrig ∗
        ptsToUninit outPtr 48 ∗
        ptsTo uPtr dqU (fe51Bytes u) ∗
        ptsTo vPtr dqV (fe51Bytes v) ∗
        StackBelow sp' 1040)
      (sqrtRatioPost rbOrig outPtr uPtr vPtr dqU dqV u v) := by
  dsimp only
  have hmid :
      rbMid =
        { rbMid with
          x0 := uPtr, x8 := rbOrig.sp - 720#64 + 528#64,
          x19 := s28, x20 := s31, x21 := uPtr, x22 := s30, x23 := s29,
          x24 := s12, x25 := s6, x26 := s0, x27 := s10, x28 := s11,
          x29 := rbOrig.sp - 720#64 + 624#64, sp := rbOrig.sp - 720#64 } := by
    cases rbMid; cases hcsp; dsimp only at *; congr 1 <;> (first | rfl | assumption | (symm; assumption))
  rw [hmid]; clear hmid
  have hb480 : (rbOrig.sp - 720#64 + 480#64).toNat + 32 ≤ 2 ^ 64 := by
    have := rbOrig.sp.isLt
    rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 720 ≤ _; omega)]
    change ((rbOrig.sp.toNat - 720 + 480) % 18446744073709551616) + 32 ≤ 18446744073709551616; omega
  have hb528 : (rbOrig.sp - 720#64 + 528#64).toNat + 32 ≤ 2 ^ 64 := by
    have := rbOrig.sp.isLt
    rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 720 ≤ _; omega)]
    change ((rbOrig.sp.toNat - 720 + 528) % 18446744073709551616) + 32 ≤ 18446744073709551616; omega
  sym_call (htobytes (rbOrig.sp - 720#64 + 528#64) uPtr dqU u)
  sym_open_inv
  apply reaches_with_subslice (idx := 34) hcode sqrtAtom_len sqrtBs2c0_eq; intro hsegC
  sym_block
  (conv => arg 2; rw [shiftPl_pc_end]; simp only [Nat.reduceAdd]); clear hsegC
  (conv in (regsOwn _) => rw [sqrt_fp_sub144, sqrt_fp_sub96])
  have hlA : (natToLeBytes 32 (fe51ToFp check)).length = 32 := by simp [natToLeBytes]
  have hlB : (natToLeBytes 32 (fe51ToFp u)).length = 32 := by simp [natToLeBytes]
  generalize hbsA : natToLeBytes 32 (fe51ToFp check) = bsA at hlA ⊢
  generalize hbsB : natToLeBytes 32 (fe51ToFp u) = bsB at hlB ⊢
  sym_call (hcteq 0x2c8 (by decide) (rbOrig.sp - 720#64 + 480#64) (rbOrig.sp - 720#64 + 528#64)
    .full .full bsA bsB)
  sym_open_inv as ⟨hx0_ct⟩
  sep_rw [ptsTo_uninit_of_full (rbOrig.sp - 720#64 + 480#64) bsA,
          ptsTo_uninit_of_full (rbOrig.sp - 720#64 + 528#64) bsB]
  rw [hlA, hlB]
  subst hbsA hbsB
  have h528_split :
      ptsToUninit (rbOrig.sp - 720#64 + 528#64) 32 =
        (ptsToUninit (rbOrig.sp - 720#64 + 528#64) 1 ∗ ptsToUninit (rbOrig.sp - 720#64 + 529#64) 31) := by
    rw [ptsToUninit_add (addr := rbOrig.sp - 720#64 + 528#64) (m := 1) (n := 31) (by decide)]
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  sep_rw [h528_split]
  rw [hchk_fp] at hx0_ct
  let_regs rb2cc
  refine Reaches.mono_pre ?_
    (sqrt_ratio_from_2cc hcode hro_sqrt hro_cst140 outPtr uPtr vPtr dqU dqV u v r0 check
      (natToLeBytes 32 (fpMul (fe51ToFp v) (fpSq (fe51ToFp r0))) == natToLeBytes 32 (fe51ToFp u))
      rbOrig rb2cc
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18
      s19 s20 s21 s22 s23 s24 s25 s26 s27 s28 s29 s30 s31
      hout_bnd hu_bnd hsp_align hsp_bound hu_w hr0_t hchk_w hr0_eq hchk_fp rfl
      hspills_eq hx0_ct ?_ hmul hcteq hbb)
  · sep_frame
  · repeat cases ‹CalleeSavedPreserved _ _›
    dsimp only [rb2cc]
    refine
      { x19_eq := ?_, x20_eq := ?_, x21_eq := ?_, x22_eq := ?_, x23_eq := ?_
        x24_eq := ?_, x25_eq := ?_, x26_eq := ?_, x27_eq := ?_, x28_eq := ?_
        x29_eq := ?_, sp_eq := ?_, d8_eq := ?_, d9_eq := ?_, d10_eq := ?_
        d11_eq := ?_, d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;>
    repeat (first | rfl | assumption | (apply Eq.trans; assumption))

/-! ## 2. Stage 1b-2 (`+0x16c .. +0x2bc`): Byte Stores & Spill Stores -/

set_option maxHeartbeats 400000 in
private theorem sqrt_ratio_from_16c
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded sqrtAtom pl)
    (hro_sqrt : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom pl)
    (hro_cst140 : ctx ⊢ RODataAtomLoaded cst16_off140Atom pl)
    (outPtr uPtr vPtr : BitVec 64) (dqU dqV : Dfrac) (u v r0 check : Fe51)
    (rbOrig rbMid : MachineRegs)
    (hout_bnd : outPtr.toNat + 48 ≤ 2 ^ 64) (hu_bnd : uPtr.toNat + 40 ≤ 2 ^ 64)
    (hsp_align : rbOrig.sp.toNat % 16 = 0) (hsp_bound : 720 ≤ rbOrig.sp.toNat)
    (hu_w : Fe51Wide u) (hr0_t : Fe51Tight r0) (hchk_w : Fe51Wide check)
    (hr0_eq :
      fe51ToFp r0 =
        fpMul (fpMul (fe51ToFp u) (fpMul (fpSq (fe51ToFp v)) (fe51ToFp v)))
          (fpPow (fpMul (fe51ToFp u)
            (fpMul (fpSq (fpMul (fpSq (fe51ToFp v)) (fe51ToFp v))) (fe51ToFp v)))
            ((p25519 - 5) / 8)))
    (hchk_fp : fe51ToFp check = fpMul (fe51ToFp v) (fpSq (fe51ToFp r0)))
    (hx0 : rbMid.x0 = uPtr)
    (hx8 : rbMid.x8 = (fe51WeakReduce check.l0 check.l1 check.l2 check.l3 check.l4).l4)
    (hx9 : rbMid.x9 = (fe51WeakReduce check.l0 check.l1 check.l2 check.l3 check.l4).l3)
    (hx11 : rbMid.x11 = (fe51WeakReduce check.l0 check.l1 check.l2 check.l3 check.l4).l2)
    (hx26 :
      let r := fe51WeakReduce check.l0 check.l1 check.l2 check.l3 check.l4
      rbMid.x26 = r.l0 + fe51Quot r * 19#64)
    (hx10 :
      let r := fe51WeakReduce check.l0 check.l1 check.l2 check.l3 check.l4
      let u0 := r.l0 + fe51Quot r * 19#64
      rbMid.x10 = r.l1 + u0 >>> 51)
    (hx12 :
      let r := fe51WeakReduce check.l0 check.l1 check.l2 check.l3 check.l4
      rbMid.x12 = (r.l0 + fe51Quot r * 19#64) >>> 8)
    (hx13 :
      let r := fe51WeakReduce check.l0 check.l1 check.l2 check.l3 check.l4
      rbMid.x13 = (r.l0 + fe51Quot r * 19#64) >>> 16)
    (hx14 :
      let r := fe51WeakReduce check.l0 check.l1 check.l2 check.l3 check.l4
      rbMid.x14 = (r.l0 + fe51Quot r * 19#64) >>> 24)
    (hx25 :
      let r := fe51WeakReduce check.l0 check.l1 check.l2 check.l3 check.l4
      rbMid.x25 = (r.l0 + fe51Quot r * 19#64) >>> 48)
    (hcsp :
      CalleeSavedPreserved
        { rbOrig with
          x19 := rbMid.x19, x20 := rbMid.x20, x21 := uPtr,
          x22 := rbMid.x22, x23 := rbMid.x23, x24 := rbMid.x24,
          x25 := rbMid.x25, x26 := rbMid.x26, x27 := rbMid.x27, x28 := rbMid.x28,
          x29 := rbOrig.sp - 720#64 + 624#64, sp := rbOrig.sp - 720#64 }
        rbMid)
    (htobytes : ∀ dst src dIn fe,
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id 0x2bc
          (.sym "_RNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytes" false))
        ctx (fe51ToBytesSpec dst src dIn fe))
    (hmul : ∀ off, off ∈ sqrtRatioICallOffsets → ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id off
          (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b))
    (hcteq : ∀ off, off ∈ sqrtRatioICallOffsets → ∀ pA pB dA dB bsA bsB,
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id off
          (.atom rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtomId 0))
        ctx (subtleCtEq32Spec pA pB dA dB bsA bsB))
    (hbb : ∀ off, off ∈ sqrtRatioICallOffsets →
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id off
          (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
        ctx subtleBlackBoxU8Spec) :
    let sp' := rbOrig.sp - 720#64
    Reaches onExit
      (pl.atomAddr sqrtAtom.id + 0x16c#64)
      (ctx ∗
        regsOwn rbMid ∗
        ptsToUninit sp' 228 ∗
        ptsToUninit (sp' + 480#64) 32 ∗
        (ptsTo (sp' + 440#64) .full (fe51Bytes check) ∗
         ptsToUninit (sp' + 228#64) 4 ∗
         ptsToU64 (sp' + 232#64) .full outPtr ∗
         ptsToUninit (sp' + 240#64) 80 ∗
         ptsTo (sp' + 320#64) .full (fe51Bytes r0) ∗
         ptsToUninit (sp' + 360#64) 32 ∗
         ptsToUninit (sp' + 392#64) 8 ∗
         ptsToUninit (sp' + 400#64) 32 ∗
         ptsToUninit (sp' + 432#64) 8 ∗
         ptsToUninit (sp' + 512#64) 16 ∗
         ptsToUninit (sp' + 528#64) 32 ∗
         ptsToUninit (sp' + 560#64) 8 ∗
         ptsToUninit (sp' + 568#64) 56 ∗
         sqrtSavedRegs sp' rbOrig ∗
         ptsToUninit outPtr 48 ∗
         ptsTo uPtr dqU (fe51Bytes u) ∗
         ptsTo vPtr dqV (fe51Bytes v) ∗
         StackBelow sp' 1040))
      (sqrtRatioPost rbOrig outPtr uPtr vPtr dqU dqV u v) := by
  dsimp only at *
  let r := fe51WeakReduce check.l0 check.l1 check.l2 check.l3 check.l4
  let u0_raw := r.l0 + fe51Quot r * 19#64
  have hmid :
      rbMid =
        { rbMid with
          x0 := uPtr, x8 := r.l4, x9 := r.l3, x10 := r.l1 + u0_raw >>> 51,
          x11 := r.l2, x12 := u0_raw >>> 8, x13 := u0_raw >>> 16, x14 := u0_raw >>> 24,
          x21 := uPtr, x25 := u0_raw >>> 48, x26 := u0_raw,
          x29 := rbOrig.sp - 720#64 + 624#64, sp := rbOrig.sp - 720#64 } := by
    cases rbMid; cases hcsp; dsimp only [r, u0_raw] at *
    congr 1 <;> (first | rfl | assumption | (symm; assumption))
  rw [hmid]; clear hmid hx0 hx8 hx9 hx10 hx11 hx12 hx13 hx14 hx25 hx26
  dsimp only [r, u0_raw, fe51WeakReduce, fe51Quot]
  obtain ⟨sp', hsp'⟩ : ∃ sp', rbOrig.sp - 720#64 = sp' := ⟨_, rfl⟩
  have hsp'_align : sp'.toNat % 16 = 0 := by
    rw [← hsp', BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 720 ≤ _; omega)]
    change (rbOrig.sp.toNat - 720) % 16 = 0; omega
  rw [hsp']
  generalize hPost : sqrtRatioPost rbOrig outPtr uPtr vPtr dqU dqV u v = postGoal
  generalize hF :
    (ptsTo (sp' + 440#64) .full (fe51Bytes check) ∗
     ptsToUninit (sp' + 228#64) 4 ∗
     ptsToU64 (sp' + 232#64) .full outPtr ∗
     ptsToUninit (sp' + 240#64) 80 ∗
     ptsTo (sp' + 320#64) .full (fe51Bytes r0) ∗
     ptsToUninit (sp' + 360#64) 32 ∗
     ptsToUninit (sp' + 392#64) 8 ∗
     ptsToUninit (sp' + 400#64) 32 ∗
     ptsToUninit (sp' + 432#64) 8 ∗
     ptsToUninit (sp' + 512#64) 16 ∗
     ptsToUninit (sp' + 528#64) 32 ∗
     ptsToUninit (sp' + 560#64) 8 ∗
     ptsToUninit (sp' + 568#64) 56 ∗
     sqrtSavedRegs sp' rbOrig ∗
     ptsToUninit outPtr 48 ∗
     ptsTo uPtr dqU (fe51Bytes u) ∗
     ptsTo vPtr dqV (fe51Bytes v) ∗
     StackBelow sp' 1040) = F
  have hc0 := fold_fe51Chunk0_off sp' 480 check
  have hc1 := fold_fe51Chunk1_off sp' 480 check
  have hc2 := fold_fe51Chunk2_off sp' 480 check
  have hc3 := fold_fe51Chunk3_off sp' 480 check
  have h4 := ptsTo_four_fe51Chunks_off sp' 480 check hchk_w
  dsimp only [fe51WeakReduce, fe51Quot] at hc0 hc1 hc2 hc3 h4
  simp only [Nat.reduceAdd] at hc0 hc1 hc2 hc3 h4
  generalize hu0 :
    ((check.l0 &&& mask51) + check.l4 >>> 51 * 19#64 +
      ((check.l4 &&& mask51) + check.l3 >>> 51 +
        ((check.l3 &&& mask51) + check.l2 >>> 51 +
          ((check.l2 &&& mask51) + check.l1 >>> 51 +
            ((check.l1 &&& mask51) + check.l0 >>> 51 +
              ((check.l0 &&& mask51) + check.l4 >>> 51 * 19#64 + 19#64) >>> 51) >>> 51) >>> 51) >>> 51) >>> 51 * 19#64) =
      u0 at hc0 hc1 hc2 hc3 ⊢
  generalize hc1_v : ((check.l1 &&& mask51) + check.l0 >>> 51 + u0 >>> 51) = c1 at hc0 hc1 hc2 hc3 ⊢
  stack_frame split sp'
    [8, 16, 4, 4, 16, 8, 16, 8, 16, 8, 16, 8, 4, 4, 16, 8, 8, 8, 8, 8, 8, 8, 8, 12]
  conv => arg 3; rw [ptsToUninit_32_split_off sp' 480]; simp only [Nat.reduceAdd]
  apply reaches_with_subslice (idx := 33) hcode sqrtAtom_len sqrtBs16cA_eq; intro hsegA
  sym_block
  (conv => arg 2; rw [shiftPl_pc_end]; simp only [Nat.reduceAdd]); clear hsegA
  apply reaches_with_subslice (idx := 35) hcode sqrtAtom_len sqrtBs16cB_eq; intro hsegB
  sym_block
  (conv => arg 2; rw [shiftPl_pc_end]; simp only [Nat.reduceAdd]); clear hsegB
  conv => arg 3; rw [hwByte6_bfi_sym_eq, hwByte12_ubfx_sym_eq,
    hwByte19_ubfx_sym_eq, hwByte25_ubfx_sym_eq, hwByte31_ubfx_sym_eq]
  sep_rw [hc0, hc1, hc2, hc3]
  sep_rw [h4]
  have hp8 : ∀ a b, ptsTo (sp' + 8#64) .full (Arm64.leBytes64 a ++ Arm64.leBytes64 b) =
      (ptsToU64 (sp' + 8#64) .full a ∗ ptsToU64 (sp' + 16#64) .full b) := by
    intro a b; rw [ptsTo_pair64_eq]; simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  have hp104 : ∀ a b, ptsTo (sp' + 104#64) .full (Arm64.leBytes64 a ++ Arm64.leBytes64 b) =
      (ptsToU64 (sp' + 104#64) .full a ∗ ptsToU64 (sp' + 112#64) .full b) := by
    intro a b; rw [ptsTo_pair64_eq]; simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  sep_rw [hp8, hp104]
  subst hF hPost hsp'
  (conv in (regsOwn _) => rw [sqrt_fp_sub96])
  let_regs rb2bc
  let c2 := (check.l2 &&& mask51) + check.l1 >>> 51 + c1 >>> 51
  let c3 := (check.l3 &&& mask51) + check.l2 >>> 51 + c2 >>> 51
  let c4 := (check.l4 &&& mask51) + check.l3 >>> 51 + c3 >>> 51
  refine Reaches.mono_pre ?_
    (sqrt_ratio_from_2bc
      (s0 := u0) (s1 := u0 >>> 8) (s2 := u0 >>> 16) (s3 := u0 >>> 24) (s4 := u0 >>> 32) (s5 := u0 >>> 40)
      (s6 := rb2bc.x25) (s7 := c1 >>> 5) (s8 := c1 >>> 13) (s9 := c1 >>> 21)
      (s10 := c1 >>> 29) (s11 := c1 >>> 37) (s12 := rb2bc.x24)
      (s13 := c2 >>> 2) (s14 := c2 >>> 10) (s15 := c2 >>> 18) (s16 := c2 >>> 26)
      (s17 := c2 >>> 34) (s18 := c2 >>> 42)
      (s19 := BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
        (c2 >>> 50 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1))) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 c3 <<< 1)))
      (s20 := c3 >>> 7) (s21 := c3 >>> 15) (s22 := c3 >>> 23) (s23 := c3 >>> 31) (s24 := c3 >>> 39)
      (s25 := BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
        (c3 >>> 47 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1))) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 c4 <<< 4)))
      (s26 := c4 >>> 4) (s27 := c4 >>> 12)
      (s28 := rb2bc.x19) (s29 := rb2bc.x23) (s30 := rb2bc.x22) (s31 := rb2bc.x20)
      hcode hro_sqrt hro_cst140 outPtr uPtr vPtr dqU dqV u v r0 check rbOrig rb2bc
      hout_bnd hu_bnd hsp_align hsp_bound hu_w hr0_t hchk_w hr0_eq hchk_fp
      ?hspills rfl rfl ?hcsp2 htobytes hmul hcteq hbb)
  · dsimp only [sqrtCheckSpillSlots, c2, c3, c4]
    sep_frame
  case hspills =>
    dsimp only [c2, c3, c4, rb2bc]
    rw [trunc8_trunc32_eq_zext64, trunc8_trunc32_eq_zext64,
      hwByte6_bfi_sym_eq, hwByte12_ubfx_sym_eq, hwByte19_ubfx_sym_eq,
      hwByte25_ubfx_sym_eq, hwByte31_ubfx_sym_eq]
    subst hc1_v hu0
    exact list32_eq_of_chunks check hchk_w rfl rfl rfl rfl
  case hcsp2 =>
    repeat cases ‹CalleeSavedPreserved _ _›
    dsimp only [rb2bc]
    refine
      { x19_eq := ?_, x20_eq := ?_, x21_eq := ?_, x22_eq := ?_, x23_eq := ?_
        x24_eq := ?_, x25_eq := ?_, x26_eq := ?_, x27_eq := ?_, x28_eq := ?_
        x29_eq := ?_, sp_eq := ?_, d8_eq := ?_, d9_eq := ?_, d10_eq := ?_
        d11_eq := ?_, d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;>
    repeat (first | rfl | assumption | (apply Eq.trans; assumption))

/-! ## 3. Stage 1b-1 (`+0x0f8 .. +0x16c`): `check` Limb Load & Weak Reduction -/

set_option maxHeartbeats 400000 in
theorem sqrt_ratio_from_0f8
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded sqrtAtom pl)
    (hro_sqrt : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom pl)
    (hro_cst140 : ctx ⊢ RODataAtomLoaded cst16_off140Atom pl)
    (outPtr uPtr vPtr : BitVec 64) (dqU dqV : Dfrac) (u v r0 check : Fe51)
    (rbOrig rbMid : MachineRegs)
    (hout_bnd : outPtr.toNat + 48 ≤ 2 ^ 64) (hu_bnd : uPtr.toNat + 40 ≤ 2 ^ 64)
    (hsp_align : rbOrig.sp.toNat % 16 = 0) (hsp_bound : 720 ≤ rbOrig.sp.toNat)
    (hu_w : Fe51Wide u) (hr0_t : Fe51Tight r0) (hchk_w : Fe51Wide check)
    (hr0_eq :
      fe51ToFp r0 =
        fpMul (fpMul (fe51ToFp u) (fpMul (fpSq (fe51ToFp v)) (fe51ToFp v)))
          (fpPow (fpMul (fe51ToFp u)
            (fpMul (fpSq (fpMul (fpSq (fe51ToFp v)) (fe51ToFp v))) (fe51ToFp v)))
            ((p25519 - 5) / 8)))
    (hchk_fp : fe51ToFp check = fpMul (fe51ToFp v) (fpSq (fe51ToFp r0)))
    (hcsp :
      CalleeSavedPreserved
        { rbOrig with
          x19 := rbMid.x19, x20 := vPtr, x21 := uPtr,
          x22 := rbMid.x22, x23 := rbMid.x23, x24 := rbMid.x24,
          x25 := rbMid.x25, x26 := rbMid.x26, x27 := rbMid.x27, x28 := rbMid.x28,
          x29 := rbOrig.sp - 720#64 + 624#64, sp := rbOrig.sp - 720#64 }
        rbMid)
    (htobytes : ∀ dst src dIn fe,
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id 0x2bc
          (.sym "_RNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytes" false))
        ctx (fe51ToBytesSpec dst src dIn fe))
    (hmul : ∀ off, off ∈ sqrtRatioICallOffsets → ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id off
          (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b))
    (hcteq : ∀ off, off ∈ sqrtRatioICallOffsets → ∀ pA pB dA dB bsA bsB,
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id off
          (.atom rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtomId 0))
        ctx (subtleCtEq32Spec pA pB dA dB bsA bsB))
    (hbb : ∀ off, off ∈ sqrtRatioICallOffsets →
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id off
          (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
        ctx subtleBlackBoxU8Spec) :
    let sp' := rbOrig.sp - 720#64
    Reaches onExit
      (pl.atomAddr sqrtAtom.id + 0x0f8#64)
      (ctx ∗
        regsOwn rbMid ∗
        ptsToUninit sp' 228 ∗
        ptsToUninit (sp' + 480#64) 32 ∗
        ptsTo (sp' + 440#64) .full (fe51Bytes check) ∗
        (ptsToUninit (sp' + 228#64) 4 ∗
         ptsToU64 (sp' + 232#64) .full outPtr ∗
         ptsToUninit (sp' + 240#64) 80 ∗
         ptsTo (sp' + 320#64) .full (fe51Bytes r0) ∗
         ptsToUninit (sp' + 360#64) 32 ∗
         ptsToUninit (sp' + 392#64) 8 ∗
         ptsToUninit (sp' + 400#64) 32 ∗
         ptsToUninit (sp' + 432#64) 8 ∗
         ptsToUninit (sp' + 512#64) 16 ∗
         ptsToUninit (sp' + 528#64) 32 ∗
         ptsToUninit (sp' + 560#64) 8 ∗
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
          x20 := vPtr, x21 := uPtr,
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
    (ptsToUninit (sp' + 228#64) 4 ∗
     ptsToU64 (sp' + 232#64) .full outPtr ∗
     ptsToUninit (sp' + 240#64) 80 ∗
     ptsTo (sp' + 320#64) .full (fe51Bytes r0) ∗
     ptsToUninit (sp' + 360#64) 32 ∗
     ptsToUninit (sp' + 392#64) 8 ∗
     ptsToUninit (sp' + 400#64) 32 ∗
     ptsToUninit (sp' + 432#64) 8 ∗
     ptsToUninit (sp' + 512#64) 16 ∗
     ptsToUninit (sp' + 528#64) 32 ∗
     ptsToUninit (sp' + 560#64) 8 ∗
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
  have hm51_lit : (2251799813685247#64 : BitVec 64) = mask51 := rfl
  sep_rw [hsplit440]
  apply reaches_with_subslice (idx := 19) hcode sqrtAtom_len sqrtBs0f8Load_eq; intro hseg0
  sym_block
  (conv => arg 2; rw [shiftPl_pc_end]; simp only [Nat.reduceAdd]); clear hseg0
  sep_rw [← hsplit440]
  (conv in (regsOwn _) =>
    simp (config := { singlePass := true }) only [hm51_lit, zext64_trunc32_19]
    simp (config := { singlePass := true }) only [umaddl_ushr51_19]
    simp (config := { singlePass := true }) only [umaddl_ushr51_19])
  subst hF hPost hsp'
  let_regs rb16c
  refine Reaches.mono_pre ?_
    (sqrt_ratio_from_16c hcode hro_sqrt hro_cst140 outPtr uPtr vPtr dqU dqV u v r0 check
      rbOrig rb16c hout_bnd hu_bnd hsp_align hsp_bound hu_w hr0_t hchk_w hr0_eq hchk_fp
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ htobytes hmul hcteq hbb)
  · sep_frame
  · repeat cases ‹CalleeSavedPreserved _ _›
    dsimp only [rb16c]
    refine
      { x19_eq := ?_, x20_eq := ?_, x21_eq := ?_, x22_eq := ?_, x23_eq := ?_
        x24_eq := ?_, x25_eq := ?_, x26_eq := ?_, x27_eq := ?_, x28_eq := ?_
        x29_eq := ?_, sp_eq := ?_, d8_eq := ?_, d9_eq := ?_, d10_eq := ?_
        d11_eq := ?_, d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;>
    repeat (first | rfl | assumption | (apply Eq.trans; assumption))

end LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioStage1b
