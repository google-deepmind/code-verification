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
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSimd
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSubslice
meta import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSubslice

/-!
# Stage 4 (`+0x88c .. +0x960`) for `FieldElement51::sqrt_ratio_i` (`SqrtRatioAux`)

Proves `r_prime = fe51SqrtM1 * r0`, the constant-time 4-way root selection, and the parity bit
extraction (`+0x88c .. +0x960`) of `FieldElement51::sqrt_ratio_i` in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioAux

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiCallOk Reaches CalleeSavedPreserved
  Entails regsOwn StackBelow ptsTo ptsToUninit ptsToU32 ptsToU64
  ptsToUninit_add ptsTo_uninit_of_full
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (p25519 fpMul fpSq fpNeg fpPow sqrtM1 natToLeBytes)
open LibsignalBinary.Generated.Crypto (
  lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom
  cst16_off140Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 fe51Bytes fe51ToFp Fe51Tight Fe51Wide fe51WeakReduce fe51Quot
  fe51SqrtM1 fe51SqrtM1_tight fe51ToFp_sqrtM1
  sqrtRatioICallOffsets
  subtleBlackBoxU8Spec subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (
  umaddl_ushr51_19 zext64_trunc32_19
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath (
  fe51Bytes_ptsToU128_lo fe51Bytes_ptsToU128_hi fe51_is_negative_bit
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSimd (
  bv64_add_lit
  truncate64_append getSimdLane_64_0_append getSimdLane_64_1_append dup2d_eq_append
  bsl128_zero bsl128_allOnes bif128_zero bif128_allOnes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSubslice (
  reaches_with_subslice shiftPl_pc_end
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec fe51MulSpec_frameX16 fe51MulSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioAuxA (
  ct_or64_ite trunc8_and1_w32 zext64_trunc8_ite01
  dup2d_lit dup2d_any trunc64_ofNat128 uxtb_zero64 uxtb_one64
  lit128_ones zero64_pair sub_zero64 sub_one64
  mk_rv0 mk_rv1 mk_rv2 mk_wv2 step_bif_16b_mk regsOwn_post_call_eq
  sqrt_ratio_from_960
)

abbrev sqrtAtom := SqrtRatioAuxA.sqrtAtom
theorem sqrtAtom_len : sqrtAtom.bytes.length = 2636 := SqrtRatioAuxA.sqrtAtom_len
abbrev sqrtRatioPost := SqrtRatioAuxA.sqrtRatioPost
abbrev sqrtSavedRegs := SqrtRatioAuxA.sqrtSavedRegs
theorem sqrt_fp_sub96 (sp' : BitVec 64) : (sp' + 624#64) - 96#64 = sp' + 528#64 := SqrtRatioAuxA.sqrt_fp_sub96 sp'
theorem sqrt_fp_sub144 (sp' : BitVec 64) : (sp' + 624#64) - 144#64 = sp' + 480#64 := SqrtRatioAuxA.sqrt_fp_sub144 sp'
theorem sqrt_fp_sub184 (sp' : BitVec 64) : (sp' + 624#64) - 184#64 = sp' + 440#64 := SqrtRatioAuxA.sqrt_fp_sub184 sp'
theorem sqrt_fp_sub224 (sp' : BitVec 64) : (sp' + 624#64) - 224#64 = sp' + 400#64 := SqrtRatioAuxA.sqrt_fp_sub224 sp'
theorem ct_mov32_zero_or (x : BitVec 64) : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| x = x :=
  SqrtRatioAuxA.ct_mov32_zero_or x
theorem ct_zext32_ite (c : Bool) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (if c then 1#64 else 0#64)) = if c then 1#64 else 0#64 :=
  SqrtRatioAuxA.ct_zext32_ite c
theorem ct_mov32_ite (c : Bool) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 (if c then 1#64 else 0#64)))) =
      if c then 1#64 else 0#64 :=
  SqrtRatioAuxA.ct_mov32_ite c

attribute [local simp]
  fe51MulSpec_frameX16 fe51MulSpec_frameX30
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30

private def sqrtBs88c : List (BitVec 8) := slice_atom_bytes% sqrtAtom 2188 16
private theorem sqrtBs88c_eq : sqrtBs88c = (sqrtAtom.bytes.drop 2188).take 16 := by decide

private def sqrtBs8a0 : List (BitVec 8) := slice_atom_bytes% sqrtAtom 2208 4
private theorem sqrtBs8a0_eq : sqrtBs8a0 = (sqrtAtom.bytes.drop 2208).take 4 := by decide

private def sqrtBs8a8 : List (BitVec 8) := slice_atom_bytes% sqrtAtom 2216 180
private theorem sqrtBs8a8_eq : sqrtBs8a8 = (sqrtAtom.bytes.drop 2216).take 180 := by decide

set_option allowUnsafeReducibility true
attribute [local irreducible] p25519 fpNeg fpMul fpSq fpPow sqrtM1 natToLeBytes fe51ToFp

private theorem r_sel_fp_false {a m : Nat} {b c2 c3 : Bool}
    (hc3 : c3 = b) (hc32 : (c3 || c2) = false) :
    a = if (b || c2) then m else a := by
  subst hc3; rw [hc32]; simp only [Bool.false_eq_true, ↓reduceIte]

private theorem r_sel_fp_true {a r m : Nat} {b c2 c3 : Bool}
    (hc3 : c3 = b) (hc32 : (c3 || c2) = true) (hr : r = m) :
    r = if (b || c2) then m else a := by
  subst hc3; rw [hc32]; simp only [↓reduceIte]; exact hr

set_option maxHeartbeats 400000 in
theorem sqrt_ratio_from_88c
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded sqrtAtom pl)
    (hro_cst140 : ctx ⊢ RODataAtomLoaded cst16_off140Atom pl)
    (outPtr uPtr vPtr : BitVec 64) (dqU dqV : Dfrac) (u v r0 : Fe51)
    (c1 c2 c3 : Bool) (rbOrig rbMid : MachineRegs)
    (hout_bnd : outPtr.toNat + 48 ≤ 2 ^ 64)
    (hsp_align : rbOrig.sp.toNat % 16 = 0) (hsp_bound : 720 ≤ rbOrig.sp.toNat)
    (hro_sqrt_bnd : (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id).toNat + 40 ≤ 2 ^ 48)
    (hr0_t : Fe51Tight r0)
    (hr0_eq :
      fe51ToFp r0 =
        fpMul (fpMul (fe51ToFp u) (fpMul (fpSq (fe51ToFp v)) (fe51ToFp v)))
          (fpPow (fpMul (fe51ToFp u)
            (fpMul (fpSq (fpMul (fpSq (fe51ToFp v)) (fe51ToFp v))) (fe51ToFp v)))
            ((p25519 - 5) / 8)))
    (hc1 : c1 = (natToLeBytes 32 (fpMul (fe51ToFp v) (fpSq (fe51ToFp r0))) == natToLeBytes 32 (fe51ToFp u)))
    (hc2 : c2 = (natToLeBytes 32 (fpMul (fe51ToFp v) (fpSq (fe51ToFp r0))) == natToLeBytes 32 (fpNeg (fe51ToFp u))))
    (hc3 : c3 = (natToLeBytes 32 (fpMul (fe51ToFp v) (fpSq (fe51ToFp r0))) ==
      natToLeBytes 32 (fpMul (fpNeg (fe51ToFp u)) sqrtM1)))
    (hx0 : rbMid.x0 = if c3 then 1#64 else 0#64)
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
    (hmul : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id 0x89c
          (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b))
    (hbb : ∀ off, off ∈ sqrtRatioICallOffsets →
      AbiCallOk onExit
        (pl.callTarget sqrtAtom.id off
          (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
        ctx subtleBlackBoxU8Spec) :
    let sp' := rbOrig.sp - 720#64
    Reaches onExit
      (pl.atomAddr sqrtAtom.id + 0x88c#64)
      (ctx ∗
        regsOwn rbMid ∗
        ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id) .discarded
          (fe51Bytes fe51SqrtM1) ∗
        ptsToUninit sp' 228 ∗
        ptsToU32 (sp' + 228#64) .full (if c1 then 1#32 else 0#32) ∗
        ptsToU64 (sp' + 232#64) .full outPtr ∗
        ptsToUninit (sp' + 240#64) 80 ∗
        ptsTo (sp' + 320#64) .full (fe51Bytes r0) ∗
        ptsToUninit (sp' + 360#64) 168 ∗
        ptsToUninit (sp' + 528#64) 40 ∗
        ptsToUninit (sp' + 568#64) 56 ∗
        sqrtSavedRegs sp' rbOrig ∗
        ptsToUninit outPtr 48 ∗
        ptsTo uPtr dqU (fe51Bytes u) ∗
        ptsTo vPtr dqV (fe51Bytes v) ∗
        StackBelow sp' 1040)
      (sqrtRatioPost rbOrig outPtr uPtr vPtr dqU dqV u v) := by
  dsimp only []
  have hmid :
      rbMid =
        { rbMid with
          x0 := if c3 then 1#64 else 0#64
          x21 := if c2 then 1#64 else 0#64,
          x22 := pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id,
          x24 := 19#64,
          x29 := rbOrig.sp - 720#64 + 624#64, sp := rbOrig.sp - 720#64 } := by
    cases rbMid; cases hcsp; dsimp only [] at *; congr 1 <;> (first | rfl | assumption | (symm; assumption))
  rw [hmid]; clear hmid
  have hslot_bnd (off sz : Nat) (hoff : off + sz ≤ 720) :
      (rbOrig.sp - 720#64 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
    have := rbOrig.sp.isLt
    have hle : 720#64 ≤ rbOrig.sp := by rw [BitVec.le_def]; change 720 ≤ rbOrig.sp.toNat; omega
    simp only [BitVec.toNat_add, BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod]
    omega
  have hb528 := hslot_bnd 528 40 (by decide)
  have hb320 := hslot_bnd 320 40 (by decide)
  have hro_bnd64 : (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id).toNat + 40 ≤ 2 ^ 64 := by
    omega
  have hcode_ro :
      (ctx ∗ ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id) .discarded
        (fe51Bytes fe51SqrtM1)) ⊢ CodeAtomLoaded sqrtAtom pl :=
    Entails.trans (Carbon.sepConj_elim_left _ _) hcode
  have hsqrt_w := fe51SqrtM1_tight.toWide
  have hr0_w := hr0_t.toWide
  apply reaches_with_subslice (idx := 28) hcode sqrtAtom_len sqrtBs88c_eq; intro hseg0
  sym_block
  (conv => arg 2; rw [shiftPl_pc_end]; dsimp only [Nat.reduceAdd]); clear hseg0
  (conv in (regsOwn _) => rw [sqrt_fp_sub96]; simp only [ct_mov32_zero_or, ct_zext32_ite, ct_mov32_ite])
  sym_call (hmul (rbOrig.sp - 720#64 + 528#64)
    (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id)
    (rbOrig.sp - 720#64 + 320#64) .discarded .full fe51SqrtM1 r0)
  sym_open_inv as ⟨r_prime, hr_prime_t, hr_prime_fp⟩
  rw [fe51ToFp_sqrtM1] at hr_prime_fp
  apply reaches_with_subslice (idx := 29) hcode sqrtAtom_len sqrtBs8a0_eq; intro hseg1
  sym_block
  (conv => arg 2; rw [shiftPl_pc_end]; dsimp only [Nat.reduceAdd]); clear hseg1
  sym_call (hbb 0x8a4 (by decide))
  sym_open_inv as ⟨hx0_bb1⟩
  simp only [ct_zext32_ite, ct_or64_ite, zext64_trunc8_ite01] at hx0_bb1
  (conv in (regsOwn _) => rw [hx0_bb1])
  clear hx0_bb1
  obtain ⟨sp', hsp'⟩ : ∃ sp', rbOrig.sp - 720#64 = sp' := ⟨_, rfl⟩
  have hle_sp : 720#64 ≤ rbOrig.sp := by rw [BitVec.le_def]; change 720 ≤ rbOrig.sp.toNat; omega
  have hsp'_align : sp'.toNat % 16 = 0 := by
    simp only [← hsp', BitVec.toNat_sub_of_le hle_sp, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  rw [hsp']
  stack_frame split sp' [160, 16, 32, 16, 4]
  conv =>
    arg 3
    rw [fe51Bytes_ptsToU128_hi (sp' + 320#64) .full r0,
        fe51Bytes_ptsToU128_hi (sp' + 528#64) .full r_prime]
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  have hswap320 := (fe51Bytes_ptsToU128_hi (sp' + 320#64) .full r0).symm.trans
    (fe51Bytes_ptsToU128_lo (sp' + 320#64) .full r0)
  have hswap528 := (fe51Bytes_ptsToU128_hi (sp' + 528#64) .full r_prime).symm.trans
    (fe51Bytes_ptsToU128_lo (sp' + 528#64) .full r_prime)
  have hfold320 := (fe51Bytes_ptsToU128_lo (sp' + 320#64) .full r0).symm
  have hfold528 := (fe51Bytes_ptsToU128_lo (sp' + 528#64) .full r_prime).symm
  simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod] at hswap320 hswap528 hfold320 hfold528
  have hm51_lit : (2251799813685247#64 : BitVec 64) = mask51 := rfl
  apply reaches_with_subslice (idx := 24) hcode sqrtAtom_len sqrtBs8a8_eq; intro hseg
  cases hc32 : (c3 || c2)
  · sym_block to 0x030
    sep_rw [hswap320, hswap528]
    sym_block to 0x038
    (set_option linter.unusedSimpArgs false in simp only [lit128_ones, dup2d_eq_append, dup2d_lit,
      dup2d_any, trunc64_ofNat128, Nat.reduceMod,
      BitVec.or_self, uxtb_zero64, uxtb_one64, sub_zero64, sub_one64, zero64_pair, bsl128_zero, bsl128_allOnes])
    apply step_bif_16b_mk (off := 0x038) (rm := 0#5) (rn := 1#5) (rd := 2#5) hseg mk_rv0 mk_rv1 mk_rv2 (mk_wv2 _)
    set_option linter.unusedSimpArgs false in
    (conv in (regsOwn _) => simp only [lit128_ones, bif128_zero, bif128_allOnes])
    sym_block to 0x04c
    (set_option linter.unusedSimpArgs false in simp only [lit128_ones, BitVec.or_self,
      truncate64_append, getSimdLane_64_0_append, getSimdLane_64_1_append, bsl128_zero, bsl128_allOnes])
    sym_block to 0x078
    (set_option linter.unusedSimpArgs false in simp only [lit128_ones, BitVec.or_self,
      truncate64_append, getSimdLane_64_0_append, getSimdLane_64_1_append, bsl128_zero, bsl128_allOnes])
    sym_block
    (conv => arg 2; rw [shiftPl_pc_end]; dsimp only [Nat.reduceAdd]); clear hseg
    (set_option linter.unusedSimpArgs false in simp only [hm51_lit, zext64_trunc32_19, umaddl_ushr51_19,
      lit128_ones, BitVec.or_self, truncate64_append, getSimdLane_64_0_append, getSimdLane_64_1_append,
      bsl128_zero, bsl128_allOnes])
    sym_call (hbb 0x95c (by decide))
    sym_open_inv as ⟨hx0_bb2⟩
    have hneg_r0 := fe51_is_negative_bit hr0_w
    dsimp only [fe51WeakReduce, fe51Quot] at hneg_r0
    rw [trunc8_and1_w32, hneg_r0, zext64_trunc8_ite01] at hx0_bb2
    sep_rw [hfold320, hfold528]
    sep_rw [ptsTo_uninit_of_full (sp' + 320#64) (fe51Bytes r0),
            ptsTo_uninit_of_full (sp' + 528#64) (fe51Bytes r_prime)]
    rw [Field51Base.length_fe51Bytes, Field51Base.length_fe51Bytes]
    have hjoin360 :
        (ptsToUninit (sp' + 360#64) 168 ∗ ptsToUninit (sp' + 528#64) 40 ∗ ptsToUninit (sp' + 568#64) 56) =
          ptsToUninit (sp' + 360#64) 264 := by
      rw [ptsToUninit_add (addr := sp' + 360#64) (m := 168) (n := 96) (by decide),
          ptsToUninit_add (addr := (sp' + 360#64) + 168#64) (m := 40) (n := 56) (by decide)]
      simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
    have hsplit320 :
        ptsToUninit (sp' + 320#64) 40 =
          (ptsToUninit (sp' + 320#64) 8 ∗ ptsToUninit (sp' + 328#64) 16 ∗ ptsToUninit (sp' + 344#64) 16) := by
      rw [ptsToUninit_add (addr := sp' + 320#64) (m := 8) (n := 32) (by decide),
          ptsToUninit_add (addr := (sp' + 320#64) + 8#64) (m := 16) (n := 16) (by decide)]
      simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
    sep_rw [hjoin360, hsplit320]
    subst hsp'
    let_regs rb960
    refine Reaches.mono_pre ?_
      (sqrt_ratio_from_960 hcode hro_cst140 outPtr uPtr vPtr dqU dqV u v r0 c1 c2 (fe51ToFp r0)
        rbOrig rb960 hout_bnd hsp_align hsp_bound hr0_t hr0_eq hc1 hc2
        (r_sel_fp_false hc3 hc32) hx0_bb2 ?_ (hbb 0xa0c (by decide)))
    · dsimp only [Carbon.ptsToU128]
      sep_frame
    · repeat cases ‹CalleeSavedPreserved _ _›
      dsimp only [rb960]
      refine
        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl
          x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl
          x29_eq := rfl, sp_eq := rfl, d8_eq := ?_, d9_eq := ?_, d10_eq := ?_
          d11_eq := ?_, d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;>
      repeat (first | rfl | assumption | (apply Eq.trans; assumption))
  · sym_block to 0x030
    sep_rw [hswap320, hswap528]
    sym_block to 0x038
    (set_option linter.unusedSimpArgs false in simp only [lit128_ones, dup2d_eq_append, dup2d_lit,
      dup2d_any, trunc64_ofNat128, Nat.reduceMod,
      BitVec.or_self, uxtb_zero64, uxtb_one64, sub_zero64, sub_one64, zero64_pair, bsl128_zero, bsl128_allOnes])
    apply step_bif_16b_mk (off := 0x038) (rm := 0#5) (rn := 1#5) (rd := 2#5) hseg mk_rv0 mk_rv1 mk_rv2 (mk_wv2 _)
    set_option linter.unusedSimpArgs false in
    (conv in (regsOwn _) => simp only [lit128_ones, bif128_zero, bif128_allOnes])
    sym_block to 0x04c
    (set_option linter.unusedSimpArgs false in simp only [lit128_ones, BitVec.or_self,
      truncate64_append, getSimdLane_64_0_append, getSimdLane_64_1_append, bsl128_zero, bsl128_allOnes])
    sym_block to 0x078
    (set_option linter.unusedSimpArgs false in simp only [lit128_ones, BitVec.or_self,
      truncate64_append, getSimdLane_64_0_append, getSimdLane_64_1_append, bsl128_zero, bsl128_allOnes])
    sym_block
    (conv => arg 2; rw [shiftPl_pc_end]; dsimp only [Nat.reduceAdd]); clear hseg
    (set_option linter.unusedSimpArgs false in simp only [hm51_lit, zext64_trunc32_19, umaddl_ushr51_19,
      lit128_ones, BitVec.or_self, truncate64_append, getSimdLane_64_0_append, getSimdLane_64_1_append,
      bsl128_zero, bsl128_allOnes])
    sym_call (hbb 0x95c (by decide))
    sym_open_inv as ⟨hx0_bb2⟩
    have hneg_rp := fe51_is_negative_bit hr_prime_t.toWide
    dsimp only [fe51WeakReduce, fe51Quot] at hneg_rp
    rw [trunc8_and1_w32, hneg_rp, zext64_trunc8_ite01] at hx0_bb2
    sep_rw [hfold320, hfold528]
    sep_rw [ptsTo_uninit_of_full (sp' + 320#64) (fe51Bytes r0),
            ptsTo_uninit_of_full (sp' + 528#64) (fe51Bytes r_prime)]
    rw [Field51Base.length_fe51Bytes, Field51Base.length_fe51Bytes]
    have hjoin360 :
        (ptsToUninit (sp' + 360#64) 168 ∗ ptsToUninit (sp' + 528#64) 40 ∗ ptsToUninit (sp' + 568#64) 56) =
          ptsToUninit (sp' + 360#64) 264 := by
      rw [ptsToUninit_add (addr := sp' + 360#64) (m := 168) (n := 96) (by decide),
          ptsToUninit_add (addr := (sp' + 360#64) + 168#64) (m := 40) (n := 56) (by decide)]
      simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
    have hsplit320 :
        ptsToUninit (sp' + 320#64) 40 =
          (ptsToUninit (sp' + 320#64) 8 ∗ ptsToUninit (sp' + 328#64) 16 ∗ ptsToUninit (sp' + 344#64) 16) := by
      rw [ptsToUninit_add (addr := sp' + 320#64) (m := 8) (n := 32) (by decide),
          ptsToUninit_add (addr := (sp' + 320#64) + 8#64) (m := 16) (n := 16) (by decide)]
      simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
    sep_rw [hjoin360, hsplit320]
    subst hsp'
    let_regs rb960
    refine Reaches.mono_pre ?_
      (sqrt_ratio_from_960 hcode hro_cst140 outPtr uPtr vPtr dqU dqV u v r_prime c1 c2 (fe51ToFp r0)
        rbOrig rb960 hout_bnd hsp_align hsp_bound hr_prime_t hr0_eq hc1 hc2
        (r_sel_fp_true hc3 hc32 hr_prime_fp) hx0_bb2 ?_ (hbb 0xa0c (by decide)))
    · dsimp only [Carbon.ptsToU128]
      sep_frame
    · repeat cases ‹CalleeSavedPreserved _ _›
      dsimp only [rb960]
      refine
        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl
          x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl
          x29_eq := rfl, sp_eq := rfl, d8_eq := ?_, d9_eq := ?_, d10_eq := ?_
          d11_eq := ?_, d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;>
      repeat (first | rfl | assumption | (apply Eq.trans; assumption))

end LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioAux
