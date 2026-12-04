/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioAux -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMid
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSimd
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSubslice
meta import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSubslice

/-!
# Stage 2 (`+0x2cc .. +0x56c`) for `FieldElement51::sqrt_ratio_i` (`SqrtRatioStage2`)

Proves the spilled `check.to_bytes()` reload, `neg_u = fe51Neg u` byte encoding, and second
`ct_eq` stage (`+0x2cc .. +0x56c`) of `FieldElement51::sqrt_ratio_i` in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioStage2

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiCallOk Reaches CalleeSavedPreserved
  Entails regsOwn StackBelow ptsTo ptsToUninit ptsToU32 ptsToU64
  ptsToUninit_add ptsTo_uninit_of_full
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (p25519 fpMul fpSq fpNeg fpPow natToLeBytes)
open LibsignalBinary.Generated.Crypto (
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtomId
  lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom
  cst16_off140Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 bias16_0 bias16_k fe51Bytes
  fe51ToFp Fe51Tight Fe51Wide fe51WeakReduce fe51Quot
  fe51Neg fe51Neg_props
  sqrtRatioICallOffsets
  subtleBlackBoxU8Spec subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30
  subtleCtEq32Spec subtleCtEq32Spec_frameX16 subtleCtEq32Spec_frameX30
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
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioAux (
  sqrtAtom sqrtAtom_len sqrtRatioPost sqrtSavedRegs
  sqrt_fp_sub96 sqrt_fp_sub144
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMid (sqrt_ratio_from_56c)

attribute [local simp]
  fe51MulSpec_frameX16 fe51MulSpec_frameX30
  subtleCtEq32Spec_frameX16 subtleCtEq32Spec_frameX30
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30

set_option allowUnsafeReducibility true
attribute [local irreducible]
  p25519 fpNeg fpMul fpSq fpPow VerifiedLibraries.Common.sqrtM1 fe51ToFp

/-! ## 1. Subslice Definitions & Stack Spill Helpers -/

private def sqrtBs2cca : List (BitVec 8) := slice_atom_bytes% sqrtAtom 716 200
private theorem sqrtBs2cca_eq : sqrtBs2cca = (sqrtAtom.bytes.drop 716).take 200 := by decide
private def sqrtBs2ccb : List (BitVec 8) := slice_atom_bytes% sqrtAtom 916 200
private theorem sqrtBs2ccb_eq : sqrtBs2ccb = (sqrtAtom.bytes.drop 916).take 200 := by decide

private def sqrtBs45c : List (BitVec 8) := slice_atom_bytes% sqrtAtom 1116 268
private theorem sqrtBs45c_eq : sqrtBs45c = (sqrtAtom.bytes.drop 1116).take 268 := by decide

/-- Spilled `check.to_bytes()` bytes in `[sp' + 0 .. sp' + 228)` across `+0x2bc` and `+0x2c8`. -/
abbrev sqrtCheckSpillSlots (sp' : BitVec 64)
    (s1 s2 s3 s4 s5 s7 s8 s9 s13 s14 s15 s16 s17 s18 : BitVec 64)
    (s19 : BitVec 32) (s20 s21 s22 s23 s24 : BitVec 64)
    (s25 : BitVec 32) (s26 s27 : BitVec 64) : SepProp :=
  ptsToUninit sp' 8 ∗
  ptsToU64 (sp' + 8#64) .full s27 ∗
  ptsToU64 (sp' + 16#64) .full s26 ∗
  ptsToUninit (sp' + 24#64) 4 ∗
  ptsToU32 (sp' + 28#64) .full s25 ∗
  ptsTo (sp' + 32#64) .full (Arm64.leBytes64 s8 ++ Arm64.leBytes64 s9) ∗
  ptsToU64 (sp' + 48#64) .full s24 ∗
  ptsTo (sp' + 56#64) .full (Arm64.leBytes64 s22 ++ Arm64.leBytes64 s21) ∗
  ptsToU64 (sp' + 72#64) .full s23 ∗
  ptsTo (sp' + 80#64) .full (Arm64.leBytes64 s7 ++ Arm64.leBytes64 s5) ∗
  ptsToU64 (sp' + 96#64) .full s20 ∗
  ptsToU64 (sp' + 104#64) .full s3 ∗
  ptsToU64 (sp' + 112#64) .full s2 ∗
  ptsToU64 (sp' + 120#64) .full s15 ∗
  ptsToUninit (sp' + 128#64) 4 ∗
  ptsToU32 (sp' + 132#64) .full s19 ∗
  ptsTo (sp' + 136#64) .full (Arm64.leBytes64 s14 ++ Arm64.leBytes64 s16) ∗
  ptsToU64 (sp' + 152#64) .full s17 ∗
  ptsToU64 (sp' + 160#64) .full s4 ∗
  ptsToUninit (sp' + 168#64) 8 ∗
  ptsToU64 (sp' + 176#64) .full s18 ∗
  ptsToUninit (sp' + 184#64) 8 ∗
  ptsToU64 (sp' + 192#64) .full s13 ∗
  ptsToUninit (sp' + 200#64) 8 ∗
  ptsToU64 (sp' + 208#64) .full s1 ∗
  ptsToUninit (sp' + 216#64) 12

private theorem trunc8_zext64_32 (w : BitVec 32) :
    (BitVec.zeroExtend 64 w).truncate 8 = w.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 32 by omega]

theorem ptsToBytes8_off (sp' : BitVec 64) (off : Nat)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (ptsTo (sp' + BitVec.ofNat 64 off) .full [b0] ∗
     ptsTo (sp' + BitVec.ofNat 64 (off + 1)) .full [b1] ∗
     ptsTo (sp' + BitVec.ofNat 64 (off + 2)) .full [b2] ∗
     ptsTo (sp' + BitVec.ofNat 64 (off + 3)) .full [b3] ∗
     ptsTo (sp' + BitVec.ofNat 64 (off + 4)) .full [b4] ∗
     ptsTo (sp' + BitVec.ofNat 64 (off + 5)) .full [b5] ∗
     ptsTo (sp' + BitVec.ofNat 64 (off + 6)) .full [b6] ∗
     ptsTo (sp' + BitVec.ofNat 64 (off + 7)) .full [b7]) =
      ptsTo (sp' + BitVec.ofNat 64 off) .full [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have hstep (k : Nat) (x : BitVec 8) (xs : List (BitVec 8)) (h : xs.length < 16) :
      ptsTo (sp' + BitVec.ofNat 64 k) .full (x :: xs) =
        ptsTo (sp' + BitVec.ofNat 64 k) .full [x] ∗
        ptsTo (sp' + BitVec.ofNat 64 (k + 1)) .full xs := by
    change ptsTo _ .full ([x] ++ xs) = _
    rw [Carbon.ptsTo_append (by simp; omega)]
    dsimp only [List.length]
    rw [SqrtRatioSimd.bv64_add_ofNat_add sp' k 1]
  symm
  rw [hstep off b0 _ (by simp), hstep (off + 1) b1 _ (by simp),
      hstep (off + 2) b2 _ (by simp), hstep (off + 3) b3 _ (by simp),
      hstep (off + 4) b4 _ (by simp), hstep (off + 5) b5 _ (by simp),
      hstep (off + 6) b6 _ (by simp)]

theorem ptsToBytes32_off480 (sp' : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    (ptsTo (sp' + 480#64) .full [b0, b1, b2, b3, b4, b5, b6, b7] ∗
     ptsTo (sp' + 488#64) .full [b8, b9, b10, b11, b12, b13, b14, b15] ∗
     ptsTo (sp' + 496#64) .full [b16, b17, b18, b19, b20, b21, b22, b23] ∗
     ptsTo (sp' + 504#64) .full [b24, b25, b26, b27, b28, b29, b30, b31]) =
      ptsTo (sp' + 480#64) .full
        [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
         b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] := by
  symm
  change ptsTo (sp' + 480#64) .full
    ([b0, b1, b2, b3, b4, b5, b6, b7] ++
     ([b8, b9, b10, b11, b12, b13, b14, b15] ++
      ([b16, b17, b18, b19, b20, b21, b22, b23] ++
       [b24, b25, b26, b27, b28, b29, b30, b31]))) = _
  rw [Carbon.ptsTo_append (by simp), Carbon.ptsTo_append (by simp), Carbon.ptsTo_append (by simp)]
  dsimp only [List.length]
  simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]

private theorem spillSlots_to_uninit (sp' : BitVec 64)
    (s1 s2 s3 s4 s5 s7 s8 s9 s13 s14 s15 s16 s17 s18 : BitVec 64)
    (s19 : BitVec 32) (s20 s21 s22 s23 s24 : BitVec 64)
    (s25 : BitVec 32) (s26 s27 : BitVec 64) :
    (ptsToUninit sp' 8 ∗
     ptsToU64 (sp' + 8#64) .full s27 ∗
     ptsToU64 (sp' + 16#64) .full s26 ∗
     ptsToUninit (sp' + 24#64) 4 ∗
     ptsToU32 (sp' + 28#64) .full s25 ∗
     ptsTo (sp' + 32#64) .full (Arm64.leBytes64 s8 ++ Arm64.leBytes64 s9) ∗
     ptsToU64 (sp' + 48#64) .full s24 ∗
     ptsTo (sp' + 56#64) .full (Arm64.leBytes64 s22 ++ Arm64.leBytes64 s21) ∗
     ptsToU64 (sp' + 72#64) .full s23 ∗
     ptsTo (sp' + 80#64) .full (Arm64.leBytes64 s7 ++ Arm64.leBytes64 s5) ∗
     ptsToU64 (sp' + 96#64) .full s20 ∗
     ptsToU64 (sp' + 104#64) .full s3 ∗
     ptsToU64 (sp' + 112#64) .full s2 ∗
     ptsToU64 (sp' + 120#64) .full s15 ∗
     ptsToUninit (sp' + 128#64) 4 ∗
     ptsToU32 (sp' + 132#64) .full s19 ∗
     ptsTo (sp' + 136#64) .full (Arm64.leBytes64 s14 ++ Arm64.leBytes64 s16) ∗
     ptsToU64 (sp' + 152#64) .full s17 ∗
     ptsToU64 (sp' + 160#64) .full s4 ∗
     ptsToUninit (sp' + 168#64) 8 ∗
     ptsToU64 (sp' + 176#64) .full s18 ∗
     ptsToUninit (sp' + 184#64) 8 ∗
     ptsToU64 (sp' + 192#64) .full s13 ∗
     ptsToUninit (sp' + 200#64) 8 ∗
     ptsToU64 (sp' + 208#64) .full s1 ∗
     ptsToUninit (sp' + 216#64) 12) ⊢
      Carbon.bupd (ptsToUninit sp' 228) := by
  dsimp only [ptsToU64, ptsToU32]
  sep_rw [ptsTo_uninit_of_full (sp' + 8#64), ptsTo_uninit_of_full (sp' + 16#64),
          ptsTo_uninit_of_full (sp' + 28#64), ptsTo_uninit_of_full (sp' + 32#64),
          ptsTo_uninit_of_full (sp' + 48#64), ptsTo_uninit_of_full (sp' + 56#64),
          ptsTo_uninit_of_full (sp' + 72#64), ptsTo_uninit_of_full (sp' + 80#64),
          ptsTo_uninit_of_full (sp' + 96#64), ptsTo_uninit_of_full (sp' + 104#64),
          ptsTo_uninit_of_full (sp' + 112#64), ptsTo_uninit_of_full (sp' + 120#64),
          ptsTo_uninit_of_full (sp' + 132#64), ptsTo_uninit_of_full (sp' + 136#64),
          ptsTo_uninit_of_full (sp' + 152#64), ptsTo_uninit_of_full (sp' + 160#64),
          ptsTo_uninit_of_full (sp' + 176#64), ptsTo_uninit_of_full (sp' + 192#64),
          ptsTo_uninit_of_full (sp' + 208#64)]
  simp only [List.length_append, Arm64.leBytes64, Arm64.leBytes32, List.length_cons,
    List.length_nil, Nat.reduceAdd]
  have heq :
      ptsToUninit sp' 228 =
        (ptsToUninit sp' 8 ∗ ptsToUninit (sp' + 8#64) 8 ∗ ptsToUninit (sp' + 16#64) 8 ∗
         ptsToUninit (sp' + 24#64) 4 ∗ ptsToUninit (sp' + 28#64) 4 ∗ ptsToUninit (sp' + 32#64) 16 ∗
         ptsToUninit (sp' + 48#64) 8 ∗ ptsToUninit (sp' + 56#64) 16 ∗ ptsToUninit (sp' + 72#64) 8 ∗
         ptsToUninit (sp' + 80#64) 16 ∗ ptsToUninit (sp' + 96#64) 8 ∗ ptsToUninit (sp' + 104#64) 8 ∗
         ptsToUninit (sp' + 112#64) 8 ∗ ptsToUninit (sp' + 120#64) 8 ∗ ptsToUninit (sp' + 128#64) 4 ∗
         ptsToUninit (sp' + 132#64) 4 ∗ ptsToUninit (sp' + 136#64) 16 ∗ ptsToUninit (sp' + 152#64) 8 ∗
         ptsToUninit (sp' + 160#64) 8 ∗ ptsToUninit (sp' + 168#64) 8 ∗ ptsToUninit (sp' + 176#64) 8 ∗
         ptsToUninit (sp' + 184#64) 8 ∗ ptsToUninit (sp' + 192#64) 8 ∗ ptsToUninit (sp' + 200#64) 8 ∗
         ptsToUninit (sp' + 208#64) 8 ∗ ptsToUninit (sp' + 216#64) 12) := by
    rw [ptsToUninit_add (m := 8) (n := 220) (by decide),
        ptsToUninit_add (m := 8) (n := 212) (by decide),
        ptsToUninit_add (m := 8) (n := 204) (by decide),
        ptsToUninit_add (m := 4) (n := 200) (by decide),
        ptsToUninit_add (m := 4) (n := 196) (by decide),
        ptsToUninit_add (m := 16) (n := 180) (by decide),
        ptsToUninit_add (m := 8) (n := 172) (by decide),
        ptsToUninit_add (m := 16) (n := 156) (by decide),
        ptsToUninit_add (m := 8) (n := 148) (by decide),
        ptsToUninit_add (m := 16) (n := 132) (by decide),
        ptsToUninit_add (m := 8) (n := 124) (by decide),
        ptsToUninit_add (m := 8) (n := 116) (by decide),
        ptsToUninit_add (m := 8) (n := 108) (by decide),
        ptsToUninit_add (m := 8) (n := 100) (by decide),
        ptsToUninit_add (m := 4) (n := 96) (by decide),
        ptsToUninit_add (m := 4) (n := 92) (by decide),
        ptsToUninit_add (m := 16) (n := 76) (by decide),
        ptsToUninit_add (m := 8) (n := 68) (by decide),
        ptsToUninit_add (m := 8) (n := 60) (by decide),
        ptsToUninit_add (m := 8) (n := 52) (by decide),
        ptsToUninit_add (m := 8) (n := 44) (by decide),
        ptsToUninit_add (m := 8) (n := 36) (by decide),
        ptsToUninit_add (m := 8) (n := 28) (by decide),
        ptsToUninit_add (m := 8) (n := 20) (by decide),
        ptsToUninit_add (m := 8) (n := 12) (by decide)]
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  rw [heq]
  refine Entails.trans ?_ (Carbon.bupd_intro _)
  sep_frame

/-! ## 2. Stage 2b (`+0x45c .. +0x56c`): `neg_u.to_bytes()` Tail & Second `ct_eq` -/

set_option maxHeartbeats 400000 in
private theorem sqrt_ratio_from_45c
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded sqrtAtom pl)
    (hro_sqrt : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom pl)
    (hro_cst140 : ctx ⊢ RODataAtomLoaded cst16_off140Atom pl)
    (outPtr uPtr vPtr : BitVec 64) (dqU dqV : Dfrac) (u v r0 check neg_u : Fe51)
    (c1 : Bool) (rbOrig rbMid : MachineRegs)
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
    (hcsp :
      CalleeSavedPreserved
        { rbOrig with
          x19 := rbMid.x19, x20 := rbMid.x20, x21 := rbMid.x21, x22 := rbMid.x22, x23 := rbMid.x23,
          x24 := neg_u.l3, x25 := neg_u.l4, x26 := neg_u.l0, x27 := neg_u.l1, x28 := neg_u.l2,
          x29 := rbOrig.sp - 720#64 + 624#64, sp := rbOrig.sp - 720#64 }
        rbMid)
    (hx0 : rbMid.x0 = rbOrig.sp - 720#64 + 480#64)
    (hx1 : rbMid.x1 = rbOrig.sp - 720#64 + 528#64)
    (hx8 : rbMid.x8 = (fe51WeakReduce neg_u.l0 neg_u.l1 neg_u.l2 neg_u.l3 neg_u.l4).l4)
    (hx9 : rbMid.x9 = (fe51WeakReduce neg_u.l0 neg_u.l1 neg_u.l2 neg_u.l3 neg_u.l4).l3)
    (hx10 : rbMid.x10 = (fe51WeakReduce neg_u.l0 neg_u.l1 neg_u.l2 neg_u.l3 neg_u.l4).l2)
    (hx11 :
      let r := fe51WeakReduce neg_u.l0 neg_u.l1 neg_u.l2 neg_u.l3 neg_u.l4
      let u0 := r.l0 + fe51Quot r * 19#64
      rbMid.x11 = r.l1 + (u0 >>> 51))
    (hx12 :
      let r := fe51WeakReduce neg_u.l0 neg_u.l1 neg_u.l2 neg_u.l3 neg_u.l4
      rbMid.x12 = r.l0 + fe51Quot r * 19#64)
    (hx13 :
      let r := fe51WeakReduce neg_u.l0 neg_u.l1 neg_u.l2 neg_u.l3 neg_u.l4
      rbMid.x13 = (r.l0 + fe51Quot r * 19#64) >>> 8)
    (hx14 :
      let r := fe51WeakReduce neg_u.l0 neg_u.l1 neg_u.l2 neg_u.l3 neg_u.l4
      rbMid.x14 = (r.l0 + fe51Quot r * 19#64) >>> 16)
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
    let r := fe51WeakReduce neg_u.l0 neg_u.l1 neg_u.l2 neg_u.l3 neg_u.l4
    let u0 := r.l0 + fe51Quot r * 19#64
    Reaches onExit
      (pl.atomAddr sqrtAtom.id + 0x45c#64)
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
        ptsTo (sp' + 480#64) .full (natToLeBytes 32 (fe51ToFp check)) ∗
        ptsToUninit (sp' + 512#64) 16 ∗
        ptsTo (sp' + 528#64) .full [u0.truncate 8] ∗
        ptsToUninit (sp' + 529#64) 31 ∗
        ptsToUninit (sp' + 560#64) 8 ∗
        ptsToUninit (sp' + 568#64) 56 ∗
        sqrtSavedRegs sp' rbOrig ∗
        ptsToUninit outPtr 48 ∗
        ptsTo uPtr dqU (fe51Bytes u) ∗
        ptsTo vPtr dqV (fe51Bytes v) ∗
        StackBelow sp' 1040)
      (sqrtRatioPost rbOrig outPtr uPtr vPtr dqU dqV u v) := by
  dsimp only at *
  let r := fe51WeakReduce neg_u.l0 neg_u.l1 neg_u.l2 neg_u.l3 neg_u.l4
  let u0 := r.l0 + fe51Quot r * 19#64
  have hmid :
      rbMid =
        { rbMid with
          x0 := rbOrig.sp - 720#64 + 480#64, x1 := rbOrig.sp - 720#64 + 528#64
          x8 := r.l4, x9 := r.l3, x10 := r.l2
          x11 := r.l1 + (u0 >>> 51), x12 := u0, x13 := u0 >>> 8, x14 := u0 >>> 16
          x24 := neg_u.l3, x25 := neg_u.l4, x26 := neg_u.l0, x27 := neg_u.l1, x28 := neg_u.l2,
          x29 := rbOrig.sp - 720#64 + 624#64, sp := rbOrig.sp - 720#64 } := by
    cases rbMid; cases hcsp; dsimp only [r, u0] at *; congr 1 <;> (first | rfl | assumption | (symm; assumption))
  rw [hmid]; clear hmid
  obtain ⟨sp', hsp'⟩ : ∃ sp', rbOrig.sp - 720#64 = sp' := ⟨_, rfl⟩
  have hsp'_align : sp'.toNat % 16 = 0 := by
    rw [← hsp', BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 720 ≤ _; omega)]
    change (rbOrig.sp.toNat - 720) % 16 = 0; omega
  rw [hsp']
  stack_frame split (sp' + 529#64)
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  apply reaches_with_subslice (idx := 21) hcode sqrtAtom_len sqrtBs45c_eq; intro hseg
  sym_block
  (conv => arg 2; rw [shiftPl_pc_end]; dsimp only [Nat.reduceAdd]); clear hseg
  simp only [hwByte6_bfi_sym_eq, hwByte12_ubfx_sym_eq, hwByte19_ubfx_sym_eq,
    hwByte25_ubfx_sym_eq, hwByte31_ubfx_sym_eq]
  have hc0 := fold_fe51Chunk0_off sp' 528 neg_u
  have hc1' := fold_fe51Chunk1_off sp' 528 neg_u
  have hc2' := fold_fe51Chunk2_off sp' 528 neg_u
  have hc3' := fold_fe51Chunk3_off sp' 528 neg_u
  have h4 := ptsTo_four_fe51Chunks_off sp' 528 neg_u hneg_u_w
  dsimp only [fe51WeakReduce, fe51Quot, Nat.reduceAdd] at hc0 hc1' hc2' hc3' h4
  sep_rw [hc0, hc1', hc2', hc3']
  sep_rw [h4]
  subst hsp'
  have hb480 : (rbOrig.sp - 720#64 + 480#64).toNat + 32 ≤ 2 ^ 64 := by
    have := rbOrig.sp.isLt
    rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 720 ≤ _; omega)]
    change ((rbOrig.sp.toNat - 720 + 480) % 18446744073709551616) + 32 ≤ 18446744073709551616; omega
  have hb528 : (rbOrig.sp - 720#64 + 528#64).toNat + 32 ≤ 2 ^ 64 := by
    have := rbOrig.sp.isLt
    rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 720 ≤ _; omega)]
    change ((rbOrig.sp.toNat - 720 + 528) % 18446744073709551616) + 32 ≤ 18446744073709551616; omega
  have hlA : (natToLeBytes 32 (fe51ToFp check)).length = 32 := by simp [natToLeBytes]
  have hlB : (natToLeBytes 32 (fe51ToFp neg_u)).length = 32 := by simp [natToLeBytes]
  generalize hbsA : natToLeBytes 32 (fe51ToFp check) = bsA at hlA ⊢
  generalize hbsB : natToLeBytes 32 (fe51ToFp neg_u) = bsB at hlB ⊢
  sym_call (hcteq 0x568 (by decide) (rbOrig.sp - 720#64 + 480#64) (rbOrig.sp - 720#64 + 528#64)
    .full .full bsA bsB)
  sym_open_inv as ⟨hx0_ct⟩
  sep_rw [ptsTo_uninit_of_full (rbOrig.sp - 720#64 + 480#64) bsA,
          ptsTo_uninit_of_full (rbOrig.sp - 720#64 + 528#64) bsB]
  rw [hlA, hlB]
  subst hbsA hbsB
  have hm480 :
      (ptsToUninit (rbOrig.sp - 720#64 + 480#64) 32 ∗ ptsToUninit (rbOrig.sp - 720#64 + 512#64) 16) =
        (ptsToUninit (rbOrig.sp - 720#64 + 480#64) 40 ∗ ptsToUninit (rbOrig.sp - 720#64 + 520#64) 8) := by
    have h1 := ptsToUninit_add (addr := rbOrig.sp - 720#64 + 480#64) (m := 32) (n := 16) (by decide)
    have h2 := ptsToUninit_add (addr := rbOrig.sp - 720#64 + 480#64) (m := 40) (n := 8) (by decide)
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod] at h1 h2
    exact h1.symm.trans h2
  have hm528 :
      (ptsToUninit (rbOrig.sp - 720#64 + 528#64) 32 ∗ ptsToUninit (rbOrig.sp - 720#64 + 560#64) 8) =
        ptsToUninit (rbOrig.sp - 720#64 + 528#64) 40 := by
    symm
    rw [ptsToUninit_add (addr := rbOrig.sp - 720#64 + 528#64) (m := 32) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  sep_rw [hm480, hm528]
  rw [hchk_fp, hneg_u_fp] at hx0_ct
  let_regs rb56c
  refine Reaches.mono_pre ?_
    (sqrt_ratio_from_56c hcode hro_sqrt hro_cst140 outPtr uPtr vPtr dqU dqV u v r0 check neg_u c1
      (natToLeBytes 32 (fpMul (fe51ToFp v) (fpSq (fe51ToFp r0))) == natToLeBytes 32 (fpNeg (fe51ToFp u)))
      rbOrig rb56c hout_bnd hsp_align hsp_bound hr0_t hchk_w hneg_u_w
      hr0_eq hchk_fp hneg_u_fp hc1 rfl hx0_ct ?_ hmul (hcteq 0x888 (by decide)) hbb)
  · sep_frame
  · repeat cases ‹CalleeSavedPreserved _ _›
    dsimp only [rb56c]
    refine
      { x19_eq := ?_, x20_eq := ?_, x21_eq := ?_, x22_eq := ?_, x23_eq := ?_
        x24_eq := ?_, x25_eq := ?_, x26_eq := ?_, x27_eq := ?_, x28_eq := ?_
        x29_eq := ?_, sp_eq := ?_, d8_eq := ?_, d9_eq := ?_, d10_eq := ?_
        d11_eq := ?_, d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;>
    repeat (first | rfl | assumption | (apply Eq.trans; assumption))

/-! ## 3. Stage 2a (`+0x2cc .. +0x45c`): Spill Reload & `neg_u = fe51Neg u` -/

set_option maxHeartbeats 400000 in
theorem sqrt_ratio_from_2cc
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded sqrtAtom pl)
    (hro_sqrt : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom pl)
    (hro_cst140 : ctx ⊢ RODataAtomLoaded cst16_off140Atom pl)
    (outPtr uPtr vPtr : BitVec 64) (dqU dqV : Dfrac) (u v r0 check : Fe51)
    (c1 : Bool) (rbOrig rbMid : MachineRegs)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 : BitVec 64)
    (s19 : BitVec 32) (s20 s21 s22 s23 s24 : BitVec 64)
    (s25 : BitVec 32) (s26 s27 s28 s29 s30 s31 : BitVec 64)
    (hout_bnd : outPtr.toNat + 48 ≤ 2 ^ 64) (_hu_bnd : uPtr.toNat + 40 ≤ 2 ^ 64)
    (hsp_align : rbOrig.sp.toNat % 16 = 0) (hsp_bound : 720 ≤ rbOrig.sp.toNat)
    (hu_w : Fe51Wide u) (hr0_t : Fe51Tight r0) (hchk_w : Fe51Wide check)
    (hr0_eq :
      fe51ToFp r0 =
        fpMul (fpMul (fe51ToFp u) (fpMul (fpSq (fe51ToFp v)) (fe51ToFp v)))
          (fpPow (fpMul (fe51ToFp u)
            (fpMul (fpSq (fpMul (fpSq (fe51ToFp v)) (fe51ToFp v))) (fe51ToFp v)))
            ((p25519 - 5) / 8)))
    (hchk_fp : fe51ToFp check = fpMul (fe51ToFp v) (fpSq (fe51ToFp r0)))
    (hc1 : c1 = (natToLeBytes 32 (fpMul (fe51ToFp v) (fpSq (fe51ToFp r0))) == natToLeBytes 32 (fe51ToFp u)))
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
    (hx0 : rbMid.x0 = if c1 then 1#64 else 0#64)
    (hcsp :
      CalleeSavedPreserved
        { rbOrig with
          x19 := s28, x20 := s31, x21 := uPtr, x22 := s30, x23 := s29,
          x24 := s12, x25 := s6, x26 := s0, x27 := s10, x28 := s11,
          x29 := rbOrig.sp - 720#64 + 624#64, sp := rbOrig.sp - 720#64 }
        rbMid)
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
      (pl.atomAddr sqrtAtom.id + 0x2cc#64)
      (ctx ∗
        regsOwn rbMid ∗
        sqrtCheckSpillSlots sp' s1 s2 s3 s4 s5 s7 s8 s9 s13 s14 s15 s16 s17 s18
          s19 s20 s21 s22 s23 s24 s25 s26 s27 ∗
        ptsToUninit (sp' + 228#64) 4 ∗
        ptsToUninit (sp' + 480#64) 32 ∗
        ptsToUninit (sp' + 528#64) 1 ∗
        ptsTo uPtr dqU (fe51Bytes u) ∗
        (ptsToU64 (sp' + 232#64) .full outPtr ∗
         ptsToUninit (sp' + 240#64) 80 ∗
         ptsTo (sp' + 320#64) .full (fe51Bytes r0) ∗
         ptsToUninit (sp' + 360#64) 32 ∗
         ptsToUninit (sp' + 392#64) 8 ∗
         ptsToUninit (sp' + 400#64) 32 ∗
         ptsToUninit (sp' + 432#64) 8 ∗
         ptsTo (sp' + 440#64) .full (fe51Bytes check) ∗
         ptsToUninit (sp' + 512#64) 16 ∗
         ptsToUninit (sp' + 529#64) 31 ∗
         ptsToUninit (sp' + 560#64) 8 ∗
         ptsToUninit (sp' + 568#64) 56 ∗
         sqrtSavedRegs sp' rbOrig ∗
         ptsToUninit outPtr 48 ∗
         ptsTo vPtr dqV (fe51Bytes v) ∗
         StackBelow sp' 1040))
      (sqrtRatioPost rbOrig outPtr uPtr vPtr dqU dqV u v) := by
  dsimp only
  have hmid :
      rbMid =
        { rbMid with
          x0 := if c1 then 1#64 else 0#64
          x19 := s28, x20 := s31, x21 := uPtr, x22 := s30, x23 := s29,
          x24 := s12, x25 := s6, x26 := s0, x27 := s10, x28 := s11,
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
    (ptsToU64 (sp' + 232#64) .full outPtr ∗
     ptsToUninit (sp' + 240#64) 80 ∗
     ptsTo (sp' + 320#64) .full (fe51Bytes r0) ∗
     ptsToUninit (sp' + 360#64) 32 ∗
     ptsToUninit (sp' + 392#64) 8 ∗
     ptsToUninit (sp' + 400#64) 32 ∗
     ptsToUninit (sp' + 432#64) 8 ∗
     ptsTo (sp' + 440#64) .full (fe51Bytes check) ∗
     ptsToUninit (sp' + 512#64) 16 ∗
     ptsToUninit (sp' + 529#64) 31 ∗
     ptsToUninit (sp' + 560#64) 8 ∗
     ptsToUninit (sp' + 568#64) 56 ∗
     sqrtSavedRegs sp' rbOrig ∗
     ptsToUninit outPtr 48 ∗
     ptsTo vPtr dqV (fe51Bytes v) ∗
     StackBelow sp' 1040) = F
  have hsplit_u :
      ptsTo uPtr dqU (fe51Bytes u) =
        (ptsToU64 uPtr dqU u.l0 ∗
         ptsToU64 (uPtr + 8#64) dqU u.l1 ∗
         ptsToU64 (uPtr + 16#64) dqU u.l2 ∗
         ptsToU64 (uPtr + 24#64) dqU u.l3 ∗
         ptsToU64 (uPtr + 32#64) dqU u.l4) :=
    Field51Base.ptsTo_fe51Bytes_eq uPtr dqU u
  sep_rw [hsplit_u]
  dsimp only [sqrtCheckSpillSlots]
  conv => arg 3; rw [ptsToUninit_32_split_off sp' 480]; simp only [Nat.reduceAdd]
  apply reaches_with_subslice (idx := 20) hcode sqrtAtom_len sqrtBs2cca_eq; intro hsegA
  sym_block
  (conv => arg 2; rw [shiftPl_pc_end]; simp only [Nat.reduceAdd]); clear hsegA
  apply reaches_with_subslice (idx := 32) hcode sqrtAtom_len sqrtBs2ccb_eq; intro hsegB
  sym_block
  (conv => arg 2; rw [shiftPl_pc_end]; simp only [Nat.reduceAdd]); clear hsegB
  have hm51_lit : (2251799813685247#64 : BitVec 64) = mask51 := rfl
  have hb0_lit : (36028797018963664#64 : BitVec 64) = bias16_0 := rfl
  have hbk_lit : (36028797018963952#64 : BitVec 64) = bias16_k := rfl
  have htrunc01 : BitVec.truncate 32 (if c1 then 1#64 else 0#64) = if c1 then 1#32 else 0#32 := by
    cases c1 <;> rfl
  conv =>
    arg 3
    simp (config := { singlePass := true }) only [hm51_lit, hb0_lit, hbk_lit, zext64_trunc32_19,
      trunc8_zext64_32, htrunc01]
    simp (config := { singlePass := true }) only [umaddl_ushr51_19]
    simp (config := { singlePass := true }) only [umaddl_ushr51_19]
  have hb0 := ptsToBytes8_off sp' 480
    (s0.truncate 8) (s1.truncate 8) (s2.truncate 8) (s3.truncate 8)
    (s4.truncate 8) (s5.truncate 8) (s6.truncate 8) (s7.truncate 8)
  have hb1 := ptsToBytes8_off sp' 488
    (s8.truncate 8) (s9.truncate 8) (s10.truncate 8) (s11.truncate 8)
    (s12.truncate 8) (s13.truncate 8) (s14.truncate 8) (s15.truncate 8)
  have hb2 := ptsToBytes8_off sp' 496
    (s16.truncate 8) (s17.truncate 8) (s18.truncate 8) (s19.truncate 8)
    (s20.truncate 8) (s21.truncate 8) (s22.truncate 8) (s23.truncate 8)
  have hb3 := ptsToBytes8_off sp' 504
    (s24.truncate 8) (s25.truncate 8) (s26.truncate 8) (s27.truncate 8)
    (s28.truncate 8) (s29.truncate 8) (s30.truncate 8) (s31.truncate 8)
  simp only [Nat.reduceAdd] at hb0 hb1 hb2 hb3
  sep_rw [hb0, hb1, hb2, hb3]
  sep_rw [ptsToBytes32_off480 sp']
  sep_rw [← hsplit_u]
  rw [hspills_eq]
  have hneg_props := fe51Neg_props hu_w
  subst hF hPost hsp'
  (conv in (regsOwn _) => rw [sqrt_fp_sub144, sqrt_fp_sub96])
  sep_rw [spillSlots_to_uninit (rbOrig.sp - 720#64)
    s1 s2 s3 s4 s5 s7 s8 s9 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27]
  let_regs rb45c
  refine Reaches.mono_pre (by sep_frame)
    (sqrt_ratio_from_45c hcode hro_sqrt hro_cst140 outPtr uPtr vPtr dqU dqV u v r0 check (fe51Neg u)
      c1 rbOrig rb45c hout_bnd hsp_align hsp_bound hr0_t hchk_w hneg_props.1.toWide
      hr0_eq hchk_fp hneg_props.2 hc1 ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl hmul hcteq hbb)
  repeat cases ‹CalleeSavedPreserved _ _›
  dsimp only [rb45c]
  refine
    { x19_eq := ?_, x20_eq := ?_, x21_eq := ?_, x22_eq := ?_, x23_eq := ?_
      x24_eq := ?_, x25_eq := ?_, x26_eq := ?_, x27_eq := ?_, x28_eq := ?_
      x29_eq := ?_, sp_eq := ?_, d8_eq := ?_, d9_eq := ?_, d10_eq := ?_
      d11_eq := ?_, d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;>
  repeat (first | rfl | assumption | (apply Eq.trans; assumption))

end LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioStage2
