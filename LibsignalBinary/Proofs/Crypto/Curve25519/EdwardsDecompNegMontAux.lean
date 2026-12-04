/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSimd
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSubslice
meta import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSubslice
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompMath

/-!
# Verification of `EdwardsPoint::compress` (`EdwardsDecompNegMontAux`)

Proves `0-sorry` `AbiCallOk` contracts `edwards_compress_ctx_ok`, `edwards_compress_atom_ok`,
and `edwards_compress_sym_ok` for `EdwardsPoint::compress` in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompNegMontAux

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiCallOk Reaches CalleeSavedPreserved
  regsOwn StackBelow ptsTo ptsToUninit ptsToU64 ptsToU128 sepExists)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Common (EdPoint edOnCurve encodeEd fpInv)
open LibsignalBinary.Generated.Crypto (
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
  rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501AtomId
  rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq fe51ToFp Fe51Wide
  fe51WeakReduce fe51Quot subtleBlackBoxU8Sym fe51MulSym fe51Pow2kSym
  subtleBlackBoxU8Spec subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (
  subtle_black_box_u8_atom_ok umaddl_ushr51_19 zext64_trunc32_19
  hwByte6_bfi_sym_eq hwByte12_ubfx_sym_eq hwByte19_ubfx_sym_eq
  hwByte25_ubfx_sym_eq)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath (
  fe51_is_negative_bit inv_chain_eq)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSimd (
  bv64_neg_lit bv64_add_lit bv64_add_ofNat_add fe51Bytes_ptsToU128_eq
  ptsToUninit_32_split_dst)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioSubslice (
  reaches_with_subslice shiftPl_pc_end)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes ed51PtsTo ptsTo_ed51Bytes_eq Ed51Valid edwardsCompressSpec)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec fe51MulSpec_frameX16 fe51MulSpec_frameX30 fe51Pow2kSpec fe51Pow2kSpec_frameX16
  fe51Pow2kSpec_frameX30 fe51Pow22501Spec fe51Pow22501Spec_frameX16 fe51Pow22501Spec_frameX30
  edwardsCompressSym)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompMath (
  ed51Valid_affine_coords compress_set_sign_eq_encodeEd)

set_option allowUnsafeReducibility true
attribute [local irreducible]
  VerifiedLibraries.Common.p25519 VerifiedLibraries.Common.fpAdd VerifiedLibraries.Common.fpSub
  VerifiedLibraries.Common.fpNeg VerifiedLibraries.Common.fpMul VerifiedLibraries.Common.fpSq
  fpInv VerifiedLibraries.Common.fpPow encodeEd EdwardsModelsDefs.iterFpSq fe51ToFp

attribute [local simp] fe51MulSpec_frameX16 fe51MulSpec_frameX30 fe51Pow2kSpec_frameX16
  fe51Pow2kSpec_frameX30 fe51Pow22501Spec_frameX16 fe51Pow22501Spec_frameX30
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30

abbrev compressAtom := rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom
abbrev mulAtom := rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
abbrev pow2kAtom := rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom
abbrev pow22501Atom := rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
abbrev bbAtom := rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom

@[expose] def edwardsCompressCallOffsets : List Nat := [0x34, 0x68, 0x78, 0x88, 0x98, 0x230]

private theorem compressAtom_len : compressAtom.bytes.length = 816 := by decide
private def compBs09c : List (BitVec 8) := slice_atom_bytes% compressAtom 156 404
private theorem compBs09c_eq : compBs09c = (compressAtom.bytes.drop 156).take 404 := by decide
private def compBs234 : List (BitVec 8) := slice_atom_bytes% compressAtom 564 248
private theorem compBs234_eq : compBs234 = (compressAtom.bytes.drop 564).take 248 := by decide

private theorem ptsTo_pair64_eq (addr : BitVec 64) (dq : Dfrac) (a b : BitVec 64) :
    ptsTo addr dq (Arm64.leBytes64 a ++ Arm64.leBytes64 b) =
      (ptsToU64 addr dq a ∗ ptsToU64 (addr + 8#64) dq b) := by
  rw [Carbon.ptsTo_append (by simp)]; rfl

private theorem ptsTo_pair64_sp (sp' : BitVec 64) (off : Nat) (dq : Dfrac) (a b : BitVec 64) :
    ptsTo (sp' + BitVec.ofNat 64 off) dq (Arm64.leBytes64 a ++ Arm64.leBytes64 b) =
      (ptsToU64 (sp' + BitVec.ofNat 64 off) dq a ∗
       ptsToU64 (sp' + BitVec.ofNat 64 ((off + 8) % 18446744073709551616)) dq b) := by
  rw [ptsTo_pair64_eq, BitVec.add_assoc, bv64_add_lit]

private theorem ptsTo_pair128_eq (addr : BitVec 64) (dq : Dfrac) (a b : BitVec 128) :
    ptsTo addr dq (Arm64.leBytes128 a ++ Arm64.leBytes128 b) =
      (ptsToU128 addr dq a ∗ ptsToU128 (addr + 16#64) dq b) := by
  rw [Carbon.ptsTo_append (by simp [Arm64.leBytes128, Arm64.leBytes64])]; rfl

private theorem fold_u64 (a : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsTo a dq (Arm64.leBytes64 v) = ptsToU64 a dq v := rfl

private theorem fold_u128 (a : BitVec 64) (dq : Dfrac) (v : BitVec 128) :
    ptsTo a dq (Arm64.leBytes128 v) = ptsToU128 a dq v := rfl

private theorem add416_add96_cancel (sp : BitVec 64) :
    ((sp - 512#64) + 416#64) + 96#64 = sp := by
  rw [BitVec.add_assoc, show (416#64 : BitVec 64) + 96#64 = 512#64 from rfl, BitVec.sub_add_cancel]

private theorem comp_fp_eq (sp : BitVec 64) : sp - 96#64 = (sp - 512#64) + 416#64 := by
  rw [show sp - 512#64 = (sp - 96#64) - 416#64 by rw [BitVec.sub_sub]; rfl, BitVec.sub_add_cancel]

private theorem comp_fp_sub96 (sp' : BitVec 64) : (sp' + 416#64) - 96#64 = sp' + 320#64 := by
  simp only [BitVec.sub_eq_add_neg, bv64_neg_lit, BitVec.add_assoc, bv64_add_lit,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod]

private theorem comp_fp_sub192 (sp' : BitVec 64) : (sp' + 416#64) - 192#64 = sp' + 224#64 := by
  simp only [BitVec.sub_eq_add_neg, bv64_neg_lit, BitVec.add_assoc, bv64_add_lit,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod]

private theorem comp_fp_sub144 (sp' : BitVec 64) : (sp' + 416#64) - 144#64 = sp' + 272#64 := by
  simp only [BitVec.sub_eq_add_neg, bv64_neg_lit, BitVec.add_assoc, bv64_add_lit,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod]

private theorem hwByte31_compress_sym_eq (u4 : BitVec 64) (neg : Bool) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64
            (BitVec.truncate 32 (u4 >>> 44 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 7 - 1))) |||
           BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (if neg then 1#8 else 0#8) <<< 7)))) =
      (((u4 &&& mask51) >>> 44).truncate 8 ||| (if neg then 0x80#8 else 0x00#8)) := by
  cases neg <;> {
    dsimp only [Nat.shiftLeft]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mask51]
  }

private theorem trunc8_and1_w32 (u0 : BitVec 64) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 u0 &&& 1#32)) =
      (u0 &&& 1#64).truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem ptsToBytes8_dst_local (dst : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (ptsTo dst .full [b0] ∗ ptsTo (dst + 1#64) .full [b1] ∗
     ptsTo (dst + 2#64) .full [b2] ∗ ptsTo (dst + 3#64) .full [b3] ∗
     ptsTo (dst + 4#64) .full [b4] ∗ ptsTo (dst + 5#64) .full [b5] ∗
     ptsTo (dst + 6#64) .full [b6] ∗ ptsTo (dst + 7#64) .full [b7]) =
      ptsTo dst .full [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have hc0 (x : BitVec 8) (xs : List (BitVec 8)) (h : xs.length < 16) :
      ptsTo dst .full (x :: xs) = ptsTo dst .full [x] ∗ ptsTo (dst + 1#64) .full xs := by
    change ptsTo _ .full ([x] ++ xs) = _; rw [Carbon.ptsTo_append (by simp; omega)]; rfl
  have hc (k : Nat) (x : BitVec 8) (xs : List (BitVec 8)) (h : xs.length < 16) :
      ptsTo (dst + BitVec.ofNat 64 k) .full (x :: xs) =
        ptsTo (dst + BitVec.ofNat 64 k) .full [x] ∗ ptsTo (dst + BitVec.ofNat 64 (k + 1)) .full xs := by
    change ptsTo _ .full ([x] ++ xs) = _
    rw [Carbon.ptsTo_append (by simp; omega)]; dsimp only [List.length]; rw [bv64_add_ofNat_add]
  symm
  rw [hc0 b0 _ (by simp), hc 1 b1 _ (by simp), hc 2 b2 _ (by simp), hc 3 b3 _ (by simp),
      hc 4 b4 _ (by simp), hc 5 b5 _ (by simp), hc 6 b6 _ (by simp)]

private theorem reassociate_sp_0_8_16 (sp' a b c : BitVec 64) :
    (ptsTo sp' .full (Arm64.leBytes64 a ++ Arm64.leBytes64 b) ∗
     ptsTo (sp' + 16#64) .full (Arm64.leBytes64 c)) =
    (ptsToU64 sp' .full a ∗
     ptsTo (sp' + 8#64) .full (Arm64.leBytes64 b ++ Arm64.leBytes64 c)) := by
  rw [ptsTo_pair64_eq sp' .full a b, ptsTo_pair64_eq (sp' + 8#64) .full b c, fold_u64]
  simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod, Carbon.sepConj_assoc]

private def rawChunk0 (u0 u1 : BitVec 64) : List (BitVec 8) :=
  [u0.truncate 8, (u0 >>> 8).truncate 8, (u0 >>> 16).truncate 8,
   (u0 >>> 24).truncate 8, (u0 >>> 32).truncate 8, (u0 >>> 40).truncate 8,
   (((u0 &&& mask51) >>> 48) ||| ((u1 &&& mask51) <<< 3)).truncate 8, (u1 >>> 5).truncate 8]

private def rawChunk1 (u1 u2 : BitVec 64) : List (BitVec 8) :=
  [(u1 >>> 13).truncate 8, (u1 >>> 21).truncate 8, (u1 >>> 29).truncate 8,
   (u1 >>> 37).truncate 8, (((u1 &&& mask51) >>> 45) ||| ((u2 &&& mask51) <<< 6)).truncate 8,
   (u2 >>> 2).truncate 8, (u2 >>> 10).truncate 8, (u2 >>> 18).truncate 8]

private def rawChunk2 (u2 u3 : BitVec 64) : List (BitVec 8) :=
  [(u2 >>> 26).truncate 8, (u2 >>> 34).truncate 8, (u2 >>> 42).truncate 8,
   (((u2 &&& mask51) >>> 50) ||| ((u3 &&& mask51) <<< 1)).truncate 8,
   (u3 >>> 7).truncate 8, (u3 >>> 15).truncate 8, (u3 >>> 23).truncate 8, (u3 >>> 31).truncate 8]

private def rawChunk3Signed (u3 u4 : BitVec 64) (neg : Bool) : List (BitVec 8) :=
  [(u3 >>> 39).truncate 8, (((u3 &&& mask51) >>> 47) ||| ((u4 &&& mask51) <<< 4)).truncate 8,
   (u4 >>> 4).truncate 8, (u4 >>> 12).truncate 8, (u4 >>> 20).truncate 8,
   (u4 >>> 28).truncate 8, (u4 >>> 36).truncate 8,
   ((u4 &&& mask51) >>> 44).truncate 8 ||| (if neg then 0x80#8 else 0x00#8)]

private def pack32Signed (u0 u1 u2 u3 u4 : BitVec 64) (neg : Bool) : List (BitVec 8) :=
  rawChunk0 u0 u1 ++ rawChunk1 u1 u2 ++ rawChunk2 u2 u3 ++ rawChunk3Signed u3 u4 neg

private theorem fold_rawChunk0_dst (dst u0 u1 : BitVec 64) :
    (ptsTo dst .full [u0.truncate 8] ∗ ptsTo (dst + 1#64) .full [(u0 >>> 8).truncate 8] ∗
     ptsTo (dst + 2#64) .full [(u0 >>> 16).truncate 8] ∗ ptsTo (dst + 3#64) .full [(u0 >>> 24).truncate 8] ∗
     ptsTo (dst + 4#64) .full [(u0 >>> 32).truncate 8] ∗ ptsTo (dst + 5#64) .full [(u0 >>> 40).truncate 8] ∗
     ptsTo (dst + 6#64) .full [(((u0 &&& mask51) >>> 48) ||| ((u1 &&& mask51) <<< 3)).truncate 8] ∗
     ptsTo (dst + 7#64) .full [(u1 >>> 5).truncate 8]) =
      ptsTo dst .full (rawChunk0 u0 u1) :=
  ptsToBytes8_dst_local dst _ _ _ _ _ _ _ _

private theorem fold_rawChunk1_dst (dst u1 u2 : BitVec 64) :
    (ptsTo (dst + 8#64) .full [(u1 >>> 13).truncate 8] ∗ ptsTo (dst + 9#64) .full [(u1 >>> 21).truncate 8] ∗
     ptsTo (dst + 10#64) .full [(u1 >>> 29).truncate 8] ∗ ptsTo (dst + 11#64) .full [(u1 >>> 37).truncate 8] ∗
     ptsTo (dst + 12#64) .full [(((u1 &&& mask51) >>> 45) ||| ((u2 &&& mask51) <<< 6)).truncate 8] ∗
     ptsTo (dst + 13#64) .full [(u2 >>> 2).truncate 8] ∗ ptsTo (dst + 14#64) .full [(u2 >>> 10).truncate 8] ∗
     ptsTo (dst + 15#64) .full [(u2 >>> 18).truncate 8]) =
      ptsTo (dst + 8#64) .full (rawChunk1 u1 u2) := by
  dsimp only [rawChunk1]
  simpa only [bv64_add_ofNat_add, Nat.reduceAdd] using
    ptsToBytes8_dst_local (dst + 8#64) _ _ _ _ _ _ _ _

private theorem fold_rawChunk2_dst (dst u2 u3 : BitVec 64) :
    (ptsTo (dst + 16#64) .full [(u2 >>> 26).truncate 8] ∗ ptsTo (dst + 17#64) .full [(u2 >>> 34).truncate 8] ∗
     ptsTo (dst + 18#64) .full [(u2 >>> 42).truncate 8] ∗
     ptsTo (dst + 19#64) .full [(((u2 &&& mask51) >>> 50) ||| ((u3 &&& mask51) <<< 1)).truncate 8] ∗
     ptsTo (dst + 20#64) .full [(u3 >>> 7).truncate 8] ∗ ptsTo (dst + 21#64) .full [(u3 >>> 15).truncate 8] ∗
     ptsTo (dst + 22#64) .full [(u3 >>> 23).truncate 8] ∗ ptsTo (dst + 23#64) .full [(u3 >>> 31).truncate 8]) =
      ptsTo (dst + 16#64) .full (rawChunk2 u2 u3) := by
  dsimp only [rawChunk2]
  simpa only [bv64_add_ofNat_add, Nat.reduceAdd] using
    ptsToBytes8_dst_local (dst + 16#64) _ _ _ _ _ _ _ _

private theorem fold_rawChunk3Signed_dst (dst u3 u4 : BitVec 64) (neg : Bool) :
    (ptsTo (dst + 24#64) .full [(u3 >>> 39).truncate 8] ∗
     ptsTo (dst + 25#64) .full [(((u3 &&& mask51) >>> 47) ||| ((u4 &&& mask51) <<< 4)).truncate 8] ∗
     ptsTo (dst + 26#64) .full [(u4 >>> 4).truncate 8] ∗
     ptsTo (dst + 27#64) .full [(u4 >>> 12).truncate 8] ∗
     ptsTo (dst + 28#64) .full [(u4 >>> 20).truncate 8] ∗
     ptsTo (dst + 29#64) .full [(u4 >>> 28).truncate 8] ∗
     ptsTo (dst + 30#64) .full [(u4 >>> 36).truncate 8] ∗
     ptsTo (dst + 31#64) .full [((u4 &&& mask51) >>> 44).truncate 8 ||| (if neg then 0x80#8 else 0x00#8)]) =
      ptsTo (dst + 24#64) .full (rawChunk3Signed u3 u4 neg) := by
  dsimp only [rawChunk3Signed]
  simpa only [bv64_add_ofNat_add, Nat.reduceAdd] using
    ptsToBytes8_dst_local (dst + 24#64) _ _ _ _ _ _ _ _

private theorem ptsTo_four_rawChunks_dst (dst u0 u1 u2 u3 u4 : BitVec 64) (neg : Bool) :
    (ptsTo dst .full (rawChunk0 u0 u1) ∗
     ptsTo (dst + 8#64) .full (rawChunk1 u1 u2) ∗
     ptsTo (dst + 16#64) .full (rawChunk2 u2 u3) ∗
     ptsTo (dst + 24#64) .full (rawChunk3Signed u3 u4 neg)) =
      ptsTo dst .full (pack32Signed u0 u1 u2 u3 u4 neg) := by
  have h0 : (rawChunk0 u0 u1).length = 8 := rfl
  have h1 : (rawChunk1 u1 u2).length = 8 := rfl
  have h2 : (rawChunk2 u2 u3).length = 8 := rfl
  have h3 : (rawChunk3Signed u3 u4 neg).length = 8 := rfl
  symm; dsimp only [pack32Signed]; simp only [List.append_assoc]
  rw [Carbon.ptsTo_append (by simp [h0, h1, h2, h3]), h0,
      Carbon.ptsTo_append (by simp [h1, h2, h3]), h1, bv64_add_ofNat_add,
      Carbon.ptsTo_append (by simp [h2, h3]), h2, bv64_add_ofNat_add]

private theorem pack32Signed_eq_encodeEd (yAff : Fe51) (hy_w : Fe51Wide yAff)
    (P : EdPoint) (hon : edOnCurve P = true) (hy_fp : fe51ToFp yAff = P.y) :
    let r := fe51WeakReduce yAff.l0 yAff.l1 yAff.l2 yAff.l3 yAff.l4
    let u0 := r.l0 + fe51Quot r * 19#64
    let u1 := r.l1 + (u0 >>> 51)
    let u2 := r.l2 + (u1 >>> 51)
    let u3 := r.l3 + (u2 >>> 51)
    let u4 := r.l4 + (u3 >>> 51)
    pack32Signed u0 u1 u2 u3 u4 (P.x % 2 == 1) = encodeEd P := by
  have hY := SqrtRatioSimd.fe51Chunks_append_eq yAff hy_w
  rw [hy_fp] at hY
  dsimp only [SqrtRatioSimd.fe51Chunk0, SqrtRatioSimd.fe51Chunk1,
    SqrtRatioSimd.fe51Chunk2, SqrtRatioSimd.fe51Chunk3,
    pack32Signed, rawChunk0, rawChunk1, rawChunk2, rawChunk3Signed] at hY ⊢
  simp only [List.cons_append, List.nil_append] at hY ⊢
  exact compress_set_sign_eq_encodeEd hon _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hY

set_option maxHeartbeats 800000 in
private theorem compress_pack_from_234
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded compressAtom pl)
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (rbOrig rbMid : MachineRegs) (u0 u1 u2 u3 u4 : BitVec 64) (neg : Bool)
    (hsp_align : rbOrig.sp.toNat % 16 = 0) (hsp_bound : 512 ≤ rbOrig.sp.toNat)
    (henc : pack32Signed u0 u1 u2 u3 u4 neg = encodeEd P)
    (_hcsp : CalleeSavedPreserved
      { rbOrig with
        x19 := rbMid.x19, x20 := rbMid.x20, x21 := rbMid.x21, x22 := rbMid.x22,
        x23 := rbMid.x23, x24 := rbMid.x24, x25 := rbMid.x25, x26 := rbMid.x26,
        x27 := rbMid.x27, x28 := rbMid.x28, x29 := rbMid.x29, sp := rbMid.sp }
      rbMid)
    (hx0 : rbMid.x0 = BitVec.zeroExtend 64 (BitVec.truncate 8 (if neg = true then 1#64 else 0#64)))
    (hx19 : rbMid.x19 = outPtr)
    (hx20 : rbMid.x20 = u0 >>> 16) (hx21 : rbMid.x21 = u0 >>> 24)
    (hx22 : rbMid.x22 = u0 >>> 32) (hx23 : rbMid.x23 = u1 >>> 5)
    (hx24 : rbMid.x24 = u0 >>> 40)
    (hx25 : rbMid.x25 = u4 >>> 44 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 7 - 1))
    (hx26 : rbMid.x26 = u0) (hx27 : rbMid.x27 = u0 >>> 8)
    (hx28 : rbMid.x28 = BitVec.zeroExtend 64 (BitVec.truncate 32
      (if (Arm64.BitfieldOp.BFM == Arm64.BitfieldOp.UBFM) = true then
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 u1) <<< 3))
      else
        BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (u0 >>> 48)) &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 29 - 1) <<< 3) |||
            (BitVec.zeroExtend 64 (BitVec.truncate 32 u1) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 29 - 1)) <<< 3)))))
    (hx29 : rbMid.x29 = rbOrig.sp - 512#64 + 416#64)
    (hsp_mid : rbMid.sp = rbOrig.sp - 512#64) :
    let sp := rbOrig.sp
    Reaches onExit (pl.atomAddr compressAtom.id + 564#64)
      (ctx ∗
        regsOwn rbMid ∗
        StackBelow (sp - 512#64) 1040 ∗
        ptsTo (sp - 512#64) .full (Arm64.leBytes64 (u1 >>> 13) ++ Arm64.leBytes64 (u1 >>> 29)) ∗
        ptsTo (sp - 512#64 + 16#64) .full (Arm64.leBytes64 (u1 >>> 21)) ∗
        ptsToUninit (sp - 512#64 + 24#64) 4 ∗
        ptsTo (sp - 512#64 + 28#64) .full
          (Arm64.leBytes32 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 (u1 >>> 45 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1))) |||
             BitVec.zeroExtend 64 (BitVec.truncate 32 u2 <<< 6)))) ∗
        ptsToU64 (sp - 512#64 + 32#64) .full (u1 >>> 37) ∗
        ptsToU64 (sp - 512#64 + 40#64) .full (u2 >>> 2) ∗
        ptsToU64 (sp - 512#64 + 48#64) .full (u2 >>> 10) ∗
        ptsTo (sp - 512#64 + 56#64) .full (Arm64.leBytes64 (u2 >>> 18) ++ Arm64.leBytes64 (u2 >>> 34)) ∗
        ptsToU64 (sp - 512#64 + 72#64) .full (u2 >>> 26) ∗
        ptsToUninit (sp - 512#64 + 80#64) 4 ∗
        ptsTo (sp - 512#64 + 84#64) .full
          (Arm64.leBytes32 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 (u2 >>> 50 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1))) |||
             BitVec.zeroExtend 64 (BitVec.truncate 32 u3 <<< 1)))) ∗
        ptsTo (sp - 512#64 + 88#64) .full (Arm64.leBytes64 (u2 >>> 42) ++ Arm64.leBytes64 (u3 >>> 15)) ∗
        ptsToU64 (sp - 512#64 + 104#64) .full (u3 >>> 7) ∗
        ptsTo (sp - 512#64 + 112#64) .full (Arm64.leBytes64 (u3 >>> 23) ++ Arm64.leBytes64 (u3 >>> 31)) ∗
        ptsToU64 (sp - 512#64 + 128#64) .full (u3 >>> 39) ∗
        ptsToUninit (sp - 512#64 + 136#64) 4 ∗
        ptsTo (sp - 512#64 + 140#64) .full
          (Arm64.leBytes32 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 (u3 >>> 47 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1))) |||
             BitVec.zeroExtend 64 (BitVec.truncate 32 u4 <<< 4)))) ∗
        ptsToU64 (sp - 512#64 + 144#64) .full (u4 >>> 4) ∗
        ptsToU64 (sp - 512#64 + 152#64) .full (u4 >>> 12) ∗
        ptsToU64 (sp - 512#64 + 160#64) .full (u4 >>> 20) ∗
        ptsToU64 (sp - 512#64 + 168#64) .full (u4 >>> 28) ∗
        ptsToU64 (sp - 512#64 + 176#64) .full (u4 >>> 36) ∗
        ptsToUninit (sp - 512#64 + 184#64) 40 ∗
        ptsToUninit (sp - 512#64 + 224#64) 40 ∗
        ptsToUninit (sp - 512#64 + 264#64) 8 ∗
        ptsToUninit (sp - 512#64 + 272#64) 40 ∗
        ptsToUninit (sp - 512#64 + 312#64) 8 ∗
        ptsToUninit (sp - 512#64 + 320#64) 40 ∗
        ptsToUninit (sp - 512#64 + 360#64) 40 ∗
        ptsToUninit (sp - 512#64 + 400#64) 16 ∗
        ptsTo (sp - 512#64 + 416#64) .full (Arm64.leBytes64 rbOrig.x29 ++ Arm64.leBytes64 rbOrig.x30) ∗
        ptsTo (sp - 512#64 + 432#64) .full (Arm64.leBytes64 rbOrig.x28 ++ Arm64.leBytes64 rbOrig.x27) ∗
        ptsTo (sp - 512#64 + 448#64) .full (Arm64.leBytes64 rbOrig.x26 ++ Arm64.leBytes64 rbOrig.x25) ∗
        ptsTo (sp - 512#64 + 464#64) .full (Arm64.leBytes64 rbOrig.x24 ++ Arm64.leBytes64 rbOrig.x23) ∗
        ptsTo (sp - 512#64 + 480#64) .full (Arm64.leBytes64 rbOrig.x22 ++ Arm64.leBytes64 rbOrig.x21) ∗
        ptsTo (sp - 512#64 + 496#64) .full (Arm64.leBytes64 rbOrig.x20 ++ Arm64.leBytes64 rbOrig.x19) ∗
        ptsToUninit outPtr 32 ∗
        ptsTo selfPtr dqSelf (ed51Bytes pt))
      (fun pc' =>
        ⌜pc' = rbOrig.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rbOrig rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow sp 1552 ∗
          ptsTo outPtr .full (encodeEd P) ∗
          ptsTo selfPtr dqSelf (ed51Bytes pt)) := by
  dsimp only
  have hmid :
      rbMid =
        { rbMid with
          x0 := BitVec.zeroExtend 64 (BitVec.truncate 8 (if neg = true then 1#64 else 0#64))
          x19 := outPtr
          x20 := u0 >>> 16, x21 := u0 >>> 24, x22 := u0 >>> 32
          x23 := u1 >>> 5, x24 := u0 >>> 40
          x25 := u4 >>> 44 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 7 - 1)
          x26 := u0, x27 := u0 >>> 8
          x28 := BitVec.zeroExtend 64 (BitVec.truncate 32
            (if (Arm64.BitfieldOp.BFM == Arm64.BitfieldOp.UBFM) = true then
              BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 u1) <<< 3))
            else
              BitVec.zeroExtend 64 (BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 (u0 >>> 48)) &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 29 - 1) <<< 3) |||
                  (BitVec.zeroExtend 64 (BitVec.truncate 32 u1) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 29 - 1)) <<< 3))))
          x29 := rbOrig.sp - 512#64 + 416#64
          sp := rbOrig.sp - 512#64 } := by
    cases rbMid; dsimp only at *; subst_vars; rfl
  rw [hmid]; clear hmid hx0 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hsp_mid
  obtain ⟨sp', hsp'⟩ : ∃ sp', rbOrig.sp - 512#64 = sp' := ⟨_, rfl⟩
  have hsp'_align : sp'.toNat % 16 = 0 := by
    rw [← hsp', BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 512 ≤ _; omega)]
    change (rbOrig.sp.toNat - 512) % 16 = 0; omega
  rw [hsp']
  have hsp0 := reassociate_sp_0_8_16 sp' (u1 >>> 13) (u1 >>> 29) (u1 >>> 21)
  have hsp56 := ptsTo_pair64_eq (sp' + 56#64) .full (u2 >>> 18) (u2 >>> 34)
  have hsp88 := ptsTo_pair64_eq (sp' + 88#64) .full (u2 >>> 42) (u3 >>> 15)
  have hsp112 := ptsTo_pair64_eq (sp' + 112#64) .full (u3 >>> 23) (u3 >>> 31)
  simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod] at hsp56 hsp88 hsp112
  sep_rw [hsp0, hsp56, hsp88, hsp112, ptsToUninit_32_split_dst outPtr]
  have hite_neg :
      BitVec.truncate 8 (if neg = true then 1#64 else 0#64) = if neg then 1#8 else 0#8 := by
    cases neg <;> rfl
  rw [hite_neg]
  apply reaches_with_subslice (idx := 12) hcode compressAtom_len compBs234_eq; intro hseg
  sym_block
  (conv => arg 2; rw [shiftPl_pc_end]; dsimp only [Nat.reduceAdd]); clear hseg
  simp only [hwByte6_bfi_sym_eq, hwByte12_ubfx_sym_eq,
    hwByte19_ubfx_sym_eq, hwByte25_ubfx_sym_eq, hwByte31_compress_sym_eq]
  sep_rw [fold_rawChunk0_dst outPtr u0 u1, fold_rawChunk1_dst outPtr u1 u2,
          fold_rawChunk2_dst outPtr u2 u3, fold_rawChunk3Signed_dst outPtr u3 u4 neg]
  sep_rw [ptsTo_four_rawChunks_dst outPtr u0 u1 u2 u3 u4 neg]
  rw [henc]
  have hlen4 (w : BitVec 32) : (Arm64.leBytes32 w).length = 4 := by simp [Arm64.leBytes32]
  sep_rw [Carbon.ptsTo_uninit_of_full (sp' + 28#64)
            (Arm64.leBytes32 (BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 (u1 >>> 45 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1))) |||
               BitVec.zeroExtend 64 (BitVec.truncate 32 u2 <<< 6)))),
          Carbon.ptsTo_uninit_of_full (sp' + 84#64)
            (Arm64.leBytes32 (BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 (u2 >>> 50 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1))) |||
               BitVec.zeroExtend 64 (BitVec.truncate 32 u3 <<< 1)))),
          Carbon.ptsTo_uninit_of_full (sp' + 140#64)
            (Arm64.leBytes32 (BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 (u3 >>> 47 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1))) |||
               BitVec.zeroExtend 64 (BitVec.truncate 32 u4 <<< 4))))]
  simp only [hlen4]
  subst hsp'
  (conv in (regsOwn _) => dsimp only [Nat.reduceAdd]; simp only [BitVec.sub_add_cancel, add416_add96_cancel])
  stack_frame join (rbOrig.sp - 512#64)
  sym_stack_free
  sym_ret

set_option maxHeartbeats 800000 in
theorem edwards_compress_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hcode : ctx ⊢ CodeAtomLoaded compressAtom pl)
    (hven : ∀ off ∈ edwardsCompressCallOffsets, pl.veneerAt compressAtom.id off = none)
    (hpow22501_ok : ∀ dst src dqIn fe,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        ctx (fe51Pow22501Spec dst src dqIn fe))
    (hpow2k_ok : ∀ dst src dqIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dqIn fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hbb_ok : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit (pl.atomAddr compressAtom.id) ctx
      (edwardsCompressSpec outPtr selfPtr dqSelf pt P) := by
  have hcall_p250 (dst src : BitVec 64) (dqIn : Dfrac) (fe : Fe51) :
      AbiCallOk onExit (pl.callTarget compressAtom.id 0x34
          (.atom rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501AtomId 0))
        ctx (fe51Pow22501Spec dst src dqIn fe) := by
    have hv := hven 0x34 (by decide); unfold LinkPlacement.callTarget LinkPlacement.targetBase
    rw [hv]; dsimp only [Option.getD]; simp only [BitVec.add_zero]; exact hpow22501_ok dst src dqIn fe
  have hcall_p2k (dst src : BitVec 64) (dqIn : Dfrac) (fe : Fe51) (k : Nat) :
      AbiCallOk onExit (pl.callTarget compressAtom.id 0x68
          (.sym "_RNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2k" false))
        ctx (fe51Pow2kSpec dst src dqIn fe k) := by
    have hv := hven 0x68 (by decide); unfold LinkPlacement.callTarget LinkPlacement.targetBase
    rw [hv]; dsimp only [Option.getD]; exact hpow2k_ok dst src dqIn fe k
  have hcall_mul (off : Nat) (hm : off ∈ edwardsCompressCallOffsets)
      (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51) :
      AbiCallOk onExit (pl.callTarget compressAtom.id off
          (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b) := by
    have hv := hven off hm; unfold LinkPlacement.callTarget LinkPlacement.targetBase
    rw [hv]; dsimp only [Option.getD]; exact hmul_ok dst pA pB dA dB a b
  have hcall_bb :
      AbiCallOk onExit (pl.callTarget compressAtom.id 0x230
          (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
        ctx subtleBlackBoxU8Spec := by
    have hv := hven 0x230 (by decide); unfold LinkPlacement.callTarget LinkPlacement.targetBase
    rw [hv]; dsimp only [Option.getD]; exact hbb_ok
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [edwardsCompressSpec]
  sym_open_inv as ⟨hx8, hx0, hV, hout_bnd, hself_bnd⟩
  rcases hV with ⟨⟨hXt, hYt, hZt, _hTt⟩, hon, hZ_ne, hX_eq, hY_eq, hT_eq⟩
  have hV' : Ed51Valid pt P := ⟨⟨hXt, hYt, hZt, _hTt⟩, hon, hZ_ne, hX_eq, hY_eq, hT_eq⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pstate, fpsr, simd⟩
  dsimp only at hx8 hx0 hsp
  subst x8 x0
  conv => arg 3; rw [ptsTo_ed51Bytes_eq selfPtr dqSelf pt]; dsimp only [ed51PtsTo]
  sym_stack_alloc 512
  have hslot_bnd (off sz : Nat) (hoff : off + sz ≤ 512) :
      (sp - 512#64 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
    have := sp.isLt
    have hle : 512#64 ≤ sp := by rw [BitVec.le_def]; change 512 ≤ sp.toNat; omega
    simp only [BitVec.toNat_add, BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod]
    omega
  stack_frame split (sp - 512#64)
    [16, 8, 4, 4, 8, 8, 8, 16, 8, 4, 4, 16, 8, 16, 8, 4, 4, 8, 8, 8, 8, 8,
     40, 32, 8, 8, 32, 8, 8, 80, 16, 16, 16, 16, 16, 16, 16]
  sym_block to 0x020
  have add416_sub416 (s : BitVec 64) : (s + 416#64) - 416#64 = s := BitVec.add_sub_cancel s 416#64
  simp only [comp_fp_eq, add416_sub416]
  sym_block to 0x034
  have hZw := hZt.toWide
  have hb320_80 := hslot_bnd 320 80 (by decide); have hb320_40 := hslot_bnd 320 40 (by decide)
  have hb224_40 := hslot_bnd 224 40 (by decide); have hb184_40 := hslot_bnd 184 40 (by decide)
  have hb272_40 := hslot_bnd 272 40 (by decide); have hb360_40 := hslot_bnd 360 40 (by decide)
  have hb_s80 : (selfPtr + 80#64).toNat + 40 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; change (selfPtr.toNat + 80) % 18446744073709551616 + 40 ≤ 18446744073709551616; omega
  have hb_s40 : (selfPtr + 40#64).toNat + 40 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; change (selfPtr.toNat + 40) % 18446744073709551616 + 40 ≤ 18446744073709551616; omega
  have hb_s0 : selfPtr.toNat + 40 ≤ 2 ^ 64 := by omega
  have comp_fp_sub56 (s : BitVec 64) : (s + 416#64) - 56#64 = s + 360#64 := by
    simp only [BitVec.sub_eq_add_neg, bv64_neg_lit, BitVec.add_assoc, bv64_add_lit,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod]
  (conv in (regsOwn _) => rw [comp_fp_sub96])
  sym_call (hcall_p250 (sp - 512#64 + 320#64) (selfPtr + 80#64) dqSelf pt.Z)
  sym_open_inv as ⟨t19, t3, ht19_t, ht3_t, ht19_fp, ht3_fp⟩
  conv =>
    arg 3
    rw [fe51Bytes_ptsToU128_eq (sp - 512#64 + 320#64) .full t19,
        fe51Bytes_ptsToU128_eq (sp - 512#64 + 360#64) .full t3]
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  sym_block to 0x068
  (set_option linter.unusedSimpArgs false in simp only [ptsTo_pair128_eq, fold_u64, fold_u128,
    BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod])
  have ht19_224 := (fe51Bytes_ptsToU128_eq (sp - 512#64 + 224#64) .full t19).symm
  have ht3_272 := (fe51Bytes_ptsToU128_eq (sp - 512#64 + 272#64) .full t3).symm
  have ht19_320 := (fe51Bytes_ptsToU128_eq (sp - 512#64 + 320#64) .full t19).symm
  have ht3_360 := (fe51Bytes_ptsToU128_eq (sp - 512#64 + 360#64) .full t3).symm
  simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod] at ht19_224 ht3_272 ht19_320 ht3_360
  sep_rw [ht19_224, ht3_272, ht19_320, ht3_360]
  sep_rw [Carbon.ptsTo_uninit_of_full (sp - 512#64 + 320#64) (fe51Bytes t19)]
  rw [Field51Base.length_fe51Bytes]
  have ht19_w := ht19_t.toWide
  (conv in (regsOwn _) => rw [comp_fp_sub96, comp_fp_sub192])
  sym_call (hcall_p2k (sp - 512#64 + 320#64) (sp - 512#64 + 224#64) .full t19 5)
  sym_open_inv as ⟨t24, ht24_t, ht24_fp⟩
  have ht24_w := ht24_t.toWide
  have ht3_w := ht3_t.toWide
  sym_block to 0x078
  (conv in (regsOwn _) => rw [comp_fp_sub96, comp_fp_sub144])
  sym_call (hcall_mul 0x078 (by decide) (sp - 512#64 + 184#64) (sp - 512#64 + 320#64) (sp - 512#64 + 272#64)
    .full .full t24 t3)
  sym_open_inv as ⟨recip, hrecip_t, hrecip_fp⟩
  sep_rw [Carbon.ptsTo_uninit_of_full (sp - 512#64 + 320#64) (fe51Bytes t24),
          Carbon.ptsTo_uninit_of_full (sp - 512#64 + 360#64) (fe51Bytes t3)]
  rw [Field51Base.length_fe51Bytes]
  have hrecip_w := hrecip_t.toWide
  have hXw := hXt.toWide
  have hYw := hYt.toWide
  sym_block to 0x088
  (conv in (regsOwn _) => rw [comp_fp_sub96])
  sym_call (hcall_mul 0x088 (by decide) (sp - 512#64 + 320#64) selfPtr (sp - 512#64 + 184#64)
    dqSelf .full pt.X recip)
  sym_open_inv as ⟨xAff, hxAff_t, hxAff_fp⟩
  sym_block to 0x098
  (conv in (regsOwn _) =>
    simp only [comp_fp_sub96, comp_fp_sub56, BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod])
  sym_call (hcall_mul 0x098 (by decide) (sp - 512#64 + 360#64) (selfPtr + 40#64) (sp - 512#64 + 184#64)
    dqSelf .full pt.Y recip)
  sym_open_inv as ⟨yAff, hyAff_t, hyAff_fp⟩
  rcases ed51Valid_affine_coords hV' with ⟨hx_aff, hy_aff⟩
  have hrecip_inv : fe51ToFp recip = fpInv (fe51ToFp pt.Z) :=
    inv_chain_eq (fe51ToFp pt.Z) _ _ _ _ ht19_fp ht3_fp ht24_fp hrecip_fp
  have hxAff_eq : fe51ToFp xAff = P.x := by rw [hxAff_fp, hrecip_inv, hx_aff]
  have hyAff_eq : fe51ToFp yAff = P.y := by rw [hyAff_fp, hrecip_inv, hy_aff]
  obtain ⟨sp', hsp'⟩ : ∃ sp', sp - 512#64 = sp' := ⟨_, rfl⟩
  have hsp'_align : sp'.toNat % 16 = 0 := by
    rw [← hsp', BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 512 ≤ _; omega)]
    change (sp.toNat - 512) % 16 = 0; omega
  rw [hsp']
  conv =>
    arg 3
    rw [ptsTo_fe51Bytes_eq (sp' + 320#64) .full xAff,
        ptsTo_fe51Bytes_eq (sp' + 360#64) .full yAff]
    dsimp only [fe51PtsTo]
    simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod]
  apply reaches_with_subslice (idx := 11) hcode compressAtom_len compBs09c_eq; intro hseg
  sym_block
  (conv => arg 2; rw [shiftPl_pc_end]; dsimp only [Nat.reduceAdd]); clear hseg
  have hm51_lit : (2251799813685247#64 : BitVec 64) = mask51 := rfl
  simp only [hm51_lit, zext64_trunc32_19, umaddl_ushr51_19]
  -- Fold single-word stack stores `[32, 40, 48, 72, 104, 128, 144, 152, 160, 168, 176]` to `ptsToU64`
  -- while leaving `sp' + 16#64` as `ptsTo _ .full (leBytes64 _)` and `416..496` as 16B `stp` pairs!
  rw [fold_u64 (sp' + 32#64), fold_u64 (sp' + 40#64), fold_u64 (sp' + 48#64),
      fold_u64 (sp' + 72#64), fold_u64 (sp' + 104#64), fold_u64 (sp' + 128#64),
      fold_u64 (sp' + 144#64), fold_u64 (sp' + 152#64), fold_u64 (sp' + 160#64),
      fold_u64 (sp' + 168#64), fold_u64 (sp' + 176#64)]
  sym_call hcall_bb
  sym_open_inv as ⟨hx0_bb⟩
  have hneg_x := fe51_is_negative_bit hxAff_t.toWide
  dsimp only [fe51WeakReduce, fe51Quot] at hneg_x
  rw [trunc8_and1_w32, hneg_x, hxAff_eq] at hx0_bb
  (conv in (regsOwn _) => rw [hx0_bb])
  have hxAff_fold := (ptsTo_fe51Bytes_eq (sp' + 320#64) .full xAff).symm
  have hyAff_fold := (ptsTo_fe51Bytes_eq (sp' + 360#64) .full yAff).symm
  dsimp only [fe51PtsTo] at hxAff_fold hyAff_fold
  simp only [BitVec.add_assoc, bv64_add_lit, Nat.reduceAdd, Nat.reduceMod] at hxAff_fold hyAff_fold
  sep_rw [hxAff_fold, hyAff_fold]
  subst hsp'
  have hselfEd := (ptsTo_ed51Bytes_eq selfPtr dqSelf pt).symm
  dsimp only [ed51PtsTo] at hselfEd
  sep_rw [hselfEd]
  sep_rw [Carbon.ptsTo_uninit_of_full (sp - 512#64 + 184#64) (fe51Bytes recip),
          Carbon.ptsTo_uninit_of_full (sp - 512#64 + 224#64) (fe51Bytes t19),
          Carbon.ptsTo_uninit_of_full (sp - 512#64 + 272#64) (fe51Bytes t3),
          Carbon.ptsTo_uninit_of_full (sp - 512#64 + 320#64) (fe51Bytes xAff),
          Carbon.ptsTo_uninit_of_full (sp - 512#64 + 360#64) (fe51Bytes yAff)]
  simp only [Field51Base.length_fe51Bytes]
  let rbOrig : MachineRegs :=
    ⟨selfPtr, x1, x2, x3, x4, x5, x6, x7, outPtr, x9, x10, x11, x12, x13, x14, x15,
     x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pstate, fpsr, simd⟩
  let rY := fe51WeakReduce yAff.l0 yAff.l1 yAff.l2 yAff.l3 yAff.l4
  let u0 := rY.l0 + fe51Quot rY * 19#64
  let u1 := rY.l1 + (u0 >>> 51)
  let u2 := rY.l2 + (u1 >>> 51)
  let u3 := rY.l3 + (u2 >>> 51)
  let u4 := rY.l4 + (u3 >>> 51)
  let_regs rb234
  (conv in (regsOwn _) => change regsOwn rb234)
  refine Reaches.mono_pre (by dsimp only [rbOrig, rY, u0, u1, u2, u3, u4, fe51WeakReduce, fe51Quot]; sep_frame)
    (compress_pack_from_234 hcode outPtr selfPtr dqSelf pt P rbOrig rb234 u0 u1 u2 u3 u4 (P.x % 2 == 1)
      hsp hsp_bound (pack32Signed_eq_encodeEd yAff hyAff_t.toWide P hon hyAff_eq)
      ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  repeat cases ‹CalleeSavedPreserved _ _›
  dsimp only [rbOrig, rb234] at *
  refine
    { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl
      x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl
      x29_eq := rfl, sp_eq := rfl, d8_eq := ?_, d9_eq := ?_, d10_eq := ?_
      d11_eq := ?_, d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;> simp only [*]

theorem edwards_compress_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hven : ∀ off ∈ edwardsCompressCallOffsets, pl.veneerAt compressAtom.id off = none)
    (hsym_bb : pl.symAddr subtleBlackBoxU8Sym = pl.atomAddr bbAtom.id)
    (hpow22501_ok : ∀ dst src dqIn fe, AbiCallOk onExit (pl.atomAddr pow22501Atom.id)
      (CodeAtomLoaded pow22501Atom pl ∗ CodeAtomLoaded mulAtom pl ∗ CodeAtomLoaded pow2kAtom pl)
      (fe51Pow22501Spec dst src dqIn fe))
    (hpow2k_ok : ∀ dst src dqIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) (CodeAtomLoaded pow2kAtom pl) (fe51Pow2kSpec dst src dqIn fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) (CodeAtomLoaded mulAtom pl) (fe51MulSpec dst pA pB dA dB a b)) :
    AbiCallOk onExit (pl.atomAddr compressAtom.id)
      (CodeAtomLoaded compressAtom pl ∗ CodeAtomLoaded pow22501Atom pl ∗
        CodeAtomLoaded mulAtom pl ∗ CodeAtomLoaded pow2kAtom pl ∗ CodeAtomLoaded bbAtom pl)
      (edwardsCompressSpec outPtr selfPtr dqSelf pt P) :=
  edwards_compress_ctx_ok outPtr selfPtr dqSelf pt P (by sep_frame) hven
    (fun dst src dqIn fe => AbiCallOk.mono_ctx (by sep_frame) (hpow22501_ok dst src dqIn fe))
    (fun dst src dqIn fe k => AbiCallOk.mono_ctx (by sep_frame) (hpow2k_ok dst src dqIn fe k))
    (fun dst pA pB dA dB a b => AbiCallOk.mono_ctx (by sep_frame) (hmul_ok dst pA pB dA dB a b))
    (by rw [hsym_bb]; exact AbiCallOk.mono_ctx (by sep_frame) (subtle_black_box_u8_atom_ok onExit pl))

theorem edwards_compress_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hsym : pl.symAddr edwardsCompressSym = pl.atomAddr compressAtom.id)
    (hven : ∀ off ∈ edwardsCompressCallOffsets, pl.veneerAt compressAtom.id off = none)
    (hsym_bb : pl.symAddr subtleBlackBoxU8Sym = pl.atomAddr bbAtom.id)
    (hpow22501_ok : ∀ dst src dqIn fe, AbiCallOk onExit (pl.atomAddr pow22501Atom.id)
      (CodeAtomLoaded pow22501Atom pl ∗ CodeAtomLoaded mulAtom pl ∗ CodeAtomLoaded pow2kAtom pl)
      (fe51Pow22501Spec dst src dqIn fe))
    (hpow2k_ok : ∀ dst src dqIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) (CodeAtomLoaded pow2kAtom pl) (fe51Pow2kSpec dst src dqIn fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) (CodeAtomLoaded mulAtom pl) (fe51MulSpec dst pA pB dA dB a b)) :
    AbiCallOk onExit (pl.symAddr edwardsCompressSym)
      (CodeAtomLoaded compressAtom pl ∗ CodeAtomLoaded pow22501Atom pl ∗
        CodeAtomLoaded mulAtom pl ∗ CodeAtomLoaded pow2kAtom pl ∗ CodeAtomLoaded bbAtom pl)
      (edwardsCompressSpec outPtr selfPtr dqSelf pt P) := by
  rw [hsym]; exact edwards_compress_atom_ok onExit pl outPtr selfPtr dqSelf pt P hven hsym_bb hpow22501_ok hpow2k_ok hmul_ok

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompNegMontAux
