/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Decode1
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR1
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# `decompress_1(m)` Helpers & First Half (`+0x8690 .. +0x88ac`) (`KyberEncapsUV2a`)

Provides pure `decodeAndDecompress 1` `PolyBounded16 1665` helpers, `encMsgSpillBytes m` two-half
stack splitting (`encMsgSlotsA`, `encMsgSlotsB`), and verifies `kyberEncapsNeonAtom`
`+0x8690 .. +0x88ac` (`step_enc_decomp_partA`) (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV2a

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac Entails MachineRegs Reaches SepProp ptsTo ptsTo_append
  ptsToU128 ptsToUninit regsOwn sepConj_emp sepConj_mono_left sepConj_mono_right
)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement RODataAtomLoaded)
open CryptoGames.MLKEM (Poly16 byteDecodeRaw decompressCoeff decodeAndDecompress)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  cst16_off2740Atom cst16_off2740AtomId
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane16 dup8x16 PolyVec128 ext_lane16 fin8_cases
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdSshl8h simdCmeqZero8h lane16_simdSshl8h simdSshlElem16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Decode1 (byteDecodeRaw_lt_two_pow)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (
  KyberEncapsRodataCtx cst16_off2740_word128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (polyPairRange polyVecSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVPure (
  hwDecompress1ByteVec hwDecompress1ByteVec_eq_polyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (
  msgByteWord32 msgByteWord32_length encMsgSpillIdx encMsgSpillBytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1 (
  shiftAtomPl shiftAtomPl_atomAddr_self
  checkSubCodeAtom codeAtomLoaded_subAtom roDataAtomLoaded_shiftAtomPl_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR1 (ctx_encNeon ctx_rodata)

/-! ## 1. Pure `decodeAndDecompress 1` `PolyBounded16 1665` & `PolyVec128` Slot Helpers -/

theorem decodeAndDecompress1_bounded1665 (m : List (BitVec 8)) :
    PolyBounded16 1665 ((decodeAndDecompress 1 m).map fun c => BitVec.ofNat 16 c) := by
  have hsize_dec : (decodeAndDecompress 1 m).size = 256 := by simp [decodeAndDecompress, byteDecodeRaw]
  refine ⟨by simp [hsize_dec], fun i hi => ?_⟩
  have hraw := byteDecodeRaw_lt_two_pow 1 (by decide) m i hi
  have hget : (decodeAndDecompress 1 m).getD i 0 =
      decompressCoeff 1 ((byteDecodeRaw 1 m).getD i 0) := by
    simp [decodeAndDecompress, byteDecodeRaw, Array.getD, hi]
  have hmap : ((decodeAndDecompress 1 m).map fun c => BitVec.ofNat 16 c).getD i 0#16 =
      BitVec.ofNat 16 ((decodeAndDecompress 1 m).getD i 0) := by
    simp [Array.getD, hsize_dec, hi]
  rw [hmap, hget]
  have hy2 : (byteDecodeRaw 1 m).getD i 0 = 0 ∨ (byteDecodeRaw 1 m).getD i 0 = 1 := by omega
  rcases hy2 with h | h <;> rw [h] <;> decide

theorem readReg64_x9 (r : MachineRegs) :
    r.readReg64 (Arm64.Reg.fromZRBits 9#5) = r.x9 := rfl

theorem readReg64_x10 (r : MachineRegs) :
    r.readReg64 (Arm64.Reg.fromZRBits 10#5) = r.x10 := rfl

private theorem trunc16_mov_0681 :
    BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 0x681#64)) = 0x0681#16 := rfl

theorem zext_msgByte_trunc16 (b : BitVec 8) :
    (b.zeroExtend 64).truncate 16 = b.zeroExtend 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hk]

theorem sshl_cst2740_eq (v : BitVec 128) :
    simdSshl8h v 0xfff9fffafffbfffcfffdfffe00ff0000#128 =
      simdSshl8h v 0xfff9fffafffbfffcfffdfffeffff0000#128 := by
  apply ext_lane16; intro j
  rw [lane16_simdSshl8h, lane16_simdSshl8h]
  have hj : (lane16 0xfff9fffafffbfffcfffdfffe00ff0000#128 j).truncate 8 =
      (lane16 0xfff9fffafffbfffcfffdfffeffff0000#128 j).truncate 8 := by
    induction j using fin8_cases <;> decide
  unfold simdSshlElem16; rw [hj]

theorem hd1_eq (b : BitVec 8) :
    dup8x16 0x0681#16 &&&
      ~~~simdCmeqZero8h
        (simdSshl8h (dup8x16 (b.zeroExtend 16)) 0xfff9fffafffbfffcfffdfffeffff0000#128 &&&
          0x00010001000100010001000100010001#128) =
    hwDecompress1ByteVec b := by
  have h1 : (0x00010001000100010001000100010001#128 : BitVec 128) = dup8x16 1#16 := rfl
  rw [h1]; rfl

@[expose] def vecSlotsFrom (spF : BitVec 64) (off : Nat) (dq : Dfrac)
    (f : Fin 32 → BitVec 128) : Nat → Nat → SepProp
  | _, 0 => AtomSep.emp
  | s, n + 1 =>
    ptsTo (spF + BitVec.ofNat 64 (off + 16 * s)) dq
      (leBytes128 (f ⟨s % 32, Nat.mod_lt _ (by decide)⟩)) ∗
    vecSlotsFrom spF off dq f (s + 1) n

theorem vecSlotsFrom_add (spF : BitVec 64) (off : Nat) (dq : Dfrac)
    (f : Fin 32 → BitVec 128) (s a b : Nat) :
    vecSlotsFrom spF off dq f s (a + b) =
      (vecSlotsFrom spF off dq f s a ∗ vecSlotsFrom spF off dq f (s + a) b) := by
  induction a generalizing s with
  | zero => simp [vecSlotsFrom]
  | succ k ih =>
    rw [show k + 1 + b = (k + b) + 1 by omega]; dsimp only [vecSlotsFrom]
    rw [show s + (k + 1) = (s + 1) + k by omega, ih (s + 1), AtomSep.sepConj_assoc]

private theorem polyPairRange_eq_vecSlotsFrom (spF : BitVec 64) (off : Nat) (dq : Dfrac)
    (p : Poly16) (i n : Nat) :
    polyPairRange (spF + BitVec.ofNat 64 off) dq p i n =
      vecSlotsFrom spF off dq (PolyVec128 p) (2 * i) (2 * n) := by
  induction n generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
    dsimp only [polyPairRange, vecSlotsFrom, ptsToU128]
    have ha0 : (spF + BitVec.ofNat 64 off) + BitVec.ofNat 64 (32 * i) =
        spF + BitVec.ofNat 64 (off + 16 * (2 * i)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * i = 16 * (2 * i) by omega]
    have ha1 : (spF + BitVec.ofNat 64 off) + BitVec.ofNat 64 (32 * i + 16) =
        spF + BitVec.ofNat 64 (off + 16 * (2 * i + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * i + 16 = 16 * (2 * i + 1) by omega]
    rw [ha0, ha1, ih (i + 1), show 2 * i + 1 + 1 = 2 * (i + 1) by omega]

theorem polyVecSlots_eq_vecSlotsFrom (spF : BitVec 64) (off : Nat) (dq : Dfrac) (p : Poly16) :
    polyVecSlots (spF + BitVec.ofNat 64 off) dq p = vecSlotsFrom spF off dq (PolyVec128 p) 0 32 :=
  polyPairRange_eq_vecSlotsFrom spF off dq p 0 16

/-! ## 2. `encMsgSpillBytes m` Two-Half Splitting (`spF + 0x10 .. 0x90`) -/

@[expose] def encMsgSlotsA (spF : BitVec 64) (m : List (BitVec 8)) : SepProp :=
  ptsTo (spF + 0x10#64) .full (msgByteWord32 m 3) ∗
  ptsTo (spF + 0x14#64) .full (msgByteWord32 m 0 ++ msgByteWord32 m 1) ∗
  ptsTo (spF + 0x1c#64) .full (msgByteWord32 m 4) ∗
  ptsTo (spF + 0x20#64) .full (msgByteWord32 m 5) ∗
  ptsTo (spF + 0x24#64) .full (msgByteWord32 m 7 ++ msgByteWord32 m 6) ∗
  ptsTo (spF + 0x2c#64) .full (msgByteWord32 m 2) ∗
  ptsTo (spF + 0x30#64) .full (msgByteWord32 m 8 ++ msgByteWord32 m 9) ∗
  ptsTo (spF + 0x38#64) .full (msgByteWord32 m 11 ++ msgByteWord32 m 10) ∗
  ptsTo (spF + 0x40#64) .full (msgByteWord32 m 12 ++ msgByteWord32 m 13)

@[expose] def encMsgSlotsB (spF : BitVec 64) (m : List (BitVec 8)) : SepProp :=
  ptsTo (spF + 0x48#64) .full (msgByteWord32 m 14 ++ msgByteWord32 m 15) ∗
  ptsTo (spF + 0x50#64) .full (msgByteWord32 m 17 ++ msgByteWord32 m 16) ∗
  ptsTo (spF + 0x58#64) .full (msgByteWord32 m 18 ++ msgByteWord32 m 19) ∗
  ptsTo (spF + 0x60#64) .full (msgByteWord32 m 21 ++ msgByteWord32 m 20) ∗
  ptsTo (spF + 0x68#64) .full (msgByteWord32 m 22 ++ msgByteWord32 m 23) ∗
  ptsTo (spF + 0x70#64) .full (msgByteWord32 m 25 ++ msgByteWord32 m 24) ∗
  ptsTo (spF + 0x78#64) .full (msgByteWord32 m 26) ∗
  ptsTo (spF + 0x7c#64) .full (msgByteWord32 m 29) ∗
  ptsTo (spF + 0x80#64) .full (msgByteWord32 m 27) ∗
  ptsTo (spF + 0x84#64) .full (msgByteWord32 m 30) ∗
  ptsTo (spF + 0x88#64) .full (msgByteWord32 m 28) ∗
  ptsTo (spF + 0x8c#64) .full (msgByteWord32 m 31)

private theorem ptsTo_word32_split1 (spF : BitVec 64) (off i : Nat) {m rest : List (BitVec 8)}
    (hb : 4 + rest.length ≤ 256) :
    ptsTo (spF + BitVec.ofNat 64 off) .full (msgByteWord32 m i ++ rest) =
      (ptsTo (spF + BitVec.ofNat 64 off) .full (msgByteWord32 m i) ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 4)) .full rest) := by
  rw [ptsTo_append (by rw [msgByteWord32_length]; omega), msgByteWord32_length,
      BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptsTo_word32_split2 (spF : BitVec 64) (off i j : Nat) {m rest : List (BitVec 8)}
    (hb : 8 + rest.length ≤ 256) :
    ptsTo (spF + BitVec.ofNat 64 off) .full (msgByteWord32 m i ++ (msgByteWord32 m j ++ rest)) =
      (ptsTo (spF + BitVec.ofNat 64 off) .full (msgByteWord32 m i ++ msgByteWord32 m j) ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 8)) .full rest) := by
  rw [← List.append_assoc,
      ptsTo_append (by rw [List.length_append, msgByteWord32_length, msgByteWord32_length]; omega),
      List.length_append, msgByteWord32_length, msgByteWord32_length,
      BitVec.add_assoc, ← BitVec.ofNat_add]

theorem ptsTo_encMsgSpillBytes_split (spF : BitVec 64) (m : List (BitVec 8)) :
    ptsTo (spF + 0x10#64) .full (encMsgSpillBytes m) =
      (encMsgSlotsA spF m ∗ encMsgSlotsB spF m) := by
  simp only [encMsgSpillBytes, encMsgSpillIdx, List.map, List.flatten, List.append_eq]
  rw [ptsTo_word32_split1 spF 0x10 3 (by simp), ptsTo_word32_split2 spF 0x14 0 1 (by simp),
      ptsTo_word32_split1 spF 0x1c 4 (by simp), ptsTo_word32_split1 spF 0x20 5 (by simp),
      ptsTo_word32_split2 spF 0x24 7 6 (by simp), ptsTo_word32_split1 spF 0x2c 2 (by simp),
      ptsTo_word32_split2 spF 0x30 8 9 (by simp), ptsTo_word32_split2 spF 0x38 11 10 (by simp),
      ptsTo_word32_split2 spF 0x40 12 13 (by simp), ptsTo_word32_split2 spF 0x48 14 15 (by simp),
      ptsTo_word32_split2 spF 0x50 17 16 (by simp), ptsTo_word32_split2 spF 0x58 18 19 (by simp),
      ptsTo_word32_split2 spF 0x60 21 20 (by simp), ptsTo_word32_split2 spF 0x68 22 23 (by simp),
      ptsTo_word32_split2 spF 0x70 25 24 (by simp), ptsTo_word32_split1 spF 0x78 26 (by simp),
      ptsTo_word32_split1 spF 0x7c 29 (by simp), ptsTo_word32_split1 spF 0x80 27 (by simp),
      ptsTo_word32_split1 spF 0x84 30 (by simp), ptsTo_word32_split1 spF 0x88 28 (by simp),
      List.append_nil]
  dsimp only [encMsgSlotsA, encMsgSlotsB, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  sep_perm

/-! ## 3. Sub-Atom `5321` (`+0x8690 .. +0x88ac`: First `8` Bytes of `m` & `28` Vectors of `e2`) -/

private def encDecompPartAAtom : CodeAtom :=
  { id := { unit := "mlkem_kyber1024_seg", idx := 5321 }
    align := 4
    bytes := kyber_slice_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
      0x8690 0x21c
    relocs := [
      { offset := 0x034, kind := .adrpHi21, target := .atom cst16_off2740AtomId 0, addend := 0 },
      { offset := 0x048, kind := .ldst128Lo12, target := .atom cst16_off2740AtomId 0, addend := 0 }
    ] }

private theorem encDecompPartAAtom_ok :
    checkSubCodeAtom kyberEncapsNeonAtom encDecompPartAAtom 0x8690 = true := by decide +kernel

private theorem rodata_cst2740_sub (pl : LinkPlacement) :
    KyberEncapsRodataCtx pl ⊢
      RODataAtomLoaded cst16_off2740Atom
        (shiftAtomPl pl kyberEncapsNeonAtom.id encDecompPartAAtom.id 0x8690) := by
  rw [roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off2740Atom)]
  unfold KyberEncapsRodataCtx; sep_cancel

section DecompPartA
attribute [local irreducible]
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  Kyber1024LoadedCtx PolyVec128 decodeAndDecompress hwDecompress1ByteVec

theorem step_enc_decomp_partA {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {spF : BitVec 64} (e2 : Poly16) (m : List (BitVec 8))
    (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hrsp : rb.sp = spF) (hm : m.length = 32)
    (hcont : ∀ rbM : MachineRegs,
      let mPoly16 : Poly16 := (decodeAndDecompress 1 m).map fun c => BitVec.ofNat 16 c
      rbM.sp = spF →
      rbM.x8 = 0#64 →
      rbM.x11 = 0x0d01#64 →
      rbM.x12 = spF + 0x70e0#64 →
      rbM.x19 = rb.x19 → rbM.x20 = rb.x20 → rbM.x29 = rb.x29 →
      rbM.simd.v0 = 0x00010001000100010001000100010001#128 →
      rbM.simd.v1 = 0xfff9fffafffbfffcfffdfffe00ff0000#128 →
      rbM.simd.v2 = dup8x16 0x0681#16 →
      rbM.simd.v19 =
        (simdSshl8h (dup8x16 ((m.getD 8 0#8).zeroExtend 16))
          0xfff9fffafffbfffcfffdfffeffff0000#128 &&&
          0x00010001000100010001000100010001#128) →
      rbM.simd.v20 =
        (simdSshl8h (dup8x16 ((m.getD 9 0#8).zeroExtend 16))
          0xfff9fffafffbfffcfffdfffeffff0000#128 &&&
          0x00010001000100010001000100010001#128) →
      rbM.simd.v21 =
        simdSshl8h (dup8x16 ((m.getD 10 0#8).zeroExtend 16))
          0xfff9fffafffbfffcfffdfffeffff0000#128 →
      rbM.simd.v22 =
        (simdSshl8h (dup8x16 ((m.getD 11 0#8).zeroExtend 16))
          0xfff9fffafffbfffcfffdfffeffff0000#128 &&&
          0x00010001000100010001000100010001#128) →
      rbM.simd.v23 = dup8x16 ((m.getD 12 0#8).zeroExtend 16) →
      rbM.simd.v24 = dup8x16 ((m.getD 13 0#8).zeroExtend 16) →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x88ac#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbM ∗
          encMsgSlotsA spF m ∗
          vecSlotsFrom spF 0x5d0 .full (PolyVec128 e2) 0 28 ∗
          vecSlotsFrom spF 0x60c0 .full (PolyVec128 mPoly16) 0 8 ∗
          vecSlotsFrom spF 0x7ae0 .full (PolyVec128 e2) 0 28 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x8690#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
        encMsgSlotsA spF m ∗
        vecSlotsFrom spF 0x5d0 .full (PolyVec128 e2) 0 28 ∗
        ptsToUninit (spF + 0x60c0#64) 0x80 ∗
        ptsToUninit (spF + 0x7ae0#64) 0x1c0 ∗ R) post := by
  let plSub := shiftAtomPl pl kyberEncapsNeonAtom.id encDecompPartAAtom.id 0x8690
  have hc := AtomSep.extract_pers ((ctx_encNeon pl).trans (codeAtomLoaded_subAtom encDecompPartAAtom_ok))
  have hr := AtomSep.extract_pers ((ctx_rodata pl).trans (rodata_cst2740_sub pl))
  have hpers : Kyber1024LoadedCtx pl ⊢
      CodeAtomLoaded encDecompPartAAtom plSub ∗
      RODataAtomLoaded cst16_off2740Atom plSub ∗ Kyber1024LoadedCtx pl := by
    dsimp only [plSub]; refine Entails.trans hc (Entails.trans (sepConj_mono_right _ hr) ?_); sep_perm
  have hpc_in : pl.atomAddr kyberEncapsNeonAtom.id + 0x8690#64 =
      plSub.atomAddr encDecompPartAAtom.id + 0#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_zero]
  rw [hpc_in,
      ptsToUninit_eq_uninitSlots spF 0x60c0 16 8 (by decide),
      ptsToUninit_eq_uninitSlots spF 0x7ae0 16 28 (by decide)]
  dsimp only [encMsgSlotsA, msgByteWord32, vecSlotsFrom, uninitSlots,
    Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, BitVec.ofNat_eq_ofNat]
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_left _ hpers) (by sep_cancel; exact Entails.refl _)) ?_
  cases rb; rename_i simd; cases simd; dsimp only at hrsp hcont ⊢; cases hrsp
  ntt768_chunk_steps to 0x21c
  simp +zetaDelta only [readReg64_x9, readReg64_x10, trunc16_mov_0681,
    zext_msgByte_trunc16, cst16_off2740_word128, sshl_cst2740_eq, hd1_eq]
  have hmVec : ∀ (k : Nat) (hk : k < 32),
      hwDecompress1ByteVec (m.getD k 0#8) =
        PolyVec128 ((decodeAndDecompress 1 m).map fun c => BitVec.ofNat 16 c) ⟨k, hk⟩ :=
    fun k hk => hwDecompress1ByteVec_eq_polyVec128 hm ⟨k, hk⟩
  refine bind_regs_code fun rbM hrbM => ?_
  have hpc_out : plSub.atomAddr encDecompPartAAtom.id + 0x21c#64 =
      pl.atomAddr kyberEncapsNeonAtom.id + 0x88ac#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]
    exact AtomSep.atomAddr_add_off_add (pl.atomAddr kyberEncapsNeonAtom.id) 0x8690 0x21c
  rw [hpc_out]
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right (CodeAtomLoaded encDecompPartAAtom plSub) _) ?_
  refine Reaches.mono_pre (P' := RODataAtomLoaded cst16_off2740Atom plSub ∗ _)
    (by sep_cancel; exact Entails.refl _) ?_
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right (RODataAtomLoaded cst16_off2740Atom plSub) _) ?_
  have hx12M : rbM.x12 = spF + 0x70e0#64 := by
    rw [hrbM]; change (spF + 0x7000#64) + 0xe0#64 = _; rw [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre ?_
    (hcont rbM (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]; rfl) hx12M
      (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM])
      (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM])
      (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]))
  dsimp only [encMsgSlotsA, msgByteWord32, vecSlotsFrom,
    Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, BitVec.ofNat_eq_ofNat]
  simp only [sepConj_emp,
    hmVec 0 (by decide), hmVec 1 (by decide), hmVec 2 (by decide), hmVec 3 (by decide),
    hmVec 4 (by decide), hmVec 5 (by decide), hmVec 6 (by decide), hmVec 7 (by decide)]
  sep_perm

end DecompPartA

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV2a
