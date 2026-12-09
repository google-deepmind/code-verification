/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SerBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import GeneratedLean.CryptoAtoms
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SerBase

/-!
# Kyber-1024 NEON `compress_5 + serialize_5` Loop (`Ntt1024Ser5`)

Proves the byte-identical `352`-byte (`0x160`-byte) `16`-iteration NEON `compress_5 + serialize_5`
loop shared by `kyber_encapsulate` (`+0xaa88..+0xabe8`) and `kyber_decapsulate`
(`+0xe3e4..+0xe544`), writing `160` bytes equal to `compressAndEncode 5 f` at `outBase + 0x580#64`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Ser5

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Reaches SepPersistent regsOwn MachineRegs
  ptsTo ptsTo_append ptsToUninit ptsToUninit_add)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.MLKEM (Poly bytesToPoly16 compressAndEncode)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane16 lane32 pack4x32 dup8x16 PolyVec128
  ext_lane16 ext_lane32 lane16_dup8x16 lane32_pack4x32
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdCmltZero8h simdSqdmulh4s simdTrn1_8h
  lane16_and lane16_simdAdd8h lane16_simdTrn1_8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress (neonCompress8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (
  byteEncodeChunkVec byteEncodeChunkVec_length
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeMid (
  neonSerialize5Half neonSerialize5Bytes neonSerialize5Bytes_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs uninitSlots
  simdAdd4s simdShl4s simdUshr4s dup4x32
  lane32_simdAdd4s lane32_simdShl4s lane32_simdUshr4s lane32_dup4x32
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base (
  reaches_keep_ctx_subslice reaches_drop_sub shiftPl_addr_zero shiftPl_addr_off
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SerBase (
  polyBounded16_imp_compress_bounds chunkPrefixBytes
  ptsTo_chunkPrefixBytes_snoc ptsToUninit_init_chunks uninitSlots_step_stride
  ptsTo_focus_slice32 word128_readSlice32_lo word128_readSlice32_hi
  compressChunkVec_flatten_eq_compressAndEncode lane32_and_local
  getSimdLane16_eq_zext umov16_eq_zext64 trunc64_zext128_16 trunc8_zext64_32 trunc32_zext64_16
  ext16b_self_8_eq atomsep_cmltZero8h_eq atomsep_add8h_eq atomsep_add4s_eq
  atomsep_shl4s_eq atomsep_ushr4s_eq atomsep_sqdmulh4s_eq atomsep_trn1_8h_eq
)

/-! ## 1. Sub-Atoms `2100`, `2102` & Pure `compress_5` Algebra -/

@[expose] def ser5LoopAtom : AtomSep.ObjLink.CodeAtom :=
  subAtom 2100 (kyber_slice_bytes% kyberEncapsNeonAtom 0xaa88 0x160)
theorem ser5LoopAtom_len : ser5LoopAtom.bytes.length = 0x160 := by decide +kernel
theorem ser5LoopAtom_norel : ser5LoopAtom.relocs = [] := rfl
theorem ser5LoopAtom_align : Nat.max ser5LoopAtom.align 4 % 4 = 0 := rfl

private theorem ser5LoopAtom_dec_bytes_eq :
    ser5LoopAtom.bytes = (kyberDecapsNeonAtom.bytes.drop 0xe3e4).take 0x160 := by
  decide +kernel

private def ser5PackAtom : AtomSep.ObjLink.CodeAtom :=
  subAtom 2102 (kyber_slice_bytes% kyberEncapsNeonAtom 0xab1c 0xc8)
private theorem ser5PackAtom_len : ser5PackAtom.bytes.length = 0xc8 := by decide +kernel
private theorem ser5PackAtom_norel : ser5PackAtom.relocs = [] := rfl
private theorem ser5PackAtom_align : Nat.max ser5PackAtom.align 4 % 4 = 0 := rfl

@[expose] def ser5ChunkAt (inBytes : List (BitVec 8)) (c : Nat) : List (BitVec 8) :=
  byteEncodeChunkVec 5
    (neonCompress8h 5 (PolyVec128 (bytesToPoly16 inBytes) ⟨2 * (c % 16), by omega⟩))
    (neonCompress8h 5 (PolyVec128 (bytesToPoly16 inBytes) ⟨2 * (c % 16) + 1, by omega⟩))

private theorem ser5ChunkAt_length (inBytes : List (BitVec 8)) (c : Nat) :
    (ser5ChunkAt inBytes c).length = 10 :=
  byteEncodeChunkVec_length 5 _ _

private def ser5EvenOut (vn : BitVec 128) : BitVec 128 :=
  let u := simdAdd8h (simdCmltZero8h vn &&& dup8x16 3329#16) vn
  let evenIn := simdAdd4s (simdShl4s u 5 &&& dup4x32 0x001fffe0#32) (dup4x32 1664#32)
  simdUshr4s (simdSqdmulh4s evenIn (dup4x32 10321340#32)) 4

private def ser5OddOut (vn : BitVec 128) : BitVec 128 :=
  let u := simdAdd8h (simdCmltZero8h vn &&& dup8x16 3329#16) vn
  let oddIn := simdAdd4s (simdUshr4s u 11 &&& dup4x32 0xffffffe0#32) (dup4x32 1664#32)
  simdUshr4s (simdSqdmulh4s oddIn (dup4x32 10321340#32)) 4

private theorem ushr11_mask32_eq (w : BitVec 32) :
    (w >>> 11) &&& 0xffffffe0#32 = (w >>> 11) &&& (0x0000ffff#32 <<< 5) := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  by_cases hb21 : b < 21
  · have hm : ∀ j : Fin 21,
        (0xffffffe0#32).getLsbD j.val = (0x0000ffff#32 <<< 5).getLsbD j.val := by decide
    rw [hm ⟨b, hb21⟩]
  · simp [BitVec.getLsbD_of_ge w (11 + b) (by omega)]

private theorem mask_0x001fffe0_eq : (0x001fffe0#32 : BitVec 32) = 0x0000ffff#32 <<< 5 := by decide

private theorem ser5_compress_eq (vn : BitVec 128) :
    (simdTrn1_8h (ser5EvenOut vn) (ser5OddOut vn) &&& dup8x16 0x001f#16) =
      neonCompress8h 5 vn := by
  have hu : simdAdd8h (simdCmltZero8h vn &&& dup8x16 3329#16) vn =
      simdAdd8h vn (simdCmltZero8h vn &&& dup8x16 3329#16) := by
    apply ext_lane16; intro i; simp [lane16_simdAdd8h, BitVec.add_comm]
  set u := simdAdd8h vn (simdCmltZero8h vn &&& dup8x16 3329#16)
  have he_in : simdAdd4s (simdShl4s u 5 &&& dup4x32 0x001fffe0#32) (dup4x32 1664#32) =
      pack4x32 (fun j => ((lane32 u j <<< 5) &&& (0x0000ffff#32 <<< 5)) + 1664#32) := by
    apply ext_lane32; intro j
    simp only [lane32_simdAdd4s, lane32_and_local, lane32_simdShl4s, lane32_dup4x32,
      lane32_pack4x32, mask_0x001fffe0_eq]
  have ho_in : simdAdd4s (simdUshr4s u 11 &&& dup4x32 0xffffffe0#32) (dup4x32 1664#32) =
      pack4x32 (fun j => ((lane32 u j >>> (16 - 5)) &&& (0x0000ffff#32 <<< 5)) + 1664#32) := by
    apply ext_lane32; intro j
    simp only [lane32_simdAdd4s, lane32_and_local, lane32_simdUshr4s, lane32_dup4x32,
      lane32_pack4x32, ushr11_mask32_eq]
  unfold ser5EvenOut ser5OddOut neonCompress8h simdUshr4s dup4x32 at *
  dsimp only
  rw [hu, he_in, ho_in]; rfl

private theorem ser5_even4_mask (vn : BitVec 128) :
    lane16 (ser5EvenOut vn) 4 &&& 0x001f#16 = lane16 (neonCompress8h 5 vn) 4 := by
  rw [← ser5_compress_eq vn, lane16_and, lane16_dup8x16, lane16_simdTrn1_8h]; rfl

private theorem ser5_odd6_mask (vn : BitVec 128) :
    lane16 (ser5OddOut vn) 6 &&& 0x001f#16 = lane16 (neonCompress8h 5 vn) 7 := by
  rw [← ser5_compress_eq vn, lane16_and, lane16_dup8x16, lane16_simdTrn1_8h]; rfl

private theorem neonCompress8h_5_mask (vn : BitVec 128) :
    neonCompress8h 5 vn &&& dup8x16 0x001f#16 = neonCompress8h 5 vn := by
  unfold neonCompress8h; apply ext_lane16; intro i
  simp [lane16_and, lane16_dup8x16, BitVec.and_assoc]

private theorem cmp160_bne_lt15 {c : Nat} (hc : c < 15) :
    (BitVec.ofNat 64 (10 * c) + 10#64 != 160#64) = true := by
  have hall : ∀ j : Fin 15, (BitVec.ofNat 64 (10 * j.val) + 10#64 != 160#64) = true := by decide
  exact hall ⟨c, hc⟩

private theorem cmp160_bne_eq15 :
    (BitVec.ofNat 64 (10 * 15) + 10#64 != 160#64) = false := by decide

/-! ## 2. `10`-Byte Store Splitting & Bit-Packing Algebra -/

private theorem ptsToUninit_ser5_split10 (outBase : BitVec 64) (c : Nat) (hc : c < 16) :
    ptsToUninit ((outBase + 0x580#64) + BitVec.ofNat 64 (10 * c)) 10 =
      (ptsToUninit (outBase + BitVec.ofNat 64 (10 * c + 0x580)) 1 ∗
       ptsToUninit (outBase + BitVec.ofNat 64 (10 * c + 0x581)) 1 ∗
       ptsToUninit (outBase + BitVec.ofNat 64 (10 * c + 0x582)) 4 ∗
       ptsToUninit (outBase + BitVec.ofNat 64 (10 * c + 0x586)) 1 ∗
       ptsToUninit (outBase + BitVec.ofNat 64 (10 * c + 0x587)) 1 ∗
       ptsToUninit (outBase + BitVec.ofNat 64 (10 * c + 0x588)) 1 ∗
       ptsToUninit (outBase + BitVec.ofNat 64 (10 * c + 0x589)) 1) := by
  have _ := hc
  have hbase : (outBase + 0x580#64) + BitVec.ofNat 64 (10 * c) =
      outBase + BitVec.ofNat 64 (10 * c + 0x580) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 0x580 + 10 * c = 10 * c + 0x580 by omega]
  rw [hbase, ptsToUninit_add (m := 1) (n := 9) (by decide),
      ptsToUninit_add (m := 1) (n := 8) (by decide),
      ptsToUninit_add (m := 4) (n := 4) (by decide)]
  nth_rw 2 [ptsToUninit_add (m := 1) (n := 3) (by decide)]
  rw [ptsToUninit_add (m := 1) (n := 2) (by decide),
      ptsToUninit_add (m := 1) (n := 1) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add,
    show 10 * c + 0x580 + 1 = 10 * c + 0x581 by omega,
    show 10 * c + 0x581 + 1 = 10 * c + 0x582 by omega,
    show 10 * c + 0x582 + 4 = 10 * c + 0x586 by omega,
    show 10 * c + 0x586 + 1 = 10 * c + 0x587 by omega,
    show 10 * c + 0x587 + 1 = 10 * c + 0x588 by omega,
    show 10 * c + 0x588 + 1 = 10 * c + 0x589 by omega]

private theorem ptsTo_ser5_merge10 (outBase : BitVec 64) (c : Nat) (hc : c < 16)
    (b0 b1 b6 b7 b8 b9 : BitVec 8) (wMid : BitVec 32) :
    (ptsTo (outBase + BitVec.ofNat 64 (10 * c + 0x580)) .full [b0] ∗
     ptsTo (outBase + BitVec.ofNat 64 (10 * c + 0x581)) .full [b1] ∗
     ptsTo (outBase + BitVec.ofNat 64 (10 * c + 0x582)) .full (Arm64.leBytes32 wMid) ∗
     ptsTo (outBase + BitVec.ofNat 64 (10 * c + 0x586)) .full [b6] ∗
     ptsTo (outBase + BitVec.ofNat 64 (10 * c + 0x587)) .full [b7] ∗
     ptsTo (outBase + BitVec.ofNat 64 (10 * c + 0x588)) .full [b8] ∗
     ptsTo (outBase + BitVec.ofNat 64 (10 * c + 0x589)) .full [b9]) =
    ptsTo ((outBase + 0x580#64) + BitVec.ofNat 64 (10 * c)) .full
      ([b0, b1] ++ Arm64.leBytes32 wMid ++ [b6, b7, b8, b9]) := by
  have _ := hc
  have hmid : (Arm64.leBytes32 wMid).length = 4 := AtomSep.Pure.leBytes32_length wMid
  have hbase : (outBase + 0x580#64) + BitVec.ofNat 64 (10 * c) =
      outBase + BitVec.ofNat 64 (10 * c + 0x580) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 0x580 + 10 * c = 10 * c + 0x580 by omega]
  rw [hbase]
  have hrhs : ([b0, b1] ++ Arm64.leBytes32 wMid ++ [b6, b7, b8, b9]) =
      [b0] ++ ([b1] ++ (Arm64.leBytes32 wMid ++ ([b6] ++ ([b7] ++ ([b8] ++ [b9]))))) := by simp
  rw [hrhs, ptsTo_append (bs1 := [b0]) (by simp [hmid]),
      ptsTo_append (bs1 := [b1]) (by simp [hmid]),
      ptsTo_append (bs1 := Arm64.leBytes32 wMid) (by simp [hmid]),
      ptsTo_append (bs1 := [b6]) (by simp),
      ptsTo_append (bs1 := [b7]) (by simp),
      ptsTo_append (bs1 := [b8]) (by simp)]
  simp only [List.length_singleton, hmid, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 10 * c + 0x580 + 1 = 10 * c + 0x581 by omega,
    show 10 * c + 0x581 + 1 = 10 * c + 0x582 by omega,
    show 10 * c + 0x582 + 4 = 10 * c + 0x586 by omega,
    show 10 * c + 0x586 + 1 = 10 * c + 0x587 by omega,
    show 10 * c + 0x587 + 1 = 10 * c + 0x588 by omega]

private theorem leBytes32_uzp1_8b (u vm : BitVec 128) :
    Arm64.leBytes32
      (BitVec.truncate 32
        (AtomSep.evalSimdPermuteVal false 0#2 1#3
          (BitVec.zeroExtend 128 (BitVec.truncate 64 u)) vm)) =
      [(lane16 u 0).truncate 8, (lane16 u 1).truncate 8,
       (lane16 u 2).truncate 8, (lane16 u 3).truncate 8] := by
  dsimp only [AtomSep.evalSimdPermuteVal, getSimdLane, Arm64.leBytes32]
  simp (config := { decide := true }) only [↓reduceIte]
  have hr4 : List.range (64 / (8 <<< (0#2).toNat) / 2) = [0, 1, 2, 3] := rfl
  rw [hr4]; simp only [List.foldl_cons, List.foldl_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rcases b with _ | _ | _ | _ | _ | _ | _ | _ | b <;> try omega
    all_goals simp [lane16, BitVec.truncate_eq_setWidth, BitVec.zeroExtend]

private theorem mapSimdLanes_dup4h (x : BitVec 16) :
    mapSimdLanes false 16 0#128 (fun _ => x.zeroExtend 128) =
      (x.zeroExtend 128 ||| (x.zeroExtend 128 <<< 16) |||
       (x.zeroExtend 128 <<< 32) ||| (x.zeroExtend 128 <<< 48)) := by
  have hfold : mapSimdLanes false 16 0#128 (fun _ => x.zeroExtend 128) =
      (List.range 4).foldl (fun acc j =>
        acc ||| (((x.zeroExtend 128) &&& 0xffff#128) <<< (j * 16))) 0#128 := by
    dsimp only [mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  rw [hfold]
  have hr4 : List.range 4 = [0, 1, 2, 3] := rfl
  rw [hr4]; simp only [List.foldl_cons, List.foldl_nil]
  apply ext_lane16; intro i
  rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | i, hi⟩ <;> try omega
  all_goals
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | b <;> try omega
    all_goals simp [lane16, BitVec.zeroExtend]

private theorem zipSimdLanes_ushl4h_ser5 (src : BitVec 128) :
    zipSimdLanes false 16 src 0x00000000000000000005000300010004#128
      (fun a b =>
        if 0 ≤ (BitVec.truncate 8 b).toInt then
          if 16 ≤ (BitVec.truncate 8 b).toInt.toNat then 0#128
          else a <<< (BitVec.truncate 8 b).toInt.toNat &&& 65535#128
        else
          if 16 ≤ (-(BitVec.truncate 8 b).toInt).toNat then 0#128
          else a >>> (-(BitVec.truncate 8 b).toInt).toNat) =
      ((lane16 src 0 <<< 4).zeroExtend 128 |||
       ((lane16 src 1 <<< 1).zeroExtend 128 <<< 16) |||
       ((lane16 src 2 <<< 3).zeroExtend 128 <<< 32) |||
       ((lane16 src 3 <<< 5).zeroExtend 128 <<< 48)) := by
  have hfold : zipSimdLanes false 16 src 0x00000000000000000005000300010004#128
      (fun a b =>
        if 0 ≤ (BitVec.truncate 8 b).toInt then
          if 16 ≤ (BitVec.truncate 8 b).toInt.toNat then 0#128
          else a <<< (BitVec.truncate 8 b).toInt.toNat &&& 65535#128
        else
          if 16 ≤ (-(BitVec.truncate 8 b).toInt).toNat then 0#128
          else a >>> (-(BitVec.truncate 8 b).toInt).toNat) =
      (List.range 4).foldl (fun acc j =>
        let a := (src >>> (j * 16)) &&& 0xffff#128
        let b := (0x00000000000000000005000300010004#128 >>> (j * 16)) &&& 0xffff#128
        let f := if 0 ≤ (BitVec.truncate 8 b).toInt then
            if 16 ≤ (BitVec.truncate 8 b).toInt.toNat then 0#128
            else a <<< (BitVec.truncate 8 b).toInt.toNat &&& 65535#128
          else
            if 16 ≤ (-(BitVec.truncate 8 b).toInt).toNat then 0#128
            else a >>> (-(BitVec.truncate 8 b).toInt).toNat
        acc ||| ((f &&& 0xffff#128) <<< (j * 16))) 0#128 := by
    dsimp only [zipSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  rw [hfold]
  have hr4 : List.range 4 = [0, 1, 2, 3] := rfl
  rw [hr4]
  simp (config := { decide := true }) only [List.foldl_cons, List.foldl_nil, ↓reduceIte]
  apply ext_lane16; intro i
  rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | i, hi⟩ <;> try omega
  all_goals
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | b <;> try omega
    all_goals simp [lane16, BitVec.zeroExtend]

private theorem dup8x16_0x001f_eq :
    dup8x16 0x001f#16 = 0x001f001f001f001f001f001f001f001f#128 := by
  decide +kernel

private theorem mask_0xffffffe0_128_eq :
    (0xffffffe0ffffffe0ffffffe0ffffffe0#128 : BitVec 128) = dup4x32 0xffffffe0#32 := by
  decide +kernel

private theorem mask_bic_0xffffffe0_128_eq :
    (~~~advSimdExpandImm true 1#4 31#8 ++ ~~~advSimdExpandImm true 1#4 31#8) =
      dup4x32 0xffffffe0#32 := by
  decide +kernel

private theorem split_low5 {w c : BitVec 16} (hw : w &&& 0x001f#16 = c) :
    w = (w &&& 0xffe0#16) ||| c := by
  rw [← hw]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> try omega
  all_goals simp

/-! ## 3. Bit-Packing Step (`0x94..0x15c`) & Full `16`-Iteration Loop -/

@[expose] def ser5Clobbered (rb0 rb : MachineRegs) (x8Val x9Val outBase : BitVec 64) : Prop :=
  ∃ x0 x1 x2 x3 x4 x11 x12 x13 x14 x15 x16 x17 x18 nz fp v6 v7 v16 v17 v18 v19,
    rb = { rb0 with
      x0 := x0, x1 := x1, x2 := x2, x3 := x3, x4 := x4,
      x8 := x8Val, x9 := x9Val, x10 := outBase,
      x11 := x11, x12 := x12, x13 := x13, x14 := x14,
      x15 := x15, x16 := x16, x17 := x17, x18 := x18,
      pstate := nz, fpsr := fp,
      simd := { rb0.simd with
        v6 := v6, v7 := v7, v16 := v16, v17 := v17, v18 := v18, v19 := v19 } }

set_option maxHeartbeats 400000 in
private theorem ser5Pack_step {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {R : SepProp} {rb0 rb : MachineRegs} {inPtr outBase : BitVec 64} {nz0 : PState}
    {cVec0 cVec1 : BitVec 128} {w13Raw w18Raw : BitVec 16} {post : BitVec 64 → SepProp}
    (c : Nat) (hc : c < 16)
    (hv0 : rb0.simd.v0 = dup8x16 3329#16)
    (hv5 : rb0.simd.v5 = 0x00000000000000000005000300010004#128)
    (hc0_mask : cVec0 &&& dup8x16 0x001f#16 = cVec0)
    (hc1_mask : cVec1 &&& dup8x16 0x001f#16 = cVec1)
    (hw13 : w13Raw &&& 0x001f#16 = lane16 cVec0 4)
    (hw18 : w18Raw &&& 0x001f#16 = lane16 cVec1 7)
    (hrb : rb = { rb0 with
      x0 := outBase + BitVec.ofNat 64 (10 * c),
      x1 := rb.x1, x2 := rb.x2, x3 := rb.x3, x4 := rb.x4,
      x8 := BitVec.ofNat 64 (10 * c) + 10#64,
      x9 := inPtr + BitVec.ofNat 64 (32 * c + 48),
      x10 := outBase, x11 := rb.x11, x12 := rb.x12,
      x13 := w13Raw.zeroExtend 64,
      x14 := rb.x14, x15 := rb.x15, x16 := rb.x16, x17 := rb.x17,
      x18 := w18Raw.zeroExtend 64,
      pstate := nz0, fpsr := rb.fpsr,
      simd := { rb0.simd with
        v6 := cVec1, v7 := rb.simd.v7,
        v16 := cVec0, v17 := rb.simd.v17, v18 := rb.simd.v18, v19 := rb.simd.v19 } })
    (hcont : ∀ rb' : MachineRegs,
      ser5Clobbered rb0 rb' (BitVec.ofNat 64 (10 * c) + 10#64)
        (inPtr + BitVec.ofNat 64 (32 * c + 48)) outBase →
      rb'.pstate = nz0 →
      Reaches onExit (plSub.atomAddr ser5LoopAtom.id + 0x15c#64)
        (CodeAtomLoaded ser5LoopAtom plSub ∗ regsOwn rb' ∗
          ptsTo ((outBase + 0x580#64) + BitVec.ofNat 64 (10 * c)) .full
            (byteEncodeChunkVec 5 cVec0 cVec1) ∗ R) post) :
    Reaches onExit (plSub.atomAddr ser5LoopAtom.id + 0x94#64)
      (CodeAtomLoaded ser5LoopAtom plSub ∗ regsOwn rb ∗
        ptsToUninit ((outBase + 0x580#64) + BitVec.ofNat 64 (10 * c)) 10 ∗ R) post := by
  have hsub : CodeAtomLoaded ser5LoopAtom plSub ⊢
      CodeAtomLoaded ser5PackAtom (shiftPl plSub (plSub.atomAddr ser5LoopAtom.id + 0x94#64)) :=
    codeAtomLoaded_subslice_noRelocs (len := 0xc8) ser5LoopAtom_len (by decide +kernel)
  apply reaches_keep_ctx_subslice hsub
  nth_rw 1 [← shiftPl_addr_zero plSub (plSub.atomAddr ser5LoopAtom.id + 0x94#64) ser5PackAtom]
  have huninit10 := ptsToUninit_ser5_split10 outBase c hc
  rw [hrb]
  conv in regsOwn _ => dsimp only; rw [hv0, hv5]
  conv in ptsToUninit _ 10 => rw [huninit10]
  sym_kyber_seg ser5PackAtom ser5PackAtom_len ser5PackAtom_norel ser5PackAtom_align to 0xc8
  apply reaches_drop_sub
  rw [shiftPl_addr_off plSub ser5LoopAtom.id ser5PackAtom 0x94 0xc8 0x15c rfl]
  sep_rw [ptsTo_ser5_merge10 outBase c hc]
  have hc0_lit : cVec0 &&& 0x001f001f001f001f001f001f001f001f#128 = cVec0 := by
    rwa [← dup8x16_0x001f_eq]
  have hc1_lit : cVec1 &&& 0x001f001f001f001f001f001f001f001f#128 = cVec1 := by
    rwa [← dup8x16_0x001f_eq]
  let_goal_pts bsActual
  have hbytes_eq : bsActual = byteEncodeChunkVec 5 cVec0 cVec1 := by
    unfold_local_lets
    clear bsActual hcont hrb hsub huninit10 hv0 hv5 hc0_mask hc1_mask hc
    rw [ext16b_self_8_eq cVec0,
        getSimdLane16_eq_zext cVec1 0 (by decide), getSimdLane16_eq_zext cVec1 1 (by decide),
        getSimdLane16_eq_zext cVec1 2 (by decide), getSimdLane16_eq_zext cVec1 3 (by decide),
        getSimdLane16_eq_zext cVec1 4 (by decide), getSimdLane16_eq_zext cVec1 5 (by decide),
        getSimdLane16_eq_zext cVec1 6 (by decide), getSimdLane16_eq_zext cVec0 0 (by decide),
        getSimdLane16_eq_zext cVec0 1 (by decide), getSimdLane16_eq_zext cVec0 2 (by decide),
        getSimdLane16_eq_zext cVec0 3 (by decide), getSimdLane16_eq_zext cVec0 6 (by decide),
        getSimdLane16_eq_zext _ 3 (by decide), mapSimdLanes_dup4h, zipSimdLanes_ushl4h_ser5,
        getSimdLane16_eq_zext _ 3 (by decide), leBytes32_uzp1_8b,
        split_low5 hw13, split_low5 hw18, ← neonSerialize5Bytes_eq]
    simp only [trunc64_zext128_16, trunc8_zext64_32, trunc32_zext64_16]
    unfold neonSerialize5Bytes neonSerialize5Half
    rw [← hc0_lit, ← hc1_lit]
    clear hc0_lit hc1_lit hw13 hw18
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      apply BitVec.eq_of_getLsbD_eq; intro bit hbit
      rcases bit with _ | _ | _ | _ | _ | _ | _ | _ | bit <;> try omega
      all_goals
        simp [lane16, BitVec.truncate_eq_setWidth, BitVec.zeroExtend]
  conv in ptsTo ((outBase + 0x580#64) + _) .full _ =>
    change ptsTo _ .full bsActual
    rw [hbytes_eq]
  clear hbytes_eq bsActual
  let_goal_rb rbNext
  have hnext := hcont rbNext
    ⟨rbNext.x0, rbNext.x1, rbNext.x2, rbNext.x3, rbNext.x4,
     rbNext.x11, rbNext.x12, rbNext.x13, rbNext.x14, rbNext.x15,
     rbNext.x16, rbNext.x17, rbNext.x18, rbNext.pstate, rbNext.fpsr,
     rbNext.simd.v6, rbNext.simd.v7, rbNext.simd.v16, rbNext.simd.v17,
     rbNext.simd.v18, rbNext.simd.v19, by
       dsimp +zetaDelta only [rbNext]; rw [hv0, hv5]⟩
    rfl
  refine AtomSep.Reaches.mono_pre ?_ hnext; sep_perm

set_option maxHeartbeats 400000 in
private theorem ser5Loop_step {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {R : SepProp} {rb0 rb : MachineRegs} {inPtr outBase : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (c : Nat) (hc : c < 16) (hbs : bs.length = 512)
    (hv0 : rb0.simd.v0 = dup8x16 3329#16)
    (hv1 : rb0.simd.v1 = dup4x32 0x001fffe0#32)
    (hv2 : rb0.simd.v2 = dup8x16 0x001f#16)
    (hv3 : rb0.simd.v3 = dup4x32 1664#32)
    (hv4 : rb0.simd.v4 = dup4x32 10321340#32)
    (hv5 : rb0.simd.v5 = 0x00000000000000000005000300010004#128)
    (hrb : ser5Clobbered rb0 rb (BitVec.ofNat 64 (10 * c))
      (inPtr + BitVec.ofNat 64 (32 * c + 16)) outBase)
    (htaken : c < 15 → ∀ rb' : MachineRegs,
      ser5Clobbered rb0 rb' (BitVec.ofNat 64 (10 * (c + 1)))
        (inPtr + BitVec.ofNat 64 (32 * (c + 1) + 16)) outBase →
      Reaches onExit (plSub.atomAddr ser5LoopAtom.id + 0#64)
        (CodeAtomLoaded ser5LoopAtom plSub ∗ regsOwn rb' ∗ ptsTo inPtr dq bs ∗
          ptsTo (outBase + 0x580#64) .full (chunkPrefixBytes (ser5ChunkAt bs) (c + 1)) ∗
          uninitSlots (outBase + 0x580#64) (10 * (c + 1)) 10 (16 - (c + 1)) ∗ R) post)
    (hdone : c = 15 → ∀ rb' : MachineRegs,
      ser5Clobbered rb0 rb' 0xa0#64 (inPtr + 528#64) outBase →
      Reaches onExit (plSub.atomAddr ser5LoopAtom.id + 0x160#64)
        (CodeAtomLoaded ser5LoopAtom plSub ∗ regsOwn rb' ∗ ptsTo inPtr dq bs ∗
          ptsTo (outBase + 0x580#64) .full (chunkPrefixBytes (ser5ChunkAt bs) 16) ∗ R) post) :
    Reaches onExit (plSub.atomAddr ser5LoopAtom.id + 0#64)
      (CodeAtomLoaded ser5LoopAtom plSub ∗ regsOwn rb ∗ ptsTo inPtr dq bs ∗
        ptsTo (outBase + 0x580#64) .full (chunkPrefixBytes (ser5ChunkAt bs) c) ∗
        uninitSlots (outBase + 0x580#64) (10 * c) 10 (16 - c) ∗ R) post := by
  rcases hrb with ⟨x0, x1, x2, x3, x4, x11, x12, x13, x14, x15, x16, x17, x18,
    nz, fp, v6, v7, v16, v17, v18, v19, rfl⟩
  have hsl_len : (AtomSep.Pure.readSlice bs (32 * c) 32).length = 32 :=
    AtomSep.Pure.readSlice_length (by omega)
  have hfocus := ptsTo_focus_slice32 inPtr dq bs hbs c hc
  have hoff : inPtr + BitVec.ofNat 64 (32 * c) =
      inPtr + BitVec.ofNat 64 (32 * c + 16 + 18446744073709551600) := by
    have hall : ∀ j : Fin 16,
        BitVec.ofNat 64 (32 * j.val) = BitVec.ofNat 64 (32 * j.val + 16 + 18446744073709551600) := by
      decide
    exact congrArg (inPtr + ·) (hall ⟨c, hc⟩)
  rw [hoff] at hfocus
  have huninit := uninitSlots_step_stride (outBase + 0x580#64) 10 c hc
  conv in regsOwn _ => dsimp only; rw [hv0, hv1, hv2, hv3, hv4, hv5]
  conv in ptsTo inPtr dq bs => rw [hfocus]
  conv in uninitSlots _ _ _ _ => rw [huninit]
  sym_kyber_seg ser5LoopAtom ser5LoopAtom_len ser5LoopAtom_norel ser5LoopAtom_align to 0x14
  conv in regsOwn _ =>
    rw [word128_readSlice32_lo hbs c hc, word128_readSlice32_hi hbs c hc]
  sym_kyber_seg ser5LoopAtom ser5LoopAtom_len ser5LoopAtom_norel ser5LoopAtom_align to 0x94
  set q6In := PolyVec128 (bytesToPoly16 bs) ⟨2 * c, by omega⟩
  set q7In := PolyVec128 (bytesToPoly16 bs) ⟨2 * c + 1, by omega⟩
  let_goal_rb rbMid
  refine AtomSep.Reaches.mono_pre (P' :=
      CodeAtomLoaded ser5LoopAtom plSub ∗ regsOwn rbMid ∗
        ptsToUninit ((outBase + 0x580#64) + BitVec.ofNat 64 (10 * c)) 10 ∗
        (ptsTo inPtr dq (bs.take (32 * c)) ∗
         ptsTo (inPtr + BitVec.ofNat 64 (32 * c + 16 + 18446744073709551600)) dq
           (AtomSep.Pure.readSlice bs (32 * c) 32) ∗
         ptsTo (inPtr + BitVec.ofNat 64 (32 * (c + 1))) dq (bs.drop (32 * (c + 1))) ∗
         ptsTo (outBase + 0x580#64) .full (chunkPrefixBytes (ser5ChunkAt bs) c) ∗
         uninitSlots (outBase + 0x580#64) (10 * (c + 1)) 10 (16 - (c + 1)) ∗ R))
    (by sep_perm) ?_
  refine ser5Pack_step (rb0 := rb0) (rb := rbMid) (inPtr := inPtr) (outBase := outBase)
    (nz0 := rbMid.pstate) (cVec0 := neonCompress8h 5 q6In) (cVec1 := neonCompress8h 5 q7In)
    (w13Raw := lane16 (ser5EvenOut q6In) 4) (w18Raw := lane16 (ser5OddOut q7In) 6)
    c hc hv0 hv5 (neonCompress8h_5_mask q6In) (neonCompress8h_5_mask q7In)
    (ser5_even4_mask q6In) (ser5_odd6_mask q7In) ?_ ?_
  · unfold_local_lets
    simp only [atomsep_cmltZero8h_eq, atomsep_add8h_eq, atomsep_add4s_eq,
      atomsep_shl4s_eq _ 5 (by decide), atomsep_ushr4s_eq _ 11 (by decide),
      atomsep_ushr4s_eq _ 4 (by decide), atomsep_sqdmulh4s_eq, atomsep_trn1_8h_eq,
      umov16_eq_zext64 _ 4 (by decide), umov16_eq_zext64 _ 6 (by decide),
      mask_bic_0xffffffe0_128_eq]
    have hcomp5 : ∀ vn : BitVec 128,
        (simdTrn1_8h (ser5EvenOut vn) (ser5OddOut vn) &&& dup8x16 0x001f#16) =
          neonCompress8h 5 vn := ser5_compress_eq
    dsimp only [ser5EvenOut, ser5OddOut] at hcomp5 ⊢
    rw [hv0, hv1, hv2, hv3, hv4, hv5,
        hcomp5 (PolyVec128 (bytesToPoly16 bs) ⟨2 * c, by omega⟩),
        hcomp5 (PolyVec128 (bytesToPoly16 bs) ⟨2 * c + 1, by omega⟩),
        show 32 * c + 16 + 32 = 32 * c + 48 by omega]
    rfl
  · intro rbAfter hclob hpst
    have hmerge_in := hfocus.symm
    have hchunk_eq : byteEncodeChunkVec 5 (neonCompress8h 5 q6In) (neonCompress8h 5 q7In) =
        ser5ChunkAt bs c := by
      dsimp only [ser5ChunkAt, q6In, q7In]; simp only [Nat.mod_eq_of_lt hc]
    rw [hchunk_eq]
    have hmerge_out := ptsTo_chunkPrefixBytes_snoc (outBase + 0x580#64)
      (ser5ChunkAt bs) (ser5ChunkAt_length bs) c (by omega)
    rcases hclob with ⟨x0', x1', x2', x3', x4', x11', x12', x13', x14', x15',
      x16', x17', x18', nz', fp', v6', v7', v16', v17', v18', v19', rfl⟩
    dsimp only at hpst; rw [hpst]
    dsimp +zetaDelta only [rbMid]
    sym_branch hbr
    · have hc15 : c < 15 := by
        by_contra hge; have h15 : c = 15 := by omega
        subst h15; exact Bool.false_ne_true (cmp160_bne_eq15.symm.trans hbr)
      sep_rw [hmerge_in]; sep_rw [hmerge_out]
      let_goal_rb rbEnd
      have hnext := htaken hc15 rbEnd
        ⟨rbEnd.x0, rbEnd.x1, rbEnd.x2, rbEnd.x3, rbEnd.x4,
         rbEnd.x11, rbEnd.x12, rbEnd.x13, rbEnd.x14, rbEnd.x15,
         rbEnd.x16, rbEnd.x17, rbEnd.x18, rbEnd.pstate, rbEnd.fpsr,
         rbEnd.simd.v6, rbEnd.simd.v7, rbEnd.simd.v16, rbEnd.simd.v17,
         rbEnd.simd.v18, rbEnd.simd.v19, by
           dsimp +zetaDelta only [rbEnd]
           rw [← BitVec.ofNat_add (10 * c) 10,
               show 10 * c + 10 = 10 * (c + 1) by omega,
               show 32 * c + 48 = 32 * (c + 1) + 16 by omega]⟩
      refine AtomSep.Reaches.mono_pre ?_ hnext; sep_perm
    · have hc15 : c = 15 := by
        by_contra hne; exact Bool.false_ne_true (hbr.symm.trans (cmp160_bne_lt15 (by omega)))
      sep_rw [hmerge_in]; sep_rw [hmerge_out]; subst hc15
      sep_rw [show uninitSlots (outBase + 0x580#64) (10 * (15 + 1)) 10 (16 - (15 + 1)) =
        AtomSep.emp from rfl]
      let_goal_rb rbEnd
      have hnext := hdone rfl rbEnd
        ⟨rbEnd.x0, rbEnd.x1, rbEnd.x2, rbEnd.x3, rbEnd.x4,
         rbEnd.x11, rbEnd.x12, rbEnd.x13, rbEnd.x14, rbEnd.x15,
         rbEnd.x16, rbEnd.x17, rbEnd.x18, rbEnd.pstate, rbEnd.fpsr,
         rbEnd.simd.v6, rbEnd.simd.v7, rbEnd.simd.v16, rbEnd.simd.v17,
         rbEnd.simd.v18, rbEnd.simd.v19, by
           dsimp +zetaDelta only [rbEnd]; rfl⟩
      refine AtomSep.Reaches.mono_pre ?_ hnext; sep_perm

private theorem ser5Loop_from (m : Nat) :
    ∀ {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement} {R : SepProp}
      {rb0 rb : MachineRegs} {inPtr outBase : BitVec 64} {dq : Dfrac}
      {bs : List (BitVec 8)} {post : BitVec 64 → SepProp},
      m < 16 → bs.length = 512 →
      rb0.simd.v0 = dup8x16 3329#16 →
      rb0.simd.v1 = dup4x32 0x001fffe0#32 →
      rb0.simd.v2 = dup8x16 0x001f#16 →
      rb0.simd.v3 = dup4x32 1664#32 →
      rb0.simd.v4 = dup4x32 10321340#32 →
      rb0.simd.v5 = 0x00000000000000000005000300010004#128 →
      ser5Clobbered rb0 rb (BitVec.ofNat 64 (10 * (15 - m)))
        (inPtr + BitVec.ofNat 64 (32 * (15 - m) + 16)) outBase →
      (∀ rb' : MachineRegs,
        ser5Clobbered rb0 rb' 0xa0#64 (inPtr + 528#64) outBase →
        Reaches onExit (plSub.atomAddr ser5LoopAtom.id + 0x160#64)
          (CodeAtomLoaded ser5LoopAtom plSub ∗ regsOwn rb' ∗ ptsTo inPtr dq bs ∗
            ptsTo (outBase + 0x580#64) .full (chunkPrefixBytes (ser5ChunkAt bs) 16) ∗ R) post) →
      Reaches onExit (plSub.atomAddr ser5LoopAtom.id + 0#64)
        (CodeAtomLoaded ser5LoopAtom plSub ∗ regsOwn rb ∗ ptsTo inPtr dq bs ∗
          ptsTo (outBase + 0x580#64) .full (chunkPrefixBytes (ser5ChunkAt bs) (15 - m)) ∗
          uninitSlots (outBase + 0x580#64) (10 * (15 - m)) 10 (16 - (15 - m)) ∗ R) post := by
  induction m with
  | zero =>
    intro onExit plSub R rb0 rb inPtr outBase dq bs post _hm hbs hv0 hv1 hv2 hv3 hv4 hv5 hrb hcont
    exact ser5Loop_step 15 (by decide) hbs hv0 hv1 hv2 hv3 hv4 hv5 hrb
      (fun hlt => absurd hlt (by decide)) (fun _ => hcont)
  | succ m' ih =>
    intro onExit plSub R rb0 rb inPtr outBase dq bs post hm hbs hv0 hv1 hv2 hv3 hv4 hv5 hrb hcont
    exact ser5Loop_step (15 - (m' + 1)) (by omega) hbs hv0 hv1 hv2 hv3 hv4 hv5 hrb
      (fun _ rb' hrb' => by
        rw [show 15 - (m' + 1) + 1 = 15 - m' by omega] at hrb' ⊢
        exact ih (by omega) hbs hv0 hv1 hv2 hv3 hv4 hv5 hrb' hcont)
      (fun heq => by omega)

/-- `kyber_encapsulate` `+0xaa88..+0xabe8`: 16-iteration NEON `compress_5 + serialize_5` loop
    writing `160` bytes equal to `compressAndEncode 5 f` at `outBase + 0x580#64`. -/
theorem enc_ser5_loop_aa88 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded kyberEncapsNeonAtom pl)
    {rb : MachineRegs} {inPtr outBase : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {f : Poly} {B : Int} {post : BitVec 64 → SepProp}
    (hbs : bs.length = 512) (hf : f.size = 256) (hB : B < 3329)
    (hbnd : PolyBounded16 B (bytesToPoly16 bs))
    (hrep : PolyRepresents (bytesToPoly16 bs) f)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = inPtr + 16#64) (hx10 : rb.x10 = outBase)
    (hv0 : rb.simd.v0 = dup8x16 3329#16)
    (hv1 : rb.simd.v1 = dup4x32 0x001fffe0#32)
    (hv2 : rb.simd.v2 = dup8x16 0x001f#16)
    (hv3 : rb.simd.v3 = dup4x32 1664#32)
    (hv4 : rb.simd.v4 = dup4x32 10321340#32)
    (hv5 : rb.simd.v5 = 0x00000000000000000005000300010004#128)
    (hcont : ∀ rb' : MachineRegs,
      ser5Clobbered rb rb' 0xa0#64 (inPtr + 528#64) outBase →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0xabe8#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo inPtr dq bs ∗
          ptsTo (outBase + 0x580#64) .full (compressAndEncode 5 f) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0xaa88#64)
      (ctx ∗ (regsOwn rb ∗ ptsTo inPtr dq bs ∗ ptsToUninit (outBase + 0x580#64) 160 ∗ R)) post := by
  have hsub : ctx ⊢ CodeAtomLoaded ser5LoopAtom
      (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0xaa88#64)) :=
    hcode.trans (codeAtomLoaded_subslice_noRelocs (len := 0x160)
      kyberEncapsNeonAtom_bytes_len (by decide +kernel))
  apply reaches_keep_ctx_subslice hsub
  nth_rw 1 [← shiftPl_addr_zero pl (pl.atomAddr kyberEncapsNeonAtom.id + 0xaa88#64) ser5LoopAtom]
  conv in ptsToUninit _ 160 => change ptsToUninit _ (10 * 16)
  sep_rw [ptsToUninit_init_chunks (outBase + 0x580#64) 10 (ser5ChunkAt bs) (by decide)]
  have hloop := ser5Loop_from 15 (onExit := onExit)
    (plSub := shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0xaa88#64))
    (R := R ∗ ctx) (rb0 := rb) (rb := rb) (inPtr := inPtr) (outBase := outBase)
    (dq := dq) (bs := bs) (post := post) (by decide) hbs hv0 hv1 hv2 hv3 hv4 hv5
    ⟨rb.x0, rb.x1, rb.x2, rb.x3, rb.x4, rb.x11, rb.x12, rb.x13, rb.x14, rb.x15,
     rb.x16, rb.x17, rb.x18, rb.pstate, rb.fpsr, rb.simd.v6, rb.simd.v7,
     rb.simd.v16, rb.simd.v17, rb.simd.v18, rb.simd.v19, by
       cases rb; dsimp only at hx8 hx9 hx10 ⊢; subst hx8 hx9 hx10; rfl⟩
    (fun rb' hrb' => by
      apply reaches_drop_sub
      rw [shiftPl_addr_off pl kyberEncapsNeonAtom.id ser5LoopAtom 0xaa88 0x160 0xabe8 rfl]
      have hflat : chunkPrefixBytes (ser5ChunkAt bs) 16 = compressAndEncode 5 f :=
        compressChunkVec_flatten_eq_compressAndEncode (Or.inr (Or.inl rfl)) hf
          (polyBounded16_imp_compress_bounds hB hbnd) hrep
      rw [hflat]
      refine AtomSep.Reaches.mono_pre ?_ (hcont rb' hrb'); sep_perm)
  refine AtomSep.Reaches.mono_pre ?_ hloop; sep_perm

/-- `kyber_decapsulate` `+0xe3e4..+0xe544`: 16-iteration NEON `compress_5 + serialize_5` loop
    writing `160` bytes equal to `compressAndEncode 5 f` at `outBase + 0x580#64`. -/
theorem dec_ser5_loop_e3e4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {inPtr outBase : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {f : Poly} {B : Int} {post : BitVec 64 → SepProp}
    (hbs : bs.length = 512) (hf : f.size = 256) (hB : B < 3329)
    (hbnd : PolyBounded16 B (bytesToPoly16 bs))
    (hrep : PolyRepresents (bytesToPoly16 bs) f)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = inPtr + 16#64) (hx10 : rb.x10 = outBase)
    (hv0 : rb.simd.v0 = dup8x16 3329#16)
    (hv1 : rb.simd.v1 = dup4x32 0x001fffe0#32)
    (hv2 : rb.simd.v2 = dup8x16 0x001f#16)
    (hv3 : rb.simd.v3 = dup4x32 1664#32)
    (hv4 : rb.simd.v4 = dup4x32 10321340#32)
    (hv5 : rb.simd.v5 = 0x00000000000000000005000300010004#128)
    (hcont : ∀ rb' : MachineRegs,
      ser5Clobbered rb rb' 0xa0#64 (inPtr + 528#64) outBase →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xe544#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo inPtr dq bs ∗
          ptsTo (outBase + 0x580#64) .full (compressAndEncode 5 f) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xe3e4#64)
      (ctx ∗ (regsOwn rb ∗ ptsTo inPtr dq bs ∗ ptsToUninit (outBase + 0x580#64) 160 ∗ R)) post := by
  have hsub : ctx ⊢ CodeAtomLoaded ser5LoopAtom
      (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xe3e4#64)) :=
    hcode.trans (codeAtomLoaded_subslice_noRelocs (len := 0x160)
      kyberDecapsNeonAtom_bytes_len ser5LoopAtom_dec_bytes_eq)
  apply reaches_keep_ctx_subslice hsub
  nth_rw 1 [← shiftPl_addr_zero pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xe3e4#64) ser5LoopAtom]
  conv in ptsToUninit _ 160 => change ptsToUninit _ (10 * 16)
  sep_rw [ptsToUninit_init_chunks (outBase + 0x580#64) 10 (ser5ChunkAt bs) (by decide)]
  have hloop := ser5Loop_from 15 (onExit := onExit)
    (plSub := shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xe3e4#64))
    (R := R ∗ ctx) (rb0 := rb) (rb := rb) (inPtr := inPtr) (outBase := outBase)
    (dq := dq) (bs := bs) (post := post) (by decide) hbs hv0 hv1 hv2 hv3 hv4 hv5
    ⟨rb.x0, rb.x1, rb.x2, rb.x3, rb.x4, rb.x11, rb.x12, rb.x13, rb.x14, rb.x15,
     rb.x16, rb.x17, rb.x18, rb.pstate, rb.fpsr, rb.simd.v6, rb.simd.v7,
     rb.simd.v16, rb.simd.v17, rb.simd.v18, rb.simd.v19, by
       cases rb; dsimp only at hx8 hx9 hx10 ⊢; subst hx8 hx9 hx10; rfl⟩
    (fun rb' hrb' => by
      apply reaches_drop_sub
      rw [shiftPl_addr_off pl kyberDecapsNeonAtom.id ser5LoopAtom 0xe3e4 0x160 0xe544 rfl]
      have hflat : chunkPrefixBytes (ser5ChunkAt bs) 16 = compressAndEncode 5 f :=
        compressChunkVec_flatten_eq_compressAndEncode (Or.inr (Or.inl rfl)) hf
          (polyBounded16_imp_compress_bounds hB hbnd) hrep
      rw [hflat]
      refine AtomSep.Reaches.mono_pre ?_ (hcont rb' hrb'); sep_perm)
  refine AtomSep.Reaches.mono_pre ?_ hloop; sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Ser5
