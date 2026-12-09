/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/


module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Decode1
import LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeInit
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SimdExt
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Raw
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SerBase
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeInit
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Raw

/-!
# `ct2` 16-Iter `deserialize_4` + NEON `decompress_4` (`+0x1828 .. +0x1940`) (`Decaps768DecodeCt2`)

Verifies `[0x1828 .. 0x1940]` on `decapsulateNeonAtom` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeCt2

open Arm64 (leBytes16 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk Dfrac Entails MachineRegs Reaches SepProp StackBelow
  emp ptsTo ptsToUninit ptsTo_append regsOwn)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement step_atom_call26_frameX30)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec
  (Poly16 byteDecodeRaw bytesToPoly16 decodeAndDecompress decompressCoeff)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
  (lane16 lane32 pack8x16 fin8_cases lane16_pack8x16 ext_lane16 vec128ToPoly16 getD_vec128ToPoly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (simdTrn1_8h lane16_simdTrn1_8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress
  (neonDecompressLane16 neonDecompressLane16_spec)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Decode1 (byteDecodeRaw_lt_two_pow)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
  (simdXtn4h simdShrn4h16 lane16_simdXtn4h lane16_simdShrn4h16)
open LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase
  (deserialize4Sym deserialize4Spec deserialize4Spec_frameX30 deserialize4Out_eq_chunk
   decodeCoeff16 deserializeChunk16Bytes decodeCoeff16_chunk_toNat_eq_byteDecodeRaw)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
  (subRelId subAtomRel shiftPlSub)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs
  (decapsulateNeonAtom decapsulateNeonAtom_len Decaps768Placement Decaps768LoadedCtx
   decapsCtx_deserialize4_ok reaches_with_subCtx reaches_forget_ptsTo
   poly16ToBytes poly16ToBytes_bytesToPoly16)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure
  (decapsCtx_neonCode decodeAndDecompress_size decodeAndDecompress4_poly16_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeInit
  (reaches_of_cur_regs reaches_frame subslice_rel_ok segCt2Pre)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
  (subAtom shiftPl codeAtomLoaded_subslice_noRelocs
   uninitSlots ptsToUninit_eq_uninitSlots dup4x32 lane32_dup4x32
   simdUshr4s lane32_simdUshr4s simdUmlal4s lane32_simdUmlal4s)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem (slots16 reaches_restore_slots16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
  (polyPairPrefixBytes polyPairPrefixBytes_length bytesToPoly16_polyPairPrefixBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Raw
  (uninitSlots_step32 ptsTo_polyPairPrefixBytes_snoc32 ptsToUninit512_init_pairs)

/-! ## 4. `ct2` 16-Iter `deserialize_4` + NEON `decompress_4` (`+0x1828 .. +0x1940`) -/

private def hwDecompVec (d : Nat) (bias : BitVec 32) (raw qMul : BitVec 128) : BitVec 128 :=
  simdTrn1_8h
    (simdUshr4s (simdUmlal4s false (dup4x32 bias) (simdXtn4h raw) qMul) d)
    (simdUshr4s (simdUmlal4s false (dup4x32 bias) (simdShrn4h16 raw) qMul) d)

private theorem lane32_lo16_eq_lane16_even (v : BitVec 128) (k : Fin 4) :
    (lane32 v k).truncate 16 = lane16 v ⟨2 * k.val, by omega⟩ := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  simp only [lane32, lane16, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', hr, show r < 32 by omega, decide_true, Bool.true_and]
  congr 1; omega

private theorem lane32_ushr16_trunc16 (raw : BitVec 128) (k : Fin 4) :
    ((lane32 raw k) >>> 16).truncate 16 = lane16 raw ⟨2 * k.val + 1, by omega⟩ := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  simp only [lane32, lane16, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, hr,
    show 16 + r < 32 by omega, decide_true, Bool.true_and]
  congr 1; omega

private theorem lane16_low4_of_trunc64 {v : BitVec 128}
    (hv : v.truncate 64 = 0x0d010d010d010d01#64) (i : Fin 8) (hi : i.val < 4) :
    lane16 v i = 3329#16 := by
  have h1 : lane16 v i = lane16 ((v.truncate 64).zeroExtend 128) i := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [lane16, BitVec.truncate_eq_setWidth, BitVec.zeroExtend,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hk,
      show 16 * i.val + k < 128 by omega, show 16 * i.val + k < 64 by omega,
      decide_true, Bool.true_and]
  rw [h1, hv]; induction i using fin8_cases <;> first | omega | decide

private theorem hwDecompVec_eq (d : Nat) (bias : BitVec 32) (raw qMul : BitVec 128)
    (hbias : bias = BitVec.ofNat 32 (1 <<< (d - 1)))
    (hq : qMul.truncate 64 = 0x0d010d010d010d01#64) :
    hwDecompVec d bias raw qMul = pack8x16 (fun i => neonDecompressLane16 d (lane16 raw i)) := by
  subst hbias
  have hEven (k : Fin 4) :
      lane16 (simdUshr4s (simdUmlal4s false (dup4x32 (BitVec.ofNat 32 (1 <<< (d - 1)))) (simdXtn4h raw) qMul) d)
        ⟨2 * k.val, by omega⟩ = neonDecompressLane16 d (lane16 raw ⟨2 * k.val, by omega⟩) := by
    rw [← lane32_lo16_eq_lane16_even _ k, lane32_simdUshr4s, lane32_simdUmlal4s, lane32_dup4x32]
    simp only [Bool.false_eq_true, ↓reduceIte, lane16_simdXtn4h, k.isLt, ↓reduceDIte]
    rw [lane16_low4_of_trunc64 hq ⟨k.val, by omega⟩ k.isLt, lane32_lo16_eq_lane16_even raw k]
    simp [neonDecompressLane16, BitVec.add_comm]
  have hOdd (k : Fin 4) :
      lane16 (simdUshr4s (simdUmlal4s false (dup4x32 (BitVec.ofNat 32 (1 <<< (d - 1)))) (simdShrn4h16 raw) qMul) d)
        ⟨2 * k.val, by omega⟩ = neonDecompressLane16 d (lane16 raw ⟨2 * k.val + 1, by omega⟩) := by
    rw [← lane32_lo16_eq_lane16_even _ k, lane32_simdUshr4s, lane32_simdUmlal4s, lane32_dup4x32]
    simp only [Bool.false_eq_true, ↓reduceIte, lane16_simdShrn4h16, k.isLt, ↓reduceDIte]
    rw [lane16_low4_of_trunc64 hq ⟨k.val, by omega⟩ k.isLt, lane32_ushr16_trunc16 raw k]
    simp [neonDecompressLane16, BitVec.add_comm]
  apply ext_lane16; intro i; unfold hwDecompVec
  induction i using fin8_cases
  · rw [lane16_pack8x16, lane16_simdTrn1_8h]; exact hEven 0
  · rw [lane16_pack8x16, lane16_simdTrn1_8h]; exact hOdd 0
  · rw [lane16_pack8x16, lane16_simdTrn1_8h]; exact hEven 1
  · rw [lane16_pack8x16, lane16_simdTrn1_8h]; exact hOdd 1
  · rw [lane16_pack8x16, lane16_simdTrn1_8h]; exact hEven 2
  · rw [lane16_pack8x16, lane16_simdTrn1_8h]; exact hOdd 2
  · rw [lane16_pack8x16, lane16_simdTrn1_8h]; exact hEven 3
  · rw [lane16_pack8x16, lane16_simdTrn1_8h]; exact hOdd 3

private theorem leBytes128_pack8x16 (f : Fin 8 → BitVec 16) :
    leBytes128 (pack8x16 f) =
      leBytes16 (f 0) ++ leBytes16 (f 1) ++ leBytes16 (f 2) ++ leBytes16 (f 3) ++
      leBytes16 (f 4) ++ leBytes16 (f 5) ++ leBytes16 (f 6) ++ leBytes16 (f 7) := by
  have hlo (s : Fin 8) (off k : Nat) (hoff : 16 * s.val + k = off) (hs : s.val < 4) (hk : k ≤ 8) :
      ((pack8x16 f).extractLsb' 0 64).extractLsb' off 8 = (f s).extractLsb' k 8 := by
    subst hoff; rw [← lane16_pack8x16 f s]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lane16, BitVec.getLsbD_extractLsb', hi, show k + i < 16 by omega,
      Nat.zero_add, Nat.add_assoc, show 16 * s.val + (k + i) < 64 by omega, decide_true, Bool.true_and]
  have hhi (s : Fin 8) (off k : Nat) (hoff : 16 * (s.val - 4) + k = off) (hs : 4 ≤ s.val) (hk : k ≤ 8) :
      ((pack8x16 f).extractLsb' 64 64).extractLsb' off 8 = (f s).extractLsb' k 8 := by
    subst hoff; rw [← lane16_pack8x16 f s]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lane16, BitVec.getLsbD_extractLsb', hi, show k + i < 16 by omega,
      show 16 * (s.val - 4) + k + i < 64 by omega, decide_true, Bool.true_and]
    congr 1; omega
  dsimp only [leBytes128, Arm64.leBytes64, leBytes16, List.cons_append, List.nil_append]
  rw [hlo 0 0 0 rfl (by decide) (by decide), hlo 0 8 8 rfl (by decide) (by decide),
      hlo 1 16 0 rfl (by decide) (by decide), hlo 1 24 8 rfl (by decide) (by decide),
      hlo 2 32 0 rfl (by decide) (by decide), hlo 2 40 8 rfl (by decide) (by decide),
      hlo 3 48 0 rfl (by decide) (by decide), hlo 3 56 8 rfl (by decide) (by decide),
      hhi 4 0 0 rfl (by decide) (by decide), hhi 4 8 8 rfl (by decide) (by decide),
      hhi 5 16 0 rfl (by decide) (by decide), hhi 5 24 8 rfl (by decide) (by decide),
      hhi 6 32 0 rfl (by decide) (by decide), hhi 6 40 8 rfl (by decide) (by decide),
      hhi 7 48 0 rfl (by decide) (by decide), hhi 7 56 8 rfl (by decide) (by decide)]

private theorem deserializeChunk16Bytes_eq_leBytes128_pair (d : Nat) (chunk : List (BitVec 8)) :
    deserializeChunk16Bytes d chunk =
      leBytes128 (pack8x16 fun i => decodeCoeff16 d chunk i.val) ++
      leBytes128 (pack8x16 fun i => decodeCoeff16 d chunk (8 + i.val)) := by
  have hr : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
  unfold deserializeChunk16Bytes; rw [hr, leBytes128_pack8x16, leBytes128_pack8x16]; simp [List.append_assoc]

private def decompPairAt (d : Nat) (bs : List (BitVec 8)) (c : Nat) : BitVec 128 × BitVec 128 :=
  let chunk := AtomSep.Pure.readSlice bs (2 * d * c) (2 * d)
  (pack8x16 (fun i => neonDecompressLane16 d (decodeCoeff16 d chunk i.val)),
   pack8x16 (fun i => neonDecompressLane16 d (decodeCoeff16 d chunk (8 + i.val))))

private theorem ptsTo_focus_slice {srcPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (step total : Nat) (hbs : bs.length = total) (c : Nat) (hc : step * (c + 1) ≤ total)
    (hbnd : total ≤ 2 ^ 64 := by decide) :
    ptsTo srcPtr dq bs =
      (ptsTo srcPtr dq (bs.take (step * c)) ∗
       ptsTo (srcPtr + BitVec.ofNat 64 (step * c)) dq (AtomSep.Pure.readSlice bs (step * c) step) ∗
       ptsTo (srcPtr + BitVec.ofNat 64 (step * (c + 1))) dq (bs.drop (step * (c + 1)))) := by
  have hmul : step * (c + 1) = step * c + step := Nat.mul_succ step c
  have hbs_eq : bs = (bs.take (step * c) ++ AtomSep.Pure.readSlice bs (step * c) step) ++ bs.drop (step * (c + 1)) := by
    dsimp only [AtomSep.Pure.readSlice]
    have h1 : (bs.take (step * (c + 1))).take (step * c) = bs.take (step * c) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have h2 : (bs.take (step * (c + 1))).drop (step * c) = (bs.drop (step * c)).take step := by
      rw [List.drop_take, show step * (c + 1) - step * c = step by omega]
    calc bs = bs.take (step * (c + 1)) ++ bs.drop (step * (c + 1)) := (List.take_append_drop _ bs).symm
      _ = ((bs.take (step * (c + 1))).take (step * c) ++
            (bs.take (step * (c + 1))).drop (step * c)) ++ bs.drop (step * (c + 1)) := by
            rw [List.take_append_drop (step * c)]
      _ = (bs.take (step * c) ++ (bs.drop (step * c)).take step) ++ bs.drop (step * (c + 1)) := by rw [h1, h2]
  have hl1 : (bs.take (step * c)).length = step * c := by rw [List.length_take, hbs]; omega
  have hl2 : (AtomSep.Pure.readSlice bs (step * c) step).length = step := AtomSep.Pure.readSlice_length (by rw [hbs]; omega)
  have hl3 : (bs.drop (step * (c + 1))).length = total - step * (c + 1) := by rw [List.length_drop, hbs]
  nth_rw 1 [hbs_eq]
  rw [ptsTo_append (by rw [List.length_append, hl1, hl2, hl3]; omega), ptsTo_append (by rw [hl1, hl2]; omega)]
  simp only [List.length_append, hl1, hl2, ← hmul]; sep_perm

private theorem atomsep_umlal4s_eq (vd vn vm : BitVec 128) :
    Arm64.evalSimdThreeDiff false true 1#2 8#4 vd vn vm = simdUmlal4s false vd vn vm := by
  let s0 : AtomSep.SimdRegs := ⟨vn, vm, vd, 0#128, 0#128, 0#128, 0#128, 0#128,
    0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128,
    0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128,
    0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128⟩
  let rb : MachineRegs := ⟨0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
    0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
    0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
    0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
    ⟨false, false, false, false⟩, 0#32, s0⟩
  have h := Ntt1024SimdExt.evalPure_simdUmlal4s 0#64 false 1#5 0#5 2#5 rb
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdThreeDiffPure?] at h
  simp (config := { decide := true }) only [↓reduceIte] at h
  exact congrArg (fun x => x.2.simd.v2) (Option.some.inj h)

private def segCt2Setup : CodeAtom := subAtom 546 (kyber_slice_bytes% decapsulateNeonAtom 0x1828 0x001c)
private def segZero4b60 : CodeAtom := subAtom 547 (kyber_slice_bytes% decapsulateNeonAtom 0x1844 0x0080)
private theorem segZero4b60_len : segZero4b60.bytes.length = 0x80 := rfl
private theorem segZero4b60_norel : segZero4b60.relocs = [] := rfl
private theorem segZero4b60_al : Nat.max segZero4b60.align 4 % 4 = 0 := rfl

private def segCt2Post : CodeAtom := subAtom 549 (kyber_slice_bytes% decapsulateNeonAtom 0x18d8 0x0068)
private theorem segCt2Post_len : segCt2Post.bytes.length = 0x68 := rfl
private theorem segCt2Post_norel : segCt2Post.relocs = [] := rfl
private theorem segCt2Post_al : Nat.max segCt2Post.align 4 % 4 = 0 := rfl

section Decomp4Spec
attribute [local irreducible] byteDecodeRaw vec128ToPoly16 decodeCoeff16 neonDecompressLane16 decompressCoeff

private theorem decomp4Poly_spec {bs : List (BitVec 8)} (hbs : bs.length = 128) :
    let outBs := polyPairPrefixBytes (decompPairAt 4 bs) 16
    outBs.length = 512 ∧
    PolyBounded16 3328 (bytesToPoly16 outBs) ∧
    PolyRepresents (bytesToPoly16 outBs) (decodeAndDecompress 4 bs) := by
  dsimp only
  have hlen : (polyPairPrefixBytes (decompPairAt 4 bs) 16).length = 512 := polyPairPrefixBytes_length _ _
  have hraw_lt : ∀ i < 256, (byteDecodeRaw 4 bs).getD i 0 < 2 ^ 4 :=
    fun i hi => byteDecodeRaw_lt_two_pow 4 (by decide) bs i hi
  have heq : bytesToPoly16 (polyPairPrefixBytes (decompPairAt 4 bs) 16) =
      (decodeAndDecompress 4 bs).map (BitVec.ofNat 16 ·) := by
    rw [bytesToPoly16_polyPairPrefixBytes]
    let fv : Fin 32 → BitVec 128 :=
      fun v => if v.val % 2 = 0 then (decompPairAt 4 bs (v.val / 2)).1 else (decompPairAt 4 bs (v.val / 2)).2
    have hsz1 : (vec128ToPoly16 fv).size = 256 := by unfold vec128ToPoly16; simp
    have hraw_sz : (byteDecodeRaw 4 bs).size = 256 := by unfold byteDecodeRaw; simp
    have hsz2 : ((decodeAndDecompress 4 bs).map (BitVec.ofNat 16 ·)).size = 256 := by
      rw [Array.size_map, decodeAndDecompress_size]
    apply Array.ext (hsz1.trans hsz2.symm)
    intro idx h1 h2
    have hidx : idx < 256 := by omega
    have hget : (vec128ToPoly16 fv)[idx]'h1 = (vec128ToPoly16 fv).getD idx 0#16 := by
      dsimp [Array.getD]; split_ifs; rfl
    have hrhs : ((decodeAndDecompress 4 bs).map (BitVec.ofNat 16 ·))[idx]'h2 =
        BitVec.ofNat 16 (decompressCoeff 4 ((byteDecodeRaw 4 bs).getD idx 0)) := by
      simp [decodeAndDecompress, Array.getD, hraw_sz, hidx]
    rw [hget, getD_vec128ToPoly16 fv idx hidx, hrhs]
    dsimp only [fv]; set c := (idx / 8) / 2
    by_cases hev : (idx / 8) % 2 = 0
    · simp only [hev, ↓reduceIte, decompPairAt, AtomSep.Pure.readSlice, lane16_pack8x16]
      have hchunk := decodeCoeff16_chunk_toNat_eq_byteDecodeRaw 4 bs c (idx % 8) (by decide)
        (by omega) (by omega) (by rw [hbs]; dsimp [c]; omega)
      rw [show 16 * c + idx % 8 = idx by dsimp [c]; omega] at hchunk
      have hlt_y : (decodeCoeff16 4 ((bs.drop (2 * 4 * c)).take (2 * 4)) (idx % 8)).toNat < 2 ^ 4 := by
        rw [hchunk]; exact hraw_lt idx hidx
      rw [(neonDecompressLane16_spec (Or.inl rfl) hlt_y).1, hchunk]
    · simp only [hev, ↓reduceIte, decompPairAt, AtomSep.Pure.readSlice, lane16_pack8x16]
      have hchunk := decodeCoeff16_chunk_toNat_eq_byteDecodeRaw 4 bs c (8 + idx % 8) (by decide)
        (by omega) (by omega) (by rw [hbs]; dsimp [c]; omega)
      rw [show 16 * c + (8 + idx % 8) = idx by dsimp [c]; omega] at hchunk
      have hlt_y : (decodeCoeff16 4 ((bs.drop (2 * 4 * c)).take (2 * 4)) (8 + idx % 8)).toNat < 2 ^ 4 := by
        rw [hchunk]; exact hraw_lt idx hidx
      rw [(neonDecompressLane16_spec (Or.inl rfl) hlt_y).1, hchunk]
  have hspec := decodeAndDecompress4_poly16_spec bs; dsimp only at hspec
  rw [heq]; exact ⟨hlen, hspec.1, hspec.2⟩

end Decomp4Spec

private theorem exists_8_bytes {bs : List (BitVec 8)} (h : bs.length = 8) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7, bs = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at h; done)
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩

private theorem cmp_0x440_lt15 {c : Nat} (hc : c < 15) :
    (BitVec.ofNat 64 (0x3c0 + 8 * c) + 8#64 != 0x440#64) = true := by
  have hall : ∀ j : Fin 15, (BitVec.ofNat 64 (0x3c0 + 8 * j.val) + 8#64 != 0x440#64) = true := by decide
  exact hall ⟨c, hc⟩

private theorem cmp_0x440_eq15 : (BitVec.ofNat 64 (0x3c0 + 8 * 15) + 8#64 != 0x440#64) = false := by decide

private theorem dup4x32_8_eq : (0x00000008000000080000000800000008#128 : BitVec 128) = dup4x32 8#32 := by decide

section Ct2Loop
attribute [local irreducible] Decaps768LoadedCtx decodeCoeff16 neonDecompressLane16 pack8x16

private theorem step_ct2_post {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {sp : BitVec 64} {chunk : List (BitVec 8)} {c : Nat}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : c < 16) (hsp : rb.sp = sp) (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hx19 : rb.x19 = ((sp + 0x4b60#64) + BitVec.ofNat 64 (32 * c)) + 16#64)
    (hx20 : rb.x20 = BitVec.ofNat 64 (0x3c0 + 8 * c))
    (hx21 : rb.x21 = sp + 0xd90#64) (hx23 : rb.x23 = 0xd01#64)
    (htaken : c < 15 → ∀ rb' : MachineRegs,
      rb'.sp = sp → rb'.x19 = ((sp + 0x4b60#64) + BitVec.ofNat 64 (32 * (c + 1))) + 16#64 →
      rb'.x20 = BitVec.ofNat 64 (0x3c0 + 8 * (c + 1)) →
      rb'.x21 = sp + 0xd90#64 → rb'.x23 = 0xd01#64 →
      rb'.x22 = rb.x22 ∧ rb'.x25 = rb.x25 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x18c4#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗ ptsToUninit (sp + 0x2ed0#64) 32 ∗
          ptsTo ((sp + 0x4b60#64) + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (pack8x16 fun i => neonDecompressLane16 4 (decodeCoeff16 4 chunk i.val)) ++
             leBytes128 (pack8x16 fun i => neonDecompressLane16 4 (decodeCoeff16 4 chunk (8 + i.val)))) ∗ R) post)
    (hdone : c = 15 → ∀ rb' : MachineRegs,
      rb'.sp = sp → rb'.x22 = rb.x22 ∧ rb'.x25 = rb.x25 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x1940#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗ ptsToUninit (sp + 0x2ed0#64) 32 ∗
          ptsTo ((sp + 0x4b60#64) + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (pack8x16 fun i => neonDecompressLane16 4 (decodeCoeff16 4 chunk i.val)) ++
             leBytes128 (pack8x16 fun i => neonDecompressLane16 4 (decodeCoeff16 4 chunk (8 + i.val)))) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x18d8#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo (sp + 0x2ed0#64) .full (deserializeChunk16Bytes 4 chunk) ∗
        ptsToUninit ((sp + 0x4b60#64) + BitVec.ofNat 64 (32 * c)) 32 ∗ R) post := by
  let plSub := shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x18d8#64)
  have hSub : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded segCt2Post plSub :=
    Entails.trans (decapsCtx_neonCode pl)
      (codeAtomLoaded_subslice_noRelocs decapsulateNeonAtom_len (start := 0x18d8) (len := 0x0068)
        rfl (by decide) (by decide) (by decide) (by decide) (by decide))
  set raw0 := pack8x16 fun i => decodeCoeff16 4 chunk i.val
  set raw1 := pack8x16 fun i => decodeCoeff16 4 chunk (8 + i.val)
  have hraw_split : ptsTo (sp + 0x2ed0#64) .full (deserializeChunk16Bytes 4 chunk) =
      (ptsTo (sp + 0x2ed0#64) .full (leBytes128 raw0) ∗ ptsTo (sp + 0x2ee0#64) .full (leBytes128 raw1)) := by
    rw [deserializeChunk16Bytes_eq_leBytes128_pair,
        ptsTo_append (by rw [AtomSep.length_leBytes128, AtomSep.length_leBytes128]; decide),
        AtomSep.length_leBytes128, BitVec.add_assoc]; rfl
  have hout_al : ((sp + 0x4b60#64) + BitVec.ofNat 64 (32 * c)).toNat % 16 = 0 := by
    have h264 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
    change ((sp.toNat + 0x4b60) % 2 ^ 64 + (32 * c) % 2 ^ 64) % 2 ^ 64 % 16 = 0
    rw [h264] at hsp_bnd ⊢; omega
  have hout_va : ((sp + 0x4b60#64) + BitVec.ofNat 64 (32 * c)).toNat + 32 ≤ 2 ^ 64 := by
    have h264 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
    change ((sp.toNat + 0x4b60) % 2 ^ 64 + (32 * c) % 2 ^ 64) % 2 ^ 64 + 32 ≤ 2 ^ 64
    rw [h264] at hsp_bnd ⊢; omega
  have hx19_next : ((sp + 0x4b60#64) + BitVec.ofNat 64 (32 * c)) + 48#64 =
      ((sp + 0x4b60#64) + BitVec.ofNat 64 (32 * (c + 1))) + 16#64 := by
    rw [show (48#64 : BitVec 64) = 32#64 + 16#64 from rfl, ← BitVec.add_assoc,
        BitVec.add_assoc (sp + 0x4b60#64) _ 32#64, ← BitVec.ofNat_add, show 32 * c + 32 = 32 * (c + 1) by omega]
  have hx20_next : BitVec.ofNat 64 (0x3c0 + 8 * c) + 8#64 = BitVec.ofNat 64 (0x3c0 + 8 * (c + 1)) := by
    rw [← BitVec.ofNat_add, show 0x3c0 + 8 * c + 8 = 0x3c0 + 8 * (c + 1) by omega]
  refine reaches_with_subCtx hSub ?_
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x18d8#64 = plSub.atomAddr segCt2Post.id from rfl]
  generalize houtPtr : (sp + 0x4b60#64) + BitVec.ofNat 64 (32 * c) = outPtr
    at hx19 hout_al hout_va hx19_next htaken hdone ⊢
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, rx19, rx20, rx21, x22, rx23, x24, x25, x26, x27, x28, x29, x30, rsp, pst, fpsr, simd⟩
  dsimp only at hsp hx19 hx20 hx21 hx23; subst hsp; subst rx19 rx20 rx21 rx23; cases simd
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segCt2Post plSub ∗ regsOwn _ ∗
      ptsTo (rsp + 0x2ed0#64) .full (leBytes128 raw0) ∗ ptsTo (rsp + 0x2ee0#64) .full (leBytes128 raw1) ∗
      ptsToUninit outPtr 32 ∗ (Decaps768LoadedCtx pl ∗ R))
    (by rw [hraw_split]; sep_cancel) ?_
  sym_kyber_seg segCt2Post segCt2Post_len segCt2Post_norel segCt2Post_al to 0x0064
  set qMul4 := Arm64.mapSimdLanes false 16 0#128 fun _ => 3329#128
  have hqMul4 : qMul4.truncate 64 = 0x0d010d010d010d01#64 := by
    dsimp only [qMul4, Arm64.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; decide
  have hdec0 : hwDecompVec 4 8#32 raw0 qMul4 =
      pack8x16 (fun i => neonDecompressLane16 4 (decodeCoeff16 4 chunk i.val)) := by
    rw [hwDecompVec_eq 4 8#32 raw0 qMul4 rfl hqMul4]; apply ext_lane16; intro i; simp [raw0]
  have hdec1 : hwDecompVec 4 8#32 raw1 qMul4 =
      pack8x16 (fun i => neonDecompressLane16 4 (decodeCoeff16 4 chunk (8 + i.val))) := by
    rw [hwDecompVec_eq 4 8#32 raw1 qMul4 rfl hqMul4]; apply ext_lane16; intro i; simp [raw1]
  unfold hwDecompVec at hdec0 hdec1
  have atomsep_simdXtn16_eq (v : BitVec 128) : AtomSep.Pure.simdXtn16 v = simdXtn4h v := by
    apply ext_lane16; intro i
    have hl16 : lane16 (AtomSep.Pure.simdXtn16 v) i = AtomSep.Pure.lane16 (AtomSep.Pure.simdXtn16 v) i.val := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [lane16, AtomSep.Pure.lane16, Nat.mul_comm 16, hk]
    rw [hl16, AtomSep.Pure.lane16_simdXtn16 v i.isLt, lane16_simdXtn4h]
    split_ifs with h4
    · congr 1; apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [AtomSep.Pure.lane32, lane32, Nat.mul_comm 32, hk]
    · rfl
  have atomsep_simdShrn16_eq (v : BitVec 128) : AtomSep.Pure.simdShrn16 v 16 = simdShrn4h16 v := by
    apply ext_lane16; intro i
    have hl16 : lane16 (AtomSep.Pure.simdShrn16 v 16) i = AtomSep.Pure.lane16 (AtomSep.Pure.simdShrn16 v 16) i.val := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [lane16, AtomSep.Pure.lane16, Nat.mul_comm 16, hk]
    rw [hl16, AtomSep.Pure.lane16_simdShrn16 v 16 i.isLt, lane16_simdShrn4h16]
    split_ifs with h4
    · congr 2; apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [AtomSep.Pure.lane32, lane32, Nat.mul_comm 32, hk]
    · rfl
  have hm2ed0 : (ptsTo (rsp + 0x2ed0#64) .full (leBytes128 raw0) ∗ ptsTo (rsp + 0x2ee0#64) .full (leBytes128 raw1)) =
      ptsTo (rsp + 0x2ed0#64) .full (leBytes128 raw0 ++ leBytes128 raw1) := by
    rw [ptsTo_append (by rw [AtomSep.length_leBytes128, AtomSep.length_leBytes128]; decide),
        AtomSep.length_leBytes128, BitVec.add_assoc]; rfl
  sym_branch hbr
  · have hc15 : c < 15 := by
      by_contra hge; have h15 : c = 15 := by omega
      subst h15; exact Bool.false_ne_true (cmp_0x440_eq15.symm.trans hbr)
    rw [show plSub.atomAddr segCt2Post.id - 20#64 = pl.atomAddr decapsulateNeonAtom.id + 0x18c4#64 by
      dsimp [plSub, shiftPl]; rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    conv in ptsTo outPtr .full _ =>
      simp only [Ntt1024SerBase.atomsep_trn1_8h_eq, Ntt1024SerBase.atomsep_ushr4s_eq _ 4 (by decide),
        atomsep_umlal4s_eq, dup4x32_8_eq, atomsep_simdXtn16_eq, atomsep_simdShrn16_eq]
      rw [hdec0, hdec1]
    refine reaches_forget_ptsTo (addr := rsp + 0x2ed0#64) (bs := leBytes128 raw0 ++ leBytes128 raw1)
      (by sep_rw [hm2ed0]; sep_frame; exact Entails.rfl) ?_
    rw [show (leBytes128 raw0 ++ leBytes128 raw1).length = 32 by
      rw [List.length_append, AtomSep.length_leBytes128, AtomSep.length_leBytes128]]
    let_goal_rb rbNext
    exact reaches_frame
      (htaken hc15 rbNext rfl hx19_next hx20_next rfl rfl ⟨rfl, rfl, rfl, rfl⟩)
      (by sep_cancel)
  · have hc15 : c = 15 := by
      by_contra hne; exact Bool.false_ne_true (hbr.symm.trans (cmp_0x440_lt15 (by omega)))
    rw [show plSub.atomAddr segCt2Post.id + 0x0068#64 = pl.atomAddr decapsulateNeonAtom.id + 0x1940#64 by
      dsimp [plSub, shiftPl]; rw [BitVec.add_assoc]; rfl]
    conv in ptsTo outPtr .full _ =>
      simp only [Ntt1024SerBase.atomsep_trn1_8h_eq, Ntt1024SerBase.atomsep_ushr4s_eq _ 4 (by decide),
        atomsep_umlal4s_eq, dup4x32_8_eq, atomsep_simdXtn16_eq, atomsep_simdShrn16_eq]
      rw [hdec0, hdec1]
    refine reaches_forget_ptsTo (addr := rsp + 0x2ed0#64) (bs := leBytes128 raw0 ++ leBytes128 raw1)
      (by sep_rw [hm2ed0]; sep_frame; exact Entails.rfl) ?_
    rw [show (leBytes128 raw0 ++ leBytes128 raw1).length = 32 by
      rw [List.length_append, AtomSep.length_leBytes128, AtomSep.length_leBytes128]]
    let_goal_rb rbNext
    exact reaches_frame (hdone hc15 rbNext rfl ⟨rfl, rfl, rfl, rfl⟩) (by sep_cancel)

private theorem step_ct2_iter_from (m : Nat) :
    ∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (_ : Decaps768Placement pl)
      {rb : MachineRegs} {sp : BitVec 64} {subCap : Nat} {ct2Bs : List (BitVec 8)}
      {R : SepProp} {post : BitVec 64 → SepProp},
      m < 16 → 16 ≤ subCap → ct2Bs.length = 128 →
      rb.sp = sp → sp.toNat % 16 = 0 → sp.toNat + 0x6560 ≤ 2 ^ 64 →
      rb.x19 = ((sp + 0x4b60#64) + BitVec.ofNat 64 (32 * (15 - m))) + 16#64 →
      rb.x20 = BitVec.ofNat 64 (0x3c0 + 8 * (15 - m)) →
      rb.x21 = sp + 0xd90#64 → rb.x23 = 0xd01#64 →
      (∀ rbOut : MachineRegs,
        rbOut.sp = sp → rbOut.x22 = rb.x22 → rbOut.x25 = rb.x25 →
        rbOut.x28 = rb.x28 → rbOut.x29 = rb.x29 →
        Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x1940#64)
          (Decaps768LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow sp subCap ∗
            ptsTo (sp + 0x1150#64) .full ct2Bs ∗ ptsToUninit (sp + 0x2ed0#64) 32 ∗
            ptsTo (sp + 0x4b60#64) .full (polyPairPrefixBytes (decompPairAt 4 ct2Bs) 16) ∗ R) post) →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x18c4#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp subCap ∗
          ptsTo (sp + 0x1150#64) .full ct2Bs ∗ ptsToUninit (sp + 0x2ed0#64) 32 ∗
          ptsTo (sp + 0x4b60#64) .full (polyPairPrefixBytes (decompPairAt 4 ct2Bs) (15 - m)) ∗
          uninitSlots (sp + 0x4b60#64) (32 * (15 - m)) 32 (16 - (15 - m)) ∗ R) post := by
  induction m with
  | zero =>
    intro onExit pl hpl rb sp subCap ct2Bs R post _ hsubCap hct2 hsp hsp_align hsp_bnd hx19 hx20 hx21 hx23 hcont
    -- Single iter at c = 15
    let plP := shiftPlSub pl (subRelId 548) decapsulateNeonAtom.id 0x18c4
    have hSubP : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded segCt2Pre plP := subslice_rel_ok 548 0x18c4 0x0014 rfl rfl
    have hfocus := ptsTo_focus_slice (srcPtr := sp + 0x1150#64) (dq := .full) 8 128 hct2 15 (by decide)
    set chunk := AtomSep.Pure.readSlice ct2Bs (8 * 15) 8
    have hclen : chunk.length = 8 := by
      dsimp [chunk, AtomSep.Pure.readSlice]; rw [List.length_take, List.length_drop, hct2]; decide
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hcb⟩ := exists_8_bytes hclen
    have hun := uninitSlots_step32 (sp + 0x4b60#64) 15 (by decide)
    refine reaches_with_subCtx hSubP ?_
    rw [show pl.atomAddr decapsulateNeonAtom.id + 0x18c4#64 = plP.atomAddr segCt2Pre.id by
      simp [plP, segCt2Pre, subAtomRel, shiftPlSub]]
    rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
      x16, x17, x18, rx19, rx20, rx21, x22, rx23, x24, x25, x26, x27, x28, x29, x30, rsp, pst, fpsr, sr⟩
    dsimp only at hsp hx19 hx20 hx21 hx23 hcont; subst hsp; subst rx19 rx20 rx21 rx23
    sym_chunk_steps (chunk := 8, maxChunks := 2, latch := false) to 0x0010
    refine reaches_of_cur_regs ?_; intro rbCP
    have hx0_eq : rbCP.x0 = (rsp + 0x1150#64) + BitVec.ofNat 64 (8 * 15) := by
      dsimp only [rbCP]; rw [BitVec.add_assoc rsp]; rfl
    have hx8_eq : rbCP.x8 = rsp + 0x2ed0#64 := rfl
    refine Reaches.mono_pre
      (P' := (CodeAtomLoaded segCt2Pre plP ∗ Decaps768LoadedCtx pl) ∗ regsOwn rbCP ∗
        StackBelow rbCP.sp subCap ∗ (deserialize4Spec .full b0 b1 b2 b3 b4 b5 b6 b7).pre rbCP ∗
        (ptsTo (rsp + 0x1150#64) .full (ct2Bs.take (8 * 15)) ∗
          ptsTo ((rsp + 0x1150#64) + BitVec.ofNat 64 (8 * 16)) .full (ct2Bs.drop (8 * 16)) ∗
          ptsTo (rsp + 0x4b60#64) .full (polyPairPrefixBytes (decompPairAt 4 ct2Bs) 15) ∗
          ptsToUninit ((rsp + 0x4b60#64) + BitVec.ofNat 64 (32 * 15)) 32 ∗ R))
      (by
        dsimp only [deserialize4Spec]
        rw [show rbCP.sp = rsp from rfl, hx0_eq, hx8_eq,
            eq_true (show (8 : Nat) ≤ rbCP.x1.toNat by dsimp [rbCP]; decide),
            AtomSep.pure_true, AtomSep.emp_sepConj, hfocus, hun, ← hcb,
            show uninitSlots (rsp + 0x4b60#64) (32 * 16) 32 0 = emp from rfl]
        sep_cancel) ?_
    refine step_atom_call26_frameX30 (atom := segCt2Pre) (pl := plP) (off := 0x0010)
      (r := { offset := 0x0010, kind := .call26, target := .sym deserialize4Sym false, addend := 0 })
      (cap := subCap) (deserialize4Spec_frameX30 .full b0 b1 b2 b3 b4 b5 b6 b7)
      (AtomSep.sepConj_elim_left _ _) (by decide) (by decide) (by decide) rfl (by decide) (by decide)
      hsp_align hsubCap
      (by
        have hv : plP.veneerAt segCt2Pre.id 0x0010 = none := hpl.veneer_neon 0x18d4
        rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hv]
        exact AbiCallOk.mono_ctx (AtomSep.sepConj_elim_right (CodeAtomLoaded segCt2Pre plP) (Decaps768LoadedCtx pl))
          (decapsCtx_deserialize4_ok hpl .full b0 b1 b2 b3 b4 b5 b6 b7))
      fun rbD hcsD => ?_
    dsimp only [deserialize4Spec]
    have hEndP : (plP.atomAddr segCt2Pre.id + 0x0010#64) + 4#64 = pl.atomAddr decapsulateNeonAtom.id + 0x18d8#64 := by
      simp only [plP, segCt2Pre, subAtomRel, shiftPlSub, beq_self_eq_true, ↓reduceIte]
      rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    rw [hx0_eq, hx8_eq, deserialize4Out_eq_chunk, ← hcb, hEndP]
    refine Reaches.mono_pre
      (P' := Decaps768LoadedCtx pl ∗ regsOwn rbD ∗ ptsTo (rsp + 0x2ed0#64) .full (deserializeChunk16Bytes 4 chunk) ∗
        ptsToUninit ((rsp + 0x4b60#64) + BitVec.ofNat 64 (32 * 15)) 32 ∗
        (StackBelow rsp subCap ∗ ptsTo (rsp + 0x1150#64) .full ct2Bs ∗
          ptsTo (rsp + 0x4b60#64) .full (polyPairPrefixBytes (decompPairAt 4 ct2Bs) 15) ∗ R))
      (by rw [hfocus]; sep_cancel) ?_
    refine step_ct2_post (c := 15) (by decide) hcsD.sp_eq hsp_align hsp_bnd hcsD.x19_eq hcsD.x20_eq hcsD.x21_eq hcsD.x23_eq
      (fun h => absurd h (by decide)) (fun _ rbOut hOutSp hOutSave => ?_)
    have hsnoc := ptsTo_polyPairPrefixBytes_snoc32 (rsp + 0x4b60#64) (decompPairAt 4 ct2Bs) 15 (by decide)
    dsimp only [decompPairAt] at hsnoc
    exact Reaches.mono_pre (by sep_rw [hsnoc]; sep_cancel)
      (hcont rbOut hOutSp (hOutSave.1.trans hcsD.x22_eq) (hOutSave.2.1.trans hcsD.x25_eq)
        (hOutSave.2.2.1.trans hcsD.x28_eq) (hOutSave.2.2.2.trans hcsD.x29_eq))
  | succ m' ih =>
    intro onExit pl hpl rb sp subCap ct2Bs R post hm hsubCap hct2 hsp hsp_align hsp_bnd hx19 hx20 hx21 hx23 hcont
    set c := 15 - (m' + 1)
    have hc : c < 15 := by omega
    let plP := shiftPlSub pl (subRelId 548) decapsulateNeonAtom.id 0x18c4
    have hSubP : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded segCt2Pre plP := subslice_rel_ok 548 0x18c4 0x0014 rfl rfl
    have hfocus := ptsTo_focus_slice (srcPtr := sp + 0x1150#64) (dq := .full) 8 128 hct2 c (by omega)
    set chunk := AtomSep.Pure.readSlice ct2Bs (8 * c) 8
    have hclen : chunk.length = 8 := by
      dsimp [chunk, AtomSep.Pure.readSlice]; rw [List.length_take, List.length_drop, hct2]; omega
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hcb⟩ := exists_8_bytes hclen
    have hun := uninitSlots_step32 (sp + 0x4b60#64) c (by omega)
    refine reaches_with_subCtx hSubP ?_
    rw [show pl.atomAddr decapsulateNeonAtom.id + 0x18c4#64 = plP.atomAddr segCt2Pre.id by
      simp [plP, segCt2Pre, subAtomRel, shiftPlSub]]
    rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
      x16, x17, x18, rx19, rx20, rx21, x22, rx23, x24, x25, x26, x27, x28, x29, x30, rsp, pst, fpsr, sr⟩
    dsimp only at hsp hx19 hx20 hx21 hx23 hcont; subst hsp; subst rx19 rx20 rx21 rx23
    sym_chunk_steps (chunk := 8, maxChunks := 2, latch := false) to 0x0010
    refine reaches_of_cur_regs ?_; intro rbCP
    have hx0_eq : rbCP.x0 = (rsp + 0x1150#64) + BitVec.ofNat 64 (8 * c) := by
      dsimp only [rbCP]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 0xd90 + (0x3c0 + 8 * c) = 0x1150 + 8 * c by omega,
          BitVec.ofNat_add, ← BitVec.add_assoc]
    have hx8_eq : rbCP.x8 = rsp + 0x2ed0#64 := rfl
    refine Reaches.mono_pre
      (P' := (CodeAtomLoaded segCt2Pre plP ∗ Decaps768LoadedCtx pl) ∗ regsOwn rbCP ∗
        StackBelow rbCP.sp subCap ∗ (deserialize4Spec .full b0 b1 b2 b3 b4 b5 b6 b7).pre rbCP ∗
        (ptsTo (rsp + 0x1150#64) .full (ct2Bs.take (8 * c)) ∗
          ptsTo ((rsp + 0x1150#64) + BitVec.ofNat 64 (8 * (c + 1))) .full (ct2Bs.drop (8 * (c + 1))) ∗
          ptsTo (rsp + 0x4b60#64) .full (polyPairPrefixBytes (decompPairAt 4 ct2Bs) c) ∗
          ptsToUninit ((rsp + 0x4b60#64) + BitVec.ofNat 64 (32 * c)) 32 ∗
          uninitSlots (rsp + 0x4b60#64) (32 * (c + 1)) 32 (16 - (c + 1)) ∗ R))
      (by
        dsimp only [deserialize4Spec]
        rw [show rbCP.sp = rsp from rfl, hx0_eq, hx8_eq,
            eq_true (show (8 : Nat) ≤ rbCP.x1.toNat by dsimp [rbCP]; decide),
            AtomSep.pure_true, AtomSep.emp_sepConj, hfocus, hun, ← hcb]
        sep_cancel) ?_
    refine step_atom_call26_frameX30 (atom := segCt2Pre) (pl := plP) (off := 0x0010)
      (r := { offset := 0x0010, kind := .call26, target := .sym deserialize4Sym false, addend := 0 })
      (cap := subCap) (deserialize4Spec_frameX30 .full b0 b1 b2 b3 b4 b5 b6 b7)
      (AtomSep.sepConj_elim_left _ _) (by decide) (by decide) (by decide) rfl (by decide) (by decide)
      hsp_align hsubCap
      (by
        have hv : plP.veneerAt segCt2Pre.id 0x0010 = none := hpl.veneer_neon 0x18d4
        rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hv]
        exact AbiCallOk.mono_ctx (AtomSep.sepConj_elim_right (CodeAtomLoaded segCt2Pre plP) (Decaps768LoadedCtx pl))
          (decapsCtx_deserialize4_ok hpl .full b0 b1 b2 b3 b4 b5 b6 b7))
      fun rbD hcsD => ?_
    dsimp only [deserialize4Spec]
    have hEndP : (plP.atomAddr segCt2Pre.id + 0x0010#64) + 4#64 = pl.atomAddr decapsulateNeonAtom.id + 0x18d8#64 := by
      simp only [plP, segCt2Pre, subAtomRel, shiftPlSub, beq_self_eq_true, ↓reduceIte]
      rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    rw [hx0_eq, hx8_eq, deserialize4Out_eq_chunk, ← hcb, hEndP]
    refine Reaches.mono_pre
      (P' := Decaps768LoadedCtx pl ∗ regsOwn rbD ∗ ptsTo (rsp + 0x2ed0#64) .full (deserializeChunk16Bytes 4 chunk) ∗
        ptsToUninit ((rsp + 0x4b60#64) + BitVec.ofNat 64 (32 * c)) 32 ∗
        (StackBelow rsp subCap ∗ ptsTo (rsp + 0x1150#64) .full ct2Bs ∗
          ptsTo (rsp + 0x4b60#64) .full (polyPairPrefixBytes (decompPairAt 4 ct2Bs) c) ∗
          uninitSlots (rsp + 0x4b60#64) (32 * (c + 1)) 32 (16 - (c + 1)) ∗ R))
      (by rw [hfocus]; sep_cancel) ?_
    refine step_ct2_post (c := c) (by omega) hcsD.sp_eq hsp_align hsp_bnd hcsD.x19_eq hcsD.x20_eq hcsD.x21_eq hcsD.x23_eq
      (fun _ rbNext hNSp hN19 hN20 hN21 hN23 hNSave => ?_) (fun heq => by omega)
    have hsnoc := ptsTo_polyPairPrefixBytes_snoc32 (rsp + 0x4b60#64) (decompPairAt 4 ct2Bs) c (by omega)
    dsimp only [decompPairAt] at hsnoc
    have hc_step : c + 1 = 15 - m' := by omega
    rw [hc_step] at hN19 hN20 hsnoc ⊢
    refine Reaches.mono_pre (by sep_rw [hsnoc]; sep_cancel) <|
      ih hpl (by omega) hsubCap hct2 hNSp hsp_align hsp_bnd hN19 hN20 hN21 hN23
        fun rbOut hOSp hO22 hO25 hO28 hO29 => hcont rbOut hOSp
          (hO22.trans (hNSave.1.trans hcsD.x22_eq)) (hO25.trans (hNSave.2.1.trans hcsD.x25_eq))
          (hO28.trans (hNSave.2.2.1.trans hcsD.x28_eq)) (hO29.trans (hNSave.2.2.2.trans hcsD.x29_eq))

end Ct2Loop

theorem step_decode_ct2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) {rb : MachineRegs} {sp : BitVec 64} {subCap : Nat}
    {ct2Bs : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsubCap : 16 ≤ subCap) (hct2 : ct2Bs.length = 128)
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6560 ≤ 2 ^ 64) (hsp : rb.sp = sp)
    (hNext : ∀ (vPoly : Poly16) (rbOut : MachineRegs),
      PolyBounded16 3328 vPoly → PolyRepresents vPoly (decodeAndDecompress 4 ct2Bs) →
      rbOut.sp = sp → rbOut.x22 = rb.x22 → rbOut.x25 = rb.x25 →
      rbOut.x28 = rb.x28 → rbOut.x29 = rb.x29 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x1940#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow sp subCap ∗
          ptsTo (sp + 0x1150#64) .full ct2Bs ∗ ptsToUninit (sp + 0x2ed0#64) 32 ∗
          ptsTo (sp + 0x4b60#64) .full (poly16ToBytes vPoly) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x1828#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp subCap ∗
        ptsTo (sp + 0x1150#64) .full ct2Bs ∗ ptsToUninit (sp + 0x2ed0#64) 32 ∗
        ptsToUninit (sp + 0x4b60#64) 512 ∗ R) post := by
  let plS := shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x1828#64)
  have hSubS : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded segCt2Setup plS :=
    Entails.trans (decapsCtx_neonCode pl)
      (codeAtomLoaded_subslice_noRelocs decapsulateNeonAtom_len (start := 0x1828) (len := 0x001c)
        rfl (by decide) (by decide) (by decide) (by decide) (by decide))
  refine reaches_with_subCtx hSubS ?_
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x1828#64 = plS.atomAddr segCt2Setup.id from rfl]
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pst, fpsr, sr⟩
  dsimp only at hsp hNext; subst hsp
  ntt768_chunk_steps (chunk := 8, maxChunks := 2, latch := false) to 0x001c
  rw [show plS.atomAddr segCt2Setup.id + 0x001c#64 = pl.atomAddr decapsulateNeonAtom.id + 0x1844#64 by
    dsimp [plS, shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine reaches_of_cur_regs ?_; intro rbZ
  let plZ := shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x1844#64)
  have hSubZ : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded segZero4b60 plZ :=
    Entails.trans (decapsCtx_neonCode pl)
      (codeAtomLoaded_subslice_noRelocs decapsulateNeonAtom_len (start := 0x1844) (len := 0x0080)
        rfl (by decide) (by decide) (by decide) (by decide) (by decide))
  refine Reaches.mono_pre (P' := Decaps768LoadedCtx pl ∗ regsOwn rbZ ∗ ptsToUninit (rsp + 0x4b60#64) 512 ∗
      (StackBelow rsp subCap ∗ ptsTo (rsp + 0x1150#64) .full ct2Bs ∗ ptsToUninit (rsp + 0x2ed0#64) 32 ∗ R))
    (by sep_cancel) ?_
  refine reaches_with_subCtx hSubZ ?_
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x1844#64 = plZ.atomAddr segZero4b60.id from rfl,
      ptsToUninit_eq_uninitSlots rsp 0x4b60 16 32 (by decide)]
  dsimp only [uninitSlots]; simp only [Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_kyber_seg segZero4b60 segZero4b60_len segZero4b60_norel segZero4b60_al to 0x0080
  rw [show plZ.atomAddr segZero4b60.id + 0x0080#64 = pl.atomAddr decapsulateNeonAtom.id + 0x18c4#64 by
    dsimp [plZ, shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre
    (P' := slots16 rsp 0x4b60 (List.replicate 32 0#128) ∗
      (Decaps768LoadedCtx pl ∗ regsOwn rbZ ∗ StackBelow rsp subCap ∗
        ptsTo (rsp + 0x1150#64) .full ct2Bs ∗ ptsToUninit (rsp + 0x2ed0#64) 32 ∗ R))
    (by dsimp only [List.replicate, slots16]; simp only [Nat.reduceAdd, AtomSep.sepConj_emp]; sep_cancel) ?_
  refine reaches_restore_slots16 0x4b60 (List.replicate 32 0#128) (by decide) ?_
  sep_rw [ptsToUninit512_init_pairs (rsp + 0x4b60#64) (decompPairAt 4 ct2Bs)]
  refine reaches_frame
    (step_ct2_iter_from 15 hpl (rb := rbZ) (sp := rsp) (by decide) hsubCap hct2 rfl hsp_align hsp_bnd
      (by
        change ((rsp + 0x4000#64) + 0xb60#64) + 16#64 = ((rsp + 0x4b60#64) + 0#64) + 16#64
        rw [BitVec.add_zero, show (rsp + 0x4000#64) + 0xb60#64 = rsp + 0x4b60#64 by rw [BitVec.add_assoc]; rfl])
      rfl rfl rfl fun rbOut hOSp hO22 hO25 hO28 hO29 => ?_)
    (by sep_frame; exact Entails.rfl)
  obtain ⟨hv_len, hvB, hvR⟩ := decomp4Poly_spec hct2
  rw [← poly16ToBytes_bytesToPoly16 hv_len]
  exact Reaches.mono_pre (by sep_cancel) (hNext _ rbOut hvB hvR hOSp hO22 hO25 hO28 hO29)


end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeCt2
