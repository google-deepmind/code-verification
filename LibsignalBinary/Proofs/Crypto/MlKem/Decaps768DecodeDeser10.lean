/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Decode1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# NEON `deserialize_10 + decompress_10` Loop (`Decaps768DecodeDeser10`)

Proves the 16-iteration AdvSIMD `deserialize_10 + decompress_10` inner loop (`[0x05b0 .. 0x06bc]`,
`67` instructions = `268` B) of `mlkem768::incremental::decapsulate_compressed_key`
(`LibsignalBinary`).

Here `step_deser10_loop` requires only `.truncate 64` of `v9, v10, v11, v12, v21` (matching
the AAPCS64 callee-saved `d8..d15` low halves preserved across `+0x06d8: bl memcpy`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeDeser10

open Arm64 (PState leBytes128 word32OfBytesLE word64OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac Entails MachineRegs Reaches SepProp emp ptsTo regsOwn subPState)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open LibsignalBinary.Generated.Crypto
  (cst8_off18Atom cst8_off20Atom cst8_off28Atom cst8_off30Atom
   rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec
  (Poly16 byteDecodeRaw decompressCoeff decodeAndDecompress)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
  (lane8 lane16 lane32 lane64 pack8x16 ext_lane16 PolyVec128 lane16_polyVec128 lane16_pack8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
  (simdUshlElem16 simdTrn1_8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress
  (neonDecompressLane16 neonDecompressLane16_spec)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Decode1
  (byteDecodeRaw_lt_two_pow)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
  (simdXtn4h simdShrn4h16 ext_lane64)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
  (subAtom shiftPl codeAtomLoaded_subslice_noRelocs
   dup4x32 simdIns16 simdIns64 simdUshll8h0 simdUmlal4s simdUshl4h simdUshr4s)
open LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase
  (decodeCoeff16 getLsbD_decodeCoeff16 decodeCoeff16_chunk_toNat_eq_byteDecodeRaw)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs
  (decapsulateNeonAtom decapsulateNeonAtom_len vec16PairsFrom sliceSlots sliceSlots_eq_ptsTo)

/-! ## 1. Sub-Atom Slice & Low-Half Constant Invariant -/

/-- `268`-byte (`67`-instruction) relocation-free slice `[0x05b0 .. 0x06bc]`. -/
@[expose] def deser10Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x05b0 0x010c

@[expose] def deser10SubAtom : CodeAtom := subAtom 512 deser10Bytes

/-- Callee-saved `d9..d12` + `v20, d21` constant masks/shifts read by `[0x05b0 .. 0x06bc]`
    (written with closed `BitVec 64` literals so kernel `isDefEq` never unfolds `word64OfBytesLE`). -/
@[expose] def Deser10SimdInv (rb : MachineRegs) : Prop :=
  rb.simd.v9.truncate 64 = 0x000003f003c00300#64 ∧
  rb.simd.v10.truncate 64 = 0x000203f003c00300#64 ∧
  rb.simd.v11.truncate 64 = 0xfffafffcfffe0000#64 ∧
  rb.simd.v12.truncate 64 = 0x0d010d010d010d01#64 ∧
  rb.simd.v20 = 0x000003ff000003ff000003ff000003ff#128 ∧
  rb.simd.v21.truncate 64 = 0x0000000400060008#64

theorem cst8_off_words :
    word64OfBytesLE cst8_off18Atom.bytes 0 = 0x0000000400060008#64 ∧
    word64OfBytesLE cst8_off20Atom.bytes 0 = 0x000003f003c00300#64 ∧
    word64OfBytesLE cst8_off28Atom.bytes 0 = 0x000203f003c00300#64 ∧
    word64OfBytesLE cst8_off30Atom.bytes 0 = 0xfffafffcfffe0000#64 := by
  decide

@[expose] def deser10OutVecs (bs : List (BitVec 8)) (vIdx : Fin 32) : BitVec 128 :=
  let c := vIdx.val / 2
  let half := vIdx.val % 2
  let chunk := AtomSep.Pure.readSlice bs (20 * c) 20
  pack8x16 fun i => neonDecompressLane16 10 (decodeCoeff16 10 chunk (8 * half + i.val))

/-! ## 2. Pure 16-Lane `deserialize_10 + decompress_10` Algebra -/

private theorem lane32_lo16_eq_lane16_even (v : BitVec 128) (k : Fin 4) :
    (lane32 v k).truncate 16 = lane16 v ⟨2 * k.val, by omega⟩ := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  simp only [lane32, lane16, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', hr, show r < 32 by omega, decide_true, Bool.true_and]
  congr 1; omega

private theorem lane16_low4_of_trunc64 (v : BitVec 128) (c : BitVec 64)
    (h : v.truncate 64 = c) (i : Fin 8) (hi : i.val < 4) :
    lane16 v i = lane16 (c.zeroExtend 128) i := by
  subst h
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [lane16, BitVec.truncate_eq_setWidth,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hk,
    show 16 * i.val + k < 128 by omega, show 16 * i.val + k < 64 by omega,
    decide_true, Bool.true_and]

private theorem lane16_and8b_trunc64 (a b : BitVec 128) (c : BitVec 64)
    (hb : b.truncate 64 = c) (i : Fin 8) (hi : i.val < 4) :
    lane16 (((a &&& b).truncate 64).zeroExtend 128) i =
      lane16 a i &&& lane16 (c.zeroExtend 128) i := by
  subst hb
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [lane16, BitVec.truncate_eq_setWidth,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hk,
    show 16 * i.val + k < 128 by omega, show 16 * i.val + k < 64 by omega,
    decide_true, Bool.true_and]

private theorem lane16_simdIns64_1_lo (a b : BitVec 128) (i : Fin 8) :
    lane16 (simdIns64 a 1 (lane64 b 0)) i =
      if h : i.val < 4 then lane16 a i else lane16 b ⟨i.val - 4, by omega⟩ := by
  have hins : simdIns64 a 1 (lane64 b 0) = BitVec.extractLsb' 0 64 b ++ BitVec.extractLsb' 0 64 a := by
    simp [simdIns64, lane64, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64]
  rw [hins]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases hi : i.val < 4
  · simp only [hi, dite_true, lane16, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      hk, show 16 * i.val + k < 64 by omega, decide_true, Bool.true_and, Nat.zero_add]; rfl
  · simp only [hi, dite_false, lane16, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      hk, show ¬(16 * i.val + k < 64) by omega, show 16 * i.val + k - 64 < 64 by omega,
      decide_true, decide_false, Bool.true_and, Nat.zero_add]
    change b.getLsbD (16 * i.val + k - 64) = b.getLsbD (16 * (i.val - 4) + k)
    congr 1; omega

private theorem lane16_ushll_word32 (x0 x1 x2 x3 : BitVec 8) :
    let v := simdUshll8h0 ((word32OfBytesLE [x0, x1, x2, x3] 0).zeroExtend 128)
    lane16 v 0 = x0.zeroExtend 16 ∧
    lane16 v 1 = x1.zeroExtend 16 ∧
    lane16 v 2 = x2.zeroExtend 16 ∧
    lane16 v 3 = x3.zeroExtend 16 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [Ntt768SimdBase.lane16_simdUshll8h0]
    congr 1
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [lane8]
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
      word32OfBytesLE, List.getD]
    repeat rw [BitVec.getLsbD_append]
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k8 <;> first | omega | simp

private theorem deser10_lane0 (x0 x1 x2 x3 x4 : BitVec 8) :
    ((x1.zeroExtend 16 <<< 8) &&& 0x0300#16) ||| x0.zeroExtend 16 =
      decodeCoeff16 10 [x0, x1, x2, x3, x4] 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  rw [getLsbD_decodeCoeff16 10 [x0, x1, x2, x3, x4] 0 r (by decide) (by simp)]
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r16 <;>
    first | omega | simp

private theorem deser10_lane1 (x0 x1 x2 x3 x4 : BitVec 8) :
    ((x2.zeroExtend 16 <<< 6) &&& 0x03c0#16) ||| (x1.zeroExtend 16 >>> 2) =
      decodeCoeff16 10 [x0, x1, x2, x3, x4] 1 := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  rw [getLsbD_decodeCoeff16 10 [x0, x1, x2, x3, x4] 1 r (by decide) (by simp)]
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r16 <;>
    first | omega | simp

private theorem deser10_lane2 (x0 x1 x2 x3 x4 : BitVec 8) :
    ((x3.zeroExtend 16 <<< 4) &&& 0x03f0#16) ||| (x2.zeroExtend 16 >>> 4) =
      decodeCoeff16 10 [x0, x1, x2, x3, x4] 2 := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  rw [getLsbD_decodeCoeff16 10 [x0, x1, x2, x3, x4] 2 r (by decide) (by simp)]
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r16 <;>
    first | omega | simp

private theorem deser10_lane3 (x0 x1 x2 x3 x4 : BitVec 8) :
    (x4.zeroExtend 16 <<< 2) ||| (x3.zeroExtend 16 >>> 6) =
      decodeCoeff16 10 [x0, x1, x2, x3, x4] 3 := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  rw [getLsbD_decodeCoeff16 10 [x0, x1, x2, x3, x4] 3 r (by decide) (by simp)]
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r16 <;>
    first | omega | simp

private theorem hwDeser10Group4_lanes (x0 x1 x2 x3 x4 : BitVec 8)
    (v9 v10 v11 v21 : BitVec 128)
    (hv9 : v9.truncate 64 = 0x000003f003c00300#64)
    (hv10 : v10.truncate 64 = 0x000203f003c00300#64)
    (hv11 : v11.truncate 64 = 0xfffafffcfffe0000#64)
    (hv21 : v21.truncate 64 = 0x0000000400060008#64)
    (i : Fin 8) (hi : i.val < 4) :
    let vLow := simdUshll8h0 ((word32OfBytesLE [x0, x1, x2, x3] 0).zeroExtend 128)
    let vHigh := simdUshll8h0 ((word32OfBytesLE [x1, x2, x3, x4] 0).zeroExtend 128)
    let shHigh := simdUshl4h vHigh v21
    let masked := ((shHigh &&& v9).truncate 64).zeroExtend 128
    let shTop := simdUshl4h shHigh v10
    let hiPart := simdIns16 masked 3 (lane16 shTop 3)
    let loPart := simdUshl4h vLow v11
    (lane16 hiPart i ||| lane16 loPart i) = decodeCoeff16 10 [x0, x1, x2, x3, x4] i.val := by
  have hLow := lane16_ushll_word32 x0 x1 x2 x3
  have hHigh := lane16_ushll_word32 x1 x2 x3 x4
  rcases i with ⟨_ | _ | _ | _ | n, hn⟩
  · have hi_eq : (⟨0, hn⟩ : Fin 8) = 0 := rfl
    rw [hi_eq]; dsimp only
    simp only [Ntt768SimdBase.lane16_simdIns16, Ntt768SimdBase.lane16_simdUshl4h,
      show (0 : Fin 8).val ≠ 3 by decide, ite_false, show (0 : Fin 8).val < 4 by decide, ite_true]
    rw [lane16_and8b_trunc64 _ v9 _ hv9 0 (by decide)]
    simp only [Ntt768SimdBase.lane16_simdUshl4h, show (0 : Fin 8).val < 4 by decide, ite_true]
    rw [lane16_low4_of_trunc64 v21 _ hv21 0 (by decide),
        lane16_low4_of_trunc64 v11 _ hv11 0 (by decide), hHigh.1, hLow.1]
    have hc21 : lane16 ((0x0000000400060008#64).zeroExtend 128) 0 = 8#16 := by decide
    have hc9 : lane16 ((0x000003f003c00300#64).zeroExtend 128) 0 = 0x0300#16 := by decide
    have hc11 : lane16 ((0xfffafffcfffe0000#64).zeroExtend 128) 0 = 0#16 := by decide
    rw [hc21, hc9, hc11]
    have hs1 : simdUshlElem16 (x1.zeroExtend 16) 8#16 = x1.zeroExtend 16 <<< 8 := rfl
    have hs2 : simdUshlElem16 (x0.zeroExtend 16) 0#16 = x0.zeroExtend 16 := by simp [simdUshlElem16]
    rw [hs1, hs2]
    exact deser10_lane0 x0 x1 x2 x3 x4
  · have hi_eq : (⟨1, hn⟩ : Fin 8) = 1 := rfl
    rw [hi_eq]; dsimp only
    simp only [Ntt768SimdBase.lane16_simdIns16, Ntt768SimdBase.lane16_simdUshl4h,
      show (1 : Fin 8).val ≠ 3 by decide, ite_false, show (1 : Fin 8).val < 4 by decide, ite_true]
    rw [lane16_and8b_trunc64 _ v9 _ hv9 1 (by decide)]
    simp only [Ntt768SimdBase.lane16_simdUshl4h, show (1 : Fin 8).val < 4 by decide, ite_true]
    rw [lane16_low4_of_trunc64 v21 _ hv21 1 (by decide),
        lane16_low4_of_trunc64 v11 _ hv11 1 (by decide), hHigh.2.1, hLow.2.1]
    have hc21 : lane16 ((0x0000000400060008#64).zeroExtend 128) 1 = 6#16 := by decide
    have hc9 : lane16 ((0x000003f003c00300#64).zeroExtend 128) 1 = 0x03c0#16 := by decide
    have hc11 : lane16 ((0xfffafffcfffe0000#64).zeroExtend 128) 1 = 0xfffe#16 := by decide
    rw [hc21, hc9, hc11]
    exact deser10_lane1 x0 x1 x2 x3 x4
  · have hi_eq : (⟨2, hn⟩ : Fin 8) = 2 := rfl
    rw [hi_eq]; dsimp only
    simp only [Ntt768SimdBase.lane16_simdIns16, Ntt768SimdBase.lane16_simdUshl4h,
      show (2 : Fin 8).val ≠ 3 by decide, ite_false, show (2 : Fin 8).val < 4 by decide, ite_true]
    rw [lane16_and8b_trunc64 _ v9 _ hv9 2 (by decide)]
    simp only [Ntt768SimdBase.lane16_simdUshl4h, show (2 : Fin 8).val < 4 by decide, ite_true]
    rw [lane16_low4_of_trunc64 v21 _ hv21 2 (by decide),
        lane16_low4_of_trunc64 v11 _ hv11 2 (by decide), hHigh.2.2.1, hLow.2.2.1]
    have hc21 : lane16 ((0x0000000400060008#64).zeroExtend 128) 2 = 4#16 := by decide
    have hc9 : lane16 ((0x000003f003c00300#64).zeroExtend 128) 2 = 0x03f0#16 := by decide
    have hc11 : lane16 ((0xfffafffcfffe0000#64).zeroExtend 128) 2 = 0xfffc#16 := by decide
    rw [hc21, hc9, hc11]
    exact deser10_lane2 x0 x1 x2 x3 x4
  · have hi_eq : (⟨3, hn⟩ : Fin 8) = 3 := rfl
    rw [hi_eq]; dsimp only
    simp only [Ntt768SimdBase.lane16_simdIns16, Ntt768SimdBase.lane16_simdUshl4h,
      ite_true, show (3 : Fin 8).val < 4 by decide]
    rw [lane16_low4_of_trunc64 v10 _ hv10 3 (by decide),
        lane16_low4_of_trunc64 v21 _ hv21 3 (by decide),
        lane16_low4_of_trunc64 v11 _ hv11 3 (by decide), hHigh.2.2.2, hLow.2.2.2]
    have hc21 : lane16 ((0x0000000400060008#64).zeroExtend 128) 3 = 0#16 := by decide
    have hc10 : lane16 ((0x000203f003c00300#64).zeroExtend 128) 3 = 2#16 := by decide
    have hc11 : lane16 ((0xfffafffcfffe0000#64).zeroExtend 128) 3 = 0xfffa#16 := by decide
    rw [hc21, hc10, hc11]
    have hs0 : simdUshlElem16 (x4.zeroExtend 16) 0#16 = x4.zeroExtend 16 := by simp [simdUshlElem16]
    rw [hs0]
    exact deser10_lane3 x0 x1 x2 x3 x4
  · dsimp only at hi; omega

private theorem decodeCoeff16_10_sub5 (bs : List (BitVec 8)) (g j : Nat)
    (hbs : bs.length = 20) (hg : g < 4) (hj : j < 4) :
    decodeCoeff16 10 ((bs.drop (5 * g)).take 5) j = decodeCoeff16 10 bs (4 * g + j) := by
  have hsub_len : ((bs.drop (5 * g)).take 5).length = 5 := by simp [hbs]; omega
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  rw [getLsbD_decodeCoeff16 10 _ j r (by decide) (by omega),
      getLsbD_decodeCoeff16 10 bs (4 * g + j) r (by decide) (by omega)]
  by_cases hr10 : r < 10
  · simp only [hr10, decide_true, Bool.true_and]
    have hdiv : ((4 * g + j) * 10 + r) / 8 = 5 * g + (j * 10 + r) / 8 := by omega
    have hmod : ((4 * g + j) * 10 + r) % 8 = (j * 10 + r) % 8 := by omega
    have hlt5 : (j * 10 + r) / 8 < 5 := by omega
    rw [hdiv, hmod]
    congr 1
    simp [List.getD, hlt5]
  · simp [hr10]

private theorem decodeCoeff16_10_lt (bs : List (BitVec 8)) (i : Nat)
    (hbs : bs.length = 20) (hi : i < 16) :
    (decodeCoeff16 10 bs i).toNat < 1024 := by
  have htake : (bs.drop 0).take 20 = bs := by simp [hbs]
  have heq := decodeCoeff16_chunk_toNat_eq_byteDecodeRaw 10 bs 0 i (by decide) hi (by omega) (by omega)
  simp only [Nat.mul_zero, Nat.zero_add, htake] at heq
  rw [heq]
  exact byteDecodeRaw_lt_two_pow 10 (by decide) bs i (by omega)

private theorem mask10_of_lt_1024 {y : BitVec 16} (hy : y.toNat < 1024) :
    y &&& 0x03ff#16 = y := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases hk10 : k < 10
  · have hm : (0x03ff#16).getLsbD k = true := by
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k10 <;> first | omega | decide
    simp [hm]
  · have hyk : y.getLsbD k = false := by
      rw [BitVec.getLsbD_eq_getElem hk]
      simp only [BitVec.getElem_eq_testBit_toNat, Bool.eq_false_iff, ne_eq]
      intro ht
      have hpow : 2 ^ k ≤ y.toNat := Nat.ge_two_pow_of_testBit ht
      have h10 : 1024 ≤ 2 ^ k := by
        have : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      omega
    simp [hyk]

private theorem lane32_and_mask10_trunc16 (raw : BitVec 128) (k : Fin 4) :
    (lane32 (raw &&& 0x000003ff000003ff000003ff000003ff#128) k).truncate 16 =
      lane16 raw ⟨2 * k.val, by omega⟩ &&& 0x03ff#16 := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  rcases k with ⟨_ | _ | _ | _ | n, hn⟩ <;> try omega
  all_goals (
    simp only [lane32, lane16, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_and]
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r16 <;>
      first | omega | simp)

private theorem lane32_ushr16_trunc16 (raw : BitVec 128) (k : Fin 4) :
    ((lane32 raw k) >>> 16).truncate 16 = lane16 raw ⟨2 * k.val + 1, by omega⟩ := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  simp only [lane32, lane16, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, hr,
    show 16 + r < 32 by omega, decide_true, Bool.true_and]
  congr 1; omega

private theorem hwDecomp10Vec_eq (raw v12 v20 : BitVec 128)
    (hv12 : v12.truncate 64 = 0x0d010d010d010d01#64)
    (hv20 : v20 = 0x000003ff000003ff000003ff000003ff#128)
    (hraw : ∀ i : Fin 8, (lane16 raw i).toNat < 1024) :
    let even4 := simdXtn4h (raw &&& v20)
    let odd4 := simdShrn4h16 raw
    let accEven := simdUshr4s (simdUmlal4s (dup4x32 0x200#32) even4 v12) 10
    let accOdd := simdUshr4s (simdUmlal4s (dup4x32 0x200#32) odd4 v12) 10
    simdTrn1_8h accEven accOdd = pack8x16 (fun i => neonDecompressLane16 10 (lane16 raw i)) := by
  subst hv20
  have hv12_0 : lane16 v12 0 = 3329#16 := by rw [lane16_low4_of_trunc64 v12 _ hv12 0 (by decide)]; decide
  have hv12_1 : lane16 v12 1 = 3329#16 := by rw [lane16_low4_of_trunc64 v12 _ hv12 1 (by decide)]; decide
  have hv12_2 : lane16 v12 2 = 3329#16 := by rw [lane16_low4_of_trunc64 v12 _ hv12 2 (by decide)]; decide
  have hv12_3 : lane16 v12 3 = 3329#16 := by rw [lane16_low4_of_trunc64 v12 _ hv12 3 (by decide)]; decide
  apply ext_lane16; intro i
  rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hn⟩
  · have hi_eq : (⟨0, hn⟩ : Fin 8) = 0 := rfl
    rw [hi_eq, lane16_pack8x16, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.lane16_simdTrn1_8h]
    simp only [show ((0 : Fin 8).val % 2 == 0) = true by decide, ite_true]
    rw [show (⟨(0 : Fin 8).val / 2 * 2, _⟩ : Fin 8) = ⟨2 * (0 : Fin 4).val, by omega⟩ from rfl,
        ← lane32_lo16_eq_lane16_even _ 0]
    simp only [Ntt768SimdBase.lane32_simdUshr4s, Ntt768SimdBase.lane32_simdUmlal4s,
      Ntt768SimdBase.lane32_dup4x32, SimdEval.lane16_simdXtn4h, show (0 : Fin 4).val < 4 by decide, dite_true]
    change (((512#32 + BitVec.zeroExtend 32 ((lane32 (raw &&& 0x000003ff000003ff000003ff000003ff#128) 0).truncate 16) *
      BitVec.zeroExtend 32 (lane16 v12 0)) >>> 10).truncate 16) = _
    rw [hv12_0, lane32_and_mask10_trunc16 raw 0, show (⟨2 * (0 : Fin 4).val, _⟩ : Fin 8) = 0 from rfl, mask10_of_lt_1024 (hraw 0)]
    simp [neonDecompressLane16, BitVec.add_comm]
  · have hi_eq : (⟨1, hn⟩ : Fin 8) = 1 := rfl
    rw [hi_eq, lane16_pack8x16, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.lane16_simdTrn1_8h]
    simp only [show ((1 : Fin 8).val % 2 == 0) = false by decide, Bool.false_eq_true, ite_false]
    rw [show (⟨(1 : Fin 8).val / 2 * 2, _⟩ : Fin 8) = ⟨2 * (0 : Fin 4).val, by omega⟩ from rfl,
        ← lane32_lo16_eq_lane16_even _ 0]
    simp only [Ntt768SimdBase.lane32_simdUshr4s, Ntt768SimdBase.lane32_simdUmlal4s,
      Ntt768SimdBase.lane32_dup4x32, SimdEval.lane16_simdShrn4h16, show (0 : Fin 4).val < 4 by decide, dite_true]
    change (((512#32 + BitVec.zeroExtend 32 (((lane32 raw 0) >>> 16).truncate 16) *
      BitVec.zeroExtend 32 (lane16 v12 0)) >>> 10).truncate 16) = _
    rw [hv12_0, lane32_ushr16_trunc16 raw 0]
    simp [neonDecompressLane16, BitVec.add_comm]
  · have hi_eq : (⟨2, hn⟩ : Fin 8) = 2 := rfl
    rw [hi_eq, lane16_pack8x16, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.lane16_simdTrn1_8h]
    simp only [show ((2 : Fin 8).val % 2 == 0) = true by decide, ite_true]
    rw [show (⟨(2 : Fin 8).val / 2 * 2, _⟩ : Fin 8) = ⟨2 * (1 : Fin 4).val, by omega⟩ from rfl,
        ← lane32_lo16_eq_lane16_even _ 1]
    simp only [Ntt768SimdBase.lane32_simdUshr4s, Ntt768SimdBase.lane32_simdUmlal4s,
      Ntt768SimdBase.lane32_dup4x32, SimdEval.lane16_simdXtn4h, show (1 : Fin 4).val < 4 by decide, dite_true]
    change (((512#32 + BitVec.zeroExtend 32 ((lane32 (raw &&& 0x000003ff000003ff000003ff000003ff#128) 1).truncate 16) *
      BitVec.zeroExtend 32 (lane16 v12 1)) >>> 10).truncate 16) = _
    rw [hv12_1, lane32_and_mask10_trunc16 raw 1, show (⟨2 * (1 : Fin 4).val, _⟩ : Fin 8) = 2 from rfl, mask10_of_lt_1024 (hraw 2)]
    simp [neonDecompressLane16, BitVec.add_comm]
  · have hi_eq : (⟨3, hn⟩ : Fin 8) = 3 := rfl
    rw [hi_eq, lane16_pack8x16, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.lane16_simdTrn1_8h]
    simp only [show ((3 : Fin 8).val % 2 == 0) = false by decide, Bool.false_eq_true, ite_false]
    rw [show (⟨(3 : Fin 8).val / 2 * 2, _⟩ : Fin 8) = ⟨2 * (1 : Fin 4).val, by omega⟩ from rfl,
        ← lane32_lo16_eq_lane16_even _ 1]
    simp only [Ntt768SimdBase.lane32_simdUshr4s, Ntt768SimdBase.lane32_simdUmlal4s,
      Ntt768SimdBase.lane32_dup4x32, SimdEval.lane16_simdShrn4h16, show (1 : Fin 4).val < 4 by decide, dite_true]
    change (((512#32 + BitVec.zeroExtend 32 (((lane32 raw 1) >>> 16).truncate 16) *
      BitVec.zeroExtend 32 (lane16 v12 1)) >>> 10).truncate 16) = _
    rw [hv12_1, lane32_ushr16_trunc16 raw 1]
    simp [neonDecompressLane16, BitVec.add_comm]
  · have hi_eq : (⟨4, hn⟩ : Fin 8) = 4 := rfl
    rw [hi_eq, lane16_pack8x16, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.lane16_simdTrn1_8h]
    simp only [show ((4 : Fin 8).val % 2 == 0) = true by decide, ite_true]
    rw [show (⟨(4 : Fin 8).val / 2 * 2, _⟩ : Fin 8) = ⟨2 * (2 : Fin 4).val, by omega⟩ from rfl,
        ← lane32_lo16_eq_lane16_even _ 2]
    simp only [Ntt768SimdBase.lane32_simdUshr4s, Ntt768SimdBase.lane32_simdUmlal4s,
      Ntt768SimdBase.lane32_dup4x32, SimdEval.lane16_simdXtn4h, show (2 : Fin 4).val < 4 by decide, dite_true]
    change (((512#32 + BitVec.zeroExtend 32 ((lane32 (raw &&& 0x000003ff000003ff000003ff000003ff#128) 2).truncate 16) *
      BitVec.zeroExtend 32 (lane16 v12 2)) >>> 10).truncate 16) = _
    rw [hv12_2, lane32_and_mask10_trunc16 raw 2, show (⟨2 * (2 : Fin 4).val, _⟩ : Fin 8) = 4 from rfl, mask10_of_lt_1024 (hraw 4)]
    simp [neonDecompressLane16, BitVec.add_comm]
  · have hi_eq : (⟨5, hn⟩ : Fin 8) = 5 := rfl
    rw [hi_eq, lane16_pack8x16, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.lane16_simdTrn1_8h]
    simp only [show ((5 : Fin 8).val % 2 == 0) = false by decide, Bool.false_eq_true, ite_false]
    rw [show (⟨(5 : Fin 8).val / 2 * 2, _⟩ : Fin 8) = ⟨2 * (2 : Fin 4).val, by omega⟩ from rfl,
        ← lane32_lo16_eq_lane16_even _ 2]
    simp only [Ntt768SimdBase.lane32_simdUshr4s, Ntt768SimdBase.lane32_simdUmlal4s,
      Ntt768SimdBase.lane32_dup4x32, SimdEval.lane16_simdShrn4h16, show (2 : Fin 4).val < 4 by decide, dite_true]
    change (((512#32 + BitVec.zeroExtend 32 (((lane32 raw 2) >>> 16).truncate 16) *
      BitVec.zeroExtend 32 (lane16 v12 2)) >>> 10).truncate 16) = _
    rw [hv12_2, lane32_ushr16_trunc16 raw 2]
    simp [neonDecompressLane16, BitVec.add_comm]
  · have hi_eq : (⟨6, hn⟩ : Fin 8) = 6 := rfl
    rw [hi_eq, lane16_pack8x16, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.lane16_simdTrn1_8h]
    simp only [show ((6 : Fin 8).val % 2 == 0) = true by decide, ite_true]
    rw [show (⟨(6 : Fin 8).val / 2 * 2, _⟩ : Fin 8) = ⟨2 * (3 : Fin 4).val, by omega⟩ from rfl,
        ← lane32_lo16_eq_lane16_even _ 3]
    simp only [Ntt768SimdBase.lane32_simdUshr4s, Ntt768SimdBase.lane32_simdUmlal4s,
      Ntt768SimdBase.lane32_dup4x32, SimdEval.lane16_simdXtn4h, show (3 : Fin 4).val < 4 by decide, dite_true]
    change (((512#32 + BitVec.zeroExtend 32 ((lane32 (raw &&& 0x000003ff000003ff000003ff000003ff#128) 3).truncate 16) *
      BitVec.zeroExtend 32 (lane16 v12 3)) >>> 10).truncate 16) = _
    rw [hv12_3, lane32_and_mask10_trunc16 raw 3, show (⟨2 * (3 : Fin 4).val, _⟩ : Fin 8) = 6 from rfl, mask10_of_lt_1024 (hraw 6)]
    simp [neonDecompressLane16, BitVec.add_comm]
  · have hi_eq : (⟨7, hn⟩ : Fin 8) = 7 := rfl
    rw [hi_eq, lane16_pack8x16, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.lane16_simdTrn1_8h]
    simp only [show ((7 : Fin 8).val % 2 == 0) = false by decide, Bool.false_eq_true, ite_false]
    rw [show (⟨(7 : Fin 8).val / 2 * 2, _⟩ : Fin 8) = ⟨2 * (3 : Fin 4).val, by omega⟩ from rfl,
        ← lane32_lo16_eq_lane16_even _ 3]
    simp only [Ntt768SimdBase.lane32_simdUshr4s, Ntt768SimdBase.lane32_simdUmlal4s,
      Ntt768SimdBase.lane32_dup4x32, SimdEval.lane16_simdShrn4h16, show (3 : Fin 4).val < 4 by decide, dite_true]
    change (((512#32 + BitVec.zeroExtend 32 (((lane32 raw 3) >>> 16).truncate 16) *
      BitVec.zeroExtend 32 (lane16 v12 3)) >>> 10).truncate 16) = _
    rw [hv12_3, lane32_ushr16_trunc16 raw 3]
    simp [neonDecompressLane16, BitVec.add_comm]
  · omega

/-! ## 3. Full-Chunk Hardware Vector-Pair Soundness -/

private theorem hwDeser10Pair_eq
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 : BitVec 8)
    (v9 v10 v11 v12 v20 v21 : BitVec 128)
    (hv9 : v9.truncate 64 = 0x000003f003c00300#64)
    (hv10 : v10.truncate 64 = 0x000203f003c00300#64)
    (hv11 : v11.truncate 64 = 0xfffafffcfffe0000#64)
    (hv12 : v12.truncate 64 = 0x0d010d010d010d01#64)
    (hv20 : v20 = 0x000003ff000003ff000003ff000003ff#128)
    (hv21 : v21.truncate 64 = 0x0000000400060008#64) :
    let chunk := [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9,
                  b10, b11, b12, b13, b14, b15, b16, b17, b18, b19]
    let gHi (x1 x2 x3 x4 : BitVec 8) :=
      let sh := simdUshl4h (simdUshll8h0 ((word32OfBytesLE [x1, x2, x3, x4] 0).zeroExtend 128)) v21
      simdIns16 (((sh &&& v9).truncate 64).zeroExtend 128) 3 (lane16 (simdUshl4h sh v10) 3)
    let gLo (x0 x1 x2 x3 : BitVec 8) :=
      simdUshl4h (simdUshll8h0 ((word32OfBytesLE [x0, x1, x2, x3] 0).zeroExtend 128)) v11
    let raw0 :=
      simdIns64 (gHi b1 b2 b3 b4) 1 (lane64 (gHi b6 b7 b8 b9) 0) |||
      simdIns64 (gLo b0 b1 b2 b3) 1 (lane64 (gLo b5 b6 b7 b8) 0)
    let raw1 :=
      simdIns64 (gHi b11 b12 b13 b14) 1 (lane64 (gHi b16 b17 b18 b19) 0) |||
      simdIns64 (gLo b10 b11 b12 b13) 1 (lane64 (gLo b15 b16 b17 b18) 0)
    let decomp (r : BitVec 128) :=
      simdTrn1_8h
        (simdUshr4s (simdUmlal4s (dup4x32 0x200#32) (simdXtn4h (r &&& v20)) v12) 10)
        (simdUshr4s (simdUmlal4s (dup4x32 0x200#32) (simdShrn4h16 r) v12) 10)
    decomp raw0 = pack8x16 (fun i => neonDecompressLane16 10 (decodeCoeff16 10 chunk i.val)) ∧
    decomp raw1 = pack8x16 (fun i => neonDecompressLane16 10 (decodeCoeff16 10 chunk (8 + i.val))) := by
  intro chunk gHi gLo raw0 raw1 decomp
  have hlen : chunk.length = 20 := rfl
  have hRaw0_lane : ∀ i : Fin 8, lane16 raw0 i = decodeCoeff16 10 chunk i.val := by
    intro i
    simp only [raw0, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.lane16_orr,
      lane16_simdIns64_1_lo]
    by_cases hi : i.val < 4
    · simp only [hi, dite_true]
      rw [hwDeser10Group4_lanes b0 b1 b2 b3 b4 v9 v10 v11 v21 hv9 hv10 hv11 hv21 i hi]
      have hsub := decodeCoeff16_10_sub5 chunk 0 i.val hlen (by decide) hi
      simpa [chunk] using hsub
    · simp only [hi, dite_false]
      rw [hwDeser10Group4_lanes b5 b6 b7 b8 b9 v9 v10 v11 v21 hv9 hv10 hv11 hv21
        ⟨i.val - 4, by omega⟩ (by dsimp only; omega)]
      have hsub := decodeCoeff16_10_sub5 chunk 1 (i.val - 4) hlen (by decide) (by omega)
      have hidx : 4 * 1 + (i.val - 4) = i.val := by omega
      rw [hidx] at hsub
      exact hsub
  have hRaw1_lane : ∀ i : Fin 8, lane16 raw1 i = decodeCoeff16 10 chunk (8 + i.val) := by
    intro i
    simp only [raw1, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.lane16_orr,
      lane16_simdIns64_1_lo]
    by_cases hi : i.val < 4
    · simp only [hi, dite_true]
      rw [hwDeser10Group4_lanes b10 b11 b12 b13 b14 v9 v10 v11 v21 hv9 hv10 hv11 hv21 i hi]
      have hsub := decodeCoeff16_10_sub5 chunk 2 i.val hlen (by decide) hi
      have hidx : 4 * 2 + i.val = 8 + i.val := by omega
      rw [hidx] at hsub
      exact hsub
    · simp only [hi, dite_false]
      rw [hwDeser10Group4_lanes b15 b16 b17 b18 b19 v9 v10 v11 v21 hv9 hv10 hv11 hv21
        ⟨i.val - 4, by omega⟩ (by dsimp only; omega)]
      have hsub := decodeCoeff16_10_sub5 chunk 3 (i.val - 4) hlen (by decide) (by omega)
      have hidx : 4 * 3 + (i.val - 4) = 8 + i.val := by omega
      rw [hidx] at hsub
      exact hsub
  refine ⟨?_, ?_⟩
  · dsimp only [decomp]
    rw [hwDecomp10Vec_eq raw0 v12 v20 hv12 hv20
      (fun i => by rw [hRaw0_lane i]; exact decodeCoeff16_10_lt chunk i.val hlen (by omega))]
    apply ext_lane16; intro i; simp [hRaw0_lane i]
  · dsimp only [decomp]
    rw [hwDecomp10Vec_eq raw1 v12 v20 hv12 hv20
      (fun i => by rw [hRaw1_lane i]; exact decodeCoeff16_10_lt chunk (8 + i.val) hlen (by omega))]
    apply ext_lane16; intro i; simp [hRaw1_lane i]

/-! ## 4. Single-Chunk Body, 16-Chunk Sub-Atom Loop, & Parent-Atom Contract -/

private theorem exists_20_bytes {bs : List (BitVec 8)} (h : bs.length = 20) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19,
      bs = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9,
            b10, b11, b12, b13, b14, b15, b16, b17, b18, b19] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ |
    ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15, _ | ⟨b16, _ |
    ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at h; done)
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9,
         b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, rfl⟩

private theorem bne_0x210_true_of_lt {c : Nat} (hc : c + 1 < 16) :
    ((BitVec.ofNat 64 (16 + 32 * c) + 32#64) != 0x210#64) = true := by
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c15 <;> first | omega | decide

section LoopProofs
attribute [local irreducible] decodeCoeff16 neonDecompressLane16 pack8x16
private theorem step_deser10_body {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {sp chunkAddr outBase : BitVec 64} {dq : Dfrac}
    {chunk oldPair : List (BitVec 8)} {c : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : c < 16) (hchunk : chunk.length = 20) (hold : oldPair.length = 32)
    (hsp_align : sp.toNat % 16 = 0) (hout_align : outBase.toNat % 16 = 0)
    (_hchunk_bnd : chunkAddr.toNat + 20 ≤ 2 ^ 64) (hout_bnd : outBase.toNat + 528 ≤ 2 ^ 64)
    (hsp : rb.sp = sp) (hx9 : rb.x9 = chunkAddr + 10#64)
    (hx10 : rb.x10 = BitVec.ofNat 64 (16 + 32 * c)) (hx27 : rb.x27 = outBase)
    (hSimd : Deser10SimdInv rb)
    (hNext : ∀ (rb1 : MachineRegs),
      rb1.sp = sp → rb1.x8 = rb.x8 → rb1.x9 = (chunkAddr + 20#64) + 10#64 →
      rb1.x10 = BitVec.ofNat 64 (16 + 32 * (c + 1)) → rb1.x19 = rb.x19 → rb1.x20 = rb.x20 →
      rb1.x21 = rb.x21 → rb1.x22 = rb.x22 → rb1.x23 = rb.x23 → rb1.x24 = rb.x24 →
      rb1.x25 = rb.x25 → rb1.x26 = rb.x26 → rb1.x27 = outBase → rb1.x28 = rb.x28 →
      rb1.x29 = rb.x29 → rb1.pstate = subPState (BitVec.ofNat 64 (16 + 32 * c) + 32#64) 0x210#64 →
      rb1.simd.v8 = rb.simd.v8 → Deser10SimdInv rb1 →
      Reaches onExit (pl.atomAddr deser10SubAtom.id + 0x0108#64)
        (CodeAtomLoaded deser10SubAtom pl ∗ regsOwn rb1 ∗ ptsTo chunkAddr dq chunk ∗
          ptsTo (outBase + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (pack8x16 fun i => neonDecompressLane16 10 (decodeCoeff16 10 chunk i.val)) ++
             leBytes128 (pack8x16 fun i => neonDecompressLane16 10 (decodeCoeff16 10 chunk (8 + i.val)))) ∗
          R) post) :
    Reaches onExit (pl.atomAddr deser10SubAtom.id)
      (CodeAtomLoaded deser10SubAtom pl ∗ regsOwn rb ∗ ptsTo chunkAddr dq chunk ∗
        ptsTo (outBase + BitVec.ofNat 64 (32 * c)) .full oldPair ∗ R) post := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9,
          b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, rfl⟩ := exists_20_bytes hchunk
  rcases hSimd with ⟨hv9, hv10, hv11, hv12, hv20, hv21⟩
  have hx9_next : (chunkAddr + 10#64) + 20#64 = (chunkAddr + 20#64) + 10#64 := by simp only [BitVec.add_assoc]; rfl
  have hx10_split : BitVec.ofNat 64 (16 + 32 * c) = BitVec.ofNat 64 (32 * c) + 16#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hx10_next : (BitVec.ofNat 64 (32 * c) + 16#64) + 32#64 = BitVec.ofNat 64 (16 + 32 * (c + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hout_pair_bnd : (outBase + BitVec.ofNat 64 (32 * c)).toNat + 32 ≤ 2 ^ 64 := by
    have h32c : 32 * c < 2 ^ 64 := by omega
    rw [BitVec.toNat_add_of_lt (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32c]; omega)]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32c]; omega
  rw [hx10_split] at hx10 hNext
  generalize houtOff_def : BitVec.ofNat 64 (32 * c) = outOff at hx10 hout_pair_bnd hNext ⊢
  have hStoreAddr : outBase + outOff = Add.add outBase (outOff + 16#64) - 16#64 := by
    change outBase + outOff = (outBase + (outOff + 16#64)) - 16#64
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc outBase, BitVec.add_assoc outOff,
        show (16#64 : BitVec 64) + (-16#64) = 0#64 by rfl, BitVec.add_zero]
  rw [hStoreAddr]
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, rx9, rx10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, rx27, x28, x29, x30, rsp, pst0, fpsr0,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, rv20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only [MachineRegs.sp, MachineRegs.x9, MachineRegs.x10, MachineRegs.x27, MachineRegs.simd]
    at hsp hx9 hx10 hx27 hv9 hv10 hv11 hv12 hv20 hv21 hNext
  subst hsp hx9 hx10 hx27 hv20
  ntt768_chunk_steps (chunk := 64, maxChunks := 2, latch := false) to 0x0108
  rw [← hStoreAddr]; subst houtOff_def
  have ⟨hPair0, hPair1⟩ := hwDeser10Pair_eq
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19
    v9 v10 v11 v12 0x000003ff000003ff000003ff000003ff#128 v21 hv9 hv10 hv11 hv12 rfl hv21
  have hZip : ∀ a d : BitVec 128,
      LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdZip1_2d a d = simdIns64 a 1 (lane64 d 0) := by
    intro a d; apply ext_lane64 <;>
      simp [LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdZip1_2d,
        LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.lane64_simdIns64,
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64_pack2x64]
  refine (show ∀ {ctx rest : SepProp} {r : MachineRegs},
      (let rbCur := r; Reaches onExit _ (ctx ∗ regsOwn rbCur ∗ rest) post) →
      Reaches onExit _ (ctx ∗ regsOwn r ∗ rest) post from fun k => k) ?_
  intro rbCur
  refine Reaches.mono_pre ?_
    (hNext rbCur rfl rfl hx9_next hx10_next rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      ⟨hv9, hv10, hv11, hv12, rfl, hv21⟩)
  refine Entails.trans (AtomSep.sepConj_mono (Entails.refl _) <| AtomSep.sepConj_mono (Entails.refl _) <|
    AtomSep.sepConj_mono (P2 := ptsTo (rx27 + BitVec.ofNat 64 (32 * c)) .full
      (leBytes128 (pack8x16 fun i => neonDecompressLane16 10 (decodeCoeff16 10 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19] i.val)) ++
       leBytes128 (pack8x16 fun i => neonDecompressLane16 10 (decodeCoeff16 10 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19] (8 + i.val))))) ?_ (Entails.refl _)) (by sep_perm)
  refine (show ∀ {p : BitVec 64} {u0 u1 w0 w1 : BitVec 128}, u0 = w0 → u1 = w1 →
      ptsTo p .full (leBytes128 u0 ++ leBytes128 u1) ⊢ ptsTo p .full (leBytes128 w0 ++ leBytes128 w1)
      from fun h0 h1 => h0 ▸ h1 ▸ Entails.rfl) ?_ ?_
  · simp only [hZip, show (0x00000200000002000000020000000200#128 : BitVec 128) = dup4x32 0x200#32 by decide]
    exact hPair0
  · simp only [hZip, show (0x00000200000002000000020000000200#128 : BitVec 128) = dup4x32 0x200#32 by decide]
    exact hPair1

private theorem step_deser10_sub_from {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp inBase outBase : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hbs : bs.length = 320) (hsp_align : sp.toNat % 16 = 0) (hout_align : outBase.toNat % 16 = 0)
    (hin_bnd : inBase.toNat + 320 ≤ 2 ^ 64) (hout_bnd : outBase.toNat + 528 ≤ 2 ^ 64) :
    ∀ (rem c : Nat) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp},
      c + rem = 16 → rem > 0 → rb.sp = sp → rb.x9 = (inBase + BitVec.ofNat 64 (20 * c)) + 10#64 →
      rb.x10 = BitVec.ofNat 64 (16 + 32 * c) → rb.x27 = outBase → Deser10SimdInv rb →
      (∀ (rb1 : MachineRegs),
        rb1.sp = sp → rb1.x8 = rb.x8 → rb1.x19 = rb.x19 → rb1.x20 = rb.x20 → rb1.x21 = rb.x21 →
        rb1.x22 = rb.x22 → rb1.x23 = rb.x23 → rb1.x24 = rb.x24 → rb1.x25 = rb.x25 →
        rb1.x26 = rb.x26 → rb1.x27 = outBase → rb1.x28 = rb.x28 → rb1.x29 = rb.x29 →
        rb1.simd.v8 = rb.simd.v8 → Deser10SimdInv rb1 →
        Reaches onExit (pl.atomAddr deser10SubAtom.id + 0x010c#64)
          (CodeAtomLoaded deser10SubAtom pl ∗ regsOwn rb1 ∗
            sliceSlots inBase dq bs (20 * c) 20 rem ∗
            vec16PairsFrom outBase .full (deser10OutVecs bs) c rem ∗ R) post) →
      Reaches onExit (pl.atomAddr deser10SubAtom.id)
        (CodeAtomLoaded deser10SubAtom pl ∗ regsOwn rb ∗
          sliceSlots inBase dq bs (20 * c) 20 rem ∗
          vec16PairsFrom outBase .full (fun _ => 0#128) c rem ∗ R) post := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ hgt; omega
  | succ rem ih =>
    intro c rb R post hsum _ hsp hx9 hx10 hx27 hSimd hDone
    cases rem with
    | zero =>
      have hc15 : c = 15 := by omega
      subst hc15; dsimp only [sliceSlots, vec16PairsFrom]
      have hchunk_len : (AtomSep.Pure.readSlice bs (20 * 15) 20).length = 20 := by simp [AtomSep.Pure.readSlice, hbs]
      have hchunk_bnd : (inBase + BitVec.ofNat 64 (20 * 15)).toNat + 20 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add_of_lt (by simp; omega)]; simp; omega
      refine Reaches.mono_pre ?_
        (step_deser10_body (dq := dq) (oldPair := leBytes128 0#128 ++ leBytes128 0#128) (R := R)
          (by decide) hchunk_len (by decide) hsp_align hout_align hchunk_bnd hout_bnd hsp hx9 hx10 hx27 hSimd
          fun rb1 h1 h2 _ _ h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 hpst h16 hSimd1 => ?_)
      · sep_perm
      have hpst_eq : rb1.pstate = subPState 0x210#64 0x210#64 := by simpa using hpst
      rcases rb1 with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
        x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pst1, fpsr1, sr1⟩
      dsimp only at hpst_eq; subst hpst_eq
      sym_branch hbr
      have hHeadLo : (pack8x16 fun i => neonDecompressLane16 10 (decodeCoeff16 10 (AtomSep.Pure.readSlice bs (20 * 15) 20) i.val)) =
          deser10OutVecs bs ⟨30, by decide⟩ := by dsimp only [deser10OutVecs]; simp
      have hHeadHi : (pack8x16 fun i => neonDecompressLane16 10 (decodeCoeff16 10 (AtomSep.Pure.readSlice bs (20 * 15) 20) (8 + i.val))) =
          deser10OutVecs bs ⟨31, by decide⟩ := rfl
      refine (show ∀ {ctx rest : SepProp} {r : MachineRegs},
          (let rbCur := r; Reaches onExit _ (ctx ∗ regsOwn rbCur ∗ rest) post) →
          Reaches onExit _ (ctx ∗ regsOwn r ∗ rest) post from fun k => k) ?_
      intro rbCur
      refine Reaches.mono_pre ?_ (hDone rbCur h1 h2 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 hSimd1)
      dsimp only [sliceSlots, vec16PairsFrom]; rw [hHeadLo, hHeadHi]; sep_perm
    | succ rem' =>
      have hc : c < 16 := by omega
      have hlt16 : c + 1 < 16 := by omega
      dsimp only [sliceSlots, vec16PairsFrom]
      have hchunk_len : (AtomSep.Pure.readSlice bs (20 * c) 20).length = 20 := by simp [AtomSep.Pure.readSlice, hbs]; omega
      have hchunk_bnd : (inBase + BitVec.ofNat 64 (20 * c)).toNat + 20 ≤ 2 ^ 64 := by
        have h20c : 20 * c < 2 ^ 64 := by omega
        rw [BitVec.toNat_add_of_lt (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h20c]; omega)]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h20c]; omega
      refine Reaches.mono_pre ?_
        (step_deser10_body (dq := dq) (oldPair := leBytes128 0#128 ++ leBytes128 0#128)
          (R := sliceSlots inBase dq bs (20 * c + 20) 20 (rem' + 1) ∗
                vec16PairsFrom outBase .full (fun _ => 0#128) (c + 1) (rem' + 1) ∗ R)
          hc hchunk_len (by decide) hsp_align hout_align hchunk_bnd hout_bnd hsp hx9 hx10 hx27 hSimd
          fun rb1 h1 h2 hx9_1 hx10_1 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 hpst h16 hSimd1 => ?_)
      · dsimp only [sliceSlots, vec16PairsFrom]; sep_perm
      rcases rb1 with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
        x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pst1, fpsr1, sr1⟩
      dsimp only at hpst; subst hpst
      sym_branch hbr
      · rw [BitVec.add_zero]
        have hin_next : (inBase + BitVec.ofNat 64 (20 * c)) + 20#64 = inBase + BitVec.ofNat 64 (20 * (c + 1)) := by
          simp only [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hmul_next : 20 * c + 20 = 20 * (c + 1) := by omega
        rw [hin_next] at hx9_1; rw [hmul_next]
        refine Reaches.mono_pre ?_
          (ih (c + 1)
            (R := ptsTo (inBase + BitVec.ofNat 64 (20 * c)) dq (AtomSep.Pure.readSlice bs (20 * c) 20) ∗
              ptsTo (outBase + BitVec.ofNat 64 (32 * c)) .full
                (leBytes128 (pack8x16 fun i => neonDecompressLane16 10 (decodeCoeff16 10 (AtomSep.Pure.readSlice bs (20 * c) 20) i.val)) ++
                 leBytes128 (pack8x16 fun i => neonDecompressLane16 10 (decodeCoeff16 10 (AtomSep.Pure.readSlice bs (20 * c) 20) (8 + i.val)))) ∗ R)
            (by omega) (by omega) h1 hx9_1 hx10_1 h13 hSimd1
            fun rb2 g1 g2 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 gSimd2 => ?_)
        · dsimp only [sliceSlots, vec16PairsFrom]; sep_perm
        have hHeadLo : (pack8x16 fun i => neonDecompressLane16 10 (decodeCoeff16 10 (AtomSep.Pure.readSlice bs (20 * c) 20) i.val)) =
            deser10OutVecs bs ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩ := by
          dsimp only [deser10OutVecs]; rw [show ((2 * c) % 32) / 2 = c by omega, show ((2 * c) % 32) % 2 = 0 by omega]; simp
        have hHeadHi : (pack8x16 fun i => neonDecompressLane16 10 (decodeCoeff16 10 (AtomSep.Pure.readSlice bs (20 * c) 20) (8 + i.val))) =
            deser10OutVecs bs ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩ := by
          dsimp only [deser10OutVecs]; rw [show ((2 * c + 1) % 32) / 2 = c by omega, show ((2 * c + 1) % 32) % 2 = 1 by omega]
        refine Reaches.mono_pre (by dsimp only [sliceSlots, vec16PairsFrom]; rw [hmul_next, hHeadLo, hHeadHi]; sep_perm)
          (hDone rb2 g1 (g2.trans h2) (g5.trans h5) (g6.trans h6) (g7.trans h7)
            (g8.trans h8) (g9.trans h9) (g10.trans h10) (g11.trans h11) (g12.trans h12)
            g13 (g14.trans h14) (g15.trans h15) (g16.trans h16) gSimd2)
      · rw [bne_0x210_true_of_lt hlt16] at hbr; cases hbr
end LoopProofs

theorem deser10OutVecs_eq_polyVec128 (bs : List (BitVec 8)) (hbs : bs.length = 320) :
    deser10OutVecs bs =
      PolyVec128 ((decodeAndDecompress 10 bs).map fun c => BitVec.ofNat 16 c) := by
  funext vIdx
  apply ext_lane16; intro i
  dsimp only [deser10OutVecs]
  rw [lane16_polyVec128, lane16_pack8x16]
  set c := vIdx.val / 2
  set half := vIdx.val % 2
  have hc : c < 16 := by omega
  have hhalf : half < 2 := by omega
  have hchunk_eq : AtomSep.Pure.readSlice bs (20 * c) 20 = (bs.drop (2 * 10 * c)).take (2 * 10) := by
    simp [AtomSep.Pure.readSlice]
  rw [hchunk_eq]
  have hlt1024 : (decodeCoeff16 10 ((bs.drop (2 * 10 * c)).take (2 * 10)) (8 * half + i.val)).toNat < 2 ^ 10 := by
    have hlen : ((bs.drop (2 * 10 * c)).take (2 * 10)).length = 20 := by simp [hbs]; omega
    exact decodeCoeff16_10_lt _ (8 * half + i.val) hlen (by omega)
  have hspec := (neonDecompressLane16_spec (d := 10) (Or.inr (Or.inr (Or.inl rfl))) hlt1024).1
  rw [hspec, decodeCoeff16_chunk_toNat_eq_byteDecodeRaw 10 bs c (8 * half + i.val)
    (by decide) (by omega) (by omega) (by omega)]
  have hidx : 16 * c + (8 * half + i.val) = 8 * vIdx.val + i.val := by omega
  rw [hidx]
  have hraw_len : (byteDecodeRaw 10 bs).size = 256 := by
    simp [byteDecodeRaw]
  have hpos : 8 * vIdx.val + i.val < 256 := by omega
  simp [decodeAndDecompress, Array.getD, hraw_len, hpos]

/-- Parent-atom contract `[0x05b0 .. 0x06bc]` for the 16-iteration NEON `deser10 + decomp10` loop. -/
theorem step_deser10_loop {onExit : ProcessOutcome → Prop}
    {pl0 : LinkPlacement} {rb : MachineRegs} {sp inBase outBase : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hbs : bs.length = 320) (hsp_align : sp.toNat % 16 = 0) (hout_align : outBase.toNat % 16 = 0)
    (hin_bnd : inBase.toNat + 320 ≤ 2 ^ 64) (hout_bnd : outBase.toNat + 528 ≤ 2 ^ 64)
    (hsp : rb.sp = sp) (hx9 : rb.x9 = inBase + 10#64) (hx10 : rb.x10 = 0x10#64)
    (hx27 : rb.x27 = outBase) (hSimd : Deser10SimdInv rb)
    (hNext : ∀ (p0 : Poly16) (rb1 : MachineRegs),
      p0 = ((decodeAndDecompress 10 bs).map fun c => BitVec.ofNat 16 c) → p0.size = 256 →
      rb1.sp = sp → rb1.x8 = rb.x8 → rb1.x19 = rb.x19 → rb1.x20 = rb.x20 →
      rb1.x21 = rb.x21 → rb1.x22 = rb.x22 → rb1.x23 = rb.x23 → rb1.x24 = rb.x24 →
      rb1.x25 = rb.x25 → rb1.x26 = rb.x26 → rb1.x27 = outBase → rb1.x28 = rb.x28 →
      rb1.x29 = rb.x29 → rb1.simd.v8 = rb.simd.v8 → Deser10SimdInv rb1 →
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x06bc#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb1 ∗ ptsTo inBase dq bs ∗
          vec16PairsFrom outBase .full (PolyVec128 p0) 0 16 ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x05b0#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb ∗ ptsTo inBase dq bs ∗
        vec16PairsFrom outBase .full (fun _ => 0#128) 0 16 ∗ R) post := by
  have hSub : CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded deser10SubAtom (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x05b0#64)) :=
    codeAtomLoaded_subslice_noRelocs (len := 0x010c) rfl (by decide) (by decide) (by decide)
      (by rw [decapsulateNeonAtom_len]; omega) (by decide)
  have hSlice : sliceSlots inBase dq bs 0 20 16 = ptsTo inBase dq bs := by
    rw [sliceSlots_eq_ptsTo inBase dq bs 0 20 16 (by omega) (by omega), BitVec.add_zero]
    dsimp only [AtomSep.Pure.readSlice, List.drop]; rw [List.take_of_length_le (by omega)]
  have hDup : (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb ∗ ptsTo inBase dq bs ∗
        vec16PairsFrom outBase .full (fun _ => 0#128) 0 16 ∗ R) ⊢
      (CodeAtomLoaded deser10SubAtom (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x05b0#64)) ∗
        regsOwn rb ∗ sliceSlots inBase dq bs (20 * 0) 20 16 ∗
        vec16PairsFrom outBase .full (fun _ => 0#128) 0 16 ∗ (R ∗ CodeAtomLoaded decapsulateNeonAtom pl0)) := by
    rw [Nat.mul_zero, hSlice]; (conv => lhs; lhs; rw [AtomSep.pers_dup (CodeAtomLoaded decapsulateNeonAtom pl0)])
    exact Entails.trans (AtomSep.sepConj_mono (AtomSep.sepConj_mono hSub (Entails.refl _)) (Entails.refl _)) (by sep_perm)
  have hExitPc : (pl0.atomAddr decapsulateNeonAtom.id + 0x05b0#64) + 0x010c#64 =
      pl0.atomAddr decapsulateNeonAtom.id + 0x06bc#64 := by rw [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre hDup <| step_deser10_sub_from
    (pl := shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x05b0#64))
    hbs hsp_align hout_align hin_bnd hout_bnd 16 0 (by decide) (by decide)
    hsp (by simpa using hx9) hx10 hx27 hSimd
    fun rb1 g1 g2 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 gSimd => ?_
  dsimp only [shiftPl]; rw [hExitPc, Nat.mul_zero, hSlice, deser10OutVecs_eq_polyVec128 bs hbs]
  have hp0_sz : ((decodeAndDecompress 10 bs).map fun c => BitVec.ofNat 16 c).size = 256 := by
    simp [decodeAndDecompress, byteDecodeRaw]
  exact Reaches.mono_pre (by sep_perm)
    (hNext _ rb1 rfl hp0_sz g1 g2 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 gSimd)

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeDeser10
