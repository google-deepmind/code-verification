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
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1CompressBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeHigh
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# `ReencU` `16`-Iteration `compress_10 + serialize_10` Loop (`[0xb6c0 .. 0xb7c0]`) (`Decaps768ReencUSerBase`)

Proves `step_reencU_ser10_poly` (`+0xb6c0 -> +0xb7c0`) and `ser10PolyLocal_eq_compressAndEncode`
for `mlkem768::incremental::decapsulate_compressed_key` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUSerBase

open Arm64 (leBytes32 leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (Entails SepProp MachineRegs Reaches regsOwn ptsTo ptsToUninit)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly16 Poly compressCoeff compressAndEncode
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  PolyVec128 dup8x16 lane8 lane16 lane32 lane64 ext_lane16 ext_lane32
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdCmltZero8h simdSqdmulh4s
  simdTrn1_8h simdTrn2_8h simdTrn1_4s simdTrn2_4s simdSli4s simdSli2d simdExt16b
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress (
  neonCompress8h lane16_neonCompress8h neonCompressLane16_spec neonCompressLane16_of_mod
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (
  byteEncodeHalf byteEncodeChunk_eq_append_half byteEncodeChunkVec_eq_append_half
  compressAndEncode_eq_flatten_chunks
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeHigh (
  unpack32 neonSerialize10Mix neonSerialize10Half neonSerialize10Bytes neonSerialize10Bytes_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs dup4x32 simdAdd4s simdShl4s simdUshr4s
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (vecs128BytesFrom vecs128BytesFrom_length)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1CompressBase (let_regs add_off_bv64)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom decapsulateNeonAtom_len Decaps768LoadedCtx poly16ToBytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc (with_decaps_subAtom)

private def segB6c0Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xb6c0 0x100

private abbrev segB6c0 : CodeAtom := subAtom 650 segB6c0Bytes

private theorem segB6c0_sub {pl : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded segB6c0 (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0xb6c0)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x100) rfl (by decide) (by decide) (by decide)
    (by rw [decapsulateNeonAtom_len]; omega) (by decide)

def ser10ChunkLocal (u : Poly16) (c : Nat) : List (BitVec 8) :=
  neonSerialize10Bytes
    (neonCompress8h 10 (PolyVec128 u ⟨2 * (c % 16), by omega⟩))
    (neonCompress8h 10 (PolyVec128 u ⟨2 * (c % 16) + 1, by omega⟩))

def ser10PolyLocal (u : Poly16) : List (BitVec 8) :=
  ((List.range 16).map (ser10ChunkLocal u)).flatten

theorem ser10ChunkLocal_length (u : Poly16) (c : Nat) :
    (ser10ChunkLocal u c).length = 20 := by simp [ser10ChunkLocal, neonSerialize10Bytes_eq]

theorem ser10PolyLocal_length (u : Poly16) : (ser10PolyLocal u).length = 320 := by
  dsimp only [ser10PolyLocal, List.range, List.range.loop, List.map, List.flatten]
  simp [ser10ChunkLocal_length]

private theorem lane32_and_eq (a b : BitVec 128) (i : Fin 4) :
    lane32 (a &&& b) i = lane32 a i &&& lane32 b i := by ext k hk; simp [lane32]

private theorem shl10_mask32_eq (w : BitVec 32) :
    (w <<< 10) &&& 0x03ffffff#32 = (w <<< 10) &&& (0x0000ffff#32 <<< 10) := by
  ext k hk; simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft]
  by_cases h10 : k < 10
  · simp [h10]
  · simp only [h10]
    rcases (show k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨
        k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨
        k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem ser10_compress_eq (vn : BitVec 128) :
    (simdTrn1_8h
      (simdUshr4s (simdSqdmulh4s (simdAdd4s
        (simdShl4s (simdAdd8h (simdCmltZero8h vn &&& dup8x16 3329#16) vn) 10 &&&
          5316911905149440998477757220690853887#128)
        (dup4x32 1664#32)) (dup4x32 10321340#32)) 4)
      (simdUshr4s (simdSqdmulh4s (simdAdd4s
        (simdUshr4s (simdAdd8h (simdCmltZero8h vn &&& dup8x16 3329#16) vn) 6 &&&
          dup4x32 67107840#32)
        (dup4x32 1664#32)) (dup4x32 10321340#32)) 4) &&&
      5311800737928130741176962285842662399#128) = neonCompress8h 10 vn := by
  have hu : simdAdd8h (simdCmltZero8h vn &&& dup8x16 3329#16) vn =
      simdAdd8h vn (simdCmltZero8h vn &&& dup8x16 3329#16) := by
    apply ext_lane16; intro i; simp [BitVec.add_comm]
  have hm32 : (5316911905149440998477757220690853887#128 : BitVec 128) = dup4x32 0x03ffffff#32 := rfl
  have hm16 : (5311800737928130741176962285842662399#128 : BitVec 128) =
      dup8x16 (BitVec.ofNat 16 ((1 <<< 10) - 1)) := rfl
  have hd10 : dup4x32 10321340#32 =
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack4x32 (fun _ => 10321340#32) := by
    apply ext_lane32; intro k; simp
  rw [hu, hm32, hm16]; dsimp only [neonCompress8h]
  refine congrArg (· &&& _) (congrArg₂ simdTrn1_8h ?_ ?_)
  · apply ext_lane32; intro k; simp only [Ntt768SimdBase.lane32_simdUshr4s,
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32_pack4x32]
    refine congrArg (fun w : BitVec 32 => w >>> (4 : Nat))
      (congrArg (fun x => lane32 x k) (congrArg₂ simdSqdmulh4s ?_ hd10))
    apply ext_lane32; intro j; simp [lane32_and_eq, shl10_mask32_eq]
  · apply ext_lane32; intro k; simp only [Ntt768SimdBase.lane32_simdUshr4s,
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32_pack4x32]
    refine congrArg (fun w : BitVec 32 => w >>> (4 : Nat))
      (congrArg (fun x => lane32 x k) (congrArg₂ simdSqdmulh4s ?_ hd10))
    apply ext_lane32; intro j
    have hc67 : (67107840#32 : BitVec 32) = 0x0000ffff#32 <<< 10 := rfl
    simp [lane32_and_eq, hc67]

private theorem ser10_mix_eq (vn : BitVec 128) :
    let c := neonCompress8h 10 vn
    let mixt := simdSli4s (simdTrn1_8h c c) (simdTrn2_8h c c) 10
    simdSli2d (simdTrn1_4s mixt mixt) (simdTrn2_4s mixt mixt) 20 =
      neonSerialize10Mix (neonCompress8h 10 vn) := by
  dsimp only [neonSerialize10Mix]
  rw [show neonCompress8h 10 vn &&& dup8x16 0x03ff#16 = neonCompress8h 10 vn by
    apply ext_lane16; intro i
    rw [neonCompress8h, show BitVec.ofNat 16 ((1 <<< 10) - 1) = 0x03ff#16 from rfl]
    simp [BitVec.and_assoc]]

private theorem leBytes32_trunc32_eq_unpack32 (m : BitVec 128) :
    leBytes32 (BitVec.truncate 32 m) = unpack32 ((lane64 m 0).truncate 32) := by
  rw [show BitVec.truncate 32 m = (lane64 m 0).truncate 32 by ext k hk; simp [lane64]; omega]; rfl

private theorem trunc8_zext128_eq (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 128 b) = b := by ext k hk; simp

private theorem ptsTo_ser10_merge20 (slotBase : BitVec 64) (c0 c1 : BitVec 128) :
    let m0 := neonSerialize10Mix c0; let m1 := neonSerialize10Mix c1
    (ptsTo slotBase .full (leBytes32 (BitVec.truncate 32 m0)) ∗
     ptsTo (slotBase + 4#64) .full [BitVec.truncate 8 (BitVec.zeroExtend 128 (lane8 m0 4))] ∗
     ptsTo (slotBase + 5#64) .full (leBytes32 (BitVec.truncate 32 (simdExt16b m0 m0 8))) ∗
     ptsTo (slotBase + 9#64) .full [BitVec.truncate 8 (BitVec.zeroExtend 128 (lane8 m0 12))] ∗
     ptsTo (slotBase + 10#64) .full (leBytes32 (BitVec.truncate 32 m1)) ∗
     ptsTo (slotBase + 14#64) .full [BitVec.truncate 8 (BitVec.zeroExtend 128 (lane8 m1 4))] ∗
     ptsTo (slotBase + 15#64) .full (leBytes32 (BitVec.truncate 32 (simdExt16b m1 m1 8))) ∗
     ptsTo (slotBase + 19#64) .full [BitVec.truncate 8 (BitVec.zeroExtend 128 (lane8 m1 12))]) =
    ptsTo slotBase .full (neonSerialize10Bytes c0 c1) := by
  intro m0 m1; simp only [leBytes32_trunc32_eq_unpack32, trunc8_zext128_eq]
  dsimp only [neonSerialize10Bytes, neonSerialize10Half]
  change _ = ptsTo slotBase .full
    (((unpack32 ((lane64 m0 0).truncate 32) ++ [lane8 m0 4]) ++
      unpack32 ((lane64 (simdExt16b m0 m0 8) 0).truncate 32) ++ [lane8 m0 12]) ++
     ((unpack32 ((lane64 m1 0).truncate 32) ++ [lane8 m1 4]) ++
      unpack32 ((lane64 (simdExt16b m1 m1 8) 0).truncate 32) ++ [lane8 m1 12]))
  simp only [List.append_assoc]
  rw [Carbon.ptsTo_append (by simp [unpack32]),
    show BitVec.ofNat 64 (unpack32 ((lane64 m0 0).truncate 32)).length = 4#64 from rfl,
    Carbon.ptsTo_append (by simp [unpack32]),
    show slotBase + 4#64 + BitVec.ofNat 64 [lane8 m0 4].length = slotBase + 5#64 by rw [BitVec.add_assoc]; rfl,
    Carbon.ptsTo_append (by simp [unpack32]),
    show slotBase + 5#64 + BitVec.ofNat 64 (unpack32 ((lane64 (simdExt16b m0 m0 8) 0).truncate 32)).length =
      slotBase + 9#64 by rw [BitVec.add_assoc]; rfl,
    Carbon.ptsTo_append (by simp [unpack32]),
    show slotBase + 9#64 + BitVec.ofNat 64 [lane8 m0 12].length = slotBase + 10#64 by rw [BitVec.add_assoc]; rfl,
    Carbon.ptsTo_append (by simp [unpack32]),
    show slotBase + 10#64 + BitVec.ofNat 64 (unpack32 ((lane64 m1 0).truncate 32)).length =
      slotBase + 14#64 by rw [BitVec.add_assoc]; rfl,
    Carbon.ptsTo_append (by simp [unpack32]),
    show slotBase + 14#64 + BitVec.ofNat 64 [lane8 m1 4].length = slotBase + 15#64 by rw [BitVec.add_assoc]; rfl,
    Carbon.ptsTo_append (by simp [unpack32]),
    show slotBase + 15#64 + BitVec.ofNat 64 (unpack32 ((lane64 (simdExt16b m1 m1 8) 0).truncate 32)).length =
      slotBase + 19#64 by rw [BitVec.add_assoc]; rfl]

theorem ser10PolyLocal_eq_compressAndEncode {Bu : Int} {u : Poly16} {f : Poly}
    (hBu : Bu < 3329) (hbnd : PolyBounded16 Bu u) (hrep : PolyRepresents u f) :
    ser10PolyLocal u = compressAndEncode 10 f := by
  rw [ser10PolyLocal, compressAndEncode_eq_flatten_chunks 10 (by decide) f]
  apply congrArg List.flatten; apply List.map_congr_left; intro c hc
  have hc16 : c < 16 := List.mem_range.mp hc
  rw [ser10ChunkLocal, neonSerialize10Bytes_eq,
    byteEncodeChunkVec_eq_append_half, byteEncodeChunk_eq_append_half]
  have hmap_getD : ∀ idx : Nat, (f.map (compressCoeff 10)).getD idx 0 =
      compressCoeff 10 (f.getD idx 0) := fun idx => by
    by_cases hlt : idx < f.size; · simp [Array.getD, hlt]
    · simp only [Array.getD, Array.size_map, hlt, ↓reduceDIte]; decide
  have hlane : ∀ (v : Nat) (hv : v < 32) (j : Fin 8),
      lane16 (neonCompress8h 10 (PolyVec128 u ⟨v, hv⟩)) j =
        BitVec.ofNat 16 ((f.map (compressCoeff 10)).getD (8 * v + j.val) 0) := by
    intro v hv j; have hidx : 8 * v + j.val < 256 := by omega
    rw [lane16_neonCompress8h (by decide) (by decide),
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane16_polyVec128, hmap_getD]
    have h_u := hbnd.2 (8 * v + j.val) hidx; have h_r := hrep.2 (8 * v + j.val) hidx
    have hlo : -3329 ≤ (u.getD (8 * v + j.val) 0#16).toInt := by omega
    have hhi : (u.getD (8 * v + j.val) 0#16).toInt < 3329 := by omega
    have hnat := neonCompressLane16_of_mod (d := 10) (by decide) hlo hhi h_r
    have hlt2 := (neonCompressLane16_spec (d := 10) (by decide) hlo hhi).2
    apply BitVec.eq_of_toNat_eq; rw [hnat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega
  apply congrArg₂ List.append
  · apply congrArg (byteEncodeHalf 10); funext j
    have h0 : 8 * (2 * (c % 16)) + j.val = 16 * c + j.val := by rw [Nat.mod_eq_of_lt hc16]; omega
    simpa [h0] using hlane (2 * (c % 16)) (by omega) j
  · apply congrArg (byteEncodeHalf 10); funext j
    have h1 : 8 * (2 * (c % 16) + 1) + j.val = 16 * c + (8 + j.val) := by
      rw [Nat.mod_eq_of_lt hc16]; omega
    simpa [h1] using hlane (2 * (c % 16) + 1) (by omega) j

private def pairSlots32 (u : Poly16) (inPtr : BitVec 64) (c : Nat) : Nat → SepProp
  | 0 => Carbon.emp
  | n + 1 =>
    ptsTo (inPtr + BitVec.ofNat 64 (32 * c)) .full
      (leBytes128 (PolyVec128 u ⟨2 * (c % 16), by omega⟩) ++
       leBytes128 (PolyVec128 u ⟨2 * (c % 16) + 1, by omega⟩)) ∗ pairSlots32 u inPtr (c + 1) n

private def outSlots20 (u : Poly16) (outBase : BitVec 64) (c : Nat) : Nat → SepProp
  | 0 => Carbon.emp
  | n + 1 => ptsTo (outBase + BitVec.ofNat 64 (20 * c)) .full (ser10ChunkLocal u c) ∗
    outSlots20 u outBase (c + 1) n

private def uninitSlots20 (outBase : BitVec 64) (c : Nat) : Nat → SepProp
  | 0 => Carbon.emp
  | n + 1 => ptsToUninit (outBase + BitVec.ofNat 64 (20 * c)) 20 ∗ uninitSlots20 outBase (c + 1) n

private theorem poly16ToBytes_eq_vecs128 (u : Poly16) :
    poly16ToBytes u = vecs128BytesFrom (PolyVec128 u) 0 32 := by
  dsimp only [poly16ToBytes, Decaps768Defs.vec32ToBytes, List.finRange, List.ofFn, Fin.foldr,
    Fin.foldr.loop, List.map, List.flatten, vecs128BytesFrom]
  simp only [List.append_nil]
  rfl

private theorem polyBytes_eq_pairSlots32 (u : Poly16) (inPtr : BitVec 64) :
    ptsTo inPtr .full (poly16ToBytes u) = pairSlots32 u inPtr 0 16 := by
  have hstep : ∀ (c n : Nat), c + n ≤ 16 →
      ptsTo (inPtr + BitVec.ofNat 64 (32 * c)) .full
        (vecs128BytesFrom (PolyVec128 u) (2 * c) (2 * n)) = pairSlots32 u inPtr c n := by
    intro c n; induction n generalizing c with
    | zero => intro _; simp [vecs128BytesFrom, pairSlots32]
    | succ m ih =>
      intro hcm; have hc16 : c < 16 := by omega
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, vecs128BytesFrom, vecs128BytesFrom,
        ← List.append_assoc, Carbon.ptsTo_append (by simp [vecs128BytesFrom_length]; omega)]
      have hf0 : (⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * (c % 16), by omega⟩ := by
        ext; simp [Nat.mod_eq_of_lt hc16, Nat.mod_eq_of_lt (show 2 * c < 32 by omega)]
      have hf1 : (⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * (c % 16) + 1, by omega⟩ := by
        ext; simp [Nat.mod_eq_of_lt hc16, Nat.mod_eq_of_lt (show 2 * c + 1 < 32 by omega)]
      rw [show (leBytes128 (PolyVec128 u ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩) ++
          leBytes128 (PolyVec128 u ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩)).length = 32 from rfl,
        add_off_bv64 inPtr (32 * c) 32 (32 * (c + 1)) (by omega), hf0, hf1,
        show 2 * c + 1 + 1 = 2 * (c + 1) by omega, ih (c + 1) (by omega), pairSlots32]
  rw [poly16ToBytes_eq_vecs128]
  simpa using hstep 0 16 (by decide)

section OutSlotsIrred
attribute [local irreducible] ser10ChunkLocal

private theorem outSlots20_eq_ptsTo (u : Poly16) (outBase : BitVec 64) :
    outSlots20 u outBase 0 16 = ptsTo outBase .full (ser10PolyLocal u) := by
  have hstep : ∀ (c n : Nat), c + n ≤ 16 →
      outSlots20 u outBase c n = ptsTo (outBase + BitVec.ofNat 64 (20 * c)) .full
        (((List.range n).map fun i => ser10ChunkLocal u (c + i)).flatten) := by
    intro c n; induction n generalizing c with
    | zero => intro _; simp [outSlots20]
    | succ m ih =>
      intro hcm; rw [outSlots20, ih (c + 1) (by omega)]
      have hl20 := ser10ChunkLocal_length u c
      have hlr : (((List.range m).map fun i => ser10ChunkLocal u (c + 1 + i)).flatten).length = 20 * m := by
        clear hcm ih; induction m with
        | zero => rfl
        | succ k ihk =>
          rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ihk,
            List.map_singleton, List.flatten_singleton, ser10ChunkLocal_length]
          omega
      have hcat : ptsTo (outBase + BitVec.ofNat 64 (20 * c)) .full
          (ser10ChunkLocal u c ++ ((List.range m).map fun i => ser10ChunkLocal u (c + 1 + i)).flatten) =
          (ptsTo (outBase + BitVec.ofNat 64 (20 * c)) .full (ser10ChunkLocal u c) ∗
           ptsTo (outBase + BitVec.ofNat 64 (20 * (c + 1))) .full
             (((List.range m).map fun i => ser10ChunkLocal u (c + 1 + i)).flatten)) := by
        rw [Carbon.ptsTo_append (by rw [hl20, hlr]; omega), hl20,
          add_off_bv64 outBase (20 * c) 20 (20 * (c + 1)) (by omega)]
      rw [← hcat]
      apply congrArg (ptsTo (outBase + BitVec.ofNat 64 (20 * c)) .full)
      rw [List.range_succ_eq_map, List.map_cons, List.flatten_cons, Nat.add_zero]
      apply congrArg₂ List.append rfl
      rw [List.map_map]
      have hfn : ((fun i => ser10ChunkLocal u (c + i)) ∘ Nat.succ) =
          fun i => ser10ChunkLocal u (c + 1 + i) := by funext i; dsimp; congr 1; omega
      rw [hfn]
  have h0 := hstep 0 16 (by decide)
  have hf0 : (fun i => ser10ChunkLocal u (0 + i)) = ser10ChunkLocal u := by funext i; simp
  rw [show BitVec.ofNat 64 (20 * 0) = 0#64 from rfl, BitVec.add_zero, hf0] at h0
  exact h0

end OutSlotsIrred

private theorem ptsToUninit_to_uninitSlots20 (outBase : BitVec 64) :
    ptsToUninit outBase 320 ⊢ uninitSlots20 outBase 0 16 := by
  have hstep : ∀ (c n : Nat), ptsToUninit (outBase + BitVec.ofNat 64 (20 * c)) (20 * n) ⊢
      uninitSlots20 outBase c n := by
    intro c n; induction n generalizing c with
    | zero => dsimp only [uninitSlots20, Nat.mul_zero]; sep_frame
    | succ m ih =>
      dsimp only [uninitSlots20]
      have hsplit : ptsToUninit (outBase + BitVec.ofNat 64 (20 * c)) (20 * (m + 1)) ⊢
          ptsToUninit (outBase + BitVec.ofNat 64 (20 * c)) 20 ∗
            ptsToUninit ((outBase + BitVec.ofNat 64 (20 * c)) + 20#64) (20 * m) := by
        rw [show 20 * (m + 1) = 20 + 20 * m by omega]; sep_frame
      rw [add_off_bv64 outBase (20 * c) 20 (20 * (c + 1)) (by omega)] at hsplit
      exact hsplit.trans (Carbon.sepConj_mono_right _ (ih (c + 1)))
  simpa using hstep 0 16

set_option maxHeartbeats 400000 in
private theorem step_ser10_iter {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {u : Poly16} {c : Nat} {rb : MachineRegs} {inPtr outBase : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (hc : c < 16)
    (hx8 : rb.x8 = BitVec.ofNat 64 (20 * c) - 320#64)
    (hx9 : rb.x9 = (inPtr + BitVec.ofNat 64 (32 * c)) + 16#64) (hx24 : rb.x24 = outBase)
    (hv5 : rb.simd.v5 = dup8x16 3329#16) (hv6 : rb.simd.v6 = dup4x32 0x03fffc00#32)
    (hv7 : rb.simd.v7 = dup4x32 1664#32) (hv16 : rb.simd.v16 = dup4x32 10321340#32)
    (hnext : c + 1 < 16 → ∀ rb1 : MachineRegs, rb1.sp = rb.sp →
      rb1.x8 = BitVec.ofNat 64 (20 * (c + 1)) - 320#64 →
      rb1.x9 = (inPtr + BitVec.ofNat 64 (32 * (c + 1))) + 16#64 →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x22 = rb.x22 ∧
        rb1.x23 = rb.x23 ∧ rb1.x24 = outBase ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧
        rb1.x29 = rb.x29 →
      rb1.simd.v5 = dup8x16 3329#16 ∧ rb1.simd.v6 = dup4x32 0x03fffc00#32 ∧
        rb1.simd.v7 = dup4x32 1664#32 ∧ rb1.simd.v16 = dup4x32 10321340#32 →
      Reaches onExit (plSub.atomAddr segB6c0.id + 0#64)
        (CodeAtomLoaded segB6c0 plSub ∗ regsOwn rb1 ∗
          ptsTo (inPtr + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (PolyVec128 u ⟨2 * (c % 16), by omega⟩) ++
             leBytes128 (PolyVec128 u ⟨2 * (c % 16) + 1, by omega⟩)) ∗
          ptsTo (outBase + BitVec.ofNat 64 (20 * c)) .full (ser10ChunkLocal u c) ∗ R) post)
    (hdone : c = 15 → ∀ rb1 : MachineRegs, rb1.sp = rb.sp →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x22 = rb.x22 ∧
        rb1.x23 = rb.x23 ∧ rb1.x24 = outBase ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧
        rb1.x29 = rb.x29 →
      Reaches onExit (plSub.atomAddr segB6c0.id + 0x100#64)
        (CodeAtomLoaded segB6c0 plSub ∗ regsOwn rb1 ∗
          ptsTo (inPtr + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (PolyVec128 u ⟨2 * (c % 16), by omega⟩) ++
             leBytes128 (PolyVec128 u ⟨2 * (c % 16) + 1, by omega⟩)) ∗
          ptsTo (outBase + BitVec.ofNat 64 (20 * c)) .full (ser10ChunkLocal u c) ∗ R) post) :
    Reaches onExit (plSub.atomAddr segB6c0.id + 0#64)
      (CodeAtomLoaded segB6c0 plSub ∗ regsOwn rb ∗
        ptsTo (inPtr + BitVec.ofNat 64 (32 * c)) .full
          (leBytes128 (PolyVec128 u ⟨2 * (c % 16), by omega⟩) ++
           leBytes128 (PolyVec128 u ⟨2 * (c % 16) + 1, by omega⟩)) ∗
        ptsToUninit (outBase + BitVec.ofNat 64 (20 * c)) 20 ∗ R) post := by
  generalize hv0_eq : PolyVec128 u ⟨2 * (c % 16), by omega⟩ = v0
  generalize hv1_eq : PolyVec128 u ⟨2 * (c % 16) + 1, by omega⟩ = v1
  generalize hslIn : inPtr + BitVec.ofNat 64 (32 * c) = slotIn at hx9 ⊢
  generalize hslOut : outBase + BitVec.ofNat 64 (20 * c) = slotBase
  have hslot : Add.add outBase (BitVec.ofNat 64 (20 * c) - 320#64) = slotBase - 320#64 := by
    subst hslOut
    change outBase + (BitVec.ofNat 64 (20 * c) - 320#64) = (outBase + BitVec.ofNat 64 (20 * c)) - 320#64
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hsplit : CodeAtomLoaded segB6c0 plSub ∗ regsOwn rb ∗
      ptsTo slotIn .full (leBytes128 v0 ++ leBytes128 v1) ∗ ptsToUninit slotBase 20 ∗ R ⊢
      CodeAtomLoaded segB6c0 plSub ∗ regsOwn rb ∗
        ptsTo slotIn .full (leBytes128 v0 ++ leBytes128 v1) ∗
        ptsToUninit slotBase 4 ∗ ptsToUninit (slotBase + 4#64) 1 ∗
        ptsToUninit (slotBase + 5#64) 4 ∗ ptsToUninit (slotBase + 9#64) 1 ∗
        ptsToUninit (slotBase + 10#64) 4 ∗ ptsToUninit (slotBase + 14#64) 1 ∗
        ptsToUninit (slotBase + 15#64) 4 ∗ ptsToUninit (slotBase + 19#64) 1 ∗ R := by sep_frame
  refine Reaches.mono_pre hsplit ?_
  rcases rb with ⟨_, _, _, _, _, _, _, _, x8, x9, _, _, _, _, _, _, _, _, _, x19, x20, x21, x22,
    x23, x24, x25, x26, _, _, x29, _, sp, _, _,
    ⟨_, _, _, _, _, sv5, sv6, sv7, _, _, _, _, _, _, _, _, sv16, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩
  dsimp only at hx8 hx9 hx24 hv5 hv6 hv7 hv16; subst hx8 hx9 hx24 hv5 hv6 hv7 hv16
  ntt768_chunk_steps (latch := false) to 0x08; rw [hslot]
  ntt768_chunk_steps (latch := false) to 0x8c; rw [ser10_compress_eq v0, ser10_compress_eq v1]
  ntt768_chunk_steps (latch := false) to 0xbc; rw [ser10_mix_eq v0, ser10_mix_eq v1]
  ntt768_chunk_steps (latch := false) to 0xfc
  have hm := ptsTo_ser10_merge20 slotBase (neonCompress8h 10 v0) (neonCompress8h 10 v1)
  dsimp only at hm
  rw [show neonSerialize10Bytes (neonCompress8h 10 v0) (neonCompress8h 10 v1) =
    ser10ChunkLocal u c by rw [← hv0_eq, ← hv1_eq]; rfl] at hm
  sym_branch hbr
  · apply let_regs; intro rb1
    have hc15 : c < 15 := by
      by_contra hge
      have hc_eq : c = 15 := by omega
      subst hc_eq; nomatch hbr
    have hx8' : rb1.x8 = BitVec.ofNat 64 (20 * (c + 1)) - 320#64 := by
      change (BitVec.ofNat 64 (20 * c) - 320#64) + 20#64 = BitVec.ofNat 64 (20 * (c + 1)) - 320#64
      rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨
          c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hx9' : rb1.x9 = (inPtr + BitVec.ofNat 64 (32 * (c + 1))) + 16#64 := by
      change Add.add (slotIn + 16#64) 32#64 = (inPtr + BitVec.ofNat 64 (32 * (c + 1))) + 16#64
      subst hslIn; change ((inPtr + BitVec.ofNat 64 (32 * c)) + 16#64) + 32#64 = _
      rw [BitVec.add_assoc (inPtr + BitVec.ofNat 64 (32 * c)),
        show (16#64 : BitVec 64) + 32#64 = 32#64 + 16#64 from rfl,
        ← BitVec.add_assoc (inPtr + BitVec.ofNat 64 (32 * c)),
        add_off_bv64 inPtr (32 * c) 32 (32 * (c + 1)) (by omega)]
    refine Reaches.mono_pre ?_
      (hnext (by omega) rb1 rfl hx8' hx9'
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩)
    subst hslIn hslOut hv0_eq hv1_eq; rw [← hm]; sep_frame
  · apply let_regs; intro rb1
    have hc_eq : c = 15 := by
      rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨
          c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | rfl | nomatch hbr
    refine Reaches.mono_pre ?_ (hdone hc_eq rb1 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    subst hc_eq hslIn hslOut hv0_eq hv1_eq; rw [← hm]; sep_frame

private theorem step_ser10_loop {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {u : Poly16} {rb : MachineRegs} {inPtr outBase : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (rem c : Nat) (hsum : c + rem = 16) (hrem : 0 < rem)
    (hx8 : rb.x8 = BitVec.ofNat 64 (20 * c) - 320#64)
    (hx9 : rb.x9 = (inPtr + BitVec.ofNat 64 (32 * c)) + 16#64) (hx24 : rb.x24 = outBase)
    (hv5 : rb.simd.v5 = dup8x16 3329#16) (hv6 : rb.simd.v6 = dup4x32 0x03fffc00#32)
    (hv7 : rb.simd.v7 = dup4x32 1664#32) (hv16 : rb.simd.v16 = dup4x32 10321340#32)
    (hcont : ∀ rb1 : MachineRegs, rb1.sp = rb.sp →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x22 = rb.x22 ∧
        rb1.x23 = rb.x23 ∧ rb1.x24 = outBase ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧
        rb1.x29 = rb.x29 →
      Reaches onExit (plSub.atomAddr segB6c0.id + 0x100#64)
        (CodeAtomLoaded segB6c0 plSub ∗ regsOwn rb1 ∗
          pairSlots32 u inPtr c rem ∗ outSlots20 u outBase c rem ∗ R) post) :
    Reaches onExit (plSub.atomAddr segB6c0.id + 0#64)
      (CodeAtomLoaded segB6c0 plSub ∗ regsOwn rb ∗
        pairSlots32 u inPtr c rem ∗ uninitSlots20 outBase c rem ∗ R) post := by
  induction rem generalizing c rb R with
  | zero => omega
  | succ m ih =>
    dsimp only [pairSlots32, uninitSlots20]; apply Reaches.mono_pre; swap
    refine step_ser10_iter (u := u)
      (R := pairSlots32 u inPtr (c + 1) m ∗ uninitSlots20 outBase (c + 1) m ∗ R)
      (by omega) hx8 hx9 hx24 hv5 hv6 hv7 hv16 ?_ ?_
    rotate_right 1; · sep_frame
    · intro hm_pos rb1 hsp1 hx8' hx9' hgpr1 hv1; apply Reaches.mono_pre; swap
      refine ih (R := ptsTo (inPtr + BitVec.ofNat 64 (32 * c)) .full
          (leBytes128 (PolyVec128 u ⟨2 * (c % 16), by omega⟩) ++
           leBytes128 (PolyVec128 u ⟨2 * (c % 16) + 1, by omega⟩)) ∗
          ptsTo (outBase + BitVec.ofNat 64 (20 * c)) .full (ser10ChunkLocal u c) ∗ R)
        (c + 1) (by omega) (by omega) hx8' hx9' hgpr1.2.2.2.2.2.1 hv1.1 hv1.2.1 hv1.2.2.1 hv1.2.2.2 ?_
      swap; · sep_frame
      intro rb2 hsp2 hgpr2
      refine Reaches.mono_pre ?_
        (hcont rb2 (hsp2.trans hsp1)
          ⟨hgpr2.1.trans hgpr1.1, hgpr2.2.1.trans hgpr1.2.1, hgpr2.2.2.1.trans hgpr1.2.2.1,
           hgpr2.2.2.2.1.trans hgpr1.2.2.2.1, hgpr2.2.2.2.2.1.trans hgpr1.2.2.2.2.1,
           hgpr2.2.2.2.2.2.1, hgpr2.2.2.2.2.2.2.1.trans hgpr1.2.2.2.2.2.2.1,
           hgpr2.2.2.2.2.2.2.2.1.trans hgpr1.2.2.2.2.2.2.2.1,
           hgpr2.2.2.2.2.2.2.2.2.trans hgpr1.2.2.2.2.2.2.2.2⟩)
      dsimp only [pairSlots32, outSlots20]; sep_frame
    · intro hc15 rb1 hsp1 hgpr1
      have hm0 : m = 0 := by omega
      subst hm0; refine Reaches.mono_pre ?_ (hcont rb1 hsp1 hgpr1)
      dsimp only [pairSlots32, outSlots20]; sep_frame

set_option maxRecDepth 4096 in
theorem step_reencU_ser10_poly {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {u : Poly16} (rb : MachineRegs) {inPtr outBase : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hx8 : rb.x8 = (-320#64 : BitVec 64))
    (hx9 : rb.x9 = inPtr + 16#64) (hx24 : rb.x24 = outBase)
    (hv5 : rb.simd.v5 = dup8x16 3329#16) (hv6 : rb.simd.v6 = dup4x32 0x03fffc00#32)
    (hv7 : rb.simd.v7 = dup4x32 1664#32) (hv16 : rb.simd.v16 = dup4x32 10321340#32)
    (hcont : ∀ rb1 : MachineRegs, rb1.sp = rb.sp →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x22 = rb.x22 ∧
        rb1.x23 = rb.x23 ∧ rb1.x24 = outBase ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧
        rb1.x29 = rb.x29 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xb7c0#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rb1 ∗
          ptsTo inPtr .full (poly16ToBytes u) ∗
          ptsTo outBase .full (ser10PolyLocal u) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xb6c0#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo inPtr .full (poly16ToBytes u) ∗
        ptsToUninit outBase 320 ∗ R) post := by
  refine with_decaps_subAtom (len := 0x100) (endOff := 0xb7c0) segB6c0_sub rfl fun plSub exitSub => ?_
  have hx8_0 : rb.x8 = BitVec.ofNat 64 (20 * 0) - 320#64 := hx8
  have hx9_0 : rb.x9 = (inPtr + BitVec.ofNat 64 (32 * 0)) + 16#64 := by
    simpa [BitVec.add_zero] using hx9
  have hpre :
      CodeAtomLoaded segB6c0 plSub ∗ Decaps768SubReloc.keepLoadedCtx pl ∗
        regsOwn rb ∗ ptsTo inPtr .full (poly16ToBytes u) ∗ ptsToUninit outBase 320 ∗ R ⊢
      CodeAtomLoaded segB6c0 plSub ∗ regsOwn rb ∗ pairSlots32 u inPtr 0 16 ∗
        uninitSlots20 outBase 0 16 ∗ (Decaps768SubReloc.keepLoadedCtx pl ∗ R) := by
    rw [polyBytes_eq_pairSlots32 u inPtr]
    refine Entails.trans (Q := ptsToUninit outBase 320 ∗
        (CodeAtomLoaded segB6c0 plSub ∗ regsOwn rb ∗ pairSlots32 u inPtr 0 16 ∗
          (Decaps768SubReloc.keepLoadedCtx pl ∗ R))) (by sep_perm) ?_
    refine Entails.trans (Carbon.sepConj_mono_left _ (ptsToUninit_to_uninitSlots20 outBase)) ?_
    sep_perm
  refine Reaches.mono_pre hpre
    (step_ser10_loop (plSub := plSub) (u := u) 16 0 rfl (by decide)
      hx8_0 hx9_0 hx24 hv5 hv6 hv7 hv16 fun rb1 hsp1 hgpr1 => ?_)
  rw [← polyBytes_eq_pairSlots32 u inPtr, outSlots20_eq_ptsTo u outBase]
  refine exitSub _
    (regsOwn rb1 ∗ ptsTo inPtr .full (poly16ToBytes u) ∗ ptsTo outBase .full (ser10PolyLocal u) ∗ R)
    (by sep_perm) ?_
  exact hcont rb1 hsp1 hgpr1

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUSerBase
