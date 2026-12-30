/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress
import LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase

/-!
# Shared Memory Layouts & Pure NEON Chunk Bridges for `encapsulate2` (`LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs`)

Provides `.rodata` constant extraction, 16-pair polynomial stack slot predicates (`uninitPairSlots`,
`pairSlots`), `poly16ToBytes` ↔ `bytesToPoly16` round-trip bridges, and pure NEON vector bridges
for 12-bit chunk deserialization (`P1..P3`), 1-bit `msgPoly` decompression (`P4`), NTT basecase
16-lane chunk multiplication (`P5`), and `compress_4` + `serialize_4` (`P10`) (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs

open Arm64 (setSimdLane leBytes16 leBytes32 leBytes64 leBytes128 word16OfBytesLE word32OfBytesLE
  word64OfBytesLE word128OfBytesLE)
open AtomSep.Pure (leBytes128_length word128OfBytesLE_leBytes128 leBytes128_word128OfBytesLE)
open AtomSep (Dfrac SepProp Entails emp ptsTo ptsTo_append ptsTo_uninit_of_full
  ptsToUninit ptsToUninit_add ptsToUninit_zero sepConj_mono)
open AtomSep.ObjLink (LinkPlacement RODataAtomLoaded roDataAtomLoaded_noRelocs)
open CryptoGames.MLKEM (Poly16 bytesToBits byteDecodeRaw bytesToPoly16 decodeAndDecompress decompressCoeff
  neonBarrettReduce16 neonMontgomeryReduce16 neonMontgomeryMul16 neonPolyNttMul16
  zetasTimesMontgomeryR neonCompressSerialize4)
open LibsignalBinary.Generated.Crypto (
  cst16_off3b70Atom
  cst16_off3b80Atom
  cst16_off3b90Atom
  cst16_off3ba0Atom
  cst16_off3bb0Atom
  lanon_20fd3809e27370e8d94213001821c248_0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane8 lane16 lane32 lane64 pack8x16 pack4x32 pack2x64 pack16x8 dup8x16
  fin8_cases fin4_cases lane16_pack8x16 lane32_pack4x32 lane16_dup8x16 ext_lane16 ext_lane32
  PolyVec128 vec128ToPoly16 lane16_polyVec128 vec128ToPoly16_polyVec128
  polyVec128_bytesToPoly16 readLE getLsbD_readLE
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdSshl8h simdUshl8h simdSshlElem16 simdUshlElem16 simdCmeqZero8h simdTbl16b simdExt16b
  lane16_and lane16_simdSshl8h lane16_simdUshl8h
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (dup4x32)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (
  montZetaAt zetaTableAt zetasTimesMontgomeryR_getD
  zetaTableAt_eq_zetasTimesMontgomeryR zetaTableAt_ne_0x8000
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress (
  neonDecompress1_8h lane16_neonDecompress1_8h neonDecompress1Lane16_spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (simdAddv4h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow (
  neonSerialize4Lowt neonSerialize4Bytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase (
  decodeCoeff16 getLsbD_decodeCoeff16 decodeCoeff16_chunk_toNat_eq_byteDecodeRaw
)

/-! ## 1. `.rodata` Constant Vectors & `RODataAtomLoaded` Extraction -/

@[expose] def cst3b70Vec : BitVec 128 := 0x0b0a0a09080707060504040302010100#128
@[expose] def cst3b80Vec : BitVec 128 := 0xfff9fffafffbfffcfffdfffe00ff0000#128
@[expose] def cst3b90Vec : BitVec 128 := 0x01000100050405040302030207060706#128
@[expose] def cst3ba0Vec : BitVec 128 := 0x01000100010001000302030203020302#128
@[expose] def cst3bb0Vec : BitVec 128 := 0x000c000800040000000c000800040000#128

theorem roData_cst3b70 (pl : LinkPlacement) :
    RODataAtomLoaded cst16_off3b70Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off3b70Atom.id) .discarded (leBytes128 cst3b70Vec) := by
  have h : cst16_off3b70Atom.bytes = leBytes128 cst3b70Vec := by decide
  rw [← h]; exact roDataAtomLoaded_noRelocs

theorem roData_cst3b80 (pl : LinkPlacement) :
    RODataAtomLoaded cst16_off3b80Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off3b80Atom.id) .discarded (leBytes128 cst3b80Vec) := by
  have h : cst16_off3b80Atom.bytes = leBytes128 cst3b80Vec := by decide
  rw [← h]; exact roDataAtomLoaded_noRelocs

theorem roData_cst3b90 (pl : LinkPlacement) :
    RODataAtomLoaded cst16_off3b90Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off3b90Atom.id) .discarded (leBytes128 cst3b90Vec) := by
  have h : cst16_off3b90Atom.bytes = leBytes128 cst3b90Vec := by decide
  rw [← h]; exact roDataAtomLoaded_noRelocs

theorem roData_cst3ba0 (pl : LinkPlacement) :
    RODataAtomLoaded cst16_off3ba0Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off3ba0Atom.id) .discarded (leBytes128 cst3ba0Vec) := by
  have h : cst16_off3ba0Atom.bytes = leBytes128 cst3ba0Vec := by decide
  rw [← h]; exact roDataAtomLoaded_noRelocs

theorem roData_cst3bb0 (pl : LinkPlacement) :
    RODataAtomLoaded cst16_off3bb0Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off3bb0Atom.id) .discarded (leBytes128 cst3bb0Vec) := by
  have h : cst16_off3bb0Atom.bytes = leBytes128 cst3bb0Vec := by decide
  rw [← h]; exact roDataAtomLoaded_noRelocs

set_option maxRecDepth 4096 in
theorem roData_zetas (pl : LinkPlacement) :
    RODataAtomLoaded lanon_20fd3809e27370e8d94213001821c248_0Atom pl ⊢
      ptsTo (pl.atomAddr lanon_20fd3809e27370e8d94213001821c248_0Atom.id) .discarded
        lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes :=
  roDataAtomLoaded_noRelocs (hnorel := rfl) (hlen := rfl)

set_option maxRecDepth 4096 in
theorem zetas_atom_length :
    lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.length = 256 := rfl

set_option maxRecDepth 8192 in
private theorem zetas_read_u16_all :
    (List.range 128).all (fun k =>
      word16OfBytesLE
        (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (2 * k) 2) 0 ==
        montZetaAt k) = true := rfl

theorem zetas_read_u16 (k : Fin 128) :
    word16OfBytesLE
      (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (2 * k.val) 2) 0 =
      zetaTableAt k.val := by
  rw [zetaTableAt_eq_zetasTimesMontgomeryR k.isLt, zetasTimesMontgomeryR_getD k.isLt]
  exact beq_iff_eq.mp ((List.all_eq_true.mp zetas_read_u16_all) k.val (List.mem_range.mpr k.isLt))

theorem zetas_read_u16_ne_0x8000 (k : Nat) (hk : k < 128) :
    ((zetaTableAt k).zeroExtend 64).truncate 32 ≠ 0x8000#32 := by
  have hne : zetaTableAt k ≠ 0x8000#16 := zetaTableAt_ne_0x8000 hk
  intro hc
  apply hne
  have := congrArg (BitVec.truncate 16) hc
  simpa [BitVec.truncate_eq_setWidth] using this

/-! ## 2. Polynomial Stack Slot Predicates & `poly16ToBytes` Round-Trip -/

@[expose] def uninitPairSlots : Nat → BitVec 64 → SepProp
  | 0, _ => emp
  | n + 1, base =>
    ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗ uninitPairSlots n (base + 32#64)

@[expose] def pairSlots : Nat → BitVec 64 → (Nat → BitVec 128 × BitVec 128) → SepProp
  | 0, _, _ => emp
  | n + 1, base, f =>
    ptsTo base .full (leBytes128 (f 0).1) ∗
    ptsTo (base + 16#64) .full (leBytes128 (f 0).2) ∗
    pairSlots n (base + 32#64) (fun i => f (i + 1))

theorem ptsToUninit_eq_uninitPairSlots :
    ∀ (n : Nat) (base : BitVec 64), 32 * n ≤ 2 ^ 64 →
      ptsToUninit base (32 * n) = uninitPairSlots n base
  | 0, base, _ => by simp [uninitPairSlots]
  | n + 1, base, hbnd => by
    have hmul : 32 * (n + 1) = 16 + (16 + 32 * n) := by omega
    rw [hmul, ptsToUninit_add (m := 16) (n := 16 + 32 * n) (by omega),
        ptsToUninit_add (m := 16) (n := 32 * n) (by omega),
        show BitVec.ofNat 64 16 = 16#64 from rfl,
        show (base + 16#64) + 16#64 = base + 32#64 by rw [BitVec.add_assoc]; rfl,
        ptsToUninit_eq_uninitPairSlots n (base + 32#64) (by omega)]
    dsimp only [uninitPairSlots]

theorem pairSlots_congr :
    ∀ (n : Nat) (base : BitVec 64) {f g : Nat → BitVec 128 × BitVec 128},
      (∀ i < n, f i = g i) → pairSlots n base f = pairSlots n base g
  | 0, _, _, _, _ => rfl
  | n + 1, base, f, g, hfg => by
    dsimp only [pairSlots]
    rw [hfg 0 (by omega), pairSlots_congr n (base + 32#64) (fun i hi => hfg (i + 1) (by omega))]

@[expose] def pairSlotsBytes : Nat → (Nat → BitVec 128 × BitVec 128) → List (BitVec 8)
  | 0, _ => []
  | n + 1, f =>
    leBytes128 (f 0).1 ++ leBytes128 (f 0).2 ++ pairSlotsBytes n (fun i => f (i + 1))

@[simp] theorem pairSlotsBytes_length :
    ∀ (n : Nat) (f : Nat → BitVec 128 × BitVec 128),
      (pairSlotsBytes n f).length = 32 * n
  | 0, _ => rfl
  | n + 1, f => by
    simp [pairSlotsBytes, pairSlotsBytes_length n]; omega

theorem pairSlots_eq_ptsTo :
    ∀ (n : Nat) (base : BitVec 64) (f : Nat → BitVec 128 × BitVec 128),
      base.toNat + 32 * n ≤ 2 ^ 64 →
      pairSlots n base f = ptsTo base .full (pairSlotsBytes n f)
  | 0, base, _, _ => by simp [pairSlots, pairSlotsBytes]
  | n + 1, base, f, hva => by
    by_cases hn : n = 0
    · subst hn
      dsimp only [pairSlots, pairSlotsBytes]
      rw [List.append_nil, ptsTo_append (by simp), leBytes128_length, AtomSep.sepConj_emp]
    · have hb32 : (base + 32#64).toNat = base.toNat + 32 :=
        BitVec.toNat_add_of_lt (by change base.toNat + 32 < 2 ^ 64; omega)
      dsimp only [pairSlots, pairSlotsBytes]
      rw [pairSlots_eq_ptsTo n (base + 32#64) (fun i => f (i + 1)) (by omega)]
      have h2 : ptsTo (base + 16#64) .full (leBytes128 (f 0).2 ++ pairSlotsBytes n (fun i => f (i + 1))) =
          (ptsTo (base + 16#64) .full (leBytes128 (f 0).2) ∗
            ptsTo (base + 32#64) .full (pairSlotsBytes n (fun i => f (i + 1)))) := by
        rw [ptsTo_append (by simp; omega), leBytes128_length,
            show (base + 16#64) + BitVec.ofNat 64 16 = base + 32#64 by rw [BitVec.add_assoc]; rfl]
      have h1 : ptsTo base .full
          (leBytes128 (f 0).1 ++ (leBytes128 (f 0).2 ++ pairSlotsBytes n (fun i => f (i + 1)))) =
          (ptsTo base .full (leBytes128 (f 0).1) ∗
            ptsTo (base + 16#64) .full (leBytes128 (f 0).2 ++ pairSlotsBytes n (fun i => f (i + 1)))) := by
        rw [ptsTo_append (by simp; omega), leBytes128_length]
      rw [List.append_assoc, h1, h2]

theorem pairSlots_to_ptsToUninit (n : Nat) (base : BitVec 64)
    (f : Nat → BitVec 128 × BitVec 128) (hva : base.toNat + 32 * n ≤ 2 ^ 64) :
    pairSlots n base f ⊢ AtomSep.bupd (ptsToUninit base (32 * n)) := by
  rw [pairSlots_eq_ptsTo n base f hva]
  refine Entails.trans (ptsTo_uninit_of_full base (pairSlotsBytes n f)) ?_
  rw [pairSlotsBytes_length]
  exact Entails.rfl

@[expose] def poly16ToBytes (p : Poly16) : List (BitVec 8) :=
  pairSlotsBytes 16 (fun c => (PolyVec128 p ⟨(2 * c) % 32, by omega⟩,
                               PolyVec128 p ⟨(2 * c + 1) % 32, by omega⟩))

@[simp] theorem poly16ToBytes_length (p : Poly16) : (poly16ToBytes p).length = 512 :=
  pairSlotsBytes_length 16 _

private theorem pairSlotsBytes_slice16 :
    ∀ (n : Nat) (f : Nat → BitVec 128 × BitVec 128) (v : Nat), v < 2 * n →
      AtomSep.Pure.readSlice (pairSlotsBytes n f) (16 * v) 16 =
        leBytes128 (if v % 2 = 0 then (f (v / 2)).1 else (f (v / 2)).2)
  | 0, _, _, hv => by omega
  | n + 1, f, 0, _ => by
    dsimp only [pairSlotsBytes, AtomSep.Pure.readSlice]
    simp only [Nat.mul_zero, List.drop_zero, List.append_assoc]
    exact List.take_left' (by simp)
  | n + 1, f, 1, _ => by
    dsimp only [pairSlotsBytes, AtomSep.Pure.readSlice]
    rw [List.append_assoc, show 16 * 1 = (leBytes128 (f 0).1).length by simp,
        List.drop_left, List.take_append_of_le_length (by simp)]
    simp
  | n + 1, f, v + 2, hv => by
    dsimp only [pairSlotsBytes, AtomSep.Pure.readSlice]
    have h32 : (leBytes128 (f 0).1 ++ leBytes128 (f 0).2).length = 32 := by simp
    have hoff : 16 * (v + 2) = 32 + 16 * v := by omega
    rw [hoff, ← h32, List.drop_append, List.drop_eq_nil_of_le (by omega)]
    simp only [List.nil_append, Nat.add_sub_cancel_left]
    have ih := pairSlotsBytes_slice16 n (fun i => f (i + 1)) v (by omega)
    dsimp only [AtomSep.Pure.readSlice] at ih
    rw [ih]
    have hm : (v + 2) % 2 = v % 2 := by omega
    have hd : (v + 2) / 2 = v / 2 + 1 := by omega
    rw [hm, hd]

private theorem readLE8_eq_word64 (bs : List (BitVec 8)) (off : Nat) :
    readLE bs off 8 = word64OfBytesLE bs off := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_readLE bs off 8 k hk]
  have hk64 : k < 8 * 8 := hk
  simp only [hk64, ↓reduceIte]
  unfold word64OfBytesLE word32OfBytesLE
  rcases hdiv : k / 8 with _ | _ | _ | _ | _ | _ | _ | _ | q <;> try omega
  all_goals (
    try simp only [Nat.add_zero]
    repeat (rw [BitVec.getLsbD_append]; split <;> try omega)
    exact congrArg (bs.getD _ 0#8).getLsbD (by omega)
  )

theorem word128_eq_polyVec128 (bs : List (BitVec 8)) (vIdx : Fin 32) :
    word128OfBytesLE bs (16 * vIdx.val) = PolyVec128 (bytesToPoly16 bs) vIdx := by
  rw [polyVec128_bytesToPoly16, readLE8_eq_word64, readLE8_eq_word64]
  rfl

theorem readSlice16_word128 (bs : List (BitVec 8)) (off : Nat) (hbnd : off + 16 ≤ bs.length) :
    word128OfBytesLE (AtomSep.Pure.readSlice bs off 16) 0 = word128OfBytesLE bs off := by
  have _ := hbnd
  have hget : ∀ j < 16, (AtomSep.Pure.readSlice bs off 16).getD j 0#8 = bs.getD (off + j) 0#8 := by
    intro j hj
    simp [AtomSep.Pure.readSlice, List.getD_eq_getElem?_getD, hj]
  dsimp only [word128OfBytesLE, word64OfBytesLE, word32OfBytesLE]
  simp only [Nat.zero_add]
  repeat first
    | rw [hget 0 (by decide)] | rw [hget 1 (by decide)] | rw [hget 2 (by decide)] | rw [hget 3 (by decide)]
    | rw [hget 4 (by decide)] | rw [hget 5 (by decide)] | rw [hget 6 (by decide)] | rw [hget 7 (by decide)]
    | rw [hget 8 (by decide)] | rw [hget 9 (by decide)] | rw [hget 10 (by decide)] | rw [hget 11 (by decide)]
    | rw [hget 12 (by decide)] | rw [hget 13 (by decide)] | rw [hget 14 (by decide)] | rw [hget 15 (by decide)]
  simp only [Nat.add_zero, Nat.add_assoc]

theorem readSlice32_pair_polyVec128 (bs : List (BitVec 8)) (baseOff c : Nat) (hc : c < 16)
    (hbnd : baseOff + 512 ≤ bs.length) :
    let sl := AtomSep.Pure.readSlice bs (baseOff + 32 * c) 32
    let p := bytesToPoly16 (AtomSep.Pure.readSlice bs baseOff 512)
    word128OfBytesLE sl 0 = PolyVec128 p ⟨2 * c, by omega⟩ ∧
    word128OfBytesLE sl 16 = PolyVec128 p ⟨2 * c + 1, by omega⟩ := by
  have _ := hbnd
  dsimp only
  have hsl0 : word128OfBytesLE (AtomSep.Pure.readSlice bs (baseOff + 32 * c) 32) 0 =
      word128OfBytesLE (AtomSep.Pure.readSlice bs baseOff 512) (16 * (2 * c)) := by
    have hget : ∀ j < 16,
        (AtomSep.Pure.readSlice bs (baseOff + 32 * c) 32).getD j 0#8 =
        (AtomSep.Pure.readSlice bs baseOff 512).getD (16 * (2 * c) + j) 0#8 := by
      intro j hj
      simp [AtomSep.Pure.readSlice, List.getD_eq_getElem?_getD,
        show j < 32 by omega, show 16 * (2 * c) + j < 512 by omega,
        show baseOff + 32 * c + j = baseOff + (16 * (2 * c) + j) by omega]
    dsimp only [word128OfBytesLE, word64OfBytesLE, word32OfBytesLE]
    simp only [Nat.zero_add]
    repeat first
      | rw [hget 0 (by decide)] | rw [hget 1 (by decide)] | rw [hget 2 (by decide)] | rw [hget 3 (by decide)]
      | rw [hget 4 (by decide)] | rw [hget 5 (by decide)] | rw [hget 6 (by decide)] | rw [hget 7 (by decide)]
      | rw [hget 8 (by decide)] | rw [hget 9 (by decide)] | rw [hget 10 (by decide)] | rw [hget 11 (by decide)]
      | rw [hget 12 (by decide)] | rw [hget 13 (by decide)] | rw [hget 14 (by decide)] | rw [hget 15 (by decide)]
    simp only [Nat.add_zero]
  have hsl1 : word128OfBytesLE (AtomSep.Pure.readSlice bs (baseOff + 32 * c) 32) 16 =
      word128OfBytesLE (AtomSep.Pure.readSlice bs baseOff 512) (16 * (2 * c + 1)) := by
    have hget : ∀ j < 16,
        (AtomSep.Pure.readSlice bs (baseOff + 32 * c) 32).getD (16 + j) 0#8 =
        (AtomSep.Pure.readSlice bs baseOff 512).getD (16 * (2 * c + 1) + j) 0#8 := by
      intro j hj
      simp [AtomSep.Pure.readSlice, List.getD_eq_getElem?_getD,
        show 16 + j < 32 by omega, show 16 * (2 * c + 1) + j < 512 by omega,
        show baseOff + 32 * c + (16 + j) = baseOff + (16 * (2 * c + 1) + j) by omega]
    dsimp only [word128OfBytesLE, word64OfBytesLE, word32OfBytesLE]
    rw [show 16 + 8 + 4 + 3 = 16 + 15 from rfl, hget 15 (by decide),
        show 16 + 8 + 4 + 2 = 16 + 14 from rfl, hget 14 (by decide),
        show 16 + 8 + 4 + 1 = 16 + 13 from rfl, hget 13 (by decide),
        show 16 + 8 + 4 = 16 + 12 from rfl, hget 12 (by decide),
        show 16 + 8 + 3 = 16 + 11 from rfl, hget 11 (by decide),
        show 16 + 8 + 2 = 16 + 10 from rfl, hget 10 (by decide),
        show 16 + 8 + 1 = 16 + 9 from rfl, hget 9 (by decide),
        hget 8 (by decide),
        show 16 + 4 + 3 = 16 + 7 from rfl, hget 7 (by decide),
        show 16 + 4 + 2 = 16 + 6 from rfl, hget 6 (by decide),
        show 16 + 4 + 1 = 16 + 5 from rfl, hget 5 (by decide),
        hget 4 (by decide),
        hget 3 (by decide), hget 2 (by decide), hget 1 (by decide),
        show (16 : Nat) = 16 + 0 from rfl, hget 0 (by decide)]
    simp only [Nat.add_zero, Nat.add_assoc]
  exact ⟨hsl0.trans (word128_eq_polyVec128 _ ⟨2 * c, by omega⟩),
         hsl1.trans (word128_eq_polyVec128 _ ⟨2 * c + 1, by omega⟩)⟩

theorem polyVec128_bytesToPoly16_poly16ToBytes (p : Poly16) (vIdx : Fin 32) :
    PolyVec128 (bytesToPoly16 (poly16ToBytes p)) vIdx = PolyVec128 p vIdx := by
  rw [← word128_eq_polyVec128, ← readSlice16_word128 _ _ (by simp; omega)]
  unfold poly16ToBytes
  rw [pairSlotsBytes_slice16 16 _ vIdx.val (by omega)]
  by_cases he : vIdx.val % 2 = 0
  · simp only [he, ↓reduceIte, word128OfBytesLE_leBytes128]
    congr 1; ext; dsimp only; omega
  · simp only [he, ↓reduceIte, word128OfBytesLE_leBytes128]
    congr 1; ext; dsimp only; omega

private theorem bytesToPoly16_size (bs : List (BitVec 8)) : (bytesToPoly16 bs).size = 256 := by
  simp [bytesToPoly16]

theorem bytesToPoly16_poly16ToBytes {p : Poly16} (hp : p.size = 256) :
    bytesToPoly16 (poly16ToBytes p) = p :=
  (vec128ToPoly16_polyVec128 (bytesToPoly16_size _)).symm.trans
    ((congrArg vec128ToPoly16 (funext (polyVec128_bytesToPoly16_poly16ToBytes p))).trans
      (vec128ToPoly16_polyVec128 hp))

theorem ptsTo512_eq_pairSlots16 (base : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 512) (hva : base.toNat + 512 ≤ 2 ^ 64) :
    ptsTo base .full bs =
      pairSlots 16 base (fun c =>
        (PolyVec128 (bytesToPoly16 bs) ⟨(2 * c) % 32, by omega⟩,
         PolyVec128 (bytesToPoly16 bs) ⟨(2 * c + 1) % 32, by omega⟩)) := by
  rw [pairSlots_eq_ptsTo 16 base _ hva]
  congr 1
  apply List.ext_getElem
  · simp [hlen]
  · intro idx h1 h2
    have hv : idx / 16 < 32 := by omega
    have hr : idx % 16 < 16 := by omega
    have hsl := pairSlotsBytes_slice16 16
      (fun c => (PolyVec128 (bytesToPoly16 bs) ⟨(2 * c) % 32, by omega⟩,
                 PolyVec128 (bytesToPoly16 bs) ⟨(2 * c + 1) % 32, by omega⟩))
      (idx / 16) hv
    have hv_eq : (if (idx / 16) % 2 = 0
        then PolyVec128 (bytesToPoly16 bs) ⟨(2 * ((idx / 16) / 2)) % 32, by omega⟩
        else PolyVec128 (bytesToPoly16 bs) ⟨(2 * ((idx / 16) / 2) + 1) % 32, by omega⟩) =
        PolyVec128 (bytesToPoly16 bs) ⟨idx / 16, hv⟩ := by
      by_cases he : (idx / 16) % 2 = 0 <;> simp only [he, ↓reduceIte] <;>
        (congr 1; ext; dsimp only; omega)
    rw [hv_eq, ← word128_eq_polyVec128] at hsl
    dsimp only at hsl
    have hlen_sl : (AtomSep.Pure.readSlice bs (16 * (idx / 16)) 16).length = 16 :=
      AtomSep.Pure.readSlice_length (by omega)
    have hle : leBytes128 (word128OfBytesLE bs (16 * (idx / 16))) =
        AtomSep.Pure.readSlice bs (16 * (idx / 16)) 16 := by
      rw [← readSlice16_word128 bs (16 * (idx / 16)) (by omega),
          leBytes128_word128OfBytesLE (by omega), List.drop_zero]
      exact List.take_of_length_le (by omega)
    rw [hle] at hsl
    have hget := congrArg (fun l : List (BitVec 8) => l.getD (idx % 16) 0#8) hsl.symm
    simp only [AtomSep.Pure.readSlice, List.getD_eq_getElem?_getD, List.getElem?_take,
      List.getElem?_drop, hr, ↓reduceIte, show 16 * (idx / 16) + idx % 16 = idx by omega] at hget
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hget
    exact hget

/-! ## 3. Pure NEON Vector Bridges (`P1..P3`, `P4`, `P5`, `P6..P7`, `P10`) -/

@[expose] def deser12HalfVec (w64 : BitVec 64) (w32 : BitVec 32) : BitVec 128 :=
  let raw := setSimdLane (w64.zeroExtend 128) 32 2 (w32.zeroExtend 128)
  let shuf := simdTbl16b raw cst3b70Vec
  simdUshl8h shuf (dup4x32 0xfffc0000#32) &&& dup8x16 0x0fff#16

private theorem lane8_setSimdLane_12 (w64 : BitVec 64) (w32 : BitVec 32) (j : Fin 16) :
    lane8 (setSimdLane (w64.zeroExtend 128) 32 2 (w32.zeroExtend 128)) j =
      if j.val < 8 then (w64 >>> (8 * j.val)).truncate 8
      else if j.val < 12 then (w32 >>> (8 * (j.val - 8))).truncate 8
      else 0#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  dsimp only [setSimdLane, lane8]
  rw [show ((1#128 <<< 32) - 1#128) = 0xffffffff#128 from rfl, BitVec.getLsbD_extractLsb']
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    Ntt768SimdBase.mask32_getLsbD, hk, decide_true, Bool.true_and]
  have h128 : 8 * j.val + k < 128 := by omega
  by_cases hj8 : j.val < 8
  · have h64 : 8 * j.val + k < 64 := by omega
    simp [hj8, BitVec.getLsbD_ushiftRight, hk, h64, h128]
  · by_cases hj12 : j.val < 12
    · have hge64 : ¬ (8 * j.val + k < 64) := by omega
      have hidx : 8 * j.val + k - 64 = 8 * (j.val - 8) + k := by omega
      have hlt32 : 8 * (j.val - 8) + k < 32 := by omega
      have hlt128 : 8 * (j.val - 8) + k < 128 := by omega
      simp [hj8, hj12, hk, h128, hge64, hidx, hlt32, hlt128,
        BitVec.getLsbD_of_ge w64 (8 * j.val + k) (by omega)]
    · have hge64 : ¬ (8 * j.val + k < 64) := by omega
      have hge32 : ¬ (8 * j.val + k - 64 < 32) := by omega
      simp [hj8, hj12, h128, hge64, hge32, BitVec.getLsbD_of_ge w64 (8 * j.val + k) (by omega)]

private theorem lane8_pack16x8 (f : Fin 16 → BitVec 8) (idx : Fin 16) :
    lane8 (pack16x8 f) idx = f idx := by
  rcases idx with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n, hn⟩ <;> try omega
  all_goals (
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    unfold pack16x8 lane8; rw [BitVec.getLsbD_extractLsb']
    simp only [hk, decide_true, Bool.true_and]
    repeat (rw [BitVec.getLsbD_append]; split <;> try omega)
    exact congrArg (f _).getLsbD (by omega)
  )

private theorem lane16_pair_lane8 (v : BitVec 128) (m : Fin 8) :
    lane16 v m = (lane8 v ⟨2 * m.val + 1, by omega⟩) ++ (lane8 v ⟨2 * m.val, by omega⟩) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  unfold lane16 lane8
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  by_cases hk8 : k < 8
  · simp only [hk, hk8, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
    exact congrArg v.getLsbD (by omega)
  · have hsub8 : k - 8 < 8 := by omega
    simp only [hk, hk8, ↓reduceIte, BitVec.getLsbD_extractLsb', hsub8, decide_true, Bool.true_and]
    exact congrArg v.getLsbD (by omega)

private theorem deser12HalfVec_eq_decodeCoeff16 (bs12 : List (BitVec 8)) (hlen : bs12.length = 12) :
    deser12HalfVec (word64OfBytesLE bs12 0) (word32OfBytesLE bs12 8) =
      pack8x16 (fun i => decodeCoeff16 12 bs12 i.val) := by
  have _ := hlen
  have hbyte64 : ∀ j < 8, ((word64OfBytesLE bs12 0) >>> (8 * j)).truncate 8 = bs12.getD j 0#8 := by
    intro j hj
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> try omega
    all_goals (
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [word64OfBytesLE, word32OfBytesLE, BitVec.truncate_eq_setWidth,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hk, decide_true, Bool.true_and]
      repeat (rw [BitVec.getLsbD_append]; split <;> try omega)
      exact congrArg (bs12.getD _ 0#8).getLsbD (by omega)
    )
  have hbyte32 : ∀ j < 4, ((word32OfBytesLE bs12 8) >>> (8 * j)).truncate 8 = bs12.getD (8 + j) 0#8 := by
    intro j hj
    rcases j with _ | _ | _ | _ | j <;> try omega
    all_goals (
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [word32OfBytesLE, BitVec.truncate_eq_setWidth,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hk, decide_true, Bool.true_and]
      repeat (rw [BitVec.getLsbD_append]; split <;> try omega)
      exact congrArg (bs12.getD _ 0#8).getLsbD (by omega)
    )
  have hdup : ∀ q : Fin 8,
      ((lane16 (dup4x32 0xfffc0000#32) q).truncate 8).toInt =
        if q.val % 2 = 0 then (0 : Int) else -4 := by
    intro q; revert q; decide
  have htbl_idx : ∀ q : Fin 16,
      (lane8 cst3b70Vec q).toNat = (3 * (q.val / 2)) / 2 + q.val % 2 := by
    intro q; revert q; decide
  apply ext_lane16; intro i
  rw [lane16_pack8x16]
  unfold deser12HalfVec
  rw [lane16_and, lane16_dup8x16, lane16_simdUshl8h]
  unfold simdTbl16b
  rw [lane16_pair_lane8 (pack16x8 _) i, lane8_pack16x8, lane8_pack16x8]
  dsimp only [simdUshlElem16]
  rw [hdup i, htbl_idx, htbl_idx]
  induction i using fin8_cases <;> (
    dsimp only [Fin.val_zero, Fin.val_one]
    simp (config := { decide := true }) only [↓reduceDIte, ↓reduceIte]
    rw [lane8_setSimdLane_12, lane8_setSimdLane_12]
    simp (config := { decide := true }) only [↓reduceIte]
    try rw [show (56 : Nat) = 8 * 7 from rfl]
    try rw [hbyte64 _ (by decide)]
    try rw [hbyte64 _ (by decide)]
    try rw [hbyte32 _ (by decide)]
    try rw [hbyte32 _ (by decide)]
    apply BitVec.eq_of_getLsbD_eq; intro r hr
    rw [getLsbD_decodeCoeff16 12 bs12 _ r (by decide) (by omega)]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append]
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r <;> try omega
    all_goals simp
  )

theorem deser12_chunk_eq_polyVec128 (ekSlice : List (BitVec 8)) (c : Nat)
    (hc : c < 16) (hlen : ekSlice.length = 384) :
    let tHat : Poly16 := (byteDecodeRaw 12 ekSlice).map (fun x => BitVec.ofNat 16 x)
    let s0 := AtomSep.Pure.readSlice ekSlice (24 * c) 8
    let s1 := AtomSep.Pure.readSlice ekSlice (24 * c + 8) 4
    let s2 := AtomSep.Pure.readSlice ekSlice (24 * c + 12) 8
    let s3 := AtomSep.Pure.readSlice ekSlice (24 * c + 20) 4
    deser12HalfVec (word64OfBytesLE s0 0) (word32OfBytesLE s1 0) =
      PolyVec128 tHat ⟨2 * c, by omega⟩ ∧
    deser12HalfVec (word64OfBytesLE s2 0) (word32OfBytesLE s3 0) =
      PolyVec128 tHat ⟨2 * c + 1, by omega⟩ := by
  dsimp only
  let ch24 := (ekSlice.drop (24 * c)).take 24
  have hch24_len : ch24.length = 24 := by simp [ch24, hlen]; omega
  have hw0 : word64OfBytesLE (AtomSep.Pure.readSlice ekSlice (24 * c) 8) 0 =
      word64OfBytesLE (ch24.take 12) 0 := by
    have hg : ∀ j < 8, (AtomSep.Pure.readSlice ekSlice (24 * c) 8).getD j 0#8 =
        (ch24.take 12).getD j 0#8 := by
      intro j hj
      simp [ch24, AtomSep.Pure.readSlice, List.getD_eq_getElem?_getD,
        hj, show j < 12 by omega, show j < 24 by omega]
    dsimp only [word64OfBytesLE, word32OfBytesLE]
    simp only [Nat.zero_add]
    rw [hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide),
        hg 4 (by decide), hg 5 (by decide), hg 6 (by decide), hg 7 (by decide)]
  have hw1 : word32OfBytesLE (AtomSep.Pure.readSlice ekSlice (24 * c + 8) 4) 0 =
      word32OfBytesLE (ch24.take 12) 8 := by
    have hg : ∀ j < 4, (AtomSep.Pure.readSlice ekSlice (24 * c + 8) 4).getD j 0#8 =
        (ch24.take 12).getD (8 + j) 0#8 := by
      intro j hj
      simp [ch24, AtomSep.Pure.readSlice, List.getD_eq_getElem?_getD,
        hj, show 8 + j < 12 by omega, show 8 + j < 24 by omega, Nat.add_assoc]
    dsimp only [word32OfBytesLE]
    simp only [Nat.zero_add]
    rw [hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide)]
  have hw2 : word64OfBytesLE (AtomSep.Pure.readSlice ekSlice (24 * c + 12) 8) 0 =
      word64OfBytesLE (ch24.drop 12) 0 := by
    have hg : ∀ j < 8, (AtomSep.Pure.readSlice ekSlice (24 * c + 12) 8).getD j 0#8 =
        (ch24.drop 12).getD j 0#8 := by
      intro j hj
      simp [ch24, AtomSep.Pure.readSlice, List.getD_eq_getElem?_getD,
        hj, show 12 + j < 24 by omega, Nat.add_assoc]
    dsimp only [word64OfBytesLE, word32OfBytesLE]
    simp only [Nat.zero_add]
    rw [hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide),
        hg 4 (by decide), hg 5 (by decide), hg 6 (by decide), hg 7 (by decide)]
  have hw3 : word32OfBytesLE (AtomSep.Pure.readSlice ekSlice (24 * c + 20) 4) 0 =
      word32OfBytesLE (ch24.drop 12) 8 := by
    have hg : ∀ j < 4, (AtomSep.Pure.readSlice ekSlice (24 * c + 20) 4).getD j 0#8 =
        (ch24.drop 12).getD (8 + j) 0#8 := by
      intro j hj
      simp [ch24, AtomSep.Pure.readSlice, List.getD_eq_getElem?_getD,
        hj, show 12 + (8 + j) < 24 by omega,
        show 24 * c + 20 + j = 24 * c + (12 + (8 + j)) by omega]
    dsimp only [word32OfBytesLE]
    simp only [Nat.zero_add]
    rw [hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide)]
  rw [hw0, hw1, hw2, hw3,
      deser12HalfVec_eq_decodeCoeff16 (ch24.take 12) (by simp [hch24_len]),
      deser12HalfVec_eq_decodeCoeff16 (ch24.drop 12) (by simp [hch24_len])]
  have hget_map : ∀ idx < 256,
      ((byteDecodeRaw 12 ekSlice).map (fun x => BitVec.ofNat 16 x)).getD idx 0#16 =
        BitVec.ofNat 16 ((byteDecodeRaw 12 ekSlice).getD idx 0) := by
    intro idx hidx
    have hsize : (byteDecodeRaw 12 ekSlice).size = 256 := by simp [byteDecodeRaw]
    simp [Array.getD, hsize, hidx]
  constructor
  · apply ext_lane16; intro j
    rw [lane16_pack8x16, lane16_polyVec128]
    dsimp only
    rw [show 8 * (2 * c) + j.val = 16 * c + j.val by omega,
        hget_map _ (by omega),
        ← decodeCoeff16_chunk_toNat_eq_byteDecodeRaw 12 ekSlice c j.val
            (by decide) (by omega) (by omega) (by omega),
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    apply BitVec.eq_of_getLsbD_eq; intro r hr
    rw [getLsbD_decodeCoeff16 12 (ch24.take 12) j.val r (by decide) (by simp [hch24_len]; omega),
        getLsbD_decodeCoeff16 12 ch24 j.val r (by decide) (by simp [hch24_len]; omega)]
    by_cases hr12 : r < 12
    · have hlt12 : (j.val * 12 + r) / 8 < 12 := by omega
      simp [hr12, List.getD_eq_getElem?_getD, hlt12]
    · simp [hr12]
  · apply ext_lane16; intro j
    rw [lane16_pack8x16, lane16_polyVec128]
    dsimp only
    rw [show 8 * (2 * c + 1) + j.val = 16 * c + (8 + j.val) by omega,
        hget_map _ (by omega),
        ← decodeCoeff16_chunk_toNat_eq_byteDecodeRaw 12 ekSlice c (8 + j.val)
            (by decide) (by omega) (by omega) (by omega),
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    apply BitVec.eq_of_getLsbD_eq; intro r hr
    rw [getLsbD_decodeCoeff16 12 (ch24.drop 12) j.val r (by decide) (by simp [hch24_len]; omega),
        getLsbD_decodeCoeff16 12 ch24 (8 + j.val) r (by decide) (by simp [hch24_len]; omega)]
    by_cases hr12 : r < 12
    · have hdiv : ((8 + j.val) * 12 + r) / 8 = 12 + (j.val * 12 + r) / 8 := by omega
      have hmod : ((8 + j.val) * 12 + r) % 8 = (j.val * 12 + r) % 8 := by omega
      simp [hr12, hdiv, hmod, List.getD_eq_getElem?_getD]
    · simp [hr12]

/-- 1-bit `msgPoly` decompression of byte `msg[vIdx]` (`P4`, `+0x0748..+0x0aa4`). -/
@[expose] def decompress1ByteVec (b : BitVec 8) : BitVec 128 :=
  let v := simdSshl8h (dup8x16 ((b.zeroExtend 64).truncate 16)) cst3b80Vec
  dup8x16 1665#16 &&& ~~~(simdCmeqZero8h (v &&& dup8x16 1#16))

set_option maxRecDepth 8192 in
theorem decompress1ByteVec_eq_polyVec128 (msg : List (BitVec 8)) (vIdx : Fin 32)
    (hlen : msg.length = 32) :
    decompress1ByteVec (msg.getD vIdx.val 0#8) =
      PolyVec128 ((decodeAndDecompress 1 msg).map (fun c => BitVec.ofNat 16 c)) vIdx := by
  let b := msg.getD vIdx.val 0#8
  have heq_nd : decompress1ByteVec b =
      neonDecompress1_8h (simdSshl8h (dup8x16 (b.zeroExtend 16)) cst3b80Vec) := by
    have htr : (b.zeroExtend 64).truncate 16 = b.zeroExtend 16 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hk]
    rw [decompress1ByteVec, htr]; rfl
  rw [heq_nd]
  apply ext_lane16; intro lane
  rw [lane16_neonDecompress1_8h, lane16_polyVec128]
  have hcst : ((lane16 cst3b80Vec lane).truncate 8).toInt = -(lane.val : Int) := by
    induction lane using fin8_cases <;> decide
  have hsh : (lane16 (simdSshl8h (dup8x16 (b.zeroExtend 16)) cst3b80Vec) lane &&& 1#16).toNat =
      ((b.toNat >>> lane.val) &&& 1) := by
    rw [lane16_simdSshl8h, lane16_dup8x16, simdSshlElem16, hcst]
    have hmsb : (b.zeroExtend 16).msb = false := by
      simp [BitVec.msb_eq_getLsbD_last, BitVec.zeroExtend]
    have hsshr : (if -(lane.val : Int) ≥ 0
        then (b.zeroExtend 16) <<< (-(lane.val : Int)).toNat
        else (b.zeroExtend 16).sshiftRight (-( -(lane.val : Int))).toNat) =
        (b.zeroExtend 16) >>> lane.val := by
      rcases lane with ⟨_ | n, _⟩
      · simp
      · have hneg : ¬ (-(Nat.succ n : Int) ≥ 0) := by omega
        have htn : (-( -(Nat.succ n : Int))).toNat = n + 1 := rfl
        simp only [hneg, ↓reduceIte, BitVec.sshiftRight_eq_of_msb_false hmsb]
        exact congrArg ((b.zeroExtend 16) >>> ·) htn
    have hz_nat : (b.zeroExtend 16).toNat = b.toNat := by
      have := b.isLt
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
    rw [hsshr, BitVec.toNat_and, BitVec.toNat_ushiftRight, hz_nat]
    rfl
  rw [(neonDecompress1Lane16_spec _).1, hsh]
  have hget_arr : ∀ (f : Nat → BitVec 16) (g : Fin 256 → Nat) (idx : Nat) (hi : idx < 256),
      ((Array.ofFn g).map f).getD idx 0#16 = f (g ⟨idx, hi⟩) := by
    intro f g idx hi
    simp [Array.getD, hi]
  unfold decodeAndDecompress byteDecodeRaw
  rw [Array.map_map, hget_arr _ _ (8 * vIdx.val + lane.val) (by omega)]
  dsimp only [Function.comp_apply]
  congr 1
  congr 1
  have hbits : ∀ (bs : List (BitVec 8)) (idx : Nat), idx < 8 * bs.length →
      (bytesToBits bs).getD idx 0 = (((bs.getD (idx / 8) 0#8).toNat >>> (idx % 8)) &&& 1) := by
    intro bs idx hidx; unfold bytesToBits
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    simp only [hidx, ↓reduceDIte, Option.getD_some]
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  simp only [List.range_one, List.foldl_cons, List.foldl_nil, Nat.shiftLeft_zero, Nat.zero_or,
    Nat.add_zero, Nat.mul_one]
  rw [hbits msg (8 * vIdx.val + lane.val) (by omega)]
  have hd : (8 * vIdx.val + lane.val) / 8 = vIdx.val := by omega
  have hm : (8 * vIdx.val + lane.val) % 8 = lane.val := by omega
  rw [hd, hm]

private theorem layer1_tbl_zeta_all :
    (List.range 16).all (fun c =>
      let k := 127 - 4 * c
      let raw64 := word64OfBytesLE
        (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (248 - 8 * c) 8) 0
      simdTbl16b (raw64.zeroExtend 128) cst3b90Vec ==
        pack8x16 (fun i =>
          if i.val / 2 = 0 then montZetaAt k
          else if i.val / 2 = 1 then montZetaAt (k - 2)
          else if i.val / 2 = 2 then montZetaAt (k - 1)
          else montZetaAt (k - 3))) = true := rfl

/-- Layer 1 (`P6`) `tbl` zeta vector equals `invNttLayer2VecPair`'s `zVec`. -/
theorem layer1_tbl_zeta_eq (c : Fin 16) :
    let k := 127 - 4 * c.val
    let raw64 := word64OfBytesLE
      (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (248 - 8 * c.val) 8) 0
    simdTbl16b (raw64.zeroExtend 128) cst3b90Vec =
      pack8x16 (fun i =>
        if i.val / 2 = 0 then zetaTableAt k
        else if i.val / 2 = 1 then zetaTableAt (k - 2)
        else if i.val / 2 = 2 then zetaTableAt (k - 1)
        else zetaTableAt (k - 3)) := by
  dsimp only
  have hz0 : zetaTableAt (127 - 4 * c.val) = montZetaAt (127 - 4 * c.val) :=
    zetasTimesMontgomeryR_getD (by omega)
  have hz1 : zetaTableAt (127 - 4 * c.val - 1) = montZetaAt (127 - 4 * c.val - 1) :=
    zetasTimesMontgomeryR_getD (by omega)
  have hz2 : zetaTableAt (127 - 4 * c.val - 2) = montZetaAt (127 - 4 * c.val - 2) :=
    zetasTimesMontgomeryR_getD (by omega)
  have hz3 : zetaTableAt (127 - 4 * c.val - 3) = montZetaAt (127 - 4 * c.val - 3) :=
    zetasTimesMontgomeryR_getD (by omega)
  rw [hz0, hz1, hz2, hz3]
  exact beq_iff_eq.mp ((List.all_eq_true.mp layer1_tbl_zeta_all) c.val (List.mem_range.mpr c.isLt))

private theorem layer2_tbl_zeta_all :
    (List.range 16).all (fun c =>
      let k := 63 - 2 * c
      let raw32 := word32OfBytesLE
        (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (124 - 4 * c) 4) 0
      simdTbl16b (raw32.zeroExtend 128) cst3ba0Vec ==
        pack8x16 (fun i => if i.val < 4 then montZetaAt k else montZetaAt (k - 1))) = true := rfl

/-- Layer 2 (`P7`) `tbl` zeta vector equals `invNttLayer4VecPair`'s `zVec`. -/
theorem layer2_tbl_zeta_eq (c : Fin 16) :
    let k := 63 - 2 * c.val
    let raw32 := word32OfBytesLE
      (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (124 - 4 * c.val) 4) 0
    simdTbl16b (raw32.zeroExtend 128) cst3ba0Vec =
      pack8x16 (fun i => if i.val < 4 then zetaTableAt k else zetaTableAt (k - 1)) := by
  dsimp only
  have hz0 : zetaTableAt (63 - 2 * c.val) = montZetaAt (63 - 2 * c.val) :=
    zetasTimesMontgomeryR_getD (by omega)
  have hz1 : zetaTableAt (63 - 2 * c.val - 1) = montZetaAt (63 - 2 * c.val - 1) :=
    zetasTimesMontgomeryR_getD (by omega)
  rw [hz0, hz1]
  exact beq_iff_eq.mp ((List.all_eq_true.mp layer2_tbl_zeta_all) c.val (List.mem_range.mpr c.isLt))

/-- `P10` 64-bit word construction (`lsl w11, #16` + `bfxil` + `orr lsl #32` + `orr lsl #48`)
    equals `neonSerialize4Word64`. -/
theorem serialize4_gpr_pack_eq (v0 v1 : BitVec 128) :
    let low0 := simdUshl8h (v0 &&& dup8x16 0x000f#16) cst3bb0Vec
    let low1 := simdUshl8h (v1 &&& dup8x16 0x000f#16) cst3bb0Vec
    let s0_lo : BitVec 64 := (((simdAddv4h low0).zeroExtend 128).truncate 32).zeroExtend 64
    let s0_hi : BitVec 64 := (((simdAddv4h (simdExt16b low0 low0 8)).zeroExtend 128).truncate 32).zeroExtend 64
    let s1_lo : BitVec 64 := (((simdAddv4h low1).zeroExtend 128).truncate 32).zeroExtend 64
    let s1_hi : BitVec 64 := (((simdAddv4h (simdExt16b low1 low1 8)).zeroExtend 128).truncate 32).zeroExtend 64
    let w11_a : BitVec 64 := ((s0_hi.truncate 32) <<< 16).zeroExtend 64
    let w11_b : BitVec 64 := (w11_a &&& 0xffffffffffff0000#64) ||| (s0_lo &&& 0x000000000000ffff#64)
    let w11_c : BitVec 64 := w11_b ||| (s1_lo <<< 32)
    let w11_d : BitVec 64 := w11_c ||| (s1_hi <<< 48)
    leBytes64 w11_d = neonSerialize4Bytes v0 v1 := by
  dsimp only
  have hword : ∀ (a0 a1 b0 b1 : BitVec 16),
      let s0_lo : BitVec 64 := ((a0.zeroExtend 128).truncate 32).zeroExtend 64
      let s0_hi : BitVec 64 := ((a1.zeroExtend 128).truncate 32).zeroExtend 64
      let s1_lo : BitVec 64 := ((b0.zeroExtend 128).truncate 32).zeroExtend 64
      let s1_hi : BitVec 64 := ((b1.zeroExtend 128).truncate 32).zeroExtend 64
      let w11_a : BitVec 64 := ((s0_hi.truncate 32) <<< 16).zeroExtend 64
      let w11_b : BitVec 64 := (w11_a &&& 0xffffffffffff0000#64) ||| (s0_lo &&& 0x000000000000ffff#64)
      let w11_c : BitVec 64 := w11_b ||| (s1_lo <<< 32)
      w11_c ||| (s1_hi <<< 48) = (b1 ++ b0) ++ (a1 ++ a0) := by
    intro a0 a1 b0 b1; dsimp only
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_append]
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ |
                  _ | _ | _ | _ | _ | _ | _ | _ |
                  _ | _ | _ | _ | _ | _ | _ | _ |
                  _ | _ | _ | _ | _ | _ | _ | _ |
                  _ | _ | _ | _ | _ | _ | _ | _ |
                  _ | _ | _ | _ | _ | _ | _ | _ |
                  _ | _ | _ | _ | _ | _ | _ | _ |
                  _ | _ | _ | _ | _ | _ | _ | _ | k <;> try omega
    all_goals simp
  have hlow : ∀ u : BitVec 128, simdUshl8h (u &&& dup8x16 0x000f#16) cst3bb0Vec = neonSerialize4Lowt u :=
    fun _ => rfl
  rw [hlow, hlow, hword]
  rfl

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs
