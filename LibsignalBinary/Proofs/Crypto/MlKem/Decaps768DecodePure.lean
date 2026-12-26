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
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Decode1

/-!
# Pure Decode, Decompress, & Forward NEON `NTT` Bridges for `decapsulate_compressed_key` (`Decaps768DecodePure`)

Shared persistent context projections and pure NEON vector-to-`PolyVec128` bridges for
`mlkem768::incremental::decapsulate_compressed_key` (`LibsignalBinary`):

1. Persistent `Decaps768LoadedCtx` code and `.rodata` (`cst8_*`, `cst16_off3c0..450`, `zetasAtom`,
   `keccakRcAtom`) projections.
2. Polynomial bound and representation bridges for `skPke` (`byteDecodeRaw 12`), `pkPke`
   (`byteDecodeMod 12` with conditional `-3329` subtraction), `ct1` (`decodeAndDecompress 10`),
   and `ct2` (`decodeAndDecompress 4`).
3. Constant-folded and runtime Montgomery butterfly, `.rodata` `TBL` zeta broadcast, stage
   `PolyVec128` update, and Barrett reduction vector identities matching `neonPolyNtt16`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 2048

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure

open Arm64 (leBytes16 leBytes64 leBytes128 word16OfBytesLE word32OfBytesLE word64OfBytesLE word128OfBytesLE)
open AtomSep (Dfrac Entails SepProp emp ptsTo)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement RODataAtomLoaded roDataAtomLoaded_noRelocs)
open LibsignalBinary.Generated.Crypto
  (cst8_off18Atom cst8_off20Atom cst8_off28Atom cst8_off30Atom
   libcrux_ml_kem_cst16_off3c0Atom libcrux_ml_kem_cst16_off3d0Atom
   libcrux_ml_kem_cst16_off3e0Atom libcrux_ml_kem_cst16_off430Atom
   libcrux_ml_kem_cst16_off440Atom libcrux_ml_kem_cst16_off450Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec
  (Poly Poly16 mlkemQ byteDecodeRaw byteDecodeMod decodeAndDecompress decompressCoeff
   polyNtt zetasTimesMontgomeryR neonBarrettReduce16 neonMontgomeryReduce16 neonMontgomeryMul16
   sqdmulh16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
  (lane8 lane16 lane32 lane64 pack8x16 pack2x64 dup8x16 PolyVec128
   ext_lane16 lane16_pack8x16 lane16_dup8x16 lane64_pack2x64 lane16_polyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
  (simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSshr8h simdCmhs8h
   simdTbl16b simdTrn1_4s simdTrn2_4s
   lane16_and lane16_simdAdd8h lane16_simdSub8h lane16_simdMul8h lane16_simdMla8h
   lane16_simdSqdmulh8h lane16_simdSshr8h lane16_simdCmhs8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith
  (montZetaAt zetaTableAt zetasTimesMontgomeryR_getD zetaTableAt_eq_zetasTimesMontgomeryR
   barrett_mla_0xf2ff montgomery_precomp_mul)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
  (butterflyStage butterflyStage_size butterflyStage_getD
   neonNttStage16 neonPolyNtt16 simdMontMul8h lane16_simdMontMul8h
   nttLayer8hVecPair lane16_nttLayer8hVecPair
   nttLayer4VecPair lane16_nttLayer4VecPair
   nttLayer2VecPair lane16_nttLayer2VecPair)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul
  (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress
  (decodeAndDecompress_poly16_spec)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Decode1
  (byteDecodeRaw_lt_two_pow)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
  (simdZip1_2d simdZip2_2d lane64_simdZip1_2d lane64_simdZip2_2d)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs
  (decapsulateNeonAtom zetasAtom Decaps768LoadedCtx Decaps768RodataCtx
   Decaps768Rodata8Ctx Decaps768RodataMisc16Ctx)

/-! ## 1. Persistent `Decaps768LoadedCtx` Code & `.rodata` Projections -/

/-- Sub-context of code + `.rodata` atoms needed across Deliverable A (`[0x0040 .. 0x1940]`). -/
@[expose] def DecodeSubCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded decapsulateNeonAtom pl ∗
  ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off3c0Atom.id) .discarded libcrux_ml_kem_cst16_off3c0Atom.bytes ∗
  ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off3d0Atom.id) .discarded libcrux_ml_kem_cst16_off3d0Atom.bytes ∗
  ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off3e0Atom.id) .discarded libcrux_ml_kem_cst16_off3e0Atom.bytes ∗
  ptsTo (pl.atomAddr cst8_off18Atom.id) .discarded cst8_off18Atom.bytes ∗
  ptsTo (pl.atomAddr cst8_off20Atom.id) .discarded cst8_off20Atom.bytes ∗
  ptsTo (pl.atomAddr cst8_off28Atom.id) .discarded cst8_off28Atom.bytes ∗
  ptsTo (pl.atomAddr cst8_off30Atom.id) .discarded cst8_off30Atom.bytes ∗
  ptsTo (pl.atomAddr zetasAtom.id) .discarded zetasAtom.bytes

/-- Sub-context of code + `.rodata` atoms needed across Deliverable B (`[0x3c70 .. 0x70d8]`). -/
@[expose] def SampleNttSubCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded decapsulateNeonAtom pl ∗
  RODataAtomLoaded keccakRcAtom pl ∗
  ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off430Atom.id) .discarded libcrux_ml_kem_cst16_off430Atom.bytes ∗
  ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off440Atom.id) .discarded libcrux_ml_kem_cst16_off440Atom.bytes ∗
  ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off450Atom.id) .discarded libcrux_ml_kem_cst16_off450Atom.bytes

private theorem drop_l {A B : SepProp} : A ∗ B ⊢ B := AtomSep.sepConj_elim_right A B
private theorem drop_r {A B : SepProp} : A ∗ B ⊢ A := AtomSep.sepConj_elim_left A B

theorem decapsCtx_neonCode (pl : LinkPlacement) :
    Decaps768LoadedCtx pl ⊢ CodeAtomLoaded decapsulateNeonAtom pl := by
  unfold Decaps768LoadedCtx
  exact Entails.trans drop_l drop_r

theorem decapsCtx_decodeSubCtx (pl : LinkPlacement) :
    Decaps768LoadedCtx pl ⊢ DecodeSubCtx pl := by
  unfold Decaps768LoadedCtx Decaps768RodataCtx Decaps768Rodata8Ctx Decaps768RodataMisc16Ctx DecodeSubCtx
  refine Entails.trans drop_l ?_
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl
    (Entails.trans drop_l (Entails.trans drop_l (Entails.trans drop_l drop_l)))) ?_
  have hMisc : Decaps768RodataMisc16Ctx pl ⊢
      ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off3c0Atom.id) .discarded libcrux_ml_kem_cst16_off3c0Atom.bytes ∗
      ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off3d0Atom.id) .discarded libcrux_ml_kem_cst16_off3d0Atom.bytes ∗
      ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off3e0Atom.id) .discarded libcrux_ml_kem_cst16_off3e0Atom.bytes := by
    unfold Decaps768RodataMisc16Ctx
    refine AtomSep.sepConj_mono roDataAtomLoaded_noRelocs <|
      AtomSep.sepConj_mono roDataAtomLoaded_noRelocs <|
      Entails.trans drop_r roDataAtomLoaded_noRelocs
  have hR8 : Decaps768Rodata8Ctx pl ⊢
      ptsTo (pl.atomAddr cst8_off18Atom.id) .discarded cst8_off18Atom.bytes ∗
      ptsTo (pl.atomAddr cst8_off20Atom.id) .discarded cst8_off20Atom.bytes ∗
      ptsTo (pl.atomAddr cst8_off28Atom.id) .discarded cst8_off28Atom.bytes ∗
      ptsTo (pl.atomAddr cst8_off30Atom.id) .discarded cst8_off30Atom.bytes :=
    AtomSep.sepConj_mono roDataAtomLoaded_noRelocs <|
      AtomSep.sepConj_mono roDataAtomLoaded_noRelocs <|
      AtomSep.sepConj_mono roDataAtomLoaded_noRelocs roDataAtomLoaded_noRelocs
  refine Entails.trans
    (AtomSep.sepConj_mono Entails.rfl <|
      AtomSep.sepConj_mono (roDataAtomLoaded_noRelocs rfl rfl) <|
      AtomSep.sepConj_mono hR8 <|
      Entails.trans drop_r hMisc) ?_
  sep_perm

theorem decapsCtx_sampleNttSubCtx (pl : LinkPlacement) :
    Decaps768LoadedCtx pl ⊢ SampleNttSubCtx pl := by
  unfold Decaps768LoadedCtx Decaps768RodataCtx KeccakNeonDefs.KeccakNeonLoadedCtx SampleNttSubCtx
  refine Entails.trans drop_l ?_
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl
    (Entails.trans drop_l (Entails.trans drop_l drop_l))) ?_
  have hK : KeccakNeonDefs.KeccakNeonLoadedCtx pl ⊢ RODataAtomLoaded keccakRcAtom pl := by
    unfold KeccakNeonDefs.KeccakNeonLoadedCtx
    exact Entails.trans drop_l (Entails.trans drop_l (Entails.trans drop_l
      (Entails.trans drop_l (Entails.trans drop_l drop_l))))
  have hMisc : Decaps768RodataMisc16Ctx pl ⊢
      ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off430Atom.id) .discarded libcrux_ml_kem_cst16_off430Atom.bytes ∗
      ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off440Atom.id) .discarded libcrux_ml_kem_cst16_off440Atom.bytes ∗
      ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off450Atom.id) .discarded libcrux_ml_kem_cst16_off450Atom.bytes := by
    unfold Decaps768RodataMisc16Ctx
    refine Entails.trans (Entails.trans drop_l (Entails.trans drop_l (Entails.trans drop_l
      (Entails.trans drop_l (Entails.trans drop_l (Entails.trans drop_l drop_l)))))) ?_
    refine AtomSep.sepConj_mono roDataAtomLoaded_noRelocs <|
      AtomSep.sepConj_mono roDataAtomLoaded_noRelocs <|
      Entails.trans drop_r roDataAtomLoaded_noRelocs
  refine Entails.trans
    (AtomSep.sepConj_mono Entails.rfl <|
      AtomSep.sepConj_mono hK <|
      Entails.trans drop_l (Entails.trans drop_l (Entails.trans drop_r hMisc))) ?_
  sep_perm

/-! ## 2. Polynomial Semantic & Bound Bridges (`skPke`, `pkPke`, `ct1`, `ct2`) -/

private theorem array_getD_map_nat_bv16 (a : Array Nat) (i : Nat) (hi : i < a.size) :
    (a.map fun c => BitVec.ofNat 16 c).getD i 0#16 = BitVec.ofNat 16 (a.getD i 0) := by
  simp [Array.getD, hi]

private theorem bv16_toInt_of_lt_32768 {n : Nat} (hn : n < 32768) :
    (BitVec.ofNat 16 n).toInt = (n : Int) := by
  have htoNat : (BitVec.ofNat 16 n).toNat = n := by
    rw [BitVec.toNat_ofNat]
    omega
  rw [BitVec.toInt_eq_toNat_cond, htoNat]
  simp only [Nat.pow_succ, Nat.pow_zero]
  omega

@[simp] theorem byteDecodeRaw_size (d : Nat) (bs : List (BitVec 8)) :
    (byteDecodeRaw d bs).size = 256 := by
  simp [byteDecodeRaw]

@[simp] theorem byteDecodeMod_size (d : Nat) (bs : List (BitVec 8)) :
    (byteDecodeMod d bs).size = 256 := by
  simp [byteDecodeMod]

@[simp] theorem decodeAndDecompress_size (d : Nat) (bs : List (BitVec 8)) :
    (decodeAndDecompress d bs).size = 256 := by
  simp [decodeAndDecompress]

/-- `skPke` raw 12-bit decode (`[0, 4095]`) represents `byteDecodeMod 12 bs` modulo `3329`. -/
theorem byteDecodeRaw12_poly16_spec (bs : List (BitVec 8)) :
    let out : Poly16 := (byteDecodeRaw 12 bs).map fun c => BitVec.ofNat 16 c
    PolyBounded16 4095 out ∧ PolyRepresents out (byteDecodeMod 12 bs) := by
  dsimp only
  have hsz : ((byteDecodeRaw 12 bs).map fun c => BitVec.ofNat 16 c).size = 256 := by simp
  refine ⟨⟨hsz, fun i hi => ?_⟩, ⟨hsz, fun i hi => ?_⟩⟩
  · rw [array_getD_map_nat_bv16 _ i (by simp [hi])]
    have hlt : (byteDecodeRaw 12 bs).getD i 0 < 4096 :=
      byteDecodeRaw_lt_two_pow 12 (by decide) bs i hi
    rw [bv16_toInt_of_lt_32768 (by omega)]
    omega
  · rw [array_getD_map_nat_bv16 _ i (by simp [hi])]
    have hlt : (byteDecodeRaw 12 bs).getD i 0 < 4096 :=
      byteDecodeRaw_lt_two_pow 12 (by decide) bs i hi
    rw [bv16_toInt_of_lt_32768 (by omega)]
    have hmod_getD : (byteDecodeMod 12 bs).getD i 0 = (byteDecodeRaw 12 bs).getD i 0 % 3329 := by
      simp [byteDecodeMod, Array.getD, hi, mlkemQ]
    rw [hmod_getD]
    omega

/-- `pkPke` reduced 12-bit decode (`byteDecodeMod 12 bs` in `[0, 3328]`) satisfies `PolyBounded16 3328`. -/
theorem byteDecodeMod12_poly16_spec (bs : List (BitVec 8)) :
    let out : Poly16 := (byteDecodeMod 12 bs).map fun c => BitVec.ofNat 16 c
    PolyBounded16 3328 out ∧ PolyRepresents out (byteDecodeMod 12 bs) := by
  dsimp only
  have hsz : ((byteDecodeMod 12 bs).map fun c => BitVec.ofNat 16 c).size = 256 := by simp
  have hmod_lt : ∀ i < 256, (byteDecodeMod 12 bs).getD i 0 < 3329 := by
    intro i hi
    have hmod_getD : (byteDecodeMod 12 bs).getD i 0 = (byteDecodeRaw 12 bs).getD i 0 % 3329 := by
      simp [byteDecodeMod, Array.getD, hi, mlkemQ]
    rw [hmod_getD]
    exact Nat.mod_lt _ (by decide : 0 < 3329)
  refine ⟨⟨hsz, fun i hi => ?_⟩, ⟨hsz, fun i hi => ?_⟩⟩
  · rw [array_getD_map_nat_bv16 _ i (by simp [hi])]
    have hlt := hmod_lt i hi
    rw [bv16_toInt_of_lt_32768 (by omega)]
    omega
  · rw [array_getD_map_nat_bv16 _ i (by simp [hi])]
    have hlt := hmod_lt i hi
    rw [bv16_toInt_of_lt_32768 (by omega)]

/-- Hardware conditional `-3329` reduction (`cmhs 3329; bic #0xd, lsl #8; add`) on `< 4096` lanes. -/
theorem condSub3329_hw_lane {y : BitVec 16} (hy : y.toNat < 4096) :
    ((if 0x0d01#16 ≤ y then 0xffff#16 else 0#16) &&& 0xf2ff#16) + y =
      BitVec.ofNat 16 (y.toNat % 3329) := by
  by_cases hge : (0x0d01#16 ≤ y)
  · have hgeNat : 3329 ≤ y.toNat := BitVec.le_def.mp hge
    simp only [hge, ↓reduceIte]
    have hm : (0xffff#16 &&& 0xf2ff#16) = BitVec.ofNat 16 (65536 - 3329) := by decide
    rw [hm]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · have hltNat : y.toNat < 3329 := by
      have hiff := @BitVec.le_def 16 0x0d01#16 y
      change ¬ (0x0d01#16 ≤ y) at hge
      rw [hiff] at hge
      change ¬ (3329 ≤ y.toNat) at hge
      omega
    simp only [hge, ↓reduceIte]
    have hz : (0#16 &&& 0xf2ff#16) + y = y := by
      change 0#16 + y = y
      exact BitVec.zero_add y
    rw [hz]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega

/-- `ct1` 10-bit decode-and-decompress polynomial bound (`3328`) and representation. -/
theorem decodeAndDecompress10_poly16_spec (bs : List (BitVec 8)) :
    let out : Poly16 := (decodeAndDecompress 10 bs).map fun c => BitVec.ofNat 16 c
    PolyBounded16 3328 out ∧ PolyRepresents out (decodeAndDecompress 10 bs) :=
  decodeAndDecompress_poly16_spec bs (by simp)
    (fun i hi => byteDecodeRaw_lt_two_pow 10 (by decide) bs i hi)

/-- `ct2` 4-bit decode-and-decompress polynomial bound (`3328`) and representation. -/
theorem decodeAndDecompress4_poly16_spec (bs : List (BitVec 8)) :
    let out : Poly16 := (decodeAndDecompress 4 bs).map fun c => BitVec.ofNat 16 c
    PolyBounded16 3328 out ∧ PolyRepresents out (decodeAndDecompress 4 bs) :=
  decodeAndDecompress_poly16_spec bs (by simp)
    (fun i hi => byteDecodeRaw_lt_two_pow 4 (by decide) bs i hi)

/-! ## 3. Forward NEON `NTT` Stage & Barrett Vector Identities -/

/-- Exact characterization of `(neonNttStage16 len kInit p).1` via `butterflyStage`. -/
theorem neonNttStage16_fst_eq_butterfly (len kInit : Nat) (p : Poly16) :
    (neonNttStage16 len kInit p).1 =
      butterflyStage len
        (fun blk a b =>
          let t := neonMontgomeryMul16 b (zetasTimesMontgomeryR.getD (kInit + blk) 0#16)
          (a + t, a - t))
        0#16 p := by
  unfold neonNttStage16 butterflyStage
  have haux : ∀ (n m : Nat) (cur : Poly16),
      ((List.range n).foldl
        (fun (acc : Poly16 × Nat) blk =>
          let start := (m + blk) * 2 * len
          let zeta := zetasTimesMontgomeryR.getD acc.2 0#16
          let next := (List.range len).foldl
            (fun arr off =>
              let j := start + off
              let a := arr.getD j 0#16
              let b := arr.getD (j + len) 0#16
              let t := neonMontgomeryMul16 b zeta
              (arr.set! j (a + t)).set! (j + len) (a - t))
            acc.1
          (next, acc.2 + 1))
        (cur, kInit + m)) =
      ((List.range n).foldl
        (fun cur blk =>
          let start := (m + blk) * 2 * len
          (List.range len).foldl
            (fun arr off =>
              let j := start + off
              let a := arr.getD j 0#16
              let b := arr.getD (j + len) 0#16
              let t := neonMontgomeryMul16 b (zetasTimesMontgomeryR.getD (kInit + (m + blk)) 0#16)
              (arr.set! j (a + t)).set! (j + len) (a - t))
            cur)
        cur, kInit + m + n) := by
    intro n
    induction n with
    | zero => intro m cur; simp
    | succ n ih =>
      intro m cur
      rw [List.range_succ, List.foldl_append, List.foldl_append, ih m cur]
      simp [Nat.add_assoc]
  have h0 := congrArg Prod.fst (haux (256 / (2 * len)) 0 p)
  simpa using h0

theorem neonNttStage16_size {len : Nat} (kInit : Nat) {p : Poly16}
    (hp : p.size = 256) (hlen : 0 < len) (hdiv : 2 * len ∣ 256) :
    (neonNttStage16 len kInit p).1.size = 256 := by
  rw [neonNttStage16_fst_eq_butterfly]
  exact butterflyStage_size _ 0#16 hp hlen hdiv

/-- Constant-folded Montgomery multiply (`k ∈ 1..31`) matches `simdMontMul8h`. -/
theorem hwMontMul128_eq (b cVec cInvVec qVec : BitVec 128) (c : BitVec 16) (k : Nat)
    (hk : k < 128)
    (hc_z : c = montZetaAt k)
    (hc : cVec = dup8x16 c)
    (hinv : cInvVec = dup8x16 (c * 0xf301#16))
    (hq : qVec = dup8x16 0x0d01#16) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b cVec) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b cInvVec) qVec) 1) =
      simdMontMul8h b (dup8x16 (zetaTableAt k)) := by
  have hz : c = zetaTableAt k := by
    rw [hc_z, zetaTableAt, zetasTimesMontgomeryR_getD hk]
  subst hc hinv hq
  apply ext_lane16
  intro i
  simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
    lane16_dup8x16, lane16_simdMontMul8h, neonMontgomeryMul16, neonMontgomeryReduce16]
  rw [← montgomery_precomp_mul, hz]

/-- Runtime Montgomery multiply (`((b * 0xf301) * zVec)`) matches `simdMontMul8h`. -/
theorem hwMontMulRuntime_eq (b zVec f301Vec qVec : BitVec 128)
    (hf : f301Vec = dup8x16 0xf301#16)
    (hq : qVec = dup8x16 0x0d01#16) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b zVec) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h b f301Vec) zVec) qVec) 1) =
      simdMontMul8h b zVec := by
  subst hf hq
  apply ext_lane16
  intro i
  simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
    lane16_dup8x16, lane16_simdMontMul8h, neonMontgomeryMul16, neonMontgomeryReduce16]
  have hcomm : (lane16 b i * 0xf301#16) * lane16 zVec i =
      (lane16 b i * lane16 zVec i) * 0xf301#16 := by
    rw [BitVec.mul_assoc, BitVec.mul_comm 0xf301#16 (lane16 zVec i), ← BitVec.mul_assoc]
  rw [hcomm]

/-- Vector-pair butterfly identity for whole-vector stages `len ∈ {128, 64, 32, 16, 8}`. -/
theorem nttStage8h_vec_pair {len dVec kInit : Nat} {p s' : Poly16}
    (hp : p.size = 256) (hs : s' = (neonNttStage16 len kInit p).1)
    (hstage : (len = 128 ∧ dVec = 16) ∨ (len = 64 ∧ dVec = 8) ∨
              (len = 32 ∧ dVec = 4) ∨ (len = 16 ∧ dVec = 2) ∨ (len = 8 ∧ dVec = 1))
    (blk offVec : Nat)
    (hblk : blk < 16 / dVec) (hoff : offVec < dVec)
    (hk : kInit + blk < 128)
    (hvLo : (blk * 2 * dVec) + offVec < 32)
    (hvHi : (blk * 2 * dVec) + offVec + dVec < 32) :
    let t := simdMontMul8h (PolyVec128 p ⟨(blk * 2 * dVec) + offVec + dVec, hvHi⟩)
      (dup8x16 (zetaTableAt (kInit + blk)))
    simdAdd8h (PolyVec128 p ⟨(blk * 2 * dVec) + offVec, hvLo⟩) t =
      PolyVec128 s' ⟨(blk * 2 * dVec) + offVec, hvLo⟩ ∧
    simdAdd8h t (PolyVec128 p ⟨(blk * 2 * dVec) + offVec, hvLo⟩) =
      PolyVec128 s' ⟨(blk * 2 * dVec) + offVec, hvLo⟩ ∧
    simdSub8h (PolyVec128 p ⟨(blk * 2 * dVec) + offVec, hvLo⟩) t =
      PolyVec128 s' ⟨(blk * 2 * dVec) + offVec + dVec, hvHi⟩ := by
  dsimp only
  have hcomm : ∀ x y : BitVec 128, simdAdd8h x y = simdAdd8h y x := by
    intro x y; apply ext_lane16; intro i
    simp only [lane16_simdAdd8h, BitVec.add_comm]
  have hlen : 0 < len := by
    rcases hstage with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hdiv256 : 2 * len ∣ 256 := by
    rcases hstage with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hlo : simdAdd8h (PolyVec128 p ⟨blk * 2 * dVec + offVec, hvLo⟩)
      (simdMontMul8h (PolyVec128 p ⟨blk * 2 * dVec + offVec + dVec, hvHi⟩)
        (dup8x16 (zetaTableAt (kInit + blk)))) =
      PolyVec128 s' ⟨blk * 2 * dVec + offVec, hvLo⟩ := by
    apply ext_lane16; intro i
    simp only [lane16_simdAdd8h, lane16_simdMontMul8h, lane16_dup8x16, lane16_polyVec128]
    rw [hs, neonNttStage16_fst_eq_butterfly]
    have hidx : 8 * (blk * 2 * dVec + offVec) + i.val < 256 := by
      have := i.isLt
      rcases hstage with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    rw [butterflyStage_getD _ 0#16 hp hlen hdiv256 hidx]
    have hdiv_blk : (8 * (blk * 2 * dVec + offVec) + i.val) / (2 * len) = blk := by
      have := i.isLt
      rcases hstage with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hrem_lt : (8 * (blk * 2 * dVec + offVec) + i.val) % (2 * len) < len := by
      have := i.isLt
      rcases hstage with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hpartner : 8 * (blk * 2 * dVec + offVec) + i.val + len =
        8 * (blk * 2 * dVec + offVec + dVec) + i.val := by
      rcases hstage with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    change _ = (if (8 * (blk * 2 * dVec + offVec) + i.val) % (2 * len) < len then _ else _)
    rw [hdiv_blk]
    simp only [hrem_lt, ↓reduceIte]
    rw [hpartner, zetaTableAt_eq_zetasTimesMontgomeryR hk]
  refine ⟨hlo, hcomm _ _ ▸ hlo, ?_⟩
  apply ext_lane16; intro i
  simp only [lane16_simdSub8h, lane16_simdMontMul8h, lane16_dup8x16, lane16_polyVec128]
  rw [hs, neonNttStage16_fst_eq_butterfly]
  have hidx : 8 * (blk * 2 * dVec + offVec + dVec) + i.val < 256 := by
    have := i.isLt
    rcases hstage with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  rw [butterflyStage_getD _ 0#16 hp hlen hdiv256 hidx]
  have hdiv_blk : (8 * (blk * 2 * dVec + offVec + dVec) + i.val) / (2 * len) = blk := by
    have := i.isLt
    rcases hstage with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hrem_ge : ¬ ((8 * (blk * 2 * dVec + offVec + dVec) + i.val) % (2 * len) < len) := by
    have := i.isLt
    rcases hstage with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hpartner : 8 * (blk * 2 * dVec + offVec + dVec) + i.val - len =
      8 * (blk * 2 * dVec + offVec) + i.val := by
    rcases hstage with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  change _ = (if (8 * (blk * 2 * dVec + offVec + dVec) + i.val) % (2 * len) < len then _ else _)
  rw [hdiv_blk]
  simp only [hrem_ge, ↓reduceIte]
  rw [hpartner, zetaTableAt_eq_zetasTimesMontgomeryR hk]

/-- Hardware Barrett vector reduction equals `PolyVec128 (p.map neonBarrettReduce16) idx`. -/
theorem hwBarrettVec_eq {p : Poly16} (hp : p.size = 256) (idx : Fin 32)
    (v20159 v1024 vNegQ : BitVec 128)
    (h20159 : v20159 = dup8x16 0x4ebf#16)
    (h1024 : v1024 = dup8x16 0x0400#16)
    (hNegQ : vNegQ = dup8x16 0xf2ff#16) :
    simdMla8h (PolyVec128 p idx)
      (simdSshr8h (simdAdd8h (simdSqdmulh8h (PolyVec128 p idx) v20159) v1024) 11)
      vNegQ =
      PolyVec128 (p.map neonBarrettReduce16) idx := by
  subst h20159 h1024 hNegQ
  apply ext_lane16; intro i
  simp only [lane16_simdMla8h, lane16_simdSshr8h, lane16_simdAdd8h, lane16_simdSqdmulh8h,
    lane16_dup8x16, lane16_polyVec128]
  have hlt : 8 * idx.val + i.val < p.size := by
    have := idx.isLt; have := i.isLt; omega
  have hgetD : (p.map neonBarrettReduce16).getD (8 * idx.val + i.val) 0#16 =
      neonBarrettReduce16 (p.getD (8 * idx.val + i.val) 0#16) := by
    simp [Array.getD, hlt]
  rw [hgetD, barrett_mla_0xf2ff]
  rfl

/-- Stage 6 (`len = 4`) `TBL` broadcast of 2 zetas from `zetasAtom.bytes` (`64 + 4 * b`). -/
theorem hwStage6_tbl_eq (b : Nat) (hb : b < 16) :
    simdTbl16b
      ((word32OfBytesLE (AtomSep.Pure.readSlice zetasAtom.bytes (64 + 4 * b) 4) 0).zeroExtend 128)
      (word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0) =
      pack8x16 (fun i => if i.val < 4 then zetaTableAt (32 + 2 * b) else zetaTableAt (32 + 2 * b + 1)) := by
  have hall : ((List.range 16).all fun m =>
      simdTbl16b
        ((word32OfBytesLE ((zetasAtom.bytes.drop (64 + 4 * m)).take 4) 0).zeroExtend 128)
        (word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0) ==
        pack8x16 (fun i => if i.val < 4 then montZetaAt (32 + 2 * m) else montZetaAt (32 + 2 * m + 1))) = true := by
    decide
  have hmem := eq_of_beq (List.all_eq_true.mp hall b (List.mem_range.mpr hb))
  have hrs : AtomSep.Pure.readSlice zetasAtom.bytes (64 + 4 * b) 4 =
      (zetasAtom.bytes.drop (64 + 4 * b)).take 4 := rfl
  rw [hrs, hmem]
  apply ext_lane16; intro i
  simp only [lane16_pack8x16, zetaTableAt]
  split_ifs
  · exact (zetasTimesMontgomeryR_getD (by omega)).symm
  · exact (zetasTimesMontgomeryR_getD (by omega)).symm

/-- Stage 7 (`len = 2`) `TBL` broadcast of 4 zetas from `zetasAtom.bytes` (`128 + 8 * b`). -/
theorem hwStage7_tbl_eq (b : Nat) (hb : b < 16) :
    simdTbl16b
      ((word64OfBytesLE (AtomSep.Pure.readSlice zetasAtom.bytes (128 + 8 * b) 8) 0).zeroExtend 128)
      (word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0) =
      pack8x16 (fun i =>
        if i.val / 2 = 0 then zetaTableAt (64 + 4 * b)
        else if i.val / 2 = 1 then zetaTableAt (64 + 4 * b + 2)
        else if i.val / 2 = 2 then zetaTableAt (64 + 4 * b + 1)
        else zetaTableAt (64 + 4 * b + 3)) := by
  have hall : ((List.range 16).all fun m =>
      simdTbl16b
        ((word64OfBytesLE ((zetasAtom.bytes.drop (128 + 8 * m)).take 8) 0).zeroExtend 128)
        (word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0) ==
        pack8x16 (fun i =>
          if i.val / 2 = 0 then montZetaAt (64 + 4 * m)
          else if i.val / 2 = 1 then montZetaAt (64 + 4 * m + 2)
          else if i.val / 2 = 2 then montZetaAt (64 + 4 * m + 1)
          else montZetaAt (64 + 4 * m + 3))) = true := by
    decide
  have hmem := eq_of_beq (List.all_eq_true.mp hall b (List.mem_range.mpr hb))
  have hrs : AtomSep.Pure.readSlice zetasAtom.bytes (128 + 8 * b) 8 =
      (zetasAtom.bytes.drop (128 + 8 * b)).take 8 := rfl
  rw [hrs, hmem]
  apply ext_lane16; intro i
  simp only [lane16_pack8x16, zetaTableAt]
  split_ifs <;> exact (zetasTimesMontgomeryR_getD (by omega)).symm

/-- Stage 6 (`len = 4`) vector-pair equals `(PolyVec128 s6 (2*b), PolyVec128 s6 (2*b+1))`. -/
theorem nttStage4_vec_pair {p s6 : Poly16} (hp : p.size = 256)
    (hs6 : s6 = (neonNttStage16 4 32 p).1) (b : Nat) (hb : b < 16) :
    (nttLayer4VecPair (PolyVec128 p ⟨2 * b, by omega⟩) (PolyVec128 p ⟨2 * b + 1, by omega⟩)
      (32 + 2 * b)).1 = PolyVec128 s6 ⟨2 * b, by omega⟩ ∧
    (nttLayer4VecPair (PolyVec128 p ⟨2 * b, by omega⟩) (PolyVec128 p ⟨2 * b + 1, by omega⟩)
      (32 + 2 * b)).2 = PolyVec128 s6 ⟨2 * b + 1, by omega⟩ := by
  have hk : (32 + 2 * b) + 1 < 128 := by omega
  constructor
  · apply ext_lane16; intro i
    rw [(lane16_nttLayer4VecPair hk (PolyVec128 p ⟨2 * b, _⟩) (PolyVec128 p ⟨2 * b + 1, _⟩) i).1]
    simp only [lane16_polyVec128]
    rw [hs6, neonNttStage16_fst_eq_butterfly]
    have hidx : 8 * (2 * b) + i.val < 256 := by have := i.isLt; omega
    rw [butterflyStage_getD _ 0#16 hp (by decide) (by decide) hidx]
    have hdiv : (8 * (2 * b) + i.val) / 8 = 2 * b := by have := i.isLt; omega
    have hmod : (8 * (2 * b) + i.val) % 8 = i.val := by have := i.isLt; omega
    change _ = (if (8 * (2 * b) + i.val) % 8 < 4 then _ else _)
    rw [hdiv, hmod]
    split_ifs with hlt
    · rfl
    · have hsub : 8 * (2 * b) + i.val - 4 = 8 * (2 * b) + (i.val - 4) := by omega
      rw [hsub]
  · apply ext_lane16; intro i
    rw [(lane16_nttLayer4VecPair hk (PolyVec128 p ⟨2 * b, _⟩) (PolyVec128 p ⟨2 * b + 1, _⟩) i).2]
    simp only [lane16_polyVec128]
    rw [hs6, neonNttStage16_fst_eq_butterfly]
    have hidx : 8 * (2 * b + 1) + i.val < 256 := by have := i.isLt; omega
    rw [butterflyStage_getD _ 0#16 hp (by decide) (by decide) hidx]
    have hdiv : (8 * (2 * b + 1) + i.val) / 8 = 2 * b + 1 := by have := i.isLt; omega
    have hmod : (8 * (2 * b + 1) + i.val) % 8 = i.val := by have := i.isLt; omega
    change _ = (if (8 * (2 * b + 1) + i.val) % 8 < 4 then _ else _)
    rw [hdiv, hmod]
    have hk1 : 32 + (2 * b + 1) = 32 + 2 * b + 1 := by omega
    rw [hk1]
    split_ifs with hlt
    · rfl
    · have hsub : 8 * (2 * b + 1) + i.val - 4 = 8 * (2 * b + 1) + (i.val - 4) := by omega
      rw [hsub]

/-- Stage 7 (`len = 2`) vector-pair equals `(PolyVec128 s7 (2*b), PolyVec128 s7 (2*b+1))`. -/
theorem nttStage2_vec_pair {p s7 : Poly16} (hp : p.size = 256)
    (hs7 : s7 = (neonNttStage16 2 64 p).1) (b : Nat) (hb : b < 16) :
    (nttLayer2VecPair (PolyVec128 p ⟨2 * b, by omega⟩) (PolyVec128 p ⟨2 * b + 1, by omega⟩)
      (64 + 4 * b)).1 = PolyVec128 s7 ⟨2 * b, by omega⟩ ∧
    (nttLayer2VecPair (PolyVec128 p ⟨2 * b, by omega⟩) (PolyVec128 p ⟨2 * b + 1, by omega⟩)
      (64 + 4 * b)).2 = PolyVec128 s7 ⟨2 * b + 1, by omega⟩ := by
  have hk : (64 + 4 * b) + 3 < 128 := by omega
  constructor
  · apply ext_lane16; intro i
    rw [(lane16_nttLayer2VecPair hk (PolyVec128 p ⟨2 * b, _⟩) (PolyVec128 p ⟨2 * b + 1, _⟩) i).1]
    simp only [lane16_polyVec128]
    rw [hs7, neonNttStage16_fst_eq_butterfly]
    have hidx : 8 * (2 * b) + i.val < 256 := by have := i.isLt; omega
    rw [butterflyStage_getD _ 0#16 hp (by decide) (by decide) hidx]
    have hdiv : (8 * (2 * b) + i.val) / 4 = 4 * b + i.val / 4 := by have := i.isLt; omega
    have hmod : (8 * (2 * b) + i.val) % 4 = i.val % 4 := by have := i.isLt; omega
    change _ = (if (8 * (2 * b) + i.val) % 4 < 2 then _ else _)
    rw [hdiv, hmod]
    have hk_eq : 64 + (4 * b + i.val / 4) = 64 + 4 * b + i.val / 4 := by omega
    rw [hk_eq]
    split_ifs with hlt
    · rfl
    · have hsub : 8 * (2 * b) + i.val - 2 = 8 * (2 * b) + (i.val - 2) := by
        have := i.isLt; omega
      rw [hsub]
  · apply ext_lane16; intro i
    rw [(lane16_nttLayer2VecPair hk (PolyVec128 p ⟨2 * b, _⟩) (PolyVec128 p ⟨2 * b + 1, _⟩) i).2]
    simp only [lane16_polyVec128]
    rw [hs7, neonNttStage16_fst_eq_butterfly]
    have hidx : 8 * (2 * b + 1) + i.val < 256 := by have := i.isLt; omega
    rw [butterflyStage_getD _ 0#16 hp (by decide) (by decide) hidx]
    have hdiv : (8 * (2 * b + 1) + i.val) / 4 = 4 * b + (2 + i.val / 4) := by have := i.isLt; omega
    have hmod : (8 * (2 * b + 1) + i.val) % 4 = i.val % 4 := by have := i.isLt; omega
    change _ = (if (8 * (2 * b + 1) + i.val) % 4 < 2 then _ else _)
    rw [hdiv, hmod]
    have hk_eq : 64 + (4 * b + (2 + i.val / 4)) = 64 + 4 * b + (2 + i.val / 4) := by omega
    rw [hk_eq]
    split_ifs with hlt
    · rfl
    · have hsub : 8 * (2 * b + 1) + i.val - 2 = 8 * (2 * b + 1) + (i.val - 2) := by
        have := i.isLt; omega
      rw [hsub]

private theorem neonNttStage16_snd (len kInit : Nat) (f : Poly16) :
    (neonNttStage16 len kInit f).2 = kInit + 256 / (2 * len) := by
  unfold neonNttStage16
  have haux : ∀ (n k : Nat) (cur : Poly16),
      ((List.range n).foldl
        (fun (acc : Poly16 × Nat) blk =>
          let start := blk * 2 * len
          let zeta := zetasTimesMontgomeryR.getD acc.2 0#16
          let next := (List.range len).foldl
            (fun arr off =>
              let j := start + off
              let a := arr.getD j 0#16
              let b := arr.getD (j + len) 0#16
              let t := neonMontgomeryMul16 b zeta
              (arr.set! j (a + t)).set! (j + len) (a - t))
            acc.1
          (next, acc.2 + 1))
        (cur, k)).2 = k + n := by
    intro n
    induction n with
    | zero => intro k cur; simp
    | succ n ih =>
      intro k cur
      rw [List.range_succ, List.foldl_append]
      have h1 := ih k cur
      cases hfold : (List.range n).foldl _ (cur, k) with
      | mk f' k' =>
        simp only [hfold] at h1
        subst h1
        simp [Nat.add_assoc]
  exact haux _ kInit f

/-- Composition of the 7 stages + Barrett reduction equals `neonPolyNtt16 p`. -/
theorem neonPolyNtt16_of_stages {p s1 s2 s3 s4 s5 s6 s7 out : Poly16}
    (hs1 : s1 = (neonNttStage16 128 1 p).1)
    (hs2 : s2 = (neonNttStage16 64 2 s1).1)
    (hs3 : s3 = (neonNttStage16 32 4 s2).1)
    (hs4 : s4 = (neonNttStage16 16 8 s3).1)
    (hs5 : s5 = (neonNttStage16 8 16 s4).1)
    (hs6 : s6 = (neonNttStage16 4 32 s5).1)
    (hs7 : s7 = (neonNttStage16 2 64 s6).1)
    (hout : out = s7.map neonBarrettReduce16) :
    out = neonPolyNtt16 p := by
  unfold neonPolyNtt16
  have e1 : neonNttStage16 128 1 p = (s1, 2) :=
    Prod.ext hs1.symm (neonNttStage16_snd 128 1 p)
  have e2 : neonNttStage16 64 2 s1 = (s2, 4) :=
    Prod.ext hs2.symm (neonNttStage16_snd 64 2 s1)
  have e3 : neonNttStage16 32 4 s2 = (s3, 8) :=
    Prod.ext hs3.symm (neonNttStage16_snd 32 4 s2)
  have e4 : neonNttStage16 16 8 s3 = (s4, 16) :=
    Prod.ext hs4.symm (neonNttStage16_snd 16 8 s3)
  have e5 : neonNttStage16 8 16 s4 = (s5, 32) :=
    Prod.ext hs5.symm (neonNttStage16_snd 8 16 s4)
  have e6 : neonNttStage16 4 32 s5 = (s6, 64) :=
    Prod.ext hs6.symm (neonNttStage16_snd 4 32 s5)
  have e7 : (neonNttStage16 2 64 s6).1 = s7 := hs7.symm
  rw [e1]; dsimp only
  rw [e2]; dsimp only
  rw [e3]; dsimp only
  rw [e4]; dsimp only
  rw [e5]; dsimp only
  rw [e6]; dsimp only
  rw [e7, hout]

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure
