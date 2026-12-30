/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms

/-!
# Pure Forward Binomial NEON `NTT` & `Vec32` DAG Bridges (`Decaps768ReencNoiseNttPure`)

Proves the pure vector butterfly and 7-stage `Vec32` DAG equivalence between the hardware
instructions at `+0x7a44 .. +0x8a2c` and `PolyVec128 (neonPolyNttBinomial16 p)` in
`mlkem768::incremental::decapsulate_compressed_key` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure

open Arm64 (word32OfBytesLE word64OfBytesLE word128OfBytesLE)
open AtomSep (SimdRegs)
open LibsignalBinary.Generated.Crypto (
  lanon_20fd3809e27370e8d94213001821c248_0Atom
  libcrux_ml_kem_cst16_off3d0Atom
  libcrux_ml_kem_cst16_off3e0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly Poly16 polyNtt zetasTimesMontgomeryR
  neonMontgomeryReduce16 neonMontgomeryMul16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (
  montZetaAt zetaTableAt zetasTimesMontgomeryR_getD zetaTableAt_eq_zetasTimesMontgomeryR
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane16 lane64 pack8x16 pack2x64 dup8x16 ext_lane16
  PolyVec128 lane16_polyVec128 lane16_pack8x16 lane16_dup8x16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdSshr8h simdSqdmulh8h
  simdTbl16b simdTrn1_4s simdTrn2_4s
  lane16_simdAdd8h lane16_simdSub8h lane16_simdMul8h lane16_simdSshr8h
  lane16_simdSqdmulh8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (
  simdBarrett8h lane16_simdBarrett8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  foldl_range_stepK butterflyStage butterflyStage_size butterflyStage_getD
  neonNttStage16 neonNttBinomialLayer7_16 neonPolyNttBinomial16 neonPolyNttBinomial16_spec
  simdMontMul8h lane16_simdMontMul8h
  nttBinomialLayer7VecPair lane16_nttBinomialLayer7VecPair
  nttLayer8hVecPair lane16_nttLayer8hVecPair
  nttLayer4VecPair lane16_nttLayer4VecPair
  nttLayer2VecPair lane16_nttLayer2VecPair
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  simdZip1_2d simdZip2_2d simdIns64 lane64_simdIns64
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure (
  Vec32 hwBarrett8h hwBarrett8h_eq hwMontMulTwisted8h hwMontMulTwisted8h_eq hwStage8Barrett
)

/-! ## 1. Hardware Forward Montgomery Multiply & Closed-Form `neonNttStage16` -/

@[expose] def hwMontMulFwd8h (b zTbl : BitVec 128) : BitVec 128 :=
  simdSub8h
    (simdSshr8h (simdSqdmulh8h b zTbl) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h b (dup8x16 62209#16)) zTbl) (dup8x16 3329#16)) 1)

theorem hwMontMulFwd8h_eq (b zTbl : BitVec 128) : hwMontMulFwd8h b zTbl = simdMontMul8h b zTbl := by
  apply ext_lane16; intro i
  simp only [hwMontMulFwd8h, lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h,
    lane16_simdMul8h, lane16_dup8x16, lane16_simdMontMul8h,
    neonMontgomeryMul16, neonMontgomeryReduce16]
  have hc : lane16 b i * 62209#16 * lane16 zTbl i = lane16 b i * lane16 zTbl i * 62209#16 := by
    rw [BitVec.mul_assoc, BitVec.mul_comm 62209#16 (lane16 zTbl i), ← BitVec.mul_assoc]
  rw [hc]

private theorem simdAdd8h_comm (a b : BitVec 128) : simdAdd8h a b = simdAdd8h b a := by
  apply ext_lane16; intro i
  simp only [lane16_simdAdd8h, BitVec.add_comm]

theorem neonNttStage16_eq_butterfly (len kInit : Nat) (p : Poly16) :
    neonNttStage16 len kInit p =
      (butterflyStage len
        (fun blk a b =>
          let t := neonMontgomeryMul16 b (zetasTimesMontgomeryR.getD (kInit + blk) 0#16)
          (a + t, a - t))
        0#16 p,
       kInit + 256 / (2 * len)) := by
  unfold neonNttStage16 butterflyStage
  exact foldl_range_stepK (256 / (2 * len))
    (fun cur k blk =>
      let start := blk * 2 * len
      (List.range len).foldl
        (fun arr off =>
          let j := start + off
          let a := arr.getD j 0#16
          let b := arr.getD (j + len) 0#16
          let t := neonMontgomeryMul16 b (zetasTimesMontgomeryR.getD k 0#16)
          (arr.set! j (a + t)).set! (j + len) (a - t))
        cur)
    (· + 1) (kInit + ·) kInit (Nat.add_zero kInit) (fun b => (Nat.add_assoc kInit b 1).symm) p

theorem neonNttStage16_size {p : Poly16} (hp : p.size = 256)
    {len : Nat} (hpos : 0 < len) (hdiv : 2 * len ∣ 256) (kInit : Nat) :
    (neonNttStage16 len kInit p).1.size = 256 := by
  rw [neonNttStage16_eq_butterfly]; dsimp only
  exact butterflyStage_size _ 0#16 hp hpos hdiv

theorem neonNttBinomialLayer7_16_eq_butterfly (p : Poly16) :
    neonNttBinomialLayer7_16 p =
      butterflyStage 128 (fun _ a b => let t := b * 0xf9c0#16; (a + t, a - t)) 0#16 p := by
  unfold neonNttBinomialLayer7_16 butterflyStage
  simp only [Nat.reduceMul, Nat.reduceDiv, List.range_one, List.foldl_cons, List.foldl_nil,
    Nat.zero_add]

theorem neonNttBinomialLayer7_16_size {p : Poly16} (hp : p.size = 256) :
    (neonNttBinomialLayer7_16 p).size = 256 := by
  rw [neonNttBinomialLayer7_16_eq_butterfly]
  exact butterflyStage_size _ 0#16 hp (by decide) (by decide)

/-! ## 2. Stage 6 (`len = 4`) & Stage 7 (`len = 2`) Loop-Body Equivalences -/

@[expose] def hwZetaTblFwd4 (c : Nat) : BitVec 128 :=
  simdTbl16b
    ((word32OfBytesLE
      (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (64 + 4 * c) 4)
      0).zeroExtend 128)
    (word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0)

private theorem hwZetaTblFwd4_all :
    ((List.range 16).all fun c =>
      let k := 32 + 2 * c
      hwZetaTblFwd4 c ==
        pack8x16 fun i => if i.val < 4 then montZetaAt k else montZetaAt (k + 1)) = true := by
  decide +kernel

theorem hwZetaTblFwd4_eq {c : Nat} (hc : c < 16) :
    let k := 32 + 2 * c
    hwZetaTblFwd4 c =
      pack8x16 fun i => if i.val < 4 then zetaTableAt k else zetaTableAt (k + 1) := by
  have hm := beq_iff_eq.mp (List.all_eq_true.mp hwZetaTblFwd4_all c (List.mem_range.mpr hc))
  dsimp only at hm ⊢
  rw [hm]; congr 1; funext i
  have h0 : zetaTableAt (32 + 2 * c) = montZetaAt (32 + 2 * c) :=
    (zetaTableAt_eq_zetasTimesMontgomeryR (by omega)).trans (zetasTimesMontgomeryR_getD (by omega))
  have h1 : zetaTableAt (32 + 2 * c + 1) = montZetaAt (32 + 2 * c + 1) :=
    (zetaTableAt_eq_zetasTimesMontgomeryR (by omega)).trans (zetasTimesMontgomeryR_getD (by omega))
  rw [h0, h1]

@[expose] def hwFwdLayer4Pair (vLo vHi zTbl : BitVec 128) : BitVec 128 × BitVec 128 :=
  let a := simdZip1_2d vLo vHi
  let b := simdZip2_2d vLo vHi
  let t := hwMontMulFwd8h b zTbl
  let a' := simdAdd8h t a
  let b' := simdSub8h a t
  (simdIns64 a' 1 (lane64 b' 0), simdZip2_2d a' b')

private theorem simdIns64_1_eq_pack2x64 (x y : BitVec 128) :
    simdIns64 x 1 (lane64 y 0) =
      pack2x64 (fun c => if c.val = 0 then lane64 x 0 else lane64 y 0) := by
  unfold simdIns64; rfl

theorem hwFwdLayer4Pair_eq {c : Nat} (hc : c < 16) (vLo vHi : BitVec 128) :
    hwFwdLayer4Pair vLo vHi (hwZetaTblFwd4 c) = nttLayer4VecPair vLo vHi (32 + 2 * c) := by
  unfold hwFwdLayer4Pair nttLayer4VecPair simdZip1_2d simdZip2_2d
  dsimp only
  rw [simdIns64_1_eq_pack2x64, simdAdd8h_comm, hwMontMulFwd8h_eq, hwZetaTblFwd4_eq hc]

@[expose] def hwZetaTblFwd2 (c : Nat) : BitVec 128 :=
  simdTbl16b
    ((word64OfBytesLE
      (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (128 + 8 * c) 8)
      0).zeroExtend 128)
    (word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0)

private theorem hwZetaTblFwd2_all :
    ((List.range 16).all fun c =>
      let k := 64 + 4 * c
      hwZetaTblFwd2 c ==
        pack8x16 fun i =>
          if i.val / 2 = 0 then montZetaAt k
          else if i.val / 2 = 1 then montZetaAt (k + 2)
          else if i.val / 2 = 2 then montZetaAt (k + 1)
          else montZetaAt (k + 3)) = true := by
  decide +kernel

theorem hwZetaTblFwd2_eq {c : Nat} (hc : c < 16) :
    let k := 64 + 4 * c
    hwZetaTblFwd2 c =
      pack8x16 fun i =>
        if i.val / 2 = 0 then zetaTableAt k
        else if i.val / 2 = 1 then zetaTableAt (k + 2)
        else if i.val / 2 = 2 then zetaTableAt (k + 1)
        else zetaTableAt (k + 3) := by
  have hm := beq_iff_eq.mp (List.all_eq_true.mp hwZetaTblFwd2_all c (List.mem_range.mpr hc))
  dsimp only at hm ⊢
  rw [hm]; congr 1; funext i
  have h0 : zetaTableAt (64 + 4 * c) = montZetaAt (64 + 4 * c) :=
    (zetaTableAt_eq_zetasTimesMontgomeryR (by omega)).trans (zetasTimesMontgomeryR_getD (by omega))
  have h1 : zetaTableAt (64 + 4 * c + 1) = montZetaAt (64 + 4 * c + 1) :=
    (zetaTableAt_eq_zetasTimesMontgomeryR (by omega)).trans (zetasTimesMontgomeryR_getD (by omega))
  have h2 : zetaTableAt (64 + 4 * c + 2) = montZetaAt (64 + 4 * c + 2) :=
    (zetaTableAt_eq_zetasTimesMontgomeryR (by omega)).trans (zetasTimesMontgomeryR_getD (by omega))
  have h3 : zetaTableAt (64 + 4 * c + 3) = montZetaAt (64 + 4 * c + 3) :=
    (zetaTableAt_eq_zetasTimesMontgomeryR (by omega)).trans (zetasTimesMontgomeryR_getD (by omega))
  rw [h0, h1, h2, h3]

@[expose] def hwFwdLayer2Pair (vLo vHi zTbl : BitVec 128) : BitVec 128 × BitVec 128 :=
  let a := simdTrn1_4s vLo vHi
  let b := simdTrn2_4s vLo vHi
  let t := hwMontMulFwd8h b zTbl
  let b' := simdSub8h a t
  let a' := simdAdd8h t a
  (simdTrn1_4s a' b', simdTrn2_4s a' b')

theorem hwFwdLayer2Pair_eq {c : Nat} (hc : c < 16) (vLo vHi : BitVec 128) :
    hwFwdLayer2Pair vLo vHi (hwZetaTblFwd2 c) = nttLayer2VecPair vLo vHi (64 + 4 * c) := by
  unfold hwFwdLayer2Pair nttLayer2VecPair
  dsimp only
  rw [simdAdd8h_comm, hwMontMulFwd8h_eq, hwZetaTblFwd2_eq hc]

theorem polyVec128_fwdNttStage4 {p : Poly16} (hp : p.size = 256) {c : Nat} (hc : c < 16) :
    (PolyVec128 (neonNttStage16 4 32 p).1 ⟨2 * c, by omega⟩,
     PolyVec128 (neonNttStage16 4 32 p).1 ⟨2 * c + 1, by omega⟩) =
      hwFwdLayer4Pair
        (PolyVec128 p ⟨2 * c, by omega⟩)
        (PolyVec128 p ⟨2 * c + 1, by omega⟩)
        (hwZetaTblFwd4 c) := by
  rw [hwFwdLayer4Pair_eq hc]
  apply Prod.ext
  · apply ext_lane16; intro i
    rw [lane16_polyVec128, (lane16_nttLayer4VecPair (by omega) _ _ i).1, neonNttStage16_eq_butterfly]
    dsimp only
    rw [butterflyStage_getD _ 0#16 hp (by decide) (by decide) (by omega)]
    have hdiv : (8 * (2 * c) + i.val) / (2 * 4) = 2 * c := by omega
    have hmod : (8 * (2 * c) + i.val) % (2 * 4) = i.val := by omega
    rw [hdiv, hmod]; dsimp only
    by_cases hlt : i.val < 4
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, lane16_polyVec128, Nat.add_assoc]
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, lane16_polyVec128]
      have hidx : 8 * (2 * c) + i.val - 4 = 8 * (2 * c) + (i.val - 4) := by omega
      rw [hidx]
  · apply ext_lane16; intro i
    rw [lane16_polyVec128, (lane16_nttLayer4VecPair (by omega) _ _ i).2, neonNttStage16_eq_butterfly]
    dsimp only
    rw [butterflyStage_getD _ 0#16 hp (by decide) (by decide) (by omega)]
    have hdiv : (8 * (2 * c + 1) + i.val) / (2 * 4) = 2 * c + 1 := by omega
    have hmod : (8 * (2 * c + 1) + i.val) % (2 * 4) = i.val := by omega
    have hadd : 32 + (2 * c + 1) = 32 + 2 * c + 1 := by omega
    rw [hdiv, hmod]; dsimp only; rw [hadd]
    by_cases hlt : i.val < 4
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, lane16_polyVec128, Nat.add_assoc]
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, lane16_polyVec128]
      have hidx : 8 * (2 * c + 1) + i.val - 4 = 8 * (2 * c + 1) + (i.val - 4) := by omega
      rw [hidx]

theorem polyVec128_fwdNttStage2 {p : Poly16} (hp : p.size = 256) {c : Nat} (hc : c < 16) :
    (PolyVec128 (neonNttStage16 2 64 p).1 ⟨2 * c, by omega⟩,
     PolyVec128 (neonNttStage16 2 64 p).1 ⟨2 * c + 1, by omega⟩) =
      hwFwdLayer2Pair
        (PolyVec128 p ⟨2 * c, by omega⟩)
        (PolyVec128 p ⟨2 * c + 1, by omega⟩)
        (hwZetaTblFwd2 c) := by
  rw [hwFwdLayer2Pair_eq hc]
  apply Prod.ext
  · apply ext_lane16; intro i
    rw [lane16_polyVec128, (lane16_nttLayer2VecPair (by omega) _ _ i).1, neonNttStage16_eq_butterfly]
    dsimp only
    rw [butterflyStage_getD _ 0#16 hp (by decide) (by decide) (by omega)]
    have hdiv : (8 * (2 * c) + i.val) / (2 * 2) = 4 * c + i.val / 4 := by omega
    have hmod : (8 * (2 * c) + i.val) % (2 * 2) = i.val % 4 := by omega
    have hadd : 64 + (4 * c + i.val / 4) = 64 + 4 * c + i.val / 4 := by omega
    rw [hdiv, hmod]; dsimp only; rw [hadd]
    by_cases hlt : i.val % 4 < 2
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, lane16_polyVec128, Nat.add_assoc]
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, lane16_polyVec128]
      have hidx : 8 * (2 * c) + i.val - 2 = 8 * (2 * c) + (i.val - 2) := by omega
      rw [hidx]
  · apply ext_lane16; intro i
    rw [lane16_polyVec128, (lane16_nttLayer2VecPair (by omega) _ _ i).2, neonNttStage16_eq_butterfly]
    dsimp only
    rw [butterflyStage_getD _ 0#16 hp (by decide) (by decide) (by omega)]
    have hdiv : (8 * (2 * c + 1) + i.val) / (2 * 2) = 4 * c + 2 + i.val / 4 := by omega
    have hmod : (8 * (2 * c + 1) + i.val) % (2 * 2) = i.val % 4 := by omega
    have hadd : 64 + (4 * c + 2 + i.val / 4) = 64 + 4 * c + (2 + i.val / 4) := by omega
    rw [hdiv, hmod]; dsimp only; rw [hadd]
    by_cases hlt : i.val % 4 < 2
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, lane16_polyVec128, Nat.add_assoc]
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, lane16_polyVec128]
      have hidx : 8 * (2 * c + 1) + i.val - 2 = 8 * (2 * c + 1) + (i.val - 2) := by omega
      rw [hidx]

/-! ## 3. DAG-Shared `Vec32` Stages 1..5 & Midpoint `+0x8084` State -/

@[elab_as_elim]
private theorem fin32_cases {P : Fin 32 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩)
    (h4 : P ⟨4, by decide⟩) (h5 : P ⟨5, by decide⟩) (h6 : P ⟨6, by decide⟩) (h7 : P ⟨7, by decide⟩)
    (h8 : P ⟨8, by decide⟩) (h9 : P ⟨9, by decide⟩) (h10 : P ⟨10, by decide⟩) (h11 : P ⟨11, by decide⟩)
    (h12 : P ⟨12, by decide⟩) (h13 : P ⟨13, by decide⟩) (h14 : P ⟨14, by decide⟩) (h15 : P ⟨15, by decide⟩)
    (h16 : P ⟨16, by decide⟩) (h17 : P ⟨17, by decide⟩) (h18 : P ⟨18, by decide⟩) (h19 : P ⟨19, by decide⟩)
    (h20 : P ⟨20, by decide⟩) (h21 : P ⟨21, by decide⟩) (h22 : P ⟨22, by decide⟩) (h23 : P ⟨23, by decide⟩)
    (h24 : P ⟨24, by decide⟩) (h25 : P ⟨25, by decide⟩) (h26 : P ⟨26, by decide⟩) (h27 : P ⟨27, by decide⟩)
    (h28 : P ⟨28, by decide⟩) (h29 : P ⟨29, by decide⟩) (h30 : P ⟨30, by decide⟩) (h31 : P ⟨31, by decide⟩)
    (i : Fin 32) : P i := by
  rcases i with ⟨n, hn⟩
  match n with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
  | 8 => exact h8 | 9 => exact h9 | 10 => exact h10 | 11 => exact h11
  | 12 => exact h12 | 13 => exact h13 | 14 => exact h14 | 15 => exact h15
  | 16 => exact h16 | 17 => exact h17 | 18 => exact h18 | 19 => exact h19
  | 20 => exact h20 | 21 => exact h21 | 22 => exact h22 | 23 => exact h23
  | 24 => exact h24 | 25 => exact h25 | 26 => exact h26 | 27 => exact h27
  | 28 => exact h28 | 29 => exact h29 | 30 => exact h30 | 31 => exact h31
  | _ + 32 => omega

@[expose] def hwFwdStage1 (s : Vec32) : Vec32 :=
  Vec32.mk
    (simdAdd8h s.v0 (simdMul8h s.v16 (dup8x16 0xf9c0#16))) (simdAdd8h s.v1 (simdMul8h s.v17 (dup8x16 0xf9c0#16)))
    (simdAdd8h s.v2 (simdMul8h s.v18 (dup8x16 0xf9c0#16))) (simdAdd8h s.v3 (simdMul8h s.v19 (dup8x16 0xf9c0#16)))
    (simdAdd8h s.v4 (simdMul8h s.v20 (dup8x16 0xf9c0#16))) (simdAdd8h s.v5 (simdMul8h s.v21 (dup8x16 0xf9c0#16)))
    (simdAdd8h s.v6 (simdMul8h s.v22 (dup8x16 0xf9c0#16))) (simdAdd8h s.v7 (simdMul8h s.v23 (dup8x16 0xf9c0#16)))
    (simdAdd8h s.v8 (simdMul8h s.v24 (dup8x16 0xf9c0#16))) (simdAdd8h s.v9 (simdMul8h s.v25 (dup8x16 0xf9c0#16)))
    (simdAdd8h s.v10 (simdMul8h s.v26 (dup8x16 0xf9c0#16))) (simdAdd8h s.v11 (simdMul8h s.v27 (dup8x16 0xf9c0#16)))
    (simdAdd8h s.v12 (simdMul8h s.v28 (dup8x16 0xf9c0#16))) (simdAdd8h s.v13 (simdMul8h s.v29 (dup8x16 0xf9c0#16)))
    (simdAdd8h s.v14 (simdMul8h s.v30 (dup8x16 0xf9c0#16))) (simdAdd8h s.v15 (simdMul8h s.v31 (dup8x16 0xf9c0#16)))
    (simdSub8h s.v0 (simdMul8h s.v16 (dup8x16 0xf9c0#16))) (simdSub8h s.v1 (simdMul8h s.v17 (dup8x16 0xf9c0#16)))
    (simdSub8h s.v2 (simdMul8h s.v18 (dup8x16 0xf9c0#16))) (simdSub8h s.v3 (simdMul8h s.v19 (dup8x16 0xf9c0#16)))
    (simdSub8h s.v4 (simdMul8h s.v20 (dup8x16 0xf9c0#16))) (simdSub8h s.v5 (simdMul8h s.v21 (dup8x16 0xf9c0#16)))
    (simdSub8h s.v6 (simdMul8h s.v22 (dup8x16 0xf9c0#16))) (simdSub8h s.v7 (simdMul8h s.v23 (dup8x16 0xf9c0#16)))
    (simdSub8h s.v8 (simdMul8h s.v24 (dup8x16 0xf9c0#16))) (simdSub8h s.v9 (simdMul8h s.v25 (dup8x16 0xf9c0#16)))
    (simdSub8h s.v10 (simdMul8h s.v26 (dup8x16 0xf9c0#16))) (simdSub8h s.v11 (simdMul8h s.v27 (dup8x16 0xf9c0#16)))
    (simdSub8h s.v12 (simdMul8h s.v28 (dup8x16 0xf9c0#16))) (simdSub8h s.v13 (simdMul8h s.v29 (dup8x16 0xf9c0#16)))
    (simdSub8h s.v14 (simdMul8h s.v30 (dup8x16 0xf9c0#16))) (simdSub8h s.v15 (simdMul8h s.v31 (dup8x16 0xf9c0#16)))

@[expose] def hwFwdStage2 (s : Vec32) : Vec32 :=
  Vec32.mk
    (simdAdd8h (hwMontMulTwisted8h s.v8 2) s.v0) (simdAdd8h (hwMontMulTwisted8h s.v9 2) s.v1) (simdAdd8h (hwMontMulTwisted8h s.v10 2) s.v2) (simdAdd8h (hwMontMulTwisted8h s.v11 2) s.v3)
    (simdAdd8h (hwMontMulTwisted8h s.v12 2) s.v4) (simdAdd8h (hwMontMulTwisted8h s.v13 2) s.v5) (simdAdd8h (hwMontMulTwisted8h s.v14 2) s.v6) (simdAdd8h (hwMontMulTwisted8h s.v15 2) s.v7)
    (simdSub8h s.v0 (hwMontMulTwisted8h s.v8 2)) (simdSub8h s.v1 (hwMontMulTwisted8h s.v9 2)) (simdSub8h s.v2 (hwMontMulTwisted8h s.v10 2)) (simdSub8h s.v3 (hwMontMulTwisted8h s.v11 2))
    (simdSub8h s.v4 (hwMontMulTwisted8h s.v12 2)) (simdSub8h s.v5 (hwMontMulTwisted8h s.v13 2)) (simdSub8h s.v6 (hwMontMulTwisted8h s.v14 2)) (simdSub8h s.v7 (hwMontMulTwisted8h s.v15 2))
    (simdAdd8h (hwMontMulTwisted8h s.v24 3) s.v16) (simdAdd8h (hwMontMulTwisted8h s.v25 3) s.v17) (simdAdd8h (hwMontMulTwisted8h s.v26 3) s.v18) (simdAdd8h (hwMontMulTwisted8h s.v27 3) s.v19)
    (simdAdd8h (hwMontMulTwisted8h s.v28 3) s.v20) (simdAdd8h (hwMontMulTwisted8h s.v29 3) s.v21) (simdAdd8h (hwMontMulTwisted8h s.v30 3) s.v22) (simdAdd8h (hwMontMulTwisted8h s.v31 3) s.v23)
    (simdSub8h s.v16 (hwMontMulTwisted8h s.v24 3)) (simdSub8h s.v17 (hwMontMulTwisted8h s.v25 3)) (simdSub8h s.v18 (hwMontMulTwisted8h s.v26 3)) (simdSub8h s.v19 (hwMontMulTwisted8h s.v27 3))
    (simdSub8h s.v20 (hwMontMulTwisted8h s.v28 3)) (simdSub8h s.v21 (hwMontMulTwisted8h s.v29 3)) (simdSub8h s.v22 (hwMontMulTwisted8h s.v30 3)) (simdSub8h s.v23 (hwMontMulTwisted8h s.v31 3))

@[expose] def hwFwdStage3 (s : Vec32) : Vec32 :=
  Vec32.mk
    (simdAdd8h (hwMontMulTwisted8h s.v4 4) s.v0) (simdAdd8h (hwMontMulTwisted8h s.v5 4) s.v1) (simdAdd8h (hwMontMulTwisted8h s.v6 4) s.v2) (simdAdd8h (hwMontMulTwisted8h s.v7 4) s.v3)
    (simdSub8h s.v0 (hwMontMulTwisted8h s.v4 4)) (simdSub8h s.v1 (hwMontMulTwisted8h s.v5 4)) (simdSub8h s.v2 (hwMontMulTwisted8h s.v6 4)) (simdSub8h s.v3 (hwMontMulTwisted8h s.v7 4))
    (simdAdd8h (hwMontMulTwisted8h s.v12 5) s.v8) (simdAdd8h (hwMontMulTwisted8h s.v13 5) s.v9) (simdAdd8h (hwMontMulTwisted8h s.v14 5) s.v10) (simdAdd8h (hwMontMulTwisted8h s.v15 5) s.v11)
    (simdSub8h s.v8 (hwMontMulTwisted8h s.v12 5)) (simdSub8h s.v9 (hwMontMulTwisted8h s.v13 5)) (simdSub8h s.v10 (hwMontMulTwisted8h s.v14 5)) (simdSub8h s.v11 (hwMontMulTwisted8h s.v15 5))
    (simdAdd8h (hwMontMulTwisted8h s.v20 6) s.v16) (simdAdd8h (hwMontMulTwisted8h s.v21 6) s.v17) (simdAdd8h (hwMontMulTwisted8h s.v22 6) s.v18) (simdAdd8h (hwMontMulTwisted8h s.v23 6) s.v19)
    (simdSub8h s.v16 (hwMontMulTwisted8h s.v20 6)) (simdSub8h s.v17 (hwMontMulTwisted8h s.v21 6)) (simdSub8h s.v18 (hwMontMulTwisted8h s.v22 6)) (simdSub8h s.v19 (hwMontMulTwisted8h s.v23 6))
    (simdAdd8h (hwMontMulTwisted8h s.v28 7) s.v24) (simdAdd8h (hwMontMulTwisted8h s.v29 7) s.v25) (simdAdd8h (hwMontMulTwisted8h s.v30 7) s.v26) (simdAdd8h (hwMontMulTwisted8h s.v31 7) s.v27)
    (simdSub8h s.v24 (hwMontMulTwisted8h s.v28 7)) (simdSub8h s.v25 (hwMontMulTwisted8h s.v29 7)) (simdSub8h s.v26 (hwMontMulTwisted8h s.v30 7)) (simdSub8h s.v27 (hwMontMulTwisted8h s.v31 7))

@[expose] def hwFwdStage4 (s : Vec32) : Vec32 :=
  Vec32.mk
    (simdAdd8h (hwMontMulTwisted8h s.v2 8) s.v0) (simdAdd8h (hwMontMulTwisted8h s.v3 8) s.v1) (simdSub8h s.v0 (hwMontMulTwisted8h s.v2 8)) (simdSub8h s.v1 (hwMontMulTwisted8h s.v3 8))
    (simdAdd8h (hwMontMulTwisted8h s.v6 9) s.v4) (simdAdd8h (hwMontMulTwisted8h s.v7 9) s.v5) (simdSub8h s.v4 (hwMontMulTwisted8h s.v6 9)) (simdSub8h s.v5 (hwMontMulTwisted8h s.v7 9))
    (simdAdd8h (hwMontMulTwisted8h s.v10 10) s.v8) (simdAdd8h (hwMontMulTwisted8h s.v11 10) s.v9) (simdSub8h s.v8 (hwMontMulTwisted8h s.v10 10)) (simdSub8h s.v9 (hwMontMulTwisted8h s.v11 10))
    (simdAdd8h (hwMontMulTwisted8h s.v14 11) s.v12) (simdAdd8h (hwMontMulTwisted8h s.v15 11) s.v13) (simdSub8h s.v12 (hwMontMulTwisted8h s.v14 11)) (simdSub8h s.v13 (hwMontMulTwisted8h s.v15 11))
    (simdAdd8h (hwMontMulTwisted8h s.v18 12) s.v16) (simdAdd8h (hwMontMulTwisted8h s.v19 12) s.v17) (simdSub8h s.v16 (hwMontMulTwisted8h s.v18 12)) (simdSub8h s.v17 (hwMontMulTwisted8h s.v19 12))
    (simdAdd8h (hwMontMulTwisted8h s.v22 13) s.v20) (simdAdd8h (hwMontMulTwisted8h s.v23 13) s.v21) (simdSub8h s.v20 (hwMontMulTwisted8h s.v22 13)) (simdSub8h s.v21 (hwMontMulTwisted8h s.v23 13))
    (simdAdd8h (hwMontMulTwisted8h s.v26 14) s.v24) (simdAdd8h (hwMontMulTwisted8h s.v27 14) s.v25) (simdSub8h s.v24 (hwMontMulTwisted8h s.v26 14)) (simdSub8h s.v25 (hwMontMulTwisted8h s.v27 14))
    (simdAdd8h (hwMontMulTwisted8h s.v30 15) s.v28) (simdAdd8h (hwMontMulTwisted8h s.v31 15) s.v29) (simdSub8h s.v28 (hwMontMulTwisted8h s.v30 15)) (simdSub8h s.v29 (hwMontMulTwisted8h s.v31 15))

@[expose] def hwFwdStage5 (s : Vec32) : Vec32 :=
  Vec32.mk
    (simdAdd8h (hwMontMulTwisted8h s.v1 16) s.v0) (simdSub8h s.v0 (hwMontMulTwisted8h s.v1 16)) (simdAdd8h (hwMontMulTwisted8h s.v3 17) s.v2) (simdSub8h s.v2 (hwMontMulTwisted8h s.v3 17))
    (simdAdd8h (hwMontMulTwisted8h s.v5 18) s.v4) (simdSub8h s.v4 (hwMontMulTwisted8h s.v5 18)) (simdAdd8h (hwMontMulTwisted8h s.v7 19) s.v6) (simdSub8h s.v6 (hwMontMulTwisted8h s.v7 19))
    (simdAdd8h (hwMontMulTwisted8h s.v9 20) s.v8) (simdSub8h s.v8 (hwMontMulTwisted8h s.v9 20)) (simdAdd8h (hwMontMulTwisted8h s.v11 21) s.v10) (simdSub8h s.v10 (hwMontMulTwisted8h s.v11 21))
    (simdAdd8h (hwMontMulTwisted8h s.v13 22) s.v12) (simdSub8h s.v12 (hwMontMulTwisted8h s.v13 22)) (simdAdd8h (hwMontMulTwisted8h s.v15 23) s.v14) (simdSub8h s.v14 (hwMontMulTwisted8h s.v15 23))
    (simdAdd8h (hwMontMulTwisted8h s.v17 24) s.v16) (simdSub8h s.v16 (hwMontMulTwisted8h s.v17 24)) (simdAdd8h (hwMontMulTwisted8h s.v19 25) s.v18) (simdSub8h s.v18 (hwMontMulTwisted8h s.v19 25))
    (simdAdd8h (hwMontMulTwisted8h s.v21 26) s.v20) (simdSub8h s.v20 (hwMontMulTwisted8h s.v21 26)) (simdAdd8h (hwMontMulTwisted8h s.v23 27) s.v22) (simdSub8h s.v22 (hwMontMulTwisted8h s.v23 27))
    (simdAdd8h (hwMontMulTwisted8h s.v25 28) s.v24) (simdSub8h s.v24 (hwMontMulTwisted8h s.v25 28)) (simdAdd8h (hwMontMulTwisted8h s.v27 29) s.v26) (simdSub8h s.v26 (hwMontMulTwisted8h s.v27 29))
    (simdAdd8h (hwMontMulTwisted8h s.v29 30) s.v28) (simdSub8h s.v28 (hwMontMulTwisted8h s.v29 30)) (simdAdd8h (hwMontMulTwisted8h s.v31 31) s.v30) (simdSub8h s.v30 (hwMontMulTwisted8h s.v31 31))

@[expose] def hwFwdStages1To5Vecs (inVecs : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 :=
  let s0 := Vec32.ofFn inVecs
  let s1 := hwFwdStage1 s0
  let s2 := hwFwdStage2 s1
  let s3 := hwFwdStage3 s2
  let s4 := hwFwdStage4 s3
  let s5 := hwFwdStage5 s4
  s5.get

/-- Exact SIMD register file at `+0x8084` (midpoint of `+0x7a44 .. +0x86cc`). -/
@[expose] def hwFwdNttMidSimd (inVecs : Fin 32 → BitVec 128) : SimdRegs :=
  let s0 := Vec32.ofFn inVecs
  let s1 := hwFwdStage1 s0
  let s2 := hwFwdStage2 s1
  let s3 := hwFwdStage3 s2
  SimdRegs.mk
    (hwMontMulTwisted8h s3.v2 8)
    s2.v18
    (dup8x16 622#16)
    (dup8x16 202#16)
    s3.v19
    (simdSshr8h (simdSqdmulh8h s3.v2 (dup8x16 65365#16)) 1)
    (simdMul8h s3.v7 (dup8x16 27758#16))
    s3.v11
    s3.v18
    s3.v14
    s3.v4
    s2.v29
    s2.v19
    s3.v5
    s3.v17
    s2.v28
    s2.v31
    (dup8x16 3329#16)
    s3.v15
    s3.v23
    s3.v0
    (dup8x16 48842#16)
    s3.v22
    s3.v6
    s3.v7
    (simdSshr8h (simdSqdmulh8h s3.v3 (dup8x16 65365#16)) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h s3.v3 (dup8x16 44629#16)) (dup8x16 3329#16)) 1)
    s3.v9
    (simdMul8h s3.v6 (dup8x16 27758#16))
    s3.v8
    s3.v10
    s3.v1

/-! ## 4. Stage-by-Stage Equivalence to `neonPolyNttBinomial16` -/

private theorem vec32_ofFn_get_eta (s : Vec32) : Vec32.ofFn s.get = s := by
  cases s; rfl

private theorem hwFwdStage1_polyVec128 {p : Poly16} (hp : p.size = 256) :
    hwFwdStage1 (Vec32.ofFn (PolyVec128 p)) =
      Vec32.ofFn (PolyVec128 (neonNttBinomialLayer7_16 p)) := by
  rw [← vec32_ofFn_get_eta (hwFwdStage1 _)]; congr 1; funext vIdx
  have h1 : (hwFwdStage1 (Vec32.ofFn (PolyVec128 p))).get vIdx =
      let pair := nttBinomialLayer7VecPair
        (PolyVec128 p ⟨vIdx.val % 16, by omega⟩) (PolyVec128 p ⟨vIdx.val % 16 + 16, by omega⟩)
      if vIdx.val < 16 then pair.1 else pair.2 := by
    induction vIdx using fin32_cases <;> rfl
  rw [h1]; dsimp only
  apply ext_lane16; intro lane
  rw [lane16_polyVec128, neonNttBinomialLayer7_16_eq_butterfly]
  rw [butterflyStage_getD _ 0#16 hp (by decide) (by decide) (by omega)]
  by_cases hlt : vIdx.val < 16
  · have hm : vIdx.val % 16 = vIdx.val := Nat.mod_eq_of_lt hlt
    have hl : (8 * vIdx.val + lane.val) % (2 * 128) < 128 := by omega
    simp only [hlt, hl, ↓reduceIte, hm,
      (lane16_nttBinomialLayer7VecPair _ _ lane).1, lane16_polyVec128]
    have hb : 8 * (vIdx.val + 16) + lane.val = 8 * vIdx.val + lane.val + 128 := by omega
    rw [hb]
  · have hm : vIdx.val % 16 = vIdx.val - 16 := by omega
    have hl : ¬ ((8 * vIdx.val + lane.val) % (2 * 128) < 128) := by omega
    simp only [hlt, hl, ↓reduceIte, hm,
      (lane16_nttBinomialLayer7VecPair _ _ lane).2, lane16_polyVec128]
    have ha : 8 * (vIdx.val - 16) + lane.val = 8 * vIdx.val + lane.val - 128 := by omega
    have hb : 8 * (vIdx.val - 16 + 16) + lane.val = 8 * vIdx.val + lane.val := by omega
    rw [ha, hb]

private def ValidFwdLen (len : Nat) : Prop :=
  len = 8 ∨ len = 16 ∨ len = 32 ∨ len = 64

private def fwdIa (len : Nat) (hlen : ValidFwdLen len) (vIdx : Fin 32) : Fin 32 :=
  ⟨vIdx.val / (2 * (len / 8)) * (2 * (len / 8)) + vIdx.val % (len / 8),
   by rcases hlen with rfl | rfl | rfl | rfl <;> omega⟩

private def fwdIb (len : Nat) (hlen : ValidFwdLen len) (vIdx : Fin 32) : Fin 32 :=
  ⟨vIdx.val / (2 * (len / 8)) * (2 * (len / 8)) + vIdx.val % (len / 8) + len / 8,
   by rcases hlen with rfl | rfl | rfl | rfl <;> omega⟩

private def WholeFwdStageSpec (len : Nat) (hlen : ValidFwdLen len) (kInit : Nat)
    (stageFn : Vec32 → Vec32) : Prop :=
  ∀ (s : Vec32) (vIdx : Fin 32),
    (stageFn s).get vIdx =
      let pair := nttLayer8hVecPair
        (s.get (fwdIa len hlen vIdx)) (s.get (fwdIb len hlen vIdx))
        (kInit + vIdx.val / (2 * (len / 8)))
      if vIdx.val % (2 * (len / 8)) < len / 8 then pair.1 else pair.2

private theorem wholeFwdStage_polyVec128_eq {p : Poly16} (hp : p.size = 256)
    (len : Nat) (hlen : ValidFwdLen len) (kInit : Nat)
    (stageFn : Vec32 → Vec32) (hStage : WholeFwdStageSpec len hlen kInit stageFn)
    (hkMax : kInit + 16 < 128) :
    stageFn (Vec32.ofFn (PolyVec128 p)) =
      Vec32.ofFn (PolyVec128 (neonNttStage16 len kInit p).1) := by
  rw [← vec32_ofFn_get_eta (stageFn _)]; congr 1; funext vIdx
  rw [hStage]; clear stageFn hStage; dsimp only
  apply ext_lane16; intro lane
  rw [lane16_polyVec128, neonNttStage16_eq_butterfly]; dsimp only
  have hpos : 0 < len := by rcases hlen with rfl | rfl | rfl | rfl <;> decide
  have hdiv : 2 * len ∣ 256 := by rcases hlen with rfl | rfl | rfl | rfl <;> decide
  rw [butterflyStage_getD _ 0#16 hp hpos hdiv (by omega)]
  have hblk : (8 * vIdx.val + lane.val) / (2 * len) = vIdx.val / (2 * (len / 8)) := by
    rcases hlen with rfl | rfl | rfl | rfl <;> omega
  rw [hblk]
  have hk_lt : kInit + vIdx.val / (2 * (len / 8)) < 128 := by
    rcases hlen with rfl | rfl | rfl | rfl <;> omega
  by_cases hhalf : vIdx.val % (2 * (len / 8)) < len / 8
  · have hhalf256 : (8 * vIdx.val + lane.val) % (2 * len) < len := by
      rcases hlen with rfl | rfl | rfl | rfl <;> omega
    simp only [hhalf, hhalf256, ↓reduceIte]
    rw [(lane16_nttLayer8hVecPair hk_lt _ _ lane).1]
    simp only [Vec32.get_ofFn, lane16_polyVec128, fwdIa, fwdIb]
    have ha : 8 * (vIdx.val / (2 * (len / 8)) * (2 * (len / 8)) + vIdx.val % (len / 8)) + lane.val =
        8 * vIdx.val + lane.val := by rcases hlen with rfl | rfl | rfl | rfl <;> omega
    have hb : 8 * (vIdx.val / (2 * (len / 8)) * (2 * (len / 8)) + vIdx.val % (len / 8) + len / 8) + lane.val =
        8 * vIdx.val + lane.val + len := by rcases hlen with rfl | rfl | rfl | rfl <;> omega
    rw [ha, hb]
  · have hhalf256 : ¬ ((8 * vIdx.val + lane.val) % (2 * len) < len) := by
      rcases hlen with rfl | rfl | rfl | rfl <;> omega
    simp only [hhalf, hhalf256, ↓reduceIte]
    rw [(lane16_nttLayer8hVecPair hk_lt _ _ lane).2]
    simp only [Vec32.get_ofFn, lane16_polyVec128, fwdIa, fwdIb]
    have ha : 8 * (vIdx.val / (2 * (len / 8)) * (2 * (len / 8)) + vIdx.val % (len / 8)) + lane.val =
        8 * vIdx.val + lane.val - len := by rcases hlen with rfl | rfl | rfl | rfl <;> omega
    have hb : 8 * (vIdx.val / (2 * (len / 8)) * (2 * (len / 8)) + vIdx.val % (len / 8) + len / 8) + lane.val =
        8 * vIdx.val + lane.val := by rcases hlen with rfl | rfl | rfl | rfl <;> omega
    rw [ha, hb]

private theorem hwFwdStage2_get : WholeFwdStageSpec 64 (by simp [ValidFwdLen]) 2 hwFwdStage2 := by
  intro s vIdx; induction vIdx using fin32_cases <;> (
    dsimp only [hwFwdStage2, Vec32.get, fwdIa, fwdIb, nttLayer8hVecPair]
    simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
    rw [hwMontMulTwisted8h_eq (by decide)]; try exact simdAdd8h_comm _ _)

private theorem hwFwdStage3_get : WholeFwdStageSpec 32 (by simp [ValidFwdLen]) 4 hwFwdStage3 := by
  intro s vIdx; induction vIdx using fin32_cases <;> (
    dsimp only [hwFwdStage3, Vec32.get, fwdIa, fwdIb, nttLayer8hVecPair]
    simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
    rw [hwMontMulTwisted8h_eq (by decide)]; try exact simdAdd8h_comm _ _)

private theorem hwFwdStage4_get : WholeFwdStageSpec 16 (by simp [ValidFwdLen]) 8 hwFwdStage4 := by
  intro s vIdx; induction vIdx using fin32_cases <;> (
    dsimp only [hwFwdStage4, Vec32.get, fwdIa, fwdIb, nttLayer8hVecPair]
    simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
    rw [hwMontMulTwisted8h_eq (by decide)]; try exact simdAdd8h_comm _ _)

private theorem hwFwdStage5_get : WholeFwdStageSpec 8 (by simp [ValidFwdLen]) 16 hwFwdStage5 := by
  intro s vIdx; induction vIdx using fin32_cases <;> (
    dsimp only [hwFwdStage5, Vec32.get, fwdIa, fwdIb, nttLayer8hVecPair]
    simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
    rw [hwMontMulTwisted8h_eq (by decide)]; try exact simdAdd8h_comm _ _)

theorem hwFwdNttBinomialFull_polyVec128 {p0 : Poly16} (hp0 : p0.size = 256)
    {v6 v7 : Fin 32 → BitVec 128}
    (hv6 : ∀ (c : Nat) (hc : c < 16),
      (v6 ⟨2 * c, by omega⟩, v6 ⟨2 * c + 1, by omega⟩) =
        hwFwdLayer4Pair (hwFwdStages1To5Vecs (PolyVec128 p0) ⟨2 * c, by omega⟩)
          (hwFwdStages1To5Vecs (PolyVec128 p0) ⟨2 * c + 1, by omega⟩) (hwZetaTblFwd4 c))
    (hv7 : ∀ (c : Nat) (hc : c < 16),
      (v7 ⟨2 * c, by omega⟩, v7 ⟨2 * c + 1, by omega⟩) =
        hwFwdLayer2Pair (v6 ⟨2 * c, by omega⟩)
          (v6 ⟨2 * c + 1, by omega⟩) (hwZetaTblFwd2 c)) :
    (hwStage8Barrett (Vec32.ofFn v7)).get = PolyVec128 (neonPolyNttBinomial16 p0) := by
  unfold neonPolyNttBinomial16
  have hp1_sz := neonNttBinomialLayer7_16_size hp0
  set p1 := neonNttBinomialLayer7_16 p0
  have hs1 := hwFwdStage1_polyVec128 hp0
  have hk2 : (neonNttStage16 64 2 p1).2 = 4 := by rw [neonNttStage16_eq_butterfly]
  have hp2_sz := neonNttStage16_size (len := 64) hp1_sz (by decide) (by decide) 2
  have hs2 := wholeFwdStage_polyVec128_eq hp1_sz 64 (by simp [ValidFwdLen]) 2 hwFwdStage2 hwFwdStage2_get (by decide)
  rcases e2 : neonNttStage16 64 2 p1 with ⟨p2, k2⟩
  rw [e2] at hk2 hp2_sz hs2; dsimp only at hk2 hp2_sz hs2; subst hk2
  have hk3 : (neonNttStage16 32 4 p2).2 = 8 := by rw [neonNttStage16_eq_butterfly]
  have hp3_sz := neonNttStage16_size (len := 32) hp2_sz (by decide) (by decide) 4
  have hs3 := wholeFwdStage_polyVec128_eq hp2_sz 32 (by simp [ValidFwdLen]) 4 hwFwdStage3 hwFwdStage3_get (by decide)
  rcases e3 : neonNttStage16 32 4 p2 with ⟨p3, k3⟩
  rw [e3] at hk3 hp3_sz hs3; dsimp only at hk3 hp3_sz hs3; subst hk3
  have hk4 : (neonNttStage16 16 8 p3).2 = 16 := by rw [neonNttStage16_eq_butterfly]
  have hp4_sz := neonNttStage16_size (len := 16) hp3_sz (by decide) (by decide) 8
  have hs4 := wholeFwdStage_polyVec128_eq hp3_sz 16 (by simp [ValidFwdLen]) 8 hwFwdStage4 hwFwdStage4_get (by decide)
  rcases e4 : neonNttStage16 16 8 p3 with ⟨p4, k4⟩
  rw [e4] at hk4 hp4_sz hs4; dsimp only at hk4 hp4_sz hs4; subst hk4
  have hk5 : (neonNttStage16 8 16 p4).2 = 32 := by rw [neonNttStage16_eq_butterfly]
  have hp5_sz := neonNttStage16_size (len := 8) hp4_sz (by decide) (by decide) 16
  have hs5 := wholeFwdStage_polyVec128_eq hp4_sz 8 (by simp [ValidFwdLen]) 16 hwFwdStage5 hwFwdStage5_get (by decide)
  rcases e5 : neonNttStage16 8 16 p4 with ⟨p5, k5⟩
  rw [e5] at hk5 hp5_sz hs5; dsimp only at hk5 hp5_sz hs5; subst hk5
  have hs15 : hwFwdStages1To5Vecs (PolyVec128 p0) = PolyVec128 p5 := by
    unfold hwFwdStages1To5Vecs; dsimp only
    rw [hs1, hs2, hs3, hs4, hs5]; funext i; exact Vec32.get_ofFn _ i
  have hk6 : (neonNttStage16 4 32 p5).2 = 64 := by rw [neonNttStage16_eq_butterfly]
  have hp6_sz := neonNttStage16_size (len := 4) hp5_sz (by decide) (by decide) 32
  have heq6 : v6 = PolyVec128 (neonNttStage16 4 32 p5).1 := by
    funext ⟨idx, hidx⟩
    have hc : idx / 2 < 16 := by omega
    have hv6c := hv6 (idx / 2) hc
    rw [hs15] at hv6c
    have hpair := hv6c.trans (polyVec128_fwdNttStage4 hp5_sz hc).symm
    by_cases he : idx % 2 = 0
    · have h0 : 2 * (idx / 2) = idx := by omega
      simpa [h0] using congrArg Prod.fst hpair
    · have h1 : 2 * (idx / 2) + 1 = idx := by omega
      simpa [h1] using congrArg Prod.snd hpair
  rcases e6 : neonNttStage16 4 32 p5 with ⟨p6, k6⟩
  rw [e6] at hk6 hp6_sz heq6; dsimp only at hk6 hp6_sz heq6; subst hk6 heq6
  have hp7_sz := neonNttStage16_size (len := 2) hp6_sz (by decide) (by decide) 64
  have heq7 : v7 = PolyVec128 (neonNttStage16 2 64 p6).1 := by
    funext ⟨idx, hidx⟩
    have hc : idx / 2 < 16 := by omega
    have hpair := (hv7 (idx / 2) hc).trans (polyVec128_fwdNttStage2 hp6_sz hc).symm
    by_cases he : idx % 2 = 0
    · have h0 : 2 * (idx / 2) = idx := by omega
      simpa [h0] using congrArg Prod.fst hpair
    · have h1 : 2 * (idx / 2) + 1 = idx := by omega
      simpa [h1] using congrArg Prod.snd hpair
  rcases e7 : neonNttStage16 2 64 p6 with ⟨p7, k7⟩
  rw [e7] at hp7_sz heq7; dsimp only at hp7_sz heq7; subst heq7
  simp only [e2, e3, e4, e5, e6, e7]
  funext vIdx; apply ext_lane16; intro lane
  have hb8 : (hwStage8Barrett (Vec32.ofFn (PolyVec128 p7))).get vIdx =
      hwBarrett8h (PolyVec128 p7 vIdx) := by
    induction vIdx using fin32_cases <;> rfl
  rw [hb8, hwBarrett8h_eq, lane16_simdBarrett8h, lane16_polyVec128, lane16_polyVec128]
  have hlt : 8 * vIdx.val + lane.val < 256 := by omega
  simp [Array.getD, hp7_sz, hlt]

theorem polyBounded16_mono {b1 b2 : Int} {p : Poly16} (hle : b1 ≤ b2) (hb : PolyBounded16 b1 p) :
    PolyBounded16 b2 p :=
  ⟨hb.1, fun i hi => ⟨by have := (hb.2 i hi).1; omega, by have := (hb.2 i hi).2; omega⟩⟩

theorem neonPolyNttBinomial16_cbd2_spec {p : Poly16} {f : Poly}
    (hbnd2 : PolyBounded16 2 p) (hrep : PolyRepresents p f) (hf : f.size = 256) :
    (neonPolyNttBinomial16 p).size = 256 ∧
    PolyBounded16 1664 (neonPolyNttBinomial16 p) ∧
    PolyRepresents (neonPolyNttBinomial16 p) (polyNtt f) := by
  have hbnd3 : PolyBounded16 3 p := polyBounded16_mono (by omega) hbnd2
  obtain ⟨_, hb1664, hrep'⟩ := neonPolyNttBinomial16_spec hbnd3 hrep hf
  exact ⟨hb1664.1, hb1664, hrep'⟩

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure
