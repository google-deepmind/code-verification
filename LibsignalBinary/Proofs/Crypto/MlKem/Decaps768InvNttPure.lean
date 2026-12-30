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
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import

/-!
# Shared Pure NEON `InvNTT` Butterfly & `Vec32` DAG Bridges (`Decaps768InvNttPure`)

Proves ONCE the exact machine-level vector butterfly operations (`hwBarrett8h`, `hwMontMulVec8h`,
`hwMontMulTwisted8h`, `hwInvNttLayer2Pair`, `hwInvNttLayer4Pair`, and DAG-shared 32-vector stages
`hwStage3`..`hwStage8Barrett` + mid-point `hwInvNttMidSimd` / `hwInvNttMidPoly`) shared across all
five `invert_ntt_montgomery` executions (`w`, `u'[0..2]`, `v'`) in
`mlkem768::incremental::decapsulate_compressed_key` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure

open Arm64 (word32OfBytesLE word64OfBytesLE word128OfBytesLE)
open AtomSep (SimdRegs)
open LibsignalBinary.Generated.Crypto (
  lanon_20fd3809e27370e8d94213001821c248_0Atom
  libcrux_ml_kem_cst16_off3f0Atom libcrux_ml_kem_cst16_off400Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly16 zetasTimesMontgomeryR
  sqdmulh16 neonBarrettReduce16 neonMontgomeryReduce16 neonMontgomeryMul16
  neonInvNttStage16 neonInvNttMontgomery16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane16 lane64 pack8x16 pack2x64 dup8x16 ext_lane16
  lane16_pack8x16 lane16_dup8x16
  PolyVec128 vec128ToPoly16 vec128ToPoly16_size
  lane16_polyVec128 getD_vec128ToPoly16 polyVec128_vec128ToPoly16 vec128ToPoly16_polyVec128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSshr8h
  simdTbl16b simdTrn1_4s simdTrn2_4s
  lane16_simdAdd8h lane16_simdSub8h lane16_simdMul8h lane16_simdMla8h
  lane16_simdSqdmulh8h lane16_simdSshr8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (
  montZetaAt zetaTableAt zetasTimesMontgomeryR_getD zetaTableAt_eq_zetasTimesMontgomeryR
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  foldl_range_stepK butterflyStage butterflyStage_size butterflyStage_getD
  simdMontMul8h lane16_simdMontMul8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (
  simdBarrett8h lane16_simdBarrett8h simdBarrett8h_eq_mla
  invNttLayer8hVecPair invNttLayer4VecPair invNttLayer2VecPair
  lane16_invNttLayer8hVecPair lane16_invNttLayer4VecPair lane16_invNttLayer2VecPair
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  simdZip1_2d simdZip2_2d
)

/-! ## 1. Hardware `Barrett` & Twisted `MontgomeryMul` Equivalences -/

@[expose] def hwBarrett8h (v : BitVec 128) : BitVec 128 :=
  simdMla8h v
    (simdSshr8h (simdAdd8h (simdSqdmulh8h v (dup8x16 20159#16)) (dup8x16 1024#16)) 11)
    (dup8x16 0xf2ff#16)

theorem hwBarrett8h_eq (v : BitVec 128) : hwBarrett8h v = simdBarrett8h v :=
  simdBarrett8h_eq_mla v

@[expose] def hwMontMulVec8h (d zTbl : BitVec 128) : BitVec 128 :=
  simdSub8h
    (simdSshr8h (simdSqdmulh8h d zTbl) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h d (simdMul8h zTbl (dup8x16 62209#16))) (dup8x16 3329#16)) 1)

theorem hwMontMulVec8h_eq (d zTbl : BitVec 128) : hwMontMulVec8h d zTbl = simdMontMul8h d zTbl := by
  apply ext_lane16; intro i
  simp only [hwMontMulVec8h, lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h,
    lane16_simdMul8h, lane16_dup8x16, lane16_simdMontMul8h,
    neonMontgomeryMul16, neonMontgomeryReduce16, BitVec.mul_assoc]

@[expose] def hwMontZeta (k : Nat) : BitVec 16 :=
  match k with
  | 0 => 64492#16 | 1 => 64778#16 | 2 => 65177#16 | 3 => 64019#16
  | 4 => 1493#16 | 5 => 1422#16 | 6 => 287#16 | 7 => 202#16
  | 8 => 65365#16 | 9 => 622#16 | 10 => 1577#16 | 11 => 182#16
  | 12 => 962#16 | 13 => 64334#16 | 14 => 64062#16 | 15 => 1468#16
  | 16 => 573#16 | 17 => 64211#16 | 18 => 264#16 | 19 => 383#16
  | 20 => 64707#16 | 21 => 1458#16 | 22 => 63934#16 | 23 => 65406#16
  | 24 => 64855#16 | 25 => 1017#16 | 26 => 732#16 | 27 => 608#16
  | 28 => 63994#16 | 29 => 411#16 | 30 => 65331#16 | 31 => 63965#16
  | k => montZetaAt k

@[expose] def hwMontZetaTw (k : Nat) : BitVec 16 :=
  match k with
  | 0 => 65516#16 | 1 => 31498#16 | 2 => 14745#16 | 3 => 787#16
  | 4 => 13525#16 | 5 => 53134#16 | 6 => 28191#16 | 7 => 48842#16
  | 8 => 44629#16 | 9 => 27758#16 | 10 => 61737#16 | 11 => 49846#16
  | 12 => 10690#16 | 13 => 1358#16 | 14 => 54334#16 | 15 => 31164#16
  | 16 => 59709#16 | 17 => 17363#16 | 18 => 39176#16 | 19 => 36479#16
  | 20 => 5571#16 | 21 => 64434#16 | 22 => 21438#16 | 23 => 39294#16
  | 24 => 37463#16 | 25 => 24313#16 | 26 => 55004#16 | 27 => 8800#16
  | 28 => 18426#16 | 29 => 8859#16 | 30 => 26675#16 | 31 => 49373#16
  | k => montZetaAt k * 62209#16

private theorem hwMontZeta_32_all :
    ((List.range 32).all fun k =>
      (hwMontZeta k == montZetaAt k) && (hwMontZetaTw k == montZetaAt k * 62209#16)) = true := by
  decide +kernel

private theorem hwMontZeta_eq (k : Nat) : hwMontZeta k = montZetaAt k := by
  by_cases hk : k < 32
  · have h := List.all_eq_true.mp hwMontZeta_32_all k (List.mem_range.mpr hk)
    simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1
  · match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => omega
    | _ + 32 => rfl

private theorem hwMontZetaTw_eq (k : Nat) : hwMontZetaTw k = montZetaAt k * 62209#16 := by
  by_cases hk : k < 32
  · have h := List.all_eq_true.mp hwMontZeta_32_all k (List.mem_range.mpr hk)
    simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.2
  · match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => omega
    | _ + 32 => rfl

@[expose] def hwMontMulTwisted8h (d : BitVec 128) (k : Nat) : BitVec 128 :=
  simdSub8h
    (simdSshr8h (simdSqdmulh8h d (dup8x16 (hwMontZeta k))) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 (hwMontZetaTw k))) (dup8x16 3329#16)) 1)

theorem hwMontMulTwisted8h_eq {k : Nat} (hk : k < 128) (d : BitVec 128) :
    hwMontMulTwisted8h d k = simdMontMul8h d (dup8x16 (zetaTableAt k)) := by
  apply ext_lane16; intro i
  rw [zetaTableAt_eq_zetasTimesMontgomeryR hk, zetasTimesMontgomeryR_getD hk]
  simp only [hwMontMulTwisted8h, hwMontZeta_eq, hwMontZetaTw_eq,
    lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h,
    lane16_simdMul8h, lane16_dup8x16, lane16_simdMontMul8h,
    neonMontgomeryMul16, neonMontgomeryReduce16, BitVec.mul_assoc]

private theorem simdAdd8h_comm (a b : BitVec 128) : simdAdd8h a b = simdAdd8h b a := by
  apply ext_lane16; intro i
  simp only [lane16_simdAdd8h, BitVec.add_comm]

/-! ## 2. Closed-Form `neonInvNttStage16` Indexing -/

theorem neonInvNttStage16_eq_butterfly (len kInit : Nat) (barrettFirst : Bool) (p : Poly16) :
    neonInvNttStage16 len kInit barrettFirst p =
      (butterflyStage len (fun blk a b =>
        let sum := a + b
        (if barrettFirst then neonBarrettReduce16 sum else sum,
         neonMontgomeryMul16 (b - a) (zetasTimesMontgomeryR.getD (kInit - blk) 0#16))) 0#16 p,
       kInit - 256 / (2 * len)) := by
  unfold neonInvNttStage16 butterflyStage
  exact foldl_range_stepK (256 / (2 * len))
    (fun cur k blk => (List.range len).foldl (fun arr off =>
      let j := blk * 2 * len + off; let a := arr.getD j 0#16; let b := arr.getD (j + len) 0#16
      let sum := a + b
      (arr.set! j (if barrettFirst then neonBarrettReduce16 sum else sum)).set! (j + len)
        (neonMontgomeryMul16 (b - a) (zetasTimesMontgomeryR.getD k 0#16))) cur)
    (· - 1) (kInit - ·) kInit (Nat.sub_zero kInit) (fun b => Nat.sub_sub kInit b 1) p

theorem neonInvNttStage16_size {len kInit : Nat} {barrettFirst : Bool} {p : Poly16}
    (hp : p.size = 256) (hlen : 0 < len) (hdiv : 2 * len ∣ 256) :
    (neonInvNttStage16 len kInit barrettFirst p).1.size = 256 := by
  rw [neonInvNttStage16_eq_butterfly]
  exact butterflyStage_size
    (fun blk a b =>
      let sum := a + b
      let a' := if barrettFirst then neonBarrettReduce16 sum else sum
      let b' := neonMontgomeryMul16 (b - a) (zetasTimesMontgomeryR.getD (kInit - blk) 0#16)
      (a', b'))
    0#16 hp hlen hdiv

/-! ## 3. Stage 1 (`len = 2`) & Stage 2 (`len = 4`) Hardware Loop-Body Equivalences -/

@[expose] def hwZetaTblLayer2 (c : Nat) : BitVec 128 :=
  simdTbl16b
    ((word64OfBytesLE
      (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (248 - 8 * c) 8)
      0).zeroExtend 128)
    (word128OfBytesLE libcrux_ml_kem_cst16_off3f0Atom.bytes 0)

private theorem hwZetaTblLayer2_all :
    ((List.range 16).all fun c =>
      let k := 127 - 4 * c
      hwZetaTblLayer2 c ==
        pack8x16 fun i =>
          if i.val / 2 = 0 then montZetaAt k
          else if i.val / 2 = 1 then montZetaAt (k - 2)
          else if i.val / 2 = 2 then montZetaAt (k - 1)
          else montZetaAt (k - 3)) = true := by
  decide +kernel

theorem hwZetaTblLayer2_eq {c : Nat} (hc : c < 16) :
    let k := 127 - 4 * c
    hwZetaTblLayer2 c =
      pack8x16 fun i =>
        if i.val / 2 = 0 then zetaTableAt k
        else if i.val / 2 = 1 then zetaTableAt (k - 2)
        else if i.val / 2 = 2 then zetaTableAt (k - 1)
        else zetaTableAt (k - 3) := by
  have hm := beq_iff_eq.mp (List.all_eq_true.mp hwZetaTblLayer2_all c (List.mem_range.mpr hc))
  dsimp only at hm ⊢
  rw [hm]
  apply congrArg pack8x16; funext i
  have h0 : zetaTableAt (127 - 4 * c) = montZetaAt (127 - 4 * c) :=
    (zetaTableAt_eq_zetasTimesMontgomeryR (by omega)).trans (zetasTimesMontgomeryR_getD (by omega))
  have h1 : zetaTableAt (127 - 4 * c - 1) = montZetaAt (127 - 4 * c - 1) :=
    (zetaTableAt_eq_zetasTimesMontgomeryR (by omega)).trans (zetasTimesMontgomeryR_getD (by omega))
  have h2 : zetaTableAt (127 - 4 * c - 2) = montZetaAt (127 - 4 * c - 2) :=
    (zetaTableAt_eq_zetasTimesMontgomeryR (by omega)).trans (zetasTimesMontgomeryR_getD (by omega))
  have h3 : zetaTableAt (127 - 4 * c - 3) = montZetaAt (127 - 4 * c - 3) :=
    (zetaTableAt_eq_zetasTimesMontgomeryR (by omega)).trans (zetasTimesMontgomeryR_getD (by omega))
  rw [h0, h1, h2, h3]

@[expose] def hwInvNttLayer2Pair (vLo vHi zTbl : BitVec 128) : BitVec 128 × BitVec 128 :=
  let a := simdTrn1_4s vLo vHi
  let b := simdTrn2_4s vLo vHi
  let a' := hwBarrett8h (simdAdd8h b a)
  let b' := hwMontMulVec8h (simdSub8h b a) zTbl
  (simdTrn1_4s a' b', simdTrn2_4s a' b')

theorem hwInvNttLayer2Pair_eq {c : Nat} (hc : c < 16) (vLo vHi : BitVec 128) :
    hwInvNttLayer2Pair vLo vHi (hwZetaTblLayer2 c) =
      invNttLayer2VecPair vLo vHi (127 - 4 * c) := by
  unfold hwInvNttLayer2Pair invNttLayer2VecPair
  dsimp only
  rw [simdAdd8h_comm, hwBarrett8h_eq, hwMontMulVec8h_eq, hwZetaTblLayer2_eq hc]

@[expose] def hwZetaTblLayer4 (c : Nat) : BitVec 128 :=
  simdTbl16b
    ((word32OfBytesLE
      (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (124 - 4 * c) 4)
      0).zeroExtend 128)
    (word128OfBytesLE libcrux_ml_kem_cst16_off400Atom.bytes 0)

private theorem hwZetaTblLayer4_all :
    ((List.range 16).all fun c =>
      let k := 63 - 2 * c
      hwZetaTblLayer4 c ==
        pack8x16 fun i => if i.val < 4 then montZetaAt k else montZetaAt (k - 1)) = true := by
  decide +kernel

theorem hwZetaTblLayer4_eq {c : Nat} (hc : c < 16) :
    let k := 63 - 2 * c
    hwZetaTblLayer4 c =
      pack8x16 fun i => if i.val < 4 then zetaTableAt k else zetaTableAt (k - 1) := by
  have hm := beq_iff_eq.mp (List.all_eq_true.mp hwZetaTblLayer4_all c (List.mem_range.mpr hc))
  dsimp only at hm ⊢
  rw [hm]
  apply congrArg pack8x16; funext i
  have h0 : zetaTableAt (63 - 2 * c) = montZetaAt (63 - 2 * c) :=
    (zetaTableAt_eq_zetasTimesMontgomeryR (by omega)).trans (zetasTimesMontgomeryR_getD (by omega))
  have h1 : zetaTableAt (63 - 2 * c - 1) = montZetaAt (63 - 2 * c - 1) :=
    (zetaTableAt_eq_zetasTimesMontgomeryR (by omega)).trans (zetasTimesMontgomeryR_getD (by omega))
  rw [h0, h1]

@[expose] def hwInvNttLayer4Pair (vLo vHi zTbl : BitVec 128) : BitVec 128 × BitVec 128 :=
  let a := simdZip1_2d vLo vHi
  let b := simdZip2_2d vLo vHi
  let a' := simdAdd8h b a
  let b' := hwMontMulVec8h (simdSub8h b a) zTbl
  (simdZip1_2d a' b', simdZip2_2d a' b')

theorem hwInvNttLayer4Pair_eq {c : Nat} (hc : c < 16) (vLo vHi : BitVec 128) :
    hwInvNttLayer4Pair vLo vHi (hwZetaTblLayer4 c) =
      invNttLayer4VecPair vLo vHi (63 - 2 * c) := by
  unfold hwInvNttLayer4Pair invNttLayer4VecPair simdZip1_2d simdZip2_2d
  dsimp only
  rw [simdAdd8h_comm, hwMontMulVec8h_eq, hwZetaTblLayer4_eq hc]

theorem polyVec128_invNttStage2 {p : Poly16} (hp : p.size = 256) {c : Nat} (hc : c < 16) :
    (PolyVec128 (neonInvNttStage16 2 127 true p).1 ⟨2 * c, by omega⟩,
     PolyVec128 (neonInvNttStage16 2 127 true p).1 ⟨2 * c + 1, by omega⟩) =
      hwInvNttLayer2Pair
        (PolyVec128 p ⟨2 * c, by omega⟩)
        (PolyVec128 p ⟨2 * c + 1, by omega⟩)
        (hwZetaTblLayer2 c) := by
  rw [hwInvNttLayer2Pair_eq hc]
  apply Prod.ext
  · apply ext_lane16; intro i
    rw [lane16_polyVec128,
      (lane16_invNttLayer2VecPair (by omega) (by omega) _ _ i).1,
      neonInvNttStage16_eq_butterfly]
    dsimp only
    rw [butterflyStage_getD _ 0#16 hp (by decide) (by decide) (by omega)]
    have hdiv : (8 * (2 * c) + i.val) / (2 * 2) = 4 * c + i.val / 4 := by omega
    have hmod : (8 * (2 * c) + i.val) % (2 * 2) = i.val % 4 := by omega
    have hsub : 127 - (4 * c + i.val / 4) = 127 - 4 * c - i.val / 4 := by omega
    rw [hdiv, hmod]
    dsimp only
    rw [hsub]
    by_cases hlt : i.val % 4 < 2
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, lane16_polyVec128, Nat.add_assoc]
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, lane16_polyVec128]
      have hidx : 8 * (2 * c) + i.val - 2 = 8 * (2 * c) + (i.val - 2) := by omega
      rw [hidx]
  · apply ext_lane16; intro i
    rw [lane16_polyVec128,
      (lane16_invNttLayer2VecPair (by omega) (by omega) _ _ i).2,
      neonInvNttStage16_eq_butterfly]
    dsimp only
    rw [butterflyStage_getD _ 0#16 hp (by decide) (by decide) (by omega)]
    have hdiv : (8 * (2 * c + 1) + i.val) / (2 * 2) = 4 * c + 2 + i.val / 4 := by omega
    have hmod : (8 * (2 * c + 1) + i.val) % (2 * 2) = i.val % 4 := by omega
    have hsub : 127 - (4 * c + 2 + i.val / 4) = 127 - 4 * c - (2 + i.val / 4) := by omega
    rw [hdiv, hmod]
    dsimp only
    rw [hsub]
    by_cases hlt : i.val % 4 < 2
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, lane16_polyVec128, Nat.add_assoc]
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, lane16_polyVec128]
      have hidx : 8 * (2 * c + 1) + i.val - 2 = 8 * (2 * c + 1) + (i.val - 2) := by omega
      rw [hidx]

theorem polyVec128_invNttStage4 {p : Poly16} (hp : p.size = 256) {c : Nat} (hc : c < 16) :
    (PolyVec128 (neonInvNttStage16 4 63 false p).1 ⟨2 * c, by omega⟩,
     PolyVec128 (neonInvNttStage16 4 63 false p).1 ⟨2 * c + 1, by omega⟩) =
      hwInvNttLayer4Pair
        (PolyVec128 p ⟨2 * c, by omega⟩)
        (PolyVec128 p ⟨2 * c + 1, by omega⟩)
        (hwZetaTblLayer4 c) := by
  rw [hwInvNttLayer4Pair_eq hc]
  apply Prod.ext
  · apply ext_lane16; intro i
    rw [lane16_polyVec128,
      (lane16_invNttLayer4VecPair (by omega) (by omega) _ _ i).1,
      neonInvNttStage16_eq_butterfly]
    dsimp only
    rw [butterflyStage_getD _ 0#16 hp (by decide) (by decide) (by omega)]
    have hdiv : (8 * (2 * c) + i.val) / (2 * 4) = 2 * c := by omega
    have hmod : (8 * (2 * c) + i.val) % (2 * 4) = i.val := by omega
    rw [hdiv, hmod]
    dsimp only
    by_cases hlt : i.val < 4
    · simp only [hlt, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, lane16_polyVec128, Nat.add_assoc]
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, lane16_polyVec128]
      have hidx : 8 * (2 * c) + i.val - 4 = 8 * (2 * c) + (i.val - 4) := by omega
      rw [hidx]
  · apply ext_lane16; intro i
    rw [lane16_polyVec128,
      (lane16_invNttLayer4VecPair (by omega) (by omega) _ _ i).2,
      neonInvNttStage16_eq_butterfly]
    dsimp only
    rw [butterflyStage_getD _ 0#16 hp (by decide) (by decide) (by omega)]
    have hdiv : (8 * (2 * c + 1) + i.val) / (2 * 4) = 2 * c + 1 := by omega
    have hmod : (8 * (2 * c + 1) + i.val) % (2 * 4) = i.val := by omega
    have hsub : 63 - (2 * c + 1) = 63 - 2 * c - 1 := by omega
    rw [hdiv, hmod]
    dsimp only
    rw [hsub]
    by_cases hlt : i.val < 4
    · simp only [hlt, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, lane16_polyVec128, Nat.add_assoc]
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, lane16_polyVec128]
      have hidx : 8 * (2 * c + 1) + i.val - 4 = 8 * (2 * c + 1) + (i.val - 4) := by omega
      rw [hidx]

/-! ## 4. `Vec32` Container & DAG-Shared Stages 3..7 + Final Barrett -/

structure Vec32 where
  (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 128)
  (v8 v9 v10 v11 v12 v13 v14 v15 : BitVec 128)
  (v16 v17 v18 v19 v20 v21 v22 v23 : BitVec 128)
  (v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128)

@[expose] def Vec32.ofFn (f : Fin 32 → BitVec 128) : Vec32 :=
  Vec32.mk (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) (f ⟨2, by decide⟩) (f ⟨3, by decide⟩) (f ⟨4, by decide⟩) (f ⟨5, by decide⟩) (f ⟨6, by decide⟩) (f ⟨7, by decide⟩) (f ⟨8, by decide⟩) (f ⟨9, by decide⟩) (f ⟨10, by decide⟩) (f ⟨11, by decide⟩) (f ⟨12, by decide⟩) (f ⟨13, by decide⟩) (f ⟨14, by decide⟩) (f ⟨15, by decide⟩) (f ⟨16, by decide⟩) (f ⟨17, by decide⟩) (f ⟨18, by decide⟩) (f ⟨19, by decide⟩) (f ⟨20, by decide⟩) (f ⟨21, by decide⟩) (f ⟨22, by decide⟩) (f ⟨23, by decide⟩) (f ⟨24, by decide⟩) (f ⟨25, by decide⟩) (f ⟨26, by decide⟩) (f ⟨27, by decide⟩) (f ⟨28, by decide⟩) (f ⟨29, by decide⟩) (f ⟨30, by decide⟩) (f ⟨31, by decide⟩)

@[expose] def Vec32.get (s : Vec32) (idx : Fin 32) : BitVec 128 :=
  match idx.val with
  | 0 => s.v0 | 1 => s.v1 | 2 => s.v2 | 3 => s.v3
  | 4 => s.v4 | 5 => s.v5 | 6 => s.v6 | 7 => s.v7
  | 8 => s.v8 | 9 => s.v9 | 10 => s.v10 | 11 => s.v11
  | 12 => s.v12 | 13 => s.v13 | 14 => s.v14 | 15 => s.v15
  | 16 => s.v16 | 17 => s.v17 | 18 => s.v18 | 19 => s.v19
  | 20 => s.v20 | 21 => s.v21 | 22 => s.v22 | 23 => s.v23
  | 24 => s.v24 | 25 => s.v25 | 26 => s.v26 | 27 => s.v27
  | 28 => s.v28 | 29 => s.v29 | 30 => s.v30 | _ => s.v31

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

@[simp] theorem Vec32.get_ofFn (f : Fin 32 → BitVec 128) (idx : Fin 32) :
    (Vec32.ofFn f).get idx = f idx := by
  induction idx using fin32_cases <;> rfl

@[expose] def hwStage3 (s : Vec32) : Vec32 :=
  Vec32.mk
    (simdAdd8h s.v0 s.v1) (hwMontMulTwisted8h (simdSub8h s.v1 s.v0) 31) (simdAdd8h s.v2 s.v3) (hwMontMulTwisted8h (simdSub8h s.v3 s.v2) 30)
    (simdAdd8h s.v4 s.v5) (hwMontMulTwisted8h (simdSub8h s.v5 s.v4) 29) (simdAdd8h s.v6 s.v7) (hwMontMulTwisted8h (simdSub8h s.v7 s.v6) 28)
    (simdAdd8h s.v8 s.v9) (hwMontMulTwisted8h (simdSub8h s.v9 s.v8) 27) (simdAdd8h s.v10 s.v11) (hwMontMulTwisted8h (simdSub8h s.v11 s.v10) 26)
    (simdAdd8h s.v12 s.v13) (hwMontMulTwisted8h (simdSub8h s.v13 s.v12) 25) (simdAdd8h s.v14 s.v15) (hwMontMulTwisted8h (simdSub8h s.v15 s.v14) 24)
    (simdAdd8h s.v16 s.v17) (hwMontMulTwisted8h (simdSub8h s.v17 s.v16) 23) (simdAdd8h s.v18 s.v19) (hwMontMulTwisted8h (simdSub8h s.v19 s.v18) 22)
    (simdAdd8h s.v20 s.v21) (hwMontMulTwisted8h (simdSub8h s.v21 s.v20) 21) (simdAdd8h s.v22 s.v23) (hwMontMulTwisted8h (simdSub8h s.v23 s.v22) 20)
    (simdAdd8h s.v24 s.v25) (hwMontMulTwisted8h (simdSub8h s.v25 s.v24) 19) (simdAdd8h s.v26 s.v27) (hwMontMulTwisted8h (simdSub8h s.v27 s.v26) 18)
    (simdAdd8h s.v28 s.v29) (hwMontMulTwisted8h (simdSub8h s.v29 s.v28) 17) (simdAdd8h s.v30 s.v31) (hwMontMulTwisted8h (simdSub8h s.v31 s.v30) 16)

@[expose] def hwStage4 (s : Vec32) : Vec32 :=
  Vec32.mk
    (hwBarrett8h (simdAdd8h s.v2 s.v0)) (hwBarrett8h (simdAdd8h s.v3 s.v1)) (hwMontMulTwisted8h (simdSub8h s.v2 s.v0) 15) (hwMontMulTwisted8h (simdSub8h s.v3 s.v1) 15)
    (hwBarrett8h (simdAdd8h s.v6 s.v4)) (hwBarrett8h (simdAdd8h s.v7 s.v5)) (hwMontMulTwisted8h (simdSub8h s.v6 s.v4) 14) (hwMontMulTwisted8h (simdSub8h s.v7 s.v5) 14)
    (hwBarrett8h (simdAdd8h s.v10 s.v8)) (hwBarrett8h (simdAdd8h s.v11 s.v9)) (hwMontMulTwisted8h (simdSub8h s.v10 s.v8) 13) (hwMontMulTwisted8h (simdSub8h s.v11 s.v9) 13)
    (hwBarrett8h (simdAdd8h s.v14 s.v12)) (hwBarrett8h (simdAdd8h s.v15 s.v13)) (hwMontMulTwisted8h (simdSub8h s.v14 s.v12) 12) (hwMontMulTwisted8h (simdSub8h s.v15 s.v13) 12)
    (hwBarrett8h (simdAdd8h s.v18 s.v16)) (hwBarrett8h (simdAdd8h s.v19 s.v17)) (hwMontMulTwisted8h (simdSub8h s.v18 s.v16) 11) (hwMontMulTwisted8h (simdSub8h s.v19 s.v17) 11)
    (hwBarrett8h (simdAdd8h s.v22 s.v20)) (hwBarrett8h (simdAdd8h s.v23 s.v21)) (hwMontMulTwisted8h (simdSub8h s.v22 s.v20) 10) (hwMontMulTwisted8h (simdSub8h s.v23 s.v21) 10)
    (hwBarrett8h (simdAdd8h s.v26 s.v24)) (hwBarrett8h (simdAdd8h s.v27 s.v25)) (hwMontMulTwisted8h (simdSub8h s.v26 s.v24) 9) (hwMontMulTwisted8h (simdSub8h s.v27 s.v25) 9)
    (hwBarrett8h (simdAdd8h s.v30 s.v28)) (hwBarrett8h (simdAdd8h s.v31 s.v29)) (hwMontMulTwisted8h (simdSub8h s.v30 s.v28) 8) (hwMontMulTwisted8h (simdSub8h s.v31 s.v29) 8)

@[expose] def hwStage5 (s : Vec32) : Vec32 :=
  Vec32.mk
    (hwBarrett8h (simdAdd8h s.v4 s.v0)) (hwBarrett8h (simdAdd8h s.v5 s.v1)) (hwBarrett8h (simdAdd8h s.v6 s.v2)) (hwBarrett8h (simdAdd8h s.v7 s.v3))
    (hwMontMulTwisted8h (simdSub8h s.v4 s.v0) 7) (hwMontMulTwisted8h (simdSub8h s.v5 s.v1) 7) (hwMontMulTwisted8h (simdSub8h s.v6 s.v2) 7) (hwMontMulTwisted8h (simdSub8h s.v7 s.v3) 7)
    (hwBarrett8h (simdAdd8h s.v12 s.v8)) (hwBarrett8h (simdAdd8h s.v13 s.v9)) (hwBarrett8h (simdAdd8h s.v14 s.v10)) (hwBarrett8h (simdAdd8h s.v15 s.v11))
    (hwMontMulTwisted8h (simdSub8h s.v12 s.v8) 6) (hwMontMulTwisted8h (simdSub8h s.v13 s.v9) 6) (hwMontMulTwisted8h (simdSub8h s.v14 s.v10) 6) (hwMontMulTwisted8h (simdSub8h s.v15 s.v11) 6)
    (hwBarrett8h (simdAdd8h s.v20 s.v16)) (hwBarrett8h (simdAdd8h s.v21 s.v17)) (hwBarrett8h (simdAdd8h s.v22 s.v18)) (hwBarrett8h (simdAdd8h s.v23 s.v19))
    (hwMontMulTwisted8h (simdSub8h s.v20 s.v16) 5) (hwMontMulTwisted8h (simdSub8h s.v21 s.v17) 5) (hwMontMulTwisted8h (simdSub8h s.v22 s.v18) 5) (hwMontMulTwisted8h (simdSub8h s.v23 s.v19) 5)
    (hwBarrett8h (simdAdd8h s.v28 s.v24)) (hwBarrett8h (simdAdd8h s.v29 s.v25)) (hwBarrett8h (simdAdd8h s.v30 s.v26)) (hwBarrett8h (simdAdd8h s.v31 s.v27))
    (hwMontMulTwisted8h (simdSub8h s.v28 s.v24) 4) (hwMontMulTwisted8h (simdSub8h s.v29 s.v25) 4) (hwMontMulTwisted8h (simdSub8h s.v30 s.v26) 4) (hwMontMulTwisted8h (simdSub8h s.v31 s.v27) 4)

@[expose] def hwStage6 (s : Vec32) : Vec32 :=
  Vec32.mk
    (hwBarrett8h (simdAdd8h s.v8 s.v0)) (hwBarrett8h (simdAdd8h s.v9 s.v1)) (hwBarrett8h (simdAdd8h s.v10 s.v2)) (hwBarrett8h (simdAdd8h s.v11 s.v3))
    (hwBarrett8h (simdAdd8h s.v12 s.v4)) (hwBarrett8h (simdAdd8h s.v13 s.v5)) (hwBarrett8h (simdAdd8h s.v14 s.v6)) (hwBarrett8h (simdAdd8h s.v15 s.v7))
    (hwMontMulTwisted8h (simdSub8h s.v8 s.v0) 3) (hwMontMulTwisted8h (simdSub8h s.v9 s.v1) 3) (hwMontMulTwisted8h (simdSub8h s.v10 s.v2) 3) (hwMontMulTwisted8h (simdSub8h s.v11 s.v3) 3)
    (hwMontMulTwisted8h (simdSub8h s.v12 s.v4) 3) (hwMontMulTwisted8h (simdSub8h s.v13 s.v5) 3) (hwMontMulTwisted8h (simdSub8h s.v14 s.v6) 3) (hwMontMulTwisted8h (simdSub8h s.v15 s.v7) 3)
    (hwBarrett8h (simdAdd8h s.v24 s.v16)) (hwBarrett8h (simdAdd8h s.v25 s.v17)) (hwBarrett8h (simdAdd8h s.v26 s.v18)) (hwBarrett8h (simdAdd8h s.v27 s.v19))
    (hwBarrett8h (simdAdd8h s.v28 s.v20)) (hwBarrett8h (simdAdd8h s.v29 s.v21)) (hwBarrett8h (simdAdd8h s.v30 s.v22)) (hwBarrett8h (simdAdd8h s.v31 s.v23))
    (hwMontMulTwisted8h (simdSub8h s.v24 s.v16) 2) (hwMontMulTwisted8h (simdSub8h s.v25 s.v17) 2) (hwMontMulTwisted8h (simdSub8h s.v26 s.v18) 2) (hwMontMulTwisted8h (simdSub8h s.v27 s.v19) 2)
    (hwMontMulTwisted8h (simdSub8h s.v28 s.v20) 2) (hwMontMulTwisted8h (simdSub8h s.v29 s.v21) 2) (hwMontMulTwisted8h (simdSub8h s.v30 s.v22) 2) (hwMontMulTwisted8h (simdSub8h s.v31 s.v23) 2)

@[expose] def hwStage7 (s : Vec32) : Vec32 :=
  Vec32.mk
    (hwBarrett8h (simdAdd8h s.v16 s.v0)) (hwBarrett8h (simdAdd8h s.v17 s.v1)) (hwBarrett8h (simdAdd8h s.v18 s.v2)) (hwBarrett8h (simdAdd8h s.v19 s.v3))
    (hwBarrett8h (simdAdd8h s.v20 s.v4)) (hwBarrett8h (simdAdd8h s.v21 s.v5)) (hwBarrett8h (simdAdd8h s.v22 s.v6)) (hwBarrett8h (simdAdd8h s.v23 s.v7))
    (hwBarrett8h (simdAdd8h s.v24 s.v8)) (hwBarrett8h (simdAdd8h s.v25 s.v9)) (hwBarrett8h (simdAdd8h s.v26 s.v10)) (hwBarrett8h (simdAdd8h s.v27 s.v11))
    (hwBarrett8h (simdAdd8h s.v28 s.v12)) (hwBarrett8h (simdAdd8h s.v29 s.v13)) (hwBarrett8h (simdAdd8h s.v30 s.v14)) (hwBarrett8h (simdAdd8h s.v31 s.v15))
    (hwMontMulTwisted8h (simdSub8h s.v16 s.v0) 1) (hwMontMulTwisted8h (simdSub8h s.v17 s.v1) 1) (hwMontMulTwisted8h (simdSub8h s.v18 s.v2) 1) (hwMontMulTwisted8h (simdSub8h s.v19 s.v3) 1)
    (hwMontMulTwisted8h (simdSub8h s.v20 s.v4) 1) (hwMontMulTwisted8h (simdSub8h s.v21 s.v5) 1) (hwMontMulTwisted8h (simdSub8h s.v22 s.v6) 1) (hwMontMulTwisted8h (simdSub8h s.v23 s.v7) 1)
    (hwMontMulTwisted8h (simdSub8h s.v24 s.v8) 1) (hwMontMulTwisted8h (simdSub8h s.v25 s.v9) 1) (hwMontMulTwisted8h (simdSub8h s.v26 s.v10) 1) (hwMontMulTwisted8h (simdSub8h s.v27 s.v11) 1)
    (hwMontMulTwisted8h (simdSub8h s.v28 s.v12) 1) (hwMontMulTwisted8h (simdSub8h s.v29 s.v13) 1) (hwMontMulTwisted8h (simdSub8h s.v30 s.v14) 1) (hwMontMulTwisted8h (simdSub8h s.v31 s.v15) 1)

@[expose] def hwStage8Barrett (s : Vec32) : Vec32 :=
  Vec32.mk
    (hwBarrett8h s.v0) (hwBarrett8h s.v1) (hwBarrett8h s.v2) (hwBarrett8h s.v3)
    (hwBarrett8h s.v4) (hwBarrett8h s.v5) (hwBarrett8h s.v6) (hwBarrett8h s.v7)
    (hwBarrett8h s.v8) (hwBarrett8h s.v9) (hwBarrett8h s.v10) (hwBarrett8h s.v11)
    (hwBarrett8h s.v12) (hwBarrett8h s.v13) (hwBarrett8h s.v14) (hwBarrett8h s.v15)
    (hwBarrett8h s.v16) (hwBarrett8h s.v17) (hwBarrett8h s.v18) (hwBarrett8h s.v19)
    (hwBarrett8h s.v20) (hwBarrett8h s.v21) (hwBarrett8h s.v22) (hwBarrett8h s.v23)
    (hwBarrett8h s.v24) (hwBarrett8h s.v25) (hwBarrett8h s.v26) (hwBarrett8h s.v27)
    (hwBarrett8h s.v28) (hwBarrett8h s.v29) (hwBarrett8h s.v30) (hwBarrett8h s.v31)

@[expose] def hwInvNttTailVecs (inVecs : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 :=
  let s2 := Vec32.ofFn inVecs
  let s3 := hwStage3 s2
  let s4 := hwStage4 s3
  let s5 := hwStage5 s4
  let s6 := hwStage6 s5
  let s7 := hwStage7 s6
  let s8 := hwStage8Barrett s7
  s8.get

/-- Exact SIMD register file at the shared cut point `+0x29a4` (`InvNTT_w`) / `+0xccb8` (`InvNTT_v`). -/
@[expose] def hwInvNttMidSimd (inVecs : Fin 32 → BitVec 128) (v1Any : BitVec 128) : SimdRegs :=
  let s2 := Vec32.ofFn inVecs
  let s3 := hwStage3 s2
  let s4 := hwStage4 s3
  SimdRegs.mk
    (dup8x16 62207#16)
    v1Any
    (dup8x16 1024#16)
    s4.v17
    s4.v20
    (dup8x16 20159#16)
    s4.v18
    s4.v22
    (simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h s4.v13 s4.v9) (dup8x16 20159#16)) (dup8x16 1024#16)) 11)
    (simdSqdmulh8h (simdSub8h s4.v13 s4.v9) (dup8x16 287#16))
    (dup8x16 65365#16)
    (simdSqdmulh8h (simdMul8h (simdSub8h s4.v13 s4.v9) (dup8x16 28191#16)) (dup8x16 3329#16))
    (simdSub8h s3.v31 s3.v29)
    s4.v10
    s4.v14
    (dup8x16 3329#16)
    s4.v21
    s4.v27
    s4.v26
    s4.v23
    (simdAdd8h s3.v30 s3.v28)
    (simdAdd8h s3.v31 s3.v29)
    (simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h s3.v30 s3.v28) (dup8x16 20159#16)) (dup8x16 1024#16)) 11)
    (simdAdd8h s4.v13 s4.v9)
    (simdAdd8h s4.v14 s4.v10)
    (simdAdd8h s4.v12 s4.v8)
    (simdSqdmulh8h (simdSub8h s4.v12 s4.v8) (dup8x16 287#16))
    (dup8x16 28191#16)
    (dup8x16 287#16)
    (simdSub8h s3.v30 s3.v28)
    (simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h s4.v12 s4.v8) (dup8x16 28191#16)) (dup8x16 3329#16)) 1)
    (simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h s4.v12 s4.v8) (dup8x16 20159#16)) (dup8x16 1024#16)) 11)

/-- Exact 32 polynomial stack-slot vectors `sp+0x5160..0x5360` at `+0x29a4` / `+0xccb8`. -/
@[expose] def hwInvNttMidPoly (inVecs : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 :=
  let s2 := Vec32.ofFn inVecs
  let s3 := hwStage3 s2
  let s4 := hwStage4 s3
  let s5 := hwStage5 s4
  fun idx =>
    if idx.val < 8 then s5.get idx
    else if idx.val < 16 then s4.get idx
    else s3.get idx

/-! ## 5. Stage-by-Stage Equivalence of `hwInvNttTailVecs` to `neonInvNttStage16` -/

private def ValidStageLen (len : Nat) : Prop :=
  len = 8 ∨ len = 16 ∨ len = 32 ∨ len = 64 ∨ len = 128

private def stageIa (len : Nat) (hlen : ValidStageLen len) (vIdx : Fin 32) : Fin 32 :=
  ⟨vIdx.val / (2 * (len / 8)) * (2 * (len / 8)) + vIdx.val % (len / 8),
   by rcases hlen with rfl | rfl | rfl | rfl | rfl <;> omega⟩

private def stageIb (len : Nat) (hlen : ValidStageLen len) (vIdx : Fin 32) : Fin 32 :=
  ⟨vIdx.val / (2 * (len / 8)) * (2 * (len / 8)) + vIdx.val % (len / 8) + len / 8,
   by rcases hlen with rfl | rfl | rfl | rfl | rfl <;> omega⟩

private def WholeStageGetSpec (len : Nat) (hlen : ValidStageLen len) (kInit : Nat)
    (bf : Bool) (stageFn : Vec32 → Vec32) : Prop :=
  ∀ (s : Vec32) (vIdx : Fin 32),
    (stageFn s).get vIdx =
      let pair := invNttLayer8hVecPair bf
        (s.get (stageIa len hlen vIdx)) (s.get (stageIb len hlen vIdx))
        (kInit - vIdx.val / (2 * (len / 8)))
      if vIdx.val % (2 * (len / 8)) < len / 8 then pair.1 else pair.2

private theorem wholeStage_polyVec128_eq {p : Poly16} (hp : p.size = 256)
    (len : Nat) (hlen : ValidStageLen len) (kInit : Nat) (barrettFirst : Bool)
    (stageFn : Vec32 → Vec32) (hStage : WholeStageGetSpec len hlen kInit barrettFirst stageFn)
    (hkInit : kInit < 128) :
    (stageFn (Vec32.ofFn (PolyVec128 p))).get =
      PolyVec128 (neonInvNttStage16 len kInit barrettFirst p).1 := by
  funext vIdx
  rw [hStage]
  clear stageFn hStage
  dsimp only
  apply ext_lane16; intro lane
  rw [lane16_polyVec128, neonInvNttStage16_eq_butterfly]
  dsimp only
  have hpos : 0 < len := by rcases hlen with rfl | rfl | rfl | rfl | rfl <;> decide
  have hdiv : 2 * len ∣ 256 := by rcases hlen with rfl | rfl | rfl | rfl | rfl <;> decide
  have hidx : 8 * vIdx.val + lane.val < 256 := by omega
  rw [butterflyStage_getD _ 0#16 hp hpos hdiv hidx]
  have hblk_eq : (8 * vIdx.val + lane.val) / (2 * len) = vIdx.val / (2 * (len / 8)) := by
    rcases hlen with rfl | rfl | rfl | rfl | rfl <;> omega
  rw [hblk_eq]
  have hk_lt : kInit - vIdx.val / (2 * (len / 8)) < 128 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) hkInit
  by_cases hhalf : vIdx.val % (2 * (len / 8)) < len / 8
  · have hhalf256 : (8 * vIdx.val + lane.val) % (2 * len) < len := by
      rcases hlen with rfl | rfl | rfl | rfl | rfl <;> omega
    simp only [hhalf, hhalf256, ↓reduceIte]
    rw [(lane16_invNttLayer8hVecPair hk_lt barrettFirst _ _ lane).1]
    simp only [Vec32.get_ofFn, lane16_polyVec128, stageIa, stageIb]
    have ha : 8 * (vIdx.val / (2 * (len / 8)) * (2 * (len / 8)) + vIdx.val % (len / 8)) + lane.val =
        8 * vIdx.val + lane.val := by
      rcases hlen with rfl | rfl | rfl | rfl | rfl <;> omega
    have hb : 8 * (vIdx.val / (2 * (len / 8)) * (2 * (len / 8)) + vIdx.val % (len / 8) + len / 8) + lane.val =
        8 * vIdx.val + lane.val + len := by
      rcases hlen with rfl | rfl | rfl | rfl | rfl <;> omega
    rw [ha, hb]
  · have hhalf256 : ¬ ((8 * vIdx.val + lane.val) % (2 * len) < len) := by
      rcases hlen with rfl | rfl | rfl | rfl | rfl <;> omega
    simp only [hhalf, hhalf256, ↓reduceIte]
    rw [(lane16_invNttLayer8hVecPair hk_lt barrettFirst _ _ lane).2]
    simp only [Vec32.get_ofFn, lane16_polyVec128, stageIa, stageIb]
    have ha : 8 * (vIdx.val / (2 * (len / 8)) * (2 * (len / 8)) + vIdx.val % (len / 8)) + lane.val =
        8 * vIdx.val + lane.val - len := by
      rcases hlen with rfl | rfl | rfl | rfl | rfl <;> omega
    have hb : 8 * (vIdx.val / (2 * (len / 8)) * (2 * (len / 8)) + vIdx.val % (len / 8) + len / 8) + lane.val =
        8 * vIdx.val + lane.val := by
      rcases hlen with rfl | rfl | rfl | rfl | rfl <;> omega
    rw [ha, hb]

private theorem hwStage3_get : WholeStageGetSpec 8 (by simp [ValidStageLen]) 31 false hwStage3 := by
  intro s vIdx
  induction vIdx using fin32_cases <;> (
    dsimp only [hwStage3, Vec32.get, stageIa, stageIb, invNttLayer8hVecPair]
    simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
    try rw [hwMontMulTwisted8h_eq (by decide)])

private theorem hwStage4_get : WholeStageGetSpec 16 (by simp [ValidStageLen]) 15 true hwStage4 := by
  intro s vIdx
  induction vIdx using fin32_cases <;> (
    dsimp only [hwStage4, Vec32.get, stageIa, stageIb, invNttLayer8hVecPair]
    simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, ↓reduceIte, hwBarrett8h_eq]
    try rw [hwMontMulTwisted8h_eq (by decide)]
    try exact congrArg simdBarrett8h (simdAdd8h_comm _ _))

private theorem hwStage5_get : WholeStageGetSpec 32 (by simp [ValidStageLen]) 7 true hwStage5 := by
  intro s vIdx
  induction vIdx using fin32_cases <;> (
    dsimp only [hwStage5, Vec32.get, stageIa, stageIb, invNttLayer8hVecPair]
    simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, ↓reduceIte, hwBarrett8h_eq]
    try rw [hwMontMulTwisted8h_eq (by decide)]
    try exact congrArg simdBarrett8h (simdAdd8h_comm _ _))

private theorem hwStage6_get : WholeStageGetSpec 64 (by simp [ValidStageLen]) 3 true hwStage6 := by
  intro s vIdx
  induction vIdx using fin32_cases <;> (
    dsimp only [hwStage6, Vec32.get, stageIa, stageIb, invNttLayer8hVecPair]
    simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, ↓reduceIte, hwBarrett8h_eq]
    try rw [hwMontMulTwisted8h_eq (by decide)]
    try exact congrArg simdBarrett8h (simdAdd8h_comm _ _))

private theorem hwStage7_get : WholeStageGetSpec 128 (by simp [ValidStageLen]) 1 true hwStage7 := by
  intro s vIdx
  induction vIdx using fin32_cases <;> (
    dsimp only [hwStage7, Vec32.get, stageIa, stageIb, invNttLayer8hVecPair]
    simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, ↓reduceIte, hwBarrett8h_eq]
    try rw [hwMontMulTwisted8h_eq (by decide)]
    try exact congrArg simdBarrett8h (simdAdd8h_comm _ _))

private theorem vec32_ofFn_get_eta (s : Vec32) : Vec32.ofFn s.get = s := by
  cases s; rfl

theorem hwInvNttFull_polyVec128 {p0 : Poly16} (hp0 : p0.size = 256)
    {v1 v2 : Fin 32 → BitVec 128}
    (hv1 : ∀ (c : Nat) (hc : c < 16),
      (v1 ⟨2 * c, by omega⟩, v1 ⟨2 * c + 1, by omega⟩) =
        hwInvNttLayer2Pair (PolyVec128 p0 ⟨2 * c, by omega⟩)
          (PolyVec128 p0 ⟨2 * c + 1, by omega⟩) (hwZetaTblLayer2 c))
    (hv2 : ∀ (c : Nat) (hc : c < 16),
      (v2 ⟨2 * c, by omega⟩, v2 ⟨2 * c + 1, by omega⟩) =
        hwInvNttLayer4Pair (v1 ⟨2 * c, by omega⟩)
          (v1 ⟨2 * c + 1, by omega⟩) (hwZetaTblLayer4 c)) :
    hwInvNttTailVecs v2 = PolyVec128 (neonInvNttMontgomery16 p0) := by
  unfold hwInvNttTailVecs neonInvNttMontgomery16
  have heq1 : v1 = PolyVec128 (neonInvNttStage16 2 127 true p0).1 := by
    funext ⟨idx, hidx⟩
    have hc : idx / 2 < 16 := by omega
    have hpair := (hv1 (idx / 2) hc).trans (polyVec128_invNttStage2 hp0 hc).symm
    by_cases he : idx % 2 = 0
    · have h0 : 2 * (idx / 2) = idx := by omega
      simpa [h0] using congrArg Prod.fst hpair
    · have h1 : 2 * (idx / 2) + 1 = idx := by omega
      simpa [h1] using congrArg Prod.snd hpair
  have hk1_eq : (neonInvNttStage16 2 127 true p0).2 = 63 := by
    rw [neonInvNttStage16_eq_butterfly]
  have hp1_sz : (neonInvNttStage16 2 127 true p0).1.size = 256 :=
    neonInvNttStage16_size hp0 (by decide) (by decide)
  rcases e1 : neonInvNttStage16 2 127 true p0 with ⟨p1, k1⟩
  rw [e1] at heq1 hk1_eq hp1_sz
  dsimp only at heq1 hk1_eq hp1_sz
  subst heq1 hk1_eq
  have heq2 : v2 = PolyVec128 (neonInvNttStage16 4 63 false p1).1 := by
    funext ⟨idx, hidx⟩
    have hc : idx / 2 < 16 := by omega
    have hpair := (hv2 (idx / 2) hc).trans (polyVec128_invNttStage4 hp1_sz hc).symm
    by_cases he : idx % 2 = 0
    · have h0 : 2 * (idx / 2) = idx := by omega
      simpa [h0] using congrArg Prod.fst hpair
    · have h1 : 2 * (idx / 2) + 1 = idx := by omega
      simpa [h1] using congrArg Prod.snd hpair
  have hk2_eq : (neonInvNttStage16 4 63 false p1).2 = 31 := by
    rw [neonInvNttStage16_eq_butterfly]
  have hp2_sz : (neonInvNttStage16 4 63 false p1).1.size = 256 :=
    neonInvNttStage16_size hp1_sz (by decide) (by decide)
  rcases e2 : neonInvNttStage16 4 63 false p1 with ⟨p2, k2⟩
  rw [e2] at heq2 hk2_eq hp2_sz
  dsimp only at heq2 hk2_eq hp2_sz
  subst heq2 hk2_eq
  have hs3 : hwStage3 (Vec32.ofFn (PolyVec128 p2)) =
      Vec32.ofFn (PolyVec128 (neonInvNttStage16 8 31 false p2).1) := by
    rw [← vec32_ofFn_get_eta (hwStage3 _),
      wholeStage_polyVec128_eq hp2_sz 8 (by simp [ValidStageLen]) 31 false hwStage3 hwStage3_get (by decide)]
  have hk3_eq : (neonInvNttStage16 8 31 false p2).2 = 15 := by
    rw [neonInvNttStage16_eq_butterfly]
  have hp3_sz : (neonInvNttStage16 8 31 false p2).1.size = 256 :=
    neonInvNttStage16_size hp2_sz (by decide) (by decide)
  rcases e3 : neonInvNttStage16 8 31 false p2 with ⟨p3, k3⟩
  rw [e3] at hs3 hk3_eq hp3_sz
  dsimp only at hs3 hk3_eq hp3_sz
  subst hk3_eq
  have hs4 : hwStage4 (Vec32.ofFn (PolyVec128 p3)) =
      Vec32.ofFn (PolyVec128 (neonInvNttStage16 16 15 true p3).1) := by
    rw [← vec32_ofFn_get_eta (hwStage4 _),
      wholeStage_polyVec128_eq hp3_sz 16 (by simp [ValidStageLen]) 15 true hwStage4 hwStage4_get (by decide)]
  have hk4_eq : (neonInvNttStage16 16 15 true p3).2 = 7 := by
    rw [neonInvNttStage16_eq_butterfly]
  have hp4_sz : (neonInvNttStage16 16 15 true p3).1.size = 256 :=
    neonInvNttStage16_size hp3_sz (by decide) (by decide)
  rcases e4 : neonInvNttStage16 16 15 true p3 with ⟨p4, k4⟩
  rw [e4] at hs4 hk4_eq hp4_sz
  dsimp only at hs4 hk4_eq hp4_sz
  subst hk4_eq
  have hs5 : hwStage5 (Vec32.ofFn (PolyVec128 p4)) =
      Vec32.ofFn (PolyVec128 (neonInvNttStage16 32 7 true p4).1) := by
    rw [← vec32_ofFn_get_eta (hwStage5 _),
      wholeStage_polyVec128_eq hp4_sz 32 (by simp [ValidStageLen]) 7 true hwStage5 hwStage5_get (by decide)]
  have hk5_eq : (neonInvNttStage16 32 7 true p4).2 = 3 := by
    rw [neonInvNttStage16_eq_butterfly]
  have hp5_sz : (neonInvNttStage16 32 7 true p4).1.size = 256 :=
    neonInvNttStage16_size hp4_sz (by decide) (by decide)
  rcases e5 : neonInvNttStage16 32 7 true p4 with ⟨p5, k5⟩
  rw [e5] at hs5 hk5_eq hp5_sz
  dsimp only at hs5 hk5_eq hp5_sz
  subst hk5_eq
  have hs6 : hwStage6 (Vec32.ofFn (PolyVec128 p5)) =
      Vec32.ofFn (PolyVec128 (neonInvNttStage16 64 3 true p5).1) := by
    rw [← vec32_ofFn_get_eta (hwStage6 _),
      wholeStage_polyVec128_eq hp5_sz 64 (by simp [ValidStageLen]) 3 true hwStage6 hwStage6_get (by decide)]
  have hk6_eq : (neonInvNttStage16 64 3 true p5).2 = 1 := by
    rw [neonInvNttStage16_eq_butterfly]
  have hp6_sz : (neonInvNttStage16 64 3 true p5).1.size = 256 :=
    neonInvNttStage16_size hp5_sz (by decide) (by decide)
  rcases e6 : neonInvNttStage16 64 3 true p5 with ⟨p6, k6⟩
  rw [e6] at hs6 hk6_eq hp6_sz
  dsimp only at hs6 hk6_eq hp6_sz
  subst hk6_eq
  have hs7 : hwStage7 (Vec32.ofFn (PolyVec128 p6)) =
      Vec32.ofFn (PolyVec128 (neonInvNttStage16 128 1 true p6).1) := by
    rw [← vec32_ofFn_get_eta (hwStage7 _),
      wholeStage_polyVec128_eq hp6_sz 128 (by simp [ValidStageLen]) 1 true hwStage7 hwStage7_get (by decide)]
  have hp7_sz : (neonInvNttStage16 128 1 true p6).1.size = 256 :=
    neonInvNttStage16_size hp6_sz (by decide) (by decide)
  rcases e7 : neonInvNttStage16 128 1 true p6 with ⟨p7, k7⟩
  rw [e7] at hs7 hp7_sz
  dsimp only at hs7 hp7_sz
  simp only [e2, e3, e4, e5, e6, e7]
  rw [hs3, hs4, hs5, hs6, hs7]
  funext vIdx
  apply ext_lane16; intro lane
  have hb8 : (hwStage8Barrett (Vec32.ofFn (PolyVec128 p7))).get vIdx =
      hwBarrett8h (PolyVec128 p7 vIdx) := by
    induction vIdx using fin32_cases <;> rfl
  rw [hb8, hwBarrett8h_eq, lane16_simdBarrett8h, lane16_polyVec128, lane16_polyVec128]
  have hlt : 8 * vIdx.val + lane.val < 256 := by omega
  simp [Array.getD, hp7_sz, hlt]

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure
