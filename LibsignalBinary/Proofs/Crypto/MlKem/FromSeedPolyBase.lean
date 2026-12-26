/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import

/-!
# Forward Binomial NTT, Barrett, & `polyAdd16` Vector Bridges (`FromSeedPolyBase`)

Vector-level forward NTT stage combinators (`vecBinomLayer7`, `vecStage8h`, `vecStage4`,
`vecStage2`, `vecBarrett`, `vecPolyAdd`) and instruction-level AdvSIMD rewrite lemmas for
`generate_keypair_compressed` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase

open Arm64 (word16OfBytesLE word32OfBytesLE word64OfBytesLE)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (zetaAtom zetaAtom_word16)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (array_ext_getD getD_ofFn_256)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (ext_lane64)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  simdZip1_2d simdZip2_2d simdIns64
  lane64_simdZip1_2d lane64_simdZip2_2d lane64_simdIns64
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly16 zetasTimesMontgomeryR neonMontgomeryReduce16
  neonMontgomeryMul16 neonBarrettReduce16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane16 lane64 ext_lane16 pack8x16 pack2x64 dup8x16
  PolyVec128 vec128ToPoly16 vec128ToPoly16_size getD_vec128ToPoly16
  lane16_polyVec128 vec128ToPoly16_polyVec128 lane16_dup8x16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSshr8h
  simdTbl16b simdTrn1_4s simdTrn2_4s
  lane16_simdAdd8h lane16_simdSub8h lane16_simdMul8h lane16_simdMla8h
  lane16_simdSqdmulh8h lane16_simdSshr8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (
  montZetaAt zetaTableAt zetaTableAt_eq_zetasTimesMontgomeryR
  zetasTimesMontgomeryR_getD montgomery_precomp_mul barrett_mla_0xf2ff
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  foldl_range_stepK butterflyStage butterflyStage_size butterflyStage_getD
  neonNttStage16 neonNttBinomialLayer7_16 neonPolyNttBinomial16 simdMontMul8h
  lane16_simdMontMul8h nttBinomialLayer7VecPair lane16_nttBinomialLayer7VecPair
  nttLayer8hVecPair lane16_nttLayer8hVecPair nttLayer4VecPair lane16_nttLayer4VecPair
  nttLayer2VecPair lane16_nttLayer2VecPair
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (
  simdBarrett8h lane16_simdBarrett8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (polyAdd16)

/-! ## 1. Vector-Level `polyAdd16` & Forward Binomial NTT / Barrett Stage Bridges -/

@[expose] def vecPolyAdd (u w : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 :=
  fun k => simdAdd8h (u k) (w k)

theorem vecPolyAdd_spec (u w : Fin 32 → BitVec 128) :
    vec128ToPoly16 (vecPolyAdd u w) = polyAdd16 (vec128ToPoly16 u) (vec128ToPoly16 w) := by
  apply array_ext_getD 0#16 (vec128ToPoly16_size _) (by simp [polyAdd16])
  intro idx hidx
  rw [getD_vec128ToPoly16 _ idx hidx, polyAdd16, getD_ofFn_256 _ _ _ hidx]
  dsimp only [vecPolyAdd]
  rw [getD_vec128ToPoly16 _ idx hidx, getD_vec128ToPoly16 _ idx hidx, lane16_simdAdd8h]

theorem polyVec128_polyAdd16 (a b : Poly16) (k : Fin 32) :
    PolyVec128 (polyAdd16 a b) k = simdAdd8h (PolyVec128 a k) (PolyVec128 b k) := by
  apply ext_lane16; intro i
  rw [lane16_polyVec128, lane16_simdAdd8h, lane16_polyVec128, lane16_polyVec128,
    polyAdd16, getD_ofFn_256 _ _ _ (by omega)]

theorem polyAdd16_comm (a b : Poly16) : polyAdd16 a b = polyAdd16 b a := by
  apply array_ext_getD 0#16 (by simp [polyAdd16]) (by simp [polyAdd16])
  intro idx hidx
  rw [polyAdd16, getD_ofFn_256 _ _ _ hidx, polyAdd16, getD_ofFn_256 _ _ _ hidx]
  exact BitVec.add_comm _ _

theorem polyAdd16_zero_right {a : Poly16} (ha : a.size = 256) :
    polyAdd16 a (vec128ToPoly16 (fun _ => 0#128)) = a := by
  apply array_ext_getD 0#16 (by simp [polyAdd16]) ha
  intro idx hidx
  rw [polyAdd16, getD_ofFn_256 _ _ _ hidx, getD_vec128ToPoly16 _ idx hidx]
  simp [lane16]

private theorem neonNttStage16_eq_butterfly (len kInit : Nat) (q : Poly16) :
    neonNttStage16 len kInit q =
      (butterflyStage len
        (fun blk a b =>
          let t := neonMontgomeryMul16 b (zetasTimesMontgomeryR.getD (kInit + blk) 0#16)
          (a + t, a - t))
        0#16 q,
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
    (· + 1) (kInit + ·) kInit (Nat.add_zero kInit) (fun b => (Nat.add_assoc kInit b 1).symm) q

@[expose] def vecBinomLayer7 (v : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 :=
  fun k =>
    if h : k.val < 16 then (nttBinomialLayer7VecPair (v k) (v ⟨k.val + 16, by omega⟩)).1
    else (nttBinomialLayer7VecPair (v ⟨k.val - 16, by omega⟩) (v k)).2

private theorem neonNttBinomialLayer7_eq_butterfly (q : Poly16) :
    neonNttBinomialLayer7_16 q =
      butterflyStage 128 (fun _ a b => let t := b * 0xf9c0#16; (a + t, a - t)) 0#16 q := by
  unfold neonNttBinomialLayer7_16 butterflyStage
  change _ = (List.range 1).foldl _ q
  rw [List.range_one, List.foldl_cons, List.foldl_nil]
  dsimp only
  congr 1
  funext arr off
  simp only [Nat.zero_mul, Nat.zero_add]

theorem vecBinomLayer7_spec (v : Fin 32 → BitVec 128) :
    vec128ToPoly16 (vecBinomLayer7 v) = neonNttBinomialLayer7_16 (vec128ToPoly16 v) := by
  let pairB : Nat → BitVec 16 → BitVec 16 → BitVec 16 × BitVec 16 := fun _ a b =>
    let t := b * 0xf9c0#16; (a + t, a - t)
  rw [neonNttBinomialLayer7_eq_butterfly (vec128ToPoly16 v)]
  apply array_ext_getD 0#16 (vec128ToPoly16_size _)
    (butterflyStage_size pairB 0#16 (vec128ToPoly16_size v) (by decide) (by decide))
  intro idx hidx
  rw [getD_vec128ToPoly16 _ idx hidx,
    butterflyStage_getD pairB 0#16 (vec128ToPoly16_size v) (by decide) (by decide) hidx]
  dsimp only [vecBinomLayer7, pairB]
  by_cases h128 : idx < 128
  · have hk16 : idx / 8 < 16 := by omega
    have hmod : idx % (2 * 128) < 128 := by omega
    simp only [hk16, hmod, ↓reduceDIte, ↓reduceIte, (lane16_nttBinomialLayer7VecPair _ _ _).1]
    rw [getD_vec128ToPoly16 _ idx hidx, getD_vec128ToPoly16 _ (idx + 128) (by omega)]
    have hv2 : (⟨(idx + 128) / 8, by omega⟩ : Fin 32) = ⟨idx / 8 + 16, by omega⟩ := by ext; dsimp; omega
    have hl2 : (⟨(idx + 128) % 8, by omega⟩ : Fin 8) = ⟨idx % 8, by omega⟩ := by ext; dsimp; omega
    rw [hv2, hl2]
  · have hk16 : ¬ (idx / 8 < 16) := by omega
    have hmod : ¬ (idx % (2 * 128) < 128) := by omega
    simp only [hk16, hmod, ↓reduceDIte, ↓reduceIte, (lane16_nttBinomialLayer7VecPair _ _ _).2]
    rw [getD_vec128ToPoly16 _ (idx - 128) (by omega), getD_vec128ToPoly16 _ idx hidx]
    have hv1 : (⟨(idx - 128) / 8, by omega⟩ : Fin 32) = ⟨idx / 8 - 16, by omega⟩ := by ext; dsimp; omega
    have hl1 : (⟨(idx - 128) % 8, by omega⟩ : Fin 8) = ⟨idx % 8, by omega⟩ := by ext; dsimp; omega
    rw [hv1, hl1]

@[expose] def vecStage8h (vCnt kInit : Nat) (v : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 :=
  fun k =>
    let blk := k.val / (2 * vCnt)
    if k.val % (2 * vCnt) < vCnt then
      if h : k.val + vCnt < 32 then (nttLayer8hVecPair (v k) (v ⟨k.val + vCnt, h⟩) (kInit + blk)).1
      else v k
    else (nttLayer8hVecPair (v ⟨k.val - vCnt, by omega⟩) (v k) (kInit + blk)).2

theorem vecStage8h_spec {vCnt kInit : Nat}
    (hv : vCnt = 16 ∨ vCnt = 8 ∨ vCnt = 4 ∨ vCnt = 2 ∨ vCnt = 1)
    (hk : kInit + 32 / (2 * vCnt) ≤ 128) (v : Fin 32 → BitVec 128) :
    vec128ToPoly16 (vecStage8h vCnt kInit v) =
      (neonNttStage16 (8 * vCnt) kInit (vec128ToPoly16 v)).1 := by
  have hlen : 0 < 8 * vCnt := by rcases hv with rfl | rfl | rfl | rfl | rfl <;> decide
  have hdiv : 2 * (8 * vCnt) ∣ 256 := by rcases hv with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [neonNttStage16_eq_butterfly]; dsimp only
  let pairP : Nat → BitVec 16 → BitVec 16 → BitVec 16 × BitVec 16 := fun blk a b =>
    let t := neonMontgomeryMul16 b (zetasTimesMontgomeryR.getD (kInit + blk) 0#16); (a + t, a - t)
  apply array_ext_getD 0#16 (vec128ToPoly16_size _)
    (butterflyStage_size pairP 0#16 (vec128ToPoly16_size v) hlen hdiv)
  intro idx hidx
  rw [getD_vec128ToPoly16 _ idx hidx,
    butterflyStage_getD pairP 0#16 (vec128ToPoly16_size v) hlen hdiv hidx]
  dsimp only [vecStage8h, pairP]
  have hblk_eq : (idx / 8) / (2 * vCnt) = idx / (2 * (8 * vCnt)) := by
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega
  have hblk_lt : kInit + idx / (2 * (8 * vCnt)) < 128 := by
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega
  rw [hblk_eq]
  by_cases hhalf : (idx / 8) % (2 * vCnt) < vCnt
  · have hhalf' : idx % (2 * (8 * vCnt)) < 8 * vCnt := by
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega
    have hlt32 : idx / 8 + vCnt < 32 := by rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega
    simp only [hhalf, hhalf', hlt32, ↓reduceDIte, ↓reduceIte]
    have hp := lane16_nttLayer8hVecPair hblk_lt
      (v ⟨idx / 8, by omega⟩) (v ⟨idx / 8 + vCnt, hlt32⟩) ⟨idx % 8, by omega⟩
    dsimp only at hp
    rw [hp.1, getD_vec128ToPoly16 _ idx hidx, getD_vec128ToPoly16 _ (idx + 8 * vCnt) (by omega)]
    have hv2 : (⟨(idx + 8 * vCnt) / 8, by omega⟩ : Fin 32) = ⟨idx / 8 + vCnt, hlt32⟩ := by ext; dsimp; omega
    have hl2 : (⟨(idx + 8 * vCnt) % 8, by omega⟩ : Fin 8) = ⟨idx % 8, by omega⟩ := by ext; dsimp; omega
    rw [hv2, hl2]
  · have hhalf' : ¬ (idx % (2 * (8 * vCnt)) < 8 * vCnt) := by
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega
    simp only [hhalf, hhalf', ↓reduceIte]
    have hp := lane16_nttLayer8hVecPair hblk_lt
      (v ⟨idx / 8 - vCnt, by omega⟩) (v ⟨idx / 8, by omega⟩) ⟨idx % 8, by omega⟩
    dsimp only at hp
    rw [hp.2, getD_vec128ToPoly16 _ (idx - 8 * vCnt) (by omega), getD_vec128ToPoly16 _ idx hidx]
    have hv1 : (⟨(idx - 8 * vCnt) / 8, by omega⟩ : Fin 32) = ⟨idx / 8 - vCnt, by omega⟩ := by
      ext; dsimp; rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega
    have hl1 : (⟨(idx - 8 * vCnt) % 8, by omega⟩ : Fin 8) = ⟨idx % 8, by omega⟩ := by
      ext; dsimp; rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega
    rw [hv1, hl1]

private theorem subVec_butterfly_match (v : Fin 32 → BitVec 128) {idx s vIdx : Nat} (z : BitVec 16)
    (hs : s = 4 ∨ s = 2) (hidx : idx < 256) (hv : vIdx = idx / 8) :
    (if hm : (idx % 8) % (2 * s) < s then
       lane16 (v ⟨vIdx, by omega⟩) ⟨idx % 8, by omega⟩ +
         neonMontgomeryMul16 (lane16 (v ⟨vIdx, by omega⟩) ⟨idx % 8 + s, by
           rcases hs with rfl | rfl <;> omega⟩) z
     else
       lane16 (v ⟨vIdx, by omega⟩) ⟨idx % 8 - s, by rcases hs with rfl | rfl <;> omega⟩ -
         neonMontgomeryMul16 (lane16 (v ⟨vIdx, by omega⟩) ⟨idx % 8, by omega⟩) z) =
    (if idx % (2 * s) < s then
       let t := neonMontgomeryMul16 ((vec128ToPoly16 v).getD (idx + s) 0#16) z
       (vec128ToPoly16 v).getD idx 0#16 + t
     else
       let t := neonMontgomeryMul16 ((vec128ToPoly16 v).getD idx 0#16) z
       (vec128ToPoly16 v).getD (idx - s) 0#16 - t) := by
  subst hv
  by_cases hm : (idx % 8) % (2 * s) < s
  · have hm' : idx % (2 * s) < s := by rcases hs with rfl | rfl <;> omega
    have hlt : idx + s < 256 := by rcases hs with rfl | rfl <;> omega
    simp only [hm, hm', ↓reduceDIte, ↓reduceIte]
    rw [getD_vec128ToPoly16 _ idx hidx, getD_vec128ToPoly16 _ (idx + s) hlt]
    have hv1 : (⟨(idx + s) / 8, by omega⟩ : Fin 32) = ⟨idx / 8, by omega⟩ := by
      ext; dsimp; rcases hs with rfl | rfl <;> omega
    have hl1 : (⟨(idx + s) % 8, by omega⟩ : Fin 8) =
        ⟨idx % 8 + s, by rcases hs with rfl | rfl <;> omega⟩ := by
      ext; dsimp; rcases hs with rfl | rfl <;> omega
    rw [hv1, hl1]
  · have hm' : ¬ (idx % (2 * s) < s) := by rcases hs with rfl | rfl <;> omega
    simp only [hm, hm', ↓reduceDIte, ↓reduceIte]
    rw [getD_vec128ToPoly16 _ (idx - s) (by omega), getD_vec128ToPoly16 _ idx hidx]
    have hv1 : (⟨(idx - s) / 8, by omega⟩ : Fin 32) = ⟨idx / 8, by omega⟩ := by
      ext; dsimp; rcases hs with rfl | rfl <;> omega
    have hl1 : (⟨(idx - s) % 8, by omega⟩ : Fin 8) =
        ⟨idx % 8 - s, by rcases hs with rfl | rfl <;> omega⟩ := by
      ext; dsimp; rcases hs with rfl | rfl <;> omega
    rw [hv1, hl1]

@[expose] def vecStage4 (v : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 :=
  fun k =>
    let p := k.val / 2
    if k.val % 2 = 0 then (nttLayer4VecPair (v ⟨2 * p, by omega⟩) (v ⟨2 * p + 1, by omega⟩) (32 + 2 * p)).1
    else (nttLayer4VecPair (v ⟨2 * p, by omega⟩) (v ⟨2 * p + 1, by omega⟩) (32 + 2 * p)).2

theorem vecStage4_spec (v : Fin 32 → BitVec 128) :
    vec128ToPoly16 (vecStage4 v) = (neonNttStage16 4 32 (vec128ToPoly16 v)).1 := by
  rw [neonNttStage16_eq_butterfly]; dsimp only
  let pairP : Nat → BitVec 16 → BitVec 16 → BitVec 16 × BitVec 16 := fun blk a b =>
    let t := neonMontgomeryMul16 b (zetasTimesMontgomeryR.getD (32 + blk) 0#16); (a + t, a - t)
  apply array_ext_getD 0#16 (vec128ToPoly16_size _)
    (butterflyStage_size pairP 0#16 (vec128ToPoly16_size v) (by decide) (by decide))
  intro idx hidx
  rw [getD_vec128ToPoly16 _ idx hidx,
    butterflyStage_getD pairP 0#16 (vec128ToPoly16_size v) (by decide) (by decide) hidx]
  dsimp only [vecStage4, pairP]
  have hp_lt : 32 + 2 * ((idx / 8) / 2) + 1 < 128 := by omega
  have hp := lane16_nttLayer4VecPair hp_lt
    (v ⟨2 * ((idx / 8) / 2), by omega⟩) (v ⟨2 * ((idx / 8) / 2) + 1, by omega⟩) ⟨idx % 8, by omega⟩
  dsimp only at hp
  have hm8 : (idx % 8) % (2 * 4) = idx % 8 := by omega
  by_cases heven : (idx / 8) % 2 = 0
  · simp only [heven, ↓reduceIte]; rw [hp.1]
    have hblk : 32 + idx / (2 * 4) = 32 + 2 * ((idx / 8) / 2) := by omega
    rw [hblk, ← subVec_butterfly_match v _ (Or.inl rfl) hidx (by omega : 2 * ((idx / 8) / 2) = idx / 8)]
    simp only [hm8]
  · simp only [heven, ↓reduceIte]; rw [hp.2]
    have hblk : 32 + idx / (2 * 4) = 32 + 2 * ((idx / 8) / 2) + 1 := by omega
    rw [hblk, ← subVec_butterfly_match v _ (Or.inl rfl) hidx (by omega : 2 * ((idx / 8) / 2) + 1 = idx / 8)]
    simp only [hm8]

@[expose] def vecStage2 (v : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 :=
  fun k =>
    let p := k.val / 2
    if k.val % 2 = 0 then (nttLayer2VecPair (v ⟨2 * p, by omega⟩) (v ⟨2 * p + 1, by omega⟩) (64 + 4 * p)).1
    else (nttLayer2VecPair (v ⟨2 * p, by omega⟩) (v ⟨2 * p + 1, by omega⟩) (64 + 4 * p)).2

theorem vecStage2_spec (v : Fin 32 → BitVec 128) :
    vec128ToPoly16 (vecStage2 v) = (neonNttStage16 2 64 (vec128ToPoly16 v)).1 := by
  rw [neonNttStage16_eq_butterfly]; dsimp only
  let pairP : Nat → BitVec 16 → BitVec 16 → BitVec 16 × BitVec 16 := fun blk a b =>
    let t := neonMontgomeryMul16 b (zetasTimesMontgomeryR.getD (64 + blk) 0#16); (a + t, a - t)
  apply array_ext_getD 0#16 (vec128ToPoly16_size _)
    (butterflyStage_size pairP 0#16 (vec128ToPoly16_size v) (by decide) (by decide))
  intro idx hidx
  rw [getD_vec128ToPoly16 _ idx hidx,
    butterflyStage_getD pairP 0#16 (vec128ToPoly16_size v) (by decide) (by decide) hidx]
  dsimp only [vecStage2, pairP]
  have hp_lt : 64 + 4 * ((idx / 8) / 2) + 3 < 128 := by omega
  have hp := lane16_nttLayer2VecPair hp_lt
    (v ⟨2 * ((idx / 8) / 2), by omega⟩) (v ⟨2 * ((idx / 8) / 2) + 1, by omega⟩) ⟨idx % 8, by omega⟩
  dsimp only at hp
  by_cases heven : (idx / 8) % 2 = 0
  · simp only [heven, ↓reduceIte]; rw [hp.1]
    have hblk : 64 + idx / (2 * 2) = 64 + 4 * ((idx / 8) / 2) + (idx % 8) / 4 := by omega
    rw [hblk]; exact subVec_butterfly_match v _ (Or.inr rfl) hidx (by omega)
  · simp only [heven, ↓reduceIte]; rw [hp.2]
    have hblk : 64 + idx / (2 * 2) = 64 + 4 * ((idx / 8) / 2) + (2 + (idx % 8) / 4) := by omega
    rw [hblk]; exact subVec_butterfly_match v _ (Or.inr rfl) hidx (by omega)

@[expose] def vecBarrett (v : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 :=
  fun k => simdBarrett8h (v k)

theorem vecBarrett_spec (v : Fin 32 → BitVec 128) :
    vec128ToPoly16 (vecBarrett v) = (vec128ToPoly16 v).map neonBarrettReduce16 := by
  apply Array.ext (by simp)
  intro idx _ _; simp [vec128ToPoly16, vecBarrett]

private theorem neonNttStage16_snd (len kInit : Nat) (q : Poly16) :
    (neonNttStage16 len kInit q).2 = kInit + 256 / (2 * len) := by
  rw [neonNttStage16_eq_butterfly]

@[expose] def vecBinomAfter8 (v : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 :=
  vecStage8h 1 16 (vecStage8h 2 8 (vecStage8h 4 4 (vecStage8h 8 2 (vecBinomLayer7 v))))

@[expose] def vecPolyNttBinom (v : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 :=
  vecBarrett (vecStage2 (vecStage4 (vecBinomAfter8 v)))

theorem vecPolyNttBinom_eq {p : Poly16} (hp : p.size = 256) :
    vec128ToPoly16 (vecPolyNttBinom (PolyVec128 p)) = neonPolyNttBinomial16 p := by
  unfold vecPolyNttBinom vecBinomAfter8 neonPolyNttBinomial16
  rw [vecBarrett_spec, vecStage2_spec, vecStage4_spec,
      vecStage8h_spec (by simp) (by decide), vecStage8h_spec (by simp) (by decide),
      vecStage8h_spec (by simp) (by decide), vecStage8h_spec (by simp) (by decide),
      vecBinomLayer7_spec, vec128ToPoly16_polyVec128 hp]
  dsimp only
  have hk2 : (neonNttStage16 64 2 (neonNttBinomialLayer7_16 p)).2 = 4 := by rw [neonNttStage16_snd]
  rcases h2 : neonNttStage16 64 2 (neonNttBinomialLayer7_16 p) with ⟨p2, k2⟩
  rw [h2] at hk2; subst hk2; dsimp only
  have hk3 : (neonNttStage16 32 4 p2).2 = 8 := by rw [neonNttStage16_snd]
  rcases h3 : neonNttStage16 32 4 p2 with ⟨p3, k3⟩; rw [h3] at hk3; subst hk3; dsimp only
  have hk4 : (neonNttStage16 16 8 p3).2 = 16 := by rw [neonNttStage16_snd]
  rcases h4 : neonNttStage16 16 8 p3 with ⟨p4, k4⟩; rw [h4] at hk4; subst hk4; dsimp only
  have hk5 : (neonNttStage16 8 16 p4).2 = 32 := by rw [neonNttStage16_snd]
  rcases h5 : neonNttStage16 8 16 p4 with ⟨p5, k5⟩; rw [h5] at hk5; subst hk5; dsimp only
  have hk6 : (neonNttStage16 4 32 p5).2 = 64 := by rw [neonNttStage16_snd]
  rcases h6 : neonNttStage16 4 32 p5 with ⟨p6, k6⟩; rw [h6] at hk6; subst hk6; rfl

/-! ## 2. Instruction-Level AdvSIMD Bridges (`simdMontMul*`, `simdBarrett_mla_eq`, `nttLayer{4,2}`) -/

theorem simdAdd8h_comm (u w : BitVec 128) : simdAdd8h u w = simdAdd8h w u := by
  apply ext_lane16; intro i; simp [lane16_simdAdd8h, BitVec.add_comm]

theorem simdMontMulPre_eq {z cPre : BitVec 16} (hc : cPre = z * 0xf301#16) (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 z)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 cPre)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 z) := by
  subst hc; apply ext_lane16; intro i
  simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
    lane16_dup8x16, lane16_simdMontMul8h]
  unfold neonMontgomeryMul16 neonMontgomeryReduce16
  have h62209 : (0xf301#16 : BitVec 16) = 62209#16 := rfl
  have h3329 : (0x0d01#16 : BitVec 16) = 3329#16 := rfl
  rw [h62209, h3329, ← montgomery_precomp_mul]

theorem simdMontMulQinv_eq (b zVec : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b zVec) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h b (dup8x16 0xf301#16)) zVec)
        (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b zVec := by
  apply ext_lane16; intro i
  simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
    lane16_dup8x16, lane16_simdMontMul8h]
  unfold neonMontgomeryMul16 neonMontgomeryReduce16
  have hcomm : (lane16 b i * 0xf301#16) * lane16 zVec i =
      (lane16 b i * lane16 zVec i) * 62209#16 := by
    rw [BitVec.mul_assoc, BitVec.mul_comm 0xf301#16, ← BitVec.mul_assoc]
  rw [hcomm]

theorem simdBarrett_mla_eq (v : BitVec 128) :
    simdMla8h v
      (simdSshr8h (simdAdd8h (simdSqdmulh8h v (dup8x16 0x4ebf#16)) (dup8x16 0x0400#16)) 11)
      (dup8x16 0xf2ff#16) =
    simdBarrett8h v := by
  apply ext_lane16; intro i
  simp only [lane16_simdMla8h, lane16_simdSshr8h, lane16_simdAdd8h, lane16_simdSqdmulh8h,
    lane16_dup8x16, lane16_simdBarrett8h]
  unfold neonBarrettReduce16
  have hc1 : (0x4ebf#16 : BitVec 16) = BitVec.ofInt 16 20159 := rfl
  have hc2 : (0x0400#16 : BitVec 16) = 1024#16 := rfl
  rw [hc1, hc2, barrett_mla_0xf2ff]

private theorem bv8_append4 (b3 b2 b1 b0 : BitVec 8) :
    b3 ++ b2 ++ b1 ++ b0 = (b3 ++ b2) ++ (b1 ++ b0) := by
  apply BitVec.eq_of_getLsbD_eq; intro k _
  rw [BitVec.getLsbD_append (x := b3 ++ b2 ++ b1), BitVec.getLsbD_append (x := b3 ++ b2),
      BitVec.getLsbD_append (x := b3),
      BitVec.getLsbD_append (x := b3 ++ b2), BitVec.getLsbD_append (x := b3),
      BitVec.getLsbD_append (x := b1)]
  by_cases h8 : k < 8
  · have h16 : k < 16 := by omega
    simp [h8, h16]
  · by_cases h16 : k < 16
    · have hsub8 : k - 8 < 8 := by omega
      simp [h8, h16, hsub8]
    · by_cases h24 : k - 16 < 8
      · have hn16 : ¬ (k - 8 < 8) := by omega
        have hsub : k - 8 - 8 = k - 16 := by omega
        simp [h8, h16, hn16, h24, hsub]
      · have hn16 : ¬ (k - 8 < 8) := by omega
        have hsub : k - 8 - 8 = k - 16 := by omega
        simp [h8, h16, hn16, h24, hsub]

private theorem word32_eq_word16_pair (xs : List (BitVec 8)) (off : Nat) :
    word32OfBytesLE xs off = word16OfBytesLE xs (off + 2) ++ word16OfBytesLE xs off := by
  unfold word32OfBytesLE word16OfBytesLE
  rw [show off + 2 + 1 = off + 3 by omega]
  exact bv8_append4 _ _ _ _

private theorem zetaTableAt_eq_mont {k : Nat} (hk : k < 128) :
    zetaTableAt k = montZetaAt k := by
  rw [zetaTableAt_eq_zetasTimesMontgomeryR hk, zetasTimesMontgomeryR_getD hk]

private def checkTblZeta4 : Bool :=
  (List.range 16).all fun b =>
    let w32 := montZetaAt (32 + 2 * b + 1) ++ montZetaAt (32 + 2 * b)
    simdTbl16b (w32.zeroExtend 128) 0x03020302030203020100010001000100#128 ==
      pack8x16 fun i => if i.val < 4 then montZetaAt (32 + 2 * b) else montZetaAt (32 + 2 * b + 1)

private theorem checkTblZeta4_true : checkTblZeta4 = true := by decide +kernel

theorem tbl_zeta4_eq {b : Nat} (hb : b < 16) :
    simdTbl16b ((word32OfBytesLE zetaAtom.bytes (64 + 4 * b)).zeroExtend 128)
      0x03020302030203020100010001000100#128 =
    pack8x16 (fun i =>
      if i.val < 4 then zetaTableAt (32 + 2 * b) else zetaTableAt (32 + 2 * b + 1)) := by
  have hw32 : word32OfBytesLE zetaAtom.bytes (64 + 4 * b) =
      montZetaAt (32 + 2 * b + 1) ++ montZetaAt (32 + 2 * b) := by
    rw [word32_eq_word16_pair,
      show 64 + 4 * b + 2 = 2 * (32 + 2 * b + 1) by omega,
      show 64 + 4 * b = 2 * (32 + 2 * b) by omega,
      zetaAtom_word16 (by omega), zetaAtom_word16 (by omega),
      zetasTimesMontgomeryR_getD (by omega), zetasTimesMontgomeryR_getD (by omega)]
  have hexp : (pack8x16 fun i =>
      if i.val < 4 then zetaTableAt (32 + 2 * b) else zetaTableAt (32 + 2 * b + 1)) =
      (pack8x16 fun i =>
      if i.val < 4 then montZetaAt (32 + 2 * b) else montZetaAt (32 + 2 * b + 1)) := by
    rw [zetaTableAt_eq_mont (by omega), zetaTableAt_eq_mont (by omega)]
  rw [hw32, hexp]
  exact eq_of_beq (List.all_eq_true.mp checkTblZeta4_true b (List.mem_range.mpr hb))

private def checkTblZeta2 : Bool :=
  (List.range 16).all fun b =>
    let w64 := (montZetaAt (64 + 4 * b + 3) ++ montZetaAt (64 + 4 * b + 2)) ++
      (montZetaAt (64 + 4 * b + 1) ++ montZetaAt (64 + 4 * b))
    simdTbl16b (w64.zeroExtend 128) 0x07060706030203020504050401000100#128 ==
      pack8x16 fun i =>
        if i.val / 2 = 0 then montZetaAt (64 + 4 * b)
        else if i.val / 2 = 1 then montZetaAt (64 + 4 * b + 2)
        else if i.val / 2 = 2 then montZetaAt (64 + 4 * b + 1)
        else montZetaAt (64 + 4 * b + 3)

private theorem checkTblZeta2_true : checkTblZeta2 = true := by decide +kernel

theorem tbl_zeta2_eq {b : Nat} (hb : b < 16) :
    simdTbl16b ((word64OfBytesLE zetaAtom.bytes (128 + 8 * b)).zeroExtend 128)
      0x07060706030203020504050401000100#128 =
    pack8x16 (fun i =>
      if i.val / 2 = 0 then zetaTableAt (64 + 4 * b)
      else if i.val / 2 = 1 then zetaTableAt (64 + 4 * b + 2)
      else if i.val / 2 = 2 then zetaTableAt (64 + 4 * b + 1)
      else zetaTableAt (64 + 4 * b + 3)) := by
  have hw64 : word64OfBytesLE zetaAtom.bytes (128 + 8 * b) =
      (montZetaAt (64 + 4 * b + 3) ++ montZetaAt (64 + 4 * b + 2)) ++
      (montZetaAt (64 + 4 * b + 1) ++ montZetaAt (64 + 4 * b)) := by
    unfold word64OfBytesLE
    rw [word32_eq_word16_pair, word32_eq_word16_pair,
      show 128 + 8 * b + 4 + 2 = 2 * (64 + 4 * b + 3) by omega,
      show 128 + 8 * b + 4 = 2 * (64 + 4 * b + 2) by omega,
      show 128 + 8 * b + 2 = 2 * (64 + 4 * b + 1) by omega,
      show 128 + 8 * b = 2 * (64 + 4 * b) by omega,
      zetaAtom_word16 (by omega), zetaAtom_word16 (by omega),
      zetaAtom_word16 (by omega), zetaAtom_word16 (by omega),
      zetasTimesMontgomeryR_getD (by omega), zetasTimesMontgomeryR_getD (by omega),
      zetasTimesMontgomeryR_getD (by omega), zetasTimesMontgomeryR_getD (by omega)]
  have hexp : (pack8x16 fun i =>
      if i.val / 2 = 0 then zetaTableAt (64 + 4 * b)
      else if i.val / 2 = 1 then zetaTableAt (64 + 4 * b + 2)
      else if i.val / 2 = 2 then zetaTableAt (64 + 4 * b + 1)
      else zetaTableAt (64 + 4 * b + 3)) =
      (pack8x16 fun i =>
      if i.val / 2 = 0 then montZetaAt (64 + 4 * b)
      else if i.val / 2 = 1 then montZetaAt (64 + 4 * b + 2)
      else if i.val / 2 = 2 then montZetaAt (64 + 4 * b + 1)
      else montZetaAt (64 + 4 * b + 3)) := by
    rw [zetaTableAt_eq_mont (by omega), zetaTableAt_eq_mont (by omega),
      zetaTableAt_eq_mont (by omega), zetaTableAt_eq_mont (by omega)]
  rw [hw64, hexp]
  exact eq_of_beq (List.all_eq_true.mp checkTblZeta2_true b (List.mem_range.mpr hb))

theorem nttLayer4_neon_eq {b : Nat} (hb : b < 16) (vLo vHi : BitVec 128) :
    let a := simdZip1_2d vLo vHi
    let bVec := simdZip2_2d vLo vHi
    let zVec := simdTbl16b ((word32OfBytesLE zetaAtom.bytes (64 + 4 * b)).zeroExtend 128)
      0x03020302030203020100010001000100#128
    let t := simdSub8h (simdSshr8h (simdSqdmulh8h bVec zVec) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h bVec (dup8x16 0xf301#16)) zVec)
        (dup8x16 0x0d01#16)) 1)
    let a' := simdAdd8h t a
    let b' := simdSub8h a t
    (simdIns64 a' 1 (lane64 b' 0), simdZip2_2d a' b') =
      nttLayer4VecPair vLo vHi (32 + 2 * b) := by
  dsimp only
  rw [tbl_zeta4_eq hb, simdMontMulQinv_eq, simdAdd8h_comm]
  unfold nttLayer4VecPair
  have ha : simdZip1_2d vLo vHi =
      pack2x64 (fun c => if c.val = 0 then lane64 vLo 0 else lane64 vHi 0) := by
    apply ext_lane64 <;> simp [lane64_simdZip1_2d]
  have hbV : simdZip2_2d vLo vHi =
      pack2x64 (fun c => if c.val = 0 then lane64 vLo 1 else lane64 vHi 1) := by
    apply ext_lane64 <;> simp [lane64_simdZip2_2d]
  rw [ha, hbV]
  refine Prod.ext ?_ ?_
  · apply ext_lane64 <;> simp [lane64_simdIns64]
  · apply ext_lane64 <;> simp [lane64_simdZip2_2d]

theorem nttLayer2_neon_eq {b : Nat} (hb : b < 16) (vLo vHi : BitVec 128) :
    let a := simdTrn1_4s vLo vHi
    let bVec := simdTrn2_4s vLo vHi
    let zVec := simdTbl16b ((word64OfBytesLE zetaAtom.bytes (128 + 8 * b)).zeroExtend 128)
      0x07060706030203020504050401000100#128
    let t := simdSub8h (simdSshr8h (simdSqdmulh8h bVec zVec) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h bVec (dup8x16 0xf301#16)) zVec)
        (dup8x16 0x0d01#16)) 1)
    let b' := simdSub8h a t
    let a' := simdAdd8h t a
    (simdTrn1_4s a' b', simdTrn2_4s a' b') =
      nttLayer2VecPair vLo vHi (64 + 4 * b) := by
  dsimp only
  rw [tbl_zeta2_eq hb, simdMontMulQinv_eq, simdAdd8h_comm]
  rfl

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase
