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
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata -- proof-setup: allow-public-import

/-!
# Shared 32-Vector Polynomial Memory Tree & NEON Stage Bridges (`Ntt1024FwdBase`)

Provides:
1. `poly32Bytes`: a balanced depth-5 binary `List.append` tree of 32 `leBytes128` vectors (`512` B)
   tailored to `AtomSep.SymExecImpl.withDeepSliceMode` (`O(log 32)` `readSlice`/`writeSlice` per
   `ldr`/`ldp`/`str`/`stp` on a single `ptsTo` spatial atom), with exact round-trip bridges to
   `bytesToPoly16`, `PolyVec128`, and `vec128ToPoly16`.
2. Vector-level forward NTT stage combinators (`vecBinomLayer7`, `vecStage8h`, `vecStage4`,
   `vecStage2`, `vecBarrett`, `vecPolyAdd`) and instruction-level AdvSIMD rewrite lemmas reducing
   unrolled and looped Kyber-1024 forward NTT / Barrett / `polyAdd16` bodies directly to
   `neonPolyNttBinomial16`, `neonPolyNtt16`, and `polyAdd16` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase

open Arm64 (leBytes64 leBytes128 word16OfBytesLE word32OfBytesLE word64OfBytesLE)
open CryptoGames.MLKEM (
  Poly Poly16 zetasTimesMontgomeryR neonBarrettReduce16 neonMontgomeryReduce16
  neonMontgomeryMul16 bytesToPoly16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane8 lane16 lane64 pack8x16 pack2x64 dup8x16
  PolyVec128 vec128ToPoly16 vec128ToPoly16_size
  ext_lane16 lane16_pack8x16 lane16_dup8x16 lane64_pack2x64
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
  barrett_mla_0xf2ff montgomery_precomp_mul
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  foldl_range_stepK butterflyStage butterflyStage_size butterflyStage_getD
  neonNttStage16 neonNttBinomialLayer7_16 neonPolyNtt16 neonPolyNttBinomial16
  simdMontMul8h nttBinomialLayer7VecPair nttLayer8hVecPair nttLayer4VecPair nttLayer2VecPair
  lane16_simdMontMul8h lane16_nttBinomialLayer7VecPair lane16_nttLayer8hVecPair
  lane16_nttLayer4VecPair lane16_nttLayer2VecPair
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (simdBarrett8h lane16_simdBarrett8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (polyAdd16)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (ext_lane64)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  zetaAtom simdZip1_2d simdZip2_2d simdIns64
  lane64_simdZip1_2d lane64_simdZip2_2d lane64_simdIns64
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (zetaAtom_word16)

private theorem array_ext_getD {α : Type} {a b : Array α} (d : α)
    (ha_sz : a.size = 256) (hb_sz : b.size = 256)
    (h : ∀ idx < 256, a.getD idx d = b.getD idx d) : a = b := by
  apply Array.ext (ha_sz.trans hb_sz.symm)
  intro idx h1 h2
  have ha : a[idx] = a.getD idx d := by simp [Array.getD, h1]
  have hb : b[idx] = b.getD idx d := by simp [Array.getD, h2]
  rw [ha, hb]; exact h idx (ha_sz ▸ h1)

private theorem list_ext_getD {α : Type} {a b : List α} (d : α)
    (ha_len : a.length = 512) (hb_len : b.length = 512)
    (h : ∀ idx < 512, a.getD idx d = b.getD idx d) : a = b := by
  apply List.ext_getElem (ha_len.trans hb_len.symm)
  intro idx h1 h2
  have ha : a[idx] = a.getD idx d := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl
  have hb : b[idx] = b.getD idx d := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
  rw [ha, hb]; exact h idx (ha_len ▸ h1)

private theorem getD_ofFn_gen {α : Type} {n : Nat} (f : Fin n → α) (idx : Nat) (d : α) (h : idx < n) :
    (Array.ofFn f).getD idx d = f ⟨idx, h⟩ := by
  simp [Array.getD, h]

private theorem getD_ofFn_256 {α : Type} (f : Fin 256 → α) (idx : Nat) (d : α) (h : idx < 256) :
    (Array.ofFn f).getD idx d = f ⟨idx, h⟩ :=
  getD_ofFn_gen f idx d h

/-! ## 1. Balanced 32-Vector `poly32Bytes` Representation (`512` B) -/

/-- Balanced depth-5 binary `++` tree of 32 128-bit little-endian vectors (`512` bytes). -/
@[expose] def poly32Bytes (f : Fin 32 → BitVec 128) : List (BitVec 8) :=
  ((((leBytes128 (f 0) ++ leBytes128 (f 1)) ++ (leBytes128 (f 2) ++ leBytes128 (f 3))) ++
    ((leBytes128 (f 4) ++ leBytes128 (f 5)) ++ (leBytes128 (f 6) ++ leBytes128 (f 7)))) ++
   (((leBytes128 (f 8) ++ leBytes128 (f 9)) ++ (leBytes128 (f 10) ++ leBytes128 (f 11))) ++
    ((leBytes128 (f 12) ++ leBytes128 (f 13)) ++ (leBytes128 (f 14) ++ leBytes128 (f 15))))) ++
  ((((leBytes128 (f 16) ++ leBytes128 (f 17)) ++ (leBytes128 (f 18) ++ leBytes128 (f 19))) ++
    ((leBytes128 (f 20) ++ leBytes128 (f 21)) ++ (leBytes128 (f 22) ++ leBytes128 (f 23)))) ++
   (((leBytes128 (f 24) ++ leBytes128 (f 25)) ++ (leBytes128 (f 26) ++ leBytes128 (f 27))) ++
    ((leBytes128 (f 28) ++ leBytes128 (f 29)) ++ (leBytes128 (f 30) ++ leBytes128 (f 31)))))

private def buildPolyTree (f : Fin 32 → BitVec 128) : Nat → Nat → List (BitVec 8)
  | 0, base => leBytes128 (f ⟨base % 32, Nat.mod_lt _ (by decide)⟩)
  | d + 1, base => buildPolyTree f d base ++ buildPolyTree f d (base + 2 ^ d)

private theorem poly32Bytes_eq_tree (f : Fin 32 → BitVec 128) :
    poly32Bytes f = buildPolyTree f 5 0 := rfl

private theorem buildPolyTree_length (f : Fin 32 → BitVec 128) :
    ∀ (d base : Nat), (buildPolyTree f d base).length = 16 * 2 ^ d
  | 0, _ => by simp [buildPolyTree]
  | d + 1, _ => by
    simp only [buildPolyTree, List.length_append, buildPolyTree_length f d]
    rw [Nat.pow_succ]; omega

@[simp] theorem poly32Bytes_length (f : Fin 32 → BitVec 128) :
    (poly32Bytes f).length = 512 := by
  rw [poly32Bytes_eq_tree, buildPolyTree_length]; decide

theorem poly32Bytes_congr {f g : Fin 32 → BitVec 128} (h : ∀ i : Fin 32, f i = g i) :
    poly32Bytes f = poly32Bytes g := by rw [show f = g from funext h]

theorem poly32Bytes_zero : poly32Bytes (fun _ => 0#128) = List.replicate 512 0#8 := by
  decide +kernel

private theorem getD_append_left {α : Type} {xs ys : List α} {i : Nat} (d : α)
    (hi : i < xs.length) : (xs ++ ys).getD i d = xs.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_right {α : Type} {xs ys : List α} {i : Nat} (d : α)
    (hi : xs.length ≤ i) : (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem getD_buildPolyTree (f : Fin 32 → BitVec 128) :
    ∀ (d base b : Nat), base + 2 ^ d ≤ 32 → b < 16 * 2 ^ d →
      (buildPolyTree f d base).getD b 0#8 =
        (leBytes128 (f ⟨(base + b / 16) % 32, Nat.mod_lt _ (by decide)⟩)).getD (b % 16) 0#8
  | 0, base, b, _, hb => by
    simp only [buildPolyTree, Nat.pow_zero, Nat.mul_one] at hb ⊢
    have hdiv : b / 16 = 0 := by omega
    have hmod : b % 16 = b := by omega
    simp [hdiv, hmod]
  | d + 1, base, b, hbnd, hb => by
    simp only [buildPolyTree]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    by_cases hlo : b < 16 * 2 ^ d
    · rw [getD_append_left _ (by rw [buildPolyTree_length]; exact hlo)]
      exact getD_buildPolyTree f d base b (by omega) hlo
    · rw [getD_append_right _ (by rw [buildPolyTree_length]; omega), buildPolyTree_length]
      have hhi : b - 16 * 2 ^ d < 16 * 2 ^ d := by omega
      rw [getD_buildPolyTree f d (base + 2 ^ d) (b - 16 * 2 ^ d) (by omega) hhi]
      have hq : b / 16 = 2 ^ d + (b - 16 * 2 ^ d) / 16 := by
        have hb_eq : b = (b - 16 * 2 ^ d) + 16 * 2 ^ d := by omega
        conv_lhs => rw [hb_eq]
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 16)]; omega
      have hidx : (⟨(base + 2 ^ d + (b - 16 * 2 ^ d) / 16) % 32,
          Nat.mod_lt _ (by decide)⟩ : Fin 32) =
          ⟨(base + b / 16) % 32, Nat.mod_lt _ (by decide)⟩ := by ext; dsimp; omega
      have hrem : (b - 16 * 2 ^ d) % 16 = b % 16 := by
        have hb_eq : b = (b - 16 * 2 ^ d) + 16 * 2 ^ d := by omega
        conv_rhs => rw [hb_eq]
        rw [Nat.add_mul_mod_self_left]
      rw [hidx, hrem]

theorem getD_poly32Bytes (f : Fin 32 → BitVec 128) {b : Nat} (hb : b < 512) :
    (poly32Bytes f).getD b 0#8 = (leBytes128 (f ⟨b / 16, by omega⟩)).getD (b % 16) 0#8 := by
  rw [poly32Bytes_eq_tree, getD_buildPolyTree f 5 0 b (by decide) hb]
  have hz : (⟨(0 + b / 16) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨b / 16, by omega⟩ := by
    ext; dsimp; omega
  rw [hz]

private theorem getD_leBytes64_eq (x : BitVec 64) (m : Fin 8) :
    (leBytes64 x).getD m.val 0#8 = x.extractLsb' (8 * m.val) 8 := by
  rcases m with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hm⟩ <;> try omega
  all_goals (apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [leBytes64, hk])

private theorem getD_leBytes128_eq_lane8 (v : BitVec 128) (m : Fin 16) :
    (leBytes128 v).getD m.val 0#8 = lane8 v m := by
  unfold leBytes128 lane8
  by_cases hm8 : m.val < 8
  · rw [getD_append_left _ (by simp [hm8]), getD_leBytes64_eq _ ⟨m.val, hm8⟩]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have h64 : 8 * m.val + k < 64 := by omega
    simp [hk, h64]
  · rw [getD_append_right _ (by simp; omega)]
    have hlen : (leBytes64 (v.extractLsb' 0 64)).length = 8 := by simp
    rw [hlen, getD_leBytes64_eq _ ⟨m.val - 8, by omega⟩]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have h64 : 8 * (m.val - 8) + k < 64 := by omega
    have hsum : 64 + (8 * (m.val - 8) + k) = 8 * m.val + k := by omega
    simp [hk, h64, hsum]

private theorem pair_lane8_eq_lane16 (v : BitVec 128) (j : Fin 8) :
    (lane8 v ⟨2 * j.val, by omega⟩).zeroExtend 16 |||
      ((lane8 v ⟨2 * j.val + 1, by omega⟩).zeroExtend 16 <<< 8) = lane16 v j := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases hk8 : k < 8
  · have h0 : 8 * (2 * j.val) + k = 16 * j.val + k := by omega
    simp [lane8, lane16, hk, hk8, h0]
  · have hsub8 : k - 8 < 8 := by omega
    have hsub16 : k - 8 < 16 := by omega
    have hle8 : 8 ≤ k := by omega
    have h1 : 8 * (2 * j.val + 1) + (k - 8) = 16 * j.val + k := by omega
    rw [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge _ k hle8]
    simp [lane8, lane16, hk, hk8, hsub8, hsub16, h1]

private theorem toArray_getD_eq (xs : List (BitVec 8)) (k : Nat) :
    xs.toArray.getD k 0#8 = xs.getD k 0#8 := by
  by_cases hk : k < xs.length <;> simp [Array.getD, List.getD_eq_getElem?_getD, hk]

private theorem bytesToPoly16_getD (bs : List (BitVec 8)) {idx : Nat} (h : idx < 256) :
    (bytesToPoly16 bs).getD idx 0#16 =
      (bs.getD (2 * idx) 0#8).zeroExtend 16 |||
      ((bs.getD (2 * idx + 1) 0#8).zeroExtend 16 <<< 8) := by
  unfold bytesToPoly16
  rw [getD_ofFn_256 _ _ _ h]; dsimp only
  rw [toArray_getD_eq, toArray_getD_eq]

@[simp] theorem bytesToPoly16_poly32Bytes (f : Fin 32 → BitVec 128) :
    bytesToPoly16 (poly32Bytes f) = vec128ToPoly16 f := by
  apply array_ext_getD 0#16 (by simp [bytesToPoly16]) (vec128ToPoly16_size _)
  intro idx hidx
  rw [bytesToPoly16_getD _ hidx, getD_vec128ToPoly16 _ idx hidx,
    getD_poly32Bytes f (by omega), getD_poly32Bytes f (by omega)]
  have hd0 : (⟨(2 * idx) / 16, by omega⟩ : Fin 32) = ⟨idx / 8, by omega⟩ := by ext; dsimp; omega
  have hd1 : (⟨(2 * idx + 1) / 16, by omega⟩ : Fin 32) = ⟨idx / 8, by omega⟩ := by ext; dsimp; omega
  have hm0 : (2 * idx) % 16 = 2 * (idx % 8) := by omega
  have hm1 : (2 * idx + 1) % 16 = 2 * (idx % 8) + 1 := by omega
  rw [hd0, hd1, hm0, hm1,
    getD_leBytes128_eq_lane8 _ ⟨2 * (idx % 8), by omega⟩,
    getD_leBytes128_eq_lane8 _ ⟨2 * (idx % 8) + 1, by omega⟩]
  exact pair_lane8_eq_lane16 (f ⟨idx / 8, by omega⟩) ⟨idx % 8, by omega⟩

theorem poly32Bytes_polyVec128_bytesToPoly16 {bs : List (BitVec 8)} (hbs : bs.length = 512) :
    poly32Bytes (PolyVec128 (bytesToPoly16 bs)) = bs := by
  apply list_ext_getD 0#8 (poly32Bytes_length _) hbs
  intro b hb
  rw [getD_poly32Bytes _ hb, getD_leBytes128_eq_lane8 _ ⟨b % 16, by omega⟩]
  let vIdx : Fin 32 := ⟨b / 16, by omega⟩
  let j : Fin 8 := ⟨(b % 16) / 2, by omega⟩
  have hj_lt : 8 * vIdx.val + j.val < 256 := by dsimp [vIdx, j]; omega
  have hlane16 : lane16 (PolyVec128 (bytesToPoly16 bs) vIdx) j =
      (bs.getD (2 * (8 * vIdx.val + j.val)) 0#8).zeroExtend 16 |||
      ((bs.getD (2 * (8 * vIdx.val + j.val) + 1) 0#8).zeroExtend 16 <<< 8) := by
    rw [lane16_polyVec128, bytesToPoly16_getD bs hj_lt]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hl8 : (lane8 (PolyVec128 (bytesToPoly16 bs) vIdx) ⟨b % 16, by omega⟩).getLsbD k =
      (lane16 (PolyVec128 (bytesToPoly16 bs) vIdx) j).getLsbD (8 * (b % 2) + k) := by
    have h16 : 8 * (b % 2) + k < 16 := by omega
    simp only [lane8, lane16, BitVec.getLsbD_extractLsb', hk, h16, decide_true, Bool.true_and]
    congr 1; dsimp [j]; omega
  rw [hl8, hlane16]
  by_cases hb2 : b % 2 = 0
  · have hidx0 : 2 * (8 * vIdx.val + j.val) = b := by dsimp [vIdx, j]; omega
    have hk16 : k < 16 := by omega
    rw [hidx0]; simp [hb2, hk, hk16]
  · have hb2' : b % 2 = 1 := by omega
    have hidx1 : 2 * (8 * vIdx.val + j.val) + 1 = b := by dsimp [vIdx, j]; omega
    have hk16 : 8 + k < 16 := by omega
    have hk16' : k < 16 := by omega
    have hle8 : 8 ≤ 8 + k := by omega
    rw [hidx1, hb2', Nat.mul_one, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge _ (8 + k) hle8]
    simp [hk16, hk16']

/-! ## 2. Vector-Level `polyAdd16` & Forward NTT / Barrett Stage Bridges -/

/-- 32-vector lane-wise `i16` addition (`polyAdd16`). -/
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

/-- Vector-level binomial layer 7 (`len = 128`, `mul · 0xf9c0#16`). -/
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

/-- Parametric whole-vector forward NTT stage (`vCnt ∈ {16, 8, 4, 2, 1}`, `len = 8 * vCnt`). -/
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
    have hge : 8 * vCnt ≤ idx := by rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega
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
    have hge : s ≤ idx := by rcases hs with rfl | rfl <;> omega
    simp only [hm, hm', ↓reduceDIte, ↓reduceIte]
    rw [getD_vec128ToPoly16 _ (idx - s) (by omega), getD_vec128ToPoly16 _ idx hidx]
    have hv1 : (⟨(idx - s) / 8, by omega⟩ : Fin 32) = ⟨idx / 8, by omega⟩ := by
      ext; dsimp; rcases hs with rfl | rfl <;> omega
    have hl1 : (⟨(idx - s) % 8, by omega⟩ : Fin 8) =
        ⟨idx % 8 - s, by rcases hs with rfl | rfl <;> omega⟩ := by
      ext; dsimp; rcases hs with rfl | rfl <;> omega
    rw [hv1, hl1]

/-- Vector-level forward NTT stage at `len = 4` (`kInit = 32`). -/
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

/-- Vector-level forward NTT stage at `len = 2` (`kInit = 64`). -/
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

/-- Vector-level pointwise Barrett reduction (`neonBarrettReduce16`). -/
@[expose] def vecBarrett (v : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 :=
  fun k => simdBarrett8h (v k)

theorem vecBarrett_spec (v : Fin 32 → BitVec 128) :
    vec128ToPoly16 (vecBarrett v) = (vec128ToPoly16 v).map neonBarrettReduce16 := by
  apply Array.ext (by simp)
  intro idx _ _; simp [vec128ToPoly16, vecBarrett]

private theorem neonNttStage16_snd (len kInit : Nat) (q : Poly16) :
    (neonNttStage16 len kInit q).2 = kInit + 256 / (2 * len) := by
  rw [neonNttStage16_eq_butterfly]

/-- Unrolled layers `128..8` of `neonPolyNttBinomial16` on 32 vectors. -/
@[expose] def vecBinomAfter8 (v : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 :=
  vecStage8h 1 16 (vecStage8h 2 8 (vecStage8h 4 4 (vecStage8h 8 2 (vecBinomLayer7 v))))

/-- Full 7-stage + Barrett `neonPolyNttBinomial16` on 32 vectors. -/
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

/-- Unrolled layers `128..8` of `neonPolyNtt16` on 32 vectors. -/
@[expose] def vecGenAfter8 (v : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 :=
  vecStage8h 1 16 (vecStage8h 2 8 (vecStage8h 4 4 (vecStage8h 8 2 (vecStage8h 16 1 v))))

/-- Full 7-stage + Barrett `neonPolyNtt16` on 32 vectors. -/
@[expose] def vecPolyNttGen (v : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 :=
  vecBarrett (vecStage2 (vecStage4 (vecGenAfter8 v)))

theorem vecPolyNttGen_eq {p : Poly16} (hp : p.size = 256) :
    vec128ToPoly16 (vecPolyNttGen (PolyVec128 p)) = neonPolyNtt16 p := by
  unfold vecPolyNttGen vecGenAfter8 neonPolyNtt16
  rw [vecBarrett_spec, vecStage2_spec, vecStage4_spec,
      vecStage8h_spec (by simp) (by decide), vecStage8h_spec (by simp) (by decide),
      vecStage8h_spec (by simp) (by decide), vecStage8h_spec (by simp) (by decide),
      vecStage8h_spec (by simp) (by decide), vec128ToPoly16_polyVec128 hp]
  dsimp only
  have hk1 : (neonNttStage16 128 1 p).2 = 2 := by rw [neonNttStage16_snd]
  rcases h1 : neonNttStage16 128 1 p with ⟨p1, k1⟩; rw [h1] at hk1; subst hk1; dsimp only
  have hk2 : (neonNttStage16 64 2 p1).2 = 4 := by rw [neonNttStage16_snd]
  rcases h2 : neonNttStage16 64 2 p1 with ⟨p2, k2⟩; rw [h2] at hk2; subst hk2; dsimp only
  have hk3 : (neonNttStage16 32 4 p2).2 = 8 := by rw [neonNttStage16_snd]
  rcases h3 : neonNttStage16 32 4 p2 with ⟨p3, k3⟩; rw [h3] at hk3; subst hk3; dsimp only
  have hk4 : (neonNttStage16 16 8 p3).2 = 16 := by rw [neonNttStage16_snd]
  rcases h4 : neonNttStage16 16 8 p3 with ⟨p4, k4⟩; rw [h4] at hk4; subst hk4; dsimp only
  have hk5 : (neonNttStage16 8 16 p4).2 = 32 := by rw [neonNttStage16_snd]
  rcases h5 : neonNttStage16 8 16 p4 with ⟨p5, k5⟩; rw [h5] at hk5; subst hk5; dsimp only
  have hk6 : (neonNttStage16 4 32 p5).2 = 64 := by rw [neonNttStage16_snd]
  rcases h6 : neonNttStage16 4 32 p5 with ⟨p6, k6⟩; rw [h6] at hk6; subst hk6; rfl

/-! ## 3. Exact Instruction-Level AdvSIMD Bridges for `sym_kyber_seg` -/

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
      zetaTableAt_eq_mont (by omega), zetaTableAt_eq_mont (by omega)]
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
      zetaTableAt_eq_mont (by omega), zetaTableAt_eq_mont (by omega),
      zetaTableAt_eq_mont (by omega), zetaTableAt_eq_mont (by omega)]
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

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase
