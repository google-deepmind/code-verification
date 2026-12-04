/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import

/-!
# Phase 2 `rHat` Binomial NEON `NTT` Vector & Instruction Bridges (`Encaps1NoiseR1Base`)

Pure 32-vector butterfly stage equivalences (`vecBinomLayer7` .. `vecPolyNttBinom`), AdvSIMD
Montgomery/table-lookup bridges (`simdMontMulPre_eq`, `nttLayer4_neon_eq`, `nttLayer2_neon_eq`),
and `.rodata` `zetaAtom` slice extraction for `+0x3c2c .. +0x4bfc` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR1Base

open Arm64 (leBytes128 word32OfBytesLE word64OfBytesLE)
open Carbon (Dfrac Entails ptsTo ptsTo_append)
open Carbon.ObjLink (LinkPlacement roDataAtomLoaded_noRelocs)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
  libcrux_ml_kem_cst16_off190Atom libcrux_ml_kem_cst16_off1a0Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  zetaAtom Encaps1LoadedCtx ctx_invRo
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  simdZip1_2d simdZip2_2d simdIns64
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly16 zetasTimesMontgomeryR neonMontgomeryReduce16 neonMontgomeryMul16 neonBarrettReduce16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (
  montZetaAt zetaTableAt zetasTimesMontgomeryR_getD
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (
  simdBarrett8h lane16_simdBarrett8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane16 lane64 pack8x16 dup8x16 ext_lane16 lane16_dup8x16
  PolyVec128 vec128ToPoly16 vec128ToPoly16_size getD_vec128ToPoly16
  polyVec128_vec128ToPoly16 vec128ToPoly16_polyVec128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  foldl_range_stepK butterflyStage butterflyStage_size butterflyStage_getD
  neonNttStage16 neonNttBinomialLayer7_16 neonPolyNttBinomial16
  simdMontMul8h lane16_simdMontMul8h
  nttBinomialLayer7VecPair lane16_nttBinomialLayer7VecPair
  nttLayer8hVecPair lane16_nttLayer8hVecPair
  nttLayer4VecPair lane16_nttLayer4VecPair
  nttLayer2VecPair lane16_nttLayer2VecPair
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdSqdmulh8h simdSshr8h simdTbl16b simdTrn1_4s simdTrn2_4s
  lane16_simdAdd8h lane16_simdSub8h lane16_simdMul8h lane16_simdSqdmulh8h lane16_simdSshr8h
)

/-! ## 1. Relocation-Free Sub-Atom Slice & `.rodata` Constant Helpers -/

@[expose] def p2NttBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x3c2c 0xfd0

theorem cst190_bytes_eq :
    libcrux_ml_kem_cst16_off190Atom.bytes =
      leBytes128 0x03020302030203020100010001000100#128 := by decide

theorem cst1a0_bytes_eq :
    libcrux_ml_kem_cst16_off1a0Atom.bytes =
      leBytes128 0x07060706030203020504050401000100#128 := by decide

private theorem ptsTo_slice_of_len {addr : BitVec 64} {dq : Dfrac} {zbs : List (BitVec 8)}
    (off len : Nat) (hbnd : off + len ≤ zbs.length) (hsz : zbs.length < 2 ^ 64) :
    ptsTo addr dq zbs ⊢ ptsTo (addr + BitVec.ofNat 64 off) dq ((zbs.drop off).take len) := by
  have h1 : zbs = zbs.take off ++ zbs.drop off := (List.take_append_drop off zbs).symm
  have h2 : zbs.drop off = (zbs.drop off).take len ++ (zbs.drop off).drop len :=
    (List.take_append_drop len (zbs.drop off)).symm
  have hl1 : (zbs.take off).length = off := by simp; omega
  have hl2 : (zbs.drop off).length = zbs.length - off := List.length_drop
  have hl3 : ((zbs.drop off).take len).length = len := by simp [hl2]; omega
  have heq : ptsTo addr dq zbs =
      (ptsTo addr dq (zbs.take off) ∗
       (ptsTo (addr + BitVec.ofNat 64 off) dq ((zbs.drop off).take len) ∗
        ptsTo ((addr + BitVec.ofNat 64 off) + BitVec.ofNat 64 ((zbs.drop off).take len).length) dq
          ((zbs.drop off).drop len))) := by
    conv => lhs; rw [h1, ptsTo_append (by simp [hl1, hl2]; omega), hl1, h2,
      ptsTo_append (by simp [hl3]; omega)]
  rw [heq]
  exact (Carbon.sepConj_elim_right _ _).trans (Carbon.sepConj_elim_left _ _)

set_option maxRecDepth 262144 in
theorem ctx_zeta_slice (pl : LinkPlacement) (off len : Nat)
    (hbnd : off + len ≤ 256) :
    Encaps1LoadedCtx pl ⊢
      ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 off) .discarded
        ((zetaAtom.bytes.drop off).take len) := by
  have hro : Encaps1LoadedCtx pl ⊢ ptsTo (pl.atomAddr zetaAtom.id) .discarded zetaAtom.bytes :=
    (ctx_invRo pl).trans ((Carbon.sepConj_elim_left _ _).trans
      (roDataAtomLoaded_noRelocs rfl (by decide)))
  have hlen : zetaAtom.bytes.length = 256 := rfl
  exact hro.trans (ptsTo_slice_of_len off len (by omega) (by omega))

/-! ## 2. Pure 32-Vector Binomial `NTT` Stage Equivalences -/

private theorem lane16_idx_eq (v : Fin 32 → BitVec 128) {a1 a2 b1 b2 : Nat}
    {ha1 : a1 < 32} {ha2 : a2 < 32} {hb1 : b1 < 8} {hb2 : b2 < 8}
    (ha : a1 = a2) (hb : b1 = b2) :
    lane16 (v ⟨a1, ha1⟩) ⟨b1, hb1⟩ = lane16 (v ⟨a2, ha2⟩) ⟨b2, hb2⟩ := by
  subst ha; subst hb; rfl

private theorem array_ext_getD_256 {a b : Poly16}
    (ha : a.size = 256) (hb : b.size = 256)
    (h : ∀ idx < 256, a.getD idx 0#16 = b.getD idx 0#16) : a = b := by
  apply Array.ext (by omega)
  intro idx hi1 hi2
  simpa [Array.getD, hi1, hi2] using h idx (by omega)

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
      let zeta := zetasTimesMontgomeryR.getD k 0#16
      (List.range len).foldl
        (fun arr off =>
          let j := start + off
          let a := arr.getD j 0#16
          let b := arr.getD (j + len) 0#16
          let t := neonMontgomeryMul16 b zeta
          (arr.set! j (a + t)).set! (j + len) (a - t))
        cur)
    (· + 1) (kInit + ·) kInit (by omega) (fun _ => by omega) q

private theorem neonNttStage16_snd (len kInit : Nat) (q : Poly16) :
    (neonNttStage16 len kInit q).2 = kInit + 256 / (2 * len) := by
  rw [neonNttStage16_eq_butterfly]

/-- Vector-level binomial layer 7 (`len = 128`, `mul · 0xf9c0#16`). -/
@[expose] def vecBinomLayer7 (v : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 :=
  fun k =>
    if h : k.val < 16 then (nttBinomialLayer7VecPair (v k) (v ⟨k.val + 16, by omega⟩)).1
    else (nttBinomialLayer7VecPair (v ⟨k.val - 16, by omega⟩) (v k)).2

theorem vecBinomLayer7_spec (v : Fin 32 → BitVec 128) :
    vec128ToPoly16 (vecBinomLayer7 v) = neonNttBinomialLayer7_16 (vec128ToPoly16 v) := by
  have hb_eq : neonNttBinomialLayer7_16 (vec128ToPoly16 v) =
      butterflyStage 128 (fun _ a b => (a + b * 0xf9c0#16, a - b * 0xf9c0#16))
        0#16 (vec128ToPoly16 v) := by
    unfold neonNttBinomialLayer7_16 butterflyStage
    dsimp only
    have hr : List.range 1 = [0] := rfl
    rw [hr, List.foldl_cons, List.foldl_nil]
    simp only [Nat.zero_mul, Nat.zero_add]
  rw [hb_eq]
  apply array_ext_getD_256 (vec128ToPoly16_size _)
    (butterflyStage_size _ _ (vec128ToPoly16_size _) (by decide) ⟨1, rfl⟩)
  intro idx hidx
  rw [getD_vec128ToPoly16 _ idx hidx,
      butterflyStage_getD _ _ (vec128ToPoly16_size _) (by decide) ⟨1, rfl⟩ hidx]
  dsimp only [vecBinomLayer7]
  by_cases h128 : idx < 128
  · have hq : idx / 8 < 16 := by omega
    have hm : idx % 256 < 128 := by omega
    simp only [hq, hm, ↓reduceDIte, ↓reduceIte, lane16_nttBinomialLayer7VecPair,
      getD_vec128ToPoly16 _ idx hidx, getD_vec128ToPoly16 _ (idx + 128) (by omega)]
    rw [lane16_idx_eq v (a1 := idx / 8 + 16) (a2 := (idx + 128) / 8)
      (b1 := idx % 8) (b2 := (idx + 128) % 8) (by omega) (by omega)]
  · have hq : ¬idx / 8 < 16 := by omega
    have hm : ¬idx % 256 < 128 := by omega
    simp only [hq, hm, ↓reduceDIte, ↓reduceIte, lane16_nttBinomialLayer7VecPair,
      getD_vec128ToPoly16 _ idx hidx, getD_vec128ToPoly16 _ (idx - 128) (by omega)]
    rw [lane16_idx_eq v (a1 := idx / 8 - 16) (a2 := (idx - 128) / 8)
      (b1 := idx % 8) (b2 := (idx - 128) % 8) (by omega) (by omega)]

/-- Parametric whole-vector forward NTT stage (`vCnt ∈ {8, 4, 2, 1}`, `len = 8 * vCnt`). -/
@[expose] def vecStage8h (vCnt kInit : Nat) (v : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 :=
  fun k =>
    let blk := k.val / (2 * vCnt)
    if k.val % (2 * vCnt) < vCnt then
      if h : k.val + vCnt < 32 then (nttLayer8hVecPair (v k) (v ⟨k.val + vCnt, h⟩) (kInit + blk)).1
      else v k
    else (nttLayer8hVecPair (v ⟨k.val - vCnt, by omega⟩) (v k) (kInit + blk)).2

section OpaqueStageTable

attribute [local irreducible] zetasTimesMontgomeryR neonMontgomeryMul16 vec128ToPoly16

theorem vecStage8h_spec {vCnt kInit : Nat}
    (hv : vCnt = 8 ∨ vCnt = 4 ∨ vCnt = 2 ∨ vCnt = 1)
    (hk : kInit + 32 / (2 * vCnt) ≤ 128) (v : Fin 32 → BitVec 128) :
    vec128ToPoly16 (vecStage8h vCnt kInit v) =
      (neonNttStage16 (8 * vCnt) kInit (vec128ToPoly16 v)).1 := by
  have hlen : 0 < 8 * vCnt := by rcases hv with rfl | rfl | rfl | rfl <;> omega
  have hdiv : 2 * (8 * vCnt) ∣ 256 := by
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨2, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨8, rfl⟩
    · exact ⟨16, rfl⟩
  rw [neonNttStage16_eq_butterfly]; dsimp only
  apply array_ext_getD_256 (vec128ToPoly16_size _)
    (butterflyStage_size _ _ (vec128ToPoly16_size _) hlen hdiv)
  intro idx hidx
  rw [getD_vec128ToPoly16 _ idx hidx,
      butterflyStage_getD _ _ (vec128ToPoly16_size _) hlen hdiv hidx]
  dsimp only [vecStage8h]
  have hblk : (idx / 8) / (2 * vCnt) = idx / (2 * (8 * vCnt)) := by
    rcases hv with rfl | rfl | rfl | rfl <;> omega
  have hkbnd : kInit + idx / (2 * (8 * vCnt)) < 128 := by
    rcases hv with rfl | rfl | rfl | rfl <;> omega
  rw [hblk]
  by_cases hm : idx % (2 * (8 * vCnt)) < 8 * vCnt
  · have hvm : (idx / 8) % (2 * vCnt) < vCnt := by
      rcases hv with rfl | rfl | rfl | rfl <;> omega
    have hlt32 : idx / 8 + vCnt < 32 := by
      rcases hv with rfl | rfl | rfl | rfl <;> omega
    have hib : idx + 8 * vCnt < 256 := by
      rcases hv with rfl | rfl | rfl | rfl <;> omega
    have hp1 := (lane16_nttLayer8hVecPair hkbnd (v ⟨idx / 8, by omega⟩)
      (v ⟨idx / 8 + vCnt, hlt32⟩) ⟨idx % 8, by omega⟩).1
    simp only [hm, hvm, hlt32, ↓reduceIte, ↓reduceDIte]
    rw [hp1, getD_vec128ToPoly16 _ idx hidx, getD_vec128ToPoly16 _ (idx + 8 * vCnt) hib,
        lane16_idx_eq v (a1 := idx / 8 + vCnt) (a2 := (idx + 8 * vCnt) / 8)
          (b1 := idx % 8) (b2 := (idx + 8 * vCnt) % 8)
          (by rcases hv with rfl | rfl | rfl | rfl <;> omega)
          (by rcases hv with rfl | rfl | rfl | rfl <;> omega)]
  · have hvm : ¬(idx / 8) % (2 * vCnt) < vCnt := by
      rcases hv with rfl | rfl | rfl | rfl <;> omega
    have hge : 8 * vCnt ≤ idx := by
      rcases hv with rfl | rfl | rfl | rfl <;> omega
    have hp2 := (lane16_nttLayer8hVecPair hkbnd (v ⟨idx / 8 - vCnt, by omega⟩)
      (v ⟨idx / 8, by omega⟩) ⟨idx % 8, by omega⟩).2
    simp only [hm, hvm, ↓reduceIte]
    rw [hp2, getD_vec128ToPoly16 _ idx hidx, getD_vec128ToPoly16 _ (idx - 8 * vCnt) (by omega),
        lane16_idx_eq v (a1 := idx / 8 - vCnt) (a2 := (idx - 8 * vCnt) / 8)
          (b1 := idx % 8) (b2 := (idx - 8 * vCnt) % 8)
          (by rcases hv with rfl | rfl | rfl | rfl <;> omega)
          (by rcases hv with rfl | rfl | rfl | rfl <;> omega)]

/-- Vector-level forward NTT stage at `len = 4` (`kInit = 32`). -/
@[expose] def vecStage4 (v : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 :=
  fun k =>
    let p := k.val / 2
    if k.val % 2 = 0 then
      (nttLayer4VecPair (v ⟨2 * p, by omega⟩) (v ⟨2 * p + 1, by omega⟩) (32 + 2 * p)).1
    else
      (nttLayer4VecPair (v ⟨2 * p, by omega⟩) (v ⟨2 * p + 1, by omega⟩) (32 + 2 * p)).2

theorem vecStage4_spec (v : Fin 32 → BitVec 128) :
    vec128ToPoly16 (vecStage4 v) = (neonNttStage16 4 32 (vec128ToPoly16 v)).1 := by
  rw [neonNttStage16_eq_butterfly]; dsimp only
  apply array_ext_getD_256 (vec128ToPoly16_size _)
    (butterflyStage_size _ _ (vec128ToPoly16_size _) (by decide) ⟨32, rfl⟩)
  intro idx hidx
  rw [getD_vec128ToPoly16 _ idx hidx,
      butterflyStage_getD _ _ (vec128ToPoly16_size _) (by decide) ⟨32, rfl⟩ hidx]
  dsimp only [vecStage4]
  set p := (idx / 8) / 2
  have hp : p < 16 := by omega
  have hpair := lane16_nttLayer4VecPair (k := 32 + 2 * p) (by omega)
    (v ⟨2 * p, by omega⟩) (v ⟨2 * p + 1, by omega⟩) ⟨idx % 8, by omega⟩
  dsimp only at hpair
  by_cases hev : (idx / 8) % 2 = 0
  · have hblk : 32 + idx / (2 * 4) = 32 + 2 * p := by omega
    simp only [hev, ↓reduceIte]
    rw [hpair.1, hblk]
    by_cases hm : idx % 8 < 4
    · simp only [hm, ↓reduceDIte, ↓reduceIte,
        getD_vec128ToPoly16 _ idx hidx, getD_vec128ToPoly16 _ (idx + 4) (by omega)]
      rw [lane16_idx_eq v (a1 := 2 * p) (a2 := idx / 8) (b1 := idx % 8) (b2 := idx % 8) (by omega) rfl,
          lane16_idx_eq v (a1 := 2 * p) (a2 := (idx + 4) / 8) (b1 := idx % 8 + 4) (b2 := (idx + 4) % 8)
            (by omega) (by omega)]
    · simp only [hm, ↓reduceDIte, ↓reduceIte,
        getD_vec128ToPoly16 _ idx hidx, getD_vec128ToPoly16 _ (idx - 4) (by omega)]
      rw [lane16_idx_eq v (a1 := 2 * p) (a2 := (idx - 4) / 8) (b1 := idx % 8 - 4) (b2 := (idx - 4) % 8)
            (by omega) (by omega),
          lane16_idx_eq v (a1 := 2 * p) (a2 := idx / 8) (b1 := idx % 8) (b2 := idx % 8) (by omega) rfl]
  · have hblk : 32 + idx / (2 * 4) = 32 + 2 * p + 1 := by omega
    simp only [hev, ↓reduceIte]
    rw [hpair.2, hblk]
    by_cases hm : idx % 8 < 4
    · simp only [hm, ↓reduceDIte, ↓reduceIte,
        getD_vec128ToPoly16 _ idx hidx, getD_vec128ToPoly16 _ (idx + 4) (by omega)]
      rw [lane16_idx_eq v (a1 := 2 * p + 1) (a2 := idx / 8) (b1 := idx % 8) (b2 := idx % 8) (by omega) rfl,
          lane16_idx_eq v (a1 := 2 * p + 1) (a2 := (idx + 4) / 8) (b1 := idx % 8 + 4) (b2 := (idx + 4) % 8)
            (by omega) (by omega)]
    · simp only [hm, ↓reduceDIte, ↓reduceIte,
        getD_vec128ToPoly16 _ idx hidx, getD_vec128ToPoly16 _ (idx - 4) (by omega)]
      rw [lane16_idx_eq v (a1 := 2 * p + 1) (a2 := (idx - 4) / 8) (b1 := idx % 8 - 4) (b2 := (idx - 4) % 8)
            (by omega) (by omega),
          lane16_idx_eq v (a1 := 2 * p + 1) (a2 := idx / 8) (b1 := idx % 8) (b2 := idx % 8) (by omega) rfl]

/-- Vector-level forward NTT stage at `len = 2` (`kInit = 64`). -/
@[expose] def vecStage2 (v : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 :=
  fun k =>
    let p := k.val / 2
    if k.val % 2 = 0 then
      (nttLayer2VecPair (v ⟨2 * p, by omega⟩) (v ⟨2 * p + 1, by omega⟩) (64 + 4 * p)).1
    else
      (nttLayer2VecPair (v ⟨2 * p, by omega⟩) (v ⟨2 * p + 1, by omega⟩) (64 + 4 * p)).2

theorem vecStage2_spec (v : Fin 32 → BitVec 128) :
    vec128ToPoly16 (vecStage2 v) = (neonNttStage16 2 64 (vec128ToPoly16 v)).1 := by
  rw [neonNttStage16_eq_butterfly]; dsimp only
  apply array_ext_getD_256 (vec128ToPoly16_size _)
    (butterflyStage_size _ _ (vec128ToPoly16_size _) (by decide) ⟨64, rfl⟩)
  intro idx hidx
  rw [getD_vec128ToPoly16 _ idx hidx,
      butterflyStage_getD _ _ (vec128ToPoly16_size _) (by decide) ⟨64, rfl⟩ hidx]
  dsimp only [vecStage2]
  set p := (idx / 8) / 2
  have hp : p < 16 := by omega
  have hpair := lane16_nttLayer2VecPair (k := 64 + 4 * p) (by omega)
    (v ⟨2 * p, by omega⟩) (v ⟨2 * p + 1, by omega⟩) ⟨idx % 8, by omega⟩
  dsimp only at hpair
  by_cases hev : (idx / 8) % 2 = 0
  · have hblk : 64 + idx / (2 * 2) = 64 + 4 * p + (idx % 8) / 4 := by omega
    simp only [hev, ↓reduceIte]
    rw [hpair.1, hblk]
    by_cases hm : (idx % 8) % 4 < 2
    · have hm' : idx % (2 * 2) < 2 := by omega
      simp only [hm, hm', ↓reduceDIte, ↓reduceIte,
        getD_vec128ToPoly16 _ idx hidx, getD_vec128ToPoly16 _ (idx + 2) (by omega)]
      rw [lane16_idx_eq v (a1 := 2 * p) (a2 := idx / 8) (b1 := idx % 8) (b2 := idx % 8) (by omega) rfl,
          lane16_idx_eq v (a1 := 2 * p) (a2 := (idx + 2) / 8) (b1 := idx % 8 + 2) (b2 := (idx + 2) % 8)
            (by omega) (by omega)]
    · have hm' : ¬idx % (2 * 2) < 2 := by omega
      simp only [hm, hm', ↓reduceDIte, ↓reduceIte,
        getD_vec128ToPoly16 _ idx hidx, getD_vec128ToPoly16 _ (idx - 2) (by omega)]
      rw [lane16_idx_eq v (a1 := 2 * p) (a2 := (idx - 2) / 8) (b1 := idx % 8 - 2) (b2 := (idx - 2) % 8)
            (by omega) (by omega),
          lane16_idx_eq v (a1 := 2 * p) (a2 := idx / 8) (b1 := idx % 8) (b2 := idx % 8) (by omega) rfl]
  · have hblk : 64 + idx / (2 * 2) = 64 + 4 * p + (2 + (idx % 8) / 4) := by omega
    simp only [hev, ↓reduceIte]
    rw [hpair.2, hblk]
    by_cases hm : (idx % 8) % 4 < 2
    · have hm' : idx % (2 * 2) < 2 := by omega
      simp only [hm, hm', ↓reduceDIte, ↓reduceIte,
        getD_vec128ToPoly16 _ idx hidx, getD_vec128ToPoly16 _ (idx + 2) (by omega)]
      rw [lane16_idx_eq v (a1 := 2 * p + 1) (a2 := idx / 8) (b1 := idx % 8) (b2 := idx % 8) (by omega) rfl,
          lane16_idx_eq v (a1 := 2 * p + 1) (a2 := (idx + 2) / 8) (b1 := idx % 8 + 2) (b2 := (idx + 2) % 8)
            (by omega) (by omega)]
    · have hm' : ¬idx % (2 * 2) < 2 := by omega
      simp only [hm, hm', ↓reduceDIte, ↓reduceIte,
        getD_vec128ToPoly16 _ idx hidx, getD_vec128ToPoly16 _ (idx - 2) (by omega)]
      rw [lane16_idx_eq v (a1 := 2 * p + 1) (a2 := (idx - 2) / 8) (b1 := idx % 8 - 2) (b2 := (idx - 2) % 8)
            (by omega) (by omega),
          lane16_idx_eq v (a1 := 2 * p + 1) (a2 := idx / 8) (b1 := idx % 8) (b2 := idx % 8) (by omega) rfl]

end OpaqueStageTable

/-- Vector-level pointwise Barrett reduction (`neonBarrettReduce16`). -/
@[expose] def vecBarrett (v : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 :=
  fun k => simdBarrett8h (v k)

theorem vecBarrett_spec (v : Fin 32 → BitVec 128) :
    vec128ToPoly16 (vecBarrett v) = (vec128ToPoly16 v).map neonBarrettReduce16 := by
  apply array_ext_getD_256 (vec128ToPoly16_size _) (by simp [vec128ToPoly16_size])
  intro idx hidx
  rw [getD_vec128ToPoly16 (vecBarrett v) idx hidx]
  dsimp only [vecBarrett]
  rw [lane16_simdBarrett8h, ← getD_vec128ToPoly16 v idx hidx]
  simp [Array.getD, vec128ToPoly16_size, hidx]

/-- Unrolled layers `128..8` of `neonPolyNttBinomial16` on 32 vectors. -/
@[expose] def vecBinomAfter8 (v : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 :=
  vecStage8h 1 16 (vecStage8h 2 8 (vecStage8h 4 4 (vecStage8h 8 2 (vecBinomLayer7 v))))

/-- Full 7-stage + Barrett `neonPolyNttBinomial16` on 32 vectors. -/
@[expose] def vecPolyNttBinom (v : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 :=
  vecBarrett (vecStage2 (vecStage4 (vecBinomAfter8 v)))

theorem vecPolyNttBinom_polyVec128 {p : Poly16} (hp : p.size = 256) :
    PolyVec128 (neonPolyNttBinomial16 p) = vecPolyNttBinom (PolyVec128 p) := by
  have heq : vec128ToPoly16 (vecPolyNttBinom (PolyVec128 p)) = neonPolyNttBinomial16 p := by
    unfold vecPolyNttBinom vecBinomAfter8 neonPolyNttBinomial16
    rw [vecBarrett_spec, vecStage2_spec, vecStage4_spec,
        vecStage8h_spec (Or.inr (Or.inr (Or.inr rfl))) (by decide),
        vecStage8h_spec (Or.inr (Or.inr (Or.inl rfl))) (by decide),
        vecStage8h_spec (Or.inr (Or.inl rfl)) (by decide),
        vecStage8h_spec (Or.inl rfl) (by decide),
        vecBinomLayer7_spec, vec128ToPoly16_polyVec128 hp]
    dsimp only
    simp only [neonNttStage16_snd]
  rw [← heq, polyVec128_vec128ToPoly16]

/-! ## 3. Exact Instruction-Level AdvSIMD Bridges (`simdMontMulPre_eq`, `nttLayer4/2_neon_eq`) -/

theorem simdAdd8h_comm (u w : BitVec 128) : simdAdd8h u w = simdAdd8h w u := by
  apply ext_lane16; intro i; simp [BitVec.add_comm]

theorem simdAdd8h_mul_left (b c a : BitVec 128) :
    simdAdd8h (simdMul8h b c) a = simdAdd8h a (simdMul8h b c) := simdAdd8h_comm _ _

theorem simdAdd8h_mont_left (b z a : BitVec 128) :
    simdAdd8h (simdMontMul8h b z) a = simdAdd8h a (simdMontMul8h b z) := simdAdd8h_comm _ _

theorem simdMontMulPre_eq (k : Nat) {z cPre : BitVec 16}
    (hk : k < 128 := by decide) (hz : z = montZetaAt k := by decide)
    (hc : cPre = z * 0xf301#16 := by decide) (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 z)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 cPre)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt k)) := by
  have hzt : zetaTableAt k = z := (zetasTimesMontgomeryR_getD hk).trans hz.symm
  rw [hzt]; subst hc
  apply ext_lane16; intro i
  simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
    lane16_dup8x16, lane16_simdMontMul8h, neonMontgomeryMul16, neonMontgomeryReduce16,
    BitVec.mul_assoc]

theorem simdMontMulQinv_eq (b zVec : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b zVec) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h b (dup8x16 0xf301#16)) zVec)
        (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b zVec := by
  apply ext_lane16; intro i
  simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
    lane16_dup8x16, lane16_simdMontMul8h, neonMontgomeryMul16, neonMontgomeryReduce16]
  have hmul : (lane16 b i * 0xf301#16) * lane16 zVec i = (lane16 b i * lane16 zVec i) * 62209#16 := by
    rw [BitVec.mul_assoc, BitVec.mul_comm 0xf301#16 (lane16 zVec i), ← BitVec.mul_assoc]
  rw [hmul]

theorem tbl_zeta4_slice_eq {b : Nat} (hb : b < 16) :
    simdTbl16b ((word32OfBytesLE ((zetaAtom.bytes.drop (64 + 4 * b)).take 4) 0).zeroExtend 128)
      0x03020302030203020100010001000100#128 =
    pack8x16 (fun i =>
      if i.val < 4 then zetaTableAt (32 + 2 * b) else zetaTableAt (32 + 2 * b + 1)) := by
  have hall : ∀ m : Fin 16,
      simdTbl16b ((word32OfBytesLE ((zetaAtom.bytes.drop (64 + 4 * m.val)).take 4) 0).zeroExtend 128)
        0x03020302030203020100010001000100#128 =
      pack8x16 (fun i =>
        if i.val < 4 then montZetaAt (32 + 2 * m.val) else montZetaAt (32 + 2 * m.val + 1)) := by
    decide
  rw [hall ⟨b, hb⟩]
  apply congrArg pack8x16; funext i
  rw [← zetasTimesMontgomeryR_getD (by omega), ← zetasTimesMontgomeryR_getD (by omega)]
  rfl

theorem tbl_zeta2_slice_eq {b : Nat} (hb : b < 16) :
    simdTbl16b ((word64OfBytesLE ((zetaAtom.bytes.drop (128 + 8 * b)).take 8) 0).zeroExtend 128)
      0x07060706030203020504050401000100#128 =
    pack8x16 (fun i =>
      if i.val / 2 = 0 then zetaTableAt (64 + 4 * b)
      else if i.val / 2 = 1 then zetaTableAt (64 + 4 * b + 2)
      else if i.val / 2 = 2 then zetaTableAt (64 + 4 * b + 1)
      else zetaTableAt (64 + 4 * b + 3)) := by
  have hall : ∀ m : Fin 16,
      simdTbl16b ((word64OfBytesLE ((zetaAtom.bytes.drop (128 + 8 * m.val)).take 8) 0).zeroExtend 128)
        0x07060706030203020504050401000100#128 =
      pack8x16 (fun i =>
        if i.val / 2 = 0 then montZetaAt (64 + 4 * m.val)
        else if i.val / 2 = 1 then montZetaAt (64 + 4 * m.val + 2)
        else if i.val / 2 = 2 then montZetaAt (64 + 4 * m.val + 1)
        else montZetaAt (64 + 4 * m.val + 3)) := by
    decide
  rw [hall ⟨b, hb⟩]
  apply congrArg pack8x16; funext i
  rw [← zetasTimesMontgomeryR_getD (by omega), ← zetasTimesMontgomeryR_getD (by omega),
      ← zetasTimesMontgomeryR_getD (by omega), ← zetasTimesMontgomeryR_getD (by omega)]
  rfl

theorem nttLayer4_neon_eq {b : Nat} (hb : b < 16) (vLo vHi : BitVec 128) :
    let a := simdZip1_2d vLo vHi
    let bVec := simdZip2_2d vLo vHi
    let zVec := simdTbl16b
      ((word32OfBytesLE ((zetaAtom.bytes.drop (64 + 4 * b)).take 4) 0).zeroExtend 128)
      0x03020302030203020100010001000100#128
    let t := simdSub8h (simdSshr8h (simdSqdmulh8h bVec zVec) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h bVec (dup8x16 0xf301#16)) zVec)
        (dup8x16 0x0d01#16)) 1)
    let a' := simdAdd8h t a
    let b' := simdSub8h a t
    (simdIns64 a' 1 (lane64 b' 0), simdZip2_2d a' b') =
      nttLayer4VecPair vLo vHi (32 + 2 * b) := by
  dsimp only [nttLayer4VecPair, simdZip1_2d, simdZip2_2d, simdIns64]
  rw [tbl_zeta4_slice_eq hb, simdMontMulQinv_eq, simdAdd8h_comm]
  congr 1

theorem nttLayer2_neon_eq {b : Nat} (hb : b < 16) (vLo vHi : BitVec 128) :
    let a := simdTrn1_4s vLo vHi
    let bVec := simdTrn2_4s vLo vHi
    let zVec := simdTbl16b
      ((word64OfBytesLE ((zetaAtom.bytes.drop (128 + 8 * b)).take 8) 0).zeroExtend 128)
      0x07060706030203020504050401000100#128
    let t := simdSub8h (simdSshr8h (simdSqdmulh8h bVec zVec) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h bVec (dup8x16 0xf301#16)) zVec)
        (dup8x16 0x0d01#16)) 1)
    let b' := simdSub8h a t
    let a' := simdAdd8h t a
    (simdTrn1_4s a' b', simdTrn2_4s a' b') =
      nttLayer2VecPair vLo vHi (64 + 4 * b) := by
  dsimp only [nttLayer2VecPair]
  rw [tbl_zeta2_slice_eq hb, simdMontMulQinv_eq, simdAdd8h_comm]

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR1Base
