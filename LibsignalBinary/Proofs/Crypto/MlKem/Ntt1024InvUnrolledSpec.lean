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
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase -- proof-setup: allow-public-import

/-!
# Shared 32-Vector Unrolled `InvNTT` (`len = 8..128 + Barrett`) Algebra (`Ntt1024InvUnrolledSpec`)

Shared pure specification and `Poly16` equivalence for all five unrolled Round-3 Kyber-1024
`invert_ntt_montgomery` blocks (`enc u`, `dec u'`, `enc v`, `dec v'`, `dec1 v`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvUnrolledSpec

open AtomSep (SepProp Dfrac ptsToU128 sepConj)
open CryptoGames.MLKEM (
  Poly16 zetasTimesMontgomeryR neonBarrettReduce16 neonMontgomeryMul16
  neonInvNttStage16 neonInvNttMontgomery16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane16 dup8x16 PolyVec128 ext_lane16 lane16_polyVec128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdSqdmulh8h simdSshr8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (
  montZetaAt zetasTimesMontgomeryR_getD zetaTableAt zetaTableAt_eq_zetasTimesMontgomeryR
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  butterflyStage_getD simdMontMul8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (
  simdBarrett8h lane16_simdBarrett8h invNttLayer8hVecPair lane16_invNttLayer8hVecPair
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (
  polyPairRange polyVecSlots simdAdd8h_comm simdMontMul8h_precomp_zeta
  neonInvNttStage16_eq_butterfly_pub neonInvNttStage16_size
)

/-! ## 1. 32-Vector Polynomial State (`Vec32`) & `vec32Slots` Layout -/

/-- Explicit 32 × 128-bit vector representation of a 256-coefficient `Poly16`. -/
@[ext]
structure Vec32 where
  (v00 v01 v02 v03 v04 v05 v06 v07 : BitVec 128)
  (v08 v09 v10 v11 v12 v13 v14 v15 : BitVec 128)
  (v16 v17 v18 v19 v20 v21 v22 v23 : BitVec 128)
  (v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128)

/-- Extract the 32 `PolyVec128` vectors of `p : Poly16` into a `Vec32`. -/
@[expose] def Vec32.ofPoly (p : Poly16) : Vec32 :=
  { v00 := PolyVec128 p ⟨0, by decide⟩, v01 := PolyVec128 p ⟨1, by decide⟩,
    v02 := PolyVec128 p ⟨2, by decide⟩, v03 := PolyVec128 p ⟨3, by decide⟩,
    v04 := PolyVec128 p ⟨4, by decide⟩, v05 := PolyVec128 p ⟨5, by decide⟩,
    v06 := PolyVec128 p ⟨6, by decide⟩, v07 := PolyVec128 p ⟨7, by decide⟩,
    v08 := PolyVec128 p ⟨8, by decide⟩, v09 := PolyVec128 p ⟨9, by decide⟩,
    v10 := PolyVec128 p ⟨10, by decide⟩, v11 := PolyVec128 p ⟨11, by decide⟩,
    v12 := PolyVec128 p ⟨12, by decide⟩, v13 := PolyVec128 p ⟨13, by decide⟩,
    v14 := PolyVec128 p ⟨14, by decide⟩, v15 := PolyVec128 p ⟨15, by decide⟩,
    v16 := PolyVec128 p ⟨16, by decide⟩, v17 := PolyVec128 p ⟨17, by decide⟩,
    v18 := PolyVec128 p ⟨18, by decide⟩, v19 := PolyVec128 p ⟨19, by decide⟩,
    v20 := PolyVec128 p ⟨20, by decide⟩, v21 := PolyVec128 p ⟨21, by decide⟩,
    v22 := PolyVec128 p ⟨22, by decide⟩, v23 := PolyVec128 p ⟨23, by decide⟩,
    v24 := PolyVec128 p ⟨24, by decide⟩, v25 := PolyVec128 p ⟨25, by decide⟩,
    v26 := PolyVec128 p ⟨26, by decide⟩, v27 := PolyVec128 p ⟨27, by decide⟩,
    v28 := PolyVec128 p ⟨28, by decide⟩, v29 := PolyVec128 p ⟨29, by decide⟩,
    v30 := PolyVec128 p ⟨30, by decide⟩, v31 := PolyVec128 p ⟨31, by decide⟩ }

/-- Flat 32-cell `ptsToU128` separation-logic predicate at `[base, base + 0x200)`. -/
@[expose] def vec32Slots (base : BitVec 64) (dq : Dfrac) (s : Vec32) : SepProp :=
  ptsToU128 base dq s.v00 ∗ ptsToU128 (base + 0x10#64) dq s.v01 ∗
  ptsToU128 (base + 0x20#64) dq s.v02 ∗ ptsToU128 (base + 0x30#64) dq s.v03 ∗
  ptsToU128 (base + 0x40#64) dq s.v04 ∗ ptsToU128 (base + 0x50#64) dq s.v05 ∗
  ptsToU128 (base + 0x60#64) dq s.v06 ∗ ptsToU128 (base + 0x70#64) dq s.v07 ∗
  ptsToU128 (base + 0x80#64) dq s.v08 ∗ ptsToU128 (base + 0x90#64) dq s.v09 ∗
  ptsToU128 (base + 0xa0#64) dq s.v10 ∗ ptsToU128 (base + 0xb0#64) dq s.v11 ∗
  ptsToU128 (base + 0xc0#64) dq s.v12 ∗ ptsToU128 (base + 0xd0#64) dq s.v13 ∗
  ptsToU128 (base + 0xe0#64) dq s.v14 ∗ ptsToU128 (base + 0xf0#64) dq s.v15 ∗
  ptsToU128 (base + 0x100#64) dq s.v16 ∗ ptsToU128 (base + 0x110#64) dq s.v17 ∗
  ptsToU128 (base + 0x120#64) dq s.v18 ∗ ptsToU128 (base + 0x130#64) dq s.v19 ∗
  ptsToU128 (base + 0x140#64) dq s.v20 ∗ ptsToU128 (base + 0x150#64) dq s.v21 ∗
  ptsToU128 (base + 0x160#64) dq s.v22 ∗ ptsToU128 (base + 0x170#64) dq s.v23 ∗
  ptsToU128 (base + 0x180#64) dq s.v24 ∗ ptsToU128 (base + 0x190#64) dq s.v25 ∗
  ptsToU128 (base + 0x1a0#64) dq s.v26 ∗ ptsToU128 (base + 0x1b0#64) dq s.v27 ∗
  ptsToU128 (base + 0x1c0#64) dq s.v28 ∗ ptsToU128 (base + 0x1d0#64) dq s.v29 ∗
  ptsToU128 (base + 0x1e0#64) dq s.v30 ∗ ptsToU128 (base + 0x1f0#64) dq s.v31

theorem polyVecSlots_eq_vec32Slots (base : BitVec 64) (dq : Dfrac) (p : Poly16) :
    polyVecSlots base dq p = vec32Slots base dq (Vec32.ofPoly p) := by
  simp [polyVecSlots, polyPairRange, vec32Slots, Vec32.ofPoly]

/-! ## 2. Unconditional Precomputed Zeta Montgomery-Multiply Rewrites (`k = 1..31`) -/

private theorem invMont_helper {k : Nat} {z zPre : BitVec 16} (hk : k < 128)
    (hz : montZetaAt k = z) (hp : z * 62209#16 = zPre) (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 z)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 zPre)) (dup8x16 3329#16)) 1) =
    simdMontMul8h v (dup8x16 (zetaTableAt k)) :=
  simdMontMul8h_precomp_zeta v
    (by rw [zetaTableAt_eq_zetasTimesMontgomeryR hk, zetasTimesMontgomeryR_getD hk]; exact hz) hp

theorem invMont_k01 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 64778#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 31498#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 1)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v
theorem invMont_k02 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 65177#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 14745#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 2)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v
theorem invMont_k03 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 64019#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 787#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 3)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v
theorem invMont_k04 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 1493#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 13525#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 4)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v
theorem invMont_k05 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 1422#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 53134#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 5)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v
theorem invMont_k06 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 287#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 28191#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 6)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v
theorem invMont_k07 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 202#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 48842#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 7)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v
theorem invMont_k08 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 65365#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 44629#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 8)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v
theorem invMont_k09 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 622#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 27758#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 9)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v
theorem invMont_k10 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 1577#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 61737#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 10)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v
theorem invMont_k11 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 182#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 49846#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 11)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v
theorem invMont_k12 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 962#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 10690#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 12)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v
theorem invMont_k13 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 64334#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 1358#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 13)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v
theorem invMont_k14 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 64062#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 54334#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 14)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v
theorem invMont_k15 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 1468#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 31164#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 15)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v
theorem invMont_k16 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 573#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 59709#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 16)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v
theorem invMont_k17 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 64211#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 17363#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 17)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v
theorem invMont_k18 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 264#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 39176#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 18)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v
theorem invMont_k19 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 383#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 36479#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 19)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v
theorem invMont_k20 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 64707#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 5571#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 20)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v
theorem invMont_k21 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 1458#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 64434#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 21)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v
theorem invMont_k22 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 63934#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 21438#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 22)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v
theorem invMont_k23 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 65406#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 39294#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 23)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v
theorem invMont_k24 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 64855#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 37463#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 24)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v
theorem invMont_k25 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 1017#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 24313#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 25)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v
theorem invMont_k26 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 732#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 55004#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 26)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v
theorem invMont_k27 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 608#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 8800#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 27)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v
theorem invMont_k28 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 63994#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 18426#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 28)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v
theorem invMont_k29 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 411#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 8859#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 29)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v
theorem invMont_k30 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 65331#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 26675#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 30)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v
theorem invMont_k31 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 63965#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 49373#16)) (dup8x16 3329#16)) 1) = simdMontMul8h v (dup8x16 (zetaTableAt 31)) :=
  invMont_helper (by decide) (by decide +kernel) (by decide +kernel) v

/-! ## 3. Exact Unrolled Stage Transformers (`len = 8..128` + Final `simdBarrett8h`) -/

@[expose] def invBf8L (va vb : BitVec 128) : BitVec 128 := simdAdd8h va vb
@[expose] def invBfBarrettL (va vb : BitVec 128) : BitVec 128 := simdBarrett8h (simdAdd8h vb va)
@[expose] def invBfR (va vb : BitVec 128) (k : Nat) : BitVec 128 :=
  simdMontMul8h (simdSub8h vb va) (dup8x16 (zetaTableAt k))

@[expose] def stage8Vec32 (s : Vec32) : Vec32 :=
  { v00 := invBf8L s.v00 s.v01, v01 := invBfR s.v00 s.v01 31,
    v02 := invBf8L s.v02 s.v03, v03 := invBfR s.v02 s.v03 30,
    v04 := invBf8L s.v04 s.v05, v05 := invBfR s.v04 s.v05 29,
    v06 := invBf8L s.v06 s.v07, v07 := invBfR s.v06 s.v07 28,
    v08 := invBf8L s.v08 s.v09, v09 := invBfR s.v08 s.v09 27,
    v10 := invBf8L s.v10 s.v11, v11 := invBfR s.v10 s.v11 26,
    v12 := invBf8L s.v12 s.v13, v13 := invBfR s.v12 s.v13 25,
    v14 := invBf8L s.v14 s.v15, v15 := invBfR s.v14 s.v15 24,
    v16 := invBf8L s.v16 s.v17, v17 := invBfR s.v16 s.v17 23,
    v18 := invBf8L s.v18 s.v19, v19 := invBfR s.v18 s.v19 22,
    v20 := invBf8L s.v20 s.v21, v21 := invBfR s.v20 s.v21 21,
    v22 := invBf8L s.v22 s.v23, v23 := invBfR s.v22 s.v23 20,
    v24 := invBf8L s.v24 s.v25, v25 := invBfR s.v24 s.v25 19,
    v26 := invBf8L s.v26 s.v27, v27 := invBfR s.v26 s.v27 18,
    v28 := invBf8L s.v28 s.v29, v29 := invBfR s.v28 s.v29 17,
    v30 := invBf8L s.v30 s.v31, v31 := invBfR s.v30 s.v31 16 }

@[expose] def stage16Vec32 (s : Vec32) : Vec32 :=
  { v00 := invBfBarrettL s.v00 s.v02, v01 := invBfBarrettL s.v01 s.v03,
    v02 := invBfR s.v00 s.v02 15, v03 := invBfR s.v01 s.v03 15,
    v04 := invBfBarrettL s.v04 s.v06, v05 := invBfBarrettL s.v05 s.v07,
    v06 := invBfR s.v04 s.v06 14, v07 := invBfR s.v05 s.v07 14,
    v08 := invBfBarrettL s.v08 s.v10, v09 := invBfBarrettL s.v09 s.v11,
    v10 := invBfR s.v08 s.v10 13, v11 := invBfR s.v09 s.v11 13,
    v12 := invBfBarrettL s.v12 s.v14, v13 := invBfBarrettL s.v13 s.v15,
    v14 := invBfR s.v12 s.v14 12, v15 := invBfR s.v13 s.v15 12,
    v16 := invBfBarrettL s.v16 s.v18, v17 := invBfBarrettL s.v17 s.v19,
    v18 := invBfR s.v16 s.v18 11, v19 := invBfR s.v17 s.v19 11,
    v20 := invBfBarrettL s.v20 s.v22, v21 := invBfBarrettL s.v21 s.v23,
    v22 := invBfR s.v20 s.v22 10, v23 := invBfR s.v21 s.v23 10,
    v24 := invBfBarrettL s.v24 s.v26, v25 := invBfBarrettL s.v25 s.v27,
    v26 := invBfR s.v24 s.v26 9, v27 := invBfR s.v25 s.v27 9,
    v28 := invBfBarrettL s.v28 s.v30, v29 := invBfBarrettL s.v29 s.v31,
    v30 := invBfR s.v28 s.v30 8, v31 := invBfR s.v29 s.v31 8 }

@[expose] def stage32Vec32 (s : Vec32) : Vec32 :=
  { v00 := invBfBarrettL s.v00 s.v04, v01 := invBfBarrettL s.v01 s.v05,
    v02 := invBfBarrettL s.v02 s.v06, v03 := invBfBarrettL s.v03 s.v07,
    v04 := invBfR s.v00 s.v04 7, v05 := invBfR s.v01 s.v05 7,
    v06 := invBfR s.v02 s.v06 7, v07 := invBfR s.v03 s.v07 7,
    v08 := invBfBarrettL s.v08 s.v12, v09 := invBfBarrettL s.v09 s.v13,
    v10 := invBfBarrettL s.v10 s.v14, v11 := invBfBarrettL s.v11 s.v15,
    v12 := invBfR s.v08 s.v12 6, v13 := invBfR s.v09 s.v13 6,
    v14 := invBfR s.v10 s.v14 6, v15 := invBfR s.v11 s.v15 6,
    v16 := invBfBarrettL s.v16 s.v20, v17 := invBfBarrettL s.v17 s.v21,
    v18 := invBfBarrettL s.v18 s.v22, v19 := invBfBarrettL s.v19 s.v23,
    v20 := invBfR s.v16 s.v20 5, v21 := invBfR s.v17 s.v21 5,
    v22 := invBfR s.v18 s.v22 5, v23 := invBfR s.v19 s.v23 5,
    v24 := invBfBarrettL s.v24 s.v28, v25 := invBfBarrettL s.v25 s.v29,
    v26 := invBfBarrettL s.v26 s.v30, v27 := invBfBarrettL s.v27 s.v31,
    v28 := invBfR s.v24 s.v28 4, v29 := invBfR s.v25 s.v29 4,
    v30 := invBfR s.v26 s.v30 4, v31 := invBfR s.v27 s.v31 4 }

@[expose] def stage64Vec32 (s : Vec32) : Vec32 :=
  { v00 := invBfBarrettL s.v00 s.v08, v01 := invBfBarrettL s.v01 s.v09,
    v02 := invBfBarrettL s.v02 s.v10, v03 := invBfBarrettL s.v03 s.v11,
    v04 := invBfBarrettL s.v04 s.v12, v05 := invBfBarrettL s.v05 s.v13,
    v06 := invBfBarrettL s.v06 s.v14, v07 := invBfBarrettL s.v07 s.v15,
    v08 := invBfR s.v00 s.v08 3, v09 := invBfR s.v01 s.v09 3,
    v10 := invBfR s.v02 s.v10 3, v11 := invBfR s.v03 s.v11 3,
    v12 := invBfR s.v04 s.v12 3, v13 := invBfR s.v05 s.v13 3,
    v14 := invBfR s.v06 s.v14 3, v15 := invBfR s.v07 s.v15 3,
    v16 := invBfBarrettL s.v16 s.v24, v17 := invBfBarrettL s.v17 s.v25,
    v18 := invBfBarrettL s.v18 s.v26, v19 := invBfBarrettL s.v19 s.v27,
    v20 := invBfBarrettL s.v20 s.v28, v21 := invBfBarrettL s.v21 s.v29,
    v22 := invBfBarrettL s.v22 s.v30, v23 := invBfBarrettL s.v23 s.v31,
    v24 := invBfR s.v16 s.v24 2, v25 := invBfR s.v17 s.v25 2,
    v26 := invBfR s.v18 s.v26 2, v27 := invBfR s.v19 s.v27 2,
    v28 := invBfR s.v20 s.v28 2, v29 := invBfR s.v21 s.v29 2,
    v30 := invBfR s.v22 s.v30 2, v31 := invBfR s.v23 s.v31 2 }

@[expose] def stage128Vec32 (s : Vec32) : Vec32 :=
  { v00 := invBfBarrettL s.v00 s.v16, v01 := invBfBarrettL s.v01 s.v17,
    v02 := invBfBarrettL s.v02 s.v18, v03 := invBfBarrettL s.v03 s.v19,
    v04 := invBfBarrettL s.v04 s.v20, v05 := invBfBarrettL s.v05 s.v21,
    v06 := invBfBarrettL s.v06 s.v22, v07 := invBfBarrettL s.v07 s.v23,
    v08 := invBfBarrettL s.v08 s.v24, v09 := invBfBarrettL s.v09 s.v25,
    v10 := invBfBarrettL s.v10 s.v26, v11 := invBfBarrettL s.v11 s.v27,
    v12 := invBfBarrettL s.v12 s.v28, v13 := invBfBarrettL s.v13 s.v29,
    v14 := invBfBarrettL s.v14 s.v30, v15 := invBfBarrettL s.v15 s.v31,
    v16 := invBfR s.v00 s.v16 1, v17 := invBfR s.v01 s.v17 1,
    v18 := invBfR s.v02 s.v18 1, v19 := invBfR s.v03 s.v19 1,
    v20 := invBfR s.v04 s.v20 1, v21 := invBfR s.v05 s.v21 1,
    v22 := invBfR s.v06 s.v22 1, v23 := invBfR s.v07 s.v23 1,
    v24 := invBfR s.v08 s.v24 1, v25 := invBfR s.v09 s.v25 1,
    v26 := invBfR s.v10 s.v26 1, v27 := invBfR s.v11 s.v27 1,
    v28 := invBfR s.v12 s.v28 1, v29 := invBfR s.v13 s.v29 1,
    v30 := invBfR s.v14 s.v30 1, v31 := invBfR s.v15 s.v31 1 }

@[expose] def barrettVec32 (s : Vec32) : Vec32 :=
  { v00 := simdBarrett8h s.v00, v01 := simdBarrett8h s.v01,
    v02 := simdBarrett8h s.v02, v03 := simdBarrett8h s.v03,
    v04 := simdBarrett8h s.v04, v05 := simdBarrett8h s.v05,
    v06 := simdBarrett8h s.v06, v07 := simdBarrett8h s.v07,
    v08 := simdBarrett8h s.v08, v09 := simdBarrett8h s.v09,
    v10 := simdBarrett8h s.v10, v11 := simdBarrett8h s.v11,
    v12 := simdBarrett8h s.v12, v13 := simdBarrett8h s.v13,
    v14 := simdBarrett8h s.v14, v15 := simdBarrett8h s.v15,
    v16 := simdBarrett8h s.v16, v17 := simdBarrett8h s.v17,
    v18 := simdBarrett8h s.v18, v19 := simdBarrett8h s.v19,
    v20 := simdBarrett8h s.v20, v21 := simdBarrett8h s.v21,
    v22 := simdBarrett8h s.v22, v23 := simdBarrett8h s.v23,
    v24 := simdBarrett8h s.v24, v25 := simdBarrett8h s.v25,
    v26 := simdBarrett8h s.v26, v27 := simdBarrett8h s.v27,
    v28 := simdBarrett8h s.v28, v29 := simdBarrett8h s.v29,
    v30 := simdBarrett8h s.v30, v31 := simdBarrett8h s.v31 }

@[expose] def invUnrolledPartAVec32 (s : Vec32) : Vec32 :=
  stage32Vec32 (stage16Vec32 (stage8Vec32 s))

@[expose] def invUnrolledPartBVec32 (s : Vec32) : Vec32 :=
  barrettVec32 (stage128Vec32 (stage64Vec32 s))

@[expose] def invUnrolledVec32 (s : Vec32) : Vec32 :=
  invUnrolledPartBVec32 (invUnrolledPartAVec32 s)

/-! ## 4. Equivalence with `neonInvNttMontgomery16` -/

theorem polyVec128_neonInvNttStage16_8h {vStep kInit : Nat} {barrettFirst : Bool} {p : Poly16}
    (hp : p.size = 256)
    (hvs : vStep = 1 ∨ vStep = 2 ∨ vStep = 4 ∨ vStep = 8 ∨ vStep = 16)
    {blk off : Nat} (hblk : blk < 32 / (2 * vStep)) (hoff : off < vStep)
    (hk : kInit - blk < 128)
    (hj0 : blk * (2 * vStep) + off < 32)
    (hj1 : blk * (2 * vStep) + off + vStep < 32) :
    let p' := (neonInvNttStage16 (8 * vStep) kInit barrettFirst p).1
    let va := PolyVec128 p ⟨blk * (2 * vStep) + off, hj0⟩
    let vb := PolyVec128 p ⟨blk * (2 * vStep) + off + vStep, hj1⟩
    PolyVec128 p' ⟨blk * (2 * vStep) + off, hj0⟩ =
      (if barrettFirst then invBfBarrettL va vb else invBf8L va vb) ∧
    PolyVec128 p' ⟨blk * (2 * vStep) + off + vStep, hj1⟩ = invBfR va vb (kInit - blk) := by
  dsimp only
  have hlhs_eq : ∀ va vb : BitVec 128,
      (if barrettFirst then invBfBarrettL va vb else invBf8L va vb) =
      (invNttLayer8hVecPair barrettFirst va vb (kInit - blk)).1 := by
    intro va vb
    cases barrettFirst <;> simp [invBfBarrettL, invBf8L, invNttLayer8hVecPair, simdAdd8h_comm]
  have hlen_pos : 0 < 8 * vStep := by rcases hvs with rfl | rfl | rfl | rfl | rfl <;> decide
  have hdv : 2 * (8 * vStep) ∣ 256 := by rcases hvs with rfl | rfl | rfl | rfl | rfl <;> decide
  constructor
  · rw [hlhs_eq]
    apply ext_lane16; intro i
    rw [lane16_polyVec128, (lane16_invNttLayer8hVecPair hk barrettFirst _ _ i).1,
        neonInvNttStage16_eq_butterfly_pub]
    dsimp only
    rw [butterflyStage_getD _ 0#16 hp hlen_pos hdv (by omega)]
    have h2 : (8 * (blk * (2 * vStep) + off) + i.val) % (2 * (8 * vStep)) = 8 * off + i.val := by
      rcases hvs with rfl | rfl | rfl | rfl | rfl <;> omega
    have hlt : 8 * off + i.val < 8 * vStep := by omega
    have ha : 8 * (blk * (2 * vStep) + off) + i.val + 8 * vStep =
        8 * (blk * (2 * vStep) + off + vStep) + i.val := by omega
    simp [h2, hlt, ha, lane16_polyVec128]
  · change PolyVec128 _ _ = (invNttLayer8hVecPair barrettFirst _ _ (kInit - blk)).2
    apply ext_lane16; intro i
    rw [lane16_polyVec128, (lane16_invNttLayer8hVecPair hk barrettFirst _ _ i).2,
        neonInvNttStage16_eq_butterfly_pub]
    dsimp only
    rw [butterflyStage_getD _ 0#16 hp hlen_pos hdv (by omega)]
    have h1 : (8 * (blk * (2 * vStep) + off + vStep) + i.val) / (2 * (8 * vStep)) = blk := by
      rcases hvs with rfl | rfl | rfl | rfl | rfl <;> omega
    have h2 : (8 * (blk * (2 * vStep) + off + vStep) + i.val) % (2 * (8 * vStep)) =
        8 * vStep + 8 * off + i.val := by
      rcases hvs with rfl | rfl | rfl | rfl | rfl <;> omega
    have hge : ¬ (8 * vStep + 8 * off + i.val < 8 * vStep) := by omega
    have hs : 8 * (blk * (2 * vStep) + off + vStep) + i.val - 8 * vStep =
        8 * (blk * (2 * vStep) + off) + i.val := by omega
    simp [h1, h2, hge, hs, lane16_polyVec128]

theorem stage8Vec32_ofPoly_eq {p : Poly16} (hp : p.size = 256) :
    stage8Vec32 (Vec32.ofPoly p) = Vec32.ofPoly (neonInvNttStage16 8 31 false p).1 := by
  have h_0_0 := polyVec128_neonInvNttStage16_8h (vStep := 1) (kInit := 31) (barrettFirst := false) hp (by decide) (blk := 0) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_1_0 := polyVec128_neonInvNttStage16_8h (vStep := 1) (kInit := 31) (barrettFirst := false) hp (by decide) (blk := 1) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_2_0 := polyVec128_neonInvNttStage16_8h (vStep := 1) (kInit := 31) (barrettFirst := false) hp (by decide) (blk := 2) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_3_0 := polyVec128_neonInvNttStage16_8h (vStep := 1) (kInit := 31) (barrettFirst := false) hp (by decide) (blk := 3) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_4_0 := polyVec128_neonInvNttStage16_8h (vStep := 1) (kInit := 31) (barrettFirst := false) hp (by decide) (blk := 4) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_5_0 := polyVec128_neonInvNttStage16_8h (vStep := 1) (kInit := 31) (barrettFirst := false) hp (by decide) (blk := 5) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_6_0 := polyVec128_neonInvNttStage16_8h (vStep := 1) (kInit := 31) (barrettFirst := false) hp (by decide) (blk := 6) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_7_0 := polyVec128_neonInvNttStage16_8h (vStep := 1) (kInit := 31) (barrettFirst := false) hp (by decide) (blk := 7) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_8_0 := polyVec128_neonInvNttStage16_8h (vStep := 1) (kInit := 31) (barrettFirst := false) hp (by decide) (blk := 8) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_9_0 := polyVec128_neonInvNttStage16_8h (vStep := 1) (kInit := 31) (barrettFirst := false) hp (by decide) (blk := 9) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_10_0 := polyVec128_neonInvNttStage16_8h (vStep := 1) (kInit := 31) (barrettFirst := false) hp (by decide) (blk := 10) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_11_0 := polyVec128_neonInvNttStage16_8h (vStep := 1) (kInit := 31) (barrettFirst := false) hp (by decide) (blk := 11) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_12_0 := polyVec128_neonInvNttStage16_8h (vStep := 1) (kInit := 31) (barrettFirst := false) hp (by decide) (blk := 12) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_13_0 := polyVec128_neonInvNttStage16_8h (vStep := 1) (kInit := 31) (barrettFirst := false) hp (by decide) (blk := 13) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_14_0 := polyVec128_neonInvNttStage16_8h (vStep := 1) (kInit := 31) (barrettFirst := false) hp (by decide) (blk := 14) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_15_0 := polyVec128_neonInvNttStage16_8h (vStep := 1) (kInit := 31) (barrettFirst := false) hp (by decide) (blk := 15) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact Vec32.ext h_0_0.1.symm h_0_0.2.symm h_1_0.1.symm h_1_0.2.symm h_2_0.1.symm h_2_0.2.symm h_3_0.1.symm h_3_0.2.symm h_4_0.1.symm h_4_0.2.symm h_5_0.1.symm h_5_0.2.symm h_6_0.1.symm h_6_0.2.symm h_7_0.1.symm h_7_0.2.symm h_8_0.1.symm h_8_0.2.symm h_9_0.1.symm h_9_0.2.symm h_10_0.1.symm h_10_0.2.symm h_11_0.1.symm h_11_0.2.symm h_12_0.1.symm h_12_0.2.symm h_13_0.1.symm h_13_0.2.symm h_14_0.1.symm h_14_0.2.symm h_15_0.1.symm h_15_0.2.symm

theorem stage16Vec32_ofPoly_eq {p : Poly16} (hp : p.size = 256) :
    stage16Vec32 (Vec32.ofPoly p) = Vec32.ofPoly (neonInvNttStage16 16 15 true p).1 := by
  have h_0_0 := polyVec128_neonInvNttStage16_8h (vStep := 2) (kInit := 15) (barrettFirst := true) hp (by decide) (blk := 0) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_0_1 := polyVec128_neonInvNttStage16_8h (vStep := 2) (kInit := 15) (barrettFirst := true) hp (by decide) (blk := 0) (off := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_1_0 := polyVec128_neonInvNttStage16_8h (vStep := 2) (kInit := 15) (barrettFirst := true) hp (by decide) (blk := 1) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_1_1 := polyVec128_neonInvNttStage16_8h (vStep := 2) (kInit := 15) (barrettFirst := true) hp (by decide) (blk := 1) (off := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_2_0 := polyVec128_neonInvNttStage16_8h (vStep := 2) (kInit := 15) (barrettFirst := true) hp (by decide) (blk := 2) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_2_1 := polyVec128_neonInvNttStage16_8h (vStep := 2) (kInit := 15) (barrettFirst := true) hp (by decide) (blk := 2) (off := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_3_0 := polyVec128_neonInvNttStage16_8h (vStep := 2) (kInit := 15) (barrettFirst := true) hp (by decide) (blk := 3) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_3_1 := polyVec128_neonInvNttStage16_8h (vStep := 2) (kInit := 15) (barrettFirst := true) hp (by decide) (blk := 3) (off := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_4_0 := polyVec128_neonInvNttStage16_8h (vStep := 2) (kInit := 15) (barrettFirst := true) hp (by decide) (blk := 4) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_4_1 := polyVec128_neonInvNttStage16_8h (vStep := 2) (kInit := 15) (barrettFirst := true) hp (by decide) (blk := 4) (off := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_5_0 := polyVec128_neonInvNttStage16_8h (vStep := 2) (kInit := 15) (barrettFirst := true) hp (by decide) (blk := 5) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_5_1 := polyVec128_neonInvNttStage16_8h (vStep := 2) (kInit := 15) (barrettFirst := true) hp (by decide) (blk := 5) (off := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_6_0 := polyVec128_neonInvNttStage16_8h (vStep := 2) (kInit := 15) (barrettFirst := true) hp (by decide) (blk := 6) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_6_1 := polyVec128_neonInvNttStage16_8h (vStep := 2) (kInit := 15) (barrettFirst := true) hp (by decide) (blk := 6) (off := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_7_0 := polyVec128_neonInvNttStage16_8h (vStep := 2) (kInit := 15) (barrettFirst := true) hp (by decide) (blk := 7) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_7_1 := polyVec128_neonInvNttStage16_8h (vStep := 2) (kInit := 15) (barrettFirst := true) hp (by decide) (blk := 7) (off := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact Vec32.ext h_0_0.1.symm h_0_1.1.symm h_0_0.2.symm h_0_1.2.symm h_1_0.1.symm h_1_1.1.symm h_1_0.2.symm h_1_1.2.symm h_2_0.1.symm h_2_1.1.symm h_2_0.2.symm h_2_1.2.symm h_3_0.1.symm h_3_1.1.symm h_3_0.2.symm h_3_1.2.symm h_4_0.1.symm h_4_1.1.symm h_4_0.2.symm h_4_1.2.symm h_5_0.1.symm h_5_1.1.symm h_5_0.2.symm h_5_1.2.symm h_6_0.1.symm h_6_1.1.symm h_6_0.2.symm h_6_1.2.symm h_7_0.1.symm h_7_1.1.symm h_7_0.2.symm h_7_1.2.symm

theorem stage32Vec32_ofPoly_eq {p : Poly16} (hp : p.size = 256) :
    stage32Vec32 (Vec32.ofPoly p) = Vec32.ofPoly (neonInvNttStage16 32 7 true p).1 := by
  have h_0_0 := polyVec128_neonInvNttStage16_8h (vStep := 4) (kInit := 7) (barrettFirst := true) hp (by decide) (blk := 0) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_0_1 := polyVec128_neonInvNttStage16_8h (vStep := 4) (kInit := 7) (barrettFirst := true) hp (by decide) (blk := 0) (off := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_0_2 := polyVec128_neonInvNttStage16_8h (vStep := 4) (kInit := 7) (barrettFirst := true) hp (by decide) (blk := 0) (off := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_0_3 := polyVec128_neonInvNttStage16_8h (vStep := 4) (kInit := 7) (barrettFirst := true) hp (by decide) (blk := 0) (off := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_1_0 := polyVec128_neonInvNttStage16_8h (vStep := 4) (kInit := 7) (barrettFirst := true) hp (by decide) (blk := 1) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_1_1 := polyVec128_neonInvNttStage16_8h (vStep := 4) (kInit := 7) (barrettFirst := true) hp (by decide) (blk := 1) (off := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_1_2 := polyVec128_neonInvNttStage16_8h (vStep := 4) (kInit := 7) (barrettFirst := true) hp (by decide) (blk := 1) (off := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_1_3 := polyVec128_neonInvNttStage16_8h (vStep := 4) (kInit := 7) (barrettFirst := true) hp (by decide) (blk := 1) (off := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_2_0 := polyVec128_neonInvNttStage16_8h (vStep := 4) (kInit := 7) (barrettFirst := true) hp (by decide) (blk := 2) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_2_1 := polyVec128_neonInvNttStage16_8h (vStep := 4) (kInit := 7) (barrettFirst := true) hp (by decide) (blk := 2) (off := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_2_2 := polyVec128_neonInvNttStage16_8h (vStep := 4) (kInit := 7) (barrettFirst := true) hp (by decide) (blk := 2) (off := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_2_3 := polyVec128_neonInvNttStage16_8h (vStep := 4) (kInit := 7) (barrettFirst := true) hp (by decide) (blk := 2) (off := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_3_0 := polyVec128_neonInvNttStage16_8h (vStep := 4) (kInit := 7) (barrettFirst := true) hp (by decide) (blk := 3) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_3_1 := polyVec128_neonInvNttStage16_8h (vStep := 4) (kInit := 7) (barrettFirst := true) hp (by decide) (blk := 3) (off := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_3_2 := polyVec128_neonInvNttStage16_8h (vStep := 4) (kInit := 7) (barrettFirst := true) hp (by decide) (blk := 3) (off := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_3_3 := polyVec128_neonInvNttStage16_8h (vStep := 4) (kInit := 7) (barrettFirst := true) hp (by decide) (blk := 3) (off := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact Vec32.ext h_0_0.1.symm h_0_1.1.symm h_0_2.1.symm h_0_3.1.symm h_0_0.2.symm h_0_1.2.symm h_0_2.2.symm h_0_3.2.symm h_1_0.1.symm h_1_1.1.symm h_1_2.1.symm h_1_3.1.symm h_1_0.2.symm h_1_1.2.symm h_1_2.2.symm h_1_3.2.symm h_2_0.1.symm h_2_1.1.symm h_2_2.1.symm h_2_3.1.symm h_2_0.2.symm h_2_1.2.symm h_2_2.2.symm h_2_3.2.symm h_3_0.1.symm h_3_1.1.symm h_3_2.1.symm h_3_3.1.symm h_3_0.2.symm h_3_1.2.symm h_3_2.2.symm h_3_3.2.symm

theorem stage64Vec32_ofPoly_eq {p : Poly16} (hp : p.size = 256) :
    stage64Vec32 (Vec32.ofPoly p) = Vec32.ofPoly (neonInvNttStage16 64 3 true p).1 := by
  have h_0_0 := polyVec128_neonInvNttStage16_8h (vStep := 8) (kInit := 3) (barrettFirst := true) hp (by decide) (blk := 0) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_0_1 := polyVec128_neonInvNttStage16_8h (vStep := 8) (kInit := 3) (barrettFirst := true) hp (by decide) (blk := 0) (off := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_0_2 := polyVec128_neonInvNttStage16_8h (vStep := 8) (kInit := 3) (barrettFirst := true) hp (by decide) (blk := 0) (off := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_0_3 := polyVec128_neonInvNttStage16_8h (vStep := 8) (kInit := 3) (barrettFirst := true) hp (by decide) (blk := 0) (off := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_0_4 := polyVec128_neonInvNttStage16_8h (vStep := 8) (kInit := 3) (barrettFirst := true) hp (by decide) (blk := 0) (off := 4) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_0_5 := polyVec128_neonInvNttStage16_8h (vStep := 8) (kInit := 3) (barrettFirst := true) hp (by decide) (blk := 0) (off := 5) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_0_6 := polyVec128_neonInvNttStage16_8h (vStep := 8) (kInit := 3) (barrettFirst := true) hp (by decide) (blk := 0) (off := 6) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_0_7 := polyVec128_neonInvNttStage16_8h (vStep := 8) (kInit := 3) (barrettFirst := true) hp (by decide) (blk := 0) (off := 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_1_0 := polyVec128_neonInvNttStage16_8h (vStep := 8) (kInit := 3) (barrettFirst := true) hp (by decide) (blk := 1) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_1_1 := polyVec128_neonInvNttStage16_8h (vStep := 8) (kInit := 3) (barrettFirst := true) hp (by decide) (blk := 1) (off := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_1_2 := polyVec128_neonInvNttStage16_8h (vStep := 8) (kInit := 3) (barrettFirst := true) hp (by decide) (blk := 1) (off := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_1_3 := polyVec128_neonInvNttStage16_8h (vStep := 8) (kInit := 3) (barrettFirst := true) hp (by decide) (blk := 1) (off := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_1_4 := polyVec128_neonInvNttStage16_8h (vStep := 8) (kInit := 3) (barrettFirst := true) hp (by decide) (blk := 1) (off := 4) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_1_5 := polyVec128_neonInvNttStage16_8h (vStep := 8) (kInit := 3) (barrettFirst := true) hp (by decide) (blk := 1) (off := 5) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_1_6 := polyVec128_neonInvNttStage16_8h (vStep := 8) (kInit := 3) (barrettFirst := true) hp (by decide) (blk := 1) (off := 6) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_1_7 := polyVec128_neonInvNttStage16_8h (vStep := 8) (kInit := 3) (barrettFirst := true) hp (by decide) (blk := 1) (off := 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact Vec32.ext h_0_0.1.symm h_0_1.1.symm h_0_2.1.symm h_0_3.1.symm h_0_4.1.symm h_0_5.1.symm h_0_6.1.symm h_0_7.1.symm h_0_0.2.symm h_0_1.2.symm h_0_2.2.symm h_0_3.2.symm h_0_4.2.symm h_0_5.2.symm h_0_6.2.symm h_0_7.2.symm h_1_0.1.symm h_1_1.1.symm h_1_2.1.symm h_1_3.1.symm h_1_4.1.symm h_1_5.1.symm h_1_6.1.symm h_1_7.1.symm h_1_0.2.symm h_1_1.2.symm h_1_2.2.symm h_1_3.2.symm h_1_4.2.symm h_1_5.2.symm h_1_6.2.symm h_1_7.2.symm

theorem stage128Vec32_ofPoly_eq {p : Poly16} (hp : p.size = 256) :
    stage128Vec32 (Vec32.ofPoly p) = Vec32.ofPoly (neonInvNttStage16 128 1 true p).1 := by
  have h_0_0 := polyVec128_neonInvNttStage16_8h (vStep := 16) (kInit := 1) (barrettFirst := true) hp (by decide) (blk := 0) (off := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_0_1 := polyVec128_neonInvNttStage16_8h (vStep := 16) (kInit := 1) (barrettFirst := true) hp (by decide) (blk := 0) (off := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_0_2 := polyVec128_neonInvNttStage16_8h (vStep := 16) (kInit := 1) (barrettFirst := true) hp (by decide) (blk := 0) (off := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_0_3 := polyVec128_neonInvNttStage16_8h (vStep := 16) (kInit := 1) (barrettFirst := true) hp (by decide) (blk := 0) (off := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_0_4 := polyVec128_neonInvNttStage16_8h (vStep := 16) (kInit := 1) (barrettFirst := true) hp (by decide) (blk := 0) (off := 4) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_0_5 := polyVec128_neonInvNttStage16_8h (vStep := 16) (kInit := 1) (barrettFirst := true) hp (by decide) (blk := 0) (off := 5) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_0_6 := polyVec128_neonInvNttStage16_8h (vStep := 16) (kInit := 1) (barrettFirst := true) hp (by decide) (blk := 0) (off := 6) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_0_7 := polyVec128_neonInvNttStage16_8h (vStep := 16) (kInit := 1) (barrettFirst := true) hp (by decide) (blk := 0) (off := 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_0_8 := polyVec128_neonInvNttStage16_8h (vStep := 16) (kInit := 1) (barrettFirst := true) hp (by decide) (blk := 0) (off := 8) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_0_9 := polyVec128_neonInvNttStage16_8h (vStep := 16) (kInit := 1) (barrettFirst := true) hp (by decide) (blk := 0) (off := 9) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_0_10 := polyVec128_neonInvNttStage16_8h (vStep := 16) (kInit := 1) (barrettFirst := true) hp (by decide) (blk := 0) (off := 10) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_0_11 := polyVec128_neonInvNttStage16_8h (vStep := 16) (kInit := 1) (barrettFirst := true) hp (by decide) (blk := 0) (off := 11) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_0_12 := polyVec128_neonInvNttStage16_8h (vStep := 16) (kInit := 1) (barrettFirst := true) hp (by decide) (blk := 0) (off := 12) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_0_13 := polyVec128_neonInvNttStage16_8h (vStep := 16) (kInit := 1) (barrettFirst := true) hp (by decide) (blk := 0) (off := 13) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_0_14 := polyVec128_neonInvNttStage16_8h (vStep := 16) (kInit := 1) (barrettFirst := true) hp (by decide) (blk := 0) (off := 14) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h_0_15 := polyVec128_neonInvNttStage16_8h (vStep := 16) (kInit := 1) (barrettFirst := true) hp (by decide) (blk := 0) (off := 15) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact Vec32.ext h_0_0.1.symm h_0_1.1.symm h_0_2.1.symm h_0_3.1.symm h_0_4.1.symm h_0_5.1.symm h_0_6.1.symm h_0_7.1.symm h_0_8.1.symm h_0_9.1.symm h_0_10.1.symm h_0_11.1.symm h_0_12.1.symm h_0_13.1.symm h_0_14.1.symm h_0_15.1.symm h_0_0.2.symm h_0_1.2.symm h_0_2.2.symm h_0_3.2.symm h_0_4.2.symm h_0_5.2.symm h_0_6.2.symm h_0_7.2.symm h_0_8.2.symm h_0_9.2.symm h_0_10.2.symm h_0_11.2.symm h_0_12.2.symm h_0_13.2.symm h_0_14.2.symm h_0_15.2.symm

private theorem polyVec128_map_barrett {p : Poly16} (hp : p.size = 256) (idx : Fin 32) :
    simdBarrett8h (PolyVec128 p idx) = PolyVec128 (p.map neonBarrettReduce16) idx := by
  apply ext_lane16; intro i
  have hlt : 8 * idx.val + i.val < 256 := by omega
  simp [Array.getD, hp, hlt]

theorem barrettVec32_ofPoly_eq {p : Poly16} (hp : p.size = 256) :
    barrettVec32 (Vec32.ofPoly p) = Vec32.ofPoly (p.map neonBarrettReduce16) :=
  Vec32.ext (polyVec128_map_barrett hp ⟨0, by decide⟩) (polyVec128_map_barrett hp ⟨1, by decide⟩) (polyVec128_map_barrett hp ⟨2, by decide⟩) (polyVec128_map_barrett hp ⟨3, by decide⟩) (polyVec128_map_barrett hp ⟨4, by decide⟩) (polyVec128_map_barrett hp ⟨5, by decide⟩) (polyVec128_map_barrett hp ⟨6, by decide⟩) (polyVec128_map_barrett hp ⟨7, by decide⟩) (polyVec128_map_barrett hp ⟨8, by decide⟩) (polyVec128_map_barrett hp ⟨9, by decide⟩) (polyVec128_map_barrett hp ⟨10, by decide⟩) (polyVec128_map_barrett hp ⟨11, by decide⟩) (polyVec128_map_barrett hp ⟨12, by decide⟩) (polyVec128_map_barrett hp ⟨13, by decide⟩) (polyVec128_map_barrett hp ⟨14, by decide⟩) (polyVec128_map_barrett hp ⟨15, by decide⟩) (polyVec128_map_barrett hp ⟨16, by decide⟩) (polyVec128_map_barrett hp ⟨17, by decide⟩) (polyVec128_map_barrett hp ⟨18, by decide⟩) (polyVec128_map_barrett hp ⟨19, by decide⟩) (polyVec128_map_barrett hp ⟨20, by decide⟩) (polyVec128_map_barrett hp ⟨21, by decide⟩) (polyVec128_map_barrett hp ⟨22, by decide⟩) (polyVec128_map_barrett hp ⟨23, by decide⟩) (polyVec128_map_barrett hp ⟨24, by decide⟩) (polyVec128_map_barrett hp ⟨25, by decide⟩) (polyVec128_map_barrett hp ⟨26, by decide⟩) (polyVec128_map_barrett hp ⟨27, by decide⟩) (polyVec128_map_barrett hp ⟨28, by decide⟩) (polyVec128_map_barrett hp ⟨29, by decide⟩) (polyVec128_map_barrett hp ⟨30, by decide⟩) (polyVec128_map_barrett hp ⟨31, by decide⟩)

theorem neonInvNttStage16_snd (len kInit : Nat) (barrettFirst : Bool) (p : Poly16) :
    (neonInvNttStage16 len kInit barrettFirst p).2 = kInit - 256 / (2 * len) := by
  rw [neonInvNttStage16_eq_butterfly_pub]

theorem invUnrolledVec32_ofPoly_eq {dot : Poly16} (hdot : dot.size = 256) :
    let p1 := (neonInvNttStage16 2 127 true dot).1
    let p2 := (neonInvNttStage16 4 63 false p1).1
    invUnrolledVec32 (Vec32.ofPoly p2) = Vec32.ofPoly (neonInvNttMontgomery16 dot) := by
  dsimp only [invUnrolledVec32, invUnrolledPartAVec32, invUnrolledPartBVec32]
  have hk1 : (neonInvNttStage16 2 127 true dot).2 = 63 := neonInvNttStage16_snd 2 127 true dot
  have hs1 := neonInvNttStage16_size (len := 2) (kInit := 127) (barrettFirst := true) hdot (by decide) (by decide)
  have hs2 := neonInvNttStage16_size (len := 4) (kInit := 63) (barrettFirst := false) hs1 (by decide) (by decide)
  have hs3 := neonInvNttStage16_size (len := 8) (kInit := 31) (barrettFirst := false) hs2 (by decide) (by decide)
  have hs4 := neonInvNttStage16_size (len := 16) (kInit := 15) (barrettFirst := true) hs3 (by decide) (by decide)
  have hs5 := neonInvNttStage16_size (len := 32) (kInit := 7) (barrettFirst := true) hs4 (by decide) (by decide)
  have hs6 := neonInvNttStage16_size (len := 64) (kInit := 3) (barrettFirst := true) hs5 (by decide) (by decide)
  have hs7 := neonInvNttStage16_size (len := 128) (kInit := 1) (barrettFirst := true) hs6 (by decide) (by decide)
  rw [stage8Vec32_ofPoly_eq hs2, stage16Vec32_ofPoly_eq hs3, stage32Vec32_ofPoly_eq hs4,
      stage64Vec32_ofPoly_eq hs5, stage128Vec32_ofPoly_eq hs6, barrettVec32_ofPoly_eq hs7]
  unfold neonInvNttMontgomery16
  rcases e1 : neonInvNttStage16 2 127 true dot with ⟨q1, k1⟩
  have ek1 : k1 = 63 := by rw [e1] at hk1; exact hk1
  subst ek1
  rcases e2 : neonInvNttStage16 4 63 false q1 with ⟨q2, k2⟩
  have ek2 : k2 = 31 := by have h := neonInvNttStage16_snd 4 63 false q1; rw [e2] at h; exact h
  subst ek2
  rcases e3 : neonInvNttStage16 8 31 false q2 with ⟨q3, k3⟩
  have ek3 : k3 = 15 := by have h := neonInvNttStage16_snd 8 31 false q2; rw [e3] at h; exact h
  subst ek3
  rcases e4 : neonInvNttStage16 16 15 true q3 with ⟨q4, k4⟩
  have ek4 : k4 = 7 := by have h := neonInvNttStage16_snd 16 15 true q3; rw [e4] at h; exact h
  subst ek4
  rcases e5 : neonInvNttStage16 32 7 true q4 with ⟨q5, k5⟩
  have ek5 : k5 = 3 := by have h := neonInvNttStage16_snd 32 7 true q4; rw [e5] at h; exact h
  subst ek5
  rcases e6 : neonInvNttStage16 64 3 true q5 with ⟨q6, k6⟩
  have ek6 : k6 = 1 := by have h := neonInvNttStage16_snd 64 3 true q5; rw [e6] at h; exact h
  subst ek6
  rcases e7 : neonInvNttStage16 128 1 true q6 with ⟨q7, k7⟩
  simp only [e2, e3, e4, e5, e6, e7]

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvUnrolledSpec
