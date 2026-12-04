/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import

/-!
# Pure 5-Stage NEON `InvNtt` Vector DAG (`LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure`)

Defines the encapsulated 32-vector stage sequence `st0 .. st5, stOut` for `P8` (`+0x1078..+0x28bc`,
layers `len ∈ {8, 16, 32, 64, 128}` + final `neonBarrettReduce16` pass) and proves bit-exact
equivalence to `CryptoGames.MLKEM.neonInvNttMontgomery16` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure

open CryptoGames.MLKEM (
  Poly16 neonBarrettReduce16 neonMontgomeryReduce16 neonMontgomeryMul16
  neonInvNttStage16 neonInvNttMontgomery16 zetasTimesMontgomeryR
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane16 dup8x16 ext_lane16 lane16_dup8x16 PolyVec128 lane16_polyVec128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSshr8h
  lane16_simdAdd8h lane16_simdSub8h lane16_simdMul8h lane16_simdSqdmulh8h lane16_simdSshr8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (
  montZetaAt zetaTableAt zetasTimesMontgomeryR_getD montgomery_precomp_mul
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  foldl_range_stepK butterflyStage butterflyStage_size butterflyStage_getD
  simdMontMul8h lane16_simdMontMul8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (
  simdBarrett8h lane16_simdBarrett8h simdBarrett8h_eq_mla
  invNttLayer8hVecPair lane16_invNttLayer8hVecPair
)

/-! ## 1. Encapsulated 32-Vector Stage Sequence `st0 .. st5, stOut` -/

def invStageVec (step kInit : Nat) (barrettFirst : Bool)
    (prev : Nat → BitVec 128) (idx : Nat) : BitVec 128 :=
  let i := idx % 32
  let blk := i / (2 * step)
  let k := kInit - blk
  if i % (2 * step) < step then
    (invNttLayer8hVecPair barrettFirst (prev i) (prev ((i + step) % 32)) k).1
  else
    (invNttLayer8hVecPair barrettFirst (prev ((i - step) % 32)) (prev i) k).2

def st0 (p : Poly16) (idx : Nat) : BitVec 128 :=
  PolyVec128 p ⟨idx % 32, Nat.mod_lt _ (by decide)⟩

def st1 (p : Poly16) : Nat → BitVec 128 := invStageVec 1 31 false (st0 p)
def st2 (p : Poly16) : Nat → BitVec 128 := invStageVec 2 15 true (st1 p)
def st3 (p : Poly16) : Nat → BitVec 128 := invStageVec 4 7 true (st2 p)
def st4 (p : Poly16) : Nat → BitVec 128 := invStageVec 8 3 true (st3 p)
def st5 (p : Poly16) : Nat → BitVec 128 := invStageVec 16 1 true (st4 p)
def stOut (p : Poly16) (idx : Nat) : BitVec 128 := simdBarrett8h (st5 p idx)

theorem polyVec128_eq_st0 (p : Poly16) (idx : Nat) (h : idx < 32) :
    PolyVec128 p ⟨idx, h⟩ = st0 p idx := by
  unfold st0; congr 1; ext; exact (Nat.mod_eq_of_lt h).symm

theorem trunc16_ofNat64 (n : Nat) :
    (BitVec.ofNat 64 n).truncate 16 = BitVec.ofNat 16 (n % 65536) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]

private theorem simdAdd8h_comm (a b : BitVec 128) : simdAdd8h a b = simdAdd8h b a := by
  apply ext_lane16; intro i; simp [lane16_simdAdd8h, BitVec.add_comm]

private theorem simdPrecompMont8h_const (d : BitVec 128) (k : Nat) (z kLow : BitVec 16)
    (hk : k < 128 := by decide) (hz : z = montZetaAt k := by decide)
    (hkl : kLow = z * 62209#16 := by decide) :
    simdSub8h
      (simdSshr8h (simdSqdmulh8h d (dup8x16 z)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 kLow)) (dup8x16 3329#16)) 1) =
    simdMontMul8h d (dup8x16 (zetaTableAt k)) := by
  have hzt : zetaTableAt k = z := by rw [zetaTableAt, zetasTimesMontgomeryR_getD hk, hz]
  rw [hzt]; subst hkl
  apply ext_lane16; intro i
  simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h,
    lane16_simdMul8h, lane16_dup8x16, lane16_simdMontMul8h,
    neonMontgomeryMul16, neonMontgomeryReduce16, montgomery_precomp_mul]

/-! ## 2. Precomputed Zeta Montgomery-Multiply Identities (`k = 31 .. 1`) -/

theorem mont_k31 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 63965#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 49373#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 31)) := simdPrecompMont8h_const d 31 63965#16 49373#16
theorem mont_k30 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 65331#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 26675#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 30)) := simdPrecompMont8h_const d 30 65331#16 26675#16
theorem mont_k29 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 411#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 8859#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 29)) := simdPrecompMont8h_const d 29 411#16 8859#16
theorem mont_k28 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 63994#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 18426#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 28)) := simdPrecompMont8h_const d 28 63994#16 18426#16
theorem mont_k27 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 608#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 8800#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 27)) := simdPrecompMont8h_const d 27 608#16 8800#16
theorem mont_k26 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 732#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 55004#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 26)) := simdPrecompMont8h_const d 26 732#16 55004#16
theorem mont_k25 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 1017#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 24313#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 25)) := simdPrecompMont8h_const d 25 1017#16 24313#16
theorem mont_k24 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 64855#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 37463#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 24)) := simdPrecompMont8h_const d 24 64855#16 37463#16
theorem mont_k23 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 65406#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 39294#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 23)) := simdPrecompMont8h_const d 23 65406#16 39294#16
theorem mont_k22 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 63934#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 21438#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 22)) := simdPrecompMont8h_const d 22 63934#16 21438#16
theorem mont_k21 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 1458#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 64434#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 21)) := simdPrecompMont8h_const d 21 1458#16 64434#16
theorem mont_k20 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 64707#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 5571#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 20)) := simdPrecompMont8h_const d 20 64707#16 5571#16
theorem mont_k19 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 383#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 36479#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 19)) := simdPrecompMont8h_const d 19 383#16 36479#16
theorem mont_k18 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 264#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 39176#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 18)) := simdPrecompMont8h_const d 18 264#16 39176#16
theorem mont_k17 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 64211#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 17363#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 17)) := simdPrecompMont8h_const d 17 64211#16 17363#16
theorem mont_k16 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 573#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 59709#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 16)) := simdPrecompMont8h_const d 16 573#16 59709#16
theorem mont_k15 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 1468#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 31164#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 15)) := simdPrecompMont8h_const d 15 1468#16 31164#16
theorem mont_k14 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 64062#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 54334#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 14)) := simdPrecompMont8h_const d 14 64062#16 54334#16
theorem mont_k13 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 64334#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 1358#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 13)) := simdPrecompMont8h_const d 13 64334#16 1358#16
theorem mont_k12 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 962#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 10690#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 12)) := simdPrecompMont8h_const d 12 962#16 10690#16
theorem mont_k11 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 182#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 49846#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 11)) := simdPrecompMont8h_const d 11 182#16 49846#16
theorem mont_k10 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 1577#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 61737#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 10)) := simdPrecompMont8h_const d 10 1577#16 61737#16
theorem mont_k9 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 622#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 27758#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 9)) := simdPrecompMont8h_const d 9 622#16 27758#16
theorem mont_k8 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 65365#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 44629#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 8)) := simdPrecompMont8h_const d 8 65365#16 44629#16
theorem mont_k7 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 202#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 48842#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 7)) := simdPrecompMont8h_const d 7 202#16 48842#16
theorem mont_k6 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 287#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 28191#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 6)) := simdPrecompMont8h_const d 6 287#16 28191#16
theorem mont_k5 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 1422#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 53134#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 5)) := simdPrecompMont8h_const d 5 1422#16 53134#16
theorem mont_k4 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 1493#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 13525#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 4)) := simdPrecompMont8h_const d 4 1493#16 13525#16
theorem mont_k3 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 64019#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 787#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 3)) := simdPrecompMont8h_const d 3 64019#16 787#16
theorem mont_k2 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 65177#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 14745#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 2)) := simdPrecompMont8h_const d 2 65177#16 14745#16
theorem mont_k1 (d : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 64778#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 31498#16)) (dup8x16 3329#16)) 1) = simdMontMul8h d (dup8x16 (zetaTableAt 1)) := simdPrecompMont8h_const d 1 64778#16 31498#16

/-! ## 3. Stage Butterfly Folding Identities (`st1 .. st5, stOut`) -/

theorem fold_stOut (p : Poly16) (idx : Nat) : simdBarrett8h (st5 p idx) = stOut p idx := by rfl

theorem st1_0 (p : Poly16) : simdAdd8h (st0 p 0) (st0 p 1) = st1 p 0 := by rfl
theorem st1_1 (p : Poly16) : simdMontMul8h (simdSub8h (st0 p 1) (st0 p 0)) (dup8x16 (zetaTableAt 31)) = st1 p 1 := by rfl
theorem st1_2 (p : Poly16) : simdAdd8h (st0 p 2) (st0 p 3) = st1 p 2 := by rfl
theorem st1_3 (p : Poly16) : simdMontMul8h (simdSub8h (st0 p 3) (st0 p 2)) (dup8x16 (zetaTableAt 30)) = st1 p 3 := by rfl
theorem st1_4 (p : Poly16) : simdAdd8h (st0 p 4) (st0 p 5) = st1 p 4 := by rfl
theorem st1_5 (p : Poly16) : simdMontMul8h (simdSub8h (st0 p 5) (st0 p 4)) (dup8x16 (zetaTableAt 29)) = st1 p 5 := by rfl
theorem st1_6 (p : Poly16) : simdAdd8h (st0 p 6) (st0 p 7) = st1 p 6 := by rfl
theorem st1_7 (p : Poly16) : simdMontMul8h (simdSub8h (st0 p 7) (st0 p 6)) (dup8x16 (zetaTableAt 28)) = st1 p 7 := by rfl
theorem st1_8 (p : Poly16) : simdAdd8h (st0 p 8) (st0 p 9) = st1 p 8 := by rfl
theorem st1_9 (p : Poly16) : simdMontMul8h (simdSub8h (st0 p 9) (st0 p 8)) (dup8x16 (zetaTableAt 27)) = st1 p 9 := by rfl
theorem st1_10 (p : Poly16) : simdAdd8h (st0 p 10) (st0 p 11) = st1 p 10 := by rfl
theorem st1_11 (p : Poly16) : simdMontMul8h (simdSub8h (st0 p 11) (st0 p 10)) (dup8x16 (zetaTableAt 26)) = st1 p 11 := by rfl
theorem st1_12 (p : Poly16) : simdAdd8h (st0 p 12) (st0 p 13) = st1 p 12 := by rfl
theorem st1_13 (p : Poly16) : simdMontMul8h (simdSub8h (st0 p 13) (st0 p 12)) (dup8x16 (zetaTableAt 25)) = st1 p 13 := by rfl
theorem st1_14 (p : Poly16) : simdAdd8h (st0 p 14) (st0 p 15) = st1 p 14 := by rfl
theorem st1_15 (p : Poly16) : simdMontMul8h (simdSub8h (st0 p 15) (st0 p 14)) (dup8x16 (zetaTableAt 24)) = st1 p 15 := by rfl
theorem st1_16 (p : Poly16) : simdAdd8h (st0 p 16) (st0 p 17) = st1 p 16 := by rfl
theorem st1_17 (p : Poly16) : simdMontMul8h (simdSub8h (st0 p 17) (st0 p 16)) (dup8x16 (zetaTableAt 23)) = st1 p 17 := by rfl
theorem st1_18 (p : Poly16) : simdAdd8h (st0 p 18) (st0 p 19) = st1 p 18 := by rfl
theorem st1_19 (p : Poly16) : simdMontMul8h (simdSub8h (st0 p 19) (st0 p 18)) (dup8x16 (zetaTableAt 22)) = st1 p 19 := by rfl
theorem st1_20 (p : Poly16) : simdAdd8h (st0 p 20) (st0 p 21) = st1 p 20 := by rfl
theorem st1_21 (p : Poly16) : simdMontMul8h (simdSub8h (st0 p 21) (st0 p 20)) (dup8x16 (zetaTableAt 21)) = st1 p 21 := by rfl
theorem st1_22 (p : Poly16) : simdAdd8h (st0 p 22) (st0 p 23) = st1 p 22 := by rfl
theorem st1_23 (p : Poly16) : simdMontMul8h (simdSub8h (st0 p 23) (st0 p 22)) (dup8x16 (zetaTableAt 20)) = st1 p 23 := by rfl
theorem st1_24 (p : Poly16) : simdAdd8h (st0 p 24) (st0 p 25) = st1 p 24 := by rfl
theorem st1_25 (p : Poly16) : simdMontMul8h (simdSub8h (st0 p 25) (st0 p 24)) (dup8x16 (zetaTableAt 19)) = st1 p 25 := by rfl
theorem st1_26 (p : Poly16) : simdAdd8h (st0 p 26) (st0 p 27) = st1 p 26 := by rfl
theorem st1_27 (p : Poly16) : simdMontMul8h (simdSub8h (st0 p 27) (st0 p 26)) (dup8x16 (zetaTableAt 18)) = st1 p 27 := by rfl
theorem st1_28 (p : Poly16) : simdAdd8h (st0 p 28) (st0 p 29) = st1 p 28 := by rfl
theorem st1_29 (p : Poly16) : simdMontMul8h (simdSub8h (st0 p 29) (st0 p 28)) (dup8x16 (zetaTableAt 17)) = st1 p 29 := by rfl
theorem st1_30 (p : Poly16) : simdAdd8h (st0 p 30) (st0 p 31) = st1 p 30 := by rfl
theorem st1_31 (p : Poly16) : simdMontMul8h (simdSub8h (st0 p 31) (st0 p 30)) (dup8x16 (zetaTableAt 16)) = st1 p 31 := by rfl
theorem st2_0_c (p : Poly16) : simdBarrett8h (simdAdd8h (st1 p 2) (st1 p 0)) = st2 p 0 := by rw [simdAdd8h_comm]; rfl
theorem st2_1_c (p : Poly16) : simdBarrett8h (simdAdd8h (st1 p 3) (st1 p 1)) = st2 p 1 := by rw [simdAdd8h_comm]; rfl
theorem st2_2 (p : Poly16) : simdMontMul8h (simdSub8h (st1 p 2) (st1 p 0)) (dup8x16 (zetaTableAt 15)) = st2 p 2 := by rfl
theorem st2_3 (p : Poly16) : simdMontMul8h (simdSub8h (st1 p 3) (st1 p 1)) (dup8x16 (zetaTableAt 15)) = st2 p 3 := by rfl
theorem st2_4_c (p : Poly16) : simdBarrett8h (simdAdd8h (st1 p 6) (st1 p 4)) = st2 p 4 := by rw [simdAdd8h_comm]; rfl
theorem st2_5_c (p : Poly16) : simdBarrett8h (simdAdd8h (st1 p 7) (st1 p 5)) = st2 p 5 := by rw [simdAdd8h_comm]; rfl
theorem st2_6 (p : Poly16) : simdMontMul8h (simdSub8h (st1 p 6) (st1 p 4)) (dup8x16 (zetaTableAt 14)) = st2 p 6 := by rfl
theorem st2_7 (p : Poly16) : simdMontMul8h (simdSub8h (st1 p 7) (st1 p 5)) (dup8x16 (zetaTableAt 14)) = st2 p 7 := by rfl
theorem st2_8_c (p : Poly16) : simdBarrett8h (simdAdd8h (st1 p 10) (st1 p 8)) = st2 p 8 := by rw [simdAdd8h_comm]; rfl
theorem st2_9_c (p : Poly16) : simdBarrett8h (simdAdd8h (st1 p 11) (st1 p 9)) = st2 p 9 := by rw [simdAdd8h_comm]; rfl
theorem st2_10 (p : Poly16) : simdMontMul8h (simdSub8h (st1 p 10) (st1 p 8)) (dup8x16 (zetaTableAt 13)) = st2 p 10 := by rfl
theorem st2_11 (p : Poly16) : simdMontMul8h (simdSub8h (st1 p 11) (st1 p 9)) (dup8x16 (zetaTableAt 13)) = st2 p 11 := by rfl
theorem st2_12_c (p : Poly16) : simdBarrett8h (simdAdd8h (st1 p 14) (st1 p 12)) = st2 p 12 := by rw [simdAdd8h_comm]; rfl
theorem st2_13_c (p : Poly16) : simdBarrett8h (simdAdd8h (st1 p 15) (st1 p 13)) = st2 p 13 := by rw [simdAdd8h_comm]; rfl
theorem st2_14 (p : Poly16) : simdMontMul8h (simdSub8h (st1 p 14) (st1 p 12)) (dup8x16 (zetaTableAt 12)) = st2 p 14 := by rfl
theorem st2_15 (p : Poly16) : simdMontMul8h (simdSub8h (st1 p 15) (st1 p 13)) (dup8x16 (zetaTableAt 12)) = st2 p 15 := by rfl
theorem st2_16_c (p : Poly16) : simdBarrett8h (simdAdd8h (st1 p 18) (st1 p 16)) = st2 p 16 := by rw [simdAdd8h_comm]; rfl
theorem st2_17_c (p : Poly16) : simdBarrett8h (simdAdd8h (st1 p 19) (st1 p 17)) = st2 p 17 := by rw [simdAdd8h_comm]; rfl
theorem st2_18 (p : Poly16) : simdMontMul8h (simdSub8h (st1 p 18) (st1 p 16)) (dup8x16 (zetaTableAt 11)) = st2 p 18 := by rfl
theorem st2_19 (p : Poly16) : simdMontMul8h (simdSub8h (st1 p 19) (st1 p 17)) (dup8x16 (zetaTableAt 11)) = st2 p 19 := by rfl
theorem st2_20_c (p : Poly16) : simdBarrett8h (simdAdd8h (st1 p 22) (st1 p 20)) = st2 p 20 := by rw [simdAdd8h_comm]; rfl
theorem st2_21_c (p : Poly16) : simdBarrett8h (simdAdd8h (st1 p 23) (st1 p 21)) = st2 p 21 := by rw [simdAdd8h_comm]; rfl
theorem st2_22 (p : Poly16) : simdMontMul8h (simdSub8h (st1 p 22) (st1 p 20)) (dup8x16 (zetaTableAt 10)) = st2 p 22 := by rfl
theorem st2_23 (p : Poly16) : simdMontMul8h (simdSub8h (st1 p 23) (st1 p 21)) (dup8x16 (zetaTableAt 10)) = st2 p 23 := by rfl
theorem st2_24_c (p : Poly16) : simdBarrett8h (simdAdd8h (st1 p 26) (st1 p 24)) = st2 p 24 := by rw [simdAdd8h_comm]; rfl
theorem st2_25_c (p : Poly16) : simdBarrett8h (simdAdd8h (st1 p 27) (st1 p 25)) = st2 p 25 := by rw [simdAdd8h_comm]; rfl
theorem st2_26 (p : Poly16) : simdMontMul8h (simdSub8h (st1 p 26) (st1 p 24)) (dup8x16 (zetaTableAt 9)) = st2 p 26 := by rfl
theorem st2_27 (p : Poly16) : simdMontMul8h (simdSub8h (st1 p 27) (st1 p 25)) (dup8x16 (zetaTableAt 9)) = st2 p 27 := by rfl
theorem st2_28_c (p : Poly16) : simdBarrett8h (simdAdd8h (st1 p 30) (st1 p 28)) = st2 p 28 := by rw [simdAdd8h_comm]; rfl
theorem st2_29_c (p : Poly16) : simdBarrett8h (simdAdd8h (st1 p 31) (st1 p 29)) = st2 p 29 := by rw [simdAdd8h_comm]; rfl
theorem st2_30 (p : Poly16) : simdMontMul8h (simdSub8h (st1 p 30) (st1 p 28)) (dup8x16 (zetaTableAt 8)) = st2 p 30 := by rfl
theorem st2_31 (p : Poly16) : simdMontMul8h (simdSub8h (st1 p 31) (st1 p 29)) (dup8x16 (zetaTableAt 8)) = st2 p 31 := by rfl
theorem st3_0_c (p : Poly16) : simdBarrett8h (simdAdd8h (st2 p 4) (st2 p 0)) = st3 p 0 := by rw [simdAdd8h_comm]; rfl
theorem st3_1_c (p : Poly16) : simdBarrett8h (simdAdd8h (st2 p 5) (st2 p 1)) = st3 p 1 := by rw [simdAdd8h_comm]; rfl
theorem st3_2_c (p : Poly16) : simdBarrett8h (simdAdd8h (st2 p 6) (st2 p 2)) = st3 p 2 := by rw [simdAdd8h_comm]; rfl
theorem st3_3_c (p : Poly16) : simdBarrett8h (simdAdd8h (st2 p 7) (st2 p 3)) = st3 p 3 := by rw [simdAdd8h_comm]; rfl
theorem st3_4 (p : Poly16) : simdMontMul8h (simdSub8h (st2 p 4) (st2 p 0)) (dup8x16 (zetaTableAt 7)) = st3 p 4 := by rfl
theorem st3_5 (p : Poly16) : simdMontMul8h (simdSub8h (st2 p 5) (st2 p 1)) (dup8x16 (zetaTableAt 7)) = st3 p 5 := by rfl
theorem st3_6 (p : Poly16) : simdMontMul8h (simdSub8h (st2 p 6) (st2 p 2)) (dup8x16 (zetaTableAt 7)) = st3 p 6 := by rfl
theorem st3_7 (p : Poly16) : simdMontMul8h (simdSub8h (st2 p 7) (st2 p 3)) (dup8x16 (zetaTableAt 7)) = st3 p 7 := by rfl
theorem st3_8_c (p : Poly16) : simdBarrett8h (simdAdd8h (st2 p 12) (st2 p 8)) = st3 p 8 := by rw [simdAdd8h_comm]; rfl
theorem st3_9_c (p : Poly16) : simdBarrett8h (simdAdd8h (st2 p 13) (st2 p 9)) = st3 p 9 := by rw [simdAdd8h_comm]; rfl
theorem st3_10_c (p : Poly16) : simdBarrett8h (simdAdd8h (st2 p 14) (st2 p 10)) = st3 p 10 := by rw [simdAdd8h_comm]; rfl
theorem st3_11_c (p : Poly16) : simdBarrett8h (simdAdd8h (st2 p 15) (st2 p 11)) = st3 p 11 := by rw [simdAdd8h_comm]; rfl
theorem st3_12 (p : Poly16) : simdMontMul8h (simdSub8h (st2 p 12) (st2 p 8)) (dup8x16 (zetaTableAt 6)) = st3 p 12 := by rfl
theorem st3_13 (p : Poly16) : simdMontMul8h (simdSub8h (st2 p 13) (st2 p 9)) (dup8x16 (zetaTableAt 6)) = st3 p 13 := by rfl
theorem st3_14 (p : Poly16) : simdMontMul8h (simdSub8h (st2 p 14) (st2 p 10)) (dup8x16 (zetaTableAt 6)) = st3 p 14 := by rfl
theorem st3_15 (p : Poly16) : simdMontMul8h (simdSub8h (st2 p 15) (st2 p 11)) (dup8x16 (zetaTableAt 6)) = st3 p 15 := by rfl
theorem st3_16_c (p : Poly16) : simdBarrett8h (simdAdd8h (st2 p 20) (st2 p 16)) = st3 p 16 := by rw [simdAdd8h_comm]; rfl
theorem st3_17_c (p : Poly16) : simdBarrett8h (simdAdd8h (st2 p 21) (st2 p 17)) = st3 p 17 := by rw [simdAdd8h_comm]; rfl
theorem st3_18_c (p : Poly16) : simdBarrett8h (simdAdd8h (st2 p 22) (st2 p 18)) = st3 p 18 := by rw [simdAdd8h_comm]; rfl
theorem st3_19_c (p : Poly16) : simdBarrett8h (simdAdd8h (st2 p 23) (st2 p 19)) = st3 p 19 := by rw [simdAdd8h_comm]; rfl
theorem st3_20 (p : Poly16) : simdMontMul8h (simdSub8h (st2 p 20) (st2 p 16)) (dup8x16 (zetaTableAt 5)) = st3 p 20 := by rfl
theorem st3_21 (p : Poly16) : simdMontMul8h (simdSub8h (st2 p 21) (st2 p 17)) (dup8x16 (zetaTableAt 5)) = st3 p 21 := by rfl
theorem st3_22 (p : Poly16) : simdMontMul8h (simdSub8h (st2 p 22) (st2 p 18)) (dup8x16 (zetaTableAt 5)) = st3 p 22 := by rfl
theorem st3_23 (p : Poly16) : simdMontMul8h (simdSub8h (st2 p 23) (st2 p 19)) (dup8x16 (zetaTableAt 5)) = st3 p 23 := by rfl
theorem st3_24_c (p : Poly16) : simdBarrett8h (simdAdd8h (st2 p 28) (st2 p 24)) = st3 p 24 := by rw [simdAdd8h_comm]; rfl
theorem st3_25_c (p : Poly16) : simdBarrett8h (simdAdd8h (st2 p 29) (st2 p 25)) = st3 p 25 := by rw [simdAdd8h_comm]; rfl
theorem st3_26_c (p : Poly16) : simdBarrett8h (simdAdd8h (st2 p 30) (st2 p 26)) = st3 p 26 := by rw [simdAdd8h_comm]; rfl
theorem st3_27_c (p : Poly16) : simdBarrett8h (simdAdd8h (st2 p 31) (st2 p 27)) = st3 p 27 := by rw [simdAdd8h_comm]; rfl
theorem st3_28 (p : Poly16) : simdMontMul8h (simdSub8h (st2 p 28) (st2 p 24)) (dup8x16 (zetaTableAt 4)) = st3 p 28 := by rfl
theorem st3_29 (p : Poly16) : simdMontMul8h (simdSub8h (st2 p 29) (st2 p 25)) (dup8x16 (zetaTableAt 4)) = st3 p 29 := by rfl
theorem st3_30 (p : Poly16) : simdMontMul8h (simdSub8h (st2 p 30) (st2 p 26)) (dup8x16 (zetaTableAt 4)) = st3 p 30 := by rfl
theorem st3_31 (p : Poly16) : simdMontMul8h (simdSub8h (st2 p 31) (st2 p 27)) (dup8x16 (zetaTableAt 4)) = st3 p 31 := by rfl
theorem st4_0_c (p : Poly16) : simdBarrett8h (simdAdd8h (st3 p 8) (st3 p 0)) = st4 p 0 := by rw [simdAdd8h_comm]; rfl
theorem st4_1_c (p : Poly16) : simdBarrett8h (simdAdd8h (st3 p 9) (st3 p 1)) = st4 p 1 := by rw [simdAdd8h_comm]; rfl
theorem st4_2_c (p : Poly16) : simdBarrett8h (simdAdd8h (st3 p 10) (st3 p 2)) = st4 p 2 := by rw [simdAdd8h_comm]; rfl
theorem st4_3_c (p : Poly16) : simdBarrett8h (simdAdd8h (st3 p 11) (st3 p 3)) = st4 p 3 := by rw [simdAdd8h_comm]; rfl
theorem st4_4_c (p : Poly16) : simdBarrett8h (simdAdd8h (st3 p 12) (st3 p 4)) = st4 p 4 := by rw [simdAdd8h_comm]; rfl
theorem st4_5_c (p : Poly16) : simdBarrett8h (simdAdd8h (st3 p 13) (st3 p 5)) = st4 p 5 := by rw [simdAdd8h_comm]; rfl
theorem st4_6_c (p : Poly16) : simdBarrett8h (simdAdd8h (st3 p 14) (st3 p 6)) = st4 p 6 := by rw [simdAdd8h_comm]; rfl
theorem st4_7_c (p : Poly16) : simdBarrett8h (simdAdd8h (st3 p 15) (st3 p 7)) = st4 p 7 := by rw [simdAdd8h_comm]; rfl
theorem st4_8 (p : Poly16) : simdMontMul8h (simdSub8h (st3 p 8) (st3 p 0)) (dup8x16 (zetaTableAt 3)) = st4 p 8 := by rfl
theorem st4_9 (p : Poly16) : simdMontMul8h (simdSub8h (st3 p 9) (st3 p 1)) (dup8x16 (zetaTableAt 3)) = st4 p 9 := by rfl
theorem st4_10 (p : Poly16) : simdMontMul8h (simdSub8h (st3 p 10) (st3 p 2)) (dup8x16 (zetaTableAt 3)) = st4 p 10 := by rfl
theorem st4_11 (p : Poly16) : simdMontMul8h (simdSub8h (st3 p 11) (st3 p 3)) (dup8x16 (zetaTableAt 3)) = st4 p 11 := by rfl
theorem st4_12 (p : Poly16) : simdMontMul8h (simdSub8h (st3 p 12) (st3 p 4)) (dup8x16 (zetaTableAt 3)) = st4 p 12 := by rfl
theorem st4_13 (p : Poly16) : simdMontMul8h (simdSub8h (st3 p 13) (st3 p 5)) (dup8x16 (zetaTableAt 3)) = st4 p 13 := by rfl
theorem st4_14 (p : Poly16) : simdMontMul8h (simdSub8h (st3 p 14) (st3 p 6)) (dup8x16 (zetaTableAt 3)) = st4 p 14 := by rfl
theorem st4_15 (p : Poly16) : simdMontMul8h (simdSub8h (st3 p 15) (st3 p 7)) (dup8x16 (zetaTableAt 3)) = st4 p 15 := by rfl
theorem st4_16_c (p : Poly16) : simdBarrett8h (simdAdd8h (st3 p 24) (st3 p 16)) = st4 p 16 := by rw [simdAdd8h_comm]; rfl
theorem st4_17_c (p : Poly16) : simdBarrett8h (simdAdd8h (st3 p 25) (st3 p 17)) = st4 p 17 := by rw [simdAdd8h_comm]; rfl
theorem st4_18_c (p : Poly16) : simdBarrett8h (simdAdd8h (st3 p 26) (st3 p 18)) = st4 p 18 := by rw [simdAdd8h_comm]; rfl
theorem st4_19_c (p : Poly16) : simdBarrett8h (simdAdd8h (st3 p 27) (st3 p 19)) = st4 p 19 := by rw [simdAdd8h_comm]; rfl
theorem st4_20_c (p : Poly16) : simdBarrett8h (simdAdd8h (st3 p 28) (st3 p 20)) = st4 p 20 := by rw [simdAdd8h_comm]; rfl
theorem st4_21_c (p : Poly16) : simdBarrett8h (simdAdd8h (st3 p 29) (st3 p 21)) = st4 p 21 := by rw [simdAdd8h_comm]; rfl
theorem st4_22_c (p : Poly16) : simdBarrett8h (simdAdd8h (st3 p 30) (st3 p 22)) = st4 p 22 := by rw [simdAdd8h_comm]; rfl
theorem st4_23_c (p : Poly16) : simdBarrett8h (simdAdd8h (st3 p 31) (st3 p 23)) = st4 p 23 := by rw [simdAdd8h_comm]; rfl
theorem st4_24 (p : Poly16) : simdMontMul8h (simdSub8h (st3 p 24) (st3 p 16)) (dup8x16 (zetaTableAt 2)) = st4 p 24 := by rfl
theorem st4_25 (p : Poly16) : simdMontMul8h (simdSub8h (st3 p 25) (st3 p 17)) (dup8x16 (zetaTableAt 2)) = st4 p 25 := by rfl
theorem st4_26 (p : Poly16) : simdMontMul8h (simdSub8h (st3 p 26) (st3 p 18)) (dup8x16 (zetaTableAt 2)) = st4 p 26 := by rfl
theorem st4_27 (p : Poly16) : simdMontMul8h (simdSub8h (st3 p 27) (st3 p 19)) (dup8x16 (zetaTableAt 2)) = st4 p 27 := by rfl
theorem st4_28 (p : Poly16) : simdMontMul8h (simdSub8h (st3 p 28) (st3 p 20)) (dup8x16 (zetaTableAt 2)) = st4 p 28 := by rfl
theorem st4_29 (p : Poly16) : simdMontMul8h (simdSub8h (st3 p 29) (st3 p 21)) (dup8x16 (zetaTableAt 2)) = st4 p 29 := by rfl
theorem st4_30 (p : Poly16) : simdMontMul8h (simdSub8h (st3 p 30) (st3 p 22)) (dup8x16 (zetaTableAt 2)) = st4 p 30 := by rfl
theorem st4_31 (p : Poly16) : simdMontMul8h (simdSub8h (st3 p 31) (st3 p 23)) (dup8x16 (zetaTableAt 2)) = st4 p 31 := by rfl
theorem st5_0_c (p : Poly16) : simdBarrett8h (simdAdd8h (st4 p 16) (st4 p 0)) = st5 p 0 := by rw [simdAdd8h_comm]; rfl
theorem st5_1_c (p : Poly16) : simdBarrett8h (simdAdd8h (st4 p 17) (st4 p 1)) = st5 p 1 := by rw [simdAdd8h_comm]; rfl
theorem st5_2_c (p : Poly16) : simdBarrett8h (simdAdd8h (st4 p 18) (st4 p 2)) = st5 p 2 := by rw [simdAdd8h_comm]; rfl
theorem st5_3_c (p : Poly16) : simdBarrett8h (simdAdd8h (st4 p 19) (st4 p 3)) = st5 p 3 := by rw [simdAdd8h_comm]; rfl
theorem st5_4_c (p : Poly16) : simdBarrett8h (simdAdd8h (st4 p 20) (st4 p 4)) = st5 p 4 := by rw [simdAdd8h_comm]; rfl
theorem st5_5_c (p : Poly16) : simdBarrett8h (simdAdd8h (st4 p 21) (st4 p 5)) = st5 p 5 := by rw [simdAdd8h_comm]; rfl
theorem st5_6_c (p : Poly16) : simdBarrett8h (simdAdd8h (st4 p 22) (st4 p 6)) = st5 p 6 := by rw [simdAdd8h_comm]; rfl
theorem st5_7_c (p : Poly16) : simdBarrett8h (simdAdd8h (st4 p 23) (st4 p 7)) = st5 p 7 := by rw [simdAdd8h_comm]; rfl
theorem st5_8_c (p : Poly16) : simdBarrett8h (simdAdd8h (st4 p 24) (st4 p 8)) = st5 p 8 := by rw [simdAdd8h_comm]; rfl
theorem st5_9_c (p : Poly16) : simdBarrett8h (simdAdd8h (st4 p 25) (st4 p 9)) = st5 p 9 := by rw [simdAdd8h_comm]; rfl
theorem st5_10_c (p : Poly16) : simdBarrett8h (simdAdd8h (st4 p 26) (st4 p 10)) = st5 p 10 := by rw [simdAdd8h_comm]; rfl
theorem st5_11_c (p : Poly16) : simdBarrett8h (simdAdd8h (st4 p 27) (st4 p 11)) = st5 p 11 := by rw [simdAdd8h_comm]; rfl
theorem st5_12_c (p : Poly16) : simdBarrett8h (simdAdd8h (st4 p 28) (st4 p 12)) = st5 p 12 := by rw [simdAdd8h_comm]; rfl
theorem st5_13_c (p : Poly16) : simdBarrett8h (simdAdd8h (st4 p 29) (st4 p 13)) = st5 p 13 := by rw [simdAdd8h_comm]; rfl
theorem st5_14_c (p : Poly16) : simdBarrett8h (simdAdd8h (st4 p 30) (st4 p 14)) = st5 p 14 := by rw [simdAdd8h_comm]; rfl
theorem st5_15_c (p : Poly16) : simdBarrett8h (simdAdd8h (st4 p 31) (st4 p 15)) = st5 p 15 := by rw [simdAdd8h_comm]; rfl
theorem st5_16 (p : Poly16) : simdMontMul8h (simdSub8h (st4 p 16) (st4 p 0)) (dup8x16 (zetaTableAt 1)) = st5 p 16 := by rfl
theorem st5_17 (p : Poly16) : simdMontMul8h (simdSub8h (st4 p 17) (st4 p 1)) (dup8x16 (zetaTableAt 1)) = st5 p 17 := by rfl
theorem st5_18 (p : Poly16) : simdMontMul8h (simdSub8h (st4 p 18) (st4 p 2)) (dup8x16 (zetaTableAt 1)) = st5 p 18 := by rfl
theorem st5_19 (p : Poly16) : simdMontMul8h (simdSub8h (st4 p 19) (st4 p 3)) (dup8x16 (zetaTableAt 1)) = st5 p 19 := by rfl
theorem st5_20 (p : Poly16) : simdMontMul8h (simdSub8h (st4 p 20) (st4 p 4)) (dup8x16 (zetaTableAt 1)) = st5 p 20 := by rfl
theorem st5_21 (p : Poly16) : simdMontMul8h (simdSub8h (st4 p 21) (st4 p 5)) (dup8x16 (zetaTableAt 1)) = st5 p 21 := by rfl
theorem st5_22 (p : Poly16) : simdMontMul8h (simdSub8h (st4 p 22) (st4 p 6)) (dup8x16 (zetaTableAt 1)) = st5 p 22 := by rfl
theorem st5_23 (p : Poly16) : simdMontMul8h (simdSub8h (st4 p 23) (st4 p 7)) (dup8x16 (zetaTableAt 1)) = st5 p 23 := by rfl
theorem st5_24 (p : Poly16) : simdMontMul8h (simdSub8h (st4 p 24) (st4 p 8)) (dup8x16 (zetaTableAt 1)) = st5 p 24 := by rfl
theorem st5_25 (p : Poly16) : simdMontMul8h (simdSub8h (st4 p 25) (st4 p 9)) (dup8x16 (zetaTableAt 1)) = st5 p 25 := by rfl
theorem st5_26 (p : Poly16) : simdMontMul8h (simdSub8h (st4 p 26) (st4 p 10)) (dup8x16 (zetaTableAt 1)) = st5 p 26 := by rfl
theorem st5_27 (p : Poly16) : simdMontMul8h (simdSub8h (st4 p 27) (st4 p 11)) (dup8x16 (zetaTableAt 1)) = st5 p 27 := by rfl
theorem st5_28 (p : Poly16) : simdMontMul8h (simdSub8h (st4 p 28) (st4 p 12)) (dup8x16 (zetaTableAt 1)) = st5 p 28 := by rfl
theorem st5_29 (p : Poly16) : simdMontMul8h (simdSub8h (st4 p 29) (st4 p 13)) (dup8x16 (zetaTableAt 1)) = st5 p 29 := by rfl
theorem st5_30 (p : Poly16) : simdMontMul8h (simdSub8h (st4 p 30) (st4 p 14)) (dup8x16 (zetaTableAt 1)) = st5 p 30 := by rfl
theorem st5_31 (p : Poly16) : simdMontMul8h (simdSub8h (st4 p 31) (st4 p 15)) (dup8x16 (zetaTableAt 1)) = st5 p 31 := by rfl

/-! ## 4. Stage-by-Stage Bridge to `neonInvNttMontgomery16` -/

private theorem neonInvNttStage16_eq_butterfly_local (len kInit : Nat) (barrettFirst : Bool) (p : Poly16) :
    neonInvNttStage16 len kInit barrettFirst p =
      (butterflyStage len
        (fun blk a b =>
          let sum := a + b
          let a' := if barrettFirst then neonBarrettReduce16 sum else sum
          let b' := neonMontgomeryMul16 (b - a) (zetasTimesMontgomeryR.getD (kInit - blk) 0#16)
          (a', b'))
        0#16 p,
       kInit - 256 / (2 * len)) := by
  unfold neonInvNttStage16 butterflyStage
  exact foldl_range_stepK (256 / (2 * len))
    (fun cur k blk =>
      let start := blk * 2 * len
      (List.range len).foldl
        (fun arr off =>
          let j := start + off
          let a := arr.getD j 0#16
          let b := arr.getD (j + len) 0#16
          let sum := a + b
          let a' := if barrettFirst then neonBarrettReduce16 sum else sum
          let b' := neonMontgomeryMul16 (b - a) (zetasTimesMontgomeryR.getD k 0#16)
          (arr.set! j a').set! (j + len) b')
        cur)
    (· - 1) (kInit - ·) kInit (Nat.sub_zero kInit) (fun b => Nat.sub_sub kInit b 1) p

private theorem neonInvNttStage16_size_local (len kInit : Nat) (barrettFirst : Bool) {p : Poly16}
    (hp : p.size = 256) (hlen : 0 < len) (hdiv : 2 * len ∣ 256) :
    (neonInvNttStage16 len kInit barrettFirst p).1.size = 256 := by
  rw [neonInvNttStage16_eq_butterfly_local]
  dsimp only
  exact butterflyStage_size _ 0#16 hp hlen hdiv

private theorem invStageVec_eq_polyVec128 {step kInit : Nat} {barrettFirst : Bool}
    {prev : Nat → BitVec 128} {p : Poly16}
    (hp : p.size = 256)
    (hstep : step = 1 ∨ step = 2 ∨ step = 4 ∨ step = 8 ∨ step = 16)
    (hk_hi : kInit < 128)
    (hprev : ∀ idx (h : idx < 32), prev idx = PolyVec128 p ⟨idx, h⟩) :
    ∀ idx (h : idx < 32), invStageVec step kInit barrettFirst prev idx =
      PolyVec128 (neonInvNttStage16 (8 * step) kInit barrettFirst p).1 ⟨idx, h⟩ := by
  intro idx hidx
  rcases hstep with rfl | rfl | rfl | rfl | rfl
  · unfold invStageVec
    have himod : idx % 32 = idx := Nat.mod_eq_of_lt hidx
    dsimp only
    rw [himod]
    apply ext_lane16; intro lane
    have hlane := lane.isLt
    rw [lane16_polyVec128, neonInvNttStage16_eq_butterfly_local]
    dsimp only
    rw [butterflyStage_getD _ 0#16 hp (by decide) (by decide) (by omega)]
    dsimp only
    have hblk : (8 * idx + lane.val) / (2 * (8 * 1)) = idx / (2 * 1) := by omega
    rw [hblk]
    by_cases hhalf : idx % (2 * 1) < 1
    · have hchalf : (8 * idx + lane.val) % (2 * (8 * 1)) < 8 * 1 := by omega
      have hpart_lt : idx + 1 < 32 := by omega
      have hpart_mod : (idx + 1) % 32 = idx + 1 := Nat.mod_eq_of_lt hpart_lt
      simp only [hhalf, hchalf, ↓reduceIte, hpart_mod, hprev idx hidx, hprev (idx + 1) hpart_lt]
      rw [(lane16_invNttLayer8hVecPair (by omega) barrettFirst _ _ lane).1]
      simp only [lane16_polyVec128]
      exact congrArg (fun x => if barrettFirst = true then neonBarrettReduce16 x else x)
        (congrArg _ (congrArg (p.getD · 0#16) (by omega)))
    · have hchalf : ¬ ((8 * idx + lane.val) % (2 * (8 * 1)) < 8 * 1) := by omega
      have hpart_lt : idx - 1 < 32 := by omega
      have hpart_mod : (idx - 1) % 32 = idx - 1 := Nat.mod_eq_of_lt hpart_lt
      simp only [hhalf, hchalf, ↓reduceIte, hpart_mod, hprev idx hidx, hprev (idx - 1) hpart_lt]
      rw [(lane16_invNttLayer8hVecPair (by omega) barrettFirst _ _ lane).2]
      simp only [lane16_polyVec128]
      exact congrArg (neonMontgomeryMul16 · _)
        (congrArg (p.getD (8 * idx + lane.val) 0#16 - ·) (congrArg (p.getD · 0#16) (by omega)))
  · unfold invStageVec
    have himod : idx % 32 = idx := Nat.mod_eq_of_lt hidx
    dsimp only
    rw [himod]
    apply ext_lane16; intro lane
    have hlane := lane.isLt
    rw [lane16_polyVec128, neonInvNttStage16_eq_butterfly_local]
    dsimp only
    rw [butterflyStage_getD _ 0#16 hp (by decide) (by decide) (by omega)]
    dsimp only
    have hblk : (8 * idx + lane.val) / (2 * (8 * 2)) = idx / (2 * 2) := by omega
    rw [hblk]
    by_cases hhalf : idx % (2 * 2) < 2
    · have hchalf : (8 * idx + lane.val) % (2 * (8 * 2)) < 8 * 2 := by omega
      have hpart_lt : idx + 2 < 32 := by omega
      have hpart_mod : (idx + 2) % 32 = idx + 2 := Nat.mod_eq_of_lt hpart_lt
      simp only [hhalf, hchalf, ↓reduceIte, hpart_mod, hprev idx hidx, hprev (idx + 2) hpart_lt]
      rw [(lane16_invNttLayer8hVecPair (by omega) barrettFirst _ _ lane).1]
      simp only [lane16_polyVec128]
      exact congrArg (fun x => if barrettFirst = true then neonBarrettReduce16 x else x)
        (congrArg _ (congrArg (p.getD · 0#16) (by omega)))
    · have hchalf : ¬ ((8 * idx + lane.val) % (2 * (8 * 2)) < 8 * 2) := by omega
      have hpart_lt : idx - 2 < 32 := by omega
      have hpart_mod : (idx - 2) % 32 = idx - 2 := Nat.mod_eq_of_lt hpart_lt
      simp only [hhalf, hchalf, ↓reduceIte, hpart_mod, hprev idx hidx, hprev (idx - 2) hpart_lt]
      rw [(lane16_invNttLayer8hVecPair (by omega) barrettFirst _ _ lane).2]
      simp only [lane16_polyVec128]
      exact congrArg (neonMontgomeryMul16 · _)
        (congrArg (p.getD (8 * idx + lane.val) 0#16 - ·) (congrArg (p.getD · 0#16) (by omega)))
  · unfold invStageVec
    have himod : idx % 32 = idx := Nat.mod_eq_of_lt hidx
    dsimp only
    rw [himod]
    apply ext_lane16; intro lane
    have hlane := lane.isLt
    rw [lane16_polyVec128, neonInvNttStage16_eq_butterfly_local]
    dsimp only
    rw [butterflyStage_getD _ 0#16 hp (by decide) (by decide) (by omega)]
    dsimp only
    have hblk : (8 * idx + lane.val) / (2 * (8 * 4)) = idx / (2 * 4) := by omega
    rw [hblk]
    by_cases hhalf : idx % (2 * 4) < 4
    · have hchalf : (8 * idx + lane.val) % (2 * (8 * 4)) < 8 * 4 := by omega
      have hpart_lt : idx + 4 < 32 := by omega
      have hpart_mod : (idx + 4) % 32 = idx + 4 := Nat.mod_eq_of_lt hpart_lt
      simp only [hhalf, hchalf, ↓reduceIte, hpart_mod, hprev idx hidx, hprev (idx + 4) hpart_lt]
      rw [(lane16_invNttLayer8hVecPair (by omega) barrettFirst _ _ lane).1]
      simp only [lane16_polyVec128]
      exact congrArg (fun x => if barrettFirst = true then neonBarrettReduce16 x else x)
        (congrArg _ (congrArg (p.getD · 0#16) (by omega)))
    · have hchalf : ¬ ((8 * idx + lane.val) % (2 * (8 * 4)) < 8 * 4) := by omega
      have hpart_lt : idx - 4 < 32 := by omega
      have hpart_mod : (idx - 4) % 32 = idx - 4 := Nat.mod_eq_of_lt hpart_lt
      simp only [hhalf, hchalf, ↓reduceIte, hpart_mod, hprev idx hidx, hprev (idx - 4) hpart_lt]
      rw [(lane16_invNttLayer8hVecPair (by omega) barrettFirst _ _ lane).2]
      simp only [lane16_polyVec128]
      exact congrArg (neonMontgomeryMul16 · _)
        (congrArg (p.getD (8 * idx + lane.val) 0#16 - ·) (congrArg (p.getD · 0#16) (by omega)))
  · unfold invStageVec
    have himod : idx % 32 = idx := Nat.mod_eq_of_lt hidx
    dsimp only
    rw [himod]
    apply ext_lane16; intro lane
    have hlane := lane.isLt
    rw [lane16_polyVec128, neonInvNttStage16_eq_butterfly_local]
    dsimp only
    rw [butterflyStage_getD _ 0#16 hp (by decide) (by decide) (by omega)]
    dsimp only
    have hblk : (8 * idx + lane.val) / (2 * (8 * 8)) = idx / (2 * 8) := by omega
    rw [hblk]
    by_cases hhalf : idx % (2 * 8) < 8
    · have hchalf : (8 * idx + lane.val) % (2 * (8 * 8)) < 8 * 8 := by omega
      have hpart_lt : idx + 8 < 32 := by omega
      have hpart_mod : (idx + 8) % 32 = idx + 8 := Nat.mod_eq_of_lt hpart_lt
      simp only [hhalf, hchalf, ↓reduceIte, hpart_mod, hprev idx hidx, hprev (idx + 8) hpart_lt]
      rw [(lane16_invNttLayer8hVecPair (by omega) barrettFirst _ _ lane).1]
      simp only [lane16_polyVec128]
      exact congrArg (fun x => if barrettFirst = true then neonBarrettReduce16 x else x)
        (congrArg _ (congrArg (p.getD · 0#16) (by omega)))
    · have hchalf : ¬ ((8 * idx + lane.val) % (2 * (8 * 8)) < 8 * 8) := by omega
      have hpart_lt : idx - 8 < 32 := by omega
      have hpart_mod : (idx - 8) % 32 = idx - 8 := Nat.mod_eq_of_lt hpart_lt
      simp only [hhalf, hchalf, ↓reduceIte, hpart_mod, hprev idx hidx, hprev (idx - 8) hpart_lt]
      rw [(lane16_invNttLayer8hVecPair (by omega) barrettFirst _ _ lane).2]
      simp only [lane16_polyVec128]
      exact congrArg (neonMontgomeryMul16 · _)
        (congrArg (p.getD (8 * idx + lane.val) 0#16 - ·) (congrArg (p.getD · 0#16) (by omega)))
  · unfold invStageVec
    have himod : idx % 32 = idx := Nat.mod_eq_of_lt hidx
    dsimp only
    rw [himod]
    apply ext_lane16; intro lane
    have hlane := lane.isLt
    rw [lane16_polyVec128, neonInvNttStage16_eq_butterfly_local]
    dsimp only
    rw [butterflyStage_getD _ 0#16 hp (by decide) (by decide) (by omega)]
    dsimp only
    have hblk : (8 * idx + lane.val) / (2 * (8 * 16)) = idx / (2 * 16) := by omega
    rw [hblk]
    by_cases hhalf : idx % (2 * 16) < 16
    · have hchalf : (8 * idx + lane.val) % (2 * (8 * 16)) < 8 * 16 := by omega
      have hpart_lt : idx + 16 < 32 := by omega
      have hpart_mod : (idx + 16) % 32 = idx + 16 := Nat.mod_eq_of_lt hpart_lt
      simp only [hhalf, hchalf, ↓reduceIte, hpart_mod, hprev idx hidx, hprev (idx + 16) hpart_lt]
      rw [(lane16_invNttLayer8hVecPair (by omega) barrettFirst _ _ lane).1]
      simp only [lane16_polyVec128]
      exact congrArg (fun x => if barrettFirst = true then neonBarrettReduce16 x else x)
        (congrArg _ (congrArg (p.getD · 0#16) (by omega)))
    · have hchalf : ¬ ((8 * idx + lane.val) % (2 * (8 * 16)) < 8 * 16) := by omega
      have hpart_lt : idx - 16 < 32 := by omega
      have hpart_mod : (idx - 16) % 32 = idx - 16 := Nat.mod_eq_of_lt hpart_lt
      simp only [hhalf, hchalf, ↓reduceIte, hpart_mod, hprev idx hidx, hprev (idx - 16) hpart_lt]
      rw [(lane16_invNttLayer8hVecPair (by omega) barrettFirst _ _ lane).2]
      simp only [lane16_polyVec128]
      exact congrArg (neonMontgomeryMul16 · _)
        (congrArg (p.getD (8 * idx + lane.val) 0#16 - ·) (congrArg (p.getD · 0#16) (by omega)))

theorem stOut_eq_inv_polyVec128 {dot : Poly16} (hdot : dot.size = 256) (idx : Nat) (hidx : idx < 32) :
    let s1 := (neonInvNttStage16 2 127 true dot).1
    let s2 := (neonInvNttStage16 4 63 false s1).1
    stOut s2 idx = PolyVec128 (neonInvNttMontgomery16 dot) ⟨idx, hidx⟩ := by
  dsimp only
  unfold neonInvNttMontgomery16
  have hk1 : (neonInvNttStage16 2 127 true dot).2 = 63 := by
    rw [neonInvNttStage16_eq_butterfly_local]
  have hp1_sz : (neonInvNttStage16 2 127 true dot).1.size = 256 :=
    neonInvNttStage16_size_local 2 127 true hdot (by decide) (by decide)
  rcases hs1_eq : neonInvNttStage16 2 127 true dot with ⟨p1, k1⟩
  rw [hs1_eq] at hk1 hp1_sz; dsimp only at hk1 hp1_sz ⊢; subst hk1
  have hk2 : (neonInvNttStage16 4 63 false p1).2 = 31 := by
    rw [neonInvNttStage16_eq_butterfly_local]
  have hp2_sz : (neonInvNttStage16 4 63 false p1).1.size = 256 :=
    neonInvNttStage16_size_local 4 63 false hp1_sz (by decide) (by decide)
  rcases hs2_eq : neonInvNttStage16 4 63 false p1 with ⟨p2, k2⟩
  rw [hs2_eq] at hk2 hp2_sz; dsimp only at hk2 hp2_sz ⊢; subst hk2
  have hst0 : ∀ i (hi : i < 32), st0 p2 i = PolyVec128 p2 ⟨i, hi⟩ :=
    fun i hi => (polyVec128_eq_st0 p2 i hi).symm
  have hst1 := invStageVec_eq_polyVec128 (kInit := 31) (barrettFirst := false) hp2_sz (Or.inl rfl) (by decide) hst0
  have hk3 : (neonInvNttStage16 8 31 false p2).2 = 15 := by rw [neonInvNttStage16_eq_butterfly_local]
  have hp3_sz : (neonInvNttStage16 8 31 false p2).1.size = 256 :=
    neonInvNttStage16_size_local 8 31 false hp2_sz (by decide) (by decide)
  rcases hs3_eq : neonInvNttStage16 8 31 false p2 with ⟨p3, k3⟩
  rw [hs3_eq] at hk3 hp3_sz; dsimp only at hk3 hp3_sz ⊢; subst hk3
  have hst1' : ∀ i (hi : i < 32), st1 p2 i = PolyVec128 p3 ⟨i, hi⟩ := by
    intro i hi; have h := hst1 i hi; rw [hs3_eq] at h; exact h
  have hst2 := invStageVec_eq_polyVec128 (kInit := 15) (barrettFirst := true) hp3_sz (Or.inr (Or.inl rfl)) (by decide) hst1'
  have hk4 : (neonInvNttStage16 16 15 true p3).2 = 7 := by rw [neonInvNttStage16_eq_butterfly_local]
  have hp4_sz : (neonInvNttStage16 16 15 true p3).1.size = 256 :=
    neonInvNttStage16_size_local 16 15 true hp3_sz (by decide) (by decide)
  rcases hs4_eq : neonInvNttStage16 16 15 true p3 with ⟨p4, k4⟩
  rw [hs4_eq] at hk4 hp4_sz; dsimp only at hk4 hp4_sz ⊢; subst hk4
  have hst2' : ∀ i (hi : i < 32), st2 p2 i = PolyVec128 p4 ⟨i, hi⟩ := by
    intro i hi; have h := hst2 i hi; rw [hs4_eq] at h; exact h
  have hst3 := invStageVec_eq_polyVec128 (kInit := 7) (barrettFirst := true) hp4_sz (Or.inr (Or.inr (Or.inl rfl))) (by decide) hst2'
  have hk5 : (neonInvNttStage16 32 7 true p4).2 = 3 := by rw [neonInvNttStage16_eq_butterfly_local]
  have hp5_sz : (neonInvNttStage16 32 7 true p4).1.size = 256 :=
    neonInvNttStage16_size_local 32 7 true hp4_sz (by decide) (by decide)
  rcases hs5_eq : neonInvNttStage16 32 7 true p4 with ⟨p5, k5⟩
  rw [hs5_eq] at hk5 hp5_sz; dsimp only at hk5 hp5_sz ⊢; subst hk5
  have hst3' : ∀ i (hi : i < 32), st3 p2 i = PolyVec128 p5 ⟨i, hi⟩ := by
    intro i hi; have h := hst3 i hi; rw [hs5_eq] at h; exact h
  have hst4 := invStageVec_eq_polyVec128 (kInit := 3) (barrettFirst := true) hp5_sz (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (by decide) hst3'
  have hk6 : (neonInvNttStage16 64 3 true p5).2 = 1 := by rw [neonInvNttStage16_eq_butterfly_local]
  have hp6_sz : (neonInvNttStage16 64 3 true p5).1.size = 256 :=
    neonInvNttStage16_size_local 64 3 true hp5_sz (by decide) (by decide)
  rcases hs6_eq : neonInvNttStage16 64 3 true p5 with ⟨p6, k6⟩
  rw [hs6_eq] at hk6 hp6_sz; dsimp only at hk6 hp6_sz ⊢; subst hk6
  have hst4' : ∀ i (hi : i < 32), st4 p2 i = PolyVec128 p6 ⟨i, hi⟩ := by
    intro i hi; have h := hst4 i hi; rw [hs6_eq] at h; exact h
  have hst5 := invStageVec_eq_polyVec128 (kInit := 1) (barrettFirst := true) hp6_sz (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (by decide) hst4'
  have hp7_sz : (neonInvNttStage16 128 1 true p6).1.size = 256 :=
    neonInvNttStage16_size_local 128 1 true hp6_sz (by decide) (by decide)
  rcases hs7_eq : neonInvNttStage16 128 1 true p6 with ⟨p7, _⟩
  rw [hs7_eq] at hp7_sz; dsimp only at hp7_sz ⊢
  have hst5' : st5 p2 idx = PolyVec128 p7 ⟨idx, hidx⟩ := by
    have h := hst5 idx hidx; rw [hs7_eq] at h; exact h
  unfold stOut
  rw [hst5']
  apply ext_lane16; intro lane
  have hlt256 : 8 * idx + lane.val < p7.size := by omega
  simp [lane16_simdBarrett8h, lane16_polyVec128, Array.getD, hlt256]

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure
