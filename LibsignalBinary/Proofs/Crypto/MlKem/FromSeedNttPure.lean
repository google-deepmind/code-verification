/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import

/-!
# Pure Binomial NTT Stage-Folding & Pair Bridges (`FromSeedNttPure`)

Confluent bottom-up stage-folding rewrite rules (`s1_f*` .. `s5_f*`), `Cut4334Simd` /
`cut4334Scratch23` midpoint state, and Stage 4 / Stage 2 / Barrett vector-pair bridges for
`generate_keypair_compressed` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure

open AtomSep (SimdRegs)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (poly32Bytes)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase (
  vecBinomLayer7 vecStage8h vecStage4 vecStage2 vecBarrett
  vecBinomAfter8 vecPolyNttBinom vecPolyNttBinom_eq
  simdAdd8h_comm simdMontMulPre_eq simdBarrett_mla_eq
  nttLayer4_neon_eq nttLayer2_neon_eq
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  dup8x16 PolyVec128 polyVec128_vec128ToPoly16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSshr8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (
  montZetaAt zetaTableAt zetaTableAt_eq_zetasTimesMontgomeryR zetasTimesMontgomeryR_getD
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  neonPolyNttBinomial16 simdMontMul8h nttLayer4VecPair nttLayer2VecPair
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (simdBarrett8h)

/-! ## 1. `movi`/`mvni` Constants, Oriented Commutativity, & `zetaTableAt` / `montPre` Table -/

theorem dup_movi_ff55 : 0xff55ff55ff55ff55ff55ff55ff55ff55#128 = dup8x16 0xff55#16 := rfl
theorem dup_movi_00ca : 0x00ca00ca00ca00ca00ca00ca00ca00ca#128 = dup8x16 0x00ca#16 := rfl
theorem dup_movi_00b6 : 0x00b600b600b600b600b600b600b600b6#128 = dup8x16 0x00b6#16 := rfl
theorem dup_movi_ff33 : 0xff33ff33ff33ff33ff33ff33ff33ff33#128 = dup8x16 0xff33#16 := rfl
theorem dup_movi_ff7e : 0xff7eff7eff7eff7eff7eff7eff7eff7e#128 = dup8x16 0xff7e#16 := rfl
theorem dup_movi_0400 : 0x04000400040004000400040004000400#128 = dup8x16 0x0400#16 := rfl
theorem dup_movi_f2ff : 0xf2fff2fff2fff2fff2fff2fff2fff2ff#128 = dup8x16 0xf2ff#16 := rfl

theorem add_montMul_comm (x z y : BitVec 128) :
    simdAdd8h (simdMontMul8h x z) y = simdAdd8h y (simdMontMul8h x z) :=
  simdAdd8h_comm _ _

theorem add_mulF9c0_comm (x y : BitVec 128) :
    simdAdd8h (simdMul8h x (dup8x16 0xf9c0#16)) y =
      simdAdd8h y (simdMul8h x (dup8x16 0xf9c0#16)) :=
  simdAdd8h_comm _ _

private theorem zetaTableAt_eq_mont {k : Nat} (hk : k < 128) :
    zetaTableAt k = montZetaAt k := by
  rw [zetaTableAt_eq_zetasTimesMontgomeryR hk, zetasTimesMontgomeryR_getD hk]

theorem zeta_02 : zetaTableAt 2 = 0xfe99#16 := by rw [zetaTableAt_eq_mont (by decide)]; decide +kernel
theorem zeta_03 : zetaTableAt 3 = 0xfa13#16 := by rw [zetaTableAt_eq_mont (by decide)]; decide +kernel
theorem zeta_04 : zetaTableAt 4 = 0x05d5#16 := by rw [zetaTableAt_eq_mont (by decide)]; decide +kernel
theorem zeta_05 : zetaTableAt 5 = 0x058e#16 := by rw [zetaTableAt_eq_mont (by decide)]; decide +kernel
theorem zeta_06 : zetaTableAt 6 = 0x011f#16 := by rw [zetaTableAt_eq_mont (by decide)]; decide +kernel
theorem zeta_07 : zetaTableAt 7 = 0x00ca#16 := by rw [zetaTableAt_eq_mont (by decide)]; decide +kernel
theorem zeta_08 : zetaTableAt 8 = 0xff55#16 := by rw [zetaTableAt_eq_mont (by decide)]; decide +kernel
theorem zeta_09 : zetaTableAt 9 = 0x026e#16 := by rw [zetaTableAt_eq_mont (by decide)]; decide +kernel
theorem zeta_10 : zetaTableAt 10 = 0x0629#16 := by rw [zetaTableAt_eq_mont (by decide)]; decide +kernel
theorem zeta_11 : zetaTableAt 11 = 0x00b6#16 := by rw [zetaTableAt_eq_mont (by decide)]; decide +kernel
theorem zeta_12 : zetaTableAt 12 = 0x03c2#16 := by rw [zetaTableAt_eq_mont (by decide)]; decide +kernel
theorem zeta_13 : zetaTableAt 13 = 0xfb4e#16 := by rw [zetaTableAt_eq_mont (by decide)]; decide +kernel
theorem zeta_14 : zetaTableAt 14 = 0xfa3e#16 := by rw [zetaTableAt_eq_mont (by decide)]; decide +kernel
theorem zeta_15 : zetaTableAt 15 = 0x05bc#16 := by rw [zetaTableAt_eq_mont (by decide)]; decide +kernel
theorem zeta_16 : zetaTableAt 16 = 0x023d#16 := by rw [zetaTableAt_eq_mont (by decide)]; decide +kernel
theorem zeta_17 : zetaTableAt 17 = 0xfad3#16 := by rw [zetaTableAt_eq_mont (by decide)]; decide +kernel
theorem zeta_18 : zetaTableAt 18 = 0x0108#16 := by rw [zetaTableAt_eq_mont (by decide)]; decide +kernel
theorem zeta_19 : zetaTableAt 19 = 0x017f#16 := by rw [zetaTableAt_eq_mont (by decide)]; decide +kernel
theorem zeta_20 : zetaTableAt 20 = 0xfcc3#16 := by rw [zetaTableAt_eq_mont (by decide)]; decide +kernel
theorem zeta_21 : zetaTableAt 21 = 0x05b2#16 := by rw [zetaTableAt_eq_mont (by decide)]; decide +kernel
theorem zeta_22 : zetaTableAt 22 = 0xf9be#16 := by rw [zetaTableAt_eq_mont (by decide)]; decide +kernel
theorem zeta_23 : zetaTableAt 23 = 0xff7e#16 := by rw [zetaTableAt_eq_mont (by decide)]; decide +kernel
theorem zeta_24 : zetaTableAt 24 = 0xfd57#16 := by rw [zetaTableAt_eq_mont (by decide)]; decide +kernel
theorem zeta_25 : zetaTableAt 25 = 0x03f9#16 := by rw [zetaTableAt_eq_mont (by decide)]; decide +kernel
theorem zeta_26 : zetaTableAt 26 = 0x02dc#16 := by rw [zetaTableAt_eq_mont (by decide)]; decide +kernel
theorem zeta_27 : zetaTableAt 27 = 0x0260#16 := by rw [zetaTableAt_eq_mont (by decide)]; decide +kernel
theorem zeta_28 : zetaTableAt 28 = 0xf9fa#16 := by rw [zetaTableAt_eq_mont (by decide)]; decide +kernel
theorem zeta_29 : zetaTableAt 29 = 0x019b#16 := by rw [zetaTableAt_eq_mont (by decide)]; decide +kernel
theorem zeta_30 : zetaTableAt 30 = 0xff33#16 := by rw [zetaTableAt_eq_mont (by decide)]; decide +kernel
theorem zeta_31 : zetaTableAt 31 = 0xf9dd#16 := by rw [zetaTableAt_eq_mont (by decide)]; decide +kernel

theorem mont_02 (b : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0xfe99#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x3999#16)) (dup8x16 0x0d01#16)) 1) = simdMontMul8h b (dup8x16 0xfe99#16) := simdMontMulPre_eq rfl b
theorem mont_03 (b : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0xfa13#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x0313#16)) (dup8x16 0x0d01#16)) 1) = simdMontMul8h b (dup8x16 0xfa13#16) := simdMontMulPre_eq rfl b
theorem mont_04 (b : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x05d5#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x34d5#16)) (dup8x16 0x0d01#16)) 1) = simdMontMul8h b (dup8x16 0x05d5#16) := simdMontMulPre_eq rfl b
theorem mont_05 (b : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x058e#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0xcf8e#16)) (dup8x16 0x0d01#16)) 1) = simdMontMul8h b (dup8x16 0x058e#16) := simdMontMulPre_eq rfl b
theorem mont_06 (b : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x011f#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x6e1f#16)) (dup8x16 0x0d01#16)) 1) = simdMontMul8h b (dup8x16 0x011f#16) := simdMontMulPre_eq rfl b
theorem mont_07 (b : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x00ca#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0xbeca#16)) (dup8x16 0x0d01#16)) 1) = simdMontMul8h b (dup8x16 0x00ca#16) := simdMontMulPre_eq rfl b
theorem mont_08 (b : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0xff55#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0xae55#16)) (dup8x16 0x0d01#16)) 1) = simdMontMul8h b (dup8x16 0xff55#16) := simdMontMulPre_eq rfl b
theorem mont_09 (b : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x026e#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x6c6e#16)) (dup8x16 0x0d01#16)) 1) = simdMontMul8h b (dup8x16 0x026e#16) := simdMontMulPre_eq rfl b
theorem mont_10 (b : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x0629#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0xf129#16)) (dup8x16 0x0d01#16)) 1) = simdMontMul8h b (dup8x16 0x0629#16) := simdMontMulPre_eq rfl b
theorem mont_11 (b : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x00b6#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0xc2b6#16)) (dup8x16 0x0d01#16)) 1) = simdMontMul8h b (dup8x16 0x00b6#16) := simdMontMulPre_eq rfl b
theorem mont_12 (b : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x03c2#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x29c2#16)) (dup8x16 0x0d01#16)) 1) = simdMontMul8h b (dup8x16 0x03c2#16) := simdMontMulPre_eq rfl b
theorem mont_13 (b : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0xfb4e#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x054e#16)) (dup8x16 0x0d01#16)) 1) = simdMontMul8h b (dup8x16 0xfb4e#16) := simdMontMulPre_eq rfl b
theorem mont_14 (b : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0xfa3e#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0xd43e#16)) (dup8x16 0x0d01#16)) 1) = simdMontMul8h b (dup8x16 0xfa3e#16) := simdMontMulPre_eq rfl b
theorem mont_15 (b : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x05bc#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x79bc#16)) (dup8x16 0x0d01#16)) 1) = simdMontMul8h b (dup8x16 0x05bc#16) := simdMontMulPre_eq rfl b
theorem mont_16 (b : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x023d#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0xe93d#16)) (dup8x16 0x0d01#16)) 1) = simdMontMul8h b (dup8x16 0x023d#16) := simdMontMulPre_eq rfl b
theorem mont_17 (b : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0xfad3#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x43d3#16)) (dup8x16 0x0d01#16)) 1) = simdMontMul8h b (dup8x16 0xfad3#16) := simdMontMulPre_eq rfl b
theorem mont_18 (b : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x0108#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x9908#16)) (dup8x16 0x0d01#16)) 1) = simdMontMul8h b (dup8x16 0x0108#16) := simdMontMulPre_eq rfl b
theorem mont_19 (b : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x017f#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x8e7f#16)) (dup8x16 0x0d01#16)) 1) = simdMontMul8h b (dup8x16 0x017f#16) := simdMontMulPre_eq rfl b
theorem mont_20 (b : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0xfcc3#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x15c3#16)) (dup8x16 0x0d01#16)) 1) = simdMontMul8h b (dup8x16 0xfcc3#16) := simdMontMulPre_eq rfl b
theorem mont_21 (b : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x05b2#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0xfbb2#16)) (dup8x16 0x0d01#16)) 1) = simdMontMul8h b (dup8x16 0x05b2#16) := simdMontMulPre_eq rfl b
theorem mont_22 (b : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0xf9be#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x53be#16)) (dup8x16 0x0d01#16)) 1) = simdMontMul8h b (dup8x16 0xf9be#16) := simdMontMulPre_eq rfl b
theorem mont_23 (b : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0xff7e#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x997e#16)) (dup8x16 0x0d01#16)) 1) = simdMontMul8h b (dup8x16 0xff7e#16) := simdMontMulPre_eq rfl b
theorem mont_24 (b : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0xfd57#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x9257#16)) (dup8x16 0x0d01#16)) 1) = simdMontMul8h b (dup8x16 0xfd57#16) := simdMontMulPre_eq rfl b
theorem mont_25 (b : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x03f9#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x5ef9#16)) (dup8x16 0x0d01#16)) 1) = simdMontMul8h b (dup8x16 0x03f9#16) := simdMontMulPre_eq rfl b
theorem mont_26 (b : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x02dc#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0xd6dc#16)) (dup8x16 0x0d01#16)) 1) = simdMontMul8h b (dup8x16 0x02dc#16) := simdMontMulPre_eq rfl b
theorem mont_27 (b : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x0260#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x2260#16)) (dup8x16 0x0d01#16)) 1) = simdMontMul8h b (dup8x16 0x0260#16) := simdMontMulPre_eq rfl b
theorem mont_28 (b : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0xf9fa#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x47fa#16)) (dup8x16 0x0d01#16)) 1) = simdMontMul8h b (dup8x16 0xf9fa#16) := simdMontMulPre_eq rfl b
theorem mont_29 (b : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x019b#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x229b#16)) (dup8x16 0x0d01#16)) 1) = simdMontMul8h b (dup8x16 0x019b#16) := simdMontMulPre_eq rfl b
theorem mont_30 (b : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0xff33#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x6833#16)) (dup8x16 0x0d01#16)) 1) = simdMontMul8h b (dup8x16 0xff33#16) := simdMontMulPre_eq rfl b
theorem mont_31 (b : BitVec 128) : simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0xf9dd#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0xc0dd#16)) (dup8x16 0x0d01#16)) 1) = simdMontMul8h b (dup8x16 0xf9dd#16) := simdMontMulPre_eq rfl b

/-! ## 2. Bottom-Up Stage-Folding Rules (`s1_f*` .. `s5_f*`) -/

@[expose] def nttS1 (v : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 := vecBinomLayer7 v
@[expose] def nttS2 (v : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 := vecStage8h 8 2 (nttS1 v)
@[expose] def nttS3 (v : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 := vecStage8h 4 4 (nttS2 v)
@[expose] def nttS4 (v : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 := vecStage8h 2 8 (nttS3 v)

theorem s1_f00 (v : Fin 32 → BitVec 128) : simdAdd8h (v 0) (simdMul8h (v 16) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 0 := rfl
theorem s1_f01 (v : Fin 32 → BitVec 128) : simdAdd8h (v 1) (simdMul8h (v 17) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 1 := rfl
theorem s1_f02 (v : Fin 32 → BitVec 128) : simdAdd8h (v 2) (simdMul8h (v 18) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 2 := rfl
theorem s1_f03 (v : Fin 32 → BitVec 128) : simdAdd8h (v 3) (simdMul8h (v 19) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 3 := rfl
theorem s1_f04 (v : Fin 32 → BitVec 128) : simdAdd8h (v 4) (simdMul8h (v 20) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 4 := rfl
theorem s1_f05 (v : Fin 32 → BitVec 128) : simdAdd8h (v 5) (simdMul8h (v 21) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 5 := rfl
theorem s1_f06 (v : Fin 32 → BitVec 128) : simdAdd8h (v 6) (simdMul8h (v 22) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 6 := rfl
theorem s1_f07 (v : Fin 32 → BitVec 128) : simdAdd8h (v 7) (simdMul8h (v 23) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 7 := rfl
theorem s1_f08 (v : Fin 32 → BitVec 128) : simdAdd8h (v 8) (simdMul8h (v 24) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 8 := rfl
theorem s1_f09 (v : Fin 32 → BitVec 128) : simdAdd8h (v 9) (simdMul8h (v 25) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 9 := rfl
theorem s1_f10 (v : Fin 32 → BitVec 128) : simdAdd8h (v 10) (simdMul8h (v 26) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 10 := rfl
theorem s1_f11 (v : Fin 32 → BitVec 128) : simdAdd8h (v 11) (simdMul8h (v 27) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 11 := rfl
theorem s1_f12 (v : Fin 32 → BitVec 128) : simdAdd8h (v 12) (simdMul8h (v 28) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 12 := rfl
theorem s1_f13 (v : Fin 32 → BitVec 128) : simdAdd8h (v 13) (simdMul8h (v 29) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 13 := rfl
theorem s1_f14 (v : Fin 32 → BitVec 128) : simdAdd8h (v 14) (simdMul8h (v 30) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 14 := rfl
theorem s1_f15 (v : Fin 32 → BitVec 128) : simdAdd8h (v 15) (simdMul8h (v 31) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 15 := rfl
theorem s1_f16 (v : Fin 32 → BitVec 128) : simdSub8h (v 0) (simdMul8h (v 16) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 16 := rfl
theorem s1_f17 (v : Fin 32 → BitVec 128) : simdSub8h (v 1) (simdMul8h (v 17) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 17 := rfl
theorem s1_f18 (v : Fin 32 → BitVec 128) : simdSub8h (v 2) (simdMul8h (v 18) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 18 := rfl
theorem s1_f19 (v : Fin 32 → BitVec 128) : simdSub8h (v 3) (simdMul8h (v 19) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 19 := rfl
theorem s1_f20 (v : Fin 32 → BitVec 128) : simdSub8h (v 4) (simdMul8h (v 20) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 20 := rfl
theorem s1_f21 (v : Fin 32 → BitVec 128) : simdSub8h (v 5) (simdMul8h (v 21) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 21 := rfl
theorem s1_f22 (v : Fin 32 → BitVec 128) : simdSub8h (v 6) (simdMul8h (v 22) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 22 := rfl
theorem s1_f23 (v : Fin 32 → BitVec 128) : simdSub8h (v 7) (simdMul8h (v 23) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 23 := rfl
theorem s1_f24 (v : Fin 32 → BitVec 128) : simdSub8h (v 8) (simdMul8h (v 24) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 24 := rfl
theorem s1_f25 (v : Fin 32 → BitVec 128) : simdSub8h (v 9) (simdMul8h (v 25) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 25 := rfl
theorem s1_f26 (v : Fin 32 → BitVec 128) : simdSub8h (v 10) (simdMul8h (v 26) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 26 := rfl
theorem s1_f27 (v : Fin 32 → BitVec 128) : simdSub8h (v 11) (simdMul8h (v 27) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 27 := rfl
theorem s1_f28 (v : Fin 32 → BitVec 128) : simdSub8h (v 12) (simdMul8h (v 28) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 28 := rfl
theorem s1_f29 (v : Fin 32 → BitVec 128) : simdSub8h (v 13) (simdMul8h (v 29) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 29 := rfl
theorem s1_f30 (v : Fin 32 → BitVec 128) : simdSub8h (v 14) (simdMul8h (v 30) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 30 := rfl
theorem s1_f31 (v : Fin 32 → BitVec 128) : simdSub8h (v 15) (simdMul8h (v 31) (dup8x16 0xf9c0#16)) = vecBinomLayer7 v 31 := rfl

theorem s2_f00 (u : Fin 32 → BitVec 128) : simdAdd8h (u 0) (simdMontMul8h (u 8) (dup8x16 0xfe99#16)) = vecStage8h 8 2 u 0 := by rw [← zeta_02]; rfl
theorem s2_f01 (u : Fin 32 → BitVec 128) : simdAdd8h (u 1) (simdMontMul8h (u 9) (dup8x16 0xfe99#16)) = vecStage8h 8 2 u 1 := by rw [← zeta_02]; rfl
theorem s2_f02 (u : Fin 32 → BitVec 128) : simdAdd8h (u 2) (simdMontMul8h (u 10) (dup8x16 0xfe99#16)) = vecStage8h 8 2 u 2 := by rw [← zeta_02]; rfl
theorem s2_f03 (u : Fin 32 → BitVec 128) : simdAdd8h (u 3) (simdMontMul8h (u 11) (dup8x16 0xfe99#16)) = vecStage8h 8 2 u 3 := by rw [← zeta_02]; rfl
theorem s2_f04 (u : Fin 32 → BitVec 128) : simdAdd8h (u 4) (simdMontMul8h (u 12) (dup8x16 0xfe99#16)) = vecStage8h 8 2 u 4 := by rw [← zeta_02]; rfl
theorem s2_f05 (u : Fin 32 → BitVec 128) : simdAdd8h (u 5) (simdMontMul8h (u 13) (dup8x16 0xfe99#16)) = vecStage8h 8 2 u 5 := by rw [← zeta_02]; rfl
theorem s2_f06 (u : Fin 32 → BitVec 128) : simdAdd8h (u 6) (simdMontMul8h (u 14) (dup8x16 0xfe99#16)) = vecStage8h 8 2 u 6 := by rw [← zeta_02]; rfl
theorem s2_f07 (u : Fin 32 → BitVec 128) : simdAdd8h (u 7) (simdMontMul8h (u 15) (dup8x16 0xfe99#16)) = vecStage8h 8 2 u 7 := by rw [← zeta_02]; rfl
theorem s2_f08 (u : Fin 32 → BitVec 128) : simdSub8h (u 0) (simdMontMul8h (u 8) (dup8x16 0xfe99#16)) = vecStage8h 8 2 u 8 := by rw [← zeta_02]; rfl
theorem s2_f09 (u : Fin 32 → BitVec 128) : simdSub8h (u 1) (simdMontMul8h (u 9) (dup8x16 0xfe99#16)) = vecStage8h 8 2 u 9 := by rw [← zeta_02]; rfl
theorem s2_f10 (u : Fin 32 → BitVec 128) : simdSub8h (u 2) (simdMontMul8h (u 10) (dup8x16 0xfe99#16)) = vecStage8h 8 2 u 10 := by rw [← zeta_02]; rfl
theorem s2_f11 (u : Fin 32 → BitVec 128) : simdSub8h (u 3) (simdMontMul8h (u 11) (dup8x16 0xfe99#16)) = vecStage8h 8 2 u 11 := by rw [← zeta_02]; rfl
theorem s2_f12 (u : Fin 32 → BitVec 128) : simdSub8h (u 4) (simdMontMul8h (u 12) (dup8x16 0xfe99#16)) = vecStage8h 8 2 u 12 := by rw [← zeta_02]; rfl
theorem s2_f13 (u : Fin 32 → BitVec 128) : simdSub8h (u 5) (simdMontMul8h (u 13) (dup8x16 0xfe99#16)) = vecStage8h 8 2 u 13 := by rw [← zeta_02]; rfl
theorem s2_f14 (u : Fin 32 → BitVec 128) : simdSub8h (u 6) (simdMontMul8h (u 14) (dup8x16 0xfe99#16)) = vecStage8h 8 2 u 14 := by rw [← zeta_02]; rfl
theorem s2_f15 (u : Fin 32 → BitVec 128) : simdSub8h (u 7) (simdMontMul8h (u 15) (dup8x16 0xfe99#16)) = vecStage8h 8 2 u 15 := by rw [← zeta_02]; rfl
theorem s2_f16 (u : Fin 32 → BitVec 128) : simdAdd8h (u 16) (simdMontMul8h (u 24) (dup8x16 0xfa13#16)) = vecStage8h 8 2 u 16 := by rw [← zeta_03]; rfl
theorem s2_f17 (u : Fin 32 → BitVec 128) : simdAdd8h (u 17) (simdMontMul8h (u 25) (dup8x16 0xfa13#16)) = vecStage8h 8 2 u 17 := by rw [← zeta_03]; rfl
theorem s2_f18 (u : Fin 32 → BitVec 128) : simdAdd8h (u 18) (simdMontMul8h (u 26) (dup8x16 0xfa13#16)) = vecStage8h 8 2 u 18 := by rw [← zeta_03]; rfl
theorem s2_f19 (u : Fin 32 → BitVec 128) : simdAdd8h (u 19) (simdMontMul8h (u 27) (dup8x16 0xfa13#16)) = vecStage8h 8 2 u 19 := by rw [← zeta_03]; rfl
theorem s2_f20 (u : Fin 32 → BitVec 128) : simdAdd8h (u 20) (simdMontMul8h (u 28) (dup8x16 0xfa13#16)) = vecStage8h 8 2 u 20 := by rw [← zeta_03]; rfl
theorem s2_f21 (u : Fin 32 → BitVec 128) : simdAdd8h (u 21) (simdMontMul8h (u 29) (dup8x16 0xfa13#16)) = vecStage8h 8 2 u 21 := by rw [← zeta_03]; rfl
theorem s2_f22 (u : Fin 32 → BitVec 128) : simdAdd8h (u 22) (simdMontMul8h (u 30) (dup8x16 0xfa13#16)) = vecStage8h 8 2 u 22 := by rw [← zeta_03]; rfl
theorem s2_f23 (u : Fin 32 → BitVec 128) : simdAdd8h (u 23) (simdMontMul8h (u 31) (dup8x16 0xfa13#16)) = vecStage8h 8 2 u 23 := by rw [← zeta_03]; rfl
theorem s2_f24 (u : Fin 32 → BitVec 128) : simdSub8h (u 16) (simdMontMul8h (u 24) (dup8x16 0xfa13#16)) = vecStage8h 8 2 u 24 := by rw [← zeta_03]; rfl
theorem s2_f25 (u : Fin 32 → BitVec 128) : simdSub8h (u 17) (simdMontMul8h (u 25) (dup8x16 0xfa13#16)) = vecStage8h 8 2 u 25 := by rw [← zeta_03]; rfl
theorem s2_f26 (u : Fin 32 → BitVec 128) : simdSub8h (u 18) (simdMontMul8h (u 26) (dup8x16 0xfa13#16)) = vecStage8h 8 2 u 26 := by rw [← zeta_03]; rfl
theorem s2_f27 (u : Fin 32 → BitVec 128) : simdSub8h (u 19) (simdMontMul8h (u 27) (dup8x16 0xfa13#16)) = vecStage8h 8 2 u 27 := by rw [← zeta_03]; rfl
theorem s2_f28 (u : Fin 32 → BitVec 128) : simdSub8h (u 20) (simdMontMul8h (u 28) (dup8x16 0xfa13#16)) = vecStage8h 8 2 u 28 := by rw [← zeta_03]; rfl
theorem s2_f29 (u : Fin 32 → BitVec 128) : simdSub8h (u 21) (simdMontMul8h (u 29) (dup8x16 0xfa13#16)) = vecStage8h 8 2 u 29 := by rw [← zeta_03]; rfl
theorem s2_f30 (u : Fin 32 → BitVec 128) : simdSub8h (u 22) (simdMontMul8h (u 30) (dup8x16 0xfa13#16)) = vecStage8h 8 2 u 30 := by rw [← zeta_03]; rfl
theorem s2_f31 (u : Fin 32 → BitVec 128) : simdSub8h (u 23) (simdMontMul8h (u 31) (dup8x16 0xfa13#16)) = vecStage8h 8 2 u 31 := by rw [← zeta_03]; rfl

theorem s3_f00 (u : Fin 32 → BitVec 128) : simdAdd8h (u 0) (simdMontMul8h (u 4) (dup8x16 0x05d5#16)) = vecStage8h 4 4 u 0 := by rw [← zeta_04]; rfl
theorem s3_f01 (u : Fin 32 → BitVec 128) : simdAdd8h (u 1) (simdMontMul8h (u 5) (dup8x16 0x05d5#16)) = vecStage8h 4 4 u 1 := by rw [← zeta_04]; rfl
theorem s3_f02 (u : Fin 32 → BitVec 128) : simdAdd8h (u 2) (simdMontMul8h (u 6) (dup8x16 0x05d5#16)) = vecStage8h 4 4 u 2 := by rw [← zeta_04]; rfl
theorem s3_f03 (u : Fin 32 → BitVec 128) : simdAdd8h (u 3) (simdMontMul8h (u 7) (dup8x16 0x05d5#16)) = vecStage8h 4 4 u 3 := by rw [← zeta_04]; rfl
theorem s3_f04 (u : Fin 32 → BitVec 128) : simdSub8h (u 0) (simdMontMul8h (u 4) (dup8x16 0x05d5#16)) = vecStage8h 4 4 u 4 := by rw [← zeta_04]; rfl
theorem s3_f05 (u : Fin 32 → BitVec 128) : simdSub8h (u 1) (simdMontMul8h (u 5) (dup8x16 0x05d5#16)) = vecStage8h 4 4 u 5 := by rw [← zeta_04]; rfl
theorem s3_f06 (u : Fin 32 → BitVec 128) : simdSub8h (u 2) (simdMontMul8h (u 6) (dup8x16 0x05d5#16)) = vecStage8h 4 4 u 6 := by rw [← zeta_04]; rfl
theorem s3_f07 (u : Fin 32 → BitVec 128) : simdSub8h (u 3) (simdMontMul8h (u 7) (dup8x16 0x05d5#16)) = vecStage8h 4 4 u 7 := by rw [← zeta_04]; rfl
theorem s3_f08 (u : Fin 32 → BitVec 128) : simdAdd8h (u 8) (simdMontMul8h (u 12) (dup8x16 0x058e#16)) = vecStage8h 4 4 u 8 := by rw [← zeta_05]; rfl
theorem s3_f09 (u : Fin 32 → BitVec 128) : simdAdd8h (u 9) (simdMontMul8h (u 13) (dup8x16 0x058e#16)) = vecStage8h 4 4 u 9 := by rw [← zeta_05]; rfl
theorem s3_f10 (u : Fin 32 → BitVec 128) : simdAdd8h (u 10) (simdMontMul8h (u 14) (dup8x16 0x058e#16)) = vecStage8h 4 4 u 10 := by rw [← zeta_05]; rfl
theorem s3_f11 (u : Fin 32 → BitVec 128) : simdAdd8h (u 11) (simdMontMul8h (u 15) (dup8x16 0x058e#16)) = vecStage8h 4 4 u 11 := by rw [← zeta_05]; rfl
theorem s3_f12 (u : Fin 32 → BitVec 128) : simdSub8h (u 8) (simdMontMul8h (u 12) (dup8x16 0x058e#16)) = vecStage8h 4 4 u 12 := by rw [← zeta_05]; rfl
theorem s3_f13 (u : Fin 32 → BitVec 128) : simdSub8h (u 9) (simdMontMul8h (u 13) (dup8x16 0x058e#16)) = vecStage8h 4 4 u 13 := by rw [← zeta_05]; rfl
theorem s3_f14 (u : Fin 32 → BitVec 128) : simdSub8h (u 10) (simdMontMul8h (u 14) (dup8x16 0x058e#16)) = vecStage8h 4 4 u 14 := by rw [← zeta_05]; rfl
theorem s3_f15 (u : Fin 32 → BitVec 128) : simdSub8h (u 11) (simdMontMul8h (u 15) (dup8x16 0x058e#16)) = vecStage8h 4 4 u 15 := by rw [← zeta_05]; rfl
theorem s3_f16 (u : Fin 32 → BitVec 128) : simdAdd8h (u 16) (simdMontMul8h (u 20) (dup8x16 0x011f#16)) = vecStage8h 4 4 u 16 := by rw [← zeta_06]; rfl
theorem s3_f17 (u : Fin 32 → BitVec 128) : simdAdd8h (u 17) (simdMontMul8h (u 21) (dup8x16 0x011f#16)) = vecStage8h 4 4 u 17 := by rw [← zeta_06]; rfl
theorem s3_f18 (u : Fin 32 → BitVec 128) : simdAdd8h (u 18) (simdMontMul8h (u 22) (dup8x16 0x011f#16)) = vecStage8h 4 4 u 18 := by rw [← zeta_06]; rfl
theorem s3_f19 (u : Fin 32 → BitVec 128) : simdAdd8h (u 19) (simdMontMul8h (u 23) (dup8x16 0x011f#16)) = vecStage8h 4 4 u 19 := by rw [← zeta_06]; rfl
theorem s3_f20 (u : Fin 32 → BitVec 128) : simdSub8h (u 16) (simdMontMul8h (u 20) (dup8x16 0x011f#16)) = vecStage8h 4 4 u 20 := by rw [← zeta_06]; rfl
theorem s3_f21 (u : Fin 32 → BitVec 128) : simdSub8h (u 17) (simdMontMul8h (u 21) (dup8x16 0x011f#16)) = vecStage8h 4 4 u 21 := by rw [← zeta_06]; rfl
theorem s3_f22 (u : Fin 32 → BitVec 128) : simdSub8h (u 18) (simdMontMul8h (u 22) (dup8x16 0x011f#16)) = vecStage8h 4 4 u 22 := by rw [← zeta_06]; rfl
theorem s3_f23 (u : Fin 32 → BitVec 128) : simdSub8h (u 19) (simdMontMul8h (u 23) (dup8x16 0x011f#16)) = vecStage8h 4 4 u 23 := by rw [← zeta_06]; rfl
theorem s3_f24 (u : Fin 32 → BitVec 128) : simdAdd8h (u 24) (simdMontMul8h (u 28) (dup8x16 0x00ca#16)) = vecStage8h 4 4 u 24 := by rw [← zeta_07]; rfl
theorem s3_f25 (u : Fin 32 → BitVec 128) : simdAdd8h (u 25) (simdMontMul8h (u 29) (dup8x16 0x00ca#16)) = vecStage8h 4 4 u 25 := by rw [← zeta_07]; rfl
theorem s3_f26 (u : Fin 32 → BitVec 128) : simdAdd8h (u 26) (simdMontMul8h (u 30) (dup8x16 0x00ca#16)) = vecStage8h 4 4 u 26 := by rw [← zeta_07]; rfl
theorem s3_f27 (u : Fin 32 → BitVec 128) : simdAdd8h (u 27) (simdMontMul8h (u 31) (dup8x16 0x00ca#16)) = vecStage8h 4 4 u 27 := by rw [← zeta_07]; rfl
theorem s3_f28 (u : Fin 32 → BitVec 128) : simdSub8h (u 24) (simdMontMul8h (u 28) (dup8x16 0x00ca#16)) = vecStage8h 4 4 u 28 := by rw [← zeta_07]; rfl
theorem s3_f29 (u : Fin 32 → BitVec 128) : simdSub8h (u 25) (simdMontMul8h (u 29) (dup8x16 0x00ca#16)) = vecStage8h 4 4 u 29 := by rw [← zeta_07]; rfl
theorem s3_f30 (u : Fin 32 → BitVec 128) : simdSub8h (u 26) (simdMontMul8h (u 30) (dup8x16 0x00ca#16)) = vecStage8h 4 4 u 30 := by rw [← zeta_07]; rfl
theorem s3_f31 (u : Fin 32 → BitVec 128) : simdSub8h (u 27) (simdMontMul8h (u 31) (dup8x16 0x00ca#16)) = vecStage8h 4 4 u 31 := by rw [← zeta_07]; rfl

theorem s4_f00 (u : Fin 32 → BitVec 128) : simdAdd8h (u 0) (simdMontMul8h (u 2) (dup8x16 0xff55#16)) = vecStage8h 2 8 u 0 := by rw [← zeta_08]; rfl
theorem s4_f01 (u : Fin 32 → BitVec 128) : simdAdd8h (u 1) (simdMontMul8h (u 3) (dup8x16 0xff55#16)) = vecStage8h 2 8 u 1 := by rw [← zeta_08]; rfl
theorem s4_f02 (u : Fin 32 → BitVec 128) : simdSub8h (u 0) (simdMontMul8h (u 2) (dup8x16 0xff55#16)) = vecStage8h 2 8 u 2 := by rw [← zeta_08]; rfl
theorem s4_f03 (u : Fin 32 → BitVec 128) : simdSub8h (u 1) (simdMontMul8h (u 3) (dup8x16 0xff55#16)) = vecStage8h 2 8 u 3 := by rw [← zeta_08]; rfl
theorem s4_f04 (u : Fin 32 → BitVec 128) : simdAdd8h (u 4) (simdMontMul8h (u 6) (dup8x16 0x026e#16)) = vecStage8h 2 8 u 4 := by rw [← zeta_09]; rfl
theorem s4_f05 (u : Fin 32 → BitVec 128) : simdAdd8h (u 5) (simdMontMul8h (u 7) (dup8x16 0x026e#16)) = vecStage8h 2 8 u 5 := by rw [← zeta_09]; rfl
theorem s4_f06 (u : Fin 32 → BitVec 128) : simdSub8h (u 4) (simdMontMul8h (u 6) (dup8x16 0x026e#16)) = vecStage8h 2 8 u 6 := by rw [← zeta_09]; rfl
theorem s4_f07 (u : Fin 32 → BitVec 128) : simdSub8h (u 5) (simdMontMul8h (u 7) (dup8x16 0x026e#16)) = vecStage8h 2 8 u 7 := by rw [← zeta_09]; rfl
theorem s4_f08 (u : Fin 32 → BitVec 128) : simdAdd8h (u 8) (simdMontMul8h (u 10) (dup8x16 0x0629#16)) = vecStage8h 2 8 u 8 := by rw [← zeta_10]; rfl
theorem s4_f09 (u : Fin 32 → BitVec 128) : simdAdd8h (u 9) (simdMontMul8h (u 11) (dup8x16 0x0629#16)) = vecStage8h 2 8 u 9 := by rw [← zeta_10]; rfl
theorem s4_f10 (u : Fin 32 → BitVec 128) : simdSub8h (u 8) (simdMontMul8h (u 10) (dup8x16 0x0629#16)) = vecStage8h 2 8 u 10 := by rw [← zeta_10]; rfl
theorem s4_f11 (u : Fin 32 → BitVec 128) : simdSub8h (u 9) (simdMontMul8h (u 11) (dup8x16 0x0629#16)) = vecStage8h 2 8 u 11 := by rw [← zeta_10]; rfl
theorem s4_f12 (u : Fin 32 → BitVec 128) : simdAdd8h (u 12) (simdMontMul8h (u 14) (dup8x16 0x00b6#16)) = vecStage8h 2 8 u 12 := by rw [← zeta_11]; rfl
theorem s4_f13 (u : Fin 32 → BitVec 128) : simdAdd8h (u 13) (simdMontMul8h (u 15) (dup8x16 0x00b6#16)) = vecStage8h 2 8 u 13 := by rw [← zeta_11]; rfl
theorem s4_f14 (u : Fin 32 → BitVec 128) : simdSub8h (u 12) (simdMontMul8h (u 14) (dup8x16 0x00b6#16)) = vecStage8h 2 8 u 14 := by rw [← zeta_11]; rfl
theorem s4_f15 (u : Fin 32 → BitVec 128) : simdSub8h (u 13) (simdMontMul8h (u 15) (dup8x16 0x00b6#16)) = vecStage8h 2 8 u 15 := by rw [← zeta_11]; rfl
theorem s4_f16 (u : Fin 32 → BitVec 128) : simdAdd8h (u 16) (simdMontMul8h (u 18) (dup8x16 0x03c2#16)) = vecStage8h 2 8 u 16 := by rw [← zeta_12]; rfl
theorem s4_f17 (u : Fin 32 → BitVec 128) : simdAdd8h (u 17) (simdMontMul8h (u 19) (dup8x16 0x03c2#16)) = vecStage8h 2 8 u 17 := by rw [← zeta_12]; rfl
theorem s4_f18 (u : Fin 32 → BitVec 128) : simdSub8h (u 16) (simdMontMul8h (u 18) (dup8x16 0x03c2#16)) = vecStage8h 2 8 u 18 := by rw [← zeta_12]; rfl
theorem s4_f19 (u : Fin 32 → BitVec 128) : simdSub8h (u 17) (simdMontMul8h (u 19) (dup8x16 0x03c2#16)) = vecStage8h 2 8 u 19 := by rw [← zeta_12]; rfl
theorem s4_f20 (u : Fin 32 → BitVec 128) : simdAdd8h (u 20) (simdMontMul8h (u 22) (dup8x16 0xfb4e#16)) = vecStage8h 2 8 u 20 := by rw [← zeta_13]; rfl
theorem s4_f21 (u : Fin 32 → BitVec 128) : simdAdd8h (u 21) (simdMontMul8h (u 23) (dup8x16 0xfb4e#16)) = vecStage8h 2 8 u 21 := by rw [← zeta_13]; rfl
theorem s4_f22 (u : Fin 32 → BitVec 128) : simdSub8h (u 20) (simdMontMul8h (u 22) (dup8x16 0xfb4e#16)) = vecStage8h 2 8 u 22 := by rw [← zeta_13]; rfl
theorem s4_f23 (u : Fin 32 → BitVec 128) : simdSub8h (u 21) (simdMontMul8h (u 23) (dup8x16 0xfb4e#16)) = vecStage8h 2 8 u 23 := by rw [← zeta_13]; rfl
theorem s4_f24 (u : Fin 32 → BitVec 128) : simdAdd8h (u 24) (simdMontMul8h (u 26) (dup8x16 0xfa3e#16)) = vecStage8h 2 8 u 24 := by rw [← zeta_14]; rfl
theorem s4_f25 (u : Fin 32 → BitVec 128) : simdAdd8h (u 25) (simdMontMul8h (u 27) (dup8x16 0xfa3e#16)) = vecStage8h 2 8 u 25 := by rw [← zeta_14]; rfl
theorem s4_f26 (u : Fin 32 → BitVec 128) : simdSub8h (u 24) (simdMontMul8h (u 26) (dup8x16 0xfa3e#16)) = vecStage8h 2 8 u 26 := by rw [← zeta_14]; rfl
theorem s4_f27 (u : Fin 32 → BitVec 128) : simdSub8h (u 25) (simdMontMul8h (u 27) (dup8x16 0xfa3e#16)) = vecStage8h 2 8 u 27 := by rw [← zeta_14]; rfl
theorem s4_f28 (u : Fin 32 → BitVec 128) : simdAdd8h (u 28) (simdMontMul8h (u 30) (dup8x16 0x05bc#16)) = vecStage8h 2 8 u 28 := by rw [← zeta_15]; rfl
theorem s4_f29 (u : Fin 32 → BitVec 128) : simdAdd8h (u 29) (simdMontMul8h (u 31) (dup8x16 0x05bc#16)) = vecStage8h 2 8 u 29 := by rw [← zeta_15]; rfl
theorem s4_f30 (u : Fin 32 → BitVec 128) : simdSub8h (u 28) (simdMontMul8h (u 30) (dup8x16 0x05bc#16)) = vecStage8h 2 8 u 30 := by rw [← zeta_15]; rfl
theorem s4_f31 (u : Fin 32 → BitVec 128) : simdSub8h (u 29) (simdMontMul8h (u 31) (dup8x16 0x05bc#16)) = vecStage8h 2 8 u 31 := by rw [← zeta_15]; rfl

theorem s5_f00 (u : Fin 32 → BitVec 128) : simdAdd8h (u 0) (simdMontMul8h (u 1) (dup8x16 0x023d#16)) = vecStage8h 1 16 u 0 := by rw [← zeta_16]; rfl
theorem s5_f01 (u : Fin 32 → BitVec 128) : simdSub8h (u 0) (simdMontMul8h (u 1) (dup8x16 0x023d#16)) = vecStage8h 1 16 u 1 := by rw [← zeta_16]; rfl
theorem s5_f02 (u : Fin 32 → BitVec 128) : simdAdd8h (u 2) (simdMontMul8h (u 3) (dup8x16 0xfad3#16)) = vecStage8h 1 16 u 2 := by rw [← zeta_17]; rfl
theorem s5_f03 (u : Fin 32 → BitVec 128) : simdSub8h (u 2) (simdMontMul8h (u 3) (dup8x16 0xfad3#16)) = vecStage8h 1 16 u 3 := by rw [← zeta_17]; rfl
theorem s5_f04 (u : Fin 32 → BitVec 128) : simdAdd8h (u 4) (simdMontMul8h (u 5) (dup8x16 0x0108#16)) = vecStage8h 1 16 u 4 := by rw [← zeta_18]; rfl
theorem s5_f05 (u : Fin 32 → BitVec 128) : simdSub8h (u 4) (simdMontMul8h (u 5) (dup8x16 0x0108#16)) = vecStage8h 1 16 u 5 := by rw [← zeta_18]; rfl
theorem s5_f06 (u : Fin 32 → BitVec 128) : simdAdd8h (u 6) (simdMontMul8h (u 7) (dup8x16 0x017f#16)) = vecStage8h 1 16 u 6 := by rw [← zeta_19]; rfl
theorem s5_f07 (u : Fin 32 → BitVec 128) : simdSub8h (u 6) (simdMontMul8h (u 7) (dup8x16 0x017f#16)) = vecStage8h 1 16 u 7 := by rw [← zeta_19]; rfl
theorem s5_f08 (u : Fin 32 → BitVec 128) : simdAdd8h (u 8) (simdMontMul8h (u 9) (dup8x16 0xfcc3#16)) = vecStage8h 1 16 u 8 := by rw [← zeta_20]; rfl
theorem s5_f09 (u : Fin 32 → BitVec 128) : simdSub8h (u 8) (simdMontMul8h (u 9) (dup8x16 0xfcc3#16)) = vecStage8h 1 16 u 9 := by rw [← zeta_20]; rfl
theorem s5_f10 (u : Fin 32 → BitVec 128) : simdAdd8h (u 10) (simdMontMul8h (u 11) (dup8x16 0x05b2#16)) = vecStage8h 1 16 u 10 := by rw [← zeta_21]; rfl
theorem s5_f11 (u : Fin 32 → BitVec 128) : simdSub8h (u 10) (simdMontMul8h (u 11) (dup8x16 0x05b2#16)) = vecStage8h 1 16 u 11 := by rw [← zeta_21]; rfl
theorem s5_f12 (u : Fin 32 → BitVec 128) : simdAdd8h (u 12) (simdMontMul8h (u 13) (dup8x16 0xf9be#16)) = vecStage8h 1 16 u 12 := by rw [← zeta_22]; rfl
theorem s5_f13 (u : Fin 32 → BitVec 128) : simdSub8h (u 12) (simdMontMul8h (u 13) (dup8x16 0xf9be#16)) = vecStage8h 1 16 u 13 := by rw [← zeta_22]; rfl
theorem s5_f14 (u : Fin 32 → BitVec 128) : simdAdd8h (u 14) (simdMontMul8h (u 15) (dup8x16 0xff7e#16)) = vecStage8h 1 16 u 14 := by rw [← zeta_23]; rfl
theorem s5_f15 (u : Fin 32 → BitVec 128) : simdSub8h (u 14) (simdMontMul8h (u 15) (dup8x16 0xff7e#16)) = vecStage8h 1 16 u 15 := by rw [← zeta_23]; rfl
theorem s5_f16 (u : Fin 32 → BitVec 128) : simdAdd8h (u 16) (simdMontMul8h (u 17) (dup8x16 0xfd57#16)) = vecStage8h 1 16 u 16 := by rw [← zeta_24]; rfl
theorem s5_f17 (u : Fin 32 → BitVec 128) : simdSub8h (u 16) (simdMontMul8h (u 17) (dup8x16 0xfd57#16)) = vecStage8h 1 16 u 17 := by rw [← zeta_24]; rfl
theorem s5_f18 (u : Fin 32 → BitVec 128) : simdAdd8h (u 18) (simdMontMul8h (u 19) (dup8x16 0x03f9#16)) = vecStage8h 1 16 u 18 := by rw [← zeta_25]; rfl
theorem s5_f19 (u : Fin 32 → BitVec 128) : simdSub8h (u 18) (simdMontMul8h (u 19) (dup8x16 0x03f9#16)) = vecStage8h 1 16 u 19 := by rw [← zeta_25]; rfl
theorem s5_f20 (u : Fin 32 → BitVec 128) : simdAdd8h (u 20) (simdMontMul8h (u 21) (dup8x16 0x02dc#16)) = vecStage8h 1 16 u 20 := by rw [← zeta_26]; rfl
theorem s5_f21 (u : Fin 32 → BitVec 128) : simdSub8h (u 20) (simdMontMul8h (u 21) (dup8x16 0x02dc#16)) = vecStage8h 1 16 u 21 := by rw [← zeta_26]; rfl
theorem s5_f22 (u : Fin 32 → BitVec 128) : simdAdd8h (u 22) (simdMontMul8h (u 23) (dup8x16 0x0260#16)) = vecStage8h 1 16 u 22 := by rw [← zeta_27]; rfl
theorem s5_f23 (u : Fin 32 → BitVec 128) : simdSub8h (u 22) (simdMontMul8h (u 23) (dup8x16 0x0260#16)) = vecStage8h 1 16 u 23 := by rw [← zeta_27]; rfl
theorem s5_f24 (u : Fin 32 → BitVec 128) : simdAdd8h (u 24) (simdMontMul8h (u 25) (dup8x16 0xf9fa#16)) = vecStage8h 1 16 u 24 := by rw [← zeta_28]; rfl
theorem s5_f25 (u : Fin 32 → BitVec 128) : simdSub8h (u 24) (simdMontMul8h (u 25) (dup8x16 0xf9fa#16)) = vecStage8h 1 16 u 25 := by rw [← zeta_28]; rfl
theorem s5_f26 (u : Fin 32 → BitVec 128) : simdAdd8h (u 26) (simdMontMul8h (u 27) (dup8x16 0x019b#16)) = vecStage8h 1 16 u 26 := by rw [← zeta_29]; rfl
theorem s5_f27 (u : Fin 32 → BitVec 128) : simdSub8h (u 26) (simdMontMul8h (u 27) (dup8x16 0x019b#16)) = vecStage8h 1 16 u 27 := by rw [← zeta_29]; rfl
theorem s5_f28 (u : Fin 32 → BitVec 128) : simdAdd8h (u 28) (simdMontMul8h (u 29) (dup8x16 0xff33#16)) = vecStage8h 1 16 u 28 := by rw [← zeta_30]; rfl
theorem s5_f29 (u : Fin 32 → BitVec 128) : simdSub8h (u 28) (simdMontMul8h (u 29) (dup8x16 0xff33#16)) = vecStage8h 1 16 u 29 := by rw [← zeta_30]; rfl
theorem s5_f30 (u : Fin 32 → BitVec 128) : simdAdd8h (u 30) (simdMontMul8h (u 31) (dup8x16 0xf9dd#16)) = vecStage8h 1 16 u 30 := by rw [← zeta_31]; rfl
theorem s5_f31 (u : Fin 32 → BitVec 128) : simdSub8h (u 30) (simdMontMul8h (u 31) (dup8x16 0xf9dd#16)) = vecStage8h 1 16 u 31 := by rw [← zeta_31]; rfl

/-! ## 3. Shared Midpoint State at `+0x4334` (`sHat`) / `+0x5b48` (`eHat`) -/

@[expose] def cut4334Simd (s2 s3 : Fin 32 → BitVec 128) : SimdRegs where
  v0  := simdMul8h (s2 22) (dup8x16 0x6e1f#16)
  v1  := simdSshr8h (simdSqdmulh8h (simdMul8h (s2 15) (dup8x16 0xcf8e#16)) (dup8x16 0x0d01#16)) 1
  v2  := simdMontMul8h (s2 14) (dup8x16 0x058e#16)
  v3  := simdMontMul8h (s2 15) (dup8x16 0x058e#16)
  v4  := dup8x16 0xae55#16
  v5  := simdSqdmulh8h (s2 23) (dup8x16 0x011f#16)
  v6  := simdSshr8h (simdSqdmulh8h (s2 21) (dup8x16 0x011f#16)) 1
  v7  := s2 10
  v8  := s2 17
  v9  := simdSshr8h (simdSqdmulh8h (s2 20) (dup8x16 0x011f#16)) 1
  v10 := s3 4
  v11 := s2 29
  v12 := s2 19
  v13 := s3 5
  v14 := s2 16
  v15 := s2 28
  v16 := s3 13
  v17 := dup8x16 0x0d01#16
  v18 := simdMontMul8h (s2 13) (dup8x16 0x058e#16)
  v19 := simdSqdmulh8h (s2 22) (dup8x16 0x011f#16)
  v20 := s3 0
  v21 := s3 2
  v22 := s2 23
  v23 := s3 6
  v24 := s3 7
  v25 := dup8x16 0x6e1f#16
  v26 := s3 3
  v27 := s3 9
  v28 := simdSshr8h (simdSqdmulh8h (simdMul8h (s2 21) (dup8x16 0x6e1f#16)) (dup8x16 0x0d01#16)) 1
  v29 := s3 8
  v30 := simdSshr8h (simdSqdmulh8h (simdMul8h (s2 20) (dup8x16 0x6e1f#16)) (dup8x16 0x0d01#16)) 1
  v31 := s3 1

@[expose] def cut4334Scratch23 (s23 s1 s2 s3 : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 :=
  fun k =>
    match k.val with
    | 7  => s2 2
    | 8  => s2 18
    | 9  => s2 8
    | 10 => s2 31
    | 11 => s2 9
    | 12 => s2 30
    | 13 => s2 11
    | 14 => s1 22
    | 15 => s3 12
    | 16 => s1 23
    | 17 => s2 10
    | 18 => s2 27
    | 20 => s2 26
    | 21 => s2 24
    | 22 => s2 25
    | _  => s23 k

/-! ## 4. Stage 4, Stage 2, & Barrett Pair / Top-Level Bridges -/

theorem vecStage4_pair_eq (v : Fin 32 → BitVec 128) {b : Nat} (hb : b < 16) :
    nttLayer4VecPair (v ⟨2 * b, by omega⟩) (v ⟨2 * b + 1, by omega⟩) (32 + 2 * b) =
      (vecStage4 v ⟨2 * b, by omega⟩, vecStage4 v ⟨2 * b + 1, by omega⟩) := by
  dsimp only [vecStage4]
  have hd0 : (2 * b) / 2 = b := by omega
  have hm0 : (2 * b) % 2 = 0 := by omega
  have hd1 : (2 * b + 1) / 2 = b := by omega
  have hm1 : ¬ ((2 * b + 1) % 2 = 0) := by omega
  simp only [hd0, hm0, hd1, hm1, ↓reduceIte]

theorem vecStage2_pair_eq (v : Fin 32 → BitVec 128) {b : Nat} (hb : b < 16) :
    nttLayer2VecPair (v ⟨2 * b, by omega⟩) (v ⟨2 * b + 1, by omega⟩) (64 + 4 * b) =
      (vecStage2 v ⟨2 * b, by omega⟩, vecStage2 v ⟨2 * b + 1, by omega⟩) := by
  dsimp only [vecStage2]
  have hd0 : (2 * b) / 2 = b := by omega
  have hm0 : (2 * b) % 2 = 0 := by omega
  have hd1 : (2 * b + 1) / 2 = b := by omega
  have hm1 : ¬ ((2 * b + 1) % 2 = 0) := by omega
  simp only [hd0, hm0, hd1, hm1, ↓reduceIte]

theorem simdBarrett_mla_lit_eq (u : BitVec 128) :
    simdMla8h u
      (simdSshr8h
        (simdAdd8h (simdSqdmulh8h u (dup8x16 0x4ebf#16))
          0x04000400040004000400040004000400#128)
        11)
      0xf2fff2fff2fff2fff2fff2fff2fff2ff#128 =
    simdBarrett8h u := by
  rw [dup_movi_0400, dup_movi_f2ff]
  exact simdBarrett_mla_eq u

theorem poly32Bytes_nttBinom_cbd2 (bs : List (BitVec 8)) :
    poly32Bytes (vecBarrett (vecStage2 (vecStage4 (vecBinomAfter8 (PolyVec128 (neonCbd2Poly16 bs)))))) =
      poly32Bytes (PolyVec128 (neonPolyNttBinomial16 (neonCbd2Poly16 bs))) := by
  have hsize : (neonCbd2Poly16 bs).size = 256 := by simp [neonCbd2Poly16]
  change poly32Bytes (vecPolyNttBinom (PolyVec128 (neonCbd2Poly16 bs))) = _
  rw [← polyVec128_vec128ToPoly16 (vecPolyNttBinom (PolyVec128 (neonCbd2Poly16 bs))),
      vecPolyNttBinom_eq hsize]

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure
