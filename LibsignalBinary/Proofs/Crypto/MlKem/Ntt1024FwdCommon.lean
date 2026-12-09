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
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon -- proof-setup: allow-public-import

/-!
# Shared Forward NTT Slot & Butterfly Rewrite Helpers (`Ntt1024FwdCommon`)

Provides unconditional ground rewrite rules (`montPre_01..31`, `layer4_fst_0..15`, `layer4_snd_0..15`,
`layer2_fst_0..15`, `layer2_snd_0..15`), `zetaTreeNttBytes` slot decomposition (`ptsTo_zetaTreeNtt_slots`),
`step_seg_add_x17_lsl9`, and `finish_poly32_out` shared across `Ntt1024FwdBinom*` and `Ntt1024FwdGen*`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdCommon

open Arm64 (leBytes32 leBytes64 leBytes128 word32OfBytesLE word64OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp Reaches regsOwn MachineRegs ptsTo ptsTo_append
  sepConj_assoc sepConj_comm sepConj_left_comm
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane64 dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdSqdmulh8h simdSshr8h
  simdTbl16b simdTrn1_4s simdTrn2_4s
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (
  montZetaAt zetaTableAt zetasTimesMontgomeryR_getD zetaTableAt_eq_zetasTimesMontgomeryR
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  simdMontMul8h nttLayer4VecPair nttLayer2VecPair
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  zetaAtom step_seg_pure simdZip1_2d simdZip2_2d simdIns64
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase (
  poly32Bytes vecStage4 vecStage2 simdAdd8h_comm simdMontMulPre_eq nttLayer4_neon_eq nttLayer2_neon_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot0 (zetaTreeNttBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem (
  evalPure_add_reg64 polySlot8 zetaSlot4_32 ptsTo_tree4_32 zetaSlot4_64 ptsTo_tree4_64
  slots16 reaches_with_slots16 reaches_restore_slots16
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon (
  ptsTo_poly32_slots ptsTo_fold_poly32_tail
)

/-! ## 1. Oriented `simdAdd8h` & Ground `montPre_01..31` Rewrite Rules -/

theorem trunc16_bv64_ofNat (n : Nat) :
    BitVec.truncate 16 (BitVec.ofNat 64 n) = BitVec.ofNat 16 (n % 65536) := by
  apply BitVec.eq_of_toNat_eq; simp

theorem simdAdd8h_mont_left (b z a : BitVec 128) :
    simdAdd8h (simdMontMul8h b z) a = simdAdd8h a (simdMontMul8h b z) :=
  simdAdd8h_comm _ _

theorem simdAdd8h_f9c0_left (b a : BitVec 128) :
    simdAdd8h (simdMul8h b (dup8x16 0xf9c0#16)) a = simdAdd8h a (simdMul8h b (dup8x16 0xf9c0#16)) :=
  simdAdd8h_comm _ _

theorem simdMontMulPre_zeta {k : Nat} {z cPre : BitVec 16} (b : BitVec 128)
    (hk : k < 128 := by decide) (hc : cPre = z * 0xf301#16 := by rfl)
    (hz : montZetaAt k = z := by decide +kernel) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 z)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 cPre)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt k)) := by
  rw [simdMontMulPre_eq hc, ← hz, ← zetasTimesMontgomeryR_getD hk,
      ← zetaTableAt_eq_zetasTimesMontgomeryR hk]

theorem montPre_01 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0xfd0a#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x7b0a#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 1)) := simdMontMulPre_zeta (k := 1) b
theorem montPre_02 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0xfe99#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x3999#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 2)) := simdMontMulPre_zeta (k := 2) b
theorem montPre_03 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0xfa13#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x0313#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 3)) := simdMontMulPre_zeta (k := 3) b
theorem montPre_04 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x05d5#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x34d5#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 4)) := simdMontMulPre_zeta (k := 4) b
theorem montPre_05 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x058e#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0xcf8e#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 5)) := simdMontMulPre_zeta (k := 5) b
theorem montPre_06 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x011f#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x6e1f#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 6)) := simdMontMulPre_zeta (k := 6) b
theorem montPre_07 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x00ca#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0xbeca#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 7)) := simdMontMulPre_zeta (k := 7) b
theorem montPre_08 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0xff55#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0xae55#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 8)) := simdMontMulPre_zeta (k := 8) b
theorem montPre_09 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x026e#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x6c6e#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 9)) := simdMontMulPre_zeta (k := 9) b
theorem montPre_10 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x0629#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0xf129#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 10)) := simdMontMulPre_zeta (k := 10) b
theorem montPre_11 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x00b6#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0xc2b6#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 11)) := simdMontMulPre_zeta (k := 11) b
theorem montPre_12 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x03c2#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x29c2#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 12)) := simdMontMulPre_zeta (k := 12) b
theorem montPre_13 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0xfb4e#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x054e#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 13)) := simdMontMulPre_zeta (k := 13) b
theorem montPre_14 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0xfa3e#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0xd43e#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 14)) := simdMontMulPre_zeta (k := 14) b
theorem montPre_15 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x05bc#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x79bc#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 15)) := simdMontMulPre_zeta (k := 15) b
theorem montPre_16 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x023d#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0xe93d#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 16)) := simdMontMulPre_zeta (k := 16) b
theorem montPre_17 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0xfad3#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x43d3#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 17)) := simdMontMulPre_zeta (k := 17) b
theorem montPre_18 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x0108#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x9908#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 18)) := simdMontMulPre_zeta (k := 18) b
theorem montPre_19 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x017f#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x8e7f#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 19)) := simdMontMulPre_zeta (k := 19) b
theorem montPre_20 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0xfcc3#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x15c3#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 20)) := simdMontMulPre_zeta (k := 20) b
theorem montPre_21 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x05b2#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0xfbb2#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 21)) := simdMontMulPre_zeta (k := 21) b
theorem montPre_22 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0xf9be#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x53be#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 22)) := simdMontMulPre_zeta (k := 22) b
theorem montPre_23 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0xff7e#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x997e#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 23)) := simdMontMulPre_zeta (k := 23) b
theorem montPre_24 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0xfd57#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x9257#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 24)) := simdMontMulPre_zeta (k := 24) b
theorem montPre_25 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x03f9#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x5ef9#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 25)) := simdMontMulPre_zeta (k := 25) b
theorem montPre_26 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x02dc#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0xd6dc#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 26)) := simdMontMulPre_zeta (k := 26) b
theorem montPre_27 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x0260#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x2260#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 27)) := simdMontMulPre_zeta (k := 27) b
theorem montPre_28 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0xf9fa#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x47fa#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 28)) := simdMontMulPre_zeta (k := 28) b
theorem montPre_29 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0x019b#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x229b#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 29)) := simdMontMulPre_zeta (k := 29) b
theorem montPre_30 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0xff33#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0x6833#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 30)) := simdMontMulPre_zeta (k := 30) b
theorem montPre_31 (b : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h b (dup8x16 0xf9dd#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h b (dup8x16 0xc0dd#16)) (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h b (dup8x16 (zetaTableAt 31)) := simdMontMulPre_zeta (k := 31) b

/-! ## 2. Ground `len = 4` (`b = 0..15`) & `len = 2` (`b = 0..15`) Pair Step Lemmas -/

theorem layer4_pair_step {b : Nat} {zLit128 : BitVec 128}
    (hb : b < 16)
    (hz : (word32OfBytesLE zetaAtom.bytes (64 + 4 * b)).zeroExtend 128 = zLit128)
    (f : Fin 32 → BitVec 128) :
    let vLo := f ⟨2 * b, by omega⟩
    let vHi := f ⟨2 * b + 1, by omega⟩
    let a := simdZip1_2d vLo vHi
    let bVec := simdZip2_2d vLo vHi
    let zVec := simdTbl16b zLit128 0x03020302030203020100010001000100#128
    let t := simdSub8h (simdSshr8h (simdSqdmulh8h bVec zVec) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h bVec (dup8x16 0xf301#16)) zVec)
        (dup8x16 0x0d01#16)) 1)
    let a' := simdAdd8h t a
    let b' := simdSub8h a t
    (simdIns64 a' 1 (lane64 b' 0), simdZip2_2d a' b') =
      (vecStage4 f ⟨2 * b, by omega⟩, vecStage4 f ⟨2 * b + 1, by omega⟩) := by
  dsimp only
  rw [← hz, nttLayer4_neon_eq hb]
  unfold vecStage4
  have hd0 : (2 * b) / 2 = b := by omega
  have hm0 : (2 * b) % 2 = 0 := by omega
  have hd1 : (2 * b + 1) / 2 = b := by omega
  have hm1 : ¬ ((2 * b + 1) % 2 = 0) := by omega
  simp only [hd0, hm0, hd1, hm1, ↓reduceIte]

theorem layer2_pair_step {b : Nat} {zLit128 : BitVec 128}
    (hb : b < 16)
    (hz : (word64OfBytesLE zetaAtom.bytes (128 + 8 * b)).zeroExtend 128 = zLit128)
    (f : Fin 32 → BitVec 128) :
    let vLo := f ⟨2 * b, by omega⟩
    let vHi := f ⟨2 * b + 1, by omega⟩
    let a := simdTrn1_4s vLo vHi
    let bVec := simdTrn2_4s vLo vHi
    let zVec := simdTbl16b zLit128 0x07060706030203020504050401000100#128
    let t := simdSub8h (simdSshr8h (simdSqdmulh8h bVec zVec) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h bVec (dup8x16 0xf301#16)) zVec)
        (dup8x16 0x0d01#16)) 1)
    let b' := simdSub8h a t
    let a' := simdAdd8h t a
    (simdTrn1_4s a' b', simdTrn2_4s a' b') =
      (vecStage2 f ⟨2 * b, by omega⟩, vecStage2 f ⟨2 * b + 1, by omega⟩) := by
  dsimp only
  rw [← hz, nttLayer2_neon_eq hb]
  unfold vecStage2
  have hd0 : (2 * b) / 2 = b := by omega
  have hm0 : (2 * b) % 2 = 0 := by omega
  have hd1 : (2 * b + 1) / 2 = b := by omega
  have hm1 : ¬ ((2 * b + 1) % 2 = 0) := by omega
  simp only [hd0, hm0, hd1, hm1, ↓reduceIte]

/-! ## 3. `zetaTreeNttBytes` Slot Decomposition (`4 × zetaSlot4_32` + `4 × zetaSlot4_64`) -/

@[expose] def zetaNttHead64Bytes : List (BitVec 8) :=
  (leBytes128 0x00ca011f058e05d5fa13fe99fd0afbec#128 ++
   leBytes128 0x05bcfa3efb4e03c200b60629026eff55#128) ++
  (leBytes128 0xff7ef9be05b2fcc3017f0108fad3023d#128 ++
   leBytes128 0xf9ddff33019bf9fa026002dc03f9fd57#128)

private def z4Q0 : List (BitVec 8) :=
  (leBytes32 0x028c04c7#32 ++ leBytes32 0x03f7fdd8#32) ++
  (leBytes32 0x05d3faf3#32 ++ leBytes32 0xf9f8fee6#32)
private def z4Q1 : List (BitVec 8) :=
  (leBytes32 0xfff80204#32 ++ leBytes32 0xfd66fec0#32) ++
  (leBytes32 0xfb76f9ae#32 ++ leBytes32 0x05bd007e#32)
private def z4Q2 : List (BitVec 8) :=
  (leBytes32 0xffa6fcab#32 ++ leBytes32 0x033efef1#32) ++
  (leBytes32 0xfa73006b#32 ++ leBytes32 0xfc49ff09#32)
private def z4Q3 : List (BitVec 8) :=
  (leBytes32 0x03c1fe72#32 ++ leBytes32 0xfd2bfa1c#32) ++
  (leBytes32 0xfbd701c0#32 ++ leBytes32 0xfb0502a5#32)
private def z2Q0 : List (BitVec 8) :=
  (leBytes64 0x034b022b01aefbb1#64 ++ leBytes64 0x0069060e0367fb1d#64) ++
  (leBytes64 0xff1500b1024b01a6#64 ++ leBytes64 0x06750626fe34fedd#64)
private def z2Q1 : List (BitVec 8) :=
  (leBytes64 0xff6d0487030aff0a#64 ++ leBytes64 0x045ffda605cbfcf7#64) ++
  (leBytes64 0x015dfc980284f9ca#64 ++ leBytes64 0xffb5ff64014901a2#64)
private def z2Q2 : List (BitVec 8) :=
  (leBytes64 0x0262025b04490331#64 ++ leBytes64 0x0180fa47fafb052a#64) ++
  (leBytes64 0xfac904c2ff78fb41#64 ++ leBytes64 0xf985fb5d00dcfc96#64)
private def z2Q3 : List (BitVec 8) :=
  (leBytes64 0x031afb02fa06fb5f#64 ++ leBytes64 0x01defc9afcaafa1a#64) ++
  (leBytes64 0x03df03e4feccff94#64 ++ leBytes64 0x065c05f2fa4c03be#64)

@[expose] def zetaNttSlots (zb : BitVec 64) : SepProp :=
  ptsTo zb .discarded zetaNttHead64Bytes ∗
  zetaSlot4_32 (zb + 0x40#64) .discarded 0x028c04c7#32 0x03f7fdd8#32 0x05d3faf3#32 0xf9f8fee6#32 ∗
  zetaSlot4_32 (zb + 0x50#64) .discarded 0xfff80204#32 0xfd66fec0#32 0xfb76f9ae#32 0x05bd007e#32 ∗
  zetaSlot4_32 (zb + 0x60#64) .discarded 0xffa6fcab#32 0x033efef1#32 0xfa73006b#32 0xfc49ff09#32 ∗
  zetaSlot4_32 (zb + 0x70#64) .discarded 0x03c1fe72#32 0xfd2bfa1c#32 0xfbd701c0#32 0xfb0502a5#32 ∗
  zetaSlot4_64 (zb + 0x80#64) .discarded
    0x034b022b01aefbb1#64 0x0069060e0367fb1d#64 0xff1500b1024b01a6#64 0x06750626fe34fedd#64 ∗
  zetaSlot4_64 (zb + 0xa0#64) .discarded
    0xff6d0487030aff0a#64 0x045ffda605cbfcf7#64 0x015dfc980284f9ca#64 0xffb5ff64014901a2#64 ∗
  zetaSlot4_64 (zb + 0xc0#64) .discarded
    0x0262025b04490331#64 0x0180fa47fafb052a#64 0xfac904c2ff78fb41#64 0xf985fb5d00dcfc96#64 ∗
  zetaSlot4_64 (zb + 0xe0#64) .discarded
    0x031afb02fa06fb5f#64 0x01defc9afcaafa1a#64 0x03df03e4feccff94#64 0x065c05f2fa4c03be#64

theorem ptsTo_zetaTreeNtt_slots (zb : BitVec 64) :
    ptsTo zb .discarded zetaTreeNttBytes = zetaNttSlots zb := by
  have hh : zetaNttHead64Bytes.length = 0x40 := rfl
  have h40 : z4Q0.length = 0x10 := rfl; have h41 : z4Q1.length = 0x10 := rfl
  have h42 : z4Q2.length = 0x10 := rfl; have h43 : z4Q3.length = 0x10 := rfl
  have h20 : z2Q0.length = 0x20 := rfl; have h21 : z2Q1.length = 0x20 := rfl
  have h22 : z2Q2.length = 0x20 := rfl; have h23 : z2Q3.length = 0x20 := rfl
  have h401 : (z4Q0 ++ z4Q1).length = 0x20 := by rw [List.length_append, h40, h41]
  have h423 : (z4Q2 ++ z4Q3).length = 0x20 := by rw [List.length_append, h42, h43]
  have h4all : ((z4Q0 ++ z4Q1) ++ (z4Q2 ++ z4Q3)).length = 0x40 := by
    rw [List.length_append, h401, h423]
  have hlo : (zetaNttHead64Bytes ++ ((z4Q0 ++ z4Q1) ++ (z4Q2 ++ z4Q3))).length = 0x80 := by
    rw [List.length_append, hh, h4all]
  have h201 : (z2Q0 ++ z2Q1).length = 0x40 := by rw [List.length_append, h20, h21]
  have h223 : (z2Q2 ++ z2Q3).length = 0x40 := by rw [List.length_append, h22, h23]
  have hhi : ((z2Q0 ++ z2Q1) ++ (z2Q2 ++ z2Q3)).length = 0x80 := by
    rw [List.length_append, h201, h223]
  change ptsTo zb .discarded
    ((zetaNttHead64Bytes ++ ((z4Q0 ++ z4Q1) ++ (z4Q2 ++ z4Q3))) ++
     ((z2Q0 ++ z2Q1) ++ (z2Q2 ++ z2Q3))) = _
  rw [ptsTo_append (by rw [hlo, hhi]; decide), hlo,
      ptsTo_append (by rw [hh, h4all]; decide), hh,
      ptsTo_append (by rw [h401, h423]; decide), h401,
      ptsTo_append (by rw [h40, h41]; decide), h40,
      ptsTo_append (by rw [h42, h43]; decide), h42,
      ptsTo_append (by rw [h201, h223]; decide), h201,
      ptsTo_append (by rw [h20, h21]; decide), h20,
      ptsTo_append (by rw [h22, h23]; decide), h22]
  dsimp only [z4Q0, z4Q1, z4Q2, z4Q3, z2Q0, z2Q1, z2Q2, z2Q3]
  rw [ptsTo_tree4_32, ptsTo_tree4_32, ptsTo_tree4_32, ptsTo_tree4_32,
      ptsTo_tree4_64, ptsTo_tree4_64, ptsTo_tree4_64, ptsTo_tree4_64]
  have h50 : (zb + 0x40#64) + 0x10#64 = zb + 0x50#64 := by rw [BitVec.add_assoc]; rfl
  have h60 : (zb + 0x40#64) + 0x20#64 = zb + 0x60#64 := by rw [BitVec.add_assoc]; rfl
  have h70 : (zb + 0x60#64) + 0x10#64 = zb + 0x70#64 := by rw [BitVec.add_assoc]; rfl
  have ha0 : (zb + 0x80#64) + 0x20#64 = zb + 0xa0#64 := by rw [BitVec.add_assoc]; rfl
  have hc0 : (zb + 0x80#64) + 0x40#64 = zb + 0xc0#64 := by rw [BitVec.add_assoc]; rfl
  have he0 : (zb + 0xc0#64) + 0x20#64 = zb + 0xe0#64 := by rw [BitVec.add_assoc]; rfl
  rw [h50, h60, h70, ha0, hc0, he0]; unfold zetaNttSlots; sep_perm

/-! ## 4. `step_seg_add_x17_lsl9` & `finish_poly32_out` Combinators -/

theorem step_seg_add_x17_lsl9 {onExit : ProcessOutcome → Prop} {R : SepProp}
    {atom : AtomSep.ObjLink.CodeAtom} {pl : LinkPlacement} {len off off4 : Nat}
    {rb : MachineRegs} {outPtr : BitVec 64} {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = [])
    (hal : Nat.max atom.align 4 % 4 = 0)
    (hout : rb.x9 + (rb.x17 <<< 9) = outPtr)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4)
      (CodeAtomLoaded atom pl ∗ regsOwn { rb with x17 := outPtr } ∗ R) post)
    (hoff_al : off % 4 = 0 := by decide) (hoff_bnd : off + 4 ≤ len := by decide)
    (hoff4 : off + 4 = off4 := by rfl)
    (hw : word32OfBytesLE atom.bytes off = 0x8b112531#32 := by decide +kernel) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ R) post := by
  have hdec : Arm64.decode 0x8b112531#32 =
      some (.addSubShift .W64 .ADD (.gpr 17#5) (.gpr 9#5) (.gpr 17#5) .LSL 9) := by decide +kernel
  have hsh : rb.readReg64 (.gpr 9#5) + Arm64.shift64 (rb.readReg64 (.gpr 17#5)) .LSL 9 = outPtr :=
    hout
  have hwr : rb.writeReg64 (.gpr 17#5) outPtr = { rb with x17 := outPtr } := by cases rb; rfl
  exact step_seg_pure hlen hnorel hal hoff_al hoff_bnd hoff4 hw hdec
    (hwr ▸ evalPure_add_reg64 _ _ _ _ 9 rb hsh) hcont

theorem finish_poly32_out {onExit : ProcessOutcome → Prop} {pc outAddr : BitVec 64}
    {g : Fin 32 → BitVec 128}
    {cSub reg R : SepProp} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (cSub ∗ reg ∗ ptsTo outAddr .full (poly32Bytes g) ∗ R) post) :
    Reaches onExit pc
      (cSub ∗ reg ∗
       polySlot8 outAddr .full (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7) ∗
       polySlot8 (outAddr + 0x80#64) .full (g 8) (g 9) (g 10) (g 11) (g 12) (g 13) (g 14) (g 15) ∗
       polySlot8 (outAddr + 0x100#64) .full (g 16) (g 17) (g 18) (g 19) (g 20) (g 21) (g 22) (g 23) ∗
       polySlot8 (outAddr + 0x180#64) .full (g 24) (g 25) (g 26) (g 27) (g 28) (g 29) (g 30) (g 31) ∗
       R) post := by
  rw [ptsTo_fold_poly32_tail]; exact hcont

theorem finish_poly32_out_eq {onExit : ProcessOutcome → Prop} {pc outAddr : BitVec 64}
    (g gExp : Fin 32 → BitVec 128) (hg : g = gExp)
    {cSub reg R : SepProp} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (cSub ∗ reg ∗ ptsTo outAddr .full (poly32Bytes g) ∗ R) post) :
    Reaches onExit pc
      (cSub ∗ reg ∗
       polySlot8 outAddr .full (gExp 0) (gExp 1) (gExp 2) (gExp 3) (gExp 4) (gExp 5) (gExp 6) (gExp 7) ∗
       polySlot8 (outAddr + 0x80#64) .full (gExp 8) (gExp 9) (gExp 10) (gExp 11) (gExp 12) (gExp 13) (gExp 14) (gExp 15) ∗
       polySlot8 (outAddr + 0x100#64) .full (gExp 16) (gExp 17) (gExp 18) (gExp 19) (gExp 20) (gExp 21) (gExp 22) (gExp 23) ∗
       polySlot8 (outAddr + 0x180#64) .full (gExp 24) (gExp 25) (gExp 26) (gExp 27) (gExp 28) (gExp 29) (gExp 30) (gExp 31) ∗
       R) post := by
  subst hg; exact finish_poly32_out hcont

theorem finish_poly32_out_via {onExit : ProcessOutcome → Prop} {pc outAddr : BitVec 64}
    {a00 a01 a02 a03 a04 a05 a06 a07 a08 a09 a10 a11 a12 a13 a14 a15
     a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 : BitVec 128}
    (g gExp : Fin 32 → BitVec 128) (hg : g = gExp)
    {cSub reg R : SepProp} {post : BitVec 64 → SepProp}
    (heq :
      (polySlot8 outAddr .full a00 a01 a02 a03 a04 a05 a06 a07 ∗
       polySlot8 (outAddr + 0x80#64) .full a08 a09 a10 a11 a12 a13 a14 a15 ∗
       polySlot8 (outAddr + 0x100#64) .full a16 a17 a18 a19 a20 a21 a22 a23 ∗
       polySlot8 (outAddr + 0x180#64) .full a24 a25 a26 a27 a28 a29 a30 a31) =
      (polySlot8 outAddr .full (gExp 0) (gExp 1) (gExp 2) (gExp 3) (gExp 4) (gExp 5) (gExp 6) (gExp 7) ∗
       polySlot8 (outAddr + 0x80#64) .full (gExp 8) (gExp 9) (gExp 10) (gExp 11) (gExp 12) (gExp 13) (gExp 14) (gExp 15) ∗
       polySlot8 (outAddr + 0x100#64) .full (gExp 16) (gExp 17) (gExp 18) (gExp 19) (gExp 20) (gExp 21) (gExp 22) (gExp 23) ∗
       polySlot8 (outAddr + 0x180#64) .full (gExp 24) (gExp 25) (gExp 26) (gExp 27) (gExp 28) (gExp 29) (gExp 30) (gExp 31)))
    (hcont : Reaches onExit pc (cSub ∗ reg ∗ ptsTo outAddr .full (poly32Bytes g) ∗ R) post) :
    Reaches onExit pc
      (cSub ∗ reg ∗
       polySlot8 outAddr .full a00 a01 a02 a03 a04 a05 a06 a07 ∗
       polySlot8 (outAddr + 0x80#64) .full a08 a09 a10 a11 a12 a13 a14 a15 ∗
       polySlot8 (outAddr + 0x100#64) .full a16 a17 a18 a19 a20 a21 a22 a23 ∗
       polySlot8 (outAddr + 0x180#64) .full a24 a25 a26 a27 a28 a29 a30 a31 ∗
       R) post := by
  have hre :
      (cSub ∗ reg ∗
       polySlot8 outAddr .full a00 a01 a02 a03 a04 a05 a06 a07 ∗
       polySlot8 (outAddr + 0x80#64) .full a08 a09 a10 a11 a12 a13 a14 a15 ∗
       polySlot8 (outAddr + 0x100#64) .full a16 a17 a18 a19 a20 a21 a22 a23 ∗
       polySlot8 (outAddr + 0x180#64) .full a24 a25 a26 a27 a28 a29 a30 a31 ∗ R) =
      (cSub ∗ reg ∗
       (polySlot8 outAddr .full a00 a01 a02 a03 a04 a05 a06 a07 ∗
        polySlot8 (outAddr + 0x80#64) .full a08 a09 a10 a11 a12 a13 a14 a15 ∗
        polySlot8 (outAddr + 0x100#64) .full a16 a17 a18 a19 a20 a21 a22 a23 ∗
        polySlot8 (outAddr + 0x180#64) .full a24 a25 a26 a27 a28 a29 a30 a31) ∗ R) := by
    simp only [sepConj_assoc]
  rw [hre, heq]
  simp only [sepConj_assoc]
  exact finish_poly32_out_eq g gExp hg hcont

theorem fin32_val_ofNat (n : Nat) :
    (OfNat.ofNat n : Fin 32).val = n % 32 := rfl

theorem fin32_mk_ofNat (n : Nat) (h : n < 32) :
    (⟨n, h⟩ : Fin 32) = (OfNat.ofNat n : Fin 32) := by
  ext; exact (Nat.mod_eq_of_lt h).symm

theorem finish_stage32_out {onExit : ProcessOutcome → Prop} {pc outAddr : BitVec 64}
    {v00 v01 v02 v03 v04 v05 v06 v07 v08 v09 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    (g : Fin 32 → BitVec 128)
    (h00 : (v00, v01) = (g 0, g 1)) (h01 : (v02, v03) = (g 2, g 3))
    (h02 : (v04, v05) = (g 4, g 5)) (h03 : (v06, v07) = (g 6, g 7))
    (h04 : (v08, v09) = (g 8, g 9)) (h05 : (v10, v11) = (g 10, g 11))
    (h06 : (v12, v13) = (g 12, g 13)) (h07 : (v14, v15) = (g 14, g 15))
    (h08 : (v16, v17) = (g 16, g 17)) (h09 : (v18, v19) = (g 18, g 19))
    (h10 : (v20, v21) = (g 20, g 21)) (h11 : (v22, v23) = (g 22, g 23))
    (h12 : (v24, v25) = (g 24, g 25)) (h13 : (v26, v27) = (g 26, g 27))
    (h14 : (v28, v29) = (g 28, g 29)) (h15 : (v30, v31) = (g 30, g 31))
    {cSub reg R : SepProp} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (cSub ∗ reg ∗ ptsTo outAddr .full (poly32Bytes g) ∗ R) post) :
    Reaches onExit pc
      (cSub ∗ reg ∗
       polySlot8 outAddr .full v00 v01 v02 v03 v04 v05 v06 v07 ∗
       polySlot8 (outAddr + 0x80#64) .full v08 v09 v10 v11 v12 v13 v14 v15 ∗
       polySlot8 (outAddr + 0x100#64) .full v16 v17 v18 v19 v20 v21 v22 v23 ∗
       polySlot8 (outAddr + 0x180#64) .full v24 v25 v26 v27 v28 v29 v30 v31 ∗ R) post := by
  cases h00; cases h01; cases h02; cases h03
  cases h04; cases h05; cases h06; cases h07
  cases h08; cases h09; cases h10; cases h11
  cases h12; cases h13; cases h14; cases h15
  exact finish_poly32_out hcont

/-! ## 5. Right-Associated `sp`-Relative 16B Slot Prefix (`pts16Prefix`) -/

@[expose] def pts16Prefix (sp : BitVec 64) (off : Nat) (dq : Dfrac)
    (vs : List (BitVec 128)) (R : SepProp) : SepProp :=
  match vs with
  | [] => R
  | v :: vs' => ptsTo (sp + BitVec.ofNat 64 off) dq (leBytes128 v) ∗ pts16Prefix sp (off + 16) dq vs' R

theorem pts16Prefix_eq_slots16 (sp : BitVec 64) (off : Nat) (vs : List (BitVec 128)) (R : SepProp) :
    pts16Prefix sp off .full vs R = slots16 sp off vs ∗ R := by
  induction vs generalizing off with
  | nil => simp [pts16Prefix, slots16]
  | cons v vs ih =>
    dsimp only [pts16Prefix, slots16]
    rw [ih (off + 16), sepConj_assoc]

theorem reaches_with_pts16Prefix {onExit : ProcessOutcome → Prop}
    {pc sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (n off : Nat) (hbnd : off + 16 * n ≤ 2 ^ 64)
    (h : ∀ vs : List (BitVec 128), vs.length = n →
      Reaches onExit pc (pts16Prefix sp off .full vs R) post) :
    Reaches onExit pc (AtomSep.ptsToUninit (sp + BitVec.ofNat 64 off) (16 * n) ∗ R) post := by
  refine reaches_with_slots16 n off hbnd fun vs hvs => ?_
  rw [← pts16Prefix_eq_slots16]
  exact h vs hvs

theorem reaches_restore_pts16Prefix {onExit : ProcessOutcome → Prop}
    {pc sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (n off : Nat) (vs : List (BitVec 128))
    (h : Reaches onExit pc (AtomSep.ptsToUninit (sp + BitVec.ofNat 64 off) (16 * n) ∗ R) post)
    (hlen : vs.length = n := by rfl)
    (hbnd : off + 16 * n ≤ 2 ^ 64 := by decide) :
    Reaches onExit pc (pts16Prefix sp off .full vs R) post := by
  subst hlen; rw [pts16Prefix_eq_slots16]
  exact reaches_restore_slots16 off vs hbnd h

theorem pts16Prefix_append (sp : BitVec 64) (off : Nat) (dq : Dfrac)
    (xs ys : List (BitVec 128)) (R : SepProp) :
    pts16Prefix sp off dq (xs ++ ys) R =
      pts16Prefix sp off dq xs (pts16Prefix sp (off + 16 * xs.length) dq ys R) := by
  induction xs generalizing off with
  | nil => simp [pts16Prefix]
  | cons x xs ih =>
    dsimp only [List.cons_append, pts16Prefix, List.length_cons]
    have hadd : off + 16 + 16 * xs.length = off + 16 * (xs.length + 1) := by omega
    rw [ih (off + 16), hadd]

theorem polySlot8_sp_eq (sp : BitVec 64) (off : Nat) (dq : Dfrac)
    (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 128) (R : SepProp) :
    polySlot8 (sp + BitVec.ofNat 64 off) dq v0 v1 v2 v3 v4 v5 v6 v7 ∗ R =
      pts16Prefix sp off dq [v0, v1, v2, v3, v4, v5, v6, v7] R := by
  dsimp only [polySlot8, pts16Prefix]
  have h1 : (sp + BitVec.ofNat 64 off) + 0x10#64 = sp + BitVec.ofNat 64 (off + 16) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h2 : (sp + BitVec.ofNat 64 off) + 0x20#64 = sp + BitVec.ofNat 64 (off + 32) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h3 : (sp + BitVec.ofNat 64 off) + 0x30#64 = sp + BitVec.ofNat 64 (off + 48) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h4 : (sp + BitVec.ofNat 64 off) + 0x40#64 = sp + BitVec.ofNat 64 (off + 64) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h5 : (sp + BitVec.ofNat 64 off) + 0x50#64 = sp + BitVec.ofNat 64 (off + 80) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h6 : (sp + BitVec.ofNat 64 off) + 0x60#64 = sp + BitVec.ofNat 64 (off + 96) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h7 : (sp + BitVec.ofNat 64 off) + 0x70#64 = sp + BitVec.ofNat 64 (off + 112) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha2 : off + 16 + 16 = off + 32 := by omega
  have ha3 : off + 16 + 16 + 16 = off + 48 := by omega
  have ha4 : off + 16 + 16 + 16 + 16 = off + 64 := by omega
  have ha5 : off + 16 + 16 + 16 + 16 + 16 = off + 80 := by omega
  have ha6 : off + 16 + 16 + 16 + 16 + 16 + 16 = off + 96 := by omega
  have ha7 : off + 16 + 16 + 16 + 16 + 16 + 16 + 16 = off + 112 := by omega
  rw [h1, h2, h3, h4, h5, h6, h7, ha2, ha3, ha4, ha5, ha6, ha7]
  simp only [sepConj_assoc]

@[expose] def poly32List (f : Fin 32 → BitVec 128) : List (BitVec 128) :=
  [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7,
   f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15,
   f 16, f 17, f 18, f 19, f 20, f 21, f 22, f 23,
   f 24, f 25, f 26, f 27, f 28, f 29, f 30, f 31]

theorem ptsTo_sp_poly32_prefix (sp : BitVec 64) (off : Nat) (dq : Dfrac)
    (f : Fin 32 → BitVec 128) (R : SepProp) :
    ptsTo (sp + BitVec.ofNat 64 off) dq (poly32Bytes f) ∗ R =
      pts16Prefix sp off dq (poly32List f) R := by
  have hlist : poly32List f =
      [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7] ++
      ([f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15] ++
       ([f 16, f 17, f 18, f 19, f 20, f 21, f 22, f 23] ++
        [f 24, f 25, f 26, f 27, f 28, f 29, f 30, f 31])) := rfl
  have hq1 : (sp + BitVec.ofNat 64 off) + 0x80#64 = sp + BitVec.ofNat 64 (off + 128) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hq2 : (sp + BitVec.ofNat 64 off) + 0x100#64 = sp + BitVec.ofNat 64 (off + 256) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hq3 : (sp + BitVec.ofNat 64 off) + 0x180#64 = sp + BitVec.ofNat 64 (off + 384) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ptsTo_poly32_slots (sp + BitVec.ofNat 64 off), hq1, hq2, hq3,
      sepConj_assoc, sepConj_assoc, sepConj_assoc,
      polySlot8_sp_eq sp (off + 384), polySlot8_sp_eq sp (off + 256),
      polySlot8_sp_eq sp (off + 128), polySlot8_sp_eq sp off,
      hlist, pts16Prefix_append, pts16Prefix_append, pts16Prefix_append]
  dsimp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul]

theorem reaches_fold_sp_poly32 {onExit : ProcessOutcome → Prop}
    {pc sp : BitVec 64} {dq : Dfrac} {f : Fin 32 → BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp} (off : Nat)
    (h : Reaches onExit pc (ptsTo (sp + BitVec.ofNat 64 off) dq (poly32Bytes f) ∗ R) post) :
    Reaches onExit pc (pts16Prefix sp off dq (poly32List f) R) post := by
  rw [← ptsTo_sp_poly32_prefix]; exact h

theorem slots16_16_eq_polySlot8 (sp : BitVec 64) (off : Nat)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 : BitVec 128) (R : SepProp) :
    slots16 sp off [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] ∗ R =
      polySlot8 (sp + BitVec.ofNat 64 off) .full s0 s1 s2 s3 s4 s5 s6 s7 ∗
      (polySlot8 (sp + BitVec.ofNat 64 (off + 128)) .full s8 s9 s10 s11 s12 s13 s14 s15 ∗ R) := by
  have hl : [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] =
      [s0, s1, s2, s3, s4, s5, s6, s7] ++ [s8, s9, s10, s11, s12, s13, s14, s15] := rfl
  rw [← pts16Prefix_eq_slots16, hl, pts16Prefix_append,
      ← polySlot8_sp_eq, ← polySlot8_sp_eq]; rfl

theorem reaches_restore_polySlot8_16 {onExit : ProcessOutcome → Prop}
    {pc sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    {s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 : BitVec 128}
    (off : Nat)
    (h : Reaches onExit pc (AtomSep.ptsToUninit (sp + BitVec.ofNat 64 off) 256 ∗ R) post)
    (hbnd : off + 256 ≤ 2 ^ 64 := by decide) :
    Reaches onExit pc
      (polySlot8 (sp + BitVec.ofNat 64 off) .full s0 s1 s2 s3 s4 s5 s6 s7 ∗
       (polySlot8 (sp + BitVec.ofNat 64 (off + 128)) .full s8 s9 s10 s11 s12 s13 s14 s15 ∗ R))
      post := by
  rw [← slots16_16_eq_polySlot8]
  exact reaches_restore_slots16 off _ hbnd h

theorem slots16_18_eq_polySlot8 (sp : BitVec 64) (off : Nat)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 : BitVec 128) (R : SepProp) :
    slots16 sp off
        [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17] ∗ R =
      polySlot8 (sp + BitVec.ofNat 64 off) .full s0 s1 s2 s3 s4 s5 s6 s7 ∗
      (polySlot8 (sp + BitVec.ofNat 64 (off + 128)) .full s8 s9 s10 s11 s12 s13 s14 s15 ∗
       (ptsTo (sp + BitVec.ofNat 64 (off + 256)) .full (leBytes128 s16) ∗
        (ptsTo (sp + BitVec.ofNat 64 (off + 272)) .full (leBytes128 s17) ∗ R))) := by
  have hl : [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17] =
      [s0, s1, s2, s3, s4, s5, s6, s7] ++
      ([s8, s9, s10, s11, s12, s13, s14, s15] ++ [s16, s17]) := rfl
  rw [← pts16Prefix_eq_slots16, hl, pts16Prefix_append, pts16Prefix_append,
      ← polySlot8_sp_eq, ← polySlot8_sp_eq]
  dsimp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul, pts16Prefix]

theorem reaches_restore_polySlot8_18 {onExit : ProcessOutcome → Prop}
    {pc sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    {s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 : BitVec 128}
    (off : Nat)
    (h : Reaches onExit pc (AtomSep.ptsToUninit (sp + BitVec.ofNat 64 off) 288 ∗ R) post)
    (hbnd : off + 288 ≤ 2 ^ 64 := by decide) :
    Reaches onExit pc
      (polySlot8 (sp + BitVec.ofNat 64 off) .full s0 s1 s2 s3 s4 s5 s6 s7 ∗
       (polySlot8 (sp + BitVec.ofNat 64 (off + 128)) .full s8 s9 s10 s11 s12 s13 s14 s15 ∗
        (ptsTo (sp + BitVec.ofNat 64 (off + 256)) .full (leBytes128 s16) ∗
         (ptsTo (sp + BitVec.ofNat 64 (off + 272)) .full (leBytes128 s17) ∗ R))))
      post := by
  rw [← slots16_18_eq_polySlot8]
  exact reaches_restore_slots16 off _ hbnd h

/-! ## 6. `.ldecl` Barrier Combinators (`sever_fpsr`, `subst_bv64`, `subst_bv128`, `sever_bv128`) -/

theorem sever_fpsr {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {cSub R : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ fpsrFresh : BitVec 32,
      Reaches onExit pc (cSub ∗ regsOwn { rb with fpsr := fpsrFresh } ∗ R) post) :
    Reaches onExit pc (cSub ∗ regsOwn rb ∗ R) post :=
  h rb.fpsr

theorem subst_bv64 (P : BitVec 64 → Prop) (x xZeta : BitVec 64) (hx : x = xZeta) (h : P xZeta) :
    P x :=
  hx ▸ h

theorem subst_bv128 (P : BitVec 128 → Prop) (x xZeta : BitVec 128) (hx : x = xZeta)
    (h : P xZeta) : P x :=
  hx ▸ h

theorem sever_bv128 (P : BitVec 128 → Prop) (x xZeta : BitVec 128) (hx : x = xZeta)
    (h : ∀ y : BitVec 128, y = xZeta → P y) : P x := by
  subst hx; exact h x rfl

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdCommon
