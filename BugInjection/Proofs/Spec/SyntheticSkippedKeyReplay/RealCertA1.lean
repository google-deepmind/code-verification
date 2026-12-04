/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertData

/-!
# Kernel Certificates A1: X25519, AES-256-CBC, PQXDH / Chain HKDFs, and Kyber Matrix Rows 0–1
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

open DY.Libsignal (HwBytes)
open Symbolic.BugInjection
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (leBytesFast withForcedNat_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberATLit compKyberPk compKyberSk)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (x25519PubBytesFast x25519DhBytesFast hmacSha256Fast aesCbcEncryptFast)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval
  (defaultKyberFuel sampleMatRowsBounded)

theorem leBytes_eq_leBytesFast :
    ∀ (len w : Nat), DY.Libsignal.Composed.Refinement.leBytes len w = leBytesFast len w
  | 0, _ => rfl
  | len + 1, w => by
    unfold DY.Libsignal.Composed.Refinement.leBytes leBytesFast
    rw [withForcedNat_eq, withForcedNat_eq]
    have hb : BitVec.ofNat 8 w = BitVec.ofNat 8 (Nat.mod w 256) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      exact (Nat.mod_mod w 256).symm
    have htl := leBytes_eq_leBytesFast len (w / 256)
    exact congrArg₂ List.cons hb htl

theorem natBytes_eq_leBytesFast (len w : Nat) :
    Symbolic.BugInjection.natBytes len w = leBytesFast len w :=
  leBytes_eq_leBytesFast len w

theorem setup_kyberPk_eq_compKyberPk : setup.kyberPk = compKyberPk := by
  unfold setup Symbolic.BugInjection.Synthetic.Witnesses.SkippedKeyReplayCli.setup compKyberPk
  dsimp only
  exact natBytes_eq_leBytesFast 1568 _

theorem setup_kyberSk_eq_compKyberSk : setup.kyberSec.drop 1 = compKyberSk := by
  unfold setup Symbolic.BugInjection.Synthetic.Witnesses.SkippedKeyReplayCli.setup compKyberSk
  dsimp only
  rw [natBytes_eq_leBytesFast]

@[expose] def lit_kyberRho : HwBytes :=
  [0x9f#8, 0x89#8, 0x70#8, 0x00#8, 0x91#8, 0x32#8, 0x54#8, 0x1c#8,
   0x7a#8, 0x43#8, 0xc1#8, 0x2b#8, 0x78#8, 0x70#8, 0xf8#8, 0x69#8,
   0x6f#8, 0x78#8, 0x97#8, 0xbd#8, 0xbf#8, 0xd2#8, 0x1a#8, 0x75#8,
   0x19#8, 0x26#8, 0x19#8, 0xa4#8, 0x44#8, 0x6a#8, 0x9f#8, 0x08#8]

theorem compKyberPk_rho_eq : (compKyberPk.drop 1536).take 32 = lit_kyberRho := by
  decide +kernel

theorem cert_kyber_mat_row0 :
    sampleMatRowsBounded defaultKyberFuel 4 lit_kyberRho false [0] =
      some [compKyberATLit.getD 0 (Array.mk [])] := by decide +kernel

theorem cert_kyber_mat_row1 :
    sampleMatRowsBounded defaultKyberFuel 4 lit_kyberRho false [1] =
      some [compKyberATLit.getD 1 (Array.mk [])] := by decide +kernel

theorem cert_ikAPk : x25519PubBytesFast setup.aliceId = lit_ikAPk := by decide +kernel
theorem cert_ikBPk : x25519PubBytesFast setup.bobId = lit_ikBPk := by decide +kernel
theorem cert_spkBPk : x25519PubBytesFast setup.spk = lit_spkBPk := by decide +kernel
theorem cert_ekPk : x25519PubBytesFast (dagBytes 67) = lit_ekPk := by decide +kernel
theorem cert_dhsAPk : x25519PubBytesFast (dagBytes 72) = lit_dhsAPk := by decide +kernel
theorem cert_dhsBPk : x25519PubBytesFast (dagBytes 127) = lit_dhsBPk := by decide +kernel

theorem cert_dh1 : x25519DhBytesFast setup.aliceId lit_spkBPk = lit_dh1 := by decide +kernel
theorem cert_dh2 : x25519DhBytesFast (dagBytes 67) lit_ikBPk = lit_dh2 := by decide +kernel
theorem cert_dh3 : x25519DhBytesFast (dagBytes 67) lit_spkBPk = lit_dh3 := by decide +kernel
theorem cert_dhInit : x25519DhBytesFast (dagBytes 72) lit_spkBPk = lit_dhInit := by decide +kernel
theorem cert_dhBob : x25519DhBytesFast (dagBytes 127) lit_dhsAPk = lit_dhBob := by decide +kernel
theorem cert_dhSelfA : x25519DhBytesFast (dagBytes 72) lit_dhsAPk = lit_dhSelfA := by decide +kernel

theorem cert_pqPrk :
    hmacSha256Fast (List.replicate 32 0x00#8)
      (List.replicate 32 0xff#8 ++ (lit_dh1 ++ (lit_dh2 ++ (lit_dh3 ++ dagBytes 71)))) =
      lit_pqPrk := by decide +kernel
theorem cert_keysRk : hmacSha256Fast lit_pqPrk (pqxdhLblFast ++ [0x01#8]) = lit_keysRk := by decide +kernel
theorem cert_keysCk : hmacSha256Fast lit_pqPrk (lit_keysRk ++ (pqxdhLblFast ++ [0x02#8])) = lit_keysCk := by decide +kernel
theorem cert_keysPqr : hmacSha256Fast lit_pqPrk (lit_keysCk ++ (pqxdhLblFast ++ [0x03#8])) = lit_keysPqr := by decide +kernel
theorem cert_stA0Prk : hmacSha256Fast lit_keysRk lit_dhInit = lit_stA0Prk := by decide +kernel
theorem cert_stA0Rk : hmacSha256Fast lit_stA0Prk (wrLblFast ++ [0x01#8]) = lit_stA0Rk := by decide +kernel
theorem cert_stA0Cks : hmacSha256Fast lit_stA0Prk (lit_stA0Rk ++ (wrLblFast ++ [0x02#8])) = lit_stA0Cks := by decide +kernel
theorem cert_seed1 : hmacSha256Fast lit_stA0Cks [0x01#8] = lit_seed1 := by decide +kernel
theorem cert_stA1Cks : hmacSha256Fast lit_stA0Cks [0x02#8] = lit_stA1Cks := by decide +kernel
theorem cert_seed2 : hmacSha256Fast lit_stA1Cks [0x01#8] = lit_seed2 := by decide +kernel
theorem cert_stA2Cks : hmacSha256Fast lit_stA1Cks [0x02#8] = lit_stA2Cks := by decide +kernel
theorem cert_stBPrk : hmacSha256Fast lit_stA0Rk lit_dhBob = lit_stBPrk := by decide +kernel
theorem cert_rkB3 : hmacSha256Fast lit_stBPrk (wrLblFast ++ [0x01#8]) = lit_rkB3 := by decide +kernel
theorem cert_cksB3 : hmacSha256Fast lit_stBPrk (lit_rkB3 ++ (wrLblFast ++ [0x02#8])) = lit_cksB3 := by decide +kernel
theorem cert_selfAPrk : hmacSha256Fast lit_stA0Rk lit_dhSelfA = lit_selfAPrk := by decide +kernel
theorem cert_selfARk : hmacSha256Fast lit_selfAPrk (wrLblFast ++ [0x01#8]) = lit_selfARk := by decide +kernel
theorem cert_selfACkr : hmacSha256Fast lit_selfAPrk (lit_selfARk ++ (wrLblFast ++ [0x02#8])) = lit_selfACkr := by decide +kernel
theorem cert_selfASeed : hmacSha256Fast lit_selfACkr [0x01#8] = lit_selfASeed := by decide +kernel
theorem cert_selfACk1 : hmacSha256Fast lit_selfACkr [0x02#8] = lit_selfACk1 := by decide +kernel
theorem cert_ct1 : aesCbcEncryptFast lit_tg36_ck lit_tg36_iv ev1.input = lit_ct1 := by decide +kernel
theorem cert_ct2 : aesCbcEncryptFast lit_tg45_ck lit_tg45_iv ev2.input = lit_ct2 := by decide +kernel

end Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
