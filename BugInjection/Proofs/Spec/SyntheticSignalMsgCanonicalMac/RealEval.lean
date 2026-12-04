/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.Defs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealHelpers -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealEvalKyberDec
import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealEvalKyberEnc
import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealEvalKyberLits

/-!
# Kernel-Checked Real-Primitive X25519, Kyber-1024, & HKDF/AES Evaluations (`SignalMsgCanonicalMacCli`)

Pre-evaluates concrete X25519, Kyber-1024 (`defaultKyberFuel`), and SHA-256/HMAC/HKDF/AES-256-CBC
facts for seed 7003 via `decide +kernel` over flat `leBytesFast` literals, isolating each heavy
elliptic-curve / lattice reduction in its own theorem to keep per-module kernel arena RSS well
within the 16 GiB budget.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEval

open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH.Refinement (preKeyBundleByteLength)
open DY.Libsignal.Composed.Refinement (
  bundlePreKeyIds clamp ecKey kyberKey leBytes ofByteArray slice
)
open Symbolic.BugInjection.Synthetic.Witnesses.SignalMsgCanonicalMacCli (setup)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (
  leBytesFast leBytesFast_length withForcedNat_eq
)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CompI7003 (compPubOfIdx)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (
  aesCbcDecryptFast aesCbcEncryptFast hkdfBlock1Fast hkdfBlock2Fast hkdfBlock3Fast hkdfExtractFast
  hmacSha256Fast x25519DhBytesFast x25519PubBytesFast
)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (
  defaultKyberFuel kyber1024DecapsBounded kyber1024EncapsBounded
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.Defs (
  addr1Bytes bun0Bytes ck0Bytes cksA0Bytes cksA1Bytes cksB0Bytes cksB1Bytes coins0Bytes coins1Bytes
  coins2Bytes coins3M2Bytes coins4M2Bytes ct1M2Bytes ct3M2Bytes dhsA0Bytes ek0Bytes encKey1Bytes
  encKey3Bytes ent0Bytes iv1Bytes iv3Bytes kyberCt0Bytes kyberSs0Bytes mac1M2Bytes mac3M2Bytes
  macKey1Bytes macKey3Bytes pqrBytes pt1M2Bytes pt3M2Bytes rk0Bytes rk1Bytes rk2Bytes salt1Bytes
  salt3Bytes seedA0Bytes seedB0Bytes wire1M2Bytes wire3M2Bytes
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalKyberDec (
  kyber7003_decaps_eval
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalKyberEnc (
  kyber7003_encaps_eval
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalKyberLits (
  kyber7003Ct0 kyber7003E0 kyber7003Pk kyber7003Sk kyber7003Ss0
)

public section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

/-! ## 1. Fast `leBytes` → `leBytesFast` Bridge & Flat Byte Constants -/

theorem leBytes_eq_leBytesFast : ∀ (n w : Nat), leBytes n w = leBytesFast n w
  | 0, _ => rfl
  | n + 1, w => by
    unfold leBytes leBytesFast
    rw [withForcedNat_eq, withForcedNat_eq]
    change BitVec.ofNat 8 w :: leBytes n (w / 256) = BitVec.ofNat 8 (w % 256) :: leBytesFast n (w / 256)
    rw [← leBytes_eq_leBytesFast n (w / 256)]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_mod_of_dvd]

theorem natBytes_eq_leBytesFast (n w : Nat) :
    Symbolic.BugInjection.natBytes n w = leBytesFast n w :=
  leBytes_eq_leBytesFast n w

@[expose] def infoPqxdhBytes : HwBytes :=
  leBytesFast 46 0x343230312d524542594b2d534c4154535952435f3635322d4148535f3931353532585f7478655472657073696857
@[expose] def infoRatchetBytes : HwBytes :=
  leBytesFast 14 0x7465686374615272657073696857
@[expose] def infoMessageKeysBytes : HwBytes :=
  leBytesFast 18 0x7379654b6567617373654d72657073696857

@[expose] def prkPqxdhBytes : HwBytes :=
  leBytesFast 32 0xf6815a103604e22898f052e184c243d134fff34377e1b8ccb39568de93293468
@[expose] def prkA1Bytes : HwBytes :=
  leBytesFast 32 0xd00a2bc973eedcf4dfa238426e7c2a6330a5913955455a459c1cb73604b54932
@[expose] def prkMsg1Bytes : HwBytes :=
  leBytesFast 32 0x8bc6ec195606af85a8475161cdd993c269e26d7774d53c960158518a13c9cf53
@[expose] def ivBlock1Bytes : HwBytes :=
  leBytesFast 32 0xb619121ef7a2db8e33011113d6fe381bddd85e8a03dfc0ed9bf161bf977fe90b
@[expose] def prkB1Bytes : HwBytes :=
  leBytesFast 32 0x16297df8efb5cb63359361a7ed236cf26ce9898d74a7b2ec269cd7859e35c585
@[expose] def prkMsg3Bytes : HwBytes :=
  leBytesFast 32 0xfc856e226aaaac15dd792d9b0d3862ff94ca7eb493e8d87da0a0655ca320311f
@[expose] def ivBlock3Bytes : HwBytes :=
  leBytesFast 32 0xe1dca467fa64a4df62976748e1f3ad053c47d809ee2dd6c7df0f65cd9f87a88e

@[expose] def dh20Bytes : HwBytes := leBytesFast 32 0x2b2ee952b457ae4e334fbaff503af1a961eb061297b2428857ab7eb83a96fd83
@[expose] def dh13Bytes : HwBytes := leBytesFast 32 0x6f482c6a646e03aa9bc130ec1c50745eb2a2ffe4cf415a334c4eb423fe70b91e
@[expose] def dh23Bytes : HwBytes := leBytesFast 32 0x567ef9e1c7aa642cebb08b16bbe10702a0bdbb4441c0fd9a571d6669929d0df8
@[expose] def dh24Bytes : HwBytes := leBytesFast 32 0x6ff6b3267fd8cbed7c2ec48bafaa1d686720e95ab8ac3bfd845dc77ecb16c166
@[expose] def dh45Bytes : HwBytes := leBytesFast 32 0x39167e3eabeb8958692957a1c4358df08ad692609d9f604d792a0cac42dd6dbd
@[expose] def dh55Bytes : HwBytes := leBytesFast 32 0x217136148578bf30587ca4e275a3a3763fdcbfb9657cd3c01079650fb4473101

@[expose] def prkBBBytes : HwBytes := leBytesFast 32 0x015cd72bbcf95b58b3174823dcb3a1c990338621bc99ff92b995d31d8f3e8b63
@[expose] def cksBB0Bytes : HwBytes := leBytesFast 32 0xaaee7303a43c17f3ec4907667677460bbac161f79f9aab47d7ebca994825eb2c
@[expose] def seedBB0Bytes : HwBytes := leBytesFast 32 0x4bc5ede782a25c59c183f370da887b066462e632ca411de8621a9f745893725b

local macro "fast_decide" : tactic =>
  `(tactic| (
    dsimp -failIfUnchanged only [
      setup, compPubOfIdx,
      addr1Bytes, bun0Bytes, ck0Bytes, cksA0Bytes, cksA1Bytes, cksB0Bytes, cksB1Bytes,
      coins0Bytes, coins1Bytes, coins2Bytes, coins3M2Bytes, coins4M2Bytes, ct1M2Bytes, ct3M2Bytes,
      dhsA0Bytes, ek0Bytes, encKey1Bytes, encKey3Bytes, ent0Bytes, iv1Bytes, iv3Bytes,
      kyberCt0Bytes, kyberSs0Bytes, mac1M2Bytes, mac3M2Bytes, macKey1Bytes, macKey3Bytes,
      pqrBytes, pt1M2Bytes, pt3M2Bytes, rk0Bytes, rk1Bytes, rk2Bytes,
      salt1Bytes, salt3Bytes, seedA0Bytes, seedB0Bytes, wire1M2Bytes, wire3M2Bytes
    ]
    simp -failIfUnchanged only [natBytes_eq_leBytesFast, leBytes_eq_leBytesFast]
    decide +kernel))

/-! ## 2. Bundle, Coin Slices, & X25519 Public/DH Evaluations -/

theorem ofByteArray_info_labels :
    ofByteArray "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024".toUTF8 = infoPqxdhBytes ∧
    ofByteArray "WhisperRatchet".toUTF8 = infoRatchetBytes ∧
    ofByteArray "WhisperMessageKeys".toUTF8 = infoMessageKeysBytes := by
  simp only [String.toUTF8_eq_toByteArray]
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem bun0_props :
    bun0Bytes.length = preKeyBundleByteLength ∧
    bun0Bytes[4]? = some 0#8 ∧
    bundlePreKeyIds bun0Bytes = (none, 7#32, 9#32) ∧
    slice bun0Bytes 46 33 = ecKey (compPubOfIdx 2) ∧
    slice bun0Bytes 79 64 = setup.spkSig ∧
    slice bun0Bytes 147 1569 = kyberKey setup.kyberPk ∧
    slice bun0Bytes 1716 64 = setup.kyberPkSig ∧
    slice bun0Bytes 1780 33 = ecKey (compPubOfIdx 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> fast_decide

theorem coins_slice_props :
    coins0Bytes.length = 192 ∧
    coins0Bytes.take 32 = ek0Bytes ∧
    (List.ofFn fun j : Fin 32 => coins0Bytes.getD (32 + 4 * j.1) 0) = ent0Bytes ∧
    (coins0Bytes.drop 160).take 32 = dhsA0Bytes ∧
    coins1Bytes.length = 64 ∧
    coins2Bytes.length = 32 ∧
    coins3M2Bytes.length = 64 ∧
    coins4M2Bytes.length = 32 ∧
    ek0Bytes.length = 32 ∧
    ent0Bytes.length = 32 ∧
    dhsA0Bytes.length = 32 ∧
    setup.aliceId.length = 32 ∧
    setup.bobId.length = 32 ∧
    setup.spk.length = 32 := by
  dsimp only [setup, coins0Bytes, coins1Bytes, coins2Bytes, coins3M2Bytes, coins4M2Bytes,
    ek0Bytes, ent0Bytes, dhsA0Bytes]
  simp only [natBytes_eq_leBytesFast, leBytes_eq_leBytesFast, leBytesFast_length]
  refine ⟨trivial, ?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial⟩ <;> decide +kernel

private theorem pub_0 : x25519PubBytesFast setup.aliceId = compPubOfIdx 0 := by fast_decide
private theorem pub_1 : x25519PubBytesFast setup.bobId = compPubOfIdx 1 := by fast_decide
private theorem pub_2 : x25519PubBytesFast setup.spk = compPubOfIdx 2 := by fast_decide
private theorem pub_3 : x25519PubBytesFast ek0Bytes = compPubOfIdx 3 := by fast_decide
private theorem pub_4 : x25519PubBytesFast dhsA0Bytes = compPubOfIdx 4 := by fast_decide
private theorem pub_5 : x25519PubBytesFast coins2Bytes = compPubOfIdx 5 := by fast_decide
private theorem pub_c0 : x25519PubBytesFast (clamp setup.aliceId) = compPubOfIdx 0 := by fast_decide
private theorem pub_c1 : x25519PubBytesFast (clamp setup.bobId) = compPubOfIdx 1 := by fast_decide
private theorem pub_c2 : x25519PubBytesFast (clamp setup.spk) = compPubOfIdx 2 := by fast_decide
private theorem pub_c3 : x25519PubBytesFast (clamp ek0Bytes) = compPubOfIdx 3 := by fast_decide
private theorem pub_c4 : x25519PubBytesFast (clamp dhsA0Bytes) = compPubOfIdx 4 := by fast_decide
private theorem pub_c5 : x25519PubBytesFast (clamp coins2Bytes) = compPubOfIdx 5 := by fast_decide

theorem x25519_pub_facts :
    x25519PubBytesFast setup.aliceId = compPubOfIdx 0 ∧
    x25519PubBytesFast setup.bobId = compPubOfIdx 1 ∧
    x25519PubBytesFast setup.spk = compPubOfIdx 2 ∧
    x25519PubBytesFast ek0Bytes = compPubOfIdx 3 ∧
    x25519PubBytesFast dhsA0Bytes = compPubOfIdx 4 ∧
    x25519PubBytesFast coins2Bytes = compPubOfIdx 5 ∧
    x25519PubBytesFast (clamp setup.aliceId) = compPubOfIdx 0 ∧
    x25519PubBytesFast (clamp setup.bobId) = compPubOfIdx 1 ∧
    x25519PubBytesFast (clamp setup.spk) = compPubOfIdx 2 ∧
    x25519PubBytesFast (clamp ek0Bytes) = compPubOfIdx 3 ∧
    x25519PubBytesFast (clamp dhsA0Bytes) = compPubOfIdx 4 ∧
    x25519PubBytesFast (clamp coins2Bytes) = compPubOfIdx 5 :=
  ⟨pub_0, pub_1, pub_2, pub_3, pub_4, pub_5, pub_c0, pub_c1, pub_c2, pub_c3, pub_c4, pub_c5⟩

private theorem dh_20_a : x25519DhBytesFast setup.spk (compPubOfIdx 0) = dh20Bytes := by fast_decide
private theorem dh_20_b : x25519DhBytesFast setup.aliceId (compPubOfIdx 2) = dh20Bytes := by fast_decide
private theorem dh_20_c : x25519DhBytesFast (clamp setup.aliceId) (compPubOfIdx 2) = dh20Bytes := by fast_decide
private theorem dh_20_d : x25519DhBytesFast (clamp setup.spk) (compPubOfIdx 0) = dh20Bytes := by fast_decide
private theorem dh_13_a : x25519DhBytesFast setup.bobId (compPubOfIdx 3) = dh13Bytes := by fast_decide
private theorem dh_13_b : x25519DhBytesFast ek0Bytes (compPubOfIdx 1) = dh13Bytes := by fast_decide
private theorem dh_13_c : x25519DhBytesFast (clamp ek0Bytes) (compPubOfIdx 1) = dh13Bytes := by fast_decide
private theorem dh_13_d : x25519DhBytesFast (clamp setup.bobId) (compPubOfIdx 3) = dh13Bytes := by fast_decide
private theorem dh_23_a : x25519DhBytesFast setup.spk (compPubOfIdx 3) = dh23Bytes := by fast_decide
private theorem dh_23_b : x25519DhBytesFast ek0Bytes (compPubOfIdx 2) = dh23Bytes := by fast_decide
private theorem dh_23_c : x25519DhBytesFast (clamp ek0Bytes) (compPubOfIdx 2) = dh23Bytes := by fast_decide
private theorem dh_23_d : x25519DhBytesFast (clamp setup.spk) (compPubOfIdx 3) = dh23Bytes := by fast_decide
private theorem dh_24_a : x25519DhBytesFast setup.spk (compPubOfIdx 4) = dh24Bytes := by fast_decide
private theorem dh_24_b : x25519DhBytesFast dhsA0Bytes (compPubOfIdx 2) = dh24Bytes := by fast_decide
private theorem dh_24_c : x25519DhBytesFast (clamp dhsA0Bytes) (compPubOfIdx 2) = dh24Bytes := by fast_decide
private theorem dh_24_d : x25519DhBytesFast (clamp setup.spk) (compPubOfIdx 4) = dh24Bytes := by fast_decide
private theorem dh_45_a : x25519DhBytesFast dhsA0Bytes (compPubOfIdx 5) = dh45Bytes := by fast_decide
private theorem dh_45_b : x25519DhBytesFast coins2Bytes (compPubOfIdx 4) = dh45Bytes := by fast_decide
private theorem dh_45_c : x25519DhBytesFast (clamp coins2Bytes) (compPubOfIdx 4) = dh45Bytes := by fast_decide
private theorem dh_45_d : x25519DhBytesFast (clamp dhsA0Bytes) (compPubOfIdx 5) = dh45Bytes := by fast_decide
private theorem dh_55_a : x25519DhBytesFast coins2Bytes (compPubOfIdx 5) = dh55Bytes := by fast_decide
private theorem dh_55_b : x25519DhBytesFast (clamp coins2Bytes) (compPubOfIdx 5) = dh55Bytes := by fast_decide
private theorem dh_nz :
    dh45Bytes ≠ List.replicate 32 0#8 ∧
    dh24Bytes ≠ List.replicate 32 0#8 ∧
    dh55Bytes ≠ List.replicate 32 0#8 := by
  refine ⟨?_, ?_, ?_⟩ <;> fast_decide

theorem x25519_dh_comm_facts :
    x25519DhBytesFast setup.spk (compPubOfIdx 0) = dh20Bytes ∧
    x25519DhBytesFast setup.aliceId (compPubOfIdx 2) = dh20Bytes ∧
    x25519DhBytesFast (clamp setup.aliceId) (compPubOfIdx 2) = dh20Bytes ∧
    x25519DhBytesFast (clamp setup.spk) (compPubOfIdx 0) = dh20Bytes ∧
    x25519DhBytesFast setup.bobId (compPubOfIdx 3) = dh13Bytes ∧
    x25519DhBytesFast ek0Bytes (compPubOfIdx 1) = dh13Bytes ∧
    x25519DhBytesFast (clamp ek0Bytes) (compPubOfIdx 1) = dh13Bytes ∧
    x25519DhBytesFast (clamp setup.bobId) (compPubOfIdx 3) = dh13Bytes ∧
    x25519DhBytesFast setup.spk (compPubOfIdx 3) = dh23Bytes ∧
    x25519DhBytesFast ek0Bytes (compPubOfIdx 2) = dh23Bytes ∧
    x25519DhBytesFast (clamp ek0Bytes) (compPubOfIdx 2) = dh23Bytes ∧
    x25519DhBytesFast (clamp setup.spk) (compPubOfIdx 3) = dh23Bytes ∧
    x25519DhBytesFast setup.spk (compPubOfIdx 4) = dh24Bytes ∧
    x25519DhBytesFast dhsA0Bytes (compPubOfIdx 2) = dh24Bytes ∧
    x25519DhBytesFast (clamp dhsA0Bytes) (compPubOfIdx 2) = dh24Bytes ∧
    x25519DhBytesFast (clamp setup.spk) (compPubOfIdx 4) = dh24Bytes ∧
    x25519DhBytesFast dhsA0Bytes (compPubOfIdx 5) = dh45Bytes ∧
    x25519DhBytesFast coins2Bytes (compPubOfIdx 4) = dh45Bytes ∧
    x25519DhBytesFast (clamp coins2Bytes) (compPubOfIdx 4) = dh45Bytes ∧
    x25519DhBytesFast (clamp dhsA0Bytes) (compPubOfIdx 5) = dh45Bytes ∧
    x25519DhBytesFast coins2Bytes (compPubOfIdx 5) = dh55Bytes ∧
    x25519DhBytesFast (clamp coins2Bytes) (compPubOfIdx 5) = dh55Bytes ∧
    dh45Bytes ≠ List.replicate 32 0#8 ∧
    dh24Bytes ≠ List.replicate 32 0#8 ∧
    dh55Bytes ≠ List.replicate 32 0#8 :=
  ⟨dh_20_a, dh_20_b, dh_20_c, dh_20_d, dh_13_a, dh_13_b, dh_13_c, dh_13_d,
   dh_23_a, dh_23_b, dh_23_c, dh_23_d, dh_24_a, dh_24_b, dh_24_c, dh_24_d,
   dh_45_a, dh_45_b, dh_45_c, dh_45_d, dh_55_a, dh_55_b, dh_nz.1, dh_nz.2.1, dh_nz.2.2⟩

/-! ## 3. Kyber-1024 Roundtrip (`defaultKyberFuel`) -/

theorem kyber_lengths_7003 :
    setup.kyberPk.length = 1568 ∧
    (setup.kyberSec.drop 1).length = 3168 ∧
    ent0Bytes.length = 32 ∧
    kyberCt0Bytes.length = 1568 ∧
    kyberSs0Bytes.length = 32 := by
  dsimp only [setup, ent0Bytes, kyberCt0Bytes, kyberSs0Bytes]
  simp only [natBytes_eq_leBytesFast, leBytes_eq_leBytesFast, List.length_drop, leBytesFast_length]
  decide

theorem kyber_encaps_7003 :
    kyber1024EncapsBounded defaultKyberFuel setup.kyberPk ent0Bytes =
      some (kyberCt0Bytes, kyberSs0Bytes) := by
  have hpk : setup.kyberPk = kyber7003Pk := by
    dsimp only [setup, kyber7003Pk]; rw [natBytes_eq_leBytesFast]
  have he0 : ent0Bytes = kyber7003E0 := by
    dsimp only [ent0Bytes, kyber7003E0]; rw [leBytes_eq_leBytesFast]
  have hct : kyberCt0Bytes = kyber7003Ct0 := by
    dsimp only [kyberCt0Bytes, kyber7003Ct0]; rw [leBytes_eq_leBytesFast]
  have hss : kyberSs0Bytes = kyber7003Ss0 := by
    dsimp only [kyberSs0Bytes, kyber7003Ss0]; rw [leBytes_eq_leBytesFast]
  rw [hpk, he0, hct, hss]
  exact kyber7003_encaps_eval

theorem kyber_decaps_7003 :
    kyber1024DecapsBounded defaultKyberFuel (setup.kyberSec.drop 1) kyberCt0Bytes =
      some kyberSs0Bytes := by
  have hsk : setup.kyberSec.drop 1 = kyber7003Sk := by
    dsimp only [setup, kyber7003Sk]; rw [natBytes_eq_leBytesFast]
  have hct : kyberCt0Bytes = kyber7003Ct0 := by
    dsimp only [kyberCt0Bytes, kyber7003Ct0]; rw [leBytes_eq_leBytesFast]
  have hss : kyberSs0Bytes = kyber7003Ss0 := by
    dsimp only [kyberSs0Bytes, kyber7003Ss0]; rw [leBytes_eq_leBytesFast]
  rw [hsk, hct, hss]
  exact kyber7003_decaps_eval

/-! ## 4. Real SHA-256 / HMAC / HKDF & AES-256-CBC Evaluations -/

theorem pqxdh_kdf_facts_real :
    hkdfExtractFast (List.replicate 32 0#8)
      (List.replicate 32 0xff#8 ++ dh20Bytes ++ dh13Bytes ++ dh23Bytes ++ kyberSs0Bytes) =
      prkPqxdhBytes ∧
    hkdfBlock1Fast prkPqxdhBytes infoPqxdhBytes = rk0Bytes ∧
    hkdfBlock2Fast prkPqxdhBytes infoPqxdhBytes = ck0Bytes ∧
    hkdfBlock3Fast prkPqxdhBytes infoPqxdhBytes = pqrBytes := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> fast_decide

private theorem ra_enc1 : aesCbcEncryptFast encKey1Bytes iv1Bytes pt1M2Bytes = ct1M2Bytes := by
  fast_decide

private theorem ra_dec1 : aesCbcDecryptFast encKey1Bytes iv1Bytes ct1M2Bytes = some pt1M2Bytes := by
  fast_decide

private theorem ra_mac1 :
    (hmacSha256Fast macKey1Bytes
      (ecKey (compPubOfIdx 0) ++ (ecKey (compPubOfIdx 1) ++ wire1M2Bytes))).take 8 = mac1M2Bytes := by
  fast_decide

theorem ratchet_a_facts_real :
    hmacSha256Fast rk0Bytes dh24Bytes = prkA1Bytes ∧
    hkdfBlock1Fast prkA1Bytes infoRatchetBytes = rk1Bytes ∧
    hkdfBlock2Fast prkA1Bytes infoRatchetBytes = cksA0Bytes ∧
    hmacSha256Fast cksA0Bytes [0x01#8] = seedA0Bytes ∧
    hmacSha256Fast cksA0Bytes [0x02#8] = cksA1Bytes ∧
    hmacSha256Fast salt1Bytes seedA0Bytes = prkMsg1Bytes ∧
    hkdfBlock1Fast prkMsg1Bytes infoMessageKeysBytes = encKey1Bytes ∧
    hkdfBlock2Fast prkMsg1Bytes infoMessageKeysBytes = macKey1Bytes ∧
    hkdfBlock3Fast prkMsg1Bytes infoMessageKeysBytes = ivBlock1Bytes ∧
    ivBlock1Bytes.take 16 = iv1Bytes ∧
    aesCbcEncryptFast encKey1Bytes iv1Bytes pt1M2Bytes = ct1M2Bytes ∧
    aesCbcDecryptFast encKey1Bytes iv1Bytes ct1M2Bytes = some pt1M2Bytes ∧
    (hmacSha256Fast macKey1Bytes
      (ecKey (compPubOfIdx 0) ++ (ecKey (compPubOfIdx 1) ++ wire1M2Bytes))).take 8 = mac1M2Bytes := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ra_enc1, ra_dec1, ra_mac1⟩ <;> fast_decide

private theorem rb_enc3 : aesCbcEncryptFast encKey3Bytes iv3Bytes pt3M2Bytes = ct3M2Bytes := by
  fast_decide

private theorem rb_dec3 : aesCbcDecryptFast encKey3Bytes iv3Bytes ct3M2Bytes = some pt3M2Bytes := by
  fast_decide

private theorem rb_mac3 :
    (hmacSha256Fast macKey3Bytes
      (ecKey (compPubOfIdx 1) ++ (ecKey (compPubOfIdx 0) ++ wire3M2Bytes))).take 8 = mac3M2Bytes := by
  fast_decide

theorem ratchet_b_facts_real :
    hmacSha256Fast rk1Bytes dh45Bytes = prkB1Bytes ∧
    hkdfBlock1Fast prkB1Bytes infoRatchetBytes = rk2Bytes ∧
    hkdfBlock2Fast prkB1Bytes infoRatchetBytes = cksB0Bytes ∧
    hmacSha256Fast cksB0Bytes [0x01#8] = seedB0Bytes ∧
    hmacSha256Fast cksB0Bytes [0x02#8] = cksB1Bytes ∧
    hmacSha256Fast salt3Bytes seedB0Bytes = prkMsg3Bytes ∧
    hkdfBlock1Fast prkMsg3Bytes infoMessageKeysBytes = encKey3Bytes ∧
    hkdfBlock2Fast prkMsg3Bytes infoMessageKeysBytes = macKey3Bytes ∧
    hkdfBlock3Fast prkMsg3Bytes infoMessageKeysBytes = ivBlock3Bytes ∧
    ivBlock3Bytes.take 16 = iv3Bytes ∧
    aesCbcEncryptFast encKey3Bytes iv3Bytes pt3M2Bytes = ct3M2Bytes ∧
    aesCbcDecryptFast encKey3Bytes iv3Bytes ct3M2Bytes = some pt3M2Bytes ∧
    (hmacSha256Fast macKey3Bytes
      (ecKey (compPubOfIdx 1) ++ (ecKey (compPubOfIdx 0) ++ wire3M2Bytes))).take 8 = mac3M2Bytes := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rb_enc3, rb_dec3, rb_mac3⟩ <;> fast_decide

theorem ratchet_bb_facts_real :
    hmacSha256Fast rk2Bytes dh55Bytes = prkBBBytes ∧
    hkdfBlock2Fast prkBBBytes infoRatchetBytes = cksBB0Bytes ∧
    hmacSha256Fast cksBB0Bytes [0x01#8] = seedBB0Bytes := by
  refine ⟨?_, ?_, ?_⟩ <;> fast_decide

end

end Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEval
