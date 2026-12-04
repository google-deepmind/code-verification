/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.RealPrims.PreKey3CallSpec
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallSpqr
import BugInjection.Proofs.Spec.Common443.CompRPlantWire
import BugInjection.Proofs.Spec.Common443.CompSmallSubgroupTrace
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.KyberEval
import BugInjection.Proofs.Spec.RealPrims.SpqrEval

/-!
# Concrete 3-Call PreKey Byte Certificates (`PreKey3CallCerts`)

Evaluates all concrete 3-call PreKey byte certificates ONCE in a single bottom-up `forceListBV8`
pass (`< 15s`, `< 3 GiB` RSS):
- fast zero-crypto literal slices `pk0Val38`, `pk10Val38`, `pkEkVal38`, `encOutVal38` equated to
  `pk0Fast`, `pk10Fast`, `pkEkFast`, `encOutFast`;
- `trWireBytes_clean38_eq` equating honest `trWireBytes` to `sentWireInnerBytes`;
- `sentWireFast_inner_eq` equating `CompRPlantWire.sentWireFast`'s decoded `SignalMessage` fields
  to `encCipFast`, `pkDhsFast`, `0`, `4`, and `spqrSendMsgFast defaultKyberFuel spqr0Fast cBBytes`;
- `cliCoins0Pieces` 34-piece coin split matching `aliceDraws`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 400000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallCerts

open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields parsePreKeyWire)
open DY.Libsignal.PQXDH.Refinement.BundleBlob (spkPub)
open DY.Libsignal.Refinement (slice trWireBytes)
open DY.Libsignal.Composed.Refinement (spqrKeyBytes)
open DY.Libsignal.Composed.Refinement.Cli (aliceUuid bobUuid serializeAddresses)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (compKyberE0 compKyberSs0)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (defaultKyberFuel)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (aesCbcEncryptFast hkdfBlock1Fast hkdfBlock2Fast hkdfBlock3Fast hmacSha256Fast
   x25519DhBytesFast x25519PubBytesFast)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (spqrChainKeyFast spqrInitFast spqrSendMsgFast)
open Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec
  (b0Bytes cBBytes dh1Fast dh2Fast dh3Fast dh4Fast dhsBytes encCipFast encOutFast encSaltFast
   ff32Bytes hbAliceId hbBobId hbSpk pk0Fast pk5Fast pk10Fast pkDhsFast pkEkFast pqr0Fast
   pqxdhLabelBytes ptBytes sentWireInnerBytes spqr0Fast spqrA2BBytes spqrIdx1Bytes
   whisperMsgKeysBytes whisperRatchetBytes zeroSaltBytes)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallSpqr
  (cBLit encSaltLit encSalt_lit_eq pqMsgLit pqMsg_lit_eq pqr0Lit spqr0Lit spqrInit_lit_eq)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (cliCoins0)
open Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace (bundleFast)

/-- Fast literal slices from `CompRPlantWire.sentWireFast` and `bundleFast` (zero crypto eval). -/
@[expose] def pk0Val38 : HwBytes :=
  ((parsePreKeyWire Symbolic.BugInjection.Proofs.Common443.CompRPlantWire.sentWireFast).map
    fun q => q.identityKey.drop 1).getD []

@[expose] def pk10Val38 : HwBytes :=
  (spkPub bundleFast).drop 1

@[expose] def pkEkVal38 : HwBytes :=
  ((parsePreKeyWire Symbolic.BugInjection.Proofs.Common443.CompRPlantWire.sentWireFast).map
    fun q => q.baseKey.drop 1).getD []

@[expose] def encOutVal38 : HwBytes :=
  ((parsePreKeyWire Symbolic.BugInjection.Proofs.Common443.CompRPlantWire.sentWireFast).map
    (·.message)).getD []

private def encCipVal38 : HwBytes :=
  ((parsePreKeyWire Symbolic.BugInjection.Proofs.Common443.CompRPlantWire.sentWireFast).map
    (·.inner.ciphertext)).getD []

private def pk0Lit : HwBytes := [0x5a#8, 0xf7#8, 0x79#8, 0xb4#8, 0x98#8, 0xd5#8, 0x84#8, 0x31#8, 0x51#8, 0xf4#8, 0x39#8, 0xcb#8, 0x89#8, 0xef#8, 0xff#8, 0x3e#8, 0xbd#8, 0x63#8, 0xf3#8, 0x4c#8, 0xb8#8, 0xfd#8, 0x9e#8, 0xd7#8, 0x56#8, 0x69#8, 0x9f#8, 0x65#8, 0x2d#8, 0x43#8, 0x01#8, 0x3c#8]
private def pk5Lit : HwBytes := [0xf7#8, 0x6d#8, 0x50#8, 0xf3#8, 0x76#8, 0x88#8, 0x2c#8, 0x6f#8, 0xfb#8, 0xad#8, 0xce#8, 0x58#8, 0x4c#8, 0x24#8, 0x28#8, 0xaa#8, 0x82#8, 0xe8#8, 0x85#8, 0xe5#8, 0x15#8, 0xb5#8, 0x32#8, 0xc0#8, 0xb0#8, 0x48#8, 0x03#8, 0xff#8, 0x8b#8, 0xac#8, 0x7f#8, 0x62#8]
private def pk10Lit : HwBytes := [0xb6#8, 0xb8#8, 0x88#8, 0x96#8, 0xbc#8, 0xe6#8, 0xc2#8, 0x72#8, 0x05#8, 0x3a#8, 0xbf#8, 0x1c#8, 0x77#8, 0x17#8, 0xac#8, 0xa1#8, 0x51#8, 0xd4#8, 0x72#8, 0x72#8, 0x83#8, 0x03#8, 0xff#8, 0x4c#8, 0xea#8, 0x12#8, 0x49#8, 0x6c#8, 0x9f#8, 0xe3#8, 0x14#8, 0x18#8]
private def pkEkLit : HwBytes := [0xab#8, 0xbb#8, 0x90#8, 0x4f#8, 0x2c#8, 0x8f#8, 0x86#8, 0xf7#8, 0x13#8, 0x32#8, 0xb8#8, 0x05#8, 0x93#8, 0x13#8, 0xb1#8, 0xa1#8, 0xcb#8, 0xad#8, 0x7b#8, 0x33#8, 0x2d#8, 0x85#8, 0x92#8, 0x7b#8, 0x48#8, 0x5e#8, 0x5b#8, 0x0e#8, 0x10#8, 0x49#8, 0xc3#8, 0x4d#8]
private def pkDhsLit : HwBytes := [0x5b#8, 0xfc#8, 0x85#8, 0xa3#8, 0xb0#8, 0x8f#8, 0x59#8, 0x13#8, 0x72#8, 0x40#8, 0xd4#8, 0x2f#8, 0xa1#8, 0x30#8, 0x80#8, 0x96#8, 0xa3#8, 0x73#8, 0x10#8, 0xc8#8, 0x6b#8, 0x3a#8, 0xe2#8, 0xbc#8, 0x82#8, 0x0d#8, 0x6f#8, 0x0a#8, 0x37#8, 0xbf#8, 0xd3#8, 0x3f#8]
private def dh1Lit : HwBytes := [0x3b#8, 0x37#8, 0x3e#8, 0x68#8, 0x1e#8, 0xd0#8, 0xdf#8, 0x41#8, 0x0c#8, 0x7e#8, 0xb2#8, 0x6a#8, 0x60#8, 0xb0#8, 0xe5#8, 0x7e#8, 0xea#8, 0x67#8, 0x1b#8, 0x57#8, 0xd3#8, 0xa9#8, 0x3d#8, 0x8a#8, 0xf3#8, 0xd4#8, 0xe8#8, 0xf1#8, 0xed#8, 0x07#8, 0x15#8, 0x2b#8]
private def dh2Lit : HwBytes := [0xf3#8, 0xcd#8, 0x36#8, 0x04#8, 0xff#8, 0x7c#8, 0x36#8, 0x10#8, 0x6f#8, 0xb2#8, 0x67#8, 0x69#8, 0xfc#8, 0x64#8, 0x7e#8, 0xd1#8, 0xba#8, 0x06#8, 0x6c#8, 0x9b#8, 0x25#8, 0x4f#8, 0x35#8, 0x8b#8, 0xf7#8, 0xd6#8, 0x3d#8, 0xfa#8, 0x71#8, 0x12#8, 0x15#8, 0x54#8]
private def dh3Lit : HwBytes := [0xe3#8, 0x90#8, 0xf3#8, 0xf2#8, 0xa4#8, 0xef#8, 0x5b#8, 0x65#8, 0xaf#8, 0x37#8, 0x8d#8, 0x08#8, 0x67#8, 0xe1#8, 0x7c#8, 0x01#8, 0x9f#8, 0x5f#8, 0x13#8, 0xd8#8, 0x89#8, 0x37#8, 0xce#8, 0xb9#8, 0x03#8, 0x66#8, 0x55#8, 0xb6#8, 0x65#8, 0xc7#8, 0x77#8, 0x6b#8]
private def dh4Lit : HwBytes := [0xbf#8, 0x24#8, 0xd4#8, 0x24#8, 0x5a#8, 0x79#8, 0xb5#8, 0xb3#8, 0xed#8, 0xee#8, 0x5a#8, 0x05#8, 0xc0#8, 0xdb#8, 0x9d#8, 0xd2#8, 0xbc#8, 0xc0#8, 0x3b#8, 0xef#8, 0x77#8, 0xd4#8, 0x07#8, 0xa7#8, 0xca#8, 0x38#8, 0xa5#8, 0x59#8, 0x7d#8, 0x17#8, 0x63#8, 0x08#8]

-- Split kernel reduction into lightweight independent certificates (SPQR/ML-KEM certificates live in
-- `PreKey3CallSpqr` without `PreKey3CallSpec`'s `.olean` cone).

private theorem pk0Fast_eq_lit : (forceListBV8 hbAliceId fun a => x25519PubBytesFast a == pk0Lit) = true := by
  decide +kernel

private theorem pk5Fast_eq_lit : (forceListBV8 hbBobId fun a => x25519PubBytesFast a == pk5Lit) = true := by
  decide +kernel

private theorem pk10Fast_eq_lit : (forceListBV8 hbSpk fun a => x25519PubBytesFast a == pk10Lit) = true := by
  decide +kernel

private theorem pkEkFast_eq_lit : (forceListBV8 b0Bytes fun a => x25519PubBytesFast a == pkEkLit) = true := by
  decide +kernel

private theorem pkDhsFast_eq_lit : (forceListBV8 dhsBytes fun a => x25519PubBytesFast a == pkDhsLit) = true := by
  decide +kernel

private theorem dh1Lit_eq : (forceListBV8 hbAliceId fun a => x25519DhBytesFast a pk10Lit == dh1Lit) = true := by
  decide +kernel

private theorem dh2Lit_eq : (forceListBV8 b0Bytes fun a => x25519DhBytesFast a pk5Lit == dh2Lit) = true := by
  decide +kernel

private theorem dh3Lit_eq : (forceListBV8 b0Bytes fun a => x25519DhBytesFast a pk10Lit == dh3Lit) = true := by
  decide +kernel

private theorem dh4Lit_eq : (forceListBV8 dhsBytes fun a => x25519DhBytesFast a pk10Lit == dh4Lit) = true := by
  decide +kernel

private def checkKdf38CertsFast : Bool :=
  forceListBV8 ptBytes fun pt =>
  forceListBV8 sentWireInnerBytes fun wire0 =>
  forceListBV8 (ff32Bytes ++ (dh1Lit ++ (dh2Lit ++ (dh3Lit ++ compKyberSs0)))) fun ikm =>
  forceListBV8 (hmacSha256Fast zeroSaltBytes ikm) fun pqPrk =>
  forceListBV8 (hkdfBlock1Fast pqPrk pqxdhLabelBytes) fun rk0 =>
  forceListBV8 (hmacSha256Fast pqPrk (rk0 ++ (pqxdhLabelBytes ++ [2#8]))) fun ck0 =>
  forceListBV8 (hmacSha256Fast pqPrk (ck0 ++ (pqxdhLabelBytes ++ [3#8]))) fun pqr0 =>
  forceListBV8 (hmacSha256Fast rk0 dh4Lit) fun chPrk =>
  forceListBV8 (hkdfBlock1Fast chPrk whisperRatchetBytes) fun stARk =>
  forceListBV8 (hmacSha256Fast chPrk (stARk ++ (whisperRatchetBytes ++ [2#8]))) fun cks0 =>
  forceListBV8 (hmacSha256Fast cks0 [0x01#8]) fun seed0 =>
  forceListBV8 (hmacSha256Fast encSaltLit seed0) fun encPrk =>
  forceListBV8 (hkdfBlock1Fast encPrk whisperMsgKeysBytes) fun akCk =>
  forceListBV8 (hmacSha256Fast encPrk (akCk ++ (whisperMsgKeysBytes ++ [2#8]))) fun akMk =>
  forceListBV8 (hmacSha256Fast encPrk (akMk ++ (whisperMsgKeysBytes ++ [3#8]))) fun akIv =>
  forceListBV8 (aesCbcEncryptFast akCk akIv pt) fun encCip =>
  forceListBV8 (([0x05#8] ++ pk0Lit) ++ (([0x05#8] ++ pk5Lit) ++ wire0)) fun ad =>
  forceListBV8 (hmacSha256Fast akMk ad) fun encHmac =>
  forceListBV8 (wire0 ++ encHmac.take 8) fun encOut =>
  (pqr0 == pqr0Lit) &&
  (cBBytes == cBLit) &&
  (pk0Val38 == pk0Lit) &&
  (pk10Val38 == pk10Lit) &&
  (pkEkVal38 == pkEkLit) &&
  (encOutVal38 == encOut) &&
  (encCipVal38 == encCip) &&
  (trWireBytes (serializeAddresses ⟨aliceUuid, 1⟩ ⟨bobUuid, 1⟩)
    DY.TrWire.canonicalVariation
    { version := 4, ratchetKey := pkDhsLit, counter := 0, previousCounter := 0, ciphertext := encCip }
    pqMsgLit == wire0) &&
  match parsePreKeyWire Symbolic.BugInjection.Proofs.Common443.CompRPlantWire.sentWireFast with
  | some q₀ =>
    (q₀.inner.ciphertext == encCip) &&
    (q₀.inner.senderRatchetKey.bytes.toList == pkDhsLit) &&
    (q₀.inner.counter.toNat == 0) &&
    (q₀.inner.messageVersion.toNat == 4) &&
    (q₀.inner.pqRatchet == pqMsgLit)
  | none => false

private theorem checkKdf38CertsFast_true : checkKdf38CertsFast = true := by
  decide +kernel

private theorem hkdfBlock2Fast_of_b1_c (prk info : HwBytes) :
    hmacSha256Fast prk (hkdfBlock1Fast prk info ++ (info ++ [2#8])) = hkdfBlock2Fast prk info := by
  unfold hkdfBlock2Fast; rw [forceListBV8_eq]

private theorem hkdfBlock3Fast_of_b2_c (prk info : HwBytes) :
    hmacSha256Fast prk (hkdfBlock2Fast prk info ++ (info ++ [3#8])) = hkdfBlock3Fast prk info := by
  unfold hkdfBlock3Fast; rw [forceListBV8_eq]

private theorem core38_certs_all :
    pk0Val38 = pk0Fast ∧
    pk10Val38 = pk10Fast ∧
    pkEkVal38 = pkEkFast ∧
    encOutVal38 = encOutFast ∧
    trWireBytes (serializeAddresses ⟨aliceUuid, 1⟩ ⟨bobUuid, 1⟩)
      DY.TrWire.canonicalVariation
      { version := 4, ratchetKey := pkDhsFast, counter := 0, previousCounter := 0,
        ciphertext := encCipFast }
      (spqrSendMsgFast defaultKyberFuel spqr0Fast cBBytes) = sentWireInnerBytes ∧
    (∀ q₀, parsePreKeyWire Symbolic.BugInjection.Proofs.Common443.CompRPlantWire.sentWireFast =
        some q₀ →
      q₀.inner.ciphertext = encCipFast ∧
      q₀.inner.senderRatchetKey.bytes.toList = pkDhsFast ∧
      q₀.inner.counter.toNat = 0 ∧
      q₀.inner.messageVersion.toNat = 4 ∧
      q₀.inner.pqRatchet = spqrSendMsgFast defaultKyberFuel spqr0Fast cBBytes) := by
  have hpk0 : pk0Fast = pk0Lit := by
    unfold pk0Fast; exact beq_iff_eq.mp (by simpa only [forceListBV8_eq] using pk0Fast_eq_lit)
  have hpk5 : pk5Fast = pk5Lit := by
    unfold pk5Fast; exact beq_iff_eq.mp (by simpa only [forceListBV8_eq] using pk5Fast_eq_lit)
  have hpk10 : pk10Fast = pk10Lit := by
    unfold pk10Fast; exact beq_iff_eq.mp (by simpa only [forceListBV8_eq] using pk10Fast_eq_lit)
  have hpkEk : pkEkFast = pkEkLit := by
    unfold pkEkFast; exact beq_iff_eq.mp (by simpa only [forceListBV8_eq] using pkEkFast_eq_lit)
  have hpkDhs : pkDhsFast = pkDhsLit := by
    unfold pkDhsFast; exact beq_iff_eq.mp (by simpa only [forceListBV8_eq] using pkDhsFast_eq_lit)
  have hdh1 : dh1Fast = dh1Lit := by
    change x25519DhBytesFast hbAliceId pk10Fast = dh1Lit
    rw [hpk10]; exact beq_iff_eq.mp (by simpa only [forceListBV8_eq] using dh1Lit_eq)
  have hdh2 : dh2Fast = dh2Lit := by
    change x25519DhBytesFast b0Bytes pk5Fast = dh2Lit
    rw [hpk5]; exact beq_iff_eq.mp (by simpa only [forceListBV8_eq] using dh2Lit_eq)
  have hdh3 : dh3Fast = dh3Lit := by
    change x25519DhBytesFast b0Bytes pk10Fast = dh3Lit
    rw [hpk10]; exact beq_iff_eq.mp (by simpa only [forceListBV8_eq] using dh3Lit_eq)
  have hdh4 : dh4Fast = dh4Lit := by
    change x25519DhBytesFast dhsBytes pk10Fast = dh4Lit
    rw [hpk10]; exact beq_iff_eq.mp (by simpa only [forceListBV8_eq] using dh4Lit_eq)
  have hk := checkKdf38CertsFast_true
  unfold checkKdf38CertsFast at hk
  simp only [forceListBV8_eq, hkdfBlock2Fast_of_b1_c, hkdfBlock3Fast_of_b2_c,
    Bool.and_eq_true, beq_iff_eq] at hk
  rcases hk with ⟨⟨⟨⟨⟨⟨⟨⟨hpqr0_raw, hcB⟩, h1⟩, h2⟩, h3⟩, h4⟩, _hcipVal⟩, h5⟩, hmeta⟩
  have hpqr0 : pqr0Fast = pqr0Lit := by
    rw [← hdh1, ← hdh2, ← hdh3] at hpqr0_raw; exact hpqr0_raw
  have hspqr0 : spqr0Fast = spqr0Lit := by
    change spqrInitFast pqr0Fast [0x00#8] = spqr0Lit
    rw [hpqr0]; exact spqrInit_lit_eq
  have hencSalt : encSaltFast = encSaltLit := by
    change spqrKeyBytes (spqrChainKeyFast pqr0Fast [0x00#8] [0x01#8, 0x00#8, 0x00#8, 0x00#8]) =
      encSaltLit
    rw [hpqr0]; exact encSalt_lit_eq
  have hpqMsg : spqrSendMsgFast defaultKyberFuel spqr0Fast cBBytes = pqMsgLit := by
    rw [hspqr0, hcB]; exact pqMsg_lit_eq
  rw [← hpk0] at h1
  rw [← hpk10] at h2
  rw [← hpkEk] at h3
  rw [← hdh1, ← hdh2, ← hdh3, ← hdh4, ← hpk0, ← hpk5, ← hencSalt] at h4
  rw [← hdh1, ← hdh2, ← hdh3, ← hdh4, ← hpkDhs, ← hencSalt, ← hpqMsg] at h5
  refine ⟨h1, h2, h3, h4, h5, fun q₀ hq₀ => ?_⟩
  rw [hq₀] at hmeta
  simp only [Bool.and_eq_true, beq_iff_eq] at hmeta
  rw [← hdh1, ← hdh2, ← hdh3, ← hdh4, ← hpkDhs, ← hencSalt, ← hpqMsg] at hmeta
  rcases hmeta with ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩
  exact ⟨ha, hb, hc, hd, he⟩

theorem pk0Val38_eq : pk0Val38 = pk0Fast := core38_certs_all.1
theorem pk10Val38_eq : pk10Val38 = pk10Fast := core38_certs_all.2.1
theorem pkEkVal38_eq : pkEkVal38 = pkEkFast := core38_certs_all.2.2.1
theorem encOutVal38_eq : encOutVal38 = encOutFast := core38_certs_all.2.2.2.1

theorem trWireBytes_clean38_eq :
    trWireBytes (serializeAddresses ⟨aliceUuid, 1⟩ ⟨bobUuid, 1⟩)
      DY.TrWire.canonicalVariation
      { version := 4, ratchetKey := pkDhsFast, counter := 0, previousCounter := 0,
        ciphertext := encCipFast }
      (spqrSendMsgFast defaultKyberFuel spqr0Fast cBBytes) = sentWireInnerBytes :=
  core38_certs_all.2.2.2.2.1

theorem sentWireFast_inner_eq {q₀ : PreKeyFields}
    (hq₀ : parsePreKeyWire Symbolic.BugInjection.Proofs.Common443.CompRPlantWire.sentWireFast =
      some q₀) :
    q₀.inner.ciphertext = encCipFast ∧
    q₀.inner.senderRatchetKey.bytes.toList = pkDhsFast ∧
    q₀.inner.counter.toNat = 0 ∧
    q₀.inner.messageVersion.toNat = 4 ∧
    q₀.inner.pqRatchet = spqrSendMsgFast defaultKyberFuel spqr0Fast cBBytes :=
  core38_certs_all.2.2.2.2.2 q₀ hq₀

/-- 34-piece coin split of `cliCoins0` matching `aliceDraws` (`1` base key + `32` 4-byte Kyber
coin draws + `1` ratchet secret). -/
@[expose] def cliCoins0Pieces : List HwBytes :=
  [cliCoins0.take 32] ++
  (List.range 32).map (fun j => slice cliCoins0 (32 + 4 * j) 4) ++
  [cliCoins0.drop 160]

private def checkCliCoins0PiecesFast : Bool :=
  forceListBV8 cliCoins0 fun c0 =>
  let pieces :=
    [c0.take 32] ++
    (List.range 32).map (fun j => slice c0 (32 + 4 * j) 4) ++
    [c0.drop 160]
  (pieces.all (fun p => !p.isEmpty)) &&
  (pieces.flatten == c0) &&
  (c0.take 32 == b0Bytes) &&
  (c0.drop 160 == dhsBytes) &&
  ((List.range 32).all fun j =>
    ((slice c0 (32 + 4 * j) 4).length == 4) &&
    ((slice c0 (32 + 4 * j) 4).head? == compKyberE0[j]?)) &&
  (b0Bytes.length == 32) &&
  (compKyberE0.length == 32) &&
  (dhsBytes.length == 32) &&
  (cBBytes.length == 64) &&
  decide (ptBytes.length < 32) &&
  (hbAliceId.length == 32) &&
  (hbBobId.length == 32) &&
  (hbSpk.length == 32)

private theorem check_cliCoins0Pieces_b : checkCliCoins0PiecesFast = true := by
  decide +kernel

private theorem check_cliCoins0Pieces :
    ((cliCoins0Pieces.all (fun p => !p.isEmpty)) &&
     (cliCoins0Pieces.flatten == cliCoins0) &&
     (cliCoins0.take 32 == b0Bytes) &&
     (cliCoins0.drop 160 == dhsBytes) &&
     ((List.range 32).all fun j =>
       ((slice cliCoins0 (32 + 4 * j) 4).length == 4) &&
       ((slice cliCoins0 (32 + 4 * j) 4).head? == compKyberE0[j]?)) &&
     (b0Bytes.length == 32) &&
     (compKyberE0.length == 32) &&
     (dhsBytes.length == 32) &&
     (cBBytes.length == 64) &&
     decide (ptBytes.length < 32) &&
     (hbAliceId.length == 32) &&
     (hbBobId.length == 32) &&
     (hbSpk.length == 32)) = true := by
  have h := check_cliCoins0Pieces_b
  unfold checkCliCoins0PiecesFast at h
  rw [forceListBV8_eq] at h
  exact h

theorem cliCoins0Pieces_nonempty : ∀ p ∈ cliCoins0Pieces, p ≠ [] := by
  intro p hp
  have h := check_cliCoins0Pieces
  simp only [Bool.and_eq_true] at h
  have hall := List.all_eq_true.mp h.1.1.1.1.1.1.1.1.1.1.1.1 p hp
  intro hnil; rw [hnil] at hall; cases hall

theorem cliCoins0Pieces_flatten : cliCoins0Pieces.flatten = cliCoins0 := by
  have h := check_cliCoins0Pieces
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.2

theorem cliCoins0_take32_eq : cliCoins0.take 32 = b0Bytes := by
  have h := check_cliCoins0Pieces
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.2

theorem cliCoins0_drop160_eq : cliCoins0.drop 160 = dhsBytes := by
  have h := check_cliCoins0Pieces
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.2

theorem cliCoins0_kyberSlice (j : Nat) (hj : j < 32) :
    (slice cliCoins0 (32 + 4 * j) 4).length = 4 ∧
    (slice cliCoins0 (32 + 4 * j) 4).head? = compKyberE0[j]? := by
  have h := check_cliCoins0Pieces
  simp only [Bool.and_eq_true] at h
  have hj' := List.all_eq_true.mp h.1.1.1.1.1.1.1.1.2 j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, beq_iff_eq] at hj'
  exact hj'

theorem b0Bytes_len32 : b0Bytes.length = 32 := by
  have h := check_cliCoins0Pieces; simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.2

theorem compKyberE0_len32 : compKyberE0.length = 32 := by
  have h := check_cliCoins0Pieces; simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.2

theorem dhsBytes_len32 : dhsBytes.length = 32 := by
  have h := check_cliCoins0Pieces; simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.2

theorem cBBytes_len64 : cBBytes.length = 64 := by
  have h := check_cliCoins0Pieces; simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.2

theorem ptBytes_lt32 : ptBytes.length < 32 := by
  have h := check_cliCoins0Pieces; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

theorem hbAliceId_len32 : hbAliceId.length = 32 := by
  have h := check_cliCoins0Pieces; simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.2

theorem hbBobId_len32 : hbBobId.length = 32 := by
  have h := check_cliCoins0Pieces; simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

theorem hbSpk_len32 : hbSpk.length = 32 := by
  have h := check_cliCoins0Pieces; simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallCerts
