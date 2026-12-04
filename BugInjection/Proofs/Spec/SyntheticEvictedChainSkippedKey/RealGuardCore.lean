/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.ElfBinding
public import BugInjection.Mutants.Synthetic.Bug08.Witness
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.DefsI0 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.EvChainUnreach -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.EvReachInvariants -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.TraceEvents -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealSha256 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealX25519 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealMlkemEnc1 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.StateLits0 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.StateLits1 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.StateLits2 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.StateLits3 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.CompHooks0Guard -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealGuard -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealSha512 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyber -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel
import BugInjection.Proofs.Spec.Common443.CompI0Laws
import Symbolic.Proofs.Refinement.Composed.Cli.SDet.FilesOfAlg
import Symbolic.Proofs.Refinement.Composed.Cli.SDet.InputsInj
import Symbolic.Proofs.Refinement.Composed.Cli.SDet.ModelCongr
import Symbolic.Proofs.Refinement.Composed.Cli.SDet.ModelCongrD7
import Symbolic.Proofs.SpecLemmas.CliPureBytes
import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridgeAux

/-!
# Shared Real-Hook Guard Infrastructure for `EvictedChainSkippedKeyCli`

Defines the certified table-accelerated hybrid `evRealP0Hybrid = realP0`, the concrete `PqParty`
states (`evAlice0..evAlice11`, `evBob0..evBob10`) backed directly by checkpointed ground literals
(`stA1Lit..stA11Lit`, `stB1Lit..stB10Lit` from `StateLits0..3`) with fast directory snapshots
(`evAlice0Files..evAlice11Files`, `evBob0Files..evBob10Files`), and the generic single-step
`ReachAliceReal` / `ReachBobReal` / `DirsAgreeOnInput` / `ModelAgreesOnInput` combinators used by
all 12 parallel `RealGuard*` shards covering the 23 reachable-input calls `0..21` and `23` (Calls
`22` and `24` have 6-chain mutant inputs and are discharged vacuously by `EvChainUnreach`).
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuardCore

open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (GhostState IdentityKey PublicKey SessionState SignalMessage)
open CryptoVerification.E2E (
  PEParams PreKeyBundleFields PreKeyMessageFields ReachablePqxdhSession RecordExtras
  djbKey encodeRecordUnderExtras fitVec initiateState initiateTapeLen initiatorRecordExtras
  keyPairOf partyAddressName pqxdhSessionParams pqxdhSpqrSession recvPrekeyState
  responderRecordExtras wirePrekey wireWhisper
)
open CryptoVerification.E2E.Record (
  ghostAfterRecv receive_eq_afterRecv send_eq_afterSend
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession (
  Inputs PqParty PqxdhPartyInSpecDomain baseKeysFile bundleDir coinsFile encodeDir filesOf
  lastResortKyberPreKeyFile oneTimeKyberPreKeyFile oneTimePreKeyFile oneTimeRecordBytes
  partyAddress pqInitInputs pqInputs pqRecvInputs pqRecvWhisperModel pqSendInputs
  pqxdhSessionDecryptModel preKeysNamedBy publicBundleOf signedPreKeyFile signedRecordBytes
  stdioPaths
)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement.Cli (BundleFilesFlat realCliHooks)
open DY.Libsignal.Composed.Refinement.Cli.ElfGuard (
  DirsAgreeOnInput InputsEquiv ModelAgreesOnInput preKeyOfBody?
)
open DY.Libsignal.Composed.Refinement.Cli.SDet (
  PqPartyEquiv RegularFileList encodeRecordX_eq_of_pqSessionEquiv filesOf_append_of_regular
  inputsEquiv_pqRecvWhisper_extract inputsEquiv_pqSendInputs_pqRecvInputs_false
  mem_of_filesOf_eq_some normalizePath_dir_nat_suf pqRecvInputs_pqInitInputsF_false
  regularFileList_bundle_files regularFileList_coins regularFileList_encodeDir
)
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compKyberCt0)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard (
  checkInitEqAt checkPartyWF checkRecvPrekeyEqAt checkSendEqAt checkTryDecryptEqAt dummyX
  encodeDirFast inputsEquiv_symm inputsEquiv_trans optEqBool pqPartyEquiv_of_checkPartyWF
  pqxdhSessionParamsFast pubKeyEqBool recvPrekeyCoreFast serializedPartyAddressesFast
  serviceIdParseFast sessionStateEqBool signalMsgEqBool textBytesFast
  tryDecrypt_eq_of_checkTryDecryptEqAt
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealGuard (
  eq_of_sessionPairOptEqBool initiateStateFast initiateState_eq_fast realP0 recordExtrasEqBool
  recvPrekeyStateFast recvPrekeyState_eq_fast sessionPairOptEqBool
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyber (
  kyberDecapsHybrid kyberDecapsHybrid_eq kyberEncapsHybrid kyberEncapsHybrid_eq
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealSha512 (
  sha512CompressTabled sha512CompressTabled_eq_ref
)
open Symbolic.BugInjection.Proofs.Common443.CompI0Laws (leBytes_length)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsI0 (
  evictedHooks0 evictedLookupPub evictedPubOfIdx evictedPubOfIdx_length evictedSecretIdx
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.EvChainUnreach (evP0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.EvReachInvariants (
  checkNotRawDir checkNotTag4Key encodeRecordUnderExtras_setIds_length_le
  eq_setIds_of_alice_exact initiateState_setIds not_rawDir_of_checkNotRawDir
  not_tag4Key_of_checkNotTag4Key reachable_evP0_alice_exact_or_tag4
  reachable_rawDir0_or_responder setIds
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealMlkemEnc1 (
  evMlkemHybrid evMlkemHybrid_eq
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealSha256 (
  evictedSha256CompressTabled evictedSha256CompressTabled_eq_spqr
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealX25519 (
  evictedLookupPub_eq_x25519Pubkey_of_secretIdx evictedX25519DhFast evictedX25519DhFast_eq_ref
  evictedX25519PubFast evictedX25519PubFast_eq_ref
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.StateLits0 (
  stA1Lit stA2Lit stA3Lit stA4Lit stA5Lit stA6Lit
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.StateLits1 (
  stA7Lit stA8Lit stA9Lit stA10Lit stA11Lit
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.StateLits2 (
  stB1Lit stB2Lit stB3Lit stB4Lit stB5Lit
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.StateLits3 (
  stB6Lit stB7Lit stB8Lit stB9Lit stB10Lit
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.TraceEvents (
  body2Bytes coins0Bytes coins1Bytes coins2Bytes coins3Bytes coins4Bytes coins5Bytes coins6Bytes
  coins7Bytes coins8Bytes coins9Bytes coins10Bytes coins11Bytes coins12Bytes coins13Bytes
  coins14Bytes coins15Bytes coins16Bytes coins17Bytes coins18Bytes coins19Bytes coins20Bytes
  coins21Bytes coins22Bytes coins23Bytes
)
open Symbolic.BugInjection.Synthetic.Witnesses.EvictedChainSkippedKeyCli (setup)
open Symbolic.Swarm.CREF.Cli (recordScopeP_of_encodeRecordX_length)

public section
set_option autoImplicit false
set_option maxRecDepth 400000

/-! ## Certified Hybrid `evRealP0Hybrid = realP0` -/

/-- Table-accelerated `PEParams` certified equal to `realP0` (`realCliHooks`), combining
`evictedSha256CompressTabled` (591 certified SHA-256 rows), `RealX25519` (`Fin 16` RFC 7748 cache),
and `evMlkemHybrid` (`RealMlkemEnc1` Call 12 `encaps1` cache) with shared `CompHooks0Real{Sha512,Kyber}` caches. -/
@[expose] noncomputable def evRealP0Hybrid : PEParams :=
  ⟨{ F := evictedSha256CompressTabled
     E := CryptoGames.AES256.aes256Enc
     D := CryptoGames.AES256.aes256Dec
     X := evictedX25519DhFast
     pubKey := evictedX25519PubFast },
   { F512 := sha512CompressTabled
     encaps := kyberEncapsHybrid
     decaps := kyberDecapsHybrid
     K := evMlkemHybrid }⟩

theorem realP0_eq_evHybrid : realP0 = evRealP0Hybrid := by
  unfold realP0 evRealP0Hybrid realCliHooks
  dsimp only
  rw [evictedSha256CompressTabled_eq_spqr, evictedX25519DhFast_eq_ref, evictedX25519PubFast_eq_ref,
      sha512CompressTabled_eq_ref, kyberEncapsHybrid_eq, kyberDecapsHybrid_eq, evMlkemHybrid_eq]
  rfl

@[expose] noncomputable def checkInitEqRealEv := checkInitEqAt evP0 evRealP0Hybrid
@[expose] noncomputable def checkSendEqRealEv := checkSendEqAt evP0 evRealP0Hybrid
@[expose] noncomputable def checkRecvPrekeyEqRealEv := checkRecvPrekeyEqAt evP0 evRealP0Hybrid

/-! ## Concrete Inputs, Coin Vectors, and Ground-Literal `PqParty` States -/

@[expose] def evPubVec (sk : HwBytes) : List.Vector (BitVec 8) 32 :=
  fitVec 32 (evictedLookupPub (CryptoGames.Ratchet.clampScalar (fitVec 32 sk)).toList)

@[expose] def evBundleFields : PreKeyBundleFields where
  regId := setup.regIdB
  opk := none
  spkId := setup.spkId
  spkPub := evPubVec setup.spk
  spkSig := fitVec 64 setup.spkSig
  kpkId := setup.kpkId
  kpkPub := fitVec 1568 setup.kyberPk
  kpkSig := fitVec 64 setup.kyberPkSig
  idPub := evPubVec setup.bobId

@[expose] def evTape0 : List.Vector (BitVec 8) initiateTapeLen :=
  fitVec initiateTapeLen coins0Bytes

@[expose] def evCoins1Vec : List.Vector (BitVec 8) 64 := fitVec 64 coins1Bytes
@[expose] def evCoins2Vec : List.Vector (BitVec 8) 64 := fitVec 64 coins2Bytes
@[expose] def evCoins4Vec : List.Vector (BitVec 8) 64 := fitVec 64 coins4Bytes
@[expose] def evCoins6Vec : List.Vector (BitVec 8) 64 := fitVec 64 coins6Bytes
@[expose] def evCoins8Vec : List.Vector (BitVec 8) 64 := fitVec 64 coins8Bytes
@[expose] def evCoins10Vec : List.Vector (BitVec 8) 64 := fitVec 64 coins10Bytes
@[expose] def evCoins12Vec : List.Vector (BitVec 8) 64 := fitVec 64 coins12Bytes
@[expose] def evCoins14Vec : List.Vector (BitVec 8) 64 := fitVec 64 coins14Bytes
@[expose] def evCoins16Vec : List.Vector (BitVec 8) 64 := fitVec 64 coins16Bytes
@[expose] def evCoins18Vec : List.Vector (BitVec 8) 64 := fitVec 64 coins18Bytes
@[expose] def evCoins20Vec : List.Vector (BitVec 8) 64 := fitVec 64 coins20Bytes
@[expose] def evCoins22Vec : List.Vector (BitVec 8) 64 := fitVec 64 coins22Bytes

@[expose] def evRc3 : BitVec 256 := bytesToKey32 coins3Bytes
@[expose] def evRc5 : BitVec 256 := bytesToKey32 coins5Bytes
@[expose] def evRc7 : BitVec 256 := bytesToKey32 coins7Bytes
@[expose] def evRc9 : BitVec 256 := bytesToKey32 coins9Bytes
@[expose] def evRc11 : BitVec 256 := bytesToKey32 coins11Bytes
@[expose] def evRc13 : BitVec 256 := bytesToKey32 coins13Bytes
@[expose] def evRc15 : BitVec 256 := bytesToKey32 coins15Bytes
@[expose] def evRc17 : BitVec 256 := bytesToKey32 coins17Bytes
@[expose] def evRc19 : BitVec 256 := bytesToKey32 coins19Bytes
@[expose] def evRc21 : BitVec 256 := bytesToKey32 coins21Bytes
@[expose] def evRc23 : BitVec 256 := bytesToKey32 coins23Bytes

@[expose] def evBody2 : HwBytes := body2Bytes

@[expose] def evDummyMsg : PreKeyMessageFields where
  regId := 0
  opkId := none
  spkId := 0
  kpkId := 0
  kyberCt := List.Vector.replicate 1568 0#8
  baseKey := List.Vector.replicate 32 0#8
  idPub := List.Vector.replicate 32 0#8
  inner := []

@[expose] def evMsg2 : PreKeyMessageFields :=
  (preKeyOfBody? evBody2).getD evDummyMsg

@[expose] def evAlice0 : PqParty where
  party := .A
  me := { idPriv := fitVec 32 setup.aliceId, regId := setup.regIdA }
  peerId := some ⟨⟨evPubVec setup.bobId⟩⟩
  session := none
  signed := []
  oneTime := []
  kyberOneTime := []
  kyberLastResort := []

@[expose] def evBob0 : PqParty where
  party := .B
  me := { idPriv := fitVec 32 setup.bobId, regId := setup.regIdB }
  peerId := some ⟨⟨evPubVec setup.aliceId⟩⟩
  session := none
  signed :=
    [(setup.spkId, { priv := fitVec 32 setup.spk, sig := fitVec 64 setup.spkSig, timestamp := 0#64 })]
  oneTime := []
  kyberOneTime := []
  kyberLastResort :=
    [(setup.kpkId,
      { pub := fitVec 1568 setup.kyberPk
        sec := fitVec 3168 (setup.kyberSec.drop 1)
        sig := fitVec 64 setup.kyberPkSig
        timestamp := 0#64 },
      [])]

@[expose] def evBobUsed : PqParty where
  party := .B
  me := { idPriv := fitVec 32 setup.bobId, regId := setup.regIdB }
  peerId := some ⟨⟨evPubVec setup.aliceId⟩⟩
  session := none
  signed :=
    [(setup.spkId, { priv := fitVec 32 setup.spk, sig := fitVec 64 setup.spkSig, timestamp := 0#64 })]
  oneTime := []
  kyberOneTime := []
  kyberLastResort :=
    [(setup.kpkId,
      { pub := fitVec 1568 setup.kyberPk
        sec := fitVec 3168 (setup.kyberSec.drop 1)
        sig := fitVec 64 setup.kyberPkSig
        timestamp := 0#64 },
      [(setup.spkId, evMsg2.baseKey)])]

@[expose] def evAliceBaseKey : PublicKey :=
  ⟨⟨evictedPubOfIdx ⟨3, by decide⟩, evictedPubOfIdx_length ⟨3, by decide⟩⟩⟩

@[expose] def evAliceX0 : RecordExtras :=
  initiatorRecordExtras evAlice0.me evBundleFields evAliceBaseKey ⟨compKyberCt0, leBytes_length 1568 _⟩

@[expose] def evBobX0 : RecordExtras :=
  responderRecordExtras evBob0.me evMsg2

@[expose] def mkEvAlice (s : SessionState HwBytes) : PqParty :=
  { evAlice0 with session := some (evAliceX0, ⟨.A, s, 0, [0]⟩) }

@[expose] def mkEvBob (s : SessionState HwBytes) : PqParty :=
  { evBobUsed with session := some (evBobX0, ⟨.B, s, 1, [1]⟩) }

@[expose] def evAlice1 : PqParty := mkEvAlice stA1Lit
@[expose] def evAlice2 : PqParty := mkEvAlice stA2Lit
@[expose] def evAlice3 : PqParty := mkEvAlice stA3Lit
@[expose] def evAlice4 : PqParty := mkEvAlice stA4Lit
@[expose] def evAlice5 : PqParty := mkEvAlice stA5Lit
@[expose] def evAlice6 : PqParty := mkEvAlice stA6Lit
@[expose] def evAlice7 : PqParty := mkEvAlice stA7Lit
@[expose] def evAlice8 : PqParty := mkEvAlice stA8Lit
@[expose] def evAlice9 : PqParty := mkEvAlice stA9Lit
@[expose] def evAlice10 : PqParty := mkEvAlice stA10Lit
@[expose] def evAlice11 : PqParty := mkEvAlice stA11Lit

@[expose] def evBob1 : PqParty := mkEvBob stB1Lit
@[expose] def evBob2 : PqParty := mkEvBob stB2Lit
@[expose] def evBob3 : PqParty := mkEvBob stB3Lit
@[expose] def evBob4 : PqParty := mkEvBob stB4Lit
@[expose] def evBob5 : PqParty := mkEvBob stB5Lit
@[expose] def evBob6 : PqParty := mkEvBob stB6Lit
@[expose] def evBob7 : PqParty := mkEvBob stB7Lit
@[expose] def evBob8 : PqParty := mkEvBob stB8Lit
@[expose] def evBob9 : PqParty := mkEvBob stB9Lit
@[expose] def evBob10 : PqParty := mkEvBob stB10Lit

@[expose] def evAlice0Files : List (String × HwBytes) := encodeDirFast evP0 evAlice0
@[expose] def evAlice1Files : List (String × HwBytes) := encodeDirFast evP0 evAlice1
@[expose] def evAlice2Files : List (String × HwBytes) := encodeDirFast evP0 evAlice2
@[expose] def evAlice3Files : List (String × HwBytes) := encodeDirFast evP0 evAlice3
@[expose] def evAlice4Files : List (String × HwBytes) := encodeDirFast evP0 evAlice4
@[expose] def evAlice5Files : List (String × HwBytes) := encodeDirFast evP0 evAlice5
@[expose] def evAlice6Files : List (String × HwBytes) := encodeDirFast evP0 evAlice6
@[expose] def evAlice7Files : List (String × HwBytes) := encodeDirFast evP0 evAlice7
@[expose] def evAlice8Files : List (String × HwBytes) := encodeDirFast evP0 evAlice8
@[expose] def evAlice9Files : List (String × HwBytes) := encodeDirFast evP0 evAlice9
@[expose] def evAlice10Files : List (String × HwBytes) := encodeDirFast evP0 evAlice10
@[expose] def evAlice11Files : List (String × HwBytes) := encodeDirFast evP0 evAlice11

@[expose] def evBob0Files : List (String × HwBytes) := encodeDirFast evP0 evBob0
@[expose] def evBob1Files : List (String × HwBytes) := encodeDirFast evP0 evBob1
@[expose] def evBob2Files : List (String × HwBytes) := encodeDirFast evP0 evBob2
@[expose] def evBob3Files : List (String × HwBytes) := encodeDirFast evP0 evBob3
@[expose] def evBob4Files : List (String × HwBytes) := encodeDirFast evP0 evBob4
@[expose] def evBob5Files : List (String × HwBytes) := encodeDirFast evP0 evBob5
@[expose] def evBob6Files : List (String × HwBytes) := encodeDirFast evP0 evBob6
@[expose] def evBob7Files : List (String × HwBytes) := encodeDirFast evP0 evBob7
@[expose] def evBob8Files : List (String × HwBytes) := encodeDirFast evP0 evBob8
@[expose] def evBob9Files : List (String × HwBytes) := encodeDirFast evP0 evBob9
@[expose] def evBob10Files : List (String × HwBytes) := encodeDirFast evP0 evBob10

/-! ## Real-Hook Reachability Predicates -/

/-- Alice reachability under `realP0`, quantified over arbitrary `(sId, kId)` signed/Kyber pre-key IDs
so `pendingPreKey = false` calls (`6, 9, 10, 13, 14, 17, 18, 21, 22`) discharge cleanly without
re-proving `sId`/`kId` equality. -/
@[expose] def ReachAliceReal (s : SessionState HwBytes) : Prop :=
  ∀ sId kId : BitVec 32, ∃ gR,
    ReachablePqxdhSession realP0 evAlice0.me (setIds evAliceX0 sId kId) gR ∧
    gR.party = .A ∧ gR.session = s

/-- Bob reachability under `realP0` with fixed `evBobX0 = responderRecordExtras evBob0.me evMsg2`. -/
@[expose] def ReachBobReal (s : SessionState HwBytes) : Prop :=
  ∃ gR, ReachablePqxdhSession realP0 evBob0.me evBobX0 gR ∧ gR.party = .B ∧ gR.session = s

theorem setIds_evAliceX0_default :
    setIds evAliceX0 setup.spkId setup.kpkId = evAliceX0 := rfl

/-! ## Fast-Session and Equality Reflection Helpers -/

private theorem byteArray_loop_eq' (arr : Array UInt8) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop ⟨arr⟩ i r = r.reverse ++ arr.toList.drop i := by
  unfold ByteArray.toList.loop; split
  · next h =>
    have hi : i < arr.size := h; have his : i < arr.toList.length := by simpa using hi
    have hget : (ByteArray.mk arr).get! i = arr.toList[i]'his := by
      simp [ByteArray.get!, getElem!_pos arr i hi]
    rw [byteArray_loop_eq' arr (i + 1) ((ByteArray.mk arr).get! i :: r), hget,
      List.reverse_cons, List.append_assoc, List.singleton_append, List.drop_eq_getElem_cons his]
  · next h =>
    have hi : arr.toList.length ≤ i := by have : ¬ i < arr.size := h; simp at *; omega
    rw [List.drop_eq_nil_of_le hi, List.append_nil]
termination_by arr.size - i
decreasing_by have : i < arr.size := ‹_›; omega

private theorem toUTF8_eq_flatMap (s : String) :
    s.toUTF8.toList = s.toList.flatMap String.utf8EncodeChar := by
  conv_lhs => rw [← String.ofList_toList (s := s)]
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList, List.utf8Encode]
  have h1 : (s.toList.flatMap String.utf8EncodeChar).toByteArray =
      ⟨(s.toList.flatMap String.utf8EncodeChar).toArray⟩ := by
    ext1; exact List.data_toByteArray
  rw [ByteArray.toList.eq_1, h1, byteArray_loop_eq']; simp

theorem pqxdhSessionParams_eq_fast' (W : PEParams) :
    pqxdhSessionParams W = pqxdhSessionParamsFast W := by
  have hs : ∀ input, CryptoVerification.LibsignalTripleRatchetRepr.serviceIdParse
      CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse input = serviceIdParseFast input := by
    intro input
    simp only [CryptoVerification.LibsignalTripleRatchetRepr.serviceIdParse, serviceIdParseFast,
      CryptoVerification.LibsignalTripleRatchetRepr.pniPrefix_word]
  have hut : ∀ P : CryptoGames.Party,
      CryptoVerification.LibsignalTripleRatchetRepr.utf8 (partyAddressName P) =
        textBytesFast (partyAddressName P) := by
    intro P
    unfold CryptoVerification.LibsignalTripleRatchetRepr.utf8
    rw [toUTF8_eq_flatMap]
    cases P <;> rfl
  have ha : ∀ p q, CryptoVerification.E2E.serializedPartyAddresses
      CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse p q =
        serializedPartyAddressesFast p q := by
    intro p q
    simp only [CryptoVerification.E2E.serializedPartyAddresses, serializedPartyAddressesFast, hut, hs]
  simp only [pqxdhSessionParams, pqxdhSessionParamsFast, ha]

theorem eq_of_sessionStateEqBool' {s₁ s₂ : SessionState HwBytes}
    (h : sessionStateEqBool s₁ s₂ = true) : s₁ = s₂ := by
  rcases s₁ with ⟨sv1, li1, ri1, rk1, pc1, sc1, rc1, ppk1, pq1⟩
  rcases s₂ with ⟨sv2, li2, ri2, rk2, pc2, sc2, rc2, ppk2, pq2⟩
  dsimp only [sessionStateEqBool] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hsv, hli⟩, hri⟩, hrk⟩, hpc⟩, hsc⟩, hrc⟩, hppk⟩, hpq⟩
  have hli' : li1 = li2 := by
    rcases li1 with ⟨⟨v1⟩⟩; rcases li2 with ⟨⟨v2⟩⟩
    dsimp only [CliExec.CompHooks0Guard.idKeyEqBool, pubKeyEqBool] at hli
    exact congrArg (IdentityKey.mk ∘ PublicKey.mk) (List.Vector.eq _ _ (beq_iff_eq.mp hli))
  have hri' : ri1 = ri2 := by
    cases ri1 <;> cases ri2 <;> try cases hri
    · rfl
    · rename_i a b; rcases a with ⟨⟨v1⟩⟩; rcases b with ⟨⟨v2⟩⟩
      dsimp only [optEqBool, CliExec.CompHooks0Guard.idKeyEqBool, pubKeyEqBool] at hri
      exact congrArg (some ∘ IdentityKey.mk ∘ PublicKey.mk) (List.Vector.eq _ _ (beq_iff_eq.mp hri))
  have hsc' : sc1 = sc2 := by
    cases sc1 <;> cases sc2 <;> try cases hsc
    · rfl
    · rename_i a b
      rcases a with ⟨⟨⟨vp1⟩, ⟨vs1⟩⟩, ⟨ck1, ci1⟩⟩
      rcases b with ⟨⟨⟨vp2⟩, ⟨vs2⟩⟩, ⟨ck2, ci2⟩⟩
      dsimp only [optEqBool, CliExec.CompHooks0Guard.senderChainEqBool, CliExec.CompHooks0Guard.keyPairEqBool,
        pubKeyEqBool, CliExec.CompHooks0Guard.privKeyEqBool, CliExec.CompHooks0Guard.chainKeyEqBool] at hsc
      simp only [Bool.and_eq_true, beq_iff_eq] at hsc
      rcases hsc with ⟨⟨hp, hs⟩, hck, hci⟩
      rw [List.Vector.eq _ _ hp, List.Vector.eq _ _ hs, hck, hci]
  have hrc' : rc1 = rc2 := by
    have hrec : ∀ l1 l2,
        CliExec.CompHooks0Guard.listEqBool CliExec.CompHooks0Guard.recvChainEqBool l1 l2 = true → l1 = l2 := by
      intro l1
      induction l1 with
      | nil => intro l2 hl; cases l2 <;> first | rfl | cases hl
      | cons c1 tl1 ih =>
        intro l2 hl; cases l2 with
        | nil => cases hl
        | cons c2 tl2 =>
          dsimp only [CliExec.CompHooks0Guard.listEqBool] at hl
          obtain ⟨hc, htl⟩ := (Bool.and_eq_true _ _).mp hl
          rcases c1 with ⟨⟨sr1⟩, ck1, mk1⟩
          rcases c2 with ⟨⟨sr2⟩, ck2, mk2⟩
          dsimp only [CliExec.CompHooks0Guard.recvChainEqBool, pubKeyEqBool] at hc
          obtain ⟨⟨hsr, hck⟩, hmk⟩ := (Bool.and_eq_true _ _).mp hc |>.imp_left (Bool.and_eq_true _ _).mp
          have hsr' : sr1 = sr2 := List.Vector.eq _ _ (beq_iff_eq.mp hsr)
          have hck' : ck1 = ck2 := by
            cases ck1 <;> cases ck2 <;> try cases hck
            · rfl
            · rename_i k1 k2; rcases k1 with ⟨v1, i1⟩; rcases k2 with ⟨v2, i2⟩
              dsimp only [optEqBool, CliExec.CompHooks0Guard.chainKeyEqBool] at hck
              obtain ⟨hv, hi⟩ := (Bool.and_eq_true _ _).mp hck
              rw [beq_iff_eq.mp hv, beq_iff_eq.mp hi]
          have hmk' : mk1 = mk2 := by
            have hmkRec : ∀ m1 m2,
                CliExec.CompHooks0Guard.listEqBool CliExec.CompHooks0Guard.msgKeyGenEqBool m1 m2 = true → m1 = m2 := by
              intro m1
              induction m1 with
              | nil => intro m2 hm; cases m2 <;> first | rfl | cases hm
              | cons g1 r1 ihm =>
                intro m2 hm; cases m2 with
                | nil => cases hm
                | cons g2 r2 =>
                  dsimp only [CliExec.CompHooks0Guard.listEqBool, CliExec.CompHooks0Guard.msgKeyGenEqBool] at hm
                  obtain ⟨h12, hr⟩ := (Bool.and_eq_true _ _).mp hm
                  rcases g1 with ⟨sd1, ct1⟩; rcases g2 with ⟨sd2, ct2⟩
                  obtain ⟨hsd, hct⟩ := (Bool.and_eq_true _ _).mp h12
                  dsimp only at hsd hct
                  rw [beq_iff_eq.mp hsd, beq_iff_eq.mp hct, ihm r2 hr]
            exact hmkRec mk1 mk2 hmk
          rw [hsr', hck', hmk', ih tl2 htl]
    exact hrec rc1 rc2 hrc
  subst hsv hli' hri' hrk hpc hsc' hrc' hppk hpq
  rfl

theorem eq_of_signalMsgEqBool' {a b : SignalMessage}
    (h : signalMsgEqBool a b = true) : a = b := by
  rcases a with ⟨mv1, ⟨pk1⟩, c1, pc1, ct1, pq1, ad1, ser1⟩
  rcases b with ⟨mv2, ⟨pk2⟩, c2, pc2, ct2, pq2, ad2, ser2⟩
  dsimp only [signalMsgEqBool, pubKeyEqBool] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  rw [h1, List.Vector.eq _ _ h2, h3, h4, h5, h6, h7, h8]

theorem eq_of_recordExtrasEqBool' {a b : RecordExtras}
    (h : recordExtrasEqBool a b = true) : a = b := by
  rcases a with ⟨⟨pk1, sp1, ⟨bk1⟩, ts1⟩, ky1, rr1, lr1, ab1⟩
  rcases b with ⟨⟨pk2, sp2, ⟨bk2⟩, ts2⟩, ky2, rr2, lr2, ab2⟩
  dsimp only [recordExtrasEqBool] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hpk, hsp⟩, hbk⟩, hts⟩, hky⟩, hrr⟩, hlr⟩, hab⟩
  have hky' : ky1 = ky2 := by
    cases ky1 <;> cases ky2 <;> try cases hky
    · rfl
    · rename_i k1 k2; rcases k1 with ⟨i1, c1⟩; rcases k2 with ⟨i2, c2⟩
      dsimp only [optEqBool] at hky
      rcases (Bool.and_eq_true _ _).mp hky with ⟨hi, hc⟩
      rw [beq_iff_eq.mp hi, beq_iff_eq.mp hc]
  rw [hpk, hsp, List.Vector.eq _ _ hbk, hts, hky', hrr, hlr, hab]

/-! ## Setup-Key Membership Transfer & `encodeDir evP0 st = encodeDir realP0 st` -/

@[expose] def checkSecretInTableEv (sk : List.Vector (BitVec 8) 32) : Bool :=
  (evictedSecretIdx (CryptoGames.Ratchet.clampScalar sk).toList).isSome

@[expose] def checkPartyKeysInTableEv (st₀ : PqParty) : Bool :=
  checkSecretInTableEv st₀.me.idPriv &&
  st₀.signed.all (fun (_, k) => checkSecretInTableEv k.priv) &&
  st₀.oneTime.all (fun (_, opt) => match opt with | some sk => checkSecretInTableEv sk | none => true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem check_evAlice0_wf : checkPartyWF evP0 evAlice0 = true := by rfl_kernel

set_option maxRecDepth 4000000 in
theorem check_evAlice0_keys : checkPartyKeysInTableEv evAlice0 = true := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem check_evBob0_wf : checkPartyWF evP0 evBob0 = true := by rfl_kernel

set_option maxRecDepth 4000000 in
theorem check_evBob0_keys : checkPartyKeysInTableEv evBob0 = true := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem check_evBobUsed_wf : checkPartyWF evP0 evBobUsed = true := by rfl_kernel

theorem check_evBobUsed_keys : checkPartyKeysInTableEv evBobUsed = true := check_evBob0_keys

@[expose] def checkAliceLen64 (s : SessionState HwBytes) : Bool :=
  decide ((encodeRecordUnderExtras (fun _ => evAliceX0) ⟨.A, s, 0, [0]⟩).length + 64 < 2 ^ 31)

@[expose] def checkBobLen (s : SessionState HwBytes) : Bool :=
  decide ((encodeRecordUnderExtras (fun _ => evBobX0) ⟨.B, s, 1, [1]⟩).length < 2 ^ 31)

theorem checkPartyWF_mkEvAlice {s : SessionState HwBytes}
    (hlen : checkAliceLen64 s = true) :
    checkPartyWF evP0 (mkEvAlice s) = true := by
  have hbase := check_evAlice0_wf
  have hlt : (encodeRecordUnderExtras (fun _ => evAliceX0) ⟨.A, s, 0, [0]⟩).length + 64 < 2 ^ 31 :=
    of_decide_eq_true hlen
  unfold checkPartyWF at hbase ⊢
  dsimp only [mkEvAlice] at ⊢
  simp only [Bool.and_eq_true] at hbase ⊢
  obtain ⟨⟨⟨⟨⟨_, hall⟩, hnd1⟩, hnd2⟩, hnd3⟩, hnd4⟩ := hbase
  exact ⟨⟨⟨⟨⟨⟨decide_eq_true rfl, decide_eq_true (by omega)⟩, hall⟩, hnd1⟩, hnd2⟩, hnd3⟩, hnd4⟩

theorem checkPartyWF_mkEvBob {s : SessionState HwBytes}
    (hlen : checkBobLen s = true) :
    checkPartyWF evP0 (mkEvBob s) = true := by
  have hbase := check_evBobUsed_wf
  have hlt : (encodeRecordUnderExtras (fun _ => evBobX0) ⟨.B, s, 1, [1]⟩).length < 2 ^ 31 :=
    of_decide_eq_true hlen
  unfold checkPartyWF at hbase ⊢
  dsimp only [mkEvBob] at ⊢
  simp only [Bool.and_eq_true] at hbase ⊢
  obtain ⟨⟨⟨⟨⟨_, hall⟩, hnd1⟩, hnd2⟩, hnd3⟩, hnd4⟩ := hbase
  exact ⟨⟨⟨⟨⟨⟨decide_eq_true rfl, decide_eq_true hlt⟩, hall⟩, hnd1⟩, hnd2⟩, hnd3⟩, hnd4⟩

private theorem lookup_eq_some_of_mem_nodup {α β : Type} [DecidableEq α] :
    ∀ {l : List (α × β)} {k : α} {v : β},
      (l.map (·.1)).Nodup → (k, v) ∈ l → l.lookup k = some v
  | [], _, _, _, hmem => nomatch hmem
  | (k', v') :: tl, k, v, hnd, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with ⟨rfl, rfl⟩ | htl
    · simp [List.lookup]
    · have hne : (k == k') = false := by
        apply beq_eq_false_iff_ne.mpr
        intro heq; subst heq
        exact hnd.1 (List.mem_map.mpr ⟨(k, v), htl, rfl⟩)
      simp [List.lookup, hne, lookup_eq_some_of_mem_nodup hnd.2 htl]

private theorem mem_of_lookup_eq_some {α β : Type} [DecidableEq α] :
    ∀ {l : List (α × β)} {k : α} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => nomatch h
  | (k', v') :: tl, k, v, h => by
    simp only [List.lookup] at h
    cases hk : (k == k')
    · rw [hk] at h; exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)
    · rw [hk] at h; injection h with hv; rw [beq_iff_eq.mp hk, hv]; exact List.mem_cons_self ..

private theorem keyPairOf_ev_eq_real {sk : List.Vector (BitVec 8) 32}
    (h : checkSecretInTableEv sk = true) :
    keyPairOf evP0.C sk = keyPairOf realP0.C sk := by
  unfold checkSecretInTableEv at h
  cases hidx : evictedSecretIdx (CryptoGames.Ratchet.clampScalar sk).toList with
  | none => rw [hidx] at h; cases h
  | some _ =>
    unfold keyPairOf
    dsimp only [evP0, evictedHooks0, realP0, realCliHooks, CryptoGames.RFC7748.x25519PubFromSecretRef]
    congr 2
    apply List.Vector.eq
    exact evictedLookupPub_eq_x25519Pubkey_of_secretIdx hidx

theorem encodeDir_eq_real_of_pqPartyEquiv_ev {st st₀ : PqParty}
    (hst : PqPartyEquiv st st₀) (hKeys : checkPartyKeysInTableEv st₀ = true) :
    encodeDir evP0 st = encodeDir realP0 st := by
  unfold checkPartyKeysInTableEv at hKeys
  simp only [Bool.and_eq_true, List.all_eq_true] at hKeys
  rcases hKeys with ⟨⟨hMeKey, hSigKeys⟩, hOtKeys⟩
  unfold encodeDir
  have hMeEq : keyPairOf evP0.C st.me.idPriv = keyPairOf realP0.C st.me.idPriv := by
    rw [hst.me_eq]; exact keyPairOf_ev_eq_real hMeKey
  have hSigEq : st.signed.map (fun (i, k) => (signedPreKeyFile i, signedRecordBytes evP0.C i k)) =
      st.signed.map (fun (i, k) => (signedPreKeyFile i, signedRecordBytes realP0.C i k)) := by
    apply List.map_congr_left
    rintro ⟨id, k⟩ hmem
    have hlk : st₀.signed.lookup id = some k :=
      (hst.signed_lookup id).symm.trans (lookup_eq_some_of_mem_nodup hst.signed_nodup.1 hmem)
    have hkp := keyPairOf_ev_eq_real (hSigKeys (id, k) (mem_of_lookup_eq_some hlk))
    simp only [signedRecordBytes, hkp]
  have hOtEq : st.oneTime.map (fun x =>
        (oneTimePreKeyFile x.1, match x.2 with | some sk => oneTimeRecordBytes evP0.C x.1 sk | none => [])) =
      st.oneTime.map (fun x =>
        (oneTimePreKeyFile x.1, match x.2 with | some sk => oneTimeRecordBytes realP0.C x.1 sk | none => [])) := by
    apply List.map_congr_left
    rintro ⟨id, opt⟩ hmem
    cases opt with
    | none => rfl
    | some sk =>
      have hlk : st₀.oneTime.lookup id = some (some sk) :=
        (hst.oneTime_lookup id).symm.trans (lookup_eq_some_of_mem_nodup hst.oneTime_nodup.1 hmem)
      have hkp := keyPairOf_ev_eq_real (hOtKeys (id, some sk) (mem_of_lookup_eq_some hlk))
      simp only [oneTimeRecordBytes, hkp]
  rw [hMeEq]
  exact congrArg₂ List.append
    (congrArg₂ List.append
      (congrArg₂ List.append (congrArg₂ List.append rfl hSigEq) hOtEq)
      rfl)
    rfl

/-! ## Split Kernel Reflection Checkers & Single-Step Transition Builders -/

/-- Check `initiateStateFast W` against ground `(x, g)`. Running separately for `evP0` and
`evRealP0Hybrid` avoids holding both evaluation trees alive simultaneously. -/
@[expose] def checkInitStateEq (W : PEParams) (P : CryptoGames.Party)
    (me : CryptoVerification.E2E.LocalIdentity) (b : PreKeyBundleFields)
    (t : List.Vector (BitVec 8) initiateTapeLen) (x : RecordExtras)
    (g : GhostState HwBytes) : Bool :=
  sessionPairOptEqBool (initiateStateFast W P me b t) (some (x, g))

theorem initiateState_eq_of_checkInitStateEq {W W' : PEParams} (hW : W' = W)
    {P : CryptoGames.Party} {me : CryptoVerification.E2E.LocalIdentity}
    {b : PreKeyBundleFields} {t : List.Vector (BitVec 8) initiateTapeLen}
    {x : RecordExtras} {g : GhostState HwBytes}
    (h : checkInitStateEq W P me b t x g = true) :
    initiateState dummyX W' P me b t = some (x, g) := by
  rw [hW, initiateState_eq_fast]
  exact eq_of_sessionPairOptEqBool h

theorem reachAlice_of_checkInitStateEq
    (h : checkInitStateEq evRealP0Hybrid .A evAlice0.me evBundleFields evTape0
      evAliceX0 ⟨.A, stA1Lit, 0, [0]⟩ = true) :
    ReachAliceReal stA1Lit := by
  have hReal := initiateState_eq_of_checkInitStateEq realP0_eq_evHybrid h
  intro sId kId
  exact ⟨⟨.A, stA1Lit, 0, [0]⟩,
    ReachablePqxdhSession.initiate dummyX .A evAlice0.me
      { evBundleFields with spkId := sId, kpkId := kId } evTape0
      (setIds evAliceX0 sId kId) ⟨.A, stA1Lit, 0, [0]⟩
      (initiateState_setIds sId kId hReal),
    rfl, rfl⟩

/-- Check `recvPrekeyCoreFast` against ground `(pt₀, s₀)`. -/
@[expose] def checkRecvPrekeyAt (W : PEParams) (stInit : PqParty)
    (m₀ : PreKeyMessageFields) (rc₀ : BitVec 256)
    (pt₀ : HwBytes) (s₀ : SessionState HwBytes) : Bool :=
  match preKeysNamedBy stInit m₀ with
  | none => false
  | some k =>
    match recvPrekeyCoreFast dummyX W stInit.party stInit.me k m₀ rc₀ with
    | some (some (pt, s)) => (pt == pt₀) && sessionStateEqBool s s₀
    | _ => false

theorem recvPrekey_eq_of_checkRecvPrekeyAt {W W' : PEParams} (hW : W' = W)
    {stInit : PqParty} {m₀ : PreKeyMessageFields} {rc₀ : BitVec 256}
    {pt₀ : HwBytes} {s₀ : SessionState HwBytes}
    (h : checkRecvPrekeyAt W stInit m₀ rc₀ pt₀ s₀ = true) :
    ∃ k, preKeysNamedBy stInit m₀ = some k ∧
      recvPrekeyState dummyX W' stInit.party stInit.me k m₀ rc₀ =
        some (some (responderRecordExtras stInit.me m₀, ⟨stInit.party, s₀, 1, [1]⟩, pt₀)) := by
  unfold checkRecvPrekeyAt at h
  cases hk : preKeysNamedBy stInit m₀ with
  | none => rw [hk] at h; cases h
  | some k =>
    rw [hk] at h
    dsimp only at h
    cases hr : recvPrekeyCoreFast dummyX W stInit.party stInit.me k m₀ rc₀ with
    | none => rw [hr] at h; cases h
    | some o =>
      cases o with
      | none => rw [hr] at h; cases h
      | some ps =>
        rcases ps with ⟨pt, s⟩
        rw [hr] at h
        dsimp only at h
        obtain ⟨hpt, hs⟩ := (Bool.and_eq_true _ _).mp h
        have hptEq : pt = pt₀ := beq_iff_eq.mp hpt
        have hsEq : s = s₀ := eq_of_sessionStateEqBool' hs
        subst hptEq hsEq
        refine ⟨k, rfl, ?_⟩
        rw [hW, recvPrekeyState_eq_fast]
        unfold recvPrekeyStateFast
        rw [hr]
        rfl

theorem recvMap_eq_of_checkRecvPrekeyAt_pair {stInit : PqParty} {m₀ : PreKeyMessageFields}
    {rc₀ : BitVec 256} {pt₀ : HwBytes} {s₀ : SessionState HwBytes}
    (hEv : checkRecvPrekeyAt evP0 stInit m₀ rc₀ pt₀ s₀ = true)
    (hReal : checkRecvPrekeyAt evRealP0Hybrid stInit m₀ rc₀ pt₀ s₀ = true) :
    (preKeysNamedBy stInit m₀).map
        (fun k => recvPrekeyState dummyX evP0 stInit.party stInit.me k m₀ rc₀) =
      (preKeysNamedBy stInit m₀).map
        (fun k => recvPrekeyState dummyX realP0 stInit.party stInit.me k m₀ rc₀) := by
  obtain ⟨k1, hk1, hr1⟩ := recvPrekey_eq_of_checkRecvPrekeyAt rfl hEv
  obtain ⟨k2, hk2, hr2⟩ := recvPrekey_eq_of_checkRecvPrekeyAt realP0_eq_evHybrid hReal
  rw [hk1] at hk2; injection hk2 with hkEq; subst hkEq
  rw [hk1]
  simp only [Option.map_some, hr1, hr2]

theorem reachBob_of_checkRecvPrekeyAt {pt₀ : HwBytes}
    (hReal : checkRecvPrekeyAt evRealP0Hybrid evBob0 evMsg2 evRc3 pt₀ stB1Lit = true) :
    ReachBobReal stB1Lit := by
  obtain ⟨k, _, hr⟩ := recvPrekey_eq_of_checkRecvPrekeyAt realP0_eq_evHybrid hReal
  exact ⟨⟨.B, stB1Lit, 1, [1]⟩,
    ReachablePqxdhSession.recvPrekey dummyX .B evBob0.me k evMsg2 evRc3 evBobX0
      ⟨.B, stB1Lit, 1, [1]⟩ pt₀ hr,
    rfl, rfl⟩

/-- Combined single-pass `messageEncrypt` equivalence + checkpoint step check. Evaluates `W₁` once
and `W₂` once on ground `sPrev` and verifies both equal `(.ok msg, sNext)` with identical `msg`. -/
@[expose] noncomputable def checkSendEqAndStep (W₁ W₂ : PEParams) (party : CryptoGames.Party)
    (sPrev : SessionState HwBytes) (m₀ : HwBytes) (r₀ : List.Vector (BitVec 8) 64)
    (sNext : SessionState HwBytes) : Bool :=
  match SessionState.messageEncrypt W₁.C protoSignalCodec (pqxdhSpqrSession W₁)
      ((pqxdhSessionParamsFast W₁).sendAddrs party) m₀ r₀.toList sPrev,
    SessionState.messageEncrypt W₂.C protoSignalCodec (pqxdhSpqrSession W₂)
      ((pqxdhSessionParamsFast W₂).sendAddrs party) m₀ r₀.toList sPrev with
  | (.ok msg₁, s₁), (.ok msg₂, s₂) =>
    signalMsgEqBool msg₁ msg₂ && sessionStateEqBool s₁ sNext && sessionStateEqBool s₂ sNext
  | _, _ => false

theorem sendResults_of_checkSendEqAndStep {W₁ W₂ W₂' : PEParams} (hW : W₂' = W₂)
    {party : CryptoGames.Party} {sPrev sNext : SessionState HwBytes}
    {m₀ : HwBytes} {r₀ : List.Vector (BitVec 8) 64}
    (h : checkSendEqAndStep W₁ W₂ party sPrev m₀ r₀ sNext = true) :
    ∃ msg,
      SessionState.messageEncrypt W₁.C protoSignalCodec (pqxdhSpqrSession W₁)
        ((pqxdhSessionParams W₁).sendAddrs party) m₀ r₀.toList sPrev = (.ok msg, sNext) ∧
      SessionState.messageEncrypt W₂'.C protoSignalCodec (pqxdhSpqrSession W₂')
        ((pqxdhSessionParams W₂').sendAddrs party) m₀ r₀.toList sPrev = (.ok msg, sNext) := by
  unfold checkSendEqAndStep at h
  rw [hW, pqxdhSessionParams_eq_fast' W₁, pqxdhSessionParams_eq_fast' W₂]
  cases h1 : SessionState.messageEncrypt W₁.C protoSignalCodec (pqxdhSpqrSession W₁)
      ((pqxdhSessionParamsFast W₁).sendAddrs party) m₀ r₀.toList sPrev with
  | mk r1 s1 =>
    cases r1 with
    | error _ => rw [h1] at h; cases h
    | ok msg1 =>
      cases h2 : SessionState.messageEncrypt W₂.C protoSignalCodec (pqxdhSpqrSession W₂)
          ((pqxdhSessionParamsFast W₂).sendAddrs party) m₀ r₀.toList sPrev with
      | mk r2 s2 =>
        cases r2 with
        | error _ => rw [h1, h2] at h; cases h
        | ok msg2 =>
          rw [h1, h2] at h
          obtain ⟨⟨hm, hs1⟩, hs2⟩ := (Bool.and_eq_true _ _).mp h |>.imp_left (Bool.and_eq_true _ _).mp
          have hmEq := eq_of_signalMsgEqBool' hm
          have hs1Eq := eq_of_sessionStateEqBool' hs1
          have hs2Eq := eq_of_sessionStateEqBool' hs2
          subst hmEq hs1Eq hs2Eq
          exact ⟨msg1, rfl, rfl⟩

theorem sendMap_eq_of_checkSendEqAndStep {st₀ : PqParty} {x₀ : RecordExtras}
    {g₀ : GhostState HwBytes} {m₀ : HwBytes} {r₀ : List.Vector (BitVec 8) 64}
    {sNext : SessionState HwBytes}
    (hs : st₀.session = some (x₀, g₀))
    (h : checkSendEqAndStep evP0 evRealP0Hybrid g₀.party g₀.session m₀ r₀ sNext = true) :
    st₀.session.map (fun p => SessionState.messageEncrypt evP0.C protoSignalCodec
        (pqxdhSpqrSession evP0) ((pqxdhSessionParams evP0).sendAddrs p.2.party) m₀ r₀.toList p.2.session) =
      st₀.session.map (fun p => SessionState.messageEncrypt realP0.C protoSignalCodec
        (pqxdhSpqrSession realP0) ((pqxdhSessionParams realP0).sendAddrs p.2.party) m₀ r₀.toList p.2.session) := by
  obtain ⟨msg, h1, h2⟩ := sendResults_of_checkSendEqAndStep realP0_eq_evHybrid h
  rw [hs]
  simp only [Option.map_some, h1, h2]

theorem stepAlice_of_send_ev {sPrev sNext : SessionState HwBytes}
    {m : HwBytes} {r : List.Vector (BitVec 8) 64}
    (hLen64 : checkAliceLen64 sPrev = true)
    (hReachPrev : ReachAliceReal sPrev)
    (hStep : checkSendEqAndStep evP0 evRealP0Hybrid .A sPrev m r sNext = true) :
    ReachAliceReal sNext := by
  have hlt : (encodeRecordUnderExtras (fun _ => evAliceX0) ⟨.A, sPrev, 0, [0]⟩).length + 64 < 2 ^ 31 :=
    of_decide_eq_true hLen64
  obtain ⟨msg, _, hReal⟩ := sendResults_of_checkSendEqAndStep realP0_eq_evHybrid hStep
  intro sId kId
  obtain ⟨gR₀, hR₀, hpR₀, hsR₀⟩ := hReachPrev sId kId
  have hlenR₀ : (encodeRecordUnderExtras (fun _ => setIds evAliceX0 sId kId) gR₀).length < 2 ^ 31 := by
    have heqEnc : encodeRecordUnderExtras (fun _ => setIds evAliceX0 sId kId) gR₀ =
        encodeRecordUnderExtras (fun _ => setIds evAliceX0 sId kId) ⟨.A, sPrev, 0, [0]⟩ :=
      encodeRecordX_eq_of_pqSessionEquiv ⟨hpR₀, hsR₀, rfl, rfl, rfl, fun _ => rfl⟩
    rw [heqEnc]
    have hle := encodeRecordUnderExtras_setIds_length_le (x := evAliceX0) (g := ⟨.A, sPrev, 0, [0]⟩) sId kId
    omega
  have hSendStep := ReachablePqxdhSession.send (W := realP0) m r.toList hR₀ hlenR₀
  have hme : SessionState.messageEncrypt (pqxdhSessionParams realP0).C
      (pqxdhSessionParams realP0).codec (pqxdhSessionParams realP0).spqr
      ((pqxdhSessionParams realP0).sendAddrs gR₀.party) m r.toList gR₀.session =
      (.ok msg, sNext) := by
    change SessionState.messageEncrypt realP0.C protoSignalCodec (pqxdhSpqrSession realP0)
        ((pqxdhSessionParams realP0).sendAddrs gR₀.party) m r.toList gR₀.session = _
    rw [hpR₀, hsR₀]; exact hReal
  refine ⟨((pqxdhSessionParams realP0).send gR₀ m r.toList).1, hSendStep, ?_, ?_⟩
  · rw [send_eq_afterSend, hme]; exact hpR₀
  · rw [send_eq_afterSend, hme]; rfl

theorem stepBob_of_send_ev {sPrev sNext : SessionState HwBytes}
    {m : HwBytes} {r : List.Vector (BitVec 8) 64}
    (hLen : checkBobLen sPrev = true)
    (hReachPrev : ReachBobReal sPrev)
    (hStep : checkSendEqAndStep evP0 evRealP0Hybrid .B sPrev m r sNext = true) :
    ReachBobReal sNext := by
  have hlt : (encodeRecordUnderExtras (fun _ => evBobX0) ⟨.B, sPrev, 1, [1]⟩).length < 2 ^ 31 :=
    of_decide_eq_true hLen
  obtain ⟨msg, _, hReal⟩ := sendResults_of_checkSendEqAndStep realP0_eq_evHybrid hStep
  obtain ⟨gR₀, hR₀, hpR₀, hsR₀⟩ := hReachPrev
  have hlenR₀ : (encodeRecordUnderExtras (fun _ => evBobX0) gR₀).length < 2 ^ 31 := by
    have heqEnc : encodeRecordUnderExtras (fun _ => evBobX0) gR₀ =
        encodeRecordUnderExtras (fun _ => evBobX0) ⟨.B, sPrev, 1, [1]⟩ :=
      encodeRecordX_eq_of_pqSessionEquiv ⟨hpR₀, hsR₀, rfl, rfl, rfl, fun _ => rfl⟩
    rw [heqEnc]; exact hlt
  have hSendStep := ReachablePqxdhSession.send (W := realP0) m r.toList hR₀ hlenR₀
  have hme : SessionState.messageEncrypt (pqxdhSessionParams realP0).C
      (pqxdhSessionParams realP0).codec (pqxdhSessionParams realP0).spqr
      ((pqxdhSessionParams realP0).sendAddrs gR₀.party) m r.toList gR₀.session =
      (.ok msg, sNext) := by
    change SessionState.messageEncrypt realP0.C protoSignalCodec (pqxdhSpqrSession realP0)
        ((pqxdhSessionParams realP0).sendAddrs gR₀.party) m r.toList gR₀.session = _
    rw [hpR₀, hsR₀]; exact hReal
  refine ⟨((pqxdhSessionParams realP0).send gR₀ m r.toList).1, hSendStep, ?_, ?_⟩
  · rw [send_eq_afterSend, hme]; exact hpR₀
  · rw [send_eq_afterSend, hme]; rfl

/-- Single-side whisper `recv` decryption + checkpoint step checker (run separately for `evP0` and
`evRealP0Hybrid` to halve peak kernel RSS). -/
@[expose] def checkWhisperStepAt (W : PEParams) (party : CryptoGames.Party)
    (sPrev : SessionState HwBytes) (body : HwBytes) (rc₀ : BitVec 256)
    (pt₀ : HwBytes) (sNext : SessionState HwBytes) : Bool :=
  match SignalMessage.tryFrom protoSignalCodec body with
  | .error _ => false
  | .ok msg =>
    match SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
        ((pqxdhSessionParamsFast W).expectedAddrs party) msg .whisper rc₀ sPrev with
    | (.ok pt, s) => (pt == pt₀) && sessionStateEqBool s sNext
    | (.error _, _) => false

theorem whisperStep_of_checkWhisperStepAt {W W' : PEParams} (hW : W' = W)
    {party : CryptoGames.Party} {sPrev sNext : SessionState HwBytes}
    {body pt₀ : HwBytes} {rc₀ : BitVec 256}
    (h : checkWhisperStepAt W party sPrev body rc₀ pt₀ sNext = true) :
    ∃ msg, SignalMessage.tryFrom protoSignalCodec body = .ok msg ∧
      SessionState.tryDecryptFromRecord W'.C (pqxdhSpqrSession W')
        ((pqxdhSessionParams W').expectedAddrs party) msg .whisper rc₀ sPrev = (.ok pt₀, sNext) := by
  unfold checkWhisperStepAt at h
  cases htf : SignalMessage.tryFrom protoSignalCodec body with
  | error _ => rw [htf] at h; cases h
  | ok msg =>
    rw [htf] at h
    dsimp only at h
    cases htd : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
        ((pqxdhSessionParamsFast W).expectedAddrs party) msg .whisper rc₀ sPrev with
    | mk res s =>
      cases res with
      | error _ => rw [htd] at h; cases h
      | ok pt =>
        rw [htd] at h
        dsimp only at h
        obtain ⟨hpt, hs⟩ := (Bool.and_eq_true _ _).mp h
        have hptEq : pt = pt₀ := beq_iff_eq.mp hpt
        have hsEq : s = sNext := eq_of_sessionStateEqBool' hs
        subst hptEq hsEq
        refine ⟨msg, rfl, ?_⟩
        rw [hW, pqxdhSessionParams_eq_fast' W]
        exact htd

theorem stepAlice_of_recvWhisper_ev {sPrev sNext : SessionState HwBytes}
    {body pt₀ : HwBytes} {rc₀ : BitVec 256}
    (hLen64 : checkAliceLen64 sPrev = true)
    (hReachPrev : ReachAliceReal sPrev)
    (hStepReal : checkWhisperStepAt evRealP0Hybrid .A sPrev body rc₀ pt₀ sNext = true) :
    ReachAliceReal sNext := by
  have hlt : (encodeRecordUnderExtras (fun _ => evAliceX0) ⟨.A, sPrev, 0, [0]⟩).length + 64 < 2 ^ 31 :=
    of_decide_eq_true hLen64
  obtain ⟨msg, htf, hdec⟩ := whisperStep_of_checkWhisperStepAt realP0_eq_evHybrid hStepReal
  intro sId kId
  obtain ⟨gR₀, hR₀, hpR₀, hsR₀⟩ := hReachPrev sId kId
  have hlenR₀ : (encodeRecordUnderExtras (fun _ => setIds evAliceX0 sId kId) gR₀).length < 2 ^ 31 := by
    have heqEnc : encodeRecordUnderExtras (fun _ => setIds evAliceX0 sId kId) gR₀ =
        encodeRecordUnderExtras (fun _ => setIds evAliceX0 sId kId) ⟨.A, sPrev, 0, [0]⟩ :=
      encodeRecordX_eq_of_pqSessionEquiv ⟨hpR₀, hsR₀, rfl, rfl, rfl, fun _ => rfl⟩
    rw [heqEnc]
    have hle := encodeRecordUnderExtras_setIds_length_le (x := evAliceX0) (g := ⟨.A, sPrev, 0, [0]⟩) sId kId
    omega
  have hrec : (pqxdhSessionParams realP0).receive gR₀ body rc₀ =
      some (ghostAfterRecv gR₀ msg.senderRatchetKey msg.counter sNext pt₀) := by
    rw [receive_eq_afterRecv]
    have hCodec : (pqxdhSessionParams realP0).codec = protoSignalCodec := rfl
    have hC : (pqxdhSessionParams realP0).C = realP0.C := rfl
    have hSpqr : (pqxdhSessionParams realP0).spqr = pqxdhSpqrSession realP0 := rfl
    rw [hCodec, htf]
    dsimp only
    rw [hC, hSpqr, hpR₀, hsR₀, hdec]
  let res := ghostAfterRecv gR₀ msg.senderRatchetKey msg.counter sNext pt₀
  exact ⟨res.1, ReachablePqxdhSession.recv (W := realP0) hR₀ hlenR₀ hrec, hpR₀, rfl⟩

theorem stepBob_of_recvWhisper_ev {sPrev sNext : SessionState HwBytes}
    {body pt₀ : HwBytes} {rc₀ : BitVec 256}
    (hLen : checkBobLen sPrev = true)
    (hReachPrev : ReachBobReal sPrev)
    (hStepReal : checkWhisperStepAt evRealP0Hybrid .B sPrev body rc₀ pt₀ sNext = true) :
    ReachBobReal sNext := by
  have hlt : (encodeRecordUnderExtras (fun _ => evBobX0) ⟨.B, sPrev, 1, [1]⟩).length < 2 ^ 31 :=
    of_decide_eq_true hLen
  obtain ⟨msg, htf, hdec⟩ := whisperStep_of_checkWhisperStepAt realP0_eq_evHybrid hStepReal
  obtain ⟨gR₀, hR₀, hpR₀, hsR₀⟩ := hReachPrev
  have hlenR₀ : (encodeRecordUnderExtras (fun _ => evBobX0) gR₀).length < 2 ^ 31 := by
    have heqEnc : encodeRecordUnderExtras (fun _ => evBobX0) gR₀ =
        encodeRecordUnderExtras (fun _ => evBobX0) ⟨.B, sPrev, 1, [1]⟩ :=
      encodeRecordX_eq_of_pqSessionEquiv ⟨hpR₀, hsR₀, rfl, rfl, rfl, fun _ => rfl⟩
    rw [heqEnc]; exact hlt
  have hrec : (pqxdhSessionParams realP0).receive gR₀ body rc₀ =
      some (ghostAfterRecv gR₀ msg.senderRatchetKey msg.counter sNext pt₀) := by
    rw [receive_eq_afterRecv]
    have hCodec : (pqxdhSessionParams realP0).codec = protoSignalCodec := rfl
    have hC : (pqxdhSessionParams realP0).C = realP0.C := rfl
    have hSpqr : (pqxdhSessionParams realP0).spqr = pqxdhSpqrSession realP0 := rfl
    rw [hCodec, htf]
    dsimp only
    rw [hC, hSpqr, hpR₀, hsR₀, hdec]
  let res := ghostAfterRecv gR₀ msg.senderRatchetKey msg.counter sNext pt₀
  exact ⟨res.1, ReachablePqxdhSession.recv (W := realP0) hR₀ hlenR₀ hrec, hpR₀, rfl⟩

/-! ## Whisper `ModelAgreesOnInput` Combinators -/

@[expose] noncomputable def checkWhisperDecEq (W₁ W₂ : PEParams) (g₀ : GhostState HwBytes)
    (body : HwBytes) (rc₀ : BitVec 256) : Bool :=
  match SignalMessage.tryFrom protoSignalCodec body with
  | .error _ => true
  | .ok inner => checkTryDecryptEqAt W₁ W₂ g₀ inner .whisper rc₀

private theorem pqRecvWhisperModel_eq_of_checkWhisperDecEq {W₁ W₂ W₂' : PEParams}
    (hW : W₂' = W₂)
    {st : PqParty} {x : RecordExtras} {g g₀ : GhostState HwBytes}
    {body : HwBytes} {rc₀ : BitVec 256}
    (hs : st.session = some (x, g))
    (hp : g.party = g₀.party) (hgs : g.session = g₀.session)
    (hchk : checkWhisperDecEq W₁ W₂ g₀ body rc₀ = true) :
    pqRecvWhisperModel W₁ st body rc₀ = pqRecvWhisperModel W₂' st body rc₀ := by
  unfold pqRecvWhisperModel
  rw [hs]
  dsimp only
  unfold checkWhisperDecEq at hchk
  cases htf : SignalMessage.tryFrom protoSignalCodec body with
  | error _ => rfl
  | ok inner =>
    rw [htf] at hchk
    unfold pqxdhSessionDecryptModel
    dsimp only
    rw [hp, hgs, tryDecrypt_eq_of_checkTryDecryptEqAt hW hchk]

theorem modelAgreesOnInput_of_pqRecvWhisperAt {P P₀ P₀' : PEParams}
    (hW : P₀ = P₀')
    {i : Inputs} {st₀ : PqParty} {x₀ : RecordExtras} {g₀ : GhostState HwBytes}
    {body₀ : HwBytes} {rc₀ : BitVec 256}
    (hwf₀ : checkPartyWF P st₀ = true)
    (hsess₀ : st₀.session = some (x₀, g₀))
    (heq₀ : InputsEquiv i (pqRecvInputs P st₀ (wireWhisper :: body₀) rc₀))
    (hDec : checkWhisperDecEq P P₀' g₀ body₀ rc₀ = true) :
    ModelAgreesOnInput P P₀ i := by
  refine ⟨fun _ _ _ _ _ _ _ _ heq => False.elim (pqRecvInputs_pqInitInputsF_false
      (inputsEquiv_trans (inputsEquiv_symm heq₀) heq)),
    fun _ _ _ _ _ heq => False.elim (inputsEquiv_pqSendInputs_pqRecvInputs_false
      (inputsEquiv_trans (inputsEquiv_symm heq) heq₀)),
    ?_,
    fun _ _ _ _ _ _ _ _ heq => absurd
      (List.cons.inj (inputsEquiv_trans (inputsEquiv_symm heq₀) heq).2.2.1).1 (by decide),
    fun _ _ _ _ _ _ _ _ _ _ _ heq => absurd
      (List.cons.inj (inputsEquiv_trans (inputsEquiv_symm heq₀) heq).2.2.1).1 (by decide)⟩
  intro st body rc hwf _ heq
  obtain ⟨rfl, rfl, hfiles⟩ := inputsEquiv_pqRecvWhisper_extract
    (inputsEquiv_trans (inputsEquiv_symm heq₀) heq)
  have hst := pqPartyEquiv_of_checkPartyWF hwf hwf₀ (fun p => (hfiles p).symm)
  cases hs : st.session with
  | none =>
    have hrel := hst.session_rel; rw [hs, hsess₀] at hrel; cases hrel
  | some xg =>
    rcases xg with ⟨x, g⟩
    have hrel := hst.session_rel; rw [hs, hsess₀] at hrel
    cases hrel with
    | some hse =>
      exact pqRecvWhisperModel_eq_of_checkWhisperDecEq hW hs hse.party_eq hse.session_eq hDec

theorem modelAgreesOnInput_of_pqRecvWhisperStep {i : Inputs} {st₀ : PqParty}
    {x₀ : RecordExtras} {g₀ : GhostState HwBytes}
    {body₀ pt₀ : HwBytes} {rc₀ : BitVec 256} {sNext : SessionState HwBytes}
    (hwf₀ : checkPartyWF evP0 st₀ = true)
    (hsess₀ : st₀.session = some (x₀, g₀))
    (heq₀ : InputsEquiv i (pqRecvInputs evP0 st₀ (wireWhisper :: body₀) rc₀))
    (hEv : checkWhisperStepAt evP0 g₀.party g₀.session body₀ rc₀ pt₀ sNext = true)
    (hReal : checkWhisperStepAt evRealP0Hybrid g₀.party g₀.session body₀ rc₀ pt₀ sNext = true) :
    ModelAgreesOnInput evP0 realP0 i := by
  obtain ⟨msg1, htf1, hdec1⟩ := whisperStep_of_checkWhisperStepAt rfl hEv
  obtain ⟨msg2, htf2, hdec2⟩ := whisperStep_of_checkWhisperStepAt realP0_eq_evHybrid hReal
  rw [htf1] at htf2; injection htf2 with hmsg; subst hmsg
  refine ⟨fun _ _ _ _ _ _ _ _ heq => False.elim (pqRecvInputs_pqInitInputsF_false
      (inputsEquiv_trans (inputsEquiv_symm heq₀) heq)),
    fun _ _ _ _ _ heq => False.elim (inputsEquiv_pqSendInputs_pqRecvInputs_false
      (inputsEquiv_trans (inputsEquiv_symm heq) heq₀)),
    ?_,
    fun _ _ _ _ _ _ _ _ heq => absurd
      (List.cons.inj (inputsEquiv_trans (inputsEquiv_symm heq₀) heq).2.2.1).1 (by decide),
    fun _ _ _ _ _ _ _ _ _ _ _ heq => absurd
      (List.cons.inj (inputsEquiv_trans (inputsEquiv_symm heq₀) heq).2.2.1).1 (by decide)⟩
  intro st body rc hwf _ heq
  obtain ⟨rfl, rfl, hfiles⟩ := inputsEquiv_pqRecvWhisper_extract
    (inputsEquiv_trans (inputsEquiv_symm heq₀) heq)
  have hst := pqPartyEquiv_of_checkPartyWF hwf hwf₀ (fun p => (hfiles p).symm)
  cases hs : st.session with
  | none =>
    have hrel := hst.session_rel; rw [hs, hsess₀] at hrel; cases hrel
  | some xg =>
    rcases xg with ⟨x, g⟩
    have hrel := hst.session_rel; rw [hs, hsess₀] at hrel
    cases hrel with
    | some hse =>
      unfold pqRecvWhisperModel
      rw [hs]
      dsimp only
      rw [htf1]
      unfold pqxdhSessionDecryptModel
      dsimp only
      rw [hse.party_eq, hse.session_eq, hdec1, hdec2]

/-! ## Generic `DirsAgreeOnInput evP0 realP0` Builders -/

private theorem filesOf_eq_none_of_forall_ne' {files : List (String × HwBytes)} {p : String}
    (hreg : RegularFileList files)
    (hne : ∀ f ∈ files, Arm64.normalizePath f.1 ≠ Arm64.normalizePath p) :
    filesOf files p = none := by
  cases hf : filesOf files p with
  | none => rfl
  | some _ =>
    obtain ⟨f, hmem, hp, _⟩ := mem_of_filesOf_eq_some hreg hf
    exact False.elim (hne f hmem hp)

private theorem toString_one_local : toString (1 : Nat) = "1" := by
  change Nat.repr 1 = "1"
  rw [Nat.repr_of_lt (by omega), Nat.digitChar_eq_one.mpr rfl]
  rfl

private theorem regularFileList_of_bundleFilesFlat' {files : List (String × HwBytes)}
    (hflat : BundleFilesFlat files) : RegularFileList files := by
  intro f hf
  obtain ⟨⟨_, hnorm⟩, _⟩ := hflat f hf
  refine ⟨by rw [hnorm]; simp, ?_, ?_, ?_⟩
  · have hstdio : stdioPaths.map Arm64.normalizePath = [["<stdin>"], ["<stdout>"], ["<stderr>"]] := by
      decide
    rw [hstdio, hnorm]; simp
  · intro _ _ h; rw [hnorm] at h; nomatch (List.cons.inj h).2
  · intro _ hp
    rw [hnorm] at hp
    simp only [Arm64.FsPath.nonEmptyPrefixes, List.map, List.dropLast, List.mem_singleton] at hp
    exact ⟨"bundle", by decide, hp⟩

private theorem encodeDir_norm_ne_coins_and_bundle' (P : PEParams) (st : PqParty)
    {f : String × HwBytes} (hf : f ∈ encodeDir P st) :
    Arm64.normalizePath f.1 ≠ ["coins"] ∧ (Arm64.normalizePath f.1).head? ≠ some "bundle" := by
  unfold encodeDir at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
  · dsimp only; decide
  · dsimp only; decide
  · dsimp only; decide
  · cases hp : st.peerId with
    | none => simp [hp] at h
    | some _ => simp only [hp, List.mem_singleton] at h; subst h; dsimp only; cases st.party <;> decide
  · cases hs : st.session with
    | none => simp [hs] at h
    | some _ =>
      simp only [hs, List.mem_singleton] at h; subst h; dsimp only
      cases st.party <;>
        simp only [CryptoVerification.SignalSession.sessionFile, partyAddress,
          CryptoVerification.SignalSession.Address.text, partyAddressName, toString_one_local] <;>
        decide
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hn : Arm64.normalizePath (signedPreKeyFile i) = ["signed-pre-keys", toString i.toNat] := by
      simpa [signedPreKeyFile] using normalizePath_dir_nat_suf (d := "signed-pre-keys") (suf := "") i.toNat
        (by decide) (by decide) (by decide) (by decide)
    dsimp only; rw [hn]
    exact ⟨fun he => absurd (List.cons.inj he).1 (by decide),
      fun he => absurd (Option.some.inj he) (by decide)⟩
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hn : Arm64.normalizePath (oneTimePreKeyFile i) = ["one-time-pre-keys", toString i.toNat] := by
      simpa [oneTimePreKeyFile] using normalizePath_dir_nat_suf (d := "one-time-pre-keys") (suf := "") i.toNat
        (by decide) (by decide) (by decide) (by decide)
    dsimp only; rw [hn]
    exact ⟨fun he => absurd (List.cons.inj he).1 (by decide),
      fun he => absurd (Option.some.inj he) (by decide)⟩
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hn : Arm64.normalizePath (oneTimeKyberPreKeyFile i) =
        ["one-time-kyber-pre-keys", toString i.toNat] := by
      simpa [oneTimeKyberPreKeyFile] using
        normalizePath_dir_nat_suf (d := "one-time-kyber-pre-keys") (suf := "") i.toNat
          (by decide) (by decide) (by decide) (by decide)
    dsimp only; rw [hn]
    exact ⟨fun he => absurd (List.cons.inj he).1 (by decide),
      fun he => absurd (Option.some.inj he) (by decide)⟩
  · rcases h with ⟨l, ⟨⟨i, _, _⟩, _, rfl⟩, hl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · have hn : Arm64.normalizePath (lastResortKyberPreKeyFile i) =
          ["last-resort-kyber-pre-keys", toString i.toNat] := by
        simpa [lastResortKyberPreKeyFile] using
          normalizePath_dir_nat_suf (d := "last-resort-kyber-pre-keys") (suf := "") i.toNat
            (by decide) (by decide) (by decide) (by decide)
      dsimp only; rw [hn]
      exact ⟨fun he => absurd (List.cons.inj he).1 (by decide),
        fun he => absurd (Option.some.inj he) (by decide)⟩
    · have hn : Arm64.normalizePath (baseKeysFile i) =
          ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
        simpa [baseKeysFile] using
          normalizePath_dir_nat_suf (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat
            (by decide) (by decide) (by decide) (by decide)
      dsimp only; rw [hn]
      exact ⟨fun he => absurd (List.cons.inj he).1 (by decide),
        fun he => absurd (Option.some.inj he) (by decide)⟩

private theorem strip_init_filesOf {P : PEParams} {st₀ st : PqParty}
    {b₀ : PreKeyBundleFields} {t₀ : List.Vector (BitVec 8) initiateTapeLen}
    {peer : CryptoVerification.SignalSession.Address}
    {extra : List (String × HwBytes)} {coins stdin : HwBytes}
    (hflat : BundleFilesFlat extra)
    (h : InputsEquiv (pqInitInputs P st₀ b₀ t₀) (pqInputs P st (.init peer bundleDir) extra coins stdin)) :
    ∀ p, filesOf (encodeDir P st₀) p = filesOf (encodeDir P st) p := by
  intro p
  have hregB₀ := regularFileList_bundle_files (publicBundleOf b₀)
  have hreg₀ := (regularFileList_encodeDir P st₀).append hregB₀
  have hreg₁ := (regularFileList_encodeDir P st).append (regularFileList_of_bundleFilesFlat' hflat)
  by_cases hpc : Arm64.normalizePath p = ["coins"]
  · rw [filesOf_eq_none_of_forall_ne' (regularFileList_encodeDir P st₀)
          (fun _ hf => by rw [hpc]; exact (encodeDir_norm_ne_coins_and_bundle' P st₀ hf).1),
        filesOf_eq_none_of_forall_ne' (regularFileList_encodeDir P st)
          (fun _ hf => by rw [hpc]; exact (encodeDir_norm_ne_coins_and_bundle' P st hf).1)]
  · by_cases hpb : (Arm64.normalizePath p).head? = some "bundle"
    · rw [filesOf_eq_none_of_forall_ne' (regularFileList_encodeDir P st₀)
            (fun _ hf he => (encodeDir_norm_ne_coins_and_bundle' P st₀ hf).2 (he ▸ hpb)),
          filesOf_eq_none_of_forall_ne' (regularFileList_encodeDir P st)
            (fun _ hf he => (encodeDir_norm_ne_coins_and_bundle' P st hf).2 (he ▸ hpb))]
    · have hp := h.2.2.2 p
      change filesOf (encodeDir P st₀ ++ (publicBundleOf b₀).files bundleDir ++ [(coinsFile, t₀.toList)]) p =
             filesOf (encodeDir P st ++ extra ++ [(coinsFile, coins)]) p at hp
      have hcNone : ∀ c : HwBytes, filesOf [(coinsFile, c)] p = none := fun c =>
        filesOf_eq_none_of_forall_ne' (regularFileList_coins c) fun f hf he => by
          rw [List.mem_singleton] at hf; subst hf
          exact hpc (he.symm.trans (by decide : Arm64.normalizePath coinsFile = ["coins"]))
      have hb₀None : filesOf ((publicBundleOf b₀).files bundleDir) p = none :=
        filesOf_eq_none_of_forall_ne' hregB₀ fun f hf he => by
          unfold CryptoVerification.SignalSession.PublicBundle.files at hf
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with (rfl | rfl | rfl | rfl) | ho
          · exact hpb (he ▸ by dsimp only; decide)
          · exact hpb (he ▸ by dsimp only; decide)
          · exact hpb (he ▸ by dsimp only; decide)
          · exact hpb (he ▸ by dsimp only; decide)
          · cases hot : (publicBundleOf b₀).oneTime with
            | none => simp [hot] at ho
            | some ik =>
              rcases ik with ⟨_, _⟩; simp only [hot, List.mem_singleton] at ho; subst ho
              exact hpb (he ▸ by dsimp only; decide)
      have hb₁None : filesOf extra p = none :=
        filesOf_eq_none_of_forall_ne' (regularFileList_of_bundleFilesFlat' hflat) fun f hf he => by
          obtain ⟨⟨_, hnorm⟩, _⟩ := hflat f hf
          exact hpb (he ▸ by rw [hnorm]; rfl)
      rw [filesOf_append_of_regular hreg₀ (regularFileList_coins t₀.toList),
          filesOf_append_of_regular hreg₁ (regularFileList_coins coins),
          hcNone t₀.toList, hcNone coins, Option.none_or, Option.none_or,
          filesOf_append_of_regular (regularFileList_encodeDir P st₀) hregB₀,
          filesOf_append_of_regular (regularFileList_encodeDir P st) (regularFileList_of_bundleFilesFlat' hflat),
          hb₀None, hb₁None, Option.none_or, Option.none_or] at hp
      exact hp

private theorem specDomain_real_of_none_ev {st st₀ : PqParty}
    (hwf : PqxdhPartyInSpecDomain evP0 st)
    (hst : PqPartyEquiv st st₀) (hsess₀ : st₀.session = none)
    (hKeys : checkPartyKeysInTableEv st₀ = true) :
    encodeDir evP0 st = encodeDir realP0 st ∧ PqxdhPartyInSpecDomain realP0 st := by
  have henc := encodeDir_eq_real_of_pqPartyEquiv_ev hst hKeys
  have hsNone : st.session = none := by
    have hrel := hst.session_rel; rw [hsess₀] at hrel
    cases hs : st.session with | none => rfl | some _ => rw [hs] at hrel; cases hrel
  refine ⟨henc, ⟨(fun _ _ hs => by nomatch (hsNone.symm.trans hs)), fun f hf => ?_, hwf.2.2⟩⟩
  rw [← henc] at hf
  exact hwf.2.1 f hf

private theorem specDomain_real_of_alice_pending {st : PqParty} {s₀ : SessionState HwBytes}
    (hwf : PqxdhPartyInSpecDomain evP0 st)
    (hst : PqPartyEquiv st (mkEvAlice s₀))
    (hppk₀ : s₀.pendingPreKey = true)
    (hReach₀ : ReachAliceReal s₀) :
    encodeDir evP0 st = encodeDir realP0 st ∧ PqxdhPartyInSpecDomain realP0 st := by
  have henc := encodeDir_eq_real_of_pqPartyEquiv_ev hst check_evAlice0_keys
  refine ⟨henc, ⟨?_, fun f hf => by rw [← henc] at hf; exact hwf.2.1 f hf, hwf.2.2⟩⟩
  intro x g hs
  have hrel := hst.session_rel; rw [hs] at hrel
  cases hrel with
  | some hse =>
    dsimp only at hse
    have hxEq : x = evAliceX0 :=
      hse.pending_eq ((congrArg SessionState.pendingPreKey hse.session_eq).trans hppk₀)
    obtain ⟨gR, hR, hpR, hsR⟩ := hReach₀ setup.spkId setup.kpkId
    rw [setIds_evAliceX0_default] at hR
    exact ⟨⟨gR, (by rw [hst.me_eq, hxEq]; exact hR), hpR.trans hse.party_eq.symm,
      hsR.trans hse.session_eq.symm⟩, (hwf.1 x g hs).2⟩

private theorem specDomain_real_of_alice_initiator {st : PqParty} {s₀ : SessionState HwBytes}
    (hwf : PqxdhPartyInSpecDomain evP0 st)
    (hst : PqPartyEquiv st (mkEvAlice s₀))
    (hNotDir1 : checkNotRawDir .b2a s₀.pqRatchetState = true)
    (hNotTag4 : checkNotTag4Key s₀.rootKey = true)
    (hReach₀ : ReachAliceReal s₀) :
    encodeDir evP0 st = encodeDir realP0 st ∧ PqxdhPartyInSpecDomain realP0 st := by
  have henc := encodeDir_eq_real_of_pqPartyEquiv_ev hst check_evAlice0_keys
  refine ⟨henc, ⟨?_, fun f hf => by rw [← henc] at hf; exact hwf.2.1 f hf, hwf.2.2⟩⟩
  intro x g hs
  have hrel := hst.session_rel; rw [hs] at hrel
  cases hrel with
  | some hse =>
    dsimp only at hse
    obtain ⟨⟨g₁, hReach₁, _, hg₁s⟩, hgp, hlen31⟩ := hwf.1 x g hs
    have hlen64 : s₀.pqRatchetState.length < 2 ^ 64 := by
      have h32 : g.session.pqRatchetState.length < 2 ^ 32 :=
        recordScopeP_of_encodeRecordX_length x g (Nat.lt_trans hlen31 (by decide)) _ rfl
      rw [hse.session_eq] at h32
      exact Nat.lt_trans h32 (by decide)
    rcases reachable_evP0_alice_exact_or_tag4 hReach₁ with hraw | htag | hex
    · rw [hg₁s, hse.session_eq] at hraw
      exact False.elim (not_rawDir_of_checkNotRawDir hNotDir1 hlen64 hraw)
    · rw [hg₁s, hse.session_eq] at htag
      exact False.elim (not_tag4Key_of_checkNotTag4Key hNotTag4 htag)
    · obtain ⟨h_opk, h_ts, h_base, _, h_kyb⟩ := hex
      obtain ⟨sId, kId, hxEq⟩ := eq_setIds_of_alice_exact
        hse.remoteReg_eq hse.localReg_eq hse.aliceBase_eq
        rfl rfl rfl rfl h_opk h_ts h_base h_kyb
      obtain ⟨gR, hR, hpR, hsR⟩ := hReach₀ sId kId
      exact ⟨⟨gR, (by rw [hst.me_eq, hxEq]; exact hR), hpR.trans hse.party_eq.symm,
        hsR.trans hse.session_eq.symm⟩, hgp, hlen31⟩

private theorem specDomain_real_of_bob_responder {st : PqParty} {s₀ : SessionState HwBytes}
    (hwf : PqxdhPartyInSpecDomain evP0 st)
    (hst : PqPartyEquiv st (mkEvBob s₀))
    (hNotDir0 : checkNotRawDir .a2b s₀.pqRatchetState = true)
    (hReach₀ : ReachBobReal s₀) :
    encodeDir evP0 st = encodeDir realP0 st ∧ PqxdhPartyInSpecDomain realP0 st := by
  have henc := encodeDir_eq_real_of_pqPartyEquiv_ev hst check_evBobUsed_keys
  refine ⟨henc, ⟨?_, fun f hf => by rw [← henc] at hf; exact hwf.2.1 f hf, hwf.2.2⟩⟩
  intro x g hs
  have hrel := hst.session_rel; rw [hs] at hrel
  cases hrel with
  | some hse =>
    dsimp only at hse
    obtain ⟨⟨g₁, hReach₁, _, hg₁s⟩, hgp, hlen31⟩ := hwf.1 x g hs
    have hlen64 : s₀.pqRatchetState.length < 2 ^ 64 := by
      have h32 : g.session.pqRatchetState.length < 2 ^ 32 :=
        recordScopeP_of_encodeRecordX_length x g (Nat.lt_trans hlen31 (by decide)) _ rfl
      rw [hse.session_eq] at h32
      exact Nat.lt_trans h32 (by decide)
    rcases reachable_rawDir0_or_responder hReach₁ with hraw | hm
    · rw [hg₁s, hse.session_eq] at hraw
      exact False.elim (not_rawDir_of_checkNotRawDir hNotDir0 hlen64 hraw)
    · obtain ⟨m, rfl⟩ := hm
      have hreg : m.regId = evMsg2.regId := hse.remoteReg_eq
      have hbk : m.baseKey = evMsg2.baseKey := by
        have hb := hse.aliceBase_eq
        dsimp only [evBobX0, responderRecordExtras, djbKey] at hb
        exact List.Vector.eq _ _ (List.cons.inj hb).2
      have hxEq : responderRecordExtras st.me m = evBobX0 := by
        unfold evBobX0 responderRecordExtras
        rw [show st.me = evBob0.me from hst.me_eq, hreg, hbk]
      obtain ⟨gR, hR, hpR, hsR⟩ := hReach₀
      exact ⟨⟨gR, (by rw [hxEq, hst.me_eq]; exact hR), hpR.trans hse.party_eq.symm,
        hsR.trans hse.session_eq.symm⟩, hgp, hlen31⟩

theorem dirsAgreeOnInput_of_pqInitInputs_ev {i : Inputs} {st₀ : PqParty}
    {b₀ : PreKeyBundleFields} {t₀ : List.Vector (BitVec 8) initiateTapeLen}
    (hwf₀ : checkPartyWF evP0 st₀ = true) (hsess₀ : st₀.session = none)
    (hKeys : checkPartyKeysInTableEv st₀ = true)
    (heq₀ : InputsEquiv i (pqInitInputs evP0 st₀ b₀ t₀)) :
    DirsAgreeOnInput evP0 realP0 i := by
  intro st cmd _ _ _ hwf hcmd heq
  have h := inputsEquiv_trans (inputsEquiv_symm heq₀) heq
  cases cmd with
  | keygen _ _ => have h0 : (some "init" : Option String) = some "keygen" := congrArg List.head? h.1; nomatch h0
  | send _ => have h0 : (some "init" : Option String) = some "send" := congrArg List.head? h.1; nomatch h0
  | recv _ => have h0 : (some "init" : Option String) = some "recv" := congrArg List.head? h.1; nomatch h0
  | init _ _ =>
    rcases hcmd with ⟨rfl, hflat⟩
    have hdir := strip_init_filesOf hflat h
    have hst := pqPartyEquiv_of_checkPartyWF hwf hwf₀ (fun p => (hdir p).symm)
    exact specDomain_real_of_none_ev hwf hst hsess₀ hKeys

theorem dirsAgreeOnInput_of_pqRecvPrekey_none_ev {i : Inputs} {st₀ : PqParty}
    {body₀ : HwBytes} {rc₀ : BitVec 256}
    (hwf₀ : checkPartyWF evP0 st₀ = true) (hsess₀ : st₀.session = none)
    (hKeys : checkPartyKeysInTableEv st₀ = true)
    (heq₀ : InputsEquiv i (pqRecvInputs evP0 st₀ (wirePrekey :: body₀) rc₀)) :
    DirsAgreeOnInput evP0 realP0 i := by
  intro st cmd _ coins _ hwf hcmd heq
  have h := inputsEquiv_trans (inputsEquiv_symm heq₀) heq
  cases cmd with
  | keygen _ _ => have h0 : (some "recv" : Option String) = some "keygen" := congrArg List.head? h.1; nomatch h0
  | init _ _ => have h0 : (some "recv" : Option String) = some "init" := congrArg List.head? h.1; nomatch h0
  | send _ => have h0 : (some "recv" : Option String) = some "send" := congrArg List.head? h.1; nomatch h0
  | recv _ =>
    rcases hcmd with rfl
    have hdir := (InputsInjAux.strip_coins_filesOf
      evP0 st₀ st (keyToBytes32 rc₀) coins h.2.2.2).2
    have hst := pqPartyEquiv_of_checkPartyWF hwf hwf₀ (fun p => (hdir p).symm)
    exact specDomain_real_of_none_ev hwf hst hsess₀ hKeys

theorem dirsAgreeOnInput_of_pqSendInputs_pending_ev {i : Inputs} {s₀ : SessionState HwBytes}
    {m₀ : HwBytes} {r₀ : List.Vector (BitVec 8) 64}
    (hLen64 : checkAliceLen64 s₀ = true)
    (hppk₀ : s₀.pendingPreKey = true)
    (hReach₀ : ReachAliceReal s₀)
    (heq₀ : InputsEquiv i (pqSendInputs evP0 (mkEvAlice s₀) m₀ r₀)) :
    DirsAgreeOnInput evP0 realP0 i := by
  intro st cmd _ coins _ hwf hcmd heq
  have h := inputsEquiv_trans (inputsEquiv_symm heq₀) heq
  cases cmd with
  | keygen _ _ => have h0 : (some "send" : Option String) = some "keygen" := congrArg List.head? h.1; nomatch h0
  | init _ _ => have h0 : (some "send" : Option String) = some "init" := congrArg List.head? h.1; nomatch h0
  | recv _ => have h0 : (some "send" : Option String) = some "recv" := congrArg List.head? h.1; nomatch h0
  | send _ =>
    rcases hcmd with rfl
    have hdir := (InputsInjAux.strip_coins_filesOf
      evP0 (mkEvAlice s₀) st r₀.toList coins h.2.2.2).2
    have hst := pqPartyEquiv_of_checkPartyWF hwf (checkPartyWF_mkEvAlice hLen64) (fun p => (hdir p).symm)
    exact specDomain_real_of_alice_pending hwf hst hppk₀ hReach₀

theorem dirsAgreeOnInput_of_pqRecvWhisper_pending_ev {i : Inputs} {s₀ : SessionState HwBytes}
    {body₀ : HwBytes} {rc₀ : BitVec 256}
    (hLen64 : checkAliceLen64 s₀ = true)
    (hppk₀ : s₀.pendingPreKey = true)
    (hReach₀ : ReachAliceReal s₀)
    (heq₀ : InputsEquiv i (pqRecvInputs evP0 (mkEvAlice s₀) (wireWhisper :: body₀) rc₀)) :
    DirsAgreeOnInput evP0 realP0 i := by
  intro st cmd _ coins _ hwf hcmd heq
  have h := inputsEquiv_trans (inputsEquiv_symm heq₀) heq
  cases cmd with
  | keygen _ _ => have h0 : (some "recv" : Option String) = some "keygen" := congrArg List.head? h.1; nomatch h0
  | init _ _ => have h0 : (some "recv" : Option String) = some "init" := congrArg List.head? h.1; nomatch h0
  | send _ => have h0 : (some "recv" : Option String) = some "send" := congrArg List.head? h.1; nomatch h0
  | recv _ =>
    rcases hcmd with rfl
    have hdir := (InputsInjAux.strip_coins_filesOf
      evP0 (mkEvAlice s₀) st (keyToBytes32 rc₀) coins h.2.2.2).2
    have hst := pqPartyEquiv_of_checkPartyWF hwf (checkPartyWF_mkEvAlice hLen64) (fun p => (hdir p).symm)
    exact specDomain_real_of_alice_pending hwf hst hppk₀ hReach₀

theorem dirsAgreeOnInput_of_pqSendInputs_initiator_ev {i : Inputs} {s₀ : SessionState HwBytes}
    {m₀ : HwBytes} {r₀ : List.Vector (BitVec 8) 64}
    (hLen64 : checkAliceLen64 s₀ = true)
    (hNotDir1 : checkNotRawDir .b2a s₀.pqRatchetState = true)
    (hNotTag4 : checkNotTag4Key s₀.rootKey = true)
    (hReach₀ : ReachAliceReal s₀)
    (heq₀ : InputsEquiv i (pqSendInputs evP0 (mkEvAlice s₀) m₀ r₀)) :
    DirsAgreeOnInput evP0 realP0 i := by
  intro st cmd _ coins _ hwf hcmd heq
  have h := inputsEquiv_trans (inputsEquiv_symm heq₀) heq
  cases cmd with
  | keygen _ _ => have h0 : (some "send" : Option String) = some "keygen" := congrArg List.head? h.1; nomatch h0
  | init _ _ => have h0 : (some "send" : Option String) = some "init" := congrArg List.head? h.1; nomatch h0
  | recv _ => have h0 : (some "send" : Option String) = some "recv" := congrArg List.head? h.1; nomatch h0
  | send _ =>
    rcases hcmd with rfl
    have hdir := (InputsInjAux.strip_coins_filesOf
      evP0 (mkEvAlice s₀) st r₀.toList coins h.2.2.2).2
    have hst := pqPartyEquiv_of_checkPartyWF hwf (checkPartyWF_mkEvAlice hLen64) (fun p => (hdir p).symm)
    exact specDomain_real_of_alice_initiator hwf hst hNotDir1 hNotTag4 hReach₀

theorem dirsAgreeOnInput_of_pqRecvWhisper_initiator_ev {i : Inputs} {s₀ : SessionState HwBytes}
    {body₀ : HwBytes} {rc₀ : BitVec 256}
    (hLen64 : checkAliceLen64 s₀ = true)
    (hNotDir1 : checkNotRawDir .b2a s₀.pqRatchetState = true)
    (hNotTag4 : checkNotTag4Key s₀.rootKey = true)
    (hReach₀ : ReachAliceReal s₀)
    (heq₀ : InputsEquiv i (pqRecvInputs evP0 (mkEvAlice s₀) (wireWhisper :: body₀) rc₀)) :
    DirsAgreeOnInput evP0 realP0 i := by
  intro st cmd _ coins _ hwf hcmd heq
  have h := inputsEquiv_trans (inputsEquiv_symm heq₀) heq
  cases cmd with
  | keygen _ _ => have h0 : (some "recv" : Option String) = some "keygen" := congrArg List.head? h.1; nomatch h0
  | init _ _ => have h0 : (some "recv" : Option String) = some "init" := congrArg List.head? h.1; nomatch h0
  | send _ => have h0 : (some "recv" : Option String) = some "send" := congrArg List.head? h.1; nomatch h0
  | recv _ =>
    rcases hcmd with rfl
    have hdir := (InputsInjAux.strip_coins_filesOf
      evP0 (mkEvAlice s₀) st (keyToBytes32 rc₀) coins h.2.2.2).2
    have hst := pqPartyEquiv_of_checkPartyWF hwf (checkPartyWF_mkEvAlice hLen64) (fun p => (hdir p).symm)
    exact specDomain_real_of_alice_initiator hwf hst hNotDir1 hNotTag4 hReach₀

theorem dirsAgreeOnInput_of_pqSendInputs_responder_ev {i : Inputs} {s₀ : SessionState HwBytes}
    {m₀ : HwBytes} {r₀ : List.Vector (BitVec 8) 64}
    (hLen : checkBobLen s₀ = true)
    (hNotDir0 : checkNotRawDir .a2b s₀.pqRatchetState = true)
    (hReach₀ : ReachBobReal s₀)
    (heq₀ : InputsEquiv i (pqSendInputs evP0 (mkEvBob s₀) m₀ r₀)) :
    DirsAgreeOnInput evP0 realP0 i := by
  intro st cmd _ coins _ hwf hcmd heq
  have h := inputsEquiv_trans (inputsEquiv_symm heq₀) heq
  cases cmd with
  | keygen _ _ => have h0 : (some "send" : Option String) = some "keygen" := congrArg List.head? h.1; nomatch h0
  | init _ _ => have h0 : (some "send" : Option String) = some "init" := congrArg List.head? h.1; nomatch h0
  | recv _ => have h0 : (some "send" : Option String) = some "recv" := congrArg List.head? h.1; nomatch h0
  | send _ =>
    rcases hcmd with rfl
    have hdir := (InputsInjAux.strip_coins_filesOf
      evP0 (mkEvBob s₀) st r₀.toList coins h.2.2.2).2
    have hst := pqPartyEquiv_of_checkPartyWF hwf (checkPartyWF_mkEvBob hLen) (fun p => (hdir p).symm)
    exact specDomain_real_of_bob_responder hwf hst hNotDir0 hReach₀

theorem dirsAgreeOnInput_of_pqRecvWhisper_responder_ev {i : Inputs} {s₀ : SessionState HwBytes}
    {body₀ : HwBytes} {rc₀ : BitVec 256}
    (hLen : checkBobLen s₀ = true)
    (hNotDir0 : checkNotRawDir .a2b s₀.pqRatchetState = true)
    (hReach₀ : ReachBobReal s₀)
    (heq₀ : InputsEquiv i (pqRecvInputs evP0 (mkEvBob s₀) (wireWhisper :: body₀) rc₀)) :
    DirsAgreeOnInput evP0 realP0 i := by
  intro st cmd _ coins _ hwf hcmd heq
  have h := inputsEquiv_trans (inputsEquiv_symm heq₀) heq
  cases cmd with
  | keygen _ _ => have h0 : (some "recv" : Option String) = some "keygen" := congrArg List.head? h.1; nomatch h0
  | init _ _ => have h0 : (some "recv" : Option String) = some "init" := congrArg List.head? h.1; nomatch h0
  | send _ => have h0 : (some "recv" : Option String) = some "send" := congrArg List.head? h.1; nomatch h0
  | recv _ =>
    rcases hcmd with rfl
    have hdir := (InputsInjAux.strip_coins_filesOf
      evP0 (mkEvBob s₀) st (keyToBytes32 rc₀) coins h.2.2.2).2
    have hst := pqPartyEquiv_of_checkPartyWF hwf (checkPartyWF_mkEvBob hLen) (fun p => (hdir p).symm)
    exact specDomain_real_of_bob_responder hwf hst hNotDir0 hReach₀

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuardCore
