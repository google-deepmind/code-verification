/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Tier1b.RoundtripRefute
public import BugInjection.Proofs.Computational.Tier1b.RealCryptoCerts
public import BugInjection.Proofs.Computational.Tier1b.Bug09Witness
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainBridge8 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPureLaws -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExec -- proof-setup: allow-public-import
public import Computational.Specifications.LibsignalCli.RealUnreachedPrims
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import LibsignalBinary.Proofs.Protocol.SessionEncode1
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges
import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
import LibsignalBinary.Proofs.SpqrV1.InitFacts
import LibsignalBinary.Proofs.Cli.MainBridge1
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainBridge3
import LibsignalBinary.Proofs.Cli.MainBridge5

/-!
# Image-Free Computational Witness for `Synthetic/Bug02` (`synthetic-unack-prekey-omitted`)

Constructs a concrete session-free initiator `PqParty` (`bug02StA0`), a valid signed responder
bundle (`bug02Bundle`, with `opk := none`, `kpkPub := bug09KpkPub`), and a 192-byte initiator
tape (`bug02Tape`) with **zero** `rfl_kernel` calls:
1. `bug02KpkPub_terminates`: `Kyber1024EncapsTerminates bug09KpkPub.toList`, derived directly from
   `Bug09Witness.bug09KpkSec_terminates` (same all-zero 32-byte matrix seed `ρ = 0^32`).
2. `bug02_stA0_in_domain`: `PqxdhPartyInSpecDomain realPEParams bug02StA0`.
3. `bug02Hops`: single happy-path `initDom`/`initEval` matching the mutated
   `libsignal_cli_handshake::initiate` (which omits `set_unacknowledged_pre_key_message` and
   `set_unacknowledged_kyber_pre_key_id`), with vacuous (`False`) `decPrekeyDom`/`encDom`/`decSignalDom`.
4. `bug02_init_exec_and_ne`: `cliExecPre` holds for `bug02Hops`, and the mutated `init` writes a
   strictly shorter `sessions/<peer>` protobuf record than the clean `pqInitModel` outcome
   (missing `pendingPreKey` and `pendingKyberPreKey.preKeyId`), yielding `oBug ≠ oClean`
   symbolically without evaluating Kyber-1024 or HKDF!
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.Tier1b.Bug02Witness

open Arm64
open Arm64.Process (bytesOfString initFsState)
open AtomSep (cStringOfBytes)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.MLKEM (Kyber1024EncapsTerminates)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.RFC7748 (x25519PubFromSecretRef x25519Ref)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey KeyPair PrivateKey PublicKey ShaCompress rootCreateChain
)
open CryptoVerification.LibsignalSpqrV1 (spqrV1Init spqrV1Init_eq)
open CryptoVerification.E2E (
  LocalIdentity PEParams PreKeyBundleFields RecordExtras UnreachedPqxdhPrimitives
  djbKey encodeRecordUnderExtras initiateInput initiateKemCoins initiateState initiateTapeLen
  initiatorRecordExtras keyPairOf kyberKey modelPrims ofU8 pqxdhSpqrSession realUnreachedPrims
  toU8 u8Vec vecU8
)
open CryptoVerification.SignalSession (
  Cmd Inputs Outcome PqParty PqxdhPartyInSpecDomain bundleDir cliProcessInputs coinsFile
  encodeDir fileCapBytes filesOf fsView identityFile identityKeyPairFile observe partyAddress
  partyDirs pqInitInputs pqInitModel pqxdhExpectedOutcome publicBundleOf realCrypto realPEParams
  realPqxdhPrims registrationIdFile sessionFile
)
open Computational.Proofs.LibsignalCli.ConcreteX25519Prims (
  realScalarAdd_len realXeddsaSign_correct
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges (x25519Ref_clampScalar)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (
  topStateTight_init topStateTight_length_le
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoChainKeyData ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  varintLen varintLen_bounds varintLen_eq_encodeVarint_length
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (
  encodeChainKey encodeChainList encodeChainRaw encodeDelimited encodeDelimited_length
  encodeMessageKeyList encodeOptChain encodeOptChainKey encodeOptPendingKyber
  encodeOptPendingPreKey encodeOptU32 encodePendingKyber encodePendingPreKey encodePrevSessions
  encodeProto3Bytes encodeProto3Bytes_length encodeProto3I32 encodeProto3U32 encodeProto3U64
  encodeRecordStructure encodeSessionStructure encodeVarint_length sessEnc
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  PreKeyBundleData StoresState addressTextBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (spqrInitialStateRes)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  DirValidRead dirGetOpt dirUpsert evalGetIdentityKeyPair evalGetLocalRegId evalLoadSession
  evalPeerIdentity idKeyPairFileBytes identitiesDirBytes regIdFileBytes sessionsDirBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.Coins (coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  handshakeInitPhys handshakeInitSlots initBuildSecrets initBuildSessionState initKemCoins
  initKeyPairFromRaw32 initSpqrParams
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor addrOfParty pqInitInputsFor pqInitInputsFor_partyAddress
  pqInitModelFor pqInitModelFor_eq pqInputsFor pqxdhExpectedOutcomeFor
  pqxdhExpectedOutcomeFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
  validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.MainDeps (hrmStackMax)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  CommitStoresValid commitStoresEntries totalStoresEntries
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval readBundleData?)
open LibsignalBinary.Proofs.Cli.MainBridge1 (
  FlatTwoTierFiles StoresCommitBounded commitStoresValid_and_fsView dirChangesToFiles
  filesOf_eq_of_flat flatTwoTierFiles_append isFileQueryPathB_iff revLookup_append
  storesChangesToFiles
)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  bundleFilesFlat_publicBundle flatTwoTierFiles_pqInputsFor isSameAccountBool_validPair
  normalizePath_encodeDirFor_paths validCliAddress_of_pair validStoreKey_validCliAddr
  validStoreKey_validCliName
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  SessionDataBounded bundleAllValidRead_pqInitFor bundleDataOfFields dirGetOpt_pqInputsFor
  dirValidRead_pqInputsFor publicBundleOf_withinCap_and_parse
  readBundleData?_eq_some_of_parse_publicBundleFor sessionDataBounded_of_parts
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  evalLoadSession_pqInputsFor ext_dirGetOpt_nil ext_dirValidRead_nil keyToBytes32_bytesToKey32
  storesEval_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval cliExecPre cliExec_valid_of_run concreteHrmModelOps defaultHrmModelOps
  pqInputsFor_coins_entry pqInputsFor_files_loadable pqInputs_dirs_loadable
  publicBundle_files_loadable
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps cliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open BugInjection.Proofs.Computational.Tier1b.RealCryptoCerts (
  certDh36 certDh36_eq_ref certDh46 certDh46_eq_ref certPk3 certPk3_eq_ref
  certPk4 certPk4_eq_ref certPk6 certPk6_eq_ref certSk3 certSk3_clamped
  certSk4 certSk4_clamped certSk6 certSk6_clamped
)
open BugInjection.Proofs.Computational.Tier1b.Bug09Witness (
  bug09KpkPub bug09KpkSec bug09KpkSec_terminates
)

/-! ## 1. Mutated `Bug02` Session Builder & Single-Path `CliHrmModelOps` -/

/-- `Bug02` `CliProtocolModelOps`: identical to `cliProtocolOpsWith False False (fun _ _ => False)`
with `allowSetUnack := False` (matching `Bug02`'s stripped `set_unacknowledged_*` atoms and
requiring no `SampleNTT` excuse, MAC verification, or `spqr::recv` contracts). -/
@[expose] noncomputable def bug02ProtocolOps : CliProtocolModelOps :=
  { cliProtocolOps with
    allowSampleNttExcuse := False
    allowSignalMsgVerifyMac := False
    spqrRecvTerminates := fun _ _ => False
    allowSetUnack := False }

/-- Closed HRM stack bound for `Bug02`. -/
@[expose] noncomputable def bug02HrmStack : Nat :=
  hrmStackMax bug02ProtocolOps cliStoresSpqrOps

/-- Mutated `ProtoSessionData` written by `Bug02`'s `libsignal_cli_handshake::initiate`:
omits `set_unacknowledged_pre_key_message` (`pendingPreKey := none`) and
`set_unacknowledged_kyber_pre_key_id` (retaining `set_kyber_ciphertext`'s sentinel
`pendingKyberPreKey.preKeyId := 0xffffffff#32`). -/
@[expose] def bug02BuildSessionState (ourIk : IdentityKey) (bundle : PreKeyBundleData)
    (basePub : PublicKey) (sendKp : KeyPair)
    (sendRk : List (BitVec 8)) (recvCk sendCk : ChainKey)
    (pqState kyberCtRaw : List (BitVec 8)) (localRegId : BitVec 32) : ProtoSessionData :=
  { initBuildSessionState ourIk bundle basePub sendKp sendRk recvCk sendCk
      pqState kyberCtRaw localRegId with
    pendingPreKey := none
    pendingKyberPreKey := some { ciphertext := 8#8 :: kyberCtRaw, preKeyId := 0xffffffff#32 } }

/-- Straight-line happy-path domain predicate for `Bug02`'s mutated `initiate`
(`opk = none`, no prior peer identity, no prior session, valid signatures, non-zero DHs,
self-session `false`, terminating ML-KEM-1024 encaps, successful chain/SPQR/serialize). -/
@[expose] def bug02InitDom
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (_lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges)
    (bundle : PreKeyBundleData) (tape : List (BitVec 8)) : Prop :=
  rName.length ≤ 8180 ∧
  lName.length ≤ 8180 ∧
  bundle.signedPreKeySig.length < 2 ^ 61 ∧
  bundle.kyberPreKeySig.length < 2 ^ 61 ∧
  bundle.kyberPreKeyPublicRaw.length = 1568 ∧
  bundle.preKeyId = none ∧
  bundle.preKeyPublic = none ∧
  DirValidRead entries [] chIdOwn idKeyPairFileBytes ∧
  DirValidRead entries [] chIdOwn regIdFileBytes ∧
  DirValidRead entries identitiesDirBytes chIdPeers rName ∧
  DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev) ∧
  chIdPeers.length ≤ 64 ∧
  chSess.length ≤ 64 ∧
  evalPeerIdentity entries chIdPeers rName = some none ∧
  (∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
    bs = []) ∧
  evalLoadSession sops.sessDec entries chSess rName rDev = some none ∧
  pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize
    bundle.signedPreKeySig = true ∧
  pops.sigVerify bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw)
    bundle.kyberPreKeySig = true ∧
  Kyber1024EncapsTerminates bundle.kyberPreKeyPublicRaw ∧
  ∃ ourIk ourIdSk localRegId sendRk sendCk pqState serBs,
    evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk) ∧
    evalGetLocalRegId entries chIdOwn = some localRegId ∧
    isSameAccountBool ourIk lName bundle.identityKey rName = false ∧
    let baseKp := initKeyPairFromRaw32 (coinsDraw tape 32).1 (coinsDraw_fst_length tape 32)
    let tape1 := tape.drop 32
    let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
    let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
    let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
    dh1 ≠ List.replicate 32 0#8 ∧
    dh2 ≠ List.replicate 32 0#8 ∧
    dh3 ≠ List.replicate 32 0#8 ∧
    let (ctBs, ssBs) := pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)
    let (rk, ck, pqrKey) := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 none ssBs)
    let sendKp := initKeyPairFromRaw32 (coinsDraw (tape1.drop 128) 32).1
      (coinsDraw_fst_length (tape1.drop 128) 32)
    pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey = .ok (sendRk, sendCk) ∧
    spqrInitialStateRes realCrypto.F realPqxdhPrims.K (initSpqrParams pqrKey false) = .ok pqState ∧
    let newSd := bug02BuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk
      pqState ctBs localRegId
    sops.sessSerBounded [] (some newSd) ∧
    sops.sessEnc [] (some newSd) = some serBs

/-- Pure evaluator for `Bug02`'s mutated `libsignal_cli_handshake::initiate` on the happy path. -/
@[expose] noncomputable def bug02InitEval
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (_lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges)
    (bundle : PreKeyBundleData) (tape : List (BitVec 8)) :
    HrmEval (DirChanges × DirChanges × DirChanges) :=
  match evalGetIdentityKeyPair entries chIdOwn with
  | none => .err
  | some (ourIk, ourIdSk) =>
    let baseKp := initKeyPairFromRaw32 (coinsDraw tape 32).1 (coinsDraw_fst_length tape 32)
    let tape1 := tape.drop 32
    let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
    let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
    let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
    let (ctBs, ssBs) := pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)
    let (rk, ck, pqrKey) := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 none ssBs)
    let sendKp := initKeyPairFromRaw32 (coinsDraw (tape1.drop 128) 32).1
      (coinsDraw_fst_length (tape1.drop 128) 32)
    match pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey with
    | .error _ => .err
    | .ok (sendRk, sendCk) =>
      match spqrInitialStateRes realCrypto.F realPqxdhPrims.K
          (initSpqrParams pqrKey (isSameAccountBool ourIk lName bundle.identityKey rName)) with
      | .error _ => .err
      | .ok pqState =>
        match evalGetLocalRegId entries chIdOwn with
        | none => .err
        | some localRegId =>
          let newSd := bug02BuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk
            pqState ctBs localRegId
          match sops.sessEnc [] (some newSd) with
          | none => .err
          | some serBs =>
            .ok (chIdOwn, dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize,
              dirUpsert chSess (addressTextBytes rName rDev) serBs)

/-- Single-operation `CliHrmModelOps` for `Bug02`: only `initDom`/`initEval` is active; the 3
unreached operations (`decPrekey`, `enc`, `decSignal`) have vacuous `False` domains. -/
@[expose] noncomputable def bug02Hops : CliHrmModelOps :=
  { defaultHrmModelOps bug02ProtocolOps cliStoresSpqrOps bug02HrmStack with
    initDom := bug02InitDom bug02ProtocolOps cliStoresSpqrOps
    initEval := bug02InitEval bug02ProtocolOps cliStoresSpqrOps
    decPrekeyDom := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => False
    decPrekeyEval := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => .err
    encDom := fun _ _ _ _ _ _ _ _ _ _ => False
    encEval := fun _ _ _ _ _ _ _ _ _ _ => .err
    decSignalDom := fun _ _ _ _ _ _ _ _ _ _ => False
    decSignalEval := fun _ _ _ _ _ _ _ _ _ _ => .err }

/-! ## 2. Concrete Zero-`rfl_kernel` Initiator Witness -/

/-- Sessionless initiator Alice (`certSk4`, `regId := 1111#32`, no prekeys). -/
@[expose] def bug02StA0 : PqParty :=
  { party := .A
    me := { idPriv := certSk4, regId := 1111#32 }
    peerId := none
    session := none
    signed := []
    oneTime := []
    kyberOneTime := []
    kyberLastResort := [] }

/-- Concrete `UnreachedPqxdhPrimitives` fixing real Curve25519/XEdDSA. -/
@[expose] noncomputable def bug02X : UnreachedPqxdhPrimitives :=
  realUnreachedPrims (fun _ => ([], []))

/-- Valid XEdDSA signature by Bob (`certSk6`) over Bob's SPK (`certPk6`). -/
@[expose] def bug02SpkSig : List.Vector (BitVec 8) 64 :=
  CryptoGames.XEdDSA.realXeddsaSignVec certSk6 (djbKey certPk6) (List.Vector.replicate 64 0#8)

/-- Valid XEdDSA signature by Bob (`certSk6`) over Bob's all-zero Kyber-1024 PK (`bug09KpkPub`). -/
@[expose] def bug02KpkSig : List.Vector (BitVec 8) 64 :=
  CryptoGames.XEdDSA.realXeddsaSignVec certSk6 (kyberKey bug09KpkPub) (List.Vector.replicate 64 0#8)

/-- Valid responder pre-key bundle for Bob (`opk := none`, `kpkPub := bug09KpkPub`). -/
@[expose] def bug02Bundle : PreKeyBundleFields :=
  { regId := 2222#32
    idPub := certPk6
    spkId := 7#32
    spkPub := certPk6
    spkSig := bug02SpkSig
    opk := none
    kpkId := 9#32
    kpkPub := bug09KpkPub
    kpkSig := bug02KpkSig }

/-- 192-byte initiator coin tape (`baseSk = certSk3`, `kemCoins = 0^32`, `sendSk = certSk3`). -/
@[expose] def bug02Tape : List.Vector (BitVec 8) initiateTapeLen :=
  ⟨certSk3.toList ++ List.replicate 128 0#8 ++ certSk3.toList, by
    simp [initiateTapeLen]⟩

/-- Concrete `init` CLI input for `Bug02`. -/
@[expose] noncomputable def bug02InitInp : Inputs :=
  pqInitInputs realPEParams bug02StA0 bug02Bundle bug02Tape

/-! ## 3. Pure Cryptographic & Length Lemmas (Zero `rfl_kernel`) -/

/-- `Kyber1024EncapsTerminates bug09KpkPub.toList` follows directly from
`Bug09Witness.bug09KpkSec_terminates` because both extract the same `ρ = 0^32` seed. -/
theorem bug02KpkPub_terminates : Kyber1024EncapsTerminates bug09KpkPub.toList := by
  have hdec := bug09KpkSec_terminates
  unfold CryptoGames.MLKEM.Kyber1024DecapsTerminates at hdec
  unfold Kyber1024EncapsTerminates
  have h1 : (bug09KpkSec.toList.drop 3072).take 32 = List.replicate 32 0#8 := by
    change ((List.replicate 3168 0#8).drop 3072).take 32 = List.replicate 32 0#8
    rw [List.drop_replicate, List.take_replicate]; rfl
  have h2 : (bug09KpkPub.toList.drop 1536).take 32 = List.replicate 32 0#8 := by
    change ((List.replicate 1568 0#8).drop 1536).take 32 = List.replicate 32 0#8
    rw [List.drop_replicate, List.take_replicate]; rfl
  rw [h1] at hdec
  rw [h2]
  exact hdec

private theorem realXeddsaSign_len64 (sk m r : List UInt8) :
    (CryptoGames.XEdDSA.realXeddsaSign sk m r).length = 64 := by
  have hcomp : ∀ pt, (CryptoGames.XEdDSA.realXeddsaPrims.compress pt).length = 32 := fun pt => by
    change ((VerifiedLibraries.Common.encodeEd pt).map UInt8.ofBitVec).length = 32
    simp [VerifiedLibraries.Common.encodeEd, VerifiedLibraries.Common.natToLeBytes]
  have hadd : ∀ a b, (CryptoGames.XEdDSA.realXeddsaPrims.scalarAdd a b).length = 32 :=
    realScalarAdd_len
  unfold CryptoGames.XEdDSA.realXeddsaSign
  dsimp only
  simp [hcomp, hadd]

private theorem vecU8_u8Vec_of_len {n : Nat} {bs : List UInt8} (h : bs.length = n) :
    vecU8 (u8Vec n bs) = bs := by
  have hlen : (ofU8 bs).length = n := by simp [h]
  simp [vecU8, u8Vec, CryptoVerification.E2E.fitVec, List.Vector.toList, hlen]

private theorem vecU8_realXeddsaSignVec (sk : List.Vector (BitVec 8) 32) (m : List (BitVec 8))
    (r : List.Vector (BitVec 8) 64) :
    vecU8 (CryptoGames.XEdDSA.realXeddsaSignVec sk m r) =
      CryptoGames.XEdDSA.realXeddsaSign (vecU8 sk) (toU8 m) (vecU8 r) :=
  vecU8_u8Vec_of_len (realXeddsaSign_len64 _ _ _)

private theorem bug02X_sigPkGen_certSk6 :
    bug02X.sigPkGen (vecU8 certSk6) = vecU8 certPk6 := by
  change vecU8 (x25519PubFromSecretRef (clampScalar (u8Vec 32 (vecU8 certSk6)))) = vecU8 certPk6
  have hu : u8Vec 32 (vecU8 certSk6) = certSk6 := by
    apply List.Vector.eq
    have hcomp : (UInt8.toBitVec ∘ UInt8.ofBitVec) = id := funext fun b => rfl
    simp [u8Vec, CryptoVerification.E2E.fitVec, List.Vector.toList, ofU8, vecU8, toU8, hcomp]
  rw [hu, certSk6_clamped, certPk6_eq_ref]

private theorem bug02_sigVerify_spk :
    (modelPrims bug02X realPEParams).sigVerify
      (vecU8 certPk6) (SignalPqxdh.encodeEC (vecU8 certPk6)) (vecU8 bug02SpkSig) = true := by
  have hpk : (realUnreachedPrims (fun _ => ([], []))).sigPkGen (vecU8 certSk6) = vecU8 certPk6 :=
    bug02X_sigPkGen_certSk6
  have hec : SignalPqxdh.encodeEC (vecU8 certPk6) = toU8 (djbKey certPk6) := rfl
  rw [hec, ← hpk, bug02SpkSig, vecU8_realXeddsaSignVec]
  exact realXeddsaSign_correct (fun _ => ([], [])) _ _ _

private theorem bug02_sigVerify_kpk :
    (modelPrims bug02X realPEParams).sigVerify
      (vecU8 certPk6) (SignalPqxdh.encodeKEM (vecU8 bug09KpkPub)) (vecU8 bug02KpkSig) = true := by
  have hpk : (realUnreachedPrims (fun _ => ([], []))).sigPkGen (vecU8 certSk6) = vecU8 certPk6 :=
    bug02X_sigPkGen_certSk6
  have hkem : SignalPqxdh.encodeKEM (vecU8 bug09KpkPub) = toU8 (kyberKey bug09KpkPub) := rfl
  rw [hkem, ← hpk, bug02KpkSig, vecU8_realXeddsaSignVec]
  exact realXeddsaSign_correct (fun _ => ([], [])) _ _ _

private theorem certDh36_ne_zero : certDh36.toList ≠ List.replicate 32 0#8 := by decide
private theorem certDh46_ne_zero : certDh46.toList ≠ List.replicate 32 0#8 := by decide

private theorem encodeVarintAux_len_pos : ∀ (fuel : Nat) (x : BitVec 64),
    0 < fuel → 1 ≤ (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarintAux fuel x).length
  | 0, _, h => nomatch h
  | fuel + 1, x, _ => by
    unfold CryptoVerification.LibsignalSpqrV1.Proto.encodeVarintAux
    split_ifs <;> simp

private theorem encodeVarintAux_len_mono : ∀ (fuel : Nat) (x y : BitVec 64),
    x.toNat ≤ y.toNat →
    (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarintAux fuel x).length ≤
      (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarintAux fuel y).length
  | 0, _, _, _ => Nat.le_refl _
  | fuel + 1, x, y, hxy => by
    unfold CryptoVerification.LibsignalSpqrV1.Proto.encodeVarintAux
    split_ifs with hx hy hy
    · simp
    · simp only [List.length_cons, List.length_nil]
      omega
    · exfalso; bv_omega
    · simp only [List.length_cons]
      have hsh : (x >>> 7).toNat ≤ (y >>> 7).toNat := by bv_omega
      have ih := encodeVarintAux_len_mono fuel (x >>> 7) (y >>> 7) hsh
      omega

private theorem varintLen_mono {a b : Nat} (hle : a ≤ b) (hb : b < 2 ^ 64) :
    varintLen (BitVec.ofNat 64 a) ≤ varintLen (BitVec.ofNat 64 b) := by
  rw [← encodeVarint_length, ← encodeVarint_length]
  have ha : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hb' : (BitVec.ofNat 64 b).toNat = b := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  exact encodeVarintAux_len_mono 10 _ _ (by omega)

private theorem encodeProto3U32_len_le (t : BitVec 8) (v : BitVec 32) :
    (encodeProto3U32 t v).length ≤ 11 := by
  unfold encodeProto3U32
  split_ifs
  · simp
  · simp only [List.length_cons, List.length_nil, List.length_append, encodeVarint_length]
    have := (varintLen_bounds (v.zeroExtend 64)).2; omega

private theorem encodeProto3I32_len_le (t : BitVec 8) (v : BitVec 32) :
    (encodeProto3I32 t v).length ≤ 11 := by
  unfold encodeProto3I32
  split_ifs
  · simp
  · simp only [List.length_cons, List.length_nil, List.length_append, encodeVarint_length]
    have := (varintLen_bounds (v.signExtend 64)).2; omega

private theorem encodeProto3U64_len_le (t : BitVec 8) (v : BitVec 64) :
    (encodeProto3U64 t v).length ≤ 11 := by
  unfold encodeProto3U64
  split_ifs
  · simp
  · simp only [List.length_cons, List.length_nil, List.length_append, encodeVarint_length]
    have := (varintLen_bounds v).2; omega

private theorem encodeOptU32_len_le (t : BitVec 8) (v : Option (BitVec 32)) :
    (encodeOptU32 t v).length ≤ 11 := by
  cases v with
  | none => simp [encodeOptU32]
  | some x =>
    unfold encodeOptU32
    simp only [List.length_cons, List.length_nil, List.length_append, encodeVarint_length]
    have := (varintLen_bounds (x.zeroExtend 64)).2; omega

private theorem encodeProto3Bytes_len_le (t : BitVec 8) (bs : List (BitVec 8)) :
    (encodeProto3Bytes t bs).length ≤ 11 + bs.length := by
  unfold encodeProto3Bytes
  split_ifs
  · simp
  · simp only [List.length_cons, List.length_nil, List.length_append, encodeVarint_length]
    have := (varintLen_bounds (BitVec.ofNat 64 bs.length)).2; omega

private theorem encodeDelimited_len_le (t : BitVec 8) (bs : List (BitVec 8)) :
    (encodeDelimited t bs).length ≤ 11 + bs.length := by
  unfold encodeDelimited
  simp only [List.length_cons, List.length_nil, List.length_append, encodeVarint_length]
  have := (varintLen_bounds (BitVec.ofNat 64 bs.length)).2; omega

private theorem encodeChainRaw_len_le (ch : LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainData)
    (hmk : ch.messageKeys = []) :
    (encodeChainRaw ch).length ≤
      ch.senderRatchetKey.length + ch.senderRatchetKeyPrivate.length +
      (match ch.chainKey with | some ck => ck.key.length | none => 0) + 80 := by
  unfold encodeChainRaw encodeMessageKeyList
  rw [hmk]
  simp only [List.length_append, List.length_nil]
  have h1 := encodeProto3Bytes_len_le 0x0a#8 ch.senderRatchetKey
  have h2 := encodeProto3Bytes_len_le 0x12#8 ch.senderRatchetKeyPrivate
  cases hck : ch.chainKey with
  | none =>
    simp only [encodeOptChainKey, List.length_nil]
    omega
  | some ck =>
    simp only [encodeOptChainKey, encodeChainKey]
    have h3 := encodeDelimited_len_le 0x1a#8
      (encodeProto3U32 0x08#8 ck.index ++ encodeProto3Bytes 0x12#8 ck.key)
    simp only [List.length_append] at h3
    have h4 := encodeProto3U32_len_le 0x08#8 ck.index
    have h5 := encodeProto3Bytes_len_le 0x12#8 ck.key
    omega

private theorem initBuildSessionState_encode_le (ourIk : IdentityKey) (bundle : PreKeyBundleData)
    (basePub : PublicKey) (sendKp : KeyPair) (sendRk : List (BitVec 8))
    (recvCk sendCk : ChainKey) (pqState ctBs : List (BitVec 8)) (localRegId : BitVec 32)
    (hrk : sendRk.length = 32) (hpq : pqState.length ≤ 286196) (hct : ctBs.length = 1568) :
    (encodeSessionStructure
      (initBuildSessionState ourIk bundle basePub sendKp sendRk recvCk sendCk
        pqState ctBs localRegId)).length ≤ 300000 := by
  set sd := initBuildSessionState ourIk bundle basePub sendKp sendRk recvCk sendCk
    pqState ctBs localRegId
  have hu32 := encodeProto3U32_len_le
  have hi32 := encodeProto3I32_len_le
  have hu64 := encodeProto3U64_len_le
  have hopt32 := encodeOptU32_len_le
  have hbs := encodeProto3Bytes_len_le
  have hdel := encodeDelimited_len_le
  have hsc_le : (encodeOptChain sd.senderChain).length ≤ 200 := by
    dsimp only [sd, initBuildSessionState, encodeOptChain]
    set sc : LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainData :=
      { senderRatchetKey := sendKp.publicKey.serialize
        senderRatchetKeyPrivate := sendKp.privateKey.bytes.toList
        messageKeys := []
        chainKey := some (.ofChainKey sendCk) }
    have h1 := hdel 0x32#8 (encodeChainRaw sc)
    have h2 := encodeChainRaw_len_le sc rfl
    have hsrk : sc.senderRatchetKey.length = 33 := by simp [sc, PublicKey.serialize]
    have hspr : sc.senderRatchetKeyPrivate.length = 32 := sendKp.privateKey.bytes.toList_length
    have hck : (match sc.chainKey with | some ck => ck.key.length | none => 0) = 32 := by
      simp [sc, ProtoChainKeyData.ofChainKey, keyToBytes32]
    omega
  have hrc_le : (encodeChainList sd.receiverChains).length ≤ 200 := by
    dsimp only [sd, initBuildSessionState, encodeChainList]
    simp only [List.append_nil]
    set rc : LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainData :=
      { senderRatchetKey := bundle.signedPreKeyPublic.serialize
        senderRatchetKeyPrivate := []
        messageKeys := []
        chainKey := some (.ofChainKey recvCk) }
    have h1 := hdel 0x3a#8 (encodeChainRaw rc)
    have h2 := encodeChainRaw_len_le rc rfl
    have hsrk : rc.senderRatchetKey.length = 33 := by simp [rc, PublicKey.serialize]
    have hspr : rc.senderRatchetKeyPrivate.length = 0 := rfl
    have hck : (match rc.chainKey with | some ck => ck.key.length | none => 0) = 32 := by
      simp [rc, ProtoChainKeyData.ofChainKey, keyToBytes32]
    omega
  have hpp_le : (encodeOptPendingPreKey sd.pendingPreKey).length ≤ 100 := by
    dsimp only [sd, initBuildSessionState, encodeOptPendingPreKey, encodePendingPreKey]
    have h1 := hdel 0x4a#8
      (encodeOptU32 0x08#8 bundle.preKeyId ++ encodeProto3Bytes 0x12#8 basePub.serialize ++
       encodeProto3I32 0x18#8 bundle.signedPreKeyId ++ encodeProto3U64 0x20#8 0#64)
    simp only [List.length_append] at h1
    have h2 := hopt32 0x08#8 bundle.preKeyId
    have h3 := hbs 0x12#8 basePub.serialize
    have h4 := hi32 0x18#8 bundle.signedPreKeyId
    have h5 := hu64 0x20#8 0#64
    have hl : basePub.serialize.length = 33 := by simp [PublicKey.serialize]
    omega
  have hpk_le : (encodeOptPendingKyber sd.pendingKyberPreKey).length ≤ 1620 := by
    dsimp only [sd, initBuildSessionState, encodeOptPendingKyber, encodePendingKyber]
    have h1 := hdel 0x72#8
      (encodeProto3U32 0x08#8 bundle.kyberPreKeyId ++ encodeProto3Bytes 0x12#8 (8#8 :: ctBs))
    simp only [List.length_append] at h1
    have h2 := hu32 0x08#8 bundle.kyberPreKeyId
    have h3 := hbs 0x12#8 (8#8 :: ctBs)
    simp only [List.length_cons, hct] at h3
    omega
  unfold encodeSessionStructure
  simp only [List.length_append]
  have f1 := hu32 0x08#8 sd.sessionVersion
  have f2 := hbs 0x12#8 sd.localIdentityPublic
  have f3 := hbs 0x1a#8 sd.remoteIdentityPublic
  have f4 := hbs 0x22#8 sd.rootKey
  have f5 := hu32 0x28#8 sd.previousCounter
  have f9 := hu32 0x50#8 sd.remoteRegistrationId
  have f10 := hu32 0x58#8 sd.localRegistrationId
  have f11 := hbs 0x6a#8 sd.aliceBaseKey
  have f13 := hbs 0x7a#8 sd.pqRatchetState
  have hl_loc : sd.localIdentityPublic.length = 33 := by
    simp [sd, initBuildSessionState, IdentityKey.serialize, PublicKey.serialize]
  have hl_rem : sd.remoteIdentityPublic.length = 33 := by
    simp [sd, initBuildSessionState, IdentityKey.serialize, PublicKey.serialize]
  have hl_rk : sd.rootKey.length = 32 := hrk
  have hl_abk : sd.aliceBaseKey.length = 33 := by
    simp [sd, initBuildSessionState, PublicKey.serialize]
  have hl_pq : sd.pqRatchetState.length ≤ 286196 := hpq
  omega

private theorem bug02_record_len_lt (ourIk : IdentityKey) (bundle : PreKeyBundleData)
    (basePub : PublicKey) (sendKp : KeyPair) (sendRk : List (BitVec 8))
    (recvCk sendCk : ChainKey) (pqState ctBs : List (BitVec 8)) (localRegId : BitVec 32)
    (hrk : sendRk.length = 32) (hpq : pqState.length ≤ 286196) (hct : ctBs.length = 1568) :
    (encodeRecordStructure []
      (some (bug02BuildSessionState ourIk bundle basePub sendKp sendRk recvCk sendCk
        pqState ctBs localRegId))).length <
    (encodeRecordStructure []
      (some (initBuildSessionState ourIk bundle basePub sendKp sendRk recvCk sendCk
        pqState ctBs localRegId))).length := by
  set sdBug := bug02BuildSessionState ourIk bundle basePub sendKp sendRk recvCk sendCk
    pqState ctBs localRegId
  set sdClean := initBuildSessionState ourIk bundle basePub sendKp sendRk recvCk sendCk
    pqState ctBs localRegId
  have hpp_bug : (encodeOptPendingPreKey sdBug.pendingPreKey).length = 0 := rfl
  have hpp_clean_ge : 37 ≤ (encodeOptPendingPreKey sdClean.pendingPreKey).length := by
    simp only [sdClean, initBuildSessionState, encodeOptPendingPreKey, encodePendingPreKey,
      encodeDelimited_length, LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.nestedMsgFieldLen,
      List.length_append]
    have hbk_len : (encodeProto3Bytes 0x12#8 basePub.serialize).length = 35 := by
      rw [encodeProto3Bytes_length]
      unfold LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.bytesProto3FieldLen
      simp only [PublicKey.serialize, List.length_cons, List.Vector.toList_length]
      decide
    have hvb := (varintLen_bounds (BitVec.ofNat 64
      ((encodeOptU32 0x08#8 bundle.preKeyId).length +
        (encodeProto3Bytes 0x12#8 basePub.serialize).length +
        (encodeProto3I32 0x18#8 bundle.signedPreKeyId).length +
        (encodeProto3U64 0x20#8 0#64).length))).1
    omega
  have hct_len : (encodeProto3Bytes 0x12#8 (8#8 :: ctBs)).length = 1572 := by
    rw [encodeProto3Bytes_length]
    unfold LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.bytesProto3FieldLen
    simp only [List.length_cons, hct]
    decide
  have hpk_bug : (encodeOptPendingKyber sdBug.pendingKyberPreKey).length = 1581 := by
    simp only [sdBug, bug02BuildSessionState, encodeOptPendingKyber, encodePendingKyber,
      encodeDelimited_length, LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.nestedMsgFieldLen,
      List.length_append, hct_len]
    have hu32_ff : (encodeProto3U32 0x08#8 0xffffffff#32).length = 6 := by decide
    rw [hu32_ff]
    decide
  have hpk_clean_ge : 1574 ≤ (encodeOptPendingKyber sdClean.pendingKyberPreKey).length := by
    simp only [sdClean, initBuildSessionState, encodeOptPendingKyber, encodePendingKyber,
      encodeDelimited_length, LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.nestedMsgFieldLen,
      List.length_append, hct_len]
    have hvb := (varintLen_bounds (BitVec.ofNat 64
      ((encodeProto3U32 0x08#8 bundle.kyberPreKeyId).length + 1572))).1
    omega
  have hsd_lt : (encodeSessionStructure sdBug).length < (encodeSessionStructure sdClean).length := by
    unfold encodeSessionStructure
    simp only [List.length_append]
    change _ + _ + _ + _ + _ + _ + _ + (encodeOptPendingPreKey sdBug.pendingPreKey).length + _ + _ + _ +
        (encodeOptPendingKyber sdBug.pendingKyberPreKey).length + _ <
      _ + _ + _ + _ + _ + _ + _ + (encodeOptPendingPreKey sdClean.pendingPreKey).length + _ + _ + _ +
        (encodeOptPendingKyber sdClean.pendingKyberPreKey).length + _
    have hsame :
        sdBug.sessionVersion = sdClean.sessionVersion ∧
        sdBug.localIdentityPublic = sdClean.localIdentityPublic ∧
        sdBug.remoteIdentityPublic = sdClean.remoteIdentityPublic ∧
        sdBug.rootKey = sdClean.rootKey ∧
        sdBug.previousCounter = sdClean.previousCounter ∧
        sdBug.senderChain = sdClean.senderChain ∧
        sdBug.receiverChains = sdClean.receiverChains ∧
        sdBug.remoteRegistrationId = sdClean.remoteRegistrationId ∧
        sdBug.localRegistrationId = sdClean.localRegistrationId ∧
        sdBug.aliceBaseKey = sdClean.aliceBaseKey ∧
        sdBug.pqRatchetState = sdClean.pqRatchetState := by
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hsame.1, hsame.2.1, hsame.2.2.1, hsame.2.2.2.1, hsame.2.2.2.2.1, hsame.2.2.2.2.2.1,
        hsame.2.2.2.2.2.2.1, hsame.2.2.2.2.2.2.2.1, hsame.2.2.2.2.2.2.2.2.1,
        hsame.2.2.2.2.2.2.2.2.2.1, hsame.2.2.2.2.2.2.2.2.2.2]
    omega
  have hsd_lt64 : (encodeSessionStructure sdClean).length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt
      (initBuildSessionState_encode_le ourIk bundle basePub sendKp sendRk recvCk sendCk
        pqState ctBs localRegId hrk hpq hct)
      (by decide)
  unfold encodeRecordStructure encodePrevSessions encodeDelimited
  simp only [List.append_nil, List.length_append, List.length_cons, List.length_nil, encodeVarint_length]
  have hv := varintLen_mono (Nat.le_of_lt hsd_lt) hsd_lt64
  omega

private theorem sessionDataBounded_bug02BuildSessionState (ourIk : IdentityKey)
    (bundle : PreKeyBundleData) (basePub : PublicKey) (sendKp : KeyPair)
    (sendRk : List (BitVec 8)) (recvCk sendCk : ChainKey)
    (pqState ctBs : List (BitVec 8)) (localRegId : BitVec 32)
    (hrk : sendRk.length = 32) (hpq : pqState.length ≤ 286196) (hct : ctBs.length = 1568) :
    SessionDataBounded (bug02BuildSessionState ourIk bundle basePub sendKp sendRk recvCk sendCk
      pqState ctBs localRegId) := by
  refine sessionDataBounded_of_parts
    ⟨by simp [bug02BuildSessionState, initBuildSessionState, IdentityKey.serialize, PublicKey.serialize],
     by simp [bug02BuildSessionState, initBuildSessionState, IdentityKey.serialize, PublicKey.serialize],
     hrk,
     by simp [bug02BuildSessionState, initBuildSessionState, PublicKey.serialize],
     hpq, ?_, ?_, ?_, ?_⟩
  · intro sc hsc
    dsimp only [bug02BuildSessionState, initBuildSessionState] at hsc
    injection hsc with hsc'; subst hsc'
    refine ⟨Or.inr (by simp [PublicKey.serialize]), Or.inr sendKp.privateKey.bytes.toList_length,
      fun ck hck => ?_, rfl⟩
    injection hck with hck'; subst hck'
    simp [ProtoChainKeyData.ofChainKey, keyToBytes32]
  · refine ⟨[⟨bundle.signedPreKeyPublic, some recvCk, []⟩], rfl, ⟨by simp, fun rc hrc => ?_⟩⟩
    rw [List.mem_singleton] at hrc; subst hrc
    exact ⟨Nat.zero_le _, fun _ h => nomatch h⟩
  · intro _ h; dsimp only [bug02BuildSessionState] at h; cases h
  · intro k hk
    dsimp only [bug02BuildSessionState] at hk
    injection hk with hk'; subst hk'
    simp [hct]

/-! ## 4. Domain Validity & `cliExecPre` / `cliExecEval ≠ pqxdhExpectedOutcome` -/

theorem bug02_stA0_in_domain : PqxdhPartyInSpecDomain realPEParams bug02StA0 := by
  refine ⟨(fun _ _ h => by dsimp only [bug02StA0] at h; cases h), ?_,
    by decide, by decide, by decide, by decide⟩
  intro f hf
  simp only [encodeDir, bug02StA0, List.mem_append, List.mem_cons, List.not_mem_nil,
    List.map_nil, List.flatten_nil, or_false] at hf
  have hcap : fileCapBytes = 2097152 := rfl
  rcases hf with rfl | rfl | rfl
  · have hvA : LibsignalBinary.Proofs.Cli.AddressParamDefs.ValidCliAddress (partyAddress .A) :=
      validCliAddress_of_pair validAddressPair_partyAddress .A
    have haddr_len : (CryptoVerification.SignalSession.textBytes (partyAddress .A).text).length ≤ 40 := by
      rw [LibsignalBinary.Proofs.Cli.AddressParamDefs.textBytes_validCliAddress hvA]
      have hle := (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_text_length hvA).2
      simp only [bytesOfString, List.length_map, String.length_toList]; omega
    dsimp only; exact ⟨by omega, fun _ => by omega⟩
  · have hlen : (CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
        ⟨djbKey (keyPairOf realPEParams.C certSk4).publicKey.bytes, certSk4.toList⟩).length ≤ 1000 := by
      have hvl (v : BitVec 64) : (CryptoVerification.LibsignalProtoCodec.encodeVarint v).length ≤ 10 :=
        LibsignalBinary.Proofs.Cli.MainBridge5.varintAux_len_le 10 v
      have hkey (t : Nat) (wt : CryptoVerification.LibsignalProtoCodec.WireType) :
          (CryptoVerification.LibsignalProtoCodec.encodeKey t wt).length ≤ 10 := hvl _
      have hbf (t : Nat) (bs : List (BitVec 8)) :
          (CryptoVerification.LibsignalProtoCodec.encodeBytesField t (some bs)).length ≤
            20 + bs.length := by
        unfold CryptoVerification.LibsignalProtoCodec.encodeBytesField
        simp only [List.length_append]
        have := hkey t .lengthDelimited
        have := hvl (BitVec.ofNat 64 bs.length)
        omega
      have hp3 (t : Nat) (bs : List (BitVec 8)) :
          (CryptoVerification.RecordCodecs.encodeProto3BytesField t bs).length ≤ 20 + bs.length := by
        unfold CryptoVerification.RecordCodecs.encodeProto3BytesField
        split_ifs
        · simp
        · exact hbf t bs
      unfold CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
      simp only [List.length_append]
      have h1 := hp3 1 (djbKey (keyPairOf realPEParams.C certSk4).publicKey.bytes)
      have h2 := hp3 2 certSk4.toList
      have hd : (djbKey (keyPairOf realPEParams.C certSk4).publicKey.bytes).length = 33 := by
        unfold djbKey; simp
      have hs : certSk4.toList.length = 32 := certSk4.toList_length
      omega
    dsimp only; exact ⟨by omega, fun _ => by omega⟩
  · dsimp only
    have h4 : (CryptoVerification.SignalSession.le32 1111#32).length = 4 := rfl
    exact ⟨by omega, fun _ => by omega⟩

private theorem bug02_commit_and_session_fsView (serBs : List (BitVec 8))
    (hser_len : serBs.length ≤ FS_SAFE_MAX_FILESIZE) :
    let pi := cliProcessInputs bug02InitInp
    let peerAddr := partyAddress .B
    let stStores : StoresState :=
      { identityOwn := [], signed := [], kyberOneTime := [], kyberLastResort := [],
        oneTime := [], pubDir := [],
        identityPeers := [(bytesOfString peerAddr.name, (⟨⟨certPk6⟩⟩ : IdentityKey).publicKey.serialize)],
        sessions := [(addressTextBytes (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device), serBs)] }
    CommitStoresValid (initFsState pi).entries stStores ∧
    fsView { initFsState pi with entries := commitStoresEntries (initFsState pi).entries stStores }
      (sessionFile peerAddr) = some serBs := by
  intro pi peerAddr stStores
  have hpair := validAddressPair_partyAddress
  have hpeer : LibsignalBinary.Proofs.Cli.AddressParamDefs.ValidCliAddress peerAddr :=
    validCliAddress_of_pair hpair .B
  have hflat_b := bundleFilesFlat_publicBundle bug02Bundle
  have hdirs : pi.dirs = partyDirs ++ [bundleDir] := rfl
  have hflat : FlatTwoTierFiles pi.files :=
    flatTwoTierFiles_pqInputsFor realPEParams hpair bug02StA0 (.init peerAddr bundleDir)
      hflat_b bug02Tape.toList []
  have hbnd : StoresCommitBounded stStores :=
    ⟨rfl, rfl, rfl,
     by simp [totalStoresEntries, stStores],
     fun kv hkv => by
       rw [List.mem_singleton] at hkv; subst hkv
       exact ⟨validStoreKey_validCliName hpeer, by
         unfold PublicKey.serialize FS_SAFE_MAX_FILESIZE; simp⟩,
     nofun, nofun, nofun,
     fun kv hkv => by
       rw [List.mem_singleton] at hkv; subst hkv
       exact ⟨validStoreKey_validCliAddr hpeer, hser_len⟩⟩
  obtain ⟨hcv, hflat_ch, hfs⟩ := commitStoresValid_and_fsView hdirs (by simp) hflat hbnd
  refine ⟨hcv, ?_⟩
  have hflat_lhs := flatTwoTierFiles_append hflat hflat_ch
  have hp0 := normalizePath_encodeDirFor_paths hpeer 0#32
  have hn_se : normalizePath
      (cStringOfBytes (LibsignalBinary.Proofs.Cli.StoresDefs.dirEffectivePath
        LibsignalBinary.Proofs.Cli.StoresDefs.sessionsDirBytes
        (addressTextBytes (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device)))) =
      ["sessions", peerAddr.text] := by
    have hs := LibsignalBinary.Proofs.Cli.MainBridge1.cStringOfBytes_static
    have vd_se := LibsignalBinary.Proofs.Cli.MainBridge1.validComp_storeDirs.2.1
    show normalizePath (cStringOfBytes (LibsignalBinary.Proofs.Cli.ParseDefs.pathBytes _ _)) = _
    rw [LibsignalBinary.Proofs.Cli.MainBridge2.addressTextBytes_validCliAddress hpeer,
        LibsignalBinary.Proofs.Cli.MainBridge1.cStringOfBytes_pathBytes, hs.2.2.2.2.2.1,
        LibsignalBinary.Proofs.Cli.AddressParamDefs.cStringOfBytes_validCliAddress hpeer]
    exact LibsignalBinary.Proofs.Cli.MainBridge1.normalizePath_pair vd_se
      (LibsignalBinary.Proofs.Cli.MainBridge2.validComp_validCliAddressText_mb hpeer)
  rw [hfs, filesOf_eq_of_flat hflat_lhs (sessionFile peerAddr), hp0.2.2.2.2.2.1]
  have hns : ["sessions", peerAddr.text] ∉
      CryptoVerification.SignalSession.stdioPaths.map normalizePath := fun hm =>
    (by decide : ∀ q ∈ CryptoVerification.SignalSession.stdioPaths.map normalizePath,
      q.head? ≠ some "sessions") _ hm rfl
  have hfq : LibsignalBinary.Proofs.Cli.MainBridge1.isFileQueryPathB ["sessions", peerAddr.text] = true :=
    (isFileQueryPathB_iff _).mpr ⟨by simp, fun _ _ he => by simp at he, fun _ he => by
      injection he with h1 _; revert h1; decide⟩
  simp only [hns, ↓reduceIte, hfq, revLookup_append]
  unfold storesChangesToFiles
  dsimp only [stStores]
  simp [dirChangesToFiles, LibsignalBinary.Proofs.Cli.MainBridge1.revLookup, hn_se]

private theorem bug02_init_crypto_witness :
    let fs0 := initFsState (cliProcessInputs bug02InitInp)
    let bd := bundleDataOfFields bug02Bundle (BitVec.ofNat 8 (partyAddress .B).device)
    ∃ newSdBug newSdClean : ProtoSessionData,
      bug02InitDom bug02ProtocolOps cliStoresSpqrOps fs0.entries
        (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device)
        (bytesOfString (partyAddress .A).name) (BitVec.ofNat 8 (partyAddress .A).device)
        [] [] [] bd bug02Tape.toList ∧
      bug02InitEval bug02ProtocolOps cliStoresSpqrOps fs0.entries
        (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device)
        (bytesOfString (partyAddress .A).name) (BitVec.ofNat 8 (partyAddress .A).device)
        [] [] [] bd bug02Tape.toList =
        .ok ([], [(bytesOfString (partyAddress .B).name, bd.identityKey.publicKey.serialize)],
          [(addressTextBytes (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device),
            encodeRecordStructure [] (some newSdBug))]) ∧
      LibsignalBinary.Proofs.Cli.HandshakeInitiate0.handshakeInitEval
        realCrypto.F realPqxdhPrims.K cliProtocolOps cliStoresSpqrOps fs0.entries
        (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device)
        (bytesOfString (partyAddress .A).name) (BitVec.ofNat 8 (partyAddress .A).device)
        [] [] [] bd bug02Tape.toList =
        .ok ([], [(bytesOfString (partyAddress .B).name, bd.identityKey.publicKey.serialize)],
          [(addressTextBytes (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device),
            encodeRecordStructure [] (some newSdClean))]) ∧
      (encodeRecordStructure [] (some newSdBug)).length <
        (encodeRecordStructure [] (some newSdClean)).length ∧
      (encodeRecordStructure [] (some newSdClean)).length ≤ FS_SAFE_MAX_FILESIZE := by
  intro fs0 bd
  let cmd := Cmd.init (partyAddress .B) bundleDir
  have hpair := validAddressPair_partyAddress
  have hdomF : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A) (partyAddress .B) bug02StA0 :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr bug02_stA0_in_domain
  have hflat_b := bundleFilesFlat_publicBundle bug02Bundle
  have hfs0 :
      initFsState (cliProcessInputs (pqInputsFor realPEParams (partyAddress .A) (partyAddress .B)
        bug02StA0 cmd
        (CryptoVerification.SignalSession.PublicBundle.files bundleDir (publicBundleOf bug02Bundle))
        bug02Tape.toList [])) = fs0 :=
    congrArg (fun x => initFsState (cliProcessInputs x))
      (pqInitInputsFor_partyAddress realPEParams bug02StA0 bug02Bundle bug02Tape)
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bug02StA0)
    (cmd := cmd) (coins := bug02Tape.toList) (stdin := []) hpair (by simp [cmd]) hflat_b
  have hst_ev := storesEval_pqInputsFor hpair hdomF (cmd := cmd) (coins := bug02Tape.toList)
    (stdin := []) (by simp [cmd]) hflat_b
  have hload := evalLoadSession_pqInputsFor cliProtocolFullLawsFor_holds hpair hdomF
    (cmd := cmd) (coins := bug02Tape.toList) (stdin := []) (by simp [cmd]) hflat_b
  have hdget := dirGetOpt_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bug02StA0)
    (cmd := cmd) (coins := bug02Tape.toList) (stdin := []) hpair hdomF (by simp [cmd]) hflat_b
  dsimp only at hdvr hst_ev hload hdget
  rw [hfs0] at hdvr hst_ev hload hdget
  dsimp only [addrOfParty, bug02StA0, Party.other] at hst_ev hload hdget
  have ht192 : bug02Tape.toList.length = 192 := bug02Tape.toList_length
  have hdraw1 : (coinsDraw bug02Tape.toList 32).1 = certSk3.toList := by
    unfold coinsDraw bug02Tape
    simp [certSk3.toList_length]
  have hkp3 : keyPairOf realCrypto certSk3 = ⟨⟨certPk3⟩, ⟨certSk3⟩⟩ := by
    unfold keyPairOf realCrypto; dsimp only; rw [certSk3_clamped, certPk3_eq_ref]
  have hkp4 : keyPairOf realCrypto certSk4 = ⟨⟨certPk4⟩, ⟨certSk4⟩⟩ := by
    unfold keyPairOf realCrypto; dsimp only; rw [certSk4_clamped, certPk4_eq_ref]
  have hbase_kp : initKeyPairFromRaw32 (coinsDraw bug02Tape.toList 32).1
      (coinsDraw_fst_length bug02Tape.toList 32) = ⟨⟨certPk3⟩, ⟨certSk3⟩⟩ := by
    rw [← hkp3]
    apply congrArg (keyPairOf realCrypto)
    exact Subtype.ext hdraw1
  have hdraw2 : (coinsDraw ((bug02Tape.toList.drop 32).drop 128) 32).1 = certSk3.toList := by
    unfold coinsDraw bug02Tape
    simp [certSk3.toList_length]
  have hsend_kp : initKeyPairFromRaw32 (coinsDraw ((bug02Tape.toList.drop 32).drop 128) 32).1
      (coinsDraw_fst_length ((bug02Tape.toList.drop 32).drop 128) 32) = ⟨⟨certPk3⟩, ⟨certSk3⟩⟩ := by
    rw [← hkp3]
    apply congrArg (keyPairOf realCrypto)
    exact Subtype.ext hdraw2
  dsimp only [realPEParams] at hst_ev
  rw [hkp4] at hst_ev
  have hdh1 : (x25519Ref certSk4 bd.signedPreKeyPublic.bytes).toList = certDh46.toList :=
    congrArg List.Vector.toList certDh46_eq_ref
  have hdh2 : (x25519Ref certSk3 bd.identityKey.publicKey.bytes).toList = certDh36.toList :=
    congrArg List.Vector.toList certDh36_eq_ref
  have hdh3 : (x25519Ref certSk3 bd.signedPreKeyPublic.bytes).toList = certDh36.toList :=
    congrArg List.Vector.toList certDh36_eq_ref
  have hic_len : (initKemCoins (bug02Tape.toList.drop 32)).length = 32 := by simp [initKemCoins]
  obtain ⟨kemCt, kemSs, hkem_def⟩ :
      ∃ ct ss, realPqxdhPrims.encaps bug09KpkPub
        ⟨initKemCoins (bug02Tape.toList.drop 32), hic_len⟩ = (ct, ss) :=
    ⟨_, _, Prod.mk.eta.symm⟩
  have hkem_eq : bug02ProtocolOps.kyberEncaps bd.kyberPreKeyPublicRaw
      (initKemCoins (bug02Tape.toList.drop 32)) = (kemCt.toList, kemSs.toList) := by
    change cliProtocolOps.kyberEncaps bug09KpkPub.toList _ = _
    rw [cliProtocolFullLawsFor_holds.kyberEncaps_eq bug09KpkPub.toList _ bug09KpkPub.toList_length hic_len]
    change ((realPqxdhPrims.encaps bug09KpkPub
      ⟨initKemCoins (bug02Tape.toList.drop 32), hic_len⟩).1.toList,
      (realPqxdhPrims.encaps bug09KpkPub
      ⟨initKemCoins (bug02Tape.toList.drop 32), hic_len⟩).2.toList) = _
    rw [hkem_def]
  set secretsBs := initBuildSecrets certDh46.toList certDh36.toList certDh36.toList none kemSs.toList
  obtain ⟨dk, hdk_def⟩ : ∃ d, (modelPrims bug02X realPEParams).hkdfDerive96 (toU8 secretsBs) = d :=
    ⟨_, rfl⟩
  have hdk_eq : bug02ProtocolOps.deriveKeys secretsBs =
      (ofU8 dk.rootKey, ⟨bytesToKey32 (ofU8 dk.chainKey), 0#32⟩, ofU8 dk.pqrKey) := by
    rw [← hdk_def]
    exact cliProtocolFullLawsFor_holds.deriveKeys_eq bug02X secretsBs
  have hdk_lens : (ofU8 dk.rootKey).length = 32 ∧ (ofU8 dk.pqrKey).length = 32 := by
    have h := LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhDeriveKeys_lengths realCrypto.F secretsBs
    change (bug02ProtocolOps.deriveKeys secretsBs).1.length = 32 ∧ _ ∧
      (bug02ProtocolOps.deriveKeys secretsBs).2.2.length = 32 at h
    rw [hdk_eq] at h
    exact ⟨h.1, h.2.2⟩
  dsimp only [secretsBs] at hdk_eq
  set rk0 := bytesToKey32 (ofU8 dk.rootKey)
  have hcc_ok : ∃ sendRk sendCk,
      rootCreateChain realCrypto rk0 ⟨certPk6⟩ ⟨certSk3⟩ = .ok (sendRk, sendCk) := by
    unfold rootCreateChain CryptoGames.Ratchet.createChain
    have hx : realCrypto.X (clampScalar certSk3) certPk6 = certDh36 := by
      change x25519Ref (clampScalar certSk3) certPk6 = certDh36
      rw [certSk3_clamped]; exact certDh36_eq_ref
    rw [hx, ite_eq_right (fun h => absurd h certDh36_ne_zero)]
    exact ⟨_, _, rfl⟩
  obtain ⟨sendRkKey, sendCk, hcc_model⟩ := hcc_ok
  have hbd_ik : bd.identityKey = ⟨⟨certPk6⟩⟩ := rfl
  have hbd_spk : bd.signedPreKeyPublic = ⟨certPk6⟩ := rfl
  have hbd_spksig : bd.signedPreKeySig = bug02SpkSig.toList := rfl
  have hbd_kpk : bd.kyberPreKeyPublicRaw = bug09KpkPub.toList := rfl
  have hbd_kpksig : bd.kyberPreKeySig = bug02KpkSig.toList := rfl
  have hcc_cli : bug02ProtocolOps.createChainEval (ofU8 dk.rootKey) bd.signedPreKeyPublic ⟨certSk3⟩ =
      .ok (keyToBytes32 sendRkKey, sendCk) := by
    rw [hbd_spk]
    have h := cliProtocolFullLawsFor_holds.createChainEval_eq rk0 ⟨certPk6⟩ ⟨certSk3⟩
    rw [keyToBytes32_bytesToKey32 hdk_lens.1] at h
    unfold bug02ProtocolOps
    dsimp only
    rw [h, hcc_model]
    rfl
  obtain ⟨pqState, hspqr_ok, hspqr_eq, _⟩ :=
    spqrV1Init_eq realCrypto.F realPqxdhPrims.K .a2b (bytesToKey32 (ofU8 dk.pqrKey))
  have hspqr_cli : spqrInitialStateRes realCrypto.F realPqxdhPrims.K
      (initSpqrParams (ofU8 dk.pqrKey) false) = .ok pqState := by
    have hpar : initSpqrParams (ofU8 dk.pqrKey) false =
        CryptoVerification.LibsignalSpqrV1.libsignalSpqrParams false .a2b
          (bytesToKey32 (ofU8 dk.pqrKey)) := by
      unfold initSpqrParams CryptoVerification.LibsignalSpqrV1.libsignalSpqrParams
        CryptoVerification.LibsignalSpqrV1.libsignalChainParams
        CryptoVerification.LibsignalSpqrV1.Direction.ofSpqrDirection
      simp [keyToBytes32_bytesToKey32 hdk_lens.2]
    rw [hpar]
    unfold spqrInitialStateRes
    rw [hspqr_ok]
  have hpq_len : pqState.length ≤ 286196 := by
    rw [← hspqr_eq]
    exact topStateTight_length_le _ _ (topStateTight_init realCrypto.F realPqxdhPrims.K .a2b _)
  set ourIk : IdentityKey := ⟨⟨certPk4⟩⟩
  set newSdBug := bug02BuildSessionState ourIk bd ⟨certPk3⟩ ⟨⟨certPk3⟩, ⟨certSk3⟩⟩
    (keyToBytes32 sendRkKey) ⟨bytesToKey32 (ofU8 dk.chainKey), 0#32⟩ sendCk pqState kemCt.toList 1111#32
  set newSdClean := initBuildSessionState ourIk bd ⟨certPk3⟩ ⟨⟨certPk3⟩, ⟨certSk3⟩⟩
    (keyToBytes32 sendRkKey) ⟨bytesToKey32 (ofU8 dk.chainKey), 0#32⟩ sendCk pqState kemCt.toList 1111#32
  have hser_bnd_bug : cliStoresSpqrOps.sessSerBounded [] (some newSdBug) :=
    cliProtocolFullLawsFor_holds.sessSerBounded_of_bounded [] newSdBug (by simp) nofun
      (sessionDataBounded_bug02BuildSessionState _ _ _ _ _ _ _ _ _ _
        (by simp [keyToBytes32]) hpq_len kemCt.toList_length)
  have hser_enc_bug : cliStoresSpqrOps.sessEnc [] (some newSdBug) =
      some (encodeRecordStructure [] (some newSdBug)) := rfl
  have hlen_lt := bug02_record_len_lt ourIk bd ⟨certPk3⟩ ⟨⟨certPk3⟩, ⟨certSk3⟩⟩
    (keyToBytes32 sendRkKey) ⟨bytesToKey32 (ofU8 dk.chainKey), 0#32⟩ sendCk pqState kemCt.toList 1111#32
    (by simp [keyToBytes32]) hpq_len kemCt.toList_length
  have hsig1 : bug02ProtocolOps.sigVerify bd.identityKey.publicKey bd.signedPreKeyPublic.serialize
      bd.signedPreKeySig = true := by
    rw [hbd_ik, hbd_spk, hbd_spksig]
    have h := cliProtocolFullLawsFor_holds.sigVerify_eq bug02X ⟨certPk6⟩
      (PublicKey.serialize ⟨certPk6⟩) bug02SpkSig.toList (by simp [PublicKey.serialize])
    unfold bug02ProtocolOps; dsimp only
    rw [h]
    exact bug02_sigVerify_spk
  have hsig2 : bug02ProtocolOps.sigVerify bd.identityKey.publicKey (8#8 :: bd.kyberPreKeyPublicRaw)
      bd.kyberPreKeySig = true := by
    rw [hbd_ik, hbd_kpk, hbd_kpksig]
    have h := cliProtocolFullLawsFor_holds.sigVerify_eq bug02X ⟨certPk6⟩
      (8#8 :: bug09KpkPub.toList) bug02KpkSig.toList (by simp)
    unfold bug02ProtocolOps; dsimp only
    rw [h]
    exact bug02_sigVerify_kpk
  have hsame_false : isSameAccountBool ourIk (bytesOfString (partyAddress .A).name)
      bd.identityKey (bytesOfString (partyAddress .B).name) = false :=
    isSameAccountBool_validPair hpair .A ourIk bd.identityKey
  have hdom_init : bug02InitDom bug02ProtocolOps cliStoresSpqrOps fs0.entries
      (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device)
      (bytesOfString (partyAddress .A).name) (BitVec.ofNat 8 (partyAddress .A).device)
      [] [] [] bd bug02Tape.toList := by
    refine ⟨by decide, by decide,
      by rw [hbd_spksig, bug02SpkSig.toList_length]; decide,
      by rw [hbd_kpksig, bug02KpkSig.toList_length]; decide,
      bug09KpkPub.toList_length, rfl, rfl,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.1 [] nofun,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.1 [] nofun,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      by decide, by decide, hst_ev.2.2.2.1, ?_, ?_, hsig1, hsig2, bug02KpkPub_terminates,
      ourIk, ⟨certSk4⟩, 1111#32, keyToBytes32 sendRkKey, sendCk,
      pqState, encodeRecordStructure [] (some newSdBug),
      hst_ev.2.1, hst_ev.2.2.1, hsame_false, ?_⟩
    · intro bs hbs
      rw [ext_dirGetOpt_nil] at hbs
      change LibsignalBinary.Proofs.Cli.StoresDefs.dirGetOpt _
        LibsignalBinary.Proofs.Cli.StoresDefs.sessionsDirBytes [] _ = some bs at hbs
      rw [hdget.2.2.2.2.1] at hbs
      injection hbs with h'; exact h'.symm
    · rw [hload]; rfl
    · dsimp only
      rw [hbase_kp, hdh1, hdh2, hdh3]
      simp only [hkem_eq, hdk_eq]
      rw [hsend_kp]
      refine ⟨certDh46_ne_zero, certDh36_ne_zero, certDh36_ne_zero,
        hcc_cli, hspqr_cli, hser_bnd_bug, hser_enc_bug⟩
  have hev_init : bug02InitEval bug02ProtocolOps cliStoresSpqrOps fs0.entries
      (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device)
      (bytesOfString (partyAddress .A).name) (BitVec.ofNat 8 (partyAddress .A).device)
      [] [] [] bd bug02Tape.toList =
      .ok ([], [(bytesOfString (partyAddress .B).name, bd.identityKey.publicKey.serialize)],
        [(addressTextBytes (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device),
          encodeRecordStructure [] (some newSdBug))]) := by
    unfold bug02InitEval
    rw [hst_ev.2.1]; dsimp only
    rw [hbase_kp, hdh1, hdh2, hdh3]
    simp only [hkem_eq, hdk_eq]
    rw [hsend_kp, hcc_cli, hsame_false, hspqr_cli, hst_ev.2.2.1]; rfl
  have hbd_pk : bd.preKeyPublic = none := rfl
  have hclean_ev :
      LibsignalBinary.Proofs.Cli.HandshakeInitiate0.handshakeInitEval
        realCrypto.F realPqxdhPrims.K cliProtocolOps cliStoresSpqrOps fs0.entries
        (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device)
        (bytesOfString (partyAddress .A).name) (BitVec.ofNat 8 (partyAddress .A).device)
        [] [] [] bd bug02Tape.toList =
      .ok ([], [(bytesOfString (partyAddress .B).name, bd.identityKey.publicKey.serialize)],
        [(addressTextBytes (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device),
          encodeRecordStructure [] (some newSdClean))]) := by
    unfold LibsignalBinary.Proofs.Cli.HandshakeInitiate0.handshakeInitEval
    dsimp only [bug02ProtocolOps] at hsig1 hsig2 hkem_eq hdk_eq hcc_cli
    rw [hst_ev.2.2.2.1]; dsimp only
    rw [hsig1, hsig2]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hload]; dsimp only
    rw [hst_ev.2.1]; dsimp only
    rw [hbase_kp, hdh1, hdh2, hdh3, hsame_false, hbd_pk]
    simp only [show (certDh46.toList == List.replicate 32 0#8) = false by decide,
      show (certDh36.toList == List.replicate 32 0#8) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    rw [show (bd.kyberPreKeyPublicRaw.length != 1568) = false by
      rw [hbd_kpk]; simp [bug09KpkPub.toList_length]]
    simp only [Bool.false_eq_true, ↓reduceIte, hkem_eq, hdk_eq]
    rw [hsend_kp, hcc_cli, hspqr_cli, hst_ev.2.2.1]
    rfl
  have hclean_rec_len : (encodeRecordStructure [] (some newSdClean)).length ≤
      FS_SAFE_MAX_FILESIZE := by
    have hsd : (encodeSessionStructure newSdClean).length ≤ 300000 :=
      initBuildSessionState_encode_le ourIk bd ⟨certPk3⟩ ⟨⟨certPk3⟩, ⟨certSk3⟩⟩
        (keyToBytes32 sendRkKey) ⟨bytesToKey32 (ofU8 dk.chainKey), 0#32⟩ sendCk pqState kemCt.toList 1111#32
        (by simp [keyToBytes32]) hpq_len kemCt.toList_length
    unfold encodeRecordStructure encodePrevSessions encodeDelimited FS_SAFE_MAX_FILESIZE
    simp only [List.append_nil, List.length_append, List.length_cons, List.length_nil,
      encodeVarint_length]
    have := (varintLen_bounds (BitVec.ofNat 64 (encodeSessionStructure newSdClean).length)).2
    omega
  exact ⟨newSdBug, newSdClean, hdom_init, hev_init, hclean_ev, hlen_lt, hclean_rec_len⟩

private theorem bug02_exec_ne_of_evals
    {hopsBug hopsClean : CliHrmModelOps}
    (fs0 : Arm64.FsState) (tape : List (BitVec 8))
    (expected : Outcome) (serBug serClean : List (BitVec 8))
    (stBug stClean : StoresState)
    (hpre_valid : cliExecPre (cliRunDom hopsBug) (cliRunEval hopsBug)
      (Cmd.init (partyAddress .B) bundleDir) fs0.entries tape [])
    (hev_bug : cliExecEval (cliRunEval hopsBug) (Cmd.init (partyAddress .B) bundleDir) fs0 tape [] =
      Outcome.exited 0 [] (fsView { fs0 with entries := commitStoresEntries fs0.entries stBug }))
    (hev_clean : cliExecEval (cliRunEval hopsClean) (Cmd.init (partyAddress .B) bundleDir) fs0 tape [] =
      Outcome.exited 0 [] (fsView { fs0 with entries := commitStoresEntries fs0.entries stClean }))
    (hclean_eq : cliExecEval (cliRunEval hopsClean) (Cmd.init (partyAddress .B) bundleDir) fs0 tape [] =
      expected)
    (hview_bug : fsView { fs0 with entries := commitStoresEntries fs0.entries stBug }
      (sessionFile (partyAddress .B)) = some serBug)
    (hview_clean : fsView { fs0 with entries := commitStoresEntries fs0.entries stClean }
      (sessionFile (partyAddress .B)) = some serClean)
    (hlen_lt : serBug.length < serClean.length) :
    cliExecPre (cliRunDom hopsBug) (cliRunEval hopsBug)
      (Cmd.init (partyAddress .B) bundleDir) fs0.entries tape [] ∧
    cliExecEval (cliRunEval hopsBug)
      (Cmd.init (partyAddress .B) bundleDir) fs0 tape [] ≠ expected := by
  refine ⟨hpre_valid, fun heq => ?_⟩
  rw [hev_bug, ← hclean_eq, hev_clean] at heq
  injection heq with _ _ hfs_eq
  have hse' : some serBug = some serClean :=
    hview_bug.symm.trans ((congrFun hfs_eq (sessionFile (partyAddress .B))).trans hview_clean)
  injection hse' with hrec
  exact Nat.ne_of_lt hlen_lt (congrArg List.length hrec)

private theorem bug02_clean_exec_eq_expected :
    let fs0 := initFsState (cliProcessInputs bug02InitInp)
    let cmd := Cmd.init (partyAddress .B) bundleDir
    cliExecEval (cliRunEval (concreteHrmModelOps cliProtocolOps cliStoresSpqrOps 0 0 (fun _ => 0) (fun _ => 0) 0))
      cmd fs0 bug02Tape.toList [] =
      pqxdhExpectedOutcome realPEParams bug02InitInp
        (pqInitModel bug02X realPEParams bug02StA0 bug02Bundle bug02Tape) := by
  have hpair := validAddressPair_partyAddress
  have hdomF : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A) (partyAddress .B) bug02StA0 :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr bug02_stA0_in_domain
  have hflat_b := bundleFilesFlat_publicBundle bug02Bundle
  obtain ⟨hcap_b, hparse_b⟩ := publicBundleOf_withinCap_and_parse bug02Bundle
  have h := (LibsignalBinary.Proofs.Cli.MainBridge8.cliExec_initFiles_for
    cliProtocolFullLawsFor_holds 0 0 (fun _ => 0) (fun _ => 0) 0
    bug02X hpair hdomF rfl hflat_b hcap_b hparse_b bug02Tape).2
  dsimp only [LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInitInputsFRawFor] at h
  have hpi : pqInputsFor realPEParams (partyAddress .A) (partyAddress .B) bug02StA0
      (Cmd.init (addrOfParty (partyAddress .A) (partyAddress .B) bug02StA0.party.other) bundleDir)
      (CryptoVerification.SignalSession.PublicBundle.files bundleDir (publicBundleOf bug02Bundle))
      bug02Tape.toList [] = bug02InitInp :=
    pqInitInputsFor_partyAddress realPEParams bug02StA0 bug02Bundle bug02Tape
  rw [hpi, pqxdhExpectedOutcomeFor_partyAddress, pqInitModelFor_eq] at h
  exact h

private theorem bug02_bug_and_clean_evals
    (fs0 : Arm64.FsState) (tape : List (BitVec 8))
    (bd : PreKeyBundleData)
    (peerIkBs serBug serClean : List (BitVec 8))
    (ht192 : tape.length = 192)
    (hdvr1 : DirValidRead fs0.entries [] []
      LibsignalBinary.Proofs.Cli.MainRunDefs.addressFileBytes)
    (hres : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? fs0.entries [] =
      some (bytesOfString (partyAddress .A).name, BitVec.ofNat 8 (partyAddress .A).device))
    (hb_all : LibsignalBinary.Proofs.Cli.MainRunDefs.BundleAllValidRead fs0.entries
      (bytesOfString bundleDir))
    (hrd : readBundleData? fs0.entries
      (bytesOfString bundleDir) (BitVec.ofNat 8 (partyAddress .B).device) = some bd)
    (hdom_init : bug02InitDom bug02ProtocolOps cliStoresSpqrOps fs0.entries
      (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device)
      (bytesOfString (partyAddress .A).name) (BitVec.ofNat 8 (partyAddress .A).device)
      [] [] [] bd tape)
    (hev_init : bug02InitEval bug02ProtocolOps cliStoresSpqrOps fs0.entries
      (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device)
      (bytesOfString (partyAddress .A).name) (BitVec.ofNat 8 (partyAddress .A).device)
      [] [] [] bd tape =
      .ok ([], [(bytesOfString (partyAddress .B).name, peerIkBs)],
        [(addressTextBytes (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device),
          serBug)]))
    (hclean_ev : LibsignalBinary.Proofs.Cli.HandshakeInitiate0.handshakeInitEval
      realCrypto.F realPqxdhPrims.K cliProtocolOps cliStoresSpqrOps fs0.entries
      (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device)
      (bytesOfString (partyAddress .A).name) (BitVec.ofNat 8 (partyAddress .A).device)
      [] [] [] bd tape =
      .ok ([], [(bytesOfString (partyAddress .B).name, peerIkBs)],
        [(addressTextBytes (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device),
          serClean)]))
    (hcomm1 : CommitStoresValid fs0.entries
      { identityPeers := [(bytesOfString (partyAddress .B).name, peerIkBs)],
        sessions := [(addressTextBytes (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device),
          serBug)] }) :
    let cmd := Cmd.init (partyAddress .B) bundleDir
    let stBug : StoresState :=
      { identityPeers := [(bytesOfString (partyAddress .B).name, peerIkBs)],
        sessions := [(addressTextBytes (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device),
          serBug)] }
    let stClean : StoresState :=
      { identityPeers := [(bytesOfString (partyAddress .B).name, peerIkBs)],
        sessions := [(addressTextBytes (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device),
          serClean)] }
    cliExecPre (cliRunDom bug02Hops) (cliRunEval bug02Hops) cmd fs0.entries tape [] ∧
    cliExecEval (cliRunEval bug02Hops) cmd fs0 tape [] =
      Outcome.exited 0 [] (fsView { fs0 with entries := commitStoresEntries fs0.entries stBug }) ∧
    cliExecEval (cliRunEval (concreteHrmModelOps cliProtocolOps cliStoresSpqrOps 0 0 (fun _ => 0) (fun _ => 0) 0))
      cmd fs0 tape [] =
      Outcome.exited 0 [] (fsView { fs0 with entries := commitStoresEntries fs0.entries stClean }) := by
  intro cmd stBug stClean
  have hpair := validAddressPair_partyAddress
  obtain ⟨hpre, hev⟩ := cliExec_valid_of_run (rd := cliRunDom bug02Hops) (re := cliRunEval bug02Hops)
    cmd (partyAddress .B) fs0 tape []
    (validCliAddress_of_pair hpair .B) rfl (by rw [ht192]; decide) rfl (by simp [cmd])
    (by
      dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
        LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput, cliRunDom, bug02Hops]
      rw [hres, hrd]
      exact ⟨hdvr1, hb_all, fun _ hbd => Option.some.inj hbd ▸ hdom_init⟩)
    (by
      intro st' out hok
      dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
        LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput, cliRunEval, bug02Hops] at hok
      rw [hres, hrd] at hok; dsimp only at hok
      rw [hev_init] at hok
      injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
      exact hcomm1)
  refine ⟨hpre, ?_, ?_⟩
  · rw [hev]
    dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
      LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput, cliRunEval, bug02Hops]
    rw [hres, hrd]; dsimp only
    rw [hev_init]
  · unfold cliExecEval
    rw [show LibsignalBinary.Proofs.Cli.ExtDepsTypes.parseCliAddress
          CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse
          (LibsignalBinary.Proofs.Cli.MainBridge8.cmdAddrBytes cmd) =
        some (bytesOfString (partyAddress .B).name, BitVec.ofNat 8 (partyAddress .B).device) from
          LibsignalBinary.Proofs.Cli.MainBridge2.parseCliAddress_validCliAddress
            (validCliAddress_of_pair hpair .B)]
    have hcond : tape.length ≤ LibsignalBinary.Proofs.Cli.IoDefs.FILE_CAP ∧
        LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap cmd [] = true :=
      ⟨by rw [ht192]; decide, rfl⟩
    have hns : ¬ (LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend cmd = true ∧
        CryptoVerification.SignalSession.maxPlaintextBytes < ([] : List (BitVec 8)).length) := by
      simp [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend]
    simp only [hcond, hns, and_self, ↓reduceIte]
    dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
      LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput, cliRunEval, concreteHrmModelOps]
    rw [hres, hrd]; dsimp only
    rw [hclean_ev]

/-- Main witness theorem for `Bug02`: `cliExecPre` holds for `bug02Hops` on `bug02InitInp`,
and the resulting `cliExecEval` outcome strictly differs from `pqxdhExpectedOutcome` of
`pqInitModel bug02X realPEParams bug02StA0 bug02Bundle bug02Tape` at `sessions/<bob>`. -/
theorem bug02_init_exec_and_ne :
    let fs0 := initFsState (cliProcessInputs bug02InitInp)
    let cmd := Cmd.init (partyAddress .B) bundleDir
    cliExecPre (cliRunDom bug02Hops) (cliRunEval bug02Hops) cmd fs0.entries bug02Tape.toList [] ∧
    cliExecEval (cliRunEval bug02Hops) cmd fs0 bug02Tape.toList [] ≠
      pqxdhExpectedOutcome realPEParams bug02InitInp
        (pqInitModel bug02X realPEParams bug02StA0 bug02Bundle bug02Tape) := by
  intro fs0 cmd
  have hpair := validAddressPair_partyAddress
  have hdomF : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A) (partyAddress .B) bug02StA0 :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr bug02_stA0_in_domain
  have hflat_b := bundleFilesFlat_publicBundle bug02Bundle
  obtain ⟨hcap_b, hparse_b⟩ := publicBundleOf_withinCap_and_parse bug02Bundle
  have hfs0 :
      initFsState (cliProcessInputs (pqInputsFor realPEParams (partyAddress .A) (partyAddress .B)
        bug02StA0 cmd
        (CryptoVerification.SignalSession.PublicBundle.files bundleDir (publicBundleOf bug02Bundle))
        bug02Tape.toList [])) = fs0 :=
    congrArg (fun x => initFsState (cliProcessInputs x))
      (pqInitInputsFor_partyAddress realPEParams bug02StA0 bug02Bundle bug02Tape)
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bug02StA0)
    (cmd := cmd) (coins := bug02Tape.toList) (stdin := []) hpair (by simp [cmd]) hflat_b
  have hst_ev := storesEval_pqInputsFor hpair hdomF (cmd := cmd) (coins := bug02Tape.toList)
    (stdin := []) (by simp [cmd]) hflat_b
  have hb_all := bundleAllValidRead_pqInitFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bug02StA0)
    (peer := partyAddress .B) (coins := bug02Tape.toList) (stdin := []) hpair hflat_b
  have hrd := readBundleData?_eq_some_of_parse_publicBundleFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bug02StA0)
    (peer := partyAddress .B) (coins := bug02Tape.toList) (stdin := []) hpair hflat_b
    hcap_b hparse_b (BitVec.ofNat 8 (partyAddress .B).device)
  dsimp only at hdvr hst_ev hb_all hrd
  rw [hfs0] at hdvr hst_ev hb_all hrd
  dsimp only [addrOfParty, bug02StA0, Party.other] at hst_ev
  obtain ⟨newSdBug, newSdClean, hdom_init, hev_init, hclean_ev, hlen_lt, hclean_rec_len⟩ :=
    bug02_init_crypto_witness
  have hbd_ik : (bundleDataOfFields bug02Bundle (BitVec.ofNat 8 (partyAddress .B).device)).identityKey =
      ⟨⟨certPk6⟩⟩ := rfl
  rw [hbd_ik] at hev_init hclean_ev
  dsimp only at hev_init hclean_ev
  have hbug_rec_len : (encodeRecordStructure [] (some newSdBug)).length ≤
      FS_SAFE_MAX_FILESIZE := Nat.le_trans (Nat.le_of_lt hlen_lt) hclean_rec_len
  have hcomm := bug02_commit_and_session_fsView (encodeRecordStructure [] (some newSdBug)) hbug_rec_len
  have hclean_comm := bug02_commit_and_session_fsView (encodeRecordStructure [] (some newSdClean)) hclean_rec_len
  dsimp only at hcomm hclean_comm
  obtain ⟨hpre, hev_bug, hev_clean⟩ := bug02_bug_and_clean_evals fs0 bug02Tape.toList
    (bundleDataOfFields bug02Bundle (BitVec.ofNat 8 (partyAddress .B).device))
    ({ bytes := certPk6 } : PublicKey).serialize
    (encodeRecordStructure [] (some newSdBug)) (encodeRecordStructure [] (some newSdClean))
    bug02Tape.toList_length (hdvr.1 [] nofun) hst_ev.1 hb_all hrd
    hdom_init hev_init hclean_ev hcomm.1
  exact bug02_exec_ne_of_evals fs0 bug02Tape.toList
    (pqxdhExpectedOutcome realPEParams bug02InitInp
      (pqInitModel bug02X realPEParams bug02StA0 bug02Bundle bug02Tape))
    (encodeRecordStructure [] (some newSdBug)) (encodeRecordStructure [] (some newSdClean))
    _ _ hpre hev_bug hev_clean bug02_clean_exec_eq_expected hcomm.2 hclean_comm.2 hlen_lt

end BugInjection.Proofs.Computational.Tier1b.Bug02Witness
