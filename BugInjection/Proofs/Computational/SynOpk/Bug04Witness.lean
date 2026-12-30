/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Proofs.Computational.SynOpk.PromotedFixture
public import BugInjection.Proofs.Computational.SynOpk.Ops
public import BugInjection.Proofs.Computational.SynOpk.MdpCommon
public import BugInjection.Proofs.Computational.SynOpk.RecvRefute
public import LibsignalBinary.Proofs.Cli.LinkPureLaws -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Correctness.Crypto
import Computational.Proofs.LibsignalCli.ConcreteX25519Pow8
import Computational.Proofs.E2E.Pqxdh.FirstMessageRoundtrip
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip
import LibsignalBinary.Proofs.Protocol.BundlePure
import LibsignalBinary.Proofs.Cli.MainBridge3
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberDefs

/-!
# Image-Free Computational Witness for `Synthetic/Bug04` (`synthetic-keep-opk`)

Constructs a concrete valid responder `PqParty` (`bug04StB`, `party = .B`, `session = none`,
`oneTime = [(1#32, some bug04OpkPriv)]`, `kyberLastResort = [(1#32, bug04Klr, [])]`) where
`bug04Klr.sec = 0x00^3168` satisfies `Kyber1024DecapsTerminates` in 3 SHAKE-128 blocks
(certified by `rfl_kernel` with zero `Symbolic` imports), and a typed `PreKeyMessageFields`
(`bug04PreMsg`, `opkId = some 1#32`, `pqRatchet = spqrGtMsg` on `.b2a`):
- Clean `pqRecvPrekeyModel`: runs `removeOpk`, writing `[]` to `one-time-pre-keys/1`.
- Mutant `Synthetic/Bug04`: skips `pre_key_store.remove_pre_key`, leaving
  `oneTimeRecordBytes realPEParams.C 1#32 bug04OpkPriv ≠ []` at `one-time-pre-keys/1`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.SynOpk.Bug04Witness

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64 (FS_SAFE_MAX_FILESIZE FsEntry FsPath FsTree)
open Arm64.Process (bytesOfString initFsState)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.MLKEM (
  Kyber1024DecapsTerminates Shake128MatrixTerminates Shake128SeedTerminates
  parseRej12Candidates shake128FirstBlocks
)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.LibsignalSession (
  ChainKey GhostState IdentityKey KeyPair MessageKeyGenerator MessageKeys PublicKey RatchetState
  SessionState SignalMessage TripleRatchet aesCbcEncrypt currentVersion initializeRecipientSession
  rootCreateChain
)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoGames.LibsignalSM.Proofs.Correctness (
  aesCbcDecrypt_aesCbcEncrypt verifyMacWithAddresses_new
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalTripleRatchetRepr (serviceIdParse uuidTryParse)
open CryptoVerification.E2E (
  PreKeyMessageFields ResponderPreKeySecrets acceptInput djbKey encodeRecordUnderExtras keyPairOf
  kyberKey modelPrims ofU8 pqxdhSessionParams pqxdhSpqrSession recvPrekeyState
  responderRecordExtras rootCreateChain_honest u8Vec vecU8 wirePrekey
)
open CryptoVerification.SignalSession (
  Cmd Inputs PqKyberKey PqParty PqSignedKey PqxdhPartyInSpecDomain cliProcessInputs encodeDir
  fileCapBytes filesOf fsView markKyberUsed oneTimePreKeyFile oneTimeRecordBytes partyAddress
  pqRecvInputs pqRecvPrekeyModel pqxdhExpectedOutcome realCrypto realPEParams realPqxdhPrims
  removeOpk stdinCapBytes
)
open Computational.Proofs.LibsignalCli.ConcreteX25519Pow8 (realX25519_canon_base)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip (aes256Dec_aes256Enc)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor ReachablePqxdhSessionFor addrOfParty pqInputsFor pqRecvInputsFor
  pqRecvInputsFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff pqxdhSessionParamsFor
  reachablePqxdhSessionFor_partyAddress_iff serializeAddresses
  serializedAddressesFor_eq_serializeAddresses validAddressPair_partyAddress
  validCliAddress_partyAddress
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool kemKeyPairOpt)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (curveKeyPairDecode)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  DirValidRead SpkFileBounded baseKeysSuffixBytes dirGetOpt dirUpsert evalGetIdentityKeyPair
  evalGetKyberPreKey evalGetLocalRegId evalGetPreKey evalGetSignedPreKey evalLoadSession
  evalMarkKyberUsed evalPeerIdentity idKeyPairFileBytes identitiesDirBytes lastResortKyberDirBytes
  oneTimeKyberDirBytes oneTimePreKeysDirBytes regIdFileBytes sessionsDirBytes signedPreKeysDirBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (addressTextBytes decimalBytes)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  SessionTargetReady handshakeProcessPrekeyEval
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (evalTryDecryptWithState)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps cliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.MainBridge1 (
  filesOf_eq_of_flat flatTwoTierFiles_append isFileQueryPathB_iff revLookup revLookup_append
)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  flatTwoTierFiles_pqInputsFor serviceIdParse_validCliName validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  dirValidRead_pqInputsFor reachPqFor_encodeRecord_le_1209331_of_eq
  sessionDataBounded_of_parts sessionDataParts_reachPqFor spkFileBounded_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  commit_prekey_recv_fsView_for evalLoadSession_pqInputsFor evalMarkKyberUsed_pqInputsFor
  ext_dirValidRead_nil ext_spkFileBounded_nil mut_exec_bind mut_exec_liftE mut_exec_onRatchet
  pksmParse_bounds pksmParse_canonical_bytes storesEval_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval cliExecPre cliExec_valid_of_run cmdEffInput cmdIsSend cmdToCallVal
  cmdWithinStdinCap evalTryDecrypt_eq_tryDecryptFromRecord_for processPrekey_typed_eq_for
  sessionTargetReady_of_bobInit_for signalMessage_new_len_le
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (
  arrayGetDFast_eq keccakAbsorbFast keccakAbsorbFast_eq keccakSqueezeBlocksFast
  keccakSqueezeBlocksFast_eq
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs (parseRej12CandidatesFast)
open BugInjection.Proofs.Computational.SynOpk.RecvRefute (dummyUnreachedPrims)
open BugInjection.Proofs.Computational.SynOpk.SpqrRecvGt (
  spqrGtMsg spqrV1Session_recvPanics_gt_init spqrV1Session_recv_gt_init
)
open BugInjection.Proofs.Computational.SynOpk.PromotedFixture (
  idAKey idBKey klrPub klrSec meA meB realCrypto_x25519_ne_zero spkPriv
)
open BugInjection.Proofs.Computational.SynOpk.Ops (
  aesCbcEncrypt_len_1 evalTryDecryptWithState_synOpk handshakeProcessPrekeyEval_synOpk
  mkSynOpkHops preKeyMessageFields_bytes_length_le sessionTargetReady_to_synOpk
  signalMessage_new_serialized_len_le signalMessage_tryFrom_new_short
  spqrRecvGtDom synOpkProtocolOps synOpkProtocolOps_bobEval
  synOpkProtocolOps_promoteMatch synOpkProtocolOps_promoteMatchingBounded
)

/-! ## 1. 3-Block `Kyber1024DecapsTerminates` Certificate for `0x00^3168` -/

private def check3BlocksTerm (seed34 : List (BitVec 8)) : Bool :=
  let s0 := keccakAbsorbFast 21 0x1f#8 seed34
  let bs := keccakSqueezeBlocksFast 21 3 s0
  decide (256 ≤ (parseRej12CandidatesFast bs).length)

private def zeroRho32 : List (BitVec 8) := List.replicate 32 0#8

private theorem bug04_mat4_3blk_ok :
    (List.range 4).all (fun i =>
      (List.range 4).all (fun j =>
        check3BlocksTerm (zeroRho32 ++ [BitVec.ofNat 8 i, BitVec.ofNat 8 j]))) = true := by
  rfl_kernel

private theorem parseRej12CandidatesFast_eq (bs : List (BitVec 8)) :
    parseRej12CandidatesFast bs = parseRej12Candidates bs := by
  unfold parseRej12Candidates
  have hsz : bs.toArray.size = bs.length := rfl
  have hg (i : Nat) : bs.toArray.getD i 0#8 = bs.getD i 0#8 :=
    (arrayGetDFast_eq bs.toArray i 0#8).symm
  simp only [hsz, hg]
  suffices ∀ n (xs : List (BitVec 8)), xs.length = n →
      parseRej12CandidatesFast xs =
        ((List.range (xs.length / 3)).map fun t =>
          let b0 := (xs.getD (3 * t) 0#8).toNat
          let b1 := (xs.getD (3 * t + 1) 0#8).toNat
          let b2 := (xs.getD (3 * t + 2) 0#8).toNat
          let d1 := b0 + 256 * (b1 % 16)
          let d2 := (b1 / 16) + 16 * b2
          (if d1 < CryptoGames.MLKEM.mlkemQ then [d1] else []) ++
            (if d2 < CryptoGames.MLKEM.mlkemQ then [d2] else [])).flatten from
    this bs.length bs rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs hlen
    rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, rest⟩⟩⟩
    · simp [parseRej12CandidatesFast]
    · simp [parseRej12CandidatesFast]
    · simp [parseRej12CandidatesFast]
    · have hdiv : (b0 :: b1 :: b2 :: rest).length / 3 = rest.length / 3 + 1 := by simp; omega
      simp only [parseRej12CandidatesFast, hdiv, List.range_succ_eq_map, List.map_cons,
        List.flatten_cons, List.map_map, List.append_assoc]
      congr 2
      rw [ih rest.length (by simp at hlen; omega) rest rfl]
      congr 1

private theorem check3BlocksTerm_sound {seed34 : List (BitVec 8)}
    (h : check3BlocksTerm seed34 = true) :
    Shake128SeedTerminates seed34 := by
  unfold check3BlocksTerm at h
  rw [decide_eq_true_eq, parseRej12CandidatesFast_eq] at h
  have hsq : keccakSqueezeBlocksFast 21 3 (keccakAbsorbFast 21 0x1f#8 seed34) =
      shake128FirstBlocks seed34 3 := by
    unfold shake128FirstBlocks
    rw [← keccakAbsorbFast_eq, ← keccakSqueezeBlocksFast_eq 21 3]
  rw [hsq] at h
  exact ⟨0, h⟩

/-- Certifies `Kyber1024DecapsTerminates klrSec.toList` (`0x00^3168`, 4×4 matrix in 3 blocks). -/
theorem bug04KlrSec_terminates : Kyber1024DecapsTerminates klrSec.toList := by
  have hvec_rep : ∀ n (a : BitVec 8), (List.Vector.replicate n a).toList = List.replicate n a :=
    fun _ _ => rfl
  have hrho : (klrSec.toList.drop 3072).take 32 = zeroRho32 := by
    dsimp only [klrSec, zeroRho32]
    rw [hvec_rep, List.drop_replicate, List.take_replicate]
    rfl
  unfold Kyber1024DecapsTerminates Shake128MatrixTerminates
  rw [hrho]
  intro i j hi hj
  have hrow := List.all_eq_true.mp bug04_mat4_3blk_ok i (List.mem_range.mpr hi)
  have hent := List.all_eq_true.mp hrow j (List.mem_range.mpr hj)
  have htake : zeroRho32.take 32 = zeroRho32 := by decide
  rw [htake]
  exact check3BlocksTerm_sound hent

/-! ## 2. Narrow Mutated `decrypt_prekey` Domain & Evaluator for `Synthetic/Bug04` -/

/-- Narrow precondition for `Synthetic/Bug04`'s mutated `decrypt_prekey` +
`message_decrypt_prekey::{closure#0}`: fresh Bob PQXDH pre-key receive (`session = none`,
`peerId = none`, `opkId = some opkId`, `Kyber1024DecapsTerminates kpkSec`) that succeeds cleanly
without calling `pre_key_store.remove_pre_key`. -/
@[expose] def bug04DecPrekeyDom
    (tree : FsTree) (pm : PreKeySignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) : Prop :=
  rName.length ≤ 8180 ∧
  lName.length ≤ 8180 ∧
  (serviceIdParse uuidTryParse rName).isSome = true ∧
  (serviceIdParse uuidTryParse lName).isSome = true ∧
  8 ≤ pm.message.serialized.length ∧
  pm.message.serialized.length < 2 ^ 58 ∧
  pm.serialized.length < 2 ^ 58 ∧
  pm.serialized.length ≤ MAX_MALLOC_REQ ∧
  pm.message.pqRatchet.length ≤ 2097152 ∧
  pm.message.ciphertext.length ≤ MAX_MALLOC_REQ ∧
  pm.message.ciphertext.length ≤ pm.serialized.length + 4096 ∧
  pm.messageVersion = 4#8 ∧
  DirValidRead tree sessionsDirBytes chSess (addressTextBytes rName rDev) ∧
  DirValidRead tree identitiesDirBytes chIdPeers rName ∧
  DirValidRead tree [] chIdOwn idKeyPairFileBytes ∧
  DirValidRead tree [] chIdOwn regIdFileBytes ∧
  DirValidRead tree signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat) ∧
  SpkFileBounded tree.entries signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat) ∧
  chIdPeers.length ≤ 64 ∧
  chKpkOt.length ≤ 64 ∧
  chKpkLr.length ≤ 64 ∧
  chOpk.length ≤ 64 ∧
  chSess.length ≤ 64 ∧
  evalLoadSession cliStoresSpqrOps.sessDec tree.entries chSess rName rDev = some none ∧
  evalPeerIdentity tree.entries chIdPeers rName = some none ∧
  synOpkProtocolOps.promoteMatchingBounded [] none ∧
  synOpkProtocolOps.promoteMatch [] none pm.messageVersion.toNat pm.baseKey.serialize =
    some (false, [], none) ∧
  (∃ spkRec ourSpkKp kp kpkRec kpkPub kpkSec opkId opkRec ourOpkKp ourIk ourIdSk bobSd0
      localRegId pt sd'' chKpkOt' chKpkLr' serBs,
    evalGetSignedPreKey tree.entries chSpk pm.signedPreKeyId = some spkRec ∧
    curveKeyPairDecode spkRec.publicKey spkRec.privateKey = .ok ourSpkKp ∧
    pm.kyberPayload = some kp ∧
    kp.ciphertext.length < 2 ^ 58 ∧
    kp.ciphertext.length ≤ MAX_MALLOC_REQ ∧
    DirValidRead tree oneTimeKyberDirBytes chKpkOt (decimalBytes kp.preKeyId.toNat) ∧
    SpkFileBounded tree.entries oneTimeKyberDirBytes chKpkOt (decimalBytes kp.preKeyId.toNat) ∧
    DirValidRead tree lastResortKyberDirBytes chKpkLr (decimalBytes kp.preKeyId.toNat) ∧
    SpkFileBounded tree.entries lastResortKyberDirBytes chKpkLr (decimalBytes kp.preKeyId.toNat) ∧
    DirValidRead tree lastResortKyberDirBytes chKpkLr
      (decimalBytes kp.preKeyId.toNat ++ baseKeysSuffixBytes) ∧
    evalGetKyberPreKey tree.entries chKpkOt chKpkLr kp.preKeyId = some kpkRec ∧
    kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec) ∧
    Kyber1024DecapsTerminates kpkSec ∧
    pm.preKeyId = some opkId ∧
    DirValidRead tree oneTimePreKeysDirBytes chOpk (decimalBytes opkId.toNat) ∧
    evalGetPreKey tree.entries chOpk opkId = some opkRec ∧
    (curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey).toOption = some ourOpkKp ∧
    evalGetIdentityKeyPair tree.entries chIdOwn = some (ourIk, ourIdSk) ∧
    synOpkProtocolOps.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec
      kp.ciphertext (some ourOpkKp) (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp =
      .ok bobSd0 ∧
    evalGetLocalRegId tree.entries chIdOwn = some localRegId ∧
    let bobSd := { bobSd0 with remoteRegistrationId := pm.registrationId
                               localRegistrationId := localRegId }
    (if bobSd.sessionVersion == 0#32 then 2#32 else bobSd.sessionVersion) =
      pm.message.messageVersion.zeroExtend 32 ∧
    SessionTargetReady realCrypto.F realPqxdhPrims.K synOpkProtocolOps bobSd pm
      rName rDev lName lDev tape ∧
    BugInjection.Proofs.Computational.SynOpk.MdpCommon.FreshBobCloneShape bobSd ∧
    evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synOpkProtocolOps
      bobSd pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape =
      .ok (pt, sd'') ∧
    evalMarkKyberUsed tree.entries chKpkOt chKpkLr kp.preKeyId pm.signedPreKeyId pm.baseKey =
      (true, chKpkOt', chKpkLr') ∧
    cliStoresSpqrOps.sessSerBounded [] (some sd'') ∧
    cliStoresSpqrOps.sessEnc [] (some sd'') = some serBs)

/-- Pure evaluator matching `Synthetic/Bug04`: runs Bob PQXDH init, decrypts, saves identity,
marks Kyber pre-key used, **skips `remove_pre_key`** (`chOpk` unchanged), and stores session. -/
@[expose] noncomputable def bug04DecPrekeyEval
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) :
    HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges × DirChanges × DirChanges × DirChanges) :=
  match handshakeProcessPrekeyEval synOpkProtocolOps entries pm rName lName
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk none with
  | none => .err
  | some (prevFinal, sd, kyberUsedOpt, _opkUsedOpt) =>
    match evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synOpkProtocolOps
        sd pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape with
    | .panic => .panic
    | .err => .err
    | .ok (pt, sd'') =>
      let chPeers' := dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize
      let kpkStep : Option (DirChanges × DirChanges) :=
        match kyberUsedOpt with
        | none => some (chKpkOt, chKpkLr)
        | some (kpkId, spkId) =>
          let (ok, ot', lr') :=
            evalMarkKyberUsed entries chKpkOt chKpkLr kpkId spkId pm.baseKey
          if ok then some (ot', lr') else none
      match kpkStep with
      | none => .err
      | some (chKpkOt', chKpkLr') =>
        match cliStoresSpqrOps.sessEnc prevFinal (some sd'') with
        | none => .err
        | some serBs =>
          let chSess' := dirUpsert chSess (addressTextBytes rName rDev) serBs
          .ok (pt, chIdOwn, chPeers', chKpkOt', chKpkLr', chOpk, chSess')

/-- Whole-CLI HRM model operations for `Synthetic/Bug04`. -/
@[expose] noncomputable def bug04Hops : CliHrmModelOps :=
  mkSynOpkHops bug04DecPrekeyDom bug04DecPrekeyEval

/-! ## 3. Concrete Responder `PqParty` (`bug04StB`) & Pre-Key Witness Message -/

@[expose] def bug04OpkPriv : List.Vector (BitVec 8) 32 :=
  clampScalar (List.Vector.replicate 32 4#8)

@[expose] def bug04BasePriv : List.Vector (BitVec 8) 32 :=
  clampScalar (List.Vector.replicate 32 5#8)

@[expose] def bug04EphPriv : List.Vector (BitVec 8) 32 :=
  clampScalar (List.Vector.replicate 32 6#8)

@[expose] noncomputable def bug04BasePub : PublicKey :=
  (keyPairOf realPEParams.C bug04BasePriv).publicKey

@[expose] noncomputable def bug04EphPub : PublicKey :=
  (keyPairOf realPEParams.C bug04EphPriv).publicKey

@[expose] def bug04SpkRec : PqSignedKey :=
  { priv := spkPriv, sig := List.Vector.replicate 64 0#8, timestamp := 0#64 }

@[expose] def bug04KlrRec : PqKyberKey :=
  { pub := klrPub, sec := klrSec, sig := List.Vector.replicate 64 0#8, timestamp := 0#64 }

@[expose] def bug04KSec : ResponderPreKeySecrets :=
  { spkId := 1#32
    spkPriv := spkPriv
    kpkId := 1#32
    kpkPub := klrPub
    kpkSec := klrSec
    opk := some (1#32, bug04OpkPriv) }

/-- Responder `PqParty` (`party = .B`, `session = none`, `oneTime = [(1#32, some bug04OpkPriv)]`,
`kyberLastResort = [(1#32, bug04KlrRec, [])]`). -/
@[expose] def bug04StB : PqParty :=
  { party := .B
    me := meB
    peerId := none
    session := none
    signed := [(1#32, bug04SpkRec)]
    oneTime := [(1#32, some bug04OpkPriv)]
    kyberOneTime := []
    kyberLastResort := [(1#32, bug04KlrRec, [])] }

attribute [local irreducible] CryptoGames.MLKEM.kyber1024KeyPair
  CryptoGames.MLKEM.kyber1024KemKeyGen
  CryptoGames.MLKEM.kyber1024EncapsVec CryptoGames.MLKEM.kyber1024DecapsVec
  CryptoGames.MLKEM.mlkem768Incremental
  CryptoGames.RFC7748.x25519Ref CryptoGames.RFC7748.x25519PubFromSecretRef
  CryptoGames.XEdDSA.realXeddsaSign CryptoGames.SHA512.sha512CompressState
  CryptoVerification.LibsignalSpqrV1.sha256Compress
  CryptoGames.AES256.aes256Enc CryptoGames.AES256.aes256Dec
  CryptoGames.MLKEM.toByteVec CryptoVerification.E2E.fitVec

private theorem proto3Bytes_len_le (tag : Nat) (ht : 8 * tag + 2 < 128) (bs : List (BitVec 8))
    (_h64 : bs.length < 2 ^ 64) :
    (CryptoVerification.RecordCodecs.encodeProto3BytesField tag bs).length ≤ bs.length + 11 := by
  unfold CryptoVerification.RecordCodecs.encodeProto3BytesField
  by_cases h0 : bs = []
  · simp [h0]
  · simp only [h0, ↓reduceIte, CryptoVerification.LibsignalProtoCodec.encodeBytesField,
      List.length_append]
    have hk : (CryptoVerification.LibsignalProtoCodec.encodeKey tag .lengthDelimited).length = 1 := by
      unfold CryptoVerification.LibsignalProtoCodec.encodeKey
      dsimp only [CryptoVerification.LibsignalProtoCodec.WireType.toNat]
      rw [← LibsignalBinary.Proofs.Cli.MainBridge5.prostVarint_eq_encodeVarint (by omega)]
      exact LibsignalBinary.Proofs.Cli.MainBridge5.prostVarint_len_one (by omega)
    have hv := LibsignalBinary.Proofs.Cli.MainBridge5.varintAux_len_le 10
      (BitVec.ofNat 64 bs.length)
    unfold CryptoVerification.LibsignalProtoCodec.encodeVarint
    omega

/-- `bug04StB` lies in `PqxdhPartyInSpecDomain realPEParams`. -/
theorem bug04StB_in_domain : PqxdhPartyInSpecDomain realPEParams bug04StB := by
  refine ⟨nofun, ?_, by decide, by decide, by decide, by decide⟩
  intro f hf
  simp only [encodeDir, bug04StB, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  have hcap : fileCapBytes = 2097152 := rfl
  rcases hf with (((rfl | rfl | rfl) | rfl) | rfl) | (rfl | rfl)
  · dsimp only
    have htb : CryptoVerification.SignalSession.textBytes (partyAddress .B).text =
        bytesOfString (partyAddress .B).text :=
      LibsignalBinary.Proofs.Cli.AddressParamDefs.textBytes_validCliAddress
        (validCliAddress_partyAddress .B)
    have hlen : (bytesOfString (partyAddress .B).text).length ≤ 8184 := by
      rw [bytesOfString, List.length_map, String.length_toList]
      have := (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_text_length
        (validCliAddress_partyAddress .B)).2
      omega
    rw [hcap, htb]; exact ⟨by omega, fun _ => by omega⟩
  · dsimp only; rw [hcap]
    have h1 := proto3Bytes_len_le 1 (by decide)
      (djbKey (keyPairOf realPEParams.C meB.idPriv).publicKey.bytes)
      (by simp [djbKey, List.Vector.toList_length])
    have h2 := proto3Bytes_len_le 2 (by decide) meB.idPriv.toList
      (by simp [List.Vector.toList_length])
    have hl1 : (djbKey (keyPairOf realPEParams.C meB.idPriv).publicKey.bytes).length = 33 := by
      simp [djbKey, List.Vector.toList_length]
    have hl2 : meB.idPriv.toList.length = 32 := List.Vector.toList_length _
    dsimp only [CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode]
    rw [List.length_append]
    exact ⟨by omega, fun _ => by omega⟩
  · dsimp only; rw [hcap]; exact ⟨by decide, fun _ => by decide⟩
  · dsimp only; rw [hcap]
    unfold CryptoVerification.SignalSession.signedRecordBytes
      CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure.encode
    dsimp only [bug04SpkRec]
    have h2 := proto3Bytes_len_le 2 (by decide)
      (djbKey (keyPairOf realPEParams.C spkPriv).publicKey.bytes)
      (by simp [djbKey, List.Vector.toList_length])
    have h3 := proto3Bytes_len_le 3 (by decide) spkPriv.toList
      (by simp)
    have h4 := proto3Bytes_len_le 4 (by decide) (List.Vector.replicate 64 0#8).toList
      (by simp)
    have hl2 : (djbKey (keyPairOf realPEParams.C spkPriv).publicKey.bytes).length = 33 := by
      simp [djbKey]
    have hl3 : spkPriv.toList.length = 32 := List.Vector.toList_length _
    have hl4 : (List.Vector.replicate 64 (0#8 : BitVec 8)).toList.length = 64 :=
      List.Vector.toList_length _
    have h1 : (CryptoVerification.RecordCodecs.encodeProto3Uint32Field 1 1#32).length ≤ 16 := by decide
    have h5 : (CryptoVerification.RecordCodecs.encodeProto3Fixed64Field 5 0#64).length ≤ 16 := by decide
    repeat rw [List.length_append]
    exact ⟨by omega, fun _ => by omega⟩
  · dsimp only; rw [hcap]
    unfold oneTimeRecordBytes CryptoVerification.RecordCodecs.PreKeyRecordStructure.encode
    have h1 : (CryptoVerification.RecordCodecs.encodeProto3Uint32Field 1 1#32).length ≤ 16 := by decide
    have h2 := proto3Bytes_len_le 2 (by decide)
      (djbKey (keyPairOf realPEParams.C bug04OpkPriv).publicKey.bytes)
      (by simp [djbKey, List.Vector.toList_length])
    have h3 := proto3Bytes_len_le 3 (by decide) bug04OpkPriv.toList
      (by simp [List.Vector.toList_length])
    have hl2 : (djbKey (keyPairOf realPEParams.C bug04OpkPriv).publicKey.bytes).length = 33 := by
      simp [djbKey, List.Vector.toList_length]
    have hl3 : bug04OpkPriv.toList.length = 32 := List.Vector.toList_length _
    dsimp only
    repeat rw [List.length_append]
    exact ⟨by omega, fun _ => by omega⟩
  · dsimp only; rw [hcap]
    unfold CryptoVerification.SignalSession.kyberRecordBytes
      CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure.encode
    dsimp only [bug04KlrRec]
    have h1 : (CryptoVerification.RecordCodecs.encodeProto3Uint32Field 1 1#32).length ≤ 16 := by decide
    have h2 := proto3Bytes_len_le 2 (by decide) (kyberKey klrPub)
      (by simp [kyberKey, List.Vector.toList_length])
    have h3 := proto3Bytes_len_le 3 (by decide) (0x08#8 :: klrSec.toList)
      (by simp)
    have h4 := proto3Bytes_len_le 4 (by decide) (List.Vector.replicate 64 0#8).toList
      (by simp)
    have h5 : (CryptoVerification.RecordCodecs.encodeProto3Fixed64Field 5 0#64).length ≤ 16 := by decide
    have hl2 : (kyberKey klrPub).length = 1569 := by simp [kyberKey]
    have hl3 : (0x08#8 :: klrSec.toList).length = 3169 := by simp [List.Vector.toList_length]
    have hl4 : (List.Vector.replicate 64 (0#8 : BitVec 8)).toList.length = 64 :=
      List.Vector.toList_length _
    repeat rw [List.length_append]
    exact ⟨by omega, fun _ => by omega⟩
  · dsimp only; rw [hcap]; exact ⟨by decide, fun _ => by decide⟩

/-- Header-only `PreKeyMessageFields` template (same PQXDH header as `bug04PreMsg`, `inner = []`). -/
@[expose] noncomputable def bug04PreMsgHdr : PreKeyMessageFields :=
  { regId := 1#32
    opkId := some 1#32
    spkId := 1#32
    kpkId := 1#32
    kyberCt := List.Vector.replicate 1568 0#8
    baseKey := bug04BasePub.bytes
    idPub := idAKey.publicKey.bytes
    inner := [] }

private theorem acceptKeys_some_of_checks (P : SignalPqxdh.Primitives)
    (inp : SignalPqxdh.AcceptKeysInput) (opkId : UInt32) (opkSk ss : SignalPqxdh.Bytes)
    (h1 : inp.trustedPeer = true) (h2 : inp.replayOk = true)
    (h3 : (inp.hdr.ikAPk.length == 32) = true) (h4 : (inp.hdr.ekAPk.length == 32) = true)
    (h5 : P.isCanonical inp.hdr.ekAPk = true)
    (h6 : (P.x25519 inp.spkBSk inp.hdr.ikAPk != List.replicate 32 0) = true)
    (h7 : (P.x25519 inp.ikBSk inp.hdr.ekAPk != List.replicate 32 0) = true)
    (h8 : (P.x25519 inp.spkBSk inp.hdr.ekAPk != List.replicate 32 0) = true)
    (h9 : inp.hdr.opkId? = some opkId) (h10 : inp.opkBSk? = some opkSk)
    (h11 : (P.x25519 opkSk inp.hdr.ekAPk != List.replicate 32 0) = true)
    (h12 : (inp.hdr.kemCt.length == SignalPqxdh.kyberCtLen) = true)
    (h13 : P.kemDecaps inp.pqspkBSk inp.hdr.kemCt = some ss) :
    ∃ dk, SignalPqxdh.Model.acceptKeys P inp = some dk := by
  unfold SignalPqxdh.Model.acceptKeys
  simp only [bind, Option.bind, guard, Pure.pure, SignalPqxdh.dhOptNonZero,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, ↓reduceIte]
  exact ⟨_, rfl⟩

private theorem bug04_acceptKeys_some :
    ∃ dk, SignalPqxdh.Model.acceptKeys (modelPrims dummyUnreachedPrims realPEParams)
      (acceptInput realPEParams meB bug04KSec bug04PreMsgHdr) = some dk := by
  set P := modelPrims dummyUnreachedPrims realPEParams
  set inp := acceptInput realPEParams meB bug04KSec bug04PreMsgHdr
  have hik : inp.hdr.ikAPk = vecU8 (realPEParams.C.pubKey (clampScalar meA.idPriv)) := rfl
  have hek : inp.hdr.ekAPk = vecU8 (realPEParams.C.pubKey (clampScalar bug04BasePriv)) := rfl
  have hCanon : P.isCanonical inp.hdr.ekAPk = true := by
    have h1 := realX25519_canon_base dummyUnreachedPrims (vecU8 bug04BasePriv)
      (CryptoVerification.E2E.vecU8_length _)
    have h2 : P.x25519Base (vecU8 bug04BasePriv) = inp.hdr.ekAPk := by
      rw [hek]
      dsimp only [P, modelPrims, CryptoVerification.E2E.blockLevelPrims]
      rw [CryptoVerification.E2E.u8Vec_vecU8]
    rw [← h2]; exact h1
  have hnz : ∀ (a : List UInt8) (b : List.Vector (BitVec 8) 32),
      (P.x25519 a (vecU8 (realPEParams.C.pubKey (clampScalar b))) !=
        List.replicate 32 0) = true := by
    intro a b
    apply bne_iff_ne.mpr
    intro h0
    have h1 : P.x25519 a (vecU8 (realPEParams.C.pubKey (clampScalar b))) =
        vecU8 (realPEParams.C.X (clampScalar (u8Vec 32 a))
          (realPEParams.C.pubKey (clampScalar b))) := by
      dsimp only [P, modelPrims, CryptoVerification.E2E.blockLevelPrims]
      rw [CryptoVerification.E2E.u8Vec_vecU8]
    rw [h1] at h0
    have h0' : u8Vec 32 (List.replicate 32 0) = List.Vector.replicate 32 0#8 := by
      have hrep : vecU8 (List.Vector.replicate 32 (0#8 : BitVec 8)) = List.replicate 32 0 := by
        decide
      rw [← hrep, CryptoVerification.E2E.u8Vec_vecU8]
    have hv := congrArg (u8Vec 32) h0
    rw [CryptoVerification.E2E.u8Vec_vecU8, h0'] at hv
    exact realCrypto_x25519_ne_zero (u8Vec 32 a) b hv
  have hdec : P.kemDecaps inp.pqspkBSk inp.hdr.kemCt =
      some (vecU8 (realPEParams.Q.decaps (u8Vec 3168 inp.pqspkBSk)
        (u8Vec SignalPqxdh.kyberCtLen inp.hdr.kemCt))) := by
    have hlc : inp.hdr.kemCt.length = SignalPqxdh.kyberCtLen := CryptoVerification.E2E.vecU8_length _
    dsimp only [P, modelPrims, CryptoVerification.E2E.blockLevelPrims]
    simp only [hlc, SignalPqxdh.kyberCtLen, beq_self_eq_true, ↓reduceIte]
  exact acceptKeys_some_of_checks P inp (CryptoVerification.E2E.u32 1#32)
    (vecU8 (keyPairOf realPEParams.C bug04OpkPriv).privateKey.bytes) _
    rfl rfl
    (by dsimp only [inp, acceptInput, bug04PreMsgHdr]; rw [CryptoVerification.E2E.vecU8_length]; rfl)
    (by dsimp only [inp, acceptInput, bug04PreMsgHdr]; rw [CryptoVerification.E2E.vecU8_length]; rfl)
    hCanon
    (by rw [hik]; exact hnz inp.spkBSk meA.idPriv)
    (by rw [hek]; exact hnz inp.ikBSk bug04BasePriv)
    (by rw [hek]; exact hnz inp.spkBSk bug04BasePriv)
    rfl rfl
    (by rw [hek]; exact hnz _ bug04BasePriv)
    (by dsimp only [inp, acceptInput, bug04PreMsgHdr]; rw [CryptoVerification.E2E.vecU8_length]; rfl)
    hdec

noncomputable def bug04Dk : SignalPqxdh.DRKey :=
  Classical.choose bug04_acceptKeys_some

theorem bug04_acceptKeys_eq :
    SignalPqxdh.Model.acceptKeys (modelPrims dummyUnreachedPrims realPEParams)
      (acceptInput realPEParams meB bug04KSec bug04PreMsgHdr) = some bug04Dk :=
  Classical.choose_spec bug04_acceptKeys_some

/-- Bob's initial root key, chain key, and SPQR key from `bug04Dk`. -/
@[expose] noncomputable def bug04Rk0 : BitVec 256 := bytesToKey32 (ofU8 bug04Dk.rootKey)
@[expose] noncomputable def bug04Ck0 : BitVec 256 := bytesToKey32 (ofU8 bug04Dk.chainKey)
@[expose] noncomputable def bug04Pqr0 : BitVec 256 := bytesToKey32 (ofU8 bug04Dk.pqrKey)

/-- Receiving chain key derived by Bob's first DH ratchet step (`DH(spkPriv, bug04EphPub)`). -/
@[expose] noncomputable def bug04RecvCk : ChainKey :=
  ⟨(CryptoGames.Ratchet.rootKdf realCrypto.F bug04Rk0
    (realCrypto.X (clampScalar spkPriv) bug04EphPub.bytes).toList).2, 0#32⟩

@[expose] noncomputable def bug04Mkg : MessageKeyGenerator :=
  bug04RecvCk.messageKeys realCrypto.F

@[expose] noncomputable def bug04Mks : MessageKeys :=
  bug04Mkg.generateKeys realCrypto.F none

@[expose] noncomputable def bug04Addrs : Option (List (BitVec 8)) :=
  (pqxdhSessionParams realPEParams).expectedAddrs .B

@[expose] def bug04Pt : List (BitVec 8) := [0x42#8]

@[expose] noncomputable def bug04Ct : List (BitVec 8) :=
  aesCbcEncrypt realCrypto.E bug04Mks.cipherKey bug04Mks.iv bug04Pt

/-- Valid inner `SignalMessage` for Bob's fresh PQXDH session (`counter = 0`, `pqRatchet = spqrGtMsg`). -/
@[expose] noncomputable def bug04Sm : SignalMessage :=
  SignalMessage.new realCrypto.F protoSignalCodec currentVersion bug04Mks.macKey bug04Addrs
    bug04EphPub 0#32 0#32 bug04Ct idAKey idBKey spqrGtMsg

/-- Complete `PreKeyMessageFields` naming Bob's OPK `1#32` (`opkId = some 1#32`). -/
@[expose] noncomputable def bug04PreMsg : PreKeyMessageFields :=
  { bug04PreMsgHdr with inner := bug04Sm.serialized }

/-- CLI `recv` inputs for `bug04StB` receiving `wirePrekey :: bug04PreMsg.bytes` with `rc = 0#256`. -/
@[expose] noncomputable def bug04RecvInp : Inputs :=
  pqRecvInputs realPEParams bug04StB (wirePrekey :: bug04PreMsg.bytes) 0#256

private theorem bug04Addrs_eq :
    bug04Addrs = some (serializeAddresses (partyAddress .A) (partyAddress .B)) :=
  serializedAddressesFor_eq_serializeAddresses
    (validCliAddress_partyAddress .A) (validCliAddress_partyAddress .B)

theorem bug04Sm_tryFrom :
    SignalMessage.tryFrom protoSignalCodec bug04PreMsg.inner = .ok bug04Sm := by
  have haddr_lt : ∀ a, bug04Addrs = some a → a.length < CryptoGames.LibsignalSession.rustLenBound := by
    intro a ha; rw [bug04Addrs_eq, Option.some.injEq] at ha; subst ha; decide
  have hct_lt : bug04Ct.length < CryptoGames.LibsignalSession.rustLenBound := by
    unfold bug04Ct bug04Pt
    rw [aesCbcEncrypt_len_1 realCrypto.E _ _ 0x42#8]; decide
  exact signalMessage_tryFrom_new_short realCrypto.F bug04Mks.macKey bug04Addrs bug04EphPub
    0#32 0#32 bug04Ct idAKey idBKey spqrGtMsg (by decide) haddr_lt hct_lt

theorem bug04Sm_serialized_len_le : bug04Sm.serialized.length ≤ 528 := by
  have hle : bug04Sm.serialized.length ≤ 512 :=
    signalMessage_new_serialized_len_le
      (by unfold bug04Ct bug04Pt; rw [aesCbcEncrypt_len_1 realCrypto.E _ _ 0x42#8]; decide)
      (by decide)
      (by intro a ha; rw [bug04Addrs_eq, Option.some.injEq] at ha; subst ha; decide)
  omega

theorem bug04PreMsg_inner_bound : bug04PreMsg.inner.length + 2048 < 2 ^ 32 := by
  have h := bug04Sm_serialized_len_le
  dsimp only [bug04PreMsg]
  omega

theorem bug04PreMsg_stdin_cap : (wirePrekey :: bug04PreMsg.bytes).length ≤ stdinCapBytes :=
  preKeyMessageFields_bytes_length_le bug04PreMsg (Nat.le_trans bug04Sm_serialized_len_le (by decide))

private theorem bug04_st0_tryDecrypt_ok :
    let stB0 := initializeRecipientSession (pqxdhSpqrSession realPEParams)
      ⟨(keyPairOf realPEParams.C meB.idPriv).publicKey⟩ idAKey (keyPairOf realPEParams.C spkPriv)
      bug04Rk0 bug04Ck0 bug04Pqr0
    ∃ s', SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      bug04Addrs bug04Sm .preKey 0#256 stB0 = (.ok bug04Pt, s') := by
  intro stB0
  obtain ⟨st', hspqr_ok⟩ :=
    spqrV1Session_recv_gt_init realPEParams.C.F realPEParams.Q.K .b2a bug04Pqr0
  have hspqr_pan :=
    spqrV1Session_recvPanics_gt_init realPEParams.C.F realPEParams.Q.K .b2a bug04Pqr0
  have hidB : (⟨(keyPairOf realPEParams.C meB.idPriv).publicKey⟩ : IdentityKey) = idBKey := rfl
  set rs0 : RatchetState :=
    ⟨stB0.rootKey, stB0.senderChain, stB0.receiverChains, stB0.previousCounter, 25000⟩
  set tr0 : TripleRatchet (List (BitVec 8)) :=
    ⟨rs0, stB0.pqRatchetState, stB0.localIdentity, idAKey⟩
  have hfrom : CryptoGames.LibsignalSession.Mut.exec TripleRatchet.fromSessionState stB0 =
      (.ok tr0, { stB0 with receiverChains := [], pqRatchetState := [] }) := rfl
  have hcc1 : rootCreateChain realPEParams.C bug04Rk0 bug04EphPub
      (keyPairOf realPEParams.C spkPriv).privateKey =
      .ok (let p := CryptoGames.Ratchet.rootKdf realCrypto.F bug04Rk0
             (realCrypto.X (clampScalar spkPriv) bug04EphPub.bytes).toList
           (p.1, ⟨p.2, 0#32⟩)) := by
    have h1 := rootCreateChain_honest realCrypto realCrypto_x25519_ne_zero bug04Rk0 spkPriv
      bug04EphPriv
    simpa only [keyPairOf, bug04EphPub, realPEParams,
      CryptoGames.LibsignalSM.Proofs.Correctness.clampScalar_idem] using h1
  set p1 := CryptoGames.Ratchet.rootKdf realCrypto.F bug04Rk0
    (realCrypto.X (clampScalar spkPriv) bug04EphPub.bytes).toList
  have hcc2 : rootCreateChain realPEParams.C p1.1 bug04EphPub
      (KeyPair.generate realPEParams.C 0#256).privateKey =
      .ok (let p2 := CryptoGames.Ratchet.rootKdf realCrypto.F p1.1
             (realCrypto.X (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 0#256))
               bug04EphPub.bytes).toList
           (p2.1, ⟨p2.2, 0#32⟩)) := by
    have h2 := rootCreateChain_honest realCrypto realCrypto_x25519_ne_zero p1.1
      (CryptoGames.Ratchet.keyToBytesVec32 0#256) bug04EphPriv
    simpa only [KeyPair.generate, bug04EphPub, keyPairOf, realPEParams,
      CryptoGames.LibsignalSM.Proofs.Correctness.clampScalar_idem] using h2
  set p2 := CryptoGames.Ratchet.rootKdf realCrypto.F p1.1
    (realCrypto.X (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 0#256))
      bug04EphPub.bytes).toList
  have hget : ∀ {α : Type} (s : α),
      CryptoGames.LibsignalSession.Mut.exec
        (get : CryptoGames.LibsignalSession.Mut α α) s = (.ok s, s) := fun _ => rfl
  have hpure : ∀ {α β : Type} (x : β) (s : α),
      CryptoGames.LibsignalSession.Mut.exec
        (pure x : CryptoGames.LibsignalSession.Mut α β) s = (.ok x, s) := fun _ _ => rfl
  have hmod : ∀ {α : Type} (f : α → α) (s : α),
      CryptoGames.LibsignalSession.Mut.exec
        (modify f : CryptoGames.LibsignalSession.Mut α Unit) s = (.ok (), f s) := fun _ _ => rfl
  have hset : ∀ {α : Type} (s' s : α),
      CryptoGames.LibsignalSession.Mut.exec
        (set s' : CryptoGames.LibsignalSession.Mut α Unit) s = (.ok (), s') := fun _ _ => rfl
  have hdh_step : ∃ rs1,
      CryptoGames.LibsignalSession.Mut.exec
        (RatchetState.ensureReceiverChain realPEParams.C bug04EphPub 0#256) rs0 =
        (.ok bug04RecvCk, rs1) ∧
      rs1.receiverChains = [⟨bug04EphPub, some bug04RecvCk, []⟩] ∧
      rs1.maxForwardJumps = 25000 := by
    refine ⟨{ rootKey := p2.1,
              senderChain := some ⟨KeyPair.generate realCrypto 0#256, ⟨p2.2, 0#32⟩⟩,
              receiverChains := [⟨bug04EphPub, some bug04RecvCk, []⟩],
              previousCounter := 0#32,
              maxForwardJumps := 25000 }, ?_, rfl, rfl⟩
    unfold RatchetState.ensureReceiverChain
    rw [mut_exec_bind, hget]
    dsimp only
    have hfind : rs0.findReceiverChainKey bug04EphPub = .ok none := rfl
    rw [mut_exec_bind, mut_exec_liftE, hfind]
    dsimp only
    unfold RatchetState.dhRatchetStep
    rw [mut_exec_bind, hget]
    dsimp only [rs0, stB0, initializeRecipientSession, SessionState.setSenderChain, SessionState.new]
    have htake : RatchetState.takeRootKey.exec
        { rootKey := bug04Rk0,
          senderChain := some ⟨keyPairOf realPEParams.C spkPriv, ⟨bug04Ck0, 0⟩⟩,
          receiverChains := [], previousCounter := 0, maxForwardJumps := 25000 } =
        (.ok bug04Rk0,
         { rootKey := 0#256,
           senderChain := some ⟨keyPairOf realPEParams.C spkPriv, ⟨bug04Ck0, 0⟩⟩,
           receiverChains := [], previousCounter := 0, maxForwardJumps := 25000 }) := rfl
    rw [mut_exec_bind, htake]
    dsimp only
    rw [mut_exec_bind, mut_exec_liftE, hcc1]
    dsimp only
    rw [mut_exec_bind, mut_exec_liftE, hcc2]
    dsimp only
    rw [mut_exec_bind, hmod]
    dsimp only
    rw [hpure]
    rfl
  obtain ⟨rs1, hens_eq, hrs1_rc, hrs1_mfj⟩ := hdh_step
  have hnext : bug04RecvCk.nextChainKey realCrypto.F =
      .ok ⟨bytesToKey32
        (CryptoGames.Ratchet.chainHmac realCrypto.F bug04RecvCk.key
          CryptoGames.Ratchet.chainKeySeed), 1#32⟩ := by
    unfold ChainKey.nextChainKey
    dsimp only [bug04RecvCk]
    rfl
  have hcmk : ∃ rs2,
      CryptoGames.LibsignalSession.Mut.exec
        (RatchetState.consumeMessageKey realPEParams.C.F bug04EphPub bug04RecvCk 0#32 .preKey) rs1 =
        (.ok (bug04RecvCk.messageKeys realPEParams.C.F), rs2) := by
    refine ⟨?_, ?_⟩
    swap
    unfold RatchetState.consumeMessageKey
    simp only [bug04RecvCk, show ¬ ((0#32 : BitVec 32) < 0#32) by decide, ↓reduceIte]
    rw [mut_exec_bind, hget]
    dsimp only
    have hzero : (0#32 - 0#32 : BitVec 32).toNat = 0 := by decide
    have hm : ¬ (rs1.maxForwardJumps < 0) := by rw [hrs1_mfj]; decide
    simp only [hzero, hm, ↓reduceIte, RatchetState.advanceChain, mut_exec_bind]
    rw [hpure]; dsimp only
    rw [mut_exec_liftE]
    have hnext' : ({ key := p1.2, index := 0#32 } : ChainKey).nextChainKey realPEParams.C.F =
        .ok ⟨bytesToKey32 (CryptoGames.Ratchet.chainHmac realCrypto.F p1.2
          CryptoGames.Ratchet.chainKeySeed), 1#32⟩ := hnext
    rw [hnext']
    dsimp only
    unfold RatchetState.setReceiverChainKey
    rw [mut_exec_bind, hget]
    dsimp only
    have hidx : rs1.findReceiverChainIndex bug04EphPub = some 0 := by
      unfold RatchetState.findReceiverChainIndex; rw [hrs1_rc]; simp
    have hg0 : rs1.receiverChains[0]? = some ⟨bug04EphPub, some bug04RecvCk, []⟩ := by
      rw [hrs1_rc]; rfl
    rw [hidx]; dsimp only
    rw [hg0]; dsimp only
    rw [hset]; dsimp only
    rw [hpure]
  obtain ⟨rs2, hcmk_eq⟩ := hcmk
  have haddr_ok : CryptoGames.LibsignalAead.addressCheckPasses bug04Addrs bug04Addrs = true := by
    rw [bug04Addrs_eq]; decide
  have hmac_ok : bug04Sm.verifyMacWithAddresses realCrypto.F bug04Addrs idAKey idBKey
      bug04Mks.macKey = true :=
    verifyMacWithAddresses_new realCrypto.F protoSignalCodec currentVersion bug04Mks.macKey
      bug04Addrs bug04Addrs bug04EphPub 0#32 0#32 bug04Ct idAKey idBKey spqrGtMsg haddr_ok
  have haes_ok : CryptoGames.LibsignalSession.aesCbcDecrypt realCrypto.D
      bug04Mks.cipherKey bug04Mks.iv bug04Ct = some bug04Pt :=
    aesCbcDecrypt_aesCbcEncrypt aes256Dec_aes256Enc bug04Mks.cipherKey bug04Mks.iv bug04Pt
  have hver_ok : ¬ (stB0.version.toNat ≠ bug04Sm.messageVersion.toNat) := by
    have hv : stB0.version = currentVersion.zeroExtend 32 := rfl
    have hmv : bug04Sm.messageVersion = currentVersion := rfl
    rw [hv, hmv]; decide
  have htr_dec : ∃ tr',
      CryptoGames.LibsignalSession.Mut.exec
        (TripleRatchet.decrypt realPEParams.C (pqxdhSpqrSession realPEParams)
          bug04Addrs bug04Sm .preKey 0#256) tr0 = (.ok bug04Pt, tr') := by
    refine ⟨?_, ?_⟩
    swap
    unfold TripleRatchet.decrypt
    rw [show bug04Sm.senderRatchetKey = bug04EphPub from rfl,
      show bug04Sm.counter = 0#32 from rfl,
      show bug04Sm.pqRatchet = spqrGtMsg from rfl,
      mut_exec_bind, mut_exec_onRatchet, hens_eq]
    dsimp only
    rw [mut_exec_bind, mut_exec_onRatchet, hcmk_eq]
    dsimp only
    rw [mut_exec_bind, hget]
    dsimp only
    have htr_pqr : tr0.pqrState = (pqxdhSpqrSession realPEParams).init .b2a bug04Pqr0 := rfl
    have htr_loc : tr0.localIdentityKey = idBKey := rfl
    rw [htr_pqr]
    have hspqr_pan' : (pqxdhSpqrSession realPEParams).recvPanics
        ((pqxdhSpqrSession realPEParams).init .b2a bug04Pqr0) spqrGtMsg = false := by
      rw [show (pqxdhSpqrSession realPEParams).init .b2a bug04Pqr0 =
        CryptoVerification.LibsignalSpqrV1.spqrV1Init realPEParams.C.F realPEParams.Q.K .b2a bug04Pqr0
        from rfl]
      exact hspqr_pan
    have hspqr_ok' : (pqxdhSpqrSession realPEParams).recv
        ((pqxdhSpqrSession realPEParams).init .b2a bug04Pqr0) spqrGtMsg = .ok (st', none) := by
      rw [show (pqxdhSpqrSession realPEParams).init .b2a bug04Pqr0 =
        CryptoVerification.LibsignalSpqrV1.spqrV1Init realPEParams.C.F realPEParams.Q.K .b2a bug04Pqr0
        from rfl]
      exact hspqr_ok
    simp only [hspqr_pan', Bool.false_eq_true, ↓reduceIte, hspqr_ok', mut_exec_bind, hpure]
    have hmkg_eq : (bug04RecvCk.messageKeys realPEParams.C.F).generateKeys
        realPEParams.C.F none = bug04Mks := rfl
    have hmac_ok' : bug04Sm.verifyMacWithAddresses realPEParams.C.F bug04Addrs idAKey idBKey
        bug04Mks.macKey = true := hmac_ok
    have haes_ok' : CryptoGames.LibsignalSession.aesCbcDecrypt realPEParams.C.D
        bug04Mks.cipherKey bug04Mks.iv bug04Ct = some bug04Pt := haes_ok
    have htr_rem : tr0.remoteIdentityKey = idAKey := rfl
    rw [hmkg_eq, htr_loc, htr_rem]
    simp only [hmac_ok', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show bug04Sm.ciphertext = bug04Ct from rfl, haes_ok']
    dsimp only
    rw [mut_exec_bind, hmod]
    dsimp only
    rw [hpure]
  obtain ⟨tr', htr_dec_eq⟩ := htr_dec
  refine ⟨?_, ?_⟩
  swap
  unfold SessionState.tryDecryptFromRecord SessionState.tryDecryptWithState
  simp only [hver_ok, ↓reduceIte]
  rw [mut_exec_bind, hfrom]; dsimp only
  rw [mut_exec_bind, htr_dec_eq]
  dsimp only
  rw [mut_exec_liftE]
  dsimp only
  rw [mut_exec_bind, hmod]
  dsimp only
  rw [hpure]

private theorem oneTimeRecordBytes_ne_nil :
    oneTimeRecordBytes realPEParams.C 1#32 bug04OpkPriv ≠ [] := by
  intro h0
  unfold oneTimeRecordBytes CryptoVerification.RecordCodecs.PreKeyRecordStructure.encode at h0
  have h1 := (List.append_eq_nil_iff.mp h0).1
  have h2 := (List.append_eq_nil_iff.mp h1).2
  unfold CryptoVerification.RecordCodecs.encodeProto3BytesField at h2
  have hne : djbKey (keyPairOf realPEParams.C bug04OpkPriv).publicKey.bytes ≠ [] := by
    unfold djbKey; simp
  simp only [hne, ↓reduceIte, CryptoVerification.LibsignalProtoCodec.encodeBytesField] at h2
  rw [show CryptoVerification.LibsignalProtoCodec.encodeKey 2 .lengthDelimited = [18#8] from rfl]
    at h2
  simp at h2

private theorem normalizePath_opk1 :
    Arm64.normalizePath (oneTimePreKeyFile 1#32) =
      ["one-time-pre-keys", toString (1#32 : BitVec 32).toNat] :=
  (LibsignalBinary.Proofs.Cli.MainBridge2.normalizePath_encodeDirFor_paths
    (validCliAddress_partyAddress .A) 1#32).2.2.2.2.2.2.2.1

private theorem normalizePath_klr1 :
    Arm64.normalizePath (CryptoVerification.SignalSession.lastResortKyberPreKeyFile 1#32) =
      ["last-resort-kyber-pre-keys", toString (1#32 : BitVec 32).toNat] :=
  (LibsignalBinary.Proofs.Cli.MainBridge2.normalizePath_encodeDirFor_paths
    (validCliAddress_partyAddress .A) 1#32).2.2.2.2.2.2.2.2.2.1

private theorem normalizePath_bk1 :
    Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile 1#32) =
      ["last-resort-kyber-pre-keys", toString (1#32 : BitVec 32).toNat ++ ".base-keys"] :=
  (LibsignalBinary.Proofs.Cli.MainBridge2.normalizePath_encodeDirFor_paths
    (validCliAddress_partyAddress .A) 1#32).2.2.2.2.2.2.2.2.2.2

private theorem curveKeyPairDecode_keyPairOf_local (sk : List.Vector (BitVec 8) 32)
    (hcl : VerifiedLibraries.Common.clampScalarBytes sk.toList = (clampScalar sk).toList) :
    LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.curveKeyPairDecode
      (djbKey (keyPairOf realCrypto sk).publicKey.bytes) sk.toList = .ok (keyPairOf realCrypto sk) := by
  unfold LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.curveKeyPairDecode
  rw [LibsignalBinary.Proofs.Cli.MainBridge5.deserialize_djbKey]
  simp only [sk.toList_length, ↓reduceDIte, Except.ok.injEq]
  unfold keyPairOf; dsimp only; congr 2; exact Subtype.ext hcl

private theorem kemKeyPairOpt_kyberKey_local (pub : List.Vector (BitVec 8) 1568)
    (sec : List.Vector (BitVec 8) 3168) :
    LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.kemKeyPairOpt (kyberKey pub)
      (0x08#8 :: sec.toList) = some (pub.toList, sec.toList) := by
  unfold LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.kemKeyPairOpt kyberKey
  simp [pub.toList_length, sec.toList_length]

private theorem revLookup_encodeDirFor_opk1 (W : CryptoVerification.E2E.PEParams)
    (aA aB : CryptoVerification.SignalSession.Address) (st : PqParty)
    (v : Option (List.Vector (BitVec 8) 32)) (klr : CryptoVerification.SignalSession.PqKyberKey)
    (seen : List (BitVec 32 × List.Vector (BitVec 8) 32))
    (hopk : st.oneTime = [(1#32, v)])
    (hkot : st.kyberOneTime = [])
    (hklr : st.kyberLastResort = [(1#32, klr, seen)]) :
    revLookup (LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st)
      ["one-time-pre-keys", toString (1#32 : BitVec 32).toNat] =
      some (match v with | some sk => oneTimeRecordBytes W.C 1#32 sk | none => []) := by
  rcases st with ⟨party, me, peerId, session, signed, oneTime, kyberOneTime, kyberLastResort⟩
  dsimp only at hopk hkot hklr
  subst hopk hkot hklr
  unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor
  have hne1 : Arm64.normalizePath (CryptoVerification.SignalSession.lastResortKyberPreKeyFile 1#32) ≠
      ["one-time-pre-keys", toString (1#32 : BitVec 32).toNat] := by
    rw [normalizePath_klr1]; intro h; injection h with h1 _; revert h1; decide
  have hne2 : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile 1#32) ≠
      ["one-time-pre-keys", toString (1#32 : BitVec 32).toNat] := by
    rw [normalizePath_bk1]; intro h; injection h with h1 _; revert h1; decide
  simp only [revLookup_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, revLookup, hne1, hne2, normalizePath_opk1, ↓reduceIte,
    Option.none_or, Option.some_or]
  cases v <;> rfl

private theorem bug04DecPrekeyEval_ok_of
    {entries : FsPath → Option FsEntry} {pm : PreKeySignalMessage}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges}
    {tape : List (BitVec 8)} {prevFinal : List (List (BitVec 8))}
    {sd sd'' : ProtoSessionData} {kpkId spkId : BitVec 32} {opkOpt : Option (BitVec 32)}
    {pt serBs : List (BitVec 8)} {chKpkOt' chKpkLr' : DirChanges}
    (h1 : handshakeProcessPrekeyEval synOpkProtocolOps entries pm rName lName
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk none =
      some (prevFinal, sd, some (kpkId, spkId), opkOpt))
    (h2 : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synOpkProtocolOps
      sd pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape =
      .ok (pt, sd''))
    (h3 : evalMarkKyberUsed entries chKpkOt chKpkLr kpkId spkId pm.baseKey =
      (true, chKpkOt', chKpkLr'))
    (h4 : cliStoresSpqrOps.sessEnc prevFinal (some sd'') = some serBs) :
    bug04DecPrekeyEval entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape =
    .ok (pt, chIdOwn, dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize,
      chKpkOt', chKpkLr', chOpk, dirUpsert chSess (addressTextBytes rName rDev) serBs) := by
  unfold bug04DecPrekeyEval
  rw [h1]; dsimp only
  rw [h2]; dsimp only
  rw [h3]; simp only [↓reduceIte]
  rw [h4]

/-- Main pure witness theorem for `Synthetic/Bug04`:
`cliExecPre` holds for `bug04Hops` on `bug04RecvInp`, and `cliExecEval` differs from clean
`pqxdhExpectedOutcome` at `"one-time-pre-keys/1"` (`some (oneTimeRecordBytes ...)` vs `some []`). -/
theorem bug04_recv_exec_and_ne :
    let fs0 := initFsState (cliProcessInputs bug04RecvInp)
    let cmd := Cmd.recv (partyAddress .A)
    cliExecPre (cliRunDom bug04Hops) (cliRunEval bug04Hops) cmd fs0.tree
      (keyToBytes32 0#256) (wirePrekey :: bug04PreMsg.bytes) ∧
    cliExecEval (cliRunEval bug04Hops) cmd fs0 (keyToBytes32 0#256)
      (wirePrekey :: bug04PreMsg.bytes) ≠
      pqxdhExpectedOutcome realPEParams bug04RecvInp
        (pqRecvPrekeyModel dummyUnreachedPrims realPEParams bug04StB bug04PreMsg 0#256) := by
  intro fs0 cmd
  have hpair := validAddressPair_partyAddress
  have hdom : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A) (partyAddress .B) bug04StB :=
    (pqxdhPartyInSpecDomainFor_partyAddress_iff).mpr bug04StB_in_domain
  have hlaws := cliProtocolFullLawsFor_holds
  obtain ⟨s', htd_mod⟩ := bug04_st0_tryDecrypt_ok
  set stB0 := initializeRecipientSession (pqxdhSpqrSession realPEParams)
    ⟨(keyPairOf realPEParams.C meB.idPriv).publicKey⟩ idAKey (keyPairOf realPEParams.C spkPriv)
    bug04Rk0 bug04Ck0 bug04Pqr0
  set xB' := responderRecordExtras meB bug04PreMsg
  set gB0 : GhostState (List (BitVec 8)) := ⟨.B, stB0, 1, [1]⟩
  set gB' : GhostState (List (BitVec 8)) := ⟨.B, s', 1, [1]⟩
  have hacc_inp : acceptInput realPEParams meB bug04KSec bug04PreMsg =
      acceptInput realPEParams meB bug04KSec bug04PreMsgHdr := rfl
  have hacc_pre : SignalPqxdh.Model.acceptKeys (modelPrims dummyUnreachedPrims realPEParams)
      (acceptInput realPEParams meB bug04KSec bug04PreMsg) = some bug04Dk := by
    rw [hacc_inp]; exact bug04_acceptKeys_eq
  have hrecv_st : recvPrekeyState dummyUnreachedPrims realPEParams .B meB bug04KSec
      bug04PreMsg 0#256 = some (some (xB', gB', bug04Pt)) := by
    unfold recvPrekeyState
    rw [bug04Sm_tryFrom]
    dsimp only
    simp only [show ¬ (bug04PreMsg.spkId ≠ bug04KSec.spkId ∨ bug04PreMsg.kpkId ≠ bug04KSec.kpkId)
      by decide, ↓reduceIte]
    rw [hacc_pre]
    dsimp only
    rw [show (pqxdhSessionParams realPEParams).expectedAddrs .B = bug04Addrs from rfl,
      show (⟨⟨bug04PreMsg.idPub⟩⟩ : IdentityKey) = idAKey from rfl,
      show bug04KSec.spkPriv = spkPriv from rfl,
      show bytesToKey32 (ofU8 bug04Dk.rootKey) = bug04Rk0 from rfl,
      show bytesToKey32 (ofU8 bug04Dk.chainKey) = bug04Ck0 from rfl,
      show bytesToKey32 (ofU8 bug04Dk.pqrKey) = bug04Pqr0 from rfl]
    change (match SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
        bug04Addrs bug04Sm .preKey 0#256 stB0 with
      | (Except.ok pt, st) =>
        some (some (responderRecordExtras meB bug04PreMsg,
          ({ party := .B, session := st, epoch := 1, chainEpochs := [1] } :
            GhostState (List (BitVec 8))), pt))
      | (Except.error .panic, _) => none
      | (Except.error _, _) => some none) = _
    rw [htd_mod]
  have hR_B' : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      meB xB' gB' :=
    (reachablePqxdhSessionFor_partyAddress_iff).mpr
      (.recvPrekey dummyUnreachedPrims .B meB bug04KSec bug04PreMsg 0#256 xB' gB' bug04Pt hrecv_st)
  have hinner_lt64 : bug04PreMsg.inner.length < 2 ^ 64 := by
    have := bug04PreMsg_inner_bound; omega
  obtain ⟨pm, hparse, hpk, hpm_msg, hpm_ser, hpm_ver, hpm_reg, hpm_opk, hpm_spk, hpm_kyb,
      hpm_bk, hpm_ik⟩ :=
    (pksmParse_canonical_bytes bug04PreMsg hinner_lt64).2 bug04Sm bug04Sm_tryFrom
  obtain ⟨_, _, _, h9, hmsg_lt, hct_lt, hpq_lt, hkp_lt⟩ := pksmParse_bounds hparse
  have hcap : (wirePrekey :: bug04PreMsg.bytes).length ≤ stdinCapBytes := bug04PreMsg_stdin_cap
  have hfs0_tree_eq : fs0.tree = (initFsState (cliProcessInputs
      (pqInputsFor realPEParams (partyAddress .A) (partyAddress .B) bug04StB cmd []
        (keyToBytes32 0#256) (wirePrekey :: bug04PreMsg.bytes)))).tree := by
    dsimp only [fs0, bug04RecvInp, cmd]
    rw [← pqRecvInputsFor_partyAddress]
    rfl
  have hfs0_eq : fs0.entries = (initFsState (cliProcessInputs
      (pqInputsFor realPEParams (partyAddress .A) (partyAddress .B) bug04StB cmd []
        (keyToBytes32 0#256) (wirePrekey :: bug04PreMsg.bytes)))).entries :=
    congrArg FsTree.entries hfs0_tree_eq
  set rName := bytesOfString (partyAddress .A).name
  set rDev := BitVec.ofNat 8 (partyAddress .A).device
  set lName := bytesOfString (partyAddress .B).name
  set lDev := BitVec.ofNat 8 (partyAddress .B).device
  set bobSd : ProtoSessionData := ProtoSessionData.ofSession (pqSessionOf xB' gB0)
  set sd'' : ProtoSessionData := ProtoSessionData.ofSession (pqSessionOf xB' gB')
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bug04StB) (cmd := cmd) (extra := [])
    (coins := keyToBytes32 0#256) (stdin := wirePrekey :: bug04PreMsg.bytes)
    hpair nofun nofun
  have hspk_b := spkFileBounded_pqInputsFor hpair hdom (cmd := cmd) (extra := [])
    (coins := keyToBytes32 0#256) (stdin := wirePrekey :: bug04PreMsg.bytes) nofun nofun
  have hstores := storesEval_pqInputsFor hpair hdom (cmd := cmd) (extra := [])
    (coins := keyToBytes32 0#256) (stdin := wirePrekey :: bug04PreMsg.bytes) nofun nofun
  have hload := evalLoadSession_pqInputsFor hlaws hpair hdom (cmd := cmd) (extra := [])
    (coins := keyToBytes32 0#256) (stdin := wirePrekey :: bug04PreMsg.bytes) nofun nofun
  have hres_own : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? fs0.entries [] =
      some (lName, lDev) := by rw [hfs0_eq]; exact hstores.1
  have hload' : evalLoadSession cliStoresSpqrOps.sessDec fs0.entries [] rName rDev =
      some none := by rw [hfs0_eq]; exact hload
  have hpeer' : evalPeerIdentity fs0.entries [] rName = some none := by
    rw [hfs0_eq]; exact hstores.2.2.2.1
  have hproc_eq := processPrekey_typed_eq_for hlaws dummyUnreachedPrims hpair hdom
    (body := bug04PreMsg.bytes) (rc := 0#256) none hpk (hlaws.promoteMatch_none _ _)
  have hpk_named : CryptoVerification.SignalSession.preKeysNamedBy bug04StB bug04PreMsg =
      some bug04KSec := by
    unfold CryptoVerification.SignalSession.preKeysNamedBy
    have hs1 : bug04StB.signed = [(1#32, bug04SpkRec)] := rfl
    have hs2 : bug04PreMsg.spkId = 1#32 := rfl
    have hs3 : bug04StB.kyberOneTime = [] := rfl
    have hs4 : bug04StB.kyberLastResort = [(1#32, bug04KlrRec, [])] := rfl
    have hs5 : bug04PreMsg.kpkId = 1#32 := rfl
    have hs6 : bug04PreMsg.opkId = some 1#32 := rfl
    have hs7 : bug04StB.oneTime = [(1#32, some bug04OpkPriv)] := rfl
    rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7]
    simp only [List.lookup, beq_self_eq_true]
    rfl
  have hbob_init : LibsignalBinary.Proofs.Cli.MainBridge8.bobPrekeyInitOpt dummyUnreachedPrims
      bug04StB bug04PreMsg = some (bug04KSec, bug04Dk, stB0) := by
    unfold LibsignalBinary.Proofs.Cli.MainBridge8.bobPrekeyInitOpt
    have htr : bug04StB.trusts ⟨⟨bug04PreMsg.idPub⟩⟩ = true := rfl
    rw [htr, hpk_named]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show bug04StB.me = meB from rfl, hacc_pre]
    dsimp only
    have h1 : (⟨(keyPairOf realCrypto meB.idPriv).publicKey⟩ : IdentityKey) =
        ⟨(keyPairOf realPEParams.C meB.idPriv).publicKey⟩ := rfl
    have h2 : (⟨⟨bug04PreMsg.idPub⟩⟩ : IdentityKey) = idAKey := rfl
    have h3 : keyPairOf realCrypto bug04KSec.spkPriv = keyPairOf realPEParams.C spkPriv := rfl
    rw [h1, h2, h3]
    rfl
  rw [hbob_init] at hproc_eq
  obtain ⟨_, _, _, hhas_kpk, hopk_pres, hproc_res⟩ := hproc_eq
  rw [hlaws.promotePrev_nil_none] at hproc_res
  have hproc_res' : handshakeProcessPrekeyEval synOpkProtocolOps fs0.entries pm rName lName
      [] [] [] [] [] [] none = some ([], bobSd, some (1#32, 1#32), some 1#32) := by
    rw [handshakeProcessPrekeyEval_synOpk, hfs0_eq]; exact hproc_res
  have hstr_cli := (sessionTargetReady_of_bobInit_for hlaws hpair (st := bug04StB)
    (k := bug04KSec) (m := bug04PreMsg) (dk := bug04Dk) (body := bug04PreMsg.bytes) (rc := 0#256)
    hcap hparse).1
  have hstr : SessionTargetReady realCrypto.F realPqxdhPrims.K synOpkProtocolOps bobSd pm
      rName rDev lName lDev (keyToBytes32 0#256) :=
    sessionTargetReady_to_synOpk hstr_cli fun selfS tr htr => by
      obtain ⟨_, hpqr, _, _⟩ := hlaws.trExtract_ok xB' gB0 selfS tr htr
      refine ⟨⟨.b2a, bug04Pqr0, ?_⟩, ?_⟩
      · rw [hpqr]; rfl
      · rw [hpm_msg]; rfl
  have htd_eval : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synOpkProtocolOps
      bobSd pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32)
      (keyToBytes32 0#256) = .ok (bug04Pt, sd'') := by
    have hcl : LibsignalBinary.Proofs.Protocol.TripleRatchet4.SenderChainClamped
        gB0.session.senderChain := by
      intro sc hsc
      simp only [gB0, stB0, initializeRecipientSession, SessionState.setSenderChain,
        SessionState.new, Option.some.injEq] at hsc
      subst hsc
      exact LibsignalBinary.Proofs.Protocol.BundlePure.privateKeyClamped_keyPairOf realCrypto spkPriv
    have hrem : gB0.session.remoteIdentity = some idAKey := rfl
    have hver : (if gB0.session.sessionVersion == 0#32 then 2#32 else gB0.session.sessionVersion) =
        bug04Sm.messageVersion.zeroExtend 32 := by
      have hv : gB0.session.sessionVersion = currentVersion.zeroExtend 32 := rfl
      have hmv : bug04Sm.messageVersion = currentVersion := rfl
      rw [hv, hmv]; decide
    have hbr := (evalTryDecrypt_eq_tryDecryptFromRecord_for hlaws hpair xB' gB0 hcl hrem
      bug04Sm .preKey 0#256 hver).1
    have htd_for : SessionState.tryDecryptFromRecord realCrypto (pqxdhSpqrSession realPEParams)
        ((pqxdhSessionParamsFor realPEParams (partyAddress .A) (partyAddress .B)).expectedAddrs
          gB0.party) bug04Sm .preKey 0#256 gB0.session = (.ok bug04Pt, s') := htd_mod
    rw [htd_for] at hbr
    rw [evalTryDecryptWithState_synOpk, hpm_msg]
    exact hbr
  have hmk_clean : markKyberUsed bug04StB bug04PreMsg =
      some { bug04StB with
        kyberLastResort := [(1#32, bug04KlrRec, [(1#32, bug04BasePub.bytes)])] } := by
    unfold markKyberUsed
    have hkot : bug04StB.kyberOneTime = [] := rfl
    have hklr : bug04StB.kyberLastResort = [(1#32, bug04KlrRec, [])] := rfl
    have hkid : bug04PreMsg.kpkId = 1#32 := rfl
    have hsid : bug04PreMsg.spkId = 1#32 := rfl
    have hbk : bug04PreMsg.baseKey = bug04BasePub.bytes := rfl
    rw [hkot, hklr, hkid, hsid, hbk]
    simp only [List.lookup, beq_self_eq_true, List.map, List.not_mem_nil, ↓reduceIte,
      List.nil_append]
    rfl
  set stB1 : PqParty :=
    { bug04StB with kyberLastResort := [(1#32, bug04KlrRec, [(1#32, bug04BasePub.bytes)])] }
  have hmk_eval := evalMarkKyberUsed_pqInputsFor hpair hdom (cmd := cmd) (extra := [])
    (coins := keyToBytes32 0#256) (stdin := wirePrekey :: bug04PreMsg.bytes) nofun nofun
    bug04PreMsg hhas_kpk
  rw [hmk_clean] at hmk_eval
  obtain ⟨hmk_ok, hmk_ch⟩ := hmk_eval
  rcases hmk_ch with ⟨_, hkot_abs, _⟩ | ⟨hnot_ot, klr', seen', hlr_eq, hcap_seen, hnot_mem, hmk_ch2⟩
  · simp [bug04StB] at hkot_abs
  have hmk_res : evalMarkKyberUsed fs0.entries [] [] 1#32 1#32 pm.baseKey =
      (true, [], [(decimalBytes 1 ++ baseKeysSuffixBytes,
        CryptoVerification.SignalSession.baseKeysBytes (seen' ++ [(1#32, bug04BasePub.bytes)]))]) := by
    rw [hfs0_eq, hpm_bk]
    change (evalMarkKyberUsed _ [] [] bug04PreMsg.kpkId bug04PreMsg.spkId ⟨bug04PreMsg.baseKey⟩) = _
    rcases hres_eq : evalMarkKyberUsed
        (initFsState (cliProcessInputs (pqInputsFor realPEParams (partyAddress .A) (partyAddress .B)
          bug04StB cmd [] (keyToBytes32 0#256) (wirePrekey :: bug04PreMsg.bytes)))).entries
        [] [] bug04PreMsg.kpkId bug04PreMsg.spkId ⟨bug04PreMsg.baseKey⟩ with ⟨ok, ot, lr⟩
    rw [hres_eq] at hmk_ok hmk_ch2
    dsimp only at hmk_ok hmk_ch2
    subst hmk_ok
    rcases Prod.mk.inj hmk_ch2 with ⟨rfl, rfl⟩
    rfl
  have hrec_len : (encodeRecordUnderExtras (fun _ => xB') gB').length ≤ 1209331 :=
    reachPqFor_encodeRecord_le_1209331_of_eq hR_B' rfl
  have hrec_enc : cliStoresSpqrOps.sessEnc [] (some sd'') =
      some (encodeRecordUnderExtras (fun _ => xB') gB') :=
    hlaws.sessEnc_curr hR_B' rfl
  have hser_bnd : cliStoresSpqrOps.sessSerBounded [] (some sd'') :=
    hlaws.sessSerBounded_of_bounded [] sd'' (by simp) nofun
      (sessionDataBounded_of_parts (sessionDataParts_reachPqFor hR_B' rfl))
  have hdom_pk : bug04DecPrekeyDom fs0.tree pm rName rDev lName lDev [] [] [] [] [] [] []
      (keyToBytes32 0#256) := by
    have hp_len (Q : CryptoGames.Party) :
        (bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B) Q).name).length ≤ 8180 := by
      cases Q <;> decide
    have hser_le_cap : pm.serialized.length ≤ stdinCapBytes := by
      rw [hpm_ser]; have := hcap; rw [List.length_cons] at this; omega
    have hcap_val : stdinCapBytes = 1048576 := rfl
    have hmax_req : 1048576 + 4096 ≤ MAX_MALLOC_REQ := by decide
    have hsm_le : pm.message.serialized.length ≤ 528 := by rw [hpm_msg]; exact bug04Sm_serialized_len_le
    have hct_16 : pm.message.ciphertext.length = 16 := by
      rw [hpm_msg]; change bug04Ct.length = 16; unfold bug04Ct bug04Pt
      exact aesCbcEncrypt_len_1 realCrypto.E _ _ 0x42#8
    have hpq_3 : pm.message.pqRatchet.length = 3 := by rw [hpm_msg]; rfl
    have hkp_lt' := hkp_lt ⟨1#32, kyberKey (List.Vector.replicate 1568 0#8)⟩ hpm_kyb
    have hbob_law := hlaws.bobEval_typed_eq dummyUnreachedPrims .B meB bug04KSec bug04PreMsg
      rfl rfl (by rintro _ _ _ ⟨rfl, rfl⟩ ⟨rfl⟩; rfl) rfl
    rw [hacc_pre] at hbob_law
    dsimp only at hbob_law
    obtain ⟨bobSd0, hbob_ev, hbob_sd_eq⟩ := hbob_law
    refine ⟨hp_len .A, hp_len .B,
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .A),
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .B),
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, hpm_ver,
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.2.1 (partyAddress .A) (validCliAddress_of_pair hpair .A) [] nofun,
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.1 (partyAddress .A) (validCliAddress_of_pair hpair .A) [] nofun,
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸ hdvr.2.1 [] nofun,
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.1 [] nofun,
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.2.1 pm.signedPreKeyId [] nofun,
      by rw [hfs0_tree_eq]; exact (ext_spkFileBounded_nil _ _ _).mpr (hspk_b.1 pm.signedPreKeyId),
      by decide, by decide, by decide, by decide, by decide,
      hload', hpeer',
      by rw [synOpkProtocolOps_promoteMatchingBounded]
         exact hlaws.promoteMatchingBounded_nil none hlaws.archiveCurrBounded_none,
      by rw [synOpkProtocolOps_promoteMatch]; exact hlaws.promoteMatch_none _ _, ?_⟩
    have hct1569 : (kyberKey (List.Vector.replicate 1568 0#8)).length = 1569 := by
      rw [kyberKey, List.length_cons, List.Vector.toList_length]
    refine ⟨⟨1#32, djbKey (keyPairOf realPEParams.C spkPriv).publicKey.bytes, spkPriv.toList,
        (List.Vector.replicate 64 0#8).toList, 0#64⟩,
      keyPairOf realCrypto spkPriv,
      ⟨1#32, kyberKey (List.Vector.replicate 1568 0#8)⟩,
      ⟨1#32, kyberKey klrPub, 0x08#8 :: klrSec.toList, (List.Vector.replicate 64 0#8).toList, 0#64⟩,
      klrPub.toList, klrSec.toList, 1#32,
      ⟨⟨1#32, djbKey (keyPairOf realPEParams.C bug04OpkPriv).publicKey.bytes, bug04OpkPriv.toList⟩⟩,
      keyPairOf realCrypto bug04OpkPriv,
      ⟨(keyPairOf realCrypto meB.idPriv).publicKey⟩,
      (keyPairOf realCrypto meB.idPriv).privateKey,
      bobSd0, meB.regId, bug04Pt, sd'', [],
      [(decimalBytes 1 ++ baseKeysSuffixBytes,
        CryptoVerification.SignalSession.baseKeysBytes (seen' ++ [(1#32, bug04BasePub.bytes)]))],
      encodeRecordUnderExtras (fun _ => xB') gB',
      ?_, ?_, hpm_kyb,
      by change (kyberKey (List.Vector.replicate 1568 0#8)).length < 2 ^ 58; rw [hct1569]; omega,
      by change (kyberKey (List.Vector.replicate 1568 0#8)).length ≤ MAX_MALLOC_REQ; rw [hct1569]; omega,
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.2.2.2.1 1#32 [] nofun,
      by rw [hfs0_tree_eq]; exact (ext_spkFileBounded_nil _ _ _).mpr (hspk_b.2.1 1#32 [] nofun),
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.2.2.2.2.1 1#32 [] nofun,
      by rw [hfs0_tree_eq]; exact (ext_spkFileBounded_nil _ _ _).mpr (hspk_b.2.2 1#32 [] rfl),
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.2.2.2.2.2 1#32 [] nofun,
      ?_, ?_, bug04KlrSec_terminates, hpm_opk,
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.2.2.1 1#32 [] nofun,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hser_bnd, hrec_enc⟩
    · rw [hfs0_tree_eq, hpm_spk]; exact hstores.2.2.2.2.1 1#32
    · exact curveKeyPairDecode_keyPairOf_local spkPriv (by decide)
    · rw [hfs0_tree_eq]; exact hstores.2.2.2.2.2.2 1#32
    · exact kemKeyPairOpt_kyberKey_local klrPub klrSec
    · rw [hfs0_tree_eq]; exact hstores.2.2.2.2.2.1 1#32
    · change (curveKeyPairDecode
        (djbKey (keyPairOf realCrypto bug04OpkPriv).publicKey.bytes) bug04OpkPriv.toList).toOption = _
      rw [curveKeyPairDecode_keyPairOf_local bug04OpkPriv (by decide)]; rfl
    · rw [hfs0_tree_eq]; exact hstores.2.1
    · dsimp only [rName, lName]
      rw [synOpkProtocolOps_bobEval, hpm_ik, hpm_bk]
      have hsame := LibsignalBinary.Proofs.Cli.MainBridge2.isSameAccountBool_validPair hpair .B
        ⟨(keyPairOf realCrypto meB.idPriv).publicKey⟩ ⟨⟨bug04PreMsg.idPub⟩⟩
      change cliProtocolOps.bobEval _ _ _ _ _ _ _ _ _
        (isSameAccountBool ⟨(keyPairOf realCrypto meB.idPriv).publicKey⟩
          (bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B) .B).name)
          ⟨⟨bug04PreMsg.idPub⟩⟩
          (bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B) CryptoGames.Party.B.other).name)) _ = _
      rw [hsame]
      exact hbob_ev
    · rw [hfs0_tree_eq]; exact hstores.2.2.1
    · rw [hpm_reg, hbob_sd_eq, hpm_msg]
      have hv : (ProtoSessionData.ofSession (pqSessionOf (responderRecordExtras meB bug04PreMsg)
          { party := .B,
            session := initializeRecipientSession (pqxdhSpqrSession realPEParams)
              ⟨(keyPairOf realCrypto meB.idPriv).publicKey⟩ ⟨⟨bug04PreMsg.idPub⟩⟩
              (keyPairOf realCrypto bug04KSec.spkPriv)
              (bytesToKey32 (ofU8 bug04Dk.rootKey)) (bytesToKey32 (ofU8 bug04Dk.chainKey))
              (bytesToKey32 (ofU8 bug04Dk.pqrKey)),
            epoch := 1, chainEpochs := [1] })).sessionVersion = currentVersion.zeroExtend 32 := rfl
      have hmv : bug04Sm.messageVersion = currentVersion := rfl
      rw [hv, hmv]; decide
    · rw [hpm_reg, hbob_sd_eq]; exact hstr
    · rw [hpm_reg, hbob_sd_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ⟨_, rfl⟩, rfl, rfl, rfl⟩
      · intro h0; have := congrArg List.length h0
        simp [ProtoSessionData.ofSession, pqSessionOf, initializeRecipientSession,
          SessionState.setSenderChain, SessionState.new, IdentityKey.serialize,
          PublicKey.serialize] at this
      · intro h0; have := congrArg List.length h0
        simp [ProtoSessionData.ofSession, pqSessionOf, initializeRecipientSession,
          SessionState.setSenderChain, SessionState.new, IdentityKey.serialize,
          PublicKey.serialize] at this
      · intro h0; have := congrArg List.length h0
        simp [ProtoSessionData.ofSession, pqSessionOf, initializeRecipientSession,
          SessionState.setSenderChain, SessionState.new, keyToBytes32] at this
      · intro h0; have := congrArg List.length h0
        simp [ProtoSessionData.ofSession, pqSessionOf, initializeRecipientSession,
          SessionState.setSenderChain, SessionState.new, responderRecordExtras, djbKey] at this
      · exact BugInjection.Proofs.Computational.SynOpk.SpqrRecvGt.spqrV1Init_ne_nil
          realPEParams.C.F realPEParams.Q.K .b2a (bytesToKey32 (ofU8 bug04Dk.pqrKey))
    · rw [hpm_reg, hbob_sd_eq]; exact htd_eval
    · rw [hpm_spk]; exact hmk_res
  have hev_pk : bug04DecPrekeyEval fs0.entries pm rName rDev lName lDev [] [] [] [] [] [] []
      (keyToBytes32 0#256) =
      .ok (bug04Pt, [], [(rName, pm.identityKey.publicKey.serialize)], [],
        [(decimalBytes 1 ++ baseKeysSuffixBytes,
          CryptoVerification.SignalSession.baseKeysBytes (seen' ++ [(1#32, bug04BasePub.bytes)]))],
        [],
        [(addressTextBytes rName rDev, encodeRecordUnderExtras (fun _ => xB') gB')]) :=
    bug04DecPrekeyEval_ok_of hproc_res' htd_eval hmk_res hrec_enc
  set mNoOpk : PreKeyMessageFields := { bug04PreMsg with opkId := none }
  have hmk_noOpk_eq : markKyberUsed bug04StB mNoOpk = markKyberUsed bug04StB bug04PreMsg :=
    (fun (st : PqParty) (m : PreKeyMessageFields) =>
      (rfl : markKyberUsed st { m with opkId := none } = markKyberUsed st m))
      bug04StB bug04PreMsg
  have hmk_noOpk : markKyberUsed bug04StB mNoOpk = some stB1 := by
    rw [hmk_noOpk_eq]; exact hmk_clean
  have hcom_bug := commit_prekey_recv_fsView_for (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bug04StB) (st1 := stB1)
    (coins := keyToBytes32 0#256) (stdin := wirePrekey :: bug04PreMsg.bytes)
    (m := mNoOpk) (cOt := [])
    (cLr := [(decimalBytes 1 ++ baseKeysSuffixBytes,
      CryptoVerification.SignalSession.baseKeysBytes (seen' ++ [(1#32, bug04BasePub.bytes)]))])
    (idA := pm.identityKey) (x' := xB') (g' := gB')
    (serBs := encodeRecordUnderExtras (fun _ => xB') gB')
    hpair hdom hmk_noOpk
    (Or.inr ⟨hnot_ot, klr', seen', hlr_eq, hcap_seen, hnot_mem, rfl⟩)
    nofun
    (by unfold FS_SAFE_MAX_FILESIZE; omega)
  have hrun_dom : cliRunDom bug04Hops fs0.tree (cmdToCallVal cmd rName rDev) {}
      (cmdEffInput cmd (wirePrekey :: bug04PreMsg.bytes)) (keyToBytes32 0#256) := by
    dsimp only [cliRunDom, cmdToCallVal, cmdEffInput, cmd, wirePrekey, bug04Hops, mkSynOpkHops]
    rw [show fs0.tree.entries = fs0.entries from rfl, hres_own]
    refine ⟨by rw [hfs0_tree_eq]; exact hdvr.1 [] nofun, fun pm' hpm' => ?_⟩
    rw [hparse] at hpm'; injection hpm' with hEq; subst hEq; exact hdom_pk
  have hrun_ev : cliRunEval bug04Hops fs0.entries (cmdToCallVal cmd rName rDev) {}
      (cmdEffInput cmd (wirePrekey :: bug04PreMsg.bytes)) (keyToBytes32 0#256) =
      .ok ({ identityOwn := [], identityPeers := [(rName, pm.identityKey.publicKey.serialize)],
             signed := [], kyberOneTime := [],
             kyberLastResort := [(decimalBytes 1 ++ baseKeysSuffixBytes,
               CryptoVerification.SignalSession.baseKeysBytes (seen' ++ [(1#32, bug04BasePub.bytes)]))],
             oneTime := [],
             sessions := [(addressTextBytes rName rDev, encodeRecordUnderExtras (fun _ => xB') gB')],
             pubDir := [] }, bug04Pt) := by
    dsimp only [cliRunEval, cmdToCallVal, cmdEffInput, cmd, wirePrekey, bug04Hops, mkSynOpkHops]
    rw [hres_own]; dsimp only
    change (match CryptoVerification.SignalSession.Cli.RunProofs.Pksm.pksmParse bug04PreMsg.bytes
      with | none => HrmEval.err | some pm => _) = _
    rw [hparse]; dsimp only; rw [hev_pk]
  have hfile_cap : FILE_CAP = 2097152 := rfl
  have hstdin_cap : LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP = stdinCapBytes := rfl
  obtain ⟨hpre, hev⟩ := cliExec_valid_of_run
    (rd := cliRunDom bug04Hops) (re := cliRunEval bug04Hops)
    cmd (partyAddress .A) fs0 (keyToBytes32 0#256) (wirePrekey :: bug04PreMsg.bytes)
    (validCliAddress_of_pair hpair .A) rfl
    (by simp [keyToBytes32, hfile_cap])
    (by dsimp only [cmdWithinStdinCap, cmd]; rw [hstdin_cap]; exact decide_eq_true hcap)
    (by simp [cmd, cmdIsSend])
    hrun_dom
    (fun st' out hok => by
      rw [hrun_ev] at hok; injection hok with hp'; rcases Prod.mk.inj hp' with ⟨rfl, _⟩
      rw [hfs0_tree_eq]; exact hcom_bug.1)
  refine ⟨hpre, ?_⟩
  have hclean_model : pqRecvPrekeyModel dummyUnreachedPrims realPEParams bug04StB bug04PreMsg 0#256 =
      some (some ({ removeOpk stB1 bug04PreMsg with peerId := some idAKey, session := some (xB', gB') },
        bug04Pt)) := by
    unfold pqRecvPrekeyModel
    rw [bug04Sm_tryFrom]
    dsimp only
    rw [show (⟨⟨bug04PreMsg.idPub⟩⟩ : IdentityKey) = idAKey from rfl]
    have htr : bug04StB.trusts idAKey = true := rfl
    rw [htr]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show bug04StB.session = none from rfl]
    dsimp only
    rw [hpk_named]
    dsimp only
    rw [show bug04StB.party = .B from rfl, show bug04StB.me = meB from rfl, hrecv_st]
    dsimp only
    rw [hmk_clean]
  rw [hev, hrun_ev, hclean_model]
  dsimp only [pqxdhExpectedOutcome]
  intro hEq
  injection hEq with _ _ hfs_eq
  have hpt_eq := congrFun hfs_eq (oneTimePreKeyFile 1#32)
  let stBug : LibsignalBinary.Proofs.Cli.ExtDepsTypes.StoresState :=
    { identityOwn := [], identityPeers := [(rName, pm.identityKey.publicKey.serialize)],
      signed := [], kyberOneTime := [],
      kyberLastResort := [(decimalBytes 1 ++ baseKeysSuffixBytes,
        CryptoVerification.SignalSession.baseKeysBytes (seen' ++ [(1#32, bug04BasePub.bytes)]))],
      oneTime := [],
      sessions := [(addressTextBytes rName rDev, encodeRecordUnderExtras (fun _ => xB') gB')],
      pubDir := [] }
  have hbug_fs : fsView { fs0 with tree :=
      LibsignalBinary.Proofs.Cli.MainExecDefs.commitStoresTree fs0.tree stBug }
      (oneTimePreKeyFile 1#32) =
      filesOf (bug04RecvInp.files ++
        LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor realPEParams
          (partyAddress .A) (partyAddress .B)
          { stB1 with peerId := some pm.identityKey, session := some (xB', gB') })
        (oneTimePreKeyFile 1#32) := by
    have hfe := congrFun (hcom_bug.2.2.2 rfl) (oneTimePreKeyFile 1#32)
    have hinp_eq : pqInputsFor realPEParams (partyAddress .A) (partyAddress .B) bug04StB cmd []
        (keyToBytes32 0#256) (wirePrekey :: bug04PreMsg.bytes) = bug04RecvInp := by
      dsimp only [bug04RecvInp, cmd]
      rw [← pqRecvInputsFor_partyAddress]
      rfl
    have hcmd_eq : Cmd.recv (addrOfParty (partyAddress .A) (partyAddress .B) bug04StB.party.other) =
        cmd := rfl
    have hrem_noop : removeOpk stB1 mNoOpk = stB1 :=
      (fun (st : PqParty) (m : PreKeyMessageFields) =>
        (rfl : removeOpk st { m with opkId := none } = st))
        stB1 bug04PreMsg
    rw [hcmd_eq, hinp_eq, hrem_noop] at hfe
    exact hfe
  rw [hbug_fs] at hpt_eq
  have hflat_inp : LibsignalBinary.Proofs.Cli.MainBridge1.FlatTwoTierFiles bug04RecvInp.files := by
    dsimp only [bug04RecvInp]; rw [← pqRecvInputsFor_partyAddress]
    exact flatTwoTierFiles_pqInputsFor realPEParams hpair bug04StB cmd (fun _ h => by cases h) _ []
  have hflat_bug := flatTwoTierFiles_append hflat_inp
    (LibsignalBinary.Proofs.Cli.MainBridge2.flatTwoTierFiles_encodeDirFor realPEParams hpair
      { stB1 with peerId := some pm.identityKey, session := some (xB', gB') })
  have hflat_clean := flatTwoTierFiles_append hflat_inp
    (LibsignalBinary.Proofs.Cli.MainBridge2.flatTwoTierFiles_encodeDirFor realPEParams hpair
      { removeOpk stB1 bug04PreMsg with peerId := some idAKey, session := some (xB', gB') })
  have hclean_enc : encodeDir realPEParams
      { removeOpk stB1 bug04PreMsg with peerId := some idAKey, session := some (xB', gB') } =
      LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor realPEParams
        (partyAddress .A) (partyAddress .B)
        { removeOpk stB1 bug04PreMsg with peerId := some idAKey, session := some (xB', gB') } :=
    (LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor_partyAddress realPEParams _).symm
  rw [hclean_enc, filesOf_eq_of_flat hflat_bug, filesOf_eq_of_flat hflat_clean] at hpt_eq
  have hnorm_opk : Arm64.normalizePath (oneTimePreKeyFile 1#32) =
      ["one-time-pre-keys", toString (1#32 : BitVec 32).toNat] := normalizePath_opk1
  have hns : ["one-time-pre-keys", toString (1#32 : BitVec 32).toNat] ∉
      CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath := by
    intro hmem
    simp only [CryptoVerification.SignalSession.stdioPaths, List.map, List.mem_cons,
      List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | h1 | h1 <;>
      (have hlen := congrArg List.length h1; revert hlen; decide)
  have hfq : LibsignalBinary.Proofs.Cli.MainBridge1.isFileQueryPathB
      ["one-time-pre-keys", toString (1#32 : BitVec 32).toNat] = true :=
    (LibsignalBinary.Proofs.Cli.MainBridge1.isFileQueryPathB_iff _).mpr
      ⟨by simp, fun _ _ he => by simp at he, fun _ he => by injection he with h1 _; revert h1; decide⟩
  rw [hnorm_opk] at hpt_eq
  simp only [hns, ↓reduceIte, hfq, revLookup_append] at hpt_eq
  have hrev_bug : revLookup (LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor realPEParams
      (partyAddress .A) (partyAddress .B)
      { stB1 with peerId := some pm.identityKey, session := some (xB', gB') })
      ["one-time-pre-keys", toString (1#32 : BitVec 32).toNat] =
      some (oneTimeRecordBytes realPEParams.C 1#32 bug04OpkPriv) :=
    revLookup_encodeDirFor_opk1 realPEParams (partyAddress .A) (partyAddress .B) _
      (some bug04OpkPriv) bug04KlrRec [(1#32, bug04BasePub.bytes)] rfl rfl rfl
  have hrev_clean : revLookup (LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor realPEParams
      (partyAddress .A) (partyAddress .B)
      { removeOpk stB1 bug04PreMsg with peerId := some idAKey, session := some (xB', gB') })
      ["one-time-pre-keys", toString (1#32 : BitVec 32).toNat] = some [] :=
    revLookup_encodeDirFor_opk1 realPEParams (partyAddress .A) (partyAddress .B) _
      none bug04KlrRec [(1#32, bug04BasePub.bytes)]
      (by
        unfold removeOpk
        have hopk_id : bug04PreMsg.opkId = some 1#32 := rfl
        have hst1_ot : stB1.oneTime = [(1#32, some bug04OpkPriv)] := rfl
        rw [hopk_id, hst1_ot]
        simp only [List.map, ↓reduceIte])
      rfl rfl
  rw [hrev_bug, hrev_clean] at hpt_eq
  simp only [Option.some_or, Option.some.injEq] at hpt_eq
  exact oneTimeRecordBytes_ne_nil hpt_eq

end BugInjection.Proofs.Computational.SynOpk.Bug04Witness
