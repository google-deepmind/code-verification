/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.SynOpk.PromotedFixture
public import BugInjection.Proofs.Computational.SynOpk.Ops
public import BugInjection.Proofs.Computational.SynOpk.RecvRefute
public import LibsignalBinary.Proofs.Cli.LinkPureLaws -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.MainBridge3

/-!
# Image-Free Computational Witness for `Synthetic/Bug07` (`synthetic-implicit-reject-mac`)

Uses `PromotedFixture.stA1` (`party = .A`, `peerId = some idBKey`, `session = some (xA, gA)`)
and a promoted-session `PreKeyMessageFields` (`bug07PreMsg`) whose inner `SignalMessage` has
`senderRatchetKey = spkPubB`, `counter = 25001#32` (`> maxForwardJumps = 25000`), and
`pqRatchet = spqrGtMsg`.
- Clean `pqRecvPrekeyModel`: `consumeMessageKey` throws `.invalidMessage .preKey .tooFarInFuture`,
  so `pqxdhExpectedOutcome` is `.exited 1 [] _`.
- Mutant `Synthetic/Bug07` (`.unwrap_or_default()`): swallows the `try_decrypt_from_record` error,
  saves identity, stores the unchanged session, and returns `.exited 0 [] _`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.SynOpk.Bug07Witness

attribute [local irreducible] CryptoVerification.LibsignalSpqrV1.sha256Compress
  CryptoGames.AES256.aes256Enc CryptoGames.AES256.aes256Dec
  CryptoGames.RFC7748.x25519Ref CryptoGames.RFC7748.x25519PubFromSecretRef
  CryptoGames.MLKEM.kyber1024EncapsVec CryptoGames.MLKEM.kyber1024DecapsVec

open Arm64 (FS_SAFE_MAX_FILESIZE FsEntry FsPath FsTree)
open Arm64.Process (bytesOfString initFsState)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  RatchetState SessionState SignalMessage TripleRatchet currentVersion
)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalTripleRatchetRepr (serviceIdParse uuidTryParse)
open CryptoVerification.E2E (PreKeyMessageFields wirePrekey)
open CryptoVerification.SignalSession (
  Cmd Inputs PqSessionMatches cliProcessInputs partyAddress pqRecvInputs pqRecvPrekeyModel
  pqxdhExpectedOutcome realCrypto realPEParams realPqxdhPrims stdinCapBytes
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor pqInputsFor pqRecvInputsFor pqRecvInputsFor_partyAddress
  pqxdhPartyInSpecDomainFor_partyAddress_iff validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  DirValidRead dirGetOpt dirUpsert evalLoadSession evalPeerIdentity identitiesDirBytes
  sessionsDirBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (addressTextBytes)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (SessionTargetReady)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (evalTryDecryptWithState)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.MainBridge2 (serviceIdParse_validCliName validCliAddress_of_pair)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  dirValidRead_pqInputsFor reachPqFor_encodeRecord_le_1209331_of_eq
  sessionDataBounded_of_parts sessionDataParts_reachPqFor
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  commit_peer_session_fsView_for evalLoadSession_pqInputsFor ext_dirValidRead_nil
  pksmParse_bounds pksmParse_canonical_bytes sessMatchesPm_iff_pqSessionMatches
  storesEval_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval cliExecPre cliExec_valid_of_run cmdEffInput cmdIsSend cmdToCallVal
  cmdWithinStdinCap reachPqFor_senderChainClamped sessDeserBounded_pqInputsFor
  sessionTargetReady_of_reachPqFor signalMessage_new_len_le
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)
open BugInjection.Proofs.Computational.SynOpk.RecvRefute (dummyUnreachedPrims)
open BugInjection.Proofs.Computational.SynOpk.SpqrRecvGt (spqrGtMsg)
open BugInjection.Proofs.Computational.SynOpk.PromotedFixture (
  bundleB gA idAKey idBKey init_spec spkPubB stA1 stA1_in_domain stA1_pqSessionMatches_of_baseKey
  stA1_reachable xA
)
open BugInjection.Proofs.Computational.SynOpk.Ops (
  mkSynOpkHops preKeyMessageFields_bytes_length_le sessionTargetReady_to_synOpk
  signalMessage_new_serialized_len_le signalMessage_tryFrom_new_short spqrRecvGtDom
  synOpkProtocolOps
)

/-! ## 1. Narrow Mutated `decrypt_prekey` Domain & Evaluator for `Synthetic/Bug07` -/

/-- Narrow precondition for `Synthetic/Bug07`'s mutated `message_decrypt_prekey::{closure#0}`:
a loaded promoted session where `is_trusted_identity`, `promote_matching_session`,
`remote_identity_key`, and session version all pass, `try_decrypt_with_state` returns `.err`,
and `store_session` succeeds on the unchanged session record. -/
@[expose] def bug07DecPrekeyDom
    (tree : FsTree) (pm : PreKeySignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (_chIdOwn chIdPeers _chSpk _chKpkOt _chKpkLr _chOpk chSess : DirChanges)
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
  DirValidRead tree sessionsDirBytes chSess (addressTextBytes rName rDev) ∧
  DirValidRead tree identitiesDirBytes chIdPeers rName ∧
  chIdPeers.length ≤ 64 ∧
  chSess.length ≤ 64 ∧
  (∃ bs, dirGetOpt tree.entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs ∧
    bs ≠ [] ∧ cliStoresSpqrOps.sessDeserBounded bs) ∧
  (∃ sd serBs,
    evalLoadSession cliStoresSpqrOps.sessDec tree.entries chSess rName rDev = some (some ([], some sd)) ∧
    evalPeerIdentity tree.entries chIdPeers rName = some (some pm.identityKey) ∧
    synOpkProtocolOps.promoteMatchingBounded [] (some sd) ∧
    synOpkProtocolOps.promoteMatch [] (some sd) pm.messageVersion.toNat pm.baseKey.serialize =
      some (true, [], some sd) ∧
    sd.remoteIdentityPublic = pm.identityKey.serialize ∧
    (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) =
      pm.message.messageVersion.zeroExtend 32 ∧
    SessionTargetReady realCrypto.F realPqxdhPrims.K synOpkProtocolOps sd pm
      rName rDev lName lDev tape ∧
    BugInjection.Proofs.Computational.SynOpk.MdpCommon.PromotedCloneShape sd ∧
    evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synOpkProtocolOps
      sd pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape = .err ∧
    cliStoresSpqrOps.sessSerBounded [] (some sd) ∧
    cliStoresSpqrOps.sessEnc [] (some sd) = some serBs)

/-- Pure evaluator matching `Synthetic/Bug07`'s `.unwrap_or_default()` branch on `bug07DecPrekeyDom`:
returns empty plaintext `[]`, saves `pm.identityKey`, leaves pre-key dirs untouched, and stores the
unchanged loaded session record. -/
@[expose] noncomputable def bug07DecPrekeyEval
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (_lName : List (BitVec 8)) (_lDev : BitVec 8)
    (chIdOwn chIdPeers _chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (_tape : List (BitVec 8)) :
    HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges × DirChanges × DirChanges × DirChanges) :=
  match evalLoadSession cliStoresSpqrOps.sessDec entries chSess rName rDev with
  | some (some ([], some sd)) =>
    match cliStoresSpqrOps.sessEnc [] (some sd) with
    | some serBs =>
      .ok ([], chIdOwn, dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize,
        chKpkOt, chKpkLr, chOpk, dirUpsert chSess (addressTextBytes rName rDev) serBs)
    | none => .err
  | _ => .err

/-- Whole-CLI HRM model operations for `Synthetic/Bug07`. -/
@[expose] noncomputable def bug07Hops : CliHrmModelOps :=
  mkSynOpkHops bug07DecPrekeyDom bug07DecPrekeyEval

/-! ## 2. Concrete Witness Message (`counter = 25001 > 25000`) & Separation Proof -/

/-- Inner `SignalMessage` targeting `spkPubB` (existing receiver chain at index `0`) with
`counter = 25001#32` (`> maxForwardJumps = 25000`) and `pqRatchet = spqrGtMsg`. -/
@[expose] noncomputable def bug07Sm : SignalMessage :=
  SignalMessage.new realCrypto.F protoSignalCodec currentVersion 0#256 none
    spkPubB 25001#32 0#32 [] idBKey idAKey spqrGtMsg

/-- Outer `PreKeyMessageFields` matching `stA1`'s active session `baseKey` and `idBKey`. -/
@[expose] noncomputable def bug07PreMsg : PreKeyMessageFields :=
  { regId := 2#32
    opkId := none
    spkId := 1#32
    kpkId := 1#32
    kyberCt := List.Vector.replicate 1568 0#8
    baseKey := xA.pending.baseKey.bytes
    idPub := bundleB.idPub
    inner := bug07Sm.serialized }

/-- CLI `recv` inputs for `stA1` receiving `wirePrekey :: bug07PreMsg.bytes` with `rc = 0#256`. -/
@[expose] noncomputable def bug07RecvInp : Inputs :=
  pqRecvInputs realPEParams stA1 (wirePrekey :: bug07PreMsg.bytes) 0#256

theorem bug07Sm_tryFrom :
    SignalMessage.tryFrom protoSignalCodec bug07PreMsg.inner = .ok bug07Sm :=
  signalMessage_tryFrom_new_short realCrypto.F 0#256 none spkPubB 25001#32 0#32 []
    idBKey idAKey spqrGtMsg (by decide) (fun _ h => nomatch h) (by decide)

theorem bug07Sm_serialized_len_le : bug07Sm.serialized.length ≤ 512 :=
  signalMessage_new_serialized_len_le (by decide) (by decide) (fun _ h => nomatch h)

theorem bug07PreMsg_inner_bound : bug07PreMsg.inner.length + 2048 < 2 ^ 32 := by
  have h := bug07Sm_serialized_len_le
  dsimp only [bug07PreMsg]
  omega

theorem bug07PreMsg_stdin_cap : (wirePrekey :: bug07PreMsg.bytes).length ≤ stdinCapBytes :=
  preKeyMessageFields_bytes_length_le bug07PreMsg (Nat.le_trans bug07Sm_serialized_len_le (by decide))

theorem bug07PreMsg_matches :
    ∀ x g, stA1.session = some (x, g) → PqSessionMatches x g bug07PreMsg :=
  stA1_pqSessionMatches_of_baseKey bug07PreMsg rfl

private theorem bug07_consumeMk_err (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
    (ck0 pqr0 : BitVec 256) (ephA : CryptoGames.LibsignalSession.KeyPair) :
    let s := (((SessionState.new currentVersion idAKey idBKey pA.1
      ((CryptoVerification.E2E.pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
      spkPubB ⟨ck0, 0#32⟩).setSenderChain ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage
    let tr : TripleRatchet (List (BitVec 8)) :=
      ⟨⟨s.rootKey, s.senderChain, s.receiverChains, s.previousCounter, 25000⟩,
        s.pqRatchetState, s.localIdentity, idBKey⟩
    tr.ratchet.findReceiverChainKey spkPubB = .ok (some ⟨ck0, 0#32⟩) ∧
    (RatchetState.consumeMessageKey realCrypto.F spkPubB ⟨ck0, 0#32⟩ 25001#32 .preKey tr.ratchet).1 =
      .error (.invalidMessage .preKey .tooFarInFuture) := by
  intro s tr
  have hfind : tr.ratchet.findReceiverChainKey spkPubB = .ok (some ⟨ck0, 0#32⟩) := by
    simp [tr, s, RatchetState.findReceiverChainKey, RatchetState.findReceiverChainIndex,
      CryptoGames.LibsignalSession.maxReceiverChains, SessionState.addReceiverChain,
      SessionState.setSenderChain, SessionState.setUnacknowledgedPreKeyMessage, SessionState.new]
  refine ⟨hfind, ?_⟩
  have hlt : ¬ ((25001#32 : BitVec 32) < 0#32) := by decide
  have hgt : (25000 : Nat) < ((25001#32 : BitVec 32) - 0#32).toNat := by decide
  unfold RatchetState.consumeMessageKey
  simp only [hlt, ↓reduceIte]
  change (CryptoGames.LibsignalSession.Mut.exec
    (do
      let s0 ← get
      if s0.maxForwardJumps < (25001#32 - 0#32).toNat then
        throw (.invalidMessage .preKey .tooFarInFuture)
      else
        let ck ← RatchetState.advanceChain realCrypto.F spkPubB 25001#32
          (25001#32 - 0#32).toNat ⟨ck0, 0#32⟩
        RatchetState.setReceiverChainKey spkPubB (← CryptoGames.LibsignalSession.liftE (ck.nextChainKey realCrypto.F))
        return ck.messageKeys realCrypto.F) tr.ratchet).1 = _
  have hm : tr.ratchet.maxForwardJumps = 25000 := rfl
  rw [LibsignalBinary.Proofs.Cli.MainBridge5.mut_exec_bind]
  change (CryptoGames.LibsignalSession.Mut.exec
    (if tr.ratchet.maxForwardJumps < (25001#32 - 0#32).toNat then
      throw (.invalidMessage .preKey .tooFarInFuture)
    else _) tr.ratchet).1 = _
  simp only [hm, hgt, ↓reduceIte]
  rfl

/-- Clean `pqRecvPrekeyModel` rejects `bug07PreMsg` (`some none`), so `pqxdhExpectedOutcome`
is `.exited 1 [] _`. -/
theorem bug07_clean_model_none :
    pqRecvPrekeyModel dummyUnreachedPrims realPEParams stA1 bug07PreMsg 0#256 = some none := by
  obtain ⟨pA, ck0, pqr0, ephA, _, _, _, _, hsess⟩ := init_spec
  obtain ⟨hfind, hcmk⟩ := bug07_consumeMk_err pA ck0 pqr0 ephA
  have hmatch : PqSessionMatches xA gA bug07PreMsg := bug07PreMsg_matches xA gA rfl
  have htrust : stA1.trusts idBKey = true := by
    simp [stA1, CryptoVerification.SignalSession.PqParty.trusts]
  have hrem : gA.session.remoteIdentity = some idBKey := by rw [hsess]; rfl
  have hfrom : CryptoGames.LibsignalSession.Mut.exec TripleRatchet.fromSessionState gA.session =
      (.ok ⟨⟨gA.session.rootKey, gA.session.senderChain, gA.session.receiverChains,
          gA.session.previousCounter, 25000⟩,
        gA.session.pqRatchetState, gA.session.localIdentity, idBKey⟩,
       { gA.session with receiverChains := [], pqRatchetState := [] }) := by
    rw [hsess]; rfl
  have htd : (SessionState.tryDecryptFromRecord realPEParams.C
      (CryptoVerification.E2E.pqxdhSpqrSession realPEParams)
      ((CryptoVerification.E2E.pqxdhSessionParams realPEParams).expectedAddrs gA.party)
      bug07Sm .preKey 0#256 gA.session).1 =
      .error (SessionState.recordError .preKey (.invalidMessage .preKey .tooFarInFuture)) := by
    unfold SessionState.tryDecryptFromRecord SessionState.tryDecryptWithState
    have hveq : ¬ (gA.session.version.toNat ≠ bug07Sm.messageVersion.toNat) := by
      have hv : gA.session.version = currentVersion.zeroExtend 32 := by rw [hsess]; rfl
      rw [hv]; decide
    simp only [hveq, ↓reduceIte]
    rw [LibsignalBinary.Proofs.Cli.MainBridge5.mut_exec_bind, hfrom]
    dsimp only
    rw [LibsignalBinary.Proofs.Cli.MainBridge5.mut_exec_bind]
    have hfind' : (⟨gA.session.rootKey, gA.session.senderChain, gA.session.receiverChains,
        gA.session.previousCounter, 25000⟩ : RatchetState).findReceiverChainKey spkPubB =
        .ok (some ⟨ck0, 0#32⟩) := by rw [hsess]; exact hfind
    have hcmk' : (RatchetState.consumeMessageKey realCrypto.F spkPubB ⟨ck0, 0#32⟩ 25001#32 .preKey
        ⟨gA.session.rootKey, gA.session.senderChain, gA.session.receiverChains,
          gA.session.previousCounter, 25000⟩).1 =
        .error (.invalidMessage .preKey .tooFarInFuture) := by rw [hsess]; exact hcmk
    have hsrk : bug07Sm.senderRatchetKey = spkPubB := rfl
    have hctr : bug07Sm.counter = 25001#32 := rfl
    have hget : ∀ (s : RatchetState),
        CryptoGames.LibsignalSession.Mut.exec
          (get : CryptoGames.LibsignalSession.Mut RatchetState RatchetState) s =
          (.ok s, s) := fun _ => rfl
    have hpure : ∀ {β : Type} (x : β) (s : RatchetState),
        CryptoGames.LibsignalSession.Mut.exec
          (pure x : CryptoGames.LibsignalSession.Mut RatchetState β) s =
          (.ok x, s) := fun _ _ => rfl
    have htr_dec : (CryptoGames.LibsignalSession.Mut.exec
        (TripleRatchet.decrypt realPEParams.C (CryptoVerification.E2E.pqxdhSpqrSession realPEParams)
          ((CryptoVerification.E2E.pqxdhSessionParams realPEParams).expectedAddrs gA.party)
          bug07Sm .preKey 0#256)
        ⟨⟨gA.session.rootKey, gA.session.senderChain, gA.session.receiverChains,
            gA.session.previousCounter, 25000⟩,
          gA.session.pqRatchetState, gA.session.localIdentity, idBKey⟩).1 =
        .error (.invalidMessage .preKey .tooFarInFuture) := by
      unfold TripleRatchet.decrypt
      rw [hsrk, hctr, LibsignalBinary.Proofs.Cli.MainBridge5.mut_exec_bind,
        LibsignalBinary.Proofs.Cli.MainBridge5.mut_exec_onRatchet]
      unfold RatchetState.ensureReceiverChain
      rw [LibsignalBinary.Proofs.Cli.MainBridge5.mut_exec_bind, hget]
      dsimp only
      rw [LibsignalBinary.Proofs.Cli.MainBridge5.mut_exec_bind,
        LibsignalBinary.Proofs.Cli.MainBridge5.mut_exec_liftE, hfind']
      dsimp only
      rw [hpure]
      dsimp only
      rw [LibsignalBinary.Proofs.Cli.MainBridge5.mut_exec_bind,
        LibsignalBinary.Proofs.Cli.MainBridge5.mut_exec_onRatchet]
      dsimp only
      rcases hmk_eq : CryptoGames.LibsignalSession.Mut.exec
        (RatchetState.consumeMessageKey realPEParams.C.F spkPubB ⟨ck0, 0#32⟩ 25001#32 .preKey)
        ⟨gA.session.rootKey, gA.session.senderChain, gA.session.receiverChains,
          gA.session.previousCounter, 25000⟩ with ⟨r, rs'⟩
      have hcmk'' : (CryptoGames.LibsignalSession.Mut.exec
          (RatchetState.consumeMessageKey realPEParams.C.F spkPubB ⟨ck0, 0#32⟩ 25001#32 .preKey)
          ⟨gA.session.rootKey, gA.session.senderChain, gA.session.receiverChains,
            gA.session.previousCounter, 25000⟩).1 =
          .error (.invalidMessage .preKey .tooFarInFuture) := hcmk'
      rw [hmk_eq] at hcmk''
      dsimp only at hcmk''
      subst hcmk''
      rfl
    rcases hdec : CryptoGames.LibsignalSession.Mut.exec
        (TripleRatchet.decrypt realPEParams.C (CryptoVerification.E2E.pqxdhSpqrSession realPEParams)
          ((CryptoVerification.E2E.pqxdhSessionParams realPEParams).expectedAddrs gA.party)
          bug07Sm .preKey 0#256)
        ⟨⟨gA.session.rootKey, gA.session.senderChain, gA.session.receiverChains,
            gA.session.previousCounter, 25000⟩,
          gA.session.pqRatchetState, gA.session.localIdentity, idBKey⟩ with ⟨r, tr'⟩
    rw [hdec] at htr_dec
    dsimp only at htr_dec
    subst htr_dec
    dsimp only
    rw [LibsignalBinary.Proofs.Cli.MainBridge5.mut_exec_liftE]
  unfold pqRecvPrekeyModel
  rw [bug07Sm_tryFrom]
  change (if !stA1.trusts idBKey then _ else _) = _
  rw [htrust]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, stA1, hmatch, hrem]
  have hid_eq : (some idBKey = some ⟨⟨bug07PreMsg.idPub⟩⟩) := rfl
  rw [ite_eq_right (fun h => absurd hid_eq h)]
  rcases htd_eq : SessionState.tryDecryptFromRecord realPEParams.C
      (CryptoVerification.E2E.pqxdhSpqrSession realPEParams)
      ((CryptoVerification.E2E.pqxdhSessionParams realPEParams).expectedAddrs gA.party)
      bug07Sm .preKey 0#256 gA.session with ⟨r, s'⟩
  rw [htd_eq] at htd
  dsimp only at htd
  subst htd
  rfl

/-- Main pure witness theorem for `Synthetic/Bug07`:
`cliExecPre` holds for `bug07Hops` on `bug07RecvInp`, and `cliExecEval` returns `.exited 0`
whereas clean `pqxdhExpectedOutcome` returns `.exited 1`. -/
theorem bug07_recv_exec_and_ne :
    let fs0 := initFsState (cliProcessInputs bug07RecvInp)
    let cmd := Cmd.recv (partyAddress .B)
    cliExecPre (cliRunDom bug07Hops) (cliRunEval bug07Hops) cmd fs0.tree
      (keyToBytes32 0#256) (wirePrekey :: bug07PreMsg.bytes) ∧
    cliExecEval (cliRunEval bug07Hops) cmd fs0 (keyToBytes32 0#256)
      (wirePrekey :: bug07PreMsg.bytes) ≠
      pqxdhExpectedOutcome realPEParams bug07RecvInp
        (pqRecvPrekeyModel dummyUnreachedPrims realPEParams stA1 bug07PreMsg 0#256) := by
  intro fs0 cmd
  have hpair := validAddressPair_partyAddress
  have hdom : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A) (partyAddress .B) stA1 :=
    (pqxdhPartyInSpecDomainFor_partyAddress_iff).mpr stA1_in_domain
  have hlaws := cliProtocolFullLawsFor_holds
  obtain ⟨pA, ck0, pqr0, ephA, _, _, _, _, hsess⟩ := init_spec
  obtain ⟨hfind, hcmk⟩ := bug07_consumeMk_err pA ck0 pqr0 ephA
  have hinner_lt64 : bug07PreMsg.inner.length < 2 ^ 64 := by
    have := bug07PreMsg_inner_bound; omega
  obtain ⟨pm, hparse, hpk, hpm_msg, hpm_ser, hpm_ver, _, _, _, _, hpm_bk, hpm_ik⟩ :=
    (pksmParse_canonical_bytes bug07PreMsg hinner_lt64).2 bug07Sm bug07Sm_tryFrom
  obtain ⟨_, _, _, h9, hmsg_lt, hct_lt, hpq_lt, _⟩ := pksmParse_bounds hparse
  have hcap : (wirePrekey :: bug07PreMsg.bytes).length ≤ stdinCapBytes := bug07PreMsg_stdin_cap
  have hfs0_tree_eq : fs0.tree = (initFsState (cliProcessInputs
      (pqInputsFor realPEParams (partyAddress .A) (partyAddress .B) stA1 cmd []
        (keyToBytes32 0#256) (wirePrekey :: bug07PreMsg.bytes)))).tree := by
    dsimp only [fs0, bug07RecvInp, cmd]
    rw [← pqRecvInputsFor_partyAddress]
    rfl
  have hfs0_eq : fs0.entries = (initFsState (cliProcessInputs
      (pqInputsFor realPEParams (partyAddress .A) (partyAddress .B) stA1 cmd []
        (keyToBytes32 0#256) (wirePrekey :: bug07PreMsg.bytes)))).entries :=
    congrArg FsTree.entries hfs0_tree_eq
  set rName := bytesOfString (partyAddress .B).name
  set rDev := BitVec.ofNat 8 (partyAddress .B).device
  set lName := bytesOfString (partyAddress .A).name
  set lDev := BitVec.ofNat 8 (partyAddress .A).device
  set sd : ProtoSessionData := ProtoSessionData.ofSession (pqSessionOf xA gA)
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := stA1) (cmd := cmd) (extra := [])
    (coins := keyToBytes32 0#256) (stdin := wirePrekey :: bug07PreMsg.bytes)
    hpair nofun nofun
  have hstores := storesEval_pqInputsFor hpair hdom (cmd := cmd) (extra := [])
    (coins := keyToBytes32 0#256) (stdin := wirePrekey :: bug07PreMsg.bytes) nofun nofun
  have hload := evalLoadSession_pqInputsFor hlaws hpair hdom (cmd := cmd) (extra := [])
    (coins := keyToBytes32 0#256) (stdin := wirePrekey :: bug07PreMsg.bytes) nofun nofun
  have hres_own : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? fs0.entries [] =
      some (lName, lDev) := by rw [hfs0_eq]; exact hstores.1
  have hpeer : evalPeerIdentity fs0.entries [] rName = some (some pm.identityKey) := by
    rw [hfs0_eq, hpm_ik]; exact hstores.2.2.2.1
  have hload' : evalLoadSession cliStoresSpqrOps.sessDec fs0.entries [] rName rDev =
      some (some ([], some sd)) := by rw [hfs0_eq]; exact hload
  have hrec_len : (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => xA) gA).length ≤
      1209331 := reachPqFor_encodeRecord_le_1209331_of_eq stA1_reachable rfl
  have hrec_enc : cliStoresSpqrOps.sessEnc [] (some sd) =
      some (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => xA) gA) :=
    hlaws.sessEnc_curr stA1_reachable rfl
  have hser_bnd : cliStoresSpqrOps.sessSerBounded [] (some sd) :=
    hlaws.sessSerBounded_of_bounded [] sd (by simp) nofun
      (sessionDataBounded_of_parts (sessionDataParts_reachPqFor stA1_reachable rfl))
  have hdeser_ex : ∃ bs, dirGetOpt fs0.entries sessionsDirBytes [] (addressTextBytes rName rDev) =
      some bs ∧ bs ≠ [] ∧ cliStoresSpqrOps.sessDeserBounded bs := by
    refine ⟨CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => xA) gA, ?_, ?_, ?_⟩
    · rw [hfs0_eq, LibsignalBinary.Proofs.Cli.MainBridge5.ext_dirGetOpt_nil]
      exact (LibsignalBinary.Proofs.Cli.MainBridge3.dirGetOpt_pqInputsFor
        (W := realPEParams) (aA := partyAddress .A) (aB := partyAddress .B) (st := stA1)
        (cmd := cmd) (extra := []) (coins := keyToBytes32 0#256)
        (stdin := wirePrekey :: bug07PreMsg.bytes) hpair hdom nofun nofun).2.2.2.2.1
    · unfold CryptoVerification.E2E.encodeRecordUnderExtras CryptoVerification.E2E.msgField
        CryptoVerification.E2E.lenField
      rw [show CryptoVerification.LibsignalProtoCodec.encodeKey 1 .lengthDelimited = [0x0a#8]
        by decide]
      simp
    · exact hlaws.sessDeserBounded_record stA1_reachable rfl
  have hpm_match : synOpkProtocolOps.promoteMatch [] (some sd) pm.messageVersion.toNat
      pm.baseKey.serialize = some (true, [], some sd) := by
    change LibsignalBinary.Proofs.Cli.LinkBudgets.cliProtocolOps.promoteMatch [] (some sd)
      pm.messageVersion.toNat pm.baseKey.serialize = _
    rw [hlaws.promoteMatch_ofSession pm stA1_reachable rfl]
    have hsm : LibsignalBinary.Proofs.Cli.Spec.SessMatchesPm (pqSessionOf xA gA) pm :=
      (sessMatchesPm_iff_pqSessionMatches xA gA hpk).mpr (bug07PreMsg_matches xA gA rfl)
    simp [hsm, sd]
  have hpm_bnd : synOpkProtocolOps.promoteMatchingBounded [] (some sd) :=
    hlaws.promoteMatchingBounded_nil (some sd)
      (hlaws.archiveCurrBounded_of_bounded sd
        (sessionDataBounded_of_parts (sessionDataParts_reachPqFor stA1_reachable rfl)))
  have hrem_eq : sd.remoteIdentityPublic = pm.identityKey.serialize := by
    rw [hpm_ik]; dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf]
    rw [hsess]; rfl
  have hver_eq : (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) =
      pm.message.messageVersion.zeroExtend 32 := by
    have hsv : sd.sessionVersion = currentVersion.zeroExtend 32 := by
      dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf]
      rw [hsess]; rfl
    rw [hsv, hpm_msg]; rfl
  have hstr_cli := (sessionTargetReady_of_reachPqFor hlaws hpair (st := stA1)
    (body := bug07PreMsg.bytes) (rc := 0#256) stA1_reachable rfl hcap hparse).1
  have hstr : SessionTargetReady realCrypto.F realPqxdhPrims.K synOpkProtocolOps sd pm
      rName rDev lName lDev (keyToBytes32 0#256) :=
    sessionTargetReady_to_synOpk hstr_cli fun selfS tr htr => by
      obtain ⟨_, hpqr, _, _⟩ := hlaws.trExtract_ok xA gA selfS tr htr
      refine ⟨⟨.a2b, pqr0, ?_⟩, ?_⟩
      · rw [hpqr, hsess]; rfl
      · rw [hpm_msg]; rfl
  have htd_err : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synOpkProtocolOps
      sd pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32)
      (keyToBytes32 0#256) = .err := by
    have hself_f : LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalIsSelfSend sd lName rName =
        false := by
      dsimp only [LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalIsSelfSend,
        sd, ProtoSessionData.ofSession, pqSessionOf]
      have hloc : gA.session.localIdentity = idAKey := by rw [hsess]; rfl
      have hrem' : gA.session.remoteIdentity = some idBKey := by rw [hsess]; rfl
      rw [hloc, hrem']
      dsimp only [Option.map, Option.getD]
      rw [LibsignalBinary.Proofs.Cli.MainBridge5.decodeIdentityKey_serialize]
      have hne : idBKey.serialize.isEmpty = false := by
        simp [CryptoGames.LibsignalSession.IdentityKey.serialize,
          CryptoGames.LibsignalSession.PublicKey.serialize]
      simp only [hne, Bool.false_eq_true, ↓reduceIte,
        LibsignalBinary.Proofs.Cli.MainBridge5.decodeIdentityKey_serialize]
      exact LibsignalBinary.Proofs.Cli.MainBridge2.isSameAccountBool_validPair hpair .A idAKey idBKey
    have htr_eq : synOpkProtocolOps.trExtract sd false =
        .ok ⟨⟨gA.session.rootKey, gA.session.senderChain, gA.session.receiverChains,
            gA.session.previousCounter, 25000⟩,
          gA.session.pqRatchetState, gA.session.localIdentity, idBKey⟩ := by
      change LibsignalBinary.Proofs.Cli.LinkBudgets.cliProtocolOps.trExtract sd false = _
      rw [hlaws.trExtract_false xA gA (reachPqFor_senderChainClamped stA1_reachable), hsess]
      rfl
    unfold evalTryDecryptWithState
    rw [hself_f]
    dsimp only
    rw [htr_eq]
    dsimp only
    rw [hpm_msg]
    have hfind' : (⟨gA.session.rootKey, gA.session.senderChain, gA.session.receiverChains,
        gA.session.previousCounter, 25000⟩ : RatchetState).findReceiverChainKey
        bug07Sm.senderRatchetKey = .ok (some ⟨ck0, 0#32⟩) := by
      rw [hsess]; exact hfind
    rw [hfind']
    dsimp only [Except.toOption]
    have hcmk' : (synOpkProtocolOps.consumeMkEval realCrypto.F bug07Sm.senderRatchetKey
        ⟨ck0, 0#32⟩ bug07Sm.counter .preKey
        ⟨gA.session.rootKey, gA.session.senderChain, gA.session.receiverChains,
          gA.session.previousCounter, 25000⟩).1 =
        .error (.invalidMessage .preKey .tooFarInFuture) := by
      change (LibsignalBinary.Proofs.Cli.LinkBudgets.cliProtocolOps.consumeMkEval realCrypto.F
        spkPubB ⟨ck0, 0#32⟩ 25001#32 .preKey _).1 = _
      rw [hlaws.consumeMkEval_eq, hsess]; exact hcmk
    rw [hcmk']
  have hdom_pk : bug07DecPrekeyDom fs0.tree pm rName rDev lName lDev [] [] [] [] [] [] []
      (keyToBytes32 0#256) := by
    have hp_len (Q : CryptoGames.Party) :
        (bytesOfString (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty
          (partyAddress .A) (partyAddress .B) Q).name).length ≤ 8180 := by
      cases Q <;> decide
    have hser_le_cap : pm.serialized.length ≤ stdinCapBytes := by
      rw [hpm_ser]; have := hcap; rw [List.length_cons] at this; omega
    have hcap_val : stdinCapBytes = 1048576 := rfl
    have hmax_req : 1048576 + 4096 ≤ MAX_MALLOC_REQ := by decide
    have hsm_le : pm.message.serialized.length ≤ 512 := by rw [hpm_msg]; exact bug07Sm_serialized_len_le
    have hct_0 : pm.message.ciphertext.length = 0 := by rw [hpm_msg]; rfl
    have hpq_3 : pm.message.pqRatchet.length = 3 := by rw [hpm_msg]; rfl
    refine ⟨hp_len .B, hp_len .A,
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .B),
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .A),
      by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      by decide, by decide, hdeser_ex,
      sd, CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => xA) gA,
      hload', hpeer, hpm_bnd, hpm_match, hrem_eq, hver_eq, hstr,
      BugInjection.Proofs.Computational.SynOpk.PromotedFixture.stA1_promotedCloneShape,
      htd_err, hser_bnd, hrec_enc⟩
  have hev_pk : bug07DecPrekeyEval fs0.entries pm rName rDev lName lDev [] [] [] [] [] [] []
      (keyToBytes32 0#256) =
      .ok ([], [], [(rName, pm.identityKey.publicKey.serialize)], [], [], [],
        [(addressTextBytes rName rDev,
          CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => xA) gA)]) := by
    unfold bug07DecPrekeyEval
    rw [hload']; dsimp only; rw [hrec_enc]; rfl
  have hcom := (commit_peer_session_fsView_for (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := stA1) (cmd := cmd) (extra := [])
    (coins := keyToBytes32 0#256) (stdin := wirePrekey :: bug07PreMsg.bytes)
    hpair nofun nofun pm.identityKey xA gA (by unfold FS_SAFE_MAX_FILESIZE; omega)).1
  have hrun_dom : cliRunDom bug07Hops fs0.tree (cmdToCallVal cmd rName rDev) {}
      (cmdEffInput cmd (wirePrekey :: bug07PreMsg.bytes)) (keyToBytes32 0#256) := by
    dsimp only [cliRunDom, cmdToCallVal, cmdEffInput, cmd, wirePrekey, bug07Hops, mkSynOpkHops]
    rw [show fs0.tree.entries = fs0.entries from rfl, hres_own]
    refine ⟨by rw [hfs0_tree_eq]; exact hdvr.1 [] nofun, fun pm' hpm' => ?_⟩
    rw [hparse] at hpm'; injection hpm' with hEq; subst hEq; exact hdom_pk
  have hrun_ev : cliRunEval bug07Hops fs0.entries (cmdToCallVal cmd rName rDev) {}
      (cmdEffInput cmd (wirePrekey :: bug07PreMsg.bytes)) (keyToBytes32 0#256) =
      .ok ({ identityOwn := [], identityPeers := [(rName, pm.identityKey.publicKey.serialize)],
             signed := [], kyberOneTime := [], kyberLastResort := [], oneTime := [],
             sessions := [(addressTextBytes rName rDev,
               CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => xA) gA)],
             pubDir := [] }, []) := by
    dsimp only [cliRunEval, cmdToCallVal, cmdEffInput, cmd, wirePrekey, bug07Hops, mkSynOpkHops]
    rw [hres_own]; dsimp only
    change (match CryptoVerification.SignalSession.Cli.RunProofs.Pksm.pksmParse bug07PreMsg.bytes
      with | none => HrmEval.err | some pm => _) = _
    rw [hparse]; dsimp only; rw [hev_pk]
  have hfile_cap : FILE_CAP = 2097152 := rfl
  have hstdin_cap : LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP = stdinCapBytes := rfl
  obtain ⟨hpre, hev⟩ := cliExec_valid_of_run
    (rd := cliRunDom bug07Hops) (re := cliRunEval bug07Hops)
    cmd (partyAddress .B) fs0 (keyToBytes32 0#256) (wirePrekey :: bug07PreMsg.bytes)
    (validCliAddress_of_pair hpair .B) rfl
    (by simp [keyToBytes32, hfile_cap])
    (by dsimp only [cmdWithinStdinCap, cmd]; rw [hstdin_cap]; exact decide_eq_true hcap)
    (by simp [cmd, cmdIsSend])
    hrun_dom
    (fun st' out hok => by
      rw [hrun_ev] at hok; injection hok with hp'; rcases Prod.mk.inj hp' with ⟨rfl, _⟩
      rw [hfs0_tree_eq]; exact hcom)
  refine ⟨hpre, ?_⟩
  rw [hev, hrun_ev, bug07_clean_model_none]
  intro hEq
  cases hEq

end BugInjection.Proofs.Computational.SynOpk.Bug07Witness
