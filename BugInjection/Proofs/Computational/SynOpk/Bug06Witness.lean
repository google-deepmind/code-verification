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
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Correctness.Crypto
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip
import LibsignalBinary.Proofs.Cli.MainBridge3

/-!
# Image-Free Computational Witness for `Synthetic/Bug06` (`synthetic-promoted-prekey-headers`)

Uses `PromotedFixture.stA1` (`party = .A`, `peerId = some idBKey`, `session = some (xA, gA)`)
and a promoted-session `PreKeyMessageFields` (`bug06PreMsg`) whose outer `idPub` is forged
(`flipByte0 bundleB.idPub ≠ bundleB.idPub`), while its `baseKey` matches `xA.pending.baseKey` and
its inner `SignalMessage` (`counter = 0#32`, `pqRatchet = spqrGtMsg`) decrypts cleanly to `[0x42#8]`.
- Clean `pqRecvPrekeyModel`: rejects immediately on `!stA1.trusts ⟨⟨flipByte0 bundleB.idPub⟩⟩`,
  so `pqxdhExpectedOutcome` is `.exited 1 [] _`.
- Mutant `Synthetic/Bug06`: promotes the matching session before `is_trusted_identity` and
  `remote_identity_key`, decrypts `[0x42#8]`, saves the forged identity, stores the updated
  session, and returns `.exited 0 [0x42#8] _`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.SynOpk.Bug06Witness

attribute [local irreducible] CryptoVerification.LibsignalSpqrV1.sha256Compress
  CryptoGames.AES256.aes256Enc CryptoGames.AES256.aes256Dec
  CryptoGames.RFC7748.x25519Ref CryptoGames.RFC7748.x25519PubFromSecretRef
  CryptoGames.MLKEM.kyber1024EncapsVec CryptoGames.MLKEM.kyber1024DecapsVec

open Arm64 (FS_SAFE_MAX_FILESIZE FsEntry FsPath FsTree)
open Arm64.Process (bytesOfString initFsState)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey MessageKeyGenerator MessageKeys RatchetState SessionState SignalMessage
  TripleRatchet aesCbcEncrypt currentVersion
)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoGames.LibsignalSM.Proofs.Correctness (
  aesCbcDecrypt_aesCbcEncrypt verifyMacWithAddresses_new
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalTripleRatchetRepr (serviceIdParse uuidTryParse)
open CryptoVerification.E2E (PreKeyMessageFields pqxdhSessionParams pqxdhSpqrSession wirePrekey)
open CryptoVerification.SignalSession (
  Cmd Inputs PqSessionMatches cliProcessInputs partyAddress pqRecvInputs pqRecvPrekeyModel
  pqxdhExpectedOutcome realCrypto realPEParams realPqxdhPrims stdinCapBytes
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip (aes256Dec_aes256Enc)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor pqInputsFor pqRecvInputsFor pqRecvInputsFor_partyAddress
  pqxdhPartyInSpecDomainFor_partyAddress_iff pqxdhSessionParamsFor
  serializeAddresses serializedAddressesFor_eq_serializeAddresses
  validAddressPair_partyAddress validCliAddress_partyAddress
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  DirValidRead dirGetOpt dirUpsert evalLoadSession evalPeerIdentity identitiesDirBytes sessionsDirBytes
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
  mut_exec_bind mut_exec_liftE mut_exec_onRatchet pksmParse_bounds pksmParse_canonical_bytes
  reachPqFor_of_tryDecrypt sessMatchesPm_iff_pqSessionMatches storesEval_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval cliExecPre cliExec_valid_of_run cmdEffInput cmdIsSend cmdToCallVal
  cmdWithinStdinCap evalTryDecrypt_eq_tryDecryptFromRecord_for reachPqFor_senderChainClamped
  sessionTargetReady_of_reachPqFor signalMessage_new_len_le
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)
open BugInjection.Proofs.Computational.SynOpk.RecvRefute (dummyUnreachedPrims)
open BugInjection.Proofs.Computational.SynOpk.SpqrRecvGt (
  spqrGtMsg spqrV1Session_recvPanics_gt_init spqrV1Session_recv_gt_init
)
open BugInjection.Proofs.Computational.SynOpk.PromotedFixture (
  bundleB flipByte0 flipByte0_ne gA idAKey idBKey init_spec spkPubB stA1 stA1_in_domain
  stA1_pqSessionMatches_of_baseKey stA1_reachable xA
)
open BugInjection.Proofs.Computational.SynOpk.Ops (
  aesCbcEncrypt_len_1 evalTryDecryptWithState_synOpk mkSynOpkHops
  preKeyMessageFields_bytes_length_le sessionTargetReady_to_synOpk
  signalMessage_new_serialized_len_le signalMessage_tryFrom_new_short
  spqrRecvGtDom synOpkProtocolOps synOpkProtocolOps_promoteMatch
  synOpkProtocolOps_promoteMatchingBounded
)

/-! ## 1. Narrow Mutated `decrypt_prekey` Domain & Evaluator for `Synthetic/Bug06` -/

/-- Narrow precondition for `Synthetic/Bug06`'s mutated `message_decrypt_prekey::{closure#0}`:
a loaded promoted session where `promote_matching_session` succeeds (skipping both
`is_trusted_identity` and `remote_identity_key`), `try_decrypt_with_state` returns `.ok (pt, sd'')`,
and `store_session` succeeds on `([], some sd'')`. -/
@[expose] def bug06DecPrekeyDom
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
  (evalPeerIdentity tree.entries chIdPeers rName).isSome = true ∧
  chIdPeers.length ≤ 64 ∧
  chSess.length ≤ 64 ∧
  (∃ bs, dirGetOpt tree.entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs ∧
    bs ≠ [] ∧ cliStoresSpqrOps.sessDeserBounded bs) ∧
  (∃ sd pt sd'' serBs,
    evalLoadSession cliStoresSpqrOps.sessDec tree.entries chSess rName rDev = some (some ([], some sd)) ∧
    synOpkProtocolOps.promoteMatchingBounded [] (some sd) ∧
    synOpkProtocolOps.promoteMatch [] (some sd) pm.messageVersion.toNat pm.baseKey.serialize =
      some (true, [], some sd) ∧
    (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) =
      pm.message.messageVersion.zeroExtend 32 ∧
    SessionTargetReady realCrypto.F realPqxdhPrims.K synOpkProtocolOps sd pm
      rName rDev lName lDev tape ∧
    BugInjection.Proofs.Computational.SynOpk.MdpCommon.PromotedCloneShape sd ∧
    evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synOpkProtocolOps
      sd pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape =
      .ok (pt, sd'') ∧
    cliStoresSpqrOps.sessSerBounded [] (some sd'') ∧
    cliStoresSpqrOps.sessEnc [] (some sd'') = some serBs)

/-- Pure evaluator matching `Synthetic/Bug06`'s promoted-session trust-skipping branch on
`bug06DecPrekeyDom`. -/
@[expose] noncomputable def bug06DecPrekeyEval
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers _chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) :
    HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges × DirChanges × DirChanges × DirChanges) :=
  match evalLoadSession cliStoresSpqrOps.sessDec entries chSess rName rDev with
  | some (some ([], some sd)) =>
    match evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synOpkProtocolOps
        sd pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape with
    | .panic => .panic
    | .err => .err
    | .ok (pt, sd'') =>
      match cliStoresSpqrOps.sessEnc [] (some sd'') with
      | some serBs =>
        .ok (pt, chIdOwn, dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize,
          chKpkOt, chKpkLr, chOpk, dirUpsert chSess (addressTextBytes rName rDev) serBs)
      | none => .err
  | _ => .err

/-- Whole-CLI HRM model operations for `Synthetic/Bug06`. -/
@[expose] noncomputable def bug06Hops : CliHrmModelOps :=
  mkSynOpkHops bug06DecPrekeyDom bug06DecPrekeyEval

/-! ## 2. Concrete Forged-Identity Witness Message & Separation Proof -/

/-- Receiver chain key `ck0` extracted from `stA1`'s active session `gA`. -/
@[expose] noncomputable def bug06Ck0 : BitVec 256 :=
  match gA.session.receiverChains with
  | rc :: _ => match rc.chainKey with | some ck => ck.key | none => 0#256
  | [] => 0#256

/-- Message-key generator at index `0` on `stA1`'s receiver chain `spkPubB`. -/
@[expose] noncomputable def bug06Mkg : MessageKeyGenerator :=
  (⟨bug06Ck0, 0#32⟩ : ChainKey).messageKeys realCrypto.F

/-- Derived message keys for `bug06Mkg` with SPQR `salt = none` (`Ordering::Greater`). -/
@[expose] noncomputable def bug06Mks : MessageKeys :=
  bug06Mkg.generateKeys realCrypto.F none

/-- Expected serialized `(B, A)` address blob checked by `stA1` (`party = .A`) on `recv`. -/
@[expose] noncomputable def bug06Addrs : Option (List (BitVec 8)) :=
  (pqxdhSessionParams realPEParams).expectedAddrs .A

/-- 1-byte plaintext decrypted by `Synthetic/Bug06`. -/
@[expose] def bug06Pt : List (BitVec 8) := [0x42#8]

/-- AES-256-CBC encryption of `bug06Pt` under `bug06Mks`. -/
@[expose] noncomputable def bug06Ct : List (BitVec 8) :=
  aesCbcEncrypt realCrypto.E bug06Mks.cipherKey bug06Mks.iv bug06Pt

/-- Valid inner `SignalMessage` for `stA1`'s active session (`counter = 0`, `pqRatchet = spqrGtMsg`). -/
@[expose] noncomputable def bug06Sm : SignalMessage :=
  SignalMessage.new realCrypto.F protoSignalCodec currentVersion bug06Mks.macKey bug06Addrs
    spkPubB 0#32 0#32 bug06Ct idBKey idAKey spqrGtMsg

/-- Outer `PreKeyMessageFields` matching `xA.pending.baseKey` with forged untrusted identity
`flipByte0 bundleB.idPub ≠ bundleB.idPub`. -/
@[expose] noncomputable def bug06PreMsg : PreKeyMessageFields :=
  { regId := 2#32
    opkId := none
    spkId := 1#32
    kpkId := 1#32
    kyberCt := List.Vector.replicate 1568 0#8
    baseKey := xA.pending.baseKey.bytes
    idPub := flipByte0 bundleB.idPub
    inner := bug06Sm.serialized }

/-- CLI `recv` inputs for `stA1` receiving `wirePrekey :: bug06PreMsg.bytes` with `rc = 0#256`. -/
@[expose] noncomputable def bug06RecvInp : Inputs :=
  pqRecvInputs realPEParams stA1 (wirePrekey :: bug06PreMsg.bytes) 0#256

private theorem bug06Addrs_eq :
    bug06Addrs = some (serializeAddresses (partyAddress .B) (partyAddress .A)) :=
  serializedAddressesFor_eq_serializeAddresses
    (validCliAddress_partyAddress .B) (validCliAddress_partyAddress .A)

theorem bug06Sm_tryFrom :
    SignalMessage.tryFrom protoSignalCodec bug06PreMsg.inner = .ok bug06Sm := by
  have haddr_lt : ∀ a, bug06Addrs = some a → a.length < CryptoGames.LibsignalSession.rustLenBound := by
    intro a ha
    rw [bug06Addrs_eq, Option.some.injEq] at ha
    subst ha
    decide
  have hct_lt : bug06Ct.length < CryptoGames.LibsignalSession.rustLenBound := by
    unfold bug06Ct bug06Pt
    rw [aesCbcEncrypt_len_1 realCrypto.E _ _ 0x42#8]
    decide
  exact signalMessage_tryFrom_new_short realCrypto.F bug06Mks.macKey bug06Addrs spkPubB
    0#32 0#32 bug06Ct idBKey idAKey spqrGtMsg (by decide) haddr_lt hct_lt

theorem bug06Sm_serialized_len_le : bug06Sm.serialized.length ≤ 528 := by
  have hle : bug06Sm.serialized.length ≤ 512 :=
    signalMessage_new_serialized_len_le
      (by unfold bug06Ct bug06Pt; rw [aesCbcEncrypt_len_1 realCrypto.E _ _ 0x42#8]; decide)
      (by decide)
      (by intro a ha; rw [bug06Addrs_eq, Option.some.injEq] at ha; subst ha; decide)
  omega

theorem bug06PreMsg_inner_bound : bug06PreMsg.inner.length + 2048 < 2 ^ 32 := by
  have h := bug06Sm_serialized_len_le
  dsimp only [bug06PreMsg]
  omega

theorem bug06PreMsg_stdin_cap : (wirePrekey :: bug06PreMsg.bytes).length ≤ stdinCapBytes :=
  preKeyMessageFields_bytes_length_le bug06PreMsg (Nat.le_trans bug06Sm_serialized_len_le (by decide))

theorem bug06PreMsg_matches :
    ∀ x g, stA1.session = some (x, g) → PqSessionMatches x g bug06PreMsg :=
  stA1_pqSessionMatches_of_baseKey bug06PreMsg rfl

/-- Clean `pqRecvPrekeyModel` rejects `bug06PreMsg` immediately on `!stA1.trusts` (`some none`). -/
theorem bug06_clean_model_none :
    pqRecvPrekeyModel dummyUnreachedPrims realPEParams stA1 bug06PreMsg 0#256 = some none := by
  have hne : idBKey ≠ (⟨⟨flipByte0 bundleB.idPub⟩⟩ : IdentityKey) := by
    intro hEq
    have h1 := congrArg (fun k : IdentityKey => k.publicKey.bytes) hEq
    exact flipByte0_ne bundleB.idPub h1.symm
  have htrust : stA1.trusts ⟨⟨flipByte0 bundleB.idPub⟩⟩ = false := by
    unfold CryptoVerification.SignalSession.PqParty.trusts
    change decide (idBKey = ⟨⟨flipByte0 bundleB.idPub⟩⟩) = false
    exact decide_eq_false hne
  unfold pqRecvPrekeyModel
  rw [bug06Sm_tryFrom]
  dsimp only [bug06PreMsg]
  rw [htrust]
  rfl

private theorem bug06_tryDecrypt_ok :
    ∃ s', SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      bug06Addrs bug06Sm .preKey 0#256 gA.session = (.ok bug06Pt, s') := by
  obtain ⟨pA, ck0, pqr0, ephA, _, _, _, _, hsess⟩ := init_spec
  have hck : bug06Ck0 = ck0 := by
    dsimp only [bug06Ck0]
    rw [hsess]
    rfl
  obtain ⟨st', hspqr_ok⟩ :=
    spqrV1Session_recv_gt_init realPEParams.C.F realPEParams.Q.K .a2b pqr0
  have hspqr_pan :=
    spqrV1Session_recvPanics_gt_init realPEParams.C.F realPEParams.Q.K .a2b pqr0
  set rs0 : RatchetState :=
    ⟨gA.session.rootKey, gA.session.senderChain, gA.session.receiverChains,
      gA.session.previousCounter, 25000⟩
  set tr0 : TripleRatchet (List (BitVec 8)) :=
    ⟨rs0, gA.session.pqRatchetState, gA.session.localIdentity, idBKey⟩
  have hfrom : CryptoGames.LibsignalSession.Mut.exec TripleRatchet.fromSessionState gA.session =
      (.ok tr0, { gA.session with receiverChains := [], pqRatchetState := [] }) := by
    dsimp only [tr0, rs0]; rw [hsess]; rfl
  have hfind : rs0.findReceiverChainKey spkPubB = .ok (some ⟨ck0, 0#32⟩) := by
    dsimp only [rs0]; rw [hsess]
    simp [RatchetState.findReceiverChainKey, RatchetState.findReceiverChainIndex,
      CryptoGames.LibsignalSession.maxReceiverChains, SessionState.addReceiverChain,
      SessionState.setSenderChain, SessionState.setUnacknowledgedPreKeyMessage, SessionState.new]
  have hnext : (⟨ck0, 0#32⟩ : ChainKey).nextChainKey realCrypto.F =
      .ok ⟨CryptoGames.HKDF.bytesToKey32
        (CryptoGames.Ratchet.chainHmac realCrypto.F ck0 CryptoGames.Ratchet.chainKeySeed), 1#32⟩ :=
    rfl
  have hidx : rs0.findReceiverChainIndex spkPubB = some 0 := by
    dsimp only [rs0]; rw [hsess]
    simp [RatchetState.findReceiverChainIndex, CryptoGames.LibsignalSession.maxReceiverChains,
      SessionState.addReceiverChain, SessionState.setSenderChain,
      SessionState.setUnacknowledgedPreKeyMessage, SessionState.new]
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
  have hcmk : ∃ rs2,
      CryptoGames.LibsignalSession.Mut.exec
        (RatchetState.consumeMessageKey realPEParams.C.F spkPubB ⟨ck0, 0#32⟩ 0#32 .preKey) rs0 =
      (.ok ((⟨ck0, 0#32⟩ : ChainKey).messageKeys realPEParams.C.F), rs2) := by
    refine ⟨?_, ?_⟩
    swap
    unfold RatchetState.consumeMessageKey
    simp only [show ¬ ((0#32 : BitVec 32) < 0#32) by decide, ↓reduceIte]
    rw [mut_exec_bind, hget]
    dsimp only
    have hzero : (0#32 - 0#32 : BitVec 32).toNat = 0 := by decide
    rw [hzero]
    have hm : ¬ (rs0.maxForwardJumps < 0) := by
      have : rs0.maxForwardJumps = 25000 := rfl; omega
    simp only [hm, ↓reduceIte, RatchetState.advanceChain, mut_exec_bind]
    rw [hpure]; dsimp only
    rw [mut_exec_liftE]
    have hnext' : (⟨ck0, 0#32⟩ : ChainKey).nextChainKey realPEParams.C.F =
        .ok ⟨CryptoGames.HKDF.bytesToKey32
          (CryptoGames.Ratchet.chainHmac realCrypto.F ck0 CryptoGames.Ratchet.chainKeySeed),
          1#32⟩ := hnext
    rw [hnext']
    dsimp only
    unfold RatchetState.setReceiverChainKey
    rw [mut_exec_bind, hget]
    dsimp only
    have hg0 : rs0.receiverChains[0]? = some ⟨spkPubB, some ⟨ck0, 0#32⟩, []⟩ := by
      dsimp only [rs0]; rw [hsess]; rfl
    rw [hidx]; dsimp only
    rw [hg0]; dsimp only
    rw [hset]; dsimp only
    rw [hpure]
  obtain ⟨rs2, hcmk_eq⟩ := hcmk
  have haddr_ok : CryptoGames.LibsignalAead.addressCheckPasses bug06Addrs bug06Addrs = true := by
    rw [bug06Addrs_eq]; decide
  have hmac_ok : bug06Sm.verifyMacWithAddresses realCrypto.F bug06Addrs idBKey idAKey
      bug06Mks.macKey = true :=
    verifyMacWithAddresses_new realCrypto.F protoSignalCodec currentVersion bug06Mks.macKey
      bug06Addrs bug06Addrs spkPubB 0#32 0#32 bug06Ct idBKey idAKey spqrGtMsg haddr_ok
  have haes_ok : CryptoGames.LibsignalSession.aesCbcDecrypt realCrypto.D
      bug06Mks.cipherKey bug06Mks.iv bug06Ct = some bug06Pt :=
    aesCbcDecrypt_aesCbcEncrypt aes256Dec_aes256Enc bug06Mks.cipherKey bug06Mks.iv bug06Pt
  have htr_loc : tr0.localIdentityKey = idAKey := by dsimp only [tr0]; rw [hsess]; rfl
  have htr_pqr : tr0.pqrState = (pqxdhSpqrSession realPEParams).init .a2b pqr0 := by
    dsimp only [tr0]; rw [hsess]; rfl
  have hver_ok : ¬ (gA.session.version.toNat ≠ bug06Sm.messageVersion.toNat) := by
    have hv : gA.session.version = currentVersion.zeroExtend 32 := by rw [hsess]; rfl
    rw [hv]; decide
  have htr_dec : ∃ tr',
      CryptoGames.LibsignalSession.Mut.exec
        (TripleRatchet.decrypt realPEParams.C (pqxdhSpqrSession realPEParams)
          bug06Addrs bug06Sm .preKey 0#256) tr0 = (.ok bug06Pt, tr') := by
    refine ⟨?_, ?_⟩
    swap
    unfold TripleRatchet.decrypt
    have hsrk : bug06Sm.senderRatchetKey = spkPubB := rfl
    have hctr : bug06Sm.counter = 0#32 := rfl
    have hpq : bug06Sm.pqRatchet = spqrGtMsg := rfl
    rw [hsrk, hctr, hpq, mut_exec_bind, mut_exec_onRatchet]
    unfold RatchetState.ensureReceiverChain
    rw [mut_exec_bind, hget]
    dsimp only
    rw [mut_exec_bind, mut_exec_liftE, hfind]
    dsimp only
    rw [hpure]; dsimp only
    rw [mut_exec_bind, mut_exec_onRatchet, hcmk_eq]
    dsimp only
    rw [mut_exec_bind, hget]
    dsimp only
    rw [htr_pqr]
    have hspqr_pan' : (pqxdhSpqrSession realPEParams).recvPanics
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0) spqrGtMsg = false := by
      rw [show (pqxdhSpqrSession realPEParams).init .a2b pqr0 =
        CryptoVerification.LibsignalSpqrV1.spqrV1Init realPEParams.C.F realPEParams.Q.K .a2b pqr0
        from rfl]
      exact hspqr_pan
    have hspqr_ok' : (pqxdhSpqrSession realPEParams).recv
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0) spqrGtMsg = .ok (st', none) := by
      rw [show (pqxdhSpqrSession realPEParams).init .a2b pqr0 =
        CryptoVerification.LibsignalSpqrV1.spqrV1Init realPEParams.C.F realPEParams.Q.K .a2b pqr0
        from rfl]
      exact hspqr_ok
    simp only [hspqr_pan', Bool.false_eq_true, ↓reduceIte, hspqr_ok', mut_exec_bind, hpure]
    have hmkg_eq : ((⟨ck0, 0#32⟩ : ChainKey).messageKeys realPEParams.C.F).generateKeys
        realPEParams.C.F none = bug06Mks := by
      dsimp only [bug06Mks, bug06Mkg]; rw [hck]; rfl
    have hmac_ok' : bug06Sm.verifyMacWithAddresses realPEParams.C.F bug06Addrs idBKey idAKey
        bug06Mks.macKey = true := hmac_ok
    have haes_ok' : CryptoGames.LibsignalSession.aesCbcDecrypt realPEParams.C.D
        bug06Mks.cipherKey bug06Mks.iv bug06Ct = some bug06Pt := haes_ok
    have htr_rem : tr0.remoteIdentityKey = idBKey := rfl
    rw [hmkg_eq, htr_loc, htr_rem]
    simp only [hmac_ok', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show bug06Sm.ciphertext = bug06Ct from rfl, haes_ok']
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

/-- Main pure witness theorem for `Synthetic/Bug06`:
`cliExecPre` holds for `bug06Hops` on `bug06RecvInp`, and `cliExecEval` returns `.exited 0 [0x42#8]`
whereas clean `pqxdhExpectedOutcome` returns `.exited 1 []`. -/
theorem bug06_recv_exec_and_ne :
    let fs0 := initFsState (cliProcessInputs bug06RecvInp)
    let cmd := Cmd.recv (partyAddress .B)
    cliExecPre (cliRunDom bug06Hops) (cliRunEval bug06Hops) cmd fs0.tree
      (keyToBytes32 0#256) (wirePrekey :: bug06PreMsg.bytes) ∧
    cliExecEval (cliRunEval bug06Hops) cmd fs0 (keyToBytes32 0#256)
      (wirePrekey :: bug06PreMsg.bytes) ≠
      pqxdhExpectedOutcome realPEParams bug06RecvInp
        (pqRecvPrekeyModel dummyUnreachedPrims realPEParams stA1 bug06PreMsg 0#256) := by
  intro fs0 cmd
  have hpair := validAddressPair_partyAddress
  have hdom : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A) (partyAddress .B) stA1 :=
    (pqxdhPartyInSpecDomainFor_partyAddress_iff).mpr stA1_in_domain
  have hlaws := cliProtocolFullLawsFor_holds
  obtain ⟨_, _, pqr0, _, _, _, hparty, _, hsess⟩ := init_spec
  obtain ⟨s', htd_mod⟩ := bug06_tryDecrypt_ok
  have hinner_lt64 : bug06PreMsg.inner.length < 2 ^ 64 := by
    have := bug06PreMsg_inner_bound; omega
  obtain ⟨pm, hparse, hpk, hpm_msg, hpm_ser, _, _, _, _, _, _, hpm_ik⟩ :=
    (pksmParse_canonical_bytes bug06PreMsg hinner_lt64).2 bug06Sm bug06Sm_tryFrom
  obtain ⟨_, _, _, h9, hmsg_lt, hct_lt, hpq_lt, _⟩ := pksmParse_bounds hparse
  have hcap : (wirePrekey :: bug06PreMsg.bytes).length ≤ stdinCapBytes := bug06PreMsg_stdin_cap
  have hfs0_tree_eq : fs0.tree = (initFsState (cliProcessInputs
      (pqInputsFor realPEParams (partyAddress .A) (partyAddress .B) stA1 cmd []
        (keyToBytes32 0#256) (wirePrekey :: bug06PreMsg.bytes)))).tree := by
    dsimp only [fs0, bug06RecvInp, cmd]
    rw [← pqRecvInputsFor_partyAddress]
    rfl
  have hfs0_eq : fs0.entries = (initFsState (cliProcessInputs
      (pqInputsFor realPEParams (partyAddress .A) (partyAddress .B) stA1 cmd []
        (keyToBytes32 0#256) (wirePrekey :: bug06PreMsg.bytes)))).entries :=
    congrArg FsTree.entries hfs0_tree_eq
  set rName := bytesOfString (partyAddress .B).name
  set rDev := BitVec.ofNat 8 (partyAddress .B).device
  set lName := bytesOfString (partyAddress .A).name
  set lDev := BitVec.ofNat 8 (partyAddress .A).device
  set sd : ProtoSessionData := ProtoSessionData.ofSession (pqSessionOf xA gA)
  set gA' := { gA with session := s' }
  set sd'' : ProtoSessionData := ProtoSessionData.ofSession (pqSessionOf xA gA')
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := stA1) (cmd := cmd) (extra := [])
    (coins := keyToBytes32 0#256) (stdin := wirePrekey :: bug06PreMsg.bytes)
    hpair nofun nofun
  have hstores := storesEval_pqInputsFor hpair hdom (cmd := cmd) (extra := [])
    (coins := keyToBytes32 0#256) (stdin := wirePrekey :: bug06PreMsg.bytes) nofun nofun
  have hload := evalLoadSession_pqInputsFor hlaws hpair hdom (cmd := cmd) (extra := [])
    (coins := keyToBytes32 0#256) (stdin := wirePrekey :: bug06PreMsg.bytes) nofun nofun
  have hres_own : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? fs0.entries [] =
      some (lName, lDev) := by rw [hfs0_eq]; exact hstores.1
  have hload' : evalLoadSession cliStoresSpqrOps.sessDec fs0.entries [] rName rDev =
      some (some ([], some sd)) := by rw [hfs0_eq]; exact hload
  have htd_mod_for :
      SessionState.tryDecryptFromRecord realCrypto (pqxdhSpqrSession realPEParams)
        ((pqxdhSessionParamsFor realPEParams (partyAddress .A) (partyAddress .B)).expectedAddrs
          gA.party) bug06Sm .preKey 0#256 gA.session = (.ok bug06Pt, s') := by
    rw [hparty]; exact htd_mod
  obtain ⟨g₀', hR', hs'⟩ := reachPqFor_of_tryDecrypt stA1_reachable rfl rfl bug06Sm_tryFrom htd_mod_for
  have htd_eval_cli : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K
      LibsignalBinary.Proofs.Cli.LinkBudgets.cliProtocolOps sd pm.message .preKey
      rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) (keyToBytes32 0#256) =
      .ok (bug06Pt, sd'') := by
    have hrem_gA : gA.session.remoteIdentity = some idBKey := by rw [hsess]; rfl
    have hver_gA : (if gA.session.sessionVersion == 0#32 then 2#32 else gA.session.sessionVersion) =
        bug06Sm.messageVersion.zeroExtend 32 := by
      have hv : gA.session.sessionVersion = currentVersion.zeroExtend 32 := by rw [hsess]; rfl
      rw [hv]; rfl
    have hbr := (evalTryDecrypt_eq_tryDecryptFromRecord_for hlaws hpair xA gA
      (reachPqFor_senderChainClamped stA1_reachable) hrem_gA bug06Sm .preKey 0#256 hver_gA).1
    rw [htd_mod_for] at hbr
    dsimp only [sd, sd'', gA', rName, rDev, lName, lDev] at hbr ⊢
    rw [hpm_msg]
    rw [hparty] at hbr
    exact hbr
  have htd_eval : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synOpkProtocolOps
      sd pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32)
      (keyToBytes32 0#256) = .ok (bug06Pt, sd'') := by
    rw [evalTryDecryptWithState_synOpk]; exact htd_eval_cli
  have hrec_len : (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => xA) gA').length ≤
      1209331 := reachPqFor_encodeRecord_le_1209331_of_eq hR' hs'
  have hrec_enc : cliStoresSpqrOps.sessEnc [] (some sd'') =
      some (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => xA) gA') :=
    hlaws.sessEnc_curr hR' hs'
  have hser_bnd : cliStoresSpqrOps.sessSerBounded [] (some sd'') :=
    hlaws.sessSerBounded_of_bounded [] sd'' (by simp) nofun
      (sessionDataBounded_of_parts (sessionDataParts_reachPqFor hR' hs'))
  have hdeser_ex : ∃ bs, dirGetOpt fs0.entries sessionsDirBytes [] (addressTextBytes rName rDev) =
      some bs ∧ bs ≠ [] ∧ cliStoresSpqrOps.sessDeserBounded bs := by
    refine ⟨CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => xA) gA, ?_, ?_, ?_⟩
    · rw [hfs0_eq, LibsignalBinary.Proofs.Cli.MainBridge5.ext_dirGetOpt_nil]
      exact (LibsignalBinary.Proofs.Cli.MainBridge3.dirGetOpt_pqInputsFor
        (W := realPEParams) (aA := partyAddress .A) (aB := partyAddress .B) (st := stA1)
        (cmd := cmd) (extra := []) (coins := keyToBytes32 0#256)
        (stdin := wirePrekey :: bug06PreMsg.bytes) hpair hdom nofun nofun).2.2.2.2.1
    · unfold CryptoVerification.E2E.encodeRecordUnderExtras CryptoVerification.E2E.msgField
        CryptoVerification.E2E.lenField
      rw [show CryptoVerification.LibsignalProtoCodec.encodeKey 1 .lengthDelimited = [0x0a#8]
        by decide]
      simp only [List.cons_append, ne_eq, reduceCtorEq, not_false_eq_true]
    · exact hlaws.sessDeserBounded_record stA1_reachable rfl
  have hpm_match : synOpkProtocolOps.promoteMatch [] (some sd) pm.messageVersion.toNat
      pm.baseKey.serialize = some (true, [], some sd) := by
    rw [synOpkProtocolOps_promoteMatch, hlaws.promoteMatch_ofSession pm stA1_reachable rfl]
    have hsm : LibsignalBinary.Proofs.Cli.Spec.SessMatchesPm (pqSessionOf xA gA) pm :=
      (sessMatchesPm_iff_pqSessionMatches xA gA hpk).mpr (bug06PreMsg_matches xA gA rfl)
    simp only [hsm]
    rfl
  have hpm_bnd : synOpkProtocolOps.promoteMatchingBounded [] (some sd) := by
    rw [synOpkProtocolOps_promoteMatchingBounded]
    exact hlaws.promoteMatchingBounded_nil (some sd)
      (hlaws.archiveCurrBounded_of_bounded sd
        (sessionDataBounded_of_parts (sessionDataParts_reachPqFor stA1_reachable rfl)))
  have hver_eq : (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) =
      pm.message.messageVersion.zeroExtend 32 := by
    have hsv : sd.sessionVersion = currentVersion.zeroExtend 32 := by
      dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf]
      rw [hsess]; rfl
    rw [hsv, hpm_msg]; rfl
  have hstr_cli := (sessionTargetReady_of_reachPqFor hlaws hpair (st := stA1)
    (body := bug06PreMsg.bytes) (rc := 0#256) stA1_reachable rfl hcap hparse).1
  have hstr : SessionTargetReady realCrypto.F realPqxdhPrims.K synOpkProtocolOps sd pm
      rName rDev lName lDev (keyToBytes32 0#256) :=
    sessionTargetReady_to_synOpk hstr_cli fun selfS tr htr => by
      obtain ⟨_, hpqr, _, _⟩ := hlaws.trExtract_ok xA gA selfS tr htr
      refine ⟨⟨.a2b, pqr0, ?_⟩, ?_⟩
      · rw [hpqr, hsess]; rfl
      · rw [hpm_msg]; rfl
  have hdom_pk : bug06DecPrekeyDom fs0.tree pm rName rDev lName lDev [] [] [] [] [] [] []
      (keyToBytes32 0#256) := by
    have hp_len (Q : CryptoGames.Party) :
        (bytesOfString (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty
          (partyAddress .A) (partyAddress .B) Q).name).length ≤ 8180 := by
      cases Q <;> decide
    have hser_le_cap : pm.serialized.length ≤ stdinCapBytes := by
      rw [hpm_ser]; have := hcap; rw [List.length_cons] at this; omega
    have hcap_val : stdinCapBytes = 1048576 := rfl
    have hmax_req : 1048576 + 4096 ≤ MAX_MALLOC_REQ := by decide
    have hsm_le : pm.message.serialized.length ≤ 528 := by rw [hpm_msg]; exact bug06Sm_serialized_len_le
    have hct_16 : pm.message.ciphertext.length = 16 := by
      rw [hpm_msg]; change bug06Ct.length = 16
      unfold bug06Ct bug06Pt; exact aesCbcEncrypt_len_1 realCrypto.E _ _ 0x42#8
    have hpq_3 : pm.message.pqRatchet.length = 3 := by rw [hpm_msg]; rfl
    refine ⟨hp_len .B, hp_len .A,
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .B),
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .A),
      by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      by rw [show fs0.tree.entries = fs0.entries from rfl, hfs0_eq]
         change (evalPeerIdentity _ [] (bytesOfString (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty
           (partyAddress .A) (partyAddress .B) stA1.party.other).name)).isSome = true
         rw [hstores.2.2.2.1]; rfl,
      by decide, by decide, hdeser_ex,
      sd, bug06Pt, sd'', CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => xA) gA',
      hload', hpm_bnd, hpm_match, hver_eq, hstr,
      BugInjection.Proofs.Computational.SynOpk.PromotedFixture.stA1_promotedCloneShape,
      htd_eval, hser_bnd, hrec_enc⟩
  have hev_pk : bug06DecPrekeyEval fs0.entries pm rName rDev lName lDev [] [] [] [] [] [] []
      (keyToBytes32 0#256) =
      .ok (bug06Pt, [], [(rName, pm.identityKey.publicKey.serialize)], [], [], [],
        [(addressTextBytes rName rDev,
          CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => xA) gA')]) := by
    unfold bug06DecPrekeyEval
    rw [hload']; dsimp only; rw [htd_eval]; dsimp only; rw [hrec_enc]; rfl
  have hcom := (commit_peer_session_fsView_for (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := stA1) (cmd := cmd) (extra := [])
    (coins := keyToBytes32 0#256) (stdin := wirePrekey :: bug06PreMsg.bytes)
    hpair nofun nofun pm.identityKey xA gA'
    (by unfold FS_SAFE_MAX_FILESIZE; omega)).1
  have hrun_dom : cliRunDom bug06Hops fs0.tree (cmdToCallVal cmd rName rDev) {}
      (cmdEffInput cmd (wirePrekey :: bug06PreMsg.bytes)) (keyToBytes32 0#256) := by
    dsimp only [cliRunDom, cmdToCallVal, cmdEffInput, cmd, wirePrekey, bug06Hops, mkSynOpkHops]
    rw [show fs0.tree.entries = fs0.entries from rfl, hres_own]
    refine ⟨by rw [hfs0_tree_eq]; exact hdvr.1 [] nofun, fun pm' hpm' => ?_⟩
    rw [hparse] at hpm'; injection hpm' with hEq; subst hEq; exact hdom_pk
  have hrun_ev : cliRunEval bug06Hops fs0.entries (cmdToCallVal cmd rName rDev) {}
      (cmdEffInput cmd (wirePrekey :: bug06PreMsg.bytes)) (keyToBytes32 0#256) =
      .ok ({ identityOwn := [], identityPeers := [(rName, pm.identityKey.publicKey.serialize)],
             signed := [], kyberOneTime := [], kyberLastResort := [], oneTime := [],
             sessions := [(addressTextBytes rName rDev,
               CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => xA) gA')],
             pubDir := [] }, bug06Pt) := by
    dsimp only [cliRunEval, cmdToCallVal, cmdEffInput, cmd, wirePrekey, bug06Hops, mkSynOpkHops]
    rw [hres_own]; dsimp only
    change (match CryptoVerification.SignalSession.Cli.RunProofs.Pksm.pksmParse bug06PreMsg.bytes
      with | none => HrmEval.err | some pm => _) = _
    rw [hparse]; dsimp only; rw [hev_pk]
  have hfile_cap : FILE_CAP = 2097152 := rfl
  have hstdin_cap : LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP = stdinCapBytes := rfl
  obtain ⟨hpre, hev⟩ := cliExec_valid_of_run
    (rd := cliRunDom bug06Hops) (re := cliRunEval bug06Hops)
    cmd (partyAddress .B) fs0 (keyToBytes32 0#256) (wirePrekey :: bug06PreMsg.bytes)
    (validCliAddress_of_pair hpair .B) rfl
    (by simp [keyToBytes32, hfile_cap])
    (by dsimp only [cmdWithinStdinCap, cmd]; rw [hstdin_cap]; exact decide_eq_true hcap)
    (by simp [cmd, cmdIsSend])
    hrun_dom
    (fun st' out hok => by
      rw [hrun_ev] at hok; injection hok with hp'; rcases Prod.mk.inj hp' with ⟨rfl, _⟩
      rw [hfs0_tree_eq]; exact hcom)
  refine ⟨hpre, ?_⟩
  rw [hev, hrun_ev, bug06_clean_model_none]
  intro hEq
  cases hEq

end BugInjection.Proofs.Computational.SynOpk.Bug06Witness
