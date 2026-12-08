/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallClonePool -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1

/-!
# Shared Pure Evaluator, Domain, Budgets, & Layout Helpers for `decrypt_prekey` (`Cli.HandshakeDecryptPrekey0`)

Defines the pure domain (`handshakeDecPrekeyDom`), pure evaluator (`handshakeDecPrekeyEval`),
quantitative heap/stack budgets (`handshakeDecPrekeyPhys`, `handshakeDecPrekeySlots`,
`handshakeDecPrekeyStack`), `.rodata` & vtable extractors, and boxed-future drop helpers for
`libsignal_cli_handshake::decrypt_prekey` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsToUninit_add bupd_frame_r bupd_mono
  pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_assoc sepConj_mono_left
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom RODataAtomLoaded roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey KeyPair IdentityKey SignalMessage MessageType
  SignalProtocolError TripleRatchet
)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalTripleRatchetRepr (serviceIdParse uuidTryParse)
open CryptoVerification.RecordCodecs (PreKeyRecord)
open LibsignalBinary.Generated.Cli (
  lanon_f338034f43cf1bed19add95adef97012_20Atom
  lanon_f338034f43cf1bed19add95adef97012_83Atom
  lanon_f338034f43cf1bed19add95adef97012_86Atom
  lanon_f338034f43cf1bed19add95adef97012_88Atom
  lanon_f338034f43cf1bed19add95adef97012_89Atom
  libsignal_cli_handshake_cst16_off20Atom
  libsignal_cli_handshake_cst16_off30Atom
  libsignal_cli_handshake_cst16_off40Atom
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoChainData ProtoSessionData RustVecU8Own resultOkNeg2Word
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmLoadedCtx CliHandshakeDataCtxPart2 CliHandshakeDataCtxPart3
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  PollReadyVecResultOwn decimalBytes addressTextBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  decodeIdentityKey curveKeyPairDecode serializeProtocolAddresses
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (kemKeyPairOpt isSameAccountBool)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom
  signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom
  loadSessionSym storeSessionSym getIdentityKeyPairSym getLocalRegistrationIdSym
  saveIdentitySym isTrustedIdentitySym getSignedPreKeySym
  getPreKeySym removePreKeySym getKyberPreKeySym markKyberPreKeyUsedSym
  StoresTraitVtablesLoaded stores_trait_vtables_of_hrm_ctx
  DirValidRead SpkFileBounded dirGetOpt dirUpsert
  regIdFileBytes idKeyPairFileBytes baseKeysSuffixBytes
  identitiesDirBytes sessionsDirBytes signedPreKeysDirBytes
  oneTimePreKeysDirBytes oneTimeKyberDirBytes lastResortKyberDirBytes
  evalLoadSession evalPeerIdentity evalGetIdentityKeyPair evalGetLocalRegId
  evalGetSignedPreKey evalGetPreKey evalGetKyberPreKey evalMarkKyberUsed
  BoxedFuture16SelfOwn BoxedFuture16IdOwn BoxedFuture24AddrOwn
  BoxedFuture32Ptr3Own BoxedFuture32TrustOwn BoxedFuture32MarkKyberOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.HandshakeBase (hrm_ctx_hs_data2 hrm_ctx_hs_data3)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  RelocAt reloc_ptsTo reloc_pair reloc_exists reloc_pure reloc_congr reloc_vecU8 uninit_of_reloc
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  TryDecryptWithStateBounded tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (
  encodeSessionStructure SessionStructureArchiveBounded
)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS)
open LibsignalBinary.Proofs.Cli.SmallClonePool (standaloneChainEntryPhys standaloneChainEntrySlots)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  SessionStructureCloneBounded amortizedProtoChainClonePhys amortizedProtoChainCloneSlots
  amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost
  mallocPhysCost_le_linear mallocSlotsCost_le_const
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  reloc_u64 relocAt_of_relocHead relocHead_speAny
)

/-! ## 1. Pure Domain & Evaluator for `libsignal_cli_handshake::decrypt_prekey` -/

/-- Boundedness and decrypt-readiness bundle for whichever `ProtoSessionData` (`sd`) enters
`try_decrypt_from_record` (either a promoted matching session or a newly initialized Bob PQXDH
session), including `[EXTDEPS-CONTRACT-SYNC-7]` receiver-chain and post-decrypt bounds. -/
@[expose] def SessionTargetReady
    (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sd : ProtoSessionData) (pm : PreKeySignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (tape : List (BitVec 8)) : Prop :=
  SessionStructureCloneBounded sd ∧
  sd.receiverChains.length ≤ 5 ∧
  amortizedSessionClonePhysCost sd ≤ 33554432 ∧
  amortizedSessionCloneSlotsCost sd ≤ 16384 ∧
  TryDecryptWithStateBounded F K pops sd pm.message rName lName tape ∧
  pops.tryDecryptPred sd pm.message .preKey rName rDev lName lDev tape ∧
  pops.allowSetSessionState ∧
  (∀ selfS : Bool, ∀ tr : TripleRatchet (List (BitVec 8)),
    pops.trExtract sd selfS = .ok tr →
    ∀ rc ∈ tr.ratchet.receiverChains,
      rc.messageKeys.length ≤ 2000 ∧ ∀ g ∈ rc.messageKeys, g.seed ≠ []) ∧
  (∀ pt sd'',
    HandshakeTryDecrypt0.evalTryDecryptWithState F K pops sd pm.message .preKey
      rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape = .ok (pt, sd'') →
    SessionStructureCloneBounded sd'' ∧
    sd''.receiverChains.length ≤ 5 ∧
    (∀ ch ∈ sd''.receiverChains,
      ch.messageKeys.length ≤ 2000 ∧
      ∀ mk ∈ ch.messageKeys,
        mk.cipherKey.length ≤ 64 ∧ mk.macKey.length ≤ 64 ∧
        mk.iv.length ≤ 64 ∧ mk.seed.length ≤ 64) ∧
    (∀ ch, sd''.senderChain = some ch →
      ch.messageKeys.length ≤ 2000 ∧
      ∀ mk ∈ ch.messageKeys,
        mk.cipherKey.length ≤ 64 ∧ mk.macKey.length ≤ 64 ∧
        mk.iv.length ≤ 64 ∧ mk.seed.length ≤ 64))

/-- Pure evaluator for `process_prekey_impl`, returning `(prevFinal, sd, kyberUsedOpt, opkUsedOpt)`
on `Ok` and `none` on `Err`. -/
@[expose] def handshakeProcessPrekeyEval
    (pops : CliProtocolModelOps)
    (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage)
    (rName lName : List (BitVec 8))
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk : DirChanges)
    (curr : Option ProtoSessionData) :
    Option (List (List (BitVec 8)) × ProtoSessionData × Option (BitVec 32 × BitVec 32) × Option (BitVec 32)) :=
  match evalPeerIdentity entries chIdPeers rName with
  | none => none
  | some peerOpt =>
    let trusted : Bool :=
      match peerOpt with
      | none => true
      | some known => known == pm.identityKey
    if !trusted then none
    else
      match pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize with
      | none => none
      | some (true, prev', curr') =>
        match curr' with
        | none => none
        | some sd =>
          let remIkRes : Except SignalProtocolError (Option IdentityKey) :=
            if sd.remoteIdentityPublic.isEmpty then .ok none
            else (decodeIdentityKey sd.remoteIdentityPublic).map some
          match remIkRes with
          | .error _ => none
          | .ok none => none
          | .ok (some remIk) =>
            if pm.identityKey.publicKey == remIk.publicKey then
              some (prev', sd, none, none)
            else none
      | some (false, prev', curr') =>
        if pm.messageVersion == 3#8 then none
        else
          match evalGetSignedPreKey entries chSpk pm.signedPreKeyId with
          | none => none
          | some spkRec =>
            match curveKeyPairDecode spkRec.publicKey spkRec.privateKey with
            | .error _ => none
            | .ok ourSpkKp =>
              match pm.kyberPayload with
              | none => none
              | some kp =>
                match evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId with
                | none => none
                | some kpkRec =>
                  match kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey with
                  | none => none
                  | some (kpkPub, kpkSec) =>
                    let opkRes : Option (Option KeyPair) :=
                      match pm.preKeyId with
                      | none => some none
                      | some opkId =>
                        match evalGetPreKey entries chOpk opkId with
                        | none => none
                        | some opkRec =>
                          (curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey).toOption.map some
                    match opkRes with
                    | none => none
                    | some ourOpkKp =>
                      match evalGetIdentityKeyPair entries chIdOwn with
                      | none => none
                      | some (ourIk, ourIdSk) =>
                        let selfSess := isSameAccountBool ourIk lName pm.identityKey rName
                        match pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
                          kpkPub kpkSec kp.ciphertext ourOpkKp selfSess ourSpkKp with
                        | .error _ => none
                        | .ok bobSd0 =>
                          match evalGetLocalRegId entries chIdOwn with
                          | none => none
                          | some localRegId =>
                            let bobSd : ProtoSessionData :=
                              { bobSd0 with
                                remoteRegistrationId := pm.registrationId
                                localRegistrationId := localRegId }
                            some (pops.promotePrev prev' curr', bobSd,
                              some (kp.preKeyId, pm.signedPreKeyId), pm.preKeyId)

/-- Pure domain predicate for `libsignal_cli_handshake::decrypt_prekey`. Does NOT assume
`Kyber1024DecapsTerminates` (discharged via `initialize_bob_session_stuck` + `SampleNttExcuseCtx`). -/
@[expose] def handshakeDecPrekeyDom
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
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
  (∀ kp, pm.kyberPayload = some kp →
    kp.ciphertext.length < 2 ^ 58 ∧ kp.ciphertext.length ≤ MAX_MALLOC_REQ) ∧
  DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev) ∧
  DirValidRead entries identitiesDirBytes chIdPeers rName ∧
  DirValidRead entries [] chIdOwn idKeyPairFileBytes ∧
  DirValidRead entries [] chIdOwn regIdFileBytes ∧
  DirValidRead entries signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat) ∧
  SpkFileBounded entries signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat) ∧
  (∀ opkId, pm.preKeyId = some opkId →
    DirValidRead entries oneTimePreKeysDirBytes chOpk (decimalBytes opkId.toNat)) ∧
  (∀ kp, pm.kyberPayload = some kp →
    let fn := decimalBytes kp.preKeyId.toNat
    DirValidRead entries oneTimeKyberDirBytes chKpkOt fn ∧
    SpkFileBounded entries oneTimeKyberDirBytes chKpkOt fn ∧
    DirValidRead entries lastResortKyberDirBytes chKpkLr fn ∧
    SpkFileBounded entries lastResortKyberDirBytes chKpkLr fn ∧
    DirValidRead entries lastResortKyberDirBytes chKpkLr (fn ++ baseKeysSuffixBytes)) ∧
  chIdPeers.length ≤ 64 ∧
  chKpkOt.length ≤ 64 ∧
  chKpkLr.length ≤ 64 ∧
  chOpk.length ≤ 64 ∧
  chSess.length ≤ 64 ∧
  (∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
    bs ≠ [] → sops.sessDeserBounded bs) ∧
  (∀ prev curr,
    evalLoadSession sops.sessDec entries chSess rName rDev = some (some (prev, curr)) →
    prev = []) ∧
  (∀ curr : Option ProtoSessionData,
    (evalLoadSession sops.sessDec entries chSess rName rDev = some none ∧ curr = none) ∨
    (∃ prev, evalLoadSession sops.sessDec entries chSess rName rDev = some (some (prev, curr))) →
    pops.promoteMatchingBounded [] curr ∧
    (∀ matched prev' curr',
      pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize =
        some (matched, prev', curr') →
      prev' = [] ∧
      (matched = true → ∃ sd, curr' = some sd) ∧
      (matched = false →
        pops.archiveCurrBounded curr' ∧
        (pops.promotePrev [] curr').length ≤ 64 ∧
        ∀ bs ∈ pops.promotePrev [] curr', bs.length ≤ MAX_MALLOC_REQ)) ∧
    (∀ prevFinal sd kyberUsedOpt opkUsedOpt,
      handshakeProcessPrekeyEval pops entries pm rName lName
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr =
        some (prevFinal, sd, kyberUsedOpt, opkUsedOpt) →
      SessionTargetReady F K pops sd pm rName rDev lName lDev tape ∧
      (∀ pt sd'',
        HandshakeTryDecrypt0.evalTryDecryptWithState F K pops sd pm.message .preKey
          rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape = .ok (pt, sd'') →
        sops.sessSerBounded prevFinal (some sd'')) ∧
      (prevFinal = [] ∨
        ∃ oldSd, prevFinal = [encodeSessionStructure oldSd] ∧
          sd.sessionVersion = 4#32 ∧
          oldSd.sessionVersion = 4#32 ∧
          SessionStructureArchiveBounded oldSd))) ∧
  (pops.allowSampleNttExcuse ∨
    ∀ kp kpkRec kpkPub kpkSec,
      pm.kyberPayload = some kp →
      evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId = some kpkRec →
      kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec) →
      Kyber1024DecapsTerminates kpkSec) ∧
  (∀ ourIk ourIdSk ourSpkKp kp kpkRec kpkPub kpkSec ourOpkKp,
    evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk) →
    (∃ spkRec, evalGetSignedPreKey entries chSpk pm.signedPreKeyId = some spkRec ∧
      curveKeyPairDecode spkRec.publicKey spkRec.privateKey = .ok ourSpkKp) →
    pm.kyberPayload = some kp →
    evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId = some kpkRec →
    kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec) →
    ((pm.preKeyId = none ∧ ourOpkKp = none) ∨
      ∃ opkId opkRec kp0, pm.preKeyId = some opkId ∧
        evalGetPreKey entries chOpk opkId = some opkRec ∧
        curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey = .ok kp0 ∧
        ourOpkKp = some kp0) →
    pops.bobPre ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kp.ciphertext ourOpkKp)

/-- Pure evaluator for `libsignal_cli_handshake::decrypt_prekey`. -/
@[expose] def handshakeDecPrekeyEval
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) :
    HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges × DirChanges × DirChanges × DirChanges) :=
  match evalLoadSession sops.sessDec entries chSess rName rDev with
  | none => .err
  | some loadOpt =>
    let curr : Option ProtoSessionData :=
      match loadOpt with
      | none => none
      | some (_prev, c) => c
    match handshakeProcessPrekeyEval pops entries pm rName lName
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr with
    | none => .err
    | some (prevFinal, sd, kyberUsedOpt, opkUsedOpt) =>
      let sessVer : BitVec 32 :=
        if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion
      if sessVer != pm.message.messageVersion.zeroExtend 32 then .err
      else
        match HandshakeTryDecrypt0.evalTryDecryptWithState F K pops sd pm.message .preKey
          rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape with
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
            let chOpk' :=
              match opkUsedOpt with
              | none => chOpk
              | some opkId => dirUpsert chOpk (decimalBytes opkId.toNat) []
            match sops.sessEnc prevFinal (some sd'') with
            | none => .err
            | some serBs =>
              let chSess' := dirUpsert chSess (addressTextBytes rName rDev) serBs
              .ok (pt, chIdOwn, chPeers', chKpkOt', chKpkLr', chOpk', chSess')

theorem evalTryDecryptWithState_dev32_eq
    (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sd : ProtoSessionData) (sm : SignalMessage) (msgType : MessageType)
    (rName : List (BitVec 8)) (rDev32 : BitVec 32) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev32 : BitVec 32) (lDev : BitVec 8)
    (tape : List (BitVec 8))
    (hr : rDev32.truncate 8 = rDev) (hl : lDev32.truncate 8 = lDev) :
    HandshakeTryDecrypt0.evalTryDecryptWithState F K pops sd sm msgType
      rName rDev32 lName lDev32 tape =
    HandshakeTryDecrypt0.evalTryDecryptWithState F K pops sd sm msgType
      rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape := by
  have hser :
      serializeProtocolAddresses uuidTryParse rName rDev32 lName lDev32 =
      serializeProtocolAddresses uuidTryParse rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) := by
    simp [serializeProtocolAddresses, hr, hl]
  unfold HandshakeTryDecrypt0.evalTryDecryptWithState
  rw [hser]

theorem dirGetOpt_opk_nonempty_of_evalGetPreKey
    {entries : FsPath → Option FsEntry} {chOpk : DirChanges} {opkId : BitVec 32}
    {rec : PreKeyRecord}
    (h : evalGetPreKey entries chOpk opkId = some rec) :
    ∃ b rest, dirGetOpt entries oneTimePreKeysDirBytes chOpk (decimalBytes opkId.toNat) =
      some (b :: rest) := by
  unfold evalGetPreKey at h
  cases hd : dirGetOpt entries oneTimePreKeysDirBytes chOpk (decimalBytes opkId.toNat) with
  | none => rw [hd] at h; cases h
  | some bs =>
    cases bs with
    | nil => rw [hd] at h; cases h
    | cons b rest => exact ⟨b, rest, rfl⟩

/-! ## 2. Quantitative Heap & Stack Budgets -/

@[expose] def handshakeDecPrekeyPhys
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (n : Nat) : Nat :=
  max 151000000 (54000000 + pops.consumeMkPhys + pops.spqrRecvPhys + n) +
  11 * pops.callPhys +
  2 * sops.sessPollPhys + sops.spkPollPhys + sops.kpkPollPhys +
  3 * sops.keyPollPhys + 4 * sops.pollPhys

@[expose] def handshakeDecPrekeySlots
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (_n : Nat) : Nat :=
  max 61000 (18400 + pops.consumeMkSlots + pops.spqrRecvSlots) +
  11 * pops.callSlots +
  2 * sops.sessPollSlots + sops.spkPollSlots + sops.kpkPollSlots +
  3 * sops.keyPollSlots + 4 * sops.pollSlots

@[expose] def handshakeDecPrekeyStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  16384 + tryDecryptStackNeed m pops + pops.callStack + sops.pollStack +
    m.mallocStackNeed + m.freeStackNeed + m.reallocStackNeed

theorem tryDecryptPhysCost_le_linear (pops : CliProtocolModelOps) (ctLen : Nat) :
    tryDecryptPhysCost pops ctLen ≤
      pops.consumeMkPhys + pops.spqrRecvPhys + 7 * pops.callPhys + 5500000 + ctLen := by
  unfold tryDecryptPhysCost
  have h1 := mallocPhysCost_le_linear 33
  have h2 := mallocPhysCost_le_linear 32
  have h3 := mallocPhysCost_le_linear 23
  have h4 := mallocPhysCost_le_linear ctLen
  omega

theorem tryDecryptSlotsCost_le_const (pops : CliProtocolModelOps) (ctLen : Nat) :
    tryDecryptSlotsCost pops ctLen ≤
      pops.consumeMkSlots + pops.spqrRecvSlots + 7 * pops.callSlots + 320 := by
  unfold tryDecryptSlotsCost
  have h1 := mallocSlotsCost_le_const 33
  have h2 := mallocSlotsCost_le_const 32
  have h3 := mallocSlotsCost_le_const 23
  have h4 := mallocSlotsCost_le_const ctLen
  omega

theorem standaloneChainEntryPhys_le (ch : ProtoChainData) :
    standaloneChainEntryPhys ch ≤ amortizedProtoChainClonePhys ch + SMALL_POOL_ENTRY_PHYS := by
  unfold standaloneChainEntryPhys; split <;> omega

theorem standaloneChainEntrySlots_le (ch : ProtoChainData) :
    standaloneChainEntrySlots ch ≤ amortizedProtoChainCloneSlots ch + SMALL_POOL_ENTRY_SLOTS := by
  unfold standaloneChainEntrySlots; split <;> omega

/-! ## 3. `.rodata`, Store Vtable, & `PollReadyVecResultOwn` Relocation Helpers -/

theorem hrm_ctx_lanon_20 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_20Atom.id) .discarded
      lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes :=
  Entails.trans (hrm_ctx_hs_data2 h) (Entails.trans
    (by unfold CliHandshakeDataCtxPart2; sep_cancel)
    (roDataAtomLoaded_noRelocs rfl (by decide)))

private theorem proj_data3_ro {pl : LinkPlacement} {ctx : SepProp}
    (atom : ObjDataAtom)
    (hsel : CliHandshakeDataCtxPart3 pl ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide)
    (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes :=
  Entails.trans (hrm_ctx_hs_data3 h)
    (Entails.trans hsel (roDataAtomLoaded_noRelocs hnorel hlen))

theorem hrm_ctx_lanon_83 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_83Atom.id) .discarded
      lanon_f338034f43cf1bed19add95adef97012_83Atom.bytes :=
  proj_data3_ro _ (by unfold CliHandshakeDataCtxPart3; sep_cancel) rfl (by decide) h

theorem hrm_ctx_lanon_86 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_86Atom.id) .discarded
      lanon_f338034f43cf1bed19add95adef97012_86Atom.bytes :=
  proj_data3_ro _ (by unfold CliHandshakeDataCtxPart3; sep_cancel) rfl (by decide) h

theorem hrm_ctx_lanon_88 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_88Atom.id) .discarded
      lanon_f338034f43cf1bed19add95adef97012_88Atom.bytes :=
  proj_data3_ro _ (by unfold CliHandshakeDataCtxPart3; sep_cancel) rfl (by decide) h

theorem hrm_ctx_lanon_89 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_89Atom.id) .discarded
      lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes :=
  proj_data3_ro _ (by unfold CliHandshakeDataCtxPart3; sep_cancel) rfl (by decide) h

theorem hrm_ctx_hs_cst16_20 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr libsignal_cli_handshake_cst16_off20Atom.id) .discarded
      libsignal_cli_handshake_cst16_off20Atom.bytes :=
  proj_data3_ro _ (by unfold CliHandshakeDataCtxPart3; sep_cancel) rfl (by decide) h

theorem hrm_ctx_hs_cst16_30 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr libsignal_cli_handshake_cst16_off30Atom.id) .discarded
      libsignal_cli_handshake_cst16_off30Atom.bytes :=
  proj_data3_ro _ (by unfold CliHandshakeDataCtxPart3; sep_cancel) rfl (by decide) h

theorem hrm_ctx_hs_cst16_40 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr libsignal_cli_handshake_cst16_off40Atom.id) .discarded
      libsignal_cli_handshake_cst16_off40Atom.bytes :=
  proj_data3_ro _ (by unfold CliHandshakeDataCtxPart3; sep_cancel) rfl (by decide) h

private theorem proj_vt {pl : LinkPlacement} {ctx A : SepProp} [SepPersistent ctx]
    (h : ctx ⊢ CliHrmLoadedCtx pl) (hsel : StoresTraitVtablesLoaded pl ⊢ A) : ctx ⊢ A :=
  Entails.trans (stores_trait_vtables_of_hrm_ctx h) hsel

theorem vt_slot_load_session {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 24#64) .discarded (pl.symAddr loadSessionSym) :=
  proj_vt h (by unfold StoresTraitVtablesLoaded; dsimp only; exact pure_sepConj_elim_left fun _ => by sep_cancel)

theorem vt_slot_store_session {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 32#64) .discarded (pl.symAddr storeSessionSym) :=
  proj_vt h (by unfold StoresTraitVtablesLoaded; dsimp only; exact pure_sepConj_elim_left fun _ => by sep_cancel)

theorem vt_slot_get_id_kp {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 24#64) .discarded (pl.symAddr getIdentityKeyPairSym) :=
  proj_vt h (by unfold StoresTraitVtablesLoaded; dsimp only; exact pure_sepConj_elim_left fun _ => by sep_cancel)

theorem vt_slot_get_local_reg {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 32#64) .discarded (pl.symAddr getLocalRegistrationIdSym) :=
  proj_vt h (by unfold StoresTraitVtablesLoaded; dsimp only; exact pure_sepConj_elim_left fun _ => by sep_cancel)

theorem vt_slot_save_id {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 40#64) .discarded (pl.symAddr saveIdentitySym) :=
  proj_vt h (by unfold StoresTraitVtablesLoaded; dsimp only; exact pure_sepConj_elim_left fun _ => by sep_cancel)

theorem vt_slot_is_trusted_id {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 48#64) .discarded (pl.symAddr isTrustedIdentitySym) :=
  proj_vt h (by unfold StoresTraitVtablesLoaded; dsimp only; exact pure_sepConj_elim_left fun _ => by sep_cancel)

theorem vt_slot_get_opk {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr preKeyStoreVtAtom.id + 24#64) .discarded (pl.symAddr getPreKeySym) :=
  proj_vt h (by unfold StoresTraitVtablesLoaded; dsimp only; exact pure_sepConj_elim_left fun _ => by sep_cancel)

theorem vt_slot_remove_opk {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr preKeyStoreVtAtom.id + 40#64) .discarded (pl.symAddr removePreKeySym) :=
  proj_vt h (by unfold StoresTraitVtablesLoaded; dsimp only; exact pure_sepConj_elim_left fun _ => by sep_cancel)

theorem vt_slot_get_spk {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr signedPreKeyStoreVtAtom.id + 24#64) .discarded (pl.symAddr getSignedPreKeySym) :=
  proj_vt h (by unfold StoresTraitVtablesLoaded; dsimp only; exact pure_sepConj_elim_left fun _ => by sep_cancel)

theorem vt_slot_get_kpk {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr kyberPreKeyStoreVtAtom.id + 24#64) .discarded (pl.symAddr getKyberPreKeySym) :=
  proj_vt h (by unfold StoresTraitVtablesLoaded; dsimp only; exact pure_sepConj_elim_left fun _ => by sep_cancel)

theorem vt_slot_mark_kpk {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr kyberPreKeyStoreVtAtom.id + 40#64) .discarded (pl.symAddr markKyberPreKeyUsedSym) :=
  proj_vt h (by unfold StoresTraitVtablesLoaded; dsimp only; exact pure_sepConj_elim_left fun _ => by sep_cancel)

/-- `RelocAt` instance for `48`-byte `PollReadyVecResultOwn` (`Ok(pt)` or `Err(spe)`). -/
theorem reloc_pollReadyVecResult (block : BitVec 64 → Nat → SepProp)
    (optPt : Option (List (BitVec 8))) :
    RelocAt (fun p => PollReadyVecResultOwn block p optPt) .full 48 := by
  cases optPt with
  | none => exact relocAt_of_relocHead (relocHead_speAny block)
  | some pt =>
    unfold PollReadyVecResultOwn
    refine reloc_exists fun tail16 => ?_
    by_cases htail : tail16.length = 16
    · have h8_24 := reloc_pair (reloc_u64 .full resultOkNeg2Word) (reloc_vecU8 block .full pt)
      have h32_16 : RelocAt (fun p => ptsTo p .full tail16) .full 16 := by
        simpa [htail] using reloc_ptsTo .full tail16
      have h48 := reloc_pure (reloc_pair h8_24 h32_16)
      refine reloc_congr (fun p => ?_) h48
      have hpure : (⌜p.toNat + 48 ≤ 2 ^ 64 ∧ tail16.length = 16⌝ : SepProp) =
          (⌜p.toNat + (8 + 24 + 16) ≤ 2 ^ 64⌝ : SepProp) := by
        congr 1; exact propext ⟨fun h => h.1, fun h => ⟨h, htail⟩⟩
      have h8eq : p + BitVec.ofNat 64 8 = p + 8#64 := rfl
      have h24eq : p + BitVec.ofNat 64 (8 + 24) = p + 32#64 := rfl
      rw [h8eq, h24eq, ← hpure]; sep_perm
    · intro src _ _
      exact pure_sepConj_elim_left fun ⟨_, ht⟩ => absurd ht htail

/-! ## 4. Boxed-Future Raw Deallocation Envelope & Closure Saved-Register Bundle -/

/-- Uniform raw deallocation ownership for a completed `Box<dyn Future>` of size `sz`. -/
@[expose] def BoxedFutRawOwn (block : BitVec 64 → Nat → SepProp) (futPtr : BitVec 64) (sz : Nat) : SepProp :=
  ⌜futPtr ≠ 0#64 ∧ futPtr.toNat % 8 = 0 ∧ futPtr.toNat + sz ≤ 2 ^ 64⌝ ∗
  ptsToUninit futPtr sz ∗
  block futPtr sz

private theorem reloc_u32_full (w : BitVec 32) : RelocAt (fun p => ptsToU32 p .full w) .full 4 := by
  simpa [ptsToU32] using reloc_ptsTo .full (leBytes32 w)

private theorem reloc_u8_full (b : BitVec 8) : RelocAt (fun p => ptsToU8 p .full b) .full 1 :=
  reloc_ptsTo .full [b]

private theorem boxedFut_raw_of_reloc {block : BitVec 64 → Nat → SepProp} {fp : BitVec 64}
    {m k sz : Nat} {P : BitVec 64 → SepProp} {Q : SepProp}
    (hrel : RelocAt P .full m) (hsz : m + k = sz)
    (hent : Q ⊢ ⌜fp ≠ 0#64 ∧ fp.toNat % 8 = 0 ∧ fp.toNat + sz ≤ 2 ^ 64⌝ ∗
      (P fp ∗ (ptsToUninit (fp + BitVec.ofNat 64 m) k ∗ block fp sz))) :
    Q ⊢ |==> BoxedFutRawOwn block fp sz := by
  refine Entails.trans hent (pure_sepConj_elim_left fun hp => ?_)
  have hbnd : fp.toNat + m ≤ 2 ^ 64 := by omega
  have hu := Entails.trans
    (sepConj_mono_left (ptsToUninit (fp + BitVec.ofNat 64 m) k ∗ block fp sz) (uninit_of_reloc hrel fp hbnd))
    (bupd_frame_r _ _)
  refine Entails.trans hu (bupd_mono ?_)
  unfold BoxedFutRawOwn
  rw [← sepConj_assoc, ← ptsToUninit_add (by omega), hsz]
  exact pure_sepConj_intro_left hp Entails.rfl

theorem boxedFut16Self_to_raw (block : BitVec 64 → Nat → SepProp) (fp sp : BitVec 64) (st : BitVec 8) :
    BoxedFuture16SelfOwn block fp sp st ⊢ |==> BoxedFutRawOwn block fp 16 := by
  refine boxedFut_raw_of_reloc (reloc_pair (reloc_u64 .full sp) (reloc_u8_full st)) (k := 7) rfl ?_
  unfold BoxedFuture16SelfOwn
  have h1 : fp + BitVec.ofNat 64 8 = fp + 8#64 := rfl
  have h2 : fp + BitVec.ofNat 64 (8 + 1) = fp + 9#64 := rfl
  rw [h1, h2]; sep_frame

theorem boxedFut16Id_to_raw (block : BitVec 64 → Nat → SepProp) (fp sp : BitVec 64) (id : BitVec 32) (st : BitVec 8) :
    BoxedFuture16IdOwn block fp sp id st ⊢ |==> BoxedFutRawOwn block fp 16 := by
  refine boxedFut_raw_of_reloc
    (reloc_pair (reloc_pair (reloc_u64 .full sp) (reloc_u32_full id)) (reloc_u8_full st)) (k := 3) rfl ?_
  unfold BoxedFuture16IdOwn
  have h1 : fp + BitVec.ofNat 64 8 = fp + 8#64 := rfl
  have h2 : fp + BitVec.ofNat 64 (8 + 4) = fp + 12#64 := rfl
  have h3 : fp + BitVec.ofNat 64 (8 + 4 + 1) = fp + 13#64 := rfl
  rw [h1, h2, h3]; sep_frame

theorem boxedFut24Addr_to_raw (block : BitVec 64 → Nat → SepProp) (fp sp ap : BitVec 64) (st : BitVec 8) :
    BoxedFuture24AddrOwn block fp sp ap st ⊢ |==> BoxedFutRawOwn block fp 24 := by
  refine boxedFut_raw_of_reloc
    (reloc_pair (reloc_pair (reloc_u64 .full sp) (reloc_u64 .full ap)) (reloc_u8_full st)) (k := 7) rfl ?_
  unfold BoxedFuture24AddrOwn
  have h1 : fp + BitVec.ofNat 64 8 = fp + 8#64 := rfl
  have h2 : fp + BitVec.ofNat 64 (8 + 8) = fp + 16#64 := rfl
  have h3 : fp + BitVec.ofNat 64 (8 + 8 + 1) = fp + 17#64 := rfl
  rw [h1, h2, h3]; sep_frame

theorem boxedFut32Ptr3_to_raw (block : BitVec 64 → Nat → SepProp) (fp sp ap kp : BitVec 64) (st : BitVec 8) :
    BoxedFuture32Ptr3Own block fp sp ap kp st ⊢ |==> BoxedFutRawOwn block fp 32 := by
  refine boxedFut_raw_of_reloc
    (reloc_pair (reloc_pair (reloc_pair (reloc_u64 .full sp) (reloc_u64 .full ap)) (reloc_u64 .full kp))
      (reloc_u8_full st)) (k := 7) rfl ?_
  unfold BoxedFuture32Ptr3Own
  have h1 : fp + BitVec.ofNat 64 8 = fp + 8#64 := rfl
  have h2 : fp + BitVec.ofNat 64 (8 + 8) = fp + 16#64 := rfl
  have h3 : fp + BitVec.ofNat 64 (8 + 8 + 8) = fp + 24#64 := rfl
  have h4 : fp + BitVec.ofNat 64 (8 + 8 + 8 + 1) = fp + 25#64 := rfl
  rw [h1, h2, h3, h4]; sep_frame

theorem boxedFut32Trust_to_raw (block : BitVec 64 → Nat → SepProp) (fp sp ap kp : BitVec 64) (d st : BitVec 8) :
    BoxedFuture32TrustOwn block fp sp ap kp d st ⊢ |==> BoxedFutRawOwn block fp 32 := by
  refine boxedFut_raw_of_reloc
    (reloc_pair (reloc_pair (reloc_pair (reloc_pair (reloc_u64 .full sp) (reloc_u64 .full ap))
      (reloc_u64 .full kp)) (reloc_u8_full st)) (reloc_u8_full d)) (k := 6) rfl ?_
  unfold BoxedFuture32TrustOwn
  have h1 : fp + BitVec.ofNat 64 8 = fp + 8#64 := rfl
  have h2 : fp + BitVec.ofNat 64 (8 + 8) = fp + 16#64 := rfl
  have h3 : fp + BitVec.ofNat 64 (8 + 8 + 8) = fp + 24#64 := rfl
  have h4 : fp + BitVec.ofNat 64 (8 + 8 + 8 + 1) = fp + 25#64 := rfl
  have h5 : fp + BitVec.ofNat 64 (8 + 8 + 8 + 1 + 1) = fp + 26#64 := rfl
  rw [h1, h2, h3, h4, h5]; sep_frame

theorem boxedFut32MarkKyber_to_raw (block : BitVec 64 → Nat → SepProp)
    (fp sp bp : BitVec 64) (id sid : BitVec 32) (st : BitVec 8) :
    BoxedFuture32MarkKyberOwn block fp sp bp id sid st ⊢ |==> BoxedFutRawOwn block fp 32 := by
  refine boxedFut_raw_of_reloc
    (reloc_pair (reloc_pair (reloc_pair (reloc_pair (reloc_u64 .full sp) (reloc_u64 .full bp))
      (reloc_u32_full id)) (reloc_u32_full sid)) (reloc_u8_full st)) (k := 7) rfl ?_
  unfold BoxedFuture32MarkKyberOwn
  have h1 : fp + BitVec.ofNat 64 8 = fp + 8#64 := rfl
  have h2 : fp + BitVec.ofNat 64 (8 + 8) = fp + 16#64 := rfl
  have h3 : fp + BitVec.ofNat 64 (8 + 8 + 4) = fp + 20#64 := rfl
  have h4 : fp + BitVec.ofNat 64 (8 + 8 + 4 + 4) = fp + 24#64 := rfl
  have h5 : fp + BitVec.ofNat 64 (8 + 8 + 4 + 4 + 1) = fp + 25#64 := rfl
  rw [h1, h2, h3, h4, h5]; sep_frame

/-- Saved `d8, d9, x19..x30` callee-saved register area (`112 = 0x70` B) at `saveBase = rb0.sp - 0x70`. -/
@[expose] def MdpSavedRegs (saveBase : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo saveBase .full (leBytes64 (rb0.simd.v9.truncate 64) ++ leBytes64 (rb0.simd.v8.truncate 64)) ∗
  ptsTo (saveBase + 0x10#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (saveBase + 0x20#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  ptsTo (saveBase + 0x30#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (saveBase + 0x40#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (saveBase + 0x50#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (saveBase + 0x60#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

/-- Preserves `v10..v15` low 64-bit halves (since `message_decrypt_prekey_closure` saves `d8, d9` on
stack and never touches `v10..v15`). -/
@[expose] def SimdV10To15Eq (r0 r : MachineRegs) : Prop :=
  r.simd.v10.truncate 64 = r0.simd.v10.truncate 64 ∧
  r.simd.v11.truncate 64 = r0.simd.v11.truncate 64 ∧
  r.simd.v12.truncate 64 = r0.simd.v12.truncate 64 ∧
  r.simd.v13.truncate 64 = r0.simd.v13.truncate 64 ∧
  r.simd.v14.truncate 64 = r0.simd.v14.truncate 64 ∧
  r.simd.v15.truncate 64 = r0.simd.v15.truncate 64

theorem simdV10To15Eq_refl (r : MachineRegs) : SimdV10To15Eq r r :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem simdV10To15Eq_step {r0 r1 r1' r2 : MachineRegs} (h1 : SimdV10To15Eq r0 r1)
    (h2 : CalleeSavedPreserved r1' r2)
    (h10 : r1'.simd.v10 = r1.simd.v10 := by rfl)
    (h11 : r1'.simd.v11 = r1.simd.v11 := by rfl)
    (h12 : r1'.simd.v12 = r1.simd.v12 := by rfl)
    (h13 : r1'.simd.v13 = r1.simd.v13 := by rfl)
    (h14 : r1'.simd.v14 = r1.simd.v14 := by rfl)
    (h15 : r1'.simd.v15 = r1.simd.v15 := by rfl) :
    SimdV10To15Eq r0 r2 := by
  rcases h1 with ⟨e10, e11, e12, e13, e14, e15⟩
  exact ⟨h2.d10_eq.trans (by rw [h10]; exact e10),
         h2.d11_eq.trans (by rw [h11]; exact e11),
         h2.d12_eq.trans (by rw [h12]; exact e12),
         h2.d13_eq.trans (by rw [h13]; exact e13),
         h2.d14_eq.trans (by rw [h14]; exact e14),
         h2.d15_eq.trans (by rw [h15]; exact e15)⟩

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
