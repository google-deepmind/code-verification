/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.PrekeyReject.BaseFixture
public import BugInjection.Proofs.Computational.PrekeyReject.RecvRefute
public import BugInjection.Proofs.Computational.SynOpk.Ops
public import BugInjection.Proofs.Computational.SynOpk.MdpCommon
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainBridge8 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.LinkPureLaws
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainBridge3
import LibsignalBinary.Proofs.Cli.MainBridge5
import BugInjection.Proofs.Computational.SynOpk.RecvRefute
import BugInjection.Proofs.Computational.SynOpk.Bug04Witness
import BugInjection.Proofs.Computational.SynOpk.PromotedFixture

/-!
# Shared Image-Free Computational Witness for Downgraded v3 `PreKeySignalMessage` Bugs

Constructs the concrete `0x33` (v3 outer header, `messageVersion = 3#8`, `preKeyId = none`)
`PreKeySignalMessage` witness shared by `Natural/Bug08` (`natural-08-prekey-version-lt-bound`)
and `Synthetic/Bug14` (`synthetic-prekey-start-v3-accept`):
- `v3Body := prekeyBodyWith 0x33#8 (kyberKey (List.Vector.replicate 1568 0#8))`
- `v3_pksm_rejected`: proves `PksmRejectedAt prekeyStB v3Body` under Clause 6 (PR #1730),
  because `v3Pm.messageVersion = 3#8 ≠ 4#8` so `pkToE? v3Pm = none`.
- `v3DecPrekeyDom` / `v3DecPrekeyEval`: narrow fresh-Bob PQXDH domain & evaluator for v3
  messages with `preKeyId = none` (skipping both `get_pre_key` and `remove_pre_key`).
- `v3_recv_exec_and_ne`: proves `cliExecPre` holds for `v3Hops` and `cliExecEval` exits `0`
  (refuting Clause 6's required exit `1`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.PrekeyReject.V3Witness

open Arm64 (FS_SAFE_MAX_FILESIZE FsEntry FsPath FsTree)
open Arm64.Process (bytesOfString initFsState)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.LibsignalSession (IdentityKey KeyPair PrivateKey PublicKey currentVersion)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalTripleRatchetRepr (serviceIdParse uuidTryParse)
open CryptoVerification.E2E (
  acceptInput djbKey encodeRecordUnderExtras keyPairOf kyberKey modelPrims wirePrekey
)
open CryptoVerification.SignalSession (
  Cmd PksmRejectedAt PqParty PqxdhPartyInSpecDomain cliProcessInputs filesOf partyAddress
  pkToE? pksmParse pqRecvInputs realCrypto realPEParams realPqxdhPrims stdinCapBytes
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor addrOfParty pqInputsFor pqRecvInputsFor
  pqRecvInputsFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
  validAddressPair_partyAddress validCliAddress_partyAddress
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool kemKeyPairOpt)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (curveKeyPairDecode)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  DirValidRead SpkFileBounded baseKeysSuffixBytes dirUpsert evalGetIdentityKeyPair
  evalGetKyberPreKey evalGetLocalRegId evalGetSignedPreKey evalLoadSession
  evalMarkKyberUsed evalPeerIdentity idKeyPairFileBytes identitiesDirBytes
  lastResortKyberDirBytes oneTimeKyberDirBytes regIdFileBytes sessionsDirBytes
  signedPreKeysDirBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (addressTextBytes decimalBytes)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (SessionTargetReady)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (evalTryDecryptWithState)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps cliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  isSameAccountBool_validPair serviceIdParse_validCliName validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  dirValidRead_pqInputsFor spkFileBounded_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  commit_prekey_recv_fsView_for evalLoadSession_pqInputsFor evalMarkKyberUsed_pqInputsFor
  ext_dirValidRead_nil ext_spkFileBounded_nil pksmParse_bounds storesEval_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval cliExecPre cliExec_valid_of_run cmdEffInput cmdIsSend cmdToCallVal
  cmdWithinStdinCap sessionTargetReady_of_bobInit_for
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval)
open BugInjection.Proofs.Computational.SynOpk.RecvRefute (dummyUnreachedPrims)
open BugInjection.Proofs.Computational.SynOpk.PromotedFixture (
  klrPub klrSec meB spkPriv
)
open BugInjection.Proofs.Computational.SynOpk.Bug04Witness (
  bug04BasePub bug04KlrRec bug04KlrSec_terminates bug04Pt
)
open BugInjection.Proofs.Computational.SynOpk.Ops (
  aesCbcEncrypt_len_1 evalTryDecryptWithState_synOpk mkSynOpkHops sessionTargetReady_to_synOpk
  synOpkProtocolOps synOpkProtocolOps_bobEval synOpkProtocolOps_promoteMatch
  synOpkProtocolOps_promoteMatchingBounded
)
open BugInjection.Proofs.Computational.SynOpk.MdpCommon (FreshBobCloneShape)
open BugInjection.Proofs.Computational.PrekeyReject.BaseFixture (
  curveKeyPairDecode_spkPriv kemKeyPairOpt_klr pksmParse_prekeyBodyWith prekeyBobSd
  prekeyBodyWith prekeyBodyWith_stdin_cap prekeyCt prekeyDk prekeyGB0 prekeyGB' prekeyKSec
  prekeyMsg prekeyMsgHdr prekeyPmWith prekeyPqr0 prekeySd'' prekeySm prekeySm_serialized_len_le
  prekeyStB prekeyStB_in_domain prekeyXB' prekey_acceptKeys_eq prekey_evalTryDecrypt_ok
  prekey_freshBobCloneShape prekey_markKyberUsed_eq prekey_sessEnc_and_bounded
)

/-! ## 1. Narrow Mutated `decrypt_prekey` Domain & Evaluator for Downgraded v3 Messages -/

/-- Narrow precondition for mutated `decrypt_prekey` + `message_decrypt_prekey::{closure#0}`
accepting downgraded v3 (`0x33`, `messageVersion = 3#8`) `PreKeySignalMessage` frames on a
fresh Bob PQXDH receive with `preKeyId = none` (skipping both `get_pre_key` and
`remove_pre_key`). -/
@[expose] def v3DecPrekeyDom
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
  pm.messageVersion = 3#8 ∧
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
  (∃ spkRec ourSpkKp kp kpkRec kpkPub kpkSec ourIk ourIdSk bobSd0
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
    pm.preKeyId = none ∧
    evalGetIdentityKeyPair tree.entries chIdOwn = some (ourIk, ourIdSk) ∧
    synOpkProtocolOps.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec
      kp.ciphertext none (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp =
      .ok bobSd0 ∧
    evalGetLocalRegId tree.entries chIdOwn = some localRegId ∧
    let bobSd := { bobSd0 with remoteRegistrationId := pm.registrationId
                               localRegistrationId := localRegId }
    (if bobSd.sessionVersion == 0#32 then 2#32 else bobSd.sessionVersion) =
      pm.message.messageVersion.zeroExtend 32 ∧
    SessionTargetReady realCrypto.F realPqxdhPrims.K synOpkProtocolOps bobSd pm
      rName rDev lName lDev tape ∧
    FreshBobCloneShape bobSd ∧
    evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synOpkProtocolOps
      bobSd pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape =
      .ok (pt, sd'') ∧
    evalMarkKyberUsed tree.entries chKpkOt chKpkLr kp.preKeyId pm.signedPreKeyId pm.baseKey =
      (true, chKpkOt', chKpkLr') ∧
    cliStoresSpqrOps.sessSerBounded [] (some sd'') ∧
    cliStoresSpqrOps.sessEnc [] (some sd'') = some serBs)

/-- Pure mutated `decrypt_prekey` evaluator for downgraded v3 messages (`preKeyId = none`,
skipping the `pm.messageVersion == 3` rejection check). -/
@[expose] noncomputable def v3DecPrekeyEval
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) :
    HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges × DirChanges ×
      DirChanges × DirChanges) :=
  match evalGetSignedPreKey entries chSpk pm.signedPreKeyId with
  | none => .err
  | some spkRec =>
    match curveKeyPairDecode spkRec.publicKey spkRec.privateKey with
    | .error _ => .err
    | .ok ourSpkKp =>
      match pm.kyberPayload with
      | none => .err
      | some kp =>
        match evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId with
        | none => .err
        | some kpkRec =>
          match kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey with
          | none => .err
          | some (kpkPub, kpkSec) =>
            match evalGetIdentityKeyPair entries chIdOwn with
            | none => .err
            | some (ourIk, ourIdSk) =>
              let selfSess := isSameAccountBool ourIk lName pm.identityKey rName
              match synOpkProtocolOps.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
                  kpkPub kpkSec kp.ciphertext none selfSess ourSpkKp with
              | .error _ => .err
              | .ok bobSd0 =>
                match evalGetLocalRegId entries chIdOwn with
                | none => .err
                | some localRegId =>
                  let bobSd := { bobSd0 with remoteRegistrationId := pm.registrationId
                                             localRegistrationId := localRegId }
                  match evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synOpkProtocolOps
                      bobSd pm.message .preKey rName (rDev.zeroExtend 32)
                      lName (lDev.zeroExtend 32) tape with
                  | .panic => .panic
                  | .err => .err
                  | .ok (pt, sd'') =>
                    let chPeers' := dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize
                    let (ok, chKpkOt', chKpkLr') :=
                      evalMarkKyberUsed entries chKpkOt chKpkLr kp.preKeyId
                        pm.signedPreKeyId pm.baseKey
                    if !ok then .err
                    else match cliStoresSpqrOps.sessEnc [] (some sd'') with
                      | none => .err
                      | some serBs =>
                        .ok (pt, chIdOwn, chPeers', chKpkOt', chKpkLr', chOpk,
                          dirUpsert chSess (addressTextBytes rName rDev) serBs)

/-- Evaluates `v3DecPrekeyEval` cleanly to `.ok` from its witness components. -/
theorem v3DecPrekeyEval_ok_of
    {entries : FsPath → Option FsEntry} {pm : PreKeySignalMessage}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges}
    {tape : List (BitVec 8)}
    {spkRec : CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure}
    {ourSpkKp : KeyPair} {kp : CryptoGames.LibsignalSessionApi.KyberPayload}
    {kpkRec : CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure}
    {kpkPub kpkSec : List (BitVec 8)} {ourIk : IdentityKey} {ourIdSk : PrivateKey}
    {bobSd0 : ProtoSessionData} {localRegId : BitVec 32}
    {pt serBs : List (BitVec 8)} {sd'' : ProtoSessionData}
    {chKpkOt' chKpkLr' : DirChanges}
    (hspk : evalGetSignedPreKey entries chSpk pm.signedPreKeyId = some spkRec)
    (hspk_dec : curveKeyPairDecode spkRec.publicKey spkRec.privateKey = .ok ourSpkKp)
    (hkp : pm.kyberPayload = some kp)
    (hkpk : evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId = some kpkRec)
    (hkem : kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec))
    (hid : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk))
    (hbob : synOpkProtocolOps.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
      kpkPub kpkSec kp.ciphertext none (isSameAccountBool ourIk lName pm.identityKey rName)
      ourSpkKp = .ok bobSd0)
    (hreg : evalGetLocalRegId entries chIdOwn = some localRegId)
    (htd : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synOpkProtocolOps
      { bobSd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := localRegId }
      pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape =
      .ok (pt, sd''))
    (hmk : evalMarkKyberUsed entries chKpkOt chKpkLr kp.preKeyId pm.signedPreKeyId pm.baseKey =
      (true, chKpkOt', chKpkLr'))
    (henc : cliStoresSpqrOps.sessEnc [] (some sd'') = some serBs) :
    v3DecPrekeyEval entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape =
    .ok (pt, chIdOwn, dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize,
      chKpkOt', chKpkLr', chOpk, dirUpsert chSess (addressTextBytes rName rDev) serBs) := by
  unfold v3DecPrekeyEval
  rw [hspk]; dsimp only
  rw [hspk_dec]; dsimp only
  rw [hkp]; dsimp only
  rw [hkpk]; dsimp only
  rw [hkem]; dsimp only
  rw [hid]; dsimp only
  rw [hbob]; dsimp only
  rw [hreg]; dsimp only
  rw [htd]; dsimp only
  rw [hmk]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [henc]

/-- Whole-CLI HRM model operations for downgraded v3 `PreKeySignalMessage` mutants. -/
@[expose] noncomputable def v3Hops : CliHrmModelOps :=
  mkSynOpkHops v3DecPrekeyDom v3DecPrekeyEval

/-! ## 2. Concrete `0x33` (v3) Wire Body & Clause-6 Rejection -/

/-- Valid 1,569-byte Kyber ciphertext (`0x08 ‖ 0x00^1568`). -/
@[expose] def v3CtBs : List (BitVec 8) :=
  kyberKey (List.Vector.replicate 1568 0#8)

theorem v3CtBs_length : v3CtBs.length = 1569 := by
  simp [v3CtBs, kyberKey]

/-- Downgraded v3 (`0x33`) `PreKeySignalMessage` body carrying valid Kyber payload `v3CtBs`. -/
@[expose] noncomputable def v3Body : List (BitVec 8) :=
  prekeyBodyWith 0x33#8 v3CtBs

/-- Parsed `PreKeySignalMessage` for `v3Body` (`messageVersion = 3#8`, `preKeyId = none`). -/
@[expose] noncomputable def v3Pm : PreKeySignalMessage :=
  prekeyPmWith 0x33#8 v3CtBs

theorem v3Body_parse : pksmParse v3Body = some v3Pm :=
  pksmParse_prekeyBodyWith 0x33#8 v3CtBs (by decide) (by rw [v3CtBs_length]; decide)

theorem v3Body_stdin_cap : (wirePrekey :: v3Body).length ≤ stdinCapBytes :=
  prekeyBodyWith_stdin_cap 0x33#8 v3CtBs (by rw [v3CtBs_length]; decide)

/-- `v3Body` is rejected under Clause 6 at `prekeyStB` (`pkToE? v3Pm = none` because
`v3Pm.messageVersion = 3#8 ≠ 4#8`). -/
theorem v3_pksm_rejected : PksmRejectedAt prekeyStB v3Body := by
  refine Or.inr ⟨v3Pm, v3Body_parse, ?_, fun x g h => by simp [prekeyStB] at h⟩
  unfold pkToE? v3Pm prekeyPmWith
  simp

/-! ## 3. Pure Execution & Refutation Witness (`cliExecPre` ∧ exit `0 ≠ 1`) -/

/-- Main image-free refutation witness shared by `Natural/Bug08` and `Synthetic/Bug14`:
`cliExecPre` holds for `v3Hops` on `prekeyStB` receiving `wirePrekey :: v3Body`,
and `cliExecEval` exits `0` (refuting Clause 6's required exit `1`). -/
theorem v3_recv_exec_and_ne :
    let inp := pqRecvInputs realPEParams prekeyStB (wirePrekey :: v3Body) 0#256
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.recv (partyAddress prekeyStB.party.other)
    cliExecPre (cliRunDom v3Hops) (cliRunEval v3Hops) cmd fs0.tree
      (keyToBytes32 0#256) (wirePrekey :: v3Body) ∧
    cliExecEval (cliRunEval v3Hops) cmd fs0 (keyToBytes32 0#256)
      (wirePrekey :: v3Body) ≠ .exited 1 [] (filesOf inp.files) := by
  intro inp fs0 cmd
  have hpair := validAddressPair_partyAddress
  have hdom : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A)
      (partyAddress .B) prekeyStB :=
    (pqxdhPartyInSpecDomainFor_partyAddress_iff).mpr prekeyStB_in_domain
  have hlaws := cliProtocolFullLawsFor_holds
  have hcap : (wirePrekey :: v3Body).length ≤ stdinCapBytes := v3Body_stdin_cap
  have hfs0_tree_eq : fs0.tree = (initFsState (cliProcessInputs
      (pqInputsFor realPEParams (partyAddress .A) (partyAddress .B) prekeyStB cmd []
        (keyToBytes32 0#256) (wirePrekey :: v3Body)))).tree := by
    dsimp only [fs0, inp, cmd]
    rw [← pqRecvInputsFor_partyAddress]
    rfl
  have hfs0_eq : fs0.entries = (initFsState (cliProcessInputs
      (pqInputsFor realPEParams (partyAddress .A) (partyAddress .B) prekeyStB cmd []
        (keyToBytes32 0#256) (wirePrekey :: v3Body)))).entries :=
    congrArg FsTree.entries hfs0_tree_eq
  set rName := bytesOfString (partyAddress .A).name
  set rDev := BitVec.ofNat 8 (partyAddress .A).device
  set lName := bytesOfString (partyAddress .B).name
  set lDev := BitVec.ofNat 8 (partyAddress .B).device
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := prekeyStB) (cmd := cmd)
    (extra := []) (coins := keyToBytes32 0#256) (stdin := wirePrekey :: v3Body)
    hpair nofun nofun
  have hspk_b := spkFileBounded_pqInputsFor hpair hdom (cmd := cmd) (extra := [])
    (coins := keyToBytes32 0#256) (stdin := wirePrekey :: v3Body) nofun nofun
  have hstores := storesEval_pqInputsFor hpair hdom (cmd := cmd) (extra := [])
    (coins := keyToBytes32 0#256) (stdin := wirePrekey :: v3Body) nofun nofun
  have hload := evalLoadSession_pqInputsFor hlaws hpair hdom (cmd := cmd) (extra := [])
    (coins := keyToBytes32 0#256) (stdin := wirePrekey :: v3Body) nofun nofun
  have hres_own : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress?
      fs0.entries [] = some (lName, lDev) := by rw [hfs0_eq]; exact hstores.1
  have hload' : evalLoadSession cliStoresSpqrOps.sessDec fs0.entries [] rName rDev =
      some none := by rw [hfs0_eq]; exact hload
  have hpeer' : evalPeerIdentity fs0.entries [] rName = some none := by
    rw [hfs0_eq]; exact hstores.2.2.2.1
  have hacc_inp : acceptInput realPEParams meB prekeyKSec prekeyMsg =
      acceptInput realPEParams meB prekeyKSec prekeyMsgHdr := rfl
  have hacc_pre : SignalPqxdh.Model.acceptKeys (modelPrims dummyUnreachedPrims realPEParams)
      (acceptInput realPEParams meB prekeyKSec prekeyMsg) = some prekeyDk := by
    rw [hacc_inp]; exact prekey_acceptKeys_eq
  have hbob_law := hlaws.bobEval_typed_eq dummyUnreachedPrims .B meB prekeyKSec prekeyMsg
    rfl rfl (by intro _ _ _ h; cases h) rfl
  rw [hacc_pre] at hbob_law
  dsimp only at hbob_law
  obtain ⟨bobSd0, hbob_ev, hbob_sd_eq⟩ := hbob_law
  have hsame : isSameAccountBool ⟨(keyPairOf realCrypto meB.idPriv).publicKey⟩ lName
      v3Pm.identityKey rName = false :=
    isSameAccountBool_validPair hpair .B
      ⟨(keyPairOf realCrypto meB.idPriv).publicKey⟩ ⟨⟨prekeyMsg.idPub⟩⟩
  have hbob_ev_syn : synOpkProtocolOps.bobEval ⟨(keyPairOf realCrypto meB.idPriv).publicKey⟩
      (keyPairOf realCrypto meB.idPriv).privateKey (keyPairOf realCrypto spkPriv)
      v3Pm.identityKey v3Pm.baseKey klrPub.toList klrSec.toList v3CtBs
      none (isSameAccountBool ⟨(keyPairOf realCrypto meB.idPriv).publicKey⟩ lName
        v3Pm.identityKey rName) (keyPairOf realCrypto spkPriv) = .ok bobSd0 := by
    rw [synOpkProtocolOps_bobEval, hsame]
    exact hbob_ev
  have hbob_sd_eq' : ({ bobSd0 with
      remoteRegistrationId := v3Pm.registrationId
      localRegistrationId := meB.regId } : ProtoSessionData) = prekeyBobSd := hbob_sd_eq
  have hcanon_cap : (wirePrekey :: prekeyMsg.bytes).length ≤ stdinCapBytes :=
    prekeyBodyWith_stdin_cap (CryptoGames.LibsignalSession.versionByte currentVersion) v3CtBs
      (by rw [v3CtBs_length]; decide)
  have hcanon_parse : pksmParse prekeyMsg.bytes =
      some (prekeyPmWith (CryptoGames.LibsignalSession.versionByte currentVersion) v3CtBs) :=
    pksmParse_prekeyBodyWith (CryptoGames.LibsignalSession.versionByte currentVersion) v3CtBs
      (by decide) (by rw [v3CtBs_length]; decide)
  have hstr_cli := (sessionTargetReady_of_bobInit_for hlaws hpair (st := prekeyStB)
    (k := prekeyKSec) (m := prekeyMsg) (dk := prekeyDk) (body := prekeyMsg.bytes)
    (rc := 0#256) hcanon_cap hcanon_parse).1
  have hstr_canon : SessionTargetReady realCrypto.F realPqxdhPrims.K synOpkProtocolOps
      prekeyBobSd (prekeyPmWith (CryptoGames.LibsignalSession.versionByte currentVersion) v3CtBs)
      rName rDev lName lDev (keyToBytes32 0#256) :=
    sessionTargetReady_to_synOpk hstr_cli fun selfS tr htr => by
      obtain ⟨_, hpqr, _, _⟩ := hlaws.trExtract_ok prekeyXB' prekeyGB0 selfS tr htr
      exact ⟨⟨.b2a, prekeyPqr0, by rw [hpqr]; rfl⟩, rfl⟩
  have hstr : SessionTargetReady realCrypto.F realPqxdhPrims.K synOpkProtocolOps
      prekeyBobSd v3Pm rName rDev lName lDev (keyToBytes32 0#256) := by
    rcases hstr_canon with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩
    exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩
  have htd_eval : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synOpkProtocolOps
      prekeyBobSd v3Pm.message .preKey rName (rDev.zeroExtend 32) lName
      (lDev.zeroExtend 32) (keyToBytes32 0#256) = .ok (bug04Pt, prekeySd'') :=
    prekey_evalTryDecrypt_ok
  have hmk_eval := evalMarkKyberUsed_pqInputsFor hpair hdom (cmd := cmd) (extra := [])
    (coins := keyToBytes32 0#256) (stdin := wirePrekey :: v3Body) nofun nofun
    prekeyMsg rfl
  rw [prekey_markKyberUsed_eq] at hmk_eval
  obtain ⟨hmk_ok, hmk_ch⟩ := hmk_eval
  rcases hmk_ch with ⟨_, hkot_abs, _⟩ |
      ⟨hnot_ot, klr', seen', hlr_eq, hcap_seen, hnot_mem, hmk_ch2⟩
  · simp [prekeyStB] at hkot_abs
  have hmk_res : evalMarkKyberUsed fs0.entries [] [] 1#32 1#32 v3Pm.baseKey =
      (true, [], [(decimalBytes 1 ++ baseKeysSuffixBytes,
        CryptoVerification.SignalSession.baseKeysBytes
          (seen' ++ [(1#32, bug04BasePub.bytes)]))]) := by
    rw [hfs0_eq]
    change evalMarkKyberUsed _ [] [] prekeyMsg.kpkId prekeyMsg.spkId ⟨prekeyMsg.baseKey⟩ = _
    rcases hres_eq : evalMarkKyberUsed
        (initFsState (cliProcessInputs (pqInputsFor realPEParams (partyAddress .A)
          (partyAddress .B) prekeyStB cmd [] (keyToBytes32 0#256)
          (wirePrekey :: v3Body)))).entries
        [] [] prekeyMsg.kpkId prekeyMsg.spkId ⟨prekeyMsg.baseKey⟩ with ⟨ok, ot, lr⟩
    rw [hres_eq] at hmk_ok hmk_ch2
    dsimp only at hmk_ok hmk_ch2
    subst hmk_ok
    rcases Prod.mk.inj hmk_ch2 with ⟨rfl, rfl⟩
    rfl
  obtain ⟨hrec_enc, hser_bnd, hrec_len⟩ := prekey_sessEnc_and_bounded
  obtain ⟨_, _, _, _, hmsg_lt, _, _, _⟩ := pksmParse_bounds v3Body_parse
  have hspk_eq : evalGetSignedPreKey fs0.entries [] v3Pm.signedPreKeyId =
      some ⟨1#32, djbKey (keyPairOf realCrypto spkPriv).publicKey.bytes,
        spkPriv.toList, (List.Vector.replicate 64 0#8).toList, 0#64⟩ := by
    rw [hfs0_eq]; exact hstores.2.2.2.2.1 1#32
  have hkpk_eq : evalGetKyberPreKey fs0.entries [] [] 1#32 =
      some ⟨1#32, kyberKey klrPub, 0x08#8 :: klrSec.toList,
        (List.Vector.replicate 64 0#8).toList, 0#64⟩ := by
    rw [hfs0_eq]; exact hstores.2.2.2.2.2.2 1#32
  have hid_eq : evalGetIdentityKeyPair fs0.entries [] =
      some (⟨(keyPairOf realCrypto meB.idPriv).publicKey⟩,
        (keyPairOf realCrypto meB.idPriv).privateKey) := by
    rw [hfs0_eq]; exact hstores.2.1
  have hreg_eq : evalGetLocalRegId fs0.entries [] = some meB.regId := by
    rw [hfs0_eq]; exact hstores.2.2.1
  have hdom_pk : v3DecPrekeyDom fs0.tree v3Pm rName rDev lName lDev
      [] [] [] [] [] [] [] (keyToBytes32 0#256) := by
    have hp_len (Q : CryptoGames.Party) :
        (bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B) Q).name).length ≤ 8180 := by
      cases Q <;> decide
    have hser_le_cap : v3Pm.serialized.length ≤ stdinCapBytes := by
      change v3Body.length ≤ stdinCapBytes
      have := hcap; rw [List.length_cons] at this; omega
    have hcap_val : stdinCapBytes = 1048576 := rfl
    have hmax_req : 1048576 + 4096 ≤ MAX_MALLOC_REQ := by decide
    have hsm_le : v3Pm.message.serialized.length ≤ 528 := prekeySm_serialized_len_le
    have hct_16 : v3Pm.message.ciphertext.length = 16 := by
      change prekeyCt.length = 16; unfold prekeyCt bug04Pt
      exact aesCbcEncrypt_len_1 realCrypto.E _ _ 0x42#8
    have hpq_3 : v3Pm.message.pqRatchet.length = 3 := rfl
    refine ⟨hp_len .A, hp_len .B,
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .A),
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .B),
      by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by decide,
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.2.1 (partyAddress .A) (validCliAddress_of_pair hpair .A) [] nofun,
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.1 (partyAddress .A) (validCliAddress_of_pair hpair .A) [] nofun,
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸ hdvr.2.1 [] nofun,
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.1 [] nofun,
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.2.2.1 v3Pm.signedPreKeyId [] nofun,
      by rw [show fs0.tree.entries = fs0.entries from rfl, hfs0_eq]; exact (ext_spkFileBounded_nil _ _ _).mpr (hspk_b.1 v3Pm.signedPreKeyId),
      by decide, by decide, by decide, by decide, by decide,
      hload', hpeer',
      by rw [synOpkProtocolOps_promoteMatchingBounded]
         exact hlaws.promoteMatchingBounded_nil none hlaws.archiveCurrBounded_none,
      by rw [synOpkProtocolOps_promoteMatch]; exact hlaws.promoteMatch_none _ _, ?_⟩
    have h1569 := v3CtBs_length
    have hmr1569 : 1569 ≤ MAX_MALLOC_REQ := by decide
    refine ⟨⟨1#32, djbKey (keyPairOf realCrypto spkPriv).publicKey.bytes,
        spkPriv.toList, (List.Vector.replicate 64 0#8).toList, 0#64⟩,
      keyPairOf realCrypto spkPriv,
      ⟨1#32, v3CtBs⟩,
      ⟨1#32, kyberKey klrPub, 0x08#8 :: klrSec.toList,
        (List.Vector.replicate 64 0#8).toList, 0#64⟩,
      klrPub.toList, klrSec.toList,
      ⟨(keyPairOf realCrypto meB.idPriv).publicKey⟩,
      (keyPairOf realCrypto meB.idPriv).privateKey,
      bobSd0, meB.regId, bug04Pt, prekeySd'', [],
      [(decimalBytes 1 ++ baseKeysSuffixBytes,
        CryptoVerification.SignalSession.baseKeysBytes
          (seen' ++ [(1#32, bug04BasePub.bytes)]))],
      encodeRecordUnderExtras (fun _ => prekeyXB') prekeyGB',
      hspk_eq, curveKeyPairDecode_spkPriv, rfl,
      by dsimp only; omega, by dsimp only; omega,
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.2.2.2.2.1 1#32 [] nofun,
      by rw [show fs0.tree.entries = fs0.entries from rfl, hfs0_eq]; exact (ext_spkFileBounded_nil _ _ _).mpr (hspk_b.2.1 1#32 [] nofun),
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.2.2.2.2.2.1 1#32 [] nofun,
      by rw [show fs0.tree.entries = fs0.entries from rfl, hfs0_eq]; exact (ext_spkFileBounded_nil _ _ _).mpr (hspk_b.2.2 1#32 [] rfl),
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.2.2.2.2.2.2 1#32 [] nofun,
      hkpk_eq, kemKeyPairOpt_klr, bug04KlrSec_terminates, rfl,
      hid_eq, hbob_ev_syn, hreg_eq, ?_, ?_, ?_, ?_, hmk_res, hser_bnd, hrec_enc⟩
    · rw [hbob_sd_eq']
      have hv : prekeyBobSd.sessionVersion = currentVersion.zeroExtend 32 := rfl
      have hmv : v3Pm.message.messageVersion = currentVersion := rfl
      rw [hv, hmv]; decide
    · rw [hbob_sd_eq']; exact hstr
    · rw [hbob_sd_eq']; exact prekey_freshBobCloneShape
    · rw [hbob_sd_eq']; exact htd_eval
  have hev_pk : v3DecPrekeyEval fs0.entries v3Pm rName rDev lName lDev
      [] [] [] [] [] [] [] (keyToBytes32 0#256) =
      .ok (bug04Pt, [], [(rName, v3Pm.identityKey.publicKey.serialize)], [],
        [(decimalBytes 1 ++ baseKeysSuffixBytes,
          CryptoVerification.SignalSession.baseKeysBytes
            (seen' ++ [(1#32, bug04BasePub.bytes)]))],
        [],
        [(addressTextBytes rName rDev,
          encodeRecordUnderExtras (fun _ => prekeyXB') prekeyGB')]) :=
    v3DecPrekeyEval_ok_of hspk_eq curveKeyPairDecode_spkPriv rfl hkpk_eq kemKeyPairOpt_klr
      hid_eq hbob_ev_syn hreg_eq (by rw [hbob_sd_eq']; exact htd_eval) hmk_res hrec_enc
  set stB1 := { prekeyStB with
    kyberLastResort := [(1#32, bug04KlrRec, [(1#32, bug04BasePub.bytes)])] }
  have hcom_bug := commit_prekey_recv_fsView_for (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := prekeyStB) (st1 := stB1)
    (coins := keyToBytes32 0#256) (stdin := wirePrekey :: v3Body)
    (m := prekeyMsg) (cOt := [])
    (cLr := [(decimalBytes 1 ++ baseKeysSuffixBytes,
      CryptoVerification.SignalSession.baseKeysBytes
        (seen' ++ [(1#32, bug04BasePub.bytes)]))])
    (idA := v3Pm.identityKey) (x' := prekeyXB') (g' := prekeyGB')
    (serBs := encodeRecordUnderExtras (fun _ => prekeyXB') prekeyGB')
    hpair hdom prekey_markKyberUsed_eq
    (Or.inr ⟨hnot_ot, klr', seen', hlr_eq, hcap_seen, hnot_mem, rfl⟩)
    nofun (by unfold FS_SAFE_MAX_FILESIZE; omega)
  have hrun_dom : cliRunDom v3Hops fs0.tree (cmdToCallVal cmd rName rDev) {}
      (cmdEffInput cmd (wirePrekey :: v3Body)) (keyToBytes32 0#256) := by
    dsimp only [cliRunDom, cmdToCallVal, cmdEffInput, cmd, wirePrekey, v3Hops, mkSynOpkHops]
    rw [show fs0.tree.entries = fs0.entries from rfl, hres_own]
    refine ⟨by rw [hfs0_tree_eq]; exact hdvr.1 [] nofun, fun pm' hpm' => ?_⟩
    rw [v3Body_parse] at hpm'; injection hpm' with hEq; subst hEq; exact hdom_pk
  have hrun_ev : cliRunEval v3Hops fs0.entries (cmdToCallVal cmd rName rDev) {}
      (cmdEffInput cmd (wirePrekey :: v3Body)) (keyToBytes32 0#256) =
      .ok ({ identityOwn := [],
             identityPeers := [(rName, v3Pm.identityKey.publicKey.serialize)],
             signed := [], kyberOneTime := [],
             kyberLastResort := [(decimalBytes 1 ++ baseKeysSuffixBytes,
               CryptoVerification.SignalSession.baseKeysBytes
                 (seen' ++ [(1#32, bug04BasePub.bytes)]))],
             oneTime := [],
             sessions := [(addressTextBytes rName rDev,
               encodeRecordUnderExtras (fun _ => prekeyXB') prekeyGB')],
             pubDir := [] }, bug04Pt) := by
    dsimp only [cliRunEval, cmdToCallVal, cmdEffInput, cmd, wirePrekey, v3Hops, mkSynOpkHops]
    rw [hres_own]; dsimp only
    change (match pksmParse v3Body with | none => _ | some pm => _) = _
    rw [v3Body_parse]; dsimp only; rw [hev_pk]
  have hfile_cap : FILE_CAP = 2097152 := rfl
  have hstdin_cap : LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP = stdinCapBytes := rfl
  obtain ⟨hpre, hev⟩ := cliExec_valid_of_run
    (rd := cliRunDom v3Hops) (re := cliRunEval v3Hops)
    cmd (partyAddress .A) fs0 (keyToBytes32 0#256) (wirePrekey :: v3Body)
    (validCliAddress_of_pair hpair .A) rfl
    (by simp [keyToBytes32, hfile_cap])
    (by dsimp only [cmdWithinStdinCap, cmd]; rw [hstdin_cap]; exact decide_eq_true hcap)
    (by simp [cmd, cmdIsSend])
    hrun_dom
    (fun st' out hok => by
      rw [hrun_ev] at hok; injection hok with hp'
      rcases Prod.mk.inj hp' with ⟨rfl, _⟩
      rw [hfs0_tree_eq]; exact hcom_bug.1)
  refine ⟨hpre, ?_⟩
  rw [hev, hrun_ev]
  intro h; cases h

end BugInjection.Proofs.Computational.PrekeyReject.V3Witness
