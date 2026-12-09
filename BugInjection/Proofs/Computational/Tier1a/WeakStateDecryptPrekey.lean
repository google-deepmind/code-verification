/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase
public import BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr1
public import BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey1
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey2a
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey2b
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey3a
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey3b
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey4a
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey4b
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter
public import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.SessionEncode1
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey4
import ProofLib.ABI.FrameAuto

/-!
# Top-Level `Historical/WeakState` `decrypt_prekey` Contract (`WeakStateDecryptPrekey`)

Composes `WeakStateDecryptPrekey{1,2a,2b,3a,3b,4a,4b}` (Stage A + Stage B on the
`Historical/WeakState` old-session fallback path where the newly created Bob
session fails MAC verification and decryption falls back to the archived session
`oldSd`, promotes `oldSd'`, and persists the session) with
`WeakStateTryDecryptErr.try_decrypt_with_state_mac_fail_ok`,
`HandshakeTryDecrypt.try_decrypt_with_state_of_narrow_ctx`, and the clean
`handshakeDecryptPrekeyAtom` outer wrapper (without `CliHrmLoadedCtx`) to prove
`ws_decrypt_prekey_ok` against `HrmSpecs.handshakeDecryptPrekeySpec`.
-/

@[expose] public section

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

namespace BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec CalleeSavedPreserved CodeAtomLoaded Dfrac Entails
  MachineRegs Reaches SepPersistent SepProp StackBelow emp fdCredit fsEntries
  ptsTo ptsToU8 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsToUninit_add
  pure_sepConj_elim_left pure_sepConj_intro_left regsOwn sepConj_assoc
  sepConj_comm sepConj_elim_left sepConj_elim_right sepConj_emp sepConj_mono_left
  sepConj_mono_right sepExists_elim sepExists_intro sepExists_mono
  sepExists_sepConj_right sepImp_intro sepImp_mp emp_sepConj
  stackBelow_free_uninit
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (IdentityKey KeyPair PrivateKey ShaCompress)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (
  cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_f338034f43cf1bed19add95adef97012_1Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (
  RuntimeLoadedCtx RuntimeSatisfiesModule
)
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  KeyPairAt ProstDecodeErrorInnerOwn ProtoSessionData RustVecU8Own
  SessionRecordRawOwn resultOkNeg2Word
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  MaxLogOffCtx ProtocolExtWire decodeVarintSlowCallSpec
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (encodeSessionStructure)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmModelOps DirChanges HrmEval handshakeDecryptPrekeySpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (handshakeDecryptPrekeySym)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliAddressOwn CliHwStorageInv DirOwn PollReadyVecResultOwn
  PreKeySignalMessageOwn addressTextBytes decimalBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  DirValidRead SpkFileBounded StoresTraitVtablesLoaded baseKeysSuffixBytes
  dirGetOpt dirUpsert evalGetIdentityKeyPair evalGetKyberPreKey
  evalGetLocalRegId evalGetSignedPreKey evalLoadSession evalMarkKyberUsed
  evalPeerIdentity idKeyPairFileBytes identitiesDirBytes identityStoreVtAtom
  kyberPreKeyStoreVtAtom lastResortKyberDirBytes oneTimeKyberDirBytes
  preKeyStoreVtAtom regIdFileBytes sessionStoreVtAtom sessionsDirBytes
  signedPreKeyStoreVtAtom signedPreKeysDirBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (
  CliExtStoresSpqr CliStoresSpqrOps
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (
  CliExtProtocol CliProtocolModelOps
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (curveKeyPairDecode)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  isSameAccountBool kemKeyPairOpt
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeDecryptPrekeyAtom messageDecryptPrekeyClosureAtom ptsToU64_pair_eq
  reaches_pure_4th tryDecryptWithStateAtom
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  reaches_forget_ptsTo reaches_merge_uninit reloc_pair reloc_vecU8
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  TryDecryptWithStateBounded evalTryDecryptWithState tryDecryptPhysCost
  tryDecryptSlotsCost tryDecryptStackNeed
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (TryDecryptLoadedCtx)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt (
  try_decrypt_with_state_of_narrow_ctx
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  MdpSavedRegs SimdV10To15Eq handshakeDecPrekeyStack tryDecryptPhysCost_le_linear
  tryDecryptSlotsCost_le_const
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (HandshakeSmallPool)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpArgsBlock MdpFrontArgs MdpFrontArgsValid MdpPpiEnv peerTrustedBool
  regs_eq_of_fields
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter (
  DecryptOuterSavedRegs MdpClosureReadyPost MdpEnvOwn MdpFutureInitOwn
  MdpWakerCtxOwn messageDecryptPrekeyClosureStack
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (
  SessionStructureArchiveBounded sessionDecodePhys sessionDecodeSlots
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c (
  chainMergeSubStack chainMergeSubStack_le
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  mallocPhysCost_le_linear mallocSlotsCost_le_const
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  RelocHead reaches_ptsTo_lt_pow64 relocHead_speAny reloc_ptsTo_len
  split_ptsTo_word128
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_u64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  ptsToU128_pair_eq reaches_apply_sub readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey4 (
  Bug33FreshBobSd
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms (
  WeakStateDecryptPrekeyCtx
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase (
  WeakStatePlacement weakStatePlacement_of_hrm ws_ctx_outer
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr1 (
  TryDecryptMacFailPath
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr (
  try_decrypt_with_state_mac_fail_ok
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey1 (
  ws_mdp_front1
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey2a (
  ws_step4_get_spk ws_step5_get_kpk_no_opk
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey2b (
  ws_step6a_idkp_and_bob ws_step6b_local_reg_promote
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey3a (
  ws_stageb_clone_15a8
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey3b (
  ws_stageb_try1_prev_try2
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey4a (
  ws_stageb_promote_2d50
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey4b (
  ws_stageb_commit_0060
)

attribute [local irreducible] CliHwStorageInv

attribute [local simp]
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16

/-! ## 1. `WeakState` Budgets, Domain, & Fallback Evaluator -/

/-- Physical memory budget for `WeakState`'s two-attempt PreKey fallback path. -/
def wsDecPrekeyPhys (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (n : Nat) : Nat :=
  38000000 + 2 * pops.consumeMkPhys + 2 * pops.spqrRecvPhys + 2 * n +
  25 * pops.callPhys +
  2 * sops.sessPollPhys + sops.spkPollPhys + sops.kpkPollPhys +
  2 * sops.keyPollPhys + 3 * sops.pollPhys

/-- VMA slot budget for `WeakState`'s two-attempt PreKey fallback path. -/
def wsDecPrekeySlots (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  10000 + 2 * pops.consumeMkSlots + 2 * pops.spqrRecvSlots +
  25 * pops.callSlots +
  2 * sops.sessPollSlots + sops.spkPollSlots + sops.kpkPollSlots +
  2 * sops.keyPollSlots + 3 * sops.pollSlots

/-- Pure domain predicate for `WeakState`'s old-session fallback path through
`libsignal_cli_handshake::decrypt_prekey`: loads `some ([], some oldSd)`,
`promote_matching = false`, no OPK (`pm.preKeyId = none`), fresh `bobSd` fails
MAC verification (`TryDecryptMacFailPath`), archived `oldSd` decrypts with
`Ok (pt, oldSd')`, `promote_old_session` archives `bobSd` and promotes `oldSd'`,
and stores commit cleanly. -/
def wsDecPrekeyDom
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr _chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) : Prop :=
  rName.length ≤ 8180 ∧
  pm.message.ciphertext.length ≤ pm.serialized.length ∧
  chIdPeers.length ≤ 64 ∧ chKpkOt.length ≤ 64 ∧
  chKpkLr.length ≤ 64 ∧ chSess.length ≤ 64 ∧
  DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev) ∧
  (∀ bs, dirGetOpt entries sessionsDirBytes chSess
      (addressTextBytes rName rDev) = some bs → bs ≠ [] →
    sops.sessDeserBounded bs) ∧
  ∃ (oldSd : ProtoSessionData),
    evalLoadSession sops.sessDec entries chSess rName rDev =
      some (some ([], some oldSd)) ∧
    DirValidRead entries identitiesDirBytes chIdPeers rName ∧
    (∃ peerOpt, evalPeerIdentity entries chIdPeers rName = some peerOpt ∧
      peerTrustedBool peerOpt pm.identityKey = true) ∧
    pops.promoteMatchingBounded [] (some oldSd) ∧
    pops.promoteMatch [] (some oldSd) pm.messageVersion.toNat
      pm.baseKey.serialize = some (false, [], some oldSd) ∧
    pm.messageVersion ≠ 3#8 ∧
    ∃ (kp : KyberPayload)
        (spkRec : CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure)
        (ourSpkKp : KeyPair)
        (kpkRec : CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure)
        (kpkPub kpkSec : List (BitVec 8))
        (ourIk : IdentityKey) (ourIdSk : PrivateKey)
        (bobSd0 : ProtoSessionData) (localRegId : BitVec 32)
        (pt : List (BitVec 8)) (oldSd' : ProtoSessionData)
        (chOt' chLr' : DirChanges) (serBs : List (BitVec 8)),
      pm.kyberPayload = some kp ∧
      pm.preKeyId = none ∧
      DirValidRead entries signedPreKeysDirBytes chSpk
        (decimalBytes pm.signedPreKeyId.toNat) ∧
      SpkFileBounded entries signedPreKeysDirBytes chSpk
        (decimalBytes pm.signedPreKeyId.toNat) ∧
      evalGetSignedPreKey entries chSpk pm.signedPreKeyId = some spkRec ∧
      curveKeyPairDecode spkRec.publicKey spkRec.privateKey = .ok ourSpkKp ∧
      DirValidRead entries oneTimeKyberDirBytes chKpkOt
        (decimalBytes kp.preKeyId.toNat) ∧
      DirValidRead entries lastResortKyberDirBytes chKpkLr
        (decimalBytes kp.preKeyId.toNat) ∧
      SpkFileBounded entries oneTimeKyberDirBytes chKpkOt
        (decimalBytes kp.preKeyId.toNat) ∧
      SpkFileBounded entries lastResortKyberDirBytes chKpkLr
        (decimalBytes kp.preKeyId.toNat) ∧
      evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId = some kpkRec ∧
      kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec) ∧
      DirValidRead entries [] chIdOwn idKeyPairFileBytes ∧
      evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk) ∧
      Kyber1024DecapsTerminates kpkSec ∧
      pops.bobPre ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
        kp.ciphertext none ∧
      pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec
        kp.ciphertext none
        (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp =
        .ok bobSd0 ∧
      pops.archiveCurrBounded (some oldSd) ∧
      pops.promotePrev [] (some oldSd) = [encodeSessionStructure oldSd] ∧
      DirValidRead entries [] chIdOwn regIdFileBytes ∧
      evalGetLocalRegId entries chIdOwn = some localRegId ∧
      let bobSd : ProtoSessionData :=
        { bobSd0 with
          remoteRegistrationId := pm.registrationId
          localRegistrationId := localRegId }
      Bug33FreshBobSd bobSd pm.message.messageVersion ∧
      oldSd.sessionVersion = 4#32 ∧
      pm.message.messageVersion.zeroExtend 32 = 4#32 ∧
      SessionStructureArchiveBounded oldSd ∧
      sessionDecodePhys pops oldSd ≤ 10000000 + 6 * pops.callPhys ∧
      sessionDecodeSlots pops oldSd ≤ 8000 + 6 * pops.callSlots ∧
      TryDecryptWithStateBounded F K pops bobSd pm.message rName lName tape ∧
      (∀ rDev32 lDev32, rDev32.truncate 8 = rDev → lDev32.truncate 8 = lDev →
        TryDecryptMacFailPath F K pops bobSd pm.message .preKey
          rName rDev32 lName lDev32 tape) ∧
      (∀ tp', TryDecryptWithStateBounded F K pops oldSd pm.message rName lName tp') ∧
      (∀ tp', pops.tryDecryptPred oldSd pm.message .preKey rName rDev lName lDev tp') ∧
      (∀ tp', evalTryDecryptWithState F K pops oldSd pm.message .preKey rName
        (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tp' = .ok (pt, oldSd')) ∧
      pops.archiveCurrBounded (some bobSd) ∧
      let prevAfter := pops.promoteOld [encodeSessionStructure oldSd] (some bobSd) 0
      1 ≤ prevAfter.length ∧
      DirValidRead entries lastResortKyberDirBytes chKpkLr
        (decimalBytes kp.preKeyId.toNat ++ baseKeysSuffixBytes) ∧
      evalMarkKyberUsed entries chKpkOt chKpkLr kp.preKeyId pm.signedPreKeyId
        pm.baseKey = (true, chOt', chLr') ∧
      sops.sessSerBounded prevAfter (some oldSd') ∧
      sops.sessEnc prevAfter (some oldSd') = some serBs

/-- Deterministic evaluator for `WeakState`'s old-session fallback path. -/
def wsDecPrekeyEval
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (_tape : List (BitVec 8)) :
    HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges ×
      DirChanges × DirChanges × DirChanges) :=
  match evalLoadSession sops.sessDec entries chSess rName rDev with
  | some (some ([], some oldSd)) =>
    match pm.kyberPayload, pm.preKeyId with
    | some kp, none =>
      match evalGetSignedPreKey entries chSpk pm.signedPreKeyId with
      | some spkRec =>
        match curveKeyPairDecode spkRec.publicKey spkRec.privateKey with
        | .ok ourSpkKp =>
          match evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId with
          | some kpkRec =>
            match kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey with
            | some (kpkPub, kpkSec) =>
              match evalGetIdentityKeyPair entries chIdOwn with
              | some (ourIk, ourIdSk) =>
                match pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
                    kpkPub kpkSec kp.ciphertext none
                    (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp with
                | .ok bobSd0 =>
                  match evalGetLocalRegId entries chIdOwn with
                  | some localRegId =>
                    let bobSd : ProtoSessionData :=
                      { bobSd0 with
                        remoteRegistrationId := pm.registrationId
                        localRegistrationId := localRegId }
                    match evalTryDecryptWithState F K pops oldSd pm.message .preKey
                        rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) [] with
                    | .ok (pt, oldSd') =>
                      let prevAfter :=
                        pops.promoteOld [encodeSessionStructure oldSd] (some bobSd) 0
                      let chPeers' :=
                        dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize
                      let (ok, chOt', chLr') :=
                        evalMarkKyberUsed entries chKpkOt chKpkLr kp.preKeyId
                          pm.signedPreKeyId pm.baseKey
                      if ok then
                        match sops.sessEnc prevAfter (some oldSd') with
                        | some serBs =>
                          let chSess' :=
                            dirUpsert chSess (addressTextBytes rName rDev) serBs
                          .ok (pt, chIdOwn, chPeers', chOt', chLr', chOpk, chSess')
                        | none => .err
                      else .err
                    | _ => .err
                  | none => .err
                | .error _ => .err
              | none => .err
            | none => .err
          | none => .err
        | .error _ => .err
      | none => .err
    | _, _ => .err
  | _ => .err

theorem wsDecPrekeyEval_isPanic_false
    {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {entries : FsPath → Option FsEntry} {pm : PreKeySignalMessage}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges}
    {tape : List (BitVec 8)} :
    (wsDecPrekeyEval F K pops sops entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape).isPanic = false := by
  unfold wsDecPrekeyEval
  repeat ((try dsimp only); split <;> try rfl)

private theorem encodeSessionStructure_eq_prev0 (sd : ProtoSessionData) :
    LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeSessionStructure sd =
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeSessionStructure sd := by
  have hv := LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.spqr_encodeVarint_eq
  have hu32 : ∀ t v, LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeProto3U32 t v =
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeProto3U32 t v := fun t v => by
    unfold LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeProto3U32
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeProto3U32
    simp only [hv]
  have hi32 : ∀ t v, LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeProto3I32 t v =
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeProto3I32 t v := fun t v => by
    unfold LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeProto3I32
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeProto3I32
    simp only [hv]
  have hu64 : ∀ t v, LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeProto3U64 t v =
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeProto3U64 t v := fun t v => by
    unfold LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeProto3U64
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeProto3U64
    simp only [hv]
  have hbs : ∀ t bs, LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeProto3Bytes t bs =
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeProto3Bytes t bs := fun t bs => by
    unfold LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeProto3Bytes
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeProto3Bytes
    simp only [hv]
  have hou32 : ∀ t o, LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeOptU32 t o =
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeOptU32 t o := fun t o => by
    cases o <;> simp [LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeOptU32,
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeOptU32, hv]
  have hdel : ∀ t bs, LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeDelimited t bs =
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeDelimited t bs := fun t bs => by
    unfold LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeDelimited
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeDelimited
    simp only [hv]
  have hmk : ∀ mk, LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeMessageKey mk =
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeMessageKey mk := fun mk => by
    simp [LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeMessageKey,
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeMessageKey, hu32, hbs]
  have hmkl : ∀ mks, LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeMessageKeyList mks =
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeMessageKeyList mks := by
    intro mks; induction mks with
    | nil => rfl
    | cons m ms ih =>
      simp [LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeMessageKeyList,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeMessageKeyList, hdel, hmk, ih]
  have hch : ∀ ch, LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeChainRaw ch =
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeChainRaw ch := fun ch => by
    unfold LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeChainRaw
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeChainRaw
    have hck : LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeOptChainKey ch.chainKey =
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeOptChainKey ch.chainKey := by
      cases ch.chainKey with
      | none => rfl
      | some ck =>
        simp [LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeOptChainKey,
          LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeOptChainKey,
          LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeChainKey,
          LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeChainKey, hdel, hu32, hbs]
    simp only [hbs, hck, hmkl]
  have hchl : ∀ chs, LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeChainList chs =
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeChainList chs := by
    intro chs; induction chs with
    | nil => rfl
    | cons c cs ih =>
      simp [LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeChainList,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeChainList, hdel, hch, ih]
  unfold LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeSessionStructure
    LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeSessionStructure
  have hsc : LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeOptChain sd.senderChain =
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeOptChain sd.senderChain := by
    cases sd.senderChain <;> simp [LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeOptChain,
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeOptChain, hdel, hch]
  have hppk : LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeOptPendingPreKey sd.pendingPreKey =
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeOptPendingPreKey sd.pendingPreKey := by
    cases sd.pendingPreKey <;> simp [LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeOptPendingPreKey,
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeOptPendingPreKey,
      LibsignalBinary.Proofs.Protocol.SessionEncode1.encodePendingPreKey,
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodePendingPreKey, hdel, hou32, hbs, hi32, hu64]
  have hpkp : LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeOptPendingKyber sd.pendingKyberPreKey =
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeOptPendingKyber sd.pendingKyberPreKey := by
    cases sd.pendingKyberPreKey <;> simp [LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeOptPendingKyber,
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeOptPendingKyber,
      LibsignalBinary.Proofs.Protocol.SessionEncode1.encodePendingKyber,
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodePendingKyber, hdel, hu32, hbs]
  simp only [hu32, hbs, hsc, hchl, hppk, hpkp]

/-! ## 2. Narrow Loaded Context & Closure `AbiSpec` -/

/-- Narrow persistent loaded context for `WeakState`'s `decrypt_prekey`
(ZERO `CliHrmLoadedCtx` / `libsignal_cli_ratchet` required). -/
def WeakStateDecryptLoadedCtx (pl : LinkPlacement) : SepProp :=
  WeakStateDecryptPrekeyCtx pl ∗
  TryDecryptLoadedCtx pl ∗
  StoresTraitVtablesLoaded pl ∗
  MaxLogOffCtx pl

instance instSepPersistentWeakStateDecryptLoadedCtx (pl : LinkPlacement) :
    SepPersistent (WeakStateDecryptLoadedCtx pl) := by
  unfold WeakStateDecryptLoadedCtx WeakStateDecryptPrekeyCtx
    StoresTraitVtablesLoaded MaxLogOffCtx ptsToU64
  dsimp only
  infer_instance

/-- `AbiSpec` for `WeakState`'s mutated `message_decrypt_prekey<Coins>` closure
(exact clean future layout `MdpFutureInitOwn`, `0x7d8` B, state byte at `+0x2c0`). -/
def wsMdpClosureSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr
      spkPtr kpkPtr csprngPtr wakerVt nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac)
    (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := messageDecryptPrekeyClosureStack m pops sops
  pre := fun rb =>
    ⌜rb.x0 = pollSretPtr ∧ rb.x1 = futPtr ∧ rb.x2 = cxPtr ∧
      pollSretPtr ≠ 0#64 ∧ pollSretPtr.toNat % 8 = 0 ∧
      pollSretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      futPtr ≠ 0#64 ∧ futPtr.toNat % 16 = 0 ∧ futPtr.toNat + 0x7d8 ≤ 2 ^ 64 ∧
      cxPtr ≠ 0#64 ∧ cxPtr.toNat % 8 = 0 ∧ cxPtr.toNat + 24 ≤ 2 ^ 64 ∧
      ctPtr ≠ 0#64 ∧ ctPtr.toNat % 8 = 0 ∧ ctPtr.toNat + 248 ≤ 2 ^ 64 ∧
      remotePtr ≠ 0#64 ∧ remotePtr.toNat % 8 = 0 ∧
      localPtr ≠ 0#64 ∧ localPtr.toNat % 8 = 0 ∧
      sessPtr ≠ 0#64 ∧ sessPtr.toNat % 8 = 0 ∧
      idPtr ≠ 0#64 ∧ idPtr.toNat % 8 = 0 ∧ idPtr.toNat + 80 ≤ 2 ^ 64 ∧
      opkPtr ≠ 0#64 ∧ opkPtr.toNat % 8 = 0 ∧
      spkPtr ≠ 0#64 ∧ spkPtr.toNat % 8 = 0 ∧
      kpkPtr ≠ 0#64 ∧ kpkPtr.toNat % 8 = 0 ∧ kpkPtr.toNat + 80 ≤ 2 ^ 64 ∧
      csprngPtr ≠ 0#64 ∧
      wakerVt = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id ∧
      innerAddrs = pm.message.addresses ∧
      wsDecPrekeyDom F K pops sops entries pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape ∧
      wsDecPrekeyPhys pops sops pm.serialized.length ≤ physAvail ∧
      wsDecPrekeySlots pops sops ≤ slotsAvail⌝ ∗
    ptsToUninit pollSretPtr 48 ∗
    MdpFutureInitOwn pl futPtr ctPtr remotePtr localPtr sessPtr idPtr
      opkPtr spkPtr kpkPtr csprngPtr ∗
    MdpWakerCtxOwn cxPtr wakerVt ∗
    MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev
      lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
      physAvail slotsAvail
  post := fun _ _ =>
    match wsDecPrekeyEval F K pops sops entries pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape with
    | .ok (pt, c1, c2, c4, c5, c6, c7) =>
      ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
        ⌜physAvail - wsDecPrekeyPhys pops sops pm.serialized.length ≤ pa ∧
          slotsAvail - wsDecPrekeySlots pops sops ≤ sa⌝ ∗
        MdpClosureReadyPost m pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr
          sessPtr idPtr opkPtr spkPtr kpkPtr wakerVt np' dqCt dqR dqL dqSpk
          dqFs dqTape entries pm innerAddrs (some pt) rName rDev lName lDev
          c1 c2 chSpk c4 c5 c6 c7 tp' pa sa
    | _ => ⌜False⌝

#derive_abi_frames wsMdpClosureSpec

attribute [local simp] wsMdpClosureSpec_frameX16 wsMdpClosureSpec_frameX30

/-! ## 3. Closure Composition (`ws_mdp_stageB_ok` & `ws_mdp_closure_ok`) -/

set_option maxHeartbeats 1600000 in
private theorem ws_mdp_stageB_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 rB : MachineRegs} {rem paB saB : Nat} {nextPtr : BitVec 64}
    {dqCt dqR dqL dqFs dqTape : Dfrac}
    {entries : FsPath → Option FsEntry}
    {pm : PreKeySignalMessage} {kp : KyberPayload}
    {innerAddrs : Option (List (BitVec 8))}
    {ourSpkKp : KeyPair}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chKpkOt chKpkLr chSess : DirChanges}
    {tape : List (BitVec 8)}
    {bobSd oldSd oldSd' : ProtoSessionData}
    {pt : List (BitVec 8)} {chOt' chLr' : DirChanges} {serBs : List (BitVec 8)}
    (hpl : WeakStatePlacement pl)
    (hctxW : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrts : RuntimeSatisfiesModule pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hslow : ∀ p s d dqO dqD b pa sa, AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
        (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
        (fun k bp => ProstDecodeErrorInnerOwn m.Block bp k 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
    (htry_fail : ∀ sretPtr statePtr senderPtr receiverPtr smPtr np dqS dqR' dqSm dqTp
      sd sm smA mt st sN sD rN rD tp pa sa,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (WeakStateTryDecryptErr1.tryDecryptMacFailSpec m F K pops sretPtr statePtr
          senderPtr receiverPtr smPtr np dqS dqR' dqSm dqTp sd sm smA mt st sN sD rN rD
          tp pa sa))
    (htry_ok : ∀ sretPtr statePtr senderPtr receiverPtr smPtr np dqS dqR' dqSm dqTp
      sd sm smA mt st sN sD rN rD tp pa sa,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.tryDecryptWithStateSpec m F K pops
          abortPre sretPtr statePtr senderPtr receiverPtr smPtr np dqS dqR' dqSm dqTp
          sd sm smA mt st sN sD rN rD tp pa sa))
    (ha : MdpFrontArgsValid a) (hid_80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hkpk_80 : a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3296 ≤ rb0.sp.toNat)
    (hf_le3312 : 3312 ≤ rb0.sp.toNat)
    (hrem_3a : 208 + m.mallocStackNeed ≤ rem)
    (hrem_3b_td : tryDecryptStackNeed m pops ≤ rem)
    (hrem_3b_prev : 432 + chainMergeSubStack m pops ≤ rem)
    (hrem_3b_call : pops.callStack ≤ rem)
    (hrem_3b_free : 128 + m.freeStackNeed ≤ rem)
    (hrem_4a : 208 + pops.callStack + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hrem_4b : 208 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hinner_addrs : innerAddrs = pm.message.addresses)
    (hfresh : Bug33FreshBobSd bobSd pm.message.messageVersion)
    (hver_old : oldSd.sessionVersion = 4#32)
    (hver_msg : pm.message.messageVersion.zeroExtend 32 = 4#32)
    (harch : SessionStructureArchiveBounded oldSd)
    (htry1_bnd : TryDecryptWithStateBounded F K pops bobSd pm.message rName lName tape)
    (htry1_fail : ∀ rDev32 lDev32, rDev32.truncate 8 = rDev → lDev32.truncate 8 = lDev →
      TryDecryptMacFailPath F K pops bobSd pm.message .preKey
        rName rDev32 lName lDev32 tape)
    (htry2_bnd : ∀ tp', TryDecryptWithStateBounded F K pops oldSd pm.message rName lName tp')
    (htry2_pred : ∀ tp', pops.tryDecryptPred oldSd pm.message .preKey rName rDev lName lDev tp')
    (htry2_ok : ∀ tp', evalTryDecryptWithState F K pops oldSd pm.message .preKey
      rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tp' = .ok (pt, oldSd'))
    (hacb_bob : pops.archiveCurrBounded (some bobSd))
    (hprev_pos : 1 ≤ (pops.promoteOld [encodeSessionStructure oldSd] (some bobSd) 0).length)
    (hrn_len : rName.length ≤ 8180)
    (hch_peers : chIdPeers.length ≤ 64) (hch_ot : chKpkOt.length ≤ 64)
    (hch_lr : chKpkLr.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeer_ex : ∃ peerOpt, evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (hv_kpk_ot : DirValidRead entries oneTimeKyberDirBytes chKpkOt (decimalBytes kp.preKeyId.toNat))
    (hv_lr_used : DirValidRead entries lastResortKyberDirBytes chKpkLr
      (decimalBytes kp.preKeyId.toNat ++ baseKeysSuffixBytes))
    (hmk_ok : evalMarkKyberUsed entries chKpkOt chKpkLr kp.preKeyId pm.signedPreKeyId
      pm.baseKey = (true, chOt', chLr'))
    (hser_bnd : sops.sessSerBounded
      (pops.promoteOld [encodeSessionStructure oldSd] (some bobSd) 0) (some oldSd'))
    (hser_ok : sops.sessEnc
      (pops.promoteOld [encodeSessionStructure oldSd] (some bobSd) 0) (some oldSd') =
      some serBs)
    (hpaB : 10000000 + 2 * tryDecryptPhysCost pops pm.message.ciphertext.length +
      2 * pops.callPhys + sessionDecodePhys pops oldSd + 3 * mallocPhysCost 32 +
      sops.pollPhys + sops.keyPollPhys + sops.sessPollPhys ≤ paB)
    (hsaB : 640 + 2 * tryDecryptSlotsCost pops pm.message.ciphertext.length +
      2 * pops.callSlots + sessionDecodeSlots pops oldSd + 3 * mallocSlotsCost 32 +
      sops.pollSlots + sops.keyPollSlots + sops.sessPollSlots ≤ saB)
    (hspB : rB.sp = rb0.sp - 0xce0#64) (hx10_B : rB.x10 = resultOkNeg2Word)
    (hx19_B : rB.x19 = a.futPtr) (hx21_B : rB.x21 = 0#64) (hx23_B : rB.x23 = 0#64)
    (hx24_B : rB.x24 = kp.preKeyId.zeroExtend 64) (hx25_B : rB.x25 = 0#64)
    (hx26_B : rB.x26 = (rb0.sp - 0xce0#64) + 0x370#64)
    (hx28_B : rB.x28 = a.cxPtr) (hx29_B : rB.x29 = rb0.sp - 0x60#64)
    (hsimdB : SimdV10To15Eq rb0 rB) :
    let spF := rb0.sp - 0xce0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x15a8#64)
      (ctx ∗ regsOwn rB ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full
         [encodeSessionStructure oldSd] (some bobSd) ∗
       ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
       ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
       MdpPpiEnv pl a ∗
       KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
       ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
       ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
       ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
       ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
       ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
       CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
       DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
       DirOwn m.Block a.identityStorePtr 1#64 0 .full chIdOwn ∗
       DirOwn m.Block (a.identityStorePtr + 0x28#64)
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
       DirOwn m.Block a.kyberPreKeyStorePtr
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt ∗
       DirOwn m.Block (a.kyberPreKeyStorePtr + 0x28#64)
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr ∗
       fdCredit 1 ∗ fsEntries dqFs entries ∗
       CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
       ptsToUninit spF 0x90 ∗
       ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
       ptsToUninit (spF + 0x98#64) 8 ∗
       ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4f2#64) ∗
       ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x390#64) ∗
       ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
       ptsToU64 (spF + 0xb8#64) .full (pm.signedPreKeyId.zeroExtend 64) ∗
       ptsToU64 (spF + 0xc0#64) .full 1#64 ∗
       ptsToUninit (spF + 0xc8#64) 8 ∗
       ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
       ptsToUninit (spF + 0xd8#64) 0xb98 ∗
       MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paB saB ∗ Keep)
      (fun pc =>
        ⌜pc = rb0.x30⌝ ∗
        ∃ₛ rFin, ⌜CalleeSavedPreserved rb0 rFin⌝ ∗ regsOwn rFin ∗
          StackBelow rb0.sp (rem + 3296) ∗
          ∃ₛ paF saF nextPtr2 tape2,
            ⌜paB - (10000000 + 2 * tryDecryptPhysCost pops pm.message.ciphertext.length +
                2 * pops.callPhys + sessionDecodePhys pops oldSd + 3 * mallocPhysCost 32 +
                sops.pollPhys + sops.keyPollPhys + sops.sessPollPhys) ≤ paF ∧
             saB - (640 + 2 * tryDecryptSlotsCost pops pm.message.ciphertext.length +
                2 * pops.callSlots + sessionDecodeSlots pops oldSd + 3 * mallocSlotsCost 32 +
                sops.pollSlots + sops.keyPollSlots + sops.sessPollSlots) ≤ saF⌝ ∗
            PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) ∗
            ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
            ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
            PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
            CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
            CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
            DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
              (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
            DirOwn m.Block a.identityStorePtr 1#64 0 .full chIdOwn ∗
            DirOwn m.Block (a.identityStorePtr + 0x28#64)
              (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
              (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) ∗
            DirOwn m.Block a.kyberPreKeyStorePtr
              (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chOt' ∗
            DirOwn m.Block (a.kyberPreKeyStorePtr + 0x28#64)
              (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chLr' ∗
            fdCredit 1 ∗ fsEntries dqFs entries ∗
            CoinsState pl dqTape nextPtr2 tape2 ∗ CliHwStorageInv pl ∗
            m.Heap paF saF ∗ Keep) := by
  dsimp only
  -- Stage B1a (`ws_stageb_clone_15a8`): 0x15a8 -> 0x1c08
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
    ws_stageb_clone_15a8 m hpool a hpl hctxW hrt hm hrts ha hsp0 hf_le hrem_3a
      (by omega) (by omega) hfresh hspB hx10_B hx19_B hx21_B hx23_B hx24_B
      hx25_B hx26_B hx28_B hx29_B hsimdB
      fun opkWord paC saC rC hopk32 hpaC hsaC hspC hx19_C hx27_C hx29_C hsimdC => ?_
  -- Stage B1b (`ws_stageb_try1_prev_try2`): 0x1c08 -> 0x2d50
  rw [encodeSessionStructure_eq_prev0 oldSd]
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
    ws_stageb_try1_prev_try2 m hpool a hpl hctxW hrt hm hrts hlog hwire hp
      hslow htry_fail htry_ok ha hsp0 hf_le3312 hrem_3b_td hrem_3b_prev
      hrem_3b_call hrem_3b_free hinner_addrs hver_old hver_msg harch htry1_bnd
      htry1_fail htry2_bnd htry2_pred htry2_ok (by omega) (by omega) hspC
      hx19_C hx27_C hx29_C hsimdC
      fun errCap errBuf nextPtr2 tape2 paD saD rD hecap_pos hecap48 hebuf_nz
        hebuf_al hebuf_bd hpaD hsaD hspD hx19_D hx21_D hx27_D hx29_D hsimdD => ?_
  -- Stage B2a (`ws_stageb_promote_2d50`): 0x2d50 -> 0x0060
  rw [← encodeSessionStructure_eq_prev0 oldSd]
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
    ws_stageb_promote_2d50 m a hpl hctxW hvt hrt hm hlog hp hs ha hsp0 hf_le
      hrem_4a hecap_pos hecap48 hebuf_nz hebuf_al hebuf_bd hacb_bob
      (by omega) (by omega) hspD hx19_D hx21_D hx27_D hx29_D hsimdD
      fun saveFut paE saE rE hpaE hsaE hspE hx0_E hx1_E hx19_E hx26_E hx27_E
        hx28_E hx29_E hsimdE => ?_
  -- Stage B2b (`ws_stageb_commit_0060`): 0x0060 -> rb0.x30
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
    ws_stageb_commit_0060 m a hpl hctxW hvt hrt hm hs ha hid_80 hkpk_80 hsp0
      hf_le hrem_4b hopk32 hprev_pos hrn_len hch_peers hch_ot hch_lr hch_sess
      hv_peers hpeer_ex hv_kpk_ot hv_lr_used hmk_ok hser_bnd hser_ok
      (by omega) (by omega) hspE hx0_E hx1_E hx19_E hx26_E hx27_E hx28_E hx29_E
      hsimdE fun paF saF hpaF hsaF => ?_
  refine Entails.trans ?_ (sepExists_intro _ paF)
  refine Entails.trans ?_ (sepExists_intro _ saF)
  refine Entails.trans ?_ (sepExists_intro _ nextPtr2)
  refine Entails.trans ?_ (sepExists_intro _ tape2)
  rw [pure_eq_emp ⟨by omega, by omega⟩, emp_sepConj]
  exact Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _)

set_option maxHeartbeats 1600000 in
private theorem ws_mdp_stageA_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 : MachineRegs} {rem pa0 sa0 : Nat}
    {dqCt dqR dqL dqSpk dqFs : Dfrac}
    {entries : FsPath → Option FsEntry}
    {pm : PreKeySignalMessage} {kp : KyberPayload}
    {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chSess : DirChanges}
    {oldSd : ProtoSessionData}
    {spkRec : CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure}
    {ourSpkKp : KeyPair}
    {kpkRec : CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure}
    {kpkPub kpkSec : List (BitVec 8)}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey}
    {bobSd0 : ProtoSessionData} {localRegId : BitVec 32}
    {peerOpt : Option IdentityKey}
    {post : BitVec 64 → SepProp}
    (hpl : WeakStatePlacement pl)
    (hctxW : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrts : RuntimeSatisfiesModule pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hx0 : rb0.x0 = a.pollSretPtr) (hx1 : rb0.x1 = a.futPtr) (hx2 : rb0.x2 = a.cxPtr)
    (hrem_f1 : 48 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack + pops.callStack ≤ rem)
    (hrem_4 : 304 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hrem_5 : 64 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hrem_6a : 1184 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hrem_6b : 64 + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hrn_len : rName.length ≤ 8180)
    (hv_sess : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hbs_deser : ∀ bs, dirGetOpt entries sessionsDirBytes chSess
        (addressTextBytes rName rDev) = some bs → bs ≠ [] → sops.sessDeserBounded bs)
    (hload_some : evalLoadSession sops.sessDec entries chSess rName rDev =
      some (some ([], some oldSd)))
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeer : evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (htrusted : peerTrustedBool peerOpt pm.identityKey = true)
    (hpm_bnd : pops.promoteMatchingBounded [] (some oldSd))
    (hpm_false : pops.promoteMatch [] (some oldSd) pm.messageVersion.toNat
      pm.baseKey.serialize = some (false, [], some oldSd))
    (hver_ne3 : pm.messageVersion ≠ 3#8)
    (hkp_eq : pm.kyberPayload = some kp) (hopk_none : pm.preKeyId = none)
    (hv_spk : DirValidRead entries signedPreKeysDirBytes chSpk
      (decimalBytes pm.signedPreKeyId.toNat))
    (hb_spk : SpkFileBounded entries signedPreKeysDirBytes chSpk
      (decimalBytes pm.signedPreKeyId.toNat))
    (hspk : evalGetSignedPreKey entries chSpk pm.signedPreKeyId = some spkRec)
    (hspk_dec : curveKeyPairDecode spkRec.publicKey spkRec.privateKey = .ok ourSpkKp)
    (hv_kpk_ot : DirValidRead entries oneTimeKyberDirBytes chKpkOt
      (decimalBytes kp.preKeyId.toNat))
    (hv_kpk_lr : DirValidRead entries lastResortKyberDirBytes chKpkLr
      (decimalBytes kp.preKeyId.toNat))
    (hb_kpk_ot : SpkFileBounded entries oneTimeKyberDirBytes chKpkOt
      (decimalBytes kp.preKeyId.toNat))
    (hb_kpk_lr : SpkFileBounded entries lastResortKyberDirBytes chKpkLr
      (decimalBytes kp.preKeyId.toNat))
    (hkpk : evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId = some kpkRec)
    (hkem : kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec))
    (hv_id : DirValidRead entries [] chIdOwn idKeyPairFileBytes)
    (hid : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk))
    (hdec_ok : Kyber1024DecapsTerminates kpkSec)
    (hbob_pre : pops.bobPre ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kp.ciphertext none)
    (hbob : pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec
      kp.ciphertext none (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp =
      .ok bobSd0)
    (hacb_old : pops.archiveCurrBounded (some oldSd))
    (hprom_prev : pops.promotePrev [] (some oldSd) = [encodeSessionStructure oldSd])
    (hv_reg : DirValidRead entries [] chIdOwn regIdFileBytes)
    (hlr : evalGetLocalRegId entries chIdOwn = some localRegId)
    (hpa0 : 5700000 + 3 * pops.callPhys + sops.sessPollPhys + sops.spkPollPhys +
      sops.kpkPollPhys + sops.keyPollPhys + 2 * sops.pollPhys ≤ pa0)
    (hsa0 : 576 + 3 * pops.callSlots + sops.sessPollSlots + sops.spkPollSlots +
      sops.kpkPollSlots + sops.keyPollSlots + 2 * sops.pollSlots ≤ sa0)
    (hmlkem : pops.allowMlKem)
    (hk : ∀ (_hf_le : 3296 ≤ rb0.sp.toNat) paP saP (rB : MachineRegs),
      pa0 - (5700000 + 3 * pops.callPhys + sops.sessPollPhys + sops.spkPollPhys +
        sops.kpkPollPhys + sops.keyPollPhys + 2 * sops.pollPhys) ≤ paP →
      sa0 - (576 + 3 * pops.callSlots + sops.sessPollSlots + sops.spkPollSlots +
        sops.kpkPollSlots + sops.keyPollSlots + 2 * sops.pollSlots) ≤ saP →
      rB.sp = rb0.sp - 0xce0#64 → rB.x10 = resultOkNeg2Word →
      rB.x19 = a.futPtr → rB.x21 = 0#64 → rB.x23 = 0#64 →
      rB.x24 = kp.preKeyId.zeroExtend 64 → rB.x25 = 0#64 →
      rB.x26 = (rb0.sp - 0xce0#64) + 0x370#64 →
      rB.x28 = a.cxPtr → rB.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rB →
      let spF := rb0.sp - 0xce0#64
      let bobSd : ProtoSessionData :=
        { bobSd0 with
          remoteRegistrationId := pm.registrationId
          localRegistrationId := localRegId }
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x15a8#64)
        (ctx ∗ regsOwn rB ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
         ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full
           [encodeSessionStructure oldSd] (some bobSd) ∗
         ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
         ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
         MdpPpiEnv pl a ∗
         KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
         ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
         ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
         ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
         ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
         ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
         CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
         DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
         DirOwn m.Block a.identityStorePtr 1#64 0 .full chIdOwn ∗
         DirOwn m.Block (a.identityStorePtr + 0x28#64)
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
         DirOwn m.Block a.signedPreKeyStorePtr
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
         DirOwn m.Block a.kyberPreKeyStorePtr
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt ∗
         DirOwn m.Block (a.kyberPreKeyStorePtr + 0x28#64)
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr ∗
         fdCredit 1 ∗ fsEntries dqFs entries ∗
         ptsToUninit spF 0x90 ∗
         ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
         ptsToUninit (spF + 0x98#64) 8 ∗
         ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4f2#64) ∗
         ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x390#64) ∗
         ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
         ptsToU64 (spF + 0xb8#64) .full (pm.signedPreKeyId.zeroExtend 64) ∗
         ptsToU64 (spF + 0xc0#64) .full 1#64 ∗
         ptsToUninit (spF + 0xc8#64) 8 ∗
         ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
         ptsToUninit (spF + 0xd8#64) 0xb98 ∗
         MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paP saP ∗ Keep) post) :
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (rem + 3296) ∗
       ptsToUninit a.pollSretPtr 48 ∗
       MdpArgsBlock pl a.futPtr a ∗
       ptsToUninit (a.futPtr + 0x70#64) 0x250 ∗
       ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗
       ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
       CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
       DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
       DirOwn m.Block a.identityStorePtr 1#64 0 .full chIdOwn ∗
       DirOwn m.Block (a.identityStorePtr + 0x28#64)
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
       DirOwn m.Block a.signedPreKeyStorePtr
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
       DirOwn m.Block a.kyberPreKeyStorePtr
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt ∗
       DirOwn m.Block (a.kyberPreKeyStorePtr + 0x28#64)
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr ∗
       fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa0 sa0 ∗ Keep) post := by
  -- Stage 1..3 (`ws_mdp_front1`): 0x0000 -> 0x0ea8
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
    ws_mdp_front1 m a hpl.runtime hpl.no_veneers hctxW hvt hrt hm hp hs ha hsp0
      hx0 hx1 hx2 hrem_f1 hrn_len hv_sess hbs_deser hload_some hv_peers hpeer
      htrusted hpm_bnd hpm_false hver_ne3 (by omega) (by omega)
      fun hf_le pa3 sa3 r3 hpa3 hsa3 hsp3 hx8_3 hx19_3 hx22_3 hx23_3 hx24_3
        hx27_3 hx28_3 hx29_3 hsimd3 => ?_
  -- Stage 4 (`ws_step4_get_spk`): 0x0ea8 -> 0x0938
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
    ws_step4_get_spk m a hpl hctxW hvt hrt hm hp hs ha hsp0 hf_le hrem_4
      (by omega) (by omega) hv_spk hb_spk hspk hspk_dec hkp_eq
      hsp3 hx8_3 hx19_3 hx22_3 hx23_3 hx24_3 hx27_3 hx28_3 hx29_3 hsimd3
      fun kpkFut pa4 sa4 r4 hpa4 hsa4 hsp4 hx0_4 hx1_4 hx19_4 hx21_4 hx23_4
        hx26_4 hx27_4 hx28_4 hx29_4 hsimd4 => ?_
  -- Stage 5 (`ws_step5_get_kpk_no_opk`): 0x0938 -> 0x075c
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
    ws_step5_get_kpk_no_opk m a hpl hctxW hvt hrt hm hrts hlog hp hs ha hsp0
      hf_le hrem_5 (by omega) (by omega) hkp_eq hopk_none hv_kpk_ot hv_kpk_lr
      hb_kpk_ot hb_kpk_lr hkpk hkem hsp4 hx0_4 hx1_4 hx19_4 hx21_4 hx23_4
      hx26_4 hx27_4 hx28_4 hx29_4 hsimd4
      fun idFut pa5 sa5 r5 hpa5 hsa5 hsp5 hx0_5 hx1_5 hx19_5 hx21_5 hx23_5
        hx26_5 hx27_5 hx28_5 hx29_5 hsimd5 => ?_
  -- Stage 6a (`ws_step6a_idkp_and_bob`): 0x075c -> 0x0994
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
    ws_step6a_idkp_and_bob m a hpl hctxW hvt hrt hm hp hs ha hsp0 hf_le
      hrem_6a (by omega) (by omega) hkp_eq hv_id hid hdec_ok hbob_pre hbob
      hsp5 hx0_5 hx1_5 hx19_5 hx21_5 hx23_5 hx26_5 hx27_5 hx28_5 hx29_5 hsimd5 hmlkem
      fun localRegFut paL saL rLr hpaL hsaL hspL hx0_L hx1_L hx19_L hx21_L
        hx23_L hx26_L hx27_L hx28_L hx29_L hsimdL => ?_
  -- Stage 6b (`ws_step6b_local_reg_promote`): 0x0994 -> 0x15a8
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
    ws_step6b_local_reg_promote m a hpl hctxW hrt hm hp hs ha hsp0 hf_le
      hrem_6b (by omega) (by omega) hacb_old hkp_eq hopk_none hv_reg hlr
      hspL hx0_L hx1_L hx19_L hx21_L hx23_L hx26_L hx27_L hx28_L hx29_L hsimdL
      fun paP saP rB hpaP hsaP hspB hx10_B hx19_B hx21_B hx23_B hx24_B hx25_B
        hx26_B hx28_B hx29_B hsimdB => ?_
  rw [hprom_prev]
  refine Reaches.mono_pre
    (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _)) <|
    hk hf_le paP saP rB (by omega) (by omega) hspB hx10_B hx19_B hx21_B hx23_B
      hx24_B hx25_B hx26_B hx28_B hx29_B hsimdB

set_option maxHeartbeats 1600000 in
theorem ws_mdp_closure_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortPre : SepProp)
    (pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr
      spkPtr kpkPtr csprngPtr wakerVt nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac)
    (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hplHrm : LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliHrmPlacement pl)
    (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ WeakStateDecryptLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrts : RuntimeSatisfiesModule pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hslow : ∀ p s d dqO dqD b pa sa, AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
        (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
        (fun k bp => ProstDecodeErrorInnerOwn m.Block bp k 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id) ctx
      (wsMdpClosureSpec m F K pops sops pollSretPtr futPtr cxPtr ctPtr
        remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr csprngPtr wakerVt
        nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev
        lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
        physAvail slotsAvail) := by
  have hpl : WeakStatePlacement pl := weakStatePlacement_of_hrm hplHrm
  have hctxW : ctx ⊢ WeakStateDecryptPrekeyCtx pl :=
    Entails.trans hctx (by unfold WeakStateDecryptLoadedCtx; sep_cancel)
  have hctxTd : ctx ⊢ TryDecryptLoadedCtx pl :=
    Entails.trans hctx (by unfold WeakStateDecryptLoadedCtx; sep_cancel)
  have hvt : ctx ⊢ StoresTraitVtablesLoaded pl :=
    Entails.trans hctx (by unfold WeakStateDecryptLoadedCtx; sep_cancel)
  have hlog : ctx ⊢ MaxLogOffCtx pl :=
    Entails.trans hctx (by unfold WeakStateDecryptLoadedCtx; sep_cancel)
  have htry_fail := fun sretPtr statePtr senderPtr receiverPtr smPtr np dqS dqR'
      dqSm dqTp sd sm smA mt st sN sD rN rD tp pa sa =>
    try_decrypt_with_state_mac_fail_ok m F K pops abortPre hplHrm hndef_mc
      hctxTd hrt hm hp hs.protocol_addr_fmt_ok sretPtr statePtr senderPtr
      receiverPtr smPtr np dqS dqR' dqSm dqTp sd sm smA mt st sN sD rN rD tp
      pa sa hevict hmlkem
  have htry_ok := fun sretPtr statePtr senderPtr receiverPtr smPtr np dqS dqR'
      dqSm dqTp sd sm smA mt st sN sD rN rD tp pa sa =>
    try_decrypt_with_state_of_narrow_ctx m F K pops abortPre hplHrm hndef_mc
      hctxTd hrt hm hp hs.protocol_addr_fmt_ok hs.spqr_recv_panic sretPtr
      statePtr senderPtr receiverPtr smPtr np dqS dqR' dqSm dqTp sd sm smA mt
      st sN sD rN rD tp pa sa hevict hcommit hmlkem
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [wsMdpClosureSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hpsr_ne, hpsr_al, hpsr_48,
      hfut_ne, hfut_al, hfut_7d8, hcx_ne, hcx_al, hcx_24, hct_ne, hct_al,
      hct_248, hrem_ne, hrem_al, hloc_ne, hloc_al, hsess_ne, hsess_al, hid_ne,
      hid_al, hid_80, hopk_ne, hopk_al, hspk_ne, hspk_al, hkpk_ne, hkpk_al,
      hkpk_80, hcsprng_ne, hwaker, hinner_addrs, hdom, hpa_in, hsa_in⟩ => ?_
  rcases hdom with ⟨hrn_len, hct_le, hch_peers, hch_ot, hch_lr, hch_sess,
    hv_sess, hbs_deser, oldSd, hload_some, hv_peers, ⟨peerOpt, hpeer, htrusted⟩,
    hpm_bnd, hpm_false, hver_ne3, kp, spkRec, ourSpkKp, kpkRec, kpkPub, kpkSec,
    ourIk, ourIdSk, bobSd0, localRegId, pt, oldSd', chOt', chLr', serBs,
    hkp_eq, hopk_none, hv_spk, hb_spk, hspk, hspk_dec, hv_kpk_ot, hv_kpk_lr,
    hb_kpk_ot, hb_kpk_lr, hkpk, hkem, hv_id, hid, hdec_ok, hbob_pre, hbob,
    hacb_old, hprom_prev, hv_reg, hlr, hfresh, hver_old, hver_msg, harch,
    hdec_p, hdec_s, htry1_bnd, htry1_fail, htry2_bnd, htry2_pred, htry2_ok,
    hacb_bob, hprev_pos, hv_lr_used, hmk_ok, hser_bnd, hser_ok⟩
  let bobSd : ProtoSessionData :=
    { bobSd0 with
      remoteRegistrationId := pm.registrationId
      localRegistrationId := localRegId }
  let prevAfter := pops.promoteOld [encodeSessionStructure oldSd] (some bobSd) 0
  have heval_ok : wsDecPrekeyEval F K pops sops entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape =
      .ok (pt, chIdOwn,
        dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize,
        chOt', chLr', chOpk,
        dirUpsert chSess (addressTextBytes rName rDev) serBs) := by
    unfold wsDecPrekeyEval
    simp only [hload_some, hkp_eq, hopk_none, hspk, hspk_dec, hkpk, hkem, hid,
      hbob, hlr, htry2_ok [], hmk_ok, ↓reduceIte, hser_ok]
  rw [heval_ok]; dsimp only
  let a : MdpFrontArgs :=
    { pollSretPtr := pollSretPtr, futPtr := futPtr, cxPtr := cxPtr,
      ctPtr := ctPtr, remoteAddrPtr := remotePtr, localAddrPtr := localPtr,
      sessionStorePtr := sessPtr, identityStorePtr := idPtr,
      preKeyStorePtr := opkPtr, signedPreKeyStorePtr := spkPtr,
      kyberPreKeyStorePtr := kpkPtr, csprngPtr := csprngPtr, wakerVt := wakerVt }
  have ha : MdpFrontArgsValid a :=
    ⟨hpsr_ne, hpsr_al, hpsr_48, hfut_ne, hfut_al, hfut_7d8, hcx_ne, hcx_al,
     hcx_24, hct_ne, hct_al, hct_248, hrem_ne, hrem_al, hloc_ne, hloc_al,
     hsess_ne, hsess_al, hid_ne, hid_al, hid_80, hopk_ne, hopk_al, hspk_ne, hspk_al,
     hkpk_ne, hkpk_al, hkpk_80, hcsprng_ne⟩
  let rem := messageDecryptPrekeyClosureStack m pops sops - 3296
  have hstk_eq : messageDecryptPrekeyClosureStack m pops sops = rem + 3296 := by
    dsimp only [rem, messageDecryptPrekeyClosureStack]; omega
  rw [hstk_eq]
  apply Reaches.assert_pure (φ := rem + 3296 ≤ rb0.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame)
  intro hsp_ge
  have hf_le3312 : 3312 ≤ rb0.sp.toNat := by
    dsimp only [rem, messageDecryptPrekeyClosureStack] at hsp_ge; omega
  have hcm_le := chainMergeSubStack_le m pops
  have hrem_f1 : 48 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack +
      pops.callStack ≤ rem := by
    dsimp only [rem, messageDecryptPrekeyClosureStack]; omega
  have hrem_4 : 304 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem := by
    dsimp only [rem, messageDecryptPrekeyClosureStack]; omega
  have hrem_5 : 64 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem := by
    dsimp only [rem, messageDecryptPrekeyClosureStack]; omega
  have hrem_6a : 1184 + m.mallocStackNeed + m.freeStackNeed + pops.callStack +
      sops.pollStack ≤ rem := by
    dsimp only [rem, messageDecryptPrekeyClosureStack]; omega
  have hrem_6b : 64 + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem := by
    dsimp only [rem, messageDecryptPrekeyClosureStack]; omega
  have hrem_3a : 208 + m.mallocStackNeed ≤ rem := by
    dsimp only [rem, messageDecryptPrekeyClosureStack]; omega
  have hrem_3b_td : tryDecryptStackNeed m pops ≤ rem := by
    dsimp only [rem, messageDecryptPrekeyClosureStack]; omega
  have hrem_3b_prev : 432 + chainMergeSubStack m pops ≤ rem := by
    dsimp only [rem, messageDecryptPrekeyClosureStack]; omega
  have hrem_3b_call : pops.callStack ≤ rem := by
    dsimp only [rem, messageDecryptPrekeyClosureStack]; omega
  have hrem_3b_free : 128 + m.freeStackNeed ≤ rem := by
    dsimp only [rem, messageDecryptPrekeyClosureStack]; omega
  have hrem_4a : 208 + pops.callStack + m.mallocStackNeed + m.freeStackNeed ≤ rem := by
    dsimp only [rem, messageDecryptPrekeyClosureStack]; omega
  have hrem_4b : 208 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem := by
    dsimp only [rem, messageDecryptPrekeyClosureStack]; omega
  -- Arithmetic budget decompositions
  have hmc32p : mallocPhysCost 32 ≤ 200000 := by decide
  have hmc32s : mallocSlotsCost 32 ≤ 32 := by decide
  have htd_p := tryDecryptPhysCost_le_linear pops pm.message.ciphertext.length
  have htd_s := tryDecryptSlotsCost_le_const pops pm.message.ciphertext.length
  have hpa_ws : wsDecPrekeyPhys pops sops pm.serialized.length ≤ physAvail := hpa_in
  have hsa_ws : wsDecPrekeySlots pops sops ≤ slotsAvail := hsa_in
  dsimp only [wsDecPrekeyPhys] at hpa_ws
  dsimp only [wsDecPrekeySlots] at hsa_ws
  -- Stage A (`ws_mdp_stageA_ok`): 0x0000 -> 0x15a8
  refine Reaches.mono_pre
    (by dsimp only [MdpFutureInitOwn, MdpEnvOwn, MdpArgsBlock, a]
        sep_frame; exact Entails.rfl) <|
    ws_mdp_stageA_ok m a hpl hctxW hvt hrt hm hrts hlog hp hs ha hsp0
      hx0 hx1 hx2 hrem_f1 hrem_4 hrem_5 hrem_6a hrem_6b hrn_len hv_sess
      hbs_deser hload_some hv_peers hpeer htrusted hpm_bnd hpm_false hver_ne3
      hkp_eq hopk_none hv_spk hb_spk hspk hspk_dec hv_kpk_ot hv_kpk_lr
      hb_kpk_ot hb_kpk_lr hkpk hkem hv_id hid hdec_ok hbob_pre hbob hacb_old
      hprom_prev hv_reg hlr (by omega) (by omega) hmlkem
      fun hf_le paP saP rB hpaP hsaP hspB hx10_B hx19_B hx21_B hx23_B hx24_B
        hx25_B hx26_B hx28_B hx29_B hsimdB => ?_
  -- Stage B (`ws_mdp_stageB_ok`): 0x15a8 -> rb0.x30
  refine Reaches.mono_post (fun pc => ?_) <|
    Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
      ws_mdp_stageB_ok m hpool a hpl hctxW hvt hrt hm hrts hlog hwire hp hs
        hslow htry_fail htry_ok ha hid_80 hkpk_80 hsp0 hf_le hf_le3312 hrem_3a
        hrem_3b_td hrem_3b_prev hrem_3b_call hrem_3b_free hrem_4a hrem_4b
        hinner_addrs hfresh hver_old hver_msg harch htry1_bnd htry1_fail
        htry2_bnd htry2_pred htry2_ok hacb_bob hprev_pos hrn_len hch_peers
        hch_ot hch_lr hch_sess hv_peers ⟨peerOpt, hpeer⟩ hv_kpk_ot hv_lr_used
        hmk_ok hser_bnd hser_ok (by omega) (by omega) hspB hx10_B hx19_B hx21_B
        hx23_B hx24_B hx25_B hx26_B hx28_B hx29_B hsimdB
  refine sepConj_mono_right _ (sepExists_mono fun rFin =>
    sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
  refine sepExists_elim fun paF => sepExists_elim fun saF =>
    sepExists_elim fun nextPtr2 => sepExists_elim fun tape2 =>
      pure_sepConj_elim_left fun ⟨hpaF, hsaF⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ paF)
  refine Entails.trans ?_ (sepExists_intro _ saF)
  refine Entails.trans ?_ (sepExists_intro _ nextPtr2)
  refine Entails.trans ?_ (sepExists_intro _ tape2)
  rw [pure_eq_emp ⟨by dsimp only [wsDecPrekeyPhys]; omega,
    by dsimp only [wsDecPrekeySlots]; omega⟩, emp_sepConj]
  dsimp only [MdpClosureReadyPost, MdpEnvOwn, a]
  exact Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _)

/-! ## 4. Clean Outer Wrapper Without `CliHrmLoadedCtx` (`ws_decrypt_prekey_ok`) -/

private theorem ws_reaches_pksm_bound_248 {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {block : BitVec 64 → Nat → SepProp} {ctPtr : BitVec 64}
    {dq : Dfrac} {pm : PreKeySignalMessage} {ia : Option (List (BitVec 8))}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ PreKeySignalMessageOwn block ctPtr dq pm ia ∗ R)
    (hk : ctPtr.toNat + 248 ≤ 2 ^ 64 →
      Reaches onExit pc (PreKeySignalMessageOwn block ctPtr dq pm ia ∗ R) post) :
    Reaches onExit pc P post := by
  have hextract : PreKeySignalMessageOwn block ctPtr dq pm ia ⊢
      ⌜ctPtr.toNat + 248 ≤ 2 ^ 64⌝ ∗ PreKeySignalMessageOwn block ctPtr dq pm ia := by
    unfold PreKeySignalMessageOwn
    refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun hp => ?_
    refine pure_sepConj_intro_left hp.1 (Entails.trans ?_ (sepExists_intro _ pad7))
    exact pure_sepConj_intro_left hp Entails.rfl
  refine Reaches.mono_pre (Entails.trans hperm (sepConj_mono_left R hextract)) ?_
  rw [sepConj_assoc]; exact Reaches.pure_left hk

private theorem ws_relocHead_pollReadyVecResult (block : BitVec 64 → Nat → SepProp)
    (optPt : Option (List (BitVec 8))) :
    RelocHead (fun p => PollReadyVecResultOwn block p optPt) 40
      (fun w => w ≠ (-3#64 : BitVec 64)) := by
  intro src dst hdst; cases optPt with
  | none =>
    refine Entails.trans (relocHead_speAny block src dst hdst)
      (sepExists_mono fun _ => sepExists_mono fun _ => ?_)
    exact pure_sepConj_elim_left fun ⟨hw, hl⟩ => pure_sepConj_intro_left ⟨hw.2, hl⟩ Entails.rfl
  | some pt =>
    unfold PollReadyVecResultOwn
    refine sepExists_elim fun tail16 => pure_sepConj_elim_left fun ⟨_, ht16⟩ => ?_
    have hdst40 : (dst + 8#64).toNat + (24 + 16) ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hrel40 := reloc_pair (reloc_vecU8 block .full pt)
      (reloc_ptsTo_len .full tail16 16 ht16) (src + 8#64) (dst + 8#64) hdst40
    dsimp only at hrel40 ⊢
    rw [show BitVec.ofNat 64 24 = 24#64 from rfl,
      show (src + 8#64) + 24#64 = src + 32#64 by bv_omega,
      show (dst + 8#64) + 24#64 = dst + 32#64 by bv_omega] at hrel40
    refine Entails.trans (sepConj_mono_right _ hrel40) ?_
    rw [sepExists_sepConj_right]; refine Entails.trans ?_ (sepExists_intro _ resultOkNeg2Word)
    refine sepExists_mono fun bs40 => ?_
    let W := ptsTo (dst + 8#64) .full bs40 -∗
      (RustVecU8Own block (dst + 8#64) .full pt ∗ ptsTo (dst + 32#64) .full tail16)
    have hp : (ptsToU64 src .full resultOkNeg2Word ∗
        (⌜bs40.length = 24 + 16⌝ ∗ ptsTo (src + 8#64) .full bs40 ∗ W)) =
        (⌜bs40.length = 40⌝ ∗ ptsToU64 src .full resultOkNeg2Word ∗
          ptsTo (src + 8#64) .full bs40 ∗ W) := by
      simp only [Nat.reduceAdd]; sep_perm
    rw [hp]; refine pure_sepConj_elim_left fun hl40 => pure_sepConj_intro_left ⟨by decide, hl40⟩ ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
    have hp2 : (W ∗ (ptsToU64 dst .full resultOkNeg2Word ∗ ptsTo (dst + 8#64) .full bs40)) =
        (ptsToU64 dst .full resultOkNeg2Word ∗ (W ∗ ptsTo (dst + 8#64) .full bs40)) := by sep_perm
    rw [hp2]; refine Entails.trans (sepConj_mono_right _ (sepImp_mp _ _)) ?_
    refine Entails.trans ?_ (sepExists_intro _ tail16)
    rw [pure_eq_emp ⟨hdst, ht16⟩, emp_sepConj]; sep_perm

private theorem ws_ptsTo_u64_tail40_eq_u128x3 (p w0 : BitVec 64)
    {bs40 : List (BitVec 8)} (hl40 : bs40.length = 40) :
    (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full bs40) =
      (ptsToU128 p .full (word128OfBytesLE (leBytes64 w0 ++ bs40) 0) ∗
       ptsToU128 (p + 16#64) .full (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 16) 0) ∗
       ptsToU128 (p + 32#64) .full (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 32) 0)) := by
  have hl48 : (leBytes64 w0 ++ bs40).length = 48 := by simp [hl40]
  have happ := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0)
    (bs2 := bs40) (by simp [hl40])).symm
  dsimp only [ptsToU64]
  rw [show (leBytes64 w0).length = 8 from rfl,
    show p + BitVec.ofNat 64 8 = p + 8#64 from rfl] at happ
  rw [happ, split_ptsTo_word128 p (n := 32) hl48,
    split_ptsTo_word128 (p + 16#64) (n := 16) (by simp [hl48]),
    split_ptsTo_word128 ((p + 16#64) + 16#64) (n := 0) (by simp [hl48]),
    show List.drop 16 (List.drop 16 (List.drop 16 (leBytes64 w0 ++ bs40))) = [] by simp [hl48],
    AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

@[local simp] private theorem ws_readSlice_zero_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl
@[local simp] private theorem ws_word64OfBytesLE_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp
@[local simp] private theorem ws_word64OfBytesLE_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp

private theorem ws_reaches_free_decryptOuterFrame {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (rem : Nat) (wakerVt : BitVec 64)
    (q0 q1 q2 : BitVec 128) (hf_le : 2144 ≤ rb0.sp.toNat)
    (hperm : P ⊢ (StackBelow (rb0.sp - 2144#64) rem ∗ ptsToUninit (rb0.sp - 2144#64) 0x2c0 ∗
      ptsTo ((rb0.sp - 2144#64) + 0x2c0#64) .full [1#8] ∗ ptsToUninit ((rb0.sp - 2144#64) + 0x2c1#64) 0x517 ∗
      ptsToU64 ((rb0.sp - 2144#64) + 0x7d8#64) .full wakerVt ∗ ptsToU64 ((rb0.sp - 2144#64) + 0x7e0#64) .full wakerVt ∗
      ptsToU64 ((rb0.sp - 2144#64) + 0x7e8#64) .full 0#64 ∗ ptsToUninit ((rb0.sp - 2144#64) + 0x7f0#64) 8 ∗
      ptsTo ((rb0.sp - 2144#64) + 0x7f8#64) .full (leBytes128 q0) ∗
      ptsTo ((rb0.sp - 2144#64) + 0x808#64) .full (leBytes128 q1) ∗
      ptsTo ((rb0.sp - 2144#64) + 0x818#64) .full (leBytes128 q2) ∗ ptsToUninit ((rb0.sp - 2144#64) + 0x828#64) 8 ∗
      ptsTo ((rb0.sp - 2144#64) + 0x830#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo ((rb0.sp - 2144#64) + 0x840#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x21) ∗
      ptsTo ((rb0.sp - 2144#64) + 0x850#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ∗ R)
    (hk : Reaches onExit pc (StackBelow rb0.sp (rem + 2144) ∗ R) post) :
    Reaches onExit pc P post := by
  let spF := rb0.sp - 2144#64
  refine Reaches.mono_pre hperm ?_; simp only [sepConj_assoc]
  refine reaches_forget_ptsTo (bs := [1#8]) (spF + 0x2c0#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_u64 (spF + 0x7d8#64) wakerVt (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x7e0#64) wakerVt (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x7e8#64) 0#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (bs := leBytes128 q0) (spF + 0x7f8#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (bs := leBytes128 q1) (spF + 0x808#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (bs := leBytes128 q2) (spF + 0x818#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (bs := leBytes64 rb0.x29 ++ leBytes64 rb0.x30) (spF + 0x830#64) 16
    (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (bs := leBytes64 rb0.x28 ++ leBytes64 rb0.x21) (spF + 0x840#64) 16
    (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (bs := leBytes64 rb0.x20 ++ leBytes64 rb0.x19) (spF + 0x850#64) 16
    (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit spF 0x2c0 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x2c1 0x517 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x7d8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x7e0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x7e8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x7f0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x7f8 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x808 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x818 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x828 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x830 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x840 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x850 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  have hfree := stackBelow_free_uninit (sp := rb0.sp) (rem := rem) (frame := 2144) hf_le
  exact Reaches.mono_pre (Entails.trans (by sep_perm : _ ⊢ (StackBelow spF rem ∗ ptsToUninit spF 2144) ∗ R)
    (sepConj_mono_left R (Entails.of_eq hfree))) hk

private theorem ws_decrypt_prekey_epilogue_64 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    {rb0 rb : MachineRegs} {rem : Nat} {sretPtr wakerVt : BitVec 64}
    {optPt : Option (List (BitVec 8))} {Frame Out : SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded handshakeDecryptPrekeyAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 2144 ≤ rb0.sp.toNat)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 2144#64) (hx19 : rb.x19 = sretPtr)
    (hx29 : rb.x29 = (rb0.sp - 2144#64) + 0x830#64)
    (hcs_mid : rb.x22 = rb0.x22 ∧ rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧
      rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27)
    (hsimd : SimdCsEq rb0 rb)
    (hwand : PollReadyVecResultOwn m.Block sretPtr optPt ∗ Frame ⊢ Out) :
    Reaches onExit (pl.atomAddr handshakeDecryptPrekeyAtom.id + 0x064#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 2144#64) rem ∗ ptsToUninit sretPtr 48 ∗
        PollReadyVecResultOwn m.Block ((rb0.sp - 2144#64) + 0x7f8#64) optPt ∗
        ptsToUninit (rb0.sp - 2144#64) 0x2c0 ∗ ptsToU8 ((rb0.sp - 2144#64) + 0x2c0#64) .full 1#8 ∗
        ptsToUninit ((rb0.sp - 2144#64) + 0x2c1#64) 0x517 ∗ MdpWakerCtxOwn ((rb0.sp - 2144#64) + 0x7d8#64) wakerVt ∗
        ptsToUninit ((rb0.sp - 2144#64) + 0x7f0#64) 8 ∗ ptsToUninit ((rb0.sp - 2144#64) + 0x828#64) 8 ∗
        DecryptOuterSavedRegs ((rb0.sp - 2144#64) + 0x830#64) rb0 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 2144) ∗ Out) := by
  have _ := hcode; have _ := hsret_al
  have hspF_al : (rb0.sp - 2144#64).toNat % 16 = 0 := by bv_omega
  refine reaches_apply_sub
    (ws_relocHead_pollReadyVecResult m.Block optPt ((rb0.sp - 2144#64) + 0x7f8#64) sretPtr hsret_48)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bs40, hw0_ne, hl40⟩
  rw [show ((rb0.sp - 2144#64) + 0x7f8#64) + 8#64 = (rb0.sp - 2144#64) + 0x800#64 by bv_omega]
  have hr : rb = { rb with sp := rb0.sp - 2144#64, x19 := sretPtr, x29 := (rb0.sp - 2144#64) + 0x830#64 } := by
    cases rb; dsimp only at hsp hx19 hx29 ⊢; rw [hsp, hx19, hx29]
  rw [hr]; sym_steps to 0x6c; sym_branch hpend; swap
  · exact False.elim ((by intro heq; apply hw0_ne; bv_omega : w0 + 3#64 ≠ 0#64) (by simpa using hpend))
  have hpack_src : (ptsToU64 ((rb0.sp - 2144#64) + 0x7f8#64) .full w0 ∗
        ptsTo ((rb0.sp - 2144#64) + 0x800#64) .full bs40) =
      (ptsToU128 ((rb0.sp - 2144#64) + 0x7f8#64) .full (word128OfBytesLE (leBytes64 w0 ++ bs40) 0) ∗
        ptsToU128 ((rb0.sp - 2144#64) + 0x808#64) .full (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 16) 0) ∗
        ptsToU128 ((rb0.sp - 2144#64) + 0x818#64) .full (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 32) 0)) := by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using
      ws_ptsTo_u64_tail40_eq_u128x3 ((rb0.sp - 2144#64) + 0x7f8#64) w0 hl40
  sep_rw [Entails.of_eq hpack_src]
  sep_rw [Entails.of_eq (ptsToUninit_add (addr := sretPtr) (m := 32) (n := 16) (by decide))]
  sym_steps to 0xb0; repeat rw [← ptsToU128_pair_eq]
  dsimp only [MdpWakerCtxOwn, DecryptOuterSavedRegs]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x1e0
  refine ws_reaches_free_decryptOuterFrame rb0 rem wakerVt
    (word128OfBytesLE (leBytes64 w0 ++ bs40) 0) (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 16) 0)
    (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 32) 0) hf_le
    (by dsimp only [ptsToU8, ptsToU128]; sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq (ws_ptsTo_u64_tail40_eq_u128x3 sretPtr w0 hl40).symm]
  have hout : (((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40) ∗
      ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗
        PollReadyVecResultOwn m.Block sretPtr optPt)) ∗ Frame) ⊢ Out :=
    Entails.trans (sepConj_mono_left Frame (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _))) hwand
  refine reaches_apply_sub hout (by sep_frame; exact Entails.rfl) ?_
  sym_steps 1; sym_bind_regs rbFin
  rcases hcs_mid with ⟨e22, e23, e24, e25, e26, e27⟩
  rcases hsimd with ⟨ed8, ed9, ed10, ed11, ed12, ed13, ed14, ed15⟩
  have hcs : CalleeSavedPreserved rb0 rbFin :=
    { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := e22, x23_eq := e23, x24_eq := e24,
      x25_eq := e25, x26_eq := e26, x27_eq := e27, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
      d8_eq := ed8, d9_eq := ed9, d10_eq := ed10, d11_eq := ed11,
      d12_eq := ed12, d13_eq := ed13, d14_eq := ed14, d15_eq := ed15 }
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ ?_) (Reaches.refl onExit rb0.x30 _)
  refine Entails.trans (by sep_frame : _ ⊢ regsOwn rbFin ∗ StackBelow rb0.sp (rem + 2144) ∗ Out) ?_
  exact Entails.trans (pure_sepConj_intro_left hcs Entails.rfl)
    (sepExists_intro (fun r => ⌜CalleeSavedPreserved rb0 r⌝ ∗ regsOwn r ∗ StackBelow rb0.sp (rem + 2144) ∗ Out) rbFin)

private theorem ws_fold_mdpFutureInit_stk (pl : LinkPlacement) (rb0 : MachineRegs)
    (spF ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr wakerVt : BitVec 64) :
    (ptsTo spF .full (leBytes64 ctPtr ++ leBytes64 remotePtr) ∗
      ptsTo (spF + 16#64) .full (leBytes64 localPtr ++ leBytes64 sessPtr) ∗
      ptsTo (spF + 32#64) .full (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++ leBytes64 idPtr) ∗
      ptsTo (spF + 48#64) .full (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 opkPtr) ∗
      ptsTo (spF + 64#64) .full (leBytes128 (spkPtr ++ pl.atomAddr preKeyStoreVtAtom.id) ++
        leBytes128 (word128OfBytesLE (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++
          (leBytes64 spkPtr ++ (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr))) 16)) ∗
      ptsTo (spF + 96#64) .full (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++ leBytes64 (spF + 0x82f#64)) ∗
      ptsToUninit (spF + 0x70#64) 0x250 ∗ ptsTo (spF + 0x2c0#64) .full [BitVec.truncate 8 0#64] ∗
      ptsToUninit (spF + 0x2c1#64) 0x517 ∗ ptsTo (spF + 0x7d8#64) .full (leBytes64 wakerVt ++ leBytes64 wakerVt) ∗
      ptsTo (spF + 0x7e8#64) .full (leBytes64 0#64) ∗ ptsTo (spF + 0x830#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (spF + 0x840#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x21) ∗
      ptsTo (spF + 0x850#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
    (MdpFutureInitOwn pl spF ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr (spF + 0x82f#64) ∗
      MdpWakerCtxOwn (spF + 0x7d8#64) wakerVt ∗ DecryptOuterSavedRegs (spF + 0x830#64) rb0) := by
  have hq0 (a b : BitVec 64) : leBytes128 (b ++ a) = leBytes64 a ++ leBytes64 b := by
    rw [← (by simp : word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = b ++ a),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero, List.take_of_length_le (by simp)]
  have hq1 (a b c d : BitVec 64) :
      leBytes128 (word128OfBytesLE (leBytes64 a ++ (leBytes64 b ++ (leBytes64 c ++ leBytes64 d))) 16) =
        leBytes64 c ++ leBytes64 d := by
    rw [← List.append_assoc, ← hq0 a b, ← hq0 c d, word128OfBytesLE_leBytes128_pair_16, hq0]
  rw [← ptsToU128_pair_eq]
  dsimp only [MdpFutureInitOwn, MdpWakerCtxOwn, DecryptOuterSavedRegs, ptsToU128, ptsToU8]
  rw [hq0, hq1, show BitVec.truncate 8 0#64 = 0#8 from rfl]
  simp only [← ptsToU64_pair_eq, BitVec.add_assoc, BitVec.reduceAdd]; dsimp only [ptsToU64]; sep_perm

set_option maxHeartbeats 600000 in
/-- Top-level `AbiCallOk` contract for `Historical/WeakState`'s
`libsignal_cli_handshake::decrypt_prekey` (`handshakeDecryptPrekeySym`) against
`HrmSpecs.handshakeDecryptPrekeySpec` (ZERO `CliHrmLoadedCtx` required). -/
theorem ws_decrypt_prekey_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (hops : CliHrmModelOps) (abortEnv : SepProp)
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac)
    (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hplHrm : LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliHrmPlacement pl)
    (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ WeakStateDecryptLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrts : RuntimeSatisfiesModule pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortEnv)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortEnv)
    (hslow : ∀ p s d dqO dqD b pa sa, AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
        (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
        (fun k bp => ProstDecodeErrorInnerOwn m.Block bp k 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
    (hdom : hops.decPrekeyDom = wsDecPrekeyDom F K pops sops := by rfl)
    (heval : hops.decPrekeyEval = wsDecPrekeyEval F K pops sops := by rfl)
    (hphys : wsDecPrekeyPhys pops sops pm.serialized.length ≤
      hops.hrmPhys pm.serialized.length)
    (hslots : wsDecPrekeySlots pops sops ≤ hops.hrmSlots pm.serialized.length)
    (hstack : handshakeDecPrekeyStack m pops sops ≤ hops.hrmStack := by omega)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m hops abortEnv sretPtr ctPtr remotePtr
        localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr dqCt dqR dqL dqSpk
        dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev chIdOwn
        chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) := by
  rw [hplHrm.sym_decrypt_prekey]
  have hctxW : ctx ⊢ WeakStateDecryptPrekeyCtx pl :=
    Entails.trans hctx (by unfold WeakStateDecryptLoadedCtx; sep_cancel)
  have hcode : ctx ⊢ CodeAtomLoaded handshakeDecryptPrekeyAtom pl :=
    ws_ctx_outer hctxW
  have hv_60 := hplHrm.no_veneers handshakeDecryptPrekeyAtom.id 0x60
  have _ := hcode; have _ := hv_60
  have hclosure := fun pollSretPtr futPtr cxPtr csprngPtr =>
    ws_mdp_closure_ok m hpool F K pops sops abortEnv pollSretPtr futPtr cxPtr
      ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr csprngPtr
      (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id) nextPtr
      dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail
      slotsAvail hplHrm hndef_mc hctx hrt hm hrts hwire hp hs hslow hevict hcommit hmlkem
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [handshakeDecryptPrekeySpec]; rw [hdom, heval]
  refine reaches_pure_4th fun ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7,
      hsret_ne, hsret_al, hsret_48, hct_ne, hct_al, hrem_ne, hrem_al, hloc_ne,
      hloc_al, hsess_ne, hsess_al, hid_ne, hid_al, hid_80, hopk_ne, hopk_al,
      hspk_ne, hspk_al, hkpk_ne, hkpk_al, hkpk_80, hinner_addrs, hdqFs_panic,
      hdom_ok, hpa_in, hsa_in⟩ => ?_
  have _ := hsret_ne; have _ := hinner_addrs; have _ := hdqFs_panic
  rw [wsDecPrekeyEval_isPanic_false]; simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp]
  refine ws_reaches_pksm_bound_248 (by sep_frame; exact Entails.rfl) fun hct_248 => ?_
  let stackArgs :=
    leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr ++
    leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr ++
    leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)
  refine reaches_ptsTo_lt_pow64 (ptr := rb0.sp) (dq := dqSp) (bs := stackArgs)
    (by sep_frame; exact Entails.rfl) fun hsp_args_lt => ?_
  apply Reaches.assert_pure (φ := hops.hrmStack ≤ rb0.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame)
  intro hsp_ge_hrm
  have _ : 16384 ≤ hops.hrmStack := by dsimp only [handshakeDecPrekeyStack] at hstack; omega
  have hf_le : 2144 ≤ rb0.sp.toNat := by omega
  let rem := hops.hrmStack - 2144
  have hrem_eq : hops.hrmStack = 2144 + rem := by omega
  have hrem_need : messageDecryptPrekeyClosureStack m pops sops ≤ rem := by
    dsimp only [handshakeDecPrekeyStack] at hstack
    dsimp only [messageDecryptPrekeyClosureStack]; omega
  have hstackArgs_split : ptsTo rb0.sp dqSp stackArgs =
      (ptsTo rb0.sp dqSp (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr) ∗
       ptsTo (rb0.sp + 16#64) dqSp (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr) ∗
       ptsToU64 (rb0.sp + 32#64) dqSp (pl.atomAddr kyberPreKeyStoreVtAtom.id)) := by
    have ha1 := ptsTo_append (addr := rb0.sp) (dq := dqSp)
      (bs1 := leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr)
      (bs2 := (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr) ++
        leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) (by simp)
    have ha2 := ptsTo_append (addr := rb0.sp + 16#64) (dq := dqSp)
      (bs1 := leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr)
      (bs2 := leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) (by simp)
    dsimp only [stackArgs, ptsToU64]; simp only [List.append_assoc] at ha1 ha2 ⊢
    rw [show (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr).length = 16 from rfl,
      show rb0.sp + BitVec.ofNat 64 16 = rb0.sp + 16#64 from rfl] at ha1
    rw [show (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr).length = 16 from rfl,
      show (rb0.sp + 16#64) + BitVec.ofNat 64 16 = rb0.sp + 32#64 by bv_omega] at ha2
    rw [ha1, ha2]
  sep_rw [Entails.of_eq hstackArgs_split]
  rw [regs_eq_of_fields rb0
    ({ rb0 with
       x0 := ctPtr, x1 := remotePtr, x2 := localPtr, x3 := sessPtr,
       x4 := pl.atomAddr sessionStoreVtAtom.id, x5 := idPtr,
       x6 := pl.atomAddr identityStoreVtAtom.id, x7 := opkPtr, x8 := sretPtr })
    (h0 := hx0) (h1 := hx1) (h2 := hx2) (h3 := hx3) (h4 := hx4)
    (h5 := hx5) (h6 := hx6) (h7 := hx7) (h8 := hx8), hrem_eq]
  sym_stack_alloc 2144; sym_steps to 0x28
  rw [show (rb0.sp - 48#64) - 2096#64 = rb0.sp - 2144#64 by bv_omega]
  refine reaches_forget_u64 (rb0.sp - 2144#64) 0#64
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb0.sp - 2144#64) 8 2088 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x60; sym_bind_regs rCall
  sep_rw [Entails.of_eq hstackArgs_split.symm]
  rw [show (rb0.sp - 48#64) - 88#64 = (rb0.sp - 2144#64) + 0x7d8#64 by bv_omega,
    show (rb0.sp - 48#64) - 1#64 = (rb0.sp - 2144#64) + 0x82f#64 by bv_omega,
    show rb0.sp - 48#64 = (rb0.sp - 2144#64) + 0x830#64 by bv_omega]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.add_sub_cancel_left]
  have htail64 : ptsToUninit ((rb0.sp - 2144#64) + 0x7f0#64) 64 =
      (ptsToUninit ((rb0.sp - 2144#64) + 0x7f0#64) 8 ∗
       ptsToUninit ((rb0.sp - 2144#64) + 0x7f8#64) 48 ∗
       ptsToUninit ((rb0.sp - 2144#64) + 0x828#64) 8) := by
    rw [ptsToUninit_add (addr := (rb0.sp - 2144#64) + 0x7f0#64) (m := 8) (n := 56) (by decide),
      show ((rb0.sp - 2144#64) + 0x7f0#64) + 8#64 = (rb0.sp - 2144#64) + 0x7f8#64 by bv_omega,
      ptsToUninit_add (addr := (rb0.sp - 2144#64) + 0x7f8#64) (m := 48) (n := 8) (by decide),
      show ((rb0.sp - 2144#64) + 0x7f8#64) + 48#64 = (rb0.sp - 2144#64) + 0x828#64 by bv_omega]
  sep_rw [Entails.of_eq htail64]
  refine reaches_apply_sub
    (ws_fold_mdpFutureInit_stk pl rb0 (rb0.sp - 2144#64) ctPtr remotePtr localPtr
      sessPtr idPtr opkPtr spkPtr kpkPtr
      (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (B := MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr
      kpkPtr nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName
      rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
      physAvail slotsAvail)
    Entails.rfl (by dsimp only [MdpEnvOwn]; sep_frame; exact Entails.rfl) ?_
  have ⟨hrC_x0, hrC_x1, hrC_x2, hpsr_ne, hpsr_al, hpsr_48, hfut_ne, hspF_al,
      hfut_bnd, hcx_ne, hcx_al, hcx_24, hcsprng_ne⟩ :
      rCall.x0 = (rb0.sp - 2144#64) + 0x7f8#64 ∧ rCall.x1 = rb0.sp - 2144#64 ∧
      rCall.x2 = (rb0.sp - 2144#64) + 0x7d8#64 ∧ (rb0.sp - 2144#64) + 0x7f8#64 ≠ 0#64 ∧
      ((rb0.sp - 2144#64) + 0x7f8#64).toNat % 8 = 0 ∧ ((rb0.sp - 2144#64) + 0x7f8#64).toNat + 48 ≤ 2 ^ 64 ∧
      rb0.sp - 2144#64 ≠ 0#64 ∧ (rb0.sp - 2144#64).toNat % 16 = 0 ∧ (rb0.sp - 2144#64).toNat + 0x7d8 ≤ 2 ^ 64 ∧
      (rb0.sp - 2144#64) + 0x7d8#64 ≠ 0#64 ∧ ((rb0.sp - 2144#64) + 0x7d8#64).toNat % 8 = 0 ∧
      ((rb0.sp - 2144#64) + 0x7d8#64).toNat + 24 ≤ 2 ^ 64 ∧ (rb0.sp - 2144#64) + 0x82f#64 ≠ 0#64 := by
    dsimp only [rCall]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega
  have hpa_cl : wsDecPrekeyPhys pops sops pm.serialized.length ≤ physAvail :=
    Nat.le_trans hphys hpa_in
  have hsa_cl : wsDecPrekeySlots pops sops ≤ slotsAvail :=
    Nat.le_trans hslots hsa_in
  sym_call (hclosure ((rb0.sp - 2144#64) + 0x7f8#64) (rb0.sp - 2144#64)
    ((rb0.sp - 2144#64) + 0x7d8#64) ((rb0.sp - 2144#64) + 0x82f#64))
  sym_bind_regs rRet; have hcsRet : CalleeSavedPreserved rCall _ := ‹_›
  rw [show 2144 + rem = rem + 2144 by omega]
  have hrRet_29 : rRet.x29 = (rb0.sp - 2144#64) + 0x830#64 := by dsimp only [rRet]; bv_omega
  have hsimd_ret : SimdCsEq rb0 rRet :=
    ⟨hcsRet.d8_eq, hcsRet.d9_eq, hcsRet.d10_eq, hcsRet.d11_eq,
     hcsRet.d12_eq, hcsRet.d13_eq, hcsRet.d14_eq, hcsRet.d15_eq⟩
  cases hres : wsDecPrekeyEval F K pops sops entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape with
  | panic =>
    dsimp only; sym_open_inv as ⟨hf⟩; exact False.elim hf
  | err =>
    dsimp only; sym_open_inv as ⟨hf⟩; exact False.elim hf
  | ok val =>
    rcases val with ⟨pt, c1, c2, c4, c5, c6, c7⟩
    dsimp only [MdpClosureReadyPost, MdpEnvOwn]
    sym_open_inv as ⟨pa', sa', np', tp', hpa', hsa'⟩
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (ws_decrypt_prekey_epilogue_64 (rb := rRet) (optPt := some pt)
        (wakerVt := pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id)
        m hcode hsp0 hf_le hsret_al hsret_48 rfl rfl hrRet_29
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hsimd_ret ?_)
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa')
    refine Entails.trans ?_ (sepExists_intro _ np')
    refine Entails.trans ?_ (sepExists_intro _ tp')
    rw [pure_eq_emp ⟨by omega, by omega⟩, emp_sepConj]; sep_perm

end BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey
