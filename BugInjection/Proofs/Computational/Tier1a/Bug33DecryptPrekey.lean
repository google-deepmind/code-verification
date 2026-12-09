/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey4
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter
public import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import VerifiedLibraries.Mallocng
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# Top-Level `Natural/Bug33` `decrypt_prekey` Contract (`Bug33DecryptPrekey`)

Composes `Bug33DecryptPrekey1..4` (Stage A + Stage B on the OPK happy path)
with `HandshakeTryDecrypt.try_decrypt_with_state_of_narrow_ctx` and the
45-instruction outer wrapper (`bug33OuterWin_000` + `bug33OuterWin_140`, frame
`2112` B) to prove `bug33_decrypt_prekey_ok` against `handshakeDecryptPrekeySpec`
with `Bug33`'s OPK-preserving evaluator `bug33DecPrekeyEval` (`chOpk` unchanged).
-/

@[expose] public section

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

namespace BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec CalleeSavedPreserved Dfrac Entails MachineRegs Reaches
  SepPersistent SepProp StackBelow emp fdCredit fsEntries ptsTo ptsToU8
  ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsToUninit_add
  pure_sepConj_intro_left regsOwn sepConj_assoc sepConj_comm
  sepConj_elim_left sepConj_elim_right sepConj_emp sepConj_mono_left
  sepConj_mono_right sepExists_intro sepImp_mp emp_sepConj
  stackBelow_free_uninit
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement)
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
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmModelOps DirChanges HrmEval handshakeDecryptPrekeySpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmPlacement handshakeDecryptPrekeySym
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliAddressOwn CliHwStorageInv DirOwn PollReadyVecResultOwn
  PreKeySignalMessageOwn addressTextBytes decimalBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  DirValidRead SpkFileBounded StoresTraitVtablesLoaded baseKeysSuffixBytes
  dirGetOpt dirUpsert evalGetIdentityKeyPair evalGetKyberPreKey
  evalGetLocalRegId evalGetPreKey evalGetSignedPreKey evalLoadSession
  evalMarkKyberUsed evalPeerIdentity idKeyPairFileBytes identitiesDirBytes
  identityStoreVtAtom kyberPreKeyStoreVtAtom lastResortKyberDirBytes
  oneTimeKyberDirBytes oneTimePreKeysDirBytes preKeyStoreVtAtom
  regIdFileBytes sessionStoreVtAtom sessionsDirBytes signedPreKeyStoreVtAtom
  signedPreKeysDirBytes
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
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomAddr shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_no_veneers
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeChainCloneAtom handshakeDecryptPrekeyAtom
  messageDecryptPrekeyClosureAtom reaches_pure_4th
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  reaches_forget_ptsTo reaches_merge_uninit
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
  SimdV10To15Eq handshakeDecPrekeyPhys
  handshakeDecPrekeySlots handshakeDecPrekeyStack handshakeProcessPrekeyEval
  tryDecryptPhysCost_le_linear tryDecryptSlotsCost_le_const
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpArgsBlock MdpFrontArgs MdpFrontArgsValid peerTrustedBool regs_eq_of_fields
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter (
  DecryptOuterSavedRegs MdpEnvOwn MdpWakerCtxOwn messageDecryptPrekeyClosureStack
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  SimdCsEq pure_eq_emp ptsToU64_pair_eq reloc_pair reloc_vecU8
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  mallocPhysCost_le_linear mallocSlotsCost_le_const
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  reaches_ptsTo_lt_pow64 reloc_ptsTo_len split_ptsTo_word128
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_u64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  ptsToU128_pair_eq reaches_apply_sub
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyAtoms (
  Bug33DecryptPrekeyCtx bug33OuterWin_000 bug33OuterWin_140
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyBase (
  reaches_with_bug33Outer
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey1 (
  bug33_step1_load_none bug33_step2_is_trusted bug33_step3_promote_false
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey2 (
  bug33_step4_get_spk bug33_step5a_get_kpk bug33_step5b_get_opk
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey3 (
  bug33_step6a_idkp_and_bob bug33_step6b_local_reg_promote
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey4 (
  Bug33FreshBobSd bug33ChainCloneSpec bug33MdpWin_0420 bug33_stageb_clone_15b0
  bug33_stageb_commit_01e0 bug33_stageb_try_decrypt_1b70
)

/-! ## 1. `Bug33` Pure Domain & OPK-Preserving Evaluator -/

/-- Pure domain predicate for `Bug33`'s OPK happy path through
`libsignal_cli_handshake::decrypt_prekey` (`load_session = none`,
`promote_matching = false`, `opkId = some`, fresh Bob session decrypts and
commits with `chOpk` left intact). -/
def bug33DecPrekeyDom
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) : Prop :=
  rName.length ≤ 8180 ∧
  pm.message.ciphertext.length ≤ pm.serialized.length ∧
  chIdPeers.length ≤ 64 ∧ chKpkOt.length ≤ 64 ∧
  chKpkLr.length ≤ 64 ∧ chSess.length ≤ 64 ∧
  DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev) ∧
  (∀ bs, dirGetOpt entries sessionsDirBytes chSess
      (addressTextBytes rName rDev) = some bs → bs ≠ [] →
    sops.sessDeserBounded bs) ∧
  evalLoadSession sops.sessDec entries chSess rName rDev = some none ∧
  DirValidRead entries identitiesDirBytes chIdPeers rName ∧
  (∃ peerOpt, evalPeerIdentity entries chIdPeers rName = some peerOpt ∧
    peerTrustedBool peerOpt pm.identityKey = true) ∧
  pops.promoteMatchingBounded [] none ∧
  pops.promoteMatch [] none pm.messageVersion.toNat pm.baseKey.serialize =
    some (false, [], none) ∧
  pm.messageVersion ≠ 3#8 ∧
  ∃ (kp : KyberPayload) (opkId : BitVec 32)
      (spkRec : CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure)
      (ourSpkKp : KeyPair)
      (kpkRec : CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure)
      (kpkPub kpkSec : List (BitVec 8))
      (opkRec : CryptoVerification.RecordCodecs.PreKeyRecord)
      (ourOpkKp : KeyPair)
      (ourIk : IdentityKey) (ourIdSk : PrivateKey)
      (bobSd0 : ProtoSessionData) (localRegId : BitVec 32)
      (pt : List (BitVec 8)) (sd'' : ProtoSessionData)
      (chOt' chLr' : DirChanges) (serBs : List (BitVec 8)),
    pm.kyberPayload = some kp ∧
    pm.preKeyId = some opkId ∧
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
    DirValidRead entries oneTimePreKeysDirBytes chOpk
      (decimalBytes opkId.toNat) ∧
    evalGetPreKey entries chOpk opkId = some opkRec ∧
    curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey =
      .ok ourOpkKp ∧
    DirValidRead entries [] chIdOwn idKeyPairFileBytes ∧
    evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk) ∧
    Kyber1024DecapsTerminates kpkSec ∧
    pops.bobPre ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
      kp.ciphertext (some ourOpkKp) ∧
    pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec
      kp.ciphertext (some ourOpkKp)
      (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp =
      .ok bobSd0 ∧
    pops.archiveCurrBounded none ∧
    pops.promotePrev [] none = [] ∧
    DirValidRead entries [] chIdOwn regIdFileBytes ∧
    evalGetLocalRegId entries chIdOwn = some localRegId ∧
    let bobSd : ProtoSessionData :=
      { bobSd0 with
        remoteRegistrationId := pm.registrationId
        localRegistrationId := localRegId }
    Bug33FreshBobSd bobSd pm.message.messageVersion ∧
    TryDecryptWithStateBounded F K pops bobSd pm.message rName lName tape ∧
    pops.tryDecryptPred bobSd pm.message .preKey rName rDev lName lDev tape ∧
    pops.allowSetSessionState ∧
    evalTryDecryptWithState F K pops bobSd pm.message .preKey rName
      (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape = .ok (pt, sd'') ∧
    DirValidRead entries lastResortKyberDirBytes chKpkLr
      (decimalBytes kp.preKeyId.toNat ++ baseKeysSuffixBytes) ∧
    evalMarkKyberUsed entries chKpkOt chKpkLr kp.preKeyId pm.signedPreKeyId
      pm.baseKey = (true, chOt', chLr') ∧
    sops.sessSerBounded [] (some sd'') ∧
    sops.sessEnc [] (some sd'') = some serBs

/-- OPK-preserving evaluator for `Bug33`'s `decrypt_prekey`: identical to clean
`handshakeDecPrekeyEval` on the OPK happy path except `chOpk` is returned
unchanged (no `remove_pre_key`). -/
def bug33DecPrekeyEval
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) :
    HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges ×
      DirChanges × DirChanges × DirChanges) :=
  match evalLoadSession sops.sessDec entries chSess rName rDev with
  | some none =>
    match handshakeProcessPrekeyEval pops entries pm rName lName
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk none with
    | some ([], sd, some (kpkId, spkId), some _opkId) =>
      let sessVer : BitVec 32 :=
        if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion
      if sessVer != pm.message.messageVersion.zeroExtend 32 then .err
      else
        match evalTryDecryptWithState F K pops sd pm.message .preKey
          rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape with
        | .ok (pt, sd'') =>
          let chPeers' :=
            dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize
          let (ok, chOt', chLr') :=
            evalMarkKyberUsed entries chKpkOt chKpkLr kpkId spkId pm.baseKey
          if ok then
            match sops.sessEnc [] (some sd'') with
            | some serBs =>
              let chSess' :=
                dirUpsert chSess (addressTextBytes rName rDev) serBs
              .ok (pt, chIdOwn, chPeers', chOt', chLr', chOpk, chSess')
            | none => .err
          else .err
        | .err => .err
        | .panic => .panic
    | _ => .err
  | _ => .err

/-! ## 2. Narrow Closure Context & `Bug33` Future Layout -/

/-- Minimal persistent context for `Bug33`'s `decrypt_prekey` (closure +
outer wrapper + `try_decrypt_with_state` + trait vtables + log off). -/
def Bug33DecryptLoadedCtx (pl : LinkPlacement) : SepProp :=
  Bug33DecryptPrekeyCtx pl ∗
  CodeAtomLoaded bug33MdpWin_0420
    (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_0420.id 0x420) ∗
  TryDecryptLoadedCtx pl ∗
  StoresTraitVtablesLoaded pl ∗
  MaxLogOffCtx pl

instance instSepPersistentBug33DecryptLoadedCtx (pl : LinkPlacement) :
    SepPersistent (Bug33DecryptLoadedCtx pl) := by
  unfold Bug33DecryptLoadedCtx Bug33DecryptPrekeyCtx MaxLogOffCtx
    StoresTraitVtablesLoaded ptsToU64
  dsimp only
  infer_instance

/-- Initial `Bug33` `message_decrypt_prekey` future state (`0x7b8` B, state byte
at `+0x2a4`). -/
def Bug33MdpFutureInitOwn (pl : LinkPlacement)
    (futPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      csprngPtr : BitVec 64) : SepProp :=
  MdpArgsBlock pl futPtr
    { pollSretPtr := 0#64, futPtr := futPtr, cxPtr := 0#64, ctPtr := ctPtr,
      remoteAddrPtr := remotePtr, localAddrPtr := localPtr,
      sessionStorePtr := sessPtr, identityStorePtr := idPtr,
      preKeyStorePtr := opkPtr, signedPreKeyStorePtr := spkPtr,
      kyberPreKeyStorePtr := kpkPtr, csprngPtr := csprngPtr, wakerVt := 0#64 } ∗
  ptsToUninit (futPtr + 0x70#64) 0x234 ∗
  ptsToU8 (futPtr + 0x2a4#64) .full 0#8 ∗
  ptsToUninit (futPtr + 0x2a5#64) 0x513

/-- Ready closure postcondition for `Bug33` (`0x7b8` B future with state `1#8` at
`+0x2a4`). -/
def Bug33MdpClosureReadyPost {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (pollSretPtr futPtr : BitVec 64) (optPt : Option (List (BitVec 8))) :
    SepProp :=
  PollReadyVecResultOwn m.Block pollSretPtr optPt ∗
  ptsToUninit futPtr 0x2a4 ∗
  ptsToU8 (futPtr + 0x2a4#64) .full 1#8 ∗
  ptsToUninit (futPtr + 0x2a5#64) 0x513

/-- `AbiSpec` for `Bug33`'s mutated `message_decrypt_prekey<Coins>` closure. -/
def bug33MdpClosureSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
      csprngPtr ≠ 0#64 ∧ innerAddrs = pm.message.addresses ∧
      bug33DecPrekeyDom F K pops sops entries pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape ∧
      handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ physAvail ∧
      handshakeDecPrekeySlots pops sops pm.serialized.length ≤ slotsAvail⌝ ∗
    ptsToUninit pollSretPtr 48 ∗
    Bug33MdpFutureInitOwn pl futPtr ctPtr remotePtr localPtr sessPtr idPtr
      opkPtr spkPtr kpkPtr csprngPtr ∗
    MdpWakerCtxOwn cxPtr wakerVt ∗
    MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev
      lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
      physAvail slotsAvail
  post := fun _ _ =>
    match bug33DecPrekeyEval F K pops sops entries pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape with
    | .ok (pt, c1, c2, c4, c5, c6, c7) =>
      ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
        ⌜physAvail - handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ pa ∧
          slotsAvail - handshakeDecPrekeySlots pops sops pm.serialized.length ≤ sa⌝ ∗
        Bug33MdpClosureReadyPost m pollSretPtr futPtr (some pt) ∗
        MdpWakerCtxOwn cxPtr wakerVt ∗
        MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
          np' dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev
          lName lDev c1 c2 chSpk c4 c5 c6 c7 tp' pa sa
    | _ => ⌜False⌝

#derive_abi_frames bug33MdpClosureSpec

attribute [local simp] bug33MdpClosureSpec_frameX16 bug33MdpClosureSpec_frameX30

/-! ## 3. Closure Composition (`bug33_mdp_closure_ok`) -/

private theorem pksm_focus_idKey (block : BitVec 64 → Nat → SepProp)
    (ctPtr : BitVec 64) (dq : Dfrac) (pm : PreKeySignalMessage)
    (ia : Option (List (BitVec 8))) :
    PreKeySignalMessageOwn block ctPtr dq pm ia ⊢
      LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (ctPtr + 0xc8#64) dq pm.identityKey ∗
      (LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (ctPtr + 0xc8#64) dq pm.identityKey -∗
        PreKeySignalMessageOwn block ctPtr dq pm ia) := by
  unfold PreKeySignalMessageOwn
  refine AtomSep.sepExists_elim fun pad7 => AtomSep.pure_sepConj_elim_left fun hp => ?_
  have h1 : (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn block ctPtr dq pm.message ia ∗
      LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (ctPtr + 0x78#64) dq pm.preKeyId ∗
      LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn block (ctPtr + 0x80#64) dq pm.serialized ∗
      LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn block (ctPtr + 0x90#64) dq pm.kyberPayload ∗
      LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (ctPtr + 0xa8#64) dq pm.baseKey ∗
      LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (ctPtr + 0xc8#64) dq pm.identityKey ∗
      AtomSep.ptsToU32 (ctPtr + 0xe8#64) dq pm.registrationId ∗
      AtomSep.ptsToU32 (ctPtr + 0xec#64) dq pm.signedPreKeyId ∗
      ptsToU8 (ctPtr + 0xf0#64) dq pm.messageVersion ∗
      ptsTo (ctPtr + 0xf1#64) dq pad7) ⊢
      LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (ctPtr + 0xc8#64) dq pm.identityKey ∗
      (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn block ctPtr dq pm.message ia ∗
       LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (ctPtr + 0x78#64) dq pm.preKeyId ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn block (ctPtr + 0x80#64) dq pm.serialized ∗
       LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn block (ctPtr + 0x90#64) dq pm.kyberPayload ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (ctPtr + 0xa8#64) dq pm.baseKey ∗
       AtomSep.ptsToU32 (ctPtr + 0xe8#64) dq pm.registrationId ∗
       AtomSep.ptsToU32 (ctPtr + 0xec#64) dq pm.signedPreKeyId ∗
       ptsToU8 (ctPtr + 0xf0#64) dq pm.messageVersion ∗
       ptsTo (ctPtr + 0xf1#64) dq pad7) := by sep_perm
  refine Entails.trans h1 (AtomSep.sepConj_mono_right _ (AtomSep.sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  rw [pure_eq_emp hp, emp_sepConj]; sep_perm

set_option maxHeartbeats 800000 in
private theorem bug33_mdp_stageb_all {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep Out : SepProp}
    {rb0 rB : MachineRegs} {rem paB saB : Nat} {nextPtr : BitVec 64}
    {dqCt dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {pm : PreKeySignalMessage} {kp : KyberPayload}
    {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdPeers chKpkOt chKpkLr chSess chOt' chLr' : DirChanges}
    {tape serBs : List (BitVec 8)} {bobSd sd'' : ProtoSessionData}
    {pt : List (BitVec 8)}
    (hpl : CliHrmPlacement pl) (hctxB : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (h420 : ctx ⊢ CodeAtomLoaded bug33MdpWin_0420
      (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_0420.id 0x420))
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrts : RuntimeSatisfiesModule pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hchain : ∀ srcBlock sretPtr srcPtr dq ch pa sa,
      AbiCallOk onExit (pl.atomAddr handshakeChainCloneAtom.id) ctx
        (bug33ChainCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq ch pa sa
          m.mallocStackNeed))
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (htry : ∀ sretPtr statePtr senderPtr receiverPtr smPtr np dqS dqR' dqSm dqTp
      sd sm smA mt st sN sD rN rD tp pa sa,
      AbiCallOk onExit (pl.atomAddr
        LibsignalBinary.Proofs.Cli.HandshakeBase.tryDecryptWithStateAtom.id) ctx
        (LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.tryDecryptWithStateSpec
          m F K pops abortPre sretPtr statePtr senderPtr receiverPtr smPtr np
          dqS dqR' dqSm dqTp sd sm smA mt st sN sD rN rD tp pa sa))
    (ha : MdpFrontArgsValid a) (hid_80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hkpk_80 : a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 208 + tryDecryptStackNeed m pops + pops.callStack + sops.pollStack +
      m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hrn_len : rName.length ≤ 8180)
    (hch_peers : chIdPeers.length ≤ 64) (hch_ot : chKpkOt.length ≤ 64)
    (hch_lr : chKpkLr.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeer_some : ∃ peerOpt, evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (hv_ot : DirValidRead entries oneTimeKyberDirBytes chKpkOt
      (decimalBytes kp.preKeyId.toNat))
    (hv_lr : DirValidRead entries lastResortKyberDirBytes chKpkLr
      (decimalBytes kp.preKeyId.toNat ++ baseKeysSuffixBytes))
    (hmk_ok : evalMarkKyberUsed entries chKpkOt chKpkLr kp.preKeyId pm.signedPreKeyId
      pm.baseKey = (true, chOt', chLr'))
    (hser_bnd : sops.sessSerBounded [] (some sd''))
    (hser_ok : sops.sessEnc [] (some sd'') = some serBs)
    (hinner_addrs : innerAddrs = pm.message.addresses)
    (hfresh : Bug33FreshBobSd bobSd pm.message.messageVersion)
    (htry_bnd : TryDecryptWithStateBounded F K pops bobSd pm.message rName lName tape)
    (htry_pred : pops.tryDecryptPred bobSd pm.message .preKey rName rDev lName lDev tape)
    (hset_allow : pops.allowSetSessionState)
    (htry_ok : evalTryDecryptWithState F K pops bobSd pm.message .preKey
      rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape = .ok (pt, sd''))
    (hpaB : 10000000 + (tryDecryptPhysCost pops pm.message.ciphertext.length +
      pops.callPhys + mallocPhysCost 32) +
      (2 * mallocPhysCost 32 + sops.pollPhys + sops.keyPollPhys +
        sops.sessPollPhys) ≤ paB)
    (hsaB : 640 + (tryDecryptSlotsCost pops pm.message.ciphertext.length +
      pops.callSlots + mallocSlotsCost 32) +
      (2 * mallocSlotsCost 32 + sops.pollSlots + sops.keyPollSlots +
        sops.sessPollSlots) ≤ saB)
    (hspB : rB.sp = rb0.sp - 0xcd0#64) (hx19 : rB.x19 = a.futPtr)
    (hx21 : rB.x21 = a.remoteAddrPtr) (hx25 : rB.x25 = a.ctPtr + 0xc8#64)
    (hx27 : rB.x27 = a.pollSretPtr) (hx29 : rB.x29 = rb0.sp - 0x60#64)
    (hsimdB : SimdV10To15Eq rb0 rB)
    (hwand : ∀ paE saE np' tp',
      paB - 10000000 - (tryDecryptPhysCost pops pm.message.ciphertext.length +
        pops.callPhys + mallocPhysCost 32) -
        (2 * mallocPhysCost 32 + sops.pollPhys + sops.keyPollPhys +
          sops.sessPollPhys) ≤ paE →
      saB - 640 - (tryDecryptSlotsCost pops pm.message.ciphertext.length +
        pops.callSlots + mallocSlotsCost 32) -
        (2 * mallocSlotsCost 32 + sops.pollSlots + sops.keyPollSlots +
          sops.sessPollSlots) ≤ saE →
      (PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) ∗
       ptsToUninit a.futPtr 0x2a4 ∗ ptsToU8 (a.futPtr + 0x2a4#64) .full 1#8 ∗
       ptsToUninit (a.futPtr + 0x2a5#64) 0x513 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
       CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
       DirOwn m.Block (a.identityStorePtr + 40#64)
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
         (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) ∗
       DirOwn m.Block a.kyberPreKeyStorePtr
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chOt' ∗
       DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chLr' ∗
       DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
         (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
       CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
       fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap paE saE ∗ Keep) ⊢ Out) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x15b0#64)
      (ctx ∗ regsOwn rB ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.SessionRecordRawOwn m.Block
         (a.futPtr + 0xe0#64) .full [] (some bobSd) ∗
       ptsToUninit (a.futPtr + 0x250#64) 8 ∗
       ptsToU64 (a.futPtr + 0x258#64) .full
         (1#64 ||| (kp.preKeyId.zeroExtend 64 <<< 32)) ∗
       AtomSep.ptsToU32 (a.futPtr + 0x260#64) .full pm.signedPreKeyId ∗
       ptsToUninit (a.futPtr + 0x264#64) 0x40 ∗
       ptsToUninit (a.futPtr + 0x2a4#64) 1 ∗
       ptsToUninit (a.futPtr + 0x2a5#64) 0x513 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
       CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
       DirOwn m.Block (a.identityStorePtr + 40#64)
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
       DirOwn m.Block a.kyberPreKeyStorePtr
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt ∗
       DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr ∗
       DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
       CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
       fdCredit 1 ∗ fsEntries dqFs entries ∗
       ptsToUninit spF 0xb8 ∗ ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
       ptsToUninit (spF + 0xc0#64) 0xba0 ∗
       LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.MdpSavedRegs
         (rb0.sp - 0x70#64) rb0 ∗ m.Heap paB saB ∗ Keep)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (rem + 3280) ∗ Out) :=
  Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (bug33_stageb_clone_15b0 m a hpl.runtime hpl.no_veneers hctxB hrt hm hrts
      hchain ha
      hsp0 hf_le (by omega) (by omega) (by omega) hfresh hspB hx19 hx21 hx25
      hx27 hx29 hsimdB
      fun paC saC rC hpaC hsaC hspC h19_C h29_C hsimdC =>
    Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (bug33_stageb_try_decrypt_1b70 m a hpl.runtime hpl.no_veneers hctxB hvt
        hrt hm hlog hp hs htry ha hsp0 hf_le (by omega) hinner_addrs htry_bnd
        htry_pred hset_allow htry_ok (by omega) (by omega) hspC h19_C h29_C hsimdC
        fun saveFut np' tp' paD saD rD hpaD hsaD hspD h0_D h1_D h19_D h24_D h26_D
          h27_D h28_D h29_D hsimdD =>
      Reaches.mono_pre (by sep_frame; exact Entails.rfl)
        (bug33_stageb_commit_01e0 m a hpl.runtime hpl.no_veneers hctxB h420 hvt hrt
          hm hs ha hid_80 hkpk_80 hsp0 hf_le (by omega) hrn_len hch_peers hch_ot
          hch_lr hch_sess hv_peers hpeer_some hv_ot hv_lr hmk_ok
          hser_bnd hser_ok (by omega) (by omega) hspD h0_D h1_D h19_D h24_D h26_D
          h27_D h28_D h29_D hsimdD fun paE saE hpaE hsaE =>
          Entails.trans (by sep_perm) (hwand paE saE np' tp' (by omega) (by omega)))))

set_option maxHeartbeats 800000 in
private theorem bug33_mdp_stagea2 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 r4 : MachineRegs} {rem pa4 sa4 : Nat} {kpkFut : BitVec 64}
    {dqCt dqR dqL dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {chIdOwn chKpkOt chKpkLr chOpk : DirChanges}
    {rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    {pm : PreKeySignalMessage} {kp : KyberPayload}
    {innerAddrs : Option (List (BitVec 8))} {ourSpkKp : KeyPair}
    {kpkRec : CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure}
    {kpkPub kpkSec : List (BitVec 8)} {opkId : BitVec 32}
    {opkRec : CryptoVerification.RecordCodecs.PreKeyRecord}
    {ourOpkKp : KeyPair} {ourIk : IdentityKey} {ourIdSk : PrivateKey}
    {bobSd0 : ProtoSessionData} {localRegId : BitVec 32}
    {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctxB : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrts : RuntimeSatisfiesModule pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed +
      sops.pollStack ≤ rem)
    (hpa4 : (4500000 + sops.kpkPollPhys) + (200000 + sops.keyPollPhys) +
      (400000 + pops.callPhys + sops.keyPollPhys) +
      (pops.callPhys + sops.pollPhys) ≤ pa4)
    (hsa4 : (256 + sops.kpkPollSlots) + (64 + sops.keyPollSlots) +
      (128 + pops.callSlots + sops.keyPollSlots) +
      (pops.callSlots + sops.pollSlots) ≤ sa4)
    (hkp_eq : pm.kyberPayload = some kp) (hopk_id : pm.preKeyId = some opkId)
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
    (hv_opk : DirValidRead entries oneTimePreKeysDirBytes chOpk
      (decimalBytes opkId.toNat))
    (hopk : evalGetPreKey entries chOpk opkId = some opkRec)
    (hopk_dec : curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey = .ok ourOpkKp)
    (hv_id : DirValidRead entries [] chIdOwn idKeyPairFileBytes)
    (hid : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk))
    (hdec_ok : Kyber1024DecapsTerminates kpkSec)
    (hbob_pre : pops.bobPre ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
      kp.ciphertext (some ourOpkKp))
    (hbob : pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec
      kp.ciphertext (some ourOpkKp)
      (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp = .ok bobSd0)
    (hacb : pops.archiveCurrBounded none)
    (hprom_nil : pops.promotePrev [] none = [])
    (hv_reg : DirValidRead entries [] chIdOwn regIdFileBytes)
    (hlr : evalGetLocalRegId entries chIdOwn = some localRegId)
    (hsp4 : r4.sp = rb0.sp - 0xcd0#64) (hx0 : r4.x0 = kpkFut)
    (hx1 : r4.x1 = pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.getKyberPreKeyFutVtAtom.id)
    (hx19 : r4.x19 = a.futPtr) (hx21 : r4.x21 = a.futPtr + 0x370#64)
    (hx24 : r4.x24 = a.cxPtr) (hx26 : r4.x26 = a.futPtr + 0x378#64)
    (hx27 : r4.x27 = a.pollSretPtr) (hx29 : r4.x29 = rb0.sp - 0x60#64)
    (hsimd4 : SimdV10To15Eq rb0 r4)
    (hmlkem : pops.allowMlKem)
    (hk : ∀ paB saB (rB : MachineRegs),
      let bobSd : ProtoSessionData :=
        { bobSd0 with
          remoteRegistrationId := pm.registrationId
          localRegistrationId := localRegId }
      pa4 - (4500000 + sops.kpkPollPhys) - (200000 + sops.keyPollPhys) -
        (400000 + pops.callPhys + sops.keyPollPhys) -
        (pops.callPhys + sops.pollPhys) ≤ paB →
      sa4 - (256 + sops.kpkPollSlots) - (64 + sops.keyPollSlots) -
        (128 + pops.callSlots + sops.keyPollSlots) -
        (pops.callSlots + sops.pollSlots) ≤ saB →
      rB.sp = rb0.sp - 0xcd0#64 → rB.x19 = a.futPtr →
      rB.x21 = a.remoteAddrPtr → rB.x25 = a.ctPtr + 0xc8#64 →
      rB.x27 = a.pollSretPtr → rB.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 rB →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x15b0#64)
        (ctx ∗ regsOwn rB ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
         ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         LibsignalBinary.Proofs.Protocol.DefsLayout.SessionRecordRawOwn m.Block
           (a.futPtr + 0xe0#64) .full [] (some bobSd) ∗
         ptsToUninit (a.futPtr + 0x250#64) 8 ∗
         ptsToU64 (a.futPtr + 0x258#64) .full
           (1#64 ||| (kp.preKeyId.zeroExtend 64 <<< 32)) ∗
         AtomSep.ptsToU32 (a.futPtr + 0x260#64) .full pm.signedPreKeyId ∗
         ptsToUninit (a.futPtr + 0x264#64) 0x40 ∗
         ptsToUninit (a.futPtr + 0x2a4#64) 1 ∗
         ptsToUninit (a.futPtr + 0x2a5#64) 0x513 ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
         CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
         DirOwn m.Block a.identityStorePtr 1#64 0 .full chIdOwn ∗
         DirOwn m.Block a.kyberPreKeyStorePtr
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt ∗
         DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr ∗
         DirOwn m.Block a.preKeyStorePtr
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full chOpk ∗
         fdCredit 1 ∗ fsEntries dqFs entries ∗
         ptsToUninit spF 0xb8 ∗ ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
         ptsToUninit (spF + 0xc0#64) 0xba0 ∗
         LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.MdpSavedRegs
           (rb0.sp - 0x70#64) rb0 ∗ m.Heap paB saB ∗ Keep) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0850#64)
      (ctx ∗ regsOwn r4 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.SessionRecordRawOwn m.Block
         (a.futPtr + 0xe0#64) .full [] none ∗
       ptsToUninit (a.futPtr + 0x250#64) 0x54 ∗
       ptsToUninit (a.futPtr + 0x2a4#64) 1 ∗ ptsToUninit (a.futPtr + 0x2a5#64) 3 ∗
       BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey1.Bug33PpiEnv pl a ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.KeyPairAt (a.futPtr + 0x378#64) .full ourSpkKp ∗
       ptsToUninit (a.futPtr + 0x3b8#64) 0x20 ∗
       ptsToUninit (a.futPtr + 0x468#64) 0x69 ∗
       ptsToU8 (a.futPtr + 0x4d1#64) .full 0#8 ∗
       ptsToU8 (a.futPtr + 0x4d2#64) .full 0#8 ∗
       ptsToUninit (a.futPtr + 0x4d3#64) 5 ∗
       ptsToU64 (a.futPtr + 0x4d8#64) .full kpkFut ∗
       ptsToU64 (a.futPtr + 0x4e0#64) .full
         (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.getKyberPreKeyFutVtAtom.id) ∗
       ptsToUninit (a.futPtr + 0x4e8#64) 0x2d0 ∗
       LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.BoxedFuture16IdOwn m.Block
         kpkFut a.kyberPreKeyStorePtr kp.preKeyId 0#8 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
       CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
       DirOwn m.Block a.identityStorePtr 1#64 0 .full chIdOwn ∗
       DirOwn m.Block a.kyberPreKeyStorePtr
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt ∗
       DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr ∗
       DirOwn m.Block a.preKeyStorePtr
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full chOpk ∗
       fdCredit 1 ∗ fsEntries dqFs entries ∗
       ptsToUninit spF 0xb0 ∗
       ptsToU64 (spF + 0xb0#64) .full (a.futPtr + 0x378#64) ∗
       ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
       ptsToU64 (spF + 0xc0#64) .full (a.futPtr + 0x4d2#64) ∗
       ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
       ptsToUninit (spF + 0xd0#64) 8 ∗
       ptsToU64 (spF + 0xd8#64) .full (a.futPtr + 0x370#64) ∗
       ptsToUninit (spF + 0xe0#64) 0xb80 ∗
       LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.MdpSavedRegs
         (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa4 sa4 ∗ Keep) post :=
  Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (bug33_step5a_get_kpk m a hpl.runtime hpl.no_veneers hctxB hvt hrt hm hrts
      hlog hp hs ha hsp0 hf_le (by omega) (by omega) (by omega) hkp_eq hopk_id
      hv_kpk_ot hv_kpk_lr hb_kpk_ot hb_kpk_lr hkpk hkem hsp4 hx0 hx1 hx19 hx21
      hx24 hx26 hx27 hx29 hsimd4
      fun opkFut pa5 sa5 r5 hpa5 hsa5 hsp5 h0_5 h1_5 h19_5 h21_5 h24_5 h26_5 h27_5
        h28_5 h29_5 hsimd5 =>
    Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (bug33_step5b_get_opk m a hpl.runtime hpl.no_veneers hctxB hrt hm hp hs ha
        hsp0 hf_le (by omega) (by omega) (by omega) hv_opk hopk hopk_dec hsp5 h0_5
        h1_5 h19_5 h21_5 h24_5 h26_5 h27_5 h28_5 h29_5 hsimd5
        fun pa6 sa6 r6 hpa6 hsa6 hsp6 h19_6 h21_6 h24_6 h26_6 h27_6 h28_6 h29_6
          hsimd6 =>
      Reaches.mono_pre (by sep_frame; exact Entails.rfl)
        (bug33_step6a_idkp_and_bob m a hpl.runtime hpl.no_veneers hctxB hvt hrt hm
          hp hs ha hsp0 hf_le (by omega) (by omega) (by omega) hkp_eq hv_id hid
          hdec_ok hbob_pre hbob hsp6 h19_6 h21_6 h24_6 h26_6 h27_6 h28_6 h29_6 hsimd6
          hmlkem
          fun localRegFut paL saL rLr hpaL hsaL hspL h0_L h1_L h19_L h21_L h24_L
            h26_L h27_L h29_L hsimdL =>
        Reaches.mono_pre (by sep_frame; exact Entails.rfl)
          (bug33_step6b_local_reg_promote m a hpl.runtime hpl.no_veneers hctxB hrt hm
            hp hs ha hsp0 hf_le (by omega) (by omega) (by omega) hacb hkp_eq hv_reg hlr
            hspL h0_L h1_L h19_L h21_L h24_L h26_L h27_L h29_L hsimdL
            fun paB saB rB hpaB hsaB hspB h19_B h21_B h25_B h27_B h29_B hsimdB =>
          Reaches.mono_pre (by rw [hprom_nil]; sep_perm)
            (hk paB saB rB (by omega) (by omega) hspB h19_B h21_B h25_B h27_B h29_B
              hsimdB)))))

set_option maxHeartbeats 800000 in
private theorem bug33_mdp_stagea1 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 : MachineRegs} {rem pa0 sa0 : Nat}
    {dqCt dqR dqSpk dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {chIdPeers chSpk chSess : DirChanges}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {pm : PreKeySignalMessage} {kp : KyberPayload}
    {innerAddrs : Option (List (BitVec 8))}
    {peerOpt : Option IdentityKey}
    {spkRec : CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure}
    {ourSpkKp : KeyPair} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctxB : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hx0 : rb0.x0 = a.pollSretPtr) (hx1 : rb0.x1 = a.futPtr)
    (hx2 : rb0.x2 = a.cxPtr)
    (hrem : 304 + pops.callStack + m.mallocStackNeed + m.freeStackNeed +
      sops.pollStack ≤ rem)
    (hpa0 : (200000 + sops.sessPollPhys) + (200000 + sops.pollPhys) +
      (200000 + pops.callPhys) + (300000 + sops.spkPollPhys) ≤ pa0)
    (hsa0 : (64 + sops.sessPollSlots) + (64 + sops.pollSlots) +
      (64 + pops.callSlots) + (64 + sops.spkPollSlots) ≤ sa0)
    (hrn_len : rName.length ≤ 8180)
    (hv_sess : DirValidRead entries sessionsDirBytes chSess
      (addressTextBytes rName rDev))
    (hbs_deser : ∀ bs, dirGetOpt entries sessionsDirBytes chSess
      (addressTextBytes rName rDev) = some bs → bs ≠ [] →
      sops.sessDeserBounded bs)
    (hload_none : evalLoadSession sops.sessDec entries chSess rName rDev =
      some none)
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeer : evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (htrusted : peerTrustedBool peerOpt pm.identityKey = true)
    (hpm_bnd : pops.promoteMatchingBounded [] none)
    (hpm_false : pops.promoteMatch [] none pm.messageVersion.toNat
      pm.baseKey.serialize = some (false, [], none))
    (hver_ne3 : pm.messageVersion ≠ 3#8)
    (hv_spk : DirValidRead entries signedPreKeysDirBytes chSpk
      (decimalBytes pm.signedPreKeyId.toNat))
    (hb_spk : SpkFileBounded entries signedPreKeysDirBytes chSpk
      (decimalBytes pm.signedPreKeyId.toNat))
    (hspk : evalGetSignedPreKey entries chSpk pm.signedPreKeyId = some spkRec)
    (hspk_dec : curveKeyPairDecode spkRec.publicKey spkRec.privateKey =
      .ok ourSpkKp)
    (hkp_eq : pm.kyberPayload = some kp)
    (hk : 3280 ≤ rb0.sp.toNat → ∀ (kpkFut : BitVec 64) pa4 sa4 (r4 : MachineRegs),
      pa0 - (200000 + sops.sessPollPhys) - (200000 + sops.pollPhys) -
        (200000 + pops.callPhys) - (300000 + sops.spkPollPhys) ≤ pa4 →
      sa0 - (64 + sops.sessPollSlots) - (64 + sops.pollSlots) -
        (64 + pops.callSlots) - (64 + sops.spkPollSlots) ≤ sa4 →
      r4.sp = rb0.sp - 0xcd0#64 → r4.x0 = kpkFut →
      r4.x1 = pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.getKyberPreKeyFutVtAtom.id →
      r4.x19 = a.futPtr → r4.x21 = a.futPtr + 0x370#64 →
      r4.x24 = a.cxPtr → r4.x26 = a.futPtr + 0x378#64 →
      r4.x27 = a.pollSretPtr → r4.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 r4 →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0850#64)
        (ctx ∗ regsOwn r4 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
         ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         LibsignalBinary.Proofs.Protocol.DefsLayout.SessionRecordRawOwn m.Block
           (a.futPtr + 0xe0#64) .full [] none ∗
         ptsToUninit (a.futPtr + 0x250#64) 0x54 ∗
         ptsToUninit (a.futPtr + 0x2a4#64) 1 ∗ ptsToUninit (a.futPtr + 0x2a5#64) 3 ∗
         BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey1.Bug33PpiEnv pl a ∗
         LibsignalBinary.Proofs.Protocol.DefsLayout.KeyPairAt (a.futPtr + 0x378#64) .full ourSpkKp ∗
         ptsToUninit (a.futPtr + 0x3b8#64) 0x20 ∗
         ptsToUninit (a.futPtr + 0x468#64) 0x69 ∗
         ptsToU8 (a.futPtr + 0x4d1#64) .full 0#8 ∗
         ptsToU8 (a.futPtr + 0x4d2#64) .full 0#8 ∗
         ptsToUninit (a.futPtr + 0x4d3#64) 5 ∗
         ptsToU64 (a.futPtr + 0x4d8#64) .full kpkFut ∗
         ptsToU64 (a.futPtr + 0x4e0#64) .full
           (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.getKyberPreKeyFutVtAtom.id) ∗
         ptsToUninit (a.futPtr + 0x4e8#64) 0x2d0 ∗
         LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.BoxedFuture16IdOwn m.Block
           kpkFut a.kyberPreKeyStorePtr kp.preKeyId 0#8 ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
         DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
         DirOwn m.Block (a.identityStorePtr + 40#64)
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
         DirOwn m.Block a.signedPreKeyStorePtr
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
         fdCredit 1 ∗ fsEntries dqFs entries ∗
         ptsToUninit spF 0xb0 ∗
         ptsToU64 (spF + 0xb0#64) .full (a.futPtr + 0x378#64) ∗
         ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
         ptsToU64 (spF + 0xc0#64) .full (a.futPtr + 0x4d2#64) ∗
         ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
         ptsToUninit (spF + 0xd0#64) 8 ∗
         ptsToU64 (spF + 0xd8#64) .full (a.futPtr + 0x370#64) ∗
         ptsToUninit (spF + 0xe0#64) 0xb80 ∗
         LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.MdpSavedRegs
           (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa4 sa4 ∗ Keep) post) :
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (rem + 3280) ∗
       ptsToUninit a.pollSretPtr 48 ∗ MdpArgsBlock pl a.futPtr a ∗
       ptsToUninit (a.futPtr + 0x70#64) 0x234 ∗
       ptsToU8 (a.futPtr + 0x2a4#64) .full 0#8 ∗
       ptsToUninit (a.futPtr + 0x2a5#64) 0x513 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
       DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
       DirOwn m.Block (a.identityStorePtr + 40#64)
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
       DirOwn m.Block a.signedPreKeyStorePtr
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
       fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa0 sa0 ∗ Keep) post :=
  Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (bug33_step1_load_none m a hpl.runtime hpl.no_veneers hctxB hvt hrt hm hs ha
      hsp0 hx0 hx1 hx2 (by omega) hrn_len hv_sess hbs_deser hload_none
      (by omega) (by omega) fun hf_le pa1 sa1 r1 hpa1 hsa1 hsp1 h19_1 h21_1 h24_1
        _ h27_1 _ h29_1 hsimd1 =>
    reaches_apply_sub (pksm_focus_idKey m.Block a.ctPtr dqCt pm innerAddrs)
      (by sep_frame; exact Entails.rfl)
      (Reaches.mono_pre (by sep_frame; exact Entails.rfl)
        (bug33_step2_is_trusted m a hpl.runtime hpl.no_veneers hctxB hvt hrt hm hs ha
          hsp0 hf_le (by omega) hrn_len hv_peers hpeer htrusted (by omega) (by omega)
          hsp1 h19_1 h21_1 h24_1 h27_1 h29_1 hsimd1
          fun pa2 sa2 wD0 r2 hpa2 hsa2 hsp2 h8_2 h9_2 h10_2 h11_2 h12_2 h13_2 h14_2
            h15_2 h16_2 h19_2 h20_2 h22_2 h23_2 h24_2 h26_2 h29_2 hsimd2 =>
        reaches_apply_sub (sepImp_mp
            (LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey)
            (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs))
          (by sep_frame; exact Entails.rfl)
          (Reaches.mono_pre (by sep_frame; exact Entails.rfl)
            (bug33_step3_promote_false m a hpl.runtime hpl.no_veneers hctxB hrt hm hp ha
              hsp0 hf_le (by omega) (by omega) (by omega) hpm_bnd hpm_false hver_ne3
              hsp2 h8_2 h9_2 h10_2 h11_2 h12_2 h13_2 h14_2 h15_2 h16_2 h19_2 h20_2 h22_2
              h23_2 h24_2 h26_2 h29_2 hsimd2
              fun pa3 sa3 r3 hpa3 hsa3 hsp3 h8_3 h19_3 h20_3 h22_3 h24_3 h26_3 h29_3
                hsimd3 =>
            Reaches.mono_pre (by sep_frame; exact Entails.rfl)
              (bug33_step4_get_spk m a hpl.runtime hpl.no_veneers hctxB hvt hrt hm hp hs ha
                hsp0 hf_le (by omega) (by omega) (by omega) hv_spk hb_spk hspk hspk_dec
                hkp_eq hsp3 h8_3 h19_3 h20_3 h22_3 h24_3 h26_3 h29_3 hsimd3
                fun kpkFut pa4 sa4 r4 hpa4 hsa4 hsp4 h0_4 h1_4 h19_4 h21_4 h24_4 h26_4 h27_4
                  h29_4 hsimd4 =>
              Reaches.mono_pre (by sep_perm)
                (hk hf_le kpkFut pa4 sa4 r4 (by omega) (by omega) hsp4 h0_4 h1_4 h19_4
                  h21_4 h24_4 h26_4 h27_4 h29_4 hsimd4)))))))

set_option maxHeartbeats 800000 in
theorem bug33_mdp_closure_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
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
    (hpl : CliHrmPlacement pl)
    (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ Bug33DecryptLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrts : RuntimeSatisfiesModule pl)
    (hchain : ∀ srcBlock sretPtr srcPtr dq ch pa sa,
      AbiCallOk onExit (pl.atomAddr handshakeChainCloneAtom.id) ctx
        (bug33ChainCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq ch pa sa
          m.mallocStackNeed))
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id) ctx
      (bug33MdpClosureSpec m F K pops sops pollSretPtr futPtr cxPtr ctPtr
        remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr csprngPtr wakerVt
        nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev
        lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
        physAvail slotsAvail) := by
  have hctxB : ctx ⊢ Bug33DecryptPrekeyCtx pl :=
    Entails.trans hctx (by unfold Bug33DecryptLoadedCtx; sep_cancel)
  have h420 : ctx ⊢ CodeAtomLoaded bug33MdpWin_0420
      (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
        bug33MdpWin_0420.id 0x420) :=
    Entails.trans hctx (by unfold Bug33DecryptLoadedCtx; sep_cancel)
  have htd : ctx ⊢ TryDecryptLoadedCtx pl :=
    Entails.trans hctx (by unfold Bug33DecryptLoadedCtx; sep_cancel)
  have hvt : ctx ⊢ StoresTraitVtablesLoaded pl :=
    Entails.trans hctx (by unfold Bug33DecryptLoadedCtx; sep_cancel)
  have hlog : ctx ⊢ MaxLogOffCtx pl :=
    Entails.trans hctx (by unfold Bug33DecryptLoadedCtx; sep_cancel)
  have htry := try_decrypt_with_state_of_narrow_ctx m F K pops abortPre hpl
    hndef_mc htd hrt hm hp hs.protocol_addr_fmt_ok hs.spqr_recv_panic
    (hevict := hevict) (hcommit := hcommit) (hmlkem := hmlkem)
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [bug33MdpClosureSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2,
      hpsr_ne, hpsr_al, hpsr_48, hfut_ne, hfut_al, hfut_bnd,
      hcx_ne, hcx_al, hcx_24, hct_ne, hct_al, hct_248,
      hrem_ne, hrem_al, hloc_ne, hloc_al, hsess_ne, hsess_al,
      hid_ne, hid_al, hid_80, hopk_ne, hopk_al, hspk_ne, hspk_al,
      hkpk_ne, hkpk_al, hkpk_80, hcsprng_ne, hinner_addrs,
      hdom, hpa_in, hsa_in⟩ => ?_
  rcases hdom with ⟨hrn_len, hct_le_ser, hch_peers, hch_ot, hch_lr, hch_sess,
    hv_sess, hbs_deser, hload_none, hv_peers, ⟨peerOpt, hpeer, htrusted⟩,
    hpm_bnd, hpm_false, hver_ne3,
    kp, opkId, spkRec, ourSpkKp, kpkRec, kpkPub, kpkSec, opkRec, ourOpkKp,
    ourIk, ourIdSk, bobSd0, localRegId, pt, sd'', chOt', chLr', serBs,
    hkp_eq, hopk_id, hv_spk, hb_spk, hspk, hspk_dec,
    hv_kpk_ot, hv_kpk_lr, hb_kpk_ot, hb_kpk_lr, hkpk, hkem,
    hv_opk, hopk, hopk_dec, hv_id, hid, hdec_ok, hbob_pre, hbob,
    hacb, hprom_nil, hv_reg, hlr, hfresh, htry_bnd, htry_pred, hset_allow, htry_ok, hv_lr_bk, hmk_ok,
    hser_bnd, hser_ok⟩
  let a : MdpFrontArgs :=
    { pollSretPtr := pollSretPtr, futPtr := futPtr, cxPtr := cxPtr
      ctPtr := ctPtr, remoteAddrPtr := remotePtr, localAddrPtr := localPtr
      sessionStorePtr := sessPtr, identityStorePtr := idPtr
      preKeyStorePtr := opkPtr, signedPreKeyStorePtr := spkPtr
      kyberPreKeyStorePtr := kpkPtr, csprngPtr := csprngPtr
      wakerVt := wakerVt }
  have ha : MdpFrontArgsValid a :=
    ⟨hpsr_ne, hpsr_al, hpsr_48, hfut_ne, hfut_al, hfut_bnd,
     hcx_ne, hcx_al, hcx_24, hct_ne, hct_al, hct_248,
     hrem_ne, hrem_al, hloc_ne, hloc_al, hsess_ne, hsess_al,
     hid_ne, hid_al, hid_80, hopk_ne, hopk_al, hspk_ne, hspk_al,
     hkpk_ne, hkpk_al, hkpk_80, hcsprng_ne⟩
  have hmc32p := mallocPhysCost_le_linear 32
  have hmc32s := mallocSlotsCost_le_const 32
  have htdp := tryDecryptPhysCost_le_linear pops pm.message.ciphertext.length
  have htds := tryDecryptSlotsCost_le_const pops pm.message.ciphertext.length
  have hpa_le :
      (200000 + sops.sessPollPhys) + (200000 + sops.pollPhys) +
      (200000 + pops.callPhys) + (300000 + sops.spkPollPhys) +
      (4500000 + sops.kpkPollPhys) + (200000 + sops.keyPollPhys) +
      (400000 + pops.callPhys + sops.keyPollPhys) +
      (pops.callPhys + sops.pollPhys) + 10000000 +
      (tryDecryptPhysCost pops pm.message.ciphertext.length +
        pops.callPhys + mallocPhysCost 32) +
      (2 * mallocPhysCost 32 + sops.pollPhys + sops.keyPollPhys +
        sops.sessPollPhys) ≤
      handshakeDecPrekeyPhys pops sops pm.serialized.length := by
    unfold handshakeDecPrekeyPhys; omega
  have hsa_le :
      (64 + sops.sessPollSlots) + (64 + sops.pollSlots) +
      (64 + pops.callSlots) + (64 + sops.spkPollSlots) +
      (256 + sops.kpkPollSlots) + (64 + sops.keyPollSlots) +
      (128 + pops.callSlots + sops.keyPollSlots) +
      (pops.callSlots + sops.pollSlots) + 640 +
      (tryDecryptSlotsCost pops pm.message.ciphertext.length +
        pops.callSlots + mallocSlotsCost 32) +
      (2 * mallocSlotsCost 32 + sops.pollSlots + sops.keyPollSlots +
        sops.sessPollSlots) ≤
      handshakeDecPrekeySlots pops sops pm.serialized.length := by
    unfold handshakeDecPrekeySlots; omega
  have heval_ok :
      bug33DecPrekeyEval F K pops sops entries pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape =
      .ok (pt, chIdOwn,
        dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize,
        chOt', chLr', chOpk,
        dirUpsert chSess (addressTextBytes rName rDev) serBs) := by
    have hv3_f : (pm.messageVersion == 3#8) = false := beq_false_of_ne hver_ne3
    have hver_eq := hfresh.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hne_f :
        ((if bobSd0.sessionVersion == 0#32 then 2#32 else bobSd0.sessionVersion) !=
          pm.message.messageVersion.zeroExtend 32) = false := by
      simpa using hver_eq
    unfold bug33DecPrekeyEval handshakeProcessPrekeyEval
    cases peerOpt with
    | none =>
      simp only [hload_none, hpeer, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, hpm_false, hv3_f, hspk, hspk_dec, hkp_eq, hkpk, hkem,
        hopk_id, hopk, hopk_dec, Except.toOption, Option.map_some, hid, hbob,
        hlr, hprom_nil, hne_f, htry_ok, hmk_ok, hser_ok]
    | some k =>
      have hk_eq : (k == pm.identityKey) = true := htrusted
      simp only [hload_none, hpeer, hk_eq, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, hpm_false, hv3_f, hspk, hspk_dec, hkp_eq, hkpk, hkem,
        hopk_id, hopk, hopk_dec, Except.toOption, Option.map_some, hid, hbob,
        hlr, hprom_nil, hne_f, htry_ok, hmk_ok, hser_ok]
  rw [heval_ok]
  let rem := messageDecryptPrekeyClosureStack m pops sops - 3280
  have hst_eq : messageDecryptPrekeyClosureStack m pops sops = rem + 3280 := by
    dsimp only [rem, messageDecryptPrekeyClosureStack]; omega
  have hrem_ge :
      1184 + tryDecryptStackNeed m pops + pops.callStack + sops.pollStack +
      m.mallocStackNeed + m.freeStackNeed ≤ rem := by
    dsimp only [rem, messageDecryptPrekeyClosureStack]; omega
  rw [hst_eq]
  have hargs_eq :
      MdpArgsBlock pl futPtr
        { pollSretPtr := 0#64, futPtr := futPtr, cxPtr := 0#64, ctPtr := ctPtr
          remoteAddrPtr := remotePtr, localAddrPtr := localPtr
          sessionStorePtr := sessPtr, identityStorePtr := idPtr
          preKeyStorePtr := opkPtr, signedPreKeyStorePtr := spkPtr
          kyberPreKeyStorePtr := kpkPtr, csprngPtr := csprngPtr, wakerVt := 0#64 } =
      MdpArgsBlock pl a.futPtr a := rfl
  suffices hrun : ∀ (Out : SepProp),
      (∀ paE saE np' tp',
        physAvail - handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ paE →
        slotsAvail - handshakeDecPrekeySlots pops sops pm.serialized.length ≤ saE →
        (PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) ∗
         ptsToUninit a.futPtr 0x2a4 ∗ ptsToU8 (a.futPtr + 0x2a4#64) .full 1#8 ∗
         ptsToUninit (a.futPtr + 0x2a5#64) 0x513 ∗
         MdpWakerCtxOwn cxPtr wakerVt ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
         CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
         DirOwn m.Block a.identityStorePtr 1#64 0 .full chIdOwn ∗
         DirOwn m.Block (a.identityStorePtr + 40#64)
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
           (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) ∗
         DirOwn m.Block a.signedPreKeyStorePtr
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
         DirOwn m.Block a.kyberPreKeyStorePtr
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chOt' ∗
         DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chLr' ∗
         DirOwn m.Block a.preKeyStorePtr
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full chOpk ∗
         DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
           (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
         CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
         fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap paE saE) ⊢ Out) →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id)
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (rem + 3280) ∗
         ptsToUninit pollSretPtr 48 ∗
         Bug33MdpFutureInitOwn pl futPtr ctPtr remotePtr localPtr sessPtr idPtr
           opkPtr spkPtr kpkPtr csprngPtr ∗
         MdpWakerCtxOwn cxPtr wakerVt ∗
         MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
           nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev
           lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
           physAvail slotsAvail)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb0.sp (rem + 3280) ∗ Out) by
    refine hrun _ fun paE saE np' tp' hpaE hsaE => ?_
    refine Entails.trans ?_ (sepExists_intro _ paE)
    refine Entails.trans ?_ (sepExists_intro _ saE)
    refine Entails.trans ?_ (sepExists_intro _ np')
    refine Entails.trans ?_ (sepExists_intro _ tp')
    rw [pure_eq_emp ⟨hpaE, hsaE⟩, emp_sepConj]
    dsimp only [Bug33MdpClosureReadyPost, MdpEnvOwn, a]
    sep_perm
  intro Out hOut
  refine Reaches.mono_pre
    (by dsimp only [Bug33MdpFutureInitOwn, MdpEnvOwn]; rw [hargs_eq]; sep_frame; exact Entails.rfl)
    (bug33_mdp_stagea1 m a hpl hctxB hvt hrt hm hp hs ha hsp0 hx0 hx1 hx2
      (by omega) (by omega) (by omega) hrn_len hv_sess hbs_deser hload_none
      hv_peers hpeer htrusted hpm_bnd hpm_false hver_ne3 hv_spk hb_spk hspk
      hspk_dec hkp_eq
      fun hf_le kpkFut pa4 sa4 r4 hpa4 hsa4 hsp4 h0_4 h1_4 h19_4 h21_4 h24_4
        h26_4 h27_4 h29_4 hsimd4 =>
    Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (bug33_mdp_stagea2 m a hpl hctxB hvt hrt hm hrts hlog hp hs ha hsp0
        hf_le (by omega) (by omega) (by omega) hkp_eq hopk_id hv_kpk_ot
        hv_kpk_lr hb_kpk_ot hb_kpk_lr hkpk hkem hv_opk hopk hopk_dec hv_id
        hid hdec_ok hbob_pre hbob hacb hprom_nil hv_reg hlr hsp4 h0_4 h1_4 h19_4
        h21_4 h24_4 h26_4 h27_4 h29_4 hsimd4 hmlkem
        fun paB saB rB hpaB hsaB hspB h19_B h21_B h25_B h27_B h29_B hsimdB =>
      Reaches.mono_pre (by sep_frame; exact Entails.rfl)
        (bug33_mdp_stageb_all m a hpl hctxB h420 hvt hrt hm hrts hlog hchain
          hp hs htry
          ha hid_80 hkpk_80 hsp0 hf_le (by omega) hrn_len hch_peers hch_ot
          hch_lr hch_sess hv_peers ⟨peerOpt, hpeer⟩ hv_kpk_ot hv_lr_bk hmk_ok
          hser_bnd hser_ok hinner_addrs hfresh htry_bnd htry_pred hset_allow htry_ok
          (by omega) (by omega) hspB h19_B h21_B h25_B h27_B h29_B hsimdB
          fun paE saE np' tp' hpaE hsaE =>
            Entails.trans (by sep_perm) (hOut paE saE np' tp' (by omega) (by omega)))))

/-! ## 4. Outer 45-Instruction Wrapper (`bug33_decrypt_prekey_ok`) -/

private theorem bug33_ptsTo_u64_tail40_eq_u128x3 (p w0 : BitVec 64)
    {bs40 : List (BitVec 8)} (hl40 : bs40.length = 40) :
    (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full bs40) =
      (ptsToU128 p .full (word128OfBytesLE (leBytes64 w0 ++ bs40) 0) ∗
       ptsToU128 (p + 16#64) .full
         (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 16) 0) ∗
       ptsToU128 (p + 32#64) .full
         (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 32) 0)) := by
  have hl48 : (leBytes64 w0 ++ bs40).length = 48 := by simp [hl40]
  have happ :=
    (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0) (bs2 := bs40)
      (by simp [hl40])).symm
  dsimp only [ptsToU64]
  rw [show (leBytes64 w0).length = 8 from rfl,
      show p + BitVec.ofNat 64 8 = p + 8#64 from rfl] at happ
  rw [happ, split_ptsTo_word128 p (n := 32) hl48,
      split_ptsTo_word128 (p + 16#64) (n := 16) (by simp [hl48]),
      split_ptsTo_word128 ((p + 16#64) + 16#64) (n := 0) (by simp [hl48]),
      show List.drop 16 (List.drop 16 (List.drop 16 (leBytes64 w0 ++ bs40))) = []
        by simp [hl48],
      AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

@[local simp] private theorem bug33_readSlice_zero_pair64 (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 =
      leBytes64 a ++ leBytes64 b := rfl

@[local simp] private theorem bug33_word64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp

@[local simp] private theorem bug33_word64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp

@[local simp] private theorem bug33_word128_pair_16 (x y : BitVec 128) :
    word128OfBytesLE (leBytes128 x ++ leBytes128 y) 16 = y := by
  have h : leBytes128 (word128OfBytesLE (leBytes128 x ++ leBytes128 y) 16) =
      leBytes128 y := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp),
        List.drop_append, List.drop_eq_nil_of_le (by simp), List.nil_append,
        show 16 - (leBytes128 x).length = 0 by simp, List.drop_zero,
        List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128] using
    congrArg (fun bs => word128OfBytesLE bs 0) h

private theorem reaches_pksm_bound_248 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {ctPtr : BitVec 64} {dq : Dfrac}
    {pm : PreKeySignalMessage} {ia : Option (List (BitVec 8))} {P R : SepProp}
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ PreKeySignalMessageOwn block ctPtr dq pm ia ∗ R)
    (hk : ctPtr.toNat + 248 ≤ 2 ^ 64 →
      Reaches onExit pc (PreKeySignalMessageOwn block ctPtr dq pm ia ∗ R) post) :
    Reaches onExit pc P post := by
  have hextract : PreKeySignalMessageOwn block ctPtr dq pm ia ⊢
      ⌜ctPtr.toNat + 248 ≤ 2 ^ 64⌝ ∗ PreKeySignalMessageOwn block ctPtr dq pm ia := by
    unfold PreKeySignalMessageOwn
    refine AtomSep.sepExists_elim fun pad7 => AtomSep.pure_sepConj_elim_left fun hp => ?_
    refine AtomSep.pure_sepConj_intro_left hp.1 (Entails.trans ?_ (sepExists_intro _ pad7))
    exact AtomSep.pure_sepConj_intro_left hp Entails.rfl
  refine Reaches.mono_pre (Entails.trans hperm (sepConj_mono_left R hextract)) ?_
  rw [sepConj_assoc]; exact Reaches.pure_left hk

private theorem bug33_relocHead_pollReadyVecResult
    (block : BitVec 64 → Nat → SepProp) (pt : List (BitVec 8))
    (src dst : BitVec 64) (hdst : dst.toNat + 48 ≤ 2 ^ 64) :
    PollReadyVecResultOwn block src (some pt) ⊢
      ∃ₛ (w0 : BitVec 64) (bs40 : List (BitVec 8)),
        ⌜w0 ≠ (0#64 - 3#64) ∧ bs40.length = 40⌝ ∗
        ptsToU64 src .full w0 ∗ ptsTo (src + 8#64) .full bs40 ∗
        ((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bs40) -∗
          PollReadyVecResultOwn block dst (some pt)) := by
  unfold PollReadyVecResultOwn
  refine AtomSep.sepExists_elim fun tail16 => AtomSep.pure_sepConj_elim_left fun ⟨_, ht16⟩ => ?_
  have hdst40 : (dst + 8#64).toNat + (24 + 16) ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hrel40 := reloc_pair (reloc_vecU8 block .full pt)
    (reloc_ptsTo_len .full tail16 16 ht16) (src + 8#64) (dst + 8#64) hdst40
  dsimp only at hrel40 ⊢
  rw [show BitVec.ofNat 64 24 = 24#64 from rfl,
    show (src + 8#64) + 24#64 = src + 32#64 by bv_omega,
    show (dst + 8#64) + 24#64 = dst + 32#64 by bv_omega] at hrel40
  refine Entails.trans (AtomSep.sepConj_mono_right _ hrel40) ?_
  rw [AtomSep.sepExists_sepConj_right]
  refine Entails.trans ?_ (sepExists_intro _
    LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word)
  refine AtomSep.sepExists_mono fun bs40 => ?_
  let W := ptsTo (dst + 8#64) .full bs40 -∗
    (LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own block (dst + 8#64) .full pt ∗
     ptsTo (dst + 32#64) .full tail16)
  have hp : (ptsToU64 src .full LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word ∗
      (⌜bs40.length = 24 + 16⌝ ∗ ptsTo (src + 8#64) .full bs40 ∗ W)) =
      (⌜bs40.length = 40⌝ ∗
       ptsToU64 src .full LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word ∗
       ptsTo (src + 8#64) .full bs40 ∗ W) := by
    simp only [Nat.reduceAdd]; sep_perm
  rw [hp]
  refine AtomSep.pure_sepConj_elim_left fun hl40 =>
    AtomSep.pure_sepConj_intro_left ⟨by decide, hl40⟩ ?_
  refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepImp_intro ?_))
  have hp2 : (W ∗ (ptsToU64 dst .full LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word ∗
      ptsTo (dst + 8#64) .full bs40)) =
      (ptsToU64 dst .full LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word ∗
       (W ∗ ptsTo (dst + 8#64) .full bs40)) := by sep_perm
  rw [hp2]; refine Entails.trans (AtomSep.sepConj_mono_right _ (sepImp_mp _ _)) ?_
  refine Entails.trans ?_ (sepExists_intro _ tail16)
  rw [pure_eq_emp ⟨hdst, ht16⟩, emp_sepConj]; sep_perm

private theorem bug33_reaches_free_outerFrame {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (rem : Nat) (wakerVt : BitVec 64)
    (q0 q1 q2 : BitVec 128) (hf_le : 2112 ≤ rb0.sp.toNat)
    (hperm : P ⊢
      (StackBelow (rb0.sp - 2112#64) rem ∗
       ptsToUninit (rb0.sp - 2112#64) 0x2a4 ∗
       ptsTo ((rb0.sp - 2112#64) + 0x2a4#64) .full [1#8] ∗
       ptsToUninit ((rb0.sp - 2112#64) + 0x2a5#64) 0x513 ∗
       ptsToU64 ((rb0.sp - 2112#64) + 0x7b8#64) .full wakerVt ∗
       ptsToU64 ((rb0.sp - 2112#64) + 0x7c0#64) .full wakerVt ∗
       ptsToU64 ((rb0.sp - 2112#64) + 0x7c8#64) .full 0#64 ∗
       ptsToUninit ((rb0.sp - 2112#64) + 0x7d0#64) 8 ∗
       ptsTo ((rb0.sp - 2112#64) + 0x7d8#64) .full (leBytes128 q0) ∗
       ptsTo ((rb0.sp - 2112#64) + 0x7e8#64) .full (leBytes128 q1) ∗
       ptsTo ((rb0.sp - 2112#64) + 0x7f8#64) .full (leBytes128 q2) ∗
       ptsToUninit ((rb0.sp - 2112#64) + 0x808#64) 8 ∗
       ptsTo ((rb0.sp - 2112#64) + 0x810#64) .full
         (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
       ptsTo ((rb0.sp - 2112#64) + 0x820#64) .full
         (leBytes64 rb0.x28 ++ leBytes64 rb0.x21) ∗
       ptsTo ((rb0.sp - 2112#64) + 0x830#64) .full
         (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ∗ R)
    (hk : Reaches onExit pc (StackBelow rb0.sp (rem + 2112) ∗ R) post) :
    Reaches onExit pc P post := by
  let spF := rb0.sp - 2112#64
  refine Reaches.mono_pre hperm ?_; simp only [sepConj_assoc]
  refine reaches_forget_ptsTo (bs := [1#8]) (spF + 0x2a4#64) 1
    (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_u64 (spF + 0x7b8#64) wakerVt
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x7c0#64) wakerVt
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x7c8#64) 0#64
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (bs := leBytes128 q0) (spF + 0x7d8#64) 16
    (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (bs := leBytes128 q1) (spF + 0x7e8#64) 16
    (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (bs := leBytes128 q2) (spF + 0x7f8#64) 16
    (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (bs := leBytes64 rb0.x29 ++ leBytes64 rb0.x30)
    (spF + 0x810#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (bs := leBytes64 rb0.x28 ++ leBytes64 rb0.x21)
    (spF + 0x820#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (bs := leBytes64 rb0.x20 ++ leBytes64 rb0.x19)
    (spF + 0x830#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit spF 0x2a4 1 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x2a5 0x513 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x7b8 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x7c0 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x7c8 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x7d0 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x7d8 16 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x7e8 16 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x7f8 16 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x808 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x810 16 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x820 16 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x830 16 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  have hfree :=
    stackBelow_free_uninit (sp := rb0.sp) (rem := rem) (frame := 2112) hf_le
  exact Reaches.mono_pre
    (Entails.trans (by sep_perm : _ ⊢ (StackBelow spF rem ∗ ptsToUninit spF 2112) ∗ R)
      (sepConj_mono_left R (Entails.of_eq hfree))) hk

private theorem bug33_fold_outerFuture_stk (pl : LinkPlacement)
    (rb0 : MachineRegs)
    (spF ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      wakerVt : BitVec 64) :
    (ptsTo spF .full (leBytes64 ctPtr ++ leBytes64 remotePtr) ∗
     ptsTo (spF + 16#64) .full (leBytes64 localPtr ++ leBytes64 sessPtr) ∗
     ptsTo (spF + 32#64) .full
       (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++ leBytes64 idPtr) ∗
     ptsTo (spF + 48#64) .full
       (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 opkPtr) ∗
     ptsTo (spF + 64#64) .full
       (leBytes128 (spkPtr ++ pl.atomAddr preKeyStoreVtAtom.id) ++
        leBytes128 (word128OfBytesLE
          (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++
           (leBytes64 spkPtr ++
            (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++
             leBytes64 kpkPtr))) 16)) ∗
     ptsTo (spF + 96#64) .full
       (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++
        leBytes64 (spF + 0x80f#64)) ∗
     ptsToUninit (spF + 0x70#64) 0x234 ∗
     ptsTo (spF + 0x2a4#64) .full [BitVec.truncate 8 0#64] ∗
     ptsToUninit (spF + 0x2a5#64) 0x513 ∗
     ptsTo (spF + 0x7b8#64) .full (leBytes64 wakerVt ++ leBytes64 wakerVt) ∗
     ptsTo (spF + 0x7c8#64) .full (leBytes64 0#64) ∗
     ptsTo (spF + 0x810#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
     ptsTo (spF + 0x820#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x21) ∗
     ptsTo (spF + 0x830#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
    (Bug33MdpFutureInitOwn pl spF ctPtr remotePtr localPtr sessPtr idPtr opkPtr
       spkPtr kpkPtr (spF + 0x80f#64) ∗
     MdpWakerCtxOwn (spF + 0x7b8#64) wakerVt ∗
     DecryptOuterSavedRegs (spF + 0x810#64) rb0) := by
  have hq0 (a b : BitVec 64) :
      leBytes128 (b ++ a) = leBytes64 a ++ leBytes64 b := by
    rw [← (by simp : word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = b ++ a),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
        List.take_of_length_le (by simp)]
  have hq1 (a b c d : BitVec 64) :
      leBytes128 (word128OfBytesLE
        (leBytes64 a ++ (leBytes64 b ++ (leBytes64 c ++ leBytes64 d))) 16) =
        leBytes64 c ++ leBytes64 d := by
    rw [← List.append_assoc, ← hq0 a b, ← hq0 c d, bug33_word128_pair_16, hq0]
  rw [← ptsToU128_pair_eq]
  dsimp only [Bug33MdpFutureInitOwn, MdpArgsBlock, MdpWakerCtxOwn,
    DecryptOuterSavedRegs, ptsToU128, ptsToU8]
  rw [hq0, hq1, show BitVec.truncate 8 0#64 = 0#8 from rfl]
  simp only [← ptsToU64_pair_eq, BitVec.add_assoc, BitVec.reduceAdd]
  dsimp only [ptsToU64]; sep_perm

private theorem bug33_outer_epilogue_154 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    {rb0 rb : MachineRegs} {rem : Nat} {sretPtr wakerVt : BitVec 64}
    {optPt : Option (List (BitVec 8))} {w0 : BitVec 64} {bs40 : List (BitVec 8)}
    {Frame Out : SepProp}
    (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 2112 ≤ rb0.sp.toNat)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hl40 : bs40.length = 40)
    (hsp : rb.sp = rb0.sp - 2112#64) (hx19 : rb.x19 = sretPtr)
    (hx29 : rb.x29 = (rb0.sp - 2112#64) + 0x810#64)
    (hcs_mid : rb.x22 = rb0.x22 ∧ rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧
      rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27)
    (hsimd : SimdCsEq rb0 rb)
    (hwand : PollReadyVecResultOwn m.Block sretPtr optPt ∗ Frame ⊢ Out) :
    Reaches onExit (pl.atomAddr handshakeDecryptPrekeyAtom.id + 0x154#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 2112#64) rem ∗
       ptsToUninit sretPtr 48 ∗
       ptsToU64 ((rb0.sp - 2112#64) + 0x7d8#64) .full w0 ∗
       ptsTo ((rb0.sp - 2112#64) + 0x7e0#64) .full bs40 ∗
       ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗
         PollReadyVecResultOwn m.Block sretPtr optPt) ∗
       ptsToUninit (rb0.sp - 2112#64) 0x2a4 ∗
       ptsToU8 ((rb0.sp - 2112#64) + 0x2a4#64) .full 1#8 ∗
       ptsToUninit ((rb0.sp - 2112#64) + 0x2a5#64) 0x513 ∗
       MdpWakerCtxOwn ((rb0.sp - 2112#64) + 0x7b8#64) wakerVt ∗
       ptsToUninit ((rb0.sp - 2112#64) + 0x7d0#64) 8 ∗
       ptsToUninit ((rb0.sp - 2112#64) + 0x808#64) 8 ∗
       DecryptOuterSavedRegs ((rb0.sp - 2112#64) + 0x810#64) rb0 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (rem + 2112) ∗ Out) := by
  have _ := hsret_al; have _ := hsret_48
  have hspF_al : (rb0.sp - 2112#64).toNat % 16 = 0 := by bv_omega
  refine reaches_with_bug33Outer bug33OuterWin_140 0x140 0x14 hven hctx
    (by decide) rfl (by sep_frame; exact Entails.rfl) fun [_] hcode _ => ?_
  have _ := hcode
  have hr : rb =
      { rb with
        sp := rb0.sp - 2112#64, x19 := sretPtr
        x29 := (rb0.sp - 2112#64) + 0x810#64 } := by
    cases rb; dsimp only at hsp hx19 hx29 ⊢; rw [hsp, hx19, hx29]
  rw [hr]
  have hpack_src :
      (ptsToU64 ((rb0.sp - 2112#64) + 0x7d8#64) .full w0 ∗
       ptsTo ((rb0.sp - 2112#64) + 0x7e0#64) .full bs40) =
      (ptsToU128 ((rb0.sp - 2112#64) + 0x7d8#64) .full
         (word128OfBytesLE (leBytes64 w0 ++ bs40) 0) ∗
       ptsToU128 ((rb0.sp - 2112#64) + 0x7e8#64) .full
         (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 16) 0) ∗
       ptsToU128 ((rb0.sp - 2112#64) + 0x7f8#64) .full
         (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 32) 0)) := by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using
      bug33_ptsTo_u64_tail40_eq_u128x3 ((rb0.sp - 2112#64) + 0x7d8#64) w0 hl40
  sep_rw [Entails.of_eq hpack_src]
  sep_rw [Entails.of_eq (ptsToUninit_add (addr := sretPtr) (m := 32) (n := 16)
    (by decide))]
  dsimp only [MdpWakerCtxOwn, DecryptOuterSavedRegs]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x28
  repeat rw [← ptsToU128_pair_eq]
  sym_steps to 0x10
  refine bug33_reaches_free_outerFrame rb0 rem wakerVt
    (word128OfBytesLE (leBytes64 w0 ++ bs40) 0)
    (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 16) 0)
    (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 32) 0) hf_le
    (by dsimp only [ptsToU8, ptsToU128]; sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq (bug33_ptsTo_u64_tail40_eq_u128x3 sretPtr w0 hl40).symm]
  have hout :
      (((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40) ∗
        ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗
          PollReadyVecResultOwn m.Block sretPtr optPt)) ∗ Frame) ⊢ Out :=
    Entails.trans (sepConj_mono_left Frame
      (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _))) hwand
  refine reaches_apply_sub hout (by sep_frame; exact Entails.rfl) ?_
  sym_steps 1; sym_bind_regs rbFin
  rcases hcs_mid with ⟨e22, e23, e24, e25, e26, e27⟩
  rcases hsimd with ⟨ed8, ed9, ed10, ed11, ed12, ed13, ed14, ed15⟩
  have hcs : CalleeSavedPreserved rb0 rbFin :=
    { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := e22, x23_eq := e23,
      x24_eq := e24, x25_eq := e25, x26_eq := e26, x27_eq := e27, x28_eq := rfl,
      x29_eq := rfl, sp_eq := rfl, d8_eq := ed8, d9_eq := ed9, d10_eq := ed10,
      d11_eq := ed11, d12_eq := ed12, d13_eq := ed13, d14_eq := ed14,
      d15_eq := ed15 }
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ ?_)
    (Reaches.refl onExit rb0.x30 _)
  refine Entails.trans
    (by sep_frame : _ ⊢ regsOwn rbFin ∗ StackBelow rb0.sp (rem + 2112) ∗ Out) ?_
  exact Entails.trans (pure_sepConj_intro_left hcs Entails.rfl)
    (sepExists_intro
      (fun r => ⌜CalleeSavedPreserved rb0 r⌝ ∗ regsOwn r ∗
        StackBelow rb0.sp (rem + 2112) ∗ Out) rbFin)

set_option maxHeartbeats 600000 in
/-- Top-level `AbiCallOk` contract for `Bug33`'s mutated
`libsignal_cli_handshake::decrypt_prekey` against `handshakeDecryptPrekeySpec`
with `Bug33`'s OPK-preserving evaluator `bug33DecPrekeyEval`. -/
theorem bug33_decrypt_prekey_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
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
    (hpl : CliHrmPlacement pl)
    (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ Bug33DecryptLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrts : RuntimeSatisfiesModule pl)
    (hchain : ∀ srcBlock sretPtr srcPtr dq ch pa sa,
      AbiCallOk onExit (pl.atomAddr handshakeChainCloneAtom.id) ctx
        (bug33ChainCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq ch pa sa
          m.mallocStackNeed))
    (hp : CliExtProtocol onExit pl ctx m F K pops abortEnv)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortEnv)
    (hdom : hops.decPrekeyDom = bug33DecPrekeyDom F K pops sops := by rfl)
    (heval : hops.decPrekeyEval = bug33DecPrekeyEval F K pops sops := by rfl)
    (hphys : handshakeDecPrekeyPhys pops sops pm.serialized.length ≤
      hops.hrmPhys pm.serialized.length := by omega)
    (hslots : handshakeDecPrekeySlots pops sops pm.serialized.length ≤
      hops.hrmSlots pm.serialized.length := by omega)
    (hstack : handshakeDecPrekeyStack m pops sops ≤ hops.hrmStack := by omega)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m hops abortEnv sretPtr ctPtr remotePtr
        localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr dqCt dqR dqL dqSpk
        dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev chIdOwn
        chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) := by
  rw [hpl.sym_decrypt_prekey]
  have hctxB : ctx ⊢ Bug33DecryptPrekeyCtx pl :=
    Entails.trans hctx (by unfold Bug33DecryptLoadedCtx; sep_cancel)
  have hclosure := fun pollSretPtr futPtr cxPtr csprngPtr =>
    bug33_mdp_closure_ok m F K pops sops abortEnv pollSretPtr futPtr cxPtr
      ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr csprngPtr
      (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id) nextPtr
      dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail
      slotsAvail hpl hndef_mc hctx hrt hm hrts hchain hp hs hevict hcommit hmlkem
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [handshakeDecryptPrekeySpec]; rw [hdom, heval]
  refine reaches_pure_4th fun ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7,
      hsret_ne, hsret_al, hsret_48, hct_ne, hct_al, hrem_ne, hrem_al, hloc_ne,
      hloc_al, hsess_ne, hsess_al, hid_ne, hid_al, hid_80, hopk_ne, hopk_al,
      hspk_ne, hspk_al, hkpk_ne, hkpk_al, hkpk_80, hinner_addrs, hdqFs_panic,
      hdom_ok, hpa_in, hsa_in⟩ => ?_
  have _ := hsret_ne; have _ := hinner_addrs; have _ := hdqFs_panic
  refine reaches_pksm_bound_248 (by sep_frame; exact Entails.rfl) fun hct_248 => ?_
  let stackArgs :=
    leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr ++
    leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr ++
    leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)
  refine reaches_ptsTo_lt_pow64 (ptr := rb0.sp) (dq := dqSp) (bs := stackArgs)
    (by sep_frame; exact Entails.rfl) fun hsp_args_lt => ?_
  apply Reaches.assert_pure (φ := hops.hrmStack ≤ rb0.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame)
  intro hsp_ge_hrm
  have _ : 16384 ≤ hops.hrmStack := by
    dsimp only [handshakeDecPrekeyStack] at hstack; omega
  have hf_le : 2112 ≤ rb0.sp.toNat := by omega
  let rem := hops.hrmStack - 2112
  have hrem_eq : hops.hrmStack = 2112 + rem := by omega
  have hrem_need : messageDecryptPrekeyClosureStack m pops sops ≤ rem := by
    dsimp only [handshakeDecPrekeyStack] at hstack
    dsimp only [messageDecryptPrekeyClosureStack]; omega
  have hstackArgs_split : ptsTo rb0.sp dqSp stackArgs =
      (ptsTo rb0.sp dqSp
         (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr) ∗
       ptsTo (rb0.sp + 16#64) dqSp
         (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr) ∗
       ptsToU64 (rb0.sp + 32#64) dqSp
         (pl.atomAddr kyberPreKeyStoreVtAtom.id)) := by
    have ha1 := ptsTo_append (addr := rb0.sp) (dq := dqSp)
      (bs1 := leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr)
      (bs2 := (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++
        leBytes64 kpkPtr) ++ leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id))
      (by simp)
    have ha2 := ptsTo_append (addr := rb0.sp + 16#64) (dq := dqSp)
      (bs1 := leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++
        leBytes64 kpkPtr)
      (bs2 := leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) (by simp)
    dsimp only [stackArgs, ptsToU64]; simp only [List.append_assoc] at ha1 ha2 ⊢
    rw [show (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr).length = 16
          from rfl,
        show rb0.sp + BitVec.ofNat 64 16 = rb0.sp + 16#64 from rfl] at ha1
    rw [show (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++
          leBytes64 kpkPtr).length = 16 from rfl,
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
  rw [← BitVec.add_zero (pl.atomAddr handshakeDecryptPrekeyAtom.id)]
  refine reaches_with_bug33Outer bug33OuterWin_000 0x0 0x0 hpl.no_veneers hctxB
    (by decide) rfl (by sep_frame; exact Entails.rfl) fun [_] hcode0 hven0 => ?_
  have _ := hcode0
  have hv_60 := hven0 bug33OuterWin_000.id 0x60; have _ := hv_60
  sym_stack_alloc 2112; sym_steps to 0x28
  rw [show (rb0.sp - 48#64) - 2064#64 = rb0.sp - 2112#64 by bv_omega]
  refine reaches_forget_u64 (rb0.sp - 2112#64) 0#64
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb0.sp - 2112#64) 8 2056 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x60; sym_bind_regs rCall
  sep_rw [Entails.of_eq hstackArgs_split.symm]
  rw [show (rb0.sp - 48#64) - 88#64 = (rb0.sp - 2112#64) + 0x7b8#64 by bv_omega,
      show (rb0.sp - 48#64) - 1#64 = (rb0.sp - 2112#64) + 0x80f#64 by bv_omega,
      show rb0.sp - 48#64 = (rb0.sp - 2112#64) + 0x810#64 by bv_omega]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.add_sub_cancel_left]
  have htail64 : ptsToUninit ((rb0.sp - 2112#64) + 0x7d0#64) 64 =
      (ptsToUninit ((rb0.sp - 2112#64) + 0x7d0#64) 8 ∗
       ptsToUninit ((rb0.sp - 2112#64) + 0x7d8#64) 48 ∗
       ptsToUninit ((rb0.sp - 2112#64) + 0x808#64) 8) := by
    rw [ptsToUninit_add (addr := (rb0.sp - 2112#64) + 0x7d0#64) (m := 8) (n := 56)
          (by decide),
        show ((rb0.sp - 2112#64) + 0x7d0#64) + 8#64 =
          (rb0.sp - 2112#64) + 0x7d8#64 by bv_omega,
        ptsToUninit_add (addr := (rb0.sp - 2112#64) + 0x7d8#64) (m := 48) (n := 8)
          (by decide),
        show ((rb0.sp - 2112#64) + 0x7d8#64) + 48#64 =
          (rb0.sp - 2112#64) + 0x808#64 by bv_omega]
  sep_rw [Entails.of_eq htail64]
  have h_waker_addr :
      (shiftAtomPl pl handshakeDecryptPrekeyAtom.id bug33OuterWin_000.id 0).atomAddr
        lanon_f338034f43cf1bed19add95adef97012_1Atom.id =
      pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id := by
    dsimp only [shiftAtomPl, shiftAtomAddr]; rfl
  rw [h_waker_addr]
  refine reaches_apply_sub
    (bug33_fold_outerFuture_stk pl rb0 (rb0.sp - 2112#64) ctPtr remotePtr
      localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (B := MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr
      kpkPtr nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs
      rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk
      chSess tape physAvail slotsAvail)
    Entails.rfl (by dsimp only [MdpEnvOwn]; sep_frame; exact Entails.rfl) ?_
  have ⟨hrC_x0, hrC_x1, hrC_x2, hpsr_ne, hpsr_al, hpsr_48, hfut_ne, hspF_al,
      hfut_bnd, hcx_ne, hcx_al, hcx_24, hcsprng_ne⟩ :
      rCall.x0 = (rb0.sp - 2112#64) + 0x7d8#64 ∧
      rCall.x1 = rb0.sp - 2112#64 ∧
      rCall.x2 = (rb0.sp - 2112#64) + 0x7b8#64 ∧
      (rb0.sp - 2112#64) + 0x7d8#64 ≠ 0#64 ∧
      ((rb0.sp - 2112#64) + 0x7d8#64).toNat % 8 = 0 ∧
      ((rb0.sp - 2112#64) + 0x7d8#64).toNat + 48 ≤ 2 ^ 64 ∧
      rb0.sp - 2112#64 ≠ 0#64 ∧
      (rb0.sp - 2112#64).toNat % 16 = 0 ∧
      (rb0.sp - 2112#64).toNat + 0x7d8 ≤ 2 ^ 64 ∧
      (rb0.sp - 2112#64) + 0x7b8#64 ≠ 0#64 ∧
      ((rb0.sp - 2112#64) + 0x7b8#64).toNat % 8 = 0 ∧
      ((rb0.sp - 2112#64) + 0x7b8#64).toNat + 24 ≤ 2 ^ 64 ∧
      (rb0.sp - 2112#64) + 0x80f#64 ≠ 0#64 := by
    dsimp only [rCall]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega
  have hpa_cl : handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ physAvail :=
    Nat.le_trans hphys hpa_in
  have hsa_cl : handshakeDecPrekeySlots pops sops pm.serialized.length ≤ slotsAvail :=
    Nat.le_trans hslots hsa_in
  have hcl_sub :
      AbiCallOk onExit
        ((shiftAtomPl pl handshakeDecryptPrekeyAtom.id bug33OuterWin_000.id 0).atomAddr
          messageDecryptPrekeyClosureAtom.id)
        (CodeAtomLoaded bug33OuterWin_000
          (shiftAtomPl pl handshakeDecryptPrekeyAtom.id bug33OuterWin_000.id 0) ∗ ctx)
        (bug33MdpClosureSpec m F K pops sops
          ((rb0.sp - 2112#64) + 0x7d8#64) (rb0.sp - 2112#64)
          ((rb0.sp - 2112#64) + 0x7b8#64) ctPtr remotePtr localPtr sessPtr idPtr
          opkPtr spkPtr kpkPtr ((rb0.sp - 2112#64) + 0x80f#64)
          (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id) nextPtr
          dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName
          lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
          physAvail slotsAvail) := by
    have haddr :
        (shiftAtomPl pl handshakeDecryptPrekeyAtom.id bug33OuterWin_000.id 0).atomAddr
          messageDecryptPrekeyClosureAtom.id =
        pl.atomAddr messageDecryptPrekeyClosureAtom.id := by
      dsimp only [shiftAtomPl, shiftAtomAddr]; rfl
    rw [haddr]
    exact AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hclosure ((rb0.sp - 2112#64) + 0x7d8#64) (rb0.sp - 2112#64)
        ((rb0.sp - 2112#64) + 0x7b8#64) ((rb0.sp - 2112#64) + 0x80f#64))
  sym_call hcl_sub
  sym_bind_regs rRet; have hcsRet : CalleeSavedPreserved rCall _ := ‹_›
  rw [show 2112 + rem = rem + 2112 by omega]
  have hrRet_29 : rRet.x29 = (rb0.sp - 2112#64) + 0x810#64 := by
    dsimp only [rRet]; bv_omega
  have hsimd_ret : SimdCsEq rb0 rRet :=
    ⟨hcsRet.d8_eq, hcsRet.d9_eq, hcsRet.d10_eq, hcsRet.d11_eq,
     hcsRet.d12_eq, hcsRet.d13_eq, hcsRet.d14_eq, hcsRet.d15_eq⟩
  cases hres : bug33DecPrekeyEval F K pops sops entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape with
  | panic =>
    dsimp only; sym_open_inv as ⟨hf⟩; exact False.elim hf
  | err =>
    dsimp only; sym_open_inv as ⟨hf⟩; exact False.elim hf
  | ok val =>
    rcases val with ⟨pt, c1, c2, c4, c5, c6, c7⟩
    dsimp only [Bug33MdpClosureReadyPost, MdpEnvOwn, HrmEval.isPanic]
    simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp]
    sym_open_inv as ⟨pa', sa', np', tp', hpa', hsa'⟩
    refine reaches_apply_sub
      (bug33_relocHead_pollReadyVecResult m.Block pt
        ((rb0.sp - 2112#64) + 0x7d8#64) sretPtr hsret_48)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨w0, bs40, hw0_ne, hl40⟩
    rw [show ((rb0.sp - 2112#64) + 0x7d8#64) + 8#64 =
          (rb0.sp - 2112#64) + 0x7e0#64 by bv_omega]
    sym_steps to 0x6c; sym_branch hpend; swap
    · exact False.elim
        ((by intro heq; apply hw0_ne; bv_omega : w0 + 3#64 ≠ 0#64)
          (by simpa using hpend))
    sym_bind_regs r154
    have hpc_154 :
        (shiftAtomPl pl handshakeDecryptPrekeyAtom.id bug33OuterWin_000.id 0).atomAddr
            bug33OuterWin_000.id + 0x154#64 =
        pl.atomAddr handshakeDecryptPrekeyAtom.id + 0x154#64 := by
      dsimp only [shiftAtomPl, shiftAtomAddr]
      simp only [BEq.rfl, ↓reduceIte, BitVec.add_zero]
    rw [hpc_154]
    refine Reaches.mono_pre
      (Entails.trans (sepConj_elim_right _ _) (by sep_frame; exact Entails.rfl))
      (bug33_outer_epilogue_154 (rb := r154) (optPt := some pt) (w0 := w0)
        (bs40 := bs40)
        (wakerVt := pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id)
        m hpl.no_veneers hctxB hsp0 hf_le hsret_al hsret_48 hl40 rfl rfl hrRet_29
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hsimd_ret ?_)
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa')
    refine Entails.trans ?_ (sepExists_intro _ np')
    refine Entails.trans ?_ (sepExists_intro _ tp')
    rw [pure_eq_emp ⟨by omega, by omega⟩, emp_sepConj]; sep_perm

end BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey
