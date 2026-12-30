/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeInitiate0 -- proof-setup: allow-public-import
import GeneratedLean.VDec.CliV5HsInitiateDecomp
import ProofLib.Arm64.V4.Arm64AtomBridge
import ProofLib.Arm64.V5.Arm64Bridge
import ProofLib.Core.IPM.Core
import LibsignalBinary.Specifications.Curve25519
import LibsignalBinary.Proofs.Cli.HandshakeInitiate1
import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b
import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2
import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b3
import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4
import LibsignalBinary.Proofs.Cli.RatchetClone0

/-!
# Top-Level `libsignal_cli_handshake::initiate` Proof (`Cli.HandshakeInitiate`)

Assembles the five ProofLib V5 stage theorems (`b0..b38 → b39..b68 → b69..b127 → b128..b153 →
b154..b223`) and lifts `cliHsInitiate_atom_ok` via `arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp` +
`abiCallOk_of_wpFnTerm_noTpidrAtSp` into the top-level AAPCS64 contract `handshake_initiate_ok`
(`HrmSpecs.handshakeInitiateSpec`) for `libsignal_cli_handshake::initiate` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeInitiate

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk
  StackBelow Reaches emp regsOwn ptsTo ptsToU32 ptsToU64 ptsToUninit fsTreeOwn
  emp_sepConj sepConj_emp sepConj_comm sepConj_assoc sepConj_mono sepConj_mono_left
  sepConj_mono_right pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro
  pers_dup
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (AllocaId Val W V4CallSpec wpFnTerm)
open ProofLib.Core.V5 (MidProg progArch midAllocaRes)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx Arm64Loc FrameChunksAbLayout FrameChunksAbLayoutAt
  frameChunksCallerSp frameChunksCallerSp_eq_ab0
  callConvToCallSig? arm64LocToRegLoc? arm64V4Arch
  arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp
)
open ProofLib.Arm64.V5 (
  Arm64ExtSoundAtSp arm64ExtSoundAtSp_of_extSound
  machEnvCtxAtSp machEnvCtxAtSp_fnSpecAt abiCallOk_of_wpFnTerm_noTpidrAtSp
)
open GeneratedLean.VDec.CliV5HsInitiateDecomp (
  cliHsInitiate_cc cliHsInitiate_ccTable cliHsInitiate_hints cliHsInitiate_l1 cliHsInitiate_atom_ok
)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.MLKEM (Kyber1024EncapsTerminates)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData SessionRecordRawOwn)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  handshakeInitiateSym CliHrmPlacement CliHrmLoadedCtx CliHandshakeInitCodeCtx
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes CliAddressOwn PreKeyBundleData PreKeyBundleOwn
  PollReadyUnitResultOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (spqrInitialStateRes)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom dirUpsert DirValidRead regIdFileBytes identitiesDirBytes
  evalLoadSession evalPeerIdentity evalGetIdentityKeyPair evalGetLocalRegId
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges HrmEval CliHrmModelOps handshakeInitiateSpec)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeInitiateAtom pers_pair)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  CliHandshakeInitLoadedCtx hsInit_ctx_code InitiateLocals InitiateWakerSlots
  initKeyPairFromRaw32 initKemCoins initBuildSecrets initSpqrParams initBuildSessionState
  handshakeInitDom handshakeInitEval handshakeInitEval_isPanic_false
  handshakeInitPhys handshakeInitSlots handshakeInitStack
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (
  HsHab HsEnv hsEnvCtx hsMcs hsSymAddr hsWpBlock
  hs_syms_resolve_ok hs_dataRefs_resolve_ok hs_indCalls_ok hsSymAddr_callee hs_ext_sound
  stage1Phys stage1Slots hs_stage1_prechecks
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b (
  InitiateParams75c stage2bPhys stage2bSlots hs_stage2b_setup
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2 (
  dhStageEval secBytesOfDh stage2b2Phys stage2b2Slots hs_stage2b2_dh
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b3 (
  stage2b3OkPhys stage2b3OkSlots stage2b3ErrPhys stage2b3ErrSlots hs_stage2b3_kem_spqr
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4 (stage2b4Phys stage2b4Slots hs_stage2b4_session_store)

/-! ## 1. Pure Evaluator Reductions & Postcondition Builders -/

private def initEvalTail (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges)
    (bundle : PreKeyBundleData) (tape1 : List (BitVec 8))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (ourIk : IdentityKey) (baseKp : KeyPair) (selfSession : Bool)
    (dh1 dh2 dh3 : List (BitVec 8)) (dh4Opt : Option (List (BitVec 8))) :
    HrmEval (DirChanges × DirChanges × DirChanges) :=
  let kemRes := pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)
  let ctBs := kemRes.1
  let ssBs := kemRes.2
  let dkRes := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs)
  let rk := dkRes.1
  let ck := dkRes.2.1
  let pqrKey := dkRes.2.2
  let tape2 := tape1.drop 128
  let sendKp := initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)
  match pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey with
  | .error _ => .err
  | .ok ccRes =>
    match spqrInitialStateRes F K (initSpqrParams pqrKey selfSession) with
    | .error _ => .err
    | .ok pqState =>
      match evalGetLocalRegId entries chIdOwn with
      | none => .err
      | some localRegId =>
        let newSd := initBuildSessionState ourIk bundle
          baseKp.publicKey sendKp ccRes.1 ck ccRes.2 pqState ctBs localRegId
        let chIdPeers' := dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize
        match sops.sessEnc (pops.promotePrev prev curr) (some newSd) with
        | none => .err
        | some serBs =>
          .ok (chIdOwn, chIdPeers', dirUpsert chSess (addressTextBytes rName rDev) serBs)

private theorem if_not_false {α : Type} {b : Bool} (hb : b = false) (x y : α) :
    (if (!b) = true then x else y) = x := by cases hb; rfl

private theorem if_not_true {α : Type} {b : Bool} (hb : b = true) (x y : α) :
    (if (!b) = true then x else y) = y := by cases hb; rfl

private theorem if_eq_true_of_true {α : Type} {b : Bool} (hb : b = true) (x y : α) :
    (if b = true then x else y) = x := by cases hb; rfl

private theorem if_eq_true_of_false {α : Type} {b : Bool} (hb : b = false) (x y : α) :
    (if b = true then x else y) = y := by cases hb; rfl

private theorem initEval_err_stage1 (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (bundle : PreKeyBundleData) (tape : List (BitVec 8))
    (hnone :
      (match evalPeerIdentity entries chIdPeers rName with
       | none => none
       | some peerOpt =>
         let trusted := match peerOpt with | none => true | some known => known == bundle.identityKey
         if !trusted then none
         else if !pops.sigVerify bundle.identityKey.publicKey
             bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig then none
         else if !pops.sigVerify bundle.identityKey.publicKey
             (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig then none
         else evalLoadSession sops.sessDec entries chSess rName rDev) = none) :
    handshakeInitEval F K pops sops entries rName rDev lName lDev
      chIdOwn chIdPeers chSess bundle tape = .err := by
  unfold handshakeInitEval
  cases hp : evalPeerIdentity entries chIdPeers rName with
  | none => rfl
  | some peerOpt =>
    rw [hp] at hnone
    cases peerOpt with
    | none =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnone ⊢
      cases hs1 : pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig with
      | false => rfl
      | true =>
        rw [hs1] at hnone
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnone ⊢
        cases hs2 : pops.sigVerify bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig with
        | false => rfl
        | true =>
          rw [hs2] at hnone
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnone ⊢
          rw [hnone]
    | some known =>
      dsimp only at hnone ⊢
      rcases (⟨_, rfl⟩ : ∃ b, (known == bundle.identityKey) = b) with ⟨_ | _, htr⟩
      · exact if_not_false htr _ _
      · rw [if_not_true htr] at hnone
        refine (if_not_true htr _ _).trans ?_
        cases hs1 : pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig with
        | false => rfl
        | true =>
          rw [hs1] at hnone
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnone ⊢
          cases hs2 : pops.sigVerify bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig with
          | false => rfl
          | true =>
            rw [hs2] at hnone
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnone ⊢
            rw [hnone]

private theorem stage1Ok_some_elim (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (rName : List (BitVec 8)) (rDev : BitVec 8)
    (chIdPeers chSess : DirChanges) (bundle : PreKeyBundleData)
    {sessOpt : Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    (hsome :
      (match evalPeerIdentity entries chIdPeers rName with
       | none => none
       | some peerOpt =>
         let trusted := match peerOpt with | none => true | some known => known == bundle.identityKey
         if !trusted then none
         else if !pops.sigVerify bundle.identityKey.publicKey
             bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig then none
         else if !pops.sigVerify bundle.identityKey.publicKey
             (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig then none
         else evalLoadSession sops.sessDec entries chSess rName rDev) = some sessOpt) :
    ∃ peerOpt,
      evalPeerIdentity entries chIdPeers rName = some peerOpt ∧
      (match peerOpt with | none => true | some known => known == bundle.identityKey) = true ∧
      pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig = true ∧
      pops.sigVerify bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig = true ∧
      evalLoadSession sops.sessDec entries chSess rName rDev = some sessOpt := by
  cases hp : evalPeerIdentity entries chIdPeers rName with
  | none => rw [hp] at hsome; cases hsome
  | some peerOpt =>
    rw [hp] at hsome; dsimp only at hsome
    cases htr : (match peerOpt with | none => true | some known => known == bundle.identityKey) with
    | false => rw [htr] at hsome; simp at hsome
    | true =>
      rw [htr] at hsome; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsome
      cases hs1 : pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig with
      | false => rw [hs1] at hsome; simp at hsome
      | true =>
        rw [hs1] at hsome; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsome
        cases hs2 : pops.sigVerify bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig with
        | false => rw [hs2] at hsome; simp at hsome
        | true =>
          rw [hs2] at hsome; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsome
          exact ⟨peerOpt, rfl, htr, rfl, rfl, hsome⟩

private theorem initEval_err_idkp (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (bundle : PreKeyBundleData) (tape : List (BitVec 8))
    {peerOpt : Option IdentityKey} {sessOpt : Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    (ht : (match peerOpt with | none => true | some known => known == bundle.identityKey) = true)
    (hp : evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (hs1 : pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig = true)
    (hs2 : pops.sigVerify bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig = true)
    (hls : evalLoadSession sops.sessDec entries chSess rName rDev = some sessOpt)
    (hidkp : evalGetIdentityKeyPair entries chIdOwn = none) :
    handshakeInitEval F K pops sops entries rName rDev lName lDev
      chIdOwn chIdPeers chSess bundle tape = .err := by
  unfold handshakeInitEval; rw [hp]
  cases peerOpt with
  | none =>
    refine (if_not_true (rfl : true = true) _ _).trans ((if_not_true hs1 _ _).trans ((if_not_true hs2 _ _).trans ?_))
    rw [hls, hidkp]
  | some known =>
    change (known == bundle.identityKey) = true at ht
    refine (if_not_true ht _ _).trans ((if_not_true hs1 _ _).trans ((if_not_true hs2 _ _).trans ?_))
    rw [hls, hidkp]

private def initAfterIdkp (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8))
    (chIdOwn chIdPeers chSess : DirChanges) (bundle : PreKeyBundleData) (tape : List (BitVec 8))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) :
    HrmEval (DirChanges × DirChanges × DirChanges) :=
  match dhStageEval ourIdSk (initKeyPairFromRaw32 (coinsDraw tape 32).1 (coinsDraw_fst_length tape 32)) bundle with
  | none => .err
  | some dhOut =>
    if bundle.kyberPreKeyPublicRaw.length != 1568 then .err
    else
      initEvalTail F K pops sops entries rName rDev chIdOwn chIdPeers chSess
        bundle (tape.drop 32) prev curr ourIk
        (initKeyPairFromRaw32 (coinsDraw tape 32).1 (coinsDraw_fst_length tape 32))
        (isSameAccountBool ourIk lName bundle.identityKey rName)
        dhOut.1 dhOut.2.1 dhOut.2.2.1 dhOut.2.2.2

private theorem tail_eq_initEvalTail (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (chIdOwn chIdPeers chSess : DirChanges)
    (bundle : PreKeyBundleData) (tape1 : List (BitVec 8))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (ourIk : IdentityKey) (baseKp : KeyPair) (selfSession : Bool)
    (dh1 dh2 dh3 : List (BitVec 8)) (dh4Opt : Option (List (BitVec 8))) :
    (if bundle.kyberPreKeyPublicRaw.length != 1568 then HrmEval.err
     else
       let kemCoins := initKemCoins tape1
       let (ctBs, ssBs) := pops.kyberEncaps bundle.kyberPreKeyPublicRaw kemCoins
       let secretsBs := initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs
       let (rk, ck, pqrKey) := pops.deriveKeys secretsBs
       let tape2 := tape1.drop 128
       let sendDraw := coinsDraw tape2 32
       let sendKp := initKeyPairFromRaw32 sendDraw.1 (coinsDraw_fst_length tape2 32)
       match pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey with
       | .error _ => .err
       | .ok (sendRk, sendCk) =>
         match spqrInitialStateRes F K (initSpqrParams pqrKey selfSession) with
         | .error _ => .err
         | .ok pqState =>
           match evalGetLocalRegId entries chIdOwn with
           | none => .err
           | some localRegId =>
             let newSd := initBuildSessionState ourIk bundle
               baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId
             let chIdPeers' := dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize
             match sops.sessEnc (pops.promotePrev prev curr) (some newSd) with
             | none => .err
             | some serBs =>
               .ok (chIdOwn, chIdPeers', dirUpsert chSess (addressTextBytes rName rDev) serBs)) =
    (if bundle.kyberPreKeyPublicRaw.length != 1568 then .err
     else initEvalTail F K pops sops entries rName rDev chIdOwn chIdPeers chSess
       bundle tape1 prev curr ourIk baseKp selfSession dh1 dh2 dh3 dh4Opt) := by
  by_cases ck : (bundle.kyberPreKeyPublicRaw.length != 1568) = true
  · exact (if_eq_true_of_true ck _ _).trans (if_eq_true_of_true ck _ _).symm
  · have ckf := Bool.eq_false_iff.mpr ck
    refine (if_eq_true_of_false ckf _ _).trans (Eq.trans ?_ (if_eq_true_of_false ckf _ _).symm)
    cases pops; cases sops
    unfold initEvalTail; dsimp only
    repeat' (split <;> simp_all)

private theorem initEval_eq_afterIdkp (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (bundle : PreKeyBundleData) (tape : List (BitVec 8))
    {peerOpt : Option IdentityKey} {sessOpt : Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey}
    (ht : (match peerOpt with | none => true | some known => known == bundle.identityKey) = true)
    (hp : evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (hs1 : pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig = true)
    (hs2 : pops.sigVerify bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig = true)
    (hls : evalLoadSession sops.sessDec entries chSess rName rDev = some sessOpt)
    (hidkp : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk)) :
    handshakeInitEval F K pops sops entries rName rDev lName lDev
      chIdOwn chIdPeers chSess bundle tape =
    initAfterIdkp F K pops sops entries rName rDev lName
      chIdOwn chIdPeers chSess bundle tape
      (match (generalizing := false) sessOpt with | none => [] | some p => p.1)
      (match (generalizing := false) sessOpt with | none => none | some p => p.2) ourIk ourIdSk := by
  unfold handshakeInitEval initAfterIdkp dhStageEval; rw [hp]
  cases peerOpt
  on_goal 1 => refine (if_not_true (rfl : true = true) _ _).trans ?_
  on_goal 2 =>
    rename_i known; change (known == bundle.identityKey) = true at ht
    refine (if_not_true ht _ _).trans ?_
  all_goals
    refine (if_not_true hs1 _ _).trans ((if_not_true hs2 _ _).trans ?_)
    simp only [hls]
    cases sessOpt
    on_goal 1 => simp only [hidkp]
    on_goal 2 => rename_i p; cases p; simp only [hidkp]
    all_goals
      let bkp := initKeyPairFromRaw32 (coinsDraw tape 32).1 (coinsDraw_fst_length tape 32)
      cases ((x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList == List.replicate 32 0#8)
      · cases ((x25519Ref bkp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList == List.replicate 32 0#8)
        · cases ((x25519Ref bkp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList == List.replicate 32 0#8)
          · cases bundle.preKeyPublic with
            | none =>
              exact tail_eq_initEvalTail F K pops sops entries rName rDev chIdOwn chIdPeers chSess
                bundle (tape.drop 32) _ _ ourIk bkp (isSameAccountBool ourIk lName bundle.identityKey rName)
                (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
                (x25519Ref bkp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
                (x25519Ref bkp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList none
            | some opkPk =>
              dsimp only
              cases ((x25519Ref bkp.privateKey.bytes opkPk.bytes).toList == List.replicate 32 0#8)
              · exact tail_eq_initEvalTail F K pops sops entries rName rDev chIdOwn chIdPeers chSess
                  bundle (tape.drop 32) _ _ ourIk bkp (isSameAccountBool ourIk lName bundle.identityKey rName)
                  (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
                  (x25519Ref bkp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
                  (x25519Ref bkp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
                  (some (x25519Ref bkp.privateKey.bytes opkPk.bytes).toList)
              · rfl
          · rfl
        · rfl
      · rfl

private theorem initEval_err_dh (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (bundle : PreKeyBundleData) (tape : List (BitVec 8))
    {peerOpt : Option IdentityKey} {sessOpt : Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey}
    (ht : (match peerOpt with | none => true | some known => known == bundle.identityKey) = true)
    (hp : evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (hs1 : pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig = true)
    (hs2 : pops.sigVerify bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig = true)
    (hls : evalLoadSession sops.sessDec entries chSess rName rDev = some sessOpt)
    (hidkp : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk))
    (hdh : dhStageEval ourIdSk (initKeyPairFromRaw32 (coinsDraw tape 32).1 (coinsDraw_fst_length tape 32)) bundle = none) :
    handshakeInitEval F K pops sops entries rName rDev lName lDev
      chIdOwn chIdPeers chSess bundle tape = .err := by
  rw [initEval_eq_afterIdkp F K pops sops entries rName rDev lName lDev
    chIdOwn chIdPeers chSess bundle tape ht hp hs1 hs2 hls hidkp]
  unfold initAfterIdkp; rw [hdh]

private theorem initEval_eq_tail (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (bundle : PreKeyBundleData) (tape : List (BitVec 8))
    {peerOpt : Option IdentityKey} {sessOpt : Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey}
    {dh1 dh2 dh3 : List (BitVec 8)} {dh4Opt : Option (List (BitVec 8))}
    (ht : (match peerOpt with | none => true | some known => known == bundle.identityKey) = true)
    (hp : evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (hs1 : pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig = true)
    (hs2 : pops.sigVerify bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig = true)
    (hls : evalLoadSession sops.sessDec entries chSess rName rDev = some sessOpt)
    (hidkp : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk))
    (hdh : dhStageEval ourIdSk (initKeyPairFromRaw32 (coinsDraw tape 32).1 (coinsDraw_fst_length tape 32)) bundle =
      some (dh1, dh2, dh3, dh4Opt))
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568) :
    let baseKp := initKeyPairFromRaw32 (coinsDraw tape 32).1 (coinsDraw_fst_length tape 32)
    let selfS := isSameAccountBool ourIk lName bundle.identityKey rName
    handshakeInitEval F K pops sops entries rName rDev lName lDev
      chIdOwn chIdPeers chSess bundle tape =
    initEvalTail F K pops sops entries rName rDev chIdOwn chIdPeers chSess
      bundle (tape.drop 32)
      (match (generalizing := false) sessOpt with | none => [] | some p => p.1)
      (match (generalizing := false) sessOpt with | none => none | some p => p.2)
      ourIk baseKp selfS dh1 dh2 dh3 dh4Opt := by
  rw [initEval_eq_afterIdkp F K pops sops entries rName rDev lName lDev
    chIdOwn chIdPeers chSess bundle tape ht hp hs1 hs2 hls hidkp]
  unfold initAfterIdkp; rw [hdh]
  exact if_eq_true_of_false (by rw [hkpk_len]; rfl) _ _

private theorem dhStageEval_eq_some_props {ourIdSk : PrivateKey} {baseKp : KeyPair}
    {bundle : PreKeyBundleData} {dh1 dh2 dh3 : List (BitVec 8)} {dh4Opt : Option (List (BitVec 8))}
    (h : dhStageEval ourIdSk baseKp bundle = some (dh1, dh2, dh3, dh4Opt)) :
    dh1 = (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList ∧
    dh2 = (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList ∧
    dh3 = (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList ∧
    (∀ d, dh4Opt = some d → d.length = 32) := by
  unfold dhStageEval at h; dsimp only at h
  cases h1 : ((x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList == List.replicate 32 0#8)
  · rw [h1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases h2 : ((x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList == List.replicate 32 0#8)
    · rw [h2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases h3 : ((x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList == List.replicate 32 0#8)
      · rw [h3] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hopk : bundle.preKeyPublic with
        | none =>
          rw [hopk] at h; cases h
          exact ⟨rfl, rfl, rfl, fun _ hc => by cases hc⟩
        | some opk =>
          rw [hopk] at h; dsimp only at h
          cases h4 : ((x25519Ref baseKp.privateKey.bytes opk.bytes).toList == List.replicate 32 0#8)
          · rw [h4] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
            exact ⟨rfl, rfl, rfl, fun d hc => by cases hc; simp⟩
          · rw [h4] at h; simp only [↓reduceIte] at h; cases h
      · rw [h3] at h; simp only [↓reduceIte] at h; cases h
    · rw [h2] at h; simp only [↓reduceIte] at h; cases h
  · rw [h1] at h; simp only [↓reduceIte] at h; cases h

private theorem mk_err_out {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hops : CliHrmModelOps) (abortEnv : SepProp) (sp0 : BitVec 64)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr : BitVec 64)
    (dqR dqL dqB dqFs dqTape dqSp : Dfrac) (tree : FsTree)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (bundle : PreKeyBundleData) (tape : List (BitVec 8))
    (physAvail slotsAvail pa' sa' : Nat)
    (chIdOwn' chIdPeers' chSess' : DirChanges) (np' : BitVec 64) (tp' : List (BitVec 8))
    (heval_err : hops.initEval tree.entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape = .err)
    (hpa : physAvail - hops.initPhys ≤ pa') (hsa : slotsAvail - hops.initSlots ≤ sa') :
    PollReadyUnitResultOwn m.Block sretPtr false ∗ ptsToU32 sp0 dqSp 0#32 ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 .full chIdOwn' ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers' ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess' ∗
      PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ CoinsState pl dqTape np' tp' ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa' ⊢
    (handshakeInitiateSpec m hops abortEnv sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
      dqR dqL dqB dqFs dqTape dqSp tree rName rDev lName lDev chIdOwn chIdPeers chSess
      bundle tape physAvail slotsAvail).post { (default : MachineRegs) with sp := sp0 } default := by
  dsimp only [handshakeInitiateSpec]; rw [heval_err]; dsimp only
  refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
  refine Entails.trans ?_ (sepExists_intro _ chIdOwn'); refine Entails.trans ?_ (sepExists_intro _ chIdPeers')
  refine Entails.trans ?_ (sepExists_intro _ chSess'); refine Entails.trans ?_ (sepExists_intro _ np')
  refine Entails.trans ?_ (sepExists_intro _ tp')
  rw [pure_eq_emp ⟨hpa, hsa⟩, emp_sepConj]; exact Entails.rfl

private theorem mk_ok_out {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hops : CliHrmModelOps) (abortEnv : SepProp) (sp0 : BitVec 64)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr : BitVec 64)
    (dqR dqL dqB dqFs dqTape dqSp : Dfrac) (tree : FsTree)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (bundle : PreKeyBundleData) (tape : List (BitVec 8))
    (physAvail slotsAvail pa' sa' : Nat)
    (chIdOwn' chIdPeers' chSess' : DirChanges) (np' : BitVec 64) (tp' : List (BitVec 8))
    (heval_ok : hops.initEval tree.entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape =
      .ok (chIdOwn', chIdPeers', chSess'))
    (hpa : physAvail - hops.initPhys ≤ pa') (hsa : slotsAvail - hops.initSlots ≤ sa') :
    PollReadyUnitResultOwn m.Block sretPtr true ∗ ptsToU32 sp0 dqSp 0#32 ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 .full chIdOwn' ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers' ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess' ∗
      PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ CoinsState pl dqTape np' tp' ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa' ⊢
    (handshakeInitiateSpec m hops abortEnv sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
      dqR dqL dqB dqFs dqTape dqSp tree rName rDev lName lDev chIdOwn chIdPeers chSess
      bundle tape physAvail slotsAvail).post { (default : MachineRegs) with sp := sp0 } default := by
  dsimp only [handshakeInitiateSpec]; rw [heval_ok]; dsimp only
  refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
  refine Entails.trans ?_ (sepExists_intro _ np'); refine Entails.trans ?_ (sepExists_intro _ tp')
  rw [pure_eq_emp ⟨hpa, hsa⟩, emp_sepConj]; exact Entails.rfl

/-! ## 2. V5 Lowering Certificate (`arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp`) -/

private theorem hs_hints_syms_ok (pl : LinkPlacement) (desc : ProofLib.Arm64.V4.Arm64AtomSymDesc)
    (hd : desc ∈ cliHsInitiate_hints.syms) :
    hsSymAddr pl desc.sym = pl.resolveTarget desc.target desc.addend := by
  have hall := List.all_eq_true.mp hs_syms_resolve_ok desc hd
  simp only [Bool.and_eq_true] at hall
  rcases hall with ⟨hnoneC, hfindS⟩
  unfold hsSymAddr
  cases hfc : cliHsInitiate_hints.callees.find? (fun d' => d'.sym == desc.sym) with
  | some _ => rw [hfc] at hnoneC; cases hnoneC
  | none =>
    cases hfs : cliHsInitiate_hints.syms.find? (fun d' => d'.sym == desc.sym) with
    | none => rw [hfs] at hfindS; cases hfindS
    | some d' =>
      rw [hfs] at hfindS
      have heq : d' = desc := LawfulBEq.eq_of_beq hfindS
      subst heq; rfl

private theorem hs_hints_dataRefs_ok (pl : LinkPlacement) (desc : ProofLib.Arm64.V4.Arm64DataRefDesc)
    (hd : desc ∈ cliHsInitiate_hints.dataRefs) :
    hsSymAddr pl desc.sym + BitVec.ofInt 64 desc.symAddend = pl.resolveTarget desc.target desc.addend := by
  have hall := List.all_eq_true.mp hs_dataRefs_resolve_ok desc hd
  simp only [Bool.and_eq_true] at hall
  rcases hall with ⟨⟨⟨hnoneC, hnoneS⟩, hfindD⟩, hadd0⟩
  have hsa0 : desc.symAddend = 0 := LawfulBEq.eq_of_beq hadd0
  rw [hsa0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  unfold hsSymAddr
  cases hfc : cliHsInitiate_hints.callees.find? (fun d' => d'.sym == desc.sym) with
  | some _ => rw [hfc] at hnoneC; cases hnoneC
  | none =>
    cases hfs : cliHsInitiate_hints.syms.find? (fun d' => d'.sym == desc.sym) with
    | some _ => rw [hfs] at hnoneS; cases hnoneS
    | none =>
      cases hfd : cliHsInitiate_hints.dataRefs.find? (fun d' => d'.sym == desc.sym) with
      | none => rw [hfd] at hfindD; cases hfindD
      | some d' =>
        rw [hfd] at hfindD
        have heq : d' = desc := LawfulBEq.eq_of_beq hfindD
        subst heq; rfl

private theorem hs_callConvToCallSig_of_isSome (cc : ProofLib.V4.CallConv Arm64Loc) (sn : Nat)
    (h : (callConvToCallSig? cc 0 .sysv).isSome = true) :
    ∃ sig, callConvToCallSig? cc sn .sysv = some sig := by
  unfold callConvToCallSig? at h ⊢
  cases ha : cc.argLocs.mapM arm64LocToRegLoc? with
  | none => rw [ha] at h; cases h
  | some argLocs =>
    cases hr : cc.retLocs.mapM arm64LocToRegLoc? with
    | none => rw [ha, hr] at h; cases h
    | some retLocs => exact ⟨{ argLocs := argLocs, retLocs := retLocs, stackNeed := sn, flavor := .sysv }, rfl⟩

private theorem hs_layout_to_hab {sp0 : BitVec 64} {ab : AllocaId → BitVec 64}
    (hLay : FrameChunksAbLayoutAt sp0 cliHsInitiate_hints.frameSize cliHsInitiate_hints.chunks ab)
    (hge : 7408 ≤ sp0.toNat) :
    HsHab sp0 ab := by
  have hOff : ProofLib.Arm64.V4.frameChunkAllocaOff cliHsInitiate_hints.frameSize cliHsInitiate_hints.chunks 0 =
      -(cliHsInitiate_hints.frameSize : Int) := by decide +kernel
  have hAdd : ab 0 + 7408#64 = sp0 := hLay.ab0_add_frameSize_eq_sp0 hOff
  have hsp16 : sp0.toNat % 16 = 0 := hLay.1
  have hab0Eq : (ab 0).toNat = sp0.toNat - 7408 := by
    have hlt : sp0.toNat < 2 ^ 64 := sp0.isLt
    have hbv : ab 0 = sp0 - 7408#64 := by rw [← hAdd]; bv_omega
    rw [hbv]; bv_omega
  exact ⟨hsp16, hAdd, by omega, by have := sp0.isLt; omega, hge⟩

private theorem hs_alloca_eq {sp0 : BitVec 64} {ab : AllocaId → BitVec 64}
    (hab : HsHab sp0 ab) :
    midAllocaRes arm64V4Arch.logic cliHsInitiate_l1.allocas ab = ptsToUninit (ab 0) 7312 := by
  dsimp only [midAllocaRes, ProofLib.Core.V5.midAllocaResAux, cliHsInitiate_l1, arm64V4Arch]
  have hnw : (ab 0).toNat + 7312 ≤ 2 ^ 64 := by have := hab.2.2.2.1; omega
  change ⌜(ab 0).toNat + 7312 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 7312 ∗ emp) = ptsToUninit (ab 0) 7312
  rw [pure_eq_emp hnw, emp_sepConj, sepConj_emp]

private theorem hs_lowerSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (hpl : CliHrmPlacement pl) (hctxI : ctx ⊢ CliHandshakeInitLoadedCtx pl) :
    ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp
      onExit (pl.atomAddr handshakeInitiateAtom.id) ctx
      (fun ab => machEnvCtxAtSp onExit ctx (hsEnvCtx pl ctx m pops sops) (fun _ => hsMcs m pops sops)
        (frameChunksCallerSp cliHsInitiate_hints.frameSize cliHsInitiate_hints.chunks ab) .sysv)
      cliHsInitiate_cc (cliHsInitiate_hints.frameSize + hsMcs m pops sops) .sysv
      (fun sp0 ab => FrameChunksAbLayoutAt sp0 cliHsInitiate_hints.frameSize cliHsInitiate_hints.chunks ab)
      cliHsInitiate_l1 := by
  have hCode : ctx ⊢ CodeAtomLoaded handshakeInitiateAtom pl := hsInit_ctx_code hctxI
  have hVen : ctx ⊢ AtomVeneersLoaded handshakeInitiateAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (atomVeneersLoaded_of_noVeneers (hpl.no_veneers handshakeInitiateAtom.id))
  have hcc0 : cliHsInitiate_ccTable.lookup cliHsInitiate_l1.cc = some cliHsInitiate_cc := by decide +kernel
  refine arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp
    onExit handshakeInitiateAtom pl ctx cliHsInitiate_ccTable cliHsInitiate_cc
    cliHsInitiate_hints cliHsInitiate_l1
    (fun ab => machEnvCtxAtSp onExit ctx (hsEnvCtx pl ctx m pops sops) (fun _ => hsMcs m pops sops)
      (frameChunksCallerSp cliHsInitiate_hints.frameSize cliHsInitiate_hints.chunks ab) .sysv)
    (hsMcs m pops sops) (fun _ => hsMcs m pops sops)
    hcc0 (fun _ h => h) hCode hVen cliHsInitiate_atom_ok
    (fun _ _ => Nat.le_refl _)
    (fun ab desc calleeCc sig spec _ _ hMem hLk hSig hCall => by
      obtain ⟨hAddr, hFlav, hWeak⟩ := hsSymAddr_callee pl hMem
      rw [← hAddr]
      rw [hFlav] at hSig
      exact ⟨hWeak, machEnvCtxAtSp_fnSpecAt (ext := hsEnvCtx pl ctx m pops sops)
        (stackOf := fun _ => hsMcs m pops sops)
        (callerSp := frameChunksCallerSp cliHsInitiate_hints.frameSize cliHsInitiate_hints.chunks ab)
        hLk hSig hCall⟩)
    (hNoTls := by decide)
    (hTailCalls := fun _ _ _ _ _ _ h =>
      False.elim (ProofLib.Arm64.V4.no_tailCall_of_blocks_all (by decide) h))
    (hDataRefs := fun _ desc _ hMem => hs_hints_dataRefs_ok pl desc hMem)
    (indCalleeStack := fun _ => hsMcs m pops sops)
    (hIndStackLe := fun d hd => by
      have hall := List.all_eq_true.mp hs_indCalls_ok d hd
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hall
      rw [hall.1.1]; exact Nat.le_refl _)
    (hIndCalls := fun _ desc calleeCc targetPc spec _ hMem hLk hCall => by
      have hall := List.all_eq_true.mp hs_indCalls_ok desc hMem
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hall
      have hflav : desc.flavor = .sysv := by
        cases hfl : desc.flavor
        · rfl
        · rw [hfl] at hall; exact absurd hall.1.2 (by decide)
        · rw [hfl] at hall; exact absurd hall.1.2 (by decide)
      have hisSome : (callConvToCallSig? calleeCc 0 .sysv).isSome = true := by
        have h2 := hall.2; rw [hLk] at h2; exact h2
      obtain ⟨sig, hsig⟩ := hs_callConvToCallSig_of_isSome calleeCc (hsMcs m pops sops) hisSome
      refine ⟨sig, by rw [hflav]; exact hsig, hCall calleeCc sig hLk hsig⟩)
    (hSyms := fun _ desc _ hMem => hs_hints_syms_ok pl desc hMem)

/-! ## 3. Five-Stage Composition & Top-Level `handshake_initiate_ok` -/

set_option maxHeartbeats 400000 in
/-- Composes Stages 2b3 and 2b4 (`b128..b223 → retPost []`), dispatching all tail error and
success outcomes into `hfinish`. -/
private theorem hs_stage45_compose {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP) {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf np1 : BitVec 64)
    {dqR dqL dqB dqFs dqTape dqSp : Dfrac} (tree : FsTree)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (bundle : PreKeyBundleData)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (selfS : Bool) (tape1 : List (BitVec 8))
    (dh1 dh2 dh3 : List (BitVec 8)) (dh4Opt : Option (List (BitVec 8)))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    {peerOpt : Option IdentityKey} {pa3 sa3 physAvail slotsAvail : Nat}
    {hops : CliHrmModelOps} {tape : List (BitVec 8)}
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hid80 : idPtr.toNat + 80 ≤ 2 ^ 64)
    (hrnLen : rName.length ≤ 8180)
    (hpeersCap : chIdPeers.length ≤ 64)
    (hsessCap : chSess.length ≤ 64)
    (hkpkLen : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hencOk : pops.allowSampleNttExcuse ∨ Kyber1024EncapsTerminates bundle.kyberPreKeyPublicRaw)
    (hdh1Len : dh1.length = 32) (hdh2Len : dh2.length = 32) (hdh3Len : dh3.length = 32)
    (hdh4Len : ∀ d, dh4Opt = some d → d.length = 32)
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hfmtOk : pops.allowAllocFormat)
    (hunackOk : pops.allowSetUnack)
    (hvReg : DirValidRead tree [] chIdOwn regIdFileBytes)
    (hvPeers : DirValidRead tree identitiesDirBytes chIdPeers rName)
    (hp1 : evalPeerIdentity tree.entries chIdPeers rName = some peerOpt)
    (hacb : pops.archiveCurrBounded curr)
    (hsessSer : ∀ localRegId, evalGetLocalRegId tree.entries chIdOwn = some localRegId →
      (evalPeerIdentity tree.entries chIdPeers rName).isSome →
      ∀ (sendRk : List (BitVec 8)) (sendCk : ChainKey) (pqState : List (BitVec 8)),
      let kemRes := pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)
      let dkRes := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 dh4Opt kemRes.2)
      let tape2 := tape1.drop 128
      let sendKp := initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)
      pops.createChainEval dkRes.1 bundle.signedPreKeyPublic sendKp.privateKey = .ok (sendRk, sendCk) →
      spqrInitialStateRes F K (initSpqrParams dkRes.2.2 selfS) = .ok pqState →
      sops.sessSerBounded (pops.promotePrev prev curr)
        (some (initBuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk dkRes.2.1 sendCk pqState kemRes.1 localRegId)))
    (hevTail : hops.initEval tree.entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape =
      initEvalTail F K pops sops tree.entries rName rDev chIdOwn chIdPeers chSess
        bundle tape1 prev curr ourIk baseKp selfS dh1 dh2 dh3 dh4Opt)
    (hphys : handshakeInitPhys pops sops ≤ hops.initPhys)
    (hslots : handshakeInitSlots pops sops ≤ hops.initSlots)
    (hpa3_ge : physAvail - (stage1Phys sops + stage2bPhys sops + stage2b2Phys) ≤ pa3)
    (hsa3_ge : slotsAvail - (stage1Slots sops + stage2bSlots sops + stage2b2Slots) ≤ sa3)
    (hpaTot : handshakeInitPhys pops sops ≤ physAvail)
    (hsaTot : handshakeInitSlots pops sops ≤ slotsAvail)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)]
    (hfinish : ∀ (pa' sa' : Nat) (c1 c2 c3 : DirChanges) (np' : BitVec 64) (tp' : List (BitVec 8)) (ok : Bool),
      (if ok then
        hops.initEval tree.entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape = .ok (c1, c2, c3)
       else
        hops.initEval tree.entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape = .err) →
      physAvail - hops.initPhys ≤ pa' → slotsAvail - hops.initSlots ≤ sa' →
      (ctx ∗ ptsToUninit (ab 0) 7312 ∗ PollReadyUnitResultOwn m.Block sretPtr ok ∗
        ptsToU32 sp0 dqSp 0#32 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full c1 ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ CoinsState pl dqTape np' tp' ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa') ⊢ retPost []) :
    (ctx ∗ ptsToUninit (ab 0) 120 ∗ ptsToU64 (ab 0 + 120#64) .full (ab 0 + 968#64) ∗
      InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
      SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
      InitiateParams75c m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
      InitiateWakerSlots pl (ab 0) ∗
      ptsToUninit (ab 0 + 1520#64) 5744 ∗
      ptsToU64 (ab 0 + 7264#64) .full 192#64 ∗
      ptsToU64 (ab 0 + 7272#64) .full secBuf ∗
      ptsToU64 (ab 0 + 7280#64) .full (BitVec.ofNat 64 (secBytesOfDh dh1 dh2 dh3 dh4Opt).length) ∗
      ptsToUninit (ab 0 + 7288#64) 24 ∗
      ptsTo secBuf .full (secBytesOfDh dh1 dh2 dh3 dh4Opt) ∗
      ptsToUninit (secBuf + BitVec.ofNat 64 (secBytesOfDh dh1 dh2 dh3 dh4Opt).length)
        (192 - (secBytesOfDh dh1 dh2 dh3 dh4Opt).length) ∗
      m.Block secBuf 192 ∗
      CoinsState pl dqTape np1 tape1 ∗
      ptsToUninit sretPtr 48 ∗
      ptsToU32 sp0 dqSp 0#32 ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗
      CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
      PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗
      m.Heap pa3 sa3) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 128
      [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 840#64),
       .int .w64 (ab 0 + 904#64), .int .w64 (ab 0 + 1032#64), .int .w64 (ab 0 + 128#64)] := by
  ipm enter as [hctx3, hu0_120_3, h120_3, hloc3, hsr3, hparams3, hwk3, hu1520_3,
    hcap192, hsecPtr, hsecLen, hu7288, hsecBs, hsecRem, hsecBlk, hcoins2, hsret3,
    hsp01, hrem2, hlocA2, hidOwn2, hidPeers1, hsessDir1, hbun2, hop2, hfs2, hhp3]
  -- Stage 2b3 (`b128..b153 → b154` or `retPost []`)
  ipm goal apply by
    hs_stage2b3_kem_spqr E hab retPost tailPost sretPtr remotePtr localPtr sessPtr idPtr bundlePtr
      kpkClonePtr secBuf np1 (dqTape := dqTape) ourIk ourIdSk baseKp bundle selfS tape1
      dh1 dh2 dh3 dh4Opt prev curr (pa3 := pa3) (sa3 := sa3)
      hsret48 hkpkLen hencOk hdh1Len hdh2Len hdh3Len hdh4Len hsecNe hsecBnd
      (by unfold stage1Phys stage2bPhys stage2b2Phys stage2b3ErrPhys handshakeInitPhys at *; omega)
      (by unfold stage1Slots stage2bSlots stage2b2Slots stage2b3ErrSlots handshakeInitSlots at *; omega)
      hfmtOk
  ipm goal split left [hctx3]; · ipm frame
  ipm goal split left [hu0_120_3]; · ipm frame
  ipm goal split left [h120_3]; · ipm frame
  ipm goal split left [hloc3]; · ipm frame
  ipm goal split left [hsr3]; · ipm frame
  ipm goal split left [hparams3]; · ipm frame
  ipm goal split left [hwk3]; · ipm frame
  ipm goal split left [hu1520_3]; · ipm frame
  ipm goal split left [hcap192]; · ipm frame
  ipm goal split left [hsecPtr]; · ipm frame
  ipm goal split left [hsecLen]; · ipm frame
  ipm goal split left [hu7288]; · ipm frame
  ipm goal split left [hsecBs]; · ipm frame
  ipm goal split left [hsecRem]; · ipm frame
  ipm goal split left [hsecBlk]; · ipm frame
  ipm goal split left [hcoins2]; · ipm frame
  ipm goal split left [hsret3]; · ipm frame
  ipm goal split left [hhp3]; · ipm frame
  let kemRes := pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)
  let ctBs := kemRes.1
  let ssBs := kemRes.2
  let dkRes := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs)
  let rk := dkRes.1
  let ck := dkRes.2.1
  let pqrKey := dkRes.2.2
  let np2 := np1 + BitVec.ofNat 64 (min tape1.length 128)
  let tape2 := tape1.drop 128
  let sendKp := initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)
  let np3 := np2 + BitVec.ofNat 64 (min tape2.length 32)
  let tape3 := tape2.drop 32
  have hStage4Err :
      (∃ e, pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey = .error e) ∨
      (∃ sendRk sendCk err,
        pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey = .ok (sendRk, sendCk) ∧
        spqrInitialStateRes F K (initSpqrParams pqrKey selfS) = .error err) →
      hops.initEval tree.entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape = .err := by
    intro herr5
    rw [hevTail]; dsimp only [initEvalTail, rk, pqrKey, ssBs, kemRes, dkRes, tape2, sendKp] at herr5 ⊢
    rcases herr5 with ⟨e, hc⟩ | ⟨_, _, e, hc, hspqr⟩
    · rw [hc]
    · rw [hc]; dsimp only; rw [hspqr]
  rcases (⟨_, rfl⟩ : ∃ v, pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey = v) with ⟨e | chainPair, hchain⟩
  · ipm goal split left [hsp01, hrem2, hlocA2, hidOwn2, hidPeers1, hsessDir1, hbun2, hop2, hfs2]
    · ipm intro pa'; ipm intro sa'
      ipm intro [pure hP4, hctx4, hu4, hres4, hcoins4, hhp4]
      rcases hP4 with ⟨herr5, hpa4, hsa4⟩
      ipm goal apply by hfinish pa' sa' chIdOwn chIdPeers chSess np3 tape3 false (hStage4Err herr5)
        (by unfold stage1Phys stage2bPhys stage2b2Phys stage2b3ErrPhys handshakeInitPhys at *; omega)
        (by unfold stage1Slots stage2bSlots stage2b2Slots stage2b3ErrSlots handshakeInitSlots at *; omega)
      ipm frame
    · ipm intro ctPtr; ipm intro ctLen; ipm intro sendRk; ipm intro pqState; ipm intro sendCk
      ipm intro pa6; ipm intro sa6
      ipm intro [pure hP6, _]
      exfalso; have h1 := hP6.1; dsimp only [rk, sendKp, tape2, dkRes, ssBs, kemRes] at hchain; rw [hchain] at h1; cases h1
  · rcases (⟨_, rfl⟩ : ∃ v, spqrInitialStateRes F K (initSpqrParams pqrKey selfS) = v) with ⟨e | pqState0, hspqr⟩
    · ipm goal split left [hsp01, hrem2, hlocA2, hidOwn2, hidPeers1, hsessDir1, hbun2, hop2, hfs2]
      · ipm intro pa'; ipm intro sa'
        ipm intro [pure hP4, hctx4, hu4, hres4, hcoins4, hhp4]
        rcases hP4 with ⟨herr5, hpa4, hsa4⟩
        ipm goal apply by hfinish pa' sa' chIdOwn chIdPeers chSess np3 tape3 false (hStage4Err herr5)
          (by unfold stage1Phys stage2bPhys stage2b2Phys stage2b3ErrPhys handshakeInitPhys at *; omega)
          (by unfold stage1Slots stage2bSlots stage2b2Slots stage2b3ErrSlots handshakeInitSlots at *; omega)
        ipm frame
      · ipm intro ctPtr; ipm intro ctLen; ipm intro sendRk; ipm intro pqState; ipm intro sendCk
        ipm intro pa6; ipm intro sa6
        ipm intro [pure hP6, _]
        exfalso; have h2 := hP6.2.1; dsimp only [pqrKey, dkRes, ssBs, kemRes] at hspqr; rw [hspqr] at h2; cases h2
    · ipm goal split left []
      · ipm intro pa'; ipm intro sa'
        ipm intro [pure hP4, _]
        exfalso
        rcases hP4.1 with ⟨e, hc⟩ | ⟨_, _, e, _, hs⟩
        · dsimp only [rk, sendKp, tape2, dkRes, ssBs, kemRes] at hchain; rw [hchain] at hc; cases hc
        · dsimp only [pqrKey, dkRes, ssBs, kemRes] at hspqr; rw [hspqr] at hs; cases hs
      · ipm intro ctPtr; ipm intro ctLen; ipm intro sendRk; ipm intro pqState; ipm intro sendCk
        ipm intro pa6; ipm intro sa6
        ipm intro [pure hP6, hctx6, hu0_96, hctPtr, hctLenS, h112, h120_6, hboxCt, hloc6, hsr6, hparams6, hwk6,
          hu1520_6, hck, hu2292, hsendCk, hu2372, hsendKp, hu2560, htag0, hpqVec, hu4096, hsendRk, hu7264,
          hcoins6, hsret6, hhp6]
        rcases hP6 with ⟨hchainOk, hspqrOk, hsrk32, hpa6, hsa6⟩
        -- Stage 2b4 (`b154..b223 → retPost []`)
        ipm goal apply by
          hs_stage2b4_session_store E hab retPost tailPost sretPtr remotePtr localPtr sessPtr idPtr bundlePtr
            kpkClonePtr ctPtr ctLen (dqR := dqR) (dqB := dqB) (dqFs := dqFs) tree chIdOwn chIdPeers chSess
            rName rDev ourIk ourIdSk baseKp sendKp bundle selfS ctBs sendRk pqState ck sendCk prev curr
            (pa6 := pa6) (sa6 := sa6) hsret48 hid80 hrnLen hpeersCap hsessCap hkpkLen hsrk32
            hunackOk hvReg hvPeers hacb
            (fun localRegId hregOk hpeerSome =>
              hsessSer localRegId hregOk hpeerSome sendRk sendCk pqState hchainOk hspqrOk)
            (by unfold stage1Phys stage2bPhys stage2b2Phys stage2b3OkPhys stage2b4Phys handshakeInitPhys at *; omega)
            (by unfold stage1Slots stage2bSlots stage2b2Slots stage2b3OkSlots stage2b4Slots handshakeInitSlots at *; omega)
        ipm goal split left [hctx6]; · ipm frame
        ipm goal split left [hu0_96]; · ipm frame
        ipm goal split left [hctPtr]; · ipm frame
        ipm goal split left [hctLenS]; · ipm frame
        ipm goal split left [h112]; · ipm frame
        ipm goal split left [h120_6]; · ipm frame
        ipm goal split left [hboxCt]; · ipm frame
        ipm goal split left [hloc6]; · ipm frame
        ipm goal split left [hsr6]; · ipm frame
        ipm goal split left [hparams6]; · ipm frame
        ipm goal split left [hwk6]; · ipm frame
        ipm goal split left [hu1520_6]; · ipm frame
        ipm goal split left [hck]; · ipm frame
        ipm goal split left [hu2292]; · ipm frame
        ipm goal split left [hsendCk]; · ipm frame
        ipm goal split left [hu2372]; · ipm frame
        ipm goal split left [hsendKp]; · ipm frame
        ipm goal split left [hu2560]; · ipm frame
        ipm goal split left [htag0]; · ipm frame
        ipm goal split left [hpqVec]; · ipm frame
        ipm goal split left [hu4096]; · ipm frame
        ipm goal split left [hsendRk]; · ipm frame
        ipm goal split left [hu7264]; · ipm frame
        ipm goal split left [hrem2]; · ipm frame
        ipm goal split left [hbun2]; · ipm frame
        ipm goal split left [hsessDir1]; · ipm frame
        ipm goal split left [hidOwn2]; · ipm frame
        ipm goal split left [hidPeers1]; · ipm frame
        ipm goal split left [hop2]; · ipm frame
        ipm goal split left [hfs2]; · ipm frame
        ipm goal split left [hsret6]; · ipm frame
        ipm goal split left [hhp6]; · ipm frame
        clear hsessSer hacb hencOk hdh1Len hdh2Len hdh3Len hdh4Len hsecNe hsecBnd hfmtOk hunackOk hvReg hvPeers hStage4Err
        dsimp only
        cases hreg : evalGetLocalRegId tree.entries chIdOwn with
        | none =>
          ipm intro pa'; ipm intro sa'
          ipm intro [pure hP7, hctx7, hu7, hres7, hrem7, hbun7, hsess7, hidOwn7, hidPeers7, hop7, hfs7, hhp7]
          rcases hP7 with ⟨hpa7, hsa7⟩
          have hev : hops.initEval tree.entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape = .err := by
            rw [hevTail]; dsimp only [initEvalTail, rk, ck, pqrKey, ctBs, ssBs, kemRes, dkRes, tape2, sendKp] at hchainOk hspqrOk ⊢
            rw [hchainOk, hspqrOk]; dsimp only; rw [hreg]
          ipm goal apply by hfinish pa' sa' chIdOwn chIdPeers chSess np3 tape3 false hev
            (by unfold stage1Phys stage2bPhys stage2b2Phys stage2b3OkPhys stage2b4Phys handshakeInitPhys at *; omega)
            (by unfold stage1Slots stage2bSlots stage2b2Slots stage2b3OkSlots stage2b4Slots handshakeInitSlots at *; omega)
          ipm frame
        | some localRegId =>
          rw [hp1]; dsimp only
          have htail3 :
              hops.initEval tree.entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape =
              (match sops.sessEnc (pops.promotePrev prev curr)
                  (some (initBuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId)) with
               | none => .err
               | some serBs =>
                 .ok (chIdOwn, dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize,
                   dirUpsert chSess (addressTextBytes rName rDev) serBs)) := by
            rw [hevTail]; dsimp only [initEvalTail, rk, ck, pqrKey, ctBs, ssBs, kemRes, dkRes, tape2, sendKp] at hchainOk hspqrOk ⊢
            rw [hchainOk, hspqrOk]; dsimp only; rw [hreg]
          generalize hencEq :
            sops.sessEnc (pops.promotePrev prev curr)
              (some (initBuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId)) = encOpt
          rw [hencEq] at htail3
          cases encOpt with
          | none =>
            ipm intro pa'; ipm intro sa'
            ipm intro [pure hP7, hctx7, hu7, hres7, hrem7, hbun7, hsess7, hidOwn7, hidPeers7, hop7, hfs7, hhp7]
            rcases hP7 with ⟨hpa7, hsa7⟩
            ipm goal apply by hfinish pa' sa' chIdOwn
              (dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize) chSess np3 tape3 false htail3
              (by unfold stage1Phys stage2bPhys stage2b2Phys stage2b3OkPhys stage2b4Phys handshakeInitPhys at *; omega)
              (by unfold stage1Slots stage2bSlots stage2b2Slots stage2b3OkSlots stage2b4Slots handshakeInitSlots at *; omega)
            ipm frame
          | some serBs =>
            ipm intro pa'; ipm intro sa'
            ipm intro [pure hP7, hctx7, hu7, hres7, hrem7, hbun7, hsess7, hidOwn7, hidPeers7, hop7, hfs7, hhp7]
            rcases hP7 with ⟨hpa7, hsa7⟩
            ipm goal apply by hfinish pa' sa' chIdOwn
              (dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize)
              (dirUpsert chSess (addressTextBytes rName rDev) serBs) np3 tape3 true htail3
              (by unfold stage1Phys stage2bPhys stage2b2Phys stage2b3OkPhys stage2b4Phys handshakeInitPhys at *; omega)
              (by unfold stage1Slots stage2bSlots stage2b2Slots stage2b3OkSlots stage2b4Slots handshakeInitSlots at *; omega)
            ipm frame

set_option maxHeartbeats 600000 in
/-- End-to-end AAPCS64 contract for `libsignal_cli_handshake::initiate`, parameterized over any
domain `hops.initDom` refining `handshakeInitDom`. -/
theorem handshake_initiate_of_dom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {abortP : SepProp} (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps) (abortEnv : SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr : BitVec 64)
    (dqR dqL dqB dqFs dqTape dqSp : Dfrac) (tree : FsTree)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (bundle : PreKeyBundleData) (tape : List (BitVec 8))
    (physAvail slotsAvail : Nat) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortP)
    (hdom : ∀ tr rn rd ln ld c1 c2 c3 b tp, hops.initDom tr rn rd ln ld c1 c2 c3 b tp →
      handshakeInitDom F K pops sops tr rn rd ln ld c1 c2 c3 b tp)
    (heval : hops.initEval = handshakeInitEval F K pops sops := by rfl)
    (hphys : handshakeInitPhys pops sops ≤ hops.initPhys := by omega)
    (hslots : handshakeInitSlots pops sops ≤ hops.initSlots := by omega)
    (hstack : handshakeInitStack m.mallocStackNeed m.freeStackNeed pops sops ≤ hops.hrmStack := by omega)
    (hinit : ctx ⊢ CliHandshakeInitCodeCtx pl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.symAddr handshakeInitiateSym) ctx
      (handshakeInitiateSpec m hops abortEnv sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
        dqR dqL dqB dqFs dqTape dqSp tree rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape physAvail slotsAvail) := by
  have hctxI : ctx ⊢ CliHandshakeInitLoadedCtx pl := pers_pair hctx hinit
  have E : HsEnv ctx m F K pops sops abortP := ⟨hpl, hctxI, hm, hproto, hs, hmlkem⟩
  rw [hpl.sym_initiate]
  let expectedArgs : List Val :=
    [sretPtr, remotePtr, localPtr, sessPtr, pl.atomAddr sessionStoreVtAtom.id,
      idPtr, pl.atomAddr identityStoreVtAtom.id, bundlePtr, 0#64].map (Val.int .w64)
  let outerPre (sp0 : BitVec 64) : SepProp :=
    ⌜7408 ≤ sp0.toNat ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      remotePtr ≠ 0#64 ∧ remotePtr.toNat % 8 = 0 ∧ localPtr ≠ 0#64 ∧ localPtr.toNat % 8 = 0 ∧
      sessPtr ≠ 0#64 ∧ sessPtr.toNat % 8 = 0 ∧ idPtr ≠ 0#64 ∧ idPtr.toNat % 8 = 0 ∧ idPtr.toNat + 80 ≤ 2 ^ 64 ∧
      bundlePtr ≠ 0#64 ∧ bundlePtr.toNat % 8 = 0 ∧
      hops.initDom tree rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape ∧
      hops.initPhys ≤ physAvail ∧ hops.initSlots ≤ slotsAvail⌝ ∗
    ctx ∗
    ptsToUninit sretPtr 48 ∗
    ptsToU32 sp0 dqSp 0#32 ∗
    CliAddressOwn m.Block remotePtr dqR rName rDev ∗
    CliAddressOwn m.Block localPtr dqL lName lDev ∗
    DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
    DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
    DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
    PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
    CoinsState pl dqTape nextPtr tape ∗
    openatCap ∗
    fsTreeOwn dqFs tree ∗
    m.Heap physAvail slotsAvail
  let outerPost (sp0 : BitVec 64) : SepProp :=
    (handshakeInitiateSpec m hops abortEnv sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
      dqR dqL dqB dqFs dqTape dqSp tree rName rDev lName lDev chIdOwn chIdPeers chSess
      bundle tape physAvail slotsAvail).post { (default : MachineRegs) with sp := sp0 } default
  let v4Spec (sp0 : BitVec 64) : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args => ⌜args = expectedArgs⌝ ∗ outerPre sp0
      post := fun _ _ => outerPost sp0 }
  have hExt : ∀ sp0 ab, FrameChunksAbLayoutAt sp0 cliHsInitiate_hints.frameSize cliHsInitiate_hints.chunks ab →
      Arm64ExtSoundAtSp onExit ctx (hsEnvCtx pl ctx m pops sops) (fun _ => hsMcs m pops sops)
        (frameChunksCallerSp cliHsInitiate_hints.frameSize cliHsInitiate_hints.chunks ab) .sysv :=
    fun _ _ _ => arm64ExtSoundAtSp_of_extSound (hs_ext_sound m pops sops)
  have hLower := hs_lowerSound m pops sops hpl hctxI
  have hAbiV5 := abiCallOk_of_wpFnTerm_noTpidrAtSp (spec := v4Spec) hExt hLower (by
    intro sp0 args ab hLay
    dsimp only [v4Spec, outerPre, wpFnTerm]
    ipm enter as [[pure hArgs, [pure hP, hctx0, hsret, hsp0, hrem, hlocA, hidOwn, hidPeers, hsessDir,
      hbundle, hcoins, hopen, hfs, hheap]], hu7312_raw]
    subst hArgs
    rcases hP with ⟨hspGe, _, _, hsret48, hremNe, hremAl, _, _, _, _, _, _, hid80, _, _, hdomIn, hpaIn, hsaIn⟩
    have hab : HsHab sp0 ab := hs_layout_to_hab hLay hspGe
    ipm have hu7312 consuming [hu7312_raw] by Entails.of_eq (hs_alloca_eq hab)
    rw [hs_alloca_eq hab]
    rcases hdom _ _ _ _ _ _ _ _ _ _ hdomIn with
      ⟨hrnLen, _, hspkSig, hkpkSig, hkpkLen, hvIdkp, hvReg, hvPeers, hvSess,
        hpeersCap, hsessCap, hsessDeser, hacbDom, hsessSerDom, hencOk, hfmtOk, hunackOk⟩
    have hpaTot : handshakeInitPhys pops sops ≤ physAvail := Nat.le_trans hphys hpaIn
    have hsaTot : handshakeInitSlots pops sops ≤ slotsAvail := Nat.le_trans hslots hsaIn
    let retPost : List Val → SepProp := fun _ => |==> (ptsToUninit (ab 0) 7312 ∗ outerPost sp0)
    let tailPost : List Val → SepProp := fun _ => |==> outerPost sp0
    have hfinish : ∀ (pa' sa' : Nat) (c1 c2 c3 : DirChanges) (np' : BitVec 64) (tp' : List (BitVec 8)) (ok : Bool),
        (if ok then
          hops.initEval tree.entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape = .ok (c1, c2, c3)
         else
          hops.initEval tree.entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape = .err) →
        physAvail - hops.initPhys ≤ pa' → slotsAvail - hops.initSlots ≤ sa' →
        (ctx ∗ ptsToUninit (ab 0) 7312 ∗ PollReadyUnitResultOwn m.Block sretPtr ok ∗
          ptsToU32 sp0 dqSp 0#32 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          CliAddressOwn m.Block localPtr dqL lName lDev ∗
          DirOwn m.Block idPtr 1#64 0 .full c1 ∗
          DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ CoinsState pl dqTape np' tp' ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa') ⊢ retPost [] := by
      intro pa' sa' c1 c2 c3 np' tp' ok hev hpa' hsa'
      dsimp only [retPost]
      ipm enter as [_, hu, hres, hsp0', hrem', hlocA', hc1, hc2, hc3, hbun', hcn', hop', hfs', hhp']
      ipm update intro
      ipm goal split left [hu]; · ipm frame
      cases ok with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hev
        ipm goal apply by mk_err_out m hops abortEnv sp0 sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
          dqR dqL dqB dqFs dqTape dqSp tree rName rDev lName lDev chIdOwn chIdPeers chSess
          bundle tape physAvail slotsAvail pa' sa' c1 c2 c3 np' tp' hev hpa' hsa'
        ipm frame
      | true =>
        simp only [↓reduceIte] at hev
        ipm goal apply by mk_ok_out m hops abortEnv sp0 sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
          dqR dqL dqB dqFs dqTape dqSp tree rName rDev lName lDev chIdOwn chIdPeers chSess
          bundle tape physAvail slotsAvail pa' sa' c1 c2 c3 np' tp' hev hpa' hsa'
        ipm frame
    -- Stage 1 (`b0..b38 → b39` or `retPost []`)
    dsimp only [cliHsInitiate_l1, expectedArgs, List.map]
    ipm goal apply by
      hs_stage1_prechecks E hab retPost tailPost sretPtr remotePtr localPtr sessPtr idPtr bundlePtr
        (dqR := dqR) (dqB := dqB) (dqFs := dqFs) (dqSp := dqSp) (tree := tree)
        (rName := rName) (rDev := rDev) (chIdPeers := chIdPeers) (chSess := chSess) (bundle := bundle)
        (pa := physAvail) (sa := slotsAvail)
        hsret48 hremNe hremAl hid80 hrnLen hspkSig hkpkSig hkpkLen hvPeers hvSess hsessDeser
        (by unfold stage1Phys handshakeInitPhys at *; omega)
        (by unfold stage1Slots handshakeInitSlots at *; omega)
    ipm goal split left [hctx0]; · ipm frame
    ipm goal split left [hu7312]; · ipm frame
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hsp0]; · ipm frame
    ipm goal split left [hrem]; · ipm frame
    ipm goal split left [hidPeers]; · ipm frame
    ipm goal split left [hsessDir]; · ipm frame
    ipm goal split left [hbundle]; · ipm frame
    ipm goal split left [hopen]; · ipm frame
    ipm goal split left [hfs]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    rcases (⟨_, rfl⟩ : ∃ v, (match evalPeerIdentity tree.entries chIdPeers rName with
      | none => none
      | some peerOpt =>
        let trusted := match peerOpt with | none => true | some known => known == bundle.identityKey
        if !trusted then none
        else if !pops.sigVerify bundle.identityKey.publicKey
            bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig then none
        else if !pops.sigVerify bundle.identityKey.publicKey
            (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig then none
        else evalLoadSession sops.sessDec tree.entries chSess rName rDev) = v) with ⟨_ | sessOpt0, hst1⟩
    · ipm goal split left [hlocA, hidOwn, hcoins]
      · ipm intro pa'; ipm intro sa'
        ipm intro [pure hP1, hctx1, hu1, hres1, hsp01, hrem1, hidPeers1, hsessDir1, hbun1, hop1, hfs1, hhp1]
        rcases hP1 with ⟨hnone1, hpa1, hsa1⟩
        have hev : hops.initEval tree.entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape = .err := by
          rw [heval]; exact initEval_err_stage1 F K pops sops tree.entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape hnone1
        ipm goal apply by hfinish pa' sa' chIdOwn chIdPeers chSess nextPtr tape false hev
          (by unfold stage1Phys handshakeInitPhys at *; omega)
          (by unfold stage1Slots handshakeInitSlots at *; omega)
        ipm frame
      · ipm intro sessOpt; ipm intro prevCap; ipm intro prevBuf; ipm intro prevLen; ipm intro currWord0
        ipm intro pa1; ipm intro sa1
        ipm intro [pure hP1, _]
        exfalso; cases (hP1.1.symm.trans hst1)
    · ipm goal split left []
      · ipm intro pa'; ipm intro sa'
        ipm intro [pure hP1, _]
        exfalso; cases (hP1.1.symm.trans hst1)
      · ipm intro sessOpt; ipm intro prevCap; ipm intro prevBuf; ipm intro prevLen; ipm intro currWord0
        ipm intro pa1; ipm intro sa1
        ipm intro [pure hP1, hctx1, hu0_128, hloc1, hsrp1, hu664, hwk1, hu1520, hsret1, hsp01, hrem1,
          hidPeers1, hsessDir1, hbun1, hop1, hfs1, hhp1]
        rcases hP1 with ⟨hsome1, hpa1, hsa1⟩
        obtain ⟨peerOpt, hp1, ht1, hs1Ok, hs2Ok, hls1⟩ :=
          stage1Ok_some_elim pops sops tree.entries rName rDev chIdPeers chSess bundle hsome1
        let prev : List (List (BitVec 8)) := match (generalizing := false) sessOpt with | none => [] | some p => p.1
        let curr : Option ProtoSessionData := match (generalizing := false) sessOpt with | none => none | some p => p.2
        -- Stage 2b (`b39..b68 → b69` or `retPost []`)
        ipm goal apply by
          hs_stage2b_setup E hab retPost tailPost sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
            prevBuf prevCap currWord0 prevLen
            (dqR := dqR) (dqL := dqL) (dqB := dqB) (dqOwn := .full) (dqFs := dqFs) (dqTape := dqTape)
            (tree := tree) (rName := rName) (lName := lName) (rDev := rDev) (lDev := lDev) (chIdOwn := chIdOwn)
            bundle tape prev curr (pa1 := pa1) (sa1 := sa1) hsret48 hkpkLen hvIdkp
            (by unfold stage1Phys stage2bPhys handshakeInitPhys at *; omega)
            (by unfold stage1Slots stage2bSlots handshakeInitSlots at *; omega)
        ipm goal split left [hctx1]; · ipm frame
        ipm goal split left [hu0_128]; · ipm frame
        ipm goal split left [hloc1]; · ipm frame
        ipm goal split left [hsrp1]; · cases sessOpt <;> (dsimp only [prev, curr]; ipm frame)
        ipm goal split left [hu664]; · ipm frame
        ipm goal split left [hwk1]; · ipm frame
        ipm goal split left [hu1520]; · ipm frame
        ipm goal split left [hsret1]; · ipm frame
        ipm goal split left [hrem1]; · ipm frame
        ipm goal split left [hlocA]; · ipm frame
        ipm goal split left [hidOwn]; · ipm frame
        ipm goal split left [hbun1]; · ipm frame
        ipm goal split left [hcoins]; · ipm frame
        ipm goal split left [hop1]; · ipm frame
        ipm goal split left [hfs1]; · ipm frame
        ipm goal split left [hhp1]; · ipm frame
        let baseKp := initKeyPairFromRaw32 (coinsDraw tape 32).1 (coinsDraw_fst_length tape 32)
        let np1 := nextPtr + BitVec.ofNat 64 (min tape.length 32)
        let tape1 := tape.drop 32
        rcases (⟨_, rfl⟩ : ∃ v, evalGetIdentityKeyPair tree.entries chIdOwn = v) with ⟨_ | idkpPair, hidkp⟩
        · ipm goal split left [hsp01, hidPeers1, hsessDir1]
          · ipm intro pa'; ipm intro sa'
            ipm intro [pure hP2, hctx2, hu2, hres2, hrem2, hlocA2, hidOwn2, hbun2, hcoins2, hop2, hfs2, hhp2]
            rcases hP2 with ⟨hidkpNone, hpa2, hsa2⟩
            have hev : hops.initEval tree.entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape = .err := by
              rw [heval]
              exact initEval_err_idkp F K pops sops tree.entries rName rDev lName lDev chIdOwn chIdPeers chSess
                bundle tape ht1 hp1 hs1Ok hs2Ok hls1 hidkpNone
            ipm goal apply by hfinish pa' sa' chIdOwn chIdPeers chSess np1 tape1 false hev
              (by unfold stage1Phys stage2bPhys handshakeInitPhys at *; omega)
              (by unfold stage1Slots stage2bSlots handshakeInitSlots at *; omega)
            ipm frame
          · ipm intro ourIk; ipm intro ourIdSk; ipm intro kpkClonePtr; ipm intro pa2; ipm intro sa2
            ipm intro [pure hP2, _]
            exfalso; have h1 := hP2.1; rw [hidkp] at h1; cases h1
        · ipm goal split left []
          · ipm intro pa'; ipm intro sa'
            ipm intro [pure hP2, _]
            exfalso; have h1 := hP2.1; rw [hidkp] at h1; cases h1
          · ipm intro ourIk; ipm intro ourIdSk; ipm intro kpkClonePtr; ipm intro pa2; ipm intro sa2
            ipm intro [pure hP2, hctx2, hu0_120, h120, hloc2, hsr2, hparams2, hwk2, hu1520_2, hsret2,
              hrem2, hlocA2, hidOwn2, hbun2, hcoins2, hop2, hfs2, hhp2]
            rcases hP2 with ⟨hidkpOk, hpa2, hsa2⟩
            let selfS := isSameAccountBool ourIk lName bundle.identityKey rName
            -- Stage 2b2 (`b69..b127 → b128` or `retPost []`)
            ipm goal apply by
              hs_stage2b2_dh E hab retPost tailPost sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr
                ourIk ourIdSk baseKp bundle selfS prev curr (pa2 := pa2) (sa2 := sa2) hsret48 hkpkLen
                (by unfold stage1Phys stage2bPhys stage2b2Phys handshakeInitPhys at *; omega)
                (by unfold stage1Slots stage2bSlots stage2b2Slots handshakeInitSlots at *; omega)
            ipm goal split left [hctx2]; · ipm frame
            ipm goal split left [hu0_120]; · ipm frame
            ipm goal split left [h120]; · ipm frame
            ipm goal split left [hloc2]; · ipm frame
            ipm goal split left [hsr2]; · ipm frame
            ipm goal split left [hparams2]; · ipm frame
            ipm goal split left [hwk2]; · ipm frame
            ipm goal split left [hu1520_2]; · ipm frame
            ipm goal split left [hsret2]; · ipm frame
            ipm goal split left [hhp2]; · ipm frame
            rcases (⟨_, rfl⟩ : ∃ v, dhStageEval ourIdSk baseKp bundle = v) with ⟨_ | dhTuple, hdh⟩
            · ipm goal split left [hsp01, hrem2, hlocA2, hidOwn2, hidPeers1, hsessDir1, hbun2, hcoins2, hop2, hfs2]
              · ipm intro pa'; ipm intro sa'
                ipm intro [pure hP3, hctx3, hu3, hres3, hhp3]
                rcases hP3 with ⟨hdhNone, hpa3, hsa3⟩
                have hev : hops.initEval tree.entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape = .err := by
                  rw [heval]
                  exact initEval_err_dh F K pops sops tree.entries rName rDev lName lDev chIdOwn chIdPeers chSess
                    bundle tape ht1 hp1 hs1Ok hs2Ok hls1 hidkpOk hdhNone
                ipm goal apply by hfinish pa' sa' chIdOwn chIdPeers chSess np1 tape1 false hev
                  (by unfold stage1Phys stage2bPhys stage2b2Phys handshakeInitPhys at *; omega)
                  (by unfold stage1Slots stage2bSlots stage2b2Slots handshakeInitSlots at *; omega)
                ipm frame
              · ipm intro secBuf; ipm intro dh1; ipm intro dh2; ipm intro dh3; ipm intro dh4Opt
                ipm intro pa3; ipm intro sa3
                ipm intro [pure hP3, _]
                exfalso; have h1 := hP3.1; rw [hdh] at h1; cases h1
            · ipm goal split left []
              · ipm intro pa'; ipm intro sa'
                ipm intro [pure hP3, _]
                exfalso; have h1 := hP3.1; rw [hdh] at h1; cases h1
              · ipm intro secBuf; ipm intro dh1; ipm intro dh2; ipm intro dh3; ipm intro dh4Opt
                ipm intro pa3; ipm intro sa3
                ipm intro [pure hP3, hctx3, hu0_120_3, h120_3, hloc3, hsr3, hparams3, hwk3, hu1520_3,
                  hcap192, hsecPtr, hsecLen, hu7288, hsecBs, hsecRem, hsecBlk, hsret3, hhp3]
                rcases hP3 with ⟨hdhOk, hsecNe, hsecBnd, hpa3, hsa3⟩
                have ⟨hdh1Eq, hdh2Eq, hdh3Eq, hdh4Len⟩ := dhStageEval_eq_some_props hdhOk
                have hevTail : hops.initEval tree.entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape =
                    initEvalTail F K pops sops tree.entries rName rDev chIdOwn chIdPeers chSess
                      bundle tape1 prev curr ourIk baseKp selfS dh1 dh2 dh3 dh4Opt := by
                  rw [heval]
                  exact initEval_eq_tail F K pops sops tree.entries rName rDev lName lDev
                    chIdOwn chIdPeers chSess bundle tape ht1 hp1 hs1Ok hs2Ok hls1 hidkpOk hdhOk hkpkLen
                have hacb : pops.archiveCurrBounded curr := by
                  cases sessOpt with
                  | none => exact hproto.archiveCurrBounded_none
                  | some p => cases p; exact hacbDom _ _ hls1
                have hsessSer : ∀ localRegId, evalGetLocalRegId tree.entries chIdOwn = some localRegId →
                    (evalPeerIdentity tree.entries chIdPeers rName).isSome →
                    ∀ (sendRk : List (BitVec 8)) (sendCk : ChainKey) (pqState : List (BitVec 8)),
                    let kemRes := pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)
                    let dkRes := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 dh4Opt kemRes.2)
                    let tape2 := tape1.drop 128
                    let sendKp := initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)
                    pops.createChainEval dkRes.1 bundle.signedPreKeyPublic sendKp.privateKey = .ok (sendRk, sendCk) →
                    spqrInitialStateRes F K (initSpqrParams dkRes.2.2 selfS) = .ok pqState →
                    sops.sessSerBounded (pops.promotePrev prev curr)
                      (some (initBuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk dkRes.2.1 sendCk pqState kemRes.1 localRegId)) :=
                  fun localRegId hregOk _ sendRk sendCk pqState hchainOk hspqrOk => by
                    have hlsDisj : evalLoadSession sops.sessDec tree.entries chSess rName rDev = some (some (prev, curr)) ∨
                        (evalLoadSession sops.sessDec tree.entries chSess rName rDev = some none ∧ prev = [] ∧ curr = none) := by
                      cases sessOpt with
                      | none => exact Or.inr ⟨hls1, rfl, rfl⟩
                      | some p => cases p; exact Or.inl hls1
                    have hser := hsessSerDom prev curr ourIk ourIdSk dh4Opt sendRk sendCk pqState localRegId hlsDisj hidkpOk hregOk
                    dsimp only at hser
                    rw [← hdh1Eq, ← hdh2Eq, ← hdh3Eq] at hser
                    exact hser hchainOk hspqrOk
                -- Stages 2b3 + 2b4 (`b128..b223 → retPost []`)
                ipm goal apply by
                  hs_stage45_compose E hab retPost tailPost sretPtr remotePtr localPtr sessPtr idPtr bundlePtr
                    kpkClonePtr secBuf np1 (dqR := dqR) (dqL := dqL) (dqB := dqB) (dqFs := dqFs) (dqTape := dqTape) (dqSp := dqSp)
                    tree rName rDev lName lDev chIdOwn chIdPeers chSess bundle ourIk ourIdSk baseKp selfS tape1
                    dh1 dh2 dh3 dh4Opt prev curr (pa3 := pa3) (sa3 := sa3) (physAvail := physAvail) (slotsAvail := slotsAvail)
                    (hops := hops) (tape := tape)
                    hsret48 hid80 hrnLen hpeersCap hsessCap hkpkLen hencOk
                    (by rw [hdh1Eq]; simp) (by rw [hdh2Eq]; simp) (by rw [hdh3Eq]; simp) hdh4Len
                    hsecNe hsecBnd hfmtOk hunackOk hvReg hvPeers hp1 hacb hsessSer hevTail
                    hphys hslots (by omega) (by omega) hpaTot hsaTot hfinish
                ipm frame)
  -- Adapt `V4CallSpec.toAbiSpecWithSp` to `handshakeInitiateSpec`
  intro rb cap hsp hcap
  dsimp only [handshakeInitiateSpec] at hcap ⊢
  have hnoPanic : (hops.initEval tree.entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape).isPanic = false := by
    rw [heval]; exact handshakeInitEval_isPanic_false F K pops sops tree.entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape
  rw [hnoPanic]; simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp]
  have hcapV5 : cliHsInitiate_hints.frameSize + hsMcs m pops sops ≤ cap := by
    dsimp only [cliHsInitiate_hints, hsMcs]; dsimp only [handshakeInitStack] at hstack; omega
  apply Reaches.assert_pure (φ := cap ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hcapLeSp
  have hspGe : 7408 ≤ rb.sp.toNat := by dsimp only [cliHsInitiate_hints] at hcapV5; omega
  have hAbiCall := hAbiV5 rb cap hsp hcapV5
  refine Reaches.conseq ?_ ?_ hAbiCall
  · dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpecWithSp, v4Spec, outerPre, expectedArgs,
      ProofLib.Arm64.V4.readCallConvArgs, cliHsInitiate_cc]
    refine Entails.trans (by
      rw [pers_dup ctx]; sep_perm :
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ _ ⊢
      ⌜rb.x8 = sretPtr ∧ rb.x0 = remotePtr ∧ rb.x1 = localPtr ∧
        rb.x2 = sessPtr ∧ rb.x3 = pl.atomAddr sessionStoreVtAtom.id ∧
        rb.x4 = idPtr ∧ rb.x5 = pl.atomAddr identityStoreVtAtom.id ∧
        rb.x6 = bundlePtr ∧ rb.x7 = 0#64 ∧
        sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
        remotePtr ≠ 0#64 ∧ remotePtr.toNat % 8 = 0 ∧ localPtr ≠ 0#64 ∧ localPtr.toNat % 8 = 0 ∧
        sessPtr ≠ 0#64 ∧ sessPtr.toNat % 8 = 0 ∧ idPtr ≠ 0#64 ∧ idPtr.toNat % 8 = 0 ∧ idPtr.toNat + 80 ≤ 2 ^ 64 ∧
        bundlePtr ≠ 0#64 ∧ bundlePtr.toNat % 8 = 0 ∧
        hops.initDom tree rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape ∧
        hops.initPhys ≤ physAvail ∧ hops.initSlots ≤ slotsAvail⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hrest⟩ => ?_
    have hArgsEq :
        [Val.int .w64 rb.x8, Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2,
         Val.int .w64 rb.x3, Val.int .w64 rb.x4, Val.int .w64 rb.x5, Val.int .w64 rb.x6,
         Val.int .w64 rb.x7] =
        List.map (Val.int .w64)
          [sretPtr, remotePtr, localPtr, sessPtr, pl.atomAddr sessionStoreVtAtom.id,
           idPtr, pl.atomAddr identityStoreVtAtom.id, bundlePtr, 0#64] := by
      rw [hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7]; rfl
    refine Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left hArgsEq (pure_sepConj_intro_left ⟨hspGe, hrest⟩ Entails.rfl)))))
  · intro pc'
    dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpecWithSp, v4Spec, outerPost]
    exact Entails.rfl

/-- End-to-end AAPCS64 contract for `libsignal_cli_handshake::initiate` at `handshakeInitDom`. -/
theorem handshake_initiate_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {abortP : SepProp} (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps) (abortEnv : SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr : BitVec 64)
    (dqR dqL dqB dqFs dqTape dqSp : Dfrac) (tree : FsTree)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (bundle : PreKeyBundleData) (tape : List (BitVec 8))
    (physAvail slotsAvail : Nat) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortP)
    (hdom : hops.initDom = handshakeInitDom F K pops sops := by rfl)
    (heval : hops.initEval = handshakeInitEval F K pops sops := by rfl)
    (hphys : handshakeInitPhys pops sops ≤ hops.initPhys := by omega)
    (hslots : handshakeInitSlots pops sops ≤ hops.initSlots := by omega)
    (hstack : handshakeInitStack m.mallocStackNeed m.freeStackNeed pops sops ≤ hops.hrmStack := by omega)
    (hinit : ctx ⊢ CliHandshakeInitCodeCtx pl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.symAddr handshakeInitiateSym) ctx
      (handshakeInitiateSpec m hops abortEnv sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
        dqR dqL dqB dqFs dqTape dqSp tree rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape physAvail slotsAvail) :=
  handshake_initiate_of_dom_ok m F K pops sops hops abortEnv sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
    dqR dqL dqB dqFs dqTape dqSp tree rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape physAvail slotsAvail
    hpl hctx hm hproto hs (fun _ _ _ _ _ _ _ _ _ _ h => hdom ▸ h) heval hphys hslots hstack hinit hmlkem

end LibsignalBinary.Proofs.Cli.HandshakeInitiate
