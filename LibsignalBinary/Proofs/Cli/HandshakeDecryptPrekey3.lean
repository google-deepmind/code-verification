/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64.V5 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.SmallClonePool1
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b2
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b
import GeneratedLean.CliAtoms

/-!
# `message_decrypt_prekey` Stage B Top Composition (ProofLib V5, `Cli.HandshakeDecryptPrekey3`)

Composes `HandshakeDecryptPrekey2.mdp_clone_session_from_b243`,
`HandshakeDecryptPrekey3a3.mdp_ver_mismatch_b302`, `HandshakeDecryptPrekey3a.mdp_try_decrypt_at_b296`,
`HandshakeDecryptPrekey3b2a.mdp_save_id_b563`, `HandshakeDecryptPrekey3b2.mdp_kpk_opk_b44`, and
`HandshakeDecryptPrekey3b.mdp_store_session_b54` into `mdp_stage_b_b243_gen` and `mdp_stage_b_b243`
(`b243 -> retPost []`, reclaiming `ab 0` to `ptsToUninit (ab 0) 0xc80` and establishing
`MdpClosureReadyPost`, while keeping `hprev_loop` at `b307` parameterized for `prev ≠ []`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3

open Arm64 (FsPath FsEntry FsTree)
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit fsTreeOwn emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left
  pure_sepConj_intro_left sepExists_intro)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (AllocaId Val)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord ProtoSessionData
  RustVecU8Own SessionRecordRawOwn)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (decimalBytes addressTextBytes CliAddressOwn
  PreKeySignalMessageOwn DirOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey curveKeyPairDecode)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (kemKeyPairOpt isSameAccountBool)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (dirUpsert DirValidRead dirGetOpt
  baseKeysSuffixBytes identitiesDirBytes oneTimePreKeysDirBytes oneTimeKyberDirBytes
  lastResortKyberDirBytes evalLoadSession evalPeerIdentity evalGetSignedPreKey evalGetPreKey
  evalGetKyberPreKey evalGetIdentityKeyPair evalGetLocalRegId evalMarkKyberUsed)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS)
open LibsignalBinary.Proofs.Cli.RatchetDefs (SessionStructureCloneBounded
  amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost
  mallocPhysCost_le_linear mallocSlotsCost_le_const)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (TryDecryptWithStateBounded
  evalTryDecryptWithState tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  SessionTargetReady handshakeProcessPrekeyEval handshakeDecPrekeyEval
  dirGetOpt_opk_nonempty_of_evalGetPreKey
  tryDecryptPhysCost_le_linear tryDecryptSlotsCost_le_const)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter (MdpWakerCtxOwn MdpEnvOwn MdpClosureReadyPost)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpArgs MdpArgsValid MdpEnv MdpHab mdpWpBlock
  forget_ptsTo_len u_reclaim8 u_merge)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (HandshakeSmallPool MdpArgsBlock MdpPostCloneStackOwn)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b (u_reclaim4 u_reclaim16)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2 (mdp_clone_session_from_b243)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 (MdpPkoValid SpeSliceOwn)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (uninit_merge_off)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a3 (mdp_ver_mismatch_b302)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a (mdp_try_decrypt_at_b296)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b2a (mdp_save_id_b563)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b2 (mdp_kpk_opk_b44)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b (mdp_store_session_b54)

/-! ## 1. Pure Stage-B Evaluator, Quantitative Budgets, & `b307` Loop State -/

/-- Pure Stage-B evaluator (`b243 -> return`) starting from `(prev, sd, kyberUsedOpt, opkUsedOpt)`. -/
@[expose] def mdpStageBEval
    (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chKpkOt chKpkLr chOpk chSess : DirChanges) (tape : List (BitVec 8))
    (prev : List (List (BitVec 8))) (sd : ProtoSessionData)
    (kyberUsedOpt : Option (BitVec 32 × BitVec 32)) (opkUsedOpt : Option (BitVec 32)) :
    HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges × DirChanges × DirChanges × DirChanges) :=
  let sessVer : BitVec 32 := if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion
  if sessVer != pm.message.messageVersion.zeroExtend 32 then .err
  else match evalTryDecryptWithState F K pops sd pm.message .preKey
      rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape with
    | .panic => .panic | .err => .err
    | .ok (pt, sd'') =>
      let chPeers' := dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize
      let kpkStep : Option (DirChanges × DirChanges) := match kyberUsedOpt with
        | none => some (chKpkOt, chKpkLr)
        | some (kpkId, spkId) =>
          let (ok, ot', lr') := evalMarkKyberUsed entries chKpkOt chKpkLr kpkId spkId pm.baseKey
          if ok then some (ot', lr') else none
      match kpkStep with
      | none => .err
      | some (chKpkOt', chKpkLr') =>
        let chOpk' := match opkUsedOpt with
          | none => chOpk | some opkId => dirUpsert chOpk (decimalBytes opkId.toNat) []
        match sops.sessEnc prev (some sd'') with
        | none => .err
        | some serBs => .ok (pt, chIdOwn, chPeers', chKpkOt', chKpkLr', chOpk',
            dirUpsert chSess (addressTextBytes rName rDev) serBs)

theorem handshakeDecPrekeyEval_eq_mdpStageBEval
    (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges) (tape : List (BitVec 8))
    {loadOpt : Option (List (List (BitVec 8)) × Option ProtoSessionData)} {prev : List (List (BitVec 8))} {sd : ProtoSessionData}
    {kyberUsedOpt : Option (BitVec 32 × BitVec 32)} {opkUsedOpt : Option (BitVec 32)}
    (hload : evalLoadSession sops.sessDec entries chSess rName rDev = some loadOpt)
    (hpp : handshakeProcessPrekeyEval pops entries pm rName lName chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk
      (match loadOpt with | none => none | some (_p, c) => c) = some (prev, sd, kyberUsedOpt, opkUsedOpt)) :
    handshakeDecPrekeyEval F K pops sops entries pm rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape =
    mdpStageBEval F K pops sops entries pm rName rDev lName lDev chIdOwn chIdPeers chKpkOt chKpkLr chOpk chSess tape prev sd kyberUsedOpt opkUsedOpt := by
  rcases loadOpt with _ | ⟨_, _⟩ <;> (unfold handshakeDecPrekeyEval mdpStageBEval; rw [hload]; dsimp only at hpp ⊢; rw [hpp]; dsimp only)
  all_goals
    cases ((if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) != pm.message.messageVersion.zeroExtend 32)
    on_goal 2 => rfl
    on_goal 1 =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases evalTryDecryptWithState F K pops sd pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape with
      | panic => rfl
      | err => rfl
      | ok p =>
        rcases p with ⟨_, sd''⟩; dsimp only; cases kyberUsedOpt with
        | none => dsimp only; cases sops.sessEnc prev (some sd'') <;> cases opkUsedOpt <;> rfl
        | some kp =>
          rcases kp with ⟨kpkId, spkId⟩; dsimp only
          rcases evalMarkKyberUsed entries chKpkOt chKpkLr kpkId spkId pm.baseKey with ⟨okK, _, _⟩
          cases okK; · rfl
          · dsimp only; cases sops.sessEnc prev (some sd'') <;> cases opkUsedOpt <;> rfl

/-- Exact physical-byte budget consumed by Stage B (`b243 -> return`). -/
@[expose] def mdpStageBPhys (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (sd : ProtoSessionData) (ctLen : Nat) : Nat :=
  SMALL_POOL_ENTRY_PHYS + amortizedSessionClonePhysCost sd + tryDecryptPhysCost pops ctLen + pops.callPhys +
  mallocPhysCost 17 + 3 * mallocPhysCost 32 + mallocPhysCost 16 + sops.sessPollPhys + sops.keyPollPhys + 2 * sops.pollPhys

/-- Exact allocator-slot budget consumed by Stage B (`b243 -> return`). -/
@[expose] def mdpStageBSlots (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (sd : ProtoSessionData) (ctLen : Nat) : Nat :=
  SMALL_POOL_ENTRY_SLOTS + amortizedSessionCloneSlotsCost sd + tryDecryptSlotsCost pops ctLen + pops.callSlots +
  mallocSlotsCost 17 + 3 * mallocSlotsCost 32 + mallocSlotsCost 16 + sops.sessPollSlots + sops.keyPollSlots + 2 * sops.pollSlots

/-- Stack headroom required by Stage B. -/
@[expose] def mdpStageBStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  432 + tryDecryptStackNeed m pops + pops.callStack + sops.pollStack + m.mallocStackNeed + m.freeStackNeed

theorem mdpStageBPhys_le (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (sd : ProtoSessionData) {ctLen serLen : Nat}
    (hcl : amortizedSessionClonePhysCost sd ≤ 33554432) (hct : ctLen ≤ serLen + 4096) :
    mdpStageBPhys pops sops sd ctLen ≤ 45504096 + pops.consumeMkPhys + pops.spqrRecvPhys + 8 * pops.callPhys +
      sops.sessPollPhys + sops.keyPollPhys + 2 * sops.pollPhys + serLen := by
  unfold mdpStageBPhys; rw [show SMALL_POOL_ENTRY_PHYS = 295168 from rfl]
  have _ := tryDecryptPhysCost_le_linear pops ctLen; have _ := mallocPhysCost_le_linear 17
  have _ := mallocPhysCost_le_linear 32; have _ := mallocPhysCost_le_linear 16; omega

theorem mdpStageBSlots_le (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (sd : ProtoSessionData) (ctLen : Nat)
    (hcl : amortizedSessionCloneSlotsCost sd ≤ 16384) :
    mdpStageBSlots pops sops sd ctLen ≤ 17680 + pops.consumeMkSlots + pops.spqrRecvSlots + 8 * pops.callSlots +
      sops.sessPollSlots + sops.keyPollSlots + 2 * sops.pollSlots := by
  unfold mdpStageBSlots; rw [show SMALL_POOL_ENTRY_SLOTS = 112 from rfl]
  have _ := tryDecryptSlotsCost_le_const pops ctLen; have _ := mallocSlotsCost_le_const 17
  have _ := mallocSlotsCost_le_const 32; have _ := mallocSlotsCost_le_const 16; omega

/-- Pure Stage-B domain hypothesis bundle (no version-match restriction; `v0.92.0 FsTree`). -/
@[expose] def MdpStageBDom (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (a : MdpArgs) (tree : FsTree) (pm : PreKeySignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdPeers chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (sd : ProtoSessionData) (kyberUsedOpt : Option (BitVec 32 × BitVec 32))
    (opkUsedOpt : Option (BitVec 32)) (pko20 : List (BitVec 8)) : Prop :=
  MdpArgsValid a ∧ a.identityStorePtr.toNat + 80 ≤ 2 ^ 64 ∧ a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64 ∧
  rName.length ≤ 8180 ∧ chIdPeers.length ≤ 64 ∧ chSess.length ≤ 64 ∧
  DirValidRead tree identitiesDirBytes chIdPeers rName ∧ (∃ peerOpt, evalPeerIdentity tree.entries chIdPeers rName = some peerOpt) ∧
  SessionStructureCloneBounded sd ∧ TryDecryptWithStateBounded F K pops sd pm.message rName lName tape ∧
  pops.tryDecryptPred sd pm.message .preKey rName rDev lName lDev tape ∧
  pops.allowSetSessionState ∧
  MdpPkoValid kyberUsedOpt opkUsedOpt pko20 ∧ (kyberUsedOpt = none → opkUsedOpt = none) ∧
  (∀ kpkId spkId, kyberUsedOpt = some (kpkId, spkId) →
    chKpkOt.length ≤ 64 ∧ chKpkLr.length ≤ 64 ∧
    DirValidRead tree oneTimeKyberDirBytes chKpkOt (decimalBytes kpkId.toNat) ∧
    DirValidRead tree lastResortKyberDirBytes chKpkLr (decimalBytes kpkId.toNat ++ baseKeysSuffixBytes)) ∧
  (∀ kpkId spkId opkId, kyberUsedOpt = some (kpkId, spkId) → opkUsedOpt = some opkId →
    chOpk.length ≤ 64 ∧
    DirValidRead tree oneTimePreKeysDirBytes chOpk (decimalBytes opkId.toNat) ∧
    (∃ b rest, dirGetOpt tree.entries oneTimePreKeysDirBytes chOpk (decimalBytes opkId.toNat) = some (b :: rest)))

theorem mdpStageBDom_of_processPrekeyEval {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {a : MdpArgs} {tree : FsTree} {pm : PreKeySignalMessage}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges} {tape : List (BitVec 8)}
    {curr : Option ProtoSessionData} {prev : List (List (BitVec 8))} {sd : ProtoSessionData}
    {kyberUsedOpt : Option (BitVec 32 × BitVec 32)} {opkUsedOpt : Option (BitVec 32)} {pko20 : List (BitVec 8)}
    (ha : MdpArgsValid a) (hid_80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hkpk_80 : a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64) (hrn_len : rName.length ≤ 8180)
    (hch_peers : chIdPeers.length ≤ 64) (hch_kpk_ot : chKpkOt.length ≤ 64) (hch_kpk_lr : chKpkLr.length ≤ 64)
    (hch_opk : chOpk.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hv_peers : DirValidRead tree identitiesDirBytes chIdPeers rName)
    (hv_opk : ∀ opkId, pm.preKeyId = some opkId → DirValidRead tree oneTimePreKeysDirBytes chOpk (decimalBytes opkId.toNat))
    (hv_kpk : ∀ kp, pm.kyberPayload = some kp →
      DirValidRead tree oneTimeKyberDirBytes chKpkOt (decimalBytes kp.preKeyId.toNat) ∧
      DirValidRead tree lastResortKyberDirBytes chKpkLr (decimalBytes kp.preKeyId.toNat ++ baseKeysSuffixBytes))
    (hready : SessionTargetReady F K pops sd pm rName rDev lName lDev tape) (hpko : MdpPkoValid kyberUsedOpt opkUsedOpt pko20)
    (hpp : handshakeProcessPrekeyEval pops tree.entries pm rName lName chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr =
      some (prev, sd, kyberUsedOpt, opkUsedOpt)) :
    MdpStageBDom F K pops a tree pm rName rDev lName lDev chIdPeers chKpkOt chKpkLr chOpk chSess tape sd kyberUsedOpt opkUsedOpt pko20 := by
  unfold handshakeProcessPrekeyEval at hpp
  cases hpeer : evalPeerIdentity tree.entries chIdPeers rName with
  | none => rw [hpeer] at hpp; cases hpp
  | some peerOpt =>
    rw [hpeer] at hpp; dsimp only at hpp
    have hpeer_witness : ∃ peerOpt0, evalPeerIdentity tree.entries chIdPeers rName = some peerOpt0 := ⟨peerOpt, hpeer⟩
    rcases peerOpt with _ | known
    on_goal 1 => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpp
    on_goal 2 =>
      dsimp only at hpp; cases hkn : (known == pm.identityKey)
      on_goal 1 => simp only [hkn, Bool.not_false, ↓reduceIte, reduceCtorEq] at hpp
      on_goal 1 => simp only [hkn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpp
    all_goals
      cases hprom : pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize with
      | none => rw [hprom] at hpp; cases hpp
      | some trip =>
        rcases trip with ⟨matched, prev', curr'⟩; rw [hprom] at hpp
        cases matched with
        | true =>
          dsimp only at hpp; cases curr' with | none => cases hpp | some sd0 =>
            dsimp only at hpp
            cases hrem : (if sd0.remoteIdentityPublic.isEmpty then Except.ok none
                else (decodeIdentityKey sd0.remoteIdentityPublic).map some) with
            | error _ => rw [hrem] at hpp; cases hpp
            | ok optIk =>
              rw [hrem] at hpp; cases optIk with | none => cases hpp | some remIk =>
                dsimp only at hpp; cases hik : (pm.identityKey.publicKey == remIk.publicKey) with
                | false => rw [hik] at hpp; cases hpp
                | true =>
                  rw [hik] at hpp; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hpp
                  rcases hpp with ⟨rfl, rfl, rfl, rfl⟩
                  refine ⟨ha, hid_80, hkpk_80, hrn_len, hch_peers, hch_sess, hv_peers, hpeer_witness,
                    hready.1, hready.2.2.2.2.1, hready.2.2.2.2.2.1, hready.2.2.2.2.2.2.1, hpko, fun _ => rfl, ?_, ?_⟩
                  · intro _ _ h; cases h
                  · intro _ _ _ h _; cases h
        | false =>
          dsimp only at hpp
          cases hm3 : (pm.messageVersion == 3#8) with | true => rw [hm3] at hpp; cases hpp | false =>
            rw [hm3] at hpp; simp only [Bool.false_eq_true, ↓reduceIte] at hpp
            cases hspk : evalGetSignedPreKey tree.entries chSpk pm.signedPreKeyId with | none => rw [hspk] at hpp; cases hpp | some spkRec =>
              rw [hspk] at hpp; dsimp only at hpp
              cases hckp : curveKeyPairDecode spkRec.publicKey spkRec.privateKey with
              | error _ => rw [hckp] at hpp; cases hpp
              | ok ourSpkKp =>
                rw [hckp] at hpp; dsimp only at hpp; cases hkp : pm.kyberPayload with
                | none => rw [hkp] at hpp; cases hpp
                | some kp =>
                  rw [hkp] at hpp; dsimp only at hpp
                  cases hkpk : evalGetKyberPreKey tree.entries chKpkOt chKpkLr kp.preKeyId with
                  | none => rw [hkpk] at hpp; cases hpp
                  | some kpkRec =>
                    rw [hkpk] at hpp; dsimp only at hpp
                    cases hkem : kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey with
                    | none => rw [hkem] at hpp; cases hpp
                    | some kemPair =>
                      rcases kemPair with ⟨kpkPub, kpkSec⟩; rw [hkem] at hpp; dsimp only at hpp
                      have hkpk_out : ∀ kpkId spkId, some (kp.preKeyId, pm.signedPreKeyId) = some (kpkId, spkId) →
                          chKpkOt.length ≤ 64 ∧ chKpkLr.length ≤ 64 ∧
                          DirValidRead tree oneTimeKyberDirBytes chKpkOt (decimalBytes kpkId.toNat) ∧
                          DirValidRead tree lastResortKyberDirBytes chKpkLr (decimalBytes kpkId.toNat ++ baseKeysSuffixBytes) := by
                        intro kpkId spkId hs2; injection hs2 with hp2; rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
                        exact ⟨hch_kpk_ot, hch_kpk_lr, (hv_kpk kp hkp).1, (hv_kpk kp hkp).2⟩
                      cases hopk_id : pm.preKeyId with
                      | none =>
                        rw [hopk_id] at hpp; dsimp only at hpp
                        cases hidkp : evalGetIdentityKeyPair tree.entries chIdOwn with | none => rw [hidkp] at hpp; cases hpp | some idPair =>
                          rcases idPair with ⟨ourIk, ourIdSk⟩; rw [hidkp] at hpp; dsimp only at hpp
                          cases hbob : pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec kp.ciphertext none (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp with
                          | error _ => rw [hbob] at hpp; cases hpp
                          | ok _ =>
                            rw [hbob] at hpp; dsimp only at hpp
                            cases hreg : evalGetLocalRegId tree.entries chIdOwn with | none => rw [hreg] at hpp; cases hpp | some _ =>
                              rw [hreg] at hpp; simp only [Option.some.injEq, Prod.mk.injEq] at hpp; rcases hpp with ⟨rfl, rfl, rfl, rfl⟩
                              refine ⟨ha, hid_80, hkpk_80, hrn_len, hch_peers, hch_sess, hv_peers, hpeer_witness, hready.1,
                                hready.2.2.2.2.1, hready.2.2.2.2.2.1, hready.2.2.2.2.2.2.1, hpko, ?_, hkpk_out, ?_⟩
                              · intro h; cases h
                              · intro _ _ _ _ h; cases h
                      | some opkId =>
                        rw [hopk_id] at hpp; dsimp only at hpp
                        cases hgpk : evalGetPreKey tree.entries chOpk opkId with | none => rw [hgpk] at hpp; cases hpp | some opkRec =>
                          rw [hgpk] at hpp; dsimp only at hpp
                          cases hdec : curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey with
                          | error _ => rw [hdec] at hpp; cases hpp
                          | ok opkKp =>
                            rw [hdec] at hpp; dsimp only [Except.toOption, Option.map] at hpp
                            cases hidkp : evalGetIdentityKeyPair tree.entries chIdOwn with | none => rw [hidkp] at hpp; cases hpp | some idPair =>
                              rcases idPair with ⟨ourIk, ourIdSk⟩; rw [hidkp] at hpp; dsimp only at hpp
                              cases hbob : pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec kp.ciphertext (some opkKp) (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp with
                              | error _ => rw [hbob] at hpp; cases hpp
                              | ok _ =>
                                rw [hbob] at hpp; dsimp only at hpp
                                cases hreg : evalGetLocalRegId tree.entries chIdOwn with | none => rw [hreg] at hpp; cases hpp | some _ =>
                                  rw [hreg] at hpp; simp only [Option.some.injEq, Prod.mk.injEq] at hpp; rcases hpp with ⟨rfl, rfl, rfl, rfl⟩
                                  refine ⟨ha, hid_80, hkpk_80, hrn_len, hch_peers, hch_sess, hv_peers, hpeer_witness,
                                    hready.1, hready.2.2.2.2.1, hready.2.2.2.2.2.1, hready.2.2.2.2.2.2.1, hpko, ?_, hkpk_out, ?_⟩
                                  · intro h; cases h
                                  · intro _ _ oid _ ho; injection ho with ho'; subst ho'
                                    exact ⟨hch_opk, hv_opk opkId hopk_id, dirGetOpt_opk_nonempty_of_evalGetPreKey hgpk⟩

/-- Spatial precondition at `b243` entering Stage B in ProofLib V5 (`ab 0` alloca + `FsTree`). -/
@[expose] def MdpStageBPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64) (a : MdpArgs) (pa sa : Nat) (nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac) (tree : FsTree)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (prev : List (List (BitVec 8))) (sd : ProtoSessionData)
    (pko20 : List (BitVec 8)) (ctx abortOpt : SepProp) : SepProp :=
  let spF := ab 0
  ctx ∗ ptsToUninit a.pollSretPtr 48 ∗
  ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
  SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ∗
  ptsToUninit (a.futPtr + 0x250#64) 8 ∗ ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
  ptsToUninit (a.futPtr + 0x26c#64) 20 ∗ ptsToUninit (a.futPtr + 0x280#64) 24 ∗
  ptsToUninit (a.futPtr + 0x298#64) 20 ∗ ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
  ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
  ptsToUninit spF 0xb0 ∗ ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
  ptsToUninit (spF + 0xb8#64) 0xbc8 ∗ MdpWakerCtxOwn a.cxPtr a.wakerVt ∗
  MdpEnvOwn m a.ctPtr a.remoteAddrPtr a.localAddrPtr a.sessionStorePtr a.identityStorePtr
    a.preKeyStorePtr a.signedPreKeyStorePtr a.kyberPreKeyStorePtr nextPtr
    dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape pa sa ∗
  abortOpt

/-- Spatial precondition at `b307` entering the archived-sessions loop (`prev ≠ []` on `sessVer != msgVer`). -/
@[expose] def MdpPrevLoopB307Pre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64) (a : MdpArgs)
    (errCap pa1 sa1 : Nat) (errBuf nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac) (tree : FsTree)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (prev : List (List (BitVec 8))) (sd : ProtoSessionData)
    (pko20 : List (BitVec 8)) (ctx Extra : SepProp) : SepProp :=
  let spF := ab 0
  ctx ∗ ptsToUninit a.pollSretPtr 48 ∗
  ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
  SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ∗
  ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗ ptsTo (a.futPtr + 0x298#64) .full pko20 ∗
  ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
  ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
  ptsToU64 (spF + 0x60#64) .full a.remoteAddrPtr ∗ ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
  ptsToUninit (spF + 0x70#64) 0x18 ∗ ptsToU64 (spF + 0x88#64) .full a.localAddrPtr ∗
  ptsToUninit (spF + 0x90#64) 0x18 ∗ ptsToU64 (spF + 0xa8#64) .full a.ctPtr ∗
  ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗ ptsToU32 (spF + 0xb8#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
  ptsToUninit (spF + 0xbc#64) 4 ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToUninit (spF + 0xc8#64) 0x2e8 ∗
  ptsToU64 (spF + 0x3b0#64) .full a.remoteAddrPtr ∗ ptsToUninit (spF + 0x3b8#64) 4 ∗
  ptsToU8 (spF + 0x3bc#64) .full 3#8 ∗ ptsToUninit (spF + 0x3bd#64) 3 ∗
  ptsToU64 (spF + 0x3c0#64) .full (spF + 0x3bc#64) ∗ ptsToU64 (spF + 0x3c8#64) .full a.ctPtr ∗
  ptsToU64 (spF + 0x3d0#64) .full (spF + 0x3b0#64) ∗ ptsToU64 (spF + 0x3d8#64) .full (BitVec.ofNat 64 errCap) ∗
  ptsToU64 (spF + 0x3e0#64) .full errBuf ∗ ptsToU64 (spF + 0x3e8#64) .full 1#64 ∗
  ptsToU64 (spF + 0x3f0#64) .full vecNoneNicheWord ∗ ptsToUninit (spF + 0x3f8#64) 0x888 ∗
  SpeSliceOwn m.Block errBuf 1 ∗ ptsToUninit (errBuf + 48#64) (48 * (errCap - 1)) ∗
  m.Block errBuf (48 * errCap) ∗ MdpWakerCtxOwn a.cxPtr a.wakerVt ∗
  MdpEnvOwn m a.ctPtr a.remoteAddrPtr a.localAddrPtr a.sessionStorePtr a.identityStorePtr
    a.preKeyStorePtr a.signedPreKeyStorePtr a.kyberPreKeyStorePtr nextPtr
    dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape pa1 sa1 ∗
  Extra

/-- Post-poll spatial result matching `messageDecryptPrekeyClosureSpec.post` on `mdpStageBEval`. -/
@[expose] def MdpStageBReadyOut {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (a : MdpArgs) (pa sa : Nat) (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac) (tree : FsTree)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges) (tape : List (BitVec 8))
    (prev : List (List (BitVec 8))) (sd : ProtoSessionData)
    (kyberUsedOpt : Option (BitVec 32 × BitVec 32)) (opkUsedOpt : Option (BitVec 32)) : SepProp :=
  match mdpStageBEval F K pops sops tree.entries pm rName rDev lName lDev chIdOwn chIdPeers chKpkOt chKpkLr chOpk chSess tape prev sd kyberUsedOpt opkUsedOpt with
  | .panic => ⌜False⌝
  | .err =>
    ∃ₛ (pa' sa' : Nat) (c1 c2 c4 c5 c6 c7 : DirChanges) (np' : BitVec 64) (tp' : List (BitVec 8)),
      ⌜pa - mdpStageBPhys pops sops sd pm.message.ciphertext.length ≤ pa' ∧ sa - mdpStageBSlots pops sops sd pm.message.ciphertext.length ≤ sa'⌝ ∗
      MdpClosureReadyPost m a.pollSretPtr a.futPtr a.cxPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr a.sessionStorePtr a.identityStorePtr
        a.preKeyStorePtr a.signedPreKeyStorePtr a.kyberPreKeyStorePtr a.wakerVt np' dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs none
        rName rDev lName lDev c1 c2 chSpk c4 c5 c6 c7 tp' pa' sa'
  | .ok (pt, c1, c2, c4, c5, c6, c7) =>
    ∃ₛ (pa' sa' : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
      ⌜pa - mdpStageBPhys pops sops sd pm.message.ciphertext.length ≤ pa' ∧ sa - mdpStageBSlots pops sops sd pm.message.ciphertext.length ≤ sa'⌝ ∗
      MdpClosureReadyPost m a.pollSretPtr a.futPtr a.cxPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr a.sessionStorePtr a.identityStorePtr
        a.preKeyStorePtr a.signedPreKeyStorePtr a.kyberPreKeyStorePtr a.wakerVt np' dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs (some pt)
        rName rDev lName lDev c1 c2 chSpk c4 c5 c6 c7 tp' pa' sa'

/-- Callback obligation at `b307` for `prev ≠ []` on `sessVer != msgVer` in ProofLib V5. -/
@[expose] def MdpPrevLoopB307Ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) (pa sa : Nat) (nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac) (tree : FsTree)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges) (tape : List (BitVec 8))
    (prev : List (List (BitVec 8))) (sd : ProtoSessionData) (pko20 : List (BitVec 8)) (Extra : SepProp) : Prop :=
  ((if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) == pm.message.messageVersion.zeroExtend 32) = false → prev ≠ [] →
  ∀ (errCap pa1 sa1 : Nat) (errBuf : BitVec 64),
    0 < errCap → 48 * errCap < 2 ^ 63 → errBuf ≠ 0#64 → errBuf.toNat % 8 = 0 → errBuf.toNat + 48 * errCap ≤ 2 ^ 64 →
    pa - SMALL_POOL_ENTRY_PHYS - amortizedSessionClonePhysCost sd - pops.callPhys ≤ pa1 →
    sa - SMALL_POOL_ENTRY_SLOTS - amortizedSessionCloneSlotsCost sd - pops.callSlots ≤ sa1 →
    MdpPrevLoopB307Pre m ab a errCap pa1 sa1 errBuf nextPtr
      dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape prev sd pko20 ctx Extra ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 307
      [.int .w64 (BitVec.ofNat 64 prev.length), .int .w64 a.futPtr,
       .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0xc90#64)]

/-! ## 2. Frame & Budget Helpers -/

attribute [local irreducible] mallocPhysCost mallocSlotsCost SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS
  amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost tryDecryptPhysCost tryDecryptSlotsCost
  MdpWakerCtxOwn MdpArgsBlock SessionRecordRawOwn PreKeySignalMessageOwn CliAddressOwn DirOwn CoinsState CliHwStorageInv SpeSliceOwn

private theorem mdpStageB_clone_le {cPool cClone cTry cCall c17 c32 c16 cSess cKey cPoll pa : Nat}
    (h : cPool + cClone + cTry + cCall + c17 + 3 * c32 + c16 + cSess + cKey + 2 * cPoll ≤ pa) :
    cPool + cClone ≤ pa ∧ cCall + c17 ≤ pa - cPool - cClone ∧ cTry + cCall + c17 ≤ pa - cPool - cClone ∧
    (∀ {pa'}, (pa - cPool - cClone) - cCall - c17 ≤ pa' →
      pa - (cPool + cClone + cTry + cCall + c17 + 3 * c32 + c16 + cSess + cKey + 2 * cPoll) ≤ pa') ∧
    (∀ {pa'}, (pa - cPool - cClone) - cTry - cCall - c17 ≤ pa' →
      pa - (cPool + cClone + cTry + cCall + c17 + 3 * c32 + c16 + cSess + cKey + 2 * cPoll) ≤ pa') :=
  ⟨by omega, by omega, by omega, fun _ => by omega, fun _ => by omega⟩

private theorem mdpStageB_tail_le {cPool cClone cTry cCall c17 c32 c16 cSess cKey cPoll pa pa1 : Nat}
    (h : cPool + cClone + cTry + cCall + c17 + 3 * c32 + c16 + cSess + cKey + 2 * cPoll ≤ pa)
    (h1 : (pa - cPool - cClone) - cTry ≤ pa1) :
    c32 + cPoll ≤ pa1 ∧
    (∀ {pa2}, pa1 - c32 - cPoll ≤ pa2 →
      c32 + c16 + cKey + cPoll ≤ pa2 ∧
      (∀ {pa'}, pa2 - c32 - cKey ≤ pa' →
        pa - (cPool + cClone + cTry + cCall + c17 + 3 * c32 + c16 + cSess + cKey + 2 * cPoll) ≤ pa') ∧
      (∀ {pa3}, pa2 - c32 - c16 - cKey - cPoll ≤ pa3 →
        c32 + cSess ≤ pa3 ∧
        (∀ {pa'}, pa3 - c32 - cSess ≤ pa' →
          pa - (cPool + cClone + cTry + cCall + c17 + 3 * c32 + c16 + cSess + cKey + 2 * cPoll) ≤ pa'))) :=
  ⟨by omega, fun _ => ⟨by omega, fun _ => by omega, fun _ => ⟨by omega, fun _ => by omega⟩⟩⟩

private theorem u_reclaim1 (p : BitVec 64) (b : BitVec 8) :
    ptsToU8 p .full b ⊢ |==> ptsToUninit p 1 :=
  forget_ptsTo_len p [b] 1 rfl

private theorem reclaim_argsBlock (pl : LinkPlacement) (p : BitVec 64) (a : MdpArgs) :
    MdpArgsBlock pl p a ⊢ |==> ptsToUninit p 0x70 := by
  ipm enter as [h]
  ipm have [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13] consuming [h] by
    (by unfold MdpArgsBlock; exact Entails.rfl : MdpArgsBlock pl p a ⊢ _)
  ipm update u0 consuming [h0] by u_reclaim8 _ _
  ipm update u1 consuming [h1] by u_reclaim8 _ _
  ipm update u2 consuming [h2] by u_reclaim8 _ _
  ipm update u3 consuming [h3] by u_reclaim8 _ _
  ipm update u4 consuming [h4] by u_reclaim8 _ _
  ipm update u5 consuming [h5] by u_reclaim8 _ _
  ipm update u6 consuming [h6] by u_reclaim8 _ _
  ipm update u7 consuming [h7] by u_reclaim8 _ _
  ipm update u8 consuming [h8] by u_reclaim8 _ _
  ipm update u9 consuming [h9] by u_reclaim8 _ _
  ipm update u10 consuming [h10] by u_reclaim8 _ _
  ipm update u11 consuming [h11] by u_reclaim8 _ _
  ipm update u12 consuming [h12] by u_reclaim8 _ _
  ipm update u13 consuming [h13] by u_reclaim8 _ _
  ipm have m1 consuming [u0, u1] by u_merge (m := 8) (n := 8) (k := 16) rfl (by bv_solve)
  ipm have m2 consuming [m1, u2] by u_merge (m := 16) (n := 8) (k := 24) rfl (by bv_solve)
  ipm have m3 consuming [m2, u3] by u_merge (m := 24) (n := 8) (k := 32) rfl (by bv_solve)
  ipm have m4 consuming [m3, u4] by u_merge (m := 32) (n := 8) (k := 40) rfl (by bv_solve)
  ipm have m5 consuming [m4, u5] by u_merge (m := 40) (n := 8) (k := 48) rfl (by bv_solve)
  ipm have m6 consuming [m5, u6] by u_merge (m := 48) (n := 8) (k := 56) rfl (by bv_solve)
  ipm have m7 consuming [m6, u7] by u_merge (m := 56) (n := 8) (k := 64) rfl (by bv_solve)
  ipm have m8 consuming [m7, u8] by u_merge (m := 64) (n := 8) (k := 72) rfl (by bv_solve)
  ipm have m9 consuming [m8, u9] by u_merge (m := 72) (n := 8) (k := 80) rfl (by bv_solve)
  ipm have m10 consuming [m9, u10] by u_merge (m := 80) (n := 8) (k := 88) rfl (by bv_solve)
  ipm have m11 consuming [m10, u11] by u_merge (m := 88) (n := 8) (k := 96) rfl (by bv_solve)
  ipm have m12 consuming [m11, u12] by u_merge (m := 96) (n := 8) (k := 104) rfl (by bv_solve)
  ipm have m13 consuming [m12, u13] by u_merge (m := 104) (n := 8) (k := 0x70) rfl (by bv_solve)
  ipm exit; exact Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.bupd_intro _)

private theorem reclaim_fut_2c0 (pl : LinkPlacement) (a : MdpArgs) :
    (ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
     ptsToUninit (a.futPtr + 0xe0#64) 368 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗
     ptsToUninit (a.futPtr + 0x298#64) 0x28) ⊢ |==> ptsToUninit a.futPtr 0x2c0 := by
  ipm enter as [u0, ha, ue0, u250, u298]
  ipm update u70 consuming [ha] by reclaim_argsBlock pl (a.futPtr + 0x70#64) a
  ipm have m1 consuming [u0, u70] by u_merge (m := 0x70) (n := 0x70) (k := 0xe0) rfl (by bv_solve)
  ipm have m2 consuming [m1, ue0] by u_merge (m := 0xe0) (n := 368) (k := 0x250) rfl (by bv_solve)
  ipm have m3 consuming [m2, u250] by u_merge (m := 0x250) (n := 0x48) (k := 0x298) rfl (by bv_solve)
  ipm have m4 consuming [m3, u298] by u_merge (m := 0x298) (n := 0x28) (k := 0x2c0) rfl (by bv_solve)
  ipm exit; exact Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.bupd_intro _)

private theorem reclaim_fut_2c0_pko (pl : LinkPlacement) (a : MdpArgs) {pko20 : List (BitVec 8)}
    (hpko : pko20.length = 20) :
    (ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
     ptsToUninit (a.futPtr + 0xe0#64) 368 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗
     ptsTo (a.futPtr + 0x298#64) .full pko20 ∗ ptsToUninit (a.futPtr + 0x2ac#64) 20) ⊢
    |==> ptsToUninit a.futPtr 0x2c0 := by
  ipm enter as [u0, ha, ue0, u250, hp, u2ac]
  ipm update u298 consuming [hp] by forget_ptsTo_len (a.futPtr + 0x298#64) pko20 20 hpko
  ipm have u298_40 consuming [u298, u2ac] by
    u_merge (p := a.futPtr + 0x298#64) (q := a.futPtr + 0x2ac#64) (m := 20) (n := 20) (k := 0x28) rfl (by bv_solve)
  ipm update hall consuming [u0, ha, ue0, u250, u298_40] by reclaim_fut_2c0 pl a
  ipm exit; exact Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.bupd_intro _)

private theorem reclaim_ab0_common (spF : BitVec 64) (a : MdpArgs) (msgVer32 : BitVec 32)
    {tail40 : List (BitVec 8)} (ht40 : tail40.length = 40) :
    (ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
     ptsToU64 (spF + 0x60#64) .full a.remoteAddrPtr ∗ ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
     ptsToUninit (spF + 0x70#64) 0x18 ∗ ptsToU64 (spF + 0x88#64) .full a.localAddrPtr ∗
     ptsToUninit (spF + 0x90#64) 0x18 ∗ ptsToU64 (spF + 0xa8#64) .full a.ctPtr ∗
     ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗ ptsToU32 (spF + 0xb8#64) .full msgVer32 ∗
     ptsToUninit (spF + 0xbc#64) 4 ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
     ptsToUninit (spF + 0xc8#64) 0x2b8 ∗
     ptsTo (spF + 0x380#64) .full (tail40.drop 4) ∗
     ptsToUninit (spF + 0x3a4#64) 12 ∗
     ptsToU64 (spF + 0x3b0#64) .full a.remoteAddrPtr ∗ ptsToUninit (spF + 0x3b8#64) 4 ∗
     ptsToU8 (spF + 0x3bc#64) .full 3#8 ∗ ptsToUninit (spF + 0x3bd#64) 3 ∗
     ptsToU64 (spF + 0x3c0#64) .full (spF + 0x3bc#64) ∗ ptsToU64 (spF + 0x3c8#64) .full a.ctPtr ∗
     ptsToU64 (spF + 0x3d0#64) .full (spF + 0x3b0#64) ∗ ptsToUninit (spF + 0x3d8#64) 0x8a8) ⊢
    |==> ptsToUninit spF 0xc80 := by
  ipm enter as [u00, h58, h60, h68, u70, h88, u90, ha8, hb0, hb8, ubc, hc0, uc8, h380, u3a4,
    h3b0, u3b8, h3bc, u3bd, h3c0, h3c8, h3d0, u3d8]
  ipm update u58 consuming [h58] by u_reclaim8 _ _
  ipm update u60 consuming [h60] by u_reclaim8 _ _
  ipm update u68 consuming [h68] by u_reclaim8 _ _
  ipm update u88 consuming [h88] by u_reclaim8 _ _
  ipm update ua8 consuming [ha8] by u_reclaim8 _ _
  ipm update ub0 consuming [hb0] by u_reclaim8 _ _
  ipm update ub8 consuming [hb8] by u_reclaim4 _ _
  ipm update uc0 consuming [hc0] by u_reclaim8 _ _
  ipm update u380 consuming [h380] by forget_ptsTo_len (spF + 0x380#64) (tail40.drop 4) 36 (by simp [ht40])
  ipm update u3b0 consuming [h3b0] by u_reclaim8 _ _
  ipm update u3bc consuming [h3bc] by u_reclaim1 _ _
  ipm update u3c0 consuming [h3c0] by u_reclaim8 _ _
  ipm update u3c8 consuming [h3c8] by u_reclaim8 _ _
  ipm update u3d0 consuming [h3d0] by u_reclaim8 _ _
  ipm have m1 consuming [u00, u58] by u_merge (m := 0x58) (n := 8) (k := 0x60) rfl (by bv_solve)
  ipm have m2 consuming [m1, u60] by u_merge (m := 0x60) (n := 8) (k := 0x68) rfl (by bv_solve)
  ipm have m3 consuming [m2, u68] by u_merge (m := 0x68) (n := 8) (k := 0x70) rfl (by bv_solve)
  ipm have m4 consuming [m3, u70] by u_merge (m := 0x70) (n := 0x18) (k := 0x88) rfl (by bv_solve)
  ipm have m5 consuming [m4, u88] by u_merge (m := 0x88) (n := 8) (k := 0x90) rfl (by bv_solve)
  ipm have m6 consuming [m5, u90] by u_merge (m := 0x90) (n := 0x18) (k := 0xa8) rfl (by bv_solve)
  ipm have m7 consuming [m6, ua8] by u_merge (m := 0xa8) (n := 8) (k := 0xb0) rfl (by bv_solve)
  ipm have m8 consuming [m7, ub0] by u_merge (m := 0xb0) (n := 8) (k := 0xb8) rfl (by bv_solve)
  ipm have m9 consuming [m8, ub8] by u_merge (m := 0xb8) (n := 4) (k := 0xbc) rfl (by bv_solve)
  ipm have m10 consuming [m9, ubc] by u_merge (m := 0xbc) (n := 4) (k := 0xc0) rfl (by bv_solve)
  ipm have m11 consuming [m10, uc0] by u_merge (m := 0xc0) (n := 8) (k := 0xc8) rfl (by bv_solve)
  ipm have m12 consuming [m11, uc8] by u_merge (m := 0xc8) (n := 0x2b8) (k := 0x380) rfl (by bv_solve)
  ipm have m13 consuming [m12, u380] by u_merge (m := 0x380) (n := 36) (k := 0x3a4) rfl (by bv_solve)
  ipm have m14 consuming [m13, u3a4] by u_merge (m := 0x3a4) (n := 12) (k := 0x3b0) rfl (by bv_solve)
  ipm have m15 consuming [m14, u3b0] by u_merge (m := 0x3b0) (n := 8) (k := 0x3b8) rfl (by bv_solve)
  ipm have m16 consuming [m15, u3b8] by u_merge (m := 0x3b8) (n := 4) (k := 0x3bc) rfl (by bv_solve)
  ipm have m17 consuming [m16, u3bc] by u_merge (m := 0x3bc) (n := 1) (k := 0x3bd) rfl (by bv_solve)
  ipm have m18 consuming [m17, u3bd] by u_merge (m := 0x3bd) (n := 3) (k := 0x3c0) rfl (by bv_solve)
  ipm have m19 consuming [m18, u3c0] by u_merge (m := 0x3c0) (n := 8) (k := 0x3c8) rfl (by bv_solve)
  ipm have m20 consuming [m19, u3c8] by u_merge (m := 0x3c8) (n := 8) (k := 0x3d0) rfl (by bv_solve)
  ipm have m21 consuming [m20, u3d0] by u_merge (m := 0x3d0) (n := 8) (k := 0x3d8) rfl (by bv_solve)
  ipm have m22 consuming [m21, u3d8] by u_merge (m := 0x3d8) (n := 0x8a8) (k := 0xc80) rfl (by bv_solve)
  ipm exit; exact Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.bupd_intro _)

private theorem split_uc8_for_3a3 (spF : BitVec 64) :
    ptsToUninit (spF + 0xc8#64) 0x2e8 =
      (ptsToUninit (spF + 0xc8#64) 0x198 ∗ ptsToUninit (spF + 0x260#64) 20 ∗
       ptsToUninit (spF + 0x274#64) 12 ∗ ptsToUninit (spF + 0x280#64) 48 ∗
       ptsToUninit (spF + 0x2b0#64) 0xd0 ∗ ptsToUninit (spF + 0x380#64) 36 ∗
       ptsToUninit (spF + 0x3a4#64) 12) := by
  rw [← uninit_merge_off spF 0xc8 0x198 0x150 0x260 0x2e8,
      ← uninit_merge_off spF 0x260 20 0x13c 0x274 0x150,
      ← uninit_merge_off spF 0x274 12 0x130 0x280 0x13c,
      ← uninit_merge_off spF 0x280 48 0x100 0x2b0 0x130,
      ← uninit_merge_off spF 0x2b0 0xd0 48 0x380 0x100,
      ← uninit_merge_off spF 0x380 36 12 0x3a4 48]

private theorem merge_uc8_2b8 (spF : BitVec 64) :
    (ptsToUninit (spF + 0xc8#64) 0x198 ∗ ptsToUninit (spF + 0x260#64) 20 ∗
     ptsToUninit (spF + 0x274#64) 12 ∗ ptsToUninit (spF + 0x280#64) 48 ∗
     ptsToUninit (spF + 0x2b0#64) 0xd0) = ptsToUninit (spF + 0xc8#64) 0x2b8 := by
  rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc,
      uninit_merge_off spF 0xc8 0x198 20 0x260 0x1ac,
      uninit_merge_off spF 0xc8 0x1ac 12 0x274 0x1b8,
      uninit_merge_off spF 0xc8 0x1b8 48 0x280 0x1e8,
      uninit_merge_off spF 0xc8 0x1e8 0xd0 0x2b0 0x2b8]

private theorem split_u2b0_for_3b (spF : BitVec 64) :
    ptsToUninit (spF + 0x2b0#64) 0xd0 =
      (ptsToUninit (spF + 0x2b0#64) 16 ∗ ptsToUninit (spF + 0x2c0#64) 36 ∗
       ptsToUninit (spF + 0x2e4#64) 12 ∗ ptsToUninit (spF + 0x2f0#64) 36 ∗
       ptsToUninit (spF + 0x314#64) 12 ∗ ptsToUninit (spF + 0x320#64) 36 ∗
       ptsToUninit (spF + 0x344#64) 12 ∗ ptsToUninit (spF + 0x350#64) 36 ∗
       ptsToUninit (spF + 0x374#64) 12) := by
  rw [← uninit_merge_off spF 0x2b0 16 0xc0 0x2c0 0xd0,
      ← uninit_merge_off spF 0x2c0 36 0x9c 0x2e4 0xc0,
      ← uninit_merge_off spF 0x2e4 12 0x90 0x2f0 0x9c,
      ← uninit_merge_off spF 0x2f0 36 0x6c 0x314 0x90,
      ← uninit_merge_off spF 0x314 12 0x60 0x320 0x6c,
      ← uninit_merge_off spF 0x320 36 0x3c 0x344 0x60,
      ← uninit_merge_off spF 0x344 12 0x30 0x350 0x3c,
      ← uninit_merge_off spF 0x350 36 12 0x374 0x30]

private theorem split_u3f0_for_3a (spF : BitVec 64) :
    ptsToUninit (spF + 0x3f0#64) 0x6b0 =
      (ptsToUninit (spF + 0x3f0#64) 344 ∗ ptsToUninit (spF + 0x548#64) 0x3f8 ∗
       ptsToUninit (spF + 0x940#64) 48 ∗ ptsToUninit (spF + 0x970#64) 0x130) := by
  rw [← uninit_merge_off spF 0x3f0 344 0x558 0x548 0x6b0,
      ← uninit_merge_off spF 0x548 0x3f8 0x160 0x940 0x558,
      ← uninit_merge_off spF 0x940 48 0x130 0x970 0x160]

private theorem merge_u3d8_8a8_of_3a (spF : BitVec 64) :
    (ptsToUninit (spF + 0x3d8#64) 24 ∗ ptsToUninit (spF + 0x3f0#64) 344 ∗
     ptsToUninit (spF + 0x548#64) 0x3f8 ∗ ptsToUninit (spF + 0x940#64) 48 ∗
     ptsToUninit (spF + 0x970#64) 0x130 ∗ ptsToUninit (spF + 0xaa0#64) 344 ∗
     ptsToUninit (spF + 0xbf8#64) 0x88) = ptsToUninit (spF + 0x3d8#64) 0x8a8 := by
  rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc,
      uninit_merge_off spF 0x3d8 24 344 0x3f0 0x170,
      uninit_merge_off spF 0x3d8 0x170 0x3f8 0x548 0x568,
      uninit_merge_off spF 0x3d8 0x568 48 0x940 0x598,
      uninit_merge_off spF 0x3d8 0x598 0x130 0x970 0x6c8,
      uninit_merge_off spF 0x3d8 0x6c8 344 0xaa0 0x820,
      uninit_merge_off spF 0x3d8 0x820 0x88 0xbf8 0x8a8]

private theorem split_u2c1_for_3b (futPtr : BitVec 64) :
    ptsToUninit (futPtr + 0x2c1#64) 0x517 =
      (ptsToUninit (futPtr + 0x2c1#64) 7 ∗ ptsToUninit (futPtr + 0x2c8#64) 16 ∗
       ptsToUninit (futPtr + 0x2d8#64) 0x500) := by
  rw [← uninit_merge_off futPtr 0x2c1 7 0x510 0x2c8 0x517,
      ← uninit_merge_off futPtr 0x2c8 16 0x500 0x2d8 0x510]

/-! ## 3. General & `MdpClosureReadyPost` Stage-B Composition (`b243 -> retPost []`) -/

private theorem mdpWpBlock_frame_false_l {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {blk : ProofLib.V4.BlockId} {args : List Val} (R : SepProp) :
    R ∗ mdpWpBlock pl ctx m pops sops ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) blk args ⊢
      mdpWpBlock pl ctx m pops sops ab retPost tailPost blk args := by
  dsimp only [mdpWpBlock]
  refine Entails.trans (ProofLib.Arm64.V5.wpBlockTerm_frame R
    (hSys := by intro R' nr a' k'; dsimp only [ProofLib.Core.V5.progArch, ProofLib.Core.V5.midArch]; exact ProofLib.Arm64.V5.arm64WpSyscall_frame_l _ _ _ R' nr a' k')) ?_
  exact ProofLib.Arm64.V5.wpBlockTerm_mono_sep
    (fun _ => by ipm enter as [_, hf]; ipm have pure hf' from hyp hf; exact False.elim hf')
    (fun _ => by ipm enter as [_, hf]; ipm have pure hf' from hyp hf; exact False.elim hf')

set_option maxHeartbeats 1200000 in
/-- General Stage-B composition (`b243 -> retPost []`) in ProofLib V5, parameterized by `Out` and `hprev_loop`. -/
theorem mdp_stage_b_b243_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortEnv abortPre Extra Out : SepProp}
    (E : MdpEnv ctx m F K pops sops abortPre) (hpool : HandshakeSmallPool onExit pl ctx m)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp) [AtomSep.IPM.ElimBupd (retPost [])]
    (a : MdpArgs) {pa sa : Nat} {nextPtr v21 v22 : BitVec 64}
    {dqCt dqR dqL dqSpk dqFs dqTape : Dfrac} {tree : FsTree}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges}
    {tape : List (BitVec 8)} {prev : List (List (BitVec 8))} {sd : ProtoSessionData}
    {kyberUsedOpt : Option (BitVec 32 × BitVec 32)} {opkUsedOpt : Option (BitVec 32)} {pko20 : List (BitVec 8)}
    (hdom : MdpStageBDom F K pops a tree pm rName rDev lName lDev chIdPeers chKpkOt chKpkLr chOpk chSess tape sd kyberUsedOpt opkUsedOpt pko20)
    (hsm_addrs : innerAddrs = pm.message.addresses)
    (hser_bnd : ∀ pt sd'', evalTryDecryptWithState F K pops sd pm.message .preKey
      rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape = .ok (pt, sd'') → sops.sessSerBounded prev (some sd''))
    (hpa : mdpStageBPhys pops sops sd pm.message.ciphertext.length ≤ pa)
    (hsa : mdpStageBSlots pops sops sd pm.message.ciphertext.length ≤ sa)
    (hret_out : ptsToUninit (ab 0) 0xc80 ∗ Out ⊢ retPost [])
    (herr_out : mdpStageBEval F K pops sops tree.entries pm rName rDev lName lDev
        chIdOwn chIdPeers chKpkOt chKpkLr chOpk chSess tape prev sd kyberUsedOpt opkUsedOpt = .err →
      ∀ pa' sa' c1 c2 c4 c5 c6 c7 np' tp',
        pa - mdpStageBPhys pops sops sd pm.message.ciphertext.length ≤ pa' →
        sa - mdpStageBSlots pops sops sd pm.message.ciphertext.length ≤ sa' →
        MdpClosureReadyPost m a.pollSretPtr a.futPtr a.cxPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr a.sessionStorePtr
          a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr a.kyberPreKeyStorePtr a.wakerVt np'
          dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs none rName rDev lName lDev c1 c2 chSpk c4 c5 c6 c7 tp' pa' sa' ∗ Extra ⊢ Out)
    (hok_out : ∀ pt c1 c2 c4 c5 c6 c7 pa' sa' np' tp',
      mdpStageBEval F K pops sops tree.entries pm rName rDev lName lDev
        chIdOwn chIdPeers chKpkOt chKpkLr chOpk chSess tape prev sd kyberUsedOpt opkUsedOpt = .ok (pt, c1, c2, c4, c5, c6, c7) →
      pa - mdpStageBPhys pops sops sd pm.message.ciphertext.length ≤ pa' →
      sa - mdpStageBSlots pops sops sd pm.message.ciphertext.length ≤ sa' →
      MdpClosureReadyPost m a.pollSretPtr a.futPtr a.cxPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr a.sessionStorePtr
        a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr a.kyberPreKeyStorePtr a.wakerVt np'
        dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs (some pt) rName rDev lName lDev c1 c2 chSpk c4 c5 c6 c7 tp' pa' sa' ∗ Extra ⊢ Out)
    (hprev_loop : MdpPrevLoopB307Ok ctx m pops sops ab retPost tailPost a pa sa nextPtr
      dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape prev sd pko20 Extra)
    (habort : ((mdpStageBEval F K pops sops tree.entries pm rName rDev lName lDev
        chIdOwn chIdPeers chKpkOt chKpkLr chOpk chSess tape prev sd kyberUsedOpt opkUsedOpt).isPanic = true →
      ∃ R, abortEnv ∗ fsTreeOwn dqFs tree ⊢ abortPre ∗ R) := by
        intro _; first | exact ⟨fsTreeOwn dqFs tree, Entails.rfl⟩ | exact ⟨emp, by sep_perm⟩) :
    let stageBRes := mdpStageBEval F K pops sops tree.entries pm rName rDev lName lDev
      chIdOwn chIdPeers chKpkOt chKpkLr chOpk chSess tape prev sd kyberUsedOpt opkUsedOpt
    MdpStageBPre m ab a pa sa nextPtr dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs
      rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape prev sd pko20
      ctx ((if stageBRes.isPanic then abortEnv else emp) ∗ Extra) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 243
      [.int .w64 a.futPtr, .int .w64 (ab 0 + 0x380#64), .int .w64 a.remoteAddrPtr,
       .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64), .int .w64 v21, .int .w64 v22,
       .int .w64 a.pollSretPtr] := by
  intro stageBRes
  have ⟨hp_cl, hp_vm, hp_td, hp_ev, hp_et⟩ := mdpStageB_clone_le hpa
  have ⟨hs_cl, hs_vm, hs_td, hs_ev, hs_et⟩ := mdpStageB_clone_le hsa
  rcases hdom with ⟨ha, hid_80, hkpk_80, hrn_len, hch_peers_cap, hch_sess_cap, hv_peers,
    hpeer_some, hcl_bnd, htry_bnd, htd_pred, hset_ok, hpko, hkyb_opk, hkpk_dom, hopk_dom⟩
  have hpko_len : pko20.length = 20 := hpko.1
  let sessVer := if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion
  let msgVer32 := pm.message.messageVersion.zeroExtend 32
  let paC := pa - SMALL_POOL_ENTRY_PHYS - amortizedSessionClonePhysCost sd
  let saC := sa - SMALL_POOL_ENTRY_SLOTS - amortizedSessionCloneSlotsCost sd
  ipm enter as [hpre]
  ipm have [hctx, hsret, hufut0, hargs, hrec, hu250, hpko_s, hu26c, hu280, hu298, hu2ac, hst, hu2c1,
    hu00_b0, hb0, hub8_bc8, hwaker, henv, hab_ex] consuming [hpre] by
    (by dsimp only [MdpStageBPre]; exact Entails.rfl : MdpStageBPre .. ⊢ _)
  ipm have [habort_in, hextra] from hyp hab_ex
  ipm have [hpm, hrem, hloc, hid_own, hid_peers, hspk, hkpk_ot, hkpk_lr, hopk, hsess,
    hcoins, hhw, hopen, hfs, hheap] consuming [henv] by
    (by dsimp only [MdpEnvOwn]; exact Entails.rfl : MdpEnvOwn .. ⊢ _)
  -- Step 1: Clone session (`b243 -> b296 | b302`)
  ipm goal apply by mdp_clone_session_from_b243 E hpool hab retPost tailPost a
    (dqCt := dqCt) (pm := pm) (innerAddrs := innerAddrs) (prev := prev) (sd := sd) (pko20 := pko20)
    hpko_len hcl_bnd hp_cl hs_cl
  ipm goal split left [hargs]; · ipm goal exact hargs
  ipm goal split left [hrec]; · ipm goal exact hrec
  ipm goal split left [hpko_s]; · ipm goal exact hpko_s
  ipm goal split left [hu298]; · ipm goal exact hu298
  ipm goal split left [hpm]; · ipm goal exact hpm
  ipm goal split left [hu00_b0]; · ipm goal exact hu00_b0
  ipm goal split left [hb0]; · ipm goal exact hb0
  ipm goal split left [hub8_bc8]; · ipm goal exact hub8_bc8
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm intro hcloned
  ipm have [hargs, hrec, hu258, hpko_d, hpm, hst_clone, hheapC] from hyp hcloned
  ipm have hu250_48 consuming [hu250, hu258, hu26c, hu280] by
    Entails.of_eq (by
      rw [← sepConj_assoc, ← sepConj_assoc,
          uninit_merge_off a.futPtr 0x250 8 20 0x258 28,
          uninit_merge_off a.futPtr 0x250 28 20 0x26c 48,
          uninit_merge_off a.futPtr 0x250 48 24 0x280 0x48] :
      (ptsToUninit (a.futPtr + 0x250#64) 8 ∗ ptsToUninit (a.futPtr + 0x258#64) 20 ∗
       ptsToUninit (a.futPtr + 0x26c#64) 20 ∗ ptsToUninit (a.futPtr + 0x280#64) 24) =
      ptsToUninit (a.futPtr + 0x250#64) 0x48)
  ipm have [hu00, h58, h60, h68, hu70, h88, hu90, ha8, hb0, hb8, hubc, hc0, huc8,
    h3b0, hu3b8, h3bc, hu3bd, h3c0, h3c8, h3d0, h3d8, h3e0, h3e8, hu3f0, hss, hubf8] consuming [hst_clone] by
    (by dsimp only [MdpPostCloneStackOwn]; exact Entails.rfl : MdpPostCloneStackOwn .. ⊢ _)
  cases hver : (sessVer == msgVer32) with
  | false =>
    -- Version mismatch (`b302`)
    have hver_ne : (sessVer != msgVer32) = true := by simpa [bne] using hver
    have hres_err : stageBRes = .err := by
      dsimp only [stageBRes, mdpStageBEval]
      rw [show (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) = sessVer from rfl,
          show pm.message.messageVersion.zeroExtend 32 = msgVer32 from rfl, hver_ne]; rfl
    ipm have habort_emp consuming [habort_in] by
      Entails.of_eq (by simp only [hres_err, HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte] :
        (if stageBRes.isPanic = true then abortEnv else emp) = emp)
    ipm ctx clear [habort_emp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ipm intro pure v22'
    -- Split uc8 (0x2e8) and u3f0 (0x6b0 = 48 + 0x680) for 3a3.mdp_ver_mismatch_b302
    ipm have [huc8_198, hu260, hu274, hu280_48, hu2b0_d0, hu380_36, hu3a4_12] consuming [huc8] by
      Entails.of_eq (split_uc8_for_3a3 (ab 0))
    ipm have [hu3f0_48, hu420_680] consuming [hu3f0] by
      Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 48 0x680 0x420 0x6b0).symm
    ipm goal apply by mdp_ver_mismatch_b302 E hab retPost tailPost a (pa := paC) (sa := saC)
      (msgVer32 := msgVer32) (v29 := ab 0 + 3216#64) (v22 := v22') (prev := prev) (sd := sd) ha hp_vm hs_vm
    ipm goal split left [hctx]; · ipm goal exact hctx
    ipm goal split left [hrec]; · ipm goal exact hrec
    ipm goal split left [hsret]; · ipm goal exact hsret
    ipm goal split left [hst]; · ipm goal exact hst
    ipm goal split left [h58]; · ipm goal exact h58
    ipm goal split left [hc0]; · ipm goal exact hc0
    ipm goal split left [hu260]; · ipm goal exact hu260
    ipm goal split left [hu280_48]; · ipm goal exact hu280_48
    ipm goal split left [hu380_36]; · ipm goal exact hu380_36
    ipm goal split left [h3bc]; · ipm goal exact h3bc
    ipm goal split left [h3d8]; · ipm goal exact h3d8
    ipm goal split left [h3e0]; · ipm goal exact h3e0
    ipm goal split left [h3e8]; · ipm goal exact h3e8
    ipm goal split left [hu3f0_48]; · ipm goal exact hu3f0_48
    ipm goal split left [hss]; · ipm goal exact hss
    ipm goal split left [hheapC]; · ipm goal exact hheapC
    by_cases hprev_nil : prev = []
    · simp only [hprev_nil, ↓reduceIte]
      ipm intro pure pa'; ipm intro pure sa'; ipm intro pure tail40; ipm intro h3a3_err
      ipm have [pure h3a3_p, hrec_u, hsret_err, hst1, h58, hc0, hu260, hu280_48, h380_36,
        h3bc, hu3d8_72, huaa0_344, hheap'] from hyp h3a3_err
      rcases h3a3_p with ⟨hpa', hsa', ht40⟩
      ipm have huc8_2b8 consuming [huc8_198, hu260, hu274, hu280_48, hu2b0_d0] by
        Entails.of_eq (merge_uc8_2b8 (ab 0))
      ipm have hu3d8_8a8 consuming [hu3d8_72, hu420_680, huaa0_344, hubf8] by
        Entails.of_eq (by
          rw [← sepConj_assoc, ← sepConj_assoc,
              uninit_merge_off (ab 0) 0x3d8 72 0x680 0x420 0x6c8,
              uninit_merge_off (ab 0) 0x3d8 0x6c8 344 0xaa0 0x820,
              uninit_merge_off (ab 0) 0x3d8 0x820 0x88 0xbf8 0x8a8] :
          (ptsToUninit (ab 0 + 0x3d8#64) 72 ∗ ptsToUninit (ab 0 + 0x420#64) 0x680 ∗
           ptsToUninit (ab 0 + 0xaa0#64) 344 ∗ ptsToUninit (ab 0 + 0xbf8#64) 0x88) =
          ptsToUninit (ab 0 + 0x3d8#64) 0x8a8)
      ipm update hu_ab0 consuming [hu00, h58, h60, h68, hu70, h88, hu90, ha8, hb0, hb8, hubc, hc0,
        huc8_2b8, h380_36, hu3a4_12, h3b0, hu3b8, h3bc, hu3bd, h3c0, h3c8, h3d0, hu3d8_8a8] by
        reclaim_ab0_common (ab 0) a msgVer32 ht40
      ipm update hufut_2c0 consuming [hufut0, hargs, hrec_u, hu250_48, hpko_d, hu2ac] by
        reclaim_fut_2c0_pko pl a hpko_len
      ipm have hready consuming [hsret_err, hufut_2c0, hst1, hu2c1, hwaker, hpm, hrem, hloc,
        hid_own, hid_peers, hspk, hkpk_ot, hkpk_lr, hopk, hsess, hcoins, hhw, hopen, hfs, hheap'] by
        (by dsimp only [MdpClosureReadyPost, MdpEnvOwn]; exact Entails.rfl :
          _ ⊢ MdpClosureReadyPost m a.pollSretPtr a.futPtr a.cxPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
            a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr a.kyberPreKeyStorePtr
            a.wakerVt nextPtr dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs none rName rDev lName lDev
            chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape pa' sa')
      ipm have hout consuming [hready, hextra] by
        herr_out hres_err pa' sa' chIdOwn chIdPeers chKpkOt chKpkLr chOpk chSess nextPtr tape (hp_ev hpa') (hs_ev hsa')
      ipm goal apply by hret_out; ipm frame
    · simp only [hprev_nil, ↓reduceIte]
      ipm intro pure errCap; ipm intro pure pa1; ipm intro pure sa1; ipm intro pure errBuf; ipm intro hloop_in
      ipm have [pure hloop_p, hctxL, hrec, hsret, hst, h58, hc0, hu260, hu280_48, hu380_36,
        h3bc, h3d8, h3e0, h3e8, h3f0, hu3f8_40, huaa0_344, hspe, hueb, hblk, hheap1] from hyp hloop_in
      rcases hloop_p with ⟨hc1, hc2, hb1, hb2, hb3, hpa1, hsa1⟩
      ipm have huc8_all consuming [huc8_198, hu260, hu274, hu280_48, hu2b0_d0, hu380_36, hu3a4_12] by
        Entails.of_eq (split_uc8_for_3a3 (ab 0)).symm
      ipm have hu3f8_888 consuming [hu3f8_40, hu420_680, huaa0_344, hubf8] by
        Entails.of_eq (by
          rw [← sepConj_assoc, ← sepConj_assoc,
              uninit_merge_off (ab 0) 0x3f8 40 0x680 0x420 0x6a8,
              uninit_merge_off (ab 0) 0x3f8 0x6a8 344 0xaa0 0x800,
              uninit_merge_off (ab 0) 0x3f8 0x800 0x88 0xbf8 0x888] :
          (ptsToUninit (ab 0 + 0x3f8#64) 40 ∗ ptsToUninit (ab 0 + 0x420#64) 0x680 ∗
           ptsToUninit (ab 0 + 0xaa0#64) 344 ∗ ptsToUninit (ab 0 + 0xbf8#64) 0x88) =
          ptsToUninit (ab 0 + 0x3f8#64) 0x888)
      ipm goal apply by hprev_loop hver hprev_nil errCap pa1 sa1 errBuf hc1 hc2 hb1 hb2 hb3 hpa1 hsa1
      dsimp only [MdpPrevLoopB307Pre, MdpEnvOwn]
      ipm frame
  | true =>
    -- Version match (`b296`)
    have hver_eq_f : (sessVer != msgVer32) = false := by simpa [bne] using hver
    let resTry := evalTryDecryptWithState F K pops sd pm.message .preKey
      rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape
    have hpanic_eq : stageBRes.isPanic = resTry.isPanic := by
      dsimp only [stageBRes, mdpStageBEval, resTry]
      rw [show (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) = sessVer from rfl,
          show pm.message.messageVersion.zeroExtend 32 = msgVer32 from rfl, hver_eq_f]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases evalTryDecryptWithState F K pops sd pm.message .preKey
          rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape with
      | panic => rfl
      | err => rfl
      | ok p =>
        rcases p with ⟨pt, sd''⟩; dsimp only
        cases kyberUsedOpt with
        | none => dsimp only; cases sops.sessEnc prev (some sd'') <;> rfl
        | some kp =>
          rcases kp with ⟨kpkId, spkId⟩; dsimp only
          rcases evalMarkKyberUsed tree.entries chKpkOt chKpkLr kpkId spkId pm.baseKey with ⟨okK, ot', lr'⟩
          cases okK <;> [rfl; (dsimp only; cases sops.sessEnc prev (some sd'') <;> rfl)]
    have hex_abort : ∃ R, resTry.isPanic = true → abortEnv ∗ fsTreeOwn dqFs tree ⊢ abortPre ∗ R := by
      cases hp_try : resTry.isPanic
      · exact ⟨emp, fun h => Bool.noConfusion h⟩
      · obtain ⟨R, hR⟩ := habort (hpanic_eq.trans hp_try); exact ⟨R, fun _ => hR⟩
    obtain ⟨R_abort, hR_abort⟩ := hex_abort
    let FsTry : SepProp := if resTry.isPanic then R_abort else fsTreeOwn dqFs tree
    have hsplit_abort : (if stageBRes.isPanic then abortEnv else emp) ∗ fsTreeOwn dqFs tree ⊢
        (if resTry.isPanic then abortPre else emp) ∗ FsTry := by
      rw [hpanic_eq]
      cases hp_try : resTry.isPanic <;> simp only [hp_try, Bool.false_eq_true, ↓reduceIte, FsTry]
      · exact Entails.rfl
      · exact hR_abort hp_try
    ipm have [habort_pre, hfs_try] consuming [habort_in, hfs] by hsplit_abort
    simp only [↓reduceIte]
    ipm intro pure v24'; ipm intro pure v21'; ipm intro pure v22'; ipm intro pure v23'
    -- Split uc8 and u3f0 for 3a.mdp_try_decrypt_at_b296
    ipm have [huc8_198, hu260, hu274, hu280_48, hu2b0_d0, hu380_36, hu3a4_12] consuming [huc8] by
      Entails.of_eq (split_uc8_for_3a3 (ab 0))
    ipm have [hu3f0_344, hu548_3f8, hu940_48, hu970_130] consuming [hu3f0] by
      Entails.of_eq (split_u3f0_for_3a (ab 0))
    -- Step 2: `try_decrypt_with_state` (`b296 -> retPost | b563`)
    by_cases htry_panic : resTry.isPanic = true
    · have htry_p : evalTryDecryptWithState F K pops sd pm.message .preKey
          rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape = .panic := by
        cases h : evalTryDecryptWithState F K pops sd pm.message .preKey
            rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape with
        | panic => rfl
        | err => simp [resTry, h, HrmEval.isPanic] at htry_panic
        | ok _ => simp [resTry, h, HrmEval.isPanic] at htry_panic
      have hpan_ent := mdp_try_decrypt_at_b296 E hab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) a
        (pa := paC) (sa := saC) (nextPtr := nextPtr) (v29 := ab 0 + 3216#64) (v24 := v24')
        (v21 := v21') (v22 := v22') (v23 := v23') (dqCt := dqCt) (dqR := dqR) (dqL := dqL)
        (dqTape := dqTape) (pm := pm) (innerAddrs := innerAddrs) (rName := rName) (rDev := rDev)
        (lName := lName) (lDev := lDev) (tape := tape) (prev := prev) (sd := sd)
        ha hsm_addrs htry_bnd htd_pred hset_ok hp_td hs_td
      dsimp only at hpan_ent
      rw [htry_p] at hpan_ent
      simp only [HrmEval.isPanic, ↓reduceIte, sepConj_emp] at hpan_ent
      ipm have habort_p consuming [habort_pre] by
        Entails.of_eq (by simp only [htry_panic, ↓reduceIte] :
          (if resTry.isPanic = true then abortPre else emp) = abortPre)
      ipm have hpan consuming [hctx, hrec, hsret, hst, h68, h88, ha8, hc0, hu260, hu280_48, hu380_36,
        h3b0, h3bc, h3d8, h3e0, h3e8, hu3f0_344, hu940_48, hss, hpm, hrem, hloc, hcoins, hhw,
        habort_p, hheapC] by hpan_ent
      ipm exit
      exact Entails.trans (AtomSep.sepConj_elim_right _ _) (mdpWpBlock_frame_false_l _)
    · ipm goal apply by mdp_try_decrypt_at_b296 E hab retPost tailPost a (pa := paC) (sa := saC)
        (nextPtr := nextPtr) (v29 := ab 0 + 3216#64) (v24 := v24') (v21 := v21') (v22 := v22') (v23 := v23')
        (dqCt := dqCt) (dqR := dqR) (dqL := dqL) (dqTape := dqTape) (pm := pm) (innerAddrs := innerAddrs)
        (rName := rName) (rDev := rDev) (lName := lName) (lDev := lDev) (tape := tape) (prev := prev) (sd := sd)
        ha hsm_addrs htry_bnd htd_pred hset_ok hp_td hs_td
      ipm goal split left [hctx]; · ipm goal exact hctx
      ipm goal split left [hrec]; · ipm goal exact hrec
      ipm goal split left [hsret]; · ipm goal exact hsret
      ipm goal split left [hst]; · ipm goal exact hst
      ipm goal split left [h68]; · ipm goal exact h68
      ipm goal split left [h88]; · ipm goal exact h88
      ipm goal split left [ha8]; · ipm goal exact ha8
      ipm goal split left [hc0]; · ipm goal exact hc0
      ipm goal split left [hu260]; · ipm goal exact hu260
      ipm goal split left [hu280_48]; · ipm goal exact hu280_48
      ipm goal split left [hu380_36]; · ipm goal exact hu380_36
      ipm goal split left [h3b0]; · ipm goal exact h3b0
      ipm goal split left [h3bc]; · ipm goal exact h3bc
      ipm goal split left [h3d8]; · ipm goal exact h3d8
      ipm goal split left [h3e0]; · ipm goal exact h3e0
      ipm goal split left [h3e8]; · ipm goal exact h3e8
      ipm goal split left [hu3f0_344]; · ipm goal exact hu3f0_344
      ipm goal split left [hu940_48]; · ipm goal exact hu940_48
      ipm goal split left [hss]; · ipm goal exact hss
      ipm goal split left [hpm]; · ipm goal exact hpm
      ipm goal split left [hrem]; · ipm goal exact hrem
      ipm goal split left [hloc]; · ipm goal exact hloc
      ipm goal split left [hcoins]; · ipm goal exact hcoins
      ipm goal split left [hhw]; · ipm goal exact hhw
      ipm goal split left [habort_pre]; · ipm goal exact habort_pre
      ipm goal split left [hheapC]; · ipm goal exact hheapC
      cases htry_res : evalTryDecryptWithState F K pops sd pm.message .preKey
          rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape with
      | panic =>
        exfalso; exact htry_panic (by simp [resTry, htry_res, HrmEval.isPanic])
      | err =>
        dsimp only
        have hres_err : stageBRes = .err := by
          dsimp only [stageBRes, mdpStageBEval]
          rw [show (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) = sessVer from rfl,
              show pm.message.messageVersion.zeroExtend 32 = msgVer32 from rfl, hver_eq_f]
          simp only [Bool.false_eq_true, ↓reduceIte, htry_res]
        have hfs_eq : FsTry = fsTreeOwn dqFs tree := by
          dsimp only [FsTry, resTry]; simp only [htry_res, HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte]
        ipm have hfs consuming [hfs_try] by Entails.of_eq hfs_eq
        ipm intro pure pa'; ipm intro pure sa'; ipm intro pure np'; ipm intro pure tp'; ipm intro pure tail40
        ipm intro h3a_err
        ipm have [pure h3a_p, hrec_u, hsret_err, hst1, h68, h88, ha8, hc0, hu260, hu280_48, h380_36,
          h3b0, h3bc, hu3d8_24, hu3f0_344, hu940_48, huaa0_344, hpm, hrem, hloc, hcoins, hhw, hheap'] from hyp h3a_err
        rcases h3a_p with ⟨hpa', hsa', ht40⟩
        ipm have huc8_2b8 consuming [huc8_198, hu260, hu274, hu280_48, hu2b0_d0] by
          Entails.of_eq (merge_uc8_2b8 (ab 0))
        ipm have hu3d8_8a8 consuming [hu3d8_24, hu3f0_344, hu548_3f8, hu940_48, hu970_130, huaa0_344, hubf8] by
          Entails.of_eq (merge_u3d8_8a8_of_3a (ab 0))
        ipm update hu_ab0 consuming [hu00, h58, h60, h68, hu70, h88, hu90, ha8, hb0, hb8, hubc, hc0,
          huc8_2b8, h380_36, hu3a4_12, h3b0, hu3b8, h3bc, hu3bd, h3c0, h3c8, h3d0, hu3d8_8a8] by
          reclaim_ab0_common (ab 0) a msgVer32 ht40
        ipm update hufut_2c0 consuming [hufut0, hargs, hrec_u, hu250_48, hpko_d, hu2ac] by
          reclaim_fut_2c0_pko pl a hpko_len
        ipm have hready consuming [hsret_err, hufut_2c0, hst1, hu2c1, hwaker, hpm, hrem, hloc,
          hid_own, hid_peers, hspk, hkpk_ot, hkpk_lr, hopk, hsess, hcoins, hhw, hopen, hfs, hheap'] by
          (by dsimp only [MdpClosureReadyPost, MdpEnvOwn]; exact Entails.rfl :
            _ ⊢ MdpClosureReadyPost m a.pollSretPtr a.futPtr a.cxPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
              a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr a.kyberPreKeyStorePtr
              a.wakerVt np' dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs none rName rDev lName lDev
              chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tp' pa' sa')
        ipm have hout consuming [hready, hextra] by
          herr_out hres_err pa' sa' chIdOwn chIdPeers chKpkOt chKpkLr chOpk chSess np' tp' (hp_et hpa') (hs_et hsa')
        ipm goal apply by hret_out; ipm frame
      | ok pair =>
        rcases pair with ⟨pt, sd''⟩; dsimp only
        have htry_ok : evalTryDecryptWithState F K pops sd pm.message .preKey
            rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape = .ok (pt, sd'') := htry_res
        have hfs_eq : FsTry = fsTreeOwn dqFs tree := by
          dsimp only [FsTry, resTry]; simp only [htry_res, HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte]
        ipm have hfs consuming [hfs_try] by Entails.of_eq hfs_eq
        ipm intro pure pa1; ipm intro pure sa1; ipm intro pure np'; ipm intro pure tp'; ipm intro pure vecBs24
        ipm intro h3a_ok
        ipm have [pure h3a_p, hctx1, hrec, hsret, hst, h68, h88, ha8, hc0, h260_q, h270_w,
          hu280_48, hu380_36, h3b0, h3bc, hu3d8_24, hu3f0_344, hu940_48, huaa0_344, hpt_wand,
          hpm, hrem, hloc, hcoins, hhw, hheap1] from hyp h3a_ok
        rcases h3a_p with ⟨hpa1, hsa1, hvec24⟩
        have ⟨hp_sv, hp_step2⟩ := mdpStageB_tail_le hpa hpa1
        have ⟨hs_sv, hs_step2⟩ := mdpStageB_tail_le hsa hsa1
        -- Split futPtr + 0x250 (0x48 = 0x30 + 24), futPtr + 0x2c1 (7 + 16 + 0x500),
        -- ab 0 + 0x2b0 (0xd0), ab 0 + 0x3f0 (48 + 296)
        ipm have [hu250_30, hu280_24] consuming [hu250_48] by
          Entails.of_eq (uninit_merge_off a.futPtr 0x250 0x30 24 0x280 0x48).symm
        ipm have [hu2c1_7, hu2c8_16, hu2d8_500] consuming [hu2c1] by
          Entails.of_eq (split_u2c1_for_3b a.futPtr)
        ipm have [hu2b0_16, hu2c0_36, hu2e4_12, hu2f0_36, hu314_12, hu320_36, hu344_12, hu350_36, hu374_12] consuming [hu2b0_d0] by
          Entails.of_eq (split_u2b0_for_3b (ab 0))
        ipm have [hu3f0_48, hu420_296] consuming [hu3f0_344] by
          Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 48 296 0x420 344).symm
        -- Step 3: `save_identity` (`b563 -> b44`)
        ipm goal apply by mdp_save_id_b563 E hab retPost tailPost a (pa := pa1) (sa := sa1)
          (dqCt := dqCt) (dqR := dqR) (dqFs := dqFs) (tree := tree) (pm := pm) (innerAddrs := innerAddrs)
          (rName := rName) (rDev := rDev) (chIdPeers := chIdPeers) (pt := pt) (vecBs24 := vecBs24)
          ha hid_80 hrn_len hch_peers_cap hv_peers hpeer_some hp_sv hs_sv hvec24
        ipm goal split left [hctx1]; · ipm goal exact hctx1
        ipm goal split left [hargs]; · ipm goal exact hargs
        ipm goal split left [hu280_24]; · ipm goal exact hu280_24
        ipm goal split left [hu2c8_16]; · ipm goal exact hu2c8_16
        ipm goal split left [h60]; · ipm goal exact h60
        ipm goal split left [hb0]; · ipm goal exact hb0
        ipm goal split left [h260_q]; · ipm goal exact h260_q
        ipm goal split left [h270_w]; · ipm goal exact h270_w
        ipm goal split left [hu2c0_36]; · ipm goal exact hu2c0_36
        ipm goal split left [hu3f0_48]; · ipm goal exact hu3f0_48
        ipm goal split left [hpt_wand]; · ipm goal exact hpt_wand
        ipm goal split left [hpm]; · ipm goal exact hpm
        ipm goal split left [hrem]; · ipm goal exact hrem
        ipm goal split left [hid_peers]; · ipm goal exact hid_peers
        ipm goal split left [hopen]; · ipm goal exact hopen
        ipm goal split left [hfs]; · ipm goal exact hfs
        ipm goal split left [hheap1]; · ipm goal exact hheap1
        ipm intro pure pa2; ipm intro pure sa2; ipm intro hsave_ok
        ipm have [pure hsave_p, hctx2, hargs, hpt, hu2c8_16, h60, hb0, h260_q, h270_w,
          hu2c0_36, hu3f0_48, hpm, hrem, hid_peers', hopen, hfs, hheap2] from hyp hsave_ok
        rcases hsave_p with ⟨hpa2, hsa2⟩
        have ⟨hp_kp, hp_ek, hp_step3⟩ := hp_step2 hpa2
        have ⟨hs_kp, hs_ek, hs_step3⟩ := hs_step2 hsa2
        let chPeers' := dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize
        -- Step 4: `mark_kyber_pre_key_used` + `remove_pre_key` (`b44 -> retPost | b54`)
        ipm goal apply by mdp_kpk_opk_b44 E hab retPost tailPost a (pa := pa2) (sa := sa2)
          (dqCt := dqCt) (dqFs := dqFs) (tree := tree) (pm := pm) (innerAddrs := innerAddrs)
          (chKpkOt := chKpkOt) (chKpkLr := chKpkLr) (chOpk := chOpk)
          (kyberUsedOpt := kyberUsedOpt) (opkUsedOpt := opkUsedOpt) (prev := prev) (sd'' := sd'')
          (pt := pt) (pko20 := pko20) ha hkpk_80 hpko hkpk_dom hopk_dom hp_kp hs_kp
        ipm goal split left [hctx2]; · ipm goal exact hctx2
        ipm goal split left [hsret]; · ipm goal exact hsret
        ipm goal split left [hargs]; · ipm goal exact hargs
        ipm goal split left [hrec]; · ipm goal exact hrec
        ipm goal split left [hpt]; · ipm goal exact hpt
        ipm goal split left [hpko_d]; · ipm goal exact hpko_d
        ipm goal split left [hu2ac]; · ipm goal exact hu2ac
        ipm goal split left [hst]; · ipm goal exact hst
        ipm goal split left [hu2c8_16]; · ipm goal exact hu2c8_16
        ipm goal split left [hu2f0_36]; · ipm goal exact hu2f0_36
        ipm goal split left [hu320_36]; · ipm goal exact hu320_36
        ipm goal split left [hu380_36]; · ipm goal exact hu380_36
        ipm goal split left [hu3f0_48]; · ipm goal exact hu3f0_48
        ipm goal split left [hpm]; · ipm goal exact hpm
        ipm goal split left [hkpk_ot]; · ipm goal exact hkpk_ot
        ipm goal split left [hkpk_lr]; · ipm goal exact hkpk_lr
        ipm goal split left [hopk]; · ipm goal exact hopk
        ipm goal split left [hopen]; · ipm goal exact hopen
        ipm goal split left [hfs]; · ipm goal exact hfs
        ipm goal split left [hheap2]; · ipm goal exact hheap2
        -- Helper finishing `b54` (`mdp_store_session_b54`) given `(chOt', chLr', chOpk', pa3, sa3)`
        have hfinish_b54 : ∀ (chOt' chLr' chOpk' : DirChanges) (pa3 sa3 : Nat),
            (sops.sessEnc prev (some sd'') = none → stageBRes = .err) →
            (∀ serBs, sops.sessEnc prev (some sd'') = some serBs →
              stageBRes = .ok (pt, chIdOwn, chPeers', chOt', chLr', chOpk',
                dirUpsert chSess (addressTextBytes rName rDev) serBs)) →
            pa2 - mallocPhysCost 32 - mallocPhysCost 16 - sops.keyPollPhys - sops.pollPhys ≤ pa3 →
            sa2 - mallocSlotsCost 32 - mallocSlotsCost 16 - sops.keyPollSlots - sops.pollSlots ≤ sa3 →
            (ptsToUninit a.pollSretPtr 48 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
             SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd'') ∗
             RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt ∗
             ptsToUninit (a.futPtr + 0x298#64) 0x28 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
             ptsToUninit (a.futPtr + 0x2c8#64) 16 ∗ ptsToUninit (ab 0 + 0x2f0#64) 36 ∗
             ptsToUninit (ab 0 + 0x320#64) 36 ∗ ptsToUninit (ab 0 + 0x380#64) 36 ∗
             ptsToUninit (ab 0 + 0x3f0#64) 48 ∗ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
             DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chOt' ∗
             DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chLr' ∗
             DirOwn m.Block a.preKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full chOpk' ∗
             openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa3 sa3 ∗
             ctx ∗ ptsToUninit a.futPtr 0x70 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
             ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ ptsToUninit (a.futPtr + 0x2d8#64) 0x500 ∗
             ptsToUninit (ab 0) 0x58 ∗ ptsToU64 (ab 0 + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
             ptsToU64 (ab 0 + 0x60#64) .full a.remoteAddrPtr ∗ ptsToU64 (ab 0 + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
             ptsToUninit (ab 0 + 0x70#64) 0x18 ∗ ptsToU64 (ab 0 + 0x88#64) .full a.localAddrPtr ∗
             ptsToUninit (ab 0 + 0x90#64) 0x18 ∗ ptsToU64 (ab 0 + 0xa8#64) .full a.ctPtr ∗
             ptsToU64 (ab 0 + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗ ptsToU32 (ab 0 + 0xb8#64) .full msgVer32 ∗
             ptsToUninit (ab 0 + 0xbc#64) 4 ∗ ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
             ptsToUninit (ab 0 + 0xc8#64) 0x198 ∗
             ptsToU128 (ab 0 + 0x260#64) .full (AsmCore.word128OfBytesLE (vecBs24.drop 4) 0) ∗
             ptsToU32 (ab 0 + 0x270#64) .full (AsmCore.word32OfBytesLE (vecBs24.drop 20) 0) ∗
             ptsToUninit (ab 0 + 0x274#64) 12 ∗ ptsToUninit (ab 0 + 0x280#64) 48 ∗
             ptsToUninit (ab 0 + 0x2b0#64) 16 ∗ ptsToUninit (ab 0 + 0x2c0#64) 36 ∗
             ptsToUninit (ab 0 + 0x2e4#64) 12 ∗ ptsToUninit (ab 0 + 0x314#64) 12 ∗
             ptsToUninit (ab 0 + 0x344#64) 12 ∗ ptsToUninit (ab 0 + 0x350#64) 36 ∗
             ptsToUninit (ab 0 + 0x374#64) 12 ∗ ptsToUninit (ab 0 + 0x3a4#64) 12 ∗
             ptsToU64 (ab 0 + 0x3b0#64) .full a.remoteAddrPtr ∗ ptsToUninit (ab 0 + 0x3b8#64) 4 ∗
             ptsToU8 (ab 0 + 0x3bc#64) .full 3#8 ∗ ptsToUninit (ab 0 + 0x3bd#64) 3 ∗
             ptsToU64 (ab 0 + 0x3c0#64) .full (ab 0 + 0x3bc#64) ∗ ptsToU64 (ab 0 + 0x3c8#64) .full a.ctPtr ∗
             ptsToU64 (ab 0 + 0x3d0#64) .full (ab 0 + 0x3b0#64) ∗ ptsToUninit (ab 0 + 0x3d8#64) 24 ∗
             ptsToUninit (ab 0 + 0x420#64) 296 ∗ ptsToUninit (ab 0 + 0x548#64) 0x3f8 ∗
             ptsToUninit (ab 0 + 0x940#64) 48 ∗ ptsToUninit (ab 0 + 0x970#64) 0x130 ∗
             ptsToUninit (ab 0 + 0xaa0#64) 344 ∗ ptsToUninit (ab 0 + 0xbf8#64) 0x88 ∗
             MdpWakerCtxOwn a.cxPtr a.wakerVt ∗ CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
             CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
             DirOwn m.Block a.identityStorePtr 1#64 0 .full chIdOwn ∗
             DirOwn m.Block (a.identityStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chPeers' ∗
             DirOwn m.Block a.signedPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
             DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
             CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ Extra) ⊢
            mdpWpBlock pl ctx m pops sops ab retPost tailPost 54
              [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
               .int .w64 (ab 0 + 0x220#64), .int .w64 a.cxPtr] := by
          intro chOt' chLr' chOpk' pa3 sa3 hres_none hres_some hpa3 hsa3
          have ⟨hp_ss, hp_end⟩ := hp_step3 hpa3
          have ⟨hs_ss, hs_end⟩ := hs_step3 hsa3
          ipm enter as [hsret, hargs, hrec, hpt, hu298_40, hst, hu2c8_16, hu2f0_36, hu320_36, hu380_36, hu3f0_48,
            hpm, hot', hlr', hopk', hopen, hfs, hheap3, hctx3, hufut0, hu250_30, hu2c1_7, hu2d8_500,
            hu00, h58, h60, h68, hu70, h88, hu90, ha8, hb0, hb8, hubc, hc0, huc8_198, h260_q, h270_w,
            hu274, hu280_48, hu2b0_16, hu2c0_36, hu2e4_12, hu314_12, hu344_12, hu350_36, hu374_12, hu3a4_12,
            h3b0, hu3b8, h3bc, hu3bd, h3c0, h3c8, h3d0, hu3d8_24, hu420_296, hu548_3f8, hu940_48, hu970_130,
            huaa0_344, hubf8, hwaker, hrem, hloc, hid_own, hid_peers', hspk, hsess, hcoins, hhw, hextra]
          ipm goal apply by mdp_store_session_b54 E hab retPost tailPost a (pa := pa3) (sa := sa3)
            (dqR := dqR) (rName := rName) (rDev := rDev) (chSess := chSess) (prev := prev) (sd'' := sd'') (pt := pt)
            ha hrn_len hch_sess_cap (hser_bnd pt sd'' htry_ok) hp_ss hs_ss
          ipm goal split left [hctx3]; · ipm goal exact hctx3
          ipm goal split left [hsret]; · ipm goal exact hsret
          ipm goal split left [hargs]; · ipm goal exact hargs
          ipm goal split left [hrec]; · ipm goal exact hrec
          ipm goal split left [hpt]; · ipm goal exact hpt
          ipm goal split left [hst]; · ipm goal exact hst
          ipm goal split left [hu2c8_16]; · ipm goal exact hu2c8_16
          ipm goal split left [hu350_36]; · ipm goal exact hu350_36
          ipm goal split left [hu380_36]; · ipm goal exact hu380_36
          ipm goal split left [hu3f0_48]; · ipm goal exact hu3f0_48
          ipm goal split left [hrem]; · ipm goal exact hrem
          ipm goal split left [hsess]; · ipm goal exact hsess
          ipm goal split left [hheap3]; · ipm goal exact hheap3
          cases hser : sops.sessEnc prev (some sd'') with
          | none =>
            dsimp only
            have hres_err : stageBRes = .err := hres_none hser
            ipm intro pure pa'; ipm intro pure sa'; ipm intro pure tail40; ipm intro h3b_err
            ipm have [pure h3b_p, _hctx4, hargs, hsret_err, hrec_u, hu280_24, hst1, hu2c8_16,
              hu350_36, h380_36, hu3f0_48, hrem, hsess, hheap'] from hyp h3b_err
            rcases h3b_p with ⟨hpa', hsa', ht40⟩
            ipm update hu260_16 consuming [h260_q] by u_reclaim16 _ _
            ipm update hu270_4 consuming [h270_w] by u_reclaim4 _ _
            ipm have hu260_20 consuming [hu260_16, hu270_4] by
              u_merge (p := ab 0 + 0x260#64) (q := ab 0 + 0x270#64) (m := 16) (n := 4) (k := 20) rfl (by bv_solve)
            ipm have hu2b0_d0 consuming [hu2b0_16, hu2c0_36, hu2e4_12, hu2f0_36, hu314_12, hu320_36, hu344_12, hu350_36, hu374_12] by
              Entails.of_eq (split_u2b0_for_3b (ab 0)).symm
            ipm have huc8_2b8 consuming [huc8_198, hu260_20, hu274, hu280_48, hu2b0_d0] by
              Entails.of_eq (merge_uc8_2b8 (ab 0))
            ipm have hu3f0_344 consuming [hu3f0_48, hu420_296] by
              Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 48 296 0x420 344)
            ipm have hu3d8_8a8 consuming [hu3d8_24, hu3f0_344, hu548_3f8, hu940_48, hu970_130, huaa0_344, hubf8] by
              Entails.of_eq (merge_u3d8_8a8_of_3a (ab 0))
            ipm update hu_ab0 consuming [hu00, h58, h60, h68, hu70, h88, hu90, ha8, hb0, hb8, hubc, hc0,
              huc8_2b8, h380_36, hu3a4_12, h3b0, hu3b8, h3bc, hu3bd, h3c0, h3c8, h3d0, hu3d8_8a8] by
              reclaim_ab0_common (ab 0) a msgVer32 ht40
            ipm have hu250_48 consuming [hu250_30, hu280_24] by
              Entails.of_eq (uninit_merge_off a.futPtr 0x250 0x30 24 0x280 0x48)
            ipm update hufut_2c0 consuming [hufut0, hargs, hrec_u, hu250_48, hu298_40] by
              reclaim_fut_2c0 pl a
            ipm have hu2c1 consuming [hu2c1_7, hu2c8_16, hu2d8_500] by
              Entails.of_eq (split_u2c1_for_3b a.futPtr).symm
            ipm have hready consuming [hsret_err, hufut_2c0, hst1, hu2c1, hwaker, hpm, hrem, hloc,
              hid_own, hid_peers', hspk, hot', hlr', hopk', hsess, hcoins, hhw, hopen, hfs, hheap'] by
              (by dsimp only [MdpClosureReadyPost, MdpEnvOwn]; exact Entails.rfl :
                _ ⊢ MdpClosureReadyPost m a.pollSretPtr a.futPtr a.cxPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
                  a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr a.kyberPreKeyStorePtr
                  a.wakerVt np' dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs none rName rDev lName lDev
                  chIdOwn chPeers' chSpk chOt' chLr' chOpk' chSess tp' pa' sa')
            ipm have hout consuming [hready, hextra] by
              herr_out hres_err pa' sa' chIdOwn chPeers' chOt' chLr' chOpk' chSess np' tp' (hp_end hpa') (hs_end hsa')
            ipm goal apply by hret_out; ipm frame
          | some serBs =>
            dsimp only
            have hres_ok := hres_some serBs hser
            ipm intro pure pa'; ipm intro pure sa'; ipm intro pure tail40; ipm intro h3b_ok
            ipm have [pure h3b_p, _hctx4, hargs, hsret_ok, hrec_u, hu280_24, hst1, hu2c8_16,
              hu350_36, h380_36, hu3f0_48, hrem, hsess', hheap'] from hyp h3b_ok
            rcases h3b_p with ⟨hpa', hsa', ht40⟩
            ipm update hu260_16 consuming [h260_q] by u_reclaim16 _ _
            ipm update hu270_4 consuming [h270_w] by u_reclaim4 _ _
            ipm have hu260_20 consuming [hu260_16, hu270_4] by
              u_merge (p := ab 0 + 0x260#64) (q := ab 0 + 0x270#64) (m := 16) (n := 4) (k := 20) rfl (by bv_solve)
            ipm have hu2b0_d0 consuming [hu2b0_16, hu2c0_36, hu2e4_12, hu2f0_36, hu314_12, hu320_36, hu344_12, hu350_36, hu374_12] by
              Entails.of_eq (split_u2b0_for_3b (ab 0)).symm
            ipm have huc8_2b8 consuming [huc8_198, hu260_20, hu274, hu280_48, hu2b0_d0] by
              Entails.of_eq (merge_uc8_2b8 (ab 0))
            ipm have hu3f0_344 consuming [hu3f0_48, hu420_296] by
              Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 48 296 0x420 344)
            ipm have hu3d8_8a8 consuming [hu3d8_24, hu3f0_344, hu548_3f8, hu940_48, hu970_130, huaa0_344, hubf8] by
              Entails.of_eq (merge_u3d8_8a8_of_3a (ab 0))
            ipm update hu_ab0 consuming [hu00, h58, h60, h68, hu70, h88, hu90, ha8, hb0, hb8, hubc, hc0,
              huc8_2b8, h380_36, hu3a4_12, h3b0, hu3b8, h3bc, hu3bd, h3c0, h3c8, h3d0, hu3d8_8a8] by
              reclaim_ab0_common (ab 0) a msgVer32 ht40
            ipm have hu250_48 consuming [hu250_30, hu280_24] by
              Entails.of_eq (uninit_merge_off a.futPtr 0x250 0x30 24 0x280 0x48)
            ipm update hufut_2c0 consuming [hufut0, hargs, hrec_u, hu250_48, hu298_40] by
              reclaim_fut_2c0 pl a
            ipm have hu2c1 consuming [hu2c1_7, hu2c8_16, hu2d8_500] by
              Entails.of_eq (split_u2c1_for_3b a.futPtr).symm
            ipm have hready consuming [hsret_ok, hufut_2c0, hst1, hu2c1, hwaker, hpm, hrem, hloc,
              hid_own, hid_peers', hspk, hot', hlr', hopk', hsess', hcoins, hhw, hopen, hfs, hheap'] by
              (by dsimp only [MdpClosureReadyPost, MdpEnvOwn]; exact Entails.rfl :
                _ ⊢ MdpClosureReadyPost m a.pollSretPtr a.futPtr a.cxPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
                  a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr a.kyberPreKeyStorePtr
                  a.wakerVt np' dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs (some pt) rName rDev lName lDev
                  chIdOwn chPeers' chSpk chOt' chLr' chOpk' (dirUpsert chSess (addressTextBytes rName rDev) serBs) tp' pa' sa')
            ipm have hout consuming [hready, hextra] by
              hok_out pt chIdOwn chPeers' chOt' chLr' chOpk'
                (dirUpsert chSess (addressTextBytes rName rDev) serBs) pa' sa' np' tp' hres_ok (hp_end hpa') (hs_end hsa')
            ipm goal apply by hret_out; ipm frame
        by_cases hkyb_none : kyberUsedOpt = none
        · subst hkyb_none
          have hopk_none : opkUsedOpt = none := hkyb_opk rfl
          dsimp only
          ipm intro pure pa3; ipm intro pure sa3; ipm intro hkpk_none
          ipm have [pure hk3_p, hctx3, hsret, hargs, hrec, hpt, hu298_40, hst, hu2c8_16,
            hu2f0_36, hu320_36, hu380_36, hu3f0_48, hpm, hot, hlr, hopk, hopen, hfs, hheap3] from hyp hkpk_none
          rcases hk3_p with ⟨hpa3, hsa3⟩
          ipm goal apply by hfinish_b54 chKpkOt chKpkLr chOpk pa3 sa3
            (fun hser => by
              dsimp only [stageBRes, mdpStageBEval]
              rw [show (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) = sessVer from rfl,
                  show pm.message.messageVersion.zeroExtend 32 = msgVer32 from rfl, hver_eq_f]
              simp only [Bool.false_eq_true, ↓reduceIte, htry_ok, hser])
            (fun serBs hser => by
              dsimp only [stageBRes, mdpStageBEval, chPeers']
              rw [show (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) = sessVer from rfl,
                  show pm.message.messageVersion.zeroExtend 32 = msgVer32 from rfl, hver_eq_f]
              simp only [Bool.false_eq_true, ↓reduceIte, htry_ok, hopk_none, hser])
            hpa3 hsa3
          ipm frame
        · obtain ⟨⟨kpkId, spkId⟩, hkyb_eq⟩ := Option.ne_none_iff_exists'.mp hkyb_none
          subst hkyb_eq
          dsimp only
          cases hmk_eq : evalMarkKyberUsed tree.entries chKpkOt chKpkLr kpkId spkId pm.baseKey with
          | mk okK restK =>
            rcases restK with ⟨chOt', chLr'⟩
            cases okK with
            | false =>
              dsimp only
              have hres_err : stageBRes = .err := by
                dsimp only [stageBRes, mdpStageBEval]
                rw [show (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) = sessVer from rfl,
                    show pm.message.messageVersion.zeroExtend 32 = msgVer32 from rfl, hver_eq_f]
                simp only [Bool.false_eq_true, ↓reduceIte, htry_ok, hmk_eq]
              ipm intro pure pa'; ipm intro pure sa'; ipm intro pure tail40; ipm intro hkpk_err
              ipm have [pure hke_p, _hctx3, hargs, hsret_err, hrec_u, hu280_24, hu298_40, hst1, hu2c8_16,
                hu2f0_36, hu320_36, h380_36, hu3f0_48, hpm, hot', hlr', hopk, hopen, hfs, hheap'] from hyp hkpk_err
              rcases hke_p with ⟨hpa', hsa', ht40⟩
              ipm update hu260_16 consuming [h260_q] by u_reclaim16 _ _
              ipm update hu270_4 consuming [h270_w] by u_reclaim4 _ _
              ipm have hu260_20 consuming [hu260_16, hu270_4] by
                u_merge (p := ab 0 + 0x260#64) (q := ab 0 + 0x270#64) (m := 16) (n := 4) (k := 20) rfl (by bv_solve)
              ipm have hu2b0_d0 consuming [hu2b0_16, hu2c0_36, hu2e4_12, hu2f0_36, hu314_12, hu320_36, hu344_12, hu350_36, hu374_12] by
                Entails.of_eq (split_u2b0_for_3b (ab 0)).symm
              ipm have huc8_2b8 consuming [huc8_198, hu260_20, hu274, hu280_48, hu2b0_d0] by
                Entails.of_eq (merge_uc8_2b8 (ab 0))
              ipm have hu3f0_344 consuming [hu3f0_48, hu420_296] by
                Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 48 296 0x420 344)
              ipm have hu3d8_8a8 consuming [hu3d8_24, hu3f0_344, hu548_3f8, hu940_48, hu970_130, huaa0_344, hubf8] by
                Entails.of_eq (merge_u3d8_8a8_of_3a (ab 0))
              ipm update hu_ab0 consuming [hu00, h58, h60, h68, hu70, h88, hu90, ha8, hb0, hb8, hubc, hc0,
                huc8_2b8, h380_36, hu3a4_12, h3b0, hu3b8, h3bc, hu3bd, h3c0, h3c8, h3d0, hu3d8_8a8] by
                reclaim_ab0_common (ab 0) a msgVer32 ht40
              ipm have hu250_48 consuming [hu250_30, hu280_24] by
                Entails.of_eq (uninit_merge_off a.futPtr 0x250 0x30 24 0x280 0x48)
              ipm update hufut_2c0 consuming [hufut0, hargs, hrec_u, hu250_48, hu298_40] by
                reclaim_fut_2c0 pl a
              ipm have hu2c1 consuming [hu2c1_7, hu2c8_16, hu2d8_500] by
                Entails.of_eq (split_u2c1_for_3b a.futPtr).symm
              ipm have hready consuming [hsret_err, hufut_2c0, hst1, hu2c1, hwaker, hpm, hrem, hloc,
                hid_own, hid_peers', hspk, hot', hlr', hopk, hsess, hcoins, hhw, hopen, hfs, hheap'] by
                (by dsimp only [MdpClosureReadyPost, MdpEnvOwn]; exact Entails.rfl :
                  _ ⊢ MdpClosureReadyPost m a.pollSretPtr a.futPtr a.cxPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
                    a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr a.kyberPreKeyStorePtr
                    a.wakerVt np' dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs none rName rDev lName lDev
                    chIdOwn chPeers' chSpk chOt' chLr' chOpk chSess tp' pa' sa')
              ipm have hout consuming [hready, hextra] by
                herr_out hres_err pa' sa' chIdOwn chPeers' chOt' chLr' chOpk chSess np' tp' (hp_ek hpa') (hs_ek hsa')
              ipm goal apply by hret_out; ipm frame
            | true =>
              dsimp only
              let chOpk' := match opkUsedOpt with
                | none => chOpk | some opkId => dirUpsert chOpk (decimalBytes opkId.toNat) []
              ipm intro pure pa3; ipm intro pure sa3; ipm intro hkpk_ok
              ipm have [pure hk3_p, hctx3, hsret, hargs, hrec, hpt, hu298_40, hst, hu2c8_16,
                hu2f0_36, hu320_36, hu380_36, hu3f0_48, hpm, hot', hlr', hopk', hopen, hfs, hheap3] from hyp hkpk_ok
              rcases hk3_p with ⟨hpa3, hsa3⟩
              ipm goal apply by hfinish_b54 chOt' chLr' chOpk' pa3 sa3
                (fun hser => by
                  dsimp only [stageBRes, mdpStageBEval]
                  rw [show (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) = sessVer from rfl,
                      show pm.message.messageVersion.zeroExtend 32 = msgVer32 from rfl, hver_eq_f]
                  simp only [Bool.false_eq_true, ↓reduceIte, htry_ok, hmk_eq, hser])
                (fun serBs hser => by
                  dsimp only [stageBRes, mdpStageBEval, chPeers', chOpk']
                  rw [show (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) = sessVer from rfl,
                      show pm.message.messageVersion.zeroExtend 32 = msgVer32 from rfl, hver_eq_f]
                  simp only [Bool.false_eq_true, ↓reduceIte, htry_ok, hmk_eq, hser])
                hpa3 hsa3
              by_cases hopk_none : opkUsedOpt = none
              · subst hopk_none; ipm frame
              · obtain ⟨opkId, hopk_eq⟩ := Option.ne_none_iff_exists'.mp hopk_none
                subst hopk_eq; ipm frame

/-- Stage-B top theorem (`b243 -> retPost []`) establishing `MdpStageBReadyOut` (`MdpClosureReadyPost`
for `mdpStageBEval`), keeping `hprev_loop` at `b307` parameterized for `prev ≠ []`. -/
theorem mdp_stage_b_b243 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre : SepProp}
    (E : MdpEnv ctx m F K pops sops abortPre) (hpool : HandshakeSmallPool onExit pl ctx m)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp) [AtomSep.IPM.ElimBupd (retPost [])]
    (a : MdpArgs) {pa sa : Nat} {nextPtr v21 v22 : BitVec 64}
    {dqCt dqR dqL dqSpk dqFs dqTape : Dfrac} {tree : FsTree}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges}
    {tape : List (BitVec 8)} {prev : List (List (BitVec 8))} {sd : ProtoSessionData}
    {kyberUsedOpt : Option (BitVec 32 × BitVec 32)} {opkUsedOpt : Option (BitVec 32)} {pko20 : List (BitVec 8)}
    (hdom : MdpStageBDom F K pops a tree pm rName rDev lName lDev chIdPeers chKpkOt chKpkLr chOpk chSess tape sd kyberUsedOpt opkUsedOpt pko20)
    (hsm_addrs : innerAddrs = pm.message.addresses)
    (hser_bnd : ∀ pt sd'', evalTryDecryptWithState F K pops sd pm.message .preKey
      rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape = .ok (pt, sd'') → sops.sessSerBounded prev (some sd''))
    (hpa : mdpStageBPhys pops sops sd pm.message.ciphertext.length ≤ pa)
    (hsa : mdpStageBSlots pops sops sd pm.message.ciphertext.length ≤ sa)
    (hret_out : ptsToUninit (ab 0) 0xc80 ∗
      MdpStageBReadyOut m F K pops sops a pa sa dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs
        rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape prev sd kyberUsedOpt opkUsedOpt ⊢
      retPost [])
    (hprev_loop : MdpPrevLoopB307Ok ctx m pops sops ab retPost tailPost a pa sa nextPtr
      dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape prev sd pko20 emp) :
    let stageBRes := mdpStageBEval F K pops sops tree.entries pm rName rDev lName lDev
      chIdOwn chIdPeers chKpkOt chKpkLr chOpk chSess tape prev sd kyberUsedOpt opkUsedOpt
    MdpStageBPre m ab a pa sa nextPtr dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs
      rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape prev sd pko20
      ctx (if stageBRes.isPanic then abortPre else emp) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 243
      [.int .w64 a.futPtr, .int .w64 (ab 0 + 0x380#64), .int .w64 a.remoteAddrPtr,
       .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64), .int .w64 v21, .int .w64 v22,
       .int .w64 a.pollSretPtr] := by
  intro stageBRes
  refine Entails.trans (by dsimp only [MdpStageBPre, stageBRes]; rw [sepConj_emp]; exact Entails.rfl)
    (mdp_stage_b_b243_gen E hpool hab retPost tailPost a (abortEnv := abortPre) (Extra := emp)
      (Out := MdpStageBReadyOut m F K pops sops a pa sa dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs
        rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape prev sd kyberUsedOpt opkUsedOpt)
      hdom hsm_addrs hser_bnd hpa hsa hret_out
      (fun hres pa' sa' c1 c2 c4 c5 c6 c7 np' tp' hpa' hsa' => ?_)
      (fun pt c1 c2 c4 c5 c6 c7 pa' sa' np' tp' hres hpa' hsa' => ?_)
      hprev_loop)
  · unfold MdpStageBReadyOut; rw [hres, sepConj_emp]
    refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa'); refine Entails.trans ?_ (sepExists_intro _ c1)
    refine Entails.trans ?_ (sepExists_intro _ c2); refine Entails.trans ?_ (sepExists_intro _ c4); refine Entails.trans ?_ (sepExists_intro _ c5)
    refine Entails.trans ?_ (sepExists_intro _ c6); refine Entails.trans ?_ (sepExists_intro _ c7); refine Entails.trans ?_ (sepExists_intro _ np')
    refine Entails.trans ?_ (sepExists_intro _ tp'); exact pure_sepConj_intro_left ⟨hpa', hsa'⟩ Entails.rfl
  · unfold MdpStageBReadyOut; rw [hres, sepConj_emp]
    refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa'); refine Entails.trans ?_ (sepExists_intro _ np')
    refine Entails.trans ?_ (sepExists_intro _ tp'); exact pure_sepConj_intro_left ⟨hpa', hsa'⟩ Entails.rfl

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3
