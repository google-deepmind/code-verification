/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0

/-!
# `message_decrypt_prekey` Full Closure Composition (`Cli.HandshakeDecryptPrekeyFront`, ProofLib V5)

Composes Stage A (`Front1.mdp_front_load_and_trust_b0` at `b0 -> b103`,
`Front2.mdp_front_process_prekey_from_b103` at `b103 -> b243`, plus Stage-A early exits
to `retPost []`) and Stage B (`HandshakeDecryptPrekey3.mdp_stage_b_b243_gen` at `b243 -> retPost []`)
on `Arm64.FsTree`, parameterized only over the archived-sessions loop obligation `MdpPrevLoopB307Ok`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront

open Arm64 (FsPath FsEntry FsTree)
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU8 ptsToU32 ptsToUninit fsTreeOwn
  emp_sepConj sepConj_emp sepExists_elim sepExists_intro pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (AllocaId Val)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (
  cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustBoxSliceOwn PublicKeyAt IdentityKeyAt ProtoSessionData SignalMessageOwn
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliAddressOwn OptPreKeyIdAt OptKyberPayloadOwn PreKeySignalMessageOwn DirOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (evalLoadSession evalPeerIdentity)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (evalTryDecryptWithState)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (
  encodeSessionStructure SessionStructureArchiveBounded
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  SessionTargetReady handshakeProcessPrekeyEval handshakeDecPrekeyDom handshakeDecPrekeyEval
  handshakeDecPrekeyPhys handshakeDecPrekeySlots
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpArgs MdpArgsValid MdpEnv MdpHab mdpWpBlock)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (HandshakeSmallPool)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3 (
  MdpStageBDom MdpStageBPre MdpPrevLoopB307Ok mdpStageBEval
  mdpStageBPhys_le mdpStageBSlots_le handshakeDecPrekeyEval_eq_mdpStageBEval
  mdpStageBDom_of_processPrekeyEval mdp_stage_b_b243_gen
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter (
  MdpFutureInitOwn MdpWakerCtxOwn MdpEnvOwn MdpClosureReadyPost
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  peerTrustedBool mdp_front_load_and_trust_b0
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2 (mdp_front_process_prekey_from_b103)

attribute [local irreducible] CliHwStorageInv

private theorem pksm_borrow_ik (block : BitVec 64 → Nat → SepProp) (ctPtr : BitVec 64)
    (dqCt : Dfrac) (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8))) :
    PreKeySignalMessageOwn block ctPtr dqCt pm innerAddrs ⊢
      ∃ₛ pad7 : List (BitVec 8),
        ⌜ctPtr.toNat + 248 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗
        IdentityKeyAt (ctPtr + 0xc8#64) dqCt pm.identityKey ∗
        (SignalMessageOwn block ctPtr dqCt pm.message innerAddrs ∗
          OptPreKeyIdAt (ctPtr + 0x78#64) dqCt pm.preKeyId ∗
          RustBoxSliceOwn block (ctPtr + 0x80#64) dqCt pm.serialized ∗
          OptKyberPayloadOwn block (ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
          PublicKeyAt (ctPtr + 0xa8#64) dqCt pm.baseKey ∗
          ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
          ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
          ptsToU8 (ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
          ptsTo (ctPtr + 0xf1#64) dqCt pad7) := by
  unfold PreKeySignalMessageOwn
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun hb => ?_
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  rw [pure_eq_emp hb, emp_sepConj]; sep_perm

private theorem pksm_repack_ik (block : BitVec 64 → Nat → SepProp) (ctPtr : BitVec 64)
    (dqCt : Dfrac) (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    {pad7 : List (BitVec 8)} (hb : ctPtr.toNat + 248 ≤ 2 ^ 64 ∧ pad7.length = 7) :
    (IdentityKeyAt (ctPtr + 0xc8#64) dqCt pm.identityKey ∗
      SignalMessageOwn block ctPtr dqCt pm.message innerAddrs ∗
      OptPreKeyIdAt (ctPtr + 0x78#64) dqCt pm.preKeyId ∗
      RustBoxSliceOwn block (ctPtr + 0x80#64) dqCt pm.serialized ∗
      OptKyberPayloadOwn block (ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
      PublicKeyAt (ctPtr + 0xa8#64) dqCt pm.baseKey ∗
      ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
      ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
      ptsToU8 (ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
      ptsTo (ctPtr + 0xf1#64) dqCt pad7) ⊢
      PreKeySignalMessageOwn block ctPtr dqCt pm innerAddrs := by
  unfold PreKeySignalMessageOwn
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  rw [pure_eq_emp hb, emp_sepConj]; sep_perm

private theorem eval_err_of_front1 {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {entries : FsPath → Option FsEntry} {pm : PreKeySignalMessage}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges}
    {tape : List (BitVec 8)}
    (herr : evalLoadSession sops.sessDec entries chSess rName rDev = none ∨
      ∃ loadOpt, evalLoadSession sops.sessDec entries chSess rName rDev = some loadOpt ∧
        (evalPeerIdentity entries chIdPeers rName = none ∨
         ∃ pOpt, evalPeerIdentity entries chIdPeers rName = some pOpt ∧
           peerTrustedBool pOpt pm.identityKey = false)) :
    handshakeDecPrekeyEval F K pops sops entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape = .err := by
  unfold handshakeDecPrekeyEval
  rcases herr with h0 | ⟨loadOpt, hload, herrT⟩
  · rw [h0]
  · rw [hload]; dsimp only; unfold handshakeProcessPrekeyEval
    rcases herrT with h1 | ⟨peerOpt, h1, h2⟩
    · rw [h1]
    · rw [h1]; clear h1; cases peerOpt with
      | none => cases h2
      | some known =>
        dsimp only [peerTrustedBool] at h2 ⊢
        have hk : (!(known == pm.identityKey)) = true := by rw [h2]; rfl
        rw [hk]; rfl

set_option maxHeartbeats 800000 in
/-- Verifies Stage A (`b0 -> b243` plus Stage-A early error exits to `retPost []`),
establishing `MdpStageBPre` and `MdpStageBDom` at `b243`. -/
theorem mdp_closure_front_b0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortEnv abortPre : SepProp}
    (E : MdpEnv ctx m F K pops sops abortPre)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (retPost vs)]
    (a : MdpArgs) {pa0 sa0 : Nat} {nextPtr : BitVec 64}
    {dqCt dqR dqL dqSpk dqFs dqTape : Dfrac} {tree : FsTree}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges}
    {tape : List (BitVec 8)}
    (ha : MdpArgsValid a) (hid_80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hkpk_80 : a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hpa0 : 8000000 + 3 * pops.callPhys + sops.sessPollPhys + sops.spkPollPhys +
      sops.kpkPollPhys + 2 * sops.keyPollPhys + 2 * sops.pollPhys ≤ pa0)
    (hsa0 : 640 + 3 * pops.callSlots + sops.sessPollSlots + sops.spkPollSlots +
      sops.kpkPollSlots + 2 * sops.keyPollSlots + 2 * sops.pollSlots ≤ sa0)
    (hdom : handshakeDecPrekeyDom F K pops sops tree pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape)
    (herr_out :
      handshakeDecPrekeyEval F K pops sops tree.entries pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape = .err →
      ∀ paE saE,
        pa0 - (8000000 + 3 * pops.callPhys + sops.sessPollPhys + sops.spkPollPhys +
          sops.kpkPollPhys + 2 * sops.keyPollPhys + 2 * sops.pollPhys) ≤ paE →
        sa0 - (640 + 3 * pops.callSlots + sops.sessPollSlots + sops.spkPollSlots +
          sops.kpkPollSlots + 2 * sops.keyPollSlots + 2 * sops.pollSlots) ≤ saE →
        ptsToUninit (ab 0) 3200 ∗
        MdpClosureReadyPost m a.pollSretPtr a.futPtr a.cxPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
          a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr
          a.kyberPreKeyStorePtr a.wakerVt nextPtr dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs none
          rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape paE saE ⊢
        retPost [])
    (hstageB : ∀ loadOpt curr prevFinal sd kyberUsedOpt opkUsedOpt paOk saOk pko20,
      evalLoadSession sops.sessDec tree.entries chSess rName rDev = some loadOpt →
      curr = (match loadOpt with | none => none | some (_, cu) => cu) →
      handshakeProcessPrekeyEval pops tree.entries pm rName lName
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr =
        some (prevFinal, sd, kyberUsedOpt, opkUsedOpt) →
      (∀ matched prev' curr',
        pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize = some (matched, prev', curr') →
        prev' = []) →
      SessionTargetReady F K pops sd pm rName rDev lName lDev tape →
      (∀ pt sd'',
        evalTryDecryptWithState F K pops sd pm.message .preKey
          rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape = .ok (pt, sd'') →
        sops.sessSerBounded prevFinal (some sd'')) →
      (prevFinal = [] ∨
        ∃ oldSd, prevFinal = [encodeSessionStructure oldSd] ∧
          sd.sessionVersion = 4#32 ∧ oldSd.sessionVersion = 4#32 ∧
          SessionStructureArchiveBounded oldSd) →
      MdpStageBDom F K pops a tree pm rName rDev lName lDev chIdPeers chKpkOt chKpkLr chOpk chSess
        tape sd kyberUsedOpt opkUsedOpt pko20 →
      pa0 - (8000000 + 3 * pops.callPhys + sops.sessPollPhys + sops.spkPollPhys +
        sops.kpkPollPhys + 2 * sops.keyPollPhys + 2 * sops.pollPhys) ≤ paOk →
      sa0 - (640 + 3 * pops.callSlots + sops.sessPollSlots + sops.spkPollSlots +
        sops.kpkPollSlots + 2 * sops.keyPollSlots + 2 * sops.pollSlots) ≤ saOk →
      let res := handshakeDecPrekeyEval F K pops sops tree.entries pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
      MdpStageBPre m ab a paOk saOk nextPtr dqCt dqR dqL dqSpk dqFs dqTape tree
        pm innerAddrs rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess
        tape prevFinal sd pko20 ctx (if res.isPanic then abortEnv else emp) ⊢
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 243
        [.int .w64 a.futPtr, .int .w64 (ab 0 + 0x380#64), .int .w64 a.remoteAddrPtr,
         .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64), .int .w64 0#64,
         .int .w64 LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word,
         .int .w64 a.pollSretPtr]) :
    let res := handshakeDecPrekeyEval F K pops sops tree.entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
    (ctx ∗ ptsToUninit a.pollSretPtr 48 ∗
     MdpFutureInitOwn pl a.futPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
       a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr
       a.kyberPreKeyStorePtr a.csprngPtr ∗
     ptsToUninit (ab 0) 3200 ∗
     MdpWakerCtxOwn a.cxPtr a.wakerVt ∗
     MdpEnvOwn m a.ctPtr a.remoteAddrPtr a.localAddrPtr a.sessionStorePtr a.identityStorePtr
       a.preKeyStorePtr a.signedPreKeyStorePtr a.kyberPreKeyStorePtr nextPtr
       dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs rName rDev lName lDev
       chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape pa0 sa0 ∗
     (if res.isPanic then abortEnv else emp)) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 0
      [.int .w64 a.pollSretPtr, .int .w64 a.futPtr, .int .w64 a.cxPtr] := by
  dsimp only
  let res := handshakeDecPrekeyEval F K pops sops tree.entries pm rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
  rcases hdom with ⟨hrn_len, _, _, _, _, _, _, _, _, _, _, _, hv_sess, hv_peers, hv_id, hv_reg,
    hv_spk, hb_spk, hv_opk, hv_kpk_all, hch_peers, hch_kot, hch_klr, hch_opk, hch_sess,
    hbs_deser, hload_prev_nil, hdom_curr, hdec_ok, hbobPre⟩
  ipm enter as [hctx, hsret, hfutInit, hu_all, hwaker, henv, habort]
  ipm have [hpm, hrem, hloc, hdirId, hdirPeers, hdirSpk, hdirKot, hdirKlr, hdirOpk, hdirSess,
            hcoins, hhw, hopen, hfs, hheap] consuming [henv] by
    (show MdpEnvOwn .. ⊢ _ from Entails.rfl)
  ipm have ⟨pure pad7Pm, pure hbPm, hik, hpmRest⟩ consuming [hpm] by
    pksm_borrow_ik m.Block a.ctPtr dqCt pm innerAddrs
  let PksmRest :=
    SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
    OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
    RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
    OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
    PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
    ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
    ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
    ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
    ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm
  let Keep1 :=
    PksmRest ∗ MdpWakerCtxOwn a.cxPtr a.wakerVt ∗
    CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
    DirOwn m.Block a.identityStorePtr 1#64 0 .full chIdOwn ∗
    DirOwn m.Block a.signedPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
    DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt ∗
    DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr ∗
    DirOwn m.Block a.preKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full chOpk ∗
    CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ (if res.isPanic then abortEnv else emp)
  have h0 := mdp_front_load_and_trust_b0 E hab retPost tailPost a (pa0 := pa0) (sa0 := sa0)
    (dqCt := dqCt) (dqR := dqR) (dqSess := .full) (dqIdPeers := .full) (dqFs := dqFs)
    (tree := tree) (ik := pm.identityKey) (rName := rName) (rDev := rDev)
    (chIdPeers := chIdPeers) (chSess := chSess) (Frame := Keep1)
    ha hid_80 hrn_len hv_sess hv_peers hbs_deser (by omega) (by omega) hload_prev_nil
  dsimp only [mdpWpBlock] at h0
  ipm goal apply by h0
  ipm goal split left [hctx]; · ipm goal exact hctx
  ipm goal split left [hsret]; · ipm goal exact hsret
  ipm goal split left [hfutInit]; · ipm goal exact hfutInit
  ipm goal split left [hu_all]; · ipm goal exact hu_all
  ipm goal split left [hrem]; · ipm goal exact hrem
  ipm goal split left [hik]; · ipm goal exact hik
  ipm goal split left [hdirSess]; · ipm goal exact hdirSess
  ipm goal split left [hdirPeers]; · ipm goal exact hdirPeers
  ipm goal split left [hopen]; · ipm goal exact hopen
  ipm goal split left [hfs]; · ipm goal exact hfs
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm goal split left [hpmRest, hwaker, hloc, hdirId, hdirSpk, hdirKot, hdirKlr, hdirOpk, hcoins, hhw, habort]
  · dsimp only [Keep1, PksmRest]; ipm frame
  -- Front1 error exit -> retPost []
  ipm goal split left []
  · ipm intro pure paE; ipm intro pure saE; ipm intro pure hpE; ipm intro hex
    ipm have [e01, e02, e03, e04, e05, e06, e07, e08, e09, e10, e11, e12, e13] from hyp hex
    dsimp only [Keep1, PksmRest]
    ipm have [k01, k02, k03, k04, k05, k06, k07, k08, k09, k10, k11] from hyp e13
    ipm have hpm' consuming [e07, k01] by pksm_repack_ik m.Block a.ctPtr dqCt pm innerAddrs hbPm
    have herr_ev : res = .err := eval_err_of_front1 hpE.1
    have hpan_f : res.isPanic = false := by rw [herr_ev]; rfl
    ipm have _hab consuming [k11] by
      (by rw [hpan_f]; simp only [Bool.false_eq_true, ↓reduceIte]; exact Entails.rfl :
        (if res.isPanic then abortEnv else emp) ⊢ emp)
    ipm goal apply by herr_out herr_ev paE saE (by omega) (by omega)
    dsimp only [MdpClosureReadyPost, MdpEnvOwn]
    ipm frame
  -- Front1 ok -> b103 (Front2)!
  · ipm intro pure loadOpt; ipm intro pure curr; ipm intro pure peerOpt
    ipm intro pure pa2; ipm intro pure sa2; ipm intro pure wB0; ipm intro pure wD0
    ipm intro pure hp2; ipm intro h103_in
    ipm have [o01, o02, o03, o04, o05, o06, o07, o08, o09, o10, o11, o12, o13, o14, o15, o16,
              o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31, o32] from hyp h103_in
    dsimp only [Keep1, PksmRest]
    ipm have [k01, k02, k03, k04, k05, k06, k07, k08, k09, k10, k11] from hyp o32
    ipm have hpm' consuming [o26, k01] by pksm_repack_ik m.Block a.ctPtr dqCt pm innerAddrs hbPm
    have hcurr_or : (evalLoadSession sops.sessDec tree.entries chSess rName rDev = some none ∧ curr = none) ∨
        (∃ prev, evalLoadSession sops.sessDec tree.entries chSess rName rDev = some (some (prev, curr))) := by
      cases loadOpt with
      | none => exact Or.inl ⟨hp2.1, hp2.2.1⟩
      | some p => exact Or.inr ⟨p.1, hp2.2.1 ▸ hp2.1⟩
    obtain ⟨hpm_bnd, hdom_pm_full, hdom_ready⟩ := hdom_curr curr hcurr_or
    let F103 :=
      DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
      DirOwn m.Block (a.identityStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
      MdpWakerCtxOwn a.cxPtr a.wakerVt ∗ CoinsState pl dqTape nextPtr tape ∗
      CliHwStorageInv pl ∗ (if res.isPanic then abortEnv else emp)
    have h103 := mdp_front_process_prekey_from_b103 E hab retPost tailPost a
      (pa := pa2) (sa := sa2) (wB0 := wB0) (wD0 := wD0)
      (dqCt := dqCt) (dqLoc := dqL) (dqRem := dqR) (dqIdOwn := .full) (dqOpk := .full)
      (dqSpk := dqSpk) (dqKpkOt := .full) (dqKpkLr := .full) (dqFs := dqFs)
      (tree := tree) (chIdOwn := chIdOwn) (chIdPeers := chIdPeers) (chSpk := chSpk)
      (chKpkOt := chKpkOt) (chKpkLr := chKpkLr) (chOpk := chOpk)
      (lName := lName) (rName := rName) (lDev := lDev) (rDev := rDev)
      (pm := pm) (innerAddrs := innerAddrs) (peerOpt := peerOpt) (curr := curr) (Frame := F103)
      ha hkpk_80 (by omega) (by omega) hp2.2.2.1 hp2.2.2.2.1 hpm_bnd
      (fun m0 p0 c0 h => ⟨(hdom_pm_full m0 p0 c0 h).1, (hdom_pm_full m0 p0 c0 h).2.1, fun hm => ((hdom_pm_full m0 p0 c0 h).2.2 hm).1⟩)
      hv_spk hb_spk hv_opk
      (fun kp hkp => ⟨(hv_kpk_all kp hkp).1, (hv_kpk_all kp hkp).2.1, (hv_kpk_all kp hkp).2.2.1, (hv_kpk_all kp hkp).2.2.2.1⟩)
      hv_id hv_reg hdec_ok hbobPre
      (fun paE saE hpp_none hpaE hsaE => by
        ipm enter as [e01, e02, e03, e04, e05, e06, e07, e08, e09, e10, e11, e12, e13, e14, e15, e16, e17]
        dsimp only [F103]
        ipm have [f1, f2, f3, f4, f5, f6] from hyp e17
        have herr_ev : res = .err := by
          have hc := hp2.2.1; subst hc; dsimp only [res]; unfold handshakeDecPrekeyEval; rw [hp2.1]
          cases loadOpt <;> (dsimp only at hpp_none ⊢; rw [hpp_none])
        have hpan_f : res.isPanic = false := by rw [herr_ev]; rfl
        ipm have _hab consuming [f6] by
          (by rw [hpan_f]; simp only [Bool.false_eq_true, ↓reduceIte]; exact Entails.rfl :
            (if res.isPanic then abortEnv else emp) ⊢ emp)
        ipm goal apply by herr_out herr_ev paE saE (by omega) (by omega)
        dsimp only [MdpClosureReadyPost, MdpEnvOwn]
        ipm frame)
      (fun prevFinal sd kyberUsedOpt opkUsedOpt paOk saOk pko20 hpp_some hpko hpaOk hsaOk => by
        ipm enter as [p01, p02, p03, p04, p05, p06, p07, p08, p09, p10, p11, p12, p13, p14, p15,
                      p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27]
        dsimp only [F103]
        ipm have [f1, f2, f3, f4, f5, f6] from hyp p27
        ipm have [p08a, p08b] consuming [p08] by
          LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1.u_split_ab a.futPtr 0x26c 20 24 0x280
        obtain ⟨hready, hser_bnd, hver_kpk⟩ := hdom_ready prevFinal sd kyberUsedOpt opkUsedOpt hpp_some
        have hbdom : MdpStageBDom F K pops a tree pm rName rDev lName lDev chIdPeers chKpkOt chKpkLr chOpk chSess
            tape sd kyberUsedOpt opkUsedOpt pko20 :=
          mdpStageBDom_of_processPrekeyEval ha hid_80 hkpk_80 hrn_len hch_peers hch_kot hch_klr hch_opk hch_sess
            hv_peers hv_opk (fun kp hkp => ⟨(hv_kpk_all kp hkp).1, (hv_kpk_all kp hkp).2.2.2.2⟩)
            hready hpko hpp_some
        have hsb := hstageB loadOpt curr prevFinal sd kyberUsedOpt opkUsedOpt paOk saOk pko20
          hp2.1 hp2.2.1 hpp_some (fun m0 p0 c0 h => (hdom_pm_full m0 p0 c0 h).1)
          hready hser_bnd hver_kpk hbdom (by omega) (by omega)
        dsimp only [mdpWpBlock] at hsb
        ipm goal apply by hsb
        dsimp only [MdpStageBPre, MdpEnvOwn]
        ipm frame)
    dsimp only [mdpWpBlock] at h103
    ipm goal apply by h103
    dsimp only [F103]; ipm frame

set_option maxHeartbeats 800000 in
/-- Full closure `b0 -> retPost []` composition of Stage A (`Front1` + `Front2`) and Stage B
(`HandshakeDecryptPrekey3.mdp_stage_b_b243_gen`), parameterized only over `hprev_loop` at `b307`. -/
theorem mdp_closure_b0_of_prev {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortEnv abortPre Out : SepProp}
    (E : MdpEnv ctx m F K pops sops abortPre) (hpool : HandshakeSmallPool onExit pl ctx m)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (retPost vs)]
    (a : MdpArgs) {pa0 sa0 : Nat} {nextPtr : BitVec 64}
    {dqCt dqR dqL dqSpk dqFs dqTape : Dfrac} {tree : FsTree}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges}
    {tape : List (BitVec 8)}
    (ha : MdpArgsValid a) (hid_80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hkpk_80 : a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hinner_addrs : innerAddrs = pm.message.addresses)
    (hdqFs_panic : (handshakeDecPrekeyEval F K pops sops tree.entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape).isPanic = true → dqFs = .full)
    (hdom : handshakeDecPrekeyDom F K pops sops tree pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape)
    (hpa_in : handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ pa0)
    (hsa_in : handshakeDecPrekeySlots pops sops pm.serialized.length ≤ sa0)
    (hret_out : ptsToUninit (ab 0) 0xc80 ∗ Out ⊢ retPost [])
    (herr_out :
      handshakeDecPrekeyEval F K pops sops tree.entries pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape = .err →
      ∀ pa' sa' c1 c2 c4 c5 c6 c7 np' tp',
        pa0 - handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ pa' →
        sa0 - handshakeDecPrekeySlots pops sops pm.serialized.length ≤ sa' →
        MdpClosureReadyPost m a.pollSretPtr a.futPtr a.cxPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
          a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr
          a.kyberPreKeyStorePtr a.wakerVt np' dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs none
          rName rDev lName lDev c1 c2 chSpk c4 c5 c6 c7 tp' pa' sa' ⊢ Out)
    (hok_out : ∀ pt c1 c2 c4 c5 c6 c7 pa' sa' np' tp',
      handshakeDecPrekeyEval F K pops sops tree.entries pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape = .ok (pt, c1, c2, c4, c5, c6, c7) →
      pa0 - handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ pa' →
      sa0 - handshakeDecPrekeySlots pops sops pm.serialized.length ≤ sa' →
      MdpClosureReadyPost m a.pollSretPtr a.futPtr a.cxPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
        a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr
        a.kyberPreKeyStorePtr a.wakerVt np' dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs (some pt)
        rName rDev lName lDev c1 c2 chSpk c4 c5 c6 c7 tp' pa' sa' ⊢ Out)
    (hprev_loop : ∀ loadOpt curr prevFinal sd kyberUsedOpt opkUsedOpt paOk saOk pko20,
      evalLoadSession sops.sessDec tree.entries chSess rName rDev = some loadOpt →
      curr = (match loadOpt with | none => none | some (_, cu) => cu) →
      handshakeProcessPrekeyEval pops tree.entries pm rName lName
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr =
        some (prevFinal, sd, kyberUsedOpt, opkUsedOpt) →
      SessionTargetReady F K pops sd pm rName rDev lName lDev tape →
      (prevFinal = [] ∨
        ∃ oldSd, prevFinal = [encodeSessionStructure oldSd] ∧
          sd.sessionVersion = 4#32 ∧ oldSd.sessionVersion = 4#32 ∧
          SessionStructureArchiveBounded oldSd) →
      MdpStageBDom F K pops a tree pm rName rDev lName lDev chIdPeers chKpkOt chKpkLr chOpk chSess
        tape sd kyberUsedOpt opkUsedOpt pko20 →
      pa0 - (8000000 + 3 * pops.callPhys + sops.sessPollPhys + sops.spkPollPhys +
        sops.kpkPollPhys + 2 * sops.keyPollPhys + 2 * sops.pollPhys) ≤ paOk →
      sa0 - (640 + 3 * pops.callSlots + sops.sessPollSlots + sops.spkPollSlots +
        sops.kpkPollSlots + 2 * sops.keyPollSlots + 2 * sops.pollSlots) ≤ saOk →
      MdpPrevLoopB307Ok ctx m pops sops ab retPost tailPost a paOk saOk nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape prevFinal sd pko20 emp)
    (habort : ∃ R, abortEnv ∗ fsTreeOwn .full tree ⊢ abortPre ∗ R) :
    let res := handshakeDecPrekeyEval F K pops sops tree.entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
    (ctx ∗ ptsToUninit a.pollSretPtr 48 ∗
     MdpFutureInitOwn pl a.futPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
       a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr
       a.kyberPreKeyStorePtr a.csprngPtr ∗
     ptsToUninit (ab 0) 3200 ∗
     MdpWakerCtxOwn a.cxPtr a.wakerVt ∗
     MdpEnvOwn m a.ctPtr a.remoteAddrPtr a.localAddrPtr a.sessionStorePtr a.identityStorePtr
       a.preKeyStorePtr a.signedPreKeyStorePtr a.kyberPreKeyStorePtr nextPtr
       dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs rName rDev lName lDev
       chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape pa0 sa0 ∗
     (if res.isPanic then abortEnv else emp)) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 0
      [.int .w64 a.pollSretPtr, .int .w64 a.futPtr, .int .w64 a.cxPtr] := by
  have hct_ser : pm.message.ciphertext.length ≤ pm.serialized.length + 4096 :=
    hdom.2.2.2.2.2.2.2.2.2.2.1
  refine mdp_closure_front_b0 E hab retPost tailPost a ha hid_80 hkpk_80
    (by unfold handshakeDecPrekeyPhys at hpa_in; omega)
    (by unfold handshakeDecPrekeySlots at hsa_in; omega)
    hdom
    (fun herr_ev paE saE hpaE hsaE =>
      Entails.trans (AtomSep.sepConj_mono_right _ (herr_out herr_ev paE saE chIdOwn chIdPeers
        chKpkOt chKpkLr chOpk chSess nextPtr tape
        (by unfold handshakeDecPrekeyPhys at hpa_in ⊢; omega)
        (by unfold handshakeDecPrekeySlots at hsa_in ⊢; omega))) hret_out)
    (fun loadOpt curr prevFinal sd kyberUsedOpt opkUsedOpt paOk saOk pko20
        hload hcurr hpp_some _hdom_pm hready hser_bnd hprev_arch hbdom hpaOk hsaOk => by
      dsimp only
      have hev_eq := handshakeDecPrekeyEval_eq_mdpStageBEval F K pops sops tree.entries pm rName rDev
        lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape hload
        (by subst hcurr; cases loadOpt <;> exact hpp_some)
      have hsb_phys := mdpStageBPhys_le pops sops sd hready.2.2.1 hct_ser
      have hsb_slots := mdpStageBSlots_le pops sops sd pm.message.ciphertext.length hready.2.2.2.1
      have hsb := mdp_stage_b_b243_gen E hpool hab retPost tailPost a
        (abortEnv := abortEnv) (Extra := emp) (Out := Out)
        (pa := paOk) (sa := saOk) (nextPtr := nextPtr) (v21 := 0#64)
        (v22 := LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word)
        (dqCt := dqCt) (dqR := dqR) (dqL := dqL) (dqSpk := dqSpk) (dqFs := dqFs) (dqTape := dqTape)
        (tree := tree) (pm := pm) (innerAddrs := innerAddrs)
        (rName := rName) (rDev := rDev) (lName := lName) (lDev := lDev)
        (chIdOwn := chIdOwn) (chIdPeers := chIdPeers) (chSpk := chSpk)
        (chKpkOt := chKpkOt) (chKpkLr := chKpkLr) (chOpk := chOpk) (chSess := chSess)
        (tape := tape) (prev := prevFinal) (sd := sd)
        (kyberUsedOpt := kyberUsedOpt) (opkUsedOpt := opkUsedOpt) (pko20 := pko20)
        hbdom hinner_addrs hser_bnd
        (by unfold handshakeDecPrekeyPhys at hpa_in; omega)
        (by unfold handshakeDecPrekeySlots at hsa_in; omega)
        hret_out
        (fun hres_err pa' sa' c1 c2 c4 c5 c6 c7 np' tp' hpa' hsa' => by
          rw [sepConj_emp]
          exact herr_out (hev_eq.trans hres_err) pa' sa' c1 c2 c4 c5 c6 c7 np' tp'
            (by unfold handshakeDecPrekeyPhys at hpa_in ⊢; omega)
            (by unfold handshakeDecPrekeySlots at hsa_in ⊢; omega))
        (fun pt c1 c2 c4 c5 c6 c7 pa' sa' np' tp' hres_ok hpa' hsa' => by
          rw [sepConj_emp]
          exact hok_out pt c1 c2 c4 c5 c6 c7 pa' sa' np' tp' (hev_eq.trans hres_ok)
            (by unfold handshakeDecPrekeyPhys at hpa_in ⊢; omega)
            (by unfold handshakeDecPrekeySlots at hsa_in ⊢; omega))
        (hprev_loop loadOpt curr prevFinal sd kyberUsedOpt opkUsedOpt paOk saOk pko20
          hload hcurr hpp_some hready hprev_arch hbdom hpaOk hsaOk)
        (fun hpan => by rw [hdqFs_panic (hev_eq.symm ▸ hpan)]; exact habort)
      refine Entails.trans ?_ hsb
      dsimp only [MdpStageBPre]; rw [hev_eq, sepConj_emp]; exact Entails.rfl)

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront
