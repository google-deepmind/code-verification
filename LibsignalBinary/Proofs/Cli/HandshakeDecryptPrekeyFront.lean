/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a
/-!
# `message_decrypt_prekey` Stage A Top Composition (`Cli.HandshakeDecryptPrekeyFront`)
Composes `HandshakeDecryptPrekeyFront1.mdp_front_load_and_trust` (`+0x0000 -> +0x0830`),
`HandshakeDecryptPrekeyFront2.mdp_front_process_prekey_from_830` (`+0x0830 -> +0x16b4`),
the Stage-A early exits `+0x35bc` and `+0x3558` (`HandshakeDecryptPrekey1`), and the
`MdpStageBEntryPre -> MdpStageBPre` + `MdpStageBDom` bridge at `+0x16b4` in
[LibsignalBinary](../../../README.md).
-/
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToUninit fdCredit fsEntries emp_sepConj sepConj_emp sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_46Atom lanon_003f00a79e91920624d59726495b7b90_47Atom lanon_003f00a79e91920624d59726495b7b90_48Atom lanon_003f00a79e91920624d59726495b7b90_49Atom lanon_003f00a79e91920624d59726495b7b90_51Atom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustBoxSliceOwn PublicKeyAt IdentityKeyAt ProtoSessionData SignalMessageOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn OptPreKeyIdAt OptKyberPayloadOwn PreKeySignalMessageOwn PollReadyVecResultOwn DirOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (evalLoadSession evalPeerIdentity)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.HandshakeBase (messageDecryptPrekeyClosureAtom)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (evalTryDecryptWithState)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (encodeSessionStructure SessionStructureArchiveBounded)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (SimdV10To15Eq SessionTargetReady handshakeProcessPrekeyEval handshakeDecPrekeyDom handshakeDecPrekeyEval handshakeDecPrekeyPhys handshakeDecPrekeySlots)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpArgs MdpArgsValid mdp_exit_at_35bc mdp_drop_record_and_err_at_3558)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3 (MdpStageBDom MdpStageBPre mdpStageBDom_of_processPrekeyEval)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter (MdpFutureInitOwn MdpWakerCtxOwn MdpEnvOwn MdpClosureReadyPost messageDecryptPrekeyClosureSpec)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (MdpFrontArgs MdpFrontArgsValid MdpRet35bcPre MdpErr3558Pre peerTrustedBool mdp_front_load_and_trust)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (MdpStageBEntryPre)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2 (mdp_front_process_prekey_from_830)
attribute [local irreducible] CliHwStorageInv

/-- Converts `HandshakeDecryptPrekey1.MdpArgs` into `HandshakeDecryptPrekeyFront1.MdpFrontArgs` (`rfl` field projections). -/
@[expose] def toMdpFrontArgs (a : MdpArgs) : MdpFrontArgs :=
  ⟨a.pollSretPtr, a.futPtr, a.cxPtr, a.ctPtr, a.remoteAddrPtr, a.localAddrPtr,
   a.sessionStorePtr, a.identityStorePtr, a.preKeyStorePtr, a.signedPreKeyStorePtr,
   a.kyberPreKeyStorePtr, a.csprngPtr, a.wakerVt⟩

private theorem toMdpFrontArgs_valid {a : MdpArgs} (ha : MdpArgsValid a)
    (hid_80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hkpk_80 : a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64) :
    MdpFrontArgsValid (toMdpFrontArgs a) := by
  dsimp only [MdpArgsValid] at ha
  dsimp only [MdpFrontArgsValid, toMdpFrontArgs]
  tauto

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

private theorem err_post_intro {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortEnv : SepProp)
    (a : MdpArgs) (rb0 rb' : MachineRegs) (nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (pa0 sa0 paE saE : Nat)
    (herr : handshakeDecPrekeyEval F K pops sops entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape = .err)
    (hpaE : pa0 - handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ paE)
    (hsaE : sa0 - handshakeDecPrekeySlots pops sops pm.serialized.length ≤ saE) :
    MdpClosureReadyPost m a.pollSretPtr a.futPtr a.cxPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
      a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr
      a.kyberPreKeyStorePtr a.wakerVt nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries
      pm innerAddrs none rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape paE saE ⊢
    (messageDecryptPrekeyClosureSpec m F K pops sops abortEnv
      a.pollSretPtr a.futPtr a.cxPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
      a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr
      a.kyberPreKeyStorePtr a.csprngPtr a.wakerVt nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries
      pm innerAddrs rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape pa0 sa0).post rb0 rb' := by
  dsimp only [messageDecryptPrekeyClosureSpec]; rw [herr]
  refine Entails.trans ?_ (sepExists_intro _ paE); refine Entails.trans ?_ (sepExists_intro _ saE)
  refine Entails.trans ?_ (sepExists_intro _ chIdOwn); refine Entails.trans ?_ (sepExists_intro _ chIdPeers)
  refine Entails.trans ?_ (sepExists_intro _ chKpkOt); refine Entails.trans ?_ (sepExists_intro _ chKpkLr)
  refine Entails.trans ?_ (sepExists_intro _ chOpk); refine Entails.trans ?_ (sepExists_intro _ chSess)
  refine Entails.trans ?_ (sepExists_intro _ nextPtr); refine Entails.trans ?_ (sepExists_intro _ tape)
  exact pure_sepConj_intro_left ⟨hpaE, hsaE⟩ Entails.rfl

private theorem eval_err_of_untrusted {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {entries : FsPath → Option FsEntry} {pm : PreKeySignalMessage}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges}
    {tape : List (BitVec 8)} {loadOpt : Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    (hload : evalLoadSession sops.sessDec entries chSess rName rDev = some loadOpt)
    (herrT : evalPeerIdentity entries chIdPeers rName = none ∨
      ∃ peerOpt, evalPeerIdentity entries chIdPeers rName = some peerOpt ∧
        peerTrustedBool peerOpt pm.identityKey = false) :
    handshakeDecPrekeyEval F K pops sops entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape = .err := by
  unfold handshakeDecPrekeyEval; rw [hload]; dsimp only; unfold handshakeProcessPrekeyEval
  rcases herrT with h0 | ⟨peerOpt, h1, h2⟩
  · rw [h0]
  · rw [h1]; clear h1; cases peerOpt with
    | none => cases h2
    | some known =>
      dsimp only [peerTrustedBool] at h2 ⊢
      have hk : (!(known == pm.identityKey)) = true := by rw [h2]; rfl
      rw [hk]; rfl

set_option maxHeartbeats 400000 in
/-- Verifies Stage A (`+0x0000 -> +0x16b4` plus early `+0x35bc` and `+0x3558` exits to
`messageDecryptPrekeyClosureSpec.post`), establishing `MdpStageBPre` and `MdpStageBDom` at `+0x16b4#64`. -/
theorem mdp_closure_front_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre abortEnv : SepProp}
    {rb0 : MachineRegs} {rem pa0 sa0 : Nat} {nextPtr : BitVec 64}
    {dqCt dqR dqL dqSpk dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges} {tape : List (BitVec 8)}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpArgsValid a) (hid_80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hkpk_80 : a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hx0 : rb0.x0 = a.pollSretPtr) (hx1 : rb0.x1 = a.futPtr) (hx2 : rb0.x2 = a.cxPtr)
    (hrem : 1184 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hpa0 : 8000000 + 3 * pops.callPhys + sops.sessPollPhys + sops.spkPollPhys +
      sops.kpkPollPhys + 2 * sops.keyPollPhys + 2 * sops.pollPhys ≤ pa0)
    (hsa0 : 640 + 3 * pops.callSlots + sops.sessPollSlots + sops.spkPollSlots +
      sops.kpkPollSlots + 2 * sops.keyPollSlots + 2 * sops.pollSlots ≤ sa0)
    (hdom : handshakeDecPrekeyDom F K pops sops entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape)
    (hstageB : 3312 ≤ rb0.sp.toNat →
      ∀ loadOpt curr prevFinal sd kyberUsedOpt opkUsedOpt paOk saOk pko20 rOut,
        evalLoadSession sops.sessDec entries chSess rName rDev = some loadOpt →
        curr = (match loadOpt with | none => none | some (_, cu) => cu) →
        handshakeProcessPrekeyEval pops entries pm rName lName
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
            sd.sessionVersion = 4#32 ∧
            oldSd.sessionVersion = 4#32 ∧
            SessionStructureArchiveBounded oldSd) →
        MdpStageBDom F K pops a entries pm rName rDev lName lDev chIdPeers chKpkOt chKpkLr chOpk chSess
          tape sd kyberUsedOpt opkUsedOpt pko20 →
        pa0 - (8000000 + 3 * pops.callPhys + sops.sessPollPhys + sops.spkPollPhys +
          sops.kpkPollPhys + 2 * sops.keyPollPhys + 2 * sops.pollPhys) ≤ paOk →
        sa0 - (640 + 3 * pops.callSlots + sops.sessPollSlots + sops.spkPollSlots +
          sops.kpkPollSlots + 2 * sops.keyPollSlots + 2 * sops.pollSlots) ≤ saOk →
        rOut.sp = rb0.sp - 0xcf0#64 → rOut.x19 = a.futPtr → rOut.x25 = a.pollSretPtr →
        rOut.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 → rOut.x27 = a.remoteAddrPtr →
        rOut.x28 = a.cxPtr → rOut.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rOut →
        let res := handshakeDecPrekeyEval F K pops sops entries pm rName rDev lName lDev
          chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
        Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x16b4#64)
          (MdpStageBPre m a rb0 rOut rem paOk saOk nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries
            pm innerAddrs rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess
            tape prevFinal sd pko20 ctx (if res.isPanic then abortEnv else emp))
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗
            (messageDecryptPrekeyClosureSpec m F K pops sops abortEnv
              a.pollSretPtr a.futPtr a.cxPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
              a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr
              a.kyberPreKeyStorePtr a.csprngPtr a.wakerVt nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries
              pm innerAddrs rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess
              tape pa0 sa0).post rb0 rb'))
    (hmlkem : pops.allowMlKem := by trivial) :
    let res := handshakeDecPrekeyEval F K pops sops entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (rem + 3312) ∗ ptsToUninit a.pollSretPtr 48 ∗
        MdpFutureInitOwn pl a.futPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
          a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr
          a.kyberPreKeyStorePtr a.csprngPtr ∗
        MdpWakerCtxOwn a.cxPtr a.wakerVt ∗
        MdpEnvOwn m a.ctPtr a.remoteAddrPtr a.localAddrPtr a.sessionStorePtr a.identityStorePtr
          a.preKeyStorePtr a.signedPreKeyStorePtr a.kyberPreKeyStorePtr nextPtr
          dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
          chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape pa0 sa0 ∗
        (if res.isPanic then abortEnv else emp))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗
        (messageDecryptPrekeyClosureSpec m F K pops sops abortEnv
          a.pollSretPtr a.futPtr a.cxPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
          a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr
          a.kyberPreKeyStorePtr a.csprngPtr a.wakerVt nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries
          pm innerAddrs rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess
          tape pa0 sa0).post rb0 rb') := by
  dsimp only
  let res := handshakeDecPrekeyEval F K pops sops entries pm rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
  let Out := (messageDecryptPrekeyClosureSpec m F K pops sops abortEnv
    a.pollSretPtr a.futPtr a.cxPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
    a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr
    a.kyberPreKeyStorePtr a.csprngPtr a.wakerVt nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries
    pm innerAddrs rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess
    tape pa0 sa0).post rb0
  have haF : MdpFrontArgsValid (toMdpFrontArgs a) := toMdpFrontArgs_valid ha hid_80 hkpk_80
  rcases hdom with ⟨hrn_len, _, _, _, _, _, _, _, _, _, _, _, hv_sess, hv_peers, hv_id, hv_reg,
    hv_spk, hb_spk, hv_opk, hv_kpk_all, hch_peers, hch_kot, hch_klr, hch_opk, hch_sess,
    hbs_deser, hload_prev_nil, hdom_curr, hdec_ok, hbobPre⟩
  dsimp only [MdpEnvOwn]
  refine reaches_apply_sub (pksm_borrow_ik m.Block a.ctPtr dqCt pm innerAddrs) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨pad7Pm, hbPm1, hbPm2⟩
  have hbPm : a.ctPtr.toNat + 248 ≤ 2 ^ 64 ∧ pad7Pm.length = 7 := ⟨hbPm1, hbPm2⟩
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
  refine Reaches.mono_pre
    (by dsimp only [MdpFutureInitOwn, HandshakeDecryptPrekeyFront1.MdpArgsBlock, toMdpFrontArgs, Keep1, PksmRest]; sep_perm)
    (mdp_front_load_and_trust (Keep := Keep1) (rb0 := rb0) (rem := rem) (pa0 := pa0) (sa0 := sa0)
      (dqCt := dqCt) (dqR := dqR) (dqSess := .full) (dqIdPeers := .full) (dqFs := dqFs)
      (entries := entries) (ik := pm.identityKey) (rName := rName) (rDev := rDev)
      (chIdPeers := chIdPeers) (chSess := chSess)
      m (toMdpFrontArgs a) hpl hctx hm hlog hs haF hsp0 hx0 hx1 hx2 (by omega) hrn_len hv_sess hv_peers hbs_deser (by omega) (by omega) hload_prev_nil
      (fun hf_le paL saL w0 tail40 rRet hload hpaL hsaL hl40 b1 b2 b3 b4 b5 b6 hsimdR => ?_)
      (fun hf_le loadOpt curr paE saE w0 tail40 rErr hload hcurr herrT hpaE hsaE hl40 b1 b2 b3 b4 b5 b6 hsimdE => ?_)
      (fun hf_le loadOpt curr peerOpt pa2 sa2 wB0 wD0 rOk hload hcurr hpeer htrust hpa2 hsa2 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 hsimdOk => ?_))
  · have herr_ev : res = .err := by dsimp only [res]; unfold handshakeDecPrekeyEval; rw [hload]
    have hpan_f : res.isPanic = false := by rw [herr_ev]; rfl
    refine Reaches.mono_pre (by dsimp only [MdpRet35bcPre, toMdpFrontArgs]; sep_frame; try exact Entails.rfl)
      (mdp_exit_at_35bc m a (rem := rem) (optPt := none) (Out := Out rb0) hpl hctx ha hsp0 hf_le hl40 b1 b2 b3 b4 b5 b6 hsimdR ?_)
    refine Entails.trans ?_ (err_post_intro m F K pops sops abortEnv a rb0 rb0 nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape pa0 sa0 paL saL herr_ev (by unfold handshakeDecPrekeyPhys; omega) (by unfold handshakeDecPrekeySlots; omega))
    dsimp only [Keep1, PksmRest, MdpClosureReadyPost, MdpEnvOwn]; rw [hpan_f]; simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp]
    have hpk := pksm_repack_ik m.Block a.ctPtr dqCt pm innerAddrs hbPm; sep_rw [hpk]; sep_perm
  · have herr_ev : res = .err := eval_err_of_untrusted hload herrT
    have hpan_f : res.isPanic = false := by rw [herr_ev]; rfl
    refine Reaches.mono_pre (by dsimp only [MdpErr3558Pre, toMdpFrontArgs]; sep_frame; try exact Entails.rfl)
      (mdp_drop_record_and_err_at_3558 m a (rem := rem) (pa := paE) (sa := saE) (prev := []) (curr := curr) (Out := Out rb0) hpl hctx hrt_ctx hm ha hsp0 hf_le (by omega) hl40 b1 b2 b3 b4 b5 b6 hsimdE ?_)
    refine Entails.trans ?_ (err_post_intro m F K pops sops abortEnv a rb0 rb0 nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape pa0 sa0 paE saE herr_ev (by unfold handshakeDecPrekeyPhys; omega) (by unfold handshakeDecPrekeySlots; omega))
    dsimp only [Keep1, PksmRest, MdpClosureReadyPost, MdpEnvOwn]; rw [hpan_f]; simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp]
    have hpk := pksm_repack_ik m.Block a.ctPtr dqCt pm innerAddrs hbPm; sep_rw [hpk]; sep_perm
  · dsimp only [Keep1, PksmRest]
    refine reaches_apply_sub (pksm_repack_ik m.Block a.ctPtr dqCt pm innerAddrs hbPm) (by sep_frame; exact Entails.rfl) ?_
    have hcurr_or : (evalLoadSession sops.sessDec entries chSess rName rDev = some none ∧ curr = none) ∨
        (∃ prev, evalLoadSession sops.sessDec entries chSess rName rDev = some (some (prev, curr))) := by
      cases loadOpt with
      | none => exact Or.inl ⟨hload, hcurr⟩
      | some p => exact Or.inr ⟨p.1, hcurr ▸ hload⟩
    obtain ⟨hpm_bnd, hdom_pm_full, hdom_ready⟩ := hdom_curr curr hcurr_or
    refine Reaches.mono_pre (by dsimp only [toMdpFrontArgs]; sep_perm)
      (mdp_front_process_prekey_from_830 (Frame := DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ DirOwn m.Block (a.identityStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗ MdpWakerCtxOwn a.cxPtr a.wakerVt ∗ CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ (if res.isPanic then abortEnv else emp)) (rb := rOk) (rem := rem) (pa := pa2) (sa := sa2) (wB0 := wB0) (wD0 := wD0) (dqCt := dqCt) (dqLoc := dqL) (dqRem := dqR) (dqIdOwn := .full) (dqOpk := .full) (dqSpk := dqSpk) (dqKpkOt := .full) (dqKpkLr := .full) (dqFs := dqFs) (entries := entries) (chIdOwn := chIdOwn) (chIdPeers := chIdPeers) (chSpk := chSpk) (chKpkOt := chKpkOt) (chKpkLr := chKpkLr) (chOpk := chOpk) (lName := lName) (rName := rName) (lDev := lDev) (rDev := rDev) (pm := pm) (innerAddrs := innerAddrs) (peerOpt := peerOpt) (curr := curr) m (toMdpFrontArgs a) hpl hctx hrt_ctx hm hrt hlog hp hs haF hsp0 hf_le (by omega) (by omega) (by omega) hpeer htrust hpm_bnd (fun m0 p0 c0 h => ⟨(hdom_pm_full m0 p0 c0 h).1, (hdom_pm_full m0 p0 c0 h).2.1, fun hm => ((hdom_pm_full m0 p0 c0 h).2.2 hm).1⟩) hv_spk hb_spk hv_opk (fun kp hkp => ⟨(hv_kpk_all kp hkp).1, (hv_kpk_all kp hkp).2.1, (hv_kpk_all kp hkp).2.2.1, (hv_kpk_all kp hkp).2.2.2.1⟩) hv_id hv_reg hdec_ok hbobPre c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 hsimdOk
        (fun hpp_none prevE currE paE saE w0 tail40 rErr hpaE hsaE hl40 b1 b2 b3 b4 b5 b6 hsimdE => ?_)
        (fun prevFinal sd kyberUsedOpt opkUsedOpt paOk saOk pko20 rOut hpp_some hpko hpaOk hsaOk d1 d2 d3 d4 d5 d6 d7 hsimdOut => ?_)
        hmlkem)
    · have herr_ev : res = .err := by
        subst hcurr; dsimp only [res]; unfold handshakeDecPrekeyEval; rw [hload]
        cases loadOpt <;> (dsimp only at hpp_none ⊢; rw [hpp_none])
      have hpan_f : res.isPanic = false := by rw [herr_ev]; rfl
      refine Reaches.mono_pre (by dsimp only [MdpErr3558Pre, toMdpFrontArgs]; sep_frame; try exact Entails.rfl)
        (mdp_drop_record_and_err_at_3558 m a (rem := rem) (pa := paE) (sa := saE) (prev := prevE) (curr := currE) (Out := Out rb0) hpl hctx hrt_ctx hm ha hsp0 hf_le (by omega) hl40 b1 b2 b3 b4 b5 b6 hsimdE ?_)
      refine Entails.trans ?_ (err_post_intro m F K pops sops abortEnv a rb0 rb0 nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape pa0 sa0 paE saE herr_ev (by unfold handshakeDecPrekeyPhys; omega) (by unfold handshakeDecPrekeySlots; omega))
      dsimp only [MdpClosureReadyPost, MdpEnvOwn]; rw [hpan_f]; simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp]; sep_perm
    · obtain ⟨hready, hser_bnd, hver_kpk⟩ := hdom_ready prevFinal sd kyberUsedOpt opkUsedOpt hpp_some
      have hbdom : MdpStageBDom F K pops a entries pm rName rDev lName lDev chIdPeers chKpkOt chKpkLr chOpk chSess tape sd kyberUsedOpt opkUsedOpt pko20 :=
        mdpStageBDom_of_processPrekeyEval ha hid_80 hkpk_80 hrn_len hch_peers hch_kot hch_klr hch_opk hch_sess hv_peers hv_opk
          (fun kp hkp => ⟨(hv_kpk_all kp hkp).1, (hv_kpk_all kp hkp).2.2.2.2⟩) hready hpko hpp_some
      exact Reaches.mono_pre
        (by dsimp only [MdpStageBEntryPre, MdpStageBPre, MdpEnvOwn, HandshakeDecryptPrekeyFront1.MdpArgsBlock, HandshakeDecryptPrekey2a.MdpArgsBlock, toMdpFrontArgs]; sep_perm)
        (hstageB hf_le loadOpt curr prevFinal sd kyberUsedOpt opkUsedOpt paOk saOk pko20 rOut hload hcurr hpp_some (fun m0 p0 c0 h => (hdom_pm_full m0 p0 c0 h).1) hready hser_bnd hver_kpk hbdom (by omega) (by omega) d1 d2 d3 d4 d5 d6 d7 hsimdOut)

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront
