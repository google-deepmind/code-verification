/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
public import LibsignalBinary.Proofs.Cli.HandshakeBase
public import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
public import LibsignalBinary.Proofs.Cli.MainExecStartup
public import LibsignalBinary.Proofs.Cli.MainExecStartup2
public import LibsignalBinary.Proofs.Cli.MainBridge8
public import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec
public import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom
public import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey
public import BugInjection.Proofs.Computational.Tier1a.RecvMutPure
public import BugInjection.Proofs.Computational.Tier1a.Witnesses
import LibsignalBinary.Specifications.Curve25519
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.Pqxdh1a
import LibsignalBinary.Proofs.Protocol.RatchetKeys1
import LibsignalBinary.Proofs.Protocol.SessionEncode1
import LibsignalBinary.Proofs.Protocol.SessionRecord1
import LibsignalBinary.Proofs.Protocol.TripleRatchet4
import LibsignalBinary.Proofs.Protocol.TripleRatchet10a
import LibsignalBinary.Proofs.Cli.AutoCliTransfer
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.LinkPureLaws
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainBridge3
import LibsignalBinary.Proofs.Cli.MainBridge5
import LibsignalBinary.Proofs.Cli.MainDeps
import LibsignalBinary.Proofs.Cli.MainExecDefs
import LibsignalBinary.Proofs.Cli.MainRunDefs
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.SmallClonePool
import LibsignalBinary.Proofs.Cli.SmallClonePool1
import LibsignalBinary.Proofs.Cli.SmallClonePool2
import LibsignalBinary.Proofs.Cli.AddressParamDefs
import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyBase
import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey4
import BugInjection.Proofs.Computational.Tier1a.FastPEParams
import BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant
import BugInjection.Proofs.Computational.Tier1a.KyberFacts
import BugInjection.Proofs.Computational.Tier1a.SpqrRecvNoDecaps

/-!
# Image-Free Leaf Helpers for `Natural/Bug33` & `Natural/Bug22` (`PrekeyRecvLeaf2`)

Companion to `PrekeyRecvLeaf` (kept separate to avoid invalidating
`PrekeyRecvLeaf.olean`):
1. `bug33_handshake_chain_clone_ok`: COMDAT-twin transport of
   `SmallClonePool2.amortized_chain_clone_raw_ok` to `Cli.handshakeChainCloneAtom`
   using `SmallClonePool.{enter,exit}_smallClonePool` with ZERO `CliHrmLoadedCtx`.
2. `bug33_decrypt_prekey_runEnv_ok`: switches `bug33_decrypt_prekey_ok`'s
   `abortEnv` from `abortPre` to any `abortEnv'` (such as `CliAbortRunEnv`),
   since `bug33DecPrekeyDom` implies `(bug33DecPrekeyEval ...).isPanic = false`.
3. `bug33_prekey_bridge`: proves `cliExecPre` and that `Bug33` accepts
   `cleanMsgOpk0` while leaving `oneTimePreKeyFile 3#32` non-empty (`≠ some []`).
4. `bug22_prekey_bridge`: proves `cliExecPre` and that `Bug22` accepts
   `cleanMsg0` with a session file differing from clean `pqRecvPrekeyModel`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 400000

namespace BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf2

open Arm64.Process (ProcessOutcome bytesOfString initFsState)
open AtomSep (
  AbiCallOk Dfrac Entails GName SepPersistent SepProp emp fsEntries
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj_mono_left
  sepConj_mono_right
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngBlock MallocngIface)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open VerifiedLibraries.MuslRust (builtin_tlsAtom)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey KeyPair PrivateKey PublicKey SignalProtocolError
)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoGames.MLKEM (kyber1024Decaps)
open CryptoVerification.E2E (
  PreKeyMessageFields encodeRecordUnderExtras wirePrekey
)
open CryptoVerification.SignalSession (
  Inputs Outcome OutcomeMatchesProcess cliProcessInputs filesOf fsView
  oneTimePreKeyFile partyAddress pqRecvInputs realCrypto realPEParams
  realPqxdhPrims sessionFile stdinCapBytes
)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement)
open LibsignalBinary.Proofs.Runtime.Spec (
  RuntimeLoadedCtx RuntimeSatisfiesModule
)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoChainData ProtoSessionData
)
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (
  PlRemap codeAtomLoaded_of_checkTwin
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmPlacement handshakeDecryptPrekeySym
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (
  CliExtProtocol CliProtocolModelOps
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (
  CliExtStoresSpqr CliStoresSpqrOps
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeChainCloneAtom)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmModelOps DirChanges HrmEval handshakeDecryptPrekeySpec
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps cliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (cliStartupPlacement_of_full)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  RcsSeedInv SessionDataBounded SessionDataParts dirValidRead_pqInputsFor
  sessionDataBounded_of_parts sessionDataParts_hsTryDecrypt
  spkFileBounded_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  commit_prekey_recv_fsView_for pksmParse_bounds
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  bundleFlat_nil cliExecEval cliExecPre cliExec_valid_of_run
  nil_dirs_bundle pkToE?_inv
)
open LibsignalBinary.Proofs.Cli.MainDeps (hrmStackMax)
open LibsignalBinary.Proofs.Cli.MainExecStartup (
  cliMkMallocngGib2 cliMkMallocngGib2Raw cliShaHwStorageInv
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  amortizedProtoChainClonePhys amortizedProtoChainCloneSlots chainCloneAtom
)
open LibsignalBinary.Proofs.Cli.SmallClonePool (
  SmallClonePoolHeap enter_smallClonePool exit_smallClonePool
  rust_alloc_amortized_in_runtime_ctx smallClonePoolHeap_mono
)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (
  SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS
)
open LibsignalBinary.Proofs.Cli.SmallClonePool2 (
  amortized_chain_clone_raw_ok
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  addrOfParty pqInputsFor pqRecvInputsFor pqxdhPartyInSpecDomainFor_partyAddress_iff
  validAddressPair_partyAddress
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyBase (
  bug33_memcpy_uninit_ok
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey4 (
  Bug33FreshBobSd bug33ChainCloneSpec
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey (
  Bug33DecryptLoadedCtx bug33DecPrekeyDom bug33DecPrekeyEval
  bug33_decrypt_prekey_ok
)
open BugInjection.Proofs.Computational.Tier1a.FastPEParams (partyAddrsAB)
open BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant (
  pqxdhBobEvalOf
)
open BugInjection.Proofs.Computational.Tier1a.KyberFacts (
  kyber1024DecapsTerminates_compSk
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec (
  recvMutStoresSpqrOps recvPrekeyOnlyHrmOps spqrRecvNoHdrDomBool
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom (
  bug22ConsumeMkDom cleanMsg0_spqrRecvNoHdrDom_bool
  cleanMsgOpk0_spqrRecvNoHdrDom_bool cliExec_freshBob_prekey_bridge
  pqxdhDeriveKeys_lengths recvBug22Ops recvCleanOps
  sessionDataParts_hsTryDecrypt_bug22 sessionDataParts_of_pqxdhBobEval
  sessionTargetReady_and_post_of_parts_noExcuse spqrRecvNoHdrDom_of_bobSd
)
open BugInjection.Proofs.Computational.Tier1a.RecvMutPure (
  abSendAddrs_eq_partyAddrsAB aliceAddrDev aliceAddrName aliceIk0 bobAddrDev
  bobAddrName bobIdSk0 bobIk0 bobOpkKp0 bobSpkKp0 bug22SessBytesFast
  bug22SessBytesFast_isSome bug22SessBytesFast_ne_clean bug33TryFast
  bug33TryFast_isOk cleanPksm0 cleanPksm0_eq cleanPksmOpk0 cleanPksmOpk0_eq
  createChainEvalFast_eq evalBobFast evalIsSelfSend_false_of_iks
  evalTryDecryptHsFast_eq mkBobSd pqxdhAcceptEvalFast pqxdhAcceptEvalFast_eq
  spqrInitB2AFast_eq
)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  bobSt0 bobSt0Opk bobSt0Opk_inSpecDomain bobSt0_inSpecDomain cleanMsg0
  cleanMsgOpk0 clean_cleanMsg0_isSome kpk9 opk3Priv optOptGet recvCoins0
  spk7Priv spk7Sig
)
open scoped LibsignalBinary.Proofs.Common.RflKernel

/-! ## 1. `Bug33` `Chain::clone` Transport & `abortEnv` Switch -/

private def bug33ChainCloneRemap : PlRemap :=
  { atoms := [(chainCloneAtom.id, .atom handshakeChainCloneAtom.id 0)] }

/-- Zero-`CliHrmLoadedCtx` contract for `Cli.handshakeChainCloneAtom` backed by
`cliMkMallocngGib2` via `SmallClonePool.{enter,exit}_smallClonePool` and
COMDAT-twin transport of `SmallClonePool2.amortized_chain_clone_raw_ok`. -/
theorem bug33_handshake_chain_clone_ok {pl : LinkPlacement}
    {entryAddr phdrAddr sp0 : BitVec 64} {phnum : Nat}
    {ctx : SepProp} [SepPersistent ctx]
    {i : Inputs} {P : Outcome → Prop} {γ : GName}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hchain_code : ctx ⊢ CodeAtomLoaded handshakeChainCloneAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢
      (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i P phdrAddr
        phnum γ).Ctx)
    (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i P
      phdrAddr phnum γ
    AbiCallOk onExit (pl.atomAddr handshakeChainCloneAtom.id) ctx
      (bug33ChainCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq ch pa sa
        m.mallocStackNeed) := by
  intro onExit m
  let hplStart := cliStartupPlacement_of_full hfull
  let hplHrm := hfull.cliAll.hrm
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl)
    hplHrm.runtime hrt
  have hmem := fun bs => bug33_memcpy_uninit_ok (onExit := onExit) (pl := pl)
    dq bs hplHrm.runtime hrt
  have hmRaw : ctx ⊢
      (cliMkMallocngGib2Raw hplStart sp0 i P phdrAddr phnum γ).Ctx := hm
  have halloc := fun pa' sa' =>
    rust_alloc_amortized_in_runtime_ctx (onExit := onExit) (pl := pl)
      hplStart.full.mallocng _ _ _ _ _ _ γ hplHrm.runtime hrt hmRaw pa' sa'
  have hraw := amortized_chain_clone_raw_ok (pl := bug33ChainCloneRemap.apply pl)
    (SmallClonePoolHeap γ pl) (MallocngBlock γ) 4880 srcBlock sretPtr srcPtr
    dq ch (pa - SMALL_POOL_ENTRY_PHYS) (sa - SMALL_POOL_ENTRY_SLOTS)
    (Entails.trans hchain_code
      (codeAtomLoaded_of_checkTwin (m := bug33ChainCloneRemap)
        (aSrc := handshakeChainCloneAtom) (aDst := chainCloneAtom)
        (by rfl_kernel)))
    (bug33ChainCloneRemap.apply_no_veneers hplHrm.no_veneers chainCloneAtom.id)
    hshim hmem smallClonePoolHeap_mono halloc
  have haddr : (bug33ChainCloneRemap.apply pl).atomAddr chainCloneAtom.id =
      pl.atomAddr handshakeChainCloneAtom.id := by
    rw [bug33ChainCloneRemap.apply_atomAddr_of_lookup pl _
      (t := .atom handshakeChainCloneAtom.id 0) (by rfl_kernel)]
    simp only [AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]
  rw [haddr] at hraw
  refine AbiCallOk.conseq
    (by dsimp only [bug33ChainCloneSpec,
          LibsignalBinary.Proofs.Cli.SmallClonePool2.amortizedChainCloneSpec,
          AtomSep.AbiSpec.frame, m, cliMkMallocngGib2, cliMkMallocngGib2Raw,
          LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a.mallocngWithFrame,
          VerifiedLibraries.Mallocng.mkMallocngIfaceGib2]; omega)
    (fun rb => ?_) (fun _ _ => ?_)
    (AbiCallOk.frame (cliShaHwStorageInv pl) hraw)
  · dsimp only [bug33ChainCloneSpec,
      LibsignalBinary.Proofs.Cli.SmallClonePool2.amortizedChainCloneSpec,
      AtomSep.AbiSpec.frame, m, cliMkMallocngGib2, cliMkMallocngGib2Raw,
      LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a.mallocngWithFrame,
      VerifiedLibraries.Mallocng.mkMallocngIfaceGib2]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hs104, hbnd, hpa, hsa⟩ => ?_
    have hpa' : amortizedProtoChainClonePhys ch ≤ pa - SMALL_POOL_ENTRY_PHYS := by
      omega
    have hsa' : amortizedProtoChainCloneSlots ch ≤ sa - SMALL_POOL_ENTRY_SLOTS := by
      omega
    have hpaEq : pa = (pa - SMALL_POOL_ENTRY_PHYS) + SMALL_POOL_ENTRY_PHYS := by
      omega
    have hsaEq : sa = (sa - SMALL_POOL_ENTRY_SLOTS) + SMALL_POOL_ENTRY_SLOTS := by
      omega
    have hent := enter_smallClonePool γ pl (pa - SMALL_POOL_ENTRY_PHYS)
      (sa - SMALL_POOL_ENTRY_SLOTS)
    rw [← hpaEq, ← hsaEq] at hent
    refine Entails.trans ?_
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hx0, hx1, hs104, hbnd, hpa', hsa'⟩
        Entails.rfl))
    sep_rw [hent]; sep_perm
  · dsimp only [bug33ChainCloneSpec,
      LibsignalBinary.Proofs.Cli.SmallClonePool2.amortizedChainCloneSpec,
      AtomSep.AbiSpec.frame, m, cliMkMallocngGib2, cliMkMallocngGib2Raw,
      LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a.mallocngWithFrame,
      VerifiedLibraries.Mallocng.mkMallocngIfaceGib2]
    have hex := exit_smallClonePool γ pl
      (pa - SMALL_POOL_ENTRY_PHYS - amortizedProtoChainClonePhys ch)
      (sa - SMALL_POOL_ENTRY_SLOTS - amortizedProtoChainCloneSlots ch)
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _
      (sepConj_mono_right _ hex))) ?_
    sep_perm

private theorem bug33DecPrekeyEval_isPanic_false
    {F : CryptoGames.LibsignalSession.ShaCompress}
    {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {entries : Arm64.FsPath → Option Arm64.FsEntry} {pm : PreKeySignalMessage}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {lName : List (BitVec 8)} {lDev : BitVec 8}
    {c1 c2 c3 c4 c5 c6 c7 : DirChanges} {tape : List (BitVec 8)}
    (hdom : bug33DecPrekeyDom F K pops sops entries pm rName rDev lName lDev
      c1 c2 c3 c4 c5 c6 c7 tape) :
    (bug33DecPrekeyEval F K pops sops entries pm rName rDev lName lDev
      c1 c2 c3 c4 c5 c6 c7 tape).isPanic = false := by
  rcases hdom with ⟨_, _, _, _, _, _, _, _, hload_none, _,
    ⟨peerOpt, hpeer, htrusted⟩, _, hpm_false, hver_ne3,
    kp, opkId, spkRec, ourSpkKp, kpkRec, kpkPub, kpkSec, opkRec, ourOpkKp,
    ourIk, ourIdSk, bobSd0, localRegId, pt, sd'', chOt', chLr', serBs,
    hkp_eq, hopk_id, _, _, hspk, hspk_dec, _, _, _, _, hkpk, hkem, _, hopk,
    hopk_dec, _, hid, _, _, hbob, _, hprom_nil, _, hlr, hfresh, _, _, _, htry_ok, _,
    hmk_ok, _, hser_ok⟩
  have hv3_f : (pm.messageVersion == 3#8) = false := beq_false_of_ne hver_ne3
  have hver_eq := hfresh.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hne_f :
      ((if bobSd0.sessionVersion == 0#32 then 2#32 else bobSd0.sessionVersion) !=
        pm.message.messageVersion.zeroExtend 32) = false := by
    simpa using hver_eq
  unfold bug33DecPrekeyEval
    LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeProcessPrekeyEval
  cases peerOpt with
  | none =>
    simp only [hload_none, hpeer, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, hpm_false, hv3_f, hspk, hspk_dec, hkp_eq, hkpk, hkem,
      hopk_id, hopk, hopk_dec, Except.toOption, Option.map_some, hid, hbob,
      hlr, hprom_nil, hne_f, htry_ok, hmk_ok, hser_ok, HrmEval.isPanic]
  | some k =>
    have hk_eq : (k == pm.identityKey) = true := htrusted
    simp only [hload_none, hpeer, hk_eq, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, hpm_false, hv3_f, hspk, hspk_dec, hkp_eq, hkpk, hkem,
      hopk_id, hopk, hopk_dec, Except.toOption, Option.map_some, hid, hbob,
      hlr, hprom_nil, hne_f, htry_ok, hmk_ok, hser_ok, HrmEval.isPanic]

/-- Wrapper around `bug33_decrypt_prekey_ok` that switches the `abortEnv`
argument of `handshakeDecryptPrekeySpec` from `abortPre` to any `abortEnv'`
(e.g. `CliAbortRunEnv`), since `bug33DecPrekeyDom` excludes panics. -/
theorem bug33_decrypt_prekey_runEnv_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (F : CryptoGames.LibsignalSession.ShaCompress)
    (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (hops : CliHrmModelOps) (abortPre abortEnv' : SepProp)
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac)
    (entries : Arm64.FsPath → Option Arm64.FsEntry)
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
    (hdom : hops.decPrekeyDom = bug33DecPrekeyDom F K pops sops := by rfl)
    (heval : hops.decPrekeyEval = bug33DecPrekeyEval F K pops sops := by rfl)
    (hphys :
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeyPhys
        pops sops pm.serialized.length ≤ hops.hrmPhys pm.serialized.length := by
      omega)
    (hslots :
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeySlots
        pops sops pm.serialized.length ≤ hops.hrmSlots pm.serialized.length := by
      omega)
    (hstack :
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeyStack
        m pops sops ≤ hops.hrmStack := by omega)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m hops abortEnv' sretPtr ctPtr remotePtr
        localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr dqCt dqR dqL dqSpk
        dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev chIdOwn
        chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) := by
  have hbase := bug33_decrypt_prekey_ok m F K pops sops hops abortPre sretPtr
    ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr dqCt
    dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail
    slotsAvail hpl hndef_mc hctx hrt hm hrts hchain hp hs hdom heval hphys
    hslots hstack hevict hcommit hmlkem
  refine AbiCallOk.conseq
    (by dsimp only [handshakeDecryptPrekeySpec]; exact Nat.le_refl _)
    (fun rb => ?_) (fun _ _ => ?_) hbase
  · dsimp only [handshakeDecryptPrekeySpec]
    refine pure_sepConj_elim_left fun h => ?_
    have hdom' : bug33DecPrekeyDom F K pops sops entries pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape := by
      rw [← hdom]; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hnp : (hops.decPrekeyEval entries pm rName rDev lName lDev chIdOwn
        chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape).isPanic = false := by
      rw [heval]; exact bug33DecPrekeyEval_isPanic_false hdom'
    simp only [hnp, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact pure_sepConj_intro_left h Entails.rfl
  · dsimp only [handshakeDecryptPrekeySpec]; exact Entails.rfl

/-! ## 2. Shared Pure Helpers for `Bug33` & `Bug22` -/

private theorem pkMeta_of_canonical
    {pm : PreKeySignalMessage} {m : PreKeyMessageFields}
    (hparse : CryptoVerification.SignalSession.Cli.RunProofs.Pksm.pksmParse
      m.bytes = some pm)
    (hin : m.inner.length < 2 ^ 64)
    (hinner : (match CryptoGames.LibsignalSession.SignalMessage.tryFrom
        CryptoVerification.LibsignalProtoCodec.protoSignalCodec m.inner with
      | .ok sm => sm.messageVersion == 4#8
      | .error _ => false) = true)
    (hcap : (wirePrekey :: m.bytes).length ≤ stdinCapBytes) :
    LibsignalBinary.Proofs.Cli.Spec.pkToE? pm = some m ∧
    pm.message.messageVersion = 4#8 ∧
    (wirePrekey :: m.bytes).length ≤ stdinCapBytes := by
  cases htry : CryptoGames.LibsignalSession.SignalMessage.tryFrom
      CryptoVerification.LibsignalProtoCodec.protoSignalCodec m.inner with
  | error _ => rw [htry] at hinner; cases hinner
  | ok inner =>
    rw [htry] at hinner; simp only [beq_iff_eq] at hinner
    obtain ⟨pm', hparse', hpk', hmsg', _⟩ :=
      (LibsignalBinary.Proofs.Cli.MainBridge5.pksmParse_canonical_bytes m hin).2
        inner htry
    have hpm : pm' = pm := Option.some.inj (hparse'.symm.trans hparse)
    subst hpm
    exact ⟨hpk', by rw [hmsg']; exact hinner, hcap⟩

private theorem preKeyMsg_bytes_len_le (m : PreKeyMessageFields)
    (h1 : (CryptoGames.LibsignalSessionApi.Prost.uint32Field 1 m.opkId).length ≤ 16)
    (h5 : (CryptoGames.LibsignalSessionApi.Prost.uint32Field 5
      (some m.regId)).length ≤ 16)
    (h6 : (CryptoGames.LibsignalSessionApi.Prost.uint32Field 6
      (some m.spkId)).length ≤ 16)
    (h7 : (CryptoGames.LibsignalSessionApi.Prost.uint32Field 7
      (some m.kpkId)).length ≤ 16)
    (h4 : (CryptoGames.LibsignalSessionApi.Prost.varint m.inner.length).length ≤ 16)
    (hin : m.inner.length ≤ 100000) :
    (wirePrekey :: m.bytes).length ≤ stdinCapBytes := by
  simp only [PreKeyMessageFields.bytes,
    CryptoGames.LibsignalSessionApi.ProtoPreKeySignalMessage.encode,
    CryptoGames.LibsignalSessionApi.Prost.bytesField,
    CryptoVerification.E2E.djbKey, CryptoVerification.E2E.kyberKey,
    List.length_cons, List.length_append, List.Vector.toList_length]
  have hk2 : (CryptoGames.LibsignalSessionApi.Prost.key 2 2).length +
      (CryptoGames.LibsignalSessionApi.Prost.varint (32 + 1)).length ≤ 16 := by
    decide +kernel
  have hk3 : (CryptoGames.LibsignalSessionApi.Prost.key 3 2).length +
      (CryptoGames.LibsignalSessionApi.Prost.varint (32 + 1)).length ≤ 16 := by
    decide +kernel
  have hk4 : (CryptoGames.LibsignalSessionApi.Prost.key 4 2).length ≤ 16 := by
    decide +kernel
  have hk8 : (CryptoGames.LibsignalSessionApi.Prost.key 8 2).length +
      (CryptoGames.LibsignalSessionApi.Prost.varint (1568 + 1)).length ≤ 16 := by
    decide +kernel
  have hcap : stdinCapBytes = 1048576 := rfl
  omega

private theorem cleanPksm0_meta :
    LibsignalBinary.Proofs.Cli.Spec.pkToE? cleanPksm0 = some cleanMsg0 ∧
    cleanPksm0.message.messageVersion = 4#8 ∧
    (wirePrekey :: cleanMsg0.bytes).length ≤ stdinCapBytes :=
  pkMeta_of_canonical cleanPksm0_eq (by decide) (by decide +kernel)
    (preKeyMsg_bytes_len_le cleanMsg0 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide))

private theorem cleanPksmOpk0_meta :
    LibsignalBinary.Proofs.Cli.Spec.pkToE? cleanPksmOpk0 = some cleanMsgOpk0 ∧
    cleanPksmOpk0.message.messageVersion = 4#8 ∧
    (wirePrekey :: cleanMsgOpk0.bytes).length ≤ stdinCapBytes :=
  pkMeta_of_canonical cleanPksmOpk0_eq (by decide) (by decide +kernel)
    (preKeyMsg_bytes_len_le cleanMsgOpk0 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide))

private theorem ite_err_eq_ok {α β : Type} {p : Prop} [Decidable p]
    {e : α} {t : Except α β} {x : β}
    (h : (if p then .error e else t) = .ok x) : t = .ok x := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h; cases h
  · simp only [hp, ↓reduceIte] at h; exact h

private theorem pqxdhAcceptEval_lengths {oSk : PrivateKey} {oSpk : KeyPair}
    {tIk : IdentityKey} {tEk : PublicKey} {kSec ctBs : List (BitVec 8)}
    {oOpk : Option KeyPair} {rk : List (BitVec 8)} {ck : ChainKey}
    {pqr : List (BitVec 8)}
    (h : LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhAcceptEval realCrypto.F
        kyber1024Decaps oSk oSpk tIk tEk kSec ctBs oOpk = .ok (rk, ck, pqr)) :
    rk.length = 32 ∧ pqr.length = 32 := by
  unfold LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhAcceptEval at h
  have h := ite_err_eq_ok h; have h := ite_err_eq_ok h
  have h := ite_err_eq_ok h; have h := ite_err_eq_ok h
  have hder : ∀ secrets,
      LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhDeriveKeys realCrypto.F
        secrets = (rk, ck, pqr) → rk.length = 32 ∧ pqr.length = 32 := by
    intro s hs; have hl := pqxdhDeriveKeys_lengths realCrypto.F s
    rw [hs] at hl; exact hl
  cases oOpk with
  | none =>
    dsimp only at h
    cases ctBs with
    | nil => cases h
    | cons _ _ =>
      dsimp only at h
      have h := ite_err_eq_ok h; have h := ite_err_eq_ok h
      injection h with h'; exact hder _ h'
  | some opk =>
    dsimp only at h
    by_cases h4 : ((CryptoGames.RFC7748.x25519Ref opk.privateKey.bytes
        tEk.bytes).toList == List.replicate 32 0#8) = true
    · simp only [h4, ↓reduceIte] at h; cases h
    · simp only [h4] at h
      cases ctBs with
      | nil => cases h
      | cons _ _ =>
        dsimp only at h
        have h := ite_err_eq_ok h; have h := ite_err_eq_ok h
        injection h with h'; exact hder _ h'

private theorem bobSd_of_cleanAccept (theirEk : PublicKey)
    (ctBs : List (BitVec 8)) (opk : Option KeyPair) (msgPq : List (BitVec 8))
    (hbool : (match evalBobFast pqxdhAcceptEvalFast theirEk ctBs opk with
      | .ok sd => spqrRecvNoHdrDomBool sd.pqRatchetState msgPq
      | .error _ => false) = true) :
    ∃ bobSd0 bobSd,
      pqxdhBobEvalOf
        (LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhAcceptEval realCrypto.F
          kyber1024Decaps)
        LibsignalBinary.Proofs.Cli.LinkBudgets.cliSpqrInitB2A
        bobIk0 bobIdSk0 bobSpkKp0 aliceIk0 theirEk kpk9.pub.toList
        kpk9.sec.toList ctBs opk false bobSpkKp0 = .ok bobSd0 ∧
      mkBobSd bobSd0 = bobSd ∧
      (SessionDataParts bobSd ∧
        LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight.TopStateTight
          realCrypto.F realPqxdhPrims.K bobSd.pqRatchetState ∧
        bobSd.sessionVersion = 4#32 ∧ bobSd.receiverChains = []) ∧
      bobSd.localIdentityPublic = bobIk0.serialize ∧
      bobSd.remoteIdentityPublic = aliceIk0.serialize ∧
      spqrRecvNoHdrDomBool bobSd.pqRatchetState msgPq = true ∧
      evalBobFast pqxdhAcceptEvalFast theirEk ctBs opk = .ok bobSd := by
  cases hbob : evalBobFast pqxdhAcceptEvalFast theirEk ctBs opk with
  | error e => rw [hbob] at hbool; cases hbool
  | ok bobSd =>
    rw [hbob] at hbool
    have hbob_real : (pqxdhBobEvalOf
        (LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhAcceptEval realCrypto.F
          kyber1024Decaps)
        LibsignalBinary.Proofs.Cli.LinkBudgets.cliSpqrInitB2A
        bobIk0 bobIdSk0 bobSpkKp0 aliceIk0 theirEk kpk9.pub.toList
        kpk9.sec.toList ctBs opk false bobSpkKp0).map mkBobSd = .ok bobSd := by
      have h1 := hbob; unfold evalBobFast at h1
      rw [pqxdhAcceptEvalFast_eq,
        funext (fun u => funext (fun k => spqrInitB2AFast_eq u k))] at h1
      exact h1
    cases hraw : pqxdhBobEvalOf
        (LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhAcceptEval realCrypto.F
          kyber1024Decaps)
        LibsignalBinary.Proofs.Cli.LinkBudgets.cliSpqrInitB2A
        bobIk0 bobIdSk0 bobSpkKp0 aliceIk0 theirEk kpk9.pub.toList
        kpk9.sec.toList ctBs opk false bobSpkKp0 with
    | error e => rw [hraw] at hbob_real; cases hbob_real
    | ok sd0 =>
      rw [hraw] at hbob_real; injection hbob_real with hmk
      obtain ⟨hp, ht, hv, hrc, hlik, hrik⟩ :=
        sessionDataParts_of_pqxdhBobEval (rReg := 1111#32) (lReg := 2222#32) hraw
          (fun _ _ _ h => pqxdhAcceptEval_lengths h)
      refine ⟨sd0, bobSd, rfl, hmk, ?_, ?_, ?_, hbool, rfl⟩
      · subst hmk; exact ⟨hp, ht, hv, hrc⟩
      · subst hmk; exact hlik
      · subst hmk; exact hrik

private theorem applyTrProto_trSessionAfter_of {pops : CliProtocolModelOps}
    (hsa : pops.trSessionAfter = cliProtocolOps.trSessionAfter)
    (tr : CryptoGames.LibsignalSession.TripleRatchet (List (BitVec 8)))
    (sd : ProtoSessionData) :
    LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto tr
      (pops.trSessionAfter sd) =
    LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto tr sd := by
  rw [hsa]
  change LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto tr
    (LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trSessionAfter sd) = _
  unfold LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trSessionAfter
  split_ifs
  · cases LibsignalBinary.Proofs.Protocol.TripleRatchet10a.protoOptSenderChainDecode
      sd.senderChain <;> rfl
  · rfl

private theorem trExtract_inv_of_bobParts {pops : CliProtocolModelOps}
    (htrEx : pops.trExtract = cliProtocolOps.trExtract)
    {sd : ProtoSessionData}
    (ht : LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight.TopStateTight
      realCrypto.F realPqxdhPrims.K sd.pqRatchetState)
    (hrc : sd.receiverChains = []) :
    ∀ selfS tr, pops.trExtract sd selfS = .ok tr →
      RcsSeedInv tr.ratchet.receiverChains ∧
      LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight.TopStateTight
        realCrypto.F realPqxdhPrims.K tr.pqrState ∧
      (selfS = false → tr.ratchet.maxForwardJumps ≤ 25000) := by
  rw [htrEx]
  intro selfS tr htr
  change LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trExtract sd selfS =
    .ok tr at htr
  unfold LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trExtract at htr
  split_ifs at htr with h32
  · cases hsc : LibsignalBinary.Proofs.Protocol.TripleRatchet10a.protoOptSenderChainDecode
        sd.senderChain with
    | error _ => rw [hsc] at htr; cases htr
    | ok optSc =>
      rw [hsc] at htr; dsimp only at htr
      cases hl : LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.decodeIdentityKey
          sd.localIdentityPublic with
      | error _ => rw [hl] at htr; cases htr
      | ok localIk =>
        rw [hl] at htr; dsimp only at htr
        cases hr : LibsignalBinary.Proofs.Protocol.TripleRatchet4.protoRemoteIkDecode
            sd.remoteIdentityPublic with
        | error _ => rw [hr] at htr; cases htr
        | ok optR =>
          rw [hr] at htr
          cases optR with
          | none => cases htr
          | some remoteIk =>
            injection htr with htr'; subst htr'
            exact ⟨by simp [hrc, RcsSeedInv], ht, fun hf => by
              subst hf
              dsimp only [LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trMaxForwardJumps]
              decide⟩

private theorem spqrRecvNoHdrDom_of_pops (pops : CliProtocolModelOps)
    (htrEx : pops.trExtract = cliProtocolOps.trExtract)
    (hspqr : pops.spqrRecvTerminates =
      BugInjection.Proofs.Computational.Tier1a.SpqrRecvNoDecaps.SpqrRecvNoHdrDom)
    {sd : ProtoSessionData} {msgBs : List (BitVec 8)}
    (hbool : spqrRecvNoHdrDomBool sd.pqRatchetState msgBs = true) :
    ∀ selfS tr, pops.trExtract sd selfS = .ok tr →
      pops.spqrRecvTerminates tr.pqrState msgBs := by
  rw [htrEx, hspqr]; exact spqrRecvNoHdrDom_of_bobSd hbool

private theorem clampScalarBytes_eq_ratchet (sk : List.Vector (BitVec 8) 32) :
    VerifiedLibraries.Common.clampScalarBytes sk.toList =
      (CryptoGames.Ratchet.clampScalar sk).toList := by
  rcases sk with ⟨s, hs⟩
  rcases s with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (exfalso; simp at hs; done)
  rfl

private theorem curveKeyPairDecode_keyPairOf (sk : List.Vector (BitVec 8) 32) :
    LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.curveKeyPairDecode
      (CryptoVerification.E2E.djbKey
        (CryptoVerification.E2E.keyPairOf realCrypto sk).publicKey.bytes)
      sk.toList = .ok (CryptoVerification.E2E.keyPairOf realCrypto sk) := by
  unfold LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.curveKeyPairDecode
  rw [LibsignalBinary.Proofs.Cli.MainBridge5.deserialize_djbKey]
  simp only [sk.toList_length, ↓reduceDIte, Except.ok.injEq]
  unfold CryptoVerification.E2E.keyPairOf; dsimp only; congr 2
  exact Subtype.ext (clampScalarBytes_eq_ratchet sk)

private theorem kemKeyPairOpt_kyberKey (pub : List.Vector (BitVec 8) 1568)
    (sec : List.Vector (BitVec 8) 3168) :
    LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.kemKeyPairOpt
      (CryptoVerification.E2E.kyberKey pub) (0x08#8 :: sec.toList) =
      some (pub.toList, sec.toList) := by
  unfold LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.kemKeyPairOpt
    CryptoVerification.E2E.kyberKey
  simp [pub.toList_length, sec.toList_length]

/-! ## 3. `Natural/Bug33` Pure + Domain Evaluation Bridge -/

private theorem bug33_pqRatchetState_bounds_bool :
    (match evalBobFast pqxdhAcceptEvalFast ⟨Witnesses.baseKey0⟩
        (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0)
        (some bobOpkKp0) with
     | .ok sd => decide (1 ≤ sd.pqRatchetState.length ∧ sd.pqRatchetState.length ≤ 262144)
     | .error _ => false) = true := by
  decide +kernel

private theorem bug33FreshBobSd_of_bobEval
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {ourSpkKp : KeyPair}
    {theirIk : IdentityKey} {theirEk : PublicKey}
    {kPub kSec ctBs : List (BitVec 8)} {oOpk : Option KeyPair}
    {selfS : Bool} {ourRKp : KeyPair} {sd0 bobSd : ProtoSessionData}
    (hraw : pqxdhBobEvalOf
      (LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhAcceptEval realCrypto.F
        kyber1024Decaps)
      LibsignalBinary.Proofs.Cli.LinkBudgets.cliSpqrInitB2A
      ourIk ourIdSk ourSpkKp theirIk theirEk kPub kSec ctBs oOpk selfS ourRKp =
      .ok sd0)
    (hmk : mkBobSd sd0 = bobSd) (hp : SessionDataParts bobSd)
    (hpq : 1 ≤ bobSd.pqRatchetState.length ∧ bobSd.pqRatchetState.length ≤ 262144) :
    Bug33FreshBobSd bobSd 4#8 := by
  unfold pqxdhBobEvalOf at hraw
  cases hacc : LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhAcceptEval
      realCrypto.F kyber1024Decaps ourIdSk ourSpkKp theirIk theirEk kSec ctBs
      oOpk with
  | error _ => rw [hacc] at hraw; cases hraw
  | ok val =>
    rcases val with ⟨rk, ck, pqrKey⟩
    rw [hacc] at hraw; injection hraw with hsd0
    have hbob : bobSd = mkBobSd sd0 := hmk.symm
    rw [← hsd0] at hbob
    have hsc_eq : bobSd.senderChain = some
        { senderRatchetKey := ourRKp.publicKey.serialize
          senderRatchetKeyPrivate := ourRKp.privateKey.bytes.toList
          messageKeys := []
          chainKey := some (.ofChainKey ck) } := by
      rw [hbob]; rfl
    have hrc_eq : bobSd.receiverChains = [] := by rw [hbob]; rfl
    have hppk_eq : bobSd.pendingPreKey = none := by rw [hbob]; rfl
    have hpkp_eq : bobSd.pendingKyberPreKey = none := by rw [hbob]; rfl
    have hver_eq : bobSd.sessionVersion = 4#32 := by rw [hbob]; rfl
    rcases hp with ⟨hlik, hrik, hrk, habk, _⟩
    refine ⟨⟨_, hsc_eq,
      by simp [CryptoGames.LibsignalSession.PublicKey.serialize],
      by simp [List.Vector.toList_length],
      fun ck' hck' => by
        injection hck' with h'; subst h'
        simp [LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainKeyData.ofChainKey,
          keyToBytes32],
      rfl⟩, hrc_eq, hppk_eq, hpkp_eq,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, hpq.1, hpq.2, by rw [hver_eq]; decide⟩

private theorem cliRun_recv_3 (hops : CliHrmModelOps)
    (entries : Arm64.FsPath → Option Arm64.FsEntry)
    (rName lName : List (BitVec 8)) (rDev lDev : BitVec 8)
    (body tape : List (BitVec 8))
    (hres : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress?
      entries [] = some (lName, lDev)) :
    cliRunDom hops entries (.recv rName rDev) {} (3#8 :: body) tape =
      (LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.DirValidRead entries [] []
        LibsignalBinary.Proofs.Cli.MainRunDefs.addressFileBytes ∧
        ∀ pm, CryptoVerification.SignalSession.Cli.RunProofs.Pksm.pksmParse
            body = some pm →
          hops.decPrekeyDom entries pm rName rDev lName lDev
            [] [] [] [] [] [] [] tape) ∧
    cliRunEval hops entries (.recv rName rDev) {} (3#8 :: body) tape =
      (match CryptoVerification.SignalSession.Cli.RunProofs.Pksm.pksmParse
          body with
       | none => .err
       | some pm =>
         match hops.decPrekeyEval entries pm rName rDev lName lDev
             [] [] [] [] [] [] [] tape with
         | .panic => .panic | .err => .err
         | .ok (pt, c1, c2, c3, c4, c5, c6) =>
           .ok ({ identityOwn := c1, identityPeers := c2, kyberOneTime := c3,
                  kyberLastResort := c4, oneTime := c5, sessions := c6 }, pt)) := by
  unfold cliRunDom cliRunEval; rw [hres]; exact ⟨rfl, rfl⟩

/-- `Natural/Bug33`: `cliExecPre` + mutant accepts `cleanMsgOpk0` while leaving
`oneTimePreKeyFile 3#32` non-empty (`≠ some []`). -/
theorem bug33_prekey_bridge :
    let inp := pqRecvInputs realPEParams bobSt0Opk
      (wirePrekey :: cleanMsgOpk0.bytes) recvCoins0
    let fs0 := initFsState (cliProcessInputs inp)
    let hops := recvPrekeyOnlyHrmOps recvCleanOps recvMutStoresSpqrOps
      (bug33DecPrekeyDom realCrypto.F realPqxdhPrims.K recvCleanOps
        recvMutStoresSpqrOps)
      (bug33DecPrekeyEval realCrypto.F realPqxdhPrims.K recvCleanOps
        recvMutStoresSpqrOps)
      (hrmStackMax recvCleanOps recvMutStoresSpqrOps)
    cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
      fs0.entries (keyToBytes32 recvCoins0)
      (wirePrekey :: cleanMsgOpk0.bytes) ∧
    ∃ out fs,
      cliExecEval (cliRunEval hops) (.recv (partyAddress .A)) fs0
        (keyToBytes32 recvCoins0) (wirePrekey :: cleanMsgOpk0.bytes) =
        .exited 0 out fs ∧
      fs (oneTimePreKeyFile 3#32) ≠ some [] := by
  intro inp fs0 hops
  have hpair := validAddressPair_partyAddress
  have hdom' := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr
    bobSt0Opk_inSpecDomain
  have hinp_eq : inp = pqRecvInputsFor realPEParams (partyAddress .A)
      (partyAddress .B) bobSt0Opk (wirePrekey :: cleanMsgOpk0.bytes)
      recvCoins0 :=
    (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqRecvInputsFor_partyAddress
      realPEParams bobSt0Opk (wirePrekey :: cleanMsgOpk0.bytes) recvCoins0).symm
  have hlaws := LibsignalBinary.Proofs.Cli.LinkPureLaws.cliProtocolFullLawsFor_holds
  obtain ⟨hmv4, hreg_eq, hopk_eq, hspk_eq, hkyb_eq, hbk_eq, hik_eq, _⟩ :=
    pkToE?_inv cleanPksmOpk0_meta.1
  obtain ⟨hpm_ser, _, _, _, _, hct_lt, _, _⟩ := pksmParse_bounds cleanPksmOpk0_eq
  obtain ⟨bobSd0, bobSd, hbob_sd0, hmk_bobSd, hbob_parts, hlik, hrik, hspqr_b,
      hbob_fast⟩ :=
    bobSd_of_cleanAccept ⟨Witnesses.baseKey0⟩
      (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0)
      (some bobOpkKp0) cleanPksmOpk0.message.pqRatchet
      cleanMsgOpk0_spqrRecvNoHdrDom_bool
  have hpq_bnd : 1 ≤ bobSd.pqRatchetState.length ∧
      bobSd.pqRatchetState.length ≤ 262144 := by
    have hb := bug33_pqRatchetState_bounds_bool
    rw [hbob_fast] at hb; exact of_decide_eq_true hb
  have hfresh : Bug33FreshBobSd bobSd cleanPksmOpk0.message.messageVersion := by
    rw [cleanPksmOpk0_meta.2.1]
    exact bug33FreshBobSd_of_bobEval hbob_sd0 hmk_bobSd hbob_parts.1 hpq_bnd
  have htry_ok : ∃ pt sd'',
      LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
        realCrypto.F realPqxdhPrims.K recvCleanOps bobSd
        cleanPksmOpk0.message .preKey aliceAddrName
        (aliceAddrDev.zeroExtend 32) bobAddrName
        (bobAddrDev.zeroExtend 32) (keyToBytes32 recvCoins0) = .ok (pt, sd'') := by
    have h1 := evalTryDecryptHsFast_eq (pops := recvCleanOps) rfl rfl
      createChainEvalFast_eq rfl rfl rfl rfl bobSd cleanPksmOpk0.message .preKey
      aliceAddrName (aliceAddrDev.zeroExtend 32) bobAddrName
      (bobAddrDev.zeroExtend 32) abSendAddrs_eq_partyAddrsAB
      (evalIsSelfSend_false_of_iks hlik hrik) (keyToBytes32 recvCoins0)
    have h2 := bug33TryFast_isOk
    unfold bug33TryFast at h2; rw [hbob_fast] at h2; dsimp only at h2
    rw [← h1]
    rw [show recvCleanOps.consumeMkEval =
      CryptoGames.LibsignalSession.RatchetState.consumeMessageKey from rfl]
    cases hres : RecvMutPure.evalTryDecryptHsFast RecvMutPure.createChainEvalFast
        CryptoGames.LibsignalSession.RatchetState.consumeMessageKey bobSd
        cleanPksmOpk0.message .preKey partyAddrsAB false
        (keyToBytes32 recvCoins0) with
    | ok v => exact ⟨v.1, v.2, rfl⟩
    | err => rw [hres] at h2; cases h2
    | panic => rw [hres] at h2; cases h2
  obtain ⟨pt, sd'', htry_eq⟩ := htry_ok
  have hready := sessionTargetReady_and_post_of_parts_noExcuse
    (pops := recvCleanOps) (pm := cleanPksmOpk0) bobSd recvCoins0 hbob_parts.1
    cleanPksmOpk0_meta.2.2 cleanPksmOpk0_eq trivial trivial trivial trivial rfl
    (fun _ _ _ _ _ _ _ _ => trivial) (fun _ h => h)
    (trExtract_inv_of_bobParts (pops := recvCleanOps) rfl hbob_parts.2.1
      hbob_parts.2.2.2)
    (spqrRecvNoHdrDom_of_pops recvCleanOps rfl rfl hspqr_b)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun pt' sd' h =>
      sessionDataBounded_of_parts
        (sessionDataParts_hsTryDecrypt (pops := recvCleanOps) hbob_parts.1
          (let h := trExtract_inv_of_bobParts (pops := recvCleanOps) rfl
            hbob_parts.2.1 hbob_parts.2.2.2
           fun s tr htr => ⟨(h s tr htr).1, (h s tr htr).2.1⟩)
          (fun tr' => applyTrProto_trSessionAfter_of (pops := recvCleanOps) rfl
            tr' bobSd)
          rfl h rfl))
  have hser_bnd := hlaws.sessSerBounded_of_bounded [] sd'' (Nat.zero_le _)
    nofun (hready.2 pt sd'' htry_eq)
  set serBs := (LibsignalBinary.Proofs.Protocol.SessionEncode1.sessEnc []
    (some sd'')).getD []
  have hser_eq : LibsignalBinary.Proofs.Protocol.SessionEncode1.sessEnc []
      (some sd'') = some serBs := by
    dsimp only [serBs]
    cases hs : LibsignalBinary.Proofs.Protocol.SessionEncode1.sessEnc []
        (some sd'') with
    | none =>
      have := hser_bnd.2.2.2.1
      simp only [LibsignalBinary.Proofs.Protocol.SessionEncode1.sessEnc] at hs
      cases hs
    | some bs => rfl
  have hser_le : serBs.length ≤ Arm64.FS_SAFE_MAX_FILESIZE := by
    have h1 := hser_bnd.2.2.2.1
    have h2 : serBs = LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeRecordStructure
        [] (some sd'') := by
      have he := hser_eq
      unfold LibsignalBinary.Proofs.Protocol.SessionEncode1.sessEnc at he
      exact (Option.some.inj he).symm
    rw [h2]
    exact Nat.le_trans h1 (by decide)
  have hst_ev := LibsignalBinary.Proofs.Cli.MainBridge5.storesEval_pqInputsFor
    hpair hdom' (cmd := .recv (partyAddress .A)) (coins := keyToBytes32 recvCoins0)
    (stdin := wirePrekey :: cleanMsgOpk0.bytes) nil_dirs_bundle bundleFlat_nil
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bobSt0Opk)
    (cmd := .recv (partyAddress .A)) (coins := keyToBytes32 recvCoins0)
    (stdin := wirePrekey :: cleanMsgOpk0.bytes) hpair nil_dirs_bundle
    bundleFlat_nil
  have hspk_b := spkFileBounded_pqInputsFor hpair hdom'
    (cmd := .recv (partyAddress .A)) (coins := keyToBytes32 recvCoins0)
    (stdin := wirePrekey :: cleanMsgOpk0.bytes) nil_dirs_bundle bundleFlat_nil
  have hload := LibsignalBinary.Proofs.Cli.MainBridge5.evalLoadSession_pqInputsFor
    hlaws hpair hdom' (cmd := .recv (partyAddress .A))
    (coins := keyToBytes32 recvCoins0)
    (stdin := wirePrekey :: cleanMsgOpk0.bytes) nil_dirs_bundle bundleFlat_nil
  have hload_none : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession
      recvMutStoresSpqrOps.sessDec fs0.entries [] aliceAddrName aliceAddrDev =
      some none := by
    have h1 : recvMutStoresSpqrOps.sessDec = cliStoresSpqrOps.sessDec := rfl
    rw [h1]; dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
    simpa [addrOfParty, aliceAddrName, aliceAddrDev, bobSt0Opk, bobSt0] using hload
  have hfs_idKp : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetIdentityKeyPair
      fs0.entries [] = some (bobIk0, bobIdSk0) := by
    dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
    have h1 := hst_ev.2.1
    change LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetIdentityKeyPair _ [] =
      some (⟨(CryptoVerification.E2E.keyPairOf realCrypto Witnesses.bobIdPriv).publicKey⟩,
        (CryptoVerification.E2E.keyPairOf realCrypto Witnesses.bobIdPriv).privateKey) at h1
    rw [RecvMutPure.keyPairOf_bobIdPriv] at h1; exact h1
  have hfs_reg : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetLocalRegId
      fs0.entries [] = some 2222#32 := by
    dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor; exact hst_ev.2.2.1
  have hfs_peer : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalPeerIdentity
      fs0.entries [] aliceAddrName = some none := by
    dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
    simpa [addrOfParty, aliceAddrName, bobSt0Opk, bobSt0] using hst_ev.2.2.2.1
  have hfs_spk : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetSignedPreKey
      fs0.entries [] 7#32 =
      some ⟨7#32, CryptoVerification.E2E.djbKey
        (CryptoVerification.E2E.keyPairOf realCrypto spk7Priv).publicKey.bytes,
        spk7Priv.toList, spk7Sig.toList, 0#64⟩ := by
    dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
    simpa [addrOfParty, bobSt0Opk, bobSt0,
      show realPEParams.C = realCrypto from rfl] using hst_ev.2.2.2.2.1 7#32
  have hfs_kpk : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetKyberPreKey
      fs0.entries [] [] 9#32 =
      some ⟨9#32, CryptoVerification.E2E.kyberKey kpk9.pub,
        0x08#8 :: kpk9.sec.toList, kpk9.sig.toList, kpk9.timestamp⟩ := by
    dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
    simpa [addrOfParty, bobSt0Opk, bobSt0] using hst_ev.2.2.2.2.2.2 9#32
  have hfs_opk : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalGetPreKey
      fs0.entries [] 3#32 =
      some ⟨⟨3#32, CryptoVerification.E2E.djbKey
        (CryptoVerification.E2E.keyPairOf realCrypto opk3Priv).publicKey.bytes,
        opk3Priv.toList⟩⟩ := by
    dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
    simpa [addrOfParty, bobSt0Opk, bobSt0,
      show realPEParams.C = realCrypto from rfl] using hst_ev.2.2.2.2.2.1 3#32
  have hk_mark : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalMarkKyberUsed
      fs0.entries [] [] 9#32 7#32 cleanPksmOpk0.baseKey =
      (true, [], [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes 9 ++
        LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.baseKeysSuffixBytes,
        Arm64.leBytes32 7#32 ++ cleanPksmOpk0.baseKey.serialize)]) := by
    unfold LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalMarkKyberUsed
    have hd_all := LibsignalBinary.Proofs.Cli.MainBridge3.dirGetOpt_pqInputsFor
      (W := realPEParams) (aA := partyAddress .A) (aB := partyAddress .B)
      (st := bobSt0Opk) (cmd := .recv (partyAddress .A))
      (coins := keyToBytes32 recvCoins0)
      (stdin := wirePrekey :: cleanMsgOpk0.bytes) hpair hdom'
      nil_dirs_bundle bundleFlat_nil
    have hkot_fs : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirGetOpt
        fs0.entries LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.oneTimeKyberDirBytes
        [] (LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes 9) = some [] := by
      dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
      change LibsignalBinary.Proofs.Cli.StoresDefs.dirGetOpt _
        LibsignalBinary.Proofs.Cli.StoresDefs.oneTimeKyberDirBytes [] _ = some []
      simpa [addrOfParty, bobSt0Opk, bobSt0] using hd_all.2.2.2.2.2.2.2.1 9#32
    have hklr_fs : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirGetOpt
        fs0.entries LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.lastResortKyberDirBytes
        [] (LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes 9 ++
          LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.baseKeysSuffixBytes) =
        some [] := by
      dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
      change LibsignalBinary.Proofs.Cli.StoresDefs.dirGetOpt _
        LibsignalBinary.Proofs.Cli.StoresDefs.lastResortKyberDirBytes []
        (_ ++ LibsignalBinary.Proofs.Cli.StoresDefs.baseKeysSuffixBytes) =
        some (CryptoVerification.SignalSession.baseKeysBytes [])
      simpa [addrOfParty, bobSt0Opk, bobSt0] using hd_all.2.2.2.2.2.2.2.2.2 9#32
    rw [show (9#32 : BitVec 32).toNat = 9 from rfl]
    dsimp only; rw [hkot_fs, hklr_fs]
    simp [LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.hasChunk37,
      LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirUpsert]
  have hself_f : LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool
      bobIk0 bobAddrName aliceIk0 aliceAddrName = false :=
    LibsignalBinary.Proofs.Cli.MainBridge2.isSameAccountBool_validPair
      hpair .B bobIk0 aliceIk0
  have hbob_eval_ok : recvCleanOps.bobEval bobIk0 bobIdSk0 bobSpkKp0
      cleanPksmOpk0.identityKey cleanPksmOpk0.baseKey kpk9.pub.toList
      kpk9.sec.toList (8#8 :: cleanMsgOpk0.kyberCt.toList) (some bobOpkKp0)
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool
        bobIk0 bobAddrName cleanPksmOpk0.identityKey aliceAddrName) bobSpkKp0 =
      .ok bobSd0 := by
    rw [hik_eq, hbk_eq]
    change recvCleanOps.bobEval bobIk0 bobIdSk0 bobSpkKp0 aliceIk0
      ⟨Witnesses.baseKey0⟩ kpk9.pub.toList kpk9.sec.toList
      (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0)
      (some bobOpkKp0)
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool
        bobIk0 bobAddrName aliceIk0 aliceAddrName) bobSpkKp0 = .ok bobSd0
    rw [hself_f]; exact hbob_sd0
  have hdom_bug33 : bug33DecPrekeyDom realCrypto.F realPqxdhPrims.K recvCleanOps
      recvMutStoresSpqrOps fs0.entries cleanPksmOpk0 aliceAddrName aliceAddrDev
      bobAddrName bobAddrDev [] [] [] [] [] [] [] (keyToBytes32 recvCoins0) := by
    have hds_sess : ∀ bs, LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirGetOpt
        fs0.entries LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.sessionsDirBytes
        [] (LibsignalBinary.Proofs.Cli.ExtDepsTypes.addressTextBytes
          aliceAddrName aliceAddrDev) = some bs → bs ≠ [] →
        recvMutStoresSpqrOps.sessDeserBounded bs := by
      intro bs hg hne
      dsimp only [fs0] at hg; rw [hinp_eq] at hg; unfold pqRecvInputsFor at hg
      exact LibsignalBinary.Proofs.Cli.MainBridge8.sessDeserBounded_pqInputsFor
        hlaws hpair hdom' (cmd := .recv (partyAddress .A))
        (coins := keyToBytes32 recvCoins0)
        (stdin := wirePrekey :: cleanMsgOpk0.bytes) nil_dirs_bundle bundleFlat_nil
        hg hne
    refine ⟨by decide, by rw [hpm_ser]; omega, by decide, by decide, by decide, by decide,
      by dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
         exact LibsignalBinary.Proofs.Cli.MainBridge5.ext_dirValidRead_nil _ _ _ ▸
           hdvr.2.2.2.2.1 (partyAddress .A) (LibsignalBinary.Proofs.Cli.MainBridge2.validCliAddress_of_pair hpair .A) [] nofun,
      hds_sess, hload_none,
      by dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
         exact LibsignalBinary.Proofs.Cli.MainBridge5.ext_dirValidRead_nil _ _ _ ▸
           hdvr.2.2.2.1 (partyAddress .A) (LibsignalBinary.Proofs.Cli.MainBridge2.validCliAddress_of_pair hpair .A) [] nofun,
      ⟨none, hfs_peer, rfl⟩,
      hlaws.promoteMatchingBounded_nil none hlaws.archiveCurrBounded_none,
      hlaws.promoteMatch_none cleanPksmOpk0.messageVersion.toNat
        cleanPksmOpk0.baseKey.serialize, by rw [hmv4]; decide,
      ⟨9#32, 8#8 :: cleanMsgOpk0.kyberCt.toList⟩, 3#32,
      ⟨7#32, CryptoVerification.E2E.djbKey
        (CryptoVerification.E2E.keyPairOf realCrypto spk7Priv).publicKey.bytes,
        spk7Priv.toList, spk7Sig.toList, 0#64⟩,
      bobSpkKp0,
      ⟨9#32, CryptoVerification.E2E.kyberKey kpk9.pub,
        0x08#8 :: kpk9.sec.toList, kpk9.sig.toList, kpk9.timestamp⟩,
      kpk9.pub.toList, kpk9.sec.toList,
      ⟨⟨3#32, CryptoVerification.E2E.djbKey
        (CryptoVerification.E2E.keyPairOf realCrypto opk3Priv).publicKey.bytes,
        opk3Priv.toList⟩⟩,
      bobOpkKp0, bobIk0, bobIdSk0, bobSd0, 2222#32, pt, sd'', [],
      [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes 9 ++
        LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.baseKeysSuffixBytes,
        Arm64.leBytes32 7#32 ++ cleanPksmOpk0.baseKey.serialize)], serBs,
      hkyb_eq, hopk_eq,
      by dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor; rw [hspk_eq]
         exact LibsignalBinary.Proofs.Cli.MainBridge5.ext_dirValidRead_nil _ _ _ ▸
           hdvr.2.2.2.2.2.1 7#32 [] nofun,
      by dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor; rw [hspk_eq]
         exact (LibsignalBinary.Proofs.Cli.MainBridge5.ext_spkFileBounded_nil _ _ _).mpr
           (hspk_b.1 7#32),
      by rw [hspk_eq]; exact hfs_spk,
      by rw [curveKeyPairDecode_keyPairOf, RecvMutPure.keyPairOf_spk7Priv],
      by dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
         exact LibsignalBinary.Proofs.Cli.MainBridge5.ext_dirValidRead_nil _ _ _ ▸
           hdvr.2.2.2.2.2.2.2.1 9#32 [] nofun,
      by dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
         exact LibsignalBinary.Proofs.Cli.MainBridge5.ext_dirValidRead_nil _ _ _ ▸
           hdvr.2.2.2.2.2.2.2.2.1 9#32 [] nofun,
      by dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
         exact (LibsignalBinary.Proofs.Cli.MainBridge5.ext_spkFileBounded_nil _ _ _).mpr
           (hspk_b.2.1 9#32 [] nofun),
      by dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
         exact (LibsignalBinary.Proofs.Cli.MainBridge5.ext_spkFileBounded_nil _ _ _).mpr
           (hspk_b.2.2 9#32 [] rfl),
      hfs_kpk, kemKeyPairOpt_kyberKey _ _,
      by dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
         exact LibsignalBinary.Proofs.Cli.MainBridge5.ext_dirValidRead_nil _ _ _ ▸
           hdvr.2.2.2.2.2.2.1 3#32 [] nofun,
      hfs_opk,
      by rw [curveKeyPairDecode_keyPairOf, RecvMutPure.keyPairOf_opk3Priv],
      by dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
         exact LibsignalBinary.Proofs.Cli.MainBridge5.ext_dirValidRead_nil _ _ _ ▸
           hdvr.2.1 [] nofun,
      hfs_idKp, kyber1024DecapsTerminates_compSk, trivial,
      hbob_eval_ok,
      hlaws.archiveCurrBounded_none, hlaws.promotePrev_nil_none,
      by dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
         exact LibsignalBinary.Proofs.Cli.MainBridge5.ext_dirValidRead_nil _ _ _ ▸
           hdvr.2.2.1 [] nofun,
      hfs_reg,
      by rw [hreg_eq]; change Bug33FreshBobSd (mkBobSd bobSd0) _; rw [hmk_bobSd]; exact hfresh,
      by rw [hreg_eq]; change LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.TryDecryptWithStateBounded _ _ _ (mkBobSd bobSd0) _ _ _ _; rw [hmk_bobSd]; exact hready.1.2.2.2.2.1,
      trivial, trivial,
      by rw [hreg_eq]; change LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState _ _ _ (mkBobSd bobSd0) _ _ _ _ _ _ _ = _; rw [hmk_bobSd]; exact htry_eq,
      by dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
         exact LibsignalBinary.Proofs.Cli.MainBridge5.ext_dirValidRead_nil _ _ _ ▸
           hdvr.2.2.2.2.2.2.2.2.2 9#32 [] nofun,
      by rw [hspk_eq]; exact hk_mark, hser_bnd, hser_eq⟩
  have heval_bug33 : bug33DecPrekeyEval realCrypto.F realPqxdhPrims.K recvCleanOps
      recvMutStoresSpqrOps fs0.entries cleanPksmOpk0 aliceAddrName aliceAddrDev
      bobAddrName bobAddrDev [] [] [] [] [] [] [] (keyToBytes32 recvCoins0) =
      .ok (pt, [], [(aliceAddrName, aliceIk0.publicKey.serialize)], [],
        [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes 9 ++
          LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.baseKeysSuffixBytes,
          Arm64.leBytes32 7#32 ++ cleanPksmOpk0.baseKey.serialize)],
        [],
        [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.addressTextBytes
          aliceAddrName aliceAddrDev, serBs)]) := by
    have hv3_f : (cleanPksmOpk0.messageVersion == 3#8) = false := by
      rw [hmv4]; decide
    have hver_f : ((if bobSd.sessionVersion == 0#32 then 2#32
        else bobSd.sessionVersion) !=
        cleanPksmOpk0.message.messageVersion.zeroExtend 32) = false := by
      rw [hbob_parts.2.2.1, cleanPksmOpk0_meta.2.1]; decide
    unfold bug33DecPrekeyEval
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeProcessPrekeyEval
    rw [hload_none, hfs_peer]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show recvCleanOps.promoteMatch = cliProtocolOps.promoteMatch from rfl,
      hlaws.promoteMatch_none]; dsimp only
    rw [hv3_f]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hspk_eq, show cleanMsgOpk0.spkId = 7#32 from rfl, hfs_spk]; dsimp only
    rw [curveKeyPairDecode_keyPairOf, RecvMutPure.keyPairOf_spk7Priv]; dsimp only
    rw [hkyb_eq]; dsimp only
    rw [show cleanMsgOpk0.kpkId = 9#32 from rfl, hfs_kpk]; dsimp only
    rw [kemKeyPairOpt_kyberKey]; dsimp only
    rw [hopk_eq, show cleanMsgOpk0.opkId = some 3#32 from rfl]; dsimp only
    rw [hfs_opk]; dsimp only
    rw [curveKeyPairDecode_keyPairOf, RecvMutPure.keyPairOf_opk3Priv]
    simp only [Except.toOption, Option.map]
    rw [hfs_idKp]; dsimp only
    rw [hbob_eval_ok]; dsimp only
    rw [hfs_reg, hreg_eq,
      show recvCleanOps.promotePrev = cliProtocolOps.promotePrev from rfl,
      hlaws.promotePrev_nil_none]; dsimp only
    have hmk_ver : bobSd0.sessionVersion = bobSd.sessionVersion := by
      rw [← hmk_bobSd]; rfl
    rw [hmk_ver, hver_f]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← hmk_ver]
    change (match LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
        realCrypto.F realPqxdhPrims.K recvCleanOps (mkBobSd bobSd0)
        cleanPksmOpk0.message .preKey aliceAddrName (aliceAddrDev.zeroExtend 32)
        bobAddrName (bobAddrDev.zeroExtend 32) (keyToBytes32 recvCoins0) with
      | .ok (pt, sd'') =>
        if (LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalMarkKyberUsed
            fs0.entries [] [] 9#32 7#32 cleanPksmOpk0.baseKey).1 = true then
          match recvMutStoresSpqrOps.sessEnc [] (some sd'') with
          | some serBs =>
            HrmEval.ok (pt, [],
              LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirUpsert []
                aliceAddrName cleanPksmOpk0.identityKey.publicKey.serialize,
              (LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalMarkKyberUsed
                fs0.entries [] [] 9#32 7#32 cleanPksmOpk0.baseKey).2.1,
              (LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalMarkKyberUsed
                fs0.entries [] [] 9#32 7#32 cleanPksmOpk0.baseKey).2.2,
              [],
              LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirUpsert []
                (LibsignalBinary.Proofs.Cli.ExtDepsTypes.addressTextBytes
                  aliceAddrName aliceAddrDev) serBs)
          | none => HrmEval.err
        else HrmEval.err
      | .err => HrmEval.err
      | .panic => HrmEval.panic) = _
    rw [hmk_bobSd, htry_eq]; dsimp only
    rw [hk_mark]; simp only [↓reduceIte]
    rw [show recvMutStoresSpqrOps.sessEnc =
      LibsignalBinary.Proofs.Protocol.SessionEncode1.sessEnc from rfl,
      hser_eq, hik_eq]; rfl
  let mNoOpk : PreKeyMessageFields := { cleanMsgOpk0 with opkId := none }
  have hmk_kyb : CryptoVerification.SignalSession.markKyberUsed bobSt0Opk mNoOpk =
      some { bobSt0Opk with
        kyberLastResort := [(9#32, kpk9, [(7#32, Witnesses.baseKey0)])] } := by
    unfold CryptoVerification.SignalSession.markKyberUsed
    simp only [bobSt0Opk, bobSt0, mNoOpk, cleanMsgOpk0, cleanMsg0, List.lookup,
      beq_self_eq_true, List.not_mem_nil, or_false,
      CryptoVerification.SignalSession.fileCapBytes, List.length_nil,
      Nat.mul_zero]
    have hcap : ¬ (0 > 2 ^ 21) := by decide
    simp only [hcap, ↓reduceIte, List.map_cons, List.map_nil, List.nil_append]
  have hkyb_ch :
      (∃ k, List.lookup mNoOpk.kpkId bobSt0Opk.kyberOneTime = some (some k) ∧
        (([] : List (List (BitVec 8) × List (BitVec 8))),
         [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes 9 ++
           LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.baseKeysSuffixBytes,
           Arm64.leBytes32 7#32 ++ cleanPksmOpk0.baseKey.serialize)]) =
        ([(LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes mNoOpk.kpkId.toNat, [])], [])) ∨
      ((∀ k, List.lookup mNoOpk.kpkId bobSt0Opk.kyberOneTime ≠ some (some k)) ∧
        ∃ k seen, List.lookup mNoOpk.kpkId bobSt0Opk.kyberLastResort = some (k, seen) ∧
          37 * seen.length ≤ CryptoVerification.SignalSession.fileCapBytes ∧
          (mNoOpk.spkId, mNoOpk.baseKey) ∉ seen ∧
          (([] : List (List (BitVec 8) × List (BitVec 8))),
           [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes 9 ++
             LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.baseKeysSuffixBytes,
             Arm64.leBytes32 7#32 ++ cleanPksmOpk0.baseKey.serialize)]) =
          ([], [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes mNoOpk.kpkId.toNat ++
            LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.baseKeysSuffixBytes,
            CryptoVerification.SignalSession.baseKeysBytes
              (seen ++ [(mNoOpk.spkId, mNoOpk.baseKey)]))])) := by
    refine Or.inr ⟨(fun _ h => by simp [bobSt0Opk, bobSt0] at h),
      kpk9, [], (by simp [bobSt0Opk, bobSt0, mNoOpk, cleanMsgOpk0, cleanMsg0]),
      (by decide), (by simp), ?_⟩
    rw [hbk_eq]
    unfold CryptoVerification.SignalSession.baseKeysBytes
      CryptoVerification.E2E.djbKey CryptoGames.LibsignalSession.PublicKey.serialize
    simp [mNoOpk, cleanMsgOpk0, cleanMsg0,
      show (9#32 : BitVec 32).toNat = 9 from rfl,
      show CryptoVerification.SignalSession.le32 7#32 = Arm64.leBytes32 7#32 by decide,
      show CryptoGames.LibsignalSession.djbType = 5#8 from rfl]
  have hcom := commit_prekey_recv_fsView_for (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bobSt0Opk)
    (coins := keyToBytes32 recvCoins0)
    (stdin := wirePrekey :: cleanMsgOpk0.bytes) (m := mNoOpk) (idA := aliceIk0)
    (x' := CryptoVerification.E2E.responderRecordExtras bobSt0Opk.me mNoOpk)
    (g' := ⟨.B, CryptoGames.LibsignalSession.SessionState.new 4#8 bobIk0 aliceIk0
      0#256 [], 1, [1]⟩)
    (serBs := serBs) hpair hdom' hmk_kyb hkyb_ch (fun _ h => by cases h) hser_le
  obtain ⟨hdom3, hev3⟩ := cliRun_recv_3 hops fs0.entries
    (bytesOfString (partyAddress .A).name)
    (bytesOfString (partyAddress .B).name)
    (BitVec.ofNat 8 (partyAddress .A).device)
    (BitVec.ofNat 8 (partyAddress .B).device)
    cleanMsgOpk0.bytes (keyToBytes32 recvCoins0)
    (by dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor; exact hst_ev.1)
  obtain ⟨hpre, hev⟩ := cliExec_valid_of_run (rd := cliRunDom hops)
    (re := cliRunEval hops) (.recv (partyAddress .A)) (partyAddress .A) fs0
    (keyToBytes32 recvCoins0) (wirePrekey :: cleanMsgOpk0.bytes)
    (LibsignalBinary.Proofs.Cli.MainBridge2.validCliAddress_of_pair hpair .A)
    rfl (by decide)
    (by
      dsimp only [LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap]
      exact decide_eq_true cleanPksmOpk0_meta.2.2)
    (by simp [LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend])
    (by
      dsimp only [LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
        LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput, wirePrekey]
      rw [hdom3, cleanPksmOpk0_eq]
      refine ⟨by dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
                 exact hdvr.1 [] nofun,
              fun pm' hpm' => Option.some.inj hpm' ▸ hdom_bug33⟩)
    (by
      intro st' out' hok
      dsimp only [LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
        LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput, wirePrekey] at hok
      rw [hev3, cleanPksmOpk0_eq] at hok
      change (match bug33DecPrekeyEval realCrypto.F realPqxdhPrims.K recvCleanOps
          recvMutStoresSpqrOps fs0.entries cleanPksmOpk0 aliceAddrName aliceAddrDev
          bobAddrName bobAddrDev [] [] [] [] [] [] [] (keyToBytes32 recvCoins0) with
        | .panic => HrmEval.panic | .err => .err
        | .ok (pt, c1, c2, c3, c4, c5, c6) =>
          HrmEval.ok ({ identityOwn := c1, identityPeers := c2, kyberOneTime := c3,
                        kyberLastResort := c4, oneTime := c5, sessions := c6 }, pt)) =
        HrmEval.ok (st', out') at hok
      rw [heval_bug33] at hok
      injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
      dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
      exact hcom.1)
  let fsOut := fsView
    { fs0 with
      entries := LibsignalBinary.Proofs.Cli.MainExecDefs.commitStoresEntries
        fs0.entries
        { identityOwn := [],
          identityPeers := [(aliceAddrName, aliceIk0.publicKey.serialize)],
          kyberOneTime := [],
          kyberLastResort := [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes 9 ++
            LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.baseKeysSuffixBytes,
            Arm64.leBytes32 7#32 ++ cleanPksmOpk0.baseKey.serialize)],
          oneTime := [],
          sessions := [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.addressTextBytes
            aliceAddrName aliceAddrDev, serBs)] } }
  refine ⟨hpre, pt, fsOut, ?_, ?_⟩
  · rw [hev]
    dsimp only [LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
      LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput, wirePrekey]
    rw [hev3, cleanPksmOpk0_eq]
    dsimp only [hops, recvPrekeyOnlyHrmOps]
    rw [show bytesOfString (partyAddress .A).name = aliceAddrName from rfl,
      show BitVec.ofNat 8 (partyAddress .A).device = aliceAddrDev from rfl,
      show bytesOfString (partyAddress .B).name = bobAddrName from rfl,
      show BitVec.ofNat 8 (partyAddress .B).device = bobAddrDev from rfl,
      heval_bug33]
  · have hq_ne : Arm64.normalizePath (oneTimePreKeyFile 3#32) ≠
        Arm64.normalizePath (sessionFile (partyAddress .A)) := by
      rw [FsEquiv.norm_oneTimePreKeyFile, FsEquiv.norm_sessionFile]
      intro h; simp at h
    have hfv := hcom.2.2.1 (oneTimePreKeyFile 3#32) hq_ne
    have h_enc_eq (st : CryptoVerification.SignalSession.PqParty) :
        LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor realPEParams
          (partyAddress .A) (partyAddress .B) st =
          CryptoVerification.SignalSession.encodeDir realPEParams st := by
      unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor
        CryptoVerification.SignalSession.encodeDir
      cases st.party <;> rfl
    have hfs_eq : fsView
        { fs0 with
          entries := LibsignalBinary.Proofs.Cli.MainExecDefs.commitStoresEntries
            fs0.entries
            { identityOwn := [],
              identityPeers := [(aliceAddrName, aliceIk0.publicKey.serialize)],
              kyberOneTime := [],
              kyberLastResort := [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes 9 ++
                LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.baseKeysSuffixBytes,
                Arm64.leBytes32 7#32 ++ cleanPksmOpk0.baseKey.serialize)],
              oneTime := [],
              sessions := [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.addressTextBytes
                aliceAddrName aliceAddrDev, serBs)] } } (oneTimePreKeyFile 3#32) =
        filesOf ((pqInputsFor realPEParams (partyAddress .A) (partyAddress .B)
          bobSt0Opk (.recv (partyAddress .A)) [] (keyToBytes32 recvCoins0)
          (wirePrekey :: cleanMsgOpk0.bytes)).files ++
          CryptoVerification.SignalSession.encodeDir realPEParams
            { CryptoVerification.SignalSession.removeOpk
                { bobSt0Opk with
                  kyberLastResort := [(9#32, kpk9, [(7#32, Witnesses.baseKey0)])] }
                mNoOpk with
              peerId := some aliceIk0
              session := some (CryptoVerification.E2E.responderRecordExtras
                  bobSt0Opk.me mNoOpk,
                ⟨.B, CryptoGames.LibsignalSession.SessionState.new 4#8 bobIk0
                  aliceIk0 0#256 [], 1, [1]⟩) }) (oneTimePreKeyFile 3#32) := by
      dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
      simpa [h_enc_eq, addrOfParty, aliceAddrName, aliceAddrDev,
        show bobSt0Opk.party.other = .A from rfl] using hfv
    dsimp only [fsOut]
    rw [hfs_eq]
    let stNew : CryptoVerification.SignalSession.PqParty :=
      { CryptoVerification.SignalSession.removeOpk
          { bobSt0Opk with
            kyberLastResort := [(9#32, kpk9, [(7#32, Witnesses.baseKey0)])] }
          mNoOpk with
        peerId := some aliceIk0
        session := some (CryptoVerification.E2E.responderRecordExtras
            bobSt0Opk.me mNoOpk,
          ⟨.B, CryptoGames.LibsignalSession.SessionState.new 4#8 bobIk0
            aliceIk0 0#256 [], 1, [1]⟩) }
    have hkeys1 : ∀ f ∈ (pqInputsFor realPEParams (partyAddress .A)
        (partyAddress .B) bobSt0Opk (.recv (partyAddress .A)) []
        (keyToBytes32 recvCoins0) (wirePrekey :: cleanMsgOpk0.bytes)).files,
        FsEquiv.isCliFsKeyBool (Arm64.normalizePath f.1) = true := by
      intro f hf
      unfold pqInputsFor at hf
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | rfl
      · rw [h_enc_eq] at hf
        exact (FsEquiv.encodeDir_keys_valid realPEParams bobSt0Opk f hf).1
      · decide
    have hkeys2 : ∀ f ∈ CryptoVerification.SignalSession.encodeDir realPEParams stNew,
        FsEquiv.isCliFsKeyBool (Arm64.normalizePath f.1) = true :=
      fun f hf => (FsEquiv.encodeDir_keys_valid realPEParams stNew f hf).1
    have hkeyOpk : FsEquiv.isCliFsKeyBool
        (Arm64.normalizePath (oneTimePreKeyFile 3#32)) = true := by
      rw [FsEquiv.norm_oneTimePreKeyFile]; rfl
    rw [FsEquiv.filesOf_append_cliKeys hkeys1 hkeys2,
      FsEquiv.filesOf_eq_filesLookup hkeys2 hkeyOpk]
    have hlu : FsEquiv.filesLookup
        (CryptoVerification.SignalSession.encodeDir realPEParams stNew)
        (Arm64.normalizePath (oneTimePreKeyFile 3#32)) =
        some (CryptoVerification.SignalSession.oneTimeRecordBytes realCrypto 3#32
          opk3Priv) := by
      have hot : stNew.oneTime = [(3#32, some opk3Priv)] := rfl
      have hkt : stNew.kyberOneTime = [] := rfl
      have hklr : stNew.kyberLastResort = [(9#32, kpk9, [(7#32, Witnesses.baseKey0)])] := rfl
      unfold CryptoVerification.SignalSession.encodeDir
      rw [hot, hkt, hklr]
      simp only [List.map_nil, List.append_nil, FsEquiv.filesLookup_append]
      have h1 : (Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile 9#32) ==
          Arm64.normalizePath (oneTimePreKeyFile 3#32)) = false := by
        rw [FsEquiv.norm_baseKeysFile, FsEquiv.norm_oneTimePreKeyFile]; rfl
      have h2 : (Arm64.normalizePath
          (CryptoVerification.SignalSession.lastResortKyberPreKeyFile 9#32) ==
          Arm64.normalizePath (oneTimePreKeyFile 3#32)) = false := by
        rw [FsEquiv.norm_lastResortKyberPreKeyFile, FsEquiv.norm_oneTimePreKeyFile]; rfl
      simp [FsEquiv.filesLookup, h1, h2, show realPEParams.C = realCrypto from rfl]
    rw [hlu]
    intro heq
    injection heq with hnil
    have hne : CryptoVerification.SignalSession.oneTimeRecordBytes realCrypto 3#32
        opk3Priv ≠ [] := by
      unfold CryptoVerification.SignalSession.oneTimeRecordBytes
        CryptoVerification.RecordCodecs.PreKeyRecordStructure.encode
      have hf1 : CryptoVerification.RecordCodecs.encodeProto3Uint32Field 1 3#32 =
          [8#8, 3#8] := by decide
      rw [hf1]; simp
    exact hne hnil

/-! ## 4. `Natural/Bug22` Pure + Domain Evaluation Bridge -/

private theorem cleanPksm0_counter_zero :
    cleanPksm0.message.counter = 0#32 := by
  decide +kernel

private theorem bug22_cmk_dom_of_step {rs rs1 : CryptoGames.LibsignalSession.RatchetState}
    {theirEk : PublicKey} {tape : List (BitVec 8)} {ck : ChainKey}
    (hstep : LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalDhRatchetStep
      recvBug22Ops rs theirEk tape = some (rs1, ck)) :
    bug22ConsumeMkDom theirEk ck 0#32 .preKey rs1 := by
  unfold LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalDhRatchetStep at hstep
  simp only [show recvBug22Ops.dhRatchetEvict = true from rfl, ↓reduceIte] at hstep
  cases hsc : rs.senderChain with
  | none => rw [hsc] at hstep; cases hstep
  | some oldSc =>
    rw [hsc] at hstep; dsimp only at hstep
    cases hc1 : recvBug22Ops.createChainEval (keyToBytes32 rs.rootKey) theirEk
        oldSc.ratchetKey.privateKey with
    | error _ => rw [hc1] at hstep; cases hstep
    | ok v1 =>
      rcases v1 with ⟨rk1Bs, recvCk⟩
      rw [hc1] at hstep; dsimp only at hstep
      rw [dite_eq_iff] at hstep
      rcases hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
      · cases hc2 : recvBug22Ops.createChainEval rk1Bs theirEk _ with
        | error _ => rw [hc2] at hstep; cases hstep
        | ok v2 =>
          rcases v2 with ⟨rk2Bs, sendCk⟩
          rw [hc2] at hstep; dsimp only at hstep
          injection hstep with h'; rcases Prod.mk.inj h' with ⟨hrs1, hck⟩
          have hck_idx : recvCk.index = 0#32 := by
            change LibsignalBinary.Proofs.Protocol.RatchetKeys1.createChainEval
              realCrypto.F _ _ _ = .ok (rk1Bs, recvCk) at hc1
            unfold LibsignalBinary.Proofs.Protocol.RatchetKeys1.createChainEval at hc1
            dsimp only at hc1; split_ifs at hc1
            injection hc1 with h1; rcases Prod.mk.inj h1 with ⟨_, h2⟩
            rw [← h2]
          refine ⟨by rw [← hck, hck_idx], ?_⟩
          rw [← hrs1]
          let rcNew : CryptoGames.LibsignalSession.ReceiverChain :=
            { senderRatchetKey := theirEk, chainKey := recvCk, messageKeys := [] }
          let L : List CryptoGames.LibsignalSession.ReceiverChain :=
            rs.receiverChains ++ [rcNew]
          have hmem : ∃ c ∈ L.drop (L.length - 5),
              (c.senderRatchetKey == theirEk) = true := by
            have hne : L ≠ [] := by simp [L]
            have hlast : L.getLast hne = rcNew := by simp [L]
            have hlen : 0 < L.length := List.length_pos_of_ne_nil hne
            have hmem_drop : L.getLast hne ∈ L.drop (L.length - 5) := by
              rw [List.getLast_eq_getElem]
              have hi : L.length - 5 ≤ L.length - 1 := by omega
              have hlt : L.length - 1 - (L.length - 5) < (L.drop (L.length - 5)).length := by
                simp only [List.length_drop]; omega
              have hget : (L.drop (L.length - 5))[L.length - 1 - (L.length - 5)]'hlt =
                  L[L.length - 1]'(by omega) := by
                rw [List.getElem_drop]
                congr 1; omega
              rw [← hget]; exact List.getElem_mem hlt
            refine ⟨L.getLast hne, hmem_drop, by rw [hlast]; simp [rcNew]⟩
          obtain ⟨c, hc_mem, hc_eq⟩ := hmem
          dsimp only
          change ∃ idx, (L.drop (L.length - 5)).findIdx?
            (fun c => c.senderRatchetKey == theirEk) = some idx
          cases hf : (L.drop (L.length - 5)).findIdx?
              (fun c => c.senderRatchetKey == theirEk) with
          | some idx => exact ⟨idx, rfl⟩
          | none =>
            exfalso
            have hnone := List.findIdx?_eq_none_iff.mp hf c hc_mem
            rw [hc_eq] at hnone; cases hnone
      · cases hstep

/-- `Natural/Bug22`: `cliExecPre` + mutant accepts `cleanMsg0` with a session
file differing from clean `pqRecvPrekeyModel`'s session file. -/
theorem bug22_prekey_bridge :
    let inp := pqRecvInputs realPEParams bobSt0 (wirePrekey :: cleanMsg0.bytes)
      recvCoins0
    let fs0 := initFsState (cliProcessInputs inp)
    let hops := recvPrekeyOnlyHrmOps recvBug22Ops recvMutStoresSpqrOps
      (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeyDom
        realCrypto.F realPqxdhPrims.K recvBug22Ops recvMutStoresSpqrOps)
      (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeyEval
        realCrypto.F realPqxdhPrims.K recvBug22Ops recvMutStoresSpqrOps)
      (hrmStackMax recvBug22Ops recvMutStoresSpqrOps)
    cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
      fs0.entries (keyToBytes32 recvCoins0) (wirePrekey :: cleanMsg0.bytes) ∧
    ∃ out fs,
      cliExecEval (cliRunEval hops) (.recv (partyAddress .A)) fs0
        (keyToBytes32 recvCoins0) (wirePrekey :: cleanMsg0.bytes) =
        .exited 0 out fs ∧
      fs (sessionFile (partyAddress .A)) ≠
        some (encodeRecordUnderExtras
          (fun _ => (optOptGet _ clean_cleanMsg0_isSome).1)
          (optOptGet _ clean_cleanMsg0_isSome).2.1) := by
  obtain ⟨bobSd0, bobSd, hbob_sd0, hmk_bobSd, hbob_parts, hlik, hrik, hspqr_b,
      hbob_fast⟩ :=
    bobSd_of_cleanAccept ⟨Witnesses.baseKey0⟩
      (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0)
      none cleanPksm0.message.pqRatchet cleanMsg0_spqrRecvNoHdrDom_bool
  have htry_ok : ∃ pt sd'' serBs,
      LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
        realCrypto.F realPqxdhPrims.K recvBug22Ops bobSd cleanPksm0.message
        .preKey aliceAddrName (aliceAddrDev.zeroExtend 32) bobAddrName
        (bobAddrDev.zeroExtend 32) (keyToBytes32 recvCoins0) = .ok (pt, sd'') ∧
      LibsignalBinary.Proofs.Protocol.SessionEncode1.sessEnc [] (some sd'') =
        some serBs ∧
      bug22SessBytesFast = some serBs := by
    have h1 := evalTryDecryptHsFast_eq (pops := recvBug22Ops) rfl rfl
      createChainEvalFast_eq rfl rfl rfl rfl bobSd cleanPksm0.message .preKey
      aliceAddrName (aliceAddrDev.zeroExtend 32) bobAddrName
      (bobAddrDev.zeroExtend 32) abSendAddrs_eq_partyAddrsAB
      (evalIsSelfSend_false_of_iks hlik hrik) (keyToBytes32 recvCoins0)
    have h2 := bug22SessBytesFast_isSome
    have hfast : bug22SessBytesFast =
        match RecvMutPure.evalTryDecryptHsFast RecvMutPure.createChainEvalFast
            BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMk.bug22ConsumeMkEval
            bobSd cleanPksm0.message .preKey partyAddrsAB false
            (keyToBytes32 recvCoins0) with
        | .ok (_, sdMut) =>
          LibsignalBinary.Proofs.Protocol.SessionEncode1.sessEnc [] (some sdMut)
        | _ => none := by
      unfold bug22SessBytesFast; rw [hbob_fast]; rfl
    rw [hfast] at h2
    rw [← h1]
    rw [show recvBug22Ops.consumeMkEval =
      BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMk.bug22ConsumeMkEval
      from rfl]
    cases hres : RecvMutPure.evalTryDecryptHsFast RecvMutPure.createChainEvalFast
        BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMk.bug22ConsumeMkEval
        bobSd cleanPksm0.message .preKey partyAddrsAB false
        (keyToBytes32 recvCoins0) with
    | err => rw [hres] at h2; cases h2
    | panic => rw [hres] at h2; cases h2
    | ok v =>
      rw [hres] at h2 hfast; dsimp only at h2 hfast
      cases hs : LibsignalBinary.Proofs.Protocol.SessionEncode1.sessEnc []
          (some v.2) with
      | none => rw [hs] at h2; cases h2
      | some serBs =>
        rw [hs] at hfast
        exact ⟨v.1, v.2, serBs, rfl, hs, hfast⟩
  obtain ⟨pt, sd'', serBs, htry_eq, hser_eq, hfast_eq⟩ := htry_ok
  have hbob_eq : (recvBug22Ops.bobEval bobIk0 bobIdSk0 bobSpkKp0 aliceIk0
      ⟨cleanMsg0.baseKey⟩ kpk9.pub.toList kpk9.sec.toList
      (8#8 :: cleanMsg0.kyberCt.toList)
      (cleanMsg0.opkId.map fun _ => bobOpkKp0) false bobSpkKp0).map mkBobSd =
      .ok bobSd := by
    change (pqxdhBobEvalOf
      (LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhAcceptEval realCrypto.F
        kyber1024Decaps)
      LibsignalBinary.Proofs.Cli.LinkBudgets.cliSpqrInitB2A
      bobIk0 bobIdSk0 bobSpkKp0 aliceIk0 ⟨Witnesses.baseKey0⟩ kpk9.pub.toList
      kpk9.sec.toList
      (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0)
      none false bobSpkKp0).map mkBobSd = .ok bobSd
    rw [hbob_sd0]; simp only [Except.map, hmk_bobSd]
  have hcmk_hit : ∀ selfS tr, recvBug22Ops.trExtract bobSd selfS = .ok tr →
      ∀ ck mt,
        (tr.ratchet.findReceiverChainKey
          cleanPksm0.message.senderRatchetKey).toOption = some (some ck) →
        recvBug22Ops.consumeMkDom cleanPksm0.message.senderRatchetKey ck
          cleanPksm0.message.counter mt tr.ratchet := by
    intro selfS tr htr ck _ hhit
    have hrcs : tr.ratchet.receiverChains = [] := by
      have hinv := (trExtract_inv_of_bobParts (pops := recvBug22Ops) rfl
        hbob_parts.2.1 hbob_parts.2.2.2 selfS tr htr).1
      change LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trExtract bobSd selfS =
        .ok tr at htr
      unfold LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trExtract at htr
      split_ifs at htr
      cases h1 : LibsignalBinary.Proofs.Protocol.TripleRatchet10a.protoOptSenderChainDecode
          bobSd.senderChain <;> rw [h1] at htr <;> try cases htr
      cases h2 : LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.decodeIdentityKey
          bobSd.localIdentityPublic <;> rw [h2] at htr <;> try cases htr
      cases h3 : LibsignalBinary.Proofs.Protocol.TripleRatchet4.protoRemoteIkDecode
          bobSd.remoteIdentityPublic <;> rw [h3] at htr <;> try cases htr
      rename_i optR
      cases optR with
      | none => cases htr
      | some _ =>
        injection htr with h'; subst h'
        simp [hbob_parts.2.2.2]
    unfold CryptoGames.LibsignalSession.RatchetState.findReceiverChainKey
      CryptoGames.LibsignalSession.RatchetState.findReceiverChainIndex at hhit
    simp [hrcs] at hhit
    dsimp only [Except.toOption] at hhit; cases hhit
  have hcmk_step : ∀ selfS tr, recvBug22Ops.trExtract bobSd selfS = .ok tr →
      (tr.ratchet.findReceiverChainKey
        cleanPksm0.message.senderRatchetKey).toOption = some none →
      ∀ rs1 ck mt,
        LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalDhRatchetStep
          recvBug22Ops tr.ratchet cleanPksm0.message.senderRatchetKey
          (keyToBytes32 recvCoins0) = some (rs1, ck) →
        recvBug22Ops.consumeMkDom cleanPksm0.message.senderRatchetKey ck
          cleanPksm0.message.counter mt rs1 := by
    intro _ _ _ _ rs1 ck _ hstep
    rw [cleanPksm0_counter_zero]
    exact bug22_cmk_dom_of_step hstep
  obtain ⟨hpre, heval⟩ := cliExec_freshBob_prekey_bridge (pops := recvBug22Ops)
    (st := bobSt0) rfl rfl rfl rfl bobSt0_inSpecDomain rfl rfl rfl recvCoins0
    cleanPksm0_meta.2.2 cleanPksm0_eq cleanPksm0_meta.1 rfl rfl rfl rfl
    cleanPksm0_meta.2.1 (fun _ h => by cases h) trivial trivial trivial trivial
    rfl (fun _ _ _ _ _ _ _ _ => trivial) rfl rfl rfl rfl rfl (fun _ h => h)
    trivial hbob_eq hbob_parts
    (spqrRecvNoHdrDom_of_pops recvBug22Ops rfl rfl hspqr_b)
    hcmk_hit hcmk_step
    (fun pt' sd' h =>
      sessionDataBounded_of_parts
        (sessionDataParts_hsTryDecrypt_bug22 (pops := recvBug22Ops)
          hbob_parts.1
          (let h0 := trExtract_inv_of_bobParts (pops := recvBug22Ops) rfl
            hbob_parts.2.1 hbob_parts.2.2.2
           fun s tr htr => ⟨(h0 s tr htr).1, (h0 s tr htr).2.1⟩)
          (fun tr' => applyTrProto_trSessionAfter_of (pops := recvBug22Ops)
            rfl tr' bobSd)
          rfl
          (fun s tr htr => ⟨fun ck hh => hcmk_hit s tr htr ck .preKey hh,
            fun hn rs1 ck hs => hcmk_step s tr htr hn rs1 ck .preKey hs⟩)
          h rfl))
  rw [htry_eq] at heval
  obtain ⟨serBs', hser_eq', hres, hfs_sess⟩ := heval
  have hser_same : serBs' = serBs :=
    Option.some.inj (hser_eq'.symm.trans hser_eq)
  subst hser_same
  refine ⟨hpre, pt, _, hres, ?_⟩
  rw [hfs_sess]
  have hne := bug22SessBytesFast_ne_clean
  rw [hfast_eq] at hne
  intro heq
  rw [heq] at hne
  simp at hne

end BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf2
