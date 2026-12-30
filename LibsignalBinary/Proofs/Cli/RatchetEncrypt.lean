/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.RatchetDefs
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5RatchetEncryptDecomp
import LibsignalBinary.Proofs.Cli.RatchetEncrypt5
import LibsignalBinary.Proofs.Cli.RatchetEncrypt4
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop3
import LibsignalBinary.Proofs.Cli.RatchetDrop2
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Runtime.Defs
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import GeneratedLean.CliAtoms
import LibsignalBinary.Proofs.Common.V5Kit
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `libsignal_cli_ratchet::encrypt` Whole-Function V5 Proof (`Cli.RatchetEncrypt`)

Verifies `libsignal_cli_ratchet::encrypt` (`encryptAtom`, 1,010 instructions) via ProofLib V5
(`wpFnTerm` / `wpBlockTerm` on `GeneratedLean.VDec.CliV5RatchetEncryptDecomp.cliRatchetEncrypt_l1`),
using incoming caller stack arguments (`now: SystemTime` at `[sp0 .. sp0 + 12)`) and outgoing stack
arguments (`PreKeySignalMessage::new` at `[callerSp .. callerSp + 8)`), proving
`ratchet_encrypt_of_dom_ok` and `ratchet_encrypt_ok` (`ratchetEncryptSpec`) aligned to `FsTree`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.RatchetEncrypt

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64 ProofLib
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Qp Entails AbiSpec AbiCallOk CodeAtomLoaded MachineRegs
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  fsTreeOwn ptsTo_append ptsToUninit_add
  pers_dup pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right
  sepExists_elim sepExists_intro sepImp_intro sepImp_mp bupd_mono bupd_intro
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (
  CallSig FnSpecAt AtomVeneersLoaded atomVeneersLoaded_of_noVeneers
)
open ProofLib.V4 (Val AllocaId BlockId SymId CallConvId CallConv V4Fn V4CallSpec wpBlockTerm wpFnTerm)
open ProofLib.Core.V5 (MidProg progArch midAllocaRes wpOps_callInd_mid)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx Arm64Loc arm64V4Arch
  FrameChunksAbLayout FrameChunksAbLayoutAt
  Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp
  aapcs64CallConv aapcs64Sret callConvToCallSig?
  arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp frameChunksCallerSp
)
open ProofLib.Arm64.V4.Bridges (
  mkV4GprSpec matchGprList callConvToCallSig?_aapcs64C callConvToCallSig?_aapcs64Sret
)
open ProofLib.Arm64.V5 (
  Arm64ExtSoundAtSp machEnvCtxAtSp machEnvCtxAtSp_fnSpecAt
  mkV4SretSpec aapcs64GprVals
  fnSpecAt_of_abiCallOk_gpr fnSpecAt_of_abiCallOk_sret
  abiCallOk_of_wpFnTerm_noTpidrAtSp
  wpBlockTerm_frame wpBlockTerm_frame_r wpBlockTerm_mono_sep
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (
  IdentityKey PublicKey SignalMessage ShaCompress OutgoingTripleRatchet
)
open CryptoGames.LibsignalSessionApi (KyberPayload)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1 spqrDeps spqrHkdfWith sendPanicsB)
open CryptoVerification.LibsignalTripleRatchetRepr (UuidParser uuidTryParse addrBytes serviceIdParse)
open LibsignalBinary.Proofs.Runtime.Defs (
  TimespecVal openatCap durationSinceOkSpec systemTimeAddSpec
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own vecNoneNicheWord resultOkNeg2Word speTagBaseWord
  ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn
  OutgoingTripleRatchetOwn SignalMessageOwn SignalProtocolErrorAnyOwn IdentityKeyAt
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CiphertextMessageVal CliAddressOwn CliAddressRef CliHwStorageInv OptPreKeyIdAt
  PollReadyCiphertextResultOwn PollReadyUnitResultOwn DirOwn addressTextBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmPlacement CliHrmLoadedCtx CliRatchetCodeCtx ratchetEncryptSym
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (serializeProtocolAddresses)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (pksmNewSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionStateRemoteIkSpec sessionStateUnackItemsSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  applyOtrProto otrFromSessionStateSpec otrApplyToSessionStateSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom
  loadSessionSym storeSessionSym isTrustedIdentitySym saveIdentitySym
  loadSessionPollAtom isTrustedIdentityPollAtom saveIdentityPollAtom storeSessionPollAtom
  loadSessionFutVtAtom isTrustedIdentityFutVtAtom saveIdentityFutVtAtom storeSessionFutVtAtom
  cliDropGlueGetIdentityClosureAtom noopRetSpec
  DynFutureVtableLoaded StoresTraitVtablesLoaded
  DirValidRead dirUpsert identitiesDirBytes sessionsDirBytes
  evalLoadSession evalPeerIdentity
  LoadSessionPollResultOwn PollReadyBoolResultOwn
  BoxedFuture24AddrOwn BoxedFuture32Ptr3Own BoxedFuture32TrustOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed24AddrTraitSpec boxed32Ptr3TraitSpec
  loadSessionSpec loadSessionPollSpec
  storeSessionSpec storeSessionPollSpec
  isTrustedIdentitySpec isTrustedIdentityPollSpec
  saveIdentitySpec saveIdentityPollSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (
  CliStoresSpqrOps CliExtStoresSpqr coinsTapePad otrEncryptCoinsSpec
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  HrmEval DirChanges CliHrmModelOps ratchetEncryptSpec
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  encryptAtom ratchetEncDom ratchetEncEval ratchetEncFinish
  ratchetPhys ratchetSlots ratchetStack
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec optMapKyberSpec)
open LibsignalBinary.Proofs.Cli.RatchetDrop2 (dropGlueCiphertextSpec)
open LibsignalBinary.Proofs.Cli.RatchetDrop3 (dropGlueSessionStructureSpec)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (IsVecCapWord)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  ptsToU128_pair_eq ss_cap_ne_neg1 sessionStructure_peek_cap
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt4 (
  pollReadyUnit_true pollReadyUnit_false pollReadyBool_some
  cliAddressOwn_as_ref applyOtrProto_otrSessionAfter
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt5 (
  StoresDirSep EncryptEvalHwand ratchetEncFromUnack
  RatchetEncRoCtx ratchetEncRoCtx_of_ctx abiCallOk_elim_pers_pre
  encSymAddr encMaxCalleeStack ratchetEncEnv ratchetEnc_extSound
  regsOfGpr gprPre gprPost0 gprPost1 gprPost2 sretPre sretPost
  otrEncryptCoinsPanicSpec otrEncryptCoinsStuckSpec
  split_sessionStructure_localReg
)
open GeneratedLean.VDec.CliV5RatchetEncryptDecomp (
  cliRatchetEncrypt_cc cliRatchetEncrypt_ccTable cliRatchetEncrypt_hints
  cliRatchetEncrypt_l1 cliRatchetEncrypt_atom_ok cliRatchetEncrypt_no_tpidr
)
open LibsignalBinary.Generated.Cli (
  cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom
)
open LibsignalBinary.Proofs.Common.V5Kit (
  ptsToUninit_eq_segs uninitSegs segsSum ptr_add_bnd ptr_add_al ptr_add_ne_zero
  bupd_forget_u8 bupd_forget_u32 bupd_forget_u64 bupd_forget_u128 bupd_forget_bytes
  bupd_uninit_merge
)

/-! ## 0. Domain Refinement & Pure Helpers -/

/-- Full domain predicate for `libsignal_cli_ratchet::encrypt`: `ratchetEncDom` plus the `SPQR`
non-silent-`Err` alignment when `senderChainKey.index == u32::MAX`. -/
@[expose] def ratchetEncFullDom
    (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (tree : FsTree) (ptext : List (BitVec 8))
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8)) : Prop :=
  ratchetEncDom F K pops sops tree ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape ∧
  ∀ prev sd otr,
    evalLoadSession sops.sessDec tree.entries chSess rName rDev = some (some (prev, some sd)) →
    pops.otrExtract sd = .ok otr →
    sops.otrPqrValid otr.pqrState ∧
    (otr.senderChainKey.index = BitVec.allOnes 32 →
      sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true ∨
        ((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true) ∧
    (pops.allowSampleNttExcuse ∨ sops.spqrSendTerminates otr.pqrState (coinsTapePad tape))

/-! ## 1. ProofLib V5 Lowering Soundness (`AtSp` Incoming + Outgoing Stack Args) -/

private theorem ratchetEnc_indSound
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortPre : SepProp)
    (callerSp : BitVec 64)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ccId : CallConvId) (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64)
    (spec : V4CallSpec SepProp)
    (hCc : cliRatchetEncrypt_ccTable.lookup ccId = some calleeCc)
    (hCall : (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp).callsInd
      targetPc ccId spec) :
    ∃ sig : CallSig,
      callConvToCallSig? calleeCc (encMaxCalleeStack m pops sops) .sysv = some sig ∧
      (ctx ⊢ FnSpecAt onExit targetPc (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig spec)) := by
  dsimp only [ratchetEncEnv, RatchetEncrypt5.withCallIndFam] at hCall
  have hGpr : ∀ {ccId nA nR : Nat} {pc : BitVec 64} {s : AbiSpec} {calleeCc : CallConv Arm64Loc}
      {postFn : List (BitVec 64) → List (BitVec 64) → SepProp},
      cliRatchetEncrypt_ccTable.lookup ccId = some (aapcs64CallConv nA nR 0 0 false) →
      cliRatchetEncrypt_ccTable.lookup ccId = some calleeCc →
      nA ≤ 8 → nR ≤ 8 → s.stackNeed ≤ encMaxCalleeStack m pops sops →
      (∀ rb, gprPre s (aapcs64GprVals nA rb) ⊢ s.pre rb) →
      (∀ rb rb', s.post rb rb' ⊢ postFn (aapcs64GprVals nA rb) (aapcs64GprVals nR rb')) →
      AbiCallOk onExit pc ctx s .sysv →
      ∃ sig : CallSig, callConvToCallSig? calleeCc (encMaxCalleeStack m pops sops) .sysv = some sig ∧
        (ctx ⊢ FnSpecAt onExit pc (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig
          (mkV4GprSpec ccId nA nR (gprPre s) postFn))) := by
    intro ccId nA nR pc s calleeCc postFn hLk hC hA hR hStk hPre hPost hOk
    rw [hLk] at hC; cases Option.some.inj hC
    refine ⟨_, callConvToCallSig?_aapcs64C nA nR (encMaxCalleeStack m pops sops) .sysv hA hR, ?_⟩
    exact fnSpecAt_of_abiCallOk_gpr (ccId := ccId) (nArgs := nA) (nRets := nR)
      (stackNeed := encMaxCalleeStack m pops sops) hStk hPre hPost hOk hA hR
  have hSret : ∀ {ccId nA : Nat} {pc : BitVec 64} {s : AbiSpec} {calleeCc : CallConv Arm64Loc},
      cliRatchetEncrypt_ccTable.lookup ccId = some (aapcs64Sret nA) →
      cliRatchetEncrypt_ccTable.lookup ccId = some calleeCc →
      nA ≤ 8 → s.stackNeed ≤ encMaxCalleeStack m pops sops →
      (∀ rb, sretPre s rb.x8 (aapcs64GprVals nA rb) ⊢ s.pre rb) →
      (∀ rb rb', s.post rb rb' ⊢ sretPost s rb.x8 (aapcs64GprVals nA rb)) →
      AbiCallOk onExit pc ctx s .sysv →
      ∃ sig : CallSig, callConvToCallSig? calleeCc (encMaxCalleeStack m pops sops) .sysv = some sig ∧
        (ctx ⊢ FnSpecAt onExit pc (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig
          (mkV4SretSpec ccId nA (sretPre s) (sretPost s)))) := by
    intro ccId nA pc s calleeCc hLk hC hA hStk hPre hPost hOk
    rw [hLk] at hC; cases Option.some.inj hC
    refine ⟨_, callConvToCallSig?_aapcs64Sret nA (encMaxCalleeStack m pops sops) .sysv hA, ?_⟩
    exact fnSpecAt_of_abiCallOk_sret (ccId := ccId) (nArgs := nA)
      (stackNeed := encMaxCalleeStack m pops sops) hStk hPre hPost hOk hA
  rcases hCall with ⟨rfl, rfl, ⟨⟩, rfl⟩ | ⟨rfl, rfl, ⟨⟩, rfl⟩ | ⟨rfl, rfl, p, rfl⟩ | ⟨rfl, rfl, p, rfl⟩ |
    ⟨rfl, rfl, p, rfl⟩ | ⟨rfl, rfl, p, rfl⟩ | ⟨rfl, rfl, p, rfl⟩ | ⟨rfl, rfl, p, rfl⟩ |
    ⟨rfl, rfl, p, rfl⟩ | ⟨rfl, rfl, p, rfl⟩ | hBot
  · exact hGpr (by decide) hCc (by omega) (by omega) (by dsimp [noopRetSpec, encMaxCalleeStack]; omega) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hs.fut_drop_noop_ok
  · exact hGpr (by decide) hCc (by omega) (by omega) (by dsimp [noopRetSpec, encMaxCalleeStack]; omega) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hs.fut_drop_noop_ok
  · rcases p with ⟨sr, fp, sp, ap, rp, d1, d2, ch, nm, dv, pr, cu, pa, sa⟩
    exact hSret (by decide) hCc (by omega) (by dsimp [storeSessionPollSpec, encMaxCalleeStack]; omega) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hs.poll_store_session_ok sr fp sp ap rp d1 d2 ch nm dv pr cu pa sa)
  · rcases p with ⟨s, a, r, pa, sa⟩
    exact hGpr (by decide) hCc (by omega) (by omega) (by dsimp [storeSessionSpec, ExtDepsStoresSpecs.boxed32Ptr3TraitSpec, encMaxCalleeStack]; omega) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hs.store_session_ok s a r pa sa)
  · rcases p with ⟨sr, fp, sp, ap, kp, d1, d2, d3, tr, ch, nm, dv, ik, pa, sa⟩
    exact hSret (by decide) hCc (by omega) (by dsimp [saveIdentityPollSpec, encMaxCalleeStack]; omega) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hs.poll_save_identity_ok sr fp sp ap kp d1 d2 d3 tr ch nm dv ik pa sa)
  · rcases p with ⟨s, a, k, pa, sa⟩
    exact hGpr (by decide) hCc (by omega) (by omega) (by dsimp [saveIdentitySpec, ExtDepsStoresSpecs.boxed32Ptr3TraitSpec, encMaxCalleeStack]; omega) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hs.save_identity_ok s a k pa sa)
  · rcases p with ⟨sr, fp, sp, ap, kp, dr, d1, d2, d3, d4, tr, ch, nm, dv, ik, pa, sa⟩
    exact hSret (by decide) hCc (by omega) (by dsimp [isTrustedIdentityPollSpec, encMaxCalleeStack]; omega) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hs.poll_is_trusted_id_ok sr fp sp ap kp dr d1 d2 d3 d4 tr ch nm dv ik pa sa)
  · rcases p with ⟨s, a, k, d, pa, sa⟩
    exact hGpr (by decide) hCc (by omega) (by omega) (by dsimp [isTrustedIdentitySpec, encMaxCalleeStack]; omega) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hs.is_trusted_id_ok s a k d pa sa)
  · rcases p with ⟨sr, fp, sp, ap, d1, d2, d3, tr, ch, nm, dv, pa, sa⟩
    exact hSret (by decide) hCc (by omega) (by dsimp [loadSessionPollSpec, encMaxCalleeStack]; omega) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hs.poll_load_session_ok sr fp sp ap d1 d2 d3 tr ch nm dv pa sa)
  · rcases p with ⟨s, a, pa, sa⟩
    exact hGpr (by decide) hCc (by omega) (by omega) (by dsimp [loadSessionSpec, ExtDepsStoresSpecs.boxed24AddrTraitSpec, encMaxCalleeStack]; omega) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hs.load_session_ok s a pa sa)
  · exact False.elim hBot

set_option maxRecDepth 36368 in
private theorem cliRatchetEncrypt_noTls :
    ProofLib.Arm64.V4.fnUsesTlsBase cliRatchetEncrypt_l1 = false := by
  decide +kernel

set_option maxRecDepth 36368 in
private theorem cliRatchetEncrypt_noTailCall :
    ∀ (ab : AllocaId → BitVec 64) (desc : ProofLib.Arm64.V4.Arm64AtomCalleeDesc)
      (_calleeCc : CallConv Arm64Loc) (_sig : CallSig) (_spec : V4CallSpec SepProp),
      FrameChunksAbLayout cliRatchetEncrypt_hints.frameSize cliRatchetEncrypt_hints.chunks ab →
      (∃ b ∈ cliRatchetEncrypt_l1.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
      False := fun _ _ _ _ _ _ h =>
  ProofLib.Arm64.V4.no_tailCall_of_blocks_all (by decide +kernel) h

private theorem enc_hints_callees_sym (d : ProofLib.Arm64.V4.Arm64AtomCalleeDesc)
    (hd : d ∈ cliRatchetEncrypt_hints.callees) (pl : LinkPlacement) :
    encSymAddr pl d.sym = pl.resolveTarget d.target d.addend ∧
    pl.isUndefWeakTarget d.target = false ∧ d.flavor = .sysv := by
  revert hd
  have hAll : cliRatchetEncrypt_hints.callees.all (fun d =>
      decide (d.target = RatchetEncrypt5.encTargetRef d.sym) && decide (d.addend = 0) &&
      decide (d.flavor = .sysv)) = true := by decide +kernel
  intro hd
  have h1 := List.all_eq_true.mp hAll d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  rcases h1 with ⟨⟨ht, ha⟩, hf⟩
  refine ⟨?_, ?_, hf⟩
  · rw [ht, ha]; rfl
  · rw [ht]
    have hW : cliRatchetEncrypt_hints.callees.all (fun x =>
        match RatchetEncrypt5.encTargetRef x.sym with
        | .sym _ w => !w | .atom _ _ => true) = true := by decide +kernel
    have hw1 := List.all_eq_true.mp hW d hd
    cases htr : RatchetEncrypt5.encTargetRef d.sym with
    | sym s w =>
      rw [htr] at hw1
      cases w
      · rfl
      · simp at hw1
    | atom a off => rfl

private theorem enc_hints_indCalls_ok (d : ProofLib.Arm64.V4.Arm64IndCallDesc)
    (hd : d ∈ cliRatchetEncrypt_hints.indCalls) :
    d.flavor = .sysv ∧ d.isTail = false := by
  have hAll : cliRatchetEncrypt_hints.indCalls.all (fun d =>
      decide (d.flavor = .sysv) && !d.isTail) = true := by decide +kernel
  have h1 := List.all_eq_true.mp hAll d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
  exact h1

private theorem enc_hints_dataRefs_ok (d : ProofLib.Arm64.V4.Arm64DataRefDesc)
    (hd : d ∈ cliRatchetEncrypt_hints.dataRefs) (pl : LinkPlacement) :
    encSymAddr pl d.sym + BitVec.ofInt 64 d.symAddend = pl.resolveTarget d.target d.addend := by
  have hAll : cliRatchetEncrypt_hints.dataRefs.all (fun d =>
      decide (d.target = RatchetEncrypt5.encTargetRef d.sym) && decide (d.addend = 0) &&
      decide (d.symAddend = 0)) = true := by decide +kernel
  have h1 := List.all_eq_true.mp hAll d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  rcases h1 with ⟨⟨ht, ha⟩, hsa⟩
  rw [ht, ha, hsa]; exact BitVec.add_zero _

private theorem enc_hints_syms_ok (d : ProofLib.Arm64.V4.Arm64AtomSymDesc)
    (hd : d ∈ cliRatchetEncrypt_hints.syms) (pl : LinkPlacement) :
    encSymAddr pl d.sym = pl.resolveTarget d.target d.addend := by
  have hAll : cliRatchetEncrypt_hints.syms.all (fun d =>
      decide (d.target = RatchetEncrypt5.encTargetRef d.sym) && decide (d.addend = 0)) = true := by
    decide +kernel
  have h1 := List.all_eq_true.mp hAll d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  rw [h1.1, h1.2]; rfl

private theorem ratchetEnc_lowerSound
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortPre : SepProp)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit (pl.atomAddr encryptAtom.id) ctx
      (fun ab => machEnvCtxAtSp onExit ctx
        (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0))
        (fun _ => encMaxCalleeStack m pops sops) (ab 0) .sysv)
      cliRatchetEncrypt_cc (3040 + encMaxCalleeStack m pops sops) .sysv
      (fun sp0 ab => FrameChunksAbLayoutAt sp0 cliRatchetEncrypt_hints.frameSize cliRatchetEncrypt_hints.chunks ab)
      cliRatchetEncrypt_l1 := by
  have hCode : ctx ⊢ CodeAtomLoaded encryptAtom pl :=
    Entails.trans hctx (by dsimp only [CliHrmLoadedCtx, CliRatchetCodeCtx]; sep_cancel)
  have hVen : ctx ⊢ AtomVeneersLoaded encryptAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (atomVeneersLoaded_of_noVeneers (hpl.no_veneers encryptAtom.id))
  have hSpEq : ∀ ab, frameChunksCallerSp cliRatchetEncrypt_hints.frameSize
      cliRatchetEncrypt_hints.chunks ab = ab 0 := fun _ =>
    ProofLib.Arm64.V4.frameChunksCallerSp_eq_ab0 (by decide +kernel)
  have hcc0 : cliRatchetEncrypt_ccTable.lookup cliRatchetEncrypt_l1.cc = some cliRatchetEncrypt_cc := by
    decide +kernel
  refine arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp
    onExit encryptAtom pl ctx cliRatchetEncrypt_ccTable cliRatchetEncrypt_cc
    cliRatchetEncrypt_hints cliRatchetEncrypt_l1
    (fun ab => machEnvCtxAtSp onExit ctx
      (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0))
      (fun _ => encMaxCalleeStack m pops sops) (ab 0) .sysv)
    (encMaxCalleeStack m pops sops)
    (fun _ => encMaxCalleeStack m pops sops)
    hcc0 (fun _ h => h) hCode hVen
    cliRatchetEncrypt_atom_ok (fun _ _ => Nat.le_refl _)
    (fun ab desc calleeCc sig spec _ _ hMem hLk hSig hCall => by
      obtain ⟨hAddr, hWeak, hFlav⟩ := enc_hints_callees_sym desc hMem pl
      rw [hSpEq ab, ← hAddr]
      rw [hFlav] at hSig
      exact ⟨hWeak, machEnvCtxAtSp_fnSpecAt
        (ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0))
        (stackOf := fun _ => encMaxCalleeStack m pops sops)
        hLk hSig hCall⟩)
    (hNoTls := cliRatchetEncrypt_noTls)
    (hTailCalls := fun ab desc calleeCc sig spec hLay hTail _ _ _ _ =>
      False.elim (cliRatchetEncrypt_noTailCall ab desc calleeCc sig spec hLay hTail))
    (hDataRefs := fun ab desc _ hMem => enc_hints_dataRefs_ok desc hMem pl)
    (indCalleeStack := fun _ => encMaxCalleeStack m pops sops)
    (hIndStackLe := fun d hd => by
      rw [(enc_hints_indCalls_ok d hd).2]; exact Nat.le_refl _)
    (hIndCalls := fun ab desc calleeCc targetPc spec _ hMem hLk hCall => by
      rw [(enc_hints_indCalls_ok desc hMem).1]
      exact ratchetEnc_indSound m F K pops sops abortPre (ab 0) hs desc.ccId calleeCc targetPc spec hLk hCall)
    (hSyms := fun ab desc _ hMem => enc_hints_syms_ok desc hMem pl)

/-! ## 2. Block WP Abbreviation & Shared Exit / Epilogue (`b41`, `b40`, `b39`, `b117`) -/

private abbrev encBlk (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (Q : List Val → SepProp) (bid : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased ext { tlsBase := 0#64 } cliRatchetEncrypt_l1 ab
    (fun rets => |==> (midAllocaRes arm64V4Arch.logic cliRatchetEncrypt_l1.allocas ab ∗ Q rets))
    (fun rets => |==> Q rets)
    (fun o _ => onExit o) bid args

private theorem enc_b41 {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {Q : List Val → SepProp}
    {stackP remP : SepProp}
    (hab : (ab 0).toNat + 2944 ≤ 2 ^ 64)
    (hstack : stackP ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : remP ⊢ |==> Q []) :
    stackP ∗ remP ⊢ encBlk onExit ext ab Q 41 [] := by
  dsimp only [encBlk]
  prog_enter; prog_steps_block
  refine Entails.trans (sepConj_mono hstack hQ) ?_
  refine Entails.trans (AtomSep.bupd_sepConj _ _) ?_
  refine Entails.trans (bupd_mono ?_) (Entails.of_eq (AtomSep.bupd_trans _))
  prog_reclaim

/-- Split `ptsTo p .full bs` (`bs.length = 216`) into 13×16-byte `ptsToU128` + 8-byte `ptsToU64`. -/
private theorem ptsTo_216_to_words (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 216) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗ ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗
       ptsToU128 (p + 32#64) .full (word128OfBytesLE (bs.drop 32) 0) ∗ ptsToU128 (p + 48#64) .full (word128OfBytesLE (bs.drop 48) 0) ∗
       ptsToU128 (p + 64#64) .full (word128OfBytesLE (bs.drop 64) 0) ∗ ptsToU128 (p + 80#64) .full (word128OfBytesLE (bs.drop 80) 0) ∗
       ptsToU128 (p + 96#64) .full (word128OfBytesLE (bs.drop 96) 0) ∗ ptsToU128 (p + 112#64) .full (word128OfBytesLE (bs.drop 112) 0) ∗
       ptsToU128 (p + 128#64) .full (word128OfBytesLE (bs.drop 128) 0) ∗ ptsToU128 (p + 144#64) .full (word128OfBytesLE (bs.drop 144) 0) ∗
       ptsToU128 (p + 160#64) .full (word128OfBytesLE (bs.drop 160) 0) ∗ ptsToU128 (p + 176#64) .full (word128OfBytesLE (bs.drop 176) 0) ∗
       ptsToU128 (p + 192#64) .full (word128OfBytesLE (bs.drop 192) 0) ∗ ptsToU64 (p + 208#64) .full (word64OfBytesLE (bs.drop 208) 0)) := by
  rw [RatchetEncrypt1.split_ptsTo_word128 p (n := 200) hl,
      RatchetEncrypt1.split_ptsTo_word128 (p + 16#64) (n := 184) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word128 (p + 16#64 + 16#64) (n := 168) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word128 (p + 16#64 + 16#64 + 16#64) (n := 152) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word128 (p + 16#64 + 16#64 + 16#64 + 16#64) (n := 136) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word128 (p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (n := 120) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word128 (p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (n := 104) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word128 (p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (n := 88) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word128 (p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (n := 72) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word128 (p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (n := 56) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word128 (p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (n := 40) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word128 (p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (n := 24) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word128 (p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (n := 8) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word64 (p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (n := 0) (by simp [hl])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, List.eq_nil_of_length_eq_zero (by simp [hl] : (bs.drop 216).length = 0), AtomSep.ptsTo_nil, AtomSep.sepConj_emp]

private theorem ptsToUninit_216_to_chunks (p : BitVec 64) :
    ptsToUninit p 216 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
       ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 16 ∗
       ptsToUninit (p + 96#64) 16 ∗ ptsToUninit (p + 112#64) 16 ∗ ptsToUninit (p + 128#64) 16 ∗
       ptsToUninit (p + 144#64) 16 ∗ ptsToUninit (p + 160#64) 16 ∗ ptsToUninit (p + 176#64) 16 ∗
       ptsToUninit (p + 192#64) 16 ∗ ptsToUninit (p + 208#64) 8) := by
  simpa only [uninitSegs, segsSum, Nat.add_zero, BitVec.add_assoc, BitVec.reduceAdd] using
    ptsToUninit_eq_segs [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8] p (by decide)

private theorem ptsToUninit_248_to_chunks (p : BitVec 64) :
    ptsToUninit p 248 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 216) := by
  simpa only [uninitSegs, segsSum, Nat.add_zero, BitVec.add_assoc, BitVec.reduceAdd] using
    ptsToUninit_eq_segs [8, 8, 8, 8, 216] p (by decide)

private theorem hstack_reclaim_r {M1 M2 S T : SepProp}
    (hf : M1 ⊢ |==> M2) (hs : M2 ∗ S ⊢ |==> T) : M1 ∗ S ⊢ |==> T :=
  Entails.trans (sepConj_mono_left S hf)
    (Entails.trans (AtomSep.bupd_frame_r M2 S) (AtomSep.bupd_bind hs))

/-- Read-only spilled argument slots `[ab0 + 176 .. ab0 + 252)` (`76` B), written once in `b0`. -/
private def EncArgs (pl : LinkPlacement)
    (ab0 ptPtr remotePtr localPtr sessPtr idPtr : BitVec 64) (ptLen : Nat) : SepProp :=
  ptsToU64 (ab0 + 176#64) .full ptPtr ∗
  ptsToU64 (ab0 + 184#64) .full (BitVec.ofNat 64 ptLen) ∗
  ptsToU64 (ab0 + 192#64) .full remotePtr ∗
  ptsToU64 (ab0 + 200#64) .full localPtr ∗
  ptsToU64 (ab0 + 208#64) .full sessPtr ∗
  ptsToU64 (ab0 + 216#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
  ptsToU64 (ab0 + 224#64) .full idPtr ∗
  ptsToU64 (ab0 + 232#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
  ptsToU64 (ab0 + 240#64) .full 0#64 ∗
  ptsToU32 (ab0 + 248#64) .full 0#32

private theorem encArgs_uninit (pl : LinkPlacement)
    (ab0 ptPtr remotePtr localPtr sessPtr idPtr : BitVec 64) (ptLen : Nat) :
    EncArgs pl ab0 ptPtr remotePtr localPtr sessPtr idPtr ptLen ⊢
      |==> ptsToUninit (ab0 + 176#64) 76 := by
  dsimp only [EncArgs]; v5_forget_uninit

private abbrev PeerDirOwn (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (idPtr : BitVec 64) (ch : DirChanges) : SepProp :=
  DirOwn block (idPtr + 40#64)
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full ch

private abbrev SessDirOwn (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (sessPtr : BitVec 64) (ch : DirChanges) : SepProp :=
  DirOwn block sessPtr (pl.atomAddr cst8Atom.id) 8 .full ch

private abbrev EncEvalPost (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (sretPtr idPtr sessPtr : BitVec 64)
    (ev : HrmEval (CiphertextMessageVal × DirChanges × DirChanges × DirChanges)) : SepProp :=
  match ev with
  | .ok (cmOut, _, c2, c3) =>
    PollReadyCiphertextResultOwn block sretPtr (some cmOut) ∗
    PeerDirOwn pl block idPtr c2 ∗ SessDirOwn pl block sessPtr c3
  | .err =>
    ∃ₛ c2 c3 : DirChanges,
      PollReadyCiphertextResultOwn block sretPtr none ∗
      PeerDirOwn pl block idPtr c2 ∗ SessDirOwn pl block sessPtr c3
  | .panic => ⌜False⌝

private abbrev encFinishPhys (sops : CliStoresSpqrOps) (rLen : Nat) : Nat :=
  mallocPhysCost 32 + sops.pollPhys +
    max (mallocPhysCost rLen)
      (mallocPhysCost 32 + sops.pollPhys +
        (mallocPhysCost 32 + mallocPhysCost 32 + sops.sessPollPhys))

private abbrev encFinishSlots (sops : CliStoresSpqrOps) (rLen : Nat) : Nat :=
  mallocSlotsCost 32 + sops.pollSlots +
    max (mallocSlotsCost rLen)
      (mallocSlotsCost 32 + sops.pollSlots +
        (mallocSlotsCost 32 + mallocSlotsCost 32 + sops.sessPollSlots))

private abbrev UnackTuple :=
  Option (BitVec 32) × Option (BitVec 32) × BitVec 64 × BitVec 32 × PublicKey × Option (List (BitVec 8)) × BitVec 32

private abbrev encUnackKyberPhys (optUnack : Option UnackTuple) : Nat :=
  match optUnack with
  | none => 0
  | some (_, kpkId, _, _, _, kyberCtOpt, _) => match kpkId, kyberCtOpt with | some _, some bs => if bs.length = 0 then 0 else mallocPhysCost bs.length | _, _ => 0

private abbrev encUnackKyberSlots (optUnack : Option UnackTuple) : Nat :=
  match optUnack with
  | none => 0
  | some (_, kpkId, _, _, _, kyberCtOpt, _) => match kpkId, kyberCtOpt with | some _, some bs => if bs.length = 0 then 0 else mallocSlotsCost bs.length | _, _ => 0

private abbrev encUnackPhys (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (ptLen rLen : Nat) (optUnack : Option UnackTuple) : Nat :=
  encUnackKyberPhys optUnack + sops.otrPhys ptLen + pops.callPhys + encFinishPhys sops rLen

private abbrev encUnackSlots (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (ptLen rLen : Nat) (optUnack : Option UnackTuple) : Nat :=
  encUnackKyberSlots optUnack + sops.otrSlots ptLen + pops.callSlots + encFinishSlots sops rLen

private abbrev encPanDom (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sops : CliStoresSpqrOps) (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (tape : List (BitVec 8)) : Prop :=
  sops.otrPqrValid otr.pqrState ∧
  (otr.senderChainKey.index = BitVec.allOnes 32 →
    sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true ∨
    ((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true) ∧
  (pops.allowSampleNttExcuse ∨ sops.spqrSendTerminates otr.pqrState (coinsTapePad tape))

private abbrev encUnackDom (F : ShaCompress) (K : MlKem) (sops : CliStoresSpqrOps)
    (ptext rName lName : List (BitVec 8)) (rDev lDev : BitVec 8) (tape : List (BitVec 8))
    (sd : ProtoSessionData) (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (optUnack : Option (Option (BitVec 32) × Option (BitVec 32) × BitVec 64 × BitVec 32 ×
      PublicKey × Option (List (BitVec 8)) × BitVec 32)) : Prop :=
  match optUnack with
  | none =>
    sops.otrSendPre otr ptext none (coinsTapePad tape) ∧
    (∀ sm otr', sops.otrEncryptEval F K otr ptext none (coinsTapePad tape) = .ok (sm, otr') →
      sops.sessSerBounded [] (some (applyOtrProto otr' sd)))
  | some (_, kpkId, tvSec, tvNsec, _, kyberCtOpt, _) =>
    0 ≤ tvSec.toInt ∧ tvSec.toInt + 2592000 < 2 ^ 63 ∧ tvNsec.toNat < 1000000000 ∧
    (match kyberCtOpt with | none => True | some bs => bs.length ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ) ∧
    sops.otrSendPre otr ptext
      (serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32))
      (coinsTapePad tape) ∧
    (∀ sm otr', sops.otrEncryptEval F K otr ptext
        (serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32))
        (coinsTapePad tape) = .ok (sm, otr') →
      LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.PksmNewBounded
        (match kpkId, kyberCtOpt with | some id, some bs => some ⟨id, bs⟩ | _, _ => none) sm ∧
      sops.sessSerBounded [] (some (applyOtrProto otr' sd)))

private abbrev encSdDom (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sops : CliStoresSpqrOps) (ptext rName lName : List (BitVec 8)) (rDev lDev : BitVec 8)
    (tape : List (BitVec 8)) (sd : ProtoSessionData) : Prop :=
  sd.remoteIdentityPublic.length < 2 ^ 63 ∧
  (∀ p, sd.pendingPreKey = some p → p.timestamp.toNat < 2 ^ 63) ∧
  (pops.otrSessionAfter sd = sd ∨ pops.otrSessionAfter sd = { sd with pqRatchetState := [] }) ∧
  pops.unackEval (pops.otrSessionAfter sd) = pops.unackEval sd ∧
  (∀ otr, pops.otrExtract sd = .ok otr →
    ¬ sd.remoteIdentityPublic.isEmpty ∧
    otr.pqrState.length ≤ 300000 ∧
    encPanDom F K pops sops otr tape ∧
    (match pops.unackEval sd with
     | none => True
     | some optUnack => encUnackDom F K sops ptext rName lName rDev lDev tape sd otr optUnack))

private theorem bupd_elim_sep_l {A R T : SepProp} (h : A ∗ R ⊢ |==> T) :
    (|==> A) ∗ R ⊢ |==> T :=
  Entails.trans (AtomSep.bupd_frame_r A R) (AtomSep.bupd_bind h)

private theorem entails_pure_frame {P Q F : SepProp} {φ : Prop}
    (hφ : φ) (h : P ⊢ Q ∗ F) : P ⊢ (⌜φ⌝ ∗ Q) ∗ F :=
  Entails.trans h (sepConj_mono_left F (pure_sepConj_intro_left hφ Entails.rfl))

private theorem bupd_forget_pubKey_l (p : BitVec 64) (pk : PublicKey) {R T : SepProp}
    (h : ptsToUninit p 32 ∗ R ⊢ |==> T) :
    LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt p .full pk ∗ R ⊢ |==> T := by
  dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt]; rw [AtomSep.sepConj_assoc]
  exact pure_sepConj_elim_left fun _ =>
    Entails.trans (sepConj_mono_left _ (bupd_forget_bytes p pk.bytes.toList pk.bytes.property))
      (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_bind h))

private theorem bupd_forget_idKey_l (p : BitVec 64) (ik : IdentityKey) {R T : SepProp}
    (h : ptsToUninit p 32 ∗ R ⊢ |==> T) :
    IdentityKeyAt p .full ik ∗ R ⊢ |==> T :=
  bupd_forget_pubKey_l p ik.publicKey h

private theorem bupd_forget_encArgs_l (pl : LinkPlacement)
    (ab0 ptPtr remotePtr localPtr sessPtr idPtr : BitVec 64) (ptLen : Nat) {R T : SepProp}
    (h : ptsToUninit (ab0 + 176#64) 76 ∗ R ⊢ |==> T) :
    EncArgs pl ab0 ptPtr remotePtr localPtr sessPtr idPtr ptLen ∗ R ⊢ |==> T :=
  Entails.trans (sepConj_mono_left _ (encArgs_uninit pl ab0 ptPtr remotePtr localPtr sessPtr idPtr ptLen))
    (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_bind h))

private theorem cliAddressOwn_split_ref {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (nm : List (BitVec 8)) (dev : BitVec 8) :
    CliAddressOwn block p dq nm dev ⊢
      ∃ₛ pad7 : List (BitVec 8), ⌜p.toNat + 32 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗
        CliAddressRef block p dq nm dev ∗ ptsTo (p + 25#64) dq pad7 := by
  dsimp only [CliAddressOwn, CliAddressRef]
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨h32, hp7⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine pure_sepConj_intro_left ⟨h32, hp7⟩ ?_
  refine Entails.trans (pure_sepConj_intro_left h32 Entails.rfl) ?_; sep_perm

private theorem cliAddressRef_join_own {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (nm : List (BitVec 8)) (dev : BitVec 8)
    {pad7 : List (BitVec 8)} (hp7 : pad7.length = 7) :
    CliAddressRef block p dq nm dev ∗ ptsTo (p + 25#64) dq pad7 ⊢
      CliAddressOwn block p dq nm dev := by
  dsimp only [CliAddressRef, CliAddressOwn]; v5_unpack; rename_i h32
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine pure_sepConj_intro_left ⟨h32, hp7⟩ ?_; sep_perm

private theorem join_u128_u64_bs (p : BitVec 64) (q : BitVec 128) (w : BitVec 64)
    {bs : List (BitVec 8)} (hbs : bs.length = 192) :
    (ptsToU128 p .full q ∗ ptsToU64 (p + 16#64) .full w ∗ ptsTo (p + 24#64) .full bs) =
    ptsTo p .full (Arm64.leBytes128 q ++ Arm64.leBytes64 w ++ bs) := by
  have h16 : (Arm64.leBytes128 q).length = 16 := by unfold Arm64.leBytes128; simp
  rw [List.append_assoc, ptsTo_append (by simp [h16, hbs]), ptsTo_append (by simp [hbs])]
  simp only [ptsToU128, ptsToU64, ProofLib.Core.V5.leBytes64_len, h16, BitVec.add_assoc, BitVec.reduceAdd]

open Lean (Expr Name mkConst mkApp mkApp2 mkNatLit) in
private meta partial def encFlatSep (e : Expr) : Array Expr :=
  match e.consumeMData.getAppFnArgs with
  | (``AtomSep.sepConj, #[a, b]) => encFlatSep a ++ encFlatSep b
  | (``AtomSep.emp, #[]) => #[]
  | _ => #[e]

open Lean (Expr mkConst mkApp2) in
private meta def encMkSep (xs : Array Expr) : Expr :=
  if xs.isEmpty then mkConst ``AtomSep.emp
  else Id.run do
    let mut acc := xs.back!
    for i in [:xs.size - 1] do
      acc := mkApp2 (mkConst ``AtomSep.sepConj) xs[xs.size - 2 - i]! acc
    return acc

open Lean (Expr) in
private meta def isRawMemLeaf (e : Expr) : Bool :=
  match e.consumeMData.getAppFnArgs with
  | (``AtomSep.ptsToUninit, _) => true
  | (``AtomSep.ptsTo, #[_, dq, _]) | (``AtomSep.ptsToU8, #[_, dq, _])
  | (``AtomSep.ptsToU16, #[_, dq, _]) | (``AtomSep.ptsToU32, #[_, dq, _])
  | (``AtomSep.ptsToU64, #[_, dq, _]) | (``AtomSep.ptsToU128, #[_, dq, _]) =>
    dq.consumeMData.isConstOf ``AtomSep.Dfrac.full
  | _ => false

private theorem elim_bupd_encBlk {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {Q : List Val → SepProp} {bid : BlockId} {args : List Val}
    {blk : ProofLib.V4.V4Block}
    (hBlk : cliRatchetEncrypt_l1.blocks[bid]? = some blk)
    {P : SepProp} (h : P ⊢ wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext {} fun o _ => onExit o)
      .erased ext {} cliRatchetEncrypt_l1 ab
      (fun rets => |==> (midAllocaRes arm64V4Arch.logic cliRatchetEncrypt_l1.allocas ab ∗ Q rets))
      (fun rets => |==> Q rets) (fun o _ => onExit o) bid args)
    (hOps : LibsignalBinary.Proofs.Common.V5Kit.opsStartsWithPureThenBupd blk.ops = true := by decide) :
    (|==> P) ⊢ wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext {} fun o _ => onExit o)
      .erased ext {} cliRatchetEncrypt_l1 ab
      (fun rets => |==> (midAllocaRes arm64V4Arch.logic cliRatchetEncrypt_l1.allocas ab ∗ Q rets))
      (fun rets => |==> Q rets) (fun o _ => onExit o) bid args := by
  have hE := LibsignalBinary.Proofs.Common.V5Kit.elimBupd_wpBlockTerm_prog_of_pureThenBupd
    (P := MidProg.empty) (ext := ext) (cfg := {}) (fn := cliRatchetEncrypt_l1) (ab := ab)
    (post := fun rets => |==> (midAllocaRes arm64V4Arch.logic cliRatchetEncrypt_l1.allocas ab ∗ Q rets))
    (tailPost := fun rets => |==> Q rets) (onExit := fun o _ => onExit o)
    (bid := bid) (args := args) hBlk hOps
  exact Entails.trans (AtomSep.bupd_mono h) hE.elim_bupd

private theorem nat_le_pow64 {n : Nat} (h : Nat.ble n (2 ^ 64) = true) : n ≤ 2 ^ 64 :=
  Nat.le_of_ble_eq_true h

private theorem bv64_add_off_eq (base : BitVec 64) (a b c : Nat)
    (h : (a + b) % 2 ^ 64 = c % 2 ^ 64) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 c := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem bv64_add_zero_r (base : BitVec 64) : base + BitVec.ofNat 64 0 = base := by
  simp

private theorem enc_entails_lift_bupd {P Q : SepProp} (h : P ⊢ Q) : P ⊢ |==> Q :=
  Entails.trans h (AtomSep.bupd_intro Q)

private theorem enc_entails_bupd_sep_pair {P1 P2 Q1 Q2 : SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) : P1 ∗ P2 ⊢ |==> (Q1 ∗ Q2) :=
  Entails.trans (AtomSep.sepConj_mono h1 h2)
    (Entails.trans (AtomSep.bupd_frame_r Q1 (|==> Q2))
      (AtomSep.bupd_bind (AtomSep.bupd_frame_l Q1 Q2)))

private theorem enc_bupd_uninit_merge {P1 P2 : SepProp} {a1 a2 : BitVec 64} {n1 n2 m : Nat}
    (h1 : P1 ⊢ |==> ptsToUninit a1 n1) (h2 : P2 ⊢ |==> ptsToUninit a2 n2)
    (ha : a2 = a1 + BitVec.ofNat 64 n1) (hm : n1 + n2 = m) (hle : m ≤ 2 ^ 64) :
    P1 ∗ P2 ⊢ |==> ptsToUninit a1 m := by
  subst ha hm
  refine Entails.trans (enc_entails_bupd_sep_pair h1 h2) (AtomSep.bupd_mono ?_)
  rw [AtomSep.ptsToUninit_add hle]; exact Entails.rfl

private theorem enc_entails_uninit_merge {P1 P2 : SepProp} {a1 a2 : BitVec 64} {n1 n2 m : Nat}
    (h1 : P1 ⊢ ptsToUninit a1 n1) (h2 : P2 ⊢ ptsToUninit a2 n2)
    (ha : a2 = a1 + BitVec.ofNat 64 n1) (hm : n1 + n2 = m) (hle : m ≤ 2 ^ 64) :
    P1 ∗ P2 ⊢ ptsToUninit a1 m := by
  subst ha hm
  refine Entails.trans (AtomSep.sepConj_mono h1 h2) ?_
  rw [AtomSep.ptsToUninit_add hle]; exact Entails.rfl

open Lean (Expr Name mkConst mkApp mkApp2 mkApp3 mkApp4 mkApp6 mkAppN mkNatLit) in
private meta partial def encParseNat? (e : Expr) : Option Nat :=
  let e := e.consumeMData
  if let some n := e.rawNatLit? then some n
  else match e.getAppFnArgs with
    | (``OfNat.ofNat, #[_, n, _]) => encParseNat? n
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) => (encParseNat? a).bind fun na => (encParseNat? b).map (na + ·)
    | (``Nat.add, #[a, b]) => (encParseNat? a).bind fun na => (encParseNat? b).map (na + ·)
    | _ => none

open Lean (Expr) in
private meta def encParseBv64? (e : Expr) : Option Nat :=
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) => (encParseNat? n).map (· % (2 ^ 64))
  | (``BitVec.ofNat, #[w, n]) =>
    if encParseNat? w == some 64 then (encParseNat? n).map (· % (2 ^ 64)) else none
  | _ => none

open Lean (Expr mkConst mkApp mkApp2 mkApp6 mkNatLit) in
private meta def encMkAddrOff (base : Expr) (off : Nat) : Expr :=
  if off == 0 then base
  else
    let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
    let instAdd := mkApp2 (mkConst ``instHAdd [0]) bv64 (mkApp (mkConst ``BitVec.instAdd) (mkNatLit 64))
    let offE := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit off)
    mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64 bv64 bv64 instAdd base offE

open Lean (Expr mkConst mkApp mkApp2 mkApp3 mkApp4 mkApp5 mkApp6 mkNatLit) in
open Lean.Meta (mkEqRefl mkEqTrans mkEqSymm mkCongrArg) in
private meta partial def encSplitAddrPf (e : Expr) : Lean.MetaM (Expr × Nat × Expr) := do
  let eC := e.consumeMData
  let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
  match eC.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    if let some kb := encParseBv64? b then
      let (base, ka, ha) ← encSplitAddrPf a
      let addFn := mkApp4 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64 bv64 bv64
        (mkApp2 (mkConst ``instHAdd [0]) bv64 (mkApp (mkConst ``BitVec.instAdd) (mkNatLit 64)))
      let bOf := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit kb)
      let flipAdd := Lean.Expr.lam `x bv64 (mkApp2 addFn (Lean.Expr.bvar 0) bOf) .default
      let hStep ← mkCongrArg flipAdd ha
      if ka == 0 then
        if kb == 0 then
          let hZ := mkApp (mkConst ``bv64_add_zero_r) base
          return (base, 0, ← mkEqTrans hStep hZ)
        else
          return (base, kb, hStep)
      else
        let c := (ka + kb) % (2 ^ 64)
        let hc ← mkEqRefl (mkNatLit c)
        let hAssoc := mkApp5 (mkConst ``bv64_add_off_eq) base (mkNatLit ka) (mkNatLit kb) (mkNatLit c) hc
        let hTot ← mkEqTrans hStep hAssoc
        if c == 0 then
          return (base, 0, ← mkEqTrans hTot (mkApp (mkConst ``bv64_add_zero_r) base))
        else
          return (base, c, hTot)
    else
      return (eC, 0, ← mkEqRefl eC)
  | _ => return (eC, 0, ← mkEqRefl eC)

open Lean (Expr mkConst mkApp mkApp2 mkApp3 mkApp4 mkApp5 mkNatLit) in
open Lean.Meta (mkEqRefl mkEqTrans mkEqSymm mkCongrArg) in
private meta def encProveAddContig (base _ _ : Expr) (off1 len1 off2 : Nat)
    (h1 h2 : Expr) : Lean.MetaM Expr := do
  -- `h1 : a1 = encMkAddrOff base off1`, `h2 : a2 = encMkAddrOff base off2`, `off2 = (off1 + len1) % 2^64`
  let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let addFn := mkApp4 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64 bv64 bv64
    (mkApp2 (mkConst ``instHAdd [0]) bv64 (mkApp (mkConst ``BitVec.instAdd) (mkNatLit 64)))
  let lOf := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit len1)
  let flipAdd := Lean.Expr.lam `x bv64 (mkApp2 addFn (Lean.Expr.bvar 0) lOf) .default
  let h1Back ← mkCongrArg flipAdd (← mkEqSymm h1)
  if off1 == 0 then
    if off2 == 0 then
      -- `a2 = base`, need `a2 = a1 + 0` (via `base = base + 0 = a1 + 0`)
      let hZ ← mkEqSymm (mkApp (mkConst ``bv64_add_zero_r) base)
      mkEqTrans h2 (← mkEqTrans hZ h1Back)
    else
      mkEqTrans h2 h1Back
  else
    let hc ← mkEqRefl (mkNatLit off2)
    let hAssoc ← mkEqSymm (mkApp5 (mkConst ``bv64_add_off_eq) base (mkNatLit off1) (mkNatLit len1) (mkNatLit off2) hc)
    let h2' ← if off2 == 0 then mkEqTrans h2 (← mkEqSymm (mkApp (mkConst ``bv64_add_zero_r) base)) else pure h2
    mkEqTrans h2' (← mkEqTrans hAssoc h1Back)

private theorem enc_list_length_drop {α : Type} (k : Nat) (l : List α) :
    (l.drop k).length = l.length - k := List.length_drop

open Lean (Expr mkConst mkApp mkApp2 mkApp3 mkNatLit instantiateMVars) in
open Lean.Meta (mkAppM mkEqRefl mkCongrArg mkEqTrans isDefEq) in
private meta partial def encProveBytesLen? (bs : Expr) : Lean.Elab.Tactic.TacticM (Option (Nat × Expr)) := do
  let bsC := bs.consumeMData
  match bsC.getAppFnArgs with
  | (``List.nil, _) =>
    return some (0, mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit 0))
  | (``List.cons, #[_, _, tail]) =>
    if let some (n, ht) ← encProveBytesLen? tail then
      return some (n + 1, ← mkAppM ``congrArg #[mkConst ``Nat.succ, ht])
  | (``AsmCore.leBytes16, #[v]) => return some (2, mkApp (mkConst ``AtomSep.Pure.leBytes16_length) v)
  | (``AsmCore.leBytes32, #[v]) => return some (4, mkApp (mkConst ``AtomSep.Pure.leBytes32_len) v)
  | (``AsmCore.leBytes64, #[v]) => return some (8, mkApp (mkConst ``AtomSep.Pure.leBytes64_len) v)
  | (``AsmCore.leBytes128, #[v]) => return some (16, mkApp (mkConst ``AtomSep.Pure.leBytes128_length) v)
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) =>
    if let some (na, ha) ← encProveBytesLen? a then
      if let some (nb, hb) ← encProveBytesLen? b then
        let pf ← mkAppM ``Eq.trans #[← mkAppM ``List.length_append #[a, b],
          ← mkAppM ``congrArg₂ #[mkConst ``Nat.add, ha, hb]]
        return some (na + nb, pf)
  | (``List.drop, #[_, kExpr, l]) =>
    if let some k := encParseNat? kExpr then
      if let some (m, hm) ← encProveBytesLen? l then
        if k ≤ m then
          let hDrop ← mkAppM ``enc_list_length_drop #[kExpr, l]
          let pf ← mkAppM ``Eq.trans #[hDrop, ← mkAppM ``congrArg #[Lean.Expr.lam `x (mkConst ``Nat) (mkApp2 (mkConst ``Nat.sub) (Lean.Expr.bvar 0) kExpr) .default, hm]]
          return some (m - k, pf)
  | _ => pure ()
  for ldecl in ← Lean.getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if let some (_, lhs, rhs) := ty.eq? then
      if let (``List.length, #[_, l]) := lhs.consumeMData.getAppFnArgs then
        if l.consumeMData == bsC then
          if let some n := encParseNat? rhs then
            return some (n, ldecl.toExpr)
  for ldecl in ← Lean.getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if let some (_, lhs, rhs) := ty.eq? then
      if let (``List.length, #[_, l]) := lhs.consumeMData.getAppFnArgs then
        if let some n := encParseNat? rhs then
          if ← isDefEq l bsC then
            return some (n, ldecl.toExpr)
  return none

open Lean (Expr mkConst mkApp mkApp2 mkApp4 mkNatLit) in
private meta def encRecognizeMem? (p : Expr) : Lean.Elab.Tactic.TacticM (Option (Bool × Expr × Nat × Expr)) := do
  let pC := p.consumeMData
  match pC.getAppFnArgs with
  | (``AtomSep.ptsToUninit, #[addr, nExpr]) =>
    if let some n := encParseNat? nExpr then
      return some (false, addr, n, mkApp (mkConst ``AtomSep.Entails.rfl) pC)
    return none
  | (``AtomSep.ptsToU8, #[addr, dq, v]) =>
    if dq.consumeMData.isConstOf ``AtomSep.Dfrac.full then
      return some (true, addr, 1, mkApp2 (mkConst ``bupd_forget_u8) addr v)
    return none
  | (``AtomSep.ptsToU16, #[addr, dq, v]) =>
    if dq.consumeMData.isConstOf ``AtomSep.Dfrac.full then
      return some (true, addr, 2, mkApp2 (mkConst ``LibsignalBinary.Proofs.Common.V5Kit.bupd_forget_u16) addr v)
    return none
  | (``AtomSep.ptsToU32, #[addr, dq, v]) =>
    if dq.consumeMData.isConstOf ``AtomSep.Dfrac.full then
      return some (true, addr, 4, mkApp2 (mkConst ``bupd_forget_u32) addr v)
    return none
  | (``AtomSep.ptsToU64, #[addr, dq, v]) =>
    if dq.consumeMData.isConstOf ``AtomSep.Dfrac.full then
      return some (true, addr, 8, mkApp2 (mkConst ``bupd_forget_u64) addr v)
    return none
  | (``AtomSep.ptsToU128, #[addr, dq, v]) =>
    if dq.consumeMData.isConstOf ``AtomSep.Dfrac.full then
      return some (true, addr, 16, mkApp2 (mkConst ``bupd_forget_u128) addr v)
    return none
  | (``AtomSep.ptsTo, #[addr, dq, bs]) =>
    if dq.consumeMData.isConstOf ``AtomSep.Dfrac.full then
      if let some (n, hlen) ← encProveBytesLen? bs then
        return some (true, addr, n, mkApp4 (mkConst ``bupd_forget_bytes) addr bs (mkNatLit n) hlen)
    return none
  | _ => return none

open Lean (Expr mkConst mkApp mkApp2 mkApp3 mkApp6 mkAppN mkNatLit instantiateMVars) in
open Lean.Meta (mkFreshExprMVar mkAppM mkEqRefl isDefEq) in
open Lean.Elab.Tactic (evalTactic getMainGoal replaceMainGoal) in
local elab "enc_forget_uninit" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let (``AtomSep.Entails, #[lhs, rhs]) := ty.consumeMData.getAppFnArgs
      | throwError "enc_forget_uninit: expected entailment"
    let (rhsIsBupd, rhsInner) :=
      match rhs.consumeMData.getAppFnArgs with
      | (``AtomSep.bupd, #[inner]) => (true, inner)
      | _ => (false, rhs)
    let leaves := encFlatSep lhs
    let mut recAtoms : Array (Expr × Bool × Expr × Nat × Expr × Expr × Nat × Expr) := #[]
    let mut hasSkipped := false
    for leaf in leaves do
      if let some (isB, addr, len, pf) ← encRecognizeMem? leaf then
        let (base, off, hAddr) ← encSplitAddrPf addr
        recAtoms := recAtoms.push (leaf, isB, addr, len, pf, base, off, hAddr)
      else
        hasSkipped := true
    if recAtoms.isEmpty then throwError "enc_forget_uninit: empty LHS"
    let mut groups : Array (Expr × Array (Expr × Bool × Expr × Nat × Expr × Nat × Expr)) := #[]
    for (leaf, isB, addr, len, pf, base, off, hAddr) in recAtoms do
      let mut placed := false
      for gi in [:groups.size] do
        if groups[gi]!.1 == base || (← isDefEq groups[gi]!.1 base) then
          groups := groups.set! gi (groups[gi]!.1, groups[gi]!.2.push (leaf, isB, addr, len, pf, off, hAddr))
          placed := true; break
      if !placed then
        groups := groups.push (base, #[(leaf, isB, addr, len, pf, off, hAddr)])
    -- Collect target `(base, off, len)` intervals from `rhsInner` so we stop merging at exact target boundaries.
    let mut rhsTargets : Array (Expr × Nat × Nat) := #[]
    for rLeaf in encFlatSep rhsInner do
      if let (``AtomSep.ptsToUninit, #[rAddr, rLenE]) := rLeaf.consumeMData.getAppFnArgs then
        if let some rLen := encParseNat? rLenE then
          let (rBase, rOff, _) ← encSplitAddrPf rAddr
          rhsTargets := rhsTargets.push (rBase, rOff, rLen)
    let mut runs : Array (Expr × Array (Expr × Bool × Expr × Nat × Expr × Nat × Expr)) := #[]
    for (base, items) in groups do
      let sorted := items.qsort (fun a b => a.2.2.2.2.2.1 < b.2.2.2.2.2.1)
      let mut curRun : Array (Expr × Bool × Expr × Nat × Expr × Nat × Expr) := #[]
      let mut curStart : Nat := 0
      let mut curEnd : Nat := 0
      for it@(_, _, _, len, _, off, _) in sorted do
        let mut hitTarget := false
        if !curRun.isEmpty then
          for (rb, ro, rl) in rhsTargets do
            if ro == curStart && rl == curEnd - curStart && (rb == base || (← isDefEq rb base)) then
              hitTarget := true; break
        if curRun.isEmpty then
          curRun := #[it]; curStart := off; curEnd := off + len
        else if !hitTarget && off == curEnd then
          curRun := curRun.push it; curEnd := off + len
        else
          runs := runs.push (base, curRun)
          curRun := #[it]; curStart := off; curEnd := off + len
      if !curRun.isEmpty then runs := runs.push (base, curRun)
    let m64 : Nat := 2 ^ 64
    let mut runLhs : Array Expr := #[]
    let mut runRhs : Array Expr := #[]
    let mut runPfs : Array (Bool × Expr) := #[]
    for (base, run) in runs do
      let (p0, isB0, addr0, len0, pf0, off0, hAddr0) := run[0]!
      let mut usedB := isB0
      let mut totLen := len0
      let mut hAcc := pf0
      let mut pAcc := p0
      for i in [1:run.size] do
        let (pi, isBi, addri, leni, pfi, offi, hAddri) := run[i]!
        let ha ← encProveAddContig base addr0 addri off0 totLen offi hAddr0 hAddri
        let newLen := totLen + leni
        if newLen > m64 then throwError "enc_forget_uninit: length overflow {newLen}"
        let hm ← mkEqRefl (mkNatLit newLen)
        let hle := mkApp2 (mkConst ``nat_le_pow64) (mkNatLit newLen) (← mkEqRefl (mkConst ``Bool.true))
        if !usedB && !isBi then
          hAcc := mkAppN (mkConst ``enc_entails_uninit_merge)
            #[pAcc, pi, addr0, addri, mkNatLit totLen, mkNatLit leni, mkNatLit newLen,
              hAcc, pfi, ha, hm, hle]
        else
          let h1 := if usedB then hAcc
            else mkApp3 (mkConst ``enc_entails_lift_bupd) pAcc
              (mkApp2 (mkConst ``AtomSep.ptsToUninit) addr0 (mkNatLit totLen)) hAcc
          let h2 := if isBi then pfi
            else mkApp3 (mkConst ``enc_entails_lift_bupd) pi
              (mkApp2 (mkConst ``AtomSep.ptsToUninit) addri (mkNatLit leni)) pfi
          usedB := true
          hAcc := mkAppN (mkConst ``enc_bupd_uninit_merge)
            #[pAcc, pi, addr0, addri, mkNatLit totLen, mkNatLit leni, mkNatLit newLen,
              h1, h2, ha, hm, hle]
        pAcc := mkApp2 (mkConst ``AtomSep.sepConj) pAcc pi
        totLen := newLen
      runLhs := runLhs.push pAcc
      runRhs := runRhs.push (mkApp2 (mkConst ``AtomSep.ptsToUninit) addr0 (mkNatLit totLen))
      runPfs := runPfs.push (usedB, hAcc)
    let anyBupd := rhsIsBupd || runPfs.any (·.1)
    let mut combLhs := runLhs.back!
    let mut combRhs := runRhs.back!
    let mut combPf :=
      let (ub, pf) := runPfs.back!
      if anyBupd && !ub then mkApp3 (mkConst ``enc_entails_lift_bupd) combLhs combRhs pf else pf
    for i in [:runs.size - 1] do
      let idx := runs.size - 2 - i
      let li := runLhs[idx]!; let ri := runRhs[idx]!
      let (ubi, pfi0) := runPfs[idx]!
      let pfi := if anyBupd && !ubi then mkApp3 (mkConst ``enc_entails_lift_bupd) li ri pfi0 else pfi0
      if anyBupd then
        combPf := mkApp6 (mkConst ``enc_entails_bupd_sep_pair) li combLhs ri combRhs pfi combPf
      else
        combPf := mkApp6 (mkConst ``AtomSep.sepConj_mono) li ri combLhs combRhs pfi combPf
      combLhs := mkApp2 (mkConst ``AtomSep.sepConj) li combLhs
      combRhs := mkApp2 (mkConst ``AtomSep.sepConj) ri combRhs
    let mvPerm ← mkFreshExprMVar (mkApp2 (mkConst ``AtomSep.Entails) lhs combLhs)
    let permTac ← if hasSkipped then `(tactic| sep_cancel) else `(tactic| sep_perm)
    let gsPerm ← Lean.Elab.Tactic.run mvPerm.mvarId! (evalTactic permTac)
    if !gsPerm.isEmpty then throwError "enc_forget_uninit: failed LHS perm"
    let mvFin ← mkFreshExprMVar (mkApp2 (mkConst ``AtomSep.Entails) combRhs rhsInner)
    let gsFin ← Lean.Elab.Tactic.run mvFin.mvarId! do
      evalTactic (← `(tactic|
        (try simp only [BitVec.add_assoc, BitVec.add_zero, BitVec.reduceAdd, Nat.reduceAdd]) <;>
        sep_perm))
    if !gsFin.isEmpty then throwError "enc_forget_uninit: runs `{combRhs}` != `{rhsInner}`"
    let pfPerm ← instantiateMVars mvPerm
    let pfFin ← instantiateMVars mvFin
    let finalPf ←
      if rhsIsBupd then
        let pfMid := if anyBupd then combPf else mkApp3 (mkConst ``enc_entails_lift_bupd) combLhs combRhs combPf
        mkAppM ``AtomSep.Entails.trans #[pfPerm,
          ← mkAppM ``AtomSep.Entails.trans #[pfMid, ← mkAppM ``AtomSep.bupd_mono #[pfFin]]]
      else if anyBupd then
        throwError "enc_forget_uninit: goal requires `|==>` on RHS"
      else
        mkAppM ``AtomSep.Entails.trans #[pfPerm, ← mkAppM ``AtomSep.Entails.trans #[combPf, pfFin]]
    g.assign finalPf
    replaceMainGoal []

private abbrev EncFinishHdrUninit (ab0 remoteIkPtr : BitVec 64) : SepProp :=
  ptsToUninit (ab0 + 56#64) 8 ∗ ptsToUninit (ab0 + 64#64) 8 ∗ ptsToUninit (ab0 + 80#64) 8 ∗
  ptsToUninit (ab0 + 192#64) 8 ∗ ptsToUninit (ab0 + 208#64) 8 ∗ ptsToUninit (ab0 + 216#64) 8 ∗
  ptsToUninit (ab0 + 224#64) 8 ∗ ptsToUninit (ab0 + 232#64) 8 ∗ ptsToUninit (ab0 + 272#64) 24 ∗
  ptsToUninit (ab0 + 296#64) 344 ∗ ptsToUninit (ab0 + 640#64) 8 ∗ ptsToUninit (ab0 + 648#64) 200 ∗
  ptsToUninit remoteIkPtr 32 ∗ ptsToUninit (ab0 + 880#64) 248 ∗ ptsToUninit (ab0 + 1129#64) 1 ∗
  ptsToUninit (ab0 + 1136#64) 16 ∗ ptsToUninit (ab0 + 1184#64) 216

private abbrev EncFinishScratch (ab0 : BitVec 64) : SepProp :=
  ptsToUninit (ab0 + 2416#64) 24 ∗ ptsToUninit (ab0 + 2448#64) 24 ∗
  ptsToUninit (ab0 + 2480#64) 24 ∗ ptsToUninit (ab0 + 2512#64) 216

private abbrev EncPksmUninit (ab0 : BitVec 64) : SepProp :=
  ptsToUninit ab0 8 ∗ ptsToUninit (ab0 + 20#64) 4 ∗ ptsToUninit (ab0 + 36#64) 4 ∗
  ptsToUninit (ab0 + 52#64) 4 ∗ ptsToUninit (ab0 + 2208#64) 24 ∗ ptsToUninit (ab0 + 2232#64) 120 ∗
  ptsToUninit (ab0 + 2352#64) 24 ∗ ptsToUninit (ab0 + 2384#64) 24 ∗
  ptsToUninit (ab0 + 2784#64) 32 ∗ ptsToUninit (ab0 + 2816#64) 32

private abbrev EncFinishHdrNoSd (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (ab0 remotePtr sessPtr idPtr remoteIkPtr : BitVec 64)
    (otr' : OutgoingTripleRatchet (List (BitVec 8))) : SepProp :=
  RatchetEncRoCtx pl ∗
  ptsToU64 (ab0 + 56#64) .full (ab0 + 648#64) ∗ ptsToU64 (ab0 + 64#64) .full remoteIkPtr ∗
  ptsToU64 (ab0 + 80#64) .full (ab0 + 296#64) ∗ ptsToU64 (ab0 + 192#64) .full remotePtr ∗
  ptsToU64 (ab0 + 208#64) .full sessPtr ∗ ptsToU64 (ab0 + 216#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
  ptsToU64 (ab0 + 224#64) .full idPtr ∗ ptsToU64 (ab0 + 232#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
  RustVecVecU8Own block (ab0 + 272#64) .full [] ∗ ptsToU64 (ab0 + 640#64) .full (ab0 + 296#64) ∗
  OutgoingTripleRatchetOwn block (ab0 + 648#64) .full otr' ∗
  ptsToU8 (ab0 + 1129#64) .full 1#8 ∗ ptsToUninit (ab0 + 1136#64) 16 ∗ ptsToUninit (ab0 + 1184#64) 216

private abbrev EncSpineUninit (ab0 : BitVec 64) : SepProp :=
  ptsToUninit ab0 88 ∗ ptsToUninit (ab0 + 176#64) 76 ∗ ptsToUninit (ab0 + 272#64) 856 ∗
  ptsToUninit (ab0 + 1129#64) 1 ∗ ptsToUninit (ab0 + 1136#64) 16 ∗
  ptsToUninit (ab0 + 1184#64) 216 ∗ ptsToUninit (ab0 + 1408#64) 248

private abbrev EncFinishHdr (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (ab0 remotePtr sessPtr idPtr remoteIkPtr : BitVec 64)
    (sd : ProtoSessionData) (otr' : OutgoingTripleRatchet (List (BitVec 8))) : SepProp :=
  RatchetEncRoCtx pl ∗
  ptsToU64 (ab0 + 56#64) .full (ab0 + 648#64) ∗ ptsToU64 (ab0 + 64#64) .full remoteIkPtr ∗
  ptsToU64 (ab0 + 80#64) .full (ab0 + 296#64) ∗ ptsToU64 (ab0 + 192#64) .full remotePtr ∗
  ptsToU64 (ab0 + 208#64) .full sessPtr ∗ ptsToU64 (ab0 + 216#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
  ptsToU64 (ab0 + 224#64) .full idPtr ∗ ptsToU64 (ab0 + 232#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
  RustVecVecU8Own block (ab0 + 272#64) .full [] ∗ SessionStructureOwn block (ab0 + 296#64) .full sd ∗
  ptsToU64 (ab0 + 640#64) .full (ab0 + 296#64) ∗ OutgoingTripleRatchetOwn block (ab0 + 648#64) .full otr' ∗
  ptsToU8 (ab0 + 1129#64) .full 1#8 ∗ ptsToUninit (ab0 + 1136#64) 16 ∗ ptsToUninit (ab0 + 1184#64) 216

private abbrev EncBaseRes (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (ptPtr remotePtr localPtr : BitVec 64) (dqPt dqR dqL : Dfrac)
    (ptext rName lName : List (BitVec 8)) (rDev lDev : BitVec 8) : SepProp :=
  ptsTo ptPtr dqPt ptext ∗ CliAddressOwn block remotePtr dqR rName rDev ∗
  CliAddressOwn block localPtr dqL lName lDev ∗ CliHwStorageInv pl ∗ openatCap

private abbrev EncCoinsEx (pl : LinkPlacement) (dqTape : Dfrac) : SepProp :=
  ∃ₛ np' tp', LibsignalBinary.Proofs.Cli.Coins.CoinsState pl dqTape np' tp'

private abbrev EncCallerRes (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (ptPtr remotePtr localPtr sessPtr idPtr nextPtr : BitVec 64) (dqPt dqR dqL dqTape : Dfrac)
    (ptext rName lName : List (BitVec 8)) (rDev lDev : BitVec 8)
    (chIdPeers chSess : DirChanges) (tape : List (BitVec 8)) : SepProp :=
  PeerDirOwn pl block idPtr chIdPeers ∗ SessDirOwn pl block sessPtr chSess ∗
  EncBaseRes pl block ptPtr remotePtr localPtr dqPt dqR dqL ptext rName lName rDev lDev ∗
  LibsignalBinary.Proofs.Cli.Coins.CoinsState pl dqTape nextPtr tape

private theorem encEvalPost_err_intro {pl : LinkPlacement} {block : BitVec 64 → Nat → SepProp}
    {sretPtr idPtr sessPtr : BitVec 64} {c2 c3 : DirChanges} :
    PollReadyCiphertextResultOwn block sretPtr none ∗
    PeerDirOwn pl block idPtr c2 ∗ SessDirOwn pl block sessPtr c3 ⊢
    EncEvalPost pl block sretPtr idPtr sessPtr .err :=
  Entails.trans
    (sepExists_intro (fun c3' => PollReadyCiphertextResultOwn block sretPtr none ∗
      PeerDirOwn pl block idPtr c2 ∗ SessDirOwn pl block sessPtr c3') c3)
    (sepExists_intro (fun c2' => ∃ₛ c3', PollReadyCiphertextResultOwn block sretPtr none ∗
      PeerDirOwn pl block idPtr c2' ∗ SessDirOwn pl block sessPtr c3') c2)

private theorem encCoinsEx_intro {pl : LinkPlacement} {dqTape : Dfrac} {np : BitVec 64} {tp : List (BitVec 8)} :
    LibsignalBinary.Proofs.Cli.Coins.CoinsState pl dqTape np tp ⊢ EncCoinsEx pl dqTape :=
  Entails.trans
    (sepExists_intro (fun tp' => LibsignalBinary.Proofs.Cli.Coins.CoinsState pl dqTape np tp') tp)
    (sepExists_intro (fun np' => ∃ₛ tp', LibsignalBinary.Proofs.Cli.Coins.CoinsState pl dqTape np' tp') np)

-- Close `P ⊢ |==> T` from `h : H ⊢ |==> T` where `P` and `H` share non-memory frame atoms
-- (e.g. `stackRest`) and all memory atoms in `P` forget & coalesce into those of `H`.
open Lean (Expr Name mkConst mkApp mkApp2 mkNatLit instantiateMVars) in
open Lean.Meta (mkFreshExprMVar mkAppM inferType) in
open Lean.Elab.Tactic (evalTactic elabTerm getMainGoal replaceMainGoal) in
local elab "enc_hstack " hId:ident : tactic => do
  try evalTactic (← `(tactic| dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.asInt, ProofLib.V4.Val.as64, ProofLib.V4.Val.as128, ↓reduceDIte]))
  catch _ => pure ()
  try evalTactic (← `(tactic| dsimp only [EncFinishHdrUninit, EncFinishScratch, EncPksmUninit, EncSpineUninit, EncFinishHdr, EncFinishHdrNoSd] at $hId:ident ⊢))
  catch _ => pure ()
  let hHasEncArgs ← (← getMainGoal).withContext do
    let hTy ← instantiateMVars (← inferType (← elabTerm hId none))
    let (``AtomSep.Entails, #[hLhs, _]) := hTy.consumeMData.getAppFnArgs | return false
    return (encFlatSep hLhs).any (fun e => e.consumeMData.getAppFn.isConstOf ``EncArgs)
  for _ in [:16] do
    let g ← getMainGoal
    let stepped ← g.withContext do
      let ty ← instantiateMVars (← g.getType)
      let (``AtomSep.Entails, #[lhs, rhs]) := ty.consumeMData.getAppFnArgs | return false
      let leaves := encFlatSep lhs
      let mut found : Option (Nat × Expr) := none
      for i in [:leaves.size] do
        let l := leaves[i]!.consumeMData
        match l.getAppFnArgs with
        | (``EncArgs, _) =>
          if !hHasEncArgs then found := some (i, l); break
        | (``LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt, #[_, dq, _]) =>
          if dq.consumeMData.isConstOf ``AtomSep.Dfrac.full then
            found := some (i, l); break
        | (``LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt, #[_, dq, _]) =>
          if dq.consumeMData.isConstOf ``AtomSep.Dfrac.full then
            found := some (i, l); break
        | (``AtomSep.bupd, #[_]) =>
          found := some (i, l); break
        | _ => pure ()
      let some (idx, leaf) := found | return false
      let mut rest : Array Expr := #[]
      for i in [:leaves.size] do
        if i != idx then rest := rest.push leaves[i]!
      let restE := encMkSep rest
      let (newAtom, stepConst, extraArgs) : Expr × Name × Array Expr ←
        match leaf.getAppFnArgs with
        | (``EncArgs, #[pl, ab0, ptPtr, remotePtr, localPtr, sessPtr, idPtr, ptLen]) =>
          let off176 ← mkAppM ``HAdd.hAdd #[ab0, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 176)]
          pure (mkApp2 (mkConst ``AtomSep.ptsToUninit) off176 (mkNatLit 76),
            ``bupd_forget_encArgs_l, #[pl, ab0, ptPtr, remotePtr, localPtr, sessPtr, idPtr, ptLen])
        | (``LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt, #[p, _, ik]) =>
          pure (mkApp2 (mkConst ``AtomSep.ptsToUninit) p (mkNatLit 32), ``bupd_forget_idKey_l, #[p, ik])
        | (``LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt, #[p, _, pk]) =>
          pure (mkApp2 (mkConst ``AtomSep.ptsToUninit) p (mkNatLit 32), ``bupd_forget_pubKey_l, #[p, pk])
        | (``AtomSep.bupd, #[inner]) =>
          pure (inner, ``bupd_elim_sep_l, #[])
        | _ => pure (leaf, ``bupd_elim_sep_l, #[])
      let permed := mkApp2 (mkConst ``AtomSep.sepConj) leaf restE
      let mvPerm ← mkFreshExprMVar (mkApp2 (mkConst ``AtomSep.Entails) lhs permed)
      let gsP ← Lean.Elab.Tactic.run mvPerm.mvarId! (evalTactic (← `(tactic| sep_perm)))
      if !gsP.isEmpty then throwError "enc_hstack: failed to pull {leaf}"
      let nextLhs := mkApp2 (mkConst ``AtomSep.sepConj) newAtom restE
      let mvNext ← mkFreshExprMVar (mkApp2 (mkConst ``AtomSep.Entails) nextLhs rhs)
      let stepPf ← mkAppM stepConst (extraArgs.push mvNext)
      let pf ← mkAppM ``AtomSep.Entails.trans #[← instantiateMVars mvPerm, stepPf]
      g.assign pf
      replaceMainGoal [mvNext.mvarId!]
      return true
    if !stepped then break
  let g ← getMainGoal
  g.withContext do
    let hExpr ← elabTerm hId none
    let hTy ← instantiateMVars (← inferType hExpr)
    let ty ← instantiateMVars (← g.getType)
    let (``AtomSep.Entails, #[lhs, _rhs]) := ty.consumeMData.getAppFnArgs
      | throwError "enc_hstack: goal is not an entailment"
    let (``AtomSep.Entails, #[hLhs, _hRhs]) := hTy.consumeMData.getAppFnArgs
      | throwError "enc_hstack: `{hId}` is not an entailment"
    let pLeaves := encFlatSep lhs
    let hLeaves := encFlatSep hLhs
    let mut pMemAll := pLeaves.filter isRawMemLeaf
    let mut pOther := pLeaves.filter (fun e => !isRawMemLeaf e)
    let mut hMemAll := hLeaves.filter isRawMemLeaf
    let hOther := hLeaves.filter (fun e => !isRawMemLeaf e)
    -- Cancel exact-matching raw memory leaves first so `v5_forget_uninit` only handles the delta.
    let mut usedH : Array Bool := Array.replicate hMemAll.size false
    let mut pMem : Array Expr := #[]
    for e in pMemAll do
      let mut matched := false
      for j in [:hMemAll.size] do
        if !usedH[j]! && hMemAll[j]! == e then
          usedH := usedH.set! j true
          pOther := pOther.push e
          matched := true
          break
      if !matched then pMem := pMem.push e
    let mut hMem : Array Expr := #[]
    for j in [:hMemAll.size] do
      if !usedH[j]! then hMem := hMem.push hMemAll[j]!
    let pMemE := encMkSep pMem
    let hMemE := encMkSep hMem
    let otherE := encMkSep pOther
    let hOtherE := encMkSep hOther
    if pMem.isEmpty && hMem.isEmpty then
      let mvPerm ← mkFreshExprMVar (mkApp2 (mkConst ``AtomSep.Entails) lhs hLhs)
      let gsP ← try Lean.Elab.Tactic.run mvPerm.mvarId! (evalTactic (← `(tactic| sep_perm)))
        catch e => throwError "enc_hstack[empty]: {e.toMessageData}"
      if !gsP.isEmpty then throwError "enc_hstack: frame mismatch ({lhs} vs {hLhs})"
      let pf ← mkAppM ``AtomSep.Entails.trans #[← instantiateMVars mvPerm, hExpr]
      g.assign pf
      replaceMainGoal []
      return
    let mvPermL ← mkFreshExprMVar (mkApp2 (mkConst ``AtomSep.Entails) lhs (mkApp2 (mkConst ``AtomSep.sepConj) pMemE otherE))
    let gsL ← try Lean.Elab.Tactic.run mvPermL.mvarId! (evalTactic (← `(tactic| sep_perm)))
      catch e => throwError "enc_hstack[permL]: {e.toMessageData}"
    if !gsL.isEmpty then throwError "enc_hstack: failed LHS partition"
    let mvForget ← mkFreshExprMVar (mkApp2 (mkConst ``AtomSep.Entails) pMemE (mkApp (mkConst ``AtomSep.bupd) hMemE))
    let gsF ← try Lean.Elab.Tactic.run mvForget.mvarId! (evalTactic (← `(tactic| enc_forget_uninit)))
      catch e => throwError "enc_hstack[forget]: {e.toMessageData}"
    if !gsF.isEmpty then throwError "enc_hstack: enc_forget_uninit failed on {pMemE} ⊢ |==> {hMemE}"
    let mvPermR ← mkFreshExprMVar (mkApp2 (mkConst ``AtomSep.Entails) (mkApp2 (mkConst ``AtomSep.sepConj) hMemE otherE) hLhs)
    let gsR ← try Lean.Elab.Tactic.run mvPermR.mvarId! (evalTactic (← `(tactic| sep_perm)))
      catch e => throwError "enc_hstack[permR]: {e.toMessageData}"
    if !gsR.isEmpty then throwError "enc_hstack: non-memory frame mismatch ({otherE} vs {hOtherE})"
    let hTail ← mkAppM ``AtomSep.Entails.trans #[← instantiateMVars mvPermR, hExpr]
    let hMid ← mkAppM ``hstack_reclaim_r #[← instantiateMVars mvForget, hTail]
    let pf ← mkAppM ``AtomSep.Entails.trans #[← instantiateMVars mvPermL, hMid]
    g.assign pf
    replaceMainGoal []

private theorem ptsTo_to_uninit {addr : BitVec 64} {bs : List (BitVec 8)} :
    ptsTo addr .full bs ⊢ |==> ptsToUninit addr bs.length :=
  AtomSep.ptsTo_uninit_of_full addr bs

private theorem bupd_frame_r_of {P Q : SepProp} (h : P ⊢ |==> Q) (R : SepProp) :
    P ∗ R ⊢ |==> (Q ∗ R) :=
  Entails.trans (sepConj_mono_left R h) (AtomSep.bupd_frame_r Q R)

private theorem bupd_ptsTo_uninit_left {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    {R Q : SepProp} (hl : bs.length = n) (h : ptsToUninit p n ∗ R ⊢ |==> Q) :
    ptsTo p .full bs ∗ R ⊢ |==> Q :=
  Entails.trans (sepConj_mono_left _ (by rw [← hl]; exact AtomSep.ptsTo_uninit_of_full p bs))
    (Entails.trans (AtomSep.bupd_frame_r _ _)
      (Entails.trans (bupd_mono h) (Entails.of_eq (AtomSep.bupd_trans _))))

private theorem bupd_ptsTo_uninit_mid {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    {A R Q : SepProp} (hl : bs.length = n) (h : A ∗ ptsToUninit p n ∗ R ⊢ |==> Q) :
    A ∗ ptsTo p .full bs ∗ R ⊢ |==> Q :=
  Entails.trans (by sep_perm) (bupd_ptsTo_uninit_left (p := p) (R := A ∗ R) hl (Entails.trans (by sep_perm) h))

section Epilogue
variable {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64} {Q : List Val → SepProp}
  {sretPtr w0 w1 w2 w3 : BitVec 64} {bs216 : List (BitVec 8)} {stackRest remP : SepProp}

/-- `b40 -> b41`: copy 4 header words + 216-byte payload from `ab 0 + 1184` into `sretPtr` (`248` B) and return. -/
private theorem enc_b40 (hab : (ab 0).toNat + 2944 ≤ 2 ^ 64) (hl216 : bs216.length = 216)
    (hstack : ptsToUninit (ab 0 + 1184#64) 216 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : ptsToU64 sretPtr .full w0 ∗ ptsToU64 (sretPtr + 8#64) .full w1 ∗ ptsToU64 (sretPtr + 16#64) .full w2 ∗ ptsToU64 (sretPtr + 24#64) .full w3 ∗ ptsTo (sretPtr + 32#64) .full bs216 ∗ remP ⊢ |==> Q []) :
    ptsTo (ab 0 + 1184#64) .full bs216 ∗ ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 40 [.int .w64 sretPtr, .int .w64 w2, .int .w64 w0, .int .w64 w3, .int .w64 w1, .int .w64 (ab 0 + 1184#64)] := by
  dsimp only [encBlk]; rw [ptsTo_216_to_words (ab 0 + 1184#64) hl216, ptsToUninit_248_to_chunks sretPtr, ptsToUninit_216_to_chunks (sretPtr + 32#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_enter; prog_steps_block 200
  refine Entails.trans ?_ (enc_b41 hab (stackP := ptsTo (ab 0 + 1184#64) .full bs216 ∗ stackRest) (bupd_ptsTo_uninit_left hl216 hstack) hQ)
  rw [ptsTo_216_to_words (sretPtr + 32#64) hl216, ptsTo_216_to_words (ab 0 + 1184#64) hl216]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

/-- `b39 -> b40 -> b41`: Err epilogue; copy 216 B from `ab 0 + 2512` to `ab 0 + 1184`, write `-1` tag. -/
private theorem enc_b39 (hab : (ab 0).toNat + 2944 ≤ 2 ^ 64) (hl216 : bs216.length = 216)
    (hstack : ptsToUninit (ab 0 + 1184#64) 216 ∗ ptsToUninit (ab 0 + 2512#64) 216 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToU64 (sretPtr + 8#64) .full w1 ∗ ptsToU64 (sretPtr + 16#64) .full w2 ∗ ptsToU64 (sretPtr + 24#64) .full w3 ∗ ptsTo (sretPtr + 32#64) .full bs216 ∗ remP ⊢ |==> Q []) :
    ptsTo (ab 0 + 2512#64) .full bs216 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗ ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 39 [.int .w64 sretPtr, .int .w64 w2, .int .w64 w3, .int .w64 w1, .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
  dsimp only [encBlk]; rw [ptsTo_216_to_words (ab 0 + 2512#64) hl216, ptsToUninit_216_to_chunks (ab 0 + 1184#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_enter; prog_steps_block 200
  refine Entails.trans ?_ (enc_b40 hab hl216 (stackRest := ptsTo (ab 0 + 2512#64) .full bs216 ∗ stackRest) (bupd_ptsTo_uninit_mid hl216 hstack) hQ)
  rw [ptsTo_216_to_words (ab 0 + 1184#64) hl216, ptsTo_216_to_words (ab 0 + 2512#64) hl216]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

/-- `b117 -> b40 -> b41`: Ok epilogue (`w0 ≠ -2`); copy 216 B from `ab 0 + 2512` to `ab 0 + 1184`. -/
private theorem enc_b117 (hab : (ab 0).toNat + 2944 ≤ 2 ^ 64) (hl216 : bs216.length = 216) (hw0 : RatchetEncrypt1.IsNonReadyPollWord w0)
    (hstack : ptsToUninit (ab 0 + 1184#64) 216 ∗ ptsToUninit (ab 0 + 2512#64) 216 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : ptsToU64 sretPtr .full w0 ∗ ptsToU64 (sretPtr + 8#64) .full w1 ∗ ptsToU64 (sretPtr + 16#64) .full w2 ∗ ptsToU64 (sretPtr + 24#64) .full w3 ∗ ptsTo (sretPtr + 32#64) .full bs216 ∗ remP ⊢ |==> Q []) :
    ptsTo (ab 0 + 2512#64) .full bs216 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗ ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 117 [.int .w64 sretPtr, .int .w64 w2, .int .w64 w0, .int .w64 w3, .int .w64 w1, .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
  have hNe : (w0 + 2#64 == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h; have h2 : w0 = (-2#64 : BitVec 64) := by bv_omega
    exact hw0.1 h2
  dsimp only [encBlk]; rw [ptsTo_216_to_words (ab 0 + 2512#64) hl216, ptsToUninit_216_to_chunks (ab 0 + 1184#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_enter; prog_steps_block 200; rw [hNe]; simp only [Bool.not_false, ↓reduceIte]
  refine Entails.trans ?_ (enc_b40 hab hl216 (stackRest := ptsTo (ab 0 + 2512#64) .full bs216 ∗ stackRest) (bupd_ptsTo_uninit_mid hl216 hstack) hQ)
  rw [ptsTo_216_to_words (ab 0 + 1184#64) hl216, ptsTo_216_to_words (ab 0 + 2512#64) hl216]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

end Epilogue

/-! ## 3. Direct & Indirect Call Membership Helpers -/

private theorem ofNat64_beq_zero_iff {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = decide (n = 0) := by
  cases n with
  | zero => decide
  | succ k =>
    simp only [Nat.succ_ne_zero, decide_false]; rw [beq_eq_false_iff_ne]; intro heq
    have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, BitVec.toNat_zero] at this; omega

section CallIndHelpers
variable {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
  {target : ProofLib.V4.VarId} {cc : CallConvId} {argVars : List ProofLib.V4.VarId}
  {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
  {tgt : BitVec 64} {nArgs : Nat} {xs : List (BitVec 64)} {Pre F : SepProp}

private theorem wpProgOps_callInd_gpr0 {preFn : List (BitVec 64) → SepProp} {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    (hTgt : (ProofLib.V4.envGet env target).as64 = tgt) (hInd : ext.callsInd tgt cc (mkV4GprSpec cc nArgs 0 preFn postFn))
    (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64)) (hLen : xs.length = nArgs)
    (hPre : Pre ⊢ preFn xs ∗ F)
    (hCont : postFn xs [] ∗ F ⊢ ProofLib.V4.wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) rest env k) :
    Pre ⊢ ProofLib.V4.wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) (.callInd target cc argVars :: rest) env k := by
  refine wpOps_callInd_mid (A := progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
    (spec := mkV4GprSpec cc nArgs 0 preFn postFn) (F := F) (by rw [hTgt]; exact hInd) ?_ ?_
  · rw [hArgs]; refine Entails.trans hPre (sepConj_mono_left _ ?_)
    dsimp only [mkV4GprSpec]; rw [ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 hLen]; exact Entails.rfl
  · intro rets; rw [hArgs]; dsimp only [mkV4GprSpec]; rw [ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 hLen]
    cases rets with | nil => exact hCont | cons _ _ => exact pure_sepConj_elim_left False.elim

private theorem wpProgOps_callInd_gpr1 {preFn : List (BitVec 64) → SepProp} {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    (hTgt : (ProofLib.V4.envGet env target).as64 = tgt) (hInd : ext.callsInd tgt cc (mkV4GprSpec cc nArgs 1 preFn postFn))
    (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64)) (hLen : xs.length = nArgs)
    (hPre : Pre ⊢ preFn xs ∗ F)
    (hCont : ∀ r0, postFn xs [r0] ∗ F ⊢ ProofLib.V4.wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    Pre ⊢ ProofLib.V4.wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) (.callInd target cc argVars :: rest) env k := by
  refine wpOps_callInd_mid (A := progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
    (spec := mkV4GprSpec cc nArgs 1 preFn postFn) (F := F) (by rw [hTgt]; exact hInd) ?_ ?_
  · rw [hArgs]; refine Entails.trans hPre (sepConj_mono_left _ ?_)
    dsimp only [mkV4GprSpec]; rw [ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 hLen]; exact Entails.rfl
  · intro rets; rw [hArgs]; dsimp only [mkV4GprSpec]; rw [ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 hLen]
    rcases rets with _ | ⟨v0, _ | _⟩
    · exact pure_sepConj_elim_left False.elim
    · cases v0 with | int w r0 => (cases w <;> try exact pure_sepConj_elim_left False.elim); exact hCont r0 | _ => exact pure_sepConj_elim_left False.elim
    · cases v0 with | int w _ => cases w <;> exact pure_sepConj_elim_left False.elim | _ => exact pure_sepConj_elim_left False.elim

private theorem wpProgOps_callInd_gpr2 {preFn : List (BitVec 64) → SepProp} {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    (hTgt : (ProofLib.V4.envGet env target).as64 = tgt) (hInd : ext.callsInd tgt cc (mkV4GprSpec cc nArgs 2 preFn postFn))
    (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64)) (hLen : xs.length = nArgs)
    (hPre : Pre ⊢ preFn xs ∗ F)
    (hCont : ∀ r0 r1, postFn xs [r0, r1] ∗ F ⊢ ProofLib.V4.wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (.int .w64 r1 :: .int .w64 r0 :: env) k) :
    Pre ⊢ ProofLib.V4.wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) (.callInd target cc argVars :: rest) env k := by
  refine wpOps_callInd_mid (A := progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
    (spec := mkV4GprSpec cc nArgs 2 preFn postFn) (F := F) (by rw [hTgt]; exact hInd) ?_ ?_
  · rw [hArgs]; refine Entails.trans hPre (sepConj_mono_left _ ?_)
    dsimp only [mkV4GprSpec]; rw [ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 hLen]; exact Entails.rfl
  · intro rets; rw [hArgs]; dsimp only [mkV4GprSpec]; rw [ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 hLen]
    rcases rets with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · exact pure_sepConj_elim_left False.elim
    · cases v0 with | int w _ => cases w <;> exact pure_sepConj_elim_left False.elim | _ => exact pure_sepConj_elim_left False.elim
    · cases v0 with
      | int w0 r0 => (cases w0 <;> try exact pure_sepConj_elim_left False.elim); cases v1 with
        | int w1 r1 => (cases w1 <;> try exact pure_sepConj_elim_left False.elim); exact hCont r0 r1
        | _ => exact pure_sepConj_elim_left False.elim
      | _ => exact pure_sepConj_elim_left False.elim
    · cases v0 with
      | int w0 _ => (cases w0 <;> try exact pure_sepConj_elim_left False.elim); cases v1 with
        | int w1 _ => cases w1 <;> exact pure_sepConj_elim_left False.elim | _ => exact pure_sepConj_elim_left False.elim
      | _ => exact pure_sepConj_elim_left False.elim

private theorem wpProgOps_callInd_sret {preFn postFn : BitVec 64 → List (BitVec 64) → SepProp} {sretPtr : BitVec 64}
    (hTgt : (ProofLib.V4.envGet env target).as64 = tgt) (hInd : ext.callsInd tgt cc (mkV4SretSpec cc nArgs preFn postFn))
    (hArgs : ProofLib.V4.envGetList env argVars = (xs ++ [sretPtr]).map (Val.int .w64)) (hLen : xs.length = nArgs)
    (hPre : Pre ⊢ preFn sretPtr xs ∗ F)
    (hCont : postFn sretPtr xs ∗ F ⊢ ProofLib.V4.wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) rest env k) :
    Pre ⊢ ProofLib.V4.wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) (.callInd target cc argVars :: rest) env k := by
  have hLen1 : (xs ++ [sretPtr]).length = nArgs + 1 := by simp [hLen]
  refine wpOps_callInd_mid (A := progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
    (spec := mkV4SretSpec cc nArgs preFn postFn) (F := F) (by rw [hTgt]; exact hInd) ?_ ?_
  · rw [hArgs]; refine Entails.trans hPre (sepConj_mono_left _ ?_)
    dsimp only [mkV4SretSpec, mkV4GprSpec]; rw [ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 hLen1]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.reverse_reverse]; exact Entails.rfl
  · intro rets; rw [hArgs]; dsimp only [mkV4SretSpec, mkV4GprSpec]; rw [ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 hLen1]
    cases rets with
    | nil =>
      dsimp only [matchGprList, List.reverse_nil, List.nil_append]
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.reverse_reverse]; exact hCont
    | cons _ _ => exact pure_sepConj_elim_left False.elim

end CallIndHelpers

/-! ### Membership witnesses in `ratchetEncEnv` -/

section EncCalls
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
  (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortPre : SepProp) (callerSp : BitVec 64)

private theorem encCall_dealloc (ptr : BitVec 64) (sz pa sa : Nat) :
    (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp).calls 1 4
      (mkV4GprSpec 4 3 0 (gprPre (RatchetDrop1.freeBlockNoRefundSpec m.Heap m.Block ptr sz pa sa m.freeStackNeed))
        (gprPost0 (RatchetDrop1.freeBlockNoRefundSpec m.Heap m.Block ptr sz pa sa m.freeStackNeed))) := by
  dsimp only [ratchetEncEnv, RatchetEncrypt5.withCallIndFam, Arm64EnvCtx.withCallFam]; (iterate 15 right); left; exact ⟨rfl, rfl, ⟨ptr, sz, pa, sa⟩, rfl⟩

private theorem encCall_drop_ss (ptr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat) :
    (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp).calls 10 8
      (mkV4GprSpec 8 1 0 (gprPre (dropGlueSessionStructureSpec m.Heap m.Block ptr sd pa sa m.freeStackNeed))
        (gprPost0 (dropGlueSessionStructureSpec m.Heap m.Block ptr sd pa sa m.freeStackNeed))) := by
  dsimp only [ratchetEncEnv, RatchetEncrypt5.withCallIndFam, Arm64EnvCtx.withCallFam]; (iterate 6 right); left; exact ⟨rfl, rfl, ⟨ptr, sd, pa, sa⟩, rfl⟩

private theorem encCall_drop_cm (ptr : BitVec 64) (cm : CiphertextMessageVal) (pa sa : Nat) :
    (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp).calls 16 8
      (mkV4GprSpec 8 1 0 (gprPre (dropGlueCiphertextSpec m.Heap m.Block ptr cm pa sa m.freeStackNeed))
        (gprPost0 (dropGlueCiphertextSpec m.Heap m.Block ptr cm pa sa m.freeStackNeed))) := by
  dsimp only [ratchetEncEnv, RatchetEncrypt5.withCallIndFam, Arm64EnvCtx.withCallFam]; right; left; exact ⟨rfl, rfl, ⟨ptr, cm, pa, sa⟩, rfl⟩

private theorem encCall_apply_to_sess (otrPtr ssPtr : BitVec 64) (otr : OutgoingTripleRatchet (List (BitVec 8))) (sd : ProtoSessionData) (pa sa : Nat) :
    (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp).calls 17 16
      (mkV4GprSpec 16 2 0 (gprPre (otrApplyToSessionStateSpec m.Heap m.Block otrPtr ssPtr otr sd pa sa m.mallocStackNeed m.freeStackNeed))
        (gprPost0 (otrApplyToSessionStateSpec m.Heap m.Block otrPtr ssPtr otr sd pa sa m.mallocStackNeed m.freeStackNeed))) := by
  dsimp only [ratchetEncEnv, RatchetEncrypt5.withCallIndFam, Arm64EnvCtx.withCallFam]; left; exact ⟨rfl, rfl, ⟨otrPtr, ssPtr, otr, sd, pa, sa⟩, rfl⟩

private theorem encCall_str_clone (src sret : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp).calls 3 6
      (mkV4SretSpec 6 1 (sretPre (RatchetEncrypt2.stringCloneVecSpec m.Heap m.Block src sret dq bs pa sa m.mallocStackNeed))
        (sretPost (RatchetEncrypt2.stringCloneVecSpec m.Heap m.Block src sret dq bs pa sa m.mallocStackNeed))) := by
  dsimp only [ratchetEncEnv, RatchetEncrypt5.withCallIndFam, Arm64EnvCtx.withCallFam]; (iterate 13 right); left; exact ⟨rfl, rfl, ⟨src, sret, dq, bs, pa, sa⟩, rfl⟩

private theorem encCall_memcpy (dq : Dfrac) (bs : List (BitVec 8)) :
    (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp).calls 2 5
      (mkV4GprSpec 5 3 1 (gprPre (memcpyUninitSpec dq bs)) (gprPost1 (memcpyUninitSpec dq bs))) := by
  dsimp only [ratchetEncEnv, RatchetEncrypt5.withCallIndFam, Arm64EnvCtx.withCallFam]; (iterate 14 right); left; exact ⟨rfl, rfl, ⟨dq, bs⟩, rfl⟩

private theorem encCall_otr_from_sess (sret selfPtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat) :
    (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp).calls 5 6
      (mkV4SretSpec 6 1 (sretPre (otrFromSessionStateSpec m.Heap m.Block pops.otrExtract pops.otrSessionAfter sret selfPtr sd pa sa pops.callPhys pops.callSlots pops.callStack))
        (sretPost (otrFromSessionStateSpec m.Heap m.Block pops.otrExtract pops.otrSessionAfter sret selfPtr sd pa sa pops.callPhys pops.callSlots pops.callStack))) := by
  dsimp only [ratchetEncEnv, RatchetEncrypt5.withCallIndFam, Arm64EnvCtx.withCallFam]; (iterate 12 right); left; exact ⟨rfl, rfl, ⟨sret, selfPtr, sd, pa, sa⟩, rfl⟩

private theorem encCall_remote_ik (sret selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp).calls 6 6
      (mkV4SretSpec 6 1 (sretPre (sessionStateRemoteIkSpec m.Block sret selfPtr dq sd pops.callStack))
        (sretPost (sessionStateRemoteIkSpec m.Block sret selfPtr dq sd pops.callStack))) := by
  dsimp only [ratchetEncEnv, RatchetEncrypt5.withCallIndFam, Arm64EnvCtx.withCallFam]; (iterate 11 right); left; exact ⟨rfl, rfl, ⟨sret, selfPtr, dq, sd⟩, rfl⟩

private theorem encCall_unack_items (sret selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp).calls 7 6
      (mkV4SretSpec 6 1 (sretPre (sessionStateUnackItemsSpec m.Block pops.unackEval sret selfPtr dq sd pops.callStack))
        (sretPost (sessionStateUnackItemsSpec m.Block pops.unackEval sret selfPtr dq sd pops.callStack))) := by
  dsimp only [ratchetEncEnv, RatchetEncrypt5.withCallIndFam, Arm64EnvCtx.withCallFam]; (iterate 10 right); left; exact ⟨rfl, rfl, ⟨sret, selfPtr, dq, sd⟩, rfl⟩

private theorem encCall_otr_encrypt (saOpt : Option (List (BitVec 8))) (ao : SepProp) (lap rap : BitVec 64)
    (haddr : LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.OtrValidAddrs m.Block lap rap saOpt ao)
    (sr sfp ptp np : BitVec 64) (dqp dqt : Dfrac) (otr : OutgoingTripleRatchet (List (BitVec 8))) (pt tape : List (BitVec 8)) (pa sa : Nat) :
    (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp).calls 8 7
      (mkV4GprSpec 7 6 0
        (gprPre (otrEncryptCoinsSpec pl F K sops.otrPqrValid sops.spqrSendTerminates m.Heap m.Block sr sfp ptp lap rap np dqp dqt otr pt ao saOpt tape pa sa (sops.otrPhys pt.length) (sops.otrSlots pt.length) sops.otrStack sops.otrEncryptEval sops.otrSendPre))
        (gprPost0 (otrEncryptCoinsSpec pl F K sops.otrPqrValid sops.spqrSendTerminates m.Heap m.Block sr sfp ptp lap rap np dqp dqt otr pt ao saOpt tape pa sa (sops.otrPhys pt.length) (sops.otrSlots pt.length) sops.otrStack sops.otrEncryptEval sops.otrSendPre))) := by
  dsimp only [ratchetEncEnv, RatchetEncrypt5.withCallIndFam, Arm64EnvCtx.withCallFam]; (iterate 9 right); left; exact ⟨rfl, rfl, ⟨saOpt, ao, lap, rap, ⟨haddr⟩, sr, sfp, ptp, np, dqp, dqt, otr, pt, tape, pa, sa⟩, rfl⟩

private theorem encCall_otr_encrypt_panic (saOpt : Option (List (BitVec 8))) (ao : SepProp) (lap rap : BitVec 64)
    (haddr : LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.OtrValidAddrs m.Block lap rap saOpt ao)
    (sr sfp ptp np : BitVec 64) (dqp dqt : Dfrac) (otr : OutgoingTripleRatchet (List (BitVec 8))) (pt tape : List (BitVec 8)) (pa sa : Nat) :
    (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp).calls 8 7
      (mkV4GprSpec 7 6 0 (gprPre (otrEncryptCoinsPanicSpec m F K sops abortPre sr sfp ptp lap rap np dqp dqt otr pt ao saOpt tape pa sa))
        (gprPost0 (otrEncryptCoinsPanicSpec m F K sops abortPre sr sfp ptp lap rap np dqp dqt otr pt ao saOpt tape pa sa))) := by
  dsimp only [ratchetEncEnv, RatchetEncrypt5.withCallIndFam, Arm64EnvCtx.withCallFam]; (iterate 8 right); left; exact ⟨rfl, rfl, ⟨saOpt, ao, lap, rap, ⟨haddr⟩, sr, sfp, ptp, np, dqp, dqt, otr, pt, tape, pa, sa⟩, rfl⟩

private theorem encCall_otr_encrypt_stuck (hallow : pops.allowSampleNttExcuse) (ao : SepProp)
    (sr sfp ptp lap rap np : BitVec 64) (dqp dqt : Dfrac) (otr : OutgoingTripleRatchet (List (BitVec 8))) (pt tape : List (BitVec 8)) (pa sa : Nat) :
    (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp).calls 8 7
      (mkV4GprSpec 7 6 0 (gprPre (otrEncryptCoinsStuckSpec m sops sr sfp ptp lap rap np dqp dqt otr pt ao tape pa sa))
        (gprPost0 (otrEncryptCoinsStuckSpec m sops sr sfp ptp lap rap np dqp dqt otr pt ao tape pa sa))) := by
  dsimp only [ratchetEncEnv, RatchetEncrypt5.withCallIndFam, Arm64EnvCtx.withCallFam]; (iterate 7 right); left; exact ⟨rfl, rfl, ⟨⟨hallow⟩, ao, sr, sfp, ptp, lap, rap, np, dqp, dqt, otr, pt, tape, pa, sa⟩, rfl⟩

private theorem encCall_dur_since (selfPtr sretPtr : BitVec 64) (dq : Dfrac) (tSelf tEarlier : TimespecVal) :
    (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp).calls 11 9
      (mkV4SretSpec 9 3 (sretPre (durationSinceOkSpec selfPtr sretPtr dq tSelf tEarlier)) (sretPost (durationSinceOkSpec selfPtr sretPtr dq tSelf tEarlier))) := by
  dsimp only [ratchetEncEnv, RatchetEncrypt5.withCallIndFam, Arm64EnvCtx.withCallFam]; (iterate 5 right); left; exact ⟨rfl, rfl, ⟨selfPtr, sretPtr, dq, tSelf, tEarlier⟩, rfl⟩

private theorem encCall_sys_add (t : TimespecVal) (durSecs : BitVec 64) (durNanos : BitVec 32) :
    (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp).calls 13 10
      (mkV4GprSpec 10 5 2 (gprPre (systemTimeAddSpec t durSecs durNanos)) (gprPost2 (systemTimeAddSpec t durSecs durNanos))) := by
  dsimp only [ratchetEncEnv, RatchetEncrypt5.withCallIndFam, Arm64EnvCtx.withCallFam]; (iterate 4 right); left; exact ⟨rfl, rfl, ⟨t, durSecs, durNanos⟩, rfl⟩

private theorem encCall_opt_map_kyber (sretPtr srcPtr : BitVec 64) (dqSrc dqSlice : Dfrac) (opt : Option (BitVec 32 × BitVec 64 × List (BitVec 8))) (pa sa : Nat) :
    (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp).calls 14 11
      (mkV4GprSpec 11 2 1 (gprPre (optMapKyberSpec m.Heap m.Block sretPtr srcPtr dqSrc dqSlice opt pa sa m.mallocStackNeed))
        (gprPost1 (optMapKyberSpec m.Heap m.Block sretPtr srcPtr dqSrc dqSlice opt pa sa m.mallocStackNeed))) := by
  dsimp only [ratchetEncEnv, RatchetEncrypt5.withCallIndFam, Arm64EnvCtx.withCallFam]; (iterate 3 right); left; exact ⟨rfl, rfl, ⟨sretPtr, srcPtr, dqSrc, dqSlice, opt, pa, sa⟩, rfl⟩

private theorem encCall_pksm_new (sret kp bk ik sm : BitVec 64) (dqBk dqIk : Dfrac) (ver : BitVec 8) (regId : BitVec 32) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (kyberOpt : Option KyberPayload) (bkV : PublicKey) (ikV : IdentityKey) (smV : SignalMessage) (addrs : Option (List (BitVec 8))) (pa sa : Nat) :
    (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp).calls 15 12
      (mkV4SretSpec 12 8
        (RatchetEncrypt5.sretPreAtSp (pksmNewSpec m.Heap m.Block pops.pksmBuild sret kp bk ik sm dqBk dqIk ver regId opkId spkId kyberOpt bkV ikV smV addrs pa sa pops.callPhys pops.callSlots pops.callStack) callerSp)
        (RatchetEncrypt5.sretPostAtSp (pksmNewSpec m.Heap m.Block pops.pksmBuild sret kp bk ik sm dqBk dqIk ver regId opkId spkId kyberOpt bkV ikV smV addrs pa sa pops.callPhys pops.callSlots pops.callStack) callerSp)) := by
  dsimp only [ratchetEncEnv, RatchetEncrypt5.withCallIndFam, Arm64EnvCtx.withCallFam]; (iterate 2 right); left; exact ⟨rfl, rfl, ⟨sret, kp, bk, ik, sm, dqBk, dqIk, ver, regId, opkId, spkId, kyberOpt, bkV, ikV, smV, addrs, pa, sa⟩, rfl⟩

private theorem encIndCall_noop0 :
    (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp).callsInd (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) 14 (mkV4GprSpec 14 1 0 (gprPre noopRetSpec) (gprPost0 noopRetSpec)) := by
  dsimp only [ratchetEncEnv, RatchetEncrypt5.withCallIndFam]; left; exact ⟨rfl, rfl, (), rfl⟩

private theorem encIndCall_noop1 :
    (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp).callsInd (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) 3 (mkV4GprSpec 3 1 1 (gprPre noopRetSpec) (gprPost1 noopRetSpec)) := by
  dsimp only [ratchetEncEnv, RatchetEncrypt5.withCallIndFam]; right; left; exact ⟨rfl, rfl, (), rfl⟩

private theorem encIndCall_store_sess_poll (sr fp sp ap rp : BitVec 64) (d1 d2 : Dfrac) (ch : DirChanges) (nm : List (BitVec 8)) (dv : BitVec 8)
    (pr : List (List (BitVec 8))) (cu : Option ProtoSessionData) (pa sa : Nat) :
    (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp).callsInd (pl.atomAddr storeSessionPollAtom.id) 2
      (mkV4SretSpec 2 2 (sretPre (storeSessionPollSpec m sops.sessEnc sops.sessSerBounded sr fp sp ap rp d1 d2 ch nm dv pr cu pa sa sops.sessPollPhys sops.sessPollSlots sops.pollStack))
        (sretPost (storeSessionPollSpec m sops.sessEnc sops.sessSerBounded sr fp sp ap rp d1 d2 ch nm dv pr cu pa sa sops.sessPollPhys sops.sessPollSlots sops.pollStack))) := by
  dsimp only [ratchetEncEnv, RatchetEncrypt5.withCallIndFam]; (iterate 2 right); left; exact ⟨rfl, rfl, ⟨sr, fp, sp, ap, rp, d1, d2, ch, nm, dv, pr, cu, pa, sa⟩, rfl⟩

private theorem encIndCall_store_sess (s a r : BitVec 64) (pa sa : Nat) :
    (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp).callsInd (pl.symAddr storeSessionSym) 15 (mkV4GprSpec 15 3 2 (gprPre (storeSessionSpec m s a r pa sa)) (gprPost2 (storeSessionSpec m s a r pa sa))) := by
  dsimp only [ratchetEncEnv, RatchetEncrypt5.withCallIndFam]; (iterate 3 right); left; exact ⟨rfl, rfl, ⟨s, a, r, pa, sa⟩, rfl⟩

private theorem encIndCall_save_id_poll (sr fp sp ap kp : BitVec 64) (d1 d2 d3 : Dfrac) (tr : FsTree) (ch : DirChanges) (nm : List (BitVec 8)) (dv : BitVec 8) (ik : IdentityKey) (pa sa : Nat) :
    (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp).callsInd (pl.atomAddr saveIdentityPollAtom.id) 2
      (mkV4SretSpec 2 2 (sretPre (saveIdentityPollSpec m sr fp sp ap kp d1 d2 d3 tr ch nm dv ik pa sa sops.pollPhys sops.pollSlots sops.pollStack))
        (sretPost (saveIdentityPollSpec m sr fp sp ap kp d1 d2 d3 tr ch nm dv ik pa sa sops.pollPhys sops.pollSlots sops.pollStack))) := by
  dsimp only [ratchetEncEnv, RatchetEncrypt5.withCallIndFam]; (iterate 4 right); left; exact ⟨rfl, rfl, ⟨sr, fp, sp, ap, kp, d1, d2, d3, tr, ch, nm, dv, ik, pa, sa⟩, rfl⟩

private theorem encIndCall_save_id (s a k : BitVec 64) (pa sa : Nat) :
    (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp).callsInd (pl.symAddr saveIdentitySym) 15 (mkV4GprSpec 15 3 2 (gprPre (saveIdentitySpec m s a k pa sa)) (gprPost2 (saveIdentitySpec m s a k pa sa))) := by
  dsimp only [ratchetEncEnv, RatchetEncrypt5.withCallIndFam]; (iterate 5 right); left; exact ⟨rfl, rfl, ⟨s, a, k, pa, sa⟩, rfl⟩

private theorem encIndCall_is_trusted_poll (sr fp sp ap kp : BitVec 64) (dr : BitVec 8) (d1 d2 d3 d4 : Dfrac) (tr : FsTree) (ch : DirChanges) (nm : List (BitVec 8)) (dv : BitVec 8) (ik : IdentityKey) (pa sa : Nat) :
    (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp).callsInd (pl.atomAddr isTrustedIdentityPollAtom.id) 2
      (mkV4SretSpec 2 2 (sretPre (isTrustedIdentityPollSpec m sr fp sp ap kp dr d1 d2 d3 d4 tr ch nm dv ik pa sa sops.pollPhys sops.pollSlots sops.pollStack))
        (sretPost (isTrustedIdentityPollSpec m sr fp sp ap kp dr d1 d2 d3 d4 tr ch nm dv ik pa sa sops.pollPhys sops.pollSlots sops.pollStack))) := by
  dsimp only [ratchetEncEnv, RatchetEncrypt5.withCallIndFam]; (iterate 6 right); left; exact ⟨rfl, rfl, ⟨sr, fp, sp, ap, kp, dr, d1, d2, d3, d4, tr, ch, nm, dv, ik, pa, sa⟩, rfl⟩

private theorem encIndCall_is_trusted (s a k : BitVec 64) (d : BitVec 8) (pa sa : Nat) :
    (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp).callsInd (pl.symAddr isTrustedIdentitySym) 13 (mkV4GprSpec 13 4 2 (gprPre (isTrustedIdentitySpec m s a k d pa sa)) (gprPost2 (isTrustedIdentitySpec m s a k d pa sa))) := by
  dsimp only [ratchetEncEnv, RatchetEncrypt5.withCallIndFam]; (iterate 7 right); left; exact ⟨rfl, rfl, ⟨s, a, k, d, pa, sa⟩, rfl⟩

private theorem encIndCall_load_sess_poll (sr fp sp ap : BitVec 64) (d1 d2 d3 : Dfrac) (tr : FsTree) (ch : DirChanges) (nm : List (BitVec 8)) (dv : BitVec 8) (pa sa : Nat) :
    (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp).callsInd (pl.atomAddr loadSessionPollAtom.id) 2
      (mkV4SretSpec 2 2 (sretPre (loadSessionPollSpec m sops.sessDec sops.sessDeserBounded sr fp sp ap d1 d2 d3 tr ch nm dv pa sa sops.sessPollPhys sops.sessPollSlots sops.pollStack))
        (sretPost (loadSessionPollSpec m sops.sessDec sops.sessDeserBounded sr fp sp ap d1 d2 d3 tr ch nm dv pa sa sops.sessPollPhys sops.sessPollSlots sops.pollStack))) := by
  dsimp only [ratchetEncEnv, RatchetEncrypt5.withCallIndFam]; (iterate 8 right); left; exact ⟨rfl, rfl, ⟨sr, fp, sp, ap, d1, d2, d3, tr, ch, nm, dv, pa, sa⟩, rfl⟩

private theorem encIndCall_load_sess (s a : BitVec 64) (pa sa : Nat) :
    (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp).callsInd (pl.symAddr loadSessionSym) 1 (mkV4GprSpec 1 2 2 (gprPre (loadSessionSpec m s a pa sa)) (gprPost2 (loadSessionSpec m s a pa sa))) := by
  dsimp only [ratchetEncEnv, RatchetEncrypt5.withCallIndFam]; (iterate 9 right); left; exact ⟨rfl, rfl, ⟨s, a, pa, sa⟩, rfl⟩

end EncCalls

private theorem unpack_empty_prev_vec {block : BitVec 64 → Nat → SepProp} (p : BitVec 64) :
    RustVecVecU8Own block p .full [] ⊢
      ∃ₛ (prevCap : Nat) (prevBuf : BitVec 64),
        ⌜prevCap < 2 ^ 63 ∧ 24 * prevCap < 2 ^ 63 ∧ prevBuf ≠ 0#64 ∧ prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 prevCap) ∗ ptsToU64 (p + 8#64) .full prevBuf ∗ ptsToU64 (p + 16#64) .full 0#64 ∗
        (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ block prevBuf (24 * prevCap)) := by
  dsimp only [RustVecVecU8Own, RustVecU8SliceOwn]; simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]
  v5_unpack; rename_i c b h; rcases h with ⟨_, _, h63, h24, hNe, _, hBnd⟩
  simp only [↓reduceIte, AtomSep.emp_sepConj]
  refine Entails.trans ?_ (sepExists_intro _ c); refine Entails.trans ?_ (sepExists_intro _ b)
  exact pure_sepConj_intro_left ⟨h63, h24, hNe, hBnd⟩ (by sep_perm)

/-! ## 4. Wave A: Error Cleanup & Ok Cleanup (`b37..b38`, `b32`, `b30..b31`, `b23..b26`, `b93`, `b84`, `b89`, `b85..b87`, `b115..b116`, `b109`, `b107..b108`) -/

private theorem bupd_uninit_of_relocAt {P : BitVec 64 → SepProp} {n : Nat}
    (h : LibsignalBinary.Proofs.Cli.RatchetClone0.RelocAt P .full n) (p : BitVec 64) (hbnd : p.toNat + n ≤ 2 ^ 64) :
    P p ⊢ |==> ptsToUninit p n := by
  refine Entails.trans (h p p hbnd) (sepExists_elim fun bs => pure_sepConj_elim_left fun hl => ?_)
  exact Entails.trans (sepConj_elim_left _ _) (bupd_forget_bytes p bs hl)

private theorem otr_open_pqr_drop {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (otr : OutgoingTripleRatchet (List (BitVec 8))) :
    OutgoingTripleRatchetOwn block p .full otr ⊢
      ∃ₛ (cap : Nat) (buf : BitVec 64),
        ⌜cap < 2 ^ 63 ∧ buf ≠ 0#64 ∧ buf.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full buf ∗
        (if cap = 0 then emp else (|==> ptsToUninit buf cap) ∗ block buf cap) ∗
        (|==> ptsToUninit (p + 16#64) 184) := by
  dsimp only [OutgoingTripleRatchetOwn]
  refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨hp200, hpad⟩ => ?_
  dsimp only [RustVecU8Own]; v5_unpack; rename_i cap buf hp2
  rcases hp2 with ⟨_, hlen_le, hcap63, hbufNe, hbufBnd⟩; simp only [↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ buf)
  refine pure_sepConj_intro_left ⟨hcap63, hbufNe, hbufBnd⟩ ?_
  have hHeap :
      (if cap = 0 then emp else ptsTo buf .full otr.pqrState ∗
         ptsToUninit (buf + BitVec.ofNat 64 otr.pqrState.length) (cap - otr.pqrState.length) ∗ block buf cap) ⊢
      (if cap = 0 then emp else (|==> ptsToUninit buf cap) ∗ block buf cap) := by
    by_cases h0 : cap = 0
    · simp only [h0, ↓reduceIte]; exact Entails.rfl
    · simp only [h0, ↓reduceIte]
      have hU : ptsTo buf .full otr.pqrState ∗ ptsToUninit (buf + BitVec.ofNat 64 otr.pqrState.length) (cap - otr.pqrState.length) ⊢
          |==> ptsToUninit buf cap := by
        refine Entails.trans (sepConj_mono_left _ (AtomSep.ptsTo_uninit_of_full buf otr.pqrState)) ?_
        refine Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_)
        have hEq : ptsToUninit buf (otr.pqrState.length + (cap - otr.pqrState.length)) =
            (ptsToUninit buf otr.pqrState.length ∗ ptsToUninit (buf + BitVec.ofNat 64 otr.pqrState.length) (cap - otr.pqrState.length)) :=
          ptsToUninit_add (by omega)
        rw [Nat.add_sub_of_le hlen_le] at hEq; rw [hEq]; exact Entails.rfl
      exact Entails.trans (by sep_perm) (sepConj_mono_left _ hU)
  have hTail :
      (ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 otr.pqrState.length) ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.KeyPairAt (p + 0x18#64) .full otr.senderRatchetKey ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (p + 0x58#64) .full otr.localIdentityKey ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (p + 0x78#64) .full otr.remoteIdentityKey ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.ChainKeyAt (p + 0x98#64) .full otr.senderChainKey ∗
       ptsToU32 (p + 0xbc#64) .full otr.previousCounter ∗
       ptsToU8 (p + 0xc0#64) .full otr.sessionVersion ∗ ptsTo (p + 0xc1#64) .full pad) ⊢ |==> ptsToUninit (p + 16#64) 184 := by
    have h184 : ptsToUninit (p + 16#64) 184 =
        (ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 0x18#64) 64 ∗ ptsToUninit (p + 0x58#64) 32 ∗ ptsToUninit (p + 0x78#64) 32 ∗
         ptsToUninit (p + 0x98#64) 36 ∗ ptsToUninit (p + 0xbc#64) 4 ∗ ptsToUninit (p + 0xc0#64) 1 ∗ ptsToUninit (p + 0xc1#64) 7) := by
      simpa only [uninitSegs, segsSum, Nat.add_zero, BitVec.add_assoc, BitVec.reduceAdd] using
        ptsToUninit_eq_segs [8, 64, 32, 32, 36, 4, 1, 7] (p + 16#64) (by decide)
    rw [h184]
    have hJ : ∀ A B C D : SepProp, (A ⊢ |==> C) → (B ⊢ |==> D) → (A ∗ B ⊢ |==> (C ∗ D)) :=
      fun _ _ _ _ hA hB => Entails.trans (sepConj_mono hA hB) (AtomSep.bupd_sepConj _ _)
    exact hJ _ _ _ _ (bupd_forget_u64 _ _) (hJ _ _ _ _ (bupd_uninit_of_relocAt (RatchetEncrypt1.reloc_keyPair .full _) _ (by clear * - hp200; bv_omega))
      (hJ _ _ _ _ (bupd_uninit_of_relocAt (RatchetEncrypt1.reloc_idKey .full _) _ (by clear * - hp200; bv_omega))
        (hJ _ _ _ _ (bupd_uninit_of_relocAt (RatchetEncrypt1.reloc_idKey .full _) _ (by clear * - hp200; bv_omega))
          (hJ _ _ _ _ (bupd_uninit_of_relocAt (RatchetEncrypt1.reloc_chainKey .full _) _ (by clear * - hp200; bv_omega))
            (hJ _ _ _ _ (bupd_forget_u32 _ _) (hJ _ _ _ _ (bupd_forget_u8 _ _) (bupd_forget_bytes _ pad hpad)))))))
  exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono hHeap hTail)))

private abbrev OptOtrSlot (block : BitVec 64 → Nat → SepProp) (ab : AllocaId → BitVec 64)
    (optOtr : Option (OutgoingTripleRatchet (List (BitVec 8)))) : SepProp :=
  match optOtr with
  | none => ptsToU8 (ab 0 + 1129#64) .full 0#8 ∗ ptsToUninit (ab 0 + 648#64) 200
  | some otr => ptsToU8 (ab 0 + 1129#64) .full 1#8 ∗ OutgoingTripleRatchetOwn block (ab 0 + 648#64) .full otr

section WaveA
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
  (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortPre : SepProp)
  {ab : AllocaId → BitVec 64} {Q : List Val → SepProp}
  {sretPtr prevBuf : BitVec 64} {prevCap pa sa : Nat} {stackRest remP : SepProp}
  (hab : (ab 0).toNat + 2944 ≤ 2 ^ 64)
include hab

private theorem enc_b37 {w1 w2 w3 : BitVec 64} {bs216 : List (BitVec 8)}
    (hl216 : bs216.length = 216)
    (hpv63 : prevCap < 2 ^ 63) (hpv24 : 24 * prevCap < 2 ^ 63) (hpvNe : prevBuf ≠ 0#64) (hpvBnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64)
    (hstack : ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗ ptsToUninit (ab 0 + 2512#64) 216 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToU64 (sretPtr + 8#64) .full w1 ∗
      ptsToU64 (sretPtr + 16#64) .full w2 ∗ ptsToU64 (sretPtr + 24#64) .full w3 ∗
      ptsTo (sretPtr + 32#64) .full bs216 ∗ m.Heap pa sa ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    ptsToU64 (ab 0 + 272#64) .full (BitVec.ofNat 64 prevCap) ∗
    (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗
    m.Heap pa sa ∗ ptsTo (ab 0 + 2512#64) .full bs216 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗
    ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 37 [.int .w64 sretPtr, .int .w64 prevBuf, .int .w64 w2, .int .w64 w3, .int .w64 w1, .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
  intro ext; dsimp only [encBlk]; prog_enter; prog_steps_block; rw [ofNat64_beq_zero_iff (by omega)]
  by_cases h0 : prevCap = 0
  · subst h0; simp only [↓reduceIte, decide_true, AtomSep.emp_sepConj]
    refine' Entails.trans ?_ (enc_b39 hab hl216 ?_ (sretPtr := sretPtr) (w1 := w1) (w2 := w2) (w3 := w3) (remP := m.Heap pa sa ∗ remP) (Entails.trans (by sep_perm) hQ))
    · sep_frame; exact Entails.rfl
    · enc_hstack hstack
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]; prog_enter; prog_steps_block
    apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl
      (encCall_dealloc m F K pops sops abortPre (ab 0) prevBuf (24 * prevCap) pa sa)
      (xs := [prevBuf, (BitVec.ofNat 64 prevCap + BitVec.ofNat 64 prevCap <<< 1) <<< 3, 8#64]) rfl rfl
    · dsimp only [gprPre, regsOfGpr, RatchetDrop1.freeBlockNoRefundSpec]; apply entails_pure_frame ⟨rfl, hpvNe⟩; sep_frame; exact Entails.rfl
    · dsimp only [gprPost0, regsOfGpr, RatchetDrop1.freeBlockNoRefundSpec]; prog_term
      refine' Entails.trans ?_ (enc_b39 hab hl216 ?_ (sretPtr := sretPtr) (w1 := w1) (w2 := w2) (w3 := w3) (remP := m.Heap pa sa ∗ remP) (Entails.trans (by sep_perm) hQ))
      · sep_frame; exact Entails.rfl
      · enc_hstack hstack

private theorem enc_b32 {w1 w2 w3 : BitVec 64} {bs216 : List (BitVec 8)}
    (hl216 : bs216.length = 216)
    (hpv63 : prevCap < 2 ^ 63) (hpv24 : 24 * prevCap < 2 ^ 63) (hpvNe : prevBuf ≠ 0#64) (hpvBnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64)
    (hstack : ptsToUninit (ab 0 + 272#64) 24 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗ ptsToUninit (ab 0 + 2512#64) 216 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToU64 (sretPtr + 8#64) .full w1 ∗
      ptsToU64 (sretPtr + 16#64) .full w2 ∗ ptsToU64 (sretPtr + 24#64) .full w3 ∗
      ptsTo (sretPtr + 32#64) .full bs216 ∗ m.Heap pa sa ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    ptsToU64 (ab 0 + 272#64) .full (BitVec.ofNat 64 prevCap) ∗ ptsToU64 (ab 0 + 280#64) .full prevBuf ∗ ptsToU64 (ab 0 + 288#64) .full 0#64 ∗
    (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗
    m.Heap pa sa ∗ ptsTo (ab 0 + 2512#64) .full bs216 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗
    ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 32 [.int .w64 sretPtr, .int .w64 w2, .int .w64 w3, .int .w64 w1, .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
  intro ext; dsimp only [encBlk]; prog_enter; prog_steps_block
  refine' Entails.trans ?_ (enc_b37 m F K pops sops abortPre hab hl216 hpv63 hpv24 hpvNe hpvBnd ?_ hQ)
  · sep_frame; exact Entails.rfl
  · enc_hstack hstack

private theorem enc_b31 {w1 w2 w3 : BitVec 64} {sd : ProtoSessionData} {bs216 : List (BitVec 8)}
    (hl216 : bs216.length = 216)
    (hpv63 : prevCap < 2 ^ 63) (hpv24 : 24 * prevCap < 2 ^ 63) (hpvNe : prevBuf ≠ 0#64) (hpvBnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64)
    (hstack : ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 272#64) 24 ∗ ptsToUninit (ab 0 + 296#64) 344 ∗
      ptsToUninit (ab 0 + 1184#64) 216 ∗ ptsToUninit (ab 0 + 2512#64) 216 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToU64 (sretPtr + 8#64) .full w1 ∗
      ptsToU64 (sretPtr + 16#64) .full w2 ∗ ptsToU64 (sretPtr + 24#64) .full w3 ∗
      ptsTo (sretPtr + 32#64) .full bs216 ∗ m.Heap pa sa ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    ptsToU64 (ab 0 + 80#64) .full (ab 0 + 296#64) ∗ SessionStructureOwn m.Block (ab 0 + 296#64) .full sd ∗
    ptsToU64 (ab 0 + 272#64) .full (BitVec.ofNat 64 prevCap) ∗ ptsToU64 (ab 0 + 280#64) .full prevBuf ∗ ptsToU64 (ab 0 + 288#64) .full 0#64 ∗
    (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗
    m.Heap pa sa ∗ ptsTo (ab 0 + 2512#64) .full bs216 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗
    ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 31 [.int .w64 sretPtr, .int .w64 w2, .int .w64 w3, .int .w64 w1, .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
  intro ext; dsimp only [encBlk]; prog_enter; prog_steps_block
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl (encCall_drop_ss m F K pops sops abortPre (ab 0) (ab 0 + 296#64) sd pa sa) (xs := [ab 0 + 296#64]) rfl rfl
  · dsimp only [gprPre, regsOfGpr, dropGlueSessionStructureSpec]; apply entails_pure_frame rfl; sep_frame; exact Entails.rfl
  · dsimp only [gprPost0, regsOfGpr, dropGlueSessionStructureSpec]; prog_term
    refine' Entails.trans ?_ (enc_b32 m F K pops sops abortPre hab hl216 hpv63 hpv24 hpvNe hpvBnd ?_ hQ)
    · sep_frame; exact Entails.rfl
    · enc_hstack hstack

private theorem enc_b30 {w1 w2 w3 : BitVec 64} {flag : BitVec 8} {optSd : Option ProtoSessionData} {bs216 : List (BitVec 8)}
    (hl216 : bs216.length = 216)
    (hpv63 : prevCap < 2 ^ 63) (hpv24 : 24 * prevCap < 2 ^ 63) (hpvNe : prevBuf ≠ 0#64) (hpvBnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64)
    (hstack : ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 272#64) 24 ∗ ptsToUninit (ab 0 + 296#64) 344 ∗
      ptsToUninit (ab 0 + 1129#64) 1 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗ ptsToUninit (ab 0 + 2512#64) 216 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToU64 (sretPtr + 8#64) .full w1 ∗
      ptsToU64 (sretPtr + 16#64) .full w2 ∗ ptsToU64 (sretPtr + 24#64) .full w3 ∗
      ptsTo (sretPtr + 32#64) .full bs216 ∗ m.Heap pa sa ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    ptsToU64 (ab 0 + 80#64) .full (ab 0 + 296#64) ∗ ptsToU8 (ab 0 + 1129#64) .full flag ∗
    OptSessionStructureOwn m.Block (ab 0 + 296#64) .full optSd ∗
    ptsToU64 (ab 0 + 272#64) .full (BitVec.ofNat 64 prevCap) ∗ ptsToU64 (ab 0 + 280#64) .full prevBuf ∗ ptsToU64 (ab 0 + 288#64) .full 0#64 ∗
    (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗
    m.Heap pa sa ∗ ptsTo (ab 0 + 2512#64) .full bs216 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗
    ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 30 [.int .w64 sretPtr, .int .w64 w2, .int .w64 w3, .int .w64 w1, .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
  intro ext; dsimp only [encBlk]
  cases optSd with
  | none =>
    dsimp only [OptSessionStructureOwn]; v5_unpack; rename_i tail htp; have htl := htp.2
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_enter; prog_steps_block
    refine' Entails.trans ?_ (enc_b32 m F K pops sops abortPre hab hl216 hpv63 hpv24 hpvNe hpvBnd ?_ hQ)
    · sep_frame; exact Entails.rfl
    · enc_hstack hstack
  | some sd =>
    dsimp only [OptSessionStructureOwn]; sep_rw [sessionStructure_peek_cap (ab 0 + 296#64) sd]
    v5_unpack; rename_i cap ssRest hcap
    have hNe : ((BitVec.ofNat 64 cap + 1#64 == 0#64)) = false := by rw [beq_eq_false_iff_ne]; exact ss_cap_ne_neg1 hcap
    prog_enter; prog_steps_block; rw [hNe]; simp only [Bool.false_eq_true, ↓reduceIte]
    sep_rw [AtomSep.sepImp_mp_symm (ptsToU64 (ab 0 + 296#64) .full (BitVec.ofNat 64 cap) ∗ ssRest) (SessionStructureOwn m.Block (ab 0 + 296#64) .full sd)]
    refine' Entails.trans ?_ (enc_b31 m F K pops sops abortPre (sd := sd) hab hl216 hpv63 hpv24 hpvNe hpvBnd ?_ hQ)
    · sep_frame; exact Entails.rfl
    · enc_hstack hstack

private theorem enc_b23 {w1 w2 w3 : BitVec 64}
    {optOtr : Option (OutgoingTripleRatchet (List (BitVec 8)))} {optSd : Option ProtoSessionData} {bs216 : List (BitVec 8)}
    (hl216 : bs216.length = 216)
    (hpv63 : prevCap < 2 ^ 63) (hpv24 : 24 * prevCap < 2 ^ 63) (hpvNe : prevBuf ≠ 0#64) (hpvBnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64)
    (hstack : ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 272#64) 24 ∗ ptsToUninit (ab 0 + 296#64) 344 ∗
      ptsToUninit (ab 0 + 648#64) 200 ∗ ptsToUninit (ab 0 + 1129#64) 1 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗
      ptsToUninit (ab 0 + 2512#64) 216 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToU64 (sretPtr + 8#64) .full w1 ∗
      ptsToU64 (sretPtr + 16#64) .full w2 ∗ ptsToU64 (sretPtr + 24#64) .full w3 ∗
      ptsTo (sretPtr + 32#64) .full bs216 ∗ m.Heap pa sa ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    ptsToU64 (ab 0 + 80#64) .full (ab 0 + 296#64) ∗ OptOtrSlot m.Block ab optOtr ∗
    OptSessionStructureOwn m.Block (ab 0 + 296#64) .full optSd ∗
    ptsToU64 (ab 0 + 272#64) .full (BitVec.ofNat 64 prevCap) ∗ ptsToU64 (ab 0 + 280#64) .full prevBuf ∗ ptsToU64 (ab 0 + 288#64) .full 0#64 ∗
    (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗
    m.Heap pa sa ∗ ptsTo (ab 0 + 2512#64) .full bs216 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗
    ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 23 [.int .w64 sretPtr, .int .w64 w2, .int .w64 w3, .int .w64 w1, .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
  intro ext; dsimp only [encBlk]
  cases optOtr with
  | none =>
    dsimp only [OptOtrSlot]; prog_enter; prog_steps_block
    refine' Entails.trans ?_ (enc_b30 m F K pops sops abortPre (flag := 0#8) (optSd := optSd) hab hl216 hpv63 hpv24 hpvNe hpvBnd ?_ hQ)
    · sep_frame; exact Entails.rfl
    · enc_hstack hstack
  | some otr =>
    dsimp only [OptOtrSlot]; sep_rw [otr_open_pqr_drop (ab 0 + 648#64) otr]
    v5_unpack; rename_i pqrCap pqrBuf hpPqr; rcases hpPqr with ⟨hpCap63, hpBufNe, _⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_enter; prog_steps_block; prog_enter; prog_steps_block
    rw [ofNat64_beq_zero_iff (by omega)]
    by_cases hp0 : pqrCap = 0
    · subst hp0; simp only [decide_true, ↓reduceIte, AtomSep.emp_sepConj]
      refine' Entails.trans ?_ (enc_b30 m F K pops sops abortPre (flag := 1#8) (optSd := optSd) hab hl216 hpv63 hpv24 hpvNe hpvBnd ?_ hQ)
      · sep_frame; exact Entails.rfl
      · refine Entails.trans (by sep_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 664#64) 184) ∗ _) (bupd_elim_sep_l ?_); enc_hstack hstack
    · simp only [hp0, decide_false, Bool.false_eq_true, ↓reduceIte]; prog_enter; prog_steps_block
      apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd rfl
        (encCall_dealloc m F K pops sops abortPre (ab 0) pqrBuf pqrCap pa sa) (xs := [pqrBuf, BitVec.ofNat 64 pqrCap, 1#64]) rfl rfl
      · dsimp only [gprPre, regsOfGpr, RatchetDrop1.freeBlockNoRefundSpec]
        refine Entails.trans (by sep_perm : _ ⊢ (|==> ptsToUninit pqrBuf pqrCap) ∗ _) (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
        apply entails_pure_frame ⟨rfl, hpBufNe⟩; sep_frame; exact Entails.rfl
      · dsimp only [gprPost0, regsOfGpr, RatchetDrop1.freeBlockNoRefundSpec]
        cases optSd with
        | none =>
          dsimp only [OptSessionStructureOwn]; v5_unpack; rename_i tail htp; have htl := htp.2
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps_block
          rw [show (!(vecNoneNicheWord + 1#64 == 0#64)) = false by decide, ite_eq_right (fun h => False.elim (Bool.false_ne_true h))]
          prog_enter; prog_term
          refine' Entails.trans ?_ (enc_b32 m F K pops sops abortPre hab hl216 hpv63 hpv24 hpvNe hpvBnd ?_ hQ)
          · sep_frame; exact Entails.rfl
          · enc_hstack hstack
        | some sd =>
          dsimp only [OptSessionStructureOwn]; sep_rw [sessionStructure_peek_cap (ab 0 + 296#64) sd]
          v5_unpack; rename_i cap ssRest hcap
          have hNe : ((BitVec.ofNat 64 cap + 1#64 == 0#64)) = false := by rw [beq_eq_false_iff_ne]; exact ss_cap_ne_neg1 hcap
          prog_steps_block; rw [hNe]; simp only [Bool.not_false, ↓reduceIte]
          sep_rw [AtomSep.sepImp_mp_symm (ptsToU64 (ab 0 + 296#64) .full (BitVec.ofNat 64 cap) ∗ ssRest) (SessionStructureOwn m.Block (ab 0 + 296#64) .full sd)]
          refine' Entails.trans ?_ (enc_b31 m F K pops sops abortPre (sd := sd) hab hl216 hpv63 hpv24 hpvNe hpvBnd ?_ hQ)
          · sep_frame; exact Entails.rfl
          · enc_hstack hstack

private theorem enc_b93 {w1 w2 w3 : BitVec 64} {cm : CiphertextMessageVal}
    {optOtr : Option (OutgoingTripleRatchet (List (BitVec 8)))} {optSd : Option ProtoSessionData} {bs216 : List (BitVec 8)}
    (hl216 : bs216.length = 216)
    (hpv63 : prevCap < 2 ^ 63) (hpv24 : 24 * prevCap < 2 ^ 63) (hpvNe : prevBuf ≠ 0#64) (hpvBnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64)
    (hstack : ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 272#64) 24 ∗ ptsToUninit (ab 0 + 296#64) 344 ∗
      ptsToUninit (ab 0 + 648#64) 200 ∗ ptsToUninit (ab 0 + 880#64) 248 ∗ ptsToUninit (ab 0 + 1129#64) 1 ∗
      ptsToUninit (ab 0 + 1184#64) 216 ∗ ptsToUninit (ab 0 + 2512#64) 216 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToU64 (sretPtr + 8#64) .full w1 ∗
      ptsToU64 (sretPtr + 16#64) .full w2 ∗ ptsToU64 (sretPtr + 24#64) .full w3 ∗
      ptsTo (sretPtr + 32#64) .full bs216 ∗ m.Heap pa sa ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    LibsignalBinary.Proofs.Cli.ExtDepsTypes.CiphertextMessageOwn m.Block (ab 0 + 880#64) .full cm ∗
    ptsToU64 (ab 0 + 80#64) .full (ab 0 + 296#64) ∗ OptOtrSlot m.Block ab optOtr ∗
    OptSessionStructureOwn m.Block (ab 0 + 296#64) .full optSd ∗
    ptsToU64 (ab 0 + 272#64) .full (BitVec.ofNat 64 prevCap) ∗ ptsToU64 (ab 0 + 280#64) .full prevBuf ∗ ptsToU64 (ab 0 + 288#64) .full 0#64 ∗
    (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗
    m.Heap pa sa ∗ ptsTo (ab 0 + 2512#64) .full bs216 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗
    ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 93 [.int .w64 sretPtr, .int .w64 w2, .int .w64 w3, .int .w64 w1, .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
  intro ext; dsimp only [encBlk]; prog_enter; prog_steps_block
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl (encCall_drop_cm m F K pops sops abortPre (ab 0) (ab 0 + 880#64) cm pa sa) (xs := [ab 0 + 880#64]) rfl rfl
  · dsimp only [gprPre, regsOfGpr, dropGlueCiphertextSpec]; apply entails_pure_frame rfl; sep_frame; exact Entails.rfl
  · dsimp only [gprPost0, regsOfGpr, dropGlueCiphertextSpec]; prog_term
    refine' Entails.trans ?_ (enc_b23 m F K pops sops abortPre (optOtr := optOtr) (optSd := optSd) hab hl216 hpv63 hpv24 hpvNe hpvBnd ?_ hQ)
    · sep_frame; exact Entails.rfl
    · enc_hstack hstack

private theorem enc_b84 {w1 w2 w3 w2528 : BitVec 64} {q2512 : BitVec 128} {cm : CiphertextMessageVal}
    {optOtr : Option (OutgoingTripleRatchet (List (BitVec 8)))} {optSd : Option ProtoSessionData} {bs192 : List (BitVec 8)}
    (hl192 : bs192.length = 192)
    (hpv63 : prevCap < 2 ^ 63) (hpv24 : 24 * prevCap < 2 ^ 63) (hpvNe : prevBuf ≠ 0#64) (hpvBnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64)
    (hstack : ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 272#64) 24 ∗ ptsToUninit (ab 0 + 296#64) 344 ∗
      ptsToUninit (ab 0 + 648#64) 200 ∗ ptsToUninit (ab 0 + 880#64) 248 ∗ ptsToUninit (ab 0 + 1129#64) 1 ∗
      ptsToUninit (ab 0 + 1184#64) 216 ∗ ptsToUninit (ab 0 + 2512#64) 216 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToU64 (sretPtr + 8#64) .full w1 ∗
      ptsToU64 (sretPtr + 16#64) .full w2 ∗ ptsToU64 (sretPtr + 24#64) .full w3 ∗
      ptsTo (sretPtr + 32#64) .full (Arm64.leBytes128 q2512 ++ Arm64.leBytes64 w2528 ++ bs192) ∗ m.Heap pa sa ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    LibsignalBinary.Proofs.Cli.ExtDepsTypes.CiphertextMessageOwn m.Block (ab 0 + 880#64) .full cm ∗
    ptsToU64 (ab 0 + 80#64) .full (ab 0 + 296#64) ∗ OptOtrSlot m.Block ab optOtr ∗
    OptSessionStructureOwn m.Block (ab 0 + 296#64) .full optSd ∗
    ptsToU64 (ab 0 + 272#64) .full (BitVec.ofNat 64 prevCap) ∗ ptsToU64 (ab 0 + 280#64) .full prevBuf ∗ ptsToU64 (ab 0 + 288#64) .full 0#64 ∗
    (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗
    m.Heap pa sa ∗ ptsToUninit (ab 0 + 2512#64) 16 ∗ ptsToUninit (ab 0 + 2528#64) 8 ∗
    ptsTo (ab 0 + 2536#64) .full bs192 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗
    ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 84 [.int .w64 w2528, .int .w64 sretPtr, .int .w64 w2, .int .w64 w3, .int .w64 w1, .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64), .v128 q2512] := by
  intro ext; dsimp only [encBlk]; prog_enter; prog_steps_block
  have hl216 : (Arm64.leBytes128 q2512 ++ Arm64.leBytes64 w2528 ++ bs192).length = 216 := by simp [hl192, AtomSep.Pure.leBytes128_length]
  have hJoin := join_u128_u64_bs (ab 0 + 2512#64) q2512 w2528 hl192; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hJoin
  refine Entails.trans (by rw [← hJoin]; sep_perm)
    (enc_b93 m F K pops sops abortPre (cm := cm) (optOtr := optOtr) (optSd := optSd)
      (bs216 := Arm64.leBytes128 q2512 ++ Arm64.leBytes64 w2528 ++ bs192) hab hl216 hpv63 hpv24 hpvNe hpvBnd hstack hQ)

private theorem enc_b89 {w1 w2 w3 w2528 : BitVec 64} {q2512 : BitVec 128}
    {optOtr : Option (OutgoingTripleRatchet (List (BitVec 8)))} {optSd : Option ProtoSessionData} {bs192 : List (BitVec 8)}
    (hl192 : bs192.length = 192)
    (hpv63 : prevCap < 2 ^ 63) (hpv24 : 24 * prevCap < 2 ^ 63) (hpvNe : prevBuf ≠ 0#64) (hpvBnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64)
    (hstack : ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 272#64) 24 ∗ ptsToUninit (ab 0 + 296#64) 344 ∗
      ptsToUninit (ab 0 + 648#64) 200 ∗ ptsToUninit (ab 0 + 1129#64) 1 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗
      ptsToUninit (ab 0 + 2512#64) 216 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToU64 (sretPtr + 8#64) .full w1 ∗
      ptsToU64 (sretPtr + 16#64) .full w2 ∗ ptsToU64 (sretPtr + 24#64) .full w3 ∗
      ptsTo (sretPtr + 32#64) .full (Arm64.leBytes128 q2512 ++ Arm64.leBytes64 w2528 ++ bs192) ∗ m.Heap pa sa ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    ptsToU64 (ab 0 + 80#64) .full (ab 0 + 296#64) ∗ OptOtrSlot m.Block ab optOtr ∗
    OptSessionStructureOwn m.Block (ab 0 + 296#64) .full optSd ∗
    ptsToU64 (ab 0 + 272#64) .full (BitVec.ofNat 64 prevCap) ∗ ptsToU64 (ab 0 + 280#64) .full prevBuf ∗ ptsToU64 (ab 0 + 288#64) .full 0#64 ∗
    (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗
    m.Heap pa sa ∗ ptsToUninit (ab 0 + 2512#64) 16 ∗ ptsToUninit (ab 0 + 2528#64) 8 ∗
    ptsTo (ab 0 + 2536#64) .full bs192 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗
    ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 89 [.int .w64 w2528, .int .w64 sretPtr, .int .w64 w2, .int .w64 w3, .int .w64 w1, .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64), .v128 q2512] := by
  intro ext; dsimp only [encBlk]; prog_enter; prog_steps_block
  have hl216 : (Arm64.leBytes128 q2512 ++ Arm64.leBytes64 w2528 ++ bs192).length = 216 := by simp [hl192, AtomSep.Pure.leBytes128_length]
  have hJoin := join_u128_u64_bs (ab 0 + 2512#64) q2512 w2528 hl192; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hJoin
  refine Entails.trans (by rw [← hJoin]; sep_perm)
    (enc_b23 m F K pops sops abortPre (optOtr := optOtr) (optSd := optSd)
      (bs216 := Arm64.leBytes128 q2512 ++ Arm64.leBytes64 w2528 ++ bs192) hab hl216 hpv63 hpv24 hpvNe hpvBnd hstack hQ)

private theorem enc_b115 {w0 w1 w2 w3 : BitVec 64} {bs216 : List (BitVec 8)}
    (hl216 : bs216.length = 216) (hw0 : RatchetEncrypt1.IsNonReadyPollWord w0)
    (hpv63 : prevCap < 2 ^ 63) (hpv24 : 24 * prevCap < 2 ^ 63) (hpvNe : prevBuf ≠ 0#64) (hpvBnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64)
    (hstack : ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗ ptsToUninit (ab 0 + 2512#64) 216 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : ptsToU64 sretPtr .full w0 ∗ ptsToU64 (sretPtr + 8#64) .full w1 ∗
      ptsToU64 (sretPtr + 16#64) .full w2 ∗ ptsToU64 (sretPtr + 24#64) .full w3 ∗
      ptsTo (sretPtr + 32#64) .full bs216 ∗ m.Heap pa sa ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    ptsToU64 (ab 0 + 272#64) .full (BitVec.ofNat 64 prevCap) ∗
    (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗
    m.Heap pa sa ∗ ptsTo (ab 0 + 2512#64) .full bs216 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗
    ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 115 [.int .w64 sretPtr, .int .w64 prevBuf, .int .w64 w2, .int .w64 w0, .int .w64 w3, .int .w64 w1, .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
  intro ext; dsimp only [encBlk]; prog_enter; prog_steps_block; rw [ofNat64_beq_zero_iff (by omega)]
  by_cases h0 : prevCap = 0
  · subst h0; simp only [↓reduceIte, decide_true, AtomSep.emp_sepConj]
    refine' Entails.trans ?_ (enc_b117 hab hl216 hw0 ?_ (sretPtr := sretPtr) (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (remP := m.Heap pa sa ∗ remP) (Entails.trans (by sep_perm) hQ))
    · sep_frame; exact Entails.rfl
    · enc_hstack hstack
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]; prog_enter; prog_steps_block
    apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl
      (encCall_dealloc m F K pops sops abortPre (ab 0) prevBuf (24 * prevCap) pa sa)
      (xs := [prevBuf, (BitVec.ofNat 64 prevCap + BitVec.ofNat 64 prevCap <<< 1) <<< 3, 8#64]) rfl rfl
    · dsimp only [gprPre, regsOfGpr, RatchetDrop1.freeBlockNoRefundSpec]; apply entails_pure_frame ⟨rfl, hpvNe⟩; sep_frame; exact Entails.rfl
    · dsimp only [gprPost0, regsOfGpr, RatchetDrop1.freeBlockNoRefundSpec]; prog_term
      refine' Entails.trans ?_ (enc_b117 hab hl216 hw0 ?_ (sretPtr := sretPtr) (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (remP := m.Heap pa sa ∗ remP) (Entails.trans (by sep_perm) hQ))
      · sep_frame; exact Entails.rfl
      · enc_hstack hstack

private theorem enc_b107 {flag : BitVec 8} {cm : CiphertextMessageVal} {sd : ProtoSessionData}
    (hsret248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hpv63 : prevCap < 2 ^ 63) (hpv24 : 24 * prevCap < 2 ^ 63) (hpvNe : prevBuf ≠ 0#64) (hpvBnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64)
    (hstack : ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 272#64) 24 ∗ ptsToUninit (ab 0 + 296#64) 344 ∗
      ptsToUninit (ab 0 + 880#64) 248 ∗ ptsToUninit (ab 0 + 1129#64) 1 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗
      ptsToUninit (ab 0 + 2512#64) 216 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : PollReadyCiphertextResultOwn m.Block sretPtr (some cm) ∗ m.Heap pa sa ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    LibsignalBinary.Proofs.Cli.ExtDepsTypes.CiphertextMessageOwn m.Block (ab 0 + 880#64) .full cm ∗
    ptsToU64 (ab 0 + 80#64) .full (ab 0 + 296#64) ∗ ptsToU8 (ab 0 + 1129#64) .full flag ∗
    SessionStructureOwn m.Block (ab 0 + 296#64) .full sd ∗
    ptsToU64 (ab 0 + 272#64) .full (BitVec.ofNat 64 prevCap) ∗ ptsToU64 (ab 0 + 280#64) .full prevBuf ∗ ptsToU64 (ab 0 + 288#64) .full 0#64 ∗
    (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗
    m.Heap pa sa ∗ ptsToUninit (ab 0 + 2512#64) 216 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗
    ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 107 [.int .w64 sretPtr, .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
  intro ext; dsimp only [encBlk]
  sep_rw [RatchetEncrypt1.relocHead_ciphertextMessage m.Block cm (ab 0 + 880#64) sretPtr hsret248]
  v5_unpack; rename_i w0 bs240 hpair; rcases hpair with ⟨hw0, hl240⟩
  have h240_split : ∀ p : BitVec 64, ptsTo p .full bs240 =
      (ptsToU64 p .full (word64OfBytesLE bs240 0) ∗ ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs240.drop 8) 0) ∗
       ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs240.drop 16) 0) ∗ ptsTo (p + 24#64) .full (bs240.drop 24)) := fun p => by
    rw [RatchetEncrypt1.split_ptsTo_word64 p (n := 232) hl240, RatchetEncrypt1.split_ptsTo_word64 (p + 8#64) (n := 224) (bs := bs240.drop 8) (by simp [hl240]),
        List.drop_drop, RatchetEncrypt1.split_ptsTo_word64 ((p + 8#64) + 8#64) (n := 216) (bs := bs240.drop 16) (by simp [hl240])]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  have hl216 : (bs240.drop 24).length = 216 := by simp [hl240]
  rw [h240_split (ab 0 + 880#64 + 8#64), ptsTo_216_to_words ((ab 0 + 880#64 + 8#64) + 24#64) hl216, ptsToUninit_216_to_chunks (ab 0 + 2512#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [sessionStructure_peek_cap (ab 0 + 296#64) sd]; v5_unpack; rename_i cap ssRest hcap
  have hNe : ((BitVec.ofNat 64 cap + 1#64 == 0#64)) = false := by rw [beq_eq_false_iff_ne]; exact ss_cap_ne_neg1 hcap
  prog_enter; prog_steps_block 200; rw [hNe]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_enter; prog_steps_block
  sep_rw [AtomSep.sepImp_mp_symm (ptsToU64 (ab 0 + 296#64) .full (BitVec.ofNat 64 cap) ∗ ssRest) (SessionStructureOwn m.Block (ab 0 + 296#64) .full sd)]
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl (encCall_drop_ss m F K pops sops abortPre (ab 0) (ab 0 + 296#64) sd pa sa) (xs := [ab 0 + 296#64]) rfl rfl
  · dsimp only [gprPre, regsOfGpr, dropGlueSessionStructureSpec]; apply entails_pure_frame rfl; sep_frame; exact Entails.rfl
  · dsimp only [gprPost0, regsOfGpr, dropGlueSessionStructureSpec]; prog_term; prog_enter; prog_steps_block
    refine' Entails.trans ?_
      (enc_b115 m F K pops sops abortPre hab hl216 hw0 hpv63 hpv24 hpvNe hpvBnd ?_
        (remP := ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs240) -∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.CiphertextMessageOwn m.Block sretPtr .full cm) ∗ remP) ?_)
    · rw [ptsTo_216_to_words (ab 0 + 2512#64) hl216]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl
    · enc_hstack hstack
    · have hBack :
          (ptsToU64 sretPtr .full w0 ∗ ptsToU64 (sretPtr + 8#64) .full (word64OfBytesLE bs240 0) ∗
           ptsToU64 (sretPtr + 16#64) .full (word64OfBytesLE (bs240.drop 8) 0) ∗
           ptsToU64 (sretPtr + 24#64) .full (word64OfBytesLE (bs240.drop 16) 0) ∗
           ptsTo (sretPtr + 32#64) .full (bs240.drop 24)) =
          (ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs240) := by
        rw [h240_split (sretPtr + 8#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      dsimp only [PollReadyCiphertextResultOwn] at hQ
      sep_rw [Entails.of_eq hBack, AtomSep.sepImp_mp_symm (ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs240)
        (LibsignalBinary.Proofs.Cli.ExtDepsTypes.CiphertextMessageOwn m.Block sretPtr .full cm)]
      exact Entails.trans (by sep_perm) hQ

end WaveA

/-! ## 5. Wave B: Store-Trust, Save-Identity, Apply-to-Session, & Store-Session (`b99`, `b80`, `b56`) -/

private theorem ite_true_eq {α : Sort _} (a b : α) : (if true = true then a else b) = a := rfl
private theorem ite_false_eq {α : Sort _} (a b : α) : (if false = true then a else b) = b := rfl

private theorem elim_uninit_load {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {w : ProofLib.V4.MemW} {addrVar : ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    (uAddr : BitVec 64) (uLen : Nat) (R : SepProp)
    (h : ∀ bs : List (BitVec 8), bs.length = uLen →
      ptsTo uAddr .full bs ∗ R ⊢
      ProofLib.V4.wpOps (progArch arm64V4Arch .erased MidProg.empty ext {} (fun o _ => onExit o))
        .erased ext {} ab (fun o _ => onExit o) (.load w addrVar :: rest) env k) :
    ptsToUninit uAddr uLen ∗ R ⊢
    ProofLib.V4.wpOps (progArch arm64V4Arch .erased MidProg.empty ext {} (fun o _ => onExit o))
      .erased ext {} ab (fun o _ => onExit o) (.load w addrVar :: rest) env k :=
  (ProofLib.Core.V5.instElimUninitWpOpsLoad
    (progArch arm64V4Arch .erased MidProg.empty ext {} (fun o _ => onExit o))
    ext {} ab (fun o _ => onExit o) w addrVar rest env k).elim_uninit uAddr uLen R h

private theorem elim_bupd_load {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {w : ProofLib.V4.MemW} {addrVar : ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    {P : SepProp}
    (h : P ⊢ ProofLib.V4.wpOps (progArch arm64V4Arch .erased MidProg.empty ext {} (fun o _ => onExit o))
        .erased ext {} ab (fun o _ => onExit o) (.load w addrVar :: rest) env k) :
    (|==> P) ⊢
    ProofLib.V4.wpOps (progArch arm64V4Arch .erased MidProg.empty ext {} (fun o _ => onExit o))
      .erased ext {} ab (fun o _ => onExit o) (.load w addrVar :: rest) env k :=
  Entails.trans (bupd_mono h)
    (ProofLib.Core.V5.instElimBupdWpOpsLoad
      (progArch arm64V4Arch .erased MidProg.empty ext {} (fun o _ => onExit o))
      ext {} ab (fun o _ => onExit o) w addrVar rest env k).elim_bupd

private theorem elim_bupd_store {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {w : ProofLib.V4.MemW} {addrVar valVar : ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    {P : SepProp}
    (h : P ⊢ ProofLib.V4.wpOps (progArch arm64V4Arch .erased MidProg.empty ext {} (fun o _ => onExit o))
        .erased ext {} ab (fun o _ => onExit o) (.store w addrVar valVar :: rest) env k) :
    (|==> P) ⊢
    ProofLib.V4.wpOps (progArch arm64V4Arch .erased MidProg.empty ext {} (fun o _ => onExit o))
      .erased ext {} ab (fun o _ => onExit o) (.store w addrVar valVar :: rest) env k :=
  Entails.trans (bupd_mono h)
    (ProofLib.Core.V5.instElimBupdWpOpsStore
      (progArch arm64V4Arch .erased MidProg.empty ext {} (fun o _ => onExit o))
      ext {} ab (fun o _ => onExit o) w addrVar valVar rest env k).elim_bupd

private theorem drop_emp (P : SepProp) : P ⊢ emp :=
  Entails.trans (AtomSep.pure_intro trivial) (Entails.of_eq AtomSep.pure_true)

private instance instSepPersistentPtsToU64Discarded (p v : BitVec 64) :
    SepPersistent (ptsToU64 p .discarded v) := by
  unfold ptsToU64; infer_instance

private instance instSepPersistentDynFutVt (pl : LinkPlacement) (vtAtom : AtomSep.ObjLink.ObjDataAtom)
    (pollAtom : AtomSep.ObjLink.CodeAtom) (futSize : Nat) :
    SepPersistent (DynFutureVtableLoaded pl vtAtom pollAtom futSize) := by
  unfold DynFutureVtableLoaded; infer_instance

private instance instSepPersistentRatchetEncRoCtx (pl : LinkPlacement) :
    SepPersistent (RatchetEncRoCtx pl) := by
  unfold RatchetEncRoCtx; infer_instance

private theorem ro_storeSess (pl : LinkPlacement) :
    RatchetEncRoCtx pl ⊢ RatchetEncRoCtx pl ∗
      ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x20#64) .discarded (pl.symAddr storeSessionSym) := by
  refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ ?_)
  dsimp only [RatchetEncRoCtx]; sep_cancel

private theorem ro_saveId (pl : LinkPlacement) :
    RatchetEncRoCtx pl ⊢ RatchetEncRoCtx pl ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x28#64) .discarded (pl.symAddr saveIdentitySym) := by
  refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ ?_)
  dsimp only [RatchetEncRoCtx]; sep_cancel

private theorem ro_isTrusted (pl : LinkPlacement) :
    RatchetEncRoCtx pl ⊢ RatchetEncRoCtx pl ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x30#64) .discarded (pl.symAddr isTrustedIdentitySym) := by
  refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ ?_)
  dsimp only [RatchetEncRoCtx]; sep_cancel

private theorem ro_maxLog (pl : LinkPlacement) :
    RatchetEncRoCtx pl ⊢ RatchetEncRoCtx pl ∗ MaxLogOffCtx pl := by
  refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ ?_)
  dsimp only [RatchetEncRoCtx]; sep_cancel

private theorem ro_isTrustedVt (pl : LinkPlacement) :
    RatchetEncRoCtx pl ⊢ RatchetEncRoCtx pl ∗
      ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id) .discarded (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
      ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 0x08#64) .discarded 32#64 ∗
      ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 0x10#64) .discarded 8#64 ∗
      ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 0x18#64) .discarded (pl.atomAddr isTrustedIdentityPollAtom.id) := by
  refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ ?_)
  dsimp only [RatchetEncRoCtx, DynFutureVtableLoaded]; v5_unpack; sep_cancel

private theorem ro_saveIdVt (pl : LinkPlacement) :
    RatchetEncRoCtx pl ⊢ RatchetEncRoCtx pl ∗
      ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id) .discarded (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
      ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 0x08#64) .discarded 32#64 ∗
      ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 0x10#64) .discarded 8#64 ∗
      ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 0x18#64) .discarded (pl.atomAddr saveIdentityPollAtom.id) := by
  refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ ?_)
  dsimp only [RatchetEncRoCtx, DynFutureVtableLoaded]; v5_unpack; sep_cancel

private theorem ro_storeSessVt (pl : LinkPlacement) :
    RatchetEncRoCtx pl ⊢ RatchetEncRoCtx pl ∗
      ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id) .discarded (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
      ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 0x08#64) .discarded 32#64 ∗
      ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 0x10#64) .discarded 8#64 ∗
      ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 0x18#64) .discarded (pl.atomAddr storeSessionPollAtom.id) := by
  refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ ?_)
  dsimp only [RatchetEncRoCtx, DynFutureVtableLoaded]; v5_unpack; sep_cancel

private theorem ro_maxLog_symAddr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortPre : SepProp) (callerSp : BitVec 64) :
    RatchetEncRoCtx pl ⊢ RatchetEncRoCtx pl ∗
      ptsToU64 ((progArch arm64V4Arch .erased MidProg.empty
        (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp : arm64V4Arch.EnvCtx) {}
        (fun o _ => onExit o)).symAddr
        (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp : arm64V4Arch.EnvCtx) 9)
        .discarded 0#64 := by
  have hAddr : pl.symAddr Protocol.Placement.maxLogLevelFilterSym =
      (progArch arm64V4Arch .erased MidProg.empty
        (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp : arm64V4Arch.EnvCtx) {}
        (fun o _ => onExit o)).symAddr
        (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp : arm64V4Arch.EnvCtx) 9 := by
    change pl.symAddr _ = encSymAddr pl 9
    rw [encSymAddr, RatchetEncrypt5.encTargetRef, LinkPlacement.resolveTarget_sym_zero]; rfl
  have h : MaxLogOffCtx pl =
      ptsToU64 ((progArch arm64V4Arch .erased MidProg.empty
        (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp : arm64V4Arch.EnvCtx) {}
        (fun o _ => onExit o)).symAddr
        (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp : arm64V4Arch.EnvCtx) 9)
        .discarded 0#64 := by
    dsimp only [MaxLogOffCtx]; rw [hAddr]
  rw [← h]; exact ro_maxLog pl

private theorem drop_maxLog_symAddr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortPre : SepProp) (callerSp : BitVec 64) :
    ptsToU64 ((progArch arm64V4Arch .erased MidProg.empty
      (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp : arm64V4Arch.EnvCtx) {}
      (fun o _ => onExit o)).symAddr
      (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre callerSp : arm64V4Arch.EnvCtx) 9)
      .discarded 0#64 ⊢ emp := drop_emp _

private theorem bupd_forget_boxed32Ptr3 {block : BitVec 64 → Nat → SepProp}
    (fp sp ap arg2 : BitVec 64) (st : BitVec 8) :
    BoxedFuture32Ptr3Own block fp sp ap arg2 st ⊢
      ⌜fp ≠ 0#64⌝ ∗ |==> (ptsToUninit fp 32 ∗ block fp 32) := by
  dsimp only [BoxedFuture32Ptr3Own]; v5_unpack; rename_i h
  refine pure_sepConj_intro_left h.1 (Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 fp .full sp ∗ ptsToU64 (fp + 8#64) .full ap ∗ ptsToU64 (fp + 16#64) .full arg2 ∗
      ptsToU8 (fp + 24#64) .full st ∗ ptsToUninit (fp + 25#64) 7) ∗ block fp 32)
    (bupd_frame_r_of (by v5_forget_uninit) (block fp 32)))

private theorem bupd_forget_boxed32Trust {block : BitVec 64 → Nat → SepProp}
    (fp sp ap kp : BitVec 64) (dir st : BitVec 8) :
    BoxedFuture32TrustOwn block fp sp ap kp dir st ⊢
      ⌜fp ≠ 0#64⌝ ∗ |==> (ptsToUninit fp 32 ∗ block fp 32) := by
  dsimp only [BoxedFuture32TrustOwn]; v5_unpack; rename_i h
  refine pure_sepConj_intro_left h.1 (Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 fp .full sp ∗ ptsToU64 (fp + 8#64) .full ap ∗ ptsToU64 (fp + 16#64) .full kp ∗
      ptsToU8 (fp + 24#64) .full st ∗ ptsToU8 (fp + 25#64) .full dir ∗ ptsToUninit (fp + 26#64) 6) ∗
      block fp 32)
    (bupd_frame_r_of (by v5_forget_uninit) (block fp 32)))

private theorem ptsTo_200_to_words (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 200) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
       ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗
       ptsToU128 (p + 32#64) .full (word128OfBytesLE (bs.drop 32) 0) ∗
       ptsToU128 (p + 48#64) .full (word128OfBytesLE (bs.drop 48) 0) ∗
       ptsToU128 (p + 64#64) .full (word128OfBytesLE (bs.drop 64) 0) ∗
       ptsToU128 (p + 80#64) .full (word128OfBytesLE (bs.drop 80) 0) ∗
       ptsToU128 (p + 96#64) .full (word128OfBytesLE (bs.drop 96) 0) ∗
       ptsToU128 (p + 112#64) .full (word128OfBytesLE (bs.drop 112) 0) ∗
       ptsToU128 (p + 128#64) .full (word128OfBytesLE (bs.drop 128) 0) ∗
       ptsToU128 (p + 144#64) .full (word128OfBytesLE (bs.drop 144) 0) ∗
       ptsToU128 (p + 160#64) .full (word128OfBytesLE (bs.drop 160) 0) ∗
       ptsToU128 (p + 176#64) .full (word128OfBytesLE (bs.drop 176) 0) ∗
       ptsToU64 (p + 192#64) .full (word64OfBytesLE (bs.drop 192) 0)) := by
  have step16 : ∀ (q : BitVec 64) (l : List (BitVec 8)) (n : Nat), l.length = 16 + n → 16 + n ≤ 2 ^ 64 →
      ptsTo q .full l = (ptsToU128 q .full (word128OfBytesLE l 0) ∗ ptsTo (q + 16#64) .full (l.drop 16)) :=
    fun q l n h hb => RatchetEncrypt1.split_ptsTo_word128 q h hb
  rw [step16 p bs 184 hl (by decide),
      step16 (p + 16#64) (bs.drop 16) 168 (by simp [hl]) (by decide),
      step16 _ _ 152 (by simp [hl]) (by decide), step16 _ _ 136 (by simp [hl]) (by decide),
      step16 _ _ 120 (by simp [hl]) (by decide), step16 _ _ 104 (by simp [hl]) (by decide),
      step16 _ _ 88 (by simp [hl]) (by decide), step16 _ _ 72 (by simp [hl]) (by decide),
      step16 _ _ 56 (by simp [hl]) (by decide), step16 _ _ 40 (by simp [hl]) (by decide),
      step16 _ _ 24 (by simp [hl]) (by decide), step16 _ _ 8 (by simp [hl]) (by decide),
      RatchetEncrypt5.ptsTo_eq_u64 _ (by simp [hl])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsToUninit_200_to_chunks (p : BitVec 64) :
    ptsToUninit p 200 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
       ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 16 ∗
       ptsToUninit (p + 96#64) 16 ∗ ptsToUninit (p + 112#64) 16 ∗ ptsToUninit (p + 128#64) 16 ∗
       ptsToUninit (p + 144#64) 16 ∗ ptsToUninit (p + 160#64) 16 ∗ ptsToUninit (p + 176#64) 16 ∗
       ptsToUninit (p + 192#64) 8) := by
  simpa only [uninitSegs, segsSum, Nat.add_zero, BitVec.add_assoc, BitVec.reduceAdd] using
    ptsToUninit_eq_segs [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8] p (by decide)

private theorem ptsTo_40_to_words (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 40) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
       ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
       ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗
       ptsToU64 (p + 32#64) .full (word64OfBytesLE (bs.drop 32) 0)) := by
  rw [RatchetEncrypt1.split_ptsTo_word64 p (n := 32) hl,
      RatchetEncrypt1.split_ptsTo_word64 (p + 8#64) (n := 24) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word128 ((p + 8#64) + 8#64) (n := 8) (by simp [hl]),
      RatchetEncrypt5.ptsTo_eq_u64 _ (by simp [hl])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

private theorem poll_err_pack_ciphertext (block : BitVec 64 → Nat → SepProp)
    (sretPtr w0 : BitVec 64) {bs40 bs192 : List (BitVec 8)}
    (hsret248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hl40 : bs40.length = 40) (hl192 : bs192.length = 192) :
    ptsToU64 sretPtr .full vecNoneNicheWord ∗
    ptsToU64 (sretPtr + 8#64) .full w0 ∗
    ptsToU64 (sretPtr + 16#64) .full (word64OfBytesLE bs40 0) ∗
    ptsToU64 (sretPtr + 24#64) .full (word64OfBytesLE (bs40.drop 8) 0) ∗
    ptsTo (sretPtr + 32#64) .full
      (Arm64.leBytes128 (word128OfBytesLE (bs40.drop 16) 0) ++
       Arm64.leBytes64 (word64OfBytesLE (bs40.drop 32) 0) ++ bs192) ∗
    ((ptsToU64 (sretPtr + 8#64) .full w0 ∗ ptsTo (sretPtr + 16#64) .full bs40) -∗
      SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full) ⊢
    PollReadyCiphertextResultOwn block sretPtr none := by
  have hl16 : (Arm64.leBytes128 (word128OfBytesLE (bs40.drop 16) 0)).length = 16 := by
    unfold Arm64.leBytes128; simp
  have hSplit :
      ptsTo (sretPtr + 32#64) .full
        (Arm64.leBytes128 (word128OfBytesLE (bs40.drop 16) 0) ++
         Arm64.leBytes64 (word64OfBytesLE (bs40.drop 32) 0) ++ bs192) =
      (ptsToU128 (sretPtr + 32#64) .full (word128OfBytesLE (bs40.drop 16) 0) ∗
       ptsToU64 (sretPtr + 48#64) .full (word64OfBytesLE (bs40.drop 32) 0) ∗
       ptsTo (sretPtr + 56#64) .full bs192) := by
    rw [List.append_assoc, ptsTo_append (by simp [hl16, hl192]), ptsTo_append (by simp [hl192])]
    simp only [ptsToU128, ptsToU64, ProofLib.Core.V5.leBytes64_len, hl16,
      BitVec.add_assoc, BitVec.reduceAdd]
  have hJoin40 := (ptsTo_40_to_words (sretPtr + 16#64) hl40).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hJoin40
  have hMp :
      ((ptsToU64 (sretPtr + 8#64) .full w0 ∗ ptsTo (sretPtr + 16#64) .full bs40) ∗
       ((ptsToU64 (sretPtr + 8#64) .full w0 ∗ ptsTo (sretPtr + 16#64) .full bs40) -∗
        SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full)) ⊢
      SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full :=
    AtomSep.sepImp_mp_symm _ _
  dsimp only [PollReadyCiphertextResultOwn]
  refine Entails.trans ?_ (sepExists_intro _ bs192)
  refine pure_sepConj_intro_left ⟨hsret248, hl192⟩ ?_
  rw [hSplit]
  refine Entails.trans (by rw [← hJoin40]; sep_perm :
      _ ⊢ ((ptsToU64 (sretPtr + 8#64) .full w0 ∗ ptsTo (sretPtr + 16#64) .full bs40) ∗
           ((ptsToU64 (sretPtr + 8#64) .full w0 ∗ ptsTo (sretPtr + 16#64) .full bs40) -∗
            SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full)) ∗
          (ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsTo (sretPtr + 56#64) .full bs192)) ?_
  exact Entails.trans (sepConj_mono_left _ hMp) (by sep_perm)

private theorem pollReadyBool_some_to_words (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (b : Bool) :
    PollReadyBoolResultOwn block p (some b) ⊢
      ∃ₛ (w1 w2 : BitVec 64) (q3 : BitVec 128) (w5 : BitVec 64),
        ⌜(w1 &&& 1#64 == 0#64) = !b⌝ ∗
        ptsToU64 p .full resultOkNeg2Word ∗
        ptsToU64 (p + 8#64) .full w1 ∗
        ptsToU64 (p + 16#64) .full w2 ∗
        ptsToU128 (p + 24#64) .full q3 ∗
        ptsToU64 (p + 40#64) .full w5 := by
  dsimp only [PollReadyBoolResultOwn]
  refine sepExists_elim fun tail39 => pure_sepConj_elim_left fun ⟨_, hl39⟩ => ?_
  have h40 : ([if b then 1#8 else 0#8] ++ tail39).length = 40 := by simp [hl39]
  have hJoin : ptsToU8 (p + 8#64) .full (if b then 1#8 else 0#8) ∗ ptsTo (p + 9#64) .full tail39 =
      ptsTo (p + 8#64) .full ([if b then 1#8 else 0#8] ++ tail39) := by
    rw [ptsTo_append (by simp [hl39])]
    simp only [ptsToU8, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
  have hLow : (word64OfBytesLE ([if b then 1#8 else 0#8] ++ tail39) 0 &&& 1#64 == 0#64) = !b := by
    have h0 : (word64OfBytesLE ([if b then 1#8 else 0#8] ++ tail39) 0).truncate 8 =
        (if b then 1#8 else 0#8) := by
      have hle := AtomSep.Pure.leBytes64_word64OfBytesLE
        (xs := [if b then 1#8 else 0#8] ++ tail39) (off := 0) (by omega)
      have hhd := congrArg List.head? hle
      dsimp only [Arm64.leBytes64, List.drop_zero] at hhd
      simp only [List.cons_append, List.head?_cons] at hhd
      injection hhd
    have hAnd : (word64OfBytesLE ([if b then 1#8 else 0#8] ++ tail39) 0 &&& 1#64).toNat =
        ((word64OfBytesLE ([if b then 1#8 else 0#8] ++ tail39) 0).truncate 8).toNat % 2 := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide),
          Nat.and_one_is_mod, BitVec.truncate, BitVec.toNat_setWidth]
      omega
    rw [h0] at hAnd
    cases b <;> simp only [↓reduceIte, Bool.not_true, Bool.not_false] at hAnd ⊢
    · rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; rw [hAnd]; decide
    · rw [beq_eq_false_iff_ne]; intro hEq
      have hN := congrArg BitVec.toNat hEq; rw [hAnd] at hN; revert hN; decide
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU8 (p + 8#64) .full (if b then 1#8 else 0#8) ∗ ptsTo (p + 9#64) .full tail39) ∗
    ptsToU64 p .full resultOkNeg2Word) ?_
  rw [hJoin, ptsTo_40_to_words (p + 8#64) h40]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE ([if b then 1#8 else 0#8] ++ tail39) 0))
  refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE (([if b then 1#8 else 0#8] ++ tail39).drop 8) 0))
  refine Entails.trans ?_ (sepExists_intro _ (word128OfBytesLE (([if b then 1#8 else 0#8] ++ tail39).drop 16) 0))
  refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE (([if b then 1#8 else 0#8] ++ tail39).drop 32) 0))
  refine pure_sepConj_intro_left hLow ?_
  sep_perm

private theorem ab0_off_props {ab0 : BitVec 64} (hab : ab0.toNat + 2944 ≤ 2 ^ 64)
    (habAl : ab0.toNat % 16 = 0) :
    (ab0 + 1408#64).toNat % 8 = 0 ∧ (ab0 + 1408#64).toNat + 200 ≤ 2 ^ 64 ∧
    (ab0 + 1408#64) ≠ 0#64 ∧ (ab0 + 272#64).toNat + 368 ≤ 2 ^ 64 := by
  have h1408 : (ab0 + 1408#64).toNat = ab0.toNat + 1408 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h272 : (ab0 + 272#64).toNat = ab0.toNat + 272 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨by omega, by omega, ?_, by omega⟩
  intro h; have := congrArg BitVec.toNat h; simp at this; omega

section WaveB
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
  (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortPre : SepProp)
  {ab : AllocaId → BitVec 64} {Q : List Val → SepProp}
  {sretPtr remotePtr sessPtr idPtr remoteIkPtr : BitVec 64} {dqR dqFs : Dfrac}
  {tree : FsTree} {rName : List (BitVec 8)} {rDev : BitVec 8}
  {chIdOwn chIdPeers chSess : DirChanges} {sd : ProtoSessionData} {remoteIk : IdentityKey}
  {otr' : OutgoingTripleRatchet (List (BitVec 8))} {cm : CiphertextMessageVal}
  {stackRest remP : SepProp}

/-- `b99 -> b102..106 -> b107 / b114 -> b84 -> b93 -> b23`. -/
private theorem enc_b99 {pa sa : Nat}
    (hab : (ab 0).toNat + 2944 ≤ 2 ^ 64) (habAl : (ab 0).toNat % 16 = 0)
    (hsret248 : sretPtr.toNat + 248 ≤ 2 ^ 64) (hrLen : rName.length ≤ 8180) (hchSessLen : chSess.length ≤ 64)
    (hserBnd : sops.sessSerBounded [] (some (applyOtrProto otr' sd)))
    (hpa : mallocPhysCost 32 + mallocPhysCost 32 + sops.sessPollPhys ≤ pa)
    (hsa : mallocSlotsCost 32 + mallocSlotsCost 32 + sops.sessPollSlots ≤ sa)
    (hstack : ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 192#64) 8 ∗
      ptsToUninit (ab 0 + 208#64) 8 ∗ ptsToUninit (ab 0 + 216#64) 8 ∗ ptsToUninit (ab 0 + 272#64) 24 ∗
      ptsToUninit (ab 0 + 296#64) 344 ∗ ptsToUninit (ab 0 + 640#64) 8 ∗ ptsToUninit (ab 0 + 648#64) 200 ∗
      ptsToUninit (ab 0 + 880#64) 248 ∗ ptsToUninit (ab 0 + 1129#64) 1 ∗ ptsToUninit (ab 0 + 1136#64) 16 ∗
      ptsToUninit (ab 0 + 1184#64) 216 ∗ ptsToUninit (ab 0 + 1408#64) 200 ∗
      ptsToUninit (ab 0 + 2480#64) 24 ∗ ptsToUninit (ab 0 + 2512#64) 216 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : ∀ pa2 sa2 : Nat,
      pa - (mallocPhysCost 32 + mallocPhysCost 32 + sops.sessPollPhys) ≤ pa2 →
      sa - (mallocSlotsCost 32 + mallocSlotsCost 32 + sops.sessPollSlots) ≤ sa2 →
      (match sops.sessEnc [] (some (applyOtrProto otr' sd)) with
       | some serBs => PollReadyCiphertextResultOwn m.Block sretPtr (some cm) ∗
           DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full (dirUpsert chSess (addressTextBytes rName rDev) serBs)
       | none => PollReadyCiphertextResultOwn m.Block sretPtr none ∗
           DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess) ∗
      CliAddressRef m.Block remotePtr dqR rName rDev ∗ m.Heap pa2 sa2 ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    RatchetEncRoCtx pl ∗ ptsToU64 (ab 0 + 56#64) .full (ab 0 + 648#64) ∗ ptsToU64 (ab 0 + 80#64) .full (ab 0 + 296#64) ∗
    ptsToU64 (ab 0 + 192#64) .full remotePtr ∗ ptsToU64 (ab 0 + 208#64) .full sessPtr ∗
    ptsToU64 (ab 0 + 216#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
    RustVecVecU8Own m.Block (ab 0 + 272#64) .full [] ∗ SessionStructureOwn m.Block (ab 0 + 296#64) .full sd ∗
    ptsToU64 (ab 0 + 640#64) .full (ab 0 + 296#64) ∗ OutgoingTripleRatchetOwn m.Block (ab 0 + 648#64) .full otr' ∗
    LibsignalBinary.Proofs.Cli.ExtDepsTypes.CiphertextMessageOwn m.Block (ab 0 + 880#64) .full cm ∗
    ptsToU8 (ab 0 + 1129#64) .full 1#8 ∗ ptsToUninit (ab 0 + 1136#64) 16 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗
    ptsToUninit (ab 0 + 1408#64) 200 ∗ ptsToUninit (ab 0 + 2480#64) 24 ∗ ptsToUninit (ab 0 + 2512#64) 216 ∗
    DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
    m.Heap pa sa ∗ ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 99 [.int .w64 sretPtr, .int .w64 (ab 0 + 88#64), .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
  intro ext; dsimp only [encBlk]
  have ⟨h1408Al, h1408Bnd, _, h272Bnd⟩ := ab0_off_props hab habAl
  sep_rw [RatchetEncrypt1.relocAt_of_relocHead (RatchetEncrypt1.relocHead_otr m.Block otr') (hbnd := by decide) (ab 0 + 648#64) (ab 0 + 1408#64) h1408Bnd]
  v5_unpack; rename_i bs200 hl200
  rw [ptsTo_200_to_words (ab 0 + 648#64) hl200, ptsToUninit_200_to_chunks (ab 0 + 1408#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter; prog_steps_block 200
  have hMpOtr := Entails.trans (sepConj_mono_left _ (Entails.of_eq (ptsTo_200_to_words (ab 0 + 1408#64) hl200).symm))
    (AtomSep.sepImp_mp_symm (ptsTo (ab 0 + 1408#64) .full bs200) (OutgoingTripleRatchetOwn m.Block (ab 0 + 1408#64) .full otr'))
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hMpOtr
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.as64, ProofLib.V4.Val.asInt, ptsToU128, ptsToU64, ptsToU8] at hMpOtr ⊢
  simp only [↓reduceDIte]; sep_rw [hMpOtr]
  have hRe648 := (ptsTo_200_to_words (ab 0 + 648#64) hl200).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU128, ptsToU64] at hRe648; sep_rw [Entails.of_eq hRe648]
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl
    (encCall_apply_to_sess m F K pops sops abortPre (ab 0) (ab 0 + 1408#64) (ab 0 + 296#64) otr' sd pa sa)
    (xs := [ab 0 + 1408#64, ab 0 + 296#64]) rfl rfl
  · dsimp only [gprPre, regsOfGpr, otrApplyToSessionStateSpec]
    apply entails_pure_frame ⟨rfl, rfl, by omega, by omega⟩; sep_frame; exact Entails.rfl
  · dsimp only [gprPost0, regsOfGpr, otrApplyToSessionStateSpec]
    sep_rw [ro_storeSess pl]; prog_steps_block
    sep_rw [drop_emp (ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x20#64) .discarded (pl.symAddr storeSessionSym))]
    apply wpProgOps_callInd_gpr2 rfl
      (encIndCall_store_sess m F K pops sops abortPre (ab 0) sessPtr remotePtr (ab 0 + 272#64) (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
      (xs := [sessPtr, remotePtr, ab 0 + 272#64]) rfl rfl
    · dsimp only [gprPre, regsOfGpr, storeSessionSpec, boxed32Ptr3TraitSpec]
      apply entails_pure_frame ⟨rfl, rfl, rfl, by omega, by omega⟩; sep_frame; exact Entails.rfl
    · intro futPtr futVt
      dsimp only [gprPost2, regsOfGpr, storeSessionSpec, boxed32Ptr3TraitSpec]; v5_unpack; rename_i hVt; subst hVt
      v5_split_uninit (ab 0 + 1136#64) into [8, 8]; v5_split_uninit (ab 0 + 1408#64) into [48, 152]
      sep_rw [ro_storeSessVt pl]; prog_steps_block
      sep_rw [drop_emp (ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id) .discarded (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
        ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 0x08#64) .discarded 32#64 ∗
        ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 0x10#64) .discarded 8#64 ∗
        ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 0x18#64) .discarded (pl.atomAddr storeSessionPollAtom.id))]
      have hPackRec : RustVecVecU8Own m.Block (ab 0 + 272#64) .full [] ∗ SessionStructureOwn m.Block (ab 0 + 296#64) .full (applyOtrProto otr' sd) ⊢
          SessionRecordRawOwn m.Block (ab 0 + 272#64) .full [] (some (applyOtrProto otr' sd)) := by
        dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        exact pure_sepConj_intro_left h272Bnd Entails.rfl
      sep_rw [hPackRec]
      apply wpProgOps_callInd_sret rfl
        (encIndCall_store_sess_poll m F K pops sops abortPre (ab 0) (ab 0 + 1408#64) futPtr sessPtr remotePtr (ab 0 + 272#64) dqR .full
          chSess rName rDev [] (some (applyOtrProto otr' sd)) (pa - mallocPhysCost 32 - mallocPhysCost 32) (sa - mallocSlotsCost 32 - mallocSlotsCost 32))
        (sretPtr := ab 0 + 1408#64) (xs := [futPtr, ab 0 + 1152#64]) rfl rfl
      · dsimp only [sretPre, regsOfGpr, storeSessionPollSpec]
        apply entails_pure_frame ⟨rfl, rfl, h1408Al, by omega, hrLen, hchSessLen, hserBnd, by omega, by omega⟩; sep_frame; exact Entails.rfl
      · dsimp only [sretPost, regsOfGpr, storeSessionPollSpec, SessionRecordRawOwn, OptSessionStructureOwn]
        v5_unpack; rename_i pa2 sa2 hpa2sa2 _
        have hpa2' : pa - (mallocPhysCost 32 + mallocPhysCost 32 + sops.sessPollPhys) ≤ pa2 := by omega
        have hsa2' : sa - (mallocSlotsCost 32 + mallocSlotsCost 32 + sops.sessPollSlots) ≤ sa2 := by omega
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_rw [unpack_empty_prev_vec (ab 0 + 272#64)]; v5_unpack; rename_i prevCap prevBuf hpvAll; rcases hpvAll with ⟨hpv63, hpv24, hpvNe, hpvBnd⟩
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_rw [bupd_forget_boxed32Ptr3 futPtr sessPtr remotePtr (ab 0 + 272#64) 1#8]; v5_unpack; rename_i hfutNe
        have hDropFut : ∀ {w0 w1 w2 : BitVec 64} {P : SepProp},
            (m.Heap pa2 sa2 ∗ P ⊢ encBlk onExit ext ab Q 106 [.int .w64 sretPtr, .int .w64 w1, .int .w64 w2, .int .w64 w0, .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)]) →
            (ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 0x08#64) .discarded 32#64 ∗ ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 0x10#64) .discarded 8#64 ∗
             (|==> (ptsToUninit futPtr 32 ∗ m.Block futPtr 32)) ∗ m.Heap pa2 sa2 ∗ P ⊢
             if (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id == 0#64) = true then
               encBlk onExit ext ab Q 104 [.int .w64 sretPtr, .int .w64 futPtr, .int .w64 w1, .int .w64 (pl.atomAddr storeSessionFutVtAtom.id), .int .w64 w2, .int .w64 w0, .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)]
             else encBlk onExit ext ab Q 103 [.int .w64 (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id), .int .w64 sretPtr, .int .w64 futPtr, .int .w64 w1, .int .w64 (pl.atomAddr storeSessionFutVtAtom.id), .int .w64 w2, .int .w64 w0, .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)]) := fun {w0 w1 w2 P} h106 => by
          have h104 : ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 0x08#64) .discarded 32#64 ∗ ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 0x10#64) .discarded 8#64 ∗
              (|==> (ptsToUninit futPtr 32 ∗ m.Block futPtr 32)) ∗ m.Heap pa2 sa2 ∗ P ⊢
              encBlk onExit ext ab Q 104 [.int .w64 sretPtr, .int .w64 futPtr, .int .w64 w1, .int .w64 (pl.atomAddr storeSessionFutVtAtom.id), .int .w64 w2, .int .w64 w0, .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
            dsimp only [encBlk]; prog_enter; prog_steps_block; prog_enter; prog_steps_block
            sep_rw [drop_emp (ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 0x08#64) .discarded 32#64 ∗ ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 0x10#64) .discarded 8#64)]
            apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd rfl (encCall_dealloc m F K pops sops abortPre (ab 0) futPtr 32 pa2 sa2) (xs := [futPtr, 32#64, 8#64]) rfl rfl
            · dsimp only [gprPre, regsOfGpr, freeBlockNoRefundSpec]
              refine Entails.trans (by sep_perm : _ ⊢ (|==> (ptsToUninit futPtr 32 ∗ m.Block futPtr 32)) ∗ _) (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
              apply entails_pure_frame ⟨rfl, hfutNe⟩; sep_frame; exact Entails.rfl
            · dsimp only [gprPost0, regsOfGpr, freeBlockNoRefundSpec]; prog_term; exact Entails.trans (by sep_perm) h106
          cases pl.atomAddr cliDropGlueGetIdentityClosureAtom.id == 0#64
          · rw [ite_false_eq]; dsimp only [encBlk]; prog_enter; prog_steps_block
            apply wpProgOps_callInd_gpr1 rfl (encIndCall_noop1 m F K pops sops abortPre (ab 0)) (xs := [futPtr]) rfl rfl
            · dsimp only [gprPre, regsOfGpr, noopRetSpec]; sep_frame; exact Entails.rfl
            · intro _; dsimp only [gprPost1, regsOfGpr, noopRetSpec]; prog_term; exact Entails.trans (by sep_perm) h104
          · rw [ite_true_eq]; exact h104
        cases hEnc : sops.sessEnc [] (some (applyOtrProto otr' sd)) with
        | some serBs =>
          dsimp only [PollReadyUnitResultOwn]; rw [ite_true_eq]; v5_unpack; rename_i tail40 h40p; have hl40 := h40p.2
          rw [ptsTo_40_to_words (ab 0 + 1408#64 + 8#64) hl40]; v5_split_uninit (ab 0 + 2480#64) into [16, 8]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_rw [ro_storeSessVt pl, drop_emp (RatchetEncRoCtx pl)]
          prog_steps_block; rw [show (!(resultOkNeg2Word + 3#64 == 0#64)) = true by decide, ite_true_eq]; prog_enter; prog_steps_block
          sep_rw [drop_emp (ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id) .discarded (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
            ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 0x18#64) .discarded (pl.atomAddr storeSessionPollAtom.id))]
          refine' Entails.trans ?_ (hDropFut ?_); · sep_frame; exact Entails.rfl
          dsimp only [encBlk]; prog_enter; prog_steps_block; rw [show (!(resultOkNeg2Word + 2#64 == 0#64)) = false by decide, ite_false_eq]
          have hQ107 := hQ pa2 sa2 hpa2' hsa2'; rw [hEnc] at hQ107; dsimp only at hQ107
          refine' Entails.trans ?_
            (enc_b107 m F K pops sops abortPre (pa := pa2) (sa := sa2) (cm := cm) (sd := applyOtrProto otr' sd) (flag := 0#8)
              (remP := SessDirOwn pl m.Block sessPtr (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗ remP)
              hab hsret248 hpv63 hpv24 hpvNe hpvBnd ?_ (Entails.trans (by sep_perm) hQ107))
          · sep_frame; exact Entails.rfl
          · enc_hstack hstack
        | none =>
          dsimp only [PollReadyUnitResultOwn]; rw [ite_false_eq]
          sep_rw [RatchetEncrypt1.relocHead_speAny m.Block (ab 0 + 1408#64) (sretPtr + 8#64) (ptr_add_bnd (by omega))]
          v5_unpack; rename_i w0 bs40 h40p; rcases h40p with ⟨hw0, hl40⟩
          rw [ptsTo_40_to_words (ab 0 + 1408#64 + 8#64) hl40]; v5_split_uninit (ab 0 + 2480#64) into [16, 8]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_rw [ro_storeSessVt pl, drop_emp (RatchetEncRoCtx pl)]
          have hNe3 : (!(w0 + 3#64 == 0#64)) = true := by simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; exact RatchetEncrypt5.neg3_add3_ne_zero_iff hw0.2
          have hNe2 : (!(w0 + 2#64 == 0#64)) = true := by simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; exact RatchetEncrypt5.neg2_add2_ne_zero_iff hw0.1
          prog_steps_block; rw [hNe3, ite_true_eq]; prog_enter; prog_steps_block
          sep_rw [drop_emp (ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id) .discarded (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
            ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 0x18#64) .discarded (pl.atomAddr storeSessionPollAtom.id))]
          refine' Entails.trans ?_ (hDropFut ?_); · sep_frame; exact Entails.rfl
          dsimp only [encBlk]; prog_enter; prog_steps_block; rw [hNe2, ite_true_eq]
          v5_split_uninit (ab 0 + 2512#64) into [16, 8, 192]; prog_enter; prog_steps_block 3
          refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 2536#64) 192 ∗ _)
            (elim_uninit_load (ab 0 + 2536#64) 192 _ fun bs192 hl192 => ?_)
          refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 648#64) .full bs200 ∗ _)
            (Entails.trans (sepConj_mono_left _ (AtomSep.ptsTo_uninit_of_full (ab 0 + 648#64) bs200)) ?_)
          rw [hl200]; refine Entails.trans (AtomSep.bupd_frame_r _ _) (elim_bupd_load ?_)
          prog_steps_block
          have hQ84 := hQ pa2 sa2 hpa2' hsa2'; rw [hEnc] at hQ84; dsimp only at hQ84
          have hPack := poll_err_pack_ciphertext m.Block sretPtr w0 hsret248 hl40 hl192
          refine' Entails.trans ?_
            (enc_b84 m F K pops sops abortPre (pa := pa2) (sa := sa2) (cm := cm) (optOtr := none) (optSd := some (applyOtrProto otr' sd))
              (remP := ((ptsToU64 (sretPtr + 8#64) .full w0 ∗ ptsTo (sretPtr + 16#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full) ∗
                SessDirOwn pl m.Block sessPtr chSess ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗ remP)
              hab hl192 hpv63 hpv24 hpvNe hpvBnd ?_ (by sep_rw [hPack]; exact Entails.trans (by sep_perm) hQ84))
          · dsimp only [OptOtrSlot, OptSessionStructureOwn]; sep_frame; exact Entails.rfl
          · enc_hstack hstack

/-- `b80 -> b94..98 -> enc_b99`: call `save_identity` + `poll`, drop future, continue to `enc_b99`. -/
private theorem enc_b80 {peerOpt : Option IdentityKey} {pa sa : Nat}
    (hab : (ab 0).toNat + 2944 ≤ 2 ^ 64) (habAl : (ab 0).toNat % 16 = 0)
    (hsret248 : sretPtr.toNat + 248 ≤ 2 ^ 64) (hid80 : idPtr.toNat + 80 ≤ 2 ^ 64)
    (hrLen : rName.length ≤ 8180) (hchPeersLen : chIdPeers.length ≤ 64) (hchSessLen : chSess.length ≤ 64)
    (hvalidPeers : DirValidRead tree identitiesDirBytes chIdPeers rName)
    (hpeer : evalPeerIdentity tree.entries chIdPeers rName = some peerOpt)
    (hserBnd : sops.sessSerBounded [] (some (applyOtrProto otr' sd)))
    (hpa : mallocPhysCost 32 + sops.pollPhys + (mallocPhysCost 32 + mallocPhysCost 32 + sops.sessPollPhys) ≤ pa)
    (hsa : mallocSlotsCost 32 + sops.pollSlots + (mallocSlotsCost 32 + mallocSlotsCost 32 + sops.sessPollSlots) ≤ sa)
    (hstack : EncFinishHdrUninit (ab 0) remoteIkPtr ∗ ptsToUninit (ab 0 + 1408#64) 200 ∗
      ptsToUninit (ab 0 + 2448#64) 24 ∗ ptsToUninit (ab 0 + 2480#64) 24 ∗ ptsToUninit (ab 0 + 2512#64) 216 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : ∀ pa2 sa2 : Nat,
      pa - (mallocPhysCost 32 + sops.pollPhys + (mallocPhysCost 32 + mallocPhysCost 32 + sops.sessPollPhys)) ≤ pa2 →
      sa - (mallocSlotsCost 32 + sops.pollSlots + (mallocSlotsCost 32 + mallocSlotsCost 32 + sops.sessPollSlots)) ≤ sa2 →
      (match sops.sessEnc [] (some (applyOtrProto otr' sd)) with
       | some serBs => PollReadyCiphertextResultOwn m.Block sretPtr (some cm) ∗ SessDirOwn pl m.Block sessPtr (dirUpsert chSess (addressTextBytes rName rDev) serBs)
       | none => PollReadyCiphertextResultOwn m.Block sretPtr none ∗ SessDirOwn pl m.Block sessPtr chSess) ∗
      PeerDirOwn pl m.Block idPtr (dirUpsert chIdPeers rName remoteIk.publicKey.serialize) ∗
      CliAddressRef m.Block remotePtr dqR rName rDev ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2 ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    EncFinishHdr pl m.Block (ab 0) remotePtr sessPtr idPtr remoteIkPtr sd otr' ∗
    LibsignalBinary.Proofs.Cli.ExtDepsTypes.CiphertextMessageOwn m.Block (ab 0 + 880#64) .full cm ∗
    ptsToUninit (ab 0 + 1408#64) 200 ∗ ptsToUninit (ab 0 + 2448#64) 24 ∗ ptsToUninit (ab 0 + 2480#64) 24 ∗ ptsToUninit (ab 0 + 2512#64) 216 ∗
    PeerDirOwn pl m.Block idPtr chIdPeers ∗ SessDirOwn pl m.Block sessPtr chSess ∗
    CliAddressRef m.Block remotePtr dqR rName rDev ∗ IdentityKeyAt remoteIkPtr .full remoteIk ∗
    openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa sa ∗ ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 80 [.int .w64 sretPtr, .int .w64 (ab 0 + 88#64), .int .w64 (ab 0 + 2232#64), .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
  intro ext; dsimp only [encBlk, EncFinishHdr]
  have ⟨h1408Al, h1408Bnd, _, _⟩ := ab0_off_props hab habAl
  sep_rw [ro_saveId pl]; prog_enter; prog_steps_block
  apply wpProgOps_callInd_gpr2 rfl (encIndCall_save_id m F K pops sops abortPre (ab 0) idPtr remotePtr remoteIkPtr pa sa) (xs := [idPtr, remotePtr, remoteIkPtr]) rfl rfl
  · dsimp only [gprPre, regsOfGpr, saveIdentitySpec, boxed32Ptr3TraitSpec]
    apply entails_pure_frame ⟨rfl, rfl, rfl, by omega, by omega⟩; sep_frame; exact Entails.rfl
  · intro futPtr futVt
    dsimp only [gprPost2, regsOfGpr, saveIdentitySpec, boxed32Ptr3TraitSpec]; v5_unpack; rename_i hVt; subst hVt
    v5_split_uninit (ab 0 + 1136#64) into [8, 8]; v5_split_uninit (ab 0 + 1408#64) into [48, 152]
    sep_rw [ro_saveIdVt pl]; prog_steps_block
    apply wpProgOps_callInd_sret rfl
      (encIndCall_save_id_poll m F K pops sops abortPre (ab 0) (ab 0 + 1408#64) futPtr idPtr remotePtr remoteIkPtr dqR .full dqFs tree chIdPeers rName rDev remoteIk (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
      (sretPtr := ab 0 + 1408#64) (xs := [futPtr, ab 0 + 1152#64]) rfl rfl
    · dsimp only [sretPre, regsOfGpr, saveIdentityPollSpec]
      apply entails_pure_frame ⟨rfl, rfl, h1408Al, by omega, hid80, hrLen, hchPeersLen, hvalidPeers, by omega, by omega⟩; sep_frame; exact Entails.rfl
    · dsimp only [sretPost, regsOfGpr, saveIdentityPollSpec]
      rw [hpeer]; dsimp only; v5_unpack; rename_i pa1 sa1 hpa1sa1; rcases hpa1sa1 with ⟨hpa1, hsa1⟩
      let replaced : Bool := match (generalizing := false) peerOpt with | some known => known != remoteIk | none => false
      sep_rw [pollReadyBool_some_to_words m.Block (ab 0 + 1408#64) replaced]; v5_unpack; rename_i w1 w2 q3 w5 _
      sep_rw [bupd_forget_boxed32Ptr3 futPtr idPtr remotePtr remoteIkPtr 1#8]; v5_unpack; rename_i hfutNe
      v5_split_uninit (ab 0 + 2448#64) into [16, 8]; sep_rw [ro_saveIdVt pl]; prog_steps_block
      rw [show (!(resultOkNeg2Word + 3#64 == 0#64)) = true by decide, ite_true_eq]; prog_enter; prog_steps_block
      have hDropFut : ∀ {P : SepProp},
          (P ∗ m.Heap pa1 sa1 ⊢ encBlk onExit ext ab Q 98 [.int .w64 sretPtr, .int .w64 (ab 0 + 88#64), .int .w64 w1, .int .w64 w2, .int .w64 (ab 0 + 1408#64), .int .w64 resultOkNeg2Word, .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)]) →
          ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 0x08#64) .discarded 32#64 ∗ ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 0x10#64) .discarded 8#64 ∗ (|==> (ptsToUninit futPtr 32 ∗ m.Block futPtr 32)) ∗ m.Heap pa1 sa1 ∗ P ⊢
          (if (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id == 0#64) = true then
            encBlk onExit ext ab Q 96 [.int .w64 sretPtr, .int .w64 (ab 0 + 88#64), .int .w64 (pl.atomAddr saveIdentityFutVtAtom.id), .int .w64 w1, .int .w64 futPtr, .int .w64 w2, .int .w64 (ab 0 + 1408#64), .int .w64 resultOkNeg2Word, .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)]
           else encBlk onExit ext ab Q 95 [.int .w64 (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id), .int .w64 sretPtr, .int .w64 (ab 0 + 88#64), .int .w64 (pl.atomAddr saveIdentityFutVtAtom.id), .int .w64 w1, .int .w64 futPtr, .int .w64 w2, .int .w64 (ab 0 + 1408#64), .int .w64 resultOkNeg2Word, .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)]) := fun {P} hCont => by
        have h96 : ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 0x08#64) .discarded 32#64 ∗ ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 0x10#64) .discarded 8#64 ∗
            (|==> (ptsToUninit futPtr 32 ∗ m.Block futPtr 32)) ∗ m.Heap pa1 sa1 ∗ P ⊢
            encBlk onExit ext ab Q 96 [.int .w64 sretPtr, .int .w64 (ab 0 + 88#64), .int .w64 (pl.atomAddr saveIdentityFutVtAtom.id), .int .w64 w1, .int .w64 futPtr, .int .w64 w2, .int .w64 (ab 0 + 1408#64), .int .w64 resultOkNeg2Word, .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
          dsimp only [encBlk]; prog_enter; prog_steps_block; prog_enter; prog_steps_block
          apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd rfl (encCall_dealloc m F K pops sops abortPre (ab 0) futPtr 32 pa1 sa1) (xs := [futPtr, 32#64, 8#64]) rfl rfl
          · dsimp only [gprPre, regsOfGpr, freeBlockNoRefundSpec]
            refine Entails.trans (by sep_perm : _ ⊢ (|==> (ptsToUninit futPtr 32 ∗ m.Block futPtr 32)) ∗ _) (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
            apply entails_pure_frame ⟨rfl, hfutNe⟩; sep_frame; exact Entails.rfl
          · dsimp only [gprPost0, regsOfGpr, freeBlockNoRefundSpec]; prog_term; exact Entails.trans (by sep_cancel) hCont
        cases pl.atomAddr cliDropGlueGetIdentityClosureAtom.id == 0#64
        · rw [ite_false_eq]; dsimp only [encBlk]; prog_enter; prog_steps_block
          apply wpProgOps_callInd_gpr0 rfl (encIndCall_noop0 m F K pops sops abortPre (ab 0)) (xs := [futPtr]) rfl rfl
          · dsimp only [gprPre, regsOfGpr, noopRetSpec]; sep_frame; exact Entails.rfl
          · dsimp only [gprPost0, regsOfGpr, noopRetSpec]; prog_term; exact Entails.trans (by sep_perm) h96
        · rw [ite_true_eq]; exact h96
      refine' Entails.trans ?_ (hDropFut ?_); · sep_frame; exact Entails.rfl
      dsimp only [encBlk]; prog_enter; prog_steps_block; rw [show (!(resultOkNeg2Word + 2#64 == 0#64)) = false by decide, ite_false_eq]
      have hFg : ptsToU64 (ab 0 + 1136#64) .full futPtr ∗ ptsToU64 (ab 0 + 1144#64) .full (pl.atomAddr saveIdentityFutVtAtom.id) ∗
          ptsToU64 (ab 0 + 1408#64) .full resultOkNeg2Word ∗ ptsToU64 (ab 0 + 1416#64) .full w1 ∗ ptsToU64 (ab 0 + 1424#64) .full w2 ∗
          ptsToU128 (ab 0 + 1432#64) .full q3 ∗ ptsToU64 (ab 0 + 1448#64) .full w5 ∗ ptsToUninit (ab 0 + 1456#64) 152 ⊢
          |==> (ptsToUninit (ab 0 + 1136#64) 16 ∗ ptsToUninit (ab 0 + 1408#64) 200) := by enc_forget_uninit
      refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (bupd_frame_r_of hFg _) (elim_bupd_encBlk rfl ?_))
      refine' Entails.trans ?_
        (enc_b99 m F K pops sops abortPre (pa := pa1) (sa := sa1)
          (remP := PeerDirOwn pl m.Block idPtr (dirUpsert chIdPeers rName remoteIk.publicKey.serialize) ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ remP)
          hab habAl hsret248 hrLen hchSessLen hserBnd (by omega) (by omega) ?_ ?_)
      · sep_frame; exact Entails.rfl
      · enc_hstack hstack
      · intro pa2 sa2 hpa2 hsa2
        exact Entails.trans (by sep_perm) (hQ pa2 sa2 (by omega) (by omega))

set_option maxHeartbeats 400000 in
/-- `b90 -> b92 -> enc_b93`: untrusted-identity branch (`UntrustedIdentity` tag 12). -/
private theorem enc_b90 {pa1 sa1 : Nat}
    (hab : (ab 0).toNat + 2944 ≤ 2 ^ 64) (habAl : (ab 0).toNat % 16 = 0)
    (hsret248 : sretPtr.toNat + 248 ≤ 2 ^ 64) (hremNe : remotePtr ≠ 0#64) (hremAl : remotePtr.toNat % 8 = 0) (hrLen : rName.length ≤ 8180)
    (hpa1 : mallocPhysCost rName.length ≤ pa1) (hsa1 : mallocSlotsCost rName.length ≤ sa1)
    (hstack : EncFinishHdrUninit (ab 0) remoteIkPtr ∗ ptsToUninit (ab 0 + 1408#64) 200 ∗ EncFinishScratch (ab 0) ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : ∀ pa2 sa2, pa1 - mallocPhysCost rName.length ≤ pa2 → sa1 - mallocSlotsCost rName.length ≤ sa2 →
      PollReadyCiphertextResultOwn m.Block sretPtr none ∗ PeerDirOwn pl m.Block idPtr chIdPeers ∗ SessDirOwn pl m.Block sessPtr chSess ∗
      CliAddressRef m.Block remotePtr dqR rName rDev ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2 ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    EncFinishHdr pl m.Block (ab 0) remotePtr sessPtr idPtr remoteIkPtr sd otr' ∗
    LibsignalBinary.Proofs.Cli.ExtDepsTypes.CiphertextMessageOwn m.Block (ab 0 + 880#64) .full cm ∗
    ptsToUninit (ab 0 + 1408#64) 200 ∗ EncFinishScratch (ab 0) ∗
    PeerDirOwn pl m.Block idPtr chIdPeers ∗ SessDirOwn pl m.Block sessPtr chSess ∗
    CliAddressRef m.Block remotePtr dqR rName rDev ∗ IdentityKeyAt remoteIkPtr .full remoteIk ∗
    openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa1 sa1 ∗ ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 90 [.int .w64 sretPtr, .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
  intro ext; dsimp only [encBlk, EncFinishHdr, EncFinishScratch]
  have ⟨h1408Al, h1408Bnd, h1408Ne, _⟩ := ab0_off_props hab habAl
  sep_rw [ro_maxLog_symAddr m F K pops sops abortPre (ab 0)]; prog_enter; prog_steps_block
  sep_rw [drop_maxLog_symAddr m F K pops sops abortPre (ab 0)]
  v5_split_uninit (ab 0 + 1408#64) into [24, 1, 7, 168]; v5_split_uninit (ab 0 + 2512#64) into [16, 200]
  dsimp only [CliAddressRef]; v5_unpack; rename_i hrem32
  prog_enter; prog_steps_block
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_sret rfl
    (encCall_str_clone m F K pops sops abortPre (ab 0) remotePtr (ab 0 + 1408#64) dqR rName pa1 sa1)
    (sretPtr := ab 0 + 1408#64) (xs := [remotePtr]) rfl rfl
  · dsimp only [sretPre, regsOfGpr, RatchetEncrypt2.stringCloneVecSpec]
    apply entails_pure_frame ⟨rfl, rfl, hremNe, hremAl, h1408Ne, h1408Al, by omega, by dsimp only [VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ]; omega, by omega, by omega⟩
    sep_frame; exact Entails.rfl
  · dsimp only [sretPost, regsOfGpr, RatchetEncrypt2.stringCloneVecSpec]
    v5_unpack; rename_i pa2 sa2 hpa2sa2; rcases hpa2sa2 with ⟨hpa2, hsa2⟩
    have hsret16 : (sretPtr + 16#64).toNat + 24 ≤ 2 ^ 64 := ptr_add_bnd (by omega)
    sep_rw [RatchetEncrypt1.relocHead_vecU8 m.Block rName (ab 0 + 1408#64) (sretPtr + 16#64) hsret16]
    v5_unpack; rename_i wCap bs16 h16p; have hl16 := h16p.2
    have hSplit16 : ∀ p : BitVec 64, ptsTo p .full bs16 = (ptsToU64 p .full (word64OfBytesLE bs16 0) ∗ ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs16.drop 8) 0)) := fun p => by
      rw [RatchetEncrypt1.split_ptsTo_word64 p (n := 8) hl16, RatchetEncrypt5.ptsTo_eq_u64 _ (by simp [hl16])]
    rw [hSplit16 (ab 0 + 1408#64 + 8#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps_block 2; prog_pure_n 2
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 1433#64) 7 ∗ _) (elim_uninit_load (ab 0 + 1433#64) 7 _ fun pad7 hl7 => ?_)
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 2528#64) 200 ∗ _) (elim_uninit_load (ab 0 + 2528#64) 200 _ fun bs200 hl200 => ?_)
    prog_steps_block 9
    set wLen := word64OfBytesLE (bs16.drop 8) 0
    set q1424 : BitVec 128 := word128OfBytesLE (Arm64.leBytes64 wLen ++ [rDev] ++ pad7) 0
    have hLe1424 : Arm64.leBytes128 q1424 = Arm64.leBytes64 wLen ++ [rDev] ++ pad7 := by
      have h := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := Arm64.leBytes64 wLen ++ [rDev] ++ pad7) (off := 0) (by simp [hl7])
      simpa only [List.drop_zero, List.take_of_length_le (by simp [hl7] : (Arm64.leBytes64 wLen ++ [rDev] ++ pad7).length ≤ 16)] using h
    have hMerge1424 : ptsToU64 (ab 0 + 1424#64) .full wLen ∗ ptsTo (ab 0 + 1432#64) .full [rDev] ∗ ptsTo (ab 0 + 1433#64) .full pad7 = ptsToU128 (ab 0 + 1424#64) .full q1424 := by
      rw [ptsToU128, hLe1424, List.append_assoc, ptsTo_append (by simp [hl7]), ptsTo_append (by simp [hl7])]
      simp only [ptsToU64, ProofLib.Core.V5.leBytes64_len, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
    dsimp only [ProofLib.V4.Val.encodeLE]; sep_rw [Entails.of_eq hMerge1424]; prog_steps_block
    sep_rw [unpack_empty_prev_vec (ab 0 + 272#64)]; v5_unpack; rename_i prevCap prevBuf hpvAll; rcases hpvAll with ⟨hpv63, hpv24, hpvNe, hpvBnd⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hl216 : (Arm64.leBytes128 q1424 ++ bs200).length = 216 := by rw [hLe1424]; simp [hl7, hl200]
    have hJoin2512 : ptsTo (ab 0 + 2512#64) .full (Arm64.leBytes128 q1424) ∗ ptsTo (ab 0 + 2528#64) .full bs200 = ptsTo (ab 0 + 2512#64) .full (Arm64.leBytes128 q1424 ++ bs200) := by
      rw [ptsTo_append (by rw [hLe1424]; simp [hl7, hl200]), show (Arm64.leBytes128 q1424).length = 16 by rw [hLe1424]; simp [hl7]]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hQ93 := hQ pa2 sa2 hpa2 hsa2
    refine' Entails.trans ?_
      (enc_b93 m F K pops sops abortPre (Q := Q) (pa := pa2) (sa := sa2) (cm := cm)
        (optOtr := some otr') (optSd := some sd) (bs216 := Arm64.leBytes128 q1424 ++ bs200)
        (w1 := speTagBaseWord + 12#64) (w2 := wCap) (w3 := word64OfBytesLE bs16 0)
        (remP := ((ptsToU64 (sretPtr + 16#64) .full wCap ∗ ptsTo (sretPtr + 24#64) .full bs16) -∗ RustVecU8Own m.Block (sretPtr + 16#64) .full rName) ∗
          PeerDirOwn pl m.Block idPtr chIdPeers ∗ SessDirOwn pl m.Block sessPtr chSess ∗
          RustVecU8Own m.Block remotePtr dqR rName ∗ ptsToU8 (remotePtr + 24#64) dqR rDev ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ remP)
        hab hl216 hpv63 hpv24 hpvNe hpvBnd ?_ ?_)
    · rw [← hJoin2512]; dsimp only [OptOtrSlot, OptSessionStructureOwn, ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128]; sep_frame; exact Entails.rfl
    · enc_hstack hstack
    · have hSplitSret : ptsTo (sretPtr + 32#64) .full (Arm64.leBytes128 q1424 ++ bs200) =
          (ptsToU64 (sretPtr + 32#64) .full wLen ∗ ptsTo (sretPtr + 40#64) .full (([rDev] ++ pad7) ++ bs200.take 8) ∗ ptsTo (sretPtr + 56#64) .full (bs200.drop 8)) := by
        have hbs200 : bs200 = bs200.take 8 ++ bs200.drop 8 := (List.take_append_drop 8 bs200).symm
        conv_lhs => rw [hLe1424, hbs200, show (Arm64.leBytes64 wLen ++ [rDev] ++ pad7) ++ (bs200.take 8 ++ bs200.drop 8) = Arm64.leBytes64 wLen ++ ((([rDev] ++ pad7) ++ bs200.take 8) ++ bs200.drop 8) by simp [List.append_assoc]]
        rw [ptsTo_append (by simp [hl7, hl200, AtomSep.Pure.leBytes64_length]), ptsTo_append (by simp [hl7, hl200]),
            AtomSep.Pure.leBytes64_length, show (([rDev] ++ pad7) ++ bs200.take 8).length = 16 by simp [hl7, hl200]]
        simp only [ptsToU64, BitVec.add_assoc, BitVec.reduceAdd]
      rw [hSplitSret]
      have hJoin16 := (hSplit16 (sretPtr + 24#64)).symm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hJoin16
      have hSpe12 := RatchetEncrypt2.spe_withString_own m.Block (sretPtr + 8#64) 12 rName (([rDev] ++ pad7) ++ bs200.take 8) (ptr_add_bnd (by omega)) (by decide) (by simp [hl7, hl200])
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hSpe12
      have hPackErr : ptsToU64 sretPtr .full vecNoneNicheWord ∗ SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full ∗ ptsTo (sretPtr + 56#64) .full (bs200.drop 8) ⊢ PollReadyCiphertextResultOwn m.Block sretPtr none := by
        dsimp only [PollReadyCiphertextResultOwn]; refine Entails.trans ?_ (sepExists_intro _ (bs200.drop 8)); exact pure_sepConj_intro_left ⟨hsret248, by simp [hl200]⟩ Entails.rfl
      have hPackRef : RustVecU8Own m.Block remotePtr dqR rName ∗ ptsToU8 (remotePtr + 24#64) dqR rDev ⊢ CliAddressRef m.Block remotePtr dqR rName rDev := by
        dsimp only [CliAddressRef]; exact pure_sepConj_intro_left hrem32 Entails.rfl
      sep_rw [Entails.of_eq hJoin16,
        AtomSep.sepImp_mp_symm (ptsToU64 (sretPtr + 16#64) .full wCap ∗ ptsTo (sretPtr + 24#64) .full bs16) (RustVecU8Own m.Block (sretPtr + 16#64) .full rName),
        hSpe12, hPackErr, hPackRef]
      exact Entails.trans (by sep_perm) hQ93

/-- `b56 -> b74..79 -> enc_b80 / b83 -> enc_b84 / enc_b90`: full `ratchetEncFinish` tail. -/
private theorem enc_b56 {pa sa : Nat}
    (hab : (ab 0).toNat + 2944 ≤ 2 ^ 64) (habAl : (ab 0).toNat % 16 = 0)
    (hsret248 : sretPtr.toNat + 248 ≤ 2 ^ 64) (hid80 : idPtr.toNat + 80 ≤ 2 ^ 64)
    (hremNe : remotePtr ≠ 0#64) (hremAl : remotePtr.toNat % 8 = 0)
    (hrLen : rName.length ≤ 8180) (hchPeersLen : chIdPeers.length ≤ 64) (hchSessLen : chSess.length ≤ 64)
    (hvalidPeers : DirValidRead tree identitiesDirBytes chIdPeers rName)
    (hserBnd : sops.sessSerBounded [] (some (applyOtrProto otr' sd)))
    (hpa : encFinishPhys sops rName.length ≤ pa) (hsa : encFinishSlots sops rName.length ≤ sa)
    (hstack : EncFinishHdrUninit (ab 0) remoteIkPtr ∗ ptsToUninit (ab 0 + 1408#64) 200 ∗ EncFinishScratch (ab 0) ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : ∀ pa2 sa2 : Nat, pa - encFinishPhys sops rName.length ≤ pa2 → sa - encFinishSlots sops rName.length ≤ sa2 →
      EncEvalPost pl m.Block sretPtr idPtr sessPtr (ratchetEncFinish sops tree.entries rName rDev chIdOwn chIdPeers chSess [] sd cm remoteIk otr') ∗
      CliAddressRef m.Block remotePtr dqR rName rDev ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2 ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    EncFinishHdr pl m.Block (ab 0) remotePtr sessPtr idPtr remoteIkPtr sd otr' ∗
    LibsignalBinary.Proofs.Cli.ExtDepsTypes.CiphertextMessageOwn m.Block (ab 0 + 880#64) .full cm ∗
    ptsToUninit (ab 0 + 1408#64) 200 ∗ EncFinishScratch (ab 0) ∗
    PeerDirOwn pl m.Block idPtr chIdPeers ∗ SessDirOwn pl m.Block sessPtr chSess ∗
    CliAddressRef m.Block remotePtr dqR rName rDev ∗ IdentityKeyAt remoteIkPtr .full remoteIk ∗
    openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa sa ∗ ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 56 [.int .w64 sretPtr, .int .w64 (ab 0 + 88#64), .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
  intro ext; dsimp only [encBlk, EncFinishHdr, EncFinishScratch]
  dsimp only [encFinishPhys, encFinishSlots] at hpa hsa
  have ⟨h1408Al, h1408Bnd, h1408Ne, _⟩ := ab0_off_props hab habAl
  sep_rw [ro_isTrusted pl]; prog_enter; prog_steps_block
  apply wpProgOps_callInd_gpr2 rfl (encIndCall_is_trusted m F K pops sops abortPre (ab 0) idPtr remotePtr remoteIkPtr 0#8 pa sa) (xs := [idPtr, remotePtr, remoteIkPtr, 0#64]) rfl rfl
  · dsimp only [gprPre, regsOfGpr, isTrustedIdentitySpec]
    apply entails_pure_frame ⟨rfl, rfl, rfl, rfl, by omega, by omega⟩; sep_frame; exact Entails.rfl
  · intro futPtr futVt
    dsimp only [gprPost2, regsOfGpr, isTrustedIdentitySpec]; v5_unpack; rename_i hVt; subst hVt
    v5_split_uninit (ab 0 + 1136#64) into [8, 8]; v5_split_uninit (ab 0 + 1408#64) into [48, 152]
    sep_rw [ro_isTrustedVt pl]; prog_steps_block
    apply wpProgOps_callInd_sret rfl
      (encIndCall_is_trusted_poll m F K pops sops abortPre (ab 0) (ab 0 + 1408#64) futPtr idPtr remotePtr remoteIkPtr 0#8 .full dqR .full dqFs tree chIdPeers rName rDev remoteIk (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
      (sretPtr := ab 0 + 1408#64) (xs := [futPtr, ab 0 + 1152#64]) rfl rfl
    · dsimp only [sretPre, regsOfGpr, isTrustedIdentityPollSpec]
      apply entails_pure_frame ⟨rfl, rfl, h1408Al, by omega, hid80, hrLen, hvalidPeers, by omega, by omega⟩; sep_frame; exact Entails.rfl
    · dsimp only [sretPost, regsOfGpr, isTrustedIdentityPollSpec]
      v5_unpack; rename_i pa1 sa1 hpa1sa1; rcases hpa1sa1 with ⟨hpa1, hsa1⟩
      sep_rw [bupd_forget_boxed32Trust futPtr idPtr remotePtr remoteIkPtr 0#8 1#8]; v5_unpack; rename_i hfutNe
      v5_split_uninit (ab 0 + 2416#64) into [16, 8]
      have hDropFut : ∀ {P : SepProp} {w0 w1' w2' : BitVec 64},
          (P ∗ m.Heap pa1 sa1 ⊢ encBlk onExit ext ab Q 78 [.int .w64 sretPtr, .int .w64 (ab 0 + 88#64), .int .w64 w1', .int .w64 w2', .int .w64 (ab 0 + 1408#64), .int .w64 w0, .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)]) →
          ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 0x08#64) .discarded 32#64 ∗ ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 0x10#64) .discarded 8#64 ∗
          (|==> (ptsToUninit futPtr 32 ∗ m.Block futPtr 32)) ∗ m.Heap pa1 sa1 ∗ P ⊢
          (if (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id == 0#64) = true then
            encBlk onExit ext ab Q 76 [.int .w64 sretPtr, .int .w64 (ab 0 + 88#64), .int .w64 futPtr, .int .w64 w1', .int .w64 (pl.atomAddr isTrustedIdentityFutVtAtom.id), .int .w64 w2', .int .w64 (ab 0 + 1408#64), .int .w64 w0, .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)]
           else encBlk onExit ext ab Q 75 [.int .w64 (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id), .int .w64 sretPtr, .int .w64 (ab 0 + 88#64), .int .w64 futPtr, .int .w64 w1', .int .w64 (pl.atomAddr isTrustedIdentityFutVtAtom.id), .int .w64 w2', .int .w64 (ab 0 + 1408#64), .int .w64 w0, .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)]) := fun {P w0 w1' w2'} hCont => by
        have h76 : ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 0x08#64) .discarded 32#64 ∗ ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 0x10#64) .discarded 8#64 ∗
            (|==> (ptsToUninit futPtr 32 ∗ m.Block futPtr 32)) ∗ m.Heap pa1 sa1 ∗ P ⊢
            encBlk onExit ext ab Q 76 [.int .w64 sretPtr, .int .w64 (ab 0 + 88#64), .int .w64 futPtr, .int .w64 w1', .int .w64 (pl.atomAddr isTrustedIdentityFutVtAtom.id), .int .w64 w2', .int .w64 (ab 0 + 1408#64), .int .w64 w0, .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
          dsimp only [encBlk]; prog_enter; prog_steps_block; prog_enter; prog_steps_block
          apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd rfl (encCall_dealloc m F K pops sops abortPre (ab 0) futPtr 32 pa1 sa1) (xs := [futPtr, 32#64, 8#64]) rfl rfl
          · dsimp only [gprPre, regsOfGpr, freeBlockNoRefundSpec]
            refine Entails.trans (by sep_perm : _ ⊢ (|==> (ptsToUninit futPtr 32 ∗ m.Block futPtr 32)) ∗ _) (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
            apply entails_pure_frame ⟨rfl, hfutNe⟩; sep_frame; exact Entails.rfl
          · dsimp only [gprPost0, regsOfGpr, freeBlockNoRefundSpec]; prog_term; exact Entails.trans (by sep_cancel) hCont
        cases hZ : (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id == 0#64)
        · rw [ite_false_eq]; dsimp only [encBlk]; prog_enter; prog_steps_block
          apply wpProgOps_callInd_gpr0 rfl (encIndCall_noop0 m F K pops sops abortPre (ab 0)) (xs := [futPtr]) rfl rfl
          · dsimp only [gprPre, regsOfGpr, noopRetSpec]; sep_frame; exact Entails.rfl
          · dsimp only [gprPost0, regsOfGpr, noopRetSpec]; prog_term; exact Entails.trans (by sep_perm) h76
        · rw [ite_true_eq]; exact h76
      cases hPeer : evalPeerIdentity tree.entries chIdPeers rName with
      | none =>
        dsimp only [Option.map, PollReadyBoolResultOwn]
        sep_rw [RatchetEncrypt1.relocHead_speAny m.Block (ab 0 + 1408#64) (sretPtr + 8#64) (ptr_add_bnd (by omega))]
        v5_unpack; rename_i w0 bs40 h40p; rcases h40p with ⟨hw0, hl40⟩
        rw [ptsTo_40_to_words (ab 0 + 1408#64 + 8#64) hl40]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_rw [ro_isTrustedVt pl]
        have hNe3 : (!(w0 + 3#64 == 0#64)) = true := by simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; exact RatchetEncrypt5.neg3_add3_ne_zero_iff hw0.2
        have hNe2 : (!(w0 + 2#64 == 0#64)) = true := by simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; exact RatchetEncrypt5.neg2_add2_ne_zero_iff hw0.1
        prog_steps_block; rw [hNe3, ite_true_eq]; prog_enter; prog_steps_block
        refine' Entails.trans ?_ (hDropFut ?_); · sep_frame; exact Entails.rfl
        dsimp only [encBlk]; prog_enter; prog_steps_block; rw [hNe2, ite_true_eq]
        v5_split_uninit (ab 0 + 2512#64) into [16, 8, 192]; prog_enter; prog_steps_block 3
        refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 2536#64) 192 ∗ _) (elim_uninit_load (ab 0 + 2536#64) 192 _ fun bs192 hl192 => ?_)
        prog_steps_block; sep_rw [unpack_empty_prev_vec (ab 0 + 272#64)]; v5_unpack; rename_i prevCap prevBuf hpvAll; rcases hpvAll with ⟨hpv63, hpv24, hpvNe, hpvBnd⟩
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        have hQ84 := hQ pa1 sa1 (by dsimp only [encFinishPhys] at *; omega) (by dsimp only [encFinishSlots] at *; omega)
        dsimp only [ratchetEncFinish] at hQ84; rw [hPeer] at hQ84; dsimp only at hQ84
        have hPack := poll_err_pack_ciphertext m.Block sretPtr w0 hsret248 hl40 hl192
        refine' Entails.trans ?_
          (enc_b84 m F K pops sops abortPre (pa := pa1) (sa := sa1) (cm := cm) (optOtr := some otr') (optSd := some sd)
            (remP := ((ptsToU64 (sretPtr + 8#64) .full w0 ∗ ptsTo (sretPtr + 16#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full) ∗
              PeerDirOwn pl m.Block idPtr chIdPeers ∗ SessDirOwn pl m.Block sessPtr chSess ∗
              CliAddressRef m.Block remotePtr dqR rName rDev ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ remP)
            hab hl192 hpv63 hpv24 hpvNe hpvBnd ?_ (by sep_rw [hPack, encEvalPost_err_intro]; exact Entails.trans (by sep_perm) hQ84))
        · dsimp only [OptOtrSlot, OptSessionStructureOwn]; sep_frame; exact Entails.rfl
        · enc_hstack hstack
      | some peerOpt =>
        dsimp only [Option.map]
        let trusted : Bool := match (generalizing := false) peerOpt with | none => true | some known => known == remoteIk
        sep_rw [pollReadyBool_some_to_words m.Block (ab 0 + 1408#64) trusted]; v5_unpack; rename_i w1 w2 q3 w5 hw1
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_rw [ro_isTrustedVt pl]; prog_steps_block
        rw [show (!(resultOkNeg2Word + 3#64 == 0#64)) = true by decide, ite_true_eq]; prog_enter; prog_steps_block
        refine' Entails.trans ?_ (hDropFut ?_); · sep_frame; exact Entails.rfl
        dsimp only [encBlk]; prog_enter; prog_steps_block; rw [show (!(resultOkNeg2Word + 2#64 == 0#64)) = false by decide, ite_false_eq]
        prog_enter; prog_steps_block; rw [hw1]
        have hFg : ptsToU64 (ab 0 + 1136#64) .full futPtr ∗ ptsToU64 (ab 0 + 1144#64) .full (pl.atomAddr isTrustedIdentityFutVtAtom.id) ∗
            ptsToU64 (ab 0 + 1408#64) .full resultOkNeg2Word ∗ ptsToU64 (ab 0 + 1416#64) .full w1 ∗ ptsToU64 (ab 0 + 1424#64) .full w2 ∗
            ptsToU128 (ab 0 + 1432#64) .full q3 ∗ ptsToU64 (ab 0 + 1448#64) .full w5 ∗ ptsToUninit (ab 0 + 1456#64) 152 ∗
            ptsToU128 (ab 0 + 2416#64) .full q3 ∗ ptsToU64 (ab 0 + 2432#64) .full w5 ⊢
            |==> (ptsToUninit (ab 0 + 1136#64) 16 ∗ ptsToUninit (ab 0 + 1408#64) 200 ∗ ptsToUninit (ab 0 + 2416#64) 24) := by enc_forget_uninit
        cases hTr : trusted with
        | true =>
          rw [show (!true) = false from rfl, ite_false_eq]
          refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (bupd_frame_r_of hFg _) (elim_bupd_encBlk rfl ?_))
          refine' Entails.trans ?_
            (enc_b80 m F K pops sops abortPre (peerOpt := peerOpt) (pa := pa1) (sa := sa1) (remP := remP)
              hab habAl hsret248 hid80 hrLen hchPeersLen hchSessLen hvalidPeers hPeer hserBnd
              (by dsimp only [encFinishPhys] at *; omega) (by dsimp only [encFinishSlots] at *; omega) ?_ ?_)
          · dsimp only [EncFinishHdr]; sep_frame; exact Entails.rfl
          · enc_hstack hstack
          · intro pa2 sa2 hpa2 hsa2
            have hQ2 := hQ pa2 sa2 (by dsimp only [encFinishPhys] at *; omega) (by dsimp only [encFinishSlots] at *; omega)
            have hFin : ratchetEncFinish sops tree.entries rName rDev chIdOwn chIdPeers chSess [] sd cm remoteIk otr' =
                (match sops.sessEnc [] (some (applyOtrProto otr' sd)) with
                 | none => .err | some serBs => .ok (cm, chIdOwn, dirUpsert chIdPeers rName remoteIk.publicKey.serialize, dirUpsert chSess (addressTextBytes rName rDev) serBs)) := by
              dsimp only [ratchetEncFinish]; rw [hPeer]; cases peerOpt with | none => rfl | some known => change (known == remoteIk) = true at hTr; simp only [hTr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
            rw [hFin] at hQ2
            cases hEnc : sops.sessEnc [] (some (applyOtrProto otr' sd)) with
            | none => rw [hEnc] at hQ2; dsimp only at hQ2 ⊢; sep_rw [encEvalPost_err_intro]; exact Entails.trans (by sep_perm) hQ2
            | some serBs => rw [hEnc] at hQ2; dsimp only [EncEvalPost] at hQ2 ⊢; exact Entails.trans (by sep_perm) hQ2
        | false =>
          rw [show (!false) = true from rfl, ite_true_eq]
          refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (bupd_frame_r_of hFg _) (elim_bupd_encBlk rfl ?_))
          refine Entails.trans (by dsimp only [EncFinishHdr, EncFinishScratch]; sep_cancel)
            (enc_b90 m F K pops sops abortPre (pa1 := pa1) (sa1 := sa1) (remP := remP)
              hab habAl hsret248 hremNe hremAl hrLen (by dsimp only [encFinishPhys] at *; omega) (by dsimp only [encFinishSlots] at *; omega) hstack (fun pa2 sa2 hpa2 hsa2 => by
                have hQ93 := hQ pa2 sa2 (by dsimp only [encFinishPhys] at *; omega) (by dsimp only [encFinishSlots] at *; omega)
                have hFin : ratchetEncFinish sops tree.entries rName rDev chIdOwn chIdPeers chSess [] sd cm remoteIk otr' = .err := by
                  dsimp only [ratchetEncFinish]; rw [hPeer]; cases peerOpt with | none => exact absurd hTr (by intro h; injection h) | some known => change (known == remoteIk) = false at hTr; simp only [hTr, Bool.not_false, ↓reduceIte]
                rw [hFin] at hQ93; sep_rw [encEvalPost_err_intro]; exact Entails.trans (by sep_perm) hQ93))

end WaveB

/-! ## 6. Wave C: `otr_encrypt`, `PreKeySignalMessage::new`, & `unack` Dispatch (`b85..b87`, `b19..b20`, `b55`, `b54`, `b53`, `b44..b52`, `b18`) -/

private theorem ptsTo_lt_pow64 (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo ptr dq bs ⊢ ⌜ptr.toNat + bs.length < 2 ^ 64⌝ ∗ ptsTo ptr dq bs := by
  by_cases hnil : bs = []
  · subst hnil
    exact pure_sepConj_intro_left (by simp [ptr.isLt]) Entails.rfl
  · refine Entails.trans (AtomSep.assert_pure_left (AtomSep.ptsTo_va_bound hnil)) ?_
    refine pure_sepConj_elim_left fun hva => pure_sepConj_intro_left ?_ Entails.rfl
    change ptr.toNat + bs.length ≤ 2 ^ 48 at hva; omega

private theorem split_ptsTo_112 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 112) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
       ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
       ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
       ptsToU128 (p + 24#64) .full (word128OfBytesLE (bs.drop 24) 0) ∗
       ptsToU64 (p + 40#64) .full (word64OfBytesLE (bs.drop 40) 0) ∗
       ptsToU128 (p + 48#64) .full (word128OfBytesLE (bs.drop 48) 0) ∗
       ptsToU128 (p + 64#64) .full (word128OfBytesLE (bs.drop 64) 0) ∗
       ptsToU128 (p + 80#64) .full (word128OfBytesLE (bs.drop 80) 0) ∗
       ptsToU128 (p + 96#64) .full (word128OfBytesLE (bs.drop 96) 0)) := by
  rw [RatchetEncrypt1.split_ptsTo_word64 p (n := 104) hl,
      RatchetEncrypt1.split_ptsTo_word64 (p + 8#64) (n := 96) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word64 ((p + 8#64) + 8#64) (n := 88) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word128 (((p + 8#64) + 8#64) + 8#64) (n := 72) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word64 ((((p + 8#64) + 8#64) + 8#64) + 16#64) (n := 64) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word128 (((((p + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) (n := 48) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word128 ((((((p + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) + 16#64) (n := 32) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word128 (((((((p + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) + 16#64) + 16#64) (n := 16) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word128 ((((((((p + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) + 16#64) + 16#64) + 16#64) (n := 0) (by simp [hl])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  have hnil : bs.drop 112 = [] := List.eq_nil_of_length_eq_zero (by simp [hl])
  rw [hnil, AtomSep.ptsTo_nil, AtomSep.sepConj_emp]

private theorem split_ptsTo_240_pksm (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 240) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
       ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
       ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
       ptsToU128 (p + 24#64) .full (word128OfBytesLE (bs.drop 24) 0) ∗
       ptsToU64 (p + 40#64) .full (word64OfBytesLE (bs.drop 40) 0) ∗
       RatchetEncrypt2.Words192At (p + 48#64) (bs.drop 48)) := by
  rw [RatchetEncrypt1.split_ptsTo_word64 p (n := 232) hl,
      RatchetEncrypt1.split_ptsTo_word64 (p + 8#64) (n := 224) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word64 ((p + 8#64) + 8#64) (n := 216) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word128 (((p + 8#64) + 8#64) + 8#64) (n := 200) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word64 ((((p + 8#64) + 8#64) + 8#64) + 16#64) (n := 192) (by simp [hl])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  rw [RatchetEncrypt2.ptsTo_eq_words192 (p + 48#64) (by simp [hl])]

private theorem split_ptsTo_32_u128 (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} (hl : bs.length = 32) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗
       ptsToU128 (p + 16#64) dq (word128OfBytesLE (bs.drop 16) 0)) := by
  have h1 := ptsTo_append (addr := p) (dq := dq) (bs1 := bs.take 16) (bs2 := bs.drop 16) (by simp [hl])
  rw [List.take_append_drop] at h1
  rw [h1, show BitVec.ofNat 64 (bs.take 16).length = 16#64 by simp [hl]]
  have h16a : Arm64.leBytes128 (word128OfBytesLE bs 0) = bs.take 16 := by
    simpa [List.drop_zero] using AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)
  have h16b : Arm64.leBytes128 (word128OfBytesLE (bs.drop 16) 0) = bs.drop 16 := by
    have h := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs.drop 16) (off := 0) (by simp [hl])
    simpa [List.drop_zero, List.take_of_length_le (by simp [hl] : (bs.drop 16).length ≤ 16)] using h
  dsimp only [ptsToU128]; rw [h16a, h16b]

private theorem split_ptsTo_24_u128_u64 (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} (hl : bs.length = 24) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗
       ptsToU64 (p + 16#64) dq (word64OfBytesLE (bs.drop 16) 0)) := by
  have h1 := ptsTo_append (addr := p) (dq := dq) (bs1 := bs.take 16) (bs2 := bs.drop 16) (by simp [hl])
  rw [List.take_append_drop] at h1
  rw [h1, show BitVec.ofNat 64 (bs.take 16).length = 16#64 by simp [hl]]
  have h16a : Arm64.leBytes128 (word128OfBytesLE bs 0) = bs.take 16 := by
    simpa [List.drop_zero] using AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)
  have h8b : Arm64.leBytes64 (word64OfBytesLE (bs.drop 16) 0) = bs.drop 16 := by
    have h := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs.drop 16) (off := 0) (by simp [hl])
    simpa [List.drop_zero, List.take_of_length_le (by simp [hl] : (bs.drop 16).length ≤ 8)] using h
  dsimp only [ptsToU128, ptsToU64]; rw [h16a, h8b]

private theorem ptsToUninit_120_to_words (p : BitVec 64) :
    ptsToUninit p 120 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 16 ∗ ptsToUninit (p + 48#64) 8 ∗
       ptsToUninit (p + 56#64) 16 ∗ ptsToUninit (p + 72#64) 16 ∗ ptsToUninit (p + 88#64) 16 ∗
       ptsToUninit (p + 104#64) 16) := by
  simpa only [uninitSegs, segsSum, BitVec.add_assoc, BitVec.reduceAdd] using
    LibsignalBinary.Proofs.Common.V5Kit.ptsToUninit_eq_segs [8, 8, 8, 8, 16, 8, 16, 16, 16, 16] p (by decide)

private theorem ptsToUninit_248_to_words (p : BitVec 64) :
    ptsToUninit p 248 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 16 ∗ ptsToUninit (p + 48#64) 8 ∗
       ptsToUninit (p + 56#64) 16 ∗ ptsToUninit (p + 72#64) 16 ∗ ptsToUninit (p + 88#64) 16 ∗
       ptsToUninit (p + 104#64) 16 ∗ ptsToUninit (p + 120#64) 16 ∗ ptsToUninit (p + 136#64) 16 ∗
       ptsToUninit (p + 152#64) 16 ∗ ptsToUninit (p + 168#64) 16 ∗ ptsToUninit (p + 184#64) 16 ∗
       ptsToUninit (p + 200#64) 16 ∗ ptsToUninit (p + 216#64) 16 ∗ ptsToUninit (p + 232#64) 16) := by
  simpa only [uninitSegs, segsSum, BitVec.add_assoc, BitVec.reduceAdd] using
    LibsignalBinary.Proofs.Common.V5Kit.ptsToUninit_eq_segs [8, 8, 8, 8, 16, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16] p (by decide)

private theorem ptsTo_half_split (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs = (ptsTo addr (.own Qp.half) bs ∗ ptsTo addr (.own Qp.half) bs) := by
  change ptsTo addr (.own Qp.full) bs = _; rw [Qp.full_eq_half_add_half, AtomSep.ptsTo_split_own]

private theorem split_otr_lik_ver (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) :
    OutgoingTripleRatchetOwn block ptr .full otr ⊢
      let bs := otr.localIdentityKey.publicKey.bytes.toList
      ptsToU128 (ptr + 88#64) (.own Qp.half) (word128OfBytesLE bs 0) ∗
      ptsToU128 (ptr + 104#64) (.own Qp.half) (word128OfBytesLE (bs.drop 16) 0) ∗
      ptsToU8 (ptr + 192#64) (.own Qp.half) otr.sessionVersion ∗
      ((ptsToU128 (ptr + 88#64) (.own Qp.half) (word128OfBytesLE bs 0) ∗
        ptsToU128 (ptr + 104#64) (.own Qp.half) (word128OfBytesLE (bs.drop 16) 0) ∗
        ptsToU8 (ptr + 192#64) (.own Qp.half) otr.sessionVersion) -∗
       OutgoingTripleRatchetOwn block ptr .full otr) := by
  dsimp only [OutgoingTripleRatchetOwn]
  refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨hbnd, hpad⟩ => ?_
  dsimp only [IdentityKeyAt, LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt]
  have hSplitIk :
      ptsTo (ptr + 88#64) .full otr.localIdentityKey.publicKey.bytes.toList =
      (ptsToU128 (ptr + 88#64) (.own Qp.half) (word128OfBytesLE otr.localIdentityKey.publicKey.bytes.toList 0) ∗
       ptsToU128 (ptr + 104#64) (.own Qp.half) (word128OfBytesLE (otr.localIdentityKey.publicKey.bytes.toList.drop 16) 0)) ∗
      (ptsToU128 (ptr + 88#64) (.own Qp.half) (word128OfBytesLE otr.localIdentityKey.publicKey.bytes.toList 0) ∗
       ptsToU128 (ptr + 104#64) (.own Qp.half) (word128OfBytesLE (otr.localIdentityKey.publicKey.bytes.toList.drop 16) 0)) := by
    rw [ptsTo_half_split (ptr + 88#64) otr.localIdentityKey.publicKey.bytes.toList,
        split_ptsTo_32_u128 (ptr + 88#64) (.own Qp.half) (show otr.localIdentityKey.publicKey.bytes.toList.length = 32 by simp)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hSplitVer :
      ptsToU8 (ptr + 192#64) .full otr.sessionVersion =
      ptsToU8 (ptr + 192#64) (.own Qp.half) otr.sessionVersion ∗
      ptsToU8 (ptr + 192#64) (.own Qp.half) otr.sessionVersion :=
    ptsTo_half_split (ptr + 192#64) [otr.sessionVersion]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ptr + 0x58#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun hikBnd => ?_)
  rw [show ptr + 0x58#64 = ptr + 88#64 by bv_omega,
      show ptr + 0xc0#64 = ptr + 192#64 by bv_omega,
      hSplitIk, hSplitVer]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU128 (ptr + 88#64) (.own Qp.half) (word128OfBytesLE otr.localIdentityKey.publicKey.bytes.toList 0) ∗
    ptsToU128 (ptr + 104#64) (.own Qp.half) (word128OfBytesLE (otr.localIdentityKey.publicKey.bytes.toList.drop 16) 0) ∗
    ptsToU8 (ptr + 192#64) (.own Qp.half) otr.sessionVersion ∗ _) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine pure_sepConj_intro_left ⟨hbnd, hpad⟩ ?_
  refine Entails.trans (pure_sepConj_intro_left hikBnd Entails.rfl) ?_
  sep_perm

private theorem optPreKeyId_as_u64 (p : BitVec 64) (opt : Option (BitVec 32)) :
    OptPreKeyIdAt p .full opt ⊢
      ∃ₛ w : BitVec 64,
        ⌜match opt with
         | none => (w &&& 1#64 == 0#64) = true
         | some id => (w &&& 1#64 == 0#64) = false ∧ (w >>> 32#64).truncate 32 = id⌝ ∗
        ptsToU64 p .full w := by
  refine Entails.trans (RatchetEncrypt5.optPreKeyId_as_u32_pair p opt) ?_
  refine sepExists_elim fun wId => pure_sepConj_elim_left fun hId => ?_
  set disc : BitVec 32 := if opt.isSome then 1#32 else 0#32
  set w : BitVec 64 := word64OfBytesLE (Arm64.leBytes32 disc ++ Arm64.leBytes32 wId) 0
  have hJoin : ptsToU32 p .full disc ∗ ptsToU32 (p + 4#64) .full wId = ptsToU64 p .full w := by
    have hle : Arm64.leBytes64 w = Arm64.leBytes32 disc ++ Arm64.leBytes32 wId := by
      have h := AtomSep.Pure.leBytes64_word64OfBytesLE
        (xs := Arm64.leBytes32 disc ++ Arm64.leBytes32 wId) (off := 0) (by simp)
      simpa [List.drop_zero, List.take_of_length_le (by simp : (Arm64.leBytes32 disc ++ Arm64.leBytes32 wId).length ≤ 8)] using h
    dsimp only [ptsToU64, ptsToU32]
    rw [hle, ptsTo_append (by simp), show BitVec.ofNat 64 (Arm64.leBytes32 disc).length = 4#64 by simp]
  have hwVal : w = disc.zeroExtend 64 ||| (wId.zeroExtend 64 <<< 32) := by
    have hle : Arm64.leBytes64 w = Arm64.leBytes32 disc ++ Arm64.leBytes32 wId := by
      have h := AtomSep.Pure.leBytes64_word64OfBytesLE
        (xs := Arm64.leBytes32 disc ++ Arm64.leBytes32 wId) (off := 0) (by simp)
      simpa [List.drop_zero, List.take_of_length_le (by simp : (Arm64.leBytes32 disc ++ Arm64.leBytes32 wId).length ≤ 8)] using h
    have hle2 : Arm64.leBytes64 (disc.zeroExtend 64 ||| (wId.zeroExtend 64 <<< 32)) =
        Arm64.leBytes32 disc ++ Arm64.leBytes32 wId := by
      dsimp only [Arm64.leBytes64, Arm64.leBytes32]
      simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
      refine ⟨by bv_solve, by bv_solve, by bv_solve, by bv_solve,
              by bv_solve, by bv_solve, by bv_solve, by bv_solve⟩
    have hEq := congrArg (fun bs => word64OfBytesLE bs 0) (hle.trans hle2.symm)
    simpa only [AtomSep.Pure.word64OfBytesLE_leBytes64] using hEq
  rw [hJoin]
  refine Entails.trans ?_ (sepExists_intro _ w)
  refine pure_sepConj_intro_left ?_ Entails.rfl
  cases opt with
  | none =>
    dsimp only [disc, Option.isSome, ↓reduceIte] at hwVal
    rw [hwVal]; bv_solve
  | some id =>
    dsimp only [disc, Option.isSome, ↓reduceIte] at hwVal hId
    subst hId; rw [hwVal]
    exact ⟨by bv_solve, by bv_solve⟩

/-- Unified V5 helper for `Op.call 8 7` (`OutgoingTripleRatchet::encrypt::<Coins>`) dispatching
non-terminating (`stuck`), panicking (`abortPre`), and normal `ok`/`error` outcomes. -/
private theorem wpProgOps_call_otr_encrypt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortPre : SepProp)
    {ab : AllocaId → BitVec 64} (saOpt : Option (List (BitVec 8))) (ao : SepProp) (lap rap : BitVec 64)
    (haddr : LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.OtrValidAddrs m.Block lap rap saOpt ao)
    (ptPtr nextPtr : BitVec 64) (dqPt dqTape : Dfrac) (otr : OutgoingTripleRatchet (List (BitVec 8))) (pt tape : List (BitVec 8))
    (pa sa : Nat) (PostOnly Frame : SepProp) {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    {a0 a1 a2 a3 a4 a5 : ProofLib.V4.VarId}
    (ha0 : ProofLib.V4.envGet env a0 = .int .w64 (ab 0 + 1408#64)) (ha1 : ProofLib.V4.envGet env a1 = .int .w64 (ab 0 + 648#64))
    (ha2 : ProofLib.V4.envGet env a2 = .int .w64 ptPtr) (ha3 : ProofLib.V4.envGet env a3 = .int .w64 (BitVec.ofNat 64 pt.length))
    (ha4 : ProofLib.V4.envGet env a4 = .int .w64 lap) (ha5 : ProofLib.V4.envGet env a5 = .int .w64 rap)
    (hab : (ab 0).toNat + 2944 ≤ 2 ^ 64) (habAl : (ab 0).toNat % 16 = 0)
    (hptLt : pt.length < 2 ^ 30) (hpqrLe : otr.pqrState.length ≤ 300000)
    (hpanDom : sops.otrPqrValid otr.pqrState ∧
      (otr.senderChainKey.index = BitVec.allOnes 32 →
        sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true ∨
        ((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true) ∧
      (pops.allowSampleNttExcuse ∨ sops.spqrSendTerminates otr.pqrState (coinsTapePad tape)))
    (hsendPre : sops.otrSendPre otr pt saOpt (coinsTapePad tape)) (hpa : sops.otrPhys pt.length ≤ pa) (hsa : sops.otrSlots pt.length ≤ sa)
    (hOk : (otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)) = false →
      ∀ pa1 sa1, pa - sops.otrPhys pt.length ≤ pa1 → sa - sops.otrSlots pt.length ≤ sa1 →
      (match sops.otrEncryptEval F K otr pt saOpt (coinsTapePad tape) with
       | .ok (sm, otr') => LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageResultOwn m.Block (ab 0 + 1408#64) .full (.ok (sm, sm.addresses)) ∗ OutgoingTripleRatchetOwn m.Block (ab 0 + 648#64) .full otr'
       | .error err => LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageResultOwn m.Block (ab 0 + 1408#64) .full (.error err) ∗ OutgoingTripleRatchetOwn m.Block (ab 0 + 648#64) .full otr) ∗
      ptsTo ptPtr dqPt pt ∗ ao ∗
      LibsignalBinary.Proofs.Cli.Coins.CoinsState pl dqTape
        (LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.spqrSendNextPtrAfter F K nextPtr otr.pqrState tape)
        (LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.spqrSendTapeAfter F K otr.pqrState tape) ∗
      CliHwStorageInv pl ∗ m.Heap pa1 sa1 ∗ PostOnly ∗ Frame ⊢
      ProofLib.V4.wpOps (progArch arm64V4Arch .erased MidProg.empty (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)) { tlsBase := 0#64 } ab (fun o _ => onExit o) rest env k) :
    let isPan := otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)
    ptsToUninit (ab 0 + 1408#64) 120 ∗ OutgoingTripleRatchetOwn m.Block (ab 0 + 648#64) .full otr ∗
    ptsTo ptPtr dqPt pt ∗ ao ∗ LibsignalBinary.Proofs.Cli.Coins.CoinsState pl dqTape nextPtr tape ∗
    CliHwStorageInv pl ∗ m.Heap pa sa ∗ (if isPan then abortPre else PostOnly) ∗ Frame ⊢
    ProofLib.V4.wpOps (progArch arm64V4Arch .erased MidProg.empty (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)) { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)) { tlsBase := 0#64 } ab (fun o _ => onExit o) (ProofLib.V4.Op.call 8 7 [a0, a1, a2, a3, a4, a5] :: rest) env k := by
  intro isPan
  have ⟨h1408Al, h1408Bnd, _, _⟩ := ab0_off_props hab habAl
  have h648Al : (ab 0 + 648#64).toNat % 8 = 0 := ptr_add_al (k := 8) (by omega) (by decide) (by omega)
  have h648Bnd : (ab 0 + 648#64).toNat + 200 ≤ 2 ^ 64 := ptr_add_bnd (by omega)
  have hMatch : ProofLib.V4.envGetList env [a0, a1, a2, a3, a4, a5] = ([ab 0 + 1408#64, ab 0 + 648#64, ptPtr, BitVec.ofNat 64 pt.length, lap, rap]).map (Val.int .w64) := by
    show [ProofLib.V4.envGet env a0, ProofLib.V4.envGet env a1, ProofLib.V4.envGet env a2, ProofLib.V4.envGet env a3, ProofLib.V4.envGet env a4, ProofLib.V4.envGet env a5] = _
    rw [ha0, ha1, ha2, ha3, ha4, ha5]; rfl
  by_cases hterm : sops.spqrSendTerminates otr.pqrState (coinsTapePad tape)
  · cases hPan : isPan with
    | true =>
      rw [ite_true_eq]
      have hOr : sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true ∨
          (((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true ∧ otr.senderChainKey.index = BitVec.allOnes 32) := by
        dsimp only [isPan] at hPan; rw [Bool.or_eq_true, beq_iff_eq] at hPan
        rcases hPan with hidx | hsp
        · rcases hpanDom.2.1 hidx with h1 | h2
          · exact Or.inl h1
          · exact Or.inr ⟨h2, hidx⟩
        · exact Or.inl hsp
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl
        (encCall_otr_encrypt_panic m F K pops sops abortPre (ab 0) saOpt ao lap rap haddr (ab 0 + 1408#64) (ab 0 + 648#64) ptPtr nextPtr dqPt dqTape otr pt tape pa sa)
        (xs := [ab 0 + 1408#64, ab 0 + 648#64, ptPtr, BitVec.ofNat 64 pt.length, lap, rap]) (F := Frame) hMatch rfl ?_ (pure_sepConj_elim_left False.elim)
      dsimp only [gprPre, regsOfGpr, otrEncryptCoinsPanicSpec]
      apply entails_pure_frame ⟨rfl, rfl, rfl, rfl, rfl, rfl, h1408Al, by omega, h648Al, h648Bnd, hptLt, hpqrLe, hpanDom.1, hterm, hOr, hsendPre, hpa, hsa⟩; sep_frame
    | false =>
      rw [ite_false_eq]
      have hIdxNe : otr.senderChainKey.index ≠ BitVec.allOnes 32 := by dsimp only [isPan] at hPan; intro hEq; rw [hEq, beq_self_eq_true, Bool.true_or] at hPan; cases hPan
      have hNoPan : sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = false := by
        dsimp only [isPan] at hPan; cases hB : sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) with
        | false => rfl | true => rw [hB, Bool.or_true] at hPan; cases hPan
      sep_rw [ptsTo_lt_pow64 ptPtr dqPt pt]; v5_unpack; rename_i hptPow
      have hDupAes : CliHwStorageInv pl ⊢ AtomSep.cpuAes ∗ CliHwStorageInv pl := by
        conv => lhs; dsimp only [CliHwStorageInv, LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures.AesHwStorageInv]; rw [AtomSep.pers_dup AtomSep.cpuAes]
        dsimp only [CliHwStorageInv, LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures.AesHwStorageInv]
        sep_perm
      sep_rw [hDupAes]
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl
        (encCall_otr_encrypt m F K pops sops abortPre (ab 0) saOpt ao lap rap haddr (ab 0 + 1408#64) (ab 0 + 648#64) ptPtr nextPtr dqPt dqTape otr pt tape pa sa)
        (xs := [ab 0 + 1408#64, ab 0 + 648#64, ptPtr, BitVec.ofNat 64 pt.length, lap, rap]) (F := AtomSep.cpuAes ∗ PostOnly ∗ Frame) hMatch rfl ?_ ?_
      · dsimp only [gprPre, regsOfGpr, otrEncryptCoinsSpec]
        apply entails_pure_frame ⟨rfl, rfl, rfl, rfl, rfl, rfl, h1408Al, by omega, h648Al, h648Bnd, hptPow, hptLt, hpqrLe, hpanDom.1, hIdxNe, hterm, hNoPan, hsendPre, hpa, hsa⟩; sep_frame
      · dsimp only [gprPost0, regsOfGpr, otrEncryptCoinsSpec]; v5_unpack; rename_i pa1 sa1 aesSt hP; rcases hP with ⟨hpa1, hsa1, haes⟩
        sep_rw [LibsignalBinary.Proofs.Cli.RatchetDefs.aesHwStorageInv_of_ptsTo haes]
        refine Entails.trans ?_ (hOk hPan pa1 sa1 hpa1 hsa1); dsimp only [CliHwStorageInv]
        cases sops.otrEncryptEval F K otr pt saOpt (coinsTapePad tape) <;> dsimp only <;> sep_perm
  · refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl
      (encCall_otr_encrypt_stuck m F K pops sops abortPre (ab 0) (hpanDom.2.2.resolve_right hterm) ao (ab 0 + 1408#64) (ab 0 + 648#64) ptPtr lap rap nextPtr dqPt dqTape otr pt tape pa sa)
      (xs := [ab 0 + 1408#64, ab 0 + 648#64, ptPtr, BitVec.ofNat 64 pt.length, lap, rap]) (F := (if isPan then abortPre else PostOnly) ∗ Frame) hMatch rfl ?_ (pure_sepConj_elim_left False.elim)
    dsimp only [gprPre, regsOfGpr, otrEncryptCoinsStuckSpec]
    apply entails_pure_frame ⟨rfl, rfl, rfl, rfl, rfl, rfl, h1408Al, by omega, h648Al, h648Bnd, hptLt, hpqrLe, hpanDom.1, hterm, hpa, hsa⟩; sep_frame

private theorem split_ptsTo_36_unack (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 36) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
       ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗
       ptsToU32 (p + 32#64) .full (word32OfBytesLE (bs.drop 32) 0)) := by
  rw [RatchetEncrypt1.split_ptsTo_word128 p (n := 20) hl,
      RatchetEncrypt1.split_ptsTo_word128 (p + 16#64) (n := 4) (by simp [hl]),
      RatchetEncrypt5.split_ptsTo_word32 ((p + 16#64) + 16#64) (n := 0) (by simp [hl])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  have hnil : bs.drop 36 = [] := List.eq_nil_of_length_eq_zero (by simp [hl])
  rw [hnil, AtomSep.ptsTo_nil, AtomSep.sepConj_emp]

private theorem evalOvfPred_subS_zero (a : BitVec 64) :
    ProofLib.V4.evalOvfPred .subS .w64 a 0#64 = false := by
  have h1 := BitVec.le_toInt (x := a); have h2 := BitVec.toInt_lt (x := a)
  simp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits, BitVec.toInt_zero, Int.sub_zero, decide_eq_false_iff_not]; omega

section WaveC
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
  (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortPre : SepProp)
  {ab : AllocaId → BitVec 64} {Q : List Val → SepProp}
  {sretPtr : BitVec 64} {pa sa : Nat} {stackRest remP : SepProp}

/-- `b85 -> b86? -> b87? -> enc_b23`: drop `OptKyberPayloadOwn` at `ab 0 + 2208..2232` and
forward `SignalProtocolError` words into `enc_b23`. -/
private theorem enc_b85
    {prevBuf w1 w2 w3 w2832 : BitVec 64} {q2816 : BitVec 128} {prevCap : Nat}
    {kyberOpt : Option KyberPayload} {optOtr : Option (OutgoingTripleRatchet (List (BitVec 8)))}
    {optSd : Option ProtoSessionData} {bs192 : List (BitVec 8)}
    (hab : (ab 0).toNat + 2944 ≤ 2 ^ 64) (hl192 : bs192.length = 192)
    (hpv63 : prevCap < 2 ^ 63) (hpv24 : 24 * prevCap < 2 ^ 63)
    (hpvNe : prevBuf ≠ 0#64) (hpvBnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64)
    (hstack : ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 272#64) 24 ∗
      ptsToUninit (ab 0 + 296#64) 344 ∗ ptsToUninit (ab 0 + 648#64) 200 ∗
      ptsToUninit (ab 0 + 1129#64) 1 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗
      ptsToUninit (ab 0 + 2208#64) 24 ∗ ptsToUninit (ab 0 + 2512#64) 216 ∗
      ptsToUninit (ab 0 + 2816#64) 24 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToU64 (sretPtr + 8#64) .full w1 ∗
      ptsToU64 (sretPtr + 16#64) .full w2 ∗ ptsToU64 (sretPtr + 24#64) .full w3 ∗
      ptsTo (sretPtr + 32#64) .full (Arm64.leBytes128 q2816 ++ Arm64.leBytes64 w2832 ++ bs192) ∗
      m.Heap pa sa ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    ptsToU64 (ab 0 + 80#64) .full (ab 0 + 296#64) ∗
    OptOtrSlot m.Block ab optOtr ∗ OptSessionStructureOwn m.Block (ab 0 + 296#64) .full optSd ∗
    ptsToU64 (ab 0 + 272#64) .full (BitVec.ofNat 64 prevCap) ∗
    ptsToU64 (ab 0 + 280#64) .full prevBuf ∗ ptsToU64 (ab 0 + 288#64) .full 0#64 ∗
    (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗
    LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (ab 0 + 2208#64) .full kyberOpt ∗
    ptsToU128 (ab 0 + 2816#64) .full q2816 ∗ ptsToU64 (ab 0 + 2832#64) .full w2832 ∗
    m.Heap pa sa ∗ ptsToUninit (ab 0 + 2512#64) 16 ∗ ptsToUninit (ab 0 + 2528#64) 8 ∗
    ptsTo (ab 0 + 2536#64) .full bs192 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗
    ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 85
      [.int .w64 sretPtr, .int .w64 (ab 0 + 2944#64), .int .w64 w2, .int .w64 w3, .int .w64 w1,
       .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64), .int .w64 (ab 0 + 2816#64)] := by
  intro ext; dsimp only [encBlk]
  have hl216 : (Arm64.leBytes128 q2816 ++ Arm64.leBytes64 w2832 ++ bs192).length = 216 := by
    simp [hl192, AtomSep.Pure.leBytes128_length]
  have hJoin2512 := join_u128_u64_bs (ab 0 + 2512#64) q2816 w2832 hl192
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hJoin2512
  cases kyberOpt with
  | none =>
    dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn]
    v5_unpack; rename_i tail16 h16p; have hl16t := h16p.2
    prog_enter; prog_steps_block
    refine' Entails.trans ?_
      (enc_b23 m F K pops sops abortPre (pa := pa) (sa := sa) (optOtr := optOtr) (optSd := optSd)
        (bs216 := Arm64.leBytes128 q2816 ++ Arm64.leBytes64 w2832 ++ bs192)
        hab hl216 hpv63 hpv24 hpvNe hpvBnd ?_ hQ)
    · rw [← hJoin2512]; sep_frame; exact Entails.rfl
    · enc_hstack hstack
  | some kp =>
    dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn,
      LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn]
    v5_unpack; rename_i pad4 kPtr h4p hkp; rcases hkp with ⟨_, hkLt, hkNe, _⟩; have hl4 := h4p.2
    prog_enter; prog_steps_block
    rw [show (kPtr == 0#64) = false by rw [beq_eq_false_iff_ne]; exact hkNe, ite_false_eq]
    prog_enter; prog_steps_block 1
    by_cases hLen0 : kp.ciphertext.length = 0
    · prog_steps_block
      rw [show (BitVec.ofNat 64 kp.ciphertext.length == 0#64) = true by rw [hLen0]; decide, ite_true_eq]
      simp only [hLen0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
      refine' Entails.trans ?_
        (enc_b23 m F K pops sops abortPre (pa := pa) (sa := sa) (optOtr := optOtr) (optSd := optSd)
          (bs216 := Arm64.leBytes128 q2816 ++ Arm64.leBytes64 w2832 ++ bs192)
          hab hl216 hpv63 hpv24 hpvNe hpvBnd ?_ hQ)
      · rw [← hJoin2512]; sep_frame; exact Entails.rfl
      · enc_hstack hstack
    · simp only [hLen0, ↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢ ptsTo kPtr .full kp.ciphertext ∗ _)
        (Entails.trans (bupd_frame_r_of (ptsTo_to_uninit (addr := kPtr) (bs := kp.ciphertext)) _) (elim_bupd_load ?_))
      prog_steps_block
      rw [ofNat64_beq_zero_iff (by omega), show decide (kp.ciphertext.length = 0) = false by simp [hLen0], ite_false_eq]
      prog_enter; prog_steps_block
      apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl
        (encCall_dealloc m F K pops sops abortPre (ab 0) kPtr kp.ciphertext.length pa sa)
        (xs := [kPtr, BitVec.ofNat 64 kp.ciphertext.length, 1#64]) rfl rfl
      · dsimp only [gprPre, regsOfGpr, freeBlockNoRefundSpec]
        apply entails_pure_frame ⟨rfl, hkNe⟩; sep_frame; exact Entails.rfl
      · dsimp only [gprPost0, regsOfGpr, freeBlockNoRefundSpec]; prog_term
        refine' Entails.trans ?_
          (enc_b23 m F K pops sops abortPre (Q := Q) (pa := pa) (sa := sa) (optOtr := optOtr) (optSd := optSd)
            (remP := remP) (bs216 := Arm64.leBytes128 q2816 ++ Arm64.leBytes64 w2832 ++ bs192)
            hab hl216 hpv63 hpv24 hpvNe hpvBnd ?_ hQ)
        · rw [← hJoin2512]; sep_frame; exact Entails.rfl
        · enc_hstack hstack

section WaveCMain
variable {remotePtr sessPtr idPtr : BitVec 64} {dqR dqFs : Dfrac} {tree : FsTree}
  {rName : List (BitVec 8)} {rDev : BitVec 8}
  {chIdOwn chIdPeers chSess : DirChanges} {sd : ProtoSessionData} {remoteIk : IdentityKey}
  (hab : (ab 0).toNat + 2944 ≤ 2 ^ 64) (habAl : (ab 0).toNat % 16 = 0)
  (hsret248 : sretPtr.toNat + 248 ≤ 2 ^ 64) (hid80 : idPtr.toNat + 80 ≤ 2 ^ 64)
  (hremNe : remotePtr ≠ 0#64) (hremAl : remotePtr.toNat % 8 = 0)
  (hrLen : rName.length ≤ 8180) (hchPeersLen : chIdPeers.length ≤ 64) (hchSessLen : chSess.length ≤ 64)
  (hvalidPeers : DirValidRead tree identitiesDirBytes chIdPeers rName)
include hab habAl hsret248 hid80 hremNe hremAl hrLen hchPeersLen hchSessLen hvalidPeers

/-- `b19 -> b82 -> enc_b89` (Err) / `b20 -> enc_b56` (Ok) + `stuck`/`panic`:
non-prekey (`unack = some none`) encryption branch. -/
private theorem enc_b19
    {ptPtr nextPtr : BitVec 64} {dqPt dqTape : Dfrac} {ptext tape : List (BitVec 8)}
    {otr : OutgoingTripleRatchet (List (BitVec 8))} {P1408 : SepProp}
    (hptLt : ptext.length < 2 ^ 30) (hpqrLe : otr.pqrState.length ≤ 300000)
    (hpanDom : encPanDom F K pops sops otr tape)
    (hsendPre : sops.otrSendPre otr ptext none (coinsTapePad tape))
    (hserBnd : ∀ sm otr', sops.otrEncryptEval F K otr ptext none (coinsTapePad tape) = .ok (sm, otr') →
      sops.sessSerBounded [] (some (applyOtrProto otr' sd)))
    (hpa : sops.otrPhys ptext.length + encFinishPhys sops rName.length ≤ pa)
    (hsa : sops.otrSlots ptext.length + encFinishSlots sops rName.length ≤ sa)
    (hP1408 : P1408 ⊢ |==> ptsToUninit (ab 0 + 1408#64) 200)
    (hstack : EncFinishHdrUninit (ab 0) (ab 0 + 848#64) ∗ EncFinishScratch (ab 0) ∗
      ptsToUninit (ab 0 + 176#64) 16 ∗ ptsToUninit (ab 0 + 1408#64) 200 ∗
      ptsToUninit (ab 0 + 2816#64) 24 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : (otr.senderChainKey.index == BitVec.allOnes 32 ||
        sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)) = false →
      ∀ pa2 sa2,
        pa - (sops.otrPhys ptext.length + encFinishPhys sops rName.length) ≤ pa2 →
        sa - (sops.otrSlots ptext.length + encFinishSlots sops rName.length) ≤ sa2 →
      let ev := match sops.otrEncryptEval F K otr ptext none (coinsTapePad tape) with
        | .error _ => HrmEval.err
        | .ok (sm, otr') => ratchetEncFinish sops tree.entries rName rDev chIdOwn chIdPeers chSess [] sd
            (.signal sm sm.addresses) remoteIk otr'
      EncEvalPost pl m.Block sretPtr idPtr sessPtr ev ∗
      ptsTo ptPtr dqPt ptext ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
      LibsignalBinary.Proofs.Cli.Coins.CoinsState pl dqTape
        (LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.spqrSendNextPtrAfter F K nextPtr otr.pqrState tape)
        (LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.spqrSendTapeAfter F K otr.pqrState tape) ∗
      CliHwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2 ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    let isPan := otr.senderChainKey.index == BitVec.allOnes 32 ||
      sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)
    EncFinishHdr pl m.Block (ab 0) remotePtr sessPtr idPtr (ab 0 + 848#64) sd otr ∗
    EncFinishScratch (ab 0) ∗
    ptsToU64 (ab 0 + 176#64) .full ptPtr ∗ ptsToU64 (ab 0 + 184#64) .full (BitVec.ofNat 64 ptext.length) ∗
    IdentityKeyAt (ab 0 + 848#64) .full remoteIk ∗ ptsToUninit (ab 0 + 880#64) 248 ∗
    P1408 ∗ ptsToUninit (ab 0 + 2816#64) 24 ∗
    PeerDirOwn pl m.Block idPtr chIdPeers ∗ SessDirOwn pl m.Block sessPtr chSess ∗
    ptsTo ptPtr dqPt ptext ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
    LibsignalBinary.Proofs.Cli.Coins.CoinsState pl dqTape nextPtr tape ∗
    CliHwStorageInv pl ∗ openatCap ∗ (if isPan then abortPre else fsTreeOwn dqFs tree) ∗
    m.Heap pa sa ∗ ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 19
      [.int .w64 (ab 0 + 648#64), .int .w64 sretPtr, .int .w64 (ab 0 + 88#64),
       .int .w64 (ab 0 + 2944#64), .int .w64 (ab 0 + 1408#64),
       .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
  intro ext isPan; dsimp only [encBlk, EncFinishHdr, EncFinishScratch]
  dsimp only [encFinishPhys, encFinishSlots] at hpa hsa
  prog_enter; prog_steps_block 1
  refine Entails.trans (by sep_perm : _ ⊢ P1408 ∗ _)
    (Entails.trans (bupd_frame_r_of hP1408 _) (elim_bupd_load ?_))
  v5_split_uninit (ab 0 + 1408#64) into [120, 80]
  v5_split_uninit (ab 0 + 2816#64) into [16, 8]
  prog_steps_block
  refine Entails.trans (by sep_perm)
    (wpProgOps_call_otr_encrypt m F K pops sops abortPre none emp 0#64 remotePtr
      (Or.inl ⟨rfl, rfl, rfl⟩) ptPtr nextPtr dqPt dqTape otr ptext tape pa sa
      (fsTreeOwn dqFs tree) _ rfl rfl rfl rfl rfl rfl hab habAl hptLt hpqrLe hpanDom hsendPre
      (by omega) (by omega) fun hNoPan pa1 sa1 hpa1 hsa1 => ?_)
  cases hEval : sops.otrEncryptEval F K otr ptext none (coinsTapePad tape) with
  | error err =>
    dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageResultOwn]
    v5_unpack; rename_i tail64 h64p; have hl64 := h64p.2
    sep_rw [RatchetEncrypt2.speOwn_to_any (ptr := ab 0 + 1408#64 + 8#64) (err := err),
      RatchetEncrypt1.relocHead_speAny m.Block (ab 0 + 1408#64 + 8#64) (sretPtr + 8#64)
        (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
    v5_unpack; rename_i wTag bs40 h40p; have hl40 := h40p.2
    rw [ptsTo_40_to_words (ab 0 + 1408#64 + 8#64 + 8#64) hl40]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps_block
    rw [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide, ite_true_eq]
    v5_split_uninit (ab 0 + 2512#64) into [16, 8, 192]
    prog_enter
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 2536#64) 192 ∗ _)
      (elim_uninit_load (ab 0 + 2536#64) 192 _ fun bs192 hl192 => ?_)
    prog_steps_block
    sep_rw [unpack_empty_prev_vec (ab 0 + 272#64), drop_emp (RatchetEncRoCtx pl)]
    v5_unpack; rename_i prevCap prevBuf hpvAll; rcases hpvAll with ⟨hpv63, hpv24, hpvNe, hpvBnd⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hQ1 := hQ hNoPan pa1 sa1 (by dsimp only [encFinishPhys] at *; omega) (by dsimp only [encFinishSlots] at *; omega)
    rw [hEval] at hQ1
    have hPack := poll_err_pack_ciphertext m.Block sretPtr wTag hsret248 hl40 hl192
    refine' Entails.trans ?_
      (enc_b89 m F K pops sops abortPre (Q := Q) (pa := pa1) (sa := sa1)
        (optOtr := some otr) (optSd := some sd) (bs192 := bs192)
        (remP := ((ptsToU64 (sretPtr + 8#64) .full wTag ∗ ptsTo (sretPtr + 16#64) .full bs40) -∗
            SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full) ∗
          PeerDirOwn pl m.Block idPtr chIdPeers ∗ SessDirOwn pl m.Block sessPtr chSess ∗
          ptsTo ptPtr dqPt ptext ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
          LibsignalBinary.Proofs.Cli.Coins.CoinsState pl dqTape
            (LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.spqrSendNextPtrAfter F K nextPtr otr.pqrState tape)
            (LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.spqrSendTapeAfter F K otr.pqrState tape) ∗
          CliHwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ remP)
        hab hl192 hpv63 hpv24 hpvNe hpvBnd ?_
        (by sep_rw [hPack, encEvalPost_err_intro]; exact Entails.trans (by sep_perm) hQ1))
    · dsimp only [OptOtrSlot, OptSessionStructureOwn, ProofLib.V4.Val.encodeLE,
        ProofLib.V4.Val.as128, ProofLib.V4.Val.as64]
      sep_frame; exact Entails.rfl
    · enc_hstack hstack
  | ok p =>
    rcases p with ⟨sm, otr'⟩
    dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageResultOwn]
    sep_rw [RatchetEncrypt1.relocHead_signalMessage m.Block sm sm.addresses (ab 0 + 1408#64) (ab 0 + 888#64)
      (ptr_add_bnd (by omega))]
    v5_unpack; rename_i wSm0 bs112 hsmp; rcases hsmp with ⟨hwSmCap, hl112⟩
    rw [split_ptsTo_112 (ab 0 + 1408#64 + 8#64) hl112]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps_block
    rw [beq_eq_false_iff_ne.mpr (RatchetEncrypt5.isVecCapWord_add_one_ne_zero hwSmCap), ite_false_eq]
    v5_split_uninit (ab 0 + 880#64) into [8, 120, 120]
    rw [ptsToUninit_120_to_words (ab 0 + 888#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_enter; prog_steps_block 3
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 1008#64) 120 ∗ _)
      (elim_uninit_load (ab 0 + 1008#64) 120 _ fun tail120 hl120 => ?_)
    prog_steps_block 28; prog_pure
    have hRe1416 := (split_ptsTo_112 (ab 0 + 1416#64) hl112).symm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hRe1416
    sep_rw [Entails.of_eq hRe1416]
    have hForget1408 : ptsToU64 (ab 0 + 1408#64) .full wSm0 ∗ ptsTo (ab 0 + 1416#64) .full bs112 ∗
        ptsToUninit (ab 0 + 1528#64) 80 ⊢ |==> ptsToUninit (ab 0 + 1408#64) 200 := by enc_forget_uninit
    refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (bupd_frame_r_of hForget1408 _) (elim_bupd_store ?_))
    prog_steps_block
    have hJoin112 := (split_ptsTo_112 (ab 0 + 888#64 + 8#64) hl112).symm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hJoin112
    have hPackCm : ptsToU64 (ab 0 + 880#64) .full speTagBaseWord ∗ SignalMessageOwn m.Block (ab 0 + 888#64) .full sm sm.addresses ∗ ptsTo (ab 0 + 1008#64) .full tail120 ⊢
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.CiphertextMessageOwn m.Block (ab 0 + 880#64) .full (.signal sm sm.addresses) := by
      dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsTypes.CiphertextMessageOwn]
      refine Entails.trans ?_ (sepExists_intro _ tail120)
      exact pure_sepConj_intro_left ⟨ptr_add_bnd (by omega), hl120⟩ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.as64, ProofLib.V4.Val.asInt]
    sep_rw [Entails.of_eq hJoin112,
      AtomSep.sepImp_mp_symm (ptsToU64 (ab 0 + 888#64) .full wSm0 ∗ ptsTo (ab 0 + 896#64) .full bs112)
        (SignalMessageOwn m.Block (ab 0 + 888#64) .full sm sm.addresses),
      hPackCm]
    refine' Entails.trans ?_
      (enc_b56 m F K pops sops abortPre (Q := Q) (chIdOwn := chIdOwn) (pa := pa1) (sa := sa1)
        (cm := .signal sm sm.addresses)
        (remP := ptsTo ptPtr dqPt ptext ∗
          LibsignalBinary.Proofs.Cli.Coins.CoinsState pl dqTape
            (LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.spqrSendNextPtrAfter F K nextPtr otr.pqrState tape)
            (LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.spqrSendTapeAfter F K otr.pqrState tape) ∗
          CliHwStorageInv pl ∗ remP)
        hab habAl hsret248 hid80 hremNe hremAl hrLen hchPeersLen hchSessLen hvalidPeers
        (hserBnd sm otr' hEval) (by dsimp only [encFinishPhys] at *; omega) (by dsimp only [encFinishSlots] at *; omega) ?_ ?_)
    · dsimp only [EncFinishHdr, EncFinishScratch]; sep_frame; exact Entails.rfl
    · enc_hstack hstack
    · intro pa2 sa2 hpa2 hsa2
      have hQ2 := hQ hNoPan pa2 sa2 (by dsimp only [encFinishPhys] at *; omega) (by dsimp only [encFinishSlots] at *; omega)
      rw [hEval] at hQ2; exact Entails.trans (by sep_perm) hQ2

/-- `b55 -> enc_b56`: copy 248 B `PreKeySignalMessageOwn` from `ab 0 + 1408` to `ab 0 + 880` and jump to `enc_b56`. -/
private theorem enc_b55
    {otr' : OutgoingTripleRatchet (List (BitVec 8))} {pm : CryptoGames.LibsignalSessionApi.PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))} {wPk0 : BitVec 64} {bs240 : List (BitVec 8)}
    (hserBnd : sops.sessSerBounded [] (some (applyOtrProto otr' sd))) (hl240 : bs240.length = 240)
    (hpa : encFinishPhys sops rName.length ≤ pa) (hsa : encFinishSlots sops rName.length ≤ sa)
    (hstack : EncFinishHdrUninit (ab 0) (ab 0 + 848#64) ∗ EncFinishScratch (ab 0) ∗
      ptsToUninit (ab 0 + 1408#64) 248 ∗ ptsToUninit (ab 0 + 2352#64) 24 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : ∀ pa2 sa2 : Nat,
      pa - encFinishPhys sops rName.length ≤ pa2 → sa - encFinishSlots sops rName.length ≤ sa2 →
      EncEvalPost pl m.Block sretPtr idPtr sessPtr
        (ratchetEncFinish sops tree.entries rName rDev chIdOwn chIdPeers chSess [] sd
          (.preKey pm innerAddrs) remoteIk otr') ∗
      CliAddressRef m.Block remotePtr dqR rName rDev ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2 ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    EncFinishHdr pl m.Block (ab 0) remotePtr sessPtr idPtr (ab 0 + 848#64) sd otr' ∗
    EncFinishScratch (ab 0) ∗
    IdentityKeyAt (ab 0 + 848#64) .full remoteIk ∗ ptsToUninit (ab 0 + 880#64) 248 ∗
    ptsToU64 (ab 0 + 1408#64) .full wPk0 ∗ ptsTo (ab 0 + 1416#64) .full bs240 ∗
    ((ptsToU64 (ab 0 + 880#64) .full wPk0 ∗ ptsTo (ab 0 + 888#64) .full bs240) -∗
      LibsignalBinary.Proofs.Cli.ExtDepsTypes.PreKeySignalMessageOwn m.Block (ab 0 + 880#64) .full pm innerAddrs) ∗
    ptsToU128 (ab 0 + 2352#64) .full (word128OfBytesLE (bs240.drop 24) 0) ∗
    ptsToU64 (ab 0 + 2368#64) .full (word64OfBytesLE (bs240.drop 40) 0) ∗
    PeerDirOwn pl m.Block idPtr chIdPeers ∗ SessDirOwn pl m.Block sessPtr chSess ∗
    CliAddressRef m.Block remotePtr dqR rName rDev ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
    m.Heap pa sa ∗ ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 55
      [.int .w64 wPk0, .int .w64 sretPtr, .int .w64 (ab 0 + 88#64),
       .int .w64 (word64OfBytesLE (bs240.drop 8) 0), .int .w64 (ab 0 + 2232#64),
       .int .w64 (word64OfBytesLE (bs240.drop 16) 0), .int .w64 (ab 0 + 1408#64),
       .int .w64 (word64OfBytesLE bs240 0), .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
  intro ext; dsimp only [encBlk, EncFinishHdr, EncFinishScratch]
  rw [split_ptsTo_240_pksm (ab 0 + 1416#64) hl240, ptsToUninit_248_to_words (ab 0 + 880#64)]
  dsimp only [RatchetEncrypt2.Words192At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter; prog_steps_block 53
  have hRe1416 := (split_ptsTo_240_pksm (ab 0 + 1416#64) hl240).symm
  dsimp only [RatchetEncrypt2.Words192At] at hRe1416; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hRe1416
  sep_rw [Entails.of_eq hRe1416]
  have hForget1408 : ptsToU64 (ab 0 + 1408#64) .full wPk0 ∗ ptsTo (ab 0 + 1416#64) .full bs240 ⊢
      |==> (ptsToUninit (ab 0 + 1408#64) 200 ∗ ptsToUninit (ab 0 + 1608#64) 48) := by
    rw [show ptsToUninit (ab 0 + 1408#64) 200 ∗ ptsToUninit (ab 0 + 1608#64) 48 = ptsToUninit (ab 0 + 1408#64) 248 by
      rw [ptsToUninit_add (addr := ab 0 + 1408#64) (m := 200) (n := 48) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]]
    enc_forget_uninit
  refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (bupd_frame_r_of hForget1408 _) (elim_bupd_load ?_))
  prog_steps_block
  have hJoin240 := (split_ptsTo_240_pksm (ab 0 + 888#64) hl240).symm
  dsimp only [RatchetEncrypt2.Words192At] at hJoin240; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hJoin240
  sep_rw [Entails.of_eq hJoin240,
    AtomSep.sepImp_mp_symm (ptsToU64 (ab 0 + 880#64) .full wPk0 ∗ ptsTo (ab 0 + 888#64) .full bs240)
      (LibsignalBinary.Proofs.Cli.ExtDepsTypes.PreKeySignalMessageOwn m.Block (ab 0 + 880#64) .full pm innerAddrs)]
  refine' Entails.trans ?_
    (enc_b56 m F K pops sops abortPre (pa := pa) (sa := sa) (cm := .preKey pm innerAddrs)
      hab habAl hsret248 hid80 hremNe hremAl hrLen hchPeersLen hchSessLen hvalidPeers
      hserBnd hpa hsa ?_ hQ)
  · dsimp only [EncFinishHdr, EncFinishScratch]; sep_frame; exact Entails.rfl
  · enc_hstack hstack

/-- `b54 -> b88 -> enc_b89` (Err) / `enc_b55` (Ok): assemble outgoing stack arg `[ab 0 + 0] := ab 0 + 2232`,
call `PreKeySignalMessage::new` (`sym 15`, `cc 12`, `sretPreAtSp`/`sretPostAtSp`), and dispatch result. -/
private theorem enc_b54
    {otr' : OutgoingTripleRatchet (List (BitVec 8))} {sm : SignalMessage}
    {opkId : Option (BitVec 32)} {wOpkId spkId : BitVec 32}
    {kyberOpt : Option KyberPayload} {bk : PublicKey} {wSm0 : BitVec 64} {bs112 : List (BitVec 8)}
    (hpkBnd : LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.PksmNewBounded kyberOpt sm)
    (hserBnd : sops.sessSerBounded [] (some (applyOtrProto otr' sd)))
    (hwOpk : ∀ id, opkId = some id → wOpkId = id) (hl112 : bs112.length = 112)
    (hpa : pops.callPhys + encFinishPhys sops rName.length ≤ pa)
    (hsa : pops.callSlots + encFinishSlots sops rName.length ≤ sa)
    (hstack : EncFinishHdrUninit (ab 0) (ab 0 + 848#64) ∗ EncFinishScratch (ab 0) ∗
      EncPksmUninit (ab 0) ∗ ptsToUninit (ab 0 + 1408#64) 248 ∗
      ptsToUninit (ab 0 + 2740#64) 32 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : ∀ pa2 sa2 : Nat,
      pa - (pops.callPhys + encFinishPhys sops rName.length) ≤ pa2 →
      sa - (pops.callSlots + encFinishSlots sops rName.length) ≤ sa2 →
      let ev := match pops.pksmBuild otr'.sessionVersion sd.localRegistrationId opkId spkId kyberOpt bk otr'.localIdentityKey sm with
        | .error _ => HrmEval.err
        | .ok pm => ratchetEncFinish sops tree.entries rName rDev chIdOwn chIdPeers chSess [] sd
            (.preKey pm sm.addresses) remoteIk otr'
      EncEvalPost pl m.Block sretPtr idPtr sessPtr ev ∗
      CliAddressRef m.Block remotePtr dqR rName rDev ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2 ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    EncFinishHdr pl m.Block (ab 0) remotePtr sessPtr idPtr (ab 0 + 848#64) sd otr' ∗
    EncFinishScratch (ab 0) ∗
    ptsToUninit (ab 0) 8 ∗ ptsToU32 (ab 0 + 20#64) .full sd.localRegistrationId ∗
    ptsToU32 (ab 0 + 36#64) .full spkId ∗ ptsToU32 (ab 0 + 52#64) .full wOpkId ∗
    IdentityKeyAt (ab 0 + 848#64) .full remoteIk ∗ ptsToUninit (ab 0 + 880#64) 248 ∗
    ptsToU64 (ab 0 + 1408#64) .full wSm0 ∗ ptsTo (ab 0 + 1416#64) .full bs112 ∗
    ((ptsToU64 (ab 0 + 2232#64) .full wSm0 ∗ ptsTo (ab 0 + 2240#64) .full bs112) -∗
      SignalMessageOwn m.Block (ab 0 + 2232#64) .full sm sm.addresses) ∗
    ptsToUninit (ab 0 + 1528#64) 128 ∗
    LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (ab 0 + 2208#64) .full kyberOpt ∗
    ptsToUninit (ab 0 + 2232#64) 120 ∗ ptsToUninit (ab 0 + 2352#64) 24 ∗ ptsToUninit (ab 0 + 2384#64) 24 ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (ab 0 + 2740#64) .full bk ∗
    ptsToUninit (ab 0 + 2784#64) 32 ∗
    ptsToU128 (ab 0 + 2816#64) .full (word128OfBytesLE (bs112.drop 24) 0) ∗
    ptsToU64 (ab 0 + 2832#64) .full (word64OfBytesLE (bs112.drop 40) 0) ∗
    ptsToUninit (ab 0 + 2840#64) 8 ∗
    PeerDirOwn pl m.Block idPtr chIdPeers ∗ SessDirOwn pl m.Block sessPtr chSess ∗
    CliAddressRef m.Block remotePtr dqR rName rDev ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
    m.Heap pa sa ∗ ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 54
      [.int .w64 wSm0, .int .w64 sretPtr, .int .w64 (ab 0 + 88#64),
       .int .w64 (if opkId.isSome then 1#64 else 0#64), .int .w64 (ab 0 + 2944#64),
       .int .w64 (word64OfBytesLE (bs112.drop 8) 0), .int .w64 (ab 0 + 2232#64),
       .int .w64 (word64OfBytesLE (bs112.drop 16) 0), .int .w64 (ab 0 + 1408#64),
       .int .w64 (word64OfBytesLE bs112 0), .int .w64 (ab 0 + 1184#64),
       .int .w64 (ab 0 + 2512#64), .int .w64 (ab 0 + 2816#64)] := by
  intro ext; dsimp only [encBlk, EncFinishHdr, EncFinishScratch]
  dsimp only [encFinishPhys, encFinishSlots] at hpa hsa
  have ⟨h1408Al, _, _, _⟩ := ab0_off_props hab habAl
  have h1408Bnd : (ab 0 + 1408#64).toNat + 248 ≤ 2 ^ 64 := ptr_add_bnd (by omega)
  sep_rw [RatchetEncrypt1.reloc_optKyberPayload m.Block .full kyberOpt (ab 0 + 2208#64) (ab 0 + 2384#64)
      (ptr_add_bnd (by omega)),
    split_otr_lik_ver m.Block (ab 0 + 648#64) otr']
  dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt]
  v5_unpack; rename_i bsK24 hlK24 _
  rw [split_ptsTo_112 (ab 0 + 1416#64) hl112,
      split_ptsTo_24_u128_u64 (ab 0 + 2208#64) .full hlK24,
      split_ptsTo_32_u128 (ab 0 + 2740#64) .full (show bk.bytes.toList.length = 32 by simp),
      ptsToUninit_120_to_words (ab 0 + 2232#64)]
  v5_split_uninit (ab 0 + 2384#64) into [16, 8]
  v5_split_uninit (ab 0 + 2784#64) into [16, 16]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter; prog_steps_block 51
  have hRe1416 := (split_ptsTo_112 (ab 0 + 1416#64) hl112).symm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hRe1416
  sep_rw [Entails.of_eq hRe1416]
  have hForgetPre : ptsToU64 (ab 0 + 1408#64) .full wSm0 ∗ ptsTo (ab 0 + 1416#64) .full bs112 ∗ ptsToUninit (ab 0 + 1528#64) 128 ∗
      ptsToU128 (ab 0 + 2208#64) .full (word128OfBytesLE bsK24 0) ∗ ptsToU64 (ab 0 + 2224#64) .full (word64OfBytesLE (bsK24.drop 16) 0) ∗
      ptsToU128 (ab 0 + 2816#64) .full (word128OfBytesLE (bs112.drop 24) 0) ∗ ptsToU64 (ab 0 + 2832#64) .full (word64OfBytesLE (bs112.drop 40) 0) ∗
      ptsToUninit (ab 0 + 2840#64) 8 ⊢
      |==> (ptsToUninit (ab 0 + 1408#64) 248 ∗ ptsToUninit (ab 0 + 2208#64) 24 ∗ ptsToUninit (ab 0 + 2816#64) 16 ∗ ptsToUninit (ab 0 + 2832#64) 16) := by enc_forget_uninit
  refine Entails.trans (by dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.as64]; sep_frame; exact Entails.rfl)
    (Entails.trans (bupd_frame_r_of hForgetPre _) (elim_bupd_load ?_))
  prog_steps_block
  have hJoinSm := (split_ptsTo_112 (ab 0 + 2240#64) hl112).symm
  have hJoinK := (split_ptsTo_24_u128_u64 (ab 0 + 2384#64) .full hlK24).symm
  have hJoinBk := (split_ptsTo_32_u128 (ab 0 + 2784#64) .full bk.bytes.property).symm
  have hJoinIk := (split_ptsTo_32_u128 (ab 0 + 2816#64) .full otr'.localIdentityKey.publicKey.bytes.property).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hJoinSm hJoinK hJoinBk hJoinIk
  dsimp only [ptsToU128, ptsToU64] at hJoinSm hJoinK hJoinBk hJoinIk
  have hPackBk : ptsTo (ab 0 + 2784#64) .full bk.bytes.val ⊢
      LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (ab 0 + 2784#64) .full bk :=
    pure_sepConj_intro_left (ptr_add_bnd (by omega)) Entails.rfl
  have hPackIk : ptsTo (ab 0 + 2816#64) .full otr'.localIdentityKey.publicKey.bytes.val ⊢
      IdentityKeyAt (ab 0 + 2816#64) .full otr'.localIdentityKey :=
    pure_sepConj_intro_left (ptr_add_bnd (by omega)) Entails.rfl
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.as64, ProofLib.V4.Val.asInt, ↓reduceDIte]
  sep_rw [Entails.of_eq hJoinSm, Entails.of_eq hJoinK, Entails.of_eq hJoinBk, Entails.of_eq hJoinIk]
  have hSmFold : ptsTo (ab 0 + 2232#64) .full (Arm64.leBytes64 wSm0) = ptsToU64 (ab 0 + 2232#64) .full wSm0 := rfl
  sep_rw [Entails.of_eq hSmFold,
    AtomSep.sepImp_mp_symm (ptsToU64 (ab 0 + 2232#64) .full wSm0 ∗ ptsTo (ab 0 + 2240#64) .full bs112)
      (SignalMessageOwn m.Block (ab 0 + 2232#64) .full sm sm.addresses),
    AtomSep.sepImp_mp_symm (ptsTo (ab 0 + 2384#64) .full bsK24)
      (LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (ab 0 + 2384#64) .full kyberOpt),
    AtomSep.sepImp_mp_symm
      (ptsToU128 (ab 0 + 736#64) (.own Qp.half) (word128OfBytesLE otr'.localIdentityKey.publicKey.bytes.toList 0) ∗
       ptsToU128 (ab 0 + 752#64) (.own Qp.half) (word128OfBytesLE (otr'.localIdentityKey.publicKey.bytes.toList.drop 16) 0) ∗
       ptsToU8 (ab 0 + 840#64) (.own Qp.half) otr'.sessionVersion)
      (OutgoingTripleRatchetOwn m.Block (ab 0 + 648#64) .full otr'),
    hPackBk, hPackIk]
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_sret rfl
    (encCall_pksm_new m F K pops sops abortPre (ab 0)
      (ab 0 + 1408#64) (ab 0 + 2384#64) (ab 0 + 2784#64) (ab 0 + 2816#64) (ab 0 + 2232#64) .full .full
      otr'.sessionVersion sd.localRegistrationId opkId spkId kyberOpt bk otr'.localIdentityKey sm sm.addresses pa sa)
    (sretPtr := ab 0 + 1408#64)
    (xs := [otr'.sessionVersion.zeroExtend 64, sd.localRegistrationId.zeroExtend 64,
            ((if opkId.isSome then 1#64 else 0#64).truncate 32).zeroExtend 64,
            wOpkId.zeroExtend 64, spkId.zeroExtend 64, ab 0 + 2384#64, ab 0 + 2784#64, ab 0 + 2816#64])
    rfl rfl
  · dsimp only [RatchetEncrypt5.sretPreAtSp, regsOfGpr, pksmNewSpec]
    have hOpkCond : match (generalizing := false) opkId with
        | none => (((if opkId.isSome then 1#64 else 0#64).truncate 32).zeroExtend 64).truncate 32 = 0#32
        | some id => (((if opkId.isSome then 1#64 else 0#64).truncate 32).zeroExtend 64).truncate 32 = 1#32 ∧
            (wOpkId.zeroExtend 64).truncate 32 = id := by
      cases opkId with
      | none => simp [Option.isSome]
      | some id => simp only [Option.isSome, ↓reduceIte]; exact ⟨by bv_omega, by rw [hwOpk id rfl]; bv_omega⟩
    apply entails_pure_frame ⟨rfl, by bv_omega, by bv_omega, hOpkCond, by bv_omega, rfl, rfl, rfl,
      by omega, h1408Al, h1408Bnd, hpkBnd, by omega, by omega⟩
    sep_frame; exact Entails.rfl
  · dsimp only [RatchetEncrypt5.sretPostAtSp, regsOfGpr, pksmNewSpec]
    v5_unpack; rename_i pa1 sa1 hpa1sa1; rcases hpa1sa1 with ⟨hpa1, hsa1⟩
    v5_split_uninit (ab 0 + 2352#64) into [16, 8]
    cases hPk : pops.pksmBuild otr'.sessionVersion sd.localRegistrationId opkId spkId kyberOpt bk otr'.localIdentityKey sm with
    | error err =>
      refine Entails.trans (by sep_perm : _ ⊢ LibsignalBinary.Proofs.Cli.ExtDepsTypes.PreKeySignalMessageResultOwn m.Block (ab 0 + 1408#64) .full (.error err) ∗ _) ?_
      dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsTypes.PreKeySignalMessageResultOwn]
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun tail192 => ?_
      rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hl192t⟩ => ?_
      sep_rw [RatchetEncrypt2.speOwn_to_any (ptr := ab 0 + 1408#64 + 8#64) (err := err),
        RatchetEncrypt1.relocHead_speAny m.Block (ab 0 + 1408#64 + 8#64) (sretPtr + 8#64) (ptr_add_bnd (by omega))]
      v5_unpack; rename_i wTag bs40 h40p; have hl40 := h40p.2
      rw [ptsTo_40_to_words (ab 0 + 1408#64 + 8#64 + 8#64) hl40]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_steps_block; rw [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide, ite_true_eq]
      v5_split_uninit (ab 0 + 2512#64) into [16, 8, 192]; prog_enter; prog_steps_block 2
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 2536#64) 192 ∗ _) (elim_uninit_load (ab 0 + 2536#64) 192 _ fun bs192 hl192 => ?_)
      prog_steps_block; sep_rw [unpack_empty_prev_vec (ab 0 + 272#64), drop_emp (RatchetEncRoCtx pl)]
      v5_unpack; rename_i prevCap prevBuf hpvAll; rcases hpvAll with ⟨hpv63, hpv24, hpvNe, hpvBnd⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hQ1 := hQ pa1 sa1 (by dsimp only [encFinishPhys] at *; omega) (by dsimp only [encFinishSlots] at *; omega)
      rw [hPk] at hQ1
      have hPack := poll_err_pack_ciphertext m.Block sretPtr wTag hsret248 hl40 hl192
      refine' Entails.trans ?_
        (enc_b89 m F K pops sops abortPre (Q := Q) (sretPtr := sretPtr) (pa := pa1) (sa := sa1)
          (optOtr := some otr') (optSd := some sd) (bs192 := bs192)
          (remP := ((ptsToU64 (sretPtr + 8#64) .full wTag ∗ ptsTo (sretPtr + 16#64) .full bs40) -∗
              SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full) ∗
            PeerDirOwn pl m.Block idPtr chIdPeers ∗ SessDirOwn pl m.Block sessPtr chSess ∗
            CliAddressRef m.Block remotePtr dqR rName rDev ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ remP)
          hab hl192 hpv63 hpv24 hpvNe hpvBnd ?_
          (by sep_rw [hPack, encEvalPost_err_intro]; exact Entails.trans (by sep_perm) hQ1))
      · dsimp only [OptOtrSlot, OptSessionStructureOwn, ProofLib.V4.Val.encodeLE,
          ProofLib.V4.Val.as128, ProofLib.V4.Val.as64]
        sep_frame; exact Entails.rfl
      · enc_hstack hstack
    | ok pm =>
      dsimp only [Except.map, LibsignalBinary.Proofs.Cli.ExtDepsTypes.PreKeySignalMessageResultOwn]
      sep_rw [RatchetEncrypt1.relocHead_pksm m.Block pm sm.addresses (ab 0 + 1408#64) (ab 0 + 880#64)
        (ptr_add_bnd (by omega))]
      v5_unpack; rename_i wPk0 bs240 hpkp; rcases hpkp with ⟨hwPkCap, hl240⟩
      rw [split_ptsTo_240_pksm (ab 0 + 1408#64 + 8#64) hl240]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_steps_block
      rw [beq_eq_false_iff_ne.mpr (RatchetEncrypt5.isVecCapWord_add_one_ne_zero hwPkCap), ite_false_eq]
      have hRej240 := (split_ptsTo_240_pksm (ab 0 + 1416#64) hl240).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hRej240
      refine' Entails.trans ?_
        (enc_b55 m F K pops sops abortPre (Q := Q) (chIdOwn := chIdOwn) (pa := pa1) (sa := sa1)
          (pm := pm) (innerAddrs := sm.addresses) (wPk0 := wPk0) (bs240 := bs240) (remP := remP)
          hab habAl hsret248 hid80 hremNe hremAl hrLen hchPeersLen hchSessLen hvalidPeers
          hserBnd hl240 (by dsimp only [encFinishPhys] at *; omega) (by dsimp only [encFinishSlots] at *; omega) ?_ ?_)
      · sep_rw [Entails.of_eq hRej240]
        dsimp only [EncFinishHdr, EncFinishScratch, ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.as64]
        sep_frame; exact Entails.rfl
      · enc_hstack hstack
      · intro pa2 sa2 hpa2 hsa2
        have hQ2 := hQ pa2 sa2 (by dsimp only [encFinishPhys] at *; omega) (by dsimp only [encFinishSlots] at *; omega)
        rw [hPk] at hQ2; exact Entails.trans (by sep_perm) hQ2

/-- `b53 -> enc_b85` (Err) / `enc_b54` (Ok) + `stuck`/`panic`: materialize `OptKyberPayloadOwn`
via `optMapKyberSpec`, restore `SessionStructureOwn`, encrypt via `otrEncryptCoins*`, and dispatch. -/
private theorem enc_b53
    {ptPtr localPtr nextPtr : BitVec 64} {dqPt dqL dqTape dqCt : Dfrac}
    {ptext lName tape : List (BitVec 8)} {lDev : BitVec 8}
    {otr : OutgoingTripleRatchet (List (BitVec 8))} {opkId : Option (BitVec 32)}
    {wOpkId spkId : BitVec 32} {bk : PublicKey}
    {optSrc : Option (BitVec 32 × BitVec 64 × List (BitVec 8))} {restoreSd : SepProp}
    (hlocNe : localPtr ≠ 0#64) (hptLt : ptext.length < 2 ^ 30) (hpqrLe : otr.pqrState.length ≤ 300000)
    (hpanDom : encPanDom F K pops sops otr tape)
    (hsendPre : sops.otrSendPre otr ptext
      (serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32))
      (coinsTapePad tape))
    (hpostDom : ∀ sm otr', sops.otrEncryptEval F K otr ptext
        (serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32))
        (coinsTapePad tape) = .ok (sm, otr') →
      LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.PksmNewBounded
        (optSrc.map fun (id, _, bs) => ⟨id, bs⟩) sm ∧
      sops.sessSerBounded [] (some (applyOtrProto otr' sd)))
    (hwOpk : ∀ id, opkId = some id → wOpkId = id)
    (hoptSrc : match (generalizing := false) optSrc with
      | none => True
      | some (_, ctPtr, ctBs) => ctPtr ≠ 0#64 ∧ ctPtr.toNat + ctBs.length ≤ 2 ^ 64 ∧
          ctBs.length ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ)
    (hRestore : (match (generalizing := false) optSrc with | none => emp | some (_, ctPtr, ctBs) => ptsTo ctPtr dqCt ctBs) ∗
      restoreSd ⊢ SessionStructureOwn m.Block (ab 0 + 296#64) .full sd)
    (hpa : LibsignalBinary.Proofs.Cli.RatchetDrop1.optMapKyberPhysCost optSrc +
      sops.otrPhys ptext.length + pops.callPhys + encFinishPhys sops rName.length ≤ pa)
    (hsa : LibsignalBinary.Proofs.Cli.RatchetDrop1.optMapKyberSlotsCost optSrc +
      sops.otrSlots ptext.length + pops.callSlots + encFinishSlots sops rName.length ≤ sa)
    (hstack : EncFinishHdrUninit (ab 0) (ab 0 + 848#64) ∗ EncFinishScratch (ab 0) ∗
      EncPksmUninit (ab 0) ∗ ptsToUninit (ab 0 + 176#64) 16 ∗ ptsToUninit (ab 0 + 200#64) 8 ∗
      ptsToUninit (ab 0 + 1408#64) 248 ∗ ptsToUninit (ab 0 + 2740#64) 32 ∗ stackRest ⊢
      |==> ptsToUninit (ab 0) 2944)
    (hQ : (otr.senderChainKey.index == BitVec.allOnes 32 ||
        sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)) = false →
      ∀ pa2 sa2 : Nat,
        pa - (LibsignalBinary.Proofs.Cli.RatchetDrop1.optMapKyberPhysCost optSrc +
          sops.otrPhys ptext.length + pops.callPhys + encFinishPhys sops rName.length) ≤ pa2 →
        sa - (LibsignalBinary.Proofs.Cli.RatchetDrop1.optMapKyberSlotsCost optSrc +
          sops.otrSlots ptext.length + pops.callSlots + encFinishSlots sops rName.length) ≤ sa2 →
      let kyberOpt : Option KyberPayload := optSrc.map fun (id, _, bs) => ⟨id, bs⟩
      let serAddrs := serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32)
      let ev := match sops.otrEncryptEval F K otr ptext serAddrs (coinsTapePad tape) with
        | .error _ => HrmEval.err
        | .ok (sm, otr') =>
          match pops.pksmBuild otr'.sessionVersion sd.localRegistrationId opkId spkId kyberOpt bk otr'.localIdentityKey sm with
          | .error _ => HrmEval.err
          | .ok pm => ratchetEncFinish sops tree.entries rName rDev chIdOwn chIdPeers chSess [] sd
              (.preKey pm sm.addresses) remoteIk otr'
      EncEvalPost pl m.Block sretPtr idPtr sessPtr ev ∗
      EncBaseRes pl m.Block ptPtr remotePtr localPtr dqPt dqR dqL ptext rName lName rDev lDev ∗
      LibsignalBinary.Proofs.Cli.Coins.CoinsState pl dqTape
        (LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.spqrSendNextPtrAfter F K nextPtr otr.pqrState tape)
        (LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.spqrSendTapeAfter F K otr.pqrState tape) ∗
      fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2 ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    let isPan := otr.senderChainKey.index == BitVec.allOnes 32 ||
      sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)
    let kyberPtrOr0 := match (generalizing := false) optSrc with | none => 0#64 | some (_, p, _) => p
    EncFinishHdrNoSd pl m.Block (ab 0) remotePtr sessPtr idPtr (ab 0 + 848#64) otr ∗
    EncFinishScratch (ab 0) ∗
    ptsToUninit (ab 0) 8 ∗ ptsToU32 (ab 0 + 20#64) .full sd.localRegistrationId ∗
    ptsToU32 (ab 0 + 36#64) .full spkId ∗ ptsToU32 (ab 0 + 52#64) .full wOpkId ∗
    ptsToU64 (ab 0 + 176#64) .full ptPtr ∗ ptsToU64 (ab 0 + 184#64) .full (BitVec.ofNat 64 ptext.length) ∗
    ptsToU64 (ab 0 + 200#64) .full localPtr ∗ restoreSd ∗
    (match (generalizing := false) optSrc with
     | none => ptsToUninit (ab 0 + 1408#64) 8 ∗ ptsToUninit (ab 0 + 1424#64) 8
     | some (kid, ctPtr, ctBs) =>
       ptsToU32 (ab 0 + 1408#64) .full kid ∗ ptsToUninit (ab 0 + 1412#64) 4 ∗
       ptsToU64 (ab 0 + 1424#64) .full (BitVec.ofNat 64 ctBs.length) ∗ ptsTo ctPtr dqCt ctBs) ∗
    ptsToUninit (ab 0 + 1416#64) 8 ∗ ptsToUninit (ab 0 + 1432#64) 224 ∗
    IdentityKeyAt (ab 0 + 848#64) .full remoteIk ∗ ptsToUninit (ab 0 + 880#64) 248 ∗
    ptsToUninit (ab 0 + 2208#64) 24 ∗ ptsToUninit (ab 0 + 2232#64) 120 ∗
    ptsToUninit (ab 0 + 2352#64) 24 ∗ ptsToUninit (ab 0 + 2384#64) 24 ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (ab 0 + 2740#64) .full bk ∗
    ptsToUninit (ab 0 + 2784#64) 32 ∗ ptsToUninit (ab 0 + 2816#64) 32 ∗
    PeerDirOwn pl m.Block idPtr chIdPeers ∗ SessDirOwn pl m.Block sessPtr chSess ∗
    EncBaseRes pl m.Block ptPtr remotePtr localPtr dqPt dqR dqL ptext rName lName rDev lDev ∗
    LibsignalBinary.Proofs.Cli.Coins.CoinsState pl dqTape nextPtr tape ∗
    (if isPan then abortPre else fsTreeOwn dqFs tree) ∗
    m.Heap pa sa ∗ ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 53
      [.int .w64 kyberPtrOr0, .int .w64 sretPtr, .int .w64 (ab 0 + 88#64),
       .int .w64 (if opkId.isSome then 1#64 else 0#64), .int .w64 (ab 0 + 2944#64),
       .int .w64 (ab 0 + 2232#64), .int .w64 (ab 0 + 1408#64),
       .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
  intro ext isPan kyberPtrOr0; dsimp only [encBlk, EncFinishHdrNoSd, EncFinishScratch, EncBaseRes]
  dsimp only [encFinishPhys, encFinishSlots] at hpa hsa
  prog_enter; prog_steps_block
  have hSrcPre :
      (match (generalizing := false) optSrc with
       | none => ptsToUninit (ab 0 + 1408#64) 8 ∗ ptsToUninit (ab 0 + 1424#64) 8
       | some (kid, ctPtr, ctBs) =>
         ptsToU32 (ab 0 + 1408#64) .full kid ∗ ptsToUninit (ab 0 + 1412#64) 4 ∗
         ptsToU64 (ab 0 + 1424#64) .full (BitVec.ofNat 64 ctBs.length) ∗ ptsTo ctPtr dqCt ctBs) ∗
      ptsToU64 (ab 0 + 1416#64) .full kyberPtrOr0 ⊢
      LibsignalBinary.Proofs.Cli.RatchetDrop1.OptKyberSrcOwn (ab 0 + 1408#64) .full dqCt optSrc ∗
      (match (generalizing := false) optSrc with
       | none => ptsToUninit (ab 0 + 1408#64) 8 ∗ ptsToUninit (ab 0 + 1424#64) 8
       | some _ => ptsToUninit (ab 0 + 1412#64) 4) := by
    cases optSrc with
    | none =>
      dsimp only [kyberPtrOr0, LibsignalBinary.Proofs.Cli.RatchetDrop1.OptKyberSrcOwn]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    | some tup =>
      rcases tup with ⟨kid, ctPtr, ctBs⟩
      dsimp only [kyberPtrOr0, LibsignalBinary.Proofs.Cli.RatchetDrop1.OptKyberSrcOwn] at hoptSrc ⊢
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hoptSrc Entails.rfl)); sep_perm
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64, ProofLib.V4.Val.asInt, ↓reduceDIte]
  have hFold1416 : ptsTo (ab 0 + 1416#64) .full (Arm64.leBytes64 kyberPtrOr0) =
      ptsToU64 (ab 0 + 1416#64) .full kyberPtrOr0 := rfl
  sep_rw [Entails.of_eq hFold1416, hSrcPre]
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl
    (encCall_opt_map_kyber m F K pops sops abortPre (ab 0) (ab 0 + 2208#64) (ab 0 + 1408#64) .full dqCt optSrc pa sa)
    (xs := [ab 0 + 2208#64, ab 0 + 1408#64]) rfl rfl
  · dsimp only [gprPre, regsOfGpr, optMapKyberSpec]
    apply entails_pure_frame ⟨rfl, rfl, ptr_add_bnd (by omega), by omega, by omega⟩
    sep_frame; exact Entails.rfl
  · intro _
    dsimp only [gprPost1, regsOfGpr, optMapKyberSpec]
    prog_steps_block 1
    have hRestore1408 :
        LibsignalBinary.Proofs.Cli.RatchetDrop1.OptKyberSrcOwn (ab 0 + 1408#64) .full dqCt optSrc ∗
        (match (generalizing := false) optSrc with
         | none => ptsToUninit (ab 0 + 1408#64) 8 ∗ ptsToUninit (ab 0 + 1424#64) 8
         | some _ => ptsToUninit (ab 0 + 1412#64) 4) ∗
        ptsToUninit (ab 0 + 1432#64) 224 ∗ restoreSd ⊢
        |==> (ptsToUninit (ab 0 + 1408#64) 120 ∗ ptsToUninit (ab 0 + 1528#64) 128 ∗
             SessionStructureOwn m.Block (ab 0 + 296#64) .full sd) := by
      dsimp only [LibsignalBinary.Proofs.Cli.RatchetDrop1.OptKyberSrcOwn]
      have h248 : ptsToUninit (ab 0 + 1408#64) 248 =
          ptsToUninit (ab 0 + 1408#64) 120 ∗ ptsToUninit (ab 0 + 1528#64) 128 := by
        rw [ptsToUninit_add (addr := ab 0 + 1408#64) (m := 120) (n := 128) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      cases optSrc with
      | none =>
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; dsimp only at hRestore
        have hFg : ptsToU64 (ab 0 + 1416#64) .full 0#64 ∗ ptsToUninit (ab 0 + 1408#64) 8 ∗
            ptsToUninit (ab 0 + 1424#64) 8 ∗ ptsToUninit (ab 0 + 1432#64) 224 ⊢
            |==> (ptsToUninit (ab 0 + 1408#64) 120 ∗ ptsToUninit (ab 0 + 1528#64) 128) := by
          rw [← h248]; enc_forget_uninit
        sep_rw [hFg, Entails.trans (by rw [AtomSep.emp_sepConj]; exact Entails.rfl) hRestore]
        exact Entails.trans (by sep_perm) (bupd_intro _)
      | some tup =>
        rcases tup with ⟨kid, ctPtr, ctBs⟩
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; dsimp only at hRestore; v5_unpack
        have hFg : ptsToU32 (ab 0 + 1408#64) .full kid ∗ ptsToUninit (ab 0 + 1412#64) 4 ∗
            ptsToU64 (ab 0 + 1416#64) .full ctPtr ∗ ptsToU64 (ab 0 + 1424#64) .full (BitVec.ofNat 64 ctBs.length) ∗
            ptsToUninit (ab 0 + 1432#64) 224 ⊢
            |==> (ptsToUninit (ab 0 + 1408#64) 120 ∗ ptsToUninit (ab 0 + 1528#64) 128) := by
          rw [← h248]; enc_forget_uninit
        sep_rw [hFg, hRestore]
        exact Entails.trans (by sep_perm) (bupd_intro _)
    refine Entails.trans (by sep_frame; exact Entails.rfl)
      (Entails.trans (bupd_frame_r_of hRestore1408 _) (elim_bupd_load ?_))
    prog_steps_block
    sep_rw [LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.cliAddressOwn_to_protocolAddressOwn m.Block remotePtr dqR rName rDev,
      LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.cliAddressOwn_to_protocolAddressOwn m.Block localPtr dqL lName lDev]
    v5_unpack; rename_i lDev32 rDev32 hlDev32 hrDev32
    let serAddrs := serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32)
    have hserEq : serAddrs = serializeProtocolAddresses uuidTryParse lName lDev32 rName rDev32 := by
      dsimp only [serAddrs, serializeProtocolAddresses]; rw [hlDev32, hrDev32]
      dsimp only [BitVec.zeroExtend, BitVec.truncate]
      rw [BitVec.setWidth_setWidth_of_le lDev (by decide), BitVec.setWidth_eq,
          BitVec.setWidth_setWidth_of_le rDev (by decide), BitVec.setWidth_eq]
    have hAddrValid : LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.OtrValidAddrs m.Block localPtr remotePtr serAddrs
        (LibsignalBinary.Proofs.Protocol.DefsLayout.ProtocolAddressOwn m.Block localPtr dqL lName lDev32 ∗
         LibsignalBinary.Proofs.Protocol.DefsLayout.ProtocolAddressOwn m.Block remotePtr dqR rName rDev32) :=
      Or.inr ⟨hlocNe, dqL, dqR, lName, rName, lDev32, rDev32, hserEq, rfl⟩
    v5_split_uninit (ab 0 + 2816#64) into [16, 8, 8]
    refine Entails.trans (by sep_frame; exact Entails.rfl)
      (wpProgOps_call_otr_encrypt m F K pops sops abortPre serAddrs
        (LibsignalBinary.Proofs.Protocol.DefsLayout.ProtocolAddressOwn m.Block localPtr dqL lName lDev32 ∗
         LibsignalBinary.Proofs.Protocol.DefsLayout.ProtocolAddressOwn m.Block remotePtr dqR rName rDev32)
        localPtr remotePtr hAddrValid ptPtr nextPtr dqPt dqTape otr ptext tape
        (pa - LibsignalBinary.Proofs.Cli.RatchetDrop1.optMapKyberPhysCost optSrc)
        (sa - LibsignalBinary.Proofs.Cli.RatchetDrop1.optMapKyberSlotsCost optSrc)
        (fsTreeOwn dqFs tree) _ rfl rfl rfl rfl rfl rfl hab habAl hptLt hpqrLe hpanDom hsendPre
        (by omega) (by omega) fun hNoPan pa1 sa1 hpa1 hsa1 => ?_)
    have hBackR : LibsignalBinary.Proofs.Protocol.DefsLayout.ProtocolAddressOwn m.Block remotePtr dqR rName rDev32 ⊢
        CliAddressOwn m.Block remotePtr dqR rName rDev := by
      rw [← hrDev32]; exact LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.protocolAddressOwn_to_cliAddressOwn m.Block remotePtr dqR rName rDev32
    have hBackL : LibsignalBinary.Proofs.Protocol.DefsLayout.ProtocolAddressOwn m.Block localPtr dqL lName lDev32 ⊢
        CliAddressOwn m.Block localPtr dqL lName lDev := by
      rw [← hlDev32]; exact LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.protocolAddressOwn_to_cliAddressOwn m.Block localPtr dqL lName lDev32
    sep_rw [hBackR, hBackL]
    cases hEval : sops.otrEncryptEval F K otr ptext serAddrs (coinsTapePad tape) with
    | error err =>
      dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageResultOwn]
      v5_unpack; rename_i tail64 h64p; have hl64 := h64p.2
      sep_rw [RatchetEncrypt2.speOwn_to_any (ptr := ab 0 + 1408#64 + 8#64) (err := err),
        RatchetEncrypt1.relocHead_speAny m.Block (ab 0 + 1408#64 + 8#64) (sretPtr + 8#64)
          (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
      v5_unpack; rename_i wTag bs40 h40p; have hl40 := h40p.2
      rw [ptsTo_40_to_words (ab 0 + 1408#64 + 8#64 + 8#64) hl40]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      v5_split_uninit (ab 0 + 2512#64) into [16, 8, 192]
      prog_steps_block 1
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 2536#64) 192 ∗ _)
        (elim_uninit_load (ab 0 + 2536#64) 192 _ fun bs192 hl192 => ?_)
      prog_steps_block; rw [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide, ite_true_eq]
      sep_rw [unpack_empty_prev_vec (ab 0 + 272#64), drop_emp (RatchetEncRoCtx pl)]
      v5_unpack; rename_i prevCap prevBuf hpvAll; rcases hpvAll with ⟨hpv63, hpv24, hpvNe, hpvBnd⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hQ1 := hQ hNoPan pa1 sa1 (by dsimp only [encFinishPhys] at *; omega) (by dsimp only [encFinishSlots] at *; omega)
      dsimp only [EncBaseRes] at hQ1; rw [hEval] at hQ1; dsimp only at hQ1
      have hPack := poll_err_pack_ciphertext m.Block sretPtr wTag hsret248 hl40 hl192
      refine' Entails.trans ?_
        (enc_b85 m F K pops sops abortPre (Q := Q) (sretPtr := sretPtr)
          (q2816 := word128OfBytesLE (bs40.drop 16) 0) (w2832 := word64OfBytesLE (bs40.drop 32) 0)
          (pa := pa1) (sa := sa1) (kyberOpt := optSrc.map fun (id, _, bs) => ⟨id, bs⟩)
          (optOtr := some otr) (optSd := some sd) (bs192 := bs192)
          (remP := ((ptsToU64 (sretPtr + 8#64) .full wTag ∗ ptsTo (sretPtr + 16#64) .full bs40) -∗
              SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full) ∗
            PeerDirOwn pl m.Block idPtr chIdPeers ∗ SessDirOwn pl m.Block sessPtr chSess ∗
            ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
            CliAddressOwn m.Block localPtr dqL lName lDev ∗
            LibsignalBinary.Proofs.Cli.Coins.CoinsState pl dqTape
              (LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.spqrSendNextPtrAfter F K nextPtr otr.pqrState tape)
              (LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.spqrSendTapeAfter F K otr.pqrState tape) ∗
            CliHwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ remP)
          hab hl192 hpv63 hpv24 hpvNe hpvBnd ?_
          (by sep_rw [hPack, encEvalPost_err_intro]; exact Entails.trans (by sep_perm) hQ1))
      · dsimp only [OptOtrSlot, OptSessionStructureOwn, ProofLib.V4.Val.encodeLE,
          ProofLib.V4.Val.as128, ProofLib.V4.Val.as64]
        sep_frame; exact Entails.rfl
      · enc_hstack hstack
    | ok p =>
      rcases p with ⟨sm, otr'⟩
      dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageResultOwn]
      sep_rw [RatchetEncrypt1.relocHead_signalMessage m.Block sm sm.addresses (ab 0 + 1408#64) (ab 0 + 2232#64)
        (ptr_add_bnd (by omega))]
      v5_unpack; rename_i wSm0 bs112 hsmp; rcases hsmp with ⟨hwSmCap, hl112⟩
      rw [split_ptsTo_112 (ab 0 + 1408#64 + 8#64) hl112]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_steps_block
      rw [beq_eq_false_iff_ne.mpr (RatchetEncrypt5.isVecCapWord_add_one_ne_zero hwSmCap), ite_false_eq]
      have hRej112 := (split_ptsTo_112 (ab 0 + 1416#64) hl112).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hRej112
      sep_rw [cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev]
      have ⟨hpkBnd, hserBnd⟩ := hpostDom sm otr' hEval
      refine' Entails.trans ?_
        (enc_b54 m F K pops sops abortPre (Q := Q) (chIdOwn := chIdOwn) (pa := pa1) (sa := sa1)
          (sm := sm) (otr' := otr') (opkId := opkId) (wOpkId := wOpkId) (spkId := spkId)
          (kyberOpt := optSrc.map fun (id, _, bs) => ⟨id, bs⟩) (bk := bk) (wSm0 := wSm0) (bs112 := bs112)
          (remP := (CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev) ∗
            ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
            LibsignalBinary.Proofs.Cli.Coins.CoinsState pl dqTape
              (LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.spqrSendNextPtrAfter F K nextPtr otr.pqrState tape)
              (LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.spqrSendTapeAfter F K otr.pqrState tape) ∗
            CliHwStorageInv pl ∗ remP)
          hab habAl hsret248 hid80 hremNe hremAl hrLen hchPeersLen hchSessLen hvalidPeers
          hpkBnd hserBnd hwOpk hl112
          (by dsimp only [encFinishPhys] at *; omega) (by dsimp only [encFinishSlots] at *; omega) ?_ ?_)
      · sep_rw [Entails.of_eq hRej112]
        dsimp only [EncFinishHdr, EncFinishScratch, ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.as64]
        sep_frame; exact Entails.rfl
      · enc_hstack hstack
      · intro pa2 sa2 hpa2 hsa2
        have hQ2 := hQ hNoPan pa2 sa2 (by dsimp only [encFinishPhys] at *; omega) (by dsimp only [encFinishSlots] at *; omega)
        dsimp only [EncBaseRes] at hQ2; rw [hEval] at hQ2; dsimp only at hQ2
        sep_rw [AtomSep.sepImp_mp_symm (CliAddressRef m.Block remotePtr dqR rName rDev)
          (CliAddressOwn m.Block remotePtr dqR rName rDev)]
        exact Entails.trans (by sep_perm) hQ2

set_option maxHeartbeats 400000 in
/-- `b44 -> b48 -> b50..b52 -> enc_b53`: timestamp non-expiry check (`now = UNIX_EPOCH`),
load `sd.localRegistrationId` via half-permission split, build `OptKyberSrcOwn`, and call `enc_b53`. -/
private theorem enc_b44
    {ptPtr localPtr nextPtr : BitVec 64} {dqPt dqL dqTape dqCt : Dfrac}
    {ptext lName tape : List (BitVec 8)} {lDev : BitVec 8}
    {otr : OutgoingTripleRatchet (List (BitVec 8))} {opkId kpkId : Option (BitVec 32)}
    {wOpkId spkId tvNsec : BitVec 32} {kpkWord tvSec : BitVec 64} {bk : PublicKey}
    {padTs4 padEnd4 : List (BitVec 8)} {kyberCtSlice : Option (BitVec 64 × List (BitVec 8))}
    {restoreSdHalf P1408 : SepProp}
    (hlocNe : localPtr ≠ 0#64) (hptLt : ptext.length < 2 ^ 30) (hpqrLe : otr.pqrState.length ≤ 300000)
    (hpanDom : encPanDom F K pops sops otr tape)
    (hsendPre : sops.otrSendPre otr ptext
      (serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32))
      (coinsTapePad tape))
    (hpostDom : ∀ sm otr', sops.otrEncryptEval F K otr ptext
        (serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32))
        (coinsTapePad tape) = .ok (sm, otr') →
      LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.PksmNewBounded
        (match (generalizing := false) kpkId, kyberCtSlice with | some id, some (_, bs) => some ⟨id, bs⟩ | _, _ => none) sm ∧
      sops.sessSerBounded [] (some (applyOtrProto otr' sd)))
    (hwOpk : ∀ id, opkId = some id → wOpkId = id)
    (hkpkW : match (generalizing := false) kpkId with
      | none => (kpkWord &&& 1#64 == 0#64) = true
      | some id => (kpkWord &&& 1#64 == 0#64) = false ∧ (kpkWord >>> 32#64).truncate 32 = id)
    (hts0 : 0 ≤ tvSec.toInt) (htsLt : tvSec.toInt + 2592000 < 2 ^ 63) (hnsec : tvNsec.toNat < 1000000000)
    (hpadTs : padTs4.length = 4) (hpadEnd : padEnd4.length = 4)
    (hctBnd : match (generalizing := false) kyberCtSlice with
      | none => True
      | some (ctPtr, ctBs) => ctPtr ≠ 0#64 ∧ ctPtr.toNat + ctBs.length ≤ 2 ^ 64 ∧
          ctBs.length ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ)
    (hRestore : (match (generalizing := false) kyberCtSlice with | none => emp | some (ctPtr, ctBs) => ptsTo ctPtr dqCt ctBs) ∗
      ptsToU32 (ab 0 + 296#64 + 0x154#64) (.own Qp.half) sd.localRegistrationId ∗
      restoreSdHalf ⊢ SessionStructureOwn m.Block (ab 0 + 296#64) .full sd)
    (hpa : (match (generalizing := false) kpkId, kyberCtSlice with
        | some _, some (_, bs) => if bs.length = 0 then 0 else mallocPhysCost bs.length
        | _, _ => 0) +
      sops.otrPhys ptext.length + pops.callPhys + encFinishPhys sops rName.length ≤ pa)
    (hsa : (match (generalizing := false) kpkId, kyberCtSlice with
        | some _, some (_, bs) => if bs.length = 0 then 0 else mallocSlotsCost bs.length
        | _, _ => 0) +
      sops.otrSlots ptext.length + pops.callSlots + encFinishSlots sops rName.length ≤ sa)
    (hP1408 : P1408 ⊢ |==> (ptsToUninit (ab 0 + 1408#64) 24 ∗ ptsToUninit (ab 0 + 1432#64) 40))
    (hstack : EncFinishHdrUninit (ab 0) (ab 0 + 848#64) ∗ EncFinishScratch (ab 0) ∗
      EncPksmUninit (ab 0) ∗ ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
      ptsToUninit (ab 0 + 72#64) 8 ∗ ptsToUninit (ab 0 + 176#64) 16 ∗ ptsToUninit (ab 0 + 200#64) 8 ∗
      ptsToUninit (ab 0 + 240#64) 12 ∗ ptsToUninit (ab 0 + 1408#64) 248 ∗
      ptsToUninit (ab 0 + 2160#64) 36 ∗ ptsToUninit (ab 0 + 2200#64) 8 ∗
      ptsToUninit (ab 0 + 2736#64) 36 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : (otr.senderChainKey.index == BitVec.allOnes 32 ||
        sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)) = false →
      ∀ pa2 sa2 : Nat,
        pa - ((match (generalizing := false) kpkId, kyberCtSlice with
            | some _, some (_, bs) => if bs.length = 0 then 0 else mallocPhysCost bs.length
            | _, _ => 0) +
          sops.otrPhys ptext.length + pops.callPhys + encFinishPhys sops rName.length) ≤ pa2 →
        sa - ((match (generalizing := false) kpkId, kyberCtSlice with
            | some _, some (_, bs) => if bs.length = 0 then 0 else mallocSlotsCost bs.length
            | _, _ => 0) +
          sops.otrSlots ptext.length + pops.callSlots + encFinishSlots sops rName.length) ≤ sa2 →
      let kyberOpt : Option KyberPayload :=
        match (generalizing := false) kpkId, kyberCtSlice with | some id, some (_, bs) => some ⟨id, bs⟩ | _, _ => none
      let serAddrs := serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32)
      let ev := match sops.otrEncryptEval F K otr ptext serAddrs (coinsTapePad tape) with
        | .error _ => HrmEval.err
        | .ok (sm, otr') =>
          match pops.pksmBuild otr'.sessionVersion sd.localRegistrationId opkId spkId kyberOpt bk otr'.localIdentityKey sm with
          | .error _ => HrmEval.err
          | .ok pm => ratchetEncFinish sops tree.entries rName rDev chIdOwn chIdPeers chSess [] sd
              (.preKey pm sm.addresses) remoteIk otr'
      EncEvalPost pl m.Block sretPtr idPtr sessPtr ev ∗
      EncBaseRes pl m.Block ptPtr remotePtr localPtr dqPt dqR dqL ptext rName lName rDev lDev ∗
      LibsignalBinary.Proofs.Cli.Coins.CoinsState pl dqTape
        (LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.spqrSendNextPtrAfter F K nextPtr otr.pqrState tape)
        (LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.spqrSendTapeAfter F K otr.pqrState tape) ∗
      fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2 ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    let isPan := otr.senderChainKey.index == BitVec.allOnes 32 ||
      sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)
    EncFinishHdrNoSd pl m.Block (ab 0) remotePtr sessPtr idPtr (ab 0 + 848#64) otr ∗
    EncFinishScratch (ab 0) ∗
    ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 20#64) 4 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
    ptsToUninit (ab 0 + 36#64) 4 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 52#64) 4 ∗
    ptsToU64 (ab 0 + 72#64) .full (ab 0 + 192#64) ∗
    ptsToU64 (ab 0 + 176#64) .full ptPtr ∗ ptsToU64 (ab 0 + 184#64) .full (BitVec.ofNat 64 ptext.length) ∗
    ptsToU64 (ab 0 + 200#64) .full localPtr ∗
    ptsToU64 (ab 0 + 240#64) .full 0#64 ∗ ptsToU32 (ab 0 + 248#64) .full 0#32 ∗
    ptsToU32 (ab 0 + 296#64 + 0x154#64) (.own Qp.half) sd.localRegistrationId ∗ restoreSdHalf ∗
    IdentityKeyAt (ab 0 + 848#64) .full remoteIk ∗ ptsToUninit (ab 0 + 880#64) 248 ∗
    P1408 ∗
    (match (generalizing := false) kyberCtSlice with
     | none => ∃ₛ tail8 : List (BitVec 8), ⌜tail8.length = 8⌝ ∗
         ptsToU64 (ab 0 + 1472#64) .full 0#64 ∗ ptsTo (ab 0 + 1480#64) .full tail8
     | some (ctPtr, ctBs) =>
         ptsToU64 (ab 0 + 1472#64) .full ctPtr ∗
         ptsToU64 (ab 0 + 1480#64) .full (BitVec.ofNat 64 ctBs.length) ∗ ptsTo ctPtr dqCt ctBs) ∗
    ptsToU32 (ab 0 + 1488#64) .full spkId ∗ ptsTo (ab 0 + 1492#64) .full padEnd4 ∗
    ptsToUninit (ab 0 + 1496#64) 160 ∗
    ptsTo (ab 0 + 2160#64) .full (padTs4 ++ bk.bytes.toList) ∗ ptsToUninit (ab 0 + 2200#64) 8 ∗
    ptsToUninit (ab 0 + 2208#64) 24 ∗ ptsToUninit (ab 0 + 2232#64) 120 ∗
    ptsToUninit (ab 0 + 2352#64) 24 ∗ ptsToUninit (ab 0 + 2384#64) 24 ∗
    ptsToUninit (ab 0 + 2736#64) 36 ∗ ptsToUninit (ab 0 + 2784#64) 32 ∗ ptsToUninit (ab 0 + 2816#64) 32 ∗
    PeerDirOwn pl m.Block idPtr chIdPeers ∗ SessDirOwn pl m.Block sessPtr chSess ∗
    EncBaseRes pl m.Block ptPtr remotePtr localPtr dqPt dqR dqL ptext rName lName rDev lDev ∗
    LibsignalBinary.Proofs.Cli.Coins.CoinsState pl dqTape nextPtr tape ∗
    (if isPan then abortPre else fsTreeOwn dqFs tree) ∗
    m.Heap pa sa ∗ ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 44
      [.int .w64 sretPtr, .int .w64 (ab 0 + 88#64),
       .int .w64 (if opkId.isSome then 1#64 else 0#64), .int .w64 (ab 0 + 2944#64),
       .int .w64 (tvNsec.zeroExtend 64), .int .w64 (ab 0 + 2232#64),
       .int .w64 (ab 0 + 1408#64), .int .w64 tvSec,
       .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64),
       .int .w64 (wOpkId.zeroExtend 64), .int .w64 kpkWord] := by
  intro ext isPan; dsimp only [encBlk, EncFinishHdrNoSd, EncFinishScratch]
  have hl36 : (padTs4 ++ bk.bytes.toList).length = 36 := by simp [hpadTs]
  have ⟨h1408Al, h1408Bnd, h1408Ne, _⟩ := ab0_off_props hab habAl
  have hCtUnpack :
      (match (generalizing := false) kyberCtSlice with
       | none => ∃ₛ tail8 : List (BitVec 8), ⌜tail8.length = 8⌝ ∗
           ptsToU64 (ab 0 + 1472#64) .full 0#64 ∗ ptsTo (ab 0 + 1480#64) .full tail8
       | some (ctPtr, ctBs) =>
           ptsToU64 (ab 0 + 1472#64) .full ctPtr ∗
           ptsToU64 (ab 0 + 1480#64) .full (BitVec.ofNat 64 ctBs.length) ∗
           ptsTo ctPtr dqCt ctBs) ⊢
      ∃ₛ ctLenW : BitVec 64,
        ⌜match (generalizing := false) kyberCtSlice with | none => True | some (_, bs) => ctLenW = BitVec.ofNat 64 bs.length⌝ ∗
        ptsToU64 (ab 0 + 1472#64) .full (match (generalizing := false) kyberCtSlice with | none => 0#64 | some (p, _) => p) ∗
        ptsToU64 (ab 0 + 1480#64) .full ctLenW ∗
        (match (generalizing := false) kyberCtSlice with | none => emp | some (p, bs) => ptsTo p dqCt bs) := by
    cases kyberCtSlice with
    | none =>
      refine sepExists_elim fun tail8 => pure_sepConj_elim_left fun hl8 => ?_
      rw [RatchetEncrypt5.ptsTo_eq_u64 (ab 0 + 1480#64) hl8]
      refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE tail8 0))
      exact pure_sepConj_intro_left trivial (by simp only [AtomSep.sepConj_emp]; exact Entails.rfl)
    | some tup =>
      rcases tup with ⟨ctPtr, ctBs⟩; refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 ctBs.length))
      exact pure_sepConj_intro_left rfl Entails.rfl
  sep_rw [hCtUnpack]; v5_unpack; rename_i ctLenW hctLenW
  rw [split_ptsTo_36_unack (ab 0 + 2160#64) hl36]
  v5_split_uninit (ab 0 + 2736#64) into [16, 16, 4]
  v5_split_uninit (ab 0 + 2816#64) into [8, 4, 20]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter; prog_steps_block 1
  refine Entails.trans (by sep_perm : _ ⊢ P1408 ∗ _)
    (Entails.trans (bupd_frame_r_of hP1408 _) (elim_bupd_load ?_))
  prog_steps_block
  have hTsWf : (TimespecVal.mk tvSec tvNsec).WellFormed := hnsec
  have hEpWf : (TimespecVal.mk 0#64 0#32).WellFormed := by show (0#32 : BitVec 32).toNat < 1000000000; decide
  have hTsGe : (TimespecVal.mk tvSec tvNsec).Ge ⟨0#64, 0#32⟩ := by
    dsimp only [TimespecVal.Ge]
    by_cases h0 : tvSec.toInt = 0
    · exact Or.inr ⟨BitVec.eq_of_toInt_eq (by simpa [show (0#64 : BitVec 64).toInt = 0 by decide] using h0), Nat.zero_le _⟩
    · exact Or.inl (by simp only [show (0#64 : BitVec 64).toInt = 0 by decide]; omega)
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_sret rfl
    (encCall_dur_since m F K pops sops abortPre (ab 0) (ab 0 + 2816#64) (ab 0 + 1408#64) .full
      ⟨tvSec, tvNsec⟩ ⟨0#64, 0#32⟩)
    (sretPtr := ab 0 + 1408#64) (xs := [ab 0 + 2816#64, 0#64, 0#64]) rfl rfl
  · dsimp only [sretPre, regsOfGpr, durationSinceOkSpec, LibsignalBinary.Proofs.Runtime.Defs.TimespecMemOwn]
    apply entails_pure_frame ⟨rfl, rfl, by decide, rfl,
      ptr_add_ne_zero (by decide) (by omega), ptr_add_al (k := 8) (by omega) (by decide) (by omega),
      ptr_add_bnd (by omega), h1408Ne, h1408Al, by omega, hTsWf, hEpWf, hTsGe,
      by simp only [show (0#64 : BitVec 64).toInt = 0 by decide]; omega⟩
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64, ProofLib.V4.Val.as128, ProofLib.V4.Val.asInt]
    simp only [↓reduceDIte, BitVec.add_assoc, BitVec.reduceAdd]
    sep_frame; exact Entails.rfl
  · dsimp only [sretPost, regsOfGpr, durationSinceOkSpec,
      LibsignalBinary.Proofs.Runtime.Defs.TimespecMemOwn,
      LibsignalBinary.Proofs.Runtime.Defs.DurationResultOwn]
    have hSubEq : LibsignalBinary.Proofs.Runtime.Defs.subTimespecDiff ⟨tvSec, tvNsec⟩ ⟨0#64, 0#32⟩ = (tvSec, tvNsec) := by
      dsimp only [LibsignalBinary.Proofs.Runtime.Defs.subTimespecDiff]
      simp only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.zero_le, ↓reduceIte, Nat.sub_zero, show (0#64 : BitVec 64).toInt = 0 by decide, Int.sub_zero]
      refine Prod.ext (BitVec.eq_of_toNat_eq ?_) (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]))
      have hSecLt : tvSec.toNat < 2 ^ 63 := by rw [BitVec.toInt_eq_toNat_cond] at hts0; split at hts0 <;> omega
      rw [BitVec.toNat_ofNat, BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega : 2 * tvSec.toNat < 2 ^ 64)]
      simp only [Int.toNat_natCast, Nat.mod_eq_of_lt (by omega : tvSec.toNat < 2 ^ 64)]
    have hSplit0 : ptsToU64 (ab 0 + 1408#64) .full 0#64 = ptsToU32 (ab 0 + 1408#64) .full 0#32 ∗ ptsToU32 (ab 0 + 1412#64) .full 0#32 := by
      simpa only [ptsToU64, ptsToU32, show Arm64.leBytes32 0#32 ++ Arm64.leBytes32 0#32 = Arm64.leBytes64 0#64 by decide,
        show (Arm64.leBytes32 0#32).length = 4 by decide, BitVec.add_assoc, BitVec.reduceAdd] using
        ptsTo_append (addr := ab 0 + 1408#64) (dq := .full) (bs1 := Arm64.leBytes32 0#32) (bs2 := Arm64.leBytes32 0#32) (by decide)
    rw [hSubEq, hSplit0]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps_block
    apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr2 rfl (encCall_sys_add m F K pops sops abortPre (ab 0) ⟨tvSec, tvNsec⟩ 2592000#64 0#32)
      (xs := [tvSec, tvNsec.zeroExtend 64, 2592000#64, 0#64, (progArch arm64V4Arch .erased MidProg.empty (ext : arm64V4Arch.EnvCtx) {} (fun o _ => onExit o)).symAddr (ext : arm64V4Arch.EnvCtx) 12]) rfl rfl
    · dsimp only [gprPre, regsOfGpr, systemTimeAddSpec]
      have hPure : tvSec = tvSec ∧ (tvNsec.zeroExtend 64).truncate 32 = tvNsec ∧ (2592000#64 : BitVec 64) = 2592000#64 ∧
          (0#64 : BitVec 64).truncate 32 = 0#32 ∧ (TimespecVal.mk tvSec tvNsec).WellFormed ∧ (0#32 : BitVec 32).toNat < 1000000000 ∧
          (2592000#64 : BitVec 64).toNat < 2 ^ 63 ∧
          tvSec.toInt + ↑(2592000#64 : BitVec 64).toNat + (if tvNsec.toNat + (0#32 : BitVec 32).toNat < 1000000000 then (0 : Int) else 1) < 2 ^ 63 := by
        refine ⟨rfl, by bv_omega, rfl, by decide, hTsWf, by decide, by decide, ?_⟩
        simp only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero, hnsec, ↓reduceIte, show (2592000#64 : BitVec 64).toNat = 2592000 from rfl]; omega
      refine Entails.trans (pure_sepConj_intro_left hPure Entails.rfl) ?_; sep_frame; exact Entails.rfl
    · intro r90 r91
      dsimp only [gprPost2, regsOfGpr, systemTimeAddSpec, LibsignalBinary.Proofs.Runtime.Defs.systemTimeAddPure]
      refine pure_sepConj_elim_left fun ⟨hr90, _⟩ => ?_
      simp only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero, hnsec, ↓reduceIte] at hr90; subst hr90
      prog_steps_block
      have ⟨hSlt, hNe0⟩ := RatchetEncrypt5.add_2592000_pos hts0 htsLt
      rw [show (tvSec + 2592000#64 == 0#64) = false by rw [beq_eq_false_iff_ne]; exact hNe0,
          hSlt, evalOvfPred_subS_zero]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Bool.not_false]
      rw [show (((0#32 : BitVec 32).zeroExtend 64 &&& 1#64) == 0#64) = true by decide, ite_true_eq]
      sep_rw [ro_maxLog_symAddr m F K pops sops abortPre (ab 0)]
      prog_enter; prog_steps_block 1
      have hForget48 :
          ptsToU32 (ab 0 + 1408#64) .full 0#32 ∗ ptsToU32 (ab 0 + 1412#64) .full 0#32 ∗
          ptsToU64 (ab 0 + 1416#64) .full tvSec ∗ ptsToU32 (ab 0 + 1424#64) .full tvNsec ∗
          ptsToUninit (ab 0 + 1428#64) 4 ∗ ptsToUninit (ab 0 + 1432#64) 40 ∗
          ptsToU64 (ab 0 + 1472#64) .full (match (generalizing := false) kyberCtSlice with | none => 0#64 | some (p, _) => p) ∗
          ptsToU64 (ab 0 + 1480#64) .full ctLenW ∗
          ptsToU32 (ab 0 + 1488#64) .full spkId ∗ ptsTo (ab 0 + 1492#64) .full padEnd4 ∗
          ptsToUninit (ab 0 + 1496#64) 160 ∗
          ptsToU64 (ab 0 + 2816#64) .full tvSec ∗ ptsToU32 (ab 0 + 2824#64) .full tvNsec ∗
          ptsToUninit (ab 0 + 2828#64) 20 ⊢
          |==> (ptsToUninit (ab 0 + 1408#64) 8 ∗ ptsToUninit (ab 0 + 1416#64) 8 ∗
                ptsToUninit (ab 0 + 1424#64) 8 ∗ ptsToUninit (ab 0 + 1432#64) 224 ∗
                ptsToUninit (ab 0 + 2816#64) 32) := by enc_forget_uninit
      refine Entails.trans (by sep_frame; exact Entails.rfl)
        (Entails.trans (bupd_frame_r_of hForget48 _) (elim_bupd_load ?_))
      prog_steps_block
      sep_rw [drop_maxLog_symAddr m F K pops sops abortPre (ab 0)]
      have hSplitBk :
          ptsToU128 (ab 0 + 2736#64) .full (word128OfBytesLE (padTs4 ++ bk.bytes.toList) 0) ∗
          ptsToU128 (ab 0 + 2752#64) .full (word128OfBytesLE ((padTs4 ++ bk.bytes.toList).drop 16) 0) ∗
          ptsToU32 (ab 0 + 2768#64) .full (word32OfBytesLE ((padTs4 ++ bk.bytes.toList).drop 32) 0) ⊢
          ptsTo (ab 0 + 2736#64) .full padTs4 ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (ab 0 + 2740#64) .full bk := by
        have hRej := (split_ptsTo_36_unack (ab 0 + 2736#64) hl36).symm
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hRej
        rw [hRej, ptsTo_append (by simp [hpadTs]), show BitVec.ofNat 64 padTs4.length = 4#64 by simp [hpadTs]]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        exact sepConj_mono_right _ (pure_sepConj_intro_left (ptr_add_bnd (by omega)) Entails.rfl)
      sep_rw [hSplitBk]; prog_enter; prog_steps_block
      have hGo53 : ∀ (optSrc : Option (BitVec 32 × BitVec 64 × List (BitVec 8))) (restoreSd : SepProp),
          (optSrc.map fun (id, _, bs) => ({ preKeyId := id, ciphertext := bs } : KyberPayload)) =
            (match (generalizing := false) kpkId, kyberCtSlice with | some id, some (_, bs) => some ⟨id, bs⟩ | _, _ => none) →
          LibsignalBinary.Proofs.Cli.RatchetDrop1.optMapKyberPhysCost optSrc =
            (match (generalizing := false) kpkId, kyberCtSlice with | some _, some (_, bs) => if bs.length = 0 then 0 else mallocPhysCost bs.length | _, _ => 0) →
          LibsignalBinary.Proofs.Cli.RatchetDrop1.optMapKyberSlotsCost optSrc =
            (match (generalizing := false) kpkId, kyberCtSlice with | some _, some (_, bs) => if bs.length = 0 then 0 else mallocSlotsCost bs.length | _, _ => 0) →
          (match (generalizing := false) optSrc with | none => True | some (_, ctPtr, ctBs) => ctPtr ≠ 0#64 ∧ ctPtr.toNat + ctBs.length ≤ 2 ^ 64 ∧ ctBs.length ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ) →
          ((match (generalizing := false) optSrc with | none => emp | some (_, ctPtr, ctBs) => ptsTo ctPtr dqCt ctBs) ∗ restoreSd ⊢ SessionStructureOwn m.Block (ab 0 + 296#64) .full sd) →
          EncFinishHdrNoSd pl m.Block (ab 0) remotePtr sessPtr idPtr (ab 0 + 848#64) otr ∗ EncFinishScratch (ab 0) ∗
          ptsToUninit (ab 0) 8 ∗ ptsToU32 (ab 0 + 20#64) .full sd.localRegistrationId ∗ ptsToU32 (ab 0 + 36#64) .full spkId ∗ ptsToU32 (ab 0 + 52#64) .full wOpkId ∗
          ptsToU64 (ab 0 + 176#64) .full ptPtr ∗ ptsToU64 (ab 0 + 184#64) .full (BitVec.ofNat 64 ptext.length) ∗ ptsToU64 (ab 0 + 200#64) .full localPtr ∗ restoreSd ∗
          (match (generalizing := false) optSrc with | none => ptsToUninit (ab 0 + 1408#64) 8 ∗ ptsToUninit (ab 0 + 1424#64) 8 | some (kid, ctPtr, ctBs) => ptsToU32 (ab 0 + 1408#64) .full kid ∗ ptsToUninit (ab 0 + 1412#64) 4 ∗ ptsToU64 (ab 0 + 1424#64) .full (BitVec.ofNat 64 ctBs.length) ∗ ptsTo ctPtr dqCt ctBs) ∗
          ptsToUninit (ab 0 + 1416#64) 8 ∗ ptsToUninit (ab 0 + 1432#64) 224 ∗ IdentityKeyAt (ab 0 + 848#64) .full remoteIk ∗ ptsToUninit (ab 0 + 880#64) 248 ∗
          ptsToUninit (ab 0 + 2208#64) 24 ∗ ptsToUninit (ab 0 + 2232#64) 120 ∗ ptsToUninit (ab 0 + 2352#64) 24 ∗ ptsToUninit (ab 0 + 2384#64) 24 ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (ab 0 + 2740#64) .full bk ∗ ptsToUninit (ab 0 + 2784#64) 32 ∗ ptsToUninit (ab 0 + 2816#64) 32 ∗
          PeerDirOwn pl m.Block idPtr chIdPeers ∗ SessDirOwn pl m.Block sessPtr chSess ∗ EncBaseRes pl m.Block ptPtr remotePtr localPtr dqPt dqR dqL ptext rName lName rDev lDev ∗
          LibsignalBinary.Proofs.Cli.Coins.CoinsState pl dqTape nextPtr tape ∗ (if isPan then abortPre else fsTreeOwn dqFs tree) ∗ m.Heap pa sa ∗ ptsToUninit sretPtr 248 ∗
          (ptsToU64 (ab 0 + 24#64) .full ctLenW ∗ ptsToU64 (ab 0 + 40#64) .full kpkWord ∗ ptsToU64 (ab 0 + 72#64) .full (ab 0 + 192#64) ∗
           ptsToU64 (ab 0 + 240#64) .full 0#64 ∗ ptsToU32 (ab 0 + 248#64) .full 0#32 ∗ ptsToU128 (ab 0 + 2160#64) .full (word128OfBytesLE (padTs4 ++ bk.bytes.toList) 0) ∗
           ptsToU128 (ab 0 + 2176#64) .full (word128OfBytesLE ((padTs4 ++ bk.bytes.toList).drop 16) 0) ∗ ptsToU32 (ab 0 + 2192#64) .full (word32OfBytesLE ((padTs4 ++ bk.bytes.toList).drop 32) 0) ∗
           ptsToU64 (ab 0 + 2200#64) .full tvSec ∗ ptsTo (ab 0 + 2736#64) .full padTs4 ∗ stackRest) ∗ remP ⊢
          encBlk onExit ext ab Q 53
            [.int .w64 (match (generalizing := false) optSrc with | none => 0#64 | some (_, p, _) => p), .int .w64 sretPtr, .int .w64 (ab 0 + 88#64),
             .int .w64 (if opkId.isSome then 1#64 else 0#64), .int .w64 (ab 0 + 2944#64), .int .w64 (ab 0 + 2232#64),
             .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := fun optSrc restoreSd hMap hCp hCs hOpt hRest =>
        enc_b53 m F K pops sops abortPre (chIdOwn := chIdOwn) (optSrc := optSrc) (dqCt := dqCt) (remP := remP) (restoreSd := restoreSd)
          hab habAl hsret248 hid80 hremNe hremAl hrLen hchPeersLen hchSessLen hvalidPeers hlocNe hptLt hpqrLe hpanDom hsendPre
          (fun sm otr' h => by rw [hMap]; exact hpostDom sm otr' h) hwOpk hOpt hRest (by rw [hCp]; exact hpa) (by rw [hCs]; exact hsa)
          (by enc_hstack hstack) (fun hNoPan pa2 sa2 hpa2 hsa2 => by
            have hQ2 := hQ hNoPan pa2 sa2 (by rw [← hCp]; exact hpa2) (by rw [← hCs]; exact hsa2)
            dsimp only at hQ2 ⊢; rw [hMap]; exact Entails.trans (by sep_perm) hQ2)
      cases kyberCtSlice with
      | none =>
        rw [show (0#64 == 0#64) = true by decide, ite_true_eq]
        refine Entails.trans ?_ (hGo53 none (ptsToU32 (ab 0 + 296#64 + 0x154#64) (.own Qp.half) sd.localRegistrationId ∗ restoreSdHalf)
          (by cases kpkId <;> rfl) (by cases kpkId <;> simp [LibsignalBinary.Proofs.Cli.RatchetDrop1.optMapKyberPhysCost])
          (by cases kpkId <;> simp [LibsignalBinary.Proofs.Cli.RatchetDrop1.optMapKyberSlotsCost]) trivial (Entails.trans (by rw [AtomSep.emp_sepConj]; exact Entails.rfl) hRestore))
        dsimp only [EncFinishHdrNoSd, EncFinishScratch, ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64, ProofLib.V4.Val.asInt, ↓reduceDIte]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
      | some tup =>
        rcases tup with ⟨ctPtr, ctBs⟩; dsimp only at hctBnd hctLenW hRestore hpa hsa hpostDom hQ; subst hctLenW
        rw [show (ctPtr == 0#64) = false by rw [beq_eq_false_iff_ne]; exact hctBnd.1, ite_false_eq]; prog_enter; prog_steps_block
        cases kpkId with
        | none =>
          rw [hkpkW, ite_true_eq]
          refine Entails.trans ?_ (hGo53 none (ptsTo ctPtr dqCt ctBs ∗ ptsToU32 (ab 0 + 296#64 + 0x154#64) (.own Qp.half) sd.localRegistrationId ∗ restoreSdHalf)
            rfl (by simp [LibsignalBinary.Proofs.Cli.RatchetDrop1.optMapKyberPhysCost])
            (by simp [LibsignalBinary.Proofs.Cli.RatchetDrop1.optMapKyberSlotsCost]) trivial (Entails.trans (by dsimp only; sep_perm) hRestore))
          dsimp only [EncFinishHdrNoSd, EncFinishScratch, ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64, ProofLib.V4.Val.asInt]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
        | some kid =>
          rw [hkpkW.1, ite_false_eq]; v5_split_uninit (ab 0 + 1408#64) into [4, 4]; prog_enter; prog_steps_block
          rw [show BitVec.truncate 32 (kpkWord >>> 32) = kid by rw [← hkpkW.2]; apply congrArg (BitVec.truncate 32); ext i hi; simp]
          refine Entails.trans ?_ (hGo53 (some (kid, ctPtr, ctBs)) (ptsToU32 (ab 0 + 296#64 + 0x154#64) (.own Qp.half) sd.localRegistrationId ∗ restoreSdHalf)
            rfl (by simp [LibsignalBinary.Proofs.Cli.RatchetDrop1.optMapKyberPhysCost])
            (by simp [LibsignalBinary.Proofs.Cli.RatchetDrop1.optMapKyberSlotsCost]) hctBnd (Entails.trans (by dsimp only; sep_perm) hRestore))
          dsimp only [EncFinishHdrNoSd, EncFinishScratch, ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64, ProofLib.V4.Val.asInt]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel

end WaveCMain
end WaveC

private abbrev encSdUnackPhys (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (ptLen rLen : Nat) (sd : ProtoSessionData) : Nat :=
  (match pops.unackEval sd with | none => 0 | some opt => encUnackKyberPhys opt) +
    sops.otrPhys ptLen + pops.callPhys + encFinishPhys sops rLen

private abbrev encSdUnackSlots (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (ptLen rLen : Nat) (sd : ProtoSessionData) : Nat :=
  (match pops.unackEval sd with | none => 0 | some opt => encUnackKyberSlots opt) +
    sops.otrSlots ptLen + pops.callSlots + encFinishSlots sops rLen

private abbrev encCurrPhys (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (ptLen rLen : Nat) (curr : Option ProtoSessionData) : Nat :=
  max (mallocPhysCost rLen)
    (pops.callPhys +
      (match (generalizing := false) curr with
       | none => 0 | some sd => encSdUnackPhys pops sops ptLen rLen sd))

private abbrev encCurrSlots (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (ptLen rLen : Nat) (curr : Option ProtoSessionData) : Nat :=
  max (mallocSlotsCost rLen)
    (pops.callSlots +
      (match (generalizing := false) curr with
       | none => 0 | some sd => encSdUnackSlots pops sops ptLen rLen sd))

private abbrev encOptRecPhys (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (ptLen rLen : Nat) (optRec : Option (Option ProtoSessionData)) : Nat :=
  max (mallocPhysCost rLen)
    (pops.callPhys +
      (match (generalizing := false) optRec with
       | some (some sd) => encSdUnackPhys pops sops ptLen rLen sd | _ => 0))

private abbrev encOptRecSlots (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (ptLen rLen : Nat) (optRec : Option (Option ProtoSessionData)) : Nat :=
  max (mallocSlotsCost rLen)
    (pops.callSlots +
      (match (generalizing := false) optRec with
       | some (some sd) => encSdUnackSlots pops sops ptLen rLen sd | _ => 0))

private abbrev encLoadPhys (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (chSess : DirChanges)
    (ptLen : Nat) (rName : List (BitVec 8)) (rDev : BitVec 8) : Nat :=
  max (mallocPhysCost rName.length)
    (pops.callPhys +
      (match evalLoadSession sops.sessDec entries chSess rName rDev with
       | some (some (_, some sd)) => encSdUnackPhys pops sops ptLen rName.length sd
       | _ => 0))

private abbrev encLoadSlots (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (chSess : DirChanges)
    (ptLen : Nat) (rName : List (BitVec 8)) (rDev : BitVec 8) : Nat :=
  max (mallocSlotsCost rName.length)
    (pops.callSlots +
      (match evalLoadSession sops.sessDec entries chSess rName rDev with
       | some (some (_, some sd)) => encSdUnackSlots pops sops ptLen rName.length sd
       | _ => 0))

private theorem split_ptsTo_192_otr (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 192) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
       ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
       ptsToU128 (p + 24#64) .full (word128OfBytesLE (bs.drop 24) 0) ∗
       ptsToU64 (p + 40#64) .full (word64OfBytesLE (bs.drop 40) 0) ∗
       ptsToU128 (p + 48#64) .full (word128OfBytesLE (bs.drop 48) 0) ∗
       ptsToU128 (p + 64#64) .full (word128OfBytesLE (bs.drop 64) 0) ∗
       ptsToU128 (p + 80#64) .full (word128OfBytesLE (bs.drop 80) 0) ∗
       ptsToU128 (p + 96#64) .full (word128OfBytesLE (bs.drop 96) 0) ∗
       ptsToU128 (p + 112#64) .full (word128OfBytesLE (bs.drop 112) 0) ∗
       ptsToU128 (p + 128#64) .full (word128OfBytesLE (bs.drop 128) 0) ∗
       ptsToU128 (p + 144#64) .full (word128OfBytesLE (bs.drop 144) 0) ∗
       ptsToU128 (p + 160#64) .full (word128OfBytesLE (bs.drop 160) 0) ∗
       ptsToU128 (p + 176#64) .full (word128OfBytesLE (bs.drop 176) 0)) := by
  rw [RatchetEncrypt1.split_ptsTo_word128 p (n := 176) hl,
      RatchetEncrypt1.split_ptsTo_word64 (p + 16#64) (n := 168) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word128 ((p + 16#64) + 8#64) (n := 152) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word64 (((p + 16#64) + 8#64) + 16#64) (n := 144) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word128 ((((p + 16#64) + 8#64) + 16#64) + 8#64) (n := 128) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word128 (((((p + 16#64) + 8#64) + 16#64) + 8#64) + 16#64) (n := 112) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word128 ((((((p + 16#64) + 8#64) + 16#64) + 8#64) + 16#64) + 16#64) (n := 96) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word128 (((((((p + 16#64) + 8#64) + 16#64) + 8#64) + 16#64) + 16#64) + 16#64) (n := 80) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word128 ((((((((p + 16#64) + 8#64) + 16#64) + 8#64) + 16#64) + 16#64) + 16#64) + 16#64) (n := 64) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word128 (((((((((p + 16#64) + 8#64) + 16#64) + 8#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (n := 48) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word128 ((((((((((p + 16#64) + 8#64) + 16#64) + 8#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (n := 32) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word128 (((((((((((p + 16#64) + 8#64) + 16#64) + 8#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (n := 16) (by simp [hl]),
      RatchetEncrypt1.split_ptsTo_word128 ((((((((((((p + 16#64) + 8#64) + 16#64) + 8#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (n := 0) (by simp [hl])]
  have hnil : (((((((((((((bs.drop 16).drop 8).drop 16).drop 8).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16) = [] := by
    apply List.eq_nil_of_length_eq_zero; simp [hl]
  rw [hnil, AtomSep.ptsTo_nil, AtomSep.sepConj_emp]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsToUninit_200_otr (p : BitVec 64) :
    ptsToUninit p 200 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 16 ∗ ptsToUninit (p + 24#64) 8 ∗
       ptsToUninit (p + 32#64) 16 ∗ ptsToUninit (p + 48#64) 8 ∗
       ptsToUninit (p + 56#64) 16 ∗ ptsToUninit (p + 72#64) 16 ∗
       ptsToUninit (p + 88#64) 16 ∗ ptsToUninit (p + 104#64) 16 ∗
       ptsToUninit (p + 120#64) 16 ∗ ptsToUninit (p + 136#64) 16 ∗
       ptsToUninit (p + 152#64) 16 ∗ ptsToUninit (p + 168#64) 16 ∗
       ptsToUninit (p + 184#64) 16) := by
  simpa only [uninitSegs, segsSum, Nat.add_zero, BitVec.add_assoc, BitVec.reduceAdd] using
    LibsignalBinary.Proofs.Common.V5Kit.ptsToUninit_eq_segs [8, 16, 8, 16, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16] p (by decide)

private theorem split_ptsTo_336_sess (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 336) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
       ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
       ptsTo (p + 24#64) .full (bs.drop 24)) := by
  rw [RatchetEncrypt1.split_ptsTo_word128 p (n := 320) hl,
      RatchetEncrypt1.split_ptsTo_word64 (p + 16#64) (n := 312) (by simp [hl])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

private theorem bupd_forget_boxed24 {block : BitVec 64 → Nat → SepProp}
    {futPtr selfPtr addrPtr : BitVec 64} {st : BitVec 8} :
    LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.BoxedFuture24AddrOwn block futPtr selfPtr addrPtr st ⊢
      |==> (⌜futPtr ≠ 0#64 ∧ futPtr.toNat % 8 = 0 ∧ futPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
        ptsToUninit futPtr 24 ∗ block futPtr 24) := by
  dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.BoxedFuture24AddrOwn]
  refine pure_sepConj_elim_left fun hP => ?_
  have hFg : ptsToU64 futPtr .full selfPtr ∗ ptsToU64 (futPtr + 8#64) .full addrPtr ∗
      ptsToU8 (futPtr + 16#64) .full st ∗ ptsToUninit (futPtr + 17#64) 7 ⊢ |==> ptsToUninit futPtr 24 := by enc_forget_uninit
  refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 futPtr .full selfPtr ∗ ptsToU64 (futPtr + 8#64) .full addrPtr ∗
       ptsToU8 (futPtr + 16#64) .full st ∗ ptsToUninit (futPtr + 17#64) 7) ∗ block futPtr 24)
    (Entails.trans (bupd_frame_r_of hFg (block futPtr 24)) (bupd_mono (pure_sepConj_intro_left hP Entails.rfl)))

private theorem join_bs40_16_192 (p : BitVec 64) {bs40 bs192 : List (BitVec 8)}
    (hl40 : bs40.length = 40) (hl192 : bs192.length = 192) :
    ptsToU128 p .full (word128OfBytesLE (bs40.drop 16) 0) ∗
    ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs40.drop 32) 0) ∗
    ptsTo (p + 24#64) .full bs192 =
    ptsTo p .full (bs40.drop 16 ++ bs192) := by
  have h24 : ptsTo p .full (bs40.drop 16) =
      ptsToU128 p .full (word128OfBytesLE (bs40.drop 16) 0) ∗
      ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs40.drop 32) 0) := by
    rw [RatchetEncrypt1.split_ptsTo_word128 p (n := 8) (by simp [hl40]),
        RatchetEncrypt1.split_ptsTo_word64 (p + 16#64) (n := 0) (by simp [hl40])]
    have hnil : ((bs40.drop 16).drop 16).drop 8 = [] := by apply List.eq_nil_of_length_eq_zero; simp [hl40]
    rw [hnil, AtomSep.ptsTo_nil, AtomSep.sepConj_emp]; simp only [List.drop_drop]
  have ha := ptsTo_append (addr := p) (dq := .full) (bs1 := bs40.drop 16) (bs2 := bs192) (by simp [hl40, hl192])
  simp only [show (bs40.drop 16).length = 24 by simp [hl40]] at ha
  rw [ha, h24]; exact (AtomSep.sepConj_assoc _ _ _).symm

private theorem pack_spe_sret_err {block : BitVec 64 → Nat → SepProp}
    {sretPtr wTag : BitVec 64} {bs40 bs192 : List (BitVec 8)}
    (hsret248 : sretPtr.toNat + 248 ≤ 2 ^ 64) (hl40 : bs40.length = 40) (hl192 : bs192.length = 192) :
    ptsToU64 sretPtr .full vecNoneNicheWord ∗
    ptsToU64 (sretPtr + 8#64) .full wTag ∗
    ptsToU64 (sretPtr + 16#64) .full (word64OfBytesLE bs40 0) ∗
    ptsToU64 (sretPtr + 24#64) .full (word64OfBytesLE (bs40.drop 8) 0) ∗
    ptsTo (sretPtr + 32#64) .full (bs40.drop 16 ++ bs192) ∗
    ((ptsToU64 (sretPtr + 8#64) .full wTag ∗ ptsTo (sretPtr + 16#64) .full bs40) -∗
      SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full) ⊢
    PollReadyCiphertextResultOwn block sretPtr none := by
  dsimp only [PollReadyCiphertextResultOwn]
  refine Entails.trans ?_ (sepExists_intro _ bs192)
  refine pure_sepConj_intro_left ⟨hsret248, hl192⟩ ?_
  have hSretSp := ptsTo_append (addr := sretPtr + 32#64) (dq := .full)
    (bs1 := bs40.drop 16) (bs2 := bs192) (by simp [hl40, hl192])
  simp only [show (bs40.drop 16).length = 24 by simp [hl40], BitVec.add_assoc, BitVec.reduceAdd] at hSretSp
  have hBs40Re : ptsToU64 (sretPtr + 16#64) .full (word64OfBytesLE bs40 0) ∗
      ptsToU64 (sretPtr + 24#64) .full (word64OfBytesLE (bs40.drop 8) 0) ∗
      ptsTo (sretPtr + 32#64) .full (bs40.drop 16) = ptsTo (sretPtr + 16#64) .full bs40 := by
    have h40 := RatchetEncrypt2.split_ptsTo_40 (sretPtr + 16#64) hl40
    have h24 : ptsTo (sretPtr + 32#64) .full (bs40.drop 16) =
        ptsToU128 (sretPtr + 32#64) .full (word128OfBytesLE (bs40.drop 16) 0) ∗
        ptsToU64 (sretPtr + 48#64) .full (word64OfBytesLE (bs40.drop 32) 0) := by
      rw [RatchetEncrypt1.split_ptsTo_word128 (sretPtr + 32#64) (n := 8) (by simp [hl40]),
          RatchetEncrypt1.split_ptsTo_word64 ((sretPtr + 32#64) + 16#64) (n := 0) (by simp [hl40])]
      have hnil : ((bs40.drop 16).drop 16).drop 8 = [] := by apply List.eq_nil_of_length_eq_zero; simp [hl40]
      rw [hnil, AtomSep.ptsTo_nil, AtomSep.sepConj_emp]; simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
    rw [h40, h24]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hSretSp, show sretPtr + 0x38#64 = sretPtr + 56#64 from rfl]
  sep_rw [Entails.of_eq hBs40Re,
    AtomSep.sepImp_mp_symm (ptsToU64 (sretPtr + 8#64) .full wTag ∗ ptsTo (sretPtr + 16#64) .full bs40)
      (SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full)]
  sep_perm

private theorem join_rdev_bs7_w64 (p : BitVec 64) (rDev : BitVec 8) {bs7 : List (BitVec 8)}
    (hl7 : bs7.length = 7) (w : BitVec 64) :
    ptsToU8 p .full rDev ∗ ptsTo (p + 1#64) .full bs7 ∗ ptsToU64 (p + 8#64) .full w =
    ptsToU128 p .full (word128OfBytesLE ([rDev] ++ bs7 ++ Arm64.leBytes64 w) 0) := by
  have hl16 : ([rDev] ++ bs7 ++ Arm64.leBytes64 w).length = 16 := by simp [hl7, AtomSep.Pure.leBytes64_length]
  have ha1 := ptsTo_append (addr := p) (dq := .full) (bs1 := [rDev]) (bs2 := bs7) (by simp [hl7])
  have ha2 := ptsTo_append (addr := p) (dq := .full) (bs1 := [rDev] ++ bs7) (bs2 := Arm64.leBytes64 w)
    (by simp [hl7, AtomSep.Pure.leBytes64_length])
  simp only [List.length_singleton, List.length_append, hl7, show (1 + 7 : Nat) = 8 by decide] at ha1 ha2
  rw [← RatchetEncrypt5.ptsTo_eq_u128 p hl16]
  dsimp only [ptsToU8, ptsToU64]; rw [ha2, ha1, AtomSep.sepConj_assoc]

private theorem join_bs16_15_192 (p : BitVec 64) {bs16 bs192 : List (BitVec 8)}
    (hl16 : bs16.length = 16) (hl192 : bs192.length = 192) :
    ptsToU128 p .full (word128OfBytesLE bs16 0) ∗ ptsToU64 (p + 16#64) .full 15#64 ∗ ptsTo (p + 24#64) .full bs192 =
    ptsTo p .full (bs16 ++ Arm64.leBytes64 15#64 ++ bs192) := by
  have ha1 := ptsTo_append (addr := p) (dq := .full) (bs1 := bs16) (bs2 := Arm64.leBytes64 15#64)
    (by simp [hl16, AtomSep.Pure.leBytes64_length])
  have ha2 := ptsTo_append (addr := p) (dq := .full) (bs1 := bs16 ++ Arm64.leBytes64 15#64) (bs2 := bs192)
    (by simp [hl16, AtomSep.Pure.leBytes64_length, hl192])
  simp only [hl16, List.length_append, AtomSep.Pure.leBytes64_length] at ha1 ha2
  rw [ha2, ha1, RatchetEncrypt5.ptsTo_eq_u128 p hl16]; dsimp only [ptsToU64]; exact (AtomSep.sepConj_assoc _ _ _).symm

private theorem pack_sessNotFound_sret {block : BitVec 64 → Nat → SepProp}
    {sretPtr remotePtr buf : BitVec 64} {dqR : Dfrac} {rName bs16 bs192 : List (BitVec 8)}
    {rDev : BitVec 8} {cap : Nat}
    (hsret248 : sretPtr.toNat + 248 ≤ 2 ^ 64) (hrem32 : remotePtr.toNat + 32 ≤ 2 ^ 64)
    (hLenLe : rName.length ≤ cap) (hCap63 : cap < 2 ^ 63)
    (hBufNe : buf ≠ 0#64) (hBufBnd : buf.toNat + cap ≤ 2 ^ 64)
    (hl16 : bs16.length = 16) (hl192 : bs192.length = 192) :
    ptsToU64 sretPtr .full vecNoneNicheWord ∗
    ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (sretPtr + 16#64) .full buf ∗
    ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 rName.length) ∗
    ptsTo (sretPtr + 32#64) .full (bs16 ++ Arm64.leBytes64 15#64 ++ bs192) ∗
    (if cap = 0 then emp else ptsTo buf .full rName ∗
      ptsToUninit (buf + BitVec.ofNat 64 rName.length) (cap - rName.length) ∗ block buf cap) ∗
    RustVecU8Own block remotePtr dqR rName ∗ ptsToU8 (remotePtr + 24#64) dqR rDev ⊢
    PollReadyCiphertextResultOwn block sretPtr none ∗ CliAddressRef block remotePtr dqR rName rDev := by
  have hsret56 : (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 := ptr_add_bnd (by omega)
  have hSretSp := ptsTo_append (addr := sretPtr + 32#64) (dq := .full)
    (bs1 := bs16 ++ Arm64.leBytes64 15#64) (bs2 := bs192) (by simp [hl16, AtomSep.Pure.leBytes64_length, hl192])
  simp only [List.length_append, hl16, AtomSep.Pure.leBytes64_length, BitVec.add_assoc,
    show (32#64 : BitVec 64) + BitVec.ofNat 64 (16 + 8) = 56#64 by decide] at hSretSp
  have hVec : ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (sretPtr + 16#64) .full buf ∗ ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 rName.length) ∗
      (if cap = 0 then emp else ptsTo buf .full rName ∗
        ptsToUninit (buf + BitVec.ofNat 64 rName.length) (cap - rName.length) ∗ block buf cap) ⊢
      RustVecU8Own block (sretPtr + 8#64) .full rName := by
    dsimp only [RustVecU8Own]
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ buf)
    refine pure_sepConj_intro_left ⟨by omega, hLenLe, hCap63, hBufNe, hBufBnd⟩ ?_
    simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  have hRef : RustVecU8Own block remotePtr dqR rName ∗ ptsToU8 (remotePtr + 24#64) dqR rDev ⊢
      CliAddressRef block remotePtr dqR rName rDev :=
    pure_sepConj_intro_left hrem32 Entails.rfl
  dsimp only [PollReadyCiphertextResultOwn]
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ bs192))
  apply entails_pure_frame ⟨hsret248, hl192⟩
  rw [hSretSp, show sretPtr + 0x38#64 = sretPtr + 56#64 from rfl]
  sep_rw [hVec, hRef,
    show sretPtr + 32#64 = sretPtr + 8#64 + 24#64 by bv_omega |> fun h => Entails.of_eq (congrArg (fun a => ptsTo a .full (bs16 ++ Arm64.leBytes64 15#64)) h),
    RatchetEncrypt2.spe_sessionNotFound_some_own block (sretPtr + 8#64) rName
      (bs16 ++ Arm64.leBytes64 15#64) hsret56 (by simp [hl16, AtomSep.Pure.leBytes64_length])]
  sep_perm

section WaveDAux
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
  (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortPre : SepProp)
  {ab : AllocaId → BitVec 64} {Q : List Val → SepProp}
  {sretPtr : BitVec 64} {stackRest remP : SepProp}
  (hab : (ab 0).toNat + 2944 ≤ 2 ^ 64) (hsret248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
include hab hsret248

private theorem enc_b22
    {w0 w1 : BitVec 64} {pa sa : Nat}
    {optOtr : Option (OutgoingTripleRatchet (List (BitVec 8)))} {optSd : Option ProtoSessionData}
    (hstack : ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 272#64) 24 ∗
      ptsToUninit (ab 0 + 296#64) 344 ∗ ptsToUninit (ab 0 + 648#64) 200 ∗
      ptsToUninit (ab 0 + 1129#64) 1 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗
      ptsToUninit (ab 0 + 1416#64) 16 ∗ ptsToUninit (ab 0 + 2512#64) 216 ∗ stackRest ⊢
      |==> ptsToUninit (ab 0) 2944)
    (hQ : PollReadyCiphertextResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    ptsToU64 (ab 0 + 80#64) .full (ab 0 + 296#64) ∗ OptOtrSlot m.Block ab optOtr ∗
    OptSessionStructureOwn m.Block (ab 0 + 296#64) .full optSd ∗
    RustVecVecU8Own m.Block (ab 0 + 272#64) .full [] ∗
    ptsToU64 (ab 0 + 1416#64) .full w0 ∗ ptsToU64 (ab 0 + 1424#64) .full w1 ∗
    ptsToUninit (ab 0 + 1184#64) 216 ∗ ptsToUninit (ab 0 + 2512#64) 216 ∗
    m.Heap pa sa ∗ ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 22
      [.int .w64 sretPtr, .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
  intro ext; dsimp only [encBlk]
  dsimp only [RustVecVecU8Own, RustVecU8SliceOwn]
  simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero, AtomSep.emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd]
  v5_unpack; rename_i prevCap prevBuf hpvAll; rcases hpvAll with ⟨_, _, hpv63, hpv24, hpvNe, _, hpvBnd⟩
  prog_enter; prog_steps_block 1
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 2512#64) 216 ∗ _)
    (elim_uninit_load (ab 0 + 2512#64) 216 _ fun bs216 hl216 => ?_)
  prog_steps_block
  refine' Entails.trans ?_
    (enc_b23 m F K pops sops abortPre (pa := pa) (sa := sa) (optOtr := optOtr) (optSd := optSd) (remP := remP)
      hab hl216 hpv63 hpv24 hpvNe hpvBnd ?_ ?_)
  · sep_frame; exact Entails.rfl
  · enc_hstack hstack
  · have hsret56 : (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 := ptr_add_bnd (by omega)
    have hBs40 : (Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1 ++ bs216.take 24).length = 40 := by
      simp [AtomSep.Pure.leBytes64_length, hl216]
    have hPack : ptsToU64 sretPtr .full vecNoneNicheWord ∗
        ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + 20#64) ∗
        ptsToU64 (sretPtr + 16#64) .full w0 ∗ ptsToU64 (sretPtr + 24#64) .full w1 ∗
        ptsTo (sretPtr + 32#64) .full bs216 ⊢ PollReadyCiphertextResultOwn m.Block sretPtr none := by
      have hsp := ptsTo_append (addr := sretPtr + 32#64) (dq := .full) (bs1 := bs216.take 24) (bs2 := bs216.drop 24) (by simp [hl216])
      rw [List.take_append_drop, show BitVec.ofNat 64 (bs216.take 24).length = 24#64 by simp [hl216]] at hsp
      have h40 := ptsTo_append (addr := sretPtr + 16#64) (dq := .full) (bs1 := Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1) (bs2 := bs216.take 24) (by simp [AtomSep.Pure.leBytes64_length, hl216])
      have h16 := ptsTo_append (addr := sretPtr + 16#64) (dq := .full) (bs1 := Arm64.leBytes64 w0) (bs2 := Arm64.leBytes64 w1) (by simp [AtomSep.Pure.leBytes64_length])
      simp only [AtomSep.Pure.leBytes64_length, List.length_append, BitVec.add_assoc, BitVec.reduceAdd] at h40 h16 hsp
      dsimp only [PollReadyCiphertextResultOwn]
      refine Entails.trans ?_ (sepExists_intro _ (bs216.drop 24))
      refine pure_sepConj_intro_left ⟨hsret248, by simp [hl216]⟩ ?_
      rw [hsp, show sretPtr + 0x38#64 = sretPtr + 56#64 from rfl]
      have hTag20Own : ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + 20#64) ∗
          ptsToU64 (sretPtr + 16#64) .full w0 ∗ ptsToU64 (sretPtr + 24#64) .full w1 ∗
          ptsTo (sretPtr + 32#64) .full (bs216.take 24) ⊢ SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full := by
        refine Entails.trans ?_ (RatchetEncrypt2.spe_copy_tag_own m.Block (sretPtr + 8#64) 20 hsret56 (by decide) hBs40)
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [h40, h16]; dsimp only [ptsToU64]; sep_perm
      sep_rw [hTag20Own]; sep_perm
    sep_rw [hPack]; exact hQ

private theorem enc_b27
    {pa sa : Nat} {sd : ProtoSessionData}
    (hstack : ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 272#64) 24 ∗
      ptsToUninit (ab 0 + 296#64) 344 ∗ ptsToUninit (ab 0 + 1129#64) 1 ∗
      ptsToUninit (ab 0 + 1184#64) 216 ∗ ptsToUninit (ab 0 + 1416#64) 48 ∗
      ptsToUninit (ab 0 + 2128#64) 24 ∗ ptsToUninit (ab 0 + 2512#64) 216 ∗
      ptsToUninit (ab 0 + 2736#64) 48 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : PollReadyCiphertextResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    RatchetEncRoCtx pl ∗ ptsToU64 (ab 0 + 80#64) .full (ab 0 + 296#64) ∗
    ptsToU8 (ab 0 + 1129#64) .full 0#8 ∗
    SessionStructureOwn m.Block (ab 0 + 296#64) .full sd ∗
    RustVecVecU8Own m.Block (ab 0 + 272#64) .full [] ∗
    SignalProtocolErrorAnyOwn m.Block (ab 0 + 1416#64) .full ∗
    ptsToUninit (ab 0 + 1184#64) 216 ∗ ptsToUninit (ab 0 + 2128#64) 24 ∗
    ptsToUninit (ab 0 + 2512#64) 216 ∗ ptsToUninit (ab 0 + 2736#64) 48 ∗
    m.Heap pa sa ∗ ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 27
      [.int .w64 sretPtr, .int .w64 (ab 0 + 2944#64), .int .w64 (ab 0 + 1408#64),
       .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
  intro ext; dsimp only [encBlk]
  have hsret56 : (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 := ptr_add_bnd (by omega)
  dsimp only [RustVecVecU8Own, RustVecU8SliceOwn]
  simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero, AtomSep.emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd]
  v5_unpack; rename_i prevCap prevBuf hpvAll; rcases hpvAll with ⟨_, _, hpv63, hpv24, hpvNe, _, hpvBnd⟩
  sep_rw [RatchetEncrypt1.relocHead_speAny m.Block (ab 0 + 1416#64) (sretPtr + 8#64) hsret56]
  v5_unpack; rename_i wTag bs40 h40p; have hl40 := h40p.2
  have hbs48 : (Arm64.leBytes64 wTag ++ bs40).length = 48 := by simp [AtomSep.Pure.leBytes64_length, hl40]
  have hSplit48 : ∀ p : BitVec 64, ptsTo p .full (Arm64.leBytes64 wTag ++ bs40) =
      (ptsToU128 p .full (word128OfBytesLE (Arm64.leBytes64 wTag ++ bs40) 0) ∗
       ptsToU128 (p + 16#64) .full (word128OfBytesLE ((Arm64.leBytes64 wTag ++ bs40).drop 16) 0) ∗
       ptsToU128 (p + 32#64) .full (word128OfBytesLE ((Arm64.leBytes64 wTag ++ bs40).drop 32) 0)) := by
    intro p
    rw [RatchetEncrypt1.split_ptsTo_word128 p (n := 32) hbs48,
        RatchetEncrypt1.split_ptsTo_word128 (p + 16#64) (n := 16) (by simp [hbs48]),
        RatchetEncrypt1.split_ptsTo_word128 ((p + 16#64) + 16#64) (n := 0) (by simp [hbs48])]
    have hnil : (((Arm64.leBytes64 wTag ++ bs40).drop 16).drop 16).drop 16 = [] := by apply List.eq_nil_of_length_eq_zero; simp [hbs48]
    rw [hnil, AtomSep.ptsTo_nil, AtomSep.sepConj_emp]; simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  have hJoin1416 : ptsToU64 (ab 0 + 1416#64) .full wTag ∗ ptsTo (ab 0 + 1416#64 + 8#64) .full bs40 =
      ptsToU128 (ab 0 + 1416#64) .full (word128OfBytesLE (Arm64.leBytes64 wTag ++ bs40) 0) ∗
      ptsToU128 (ab 0 + 1432#64) .full (word128OfBytesLE ((Arm64.leBytes64 wTag ++ bs40).drop 16) 0) ∗
      ptsToU128 (ab 0 + 1448#64) .full (word128OfBytesLE ((Arm64.leBytes64 wTag ++ bs40).drop 32) 0) := by
    have h := ptsTo_append (addr := ab 0 + 1416#64) (dq := .full) (bs1 := Arm64.leBytes64 wTag) (bs2 := bs40) (by simp [AtomSep.Pure.leBytes64_length, hl40])
    simp only [AtomSep.Pure.leBytes64_length] at h
    rw [show ptsToU64 (ab 0 + 1416#64) .full wTag = ptsTo (ab 0 + 1416#64) .full (Arm64.leBytes64 wTag) from rfl, ← h, hSplit48]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq hJoin1416, ro_maxLog_symAddr m F K pops sops abortPre (ab 0)]
  v5_split_uninit (ab 0 + 2736#64) into [16, 16, 16]
  v5_split_uninit (ab 0 + 2128#64) into [16, 8]
  v5_split_uninit (ab 0 + 2512#64) into [16, 8, 192]
  prog_enter; prog_steps_block
  sep_rw [drop_maxLog_symAddr m F K pops sops abortPre (ab 0)]
  have hRe48 : ptsToU128 (ab 0 + 2736#64) .full (word128OfBytesLE (Arm64.leBytes64 wTag ++ bs40) 0) ∗
      ptsToU128 (ab 0 + 2752#64) .full (word128OfBytesLE ((Arm64.leBytes64 wTag ++ bs40).drop 16) 0) ∗
      ptsToU128 (ab 0 + 2768#64) .full (word128OfBytesLE ((Arm64.leBytes64 wTag ++ bs40).drop 32) 0) =
      (ptsToU64 (ab 0 + 2736#64) .full wTag ∗ ptsToU64 (ab 0 + 2744#64) .full (word64OfBytesLE bs40 0) ∗
       ptsToU64 (ab 0 + 2752#64) .full (word64OfBytesLE (bs40.drop 8) 0) ∗
       ptsToU128 (ab 0 + 2760#64) .full (word128OfBytesLE (bs40.drop 16) 0) ∗
       ptsToU64 (ab 0 + 2776#64) .full (word64OfBytesLE (bs40.drop 32) 0)) := by
    have h1 := hSplit48 (ab 0 + 2736#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1; rw [← h1]
    have h2 := ptsTo_append (addr := ab 0 + 2736#64) (dq := .full) (bs1 := Arm64.leBytes64 wTag) (bs2 := bs40) (by simp [AtomSep.Pure.leBytes64_length, hl40])
    simp only [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd] at h2
    rw [h2, RatchetEncrypt2.split_ptsTo_40 (ab 0 + 2744#64) hl40]; dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ↓reduceDIte]
  sep_rw [Entails.of_eq hRe48]
  prog_enter; prog_steps_block 1
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 2536#64) 192 ∗ _)
    (elim_uninit_load (ab 0 + 2536#64) 192 _ fun bs192 hl192 => ?_)
  prog_steps_block
  have hl216 : (bs40.drop 16 ++ bs192).length = 216 := by simp [hl40, hl192]
  have hJoin216 := join_bs40_16_192 (ab 0 + 2512#64) hl40 hl192
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hJoin216
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.as64, ↓reduceDIte]
  sep_rw [Entails.of_eq hJoin216]
  refine' Entails.trans ?_
    (enc_b30 m F K pops sops abortPre (flag := 0#8) (pa := pa) (sa := sa) (optSd := some sd)
      (remP := RatchetEncRoCtx pl ∗
        ((ptsToU64 (sretPtr + 8#64) .full wTag ∗ ptsTo (sretPtr + 8#64 + 8#64) .full bs40) -∗
          SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full) ∗ remP)
      hab hl216 hpv63 hpv24 hpvNe hpvBnd ?_ ?_)
  · dsimp only [OptSessionStructureOwn]; sep_frame; exact Entails.rfl
  · enc_hstack hstack
  · have hEq16 : sretPtr + 8#64 + 8#64 = sretPtr + 16#64 := by bv_omega
    rw [hEq16]; sep_rw [pack_spe_sret_err hsret248 hl40 hl192]
    exact Entails.trans (by sep_cancel) hQ

end WaveDAux

private theorem rlen_le_max_malloc {n : Nat} (h : n ≤ 8180) :
    n ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ := by
  dsimp only [VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ]; omega

private theorem unfold_rustVecU8Own_full {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Own block p .full bs ⊢
      ∃ₛ (cap : Nat) (buf : BitVec 64),
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ buf ≠ 0#64 ∧ buf.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full buf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp else ptsTo buf .full bs ∗
          ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap) := by
  dsimp only [RustVecU8Own]; simp only [↓reduceIte]; exact Entails.rfl

private theorem cap_add2_ne_zero {cap : Nat} (h : cap < 2 ^ 63) :
    (!(BitVec.ofNat 64 cap + 2#64 == 0#64)) = true := by
  have hne : BitVec.ofNat 64 cap + 2#64 ≠ 0#64 := by
    intro hEq; have ht := congrArg BitVec.toNat hEq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at ht; omega
  simp [beq_eq_false_iff_ne.mpr hne]

section WaveDSessNotFound
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
  (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortPre : SepProp)
  {ab : AllocaId → BitVec 64} {Q : List Val → SepProp}
  {sretPtr remotePtr : BitVec 64} {dqR : Dfrac} {rName : List (BitVec 8)} {rDev : BitVec 8}
  {stackRest remP : SepProp}
  (hab : (ab 0).toNat + 2944 ≤ 2 ^ 64) (hsret248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
include hab hsret248

private theorem enc_b21 {pa sa : Nat}
    (habAl : (ab 0).toNat % 16 = 0)
    (hremNe : remotePtr ≠ 0#64) (hremAl : remotePtr.toNat % 8 = 0) (hrLen : rName.length ≤ 8180)
    (hpa : mallocPhysCost rName.length ≤ pa) (hsa : mallocSlotsCost rName.length ≤ sa)
    (hstack : ptsToUninit (ab 0 + 1184#64) 216 ∗ ptsToUninit (ab 0 + 1408#64) 40 ∗
      ptsToUninit (ab 0 + 2512#64) 216 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : ∀ pa2 sa2, pa - mallocPhysCost rName.length ≤ pa2 → sa - mallocSlotsCost rName.length ≤ sa2 →
      PollReadyCiphertextResultOwn m.Block sretPtr none ∗
      CliAddressRef m.Block remotePtr dqR rName rDev ∗ m.Heap pa2 sa2 ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    CliAddressRef m.Block remotePtr dqR rName rDev ∗
    ptsToUninit (ab 0 + 1184#64) 216 ∗ ptsToUninit (ab 0 + 1408#64) 40 ∗
    ptsToUninit (ab 0 + 2512#64) 216 ∗ m.Heap pa sa ∗ ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 21
      [.int .w64 sretPtr, .int .w64 remotePtr, .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
  intro ext; dsimp only [encBlk]
  have ⟨h1408Al, h1408Bnd, h1408Ne, _⟩ := ab0_off_props hab habAl
  v5_split_uninit (ab 0 + 1408#64) into [24, 1, 7, 8]
  v5_split_uninit (ab 0 + 2512#64) into [16, 8, 192]
  dsimp only [CliAddressRef]; v5_unpack; rename_i hrem32
  prog_enter; prog_steps_block
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_sret rfl
    (encCall_str_clone m F K pops sops abortPre (ab 0) remotePtr (ab 0 + 1408#64) dqR rName pa sa)
    (sretPtr := ab 0 + 1408#64) (xs := [remotePtr]) rfl rfl
  · dsimp only [sretPre, regsOfGpr, RatchetEncrypt2.stringCloneVecSpec]
    apply entails_pure_frame ⟨rfl, rfl, hremNe, hremAl, h1408Ne, h1408Al, by omega, rlen_le_max_malloc hrLen, hpa, hsa⟩
    sep_frame; exact Entails.rfl
  · dsimp only [sretPost, regsOfGpr, RatchetEncrypt2.stringCloneVecSpec]
    v5_unpack; rename_i pa1 sa1 hpa1sa1; rcases hpa1sa1 with ⟨hpa1, hsa1⟩
    sep_rw [unfold_rustVecU8Own_full (ab 0 + 1408#64) rName]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    v5_unpack; rename_i cap buf hcapAll; rcases hcapAll with ⟨_, hLenLe, hCap63, hBufNe, hBufBnd⟩
    prog_steps_block 3
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 1433#64) 7 ∗ _)
      (elim_uninit_load (ab 0 + 1433#64) 7 _ fun bs7 hl7 => ?_)
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 2536#64) 192 ∗ _)
      (elim_uninit_load (ab 0 + 2536#64) 192 _ fun bs192 hl192 => ?_)
    prog_steps_block 15
    let sym4 := (progArch arm64V4Arch .erased MidProg.empty (ext : arm64V4Arch.EnvCtx) {} (fun o _ => onExit o)).symAddr (ext : arm64V4Arch.EnvCtx) 4
    let bs16 : List (BitVec 8) := [rDev] ++ bs7 ++ Arm64.leBytes64 sym4
    have hl16 : bs16.length = 16 := by simp [bs16, hl7, AtomSep.Pure.leBytes64_length]
    have hJoin16 := join_rdev_bs7_w64 (ab 0 + 1432#64) rDev hl7 sym4
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hJoin16
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.asInt, ProofLib.V4.Val.as64, ↓reduceDIte]
    sep_rw [Entails.of_eq hJoin16]; prog_steps_block
    have hl216 : (bs16 ++ Arm64.leBytes64 15#64 ++ bs192).length = 216 := by simp [hl16, AtomSep.Pure.leBytes64_length, hl192]
    have hJoin216 := join_bs16_15_192 (ab 0 + 2512#64) hl16 hl192
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hJoin216
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.as64, ↓reduceDIte]
    sep_rw [Entails.of_eq hJoin216]
    refine' Entails.trans ?_
      (enc_b39 (remP := (if cap = 0 then emp else ptsTo buf .full rName ∗
          ptsToUninit (buf + BitVec.ofNat 64 rName.length) (cap - rName.length) ∗ m.Block buf cap) ∗
        RustVecU8Own m.Block remotePtr dqR rName ∗ ptsToU8 (remotePtr + 24#64) dqR rDev ∗
        m.Heap pa1 sa1 ∗ remP) hab hl216 ?_ ?_)
    · sep_frame; exact Entails.rfl
    · enc_hstack hstack
    · sep_rw [pack_sessNotFound_sret hsret248 hrem32 hLenLe hCap63 hBufNe hBufBnd hl16 hl192]
      exact Entails.trans (by sep_perm) (hQ pa1 sa1 hpa1 hsa1)

private theorem enc_b42
    {cap : Nat} {buf : BitVec 64} {prevCap : Nat} {prevBuf : BitVec 64}
    {tail336 bs16 bs192 : List (BitVec 8)} {pa1 sa1 : Nat}
    (hrem32 : remotePtr.toNat + 32 ≤ 2 ^ 64)
    (hLenLe : rName.length ≤ cap) (hCap63 : cap < 2 ^ 63) (hBufNe : buf ≠ 0#64) (hBufBnd : buf.toNat + cap ≤ 2 ^ 64)
    (hpv63 : prevCap < 2 ^ 63) (hpv24 : 24 * prevCap < 2 ^ 63) (hpvNe : prevBuf ≠ 0#64) (hpvBnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64)
    (hl336 : tail336.length = 336) (hl16 : bs16.length = 16) (hl192 : bs192.length = 192)
    (hstack : ptsToUninit (ab 0 + 272#64) 24 ∗ ptsToUninit (ab 0 + 296#64) 344 ∗
      ptsToUninit (ab 0 + 1184#64) 216 ∗ ptsToUninit (ab 0 + 1408#64) 40 ∗
      ptsToUninit (ab 0 + 2512#64) 216 ∗ ptsToUninit (ab 0 + 2816#64) 24 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : PollReadyCiphertextResultOwn m.Block sretPtr none ∗
      CliAddressRef m.Block remotePtr dqR rName rDev ∗ m.Heap pa1 sa1 ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    ptsToU128 (ab 0 + 2816#64) .full (word128OfBytesLE bs16 0) ∗ ptsToU64 (ab 0 + 2832#64) .full 15#64 ∗
    ptsToU128 (ab 0 + 1432#64) .full (word128OfBytesLE bs16 0) ∗ ptsTo (ab 0 + 2536#64) .full bs192 ∗
    ptsToU64 (ab 0 + 1408#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ab 0 + 1416#64) .full buf ∗
    ptsToU64 (ab 0 + 1424#64) .full (BitVec.ofNat 64 rName.length) ∗
    (if cap = 0 then emp else ptsTo buf .full rName ∗
      ptsToUninit (buf + BitVec.ofNat 64 rName.length) (cap - rName.length) ∗ m.Block buf cap) ∗
    RustVecU8Own m.Block remotePtr dqR rName ∗ ptsToU8 (remotePtr + 24#64) dqR rDev ∗ m.Heap pa1 sa1 ∗
    ptsToU64 (ab 0 + 272#64) .full (BitVec.ofNat 64 prevCap) ∗ ptsToU64 (ab 0 + 280#64) .full prevBuf ∗
    ptsToU64 (ab 0 + 288#64) .full 0#64 ∗
    (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗
    ptsToU64 (ab 0 + 296#64) .full vecNoneNicheWord ∗ ptsTo (ab 0 + 304#64) .full tail336 ∗
    ptsToUninit (ab 0 + 1184#64) 216 ∗ ptsToUninit (ab 0 + 2512#64) 16 ∗ ptsToUninit (ab 0 + 2528#64) 8 ∗
    ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 42
      [.int .w64 sretPtr, .int .w64 (ab 0 + 2944#64), .int .w64 buf,
       .int .w64 (BitVec.ofNat 64 rName.length), .int .w64 (BitVec.ofNat 64 cap),
       .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
  intro ext; dsimp only [encBlk]
  prog_enter; prog_steps_block
  rw [show (!(vecNoneNicheWord + 1#64 == 0#64)) = false by decide, ite_false_eq]
  prog_enter; prog_steps_block
  have hl216 : (bs16 ++ Arm64.leBytes64 15#64 ++ bs192).length = 216 := by simp [hl16, AtomSep.Pure.leBytes64_length, hl192]
  have hJoin216 := join_bs16_15_192 (ab 0 + 2512#64) hl16 hl192
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hJoin216
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.as64, ↓reduceDIte]
  sep_rw [Entails.of_eq hJoin216]
  refine' Entails.trans ?_
    (enc_b37 m F K pops sops abortPre (Q := Q) (sretPtr := sretPtr) (prevBuf := prevBuf)
      (w1 := BitVec.ofNat 64 cap) (w2 := buf) (w3 := BitVec.ofNat 64 rName.length)
      (prevCap := prevCap) (pa := pa1) (sa := sa1) (bs216 := bs16 ++ Arm64.leBytes64 15#64 ++ bs192)
      (remP := (if cap = 0 then emp else ptsTo buf .full rName ∗
          ptsToUninit (buf + BitVec.ofNat 64 rName.length) (cap - rName.length) ∗ m.Block buf cap) ∗
        RustVecU8Own m.Block remotePtr dqR rName ∗ ptsToU8 (remotePtr + 24#64) dqR rDev ∗ remP)
      hab hl216 hpv63 hpv24 hpvNe hpvBnd ?_ ?_)
  · sep_frame; exact Entails.rfl
  · enc_hstack hstack
  · sep_rw [pack_sessNotFound_sret hsret248 hrem32 hLenLe hCap63 hBufNe hBufBnd hl16 hl192]
    exact Entails.trans (by sep_perm) hQ

private theorem enc_b13 {pa sa : Nat}
    (habAl : (ab 0).toNat % 16 = 0)
    (hremNe : remotePtr ≠ 0#64) (hremAl : remotePtr.toNat % 8 = 0) (hrLen : rName.length ≤ 8180)
    (hpa : mallocPhysCost rName.length ≤ pa) (hsa : mallocSlotsCost rName.length ≤ sa)
    (hstack : ptsToUninit (ab 0 + 272#64) 24 ∗ ptsToUninit (ab 0 + 296#64) 344 ∗
      ptsToUninit (ab 0 + 1184#64) 216 ∗ ptsToUninit (ab 0 + 1408#64) 40 ∗
      ptsToUninit (ab 0 + 2512#64) 216 ∗ ptsToUninit (ab 0 + 2816#64) 24 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : ∀ pa2 sa2, pa - mallocPhysCost rName.length ≤ pa2 → sa - mallocSlotsCost rName.length ≤ sa2 →
      PollReadyCiphertextResultOwn m.Block sretPtr none ∗
      CliAddressRef m.Block remotePtr dqR rName rDev ∗ m.Heap pa2 sa2 ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    RustVecVecU8Own m.Block (ab 0 + 272#64) .full [] ∗ OptSessionStructureOwn m.Block (ab 0 + 296#64) .full none ∗
    CliAddressRef m.Block remotePtr dqR rName rDev ∗
    ptsToUninit (ab 0 + 1184#64) 216 ∗ ptsToUninit (ab 0 + 1408#64) 40 ∗
    ptsToUninit (ab 0 + 2512#64) 216 ∗ ptsToUninit (ab 0 + 2816#64) 24 ∗
    m.Heap pa sa ∗ ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 13
      [.int .w64 sretPtr, .int .w64 (ab 0 + 88#64), .int .w64 (ab 0 + 2944#64),
       .int .w64 remotePtr, .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
  intro ext; dsimp only [encBlk]
  have ⟨h1408Al, h1408Bnd, h1408Ne, _⟩ := ab0_off_props hab habAl
  dsimp only [RustVecVecU8Own, RustVecU8SliceOwn, OptSessionStructureOwn, CliAddressRef]
  simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero, AtomSep.emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd]
  v5_unpack; rename_i prevCap prevBuf tail336 hpvAll h336p hrem32
  rcases hpvAll with ⟨_, _, hpv63, hpv24, hpvNe, _, hpvBnd⟩; have hl336 := h336p.2
  v5_split_uninit (ab 0 + 1408#64) into [24, 1, 7, 8]
  v5_split_uninit (ab 0 + 2512#64) into [16, 8, 192]
  v5_split_uninit (ab 0 + 2816#64) into [16, 8]
  prog_enter; prog_steps_block
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_sret rfl
    (encCall_str_clone m F K pops sops abortPre (ab 0) remotePtr (ab 0 + 1408#64) dqR rName pa sa)
    (sretPtr := ab 0 + 1408#64) (xs := [remotePtr]) rfl rfl
  · dsimp only [sretPre, regsOfGpr, RatchetEncrypt2.stringCloneVecSpec]
    apply entails_pure_frame ⟨rfl, rfl, hremNe, hremAl, h1408Ne, h1408Al, by omega, rlen_le_max_malloc hrLen, hpa, hsa⟩
    sep_frame; exact Entails.rfl
  · dsimp only [sretPost, regsOfGpr, RatchetEncrypt2.stringCloneVecSpec]
    v5_unpack; rename_i pa1 sa1 hpa1sa1; rcases hpa1sa1 with ⟨hpa1, hsa1⟩
    sep_rw [unfold_rustVecU8Own_full (ab 0 + 1408#64) rName]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    v5_unpack; rename_i cap buf hcapAll; rcases hcapAll with ⟨_, hLenLe, hCap63, hBufNe, hBufBnd⟩
    prog_steps_block 1
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 1433#64) 7 ∗ _)
      (elim_uninit_load (ab 0 + 1433#64) 7 _ fun bs7 hl7 => ?_)
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 2536#64) 192 ∗ _)
      (elim_uninit_load (ab 0 + 2536#64) 192 _ fun bs192 hl192 => ?_)
    prog_steps_block 12
    let sym4 := (progArch arm64V4Arch .erased MidProg.empty (ext : arm64V4Arch.EnvCtx) {} (fun o _ => onExit o)).symAddr (ext : arm64V4Arch.EnvCtx) 4
    let bs16 : List (BitVec 8) := [rDev] ++ bs7 ++ Arm64.leBytes64 sym4
    have hl16 : bs16.length = 16 := by simp [bs16, hl7, AtomSep.Pure.leBytes64_length]
    have hJoin16 := join_rdev_bs7_w64 (ab 0 + 1432#64) rDev hl7 sym4
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hJoin16
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.asInt, ProofLib.V4.Val.as64, ↓reduceDIte]
    sep_rw [Entails.of_eq hJoin16]; prog_steps_block
    rw [cap_add2_ne_zero hCap63, ite_true_eq]
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.as64, ↓reduceDIte]
    refine Entails.trans (by dsimp only [ptsToU128, ptsToU64]; sep_perm)
      (enc_b42 m F K pops sops abortPre (Q := Q) (cap := cap) (buf := buf)
        (prevCap := prevCap) (prevBuf := prevBuf) (tail336 := tail336) (bs16 := bs16) (bs192 := bs192)
        (pa1 := pa1) (sa1 := sa1) (stackRest := stackRest) (remP := remP)
        hab hsret248 hrem32 hLenLe hCap63 hBufNe hBufBnd hpv63 hpv24 hpvNe hpvBnd hl336 hl16 hl192
        hstack (hQ pa1 sa1 hpa1 hsa1))

end WaveDSessNotFound

private abbrev UnackResSlot (block : BitVec 64 → Nat → SepProp) (ab0 : BitVec 64) (sd : ProtoSessionData)
    (optUnack : Option (Option (BitVec 32) × Option (BitVec 32) × BitVec 64 × BitVec 32 × PublicKey × Option (List (BitVec 8)) × BitVec 32)) : SepProp :=
  match optUnack with
  | none =>
    LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.UnackItemsResultOwn (ab0 + 1408#64) (some none) ∗
    SessionStructureOwn block (ab0 + 296#64) (.own Qp.half) sd
  | some (opkId, kpkId, tvSec, tvNsec, bk, none, spkId) =>
    LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.UnackItemsResultOwn (ab0 + 1408#64)
      (some (some ⟨opkId, kpkId, tvSec, tvNsec, bk, none, spkId⟩)) ∗
    SessionStructureOwn block (ab0 + 296#64) (.own Qp.half) sd
  | some (opkId, kpkId, tvSec, tvNsec, bk, some ctBs, spkId) =>
    ∃ₛ ctPtr : BitVec 64, ∃ₛ dqCt : Dfrac, ∃ₛ restore : SepProp,
      LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.UnackItemsResultOwn (ab0 + 1408#64)
        (some (some ⟨opkId, kpkId, tvSec, tvNsec, bk, some (ctPtr, ctBs), spkId⟩)) ∗
      ptsTo ctPtr dqCt ctBs ∗ restore ∗
      ((ptsTo ctPtr dqCt ctBs ∗ restore) -∗ SessionStructureOwn block (ab0 + 296#64) (.own Qp.half) sd)

private abbrev EncHrmEval := HrmEval (CiphertextMessageVal × DirChanges × DirChanges × DirChanges)

private abbrev encDecodeIkEval (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (ptext rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8) (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8))
    (sd : ProtoSessionData) (otr : OutgoingTripleRatchet (List (BitVec 8))) : EncHrmEval :=
  match LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey sd.remoteIdentityPublic with
  | .error _ => .err
  | .ok remoteIk => ratchetEncFromUnack F K pops sops entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd otr remoteIk

private abbrev encSdEval (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (ptext rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8) (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8))
    (sd : ProtoSessionData) : EncHrmEval :=
  match pops.otrExtract sd with
  | .error _ => .err
  | .ok otr => encDecodeIkEval F K pops sops entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd otr

private abbrev encCurrEval (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (ptext rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8) (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8))
    (curr : Option ProtoSessionData) : EncHrmEval :=
  match (generalizing := false) curr with
  | none => .err
  | some sd => encSdEval F K pops sops entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd

private abbrev encOptRecEval (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (ptext rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8) (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8))
    (optRec : Option (Option ProtoSessionData)) : EncHrmEval :=
  match (generalizing := false) optRec with
  | some (some sd) => encSdEval F K pops sops entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd
  | _ => .err

private abbrev LoadOptPred (block : BitVec 64 → Nat → SepProp) (ab0 v84 v14 v16 v12 v6 : BitVec 64)
    (v10 : BitVec 128) (bs312 : List (BitVec 8)) (payloadP : SepProp) (optRec : Option (Option ProtoSessionData)) : Prop :=
  match (generalizing := false) optRec with
  | none => v84 = vecNoneNicheWord ∧ (payloadP ⊢ emp)
  | some curr =>
    ∃ prevCap : Nat, ∃ currBs336 : List (BitVec 8),
      v84 = BitVec.ofNat 64 prevCap ∧ v16 = 0#64 ∧
      prevCap < 2 ^ 63 ∧ 24 * prevCap < 2 ^ 63 ∧ v14 ≠ 0#64 ∧ v14.toNat % 8 = 0 ∧ v14.toNat + 24 * prevCap ≤ 2 ^ 64 ∧
      currBs336.length = 336 ∧
      v10 = word128OfBytesLE currBs336 0 ∧ v6 = word64OfBytesLE (currBs336.drop 16) 0 ∧
      bs312 = currBs336.drop 24 ∧
      (match (generalizing := false) curr with | none => v12 = vecNoneNicheWord | some _ => LibsignalBinary.Proofs.Cli.RatchetEncrypt1.IsVecCapWord v12) ∧
      (payloadP ⊢
        (if prevCap = 0 then emp else ptsToUninit v14 (24 * prevCap) ∗ block v14 (24 * prevCap)) ∗
        ((ptsToU64 (ab0 + 296#64) .full v12 ∗ ptsTo (ab0 + 304#64) .full currBs336) -∗
          OptSessionStructureOwn block (ab0 + 296#64) .full curr))

section WaveDMain
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
  (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortPre : SepProp)
  {ab : AllocaId → BitVec 64} {Q : List Val → SepProp}
  {sretPtr ptPtr remotePtr localPtr sessPtr idPtr nextPtr : BitVec 64}
  {dqPt dqR dqL dqFs dqTape : Dfrac} {tree : FsTree}
  {ptext rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
  {chIdOwn chIdPeers chSess : DirChanges} {tape : List (BitVec 8)}
  {pa sa : Nat} {remP : SepProp}
  (hab : (ab 0).toNat + 2944 ≤ 2 ^ 64) (habAl : (ab 0).toNat % 16 = 0)
  (hsret248 : sretPtr.toNat + 248 ≤ 2 ^ 64) (hid80 : idPtr.toNat + 80 ≤ 2 ^ 64)
  (hremNe : remotePtr ≠ 0#64) (hremAl : remotePtr.toNat % 8 = 0) (hlocNe : localPtr ≠ 0#64)
  (hptLt : ptext.length < 2 ^ 30)
include hab habAl hsret248 hid80 hremNe hremAl hlocNe hptLt

section WaveDInner
variable {stackRest : SepProp}
  (hrLen : rName.length ≤ 8180) (hchPeersLen : chIdPeers.length ≤ 64) (hchSessLen : chSess.length ≤ 64)
  (hvalidPeers : DirValidRead tree identitiesDirBytes chIdPeers rName)
include hrLen hchPeersLen hchSessLen hvalidPeers

private theorem enc_b18
    {sd : ProtoSessionData} {otr : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey}
    {optUnack : Option (Option (BitVec 32) × Option (BitVec 32) × BitVec 64 × BitVec 32 × PublicKey × Option (List (BitVec 8)) × BitVec 32)}
    {wDisc : BitVec 32}
    (hpqrLe : otr.pqrState.length ≤ 300000)
    (hunackEq : pops.unackEval sd = some optUnack)
    (hwDisc : match (generalizing := false) optUnack with
      | none => wDisc = 2#32 | some (opkId, _, _, _, _, _, _) => wDisc = if opkId.isSome then 1#32 else 0#32)
    (hpanDom : encPanDom F K pops sops otr tape)
    (hunackDom : encUnackDom F K sops ptext rName lName rDev lDev tape sd otr optUnack)
    (hpa : encUnackPhys pops sops ptext.length rName.length optUnack ≤ pa)
    (hsa : encUnackSlots pops sops ptext.length rName.length optUnack ≤ sa)
    (hstack : EncSpineUninit (ab 0) ∗ ptsToUninit (ab 0 + 2160#64) 784 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : (ratchetEncFromUnack F K pops sops tree.entries ptext rName rDev lName lDev
        chIdOwn chIdPeers chSess tape sd otr remoteIk).isPanic = false →
      ∀ pa2 sa2 : Nat,
        pa - encUnackPhys pops sops ptext.length rName.length optUnack ≤ pa2 →
        sa - encUnackSlots pops sops ptext.length rName.length optUnack ≤ sa2 →
      let ev := ratchetEncFromUnack F K pops sops tree.entries ptext rName rDev lName lDev
        chIdOwn chIdPeers chSess tape sd otr remoteIk
      EncEvalPost pl m.Block sretPtr idPtr sessPtr ev ∗
      EncBaseRes pl m.Block ptPtr remotePtr localPtr dqPt dqR dqL ptext rName lName rDev lDev ∗
      LibsignalBinary.Proofs.Cli.Coins.CoinsState pl dqTape
        (LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.spqrSendNextPtrAfter F K nextPtr otr.pqrState tape)
        (LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.spqrSendTapeAfter F K otr.pqrState tape) ∗
      fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2 ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    let ev := ratchetEncFromUnack F K pops sops tree.entries ptext rName rDev lName lDev
      chIdOwn chIdPeers chSess tape sd otr remoteIk
    RatchetEncRoCtx pl ∗ ptsToUninit (ab 0) 80 ∗ ptsToU64 (ab 0 + 80#64) .full (ab 0 + 296#64) ∗
    EncArgs pl (ab 0) ptPtr remotePtr localPtr sessPtr idPtr ptext.length ∗
    RustVecVecU8Own m.Block (ab 0 + 272#64) .full [] ∗
    ptsToU32 (ab 0 + 296#64 + 0x154#64) (.own Qp.half) sd.localRegistrationId ∗
    ((SessionStructureOwn m.Block (ab 0 + 296#64) (.own Qp.half) sd ∗
      ptsToU32 (ab 0 + 296#64 + 0x154#64) (.own Qp.half) sd.localRegistrationId) -∗
     SessionStructureOwn m.Block (ab 0 + 296#64) .full sd) ∗
    UnackResSlot m.Block (ab 0) sd optUnack ∗ ptsToUninit (ab 0 + 1496#64) 160 ∗
    ptsToU64 (ab 0 + 640#64) .full (ab 0 + 296#64) ∗
    OutgoingTripleRatchetOwn m.Block (ab 0 + 648#64) .full otr ∗
    IdentityKeyAt (ab 0 + 848#64) .full remoteIk ∗
    ptsToUninit (ab 0 + 880#64) 248 ∗ ptsToU8 (ab 0 + 1129#64) .full 1#8 ∗
    ptsToUninit (ab 0 + 1136#64) 16 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗
    ptsToUninit (ab 0 + 2160#64) 784 ∗
    EncCallerRes pl m.Block ptPtr remotePtr localPtr sessPtr idPtr nextPtr dqPt dqR dqL dqTape ptext rName lName rDev lDev chIdPeers chSess tape ∗
    (if ev.isPanic then abortPre else fsTreeOwn dqFs tree) ∗
    m.Heap pa sa ∗ ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 18
      [.int .w64 sretPtr, .int .w64 (ab 0 + 88#64), .int .w64 (wDisc.zeroExtend 64),
       .int .w64 (ab 0 + 2944#64), .int .w64 (ab 0 + 2232#64), .int .w64 (ab 0 + 88#64),
       .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 192#64),
       .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
  intro ext ev; dsimp only [encBlk, EncCallerRes]
  v5_split_uninit (ab 0) into [8, 12, 4, 8, 4, 4, 8, 4, 4, 8, 8, 8]
  v5_split_uninit (ab 0 + 2160#64) into [16, 16, 4, 4, 8, 24, 120, 24, 8, 24, 8, 24, 8, 24, 8, 24, 8, 216, 8, 36, 12, 32, 32, 96]
  cases optUnack with
  | none =>
    dsimp only [UnackResSlot, encUnackDom, encUnackPhys, encUnackSlots, encUnackKyberPhys, encUnackKyberSlots, Nat.zero_add] at hwDisc hunackDom hpa hsa hQ ⊢
    subst hwDisc
    have hPanEq : ev.isPanic = (otr.senderChainKey.index == BitVec.allOnes 32 ||
        sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)) :=
      RatchetEncrypt5.isPanic_unack_some_none F K pops sops tree.entries ptext rName rDev lName lDev
        chIdOwn chIdPeers chSess tape sd otr remoteIk hunackEq
    sep_rw [Entails.of_eq (congrArg (fun b => if b then abortPre else fsTreeOwn dqFs tree) hPanEq),
      AtomSep.sepImp_mp_symm
        (SessionStructureOwn m.Block (ab 0 + 296#64) (.own Qp.half) sd ∗
         ptsToU32 (ab 0 + 296#64 + 0x154#64) (.own Qp.half) sd.localRegistrationId)
        (SessionStructureOwn m.Block (ab 0 + 296#64) .full sd)]
    dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.UnackItemsResultOwn]
    v5_unpack; rename_i tail84 h84p; have hl84 := h84p.2
    have hSplit84 : ptsTo (ab 0 + 1412#64) .full tail84 =
        (ptsToU32 (ab 0 + 1412#64) .full (word32OfBytesLE tail84 0) ∗
         ptsToU64 (ab 0 + 1416#64) .full (word64OfBytesLE (tail84.drop 4) 0) ∗
         ptsToU64 (ab 0 + 1424#64) .full (word64OfBytesLE (tail84.drop 12) 0) ∗
         ptsToU32 (ab 0 + 1432#64) .full (word32OfBytesLE (tail84.drop 20) 0) ∗
         ptsToU128 (ab 0 + 1436#64) .full (word128OfBytesLE (tail84.drop 24) 0) ∗
         ptsToU128 (ab 0 + 1452#64) .full (word128OfBytesLE (tail84.drop 40) 0) ∗
         ptsToU32 (ab 0 + 1468#64) .full (word32OfBytesLE (tail84.drop 56) 0) ∗
         ptsTo (ab 0 + 1472#64) .full (tail84.drop 60)) := by
      rw [RatchetEncrypt5.split_ptsTo_word32 (ab 0 + 1412#64) (n := 80) hl84,
          RatchetEncrypt1.split_ptsTo_word64 ((ab 0 + 1412#64) + 4#64) (n := 72) (by simp [hl84]),
          RatchetEncrypt1.split_ptsTo_word64 (((ab 0 + 1412#64) + 4#64) + 8#64) (n := 64) (by simp [hl84]),
          RatchetEncrypt5.split_ptsTo_word32 ((((ab 0 + 1412#64) + 4#64) + 8#64) + 8#64) (n := 60) (by simp [hl84]),
          RatchetEncrypt1.split_ptsTo_word128 (((((ab 0 + 1412#64) + 4#64) + 8#64) + 8#64) + 4#64) (n := 44) (by simp [hl84]),
          RatchetEncrypt1.split_ptsTo_word128 ((((((ab 0 + 1412#64) + 4#64) + 8#64) + 8#64) + 4#64) + 16#64) (n := 28) (by simp [hl84]),
          RatchetEncrypt5.split_ptsTo_word32 (((((((ab 0 + 1412#64) + 4#64) + 8#64) + 8#64) + 4#64) + 16#64) + 16#64) (n := 24) (by simp [hl84])]
      simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
    rw [show ab 0 + 1408#64 + 4#64 = ab 0 + 1412#64 by bv_omega, hSplit84]
    prog_enter; prog_steps_block
    v5_split_uninit (ab 0 + 1496#64) into [112, 48]
    v5_split_uninit (ab 0 + 2816#64) into [24, 8]
    dsimp only [EncBaseRes]
    sep_rw [cliAddressOwn_split_ref remotePtr dqR rName rDev]
    v5_unpack; rename_i pad7 hremPad; rcases hremPad with ⟨_, hpad7⟩
    sep_rw [Entails.of_eq hSplit84.symm]
    have hP1408 : ptsToU32 (ab 0 + 1408#64) .full 2#32 ∗ ptsTo (ab 0 + 1412#64) .full tail84 ∗
        ptsToUninit (ab 0 + 1496#64) 112 ⊢ |==> ptsToUninit (ab 0 + 1408#64) 200 := by enc_forget_uninit
    dsimp only [EncArgs, ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.as64, ProofLib.V4.Val.asInt, ↓reduceDIte]
    refine' Entails.trans ?_
      (enc_b19 m F K pops sops abortPre (Q := Q) (chIdOwn := chIdOwn) (pa := pa) (sa := sa)
        (remP := ptsTo (remotePtr + 25#64) dqR pad7 ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗ remP)
        hab habAl hsret248 hid80 hremNe hremAl hrLen hchPeersLen hchSessLen hvalidPeers
        hptLt hpqrLe hpanDom hunackDom.1 hunackDom.2 (by omega) (by omega) hP1408 ?_ ?_)
    · dsimp only [EncFinishHdr, EncFinishScratch]; sep_frame; exact Entails.rfl
    · enc_hstack hstack
    · intro hNoPan pa2 sa2 hpa2 hsa2
      have hEvEq : ev = match sops.otrEncryptEval F K otr ptext none (coinsTapePad tape) with
          | .error _ => HrmEval.err
          | .ok (sm, otr') => ratchetEncFinish sops tree.entries rName rDev chIdOwn chIdPeers chSess [] sd (.signal sm sm.addresses) remoteIk otr' := by
        dsimp only [ev, ratchetEncFromUnack]; simp only [hunackEq, hNoPan, Bool.false_eq_true, ↓reduceIte]; rfl
      sep_rw [cliAddressRef_join_own remotePtr dqR rName rDev hpad7]
      refine Entails.trans ?_ (hQ (by rw [hPanEq]; exact hNoPan) pa2 sa2 (by omega) (by omega))
      dsimp only [EncBaseRes]; rw [← hEvEq]; sep_perm
  | some tup =>
    rcases tup with ⟨opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId⟩
    dsimp only [encUnackDom, encUnackPhys, encUnackSlots, encUnackKyberPhys, encUnackKyberSlots] at hwDisc hunackDom hpa hsa hQ ⊢
    rcases hunackDom with ⟨hts0, htsLt, hnsec, hctLenMax, hsendPre, hpostDom⟩
    have ⟨hSlt, _⟩ := RatchetEncrypt5.add_2592000_pos hts0 htsLt
    have hPanEq : ev.isPanic = (otr.senderChainKey.index == BitVec.allOnes 32 ||
        sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)) :=
      RatchetEncrypt5.isPanic_unack_prekey F K pops sops tree.entries ptext rName rDev lName lDev
        chIdOwn chIdPeers chSess tape sd otr remoteIk hunackEq hSlt
    sep_rw [Entails.of_eq (congrArg (fun b => if b then abortPre else fsTreeOwn dqFs tree) hPanEq)]
    have hUnackCases : UnackResSlot m.Block (ab 0) sd (some (opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId)) ⊢
        ∃ₛ (kyberCtSlice : Option (BitVec 64 × List (BitVec 8))) (dqCt : Dfrac) (restore : SepProp),
          ⌜(kyberCtSlice.map Prod.snd = kyberCtOpt) ∧
           (match (generalizing := false) kyberCtSlice with
            | none => True
            | some (ctPtr, ctBs) => ctPtr ≠ 0#64 ∧ ctPtr.toNat + ctBs.length ≤ 2 ^ 64 ∧
                ctBs.length ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ)⌝ ∗
          LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.UnackItemsResultOwn (ab 0 + 1408#64)
            (some (some ⟨opkId, kpkId, tvSec, tvNsec, bk, kyberCtSlice, spkId⟩)) ∗
          (match (generalizing := false) kyberCtSlice with | none => emp | some (ctPtr, ctBs) => ptsTo ctPtr dqCt ctBs) ∗
          restore ∗
          (((match (generalizing := false) kyberCtSlice with | none => emp | some (ctPtr, ctBs) => ptsTo ctPtr dqCt ctBs) ∗ restore) -∗
            SessionStructureOwn m.Block (ab 0 + 296#64) (.own Qp.half) sd) := by
      cases kyberCtOpt with
      | none =>
        dsimp only [UnackResSlot]
        refine Entails.trans ?_ (sepExists_intro _ none); refine Entails.trans ?_ (sepExists_intro _ .full)
        refine Entails.trans ?_ (sepExists_intro _ (SessionStructureOwn m.Block (ab 0 + 296#64) (.own Qp.half) sd))
        refine pure_sepConj_intro_left ⟨rfl, trivial⟩ ?_; simp only [AtomSep.emp_sepConj]
        exact sepConj_mono_right _ (Entails.trans (Entails.of_eq (AtomSep.sepConj_emp _).symm)
          (sepConj_mono_right _ (sepImp_intro (Entails.of_eq (AtomSep.emp_sepConj _)))))
      | some ctBs =>
        dsimp only [UnackResSlot]; v5_unpack; rename_i ctPtr dqCt restore
        have hExtract : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.UnackItemsResultOwn (ab 0 + 1408#64)
            (some (some ⟨opkId, kpkId, tvSec, tvNsec, bk, some (ctPtr, ctBs), spkId⟩)) ⊢
            ⌜ctPtr ≠ 0#64 ∧ ctBs.length < 2 ^ 63 ∧ ctPtr.toNat + ctBs.length ≤ 2 ^ 64⌝ ∗
            LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.UnackItemsResultOwn (ab 0 + 1408#64)
              (some (some ⟨opkId, kpkId, tvSec, tvNsec, bk, some (ctPtr, ctBs), spkId⟩)) := by
          dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.UnackItemsResultOwn]
          v5_unpack; rename_i padTs4 padEnd4 hP1 hctAll
          refine pure_sepConj_intro_left hctAll ?_; refine Entails.trans ?_ (sepExists_intro _ padTs4)
          refine Entails.trans ?_ (sepExists_intro _ padEnd4); refine pure_sepConj_intro_left hP1 ?_
          have hP2 : ptsToU64 (ab 0 + 1408#64 + 64#64) .full ctPtr ∗ ptsToU64 (ab 0 + 1408#64 + 72#64) .full (BitVec.ofNat 64 ctBs.length) ⊢
              ⌜ctPtr ≠ 0#64 ∧ ctBs.length < 2 ^ 63 ∧ ctPtr.toNat + ctBs.length ≤ 2 ^ 64⌝ ∗
              ptsToU64 (ab 0 + 1408#64 + 64#64) .full ctPtr ∗ ptsToU64 (ab 0 + 1408#64 + 72#64) .full (BitVec.ofNat 64 ctBs.length) :=
            pure_sepConj_intro_left hctAll Entails.rfl
          sep_rw [hP2]; sep_perm
        sep_rw [hExtract]; v5_unpack; rename_i hctAll; rcases hctAll with ⟨hctNe, _, hctPow⟩
        refine Entails.trans ?_ (sepExists_intro _ (some (ctPtr, ctBs)))
        refine Entails.trans ?_ (sepExists_intro _ dqCt); refine Entails.trans ?_ (sepExists_intro _ restore)
        exact pure_sepConj_intro_left ⟨rfl, hctNe, hctPow, hctLenMax⟩ (by dsimp only; sep_perm)
    sep_rw [hUnackCases]
    v5_unpack; rename_i kyberCtSlice dqCt restore hSliceP; rcases hSliceP with ⟨hSliceMap, hctBnd⟩
    dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.UnackItemsResultOwn]
    v5_unpack; rename_i padTs4 padEnd4 hP1408b; rcases hP1408b with ⟨_, hpadTs, hpadEnd⟩
    dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt]
    sep_rw [optPreKeyId_as_u64 (ab 0 + 1408#64 + 8#64) kpkId, RatchetEncrypt5.optPreKeyId_as_u32_pair (ab 0 + 1408#64) opkId]
    v5_unpack; rename_i wOpkId kpkWord hwOpk hkpkW _
    have hl36 : (padTs4 ++ bk.bytes.toList).length = 36 := by simp [hpadTs]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hJoin36 : ptsTo (ab 0 + 1436#64) .full padTs4 ∗ ptsTo (ab 0 + 1440#64) .full bk.bytes.toList =
        (ptsToU128 (ab 0 + 1436#64) .full (word128OfBytesLE (padTs4 ++ bk.bytes.toList) 0) ∗
         ptsToU128 (ab 0 + 1452#64) .full (word128OfBytesLE ((padTs4 ++ bk.bytes.toList).drop 16) 0) ∗
         ptsToU32 (ab 0 + 1468#64) .full (word32OfBytesLE ((padTs4 ++ bk.bytes.toList).drop 32) 0)) := by
      have ha := ptsTo_append (addr := ab 0 + 1436#64) (dq := .full) (bs1 := padTs4) (bs2 := bk.bytes.toList) (by simp [hpadTs])
      simp only [hpadTs, BitVec.add_assoc, BitVec.reduceAdd] at ha
      rw [← ha, split_ptsTo_36_unack (ab 0 + 1436#64) hl36]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq hJoin36]
    prog_enter; prog_steps_block
    have hNot2 : (!(wDisc - 2#32 == 0#32)) = true := by
      rw [hwDisc]; cases opkId with | none => decide | some _ => simp only [Option.isSome_some]; decide
    rw [hNot2, ite_true_eq]
    have hJoin2160 := (split_ptsTo_36_unack (ab 0 + 2160#64) hl36).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hJoin2160
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.asInt, ↓reduceDIte]
    sep_rw [Entails.of_eq hJoin2160]
    have hP1408 : ptsToU32 (ab 0 + 1408#64) .full (if opkId.isSome then 1#32 else 0#32) ∗
        ptsToU32 (ab 0 + 1412#64) .full wOpkId ∗ ptsToU64 (ab 0 + 1416#64) .full kpkWord ∗
        ptsToU64 (ab 0 + 1424#64) .full tvSec ∗ ptsToU32 (ab 0 + 1432#64) .full tvNsec ∗
        ptsToU128 (ab 0 + 1436#64) .full (word128OfBytesLE (padTs4 ++ bk.bytes.toList) 0) ∗
        ptsToU128 (ab 0 + 1452#64) .full (word128OfBytesLE ((padTs4 ++ bk.bytes.toList).drop 16) 0) ∗
        ptsToU32 (ab 0 + 1468#64) .full (word32OfBytesLE ((padTs4 ++ bk.bytes.toList).drop 32) 0) ⊢
        |==> (ptsToUninit (ab 0 + 1408#64) 24 ∗ ptsToUninit (ab 0 + 1432#64) 40) := by enc_forget_uninit
    have ⟨hKyberEq, hCostPhysEq, hCostSlotsEq⟩ :
        (match (generalizing := false) kpkId, kyberCtSlice with | some id, some (_, bs) => some ({ preKeyId := id, ciphertext := bs } : KyberPayload) | _, _ => none) =
          (match (generalizing := false) kpkId, kyberCtOpt with | some id, some bs => some ({ preKeyId := id, ciphertext := bs } : KyberPayload) | _, _ => none) ∧
        (match (generalizing := false) kpkId, kyberCtSlice with | some _, some (_, bs) => if bs.length = 0 then 0 else mallocPhysCost bs.length | _, _ => 0) =
          (match (generalizing := false) kpkId, kyberCtOpt with | some _, some bs => if bs.length = 0 then 0 else mallocPhysCost bs.length | _, _ => 0) ∧
        (match (generalizing := false) kpkId, kyberCtSlice with | some _, some (_, bs) => if bs.length = 0 then 0 else mallocSlotsCost bs.length | _, _ => 0) =
          (match (generalizing := false) kpkId, kyberCtOpt with | some _, some bs => if bs.length = 0 then 0 else mallocSlotsCost bs.length | _, _ => 0) := by
      subst hSliceMap; cases kpkId <;> cases kyberCtSlice with | none => exact ⟨rfl, rfl, rfl⟩ | some p => rcases p with ⟨_, _⟩; exact ⟨rfl, rfl, rfl⟩
    have hRestore44 : (match (generalizing := false) kyberCtSlice with | none => emp | some (ctPtr, ctBs) => ptsTo ctPtr dqCt ctBs) ∗
        ptsToU32 (ab 0 + 296#64 + 0x154#64) (.own Qp.half) sd.localRegistrationId ∗
        (restore ∗ (((match (generalizing := false) kyberCtSlice with | none => emp | some (ctPtr, ctBs) => ptsTo ctPtr dqCt ctBs) ∗ restore) -∗ SessionStructureOwn m.Block (ab 0 + 296#64) (.own Qp.half) sd) ∗
          ((SessionStructureOwn m.Block (ab 0 + 296#64) (.own Qp.half) sd ∗ ptsToU32 (ab 0 + 296#64 + 0x154#64) (.own Qp.half) sd.localRegistrationId) -∗ SessionStructureOwn m.Block (ab 0 + 296#64) .full sd)) ⊢
        SessionStructureOwn m.Block (ab 0 + 296#64) .full sd := by
      sep_rw [AtomSep.sepImp_mp_symm ((match (generalizing := false) kyberCtSlice with | none => emp | some (ctPtr, ctBs) => ptsTo ctPtr dqCt ctBs) ∗ restore) (SessionStructureOwn m.Block (ab 0 + 296#64) (.own Qp.half) sd),
        AtomSep.sepImp_mp_symm (SessionStructureOwn m.Block (ab 0 + 296#64) (.own Qp.half) sd ∗ ptsToU32 (ab 0 + 296#64 + 0x154#64) (.own Qp.half) sd.localRegistrationId) (SessionStructureOwn m.Block (ab 0 + 296#64) .full sd)]
      exact Entails.rfl
    have hwDiscZext : wDisc.zeroExtend 64 = if opkId.isSome then 1#64 else 0#64 := by rw [hwDisc]; cases opkId <;> simp
    dsimp only [EncArgs]
    refine' Entails.trans ?_ (Entails.trans
      (enc_b44 m F K pops sops abortPre (Q := Q) (chIdOwn := chIdOwn) (opkId := opkId) (kpkId := kpkId)
        (kyberCtSlice := kyberCtSlice) (pa := pa) (sa := sa) (remP := remP)
        hab habAl hsret248 hid80 hremNe hremAl hrLen hchPeersLen hchSessLen hvalidPeers
        hlocNe hptLt hpqrLe hpanDom hsendPre
        (fun sm otr' h => by rw [hKyberEq]; exact hpostDom sm otr' h)
        (fun id h => by rw [h] at hwOpk; exact hwOpk)
        hkpkW hts0 htsLt hnsec hpadTs hpadEnd hctBnd hRestore44
        (by rw [hCostPhysEq]; exact hpa) (by rw [hCostSlotsEq]; exact hsa) hP1408 ?_ ?_)
      (Entails.of_eq (congrArg
        (fun w => encBlk onExit ext ab Q 44
          [.int .w64 sretPtr, .int .w64 (ab 0 + 88#64), .int .w64 w, .int .w64 (ab 0 + 2944#64),
           .int .w64 (tvNsec.zeroExtend 64), .int .w64 (ab 0 + 2232#64), .int .w64 (ab 0 + 1408#64),
           .int .w64 tvSec, .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64),
           .int .w64 (wOpkId.zeroExtend 64), .int .w64 kpkWord]) hwDiscZext.symm)))
    · dsimp only [EncFinishHdrNoSd, EncFinishScratch]
      cases kyberCtSlice with
      | none => simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.emp_sepConj]; sep_frame; exact Entails.rfl
      | some p => rcases p with ⟨ctPtr, ctBs⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
    · enc_hstack hstack
    · intro hNoPan pa2 sa2 hpa2 hsa2
      have hEvEq : ev =
          match sops.otrEncryptEval F K otr ptext
              (serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32))
              (coinsTapePad tape) with
          | .error _ => .err
          | .ok (sm, otr') =>
            match pops.pksmBuild otr'.sessionVersion sd.localRegistrationId opkId spkId
                (match (generalizing := false) kpkId, kyberCtSlice with | some id, some (_, bs) => some ⟨id, bs⟩ | _, _ => none)
                bk otr'.localIdentityKey sm with
            | .error _ => .err
            | .ok pm => ratchetEncFinish sops tree.entries rName rDev chIdOwn chIdPeers chSess [] sd (.preKey pm sm.addresses) remoteIk otr' := by
        dsimp only [ev, ratchetEncFromUnack]; rw [hunackEq]; dsimp only
        rw [hSlt, hNoPan]; simp only [Bool.false_eq_true, ↓reduceIte]
        cases sops.otrEncryptEval F K otr ptext (serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32)) (coinsTapePad tape) with
        | error _ => rfl | ok p => rcases p with ⟨sm, otr'⟩; dsimp only; rw [hKyberEq]; cases kpkId <;> cases kyberCtOpt <;> rfl
      refine Entails.trans ?_ (hQ (by rw [hPanEq]; exact hNoPan) pa2 sa2 (by rw [← hCostPhysEq]; exact hpa2) (by rw [← hCostSlotsEq]; exact hsa2))
      rw [← hEvEq]; sep_perm

/-! ## 6. Wave D Main Spine (`b17`, `b16`, `b15`, `b14`, `b12`, `b11`, `b5`, `b0`) -/

private theorem enc_b17
    {sd : ProtoSessionData} {otr : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey} {P1408 : SepProp}
    (hpqrLe : otr.pqrState.length ≤ 300000)
    (hppkTs : ∀ p, sd.pendingPreKey = some p → p.timestamp.toNat < 2 ^ 63)
    (hpanDom : encPanDom F K pops sops otr tape)
    (hunackDom : match pops.unackEval sd with | none => True | some opt => encUnackDom F K sops ptext rName lName rDev lDev tape sd otr opt)
    (hpa : encSdUnackPhys pops sops ptext.length rName.length sd ≤ pa)
    (hsa : encSdUnackSlots pops sops ptext.length rName.length sd ≤ sa)
    (hP1408 : P1408 ⊢ |==> ptsToUninit (ab 0 + 1408#64) 88)
    (hstack : EncSpineUninit (ab 0) ∗ ptsToUninit (ab 0 + 2152#64) 792 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : (ratchetEncFromUnack F K pops sops tree.entries ptext rName rDev lName lDev
        chIdOwn chIdPeers chSess tape sd otr remoteIk).isPanic = false →
      ∀ pa2 sa2 : Nat,
        pa - encSdUnackPhys pops sops ptext.length rName.length sd ≤ pa2 →
        sa - encSdUnackSlots pops sops ptext.length rName.length sd ≤ sa2 →
      let ev := ratchetEncFromUnack F K pops sops tree.entries ptext rName rDev lName lDev
        chIdOwn chIdPeers chSess tape sd otr remoteIk
      EncEvalPost pl m.Block sretPtr idPtr sessPtr ev ∗
      EncBaseRes pl m.Block ptPtr remotePtr localPtr dqPt dqR dqL ptext rName lName rDev lDev ∗
      EncCoinsEx pl dqTape ∗ fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2 ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    let ev := ratchetEncFromUnack F K pops sops tree.entries ptext rName rDev lName lDev
      chIdOwn chIdPeers chSess tape sd otr remoteIk
    let rbs := remoteIk.publicKey.bytes.toList
    RatchetEncRoCtx pl ∗ ptsToUninit (ab 0) 80 ∗ ptsToU64 (ab 0 + 80#64) .full (ab 0 + 296#64) ∗
    EncArgs pl (ab 0) ptPtr remotePtr localPtr sessPtr idPtr ptext.length ∗
    RustVecVecU8Own m.Block (ab 0 + 272#64) .full [] ∗
    SessionStructureOwn m.Block (ab 0 + 296#64) .full sd ∗
    ptsToU64 (ab 0 + 640#64) .full (ab 0 + 296#64) ∗
    OutgoingTripleRatchetOwn m.Block (ab 0 + 648#64) .full otr ∗
    ptsToUninit (ab 0 + 848#64) 280 ∗ ptsToU8 (ab 0 + 1129#64) .full 1#8 ∗
    ptsToUninit (ab 0 + 1136#64) 16 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗
    P1408 ∗ ptsToUninit (ab 0 + 1496#64) 160 ∗
    ptsToU32 (ab 0 + 2152#64) .full (word32OfBytesLE rbs 0) ∗
    ptsToU16 (ab 0 + 2156#64) .full (word16OfBytesLE (rbs.drop 4) 0) ∗
    ptsToUninit (ab 0 + 2158#64) 658 ∗
    ptsToU64 (ab 0 + 2816#64) .full (word64OfBytesLE (rbs.drop 22) 0) ∗
    ptsToU16 (ab 0 + 2824#64) .full (word16OfBytesLE (rbs.drop 30) 0) ∗
    ptsToUninit (ab 0 + 2826#64) 118 ∗
    EncCallerRes pl m.Block ptPtr remotePtr localPtr sessPtr idPtr nextPtr dqPt dqR dqL dqTape ptext rName lName rDev lDev chIdPeers chSess tape ∗
    (if ev.isPanic then abortPre else fsTreeOwn dqFs tree) ∗
    m.Heap pa sa ∗ ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 17
      [.int .w64 (word64OfBytesLE (rbs.drop 6) 0), .int .w64 sretPtr,
       .int .w64 (ab 0 + 88#64), .int .w64 (ab 0 + 88#64), .int .w64 (ab 0 + 2944#64),
       .int .w64 (ab 0 + 2232#64), .int .w64 (ab 0 + 88#64), .int .w64 (ab 0 + 1408#64),
       .int .w64 (ab 0 + 192#64), .int .w64 (ab 0 + 1184#64),
       .int .w64 (ab 0 + 2512#64), .int .w64 (word64OfBytesLE (rbs.drop 14) 0)] := by
  intro ext ev rbs; dsimp only [encBlk]
  have ⟨h1408Al, h1408Bnd, _, _⟩ := ab0_off_props hab habAl
  v5_split_uninit (ab 0 + 848#64) into [4, 2, 8, 8, 8, 2, 248]
  prog_enter; prog_steps_block
  have hRikJoin : ptsToU32 (ab 0 + 848#64) .full (word32OfBytesLE rbs 0) ∗
      ptsToU16 (ab 0 + 852#64) .full (word16OfBytesLE (rbs.drop 4) 0) ∗
      ptsToU64 (ab 0 + 854#64) .full (word64OfBytesLE (rbs.drop 6) 0) ∗
      ptsToU64 (ab 0 + 862#64) .full (word64OfBytesLE (rbs.drop 14) 0) ∗
      ptsToU64 (ab 0 + 870#64) .full (word64OfBytesLE (rbs.drop 22) 0) ∗
      ptsToU16 (ab 0 + 878#64) .full (word16OfBytesLE (rbs.drop 30) 0) ⊢
      IdentityKeyAt (ab 0 + 848#64) .full remoteIk := by
    dsimp only [IdentityKeyAt, LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt, ptsToU16]
    refine pure_sepConj_intro_left (ptr_add_bnd (by omega)) ?_
    rw [RatchetEncrypt5.split_idKey32_rik (ab 0 + 848#64) remoteIk]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64, ProofLib.V4.Val.asInt, ↓reduceDIte]
  sep_rw [hRikJoin, split_sessionStructure_localReg m.Block (ab 0 + 296#64) sd]
  v5_split_uninit (ab 0 + 2158#64) into [2, 656]
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_sret_bupd rfl
    (encCall_unack_items m F K pops sops abortPre (ab 0) (ab 0 + 1408#64) (ab 0 + 296#64) (.own Qp.half) sd)
    (sretPtr := ab 0 + 1408#64) (xs := [ab 0 + 296#64]) rfl rfl
  · dsimp only [sretPre, regsOfGpr, sessionStateUnackItemsSpec]
    have h2160 : ptsToUninit (ab 0 + 2160#64) 656 ∗
        ptsToU64 (ab 0 + 2816#64) .full (word64OfBytesLE (rbs.drop 22) 0) ∗
        ptsToU16 (ab 0 + 2824#64) .full (word16OfBytesLE (rbs.drop 30) 0) ∗
        ptsToUninit (ab 0 + 2826#64) 118 ⊢ |==> ptsToUninit (ab 0 + 2160#64) 784 := by enc_forget_uninit
    sep_rw [hP1408, h2160]
    refine Entails.trans ?_ (bupd_intro _)
    apply entails_pure_frame ⟨rfl, rfl, h1408Al, by omega, hppkTs⟩; sep_frame; exact Entails.rfl
  · dsimp only [sretPost, regsOfGpr, sessionStateUnackItemsSpec]
    cases hunack : pops.unackEval sd with
    | none =>
      have hEvErr : ev = .err := by dsimp only [ev, ratchetEncFromUnack]; rw [hunack]
      have hPanF : ev.isPanic = false := by rw [hEvErr]; rfl
      rw [hPanF]; simp only [Bool.false_eq_true, ↓reduceIte]
      sep_rw [AtomSep.sepImp_mp_symm
        (SessionStructureOwn m.Block (ab 0 + 296#64) (.own Qp.half) sd ∗
         ptsToU32 (ab 0 + 296#64 + 0x154#64) (.own Qp.half) sd.localRegistrationId)
        (SessionStructureOwn m.Block (ab 0 + 296#64) .full sd)]
      dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.UnackItemsResultOwn]
      v5_unpack; rename_i pad4 tail64 w0 w1 hUnNone; rcases hUnNone with ⟨_, hl4, hl64, _, _, _⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps_block
      v5_split_uninit (ab 0 + 2160#64) into [352, 216, 216]
      refine' Entails.trans ?_
        (enc_b22 m F K pops sops abortPre (Q := Q) (sretPtr := sretPtr)
          (w0 := w0) (w1 := BitVec.ofNat 64 w1.length) (pa := pa) (sa := sa)
          (optOtr := some otr) (optSd := some sd)
          (remP := EncCallerRes pl m.Block ptPtr remotePtr localPtr sessPtr idPtr nextPtr dqPt dqR dqL dqTape ptext rName lName rDev lDev chIdPeers chSess tape ∗
            fsTreeOwn dqFs tree ∗ ptsTo w0 .discarded w1 ∗ remP)
          hab hsret248 ?_ ?_)
      · dsimp only [OptOtrSlot, OptSessionStructureOwn]; sep_frame; exact Entails.rfl
      · enc_hstack hstack
      · refine Entails.trans ?_ (hQ hPanF pa sa (by omega) (by omega))
        dsimp only [ratchetEncFromUnack, EncCallerRes]; rw [hunack]
        sep_rw [encEvalPost_err_intro, encCoinsEx_intro]; sep_cancel
    | some optUnack =>
      have ⟨wDisc, hwDisc, hwDiscNe⟩ : ∃ wDisc : BitVec 32,
          (match (generalizing := false) optUnack with
           | none => wDisc = 2#32 | some (opkId, _, _, _, _, _, _) => wDisc = if opkId.isSome then 1#32 else 0#32) ∧
          (wDisc + 1#32 == 0#32) = false := by
        cases optUnack with
        | none => exact ⟨2#32, rfl, by decide⟩
        | some tup => rcases tup with ⟨opkId, _, _, _, _, _, _⟩; exact ⟨if opkId.isSome then 1#32 else 0#32, rfl, by cases opkId <;> simp⟩
      have hBackOpk : ∀ (opkId : Option (BitVec 32)) (wOpkId : BitVec 32),
          (match opkId with | none => True | some id => wOpkId = id) →
          ptsToU32 (ab 0 + 1408#64) .full (if opkId.isSome then 1#32 else 0#32) ∗
          ptsToU32 (ab 0 + 1408#64 + 4#64) .full wOpkId ⊢ OptPreKeyIdAt (ab 0 + 1408#64) .full opkId := by
        intro opkId wOpkId hwOpk
        cases opkId with
        | none =>
          dsimp only [OptPreKeyIdAt]; refine Entails.trans ?_ (sepExists_intro _ (Arm64.leBytes32 wOpkId))
          exact pure_sepConj_intro_left ⟨by omega, AtomSep.Pure.leBytes32_length _⟩ Entails.rfl
        | some id => dsimp only [OptPreKeyIdAt]; rw [hwOpk]; exact pure_sepConj_intro_left (ptr_add_bnd (by omega)) Entails.rfl
      have hReadDisc : UnackResSlot m.Block (ab 0) sd optUnack ⊢
          ∃ₛ rest1408 : SepProp, ptsToU32 (ab 0 + 1408#64) .full wDisc ∗ rest1408 ∗
            ((ptsToU32 (ab 0 + 1408#64) .full wDisc ∗ rest1408) -∗ UnackResSlot m.Block (ab 0) sd optUnack) := by
        cases optUnack with
        | none =>
          dsimp only [UnackResSlot, LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.UnackItemsResultOwn] at hwDisc ⊢; subst hwDisc
          v5_unpack; rename_i tail84 hP
          refine Entails.trans ?_ (sepExists_intro _ (ptsTo (ab 0 + 1408#64 + 4#64) .full tail84 ∗ SessionStructureOwn m.Block (ab 0 + 296#64) (.own Qp.half) sd))
          refine Entails.trans (by sep_perm : _ ⊢ ptsToU32 (ab 0 + 1408#64) .full 2#32 ∗ _ ∗ emp)
            (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
          refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ tail84))
          exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left hP Entails.rfl))
        | some tup =>
          rcases tup with ⟨opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId⟩; dsimp only at hwDisc; subst hwDisc
          have hReadSlice : ∀ (kyberCtSlice : Option (BitVec 64 × List (BitVec 8))),
              LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.UnackItemsResultOwn (ab 0 + 1408#64)
                (some (some ⟨opkId, kpkId, tvSec, tvNsec, bk, kyberCtSlice, spkId⟩)) ⊢
              ∃ₛ r1 : SepProp, ptsToU32 (ab 0 + 1408#64) .full (if opkId.isSome then 1#32 else 0#32) ∗ r1 ∗
                ((ptsToU32 (ab 0 + 1408#64) .full (if opkId.isSome then 1#32 else 0#32) ∗ r1) -∗
                  LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.UnackItemsResultOwn (ab 0 + 1408#64)
                    (some (some ⟨opkId, kpkId, tvSec, tvNsec, bk, kyberCtSlice, spkId⟩))) := fun kyberCtSlice => by
            dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.UnackItemsResultOwn]
            refine sepExists_elim fun padTs4 => sepExists_elim fun padEnd4 => pure_sepConj_elim_left fun hP => ?_
            sep_rw [RatchetEncrypt5.optPreKeyId_as_u32_pair (ab 0 + 1408#64) opkId]
            rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun wOpkId => ?_
            rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun hwOpk => ?_
            let r1 : SepProp := ptsToU32 (ab 0 + 1408#64 + 4#64) .full wOpkId ∗ OptPreKeyIdAt (ab 0 + 1408#64 + 8#64) .full kpkId ∗
              ptsToU64 (ab 0 + 1408#64 + 16#64) .full tvSec ∗ ptsToU32 (ab 0 + 1408#64 + 24#64) .full tvNsec ∗
              ptsTo (ab 0 + 1408#64 + 28#64) .full padTs4 ∗ LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (ab 0 + 1408#64 + 32#64) .full bk ∗
              (match (generalizing := false) kyberCtSlice with
               | none => ∃ₛ t8 : List (BitVec 8), ⌜t8.length = 8⌝ ∗ ptsToU64 (ab 0 + 1408#64 + 64#64) .full 0#64 ∗ ptsTo (ab 0 + 1408#64 + 72#64) .full t8
               | some (ctPtr, ctBs) => ⌜ctPtr ≠ 0#64 ∧ ctBs.length < 2 ^ 63 ∧ ctPtr.toNat + ctBs.length ≤ 2 ^ 64⌝ ∗
                   ptsToU64 (ab 0 + 1408#64 + 64#64) .full ctPtr ∗ ptsToU64 (ab 0 + 1408#64 + 72#64) .full (BitVec.ofNat 64 ctBs.length)) ∗
              ptsToU32 (ab 0 + 1408#64 + 80#64) .full spkId ∗ ptsTo (ab 0 + 1408#64 + 84#64) .full padEnd4
            refine Entails.trans ?_ (sepExists_intro _ r1)
            refine Entails.trans (by dsimp only [r1]; cases kyberCtSlice <;> dsimp only <;> sep_perm : _ ⊢ ptsToU32 (ab 0 + 1408#64) .full (if opkId.isSome then 1#32 else 0#32) ∗ r1 ∗ emp)
              (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
            dsimp only [r1]; refine Entails.trans ?_ (sepExists_intro _ padTs4); refine Entails.trans ?_ (sepExists_intro _ padEnd4)
            refine pure_sepConj_intro_left hP ?_; sep_rw [hBackOpk opkId wOpkId hwOpk]; cases kyberCtSlice <;> dsimp only <;> sep_perm
          cases kyberCtOpt with
          | none =>
            dsimp only [UnackResSlot]; sep_rw [hReadSlice none]; v5_unpack; rename_i r1
            let uOwn := LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.UnackItemsResultOwn (ab 0 + 1408#64) (some (some ⟨opkId, kpkId, tvSec, tvNsec, bk, none, spkId⟩))
            let tailP : SepProp := r1 ∗ ((ptsToU32 (ab 0 + 1408#64) .full (if opkId.isSome then 1#32 else 0#32) ∗ r1) -∗ uOwn) ∗ SessionStructureOwn m.Block (ab 0 + 296#64) (.own Qp.half) sd
            refine Entails.trans ?_ (sepExists_intro _ tailP)
            refine Entails.trans (by dsimp only [tailP, uOwn]; sep_perm : _ ⊢ ptsToU32 (ab 0 + 1408#64) .full (if opkId.isSome then 1#32 else 0#32) ∗ tailP ∗ emp)
              (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
            dsimp only [tailP, uOwn]; sep_rw [AtomSep.sepImp_mp_symm (ptsToU32 (ab 0 + 1408#64) .full (if opkId.isSome then 1#32 else 0#32) ∗ r1) uOwn]; sep_perm
          | some ctBs =>
            dsimp only [UnackResSlot]; v5_unpack; rename_i ctPtr dqCt restore
            sep_rw [hReadSlice (some (ctPtr, ctBs))]; v5_unpack; rename_i r1
            let uOwn := LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.UnackItemsResultOwn (ab 0 + 1408#64) (some (some ⟨opkId, kpkId, tvSec, tvNsec, bk, some (ctPtr, ctBs), spkId⟩))
            let tailP : SepProp := r1 ∗ ((ptsToU32 (ab 0 + 1408#64) .full (if opkId.isSome then 1#32 else 0#32) ∗ r1) -∗ uOwn) ∗
              ptsTo ctPtr dqCt ctBs ∗ restore ∗ ((ptsTo ctPtr dqCt ctBs ∗ restore) -∗ SessionStructureOwn m.Block (ab 0 + 296#64) (.own Qp.half) sd)
            refine Entails.trans ?_ (sepExists_intro _ tailP)
            refine Entails.trans (by dsimp only [tailP, uOwn]; sep_perm : _ ⊢ ptsToU32 (ab 0 + 1408#64) .full (if opkId.isSome then 1#32 else 0#32) ∗ tailP ∗ emp)
              (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
            dsimp only [tailP, uOwn]; refine Entails.trans ?_ (sepExists_intro _ ctPtr); refine Entails.trans ?_ (sepExists_intro _ dqCt); refine Entails.trans ?_ (sepExists_intro _ restore)
            sep_rw [AtomSep.sepImp_mp_symm (ptsToU32 (ab 0 + 1408#64) .full (if opkId.isSome then 1#32 else 0#32) ∗ r1) uOwn]; sep_perm
      refine Entails.trans (sepConj_mono_left _ (Entails.trans
        (by cases optUnack with | none => exact Entails.rfl | some tup => rcases tup with ⟨_, _, _, _, _, k, _⟩; cases k <;> exact Entails.rfl)
        hReadDisc)) ?_
      v5_unpack; rename_i rest1408
      prog_steps_block; rw [hwDiscNe, ite_false_eq]
      rw [← AtomSep.sepConj_assoc (ptsToU32 (ab 0 + 1408#64) .full wDisc) rest1408]
      refine Entails.trans (sepConj_mono_left _ (AtomSep.sepImp_mp_symm _ _)) ?_
      dsimp only [encSdUnackPhys, encSdUnackSlots] at hpa hsa
      rw [hunack] at hunackDom hpa hsa
      refine' Entails.trans ?_
        (enc_b18 m F K pops sops abortPre (Q := Q) (chIdOwn := chIdOwn) (optUnack := optUnack) (wDisc := wDisc)
          (pa := pa) (sa := sa) (remP := remP)
          hab habAl hsret248 hid80 hremNe hremAl hlocNe hptLt hrLen hchPeersLen hchSessLen hvalidPeers
          hpqrLe hunack hwDisc hpanDom hunackDom hpa hsa ?_ ?_)
      · sep_frame; exact Entails.rfl
      · enc_hstack hstack
      · intro hNoPan pa2 sa2 hpa2 hsa2
        refine Entails.trans ?_ (hQ hNoPan pa2 sa2 (by dsimp only [encSdUnackPhys]; rw [hunack]; exact hpa2)
          (by dsimp only [encSdUnackSlots]; rw [hunack]; exact hsa2))
        sep_rw [encCoinsEx_intro]; sep_perm

private theorem enc_b16
    {sd : ProtoSessionData} {otr : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey}
    (hpqrLe : otr.pqrState.length ≤ 300000)
    (hppkTs : ∀ p, sd.pendingPreKey = some p → p.timestamp.toNat < 2 ^ 63)
    (hpanDom : encPanDom F K pops sops otr tape)
    (hunackDom : match pops.unackEval sd with | none => True | some opt => encUnackDom F K sops ptext rName lName rDev lDev tape sd otr opt)
    (hpa : encSdUnackPhys pops sops ptext.length rName.length sd ≤ pa)
    (hsa : encSdUnackSlots pops sops ptext.length rName.length sd ≤ sa)
    (hstack : EncSpineUninit (ab 0) ∗ ptsToUninit (ab 0 + 2152#64) 792 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : (ratchetEncFromUnack F K pops sops tree.entries ptext rName rDev lName lDev
        chIdOwn chIdPeers chSess tape sd otr remoteIk).isPanic = false →
      ∀ pa2 sa2 : Nat,
        pa - encSdUnackPhys pops sops ptext.length rName.length sd ≤ pa2 →
        sa - encSdUnackSlots pops sops ptext.length rName.length sd ≤ sa2 →
      let ev := ratchetEncFromUnack F K pops sops tree.entries ptext rName rDev lName lDev
        chIdOwn chIdPeers chSess tape sd otr remoteIk
      EncEvalPost pl m.Block sretPtr idPtr sessPtr ev ∗
      EncBaseRes pl m.Block ptPtr remotePtr localPtr dqPt dqR dqL ptext rName lName rDev lDev ∗
      EncCoinsEx pl dqTape ∗ fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2 ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    let ev := ratchetEncFromUnack F K pops sops tree.entries ptext rName rDev lName lDev
      chIdOwn chIdPeers chSess tape sd otr remoteIk
    RatchetEncRoCtx pl ∗ ptsToUninit (ab 0) 80 ∗ ptsToU64 (ab 0 + 80#64) .full (ab 0 + 296#64) ∗
    EncArgs pl (ab 0) ptPtr remotePtr localPtr sessPtr idPtr ptext.length ∗
    RustVecVecU8Own m.Block (ab 0 + 272#64) .full [] ∗
    SessionStructureOwn m.Block (ab 0 + 296#64) .full sd ∗
    ptsToU64 (ab 0 + 640#64) .full (ab 0 + 296#64) ∗
    OutgoingTripleRatchetOwn m.Block (ab 0 + 648#64) .full otr ∗
    ptsToUninit (ab 0 + 848#64) 280 ∗ ptsToU8 (ab 0 + 1129#64) .full 1#8 ∗
    ptsToUninit (ab 0 + 1136#64) 16 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗
    LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.RemoteIkResultOwn m.Block (ab 0 + 1408#64) .full (.ok (some remoteIk)) ∗
    ptsToUninit (ab 0 + 1464#64) 192 ∗ ptsToUninit (ab 0 + 2152#64) 792 ∗
    EncCallerRes pl m.Block ptPtr remotePtr localPtr sessPtr idPtr nextPtr dqPt dqR dqL dqTape ptext rName lName rDev lDev chIdPeers chSess tape ∗
    (if ev.isPanic then abortPre else fsTreeOwn dqFs tree) ∗
    m.Heap pa sa ∗ ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 16
      [.int .w64 sretPtr, .int .w64 (ab 0 + 88#64), .int .w64 (ab 0 + 88#64),
       .int .w64 (ab 0 + 2944#64), .int .w64 (ab 0 + 2232#64), .int .w64 (ab 0 + 88#64),
       .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 192#64),
       .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
  intro ext ev; dsimp only [encBlk]
  dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.RemoteIkResultOwn,
    IdentityKeyAt, LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt]
  v5_unpack; rename_i pad22 h22p _; have hl22 := h22p.2
  rw [RatchetEncrypt5.split_idKey32_rik ((ab 0 + 1408#64) + 2#64) remoteIk]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  v5_split_uninit (ab 0 + 1464#64) into [32, 160]
  v5_split_uninit (ab 0 + 2152#64) into [4, 2, 658, 8, 2, 118]
  prog_enter; prog_steps_block
  have hP1408 : ptsToU8 (ab 0 + 1408#64) .full 0#8 ∗ ptsToU8 (ab 0 + 1409#64) .full 1#8 ∗
      ptsToU32 (ab 0 + 1410#64) .full (word32OfBytesLE remoteIk.publicKey.bytes.toList 0) ∗
      ptsTo (ab 0 + 1414#64) .full (Arm64.leBytes16 (word16OfBytesLE (remoteIk.publicKey.bytes.toList.drop 4) 0)) ∗
      ptsToU64 (ab 0 + 1416#64) .full (word64OfBytesLE (remoteIk.publicKey.bytes.toList.drop 6) 0) ∗
      ptsToU64 (ab 0 + 1424#64) .full (word64OfBytesLE (remoteIk.publicKey.bytes.toList.drop 14) 0) ∗
      ptsToU64 (ab 0 + 1432#64) .full (word64OfBytesLE (remoteIk.publicKey.bytes.toList.drop 22) 0) ∗
      ptsTo (ab 0 + 1440#64) .full (Arm64.leBytes16 (word16OfBytesLE (remoteIk.publicKey.bytes.toList.drop 30) 0)) ∗
      ptsTo (ab 0 + 1442#64) .full pad22 ∗ ptsToUninit (ab 0 + 1464#64) 32 ⊢
      |==> ptsToUninit (ab 0 + 1408#64) 88 := by enc_forget_uninit
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64, ProofLib.V4.Val.asInt, ↓reduceDIte]
  refine Entails.trans (by dsimp only [ptsToU64, ptsToU32, ptsToU16, ptsToU8]; sep_perm)
    (enc_b17 m F K pops sops abortPre (Q := Q) (nextPtr := nextPtr) (remP := remP)
      hab habAl hsret248 hid80 hremNe hremAl hlocNe hptLt hrLen hchPeersLen hchSessLen hvalidPeers
      hpqrLe hppkTs hpanDom hunackDom hpa hsa hP1408 hstack hQ)

private theorem enc_b15
    {otrW0 : BitVec 64} {sd : ProtoSessionData} {otr : OutgoingTripleRatchet (List (BitVec 8))} {otrBs192 : List (BitVec 8)}
    (hpqrLe : otr.pqrState.length ≤ 300000)
    (hrikLt : sd.remoteIdentityPublic.length < 2 ^ 63) (hrikNeEmpty : ¬ sd.remoteIdentityPublic.isEmpty)
    (hppkTs : ∀ p, sd.pendingPreKey = some p → p.timestamp.toNat < 2 ^ 63)
    (hpanDom : encPanDom F K pops sops otr tape)
    (hunackDom : match pops.unackEval sd with | none => True | some opt => encUnackDom F K sops ptext rName lName rDev lDev tape sd otr opt)
    (hl192 : otrBs192.length = 192)
    (hpa : encSdUnackPhys pops sops ptext.length rName.length sd ≤ pa)
    (hsa : encSdUnackSlots pops sops ptext.length rName.length sd ≤ sa)
    (hstack : EncSpineUninit (ab 0) ∗ ptsToUninit (ab 0 + 2120#64) 824 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : (encDecodeIkEval F K pops sops tree.entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd otr).isPanic = false →
      ∀ pa2 sa2 : Nat,
        pa - encSdUnackPhys pops sops ptext.length rName.length sd ≤ pa2 →
        sa - encSdUnackSlots pops sops ptext.length rName.length sd ≤ sa2 →
      let ev := encDecodeIkEval F K pops sops tree.entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd otr
      EncEvalPost pl m.Block sretPtr idPtr sessPtr ev ∗
      EncBaseRes pl m.Block ptPtr remotePtr localPtr dqPt dqR dqL ptext rName lName rDev lDev ∗
      EncCoinsEx pl dqTape ∗ fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2 ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    let ev := encDecodeIkEval F K pops sops tree.entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd otr
    RatchetEncRoCtx pl ∗ ptsToUninit (ab 0) 80 ∗ ptsToU64 (ab 0 + 80#64) .full (ab 0 + 296#64) ∗
    EncArgs pl (ab 0) ptPtr remotePtr localPtr sessPtr idPtr ptext.length ∗
    RustVecVecU8Own m.Block (ab 0 + 272#64) .full [] ∗ SessionStructureOwn m.Block (ab 0 + 296#64) .full sd ∗
    ptsToU64 (ab 0 + 640#64) .full (ab 0 + 296#64) ∗
    ptsToUninit (ab 0 + 648#64) 480 ∗ ptsToU8 (ab 0 + 1129#64) .full 0#8 ∗
    ptsToUninit (ab 0 + 1136#64) 16 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗
    ptsToU64 (ab 0 + 1408#64) .full otrW0 ∗ ptsTo (ab 0 + 1416#64) .full otrBs192 ∗
    ((ptsToU64 (ab 0 + 648#64) .full otrW0 ∗ ptsTo (ab 0 + 656#64) .full otrBs192) -∗
      OutgoingTripleRatchetOwn m.Block (ab 0 + 648#64) .full otr) ∗
    ptsToUninit (ab 0 + 1608#64) 48 ∗ ptsToUninit (ab 0 + 2120#64) 824 ∗
    EncCallerRes pl m.Block ptPtr remotePtr localPtr sessPtr idPtr nextPtr dqPt dqR dqL dqTape ptext rName lName rDev lDev chIdPeers chSess tape ∗
    (if ev.isPanic then abortPre else fsTreeOwn dqFs tree) ∗
    m.Heap pa sa ∗ ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 15
      [.int .w64 otrW0, .int .w64 sretPtr, .int .w64 (ab 0 + 88#64), .int .w64 (ab 0 + 88#64),
       .int .w64 (ab 0 + 2944#64), .int .w64 (ab 0 + 1408#64),
       .int .w64 (ab 0 + 192#64), .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
  intro ext ev; dsimp only [encBlk]
  have ⟨h1408Al, h1408Bnd, _, _⟩ := ab0_off_props hab habAl
  v5_split_uninit (ab 0 + 648#64) into [200, 280]
  rw [split_ptsTo_192_otr (ab 0 + 1416#64) hl192, ptsToUninit_200_otr (ab 0 + 648#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  v5_split_uninit (ab 0 + 2120#64) into [8, 16, 8, 232, 16, 8, 536]
  prog_enter; prog_steps_block
  have hOtr648 := (split_ptsTo_192_otr (ab 0 + 656#64) hl192).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hOtr648
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.as64, ↓reduceDIte]
  sep_rw [Entails.of_eq hOtr648,
    AtomSep.sepImp_mp_symm (ptsToU64 (ab 0 + 648#64) .full otrW0 ∗ ptsTo (ab 0 + 656#64) .full otrBs192)
      (OutgoingTripleRatchetOwn m.Block (ab 0 + 648#64) .full otr)]
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_sret_bupd rfl
    (encCall_remote_ik m F K pops sops abortPre (ab 0) (ab 0 + 1408#64) (ab 0 + 296#64) .full sd)
    (sretPtr := ab 0 + 1408#64) (xs := [ab 0 + 296#64]) rfl rfl
  · dsimp only [sretPre, regsOfGpr, sessionStateRemoteIkSpec]
    have hRe1416 := (split_ptsTo_192_otr (ab 0 + 1416#64) hl192).symm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hRe1416
    sep_rw [Entails.of_eq hRe1416]
    have hFg : ptsToU64 (ab 0 + 1408#64) .full otrW0 ∗ ptsTo (ab 0 + 1416#64) .full otrBs192 ∗ ptsToUninit (ab 0 + 1608#64) 48 ∗
        ptsToUninit (ab 0 + 2152#64) 232 ∗ ptsToU128 (ab 0 + 2384#64) .full (word128OfBytesLE (otrBs192.drop 24) 0) ∗
        ptsToU64 (ab 0 + 2400#64) .full (word64OfBytesLE (otrBs192.drop 40) 0) ∗ ptsToUninit (ab 0 + 2408#64) 536 ⊢
        |==> (ptsToUninit (ab 0 + 1408#64) 56 ∗ ptsToUninit (ab 0 + 1464#64) 192 ∗ ptsToUninit (ab 0 + 2152#64) 792) := by
      have h1408 : ptsToUninit (ab 0 + 1408#64) 248 = ptsToUninit (ab 0 + 1408#64) 56 ∗ ptsToUninit (ab 0 + 1464#64) 192 := by
        rw [ptsToUninit_add (addr := ab 0 + 1408#64) (m := 56) (n := 192) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [show (ptsToUninit (ab 0 + 1408#64) 56 ∗ ptsToUninit (ab 0 + 1464#64) 192 ∗ ptsToUninit (ab 0 + 2152#64) 792) =
          (ptsToUninit (ab 0 + 1408#64) 248 ∗ ptsToUninit (ab 0 + 2152#64) 792) by rw [← AtomSep.sepConj_assoc, ← h1408]]
      enc_forget_uninit
    sep_rw [hFg]; refine Entails.trans ?_ (bupd_intro _)
    apply entails_pure_frame ⟨rfl, rfl, h1408Al, by omega, hrikLt⟩; sep_frame; exact Entails.rfl
  · dsimp only [sretPost, regsOfGpr, sessionStateRemoteIkSpec]
    have hEmptyF : sd.remoteIdentityPublic.isEmpty = false := by
      cases h : sd.remoteIdentityPublic.isEmpty <;> [rfl; exact absurd h hrikNeEmpty]
    rw [hEmptyF]; simp only [Bool.false_eq_true, ↓reduceIte]
    cases hDec : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey sd.remoteIdentityPublic with
    | error err =>
      have hPanEq : ev.isPanic = false := by dsimp only [ev, encDecodeIkEval]; rw [hDec]; rfl
      sep_rw [Entails.of_eq (congrArg (fun b => if b then abortPre else fsTreeOwn dqFs tree) hPanEq)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [Except.map, LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.RemoteIkResultOwn]
      v5_unpack; rename_i pad7 tail32 w0 w1 hErrP; rcases hErrP with ⟨_, hl7, hl32⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps_block
      v5_split_uninit (ab 0 + 2152#64) into [360, 216, 216]
      refine' Entails.trans ?_
        (enc_b22 m F K pops sops abortPre (Q := Q) (sretPtr := sretPtr) (w0 := w0) (w1 := w1)
          (pa := pa) (sa := sa) (optOtr := some otr) (optSd := some sd)
          (remP := EncCallerRes pl m.Block ptPtr remotePtr localPtr sessPtr idPtr nextPtr dqPt dqR dqL dqTape ptext rName lName rDev lDev chIdPeers chSess tape ∗ fsTreeOwn dqFs tree ∗ remP)
          hab hsret248 ?_ ?_)
      · dsimp only [OptOtrSlot, OptSessionStructureOwn]; sep_frame; exact Entails.rfl
      · enc_hstack hstack
      · refine Entails.trans ?_ (hQ (by dsimp only [encDecodeIkEval]; rw [hDec]; rfl) pa sa (by omega) (by omega))
        dsimp only [encDecodeIkEval, EncCallerRes]; rw [hDec]; sep_rw [encEvalPost_err_intro, encCoinsEx_intro]; sep_perm
    | ok remoteIk =>
      have hEvEq : ev = ratchetEncFromUnack F K pops sops tree.entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd otr remoteIk := by
        dsimp only [ev, encDecodeIkEval]; rw [hDec]
      sep_rw [Entails.of_eq (congrArg (fun e : EncHrmEval => if e.isPanic then abortPre else fsTreeOwn dqFs tree) hEvEq)]
      have hTag0 : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.RemoteIkResultOwn m.Block (ab 0 + 1408#64) .full (.ok (some remoteIk)) ⊢
          ∃ₛ rP : SepProp, ptsToU8 (ab 0 + 1408#64) .full 0#8 ∗ rP ∗
            ((ptsToU8 (ab 0 + 1408#64) .full 0#8 ∗ rP) -∗
              LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.RemoteIkResultOwn m.Block (ab 0 + 1408#64) .full (.ok (some remoteIk))) := by
        dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.RemoteIkResultOwn]
        v5_unpack; rename_i pad22 hP
        refine Entails.trans ?_ (sepExists_intro _ (ptsToU8 (ab 0 + 1408#64 + 1#64) .full 1#8 ∗
          IdentityKeyAt (ab 0 + 1408#64 + 2#64) .full remoteIk ∗ ptsTo (ab 0 + 1408#64 + 34#64) .full pad22))
        refine Entails.trans (by sep_perm : _ ⊢ ptsToU8 (ab 0 + 1408#64) .full 0#8 ∗ _ ∗ emp)
          (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
        refine Entails.trans ?_ (sepExists_intro _ pad22); exact pure_sepConj_intro_left hP (by sep_perm)
      dsimp only [Except.map]; sep_rw [hTag0]; v5_unpack; rename_i rP; prog_steps_block
      sep_rw [AtomSep.sepImp_mp_symm (ptsToU8 (ab 0 + 1408#64) .full 0#8 ∗ rP)
        (LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.RemoteIkResultOwn m.Block (ab 0 + 1408#64) .full (.ok (some remoteIk)))]
      refine' Entails.trans ?_
        (enc_b16 m F K pops sops abortPre (Q := Q) (chIdOwn := chIdOwn) (pa := pa) (sa := sa) (remP := remP)
          hab habAl hsret248 hid80 hremNe hremAl hlocNe hptLt hrLen hchPeersLen hchSessLen hvalidPeers
          hpqrLe hppkTs hpanDom hunackDom hpa hsa ?_ ?_)
      · sep_frame; exact Entails.rfl
      · enc_hstack hstack
      · intro hNoPan pa2 sa2 hpa2 hsa2
        have hQ' := hQ (by dsimp only [encDecodeIkEval]; rw [hDec]; exact hNoPan) pa2 sa2 hpa2 hsa2
        dsimp only [encDecodeIkEval] at hQ'; rw [hDec] at hQ'; exact hQ'

private theorem enc_b14
    {sd : ProtoSessionData}
    (hsdDom : encSdDom F K pops sops ptext rName lName rDev lDev tape sd)
    (hpa : pops.callPhys + encSdUnackPhys pops sops ptext.length rName.length sd ≤ pa)
    (hsa : pops.callSlots + encSdUnackSlots pops sops ptext.length rName.length sd ≤ sa)
    (hstack : EncSpineUninit (ab 0) ∗ ptsToUninit (ab 0 + 2120#64) 824 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : (encSdEval F K pops sops tree.entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd).isPanic = false →
      ∀ pa2 sa2 : Nat,
        pa - (pops.callPhys + encSdUnackPhys pops sops ptext.length rName.length sd) ≤ pa2 →
        sa - (pops.callSlots + encSdUnackSlots pops sops ptext.length rName.length sd) ≤ sa2 →
      let ev := encSdEval F K pops sops tree.entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd
      EncEvalPost pl m.Block sretPtr idPtr sessPtr ev ∗
      EncBaseRes pl m.Block ptPtr remotePtr localPtr dqPt dqR dqL ptext rName lName rDev lDev ∗
      EncCoinsEx pl dqTape ∗ fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2 ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    let ev := encSdEval F K pops sops tree.entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd
    RatchetEncRoCtx pl ∗ ptsToUninit (ab 0) 80 ∗ ptsToU64 (ab 0 + 80#64) .full (ab 0 + 296#64) ∗
    EncArgs pl (ab 0) ptPtr remotePtr localPtr sessPtr idPtr ptext.length ∗
    RustVecVecU8Own m.Block (ab 0 + 272#64) .full [] ∗ SessionStructureOwn m.Block (ab 0 + 296#64) .full sd ∗
    ptsToUninit (ab 0 + 640#64) 488 ∗ ptsToU8 (ab 0 + 1129#64) .full 0#8 ∗
    ptsToUninit (ab 0 + 1136#64) 16 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗
    ptsToUninit (ab 0 + 1408#64) 248 ∗ ptsToUninit (ab 0 + 2120#64) 824 ∗
    EncCallerRes pl m.Block ptPtr remotePtr localPtr sessPtr idPtr nextPtr dqPt dqR dqL dqTape ptext rName lName rDev lDev chIdPeers chSess tape ∗
    (if ev.isPanic then abortPre else fsTreeOwn dqFs tree) ∗
    m.Heap pa sa ∗ ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 14
      [.int .w64 sretPtr, .int .w64 (ab 0 + 88#64), .int .w64 (ab 0 + 2944#64),
       .int .w64 (ab 0 + 296#64), .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
  intro ext ev; dsimp only [encBlk]
  rcases hsdDom with ⟨hrikLt, hppkTs, hotrAfterEq, hunackAfter, hotrDom⟩
  have ⟨h1408Al, h1408Bnd, _, _⟩ := ab0_off_props hab habAl
  v5_split_uninit (ab 0 + 640#64) into [8, 480]
  v5_split_uninit (ab 0 + 1408#64) into [200, 48]
  prog_enter; prog_steps_block
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_sret rfl
    (encCall_otr_from_sess m F K pops sops abortPre (ab 0) (ab 0 + 1408#64) (ab 0 + 296#64) sd pa sa)
    (sretPtr := ab 0 + 1408#64) (xs := [ab 0 + 296#64]) rfl rfl
  · dsimp only [sretPre, regsOfGpr, otrFromSessionStateSpec]
    apply entails_pure_frame ⟨rfl, rfl, h1408Al, by omega, by omega, by omega⟩; sep_frame; exact Entails.rfl
  · dsimp only [sretPost, regsOfGpr, otrFromSessionStateSpec]
    v5_unpack; rename_i pa1 sa1 hpa1sa1; rcases hpa1sa1 with ⟨hpa1, hsa1⟩
    let sd' := pops.otrSessionAfter sd
    have hSdProps : sd'.remoteIdentityPublic = sd.remoteIdentityPublic ∧ sd'.pendingPreKey = sd.pendingPreKey ∧
        sd'.localRegistrationId = sd.localRegistrationId ∧ (∀ otr', applyOtrProto otr' sd' = applyOtrProto otr' sd) := by
      rcases hotrAfterEq with h | h <;> simp only [sd', h, applyOtrProto, and_self, implies_true]
    cases hExt : pops.otrExtract sd with
    | error err =>
      have hPanEq : ev.isPanic = false := by dsimp only [ev, encSdEval]; rw [hExt]; rfl
      sep_rw [Entails.of_eq (congrArg (fun b => if b then abortPre else fsTreeOwn dqFs tree) hPanEq)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.OutgoingTripleRatchetResultOwn]
      v5_unpack; rename_i tail144 h144p; have hl144 := h144p.2
      sep_rw [RatchetEncrypt2.speOwn_to_any (ptr := ab 0 + 1408#64 + 8#64) (err := err)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps_block
      rw [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide, ite_true_eq]
      v5_split_uninit (ab 0 + 2120#64) into [8, 24, 360, 216, 8, 48, 160]
      dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64, ↓reduceDIte]
      refine' Entails.trans ?_
        (enc_b27 m F K pops sops abortPre (Q := Q) (sretPtr := sretPtr) (sd := sd') (pa := pa1) (sa := sa1)
          (remP := EncCallerRes pl m.Block ptPtr remotePtr localPtr sessPtr idPtr nextPtr dqPt dqR dqL dqTape ptext rName lName rDev lDev chIdPeers chSess tape ∗ fsTreeOwn dqFs tree ∗ remP)
          hab hsret248 ?_ ?_)
      · sep_frame; exact Entails.rfl
      · enc_hstack hstack
      · refine Entails.trans ?_ (hQ (by dsimp only [encSdEval]; rw [hExt]; rfl) pa1 sa1 (by omega) (by omega))
        dsimp only [encSdEval, EncCallerRes]; rw [hExt]; sep_rw [encEvalPost_err_intro, encCoinsEx_intro]; sep_perm
    | ok otr =>
      rcases hotrDom otr hExt with ⟨hrikNeEmpty, hpqrLe, hpanDom, hunackDom⟩
      dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.OutgoingTripleRatchetResultOwn]
      sep_rw [RatchetEncrypt1.relocHead_otr m.Block otr (ab 0 + 1408#64) (ab 0 + 648#64) (ptr_add_bnd (by omega))]
      v5_unpack; rename_i otrW0 otrBs192 hotrP; rcases hotrP with ⟨hW0Cap, hl192⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps_block
      rw [beq_eq_false_iff_ne.mpr (RatchetEncrypt5.isVecCapWord_add_one_ne_zero hW0Cap), ite_false_eq]
      have hUnackEq : ∀ ik,
          ratchetEncFromUnack F K pops sops tree.entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd' otr ik =
          ratchetEncFromUnack F K pops sops tree.entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd otr ik := by
        intro ik; dsimp only [ratchetEncFromUnack]; rw [hunackAfter, hSdProps.2.2.1]
        cases pops.unackEval sd with | none => rfl | some opt => cases opt with
          | none =>
            by_cases hP : (otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)) = true
            · simp only [hP, ↓reduceIte]
            · simp only [hP]; cases sops.otrEncryptEval F K otr ptext none (coinsTapePad tape) with | error _ => rfl | ok v => dsimp only [ratchetEncFinish]; rw [hSdProps.2.2.2 v.2]
          | some tup =>
            rcases tup with ⟨opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId⟩; dsimp only
            by_cases hT : (tvSec + 2592000#64).slt 0#64 = true
            · simp only [hT, ↓reduceIte]
            · simp only [hT]; by_cases hP : (otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)) = true
              · simp only [hP, ↓reduceIte]
              · simp only [hP]; cases sops.otrEncryptEval F K otr ptext _ (coinsTapePad tape) with
                | error _ => rfl
                | ok v => dsimp only; cases pops.pksmBuild v.2.sessionVersion sd.localRegistrationId opkId spkId _ bk v.2.localIdentityKey v.1 with | error _ => rfl | ok pm => dsimp only [ratchetEncFinish]; rw [hSdProps.2.2.2 v.2]
      have hEvEq : encDecodeIkEval F K pops sops tree.entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd' otr = ev := by
        dsimp only [ev, encSdEval, encDecodeIkEval]; rw [hExt, hSdProps.1]
        cases LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey sd.remoteIdentityPublic with
        | error _ => rfl | ok ik => exact hUnackEq ik
      have hUnackDom' : match pops.unackEval sd' with | none => True | some opt => encUnackDom F K sops ptext rName lName rDev lDev tape sd' otr opt := by
        rw [hunackAfter]; cases hU : pops.unackEval sd with
        | none => trivial
        | some opt =>
          rw [hU] at hunackDom; cases opt with
          | none => exact ⟨hunackDom.1, fun sm otr' h => by rw [hSdProps.2.2.2 otr']; exact hunackDom.2 sm otr' h⟩
          | some tup =>
            rcases hunackDom with ⟨h1, h2, h3, h4, h5, h6⟩
            exact ⟨h1, h2, h3, h4, h5, fun sm otr' h => by rw [hSdProps.2.2.2 otr']; exact h6 sm otr' h⟩
      refine' Entails.trans ?_
        (enc_b15 m F K pops sops abortPre (Q := Q) (chIdOwn := chIdOwn) (sd := sd') (otr := otr) (pa := pa1) (sa := sa1) (remP := remP)
          hab habAl hsret248 hid80 hremNe hremAl hlocNe hptLt hrLen hchPeersLen hchSessLen hvalidPeers
          hpqrLe (by rw [hSdProps.1]; exact hrikLt) (by rw [hSdProps.1]; exact hrikNeEmpty)
          (by rw [hSdProps.2.1]; exact hppkTs) hpanDom hUnackDom' hl192
          (by dsimp only [encSdUnackPhys] at *; rw [hunackAfter]; omega)
          (by dsimp only [encSdUnackSlots] at *; rw [hunackAfter]; omega) hstack ?_)
      · rw [hEvEq]; sep_frame
      · intro hNoPan pa2 sa2 hpa2 hsa2
        have hQ' := hQ (by change ev.isPanic = false; rw [← hEvEq]; exact hNoPan) pa2 sa2
          (by dsimp only [encSdUnackPhys] at hpa2 ⊢; rw [hunackAfter] at hpa2; omega)
          (by dsimp only [encSdUnackSlots] at hsa2 ⊢; rw [hunackAfter] at hsa2; omega)
        rw [hEvEq]; exact hQ'

private theorem enc_b12
    {prevBuf currW0 : BitVec 64} {prevCap : Nat} {curr : Option ProtoSessionData} {currBs336 : List (BitVec 8)}
    (hpv63 : prevCap < 2 ^ 63) (hpv24 : 24 * prevCap < 2 ^ 63)
    (hpvNe : prevBuf ≠ 0#64) (hpvAl : prevBuf.toNat % 8 = 0) (hpvBnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64)
    (hl336 : currBs336.length = 336)
    (hCurrW0 : match (generalizing := false) curr with | none => currW0 = vecNoneNicheWord | some _ => LibsignalBinary.Proofs.Cli.RatchetEncrypt1.IsVecCapWord currW0)
    (hCurrDom : ∀ sd, curr = some sd → encSdDom F K pops sops ptext rName lName rDev lDev tape sd)
    (hpa : encCurrPhys pops sops ptext.length rName.length curr ≤ pa)
    (hsa : encCurrSlots pops sops ptext.length rName.length curr ≤ sa)
    (hstack : EncSpineUninit (ab 0) ∗ ptsToUninit (ab 0 + 1784#64) 1160 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : (encCurrEval F K pops sops tree.entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape curr).isPanic = false →
      ∀ pa2 sa2 : Nat,
        pa - encCurrPhys pops sops ptext.length rName.length curr ≤ pa2 →
        sa - encCurrSlots pops sops ptext.length rName.length curr ≤ sa2 →
      let ev := encCurrEval F K pops sops tree.entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape curr
      EncEvalPost pl m.Block sretPtr idPtr sessPtr ev ∗
      EncBaseRes pl m.Block ptPtr remotePtr localPtr dqPt dqR dqL ptext rName lName rDev lDev ∗
      EncCoinsEx pl dqTape ∗ fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2 ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    let ev := encCurrEval F K pops sops tree.entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape curr
    RatchetEncRoCtx pl ∗ ptsToUninit (ab 0) 88 ∗
    EncArgs pl (ab 0) ptPtr remotePtr localPtr sessPtr idPtr ptext.length ∗
    ptsToUninit (ab 0 + 272#64) 856 ∗
    (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗
    ((ptsToU64 (ab 0 + 296#64) .full currW0 ∗ ptsTo (ab 0 + 304#64) .full currBs336) -∗
      OptSessionStructureOwn m.Block (ab 0 + 296#64) .full curr) ∗
    ptsToU8 (ab 0 + 1129#64) .full 0#8 ∗ ptsToUninit (ab 0 + 1136#64) 16 ∗
    ptsToUninit (ab 0 + 1184#64) 216 ∗ ptsToUninit (ab 0 + 1408#64) 248 ∗
    ptsTo (ab 0 + 1784#64) .full (currBs336.drop 24) ∗
    ptsToU128 (ab 0 + 2096#64) .full (word128OfBytesLE currBs336 0) ∗
    ptsToU64 (ab 0 + 2112#64) .full (word64OfBytesLE (currBs336.drop 16) 0) ∗
    ptsToUninit (ab 0 + 2120#64) 824 ∗
    EncCallerRes pl m.Block ptPtr remotePtr localPtr sessPtr idPtr nextPtr dqPt dqR dqL dqTape ptext rName lName rDev lDev chIdPeers chSess tape ∗
    (if ev.isPanic then abortPre else fsTreeOwn dqFs tree) ∗
    m.Heap pa sa ∗ ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 12
      [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 prevCap), .int .w64 (ab 0 + 2944#64),
       .int .w64 0#64, .int .w64 remotePtr, .int .w64 currW0,
       .int .w64 (ab 0 + 1408#64), .int .w64 prevBuf, .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
  intro ext ev; dsimp only [encBlk]
  rw [ptsToUninit_add (addr := ab 0) (m := 80) (n := 8) (by decide)]
  v5_split_uninit (ab 0 + 272#64) into [8, 8, 8, 8, 16, 8, 312, 488]
  prog_enter; prog_steps_block
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl
    (encCall_memcpy m F K pops sops abortPre (ab 0) .full (currBs336.drop 24))
    (xs := [ab 0 + 328#64, ab 0 + 1784#64, 312#64]) rfl rfl
  · dsimp only [gprPre, regsOfGpr, memcpyUninitSpec]
    apply entails_pure_frame ⟨by simp [hl336],
      ptr_add_bnd (by simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega),
      ptr_add_bnd (by simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega)⟩
    sep_frame; exact Entails.rfl
  · intro _
    dsimp only [gprPost1, regsOfGpr, memcpyUninitSpec]; v5_unpack
    have hPrevOwn : ptsToU64 (ab 0 + 272#64) .full (BitVec.ofNat 64 prevCap) ∗
        ptsToU64 (ab 0 + 280#64) .full prevBuf ∗ ptsToU64 (ab 0 + 288#64) .full 0#64 ∗
        (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ⊢
        RustVecVecU8Own m.Block (ab 0 + 272#64) .full [] := by
      dsimp only [RustVecVecU8Own, RustVecU8SliceOwn]
      refine Entails.trans ?_ (sepExists_intro _ prevCap)
      refine Entails.trans ?_ (sepExists_intro _ prevBuf)
      refine pure_sepConj_intro_left ⟨ptr_add_bnd (by omega), Nat.zero_le _, hpv63, hpv24, hpvNe, hpvAl, hpvBnd⟩ ?_
      simp only [List.length_nil, Nat.sub_zero, show BitVec.ofNat 64 (24 * 0) = 0#64 from rfl,
        BitVec.add_zero, AtomSep.emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    have hJoin336 := (split_ptsTo_336_sess (ab 0 + 304#64) hl336).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hJoin336
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.as64, ↓reduceDIte]
    sep_rw [hPrevOwn, Entails.of_eq hJoin336,
      AtomSep.sepImp_mp_symm (ptsToU64 (ab 0 + 296#64) .full currW0 ∗ ptsTo (ab 0 + 304#64) .full currBs336)
        (OptSessionStructureOwn m.Block (ab 0 + 296#64) .full curr)]
    prog_steps_block
    cases curr with
    | none =>
      dsimp only at hCurrW0; subst hCurrW0
      dsimp only [ev, encCurrEval, HrmEval.isPanic]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show (!(vecNoneNicheWord + 1#64 == 0#64)) = false by decide, ite_false_eq]
      dsimp only [EncCallerRes, EncBaseRes]
      sep_rw [cliAddressOwn_split_ref remotePtr dqR rName rDev]
      v5_unpack; rename_i pad7 hremPad; rcases hremPad with ⟨_, hpad7⟩
      v5_split_uninit (ab 0 + 1408#64) into [40, 208]
      v5_split_uninit (ab 0 + 2120#64) into [392, 216, 88, 24, 104]
      refine' Entails.trans ?_
        (enc_b13 m F K pops sops abortPre (Q := Q) (sretPtr := sretPtr) (remotePtr := remotePtr)
          (dqR := dqR) (rName := rName) (rDev := rDev) (pa := pa) (sa := sa)
          (remP := RatchetEncRoCtx pl ∗ ptsTo ptPtr dqPt ptext ∗ ptsTo (remotePtr + 25#64) dqR pad7 ∗
            CliAddressOwn m.Block localPtr dqL lName lDev ∗ CliHwStorageInv pl ∗ openatCap ∗
            PeerDirOwn pl m.Block idPtr chIdPeers ∗ SessDirOwn pl m.Block sessPtr chSess ∗
            LibsignalBinary.Proofs.Cli.Coins.CoinsState pl dqTape nextPtr tape ∗ fsTreeOwn dqFs tree ∗ remP)
          hab hsret248 habAl hremNe hremAl hrLen (Nat.max_le.mp hpa).1 (Nat.max_le.mp hsa).1 ?_ ?_)
      · sep_frame; exact Entails.rfl
      · enc_hstack hstack
      · intro pa2 sa2 hpa2 hsa2
        sep_rw [cliAddressRef_join_own remotePtr dqR rName rDev hpad7]
        refine Entails.trans ?_ (hQ rfl pa2 sa2 (by dsimp only [encCurrPhys]; omega) (by dsimp only [encCurrSlots]; omega))
        dsimp only [encCurrEval, EncBaseRes]; sep_rw [encEvalPost_err_intro, encCoinsEx_intro]; sep_cancel
    | some sd =>
      dsimp only at hCurrW0
      rw [show (!(currW0 + 1#64 == 0#64)) = true by simp [beq_eq_false_iff_ne.mpr (RatchetEncrypt5.isVecCapWord_add_one_ne_zero hCurrW0)], ite_true_eq]
      dsimp only [OptSessionStructureOwn, ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64, ↓reduceDIte]
      refine' Entails.trans ?_
        (enc_b14 m F K pops sops abortPre (Q := Q) (chIdOwn := chIdOwn) (sd := sd) (pa := pa) (sa := sa) (remP := remP)
          hab habAl hsret248 hid80 hremNe hremAl hlocNe hptLt hrLen hchPeersLen hchSessLen hvalidPeers
          (hCurrDom sd rfl) (Nat.max_le.mp hpa).2 (Nat.max_le.mp hsa).2 ?_ ?_)
      · sep_frame; exact Entails.rfl
      · enc_hstack hstack
      · intro hNoPan pa2 sa2 hpa2 hsa2
        exact hQ hNoPan pa2 sa2 (by dsimp only [encCurrPhys]; omega) (by dsimp only [encCurrSlots]; omega)

private theorem enc_b11
    {v84 v14 v16 v12 v6 : BitVec 64} {v10 : BitVec 128} {bs312 : List (BitVec 8)}
    {optRec : Option (Option ProtoSessionData)} {P1136 P1408 payloadP : SepProp}
    (hl312 : bs312.length = 312)
    (hOpt : LoadOptPred m.Block (ab 0) v84 v14 v16 v12 v6 v10 bs312 payloadP optRec)
    (hRecDom : ∀ curr sd, optRec = some curr → curr = some sd → encSdDom F K pops sops ptext rName lName rDev lDev tape sd)
    (hpa : encOptRecPhys pops sops ptext.length rName.length optRec ≤ pa)
    (hsa : encOptRecSlots pops sops ptext.length rName.length optRec ≤ sa)
    (hP1136 : P1136 ⊢ |==> ptsToUninit (ab 0 + 1136#64) 16)
    (hP1408 : P1408 ⊢ |==> ptsToUninit (ab 0 + 1408#64) 248)
    (hstack : ptsToUninit (ab 0) 88 ∗ ptsToUninit (ab 0 + 176#64) 76 ∗
      ptsToUninit (ab 0 + 264#64) 864 ∗ ptsToUninit (ab 0 + 1129#64) 1 ∗
      ptsToUninit (ab 0 + 1136#64) 16 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗
      ptsToUninit (ab 0 + 1408#64) 248 ∗ ptsToUninit (ab 0 + 1784#64) 1160 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : (encOptRecEval F K pops sops tree.entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape optRec).isPanic = false →
      ∀ pa2 sa2 : Nat,
        pa - encOptRecPhys pops sops ptext.length rName.length optRec ≤ pa2 →
        sa - encOptRecSlots pops sops ptext.length rName.length optRec ≤ sa2 →
      let ev := encOptRecEval F K pops sops tree.entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape optRec
      EncEvalPost pl m.Block sretPtr idPtr sessPtr ev ∗
      EncBaseRes pl m.Block ptPtr remotePtr localPtr dqPt dqR dqL ptext rName lName rDev lDev ∗
      EncCoinsEx pl dqTape ∗ fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2 ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    let ev := encOptRecEval F K pops sops tree.entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape optRec
    RatchetEncRoCtx pl ∗ ptsToUninit (ab 0) 88 ∗
    EncArgs pl (ab 0) ptPtr remotePtr localPtr sessPtr idPtr ptext.length ∗
    ptsToU64 (ab 0 + 264#64) .full remotePtr ∗ ptsToUninit (ab 0 + 272#64) 856 ∗
    payloadP ∗ ptsToU8 (ab 0 + 1129#64) .full 0#8 ∗
    P1136 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗ P1408 ∗
    ptsTo (ab 0 + 1784#64) .full bs312 ∗
    ptsToU128 (ab 0 + 2096#64) .full v10 ∗ ptsToU64 (ab 0 + 2112#64) .full v6 ∗
    ptsToUninit (ab 0 + 2120#64) 824 ∗
    EncCallerRes pl m.Block ptPtr remotePtr localPtr sessPtr idPtr nextPtr dqPt dqR dqL dqTape ptext rName lName rDev lDev chIdPeers chSess tape ∗
    (if ev.isPanic then abortPre else fsTreeOwn dqFs tree) ∗
    m.Heap pa sa ∗ ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 11
      [.int .w64 sretPtr, .int .w64 v84, .int .w64 (ab 0 + 2944#64),
       .int .w64 v16, .int .w64 v12, .int .w64 (ab 0 + 1408#64),
       .int .w64 v14, .int .w64 (ab 0 + 1184#64), .int .w64 (ab 0 + 2512#64)] := by
  intro ext ev; dsimp only [encBlk]
  prog_enter; prog_steps_block 1
  refine Entails.trans (by sep_perm : _ ⊢ P1136 ∗ _) (Entails.trans (bupd_frame_r_of hP1136 _) (elim_bupd_load ?_))
  refine Entails.trans (by sep_perm : _ ⊢ P1408 ∗ _) (Entails.trans (bupd_frame_r_of hP1408 _) (elim_bupd_load ?_))
  prog_steps_block
  cases optRec with
  | none =>
    rcases hOpt with ⟨hv84, hPayEmp⟩; subst hv84
    dsimp only [ev, encOptRecEval, HrmEval.isPanic]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide, ite_true_eq]
    dsimp only [EncCallerRes, EncBaseRes]
    sep_rw [hPayEmp, cliAddressOwn_split_ref remotePtr dqR rName rDev]
    v5_unpack; rename_i pad7 hremPad; rcases hremPad with ⟨_, hpad7⟩
    v5_split_uninit (ab 0 + 1408#64) into [40, 208]
    v5_split_uninit (ab 0 + 2120#64) into [392, 216, 216]
    refine' Entails.trans ?_
      (enc_b21 m F K pops sops abortPre (Q := Q) (sretPtr := sretPtr) (remotePtr := remotePtr)
        (dqR := dqR) (rName := rName) (rDev := rDev) (pa := pa) (sa := sa)
        (remP := RatchetEncRoCtx pl ∗ ptsTo ptPtr dqPt ptext ∗ ptsTo (remotePtr + 25#64) dqR pad7 ∗
          CliAddressOwn m.Block localPtr dqL lName lDev ∗ CliHwStorageInv pl ∗ openatCap ∗
          PeerDirOwn pl m.Block idPtr chIdPeers ∗ SessDirOwn pl m.Block sessPtr chSess ∗
          LibsignalBinary.Proofs.Cli.Coins.CoinsState pl dqTape nextPtr tape ∗ fsTreeOwn dqFs tree ∗ remP)
        hab hsret248 habAl hremNe hremAl hrLen (Nat.max_le.mp hpa).1 (Nat.max_le.mp hsa).1 ?_ ?_)
    · sep_frame; exact Entails.rfl
    · enc_hstack hstack
    · intro pa2 sa2 hpa2 hsa2
      sep_rw [cliAddressRef_join_own remotePtr dqR rName rDev hpad7]
      refine Entails.trans ?_ (hQ rfl pa2 sa2 (by dsimp only [encOptRecPhys]; omega) (by dsimp only [encOptRecSlots]; omega))
      dsimp only [encOptRecEval, EncBaseRes]; sep_rw [encEvalPost_err_intro, encCoinsEx_intro]; sep_cancel
  | some curr =>
    rcases hOpt with ⟨prevCap, currBs336, hv84, hv16, hpv63, hpv24, hpvNe, hpvAl, hpvBnd, hl336, hv10, hv6, hbs312, hCurrW0, hPay⟩
    subst hv84; subst hv16; subst hv10; subst hv6; subst hbs312
    have hNe : (BitVec.ofNat 64 prevCap + 1#64 == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro hEq; have ht := congrArg BitVec.toNat hEq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64).toNat = 1 from rfl,
          show (0#64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega
    rw [hNe, ite_false_eq]; sep_rw [hPay]
    have hpa' : encCurrPhys pops sops ptext.length rName.length curr ≤ pa := by cases curr <;> exact hpa
    have hsa' : encCurrSlots pops sops ptext.length rName.length curr ≤ sa := by cases curr <;> exact hsa
    have hEvEq : ev = encCurrEval F K pops sops tree.entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape curr := by
      dsimp only [ev, encOptRecEval, encCurrEval]; cases curr <;> rfl
    sep_rw [Entails.of_eq (congrArg (fun e : EncHrmEval => if e.isPanic then abortPre else fsTreeOwn dqFs tree) hEvEq)]
    refine' Entails.trans ?_
      (enc_b12 m F K pops sops abortPre (Q := Q) (chIdOwn := chIdOwn) (prevBuf := v14)
        (prevCap := prevCap) (curr := curr) (currBs336 := currBs336) (pa := pa) (sa := sa) (remP := remP)
        hab habAl hsret248 hid80 hremNe hremAl hlocNe hptLt hrLen hchPeersLen hchSessLen hvalidPeers
        hpv63 hpv24 hpvNe hpvAl hpvBnd hl336 hCurrW0 (fun sd hc => hRecDom curr sd rfl hc) hpa' hsa' ?_ ?_)
    · sep_frame; exact Entails.rfl
    · enc_hstack hstack
    · intro hNoPan pa2 sa2 hpa2 hsa2
      have hQ' := hQ (by change ev.isPanic = false; rw [hEvEq]; exact hNoPan) pa2 sa2 (by cases curr <;> exact hpa2) (by cases curr <;> exact hsa2)
      rw [← hEvEq]; exact hQ'

private theorem enc_b5
    {futPtr v84 v14 v16 v12 v6 : BitVec 64} {v10 : BitVec 128} {bs312 : List (BitVec 8)} {payloadP : SepProp}
    (hl312 : bs312.length = 312)
    (hLoadPrev : ∀ prev curr, evalLoadSession sops.sessDec tree.entries chSess rName rDev = some (some (prev, curr)) → prev = [])
    (hLoadUnpack : match evalLoadSession sops.sessDec tree.entries chSess rName rDev with
      | none =>
        ∃ bs40 : List (BitVec 8),
          v84 = resultOkNeg2Word ∧ bs40.length = 40 ∧
          v16 = word64OfBytesLE bs40 0 ∧ v12 = word64OfBytesLE (bs40.drop 8) 0 ∧
          v10 = word128OfBytesLE (bs40.drop 16) 0 ∧ v6 = word64OfBytesLE (bs40.drop 32) 0 ∧
          (payloadP ⊢ ((ptsToU64 (sretPtr + 8#64) .full v14 ∗ ptsTo (sretPtr + 8#64 + 8#64) .full bs40) -∗
            SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full))
      | some optRec0 => LoadOptPred m.Block (ab 0) v84 v14 v16 v12 v6 v10 bs312 payloadP (optRec0.map Prod.snd))
    (hLoadDom : ∀ prev curr sd, evalLoadSession sops.sessDec tree.entries chSess rName rDev = some (some (prev, curr)) →
      curr = some sd → encSdDom F K pops sops ptext rName lName rDev lDev tape sd)
    (hpa : encLoadPhys pops sops tree.entries chSess ptext.length rName rDev ≤ pa)
    (hsa : encLoadSlots pops sops tree.entries chSess ptext.length rName rDev ≤ sa)
    (hstack : ptsToUninit (ab 0) 88 ∗ ptsToUninit (ab 0 + 176#64) 76 ∗
      ptsToUninit (ab 0 + 264#64) 864 ∗ ptsToUninit (ab 0 + 1129#64) 1 ∗
      ptsToUninit (ab 0 + 1136#64) 16 ∗ ptsToUninit (ab 0 + 1184#64) 216 ∗
      ptsToUninit (ab 0 + 1408#64) 368 ∗ ptsToUninit (ab 0 + 1784#64) 1160 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 2944)
    (hQ : (ratchetEncEval F K pops sops tree.entries ptext rName rDev lName lDev
        chIdOwn chIdPeers chSess tape).isPanic = false →
      ∀ pa2 sa2 : Nat,
        pa - encLoadPhys pops sops tree.entries chSess ptext.length rName rDev ≤ pa2 →
        sa - encLoadSlots pops sops tree.entries chSess ptext.length rName rDev ≤ sa2 →
      let ev := ratchetEncEval F K pops sops tree.entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape
      EncEvalPost pl m.Block sretPtr idPtr sessPtr ev ∗
      EncBaseRes pl m.Block ptPtr remotePtr localPtr dqPt dqR dqL ptext rName lName rDev lDev ∗
      EncCoinsEx pl dqTape ∗ fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2 ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    let ev := ratchetEncEval F K pops sops tree.entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape
    RatchetEncRoCtx pl ∗ ptsToUninit (ab 0) 88 ∗
    EncArgs pl (ab 0) ptPtr remotePtr localPtr sessPtr idPtr ptext.length ∗
    ptsToU64 (ab 0 + 264#64) .full remotePtr ∗ ptsToUninit (ab 0 + 272#64) 856 ∗
    ptsToU8 (ab 0 + 1129#64) .full 0#8 ∗
    ptsToU64 (ab 0 + 1136#64) .full futPtr ∗ ptsToU64 (ab 0 + 1144#64) .full (pl.atomAddr loadSessionFutVtAtom.id) ∗
    ptsToUninit (ab 0 + 1184#64) 216 ∗
    ptsToU64 (ab 0 + 1408#64) .full v84 ∗ ptsToU64 (ab 0 + 1416#64) .full v14 ∗
    ptsToU64 (ab 0 + 1424#64) .full v16 ∗ ptsToU64 (ab 0 + 1432#64) .full v12 ∗
    ptsToU128 (ab 0 + 1440#64) .full v10 ∗ ptsToU64 (ab 0 + 1456#64) .full v6 ∗
    ptsTo (ab 0 + 1464#64) .full bs312 ∗ payloadP ∗ ptsToUninit (ab 0 + 1784#64) 1160 ∗
    LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.BoxedFuture24AddrOwn m.Block futPtr sessPtr remotePtr 1#8 ∗
    EncCallerRes pl m.Block ptPtr remotePtr localPtr sessPtr idPtr nextPtr dqPt dqR dqL dqTape ptext rName lName rDev lDev chIdPeers chSess tape ∗
    (if ev.isPanic then abortPre else fsTreeOwn dqFs tree) ∗
    m.Heap pa sa ∗ ptsToUninit sretPtr 248 ∗ stackRest ∗ remP ⊢
    encBlk onExit ext ab Q 5
      [.int .w64 sretPtr, .int .w64 (ab 0 + 1408#64), .int .w64 v84, .int .w64 (ab 0 + 2944#64)] := by
  intro ext ev; dsimp only [encBlk]
  v5_split_uninit (ab 0 + 1784#64) into [312, 16, 8, 824]
  prog_enter; prog_steps_block
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl
    (encCall_memcpy m F K pops sops abortPre (ab 0) .full bs312)
    (xs := [ab 0 + 1784#64, ab 0 + 1464#64, 312#64]) rfl rfl
  · dsimp only [gprPre, regsOfGpr, memcpyUninitSpec]
    apply entails_pure_frame ⟨hl312,
      ptr_add_bnd (by simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega),
      ptr_add_bnd (by simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega)⟩
    sep_frame; exact Entails.rfl
  · intro _
    dsimp only [gprPost1, regsOfGpr, memcpyUninitSpec]; v5_unpack
    have hVtDup : RatchetEncRoCtx pl ⊢ RatchetEncRoCtx pl ∗
        ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id) .discarded (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
        ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 8#64) .discarded 24#64 ∗
        ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 16#64) .discarded 8#64 := by
      refine Entails.trans (Entails.of_eq (pers_dup (RatchetEncRoCtx pl))) (sepConj_mono_right _ ?_)
      dsimp only [RatchetEncRoCtx, LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.DynFutureVtableLoaded]; sep_cancel
    sep_rw [hVtDup]; prog_steps_block
    have hToB7 : ∀ {P : SepProp},
        (P ⊢ encBlk onExit ext ab Q 7
          [.int .w64 sretPtr, .int .w64 futPtr, .int .w64 v84, .int .w64 (ab 0 + 2944#64),
           .int .w64 v16, .int .w64 (pl.atomAddr loadSessionFutVtAtom.id), .int .w64 v12,
           .int .w64 (ab 0 + 1408#64), .int .w64 v14, .int .w64 (ab 0 + 1184#64)]) →
        P ⊢ if (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id == 0#64) = true then
          encBlk onExit ext ab Q 7
            [.int .w64 sretPtr, .int .w64 futPtr, .int .w64 v84, .int .w64 (ab 0 + 2944#64),
             .int .w64 v16, .int .w64 (pl.atomAddr loadSessionFutVtAtom.id), .int .w64 v12,
             .int .w64 (ab 0 + 1408#64), .int .w64 v14, .int .w64 (ab 0 + 1184#64)]
        else encBlk onExit ext ab Q 6
          [.int .w64 (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id), .int .w64 sretPtr, .int .w64 futPtr, .int .w64 v84, .int .w64 (ab 0 + 2944#64),
           .int .w64 v16, .int .w64 (pl.atomAddr loadSessionFutVtAtom.id), .int .w64 v12,
           .int .w64 (ab 0 + 1408#64), .int .w64 v14, .int .w64 (ab 0 + 1184#64)] := fun h7 => by
      cases pl.atomAddr cliDropGlueGetIdentityClosureAtom.id == 0#64
      · rw [ite_false_eq]; dsimp only [encBlk]; prog_enter; prog_steps_block
        apply wpProgOps_callInd_gpr1 rfl (encIndCall_noop1 m F K pops sops abortPre (ab 0)) (xs := [futPtr]) rfl rfl
        · dsimp only [gprPre, regsOfGpr, noopRetSpec]; sep_frame; exact Entails.rfl
        · intro _; dsimp only [gprPost1, regsOfGpr, noopRetSpec]; prog_term; exact Entails.trans (by sep_perm) h7
      · rw [ite_true_eq]; exact h7
    refine hToB7 ?_
    dsimp only [encBlk]; prog_enter; prog_steps_block; prog_enter; prog_steps_block
    apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd rfl
      (encCall_dealloc m F K pops sops abortPre (ab 0) futPtr 24 pa sa) (xs := [futPtr, 24#64, 8#64]) rfl rfl
    · dsimp only [gprPre, regsOfGpr, freeBlockNoRefundSpec]
      sep_rw [bupd_forget_boxed24]; v5_unpack; rename_i hfAll; rcases hfAll with ⟨hfNe, _, _⟩
      refine Entails.trans ?_ (bupd_intro _); apply entails_pure_frame ⟨rfl, hfNe⟩; sep_frame; exact Entails.rfl
    · dsimp only [gprPost0, regsOfGpr, freeBlockNoRefundSpec]
      sep_rw [drop_emp (ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id) .discarded (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
        ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 8#64) .discarded 24#64 ∗
        ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 16#64) .discarded 8#64)]
      dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.as64, ↓reduceDIte]
      prog_steps_block
      cases hLd : evalLoadSession sops.sessDec tree.entries chSess rName rDev with
      | none =>
        rw [hLd] at hLoadUnpack
        rcases hLoadUnpack with ⟨bs40, hv84, hl40, hv16, hv12, hv10, hv6, hPay⟩
        subst hv84; subst hv16; subst hv12; subst hv10; subst hv6
        have hEvErr : ev = .err := by dsimp only [ev, ratchetEncEval]; rw [hLd]
        have hPanF : ev.isPanic = false := by rw [hEvErr]; rfl
        rw [hPanF]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show (!(resultOkNeg2Word + 2#64 == 0#64)) = false by decide, ite_false_eq]
        v5_split_uninit (ab 0 + 2120#64) into [392, 16, 8, 192, 216]
        prog_enter; prog_steps_block 1
        refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 2536#64) 192 ∗ _) (elim_uninit_load (ab 0 + 2536#64) 192 _ fun bs192 hl192 => ?_)
        prog_steps_block
        have hl216 : (bs40.drop 16 ++ bs192).length = 216 := by simp [hl40, hl192]
        have hJoin216 := join_bs40_16_192 (ab 0 + 2512#64) hl40 hl192; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hJoin216
        dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.as64, ↓reduceDIte]
        sep_rw [Entails.of_eq hJoin216]
        refine' Entails.trans ?_
          (enc_b39 (remP := RatchetEncRoCtx pl ∗ payloadP ∗
            EncCallerRes pl m.Block ptPtr remotePtr localPtr sessPtr idPtr nextPtr dqPt dqR dqL dqTape ptext rName lName rDev lDev chIdPeers chSess tape ∗
            fsTreeOwn dqFs tree ∗ m.Heap pa sa ∗ remP) hab hl216 ?_ ?_)
        · sep_frame; exact Entails.rfl
        · enc_hstack hstack
        · sep_rw [hPay]; rw [show sretPtr + 8#64 + 8#64 = sretPtr + 16#64 by bv_omega]; sep_rw [pack_spe_sret_err hsret248 hl40 hl192]
          refine Entails.trans ?_ (hQ hPanF pa sa (by omega) (by omega))
          dsimp only [ev] at hEvErr; rw [hEvErr]; dsimp only [EncCallerRes]
          sep_rw [encEvalPost_err_intro, encCoinsEx_intro]; sep_cancel
      | some optRec0 =>
        let optRec : Option (Option ProtoSessionData) := optRec0.map Prod.snd
        rw [hLd] at hLoadUnpack
        have hv84Ne2 : (!(v84 + 2#64 == 0#64)) = true := by
          cases optRec0 with
          | none => rw [hLoadUnpack.1]; decide
          | some tup =>
            rcases tup with ⟨prev, curr⟩; rcases hLoadUnpack with ⟨prevCap, _, hv84, _, hpv63, _⟩; rw [hv84]
            have h : BitVec.ofNat 64 prevCap + 2#64 ≠ 0#64 := by
              intro hEq; have ht := congrArg BitVec.toNat hEq
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : prevCap < 2 ^ 64)] at ht; omega
            simp [beq_eq_false_iff_ne.mpr h]
        rw [hv84Ne2, ite_true_eq]
        have hSp312 := ptsTo_append (addr := ab 0 + 1464#64) (dq := .full) (bs1 := bs312.take 192) (bs2 := bs312.drop 192) (by simp [hl312])
        rw [List.take_append_drop, show BitVec.ofNat 64 (bs312.take 192).length = 192#64 by simp [hl312]] at hSp312
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hSp312
        have hP1136 : ptsToU64 (ab 0 + 1136#64) .full futPtr ∗ ptsToU64 (ab 0 + 1144#64) .full (pl.atomAddr loadSessionFutVtAtom.id) ⊢
            |==> ptsToUninit (ab 0 + 1136#64) 16 := by enc_forget_uninit
        have hTake192 : (bs312.take 192).length = 192 := by simp [hl312]
        have hP1408 : ptsToU64 (ab 0 + 1408#64) .full v84 ∗ ptsToU64 (ab 0 + 1416#64) .full v14 ∗
            ptsToU64 (ab 0 + 1424#64) .full v16 ∗ ptsToU64 (ab 0 + 1432#64) .full v12 ∗
            ptsToU128 (ab 0 + 1440#64) .full v10 ∗ ptsToU64 (ab 0 + 1456#64) .full v6 ∗
            ptsTo (ab 0 + 1464#64) .full (bs312.take 192) ⊢ |==> ptsToUninit (ab 0 + 1408#64) 248 := by enc_forget_uninit
        have hEvEq : ev = encOptRecEval F K pops sops tree.entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape optRec := by
          dsimp only [ev, ratchetEncEval, encOptRecEval, encSdEval, encDecodeIkEval, optRec]; rw [hLd]
          cases optRec0 with
          | none => rfl
          | some tup =>
            rcases tup with ⟨prev, curr⟩; have hp := hLoadPrev prev curr hLd; subst hp
            cases curr with
            | none => rfl
            | some sd =>
              dsimp only [Option.map]; cases hExt : pops.otrExtract sd with
              | error _ => rfl
              | ok otr =>
                have hNe := (hLoadDom [] (some sd) sd hLd rfl).2.2.2.2 otr hExt |>.1
                have hEf : sd.remoteIdentityPublic.isEmpty = false := by cases h : sd.remoteIdentityPublic.isEmpty <;> [rfl; exact absurd h hNe]
                simp only [hEf, Bool.false_eq_true, ↓reduceIte, Except.map]
                cases LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey sd.remoteIdentityPublic <;> rfl
        have hPaEq : encLoadPhys pops sops tree.entries chSess ptext.length rName rDev = encOptRecPhys pops sops ptext.length rName.length optRec := by
          dsimp only [encLoadPhys, encOptRecPhys, optRec]; rw [hLd]
          cases optRec0 with | none => rfl | some tup => rcases tup with ⟨_, curr⟩; cases curr <;> rfl
        have hSaEq : encLoadSlots pops sops tree.entries chSess ptext.length rName rDev = encOptRecSlots pops sops ptext.length rName.length optRec := by
          dsimp only [encLoadSlots, encOptRecSlots, optRec]; rw [hLd]
          cases optRec0 with | none => rfl | some tup => rcases tup with ⟨_, curr⟩; cases curr <;> rfl
        sep_rw [Entails.of_eq (congrArg (fun e : EncHrmEval => if e.isPanic then abortPre else fsTreeOwn dqFs tree) hEvEq), Entails.of_eq hSp312]
        refine' Entails.trans ?_
          (enc_b11 m F K pops sops abortPre (Q := Q) (chIdOwn := chIdOwn)
            (v84 := v84) (v14 := v14) (v16 := v16) (v12 := v12) (v6 := v6) (v10 := v10) (bs312 := bs312)
            (optRec := optRec) (pa := pa) (sa := sa) (remP := remP)
            hab habAl hsret248 hid80 hremNe hremAl hlocNe hptLt hrLen hchPeersLen hchSessLen hvalidPeers
            hl312 hLoadUnpack
            (fun curr sd hO hC => by
              dsimp only [optRec] at hO; cases optRec0 with
              | none => cases hO
              | some tup => rcases tup with ⟨prev, curr'⟩; injection hO with hEq; subst hEq; exact hLoadDom prev curr' sd hLd hC)
            (by rw [← hPaEq]; exact hpa) (by rw [← hSaEq]; exact hsa) hP1136 hP1408 ?_ ?_)
        · sep_frame; exact Entails.rfl
        · enc_hstack hstack
        · intro hNoPan pa2 sa2 hpa2 hsa2
          refine Entails.trans ?_ (hQ (by change ev.isPanic = false; rw [hEvEq]; exact hNoPan) pa2 sa2 (by rw [hPaEq]; exact hpa2) (by rw [hSaEq]; exact hsa2))
          dsimp only [ev] at hEvEq; rw [hEvEq]; exact Entails.rfl

end WaveDInner

/-! ## 7. Entry Block (`b0`) & Top-Level `AbiCallOk` Assembly -/

private theorem enc_b0 (abortEnv : SepProp)
    {sp0 : BitVec 64} {dqSp : Dfrac} {hrmP hrmS : Nat}
    (hSp0 : ab 0 + 3040#64 = sp0)
    (hpanFs : (ratchetEncEval F K pops sops tree.entries ptext rName rDev lName lDev
      chIdOwn chIdPeers chSess tape).isPanic = true → dqFs = .full)
    (habort : abortEnv ∗ fsTreeOwn .full tree ⊢ abortPre)
    (hdom : ratchetEncFullDom F K pops sops tree ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape)
    (hotrAfterEq : ∀ sd, pops.otrSessionAfter sd = sd ∨ pops.otrSessionAfter sd = { sd with pqRatchetState := [] })
    (hunackAfter : ∀ sd, pops.unackEval (pops.otrSessionAfter sd) = pops.unackEval sd)
    (hphys : ratchetPhys pops sops ptext.length ≤ hrmP)
    (hslots : ratchetSlots pops sops ptext.length ≤ hrmS)
    (hpaIn : hrmP ≤ pa) (hsaIn : hrmS ≤ sa)
    (hQ : (ratchetEncEval F K pops sops tree.entries ptext rName rDev lName lDev
        chIdOwn chIdPeers chSess tape).isPanic = false →
      ∀ pa2 sa2 : Nat, pa - hrmP ≤ pa2 → sa - hrmS ≤ sa2 →
      let ev := ratchetEncEval F K pops sops tree.entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape
      EncEvalPost pl m.Block sretPtr idPtr sessPtr ev ∗
      ptsToU64 sp0 dqSp 0#64 ∗ ptsToU32 (sp0 + 8#64) dqSp 0#32 ∗
      EncBaseRes pl m.Block ptPtr remotePtr localPtr dqPt dqR dqL ptext rName lName rDev lDev ∗
      EncCoinsEx pl dqTape ∗ fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2 ∗ remP ⊢ |==> Q []) :
    let ext := ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0)
    let ev := ratchetEncEval F K pops sops tree.entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape
    RatchetEncRoCtx pl ∗ ptsToUninit (ab 0) 2944 ∗
    ptsToU64 sp0 dqSp 0#64 ∗ ptsToU32 (sp0 + 8#64) dqSp 0#32 ∗
    EncCallerRes pl m.Block ptPtr remotePtr localPtr sessPtr idPtr nextPtr dqPt dqR dqL dqTape ptext rName lName rDev lDev chIdPeers chSess tape ∗
    fsTreeOwn dqFs tree ∗ (if ev.isPanic then abortEnv else emp) ∗
    m.Heap pa sa ∗ ptsToUninit sretPtr 248 ∗ remP ⊢
    encBlk onExit ext ab Q 0
      [.int .w64 sretPtr, .int .w64 ptPtr, .int .w64 (BitVec.ofNat 64 ptext.length),
       .int .w64 remotePtr, .int .w64 localPtr, .int .w64 sessPtr,
       .int .w64 (pl.atomAddr sessionStoreVtAtom.id), .int .w64 idPtr,
       .int .w64 (pl.atomAddr identityStoreVtAtom.id)] := by
  intro ext ev; dsimp only [encBlk, EncCallerRes]
  rcases hdom with ⟨⟨hrLen, _, _, _, hvalidSess, hvalidPeers, hchPeersLen, hchSessLen, hdeser, hloadDom⟩, hpanAll⟩
  have hSp0_8 : ab 0 + 3048#64 = sp0 + 8#64 := by rw [← hSp0, BitVec.add_assoc]; rfl
  have ⟨h1408Al, _, _, _⟩ := ab0_off_props hab habAl
  have hsret56 : (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 := ptr_add_bnd (by omega)
  have h296Bnd : (ab 0 + 296#64).toNat + 344 ≤ 2 ^ 64 := ptr_add_bnd (by omega)
  have hRoLoad : RatchetEncRoCtx pl ⊢
      ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 24#64) .discarded (pl.symAddr loadSessionSym) ∗
      ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 24#64) .discarded (pl.atomAddr loadSessionPollAtom.id) := by
    dsimp only [RatchetEncRoCtx, LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.DynFutureVtableLoaded]; sep_cancel
  sep_rw [hRoLoad]
  v5_split_uninit (ab 0) into
    [8, 80, 8, 4, 4, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 4, 4, 8, 8,
     856, 2, 6, 8, 8, 8, 8, 8, 8, 216, 8, 368, 8, 1160]
  prog_enter; prog_pure_n 5; simp only [hSp0]; prog_steps_block 4; simp only [hSp0_8]; prog_steps_block
  have hPhysFlat : 48000000 + 6 * pops.callPhys + sops.otrPhys ptext.length + 2 * sops.sessPollPhys + 2 * sops.pollPhys ≤ hrmP := by
    simp only [ratchetPhys, Nat.max_def] at hphys; split at hphys <;> omega
  have hSlotsFlat : 18000 + 6 * pops.callSlots + sops.otrSlots ptext.length + 2 * sops.sessPollSlots + 2 * sops.pollSlots ≤ hrmS := by
    simp only [ratchetSlots, Nat.max_def] at hslots; split at hslots <;> omega
  have hmc32 : mallocPhysCost 32 ≤ 1081344 + 24 := by decide
  have hms32 : mallocSlotsCost 32 ≤ 64 := by decide
  have hmc24 : mallocPhysCost 24 ≤ 1081344 + 24 := by decide
  have hms24 : mallocSlotsCost 24 ≤ 64 := by decide
  apply wpProgOps_callInd_gpr2 rfl
    (encIndCall_load_sess m F K pops sops abortPre (ab 0) sessPtr remotePtr pa sa) (xs := [sessPtr, remotePtr]) rfl rfl
  · dsimp only [gprPre, regsOfGpr, loadSessionSpec, LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.boxed24AddrTraitSpec]
    apply entails_pure_frame ⟨rfl, rfl, by omega, by omega⟩; sep_frame; exact Entails.rfl
  · intro futPtr futVt
    dsimp only [gprPost2, regsOfGpr, loadSessionSpec, LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs.boxed24AddrTraitSpec]
    v5_unpack; rename_i hVtEq; subst hVtEq; prog_steps_block
    dsimp only [EncBaseRes]
    sep_rw [cliAddressOwn_split_ref remotePtr dqR rName rDev]
    v5_unpack; rename_i pad7 hremPad; rcases hremPad with ⟨_, hpad7⟩
    apply wpProgOps_callInd_sret rfl
      (encIndCall_load_sess_poll m F K pops sops abortPre (ab 0)
        (ab 0 + 1408#64) futPtr sessPtr remotePtr .full dqR dqFs tree chSess rName rDev
        (pa - mallocPhysCost 24) (sa - mallocSlotsCost 24))
      (sretPtr := ab 0 + 1408#64) (xs := [futPtr, ab 0 + 1152#64]) rfl rfl
    · dsimp only [sretPre, regsOfGpr, loadSessionPollSpec]
      apply entails_pure_frame ⟨rfl, rfl, h1408Al, ptr_add_bnd (by omega), hrLen, hvalidSess, hdeser, by omega, by omega⟩
      sep_frame; exact Entails.rfl
    · dsimp only [sretPost, regsOfGpr, loadSessionPollSpec]
      v5_unpack; rename_i paL saL hpaLsaL; rcases hpaLsaL with ⟨hpaL, hsaL⟩
      sep_rw [cliAddressRef_join_own remotePtr dqR rName rDev hpad7]
      have hAbortConv : fsTreeOwn dqFs tree ∗ (if ev.isPanic then abortEnv else emp) ⊢
          (if ev.isPanic then abortPre else fsTreeOwn dqFs tree) := by
        cases hP : ev.isPanic with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, AtomSep.sepConj_emp]; exact Entails.rfl
        | true => simp only [↓reduceIte]; have hFull := hpanFs hP; subst hFull; exact Entails.trans (by sep_perm) habort
      have hUnpack :
          LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.LoadSessionPollResultOwn m.Block (ab 0 + 1408#64)
            (evalLoadSession sops.sessDec tree.entries chSess rName rDev) ⊢
          ∃ₛ (v84 v14 v16 v12 v6 : BitVec 64) (v10 : BitVec 128) (bs312 : List (BitVec 8)) (payloadP : SepProp),
            ⌜bs312.length = 312 ∧ v84 + 3#64 ≠ 0#64 ∧
             (match evalLoadSession sops.sessDec tree.entries chSess rName rDev with
              | none =>
                ∃ bs40 : List (BitVec 8),
                  v84 = resultOkNeg2Word ∧ bs40.length = 40 ∧
                  v16 = word64OfBytesLE bs40 0 ∧ v12 = word64OfBytesLE (bs40.drop 8) 0 ∧
                  v10 = word128OfBytesLE (bs40.drop 16) 0 ∧ v6 = word64OfBytesLE (bs40.drop 32) 0 ∧
                  (payloadP ⊢ ((ptsToU64 (sretPtr + 8#64) .full v14 ∗ ptsTo (sretPtr + 8#64 + 8#64) .full bs40) -∗
                    SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full))
              | some optRec0 => LoadOptPred m.Block (ab 0) v84 v14 v16 v12 v6 v10 bs312 payloadP (optRec0.map Prod.snd))⌝ ∗
            ptsToU64 (ab 0 + 1408#64) .full v84 ∗ ptsToU64 (ab 0 + 1416#64) .full v14 ∗
            ptsToU64 (ab 0 + 1424#64) .full v16 ∗ ptsToU64 (ab 0 + 1432#64) .full v12 ∗
            ptsToU128 (ab 0 + 1440#64) .full v10 ∗ ptsToU64 (ab 0 + 1456#64) .full v6 ∗
            ptsTo (ab 0 + 1464#64) .full bs312 ∗ payloadP := by
        cases hLd : evalLoadSession sops.sessDec tree.entries chSess rName rDev with
        | none =>
          dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.LoadSessionPollResultOwn]
          v5_unpack; rename_i tail312 h312p; have hl312 := h312p.2
          sep_rw [RatchetEncrypt1.relocHead_speAny m.Block (ab 0 + 1408#64 + 8#64) (sretPtr + 8#64) hsret56]
          v5_unpack; rename_i wTag bs40 h40p; have hl40 := h40p.2
          rw [RatchetEncrypt2.split_ptsTo_40 (ab 0 + 1408#64 + 8#64 + 8#64) hl40]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
          refine Entails.trans ?_ (sepExists_intro _ resultOkNeg2Word); refine Entails.trans ?_ (sepExists_intro _ wTag)
          refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE bs40 0)); refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE (bs40.drop 8) 0))
          refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE (bs40.drop 32) 0)); refine Entails.trans ?_ (sepExists_intro _ (word128OfBytesLE (bs40.drop 16) 0))
          refine Entails.trans ?_ (sepExists_intro _ tail312); refine Entails.trans ?_ (sepExists_intro _ ((ptsToU64 (sretPtr + 8#64) .full wTag ∗ ptsTo (sretPtr + 16#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full))
          exact pure_sepConj_intro_left ⟨hl312, by decide, bs40, rfl, hl40, rfl, rfl, rfl, rfl, Entails.rfl⟩ (by sep_perm)
        | some optRec0 =>
          cases optRec0 with
          | none =>
            dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.LoadSessionPollResultOwn]
            v5_unpack; rename_i tail360 h360p; have hl360 := h360p.2
            rw [RatchetEncrypt1.split_ptsTo_word64 (ab 0 + 1408#64 + 8#64) (n := 352) hl360,
                RatchetEncrypt1.split_ptsTo_word64 ((ab 0 + 1408#64 + 8#64) + 8#64) (n := 344) (by simp [hl360]),
                RatchetEncrypt1.split_ptsTo_word64 (((ab 0 + 1408#64 + 8#64) + 8#64) + 8#64) (n := 336) (by simp [hl360]),
                RatchetEncrypt1.split_ptsTo_word128 ((((ab 0 + 1408#64 + 8#64) + 8#64) + 8#64) + 8#64) (n := 320) (by simp [hl360]),
                RatchetEncrypt1.split_ptsTo_word64 (((((ab 0 + 1408#64 + 8#64) + 8#64) + 8#64) + 8#64) + 16#64) (n := 312) (by simp [hl360])]
            simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
            refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord); refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE tail360 0))
            refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE (tail360.drop 8) 0)); refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE (tail360.drop 16) 0))
            refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE (tail360.drop 40) 0)); refine Entails.trans ?_ (sepExists_intro _ (word128OfBytesLE (tail360.drop 24) 0))
            refine Entails.trans ?_ (sepExists_intro _ (tail360.drop 48)); refine Entails.trans ?_ (sepExists_intro _ emp)
            exact pure_sepConj_intro_left ⟨by simp [hl360], by decide, rfl, Entails.rfl⟩ (by simp only [AtomSep.sepConj_emp]; sep_perm)
          | some tup =>
            rcases tup with ⟨prev, curr⟩; have hp : prev = [] := (hloadDom prev curr hLd).1; subst hp
            dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.LoadSessionPollResultOwn, SessionRecordRawOwn, RustVecVecU8Own, RustVecU8SliceOwn]
            v5_unpack; rename_i prevCap prevBuf _ hpvAll; rcases hpvAll with ⟨_, _, hpv63, hpv24, hpvNe, hpvAl, hpvBnd⟩
            simp only [List.length_nil, Nat.sub_zero, show BitVec.ofNat 64 (24 * 0) = 0#64 from rfl, BitVec.add_zero, AtomSep.emp_sepConj]
            have hCurrReloc : OptSessionStructureOwn m.Block (ab 0 + 1408#64 + 0x18#64) .full curr ⊢
                ∃ₛ (currW0 : BitVec 64) (currBs336 : List (BitVec 8)),
                  ⌜currBs336.length = 336 ∧ (match (generalizing := false) curr with | none => currW0 = vecNoneNicheWord | some _ => LibsignalBinary.Proofs.Cli.RatchetEncrypt1.IsVecCapWord currW0)⌝ ∗
                  ptsToU64 (ab 0 + 1432#64) .full currW0 ∗ ptsTo (ab 0 + 1440#64) .full currBs336 ∗
                  ((ptsToU64 (ab 0 + 296#64) .full currW0 ∗ ptsTo (ab 0 + 304#64) .full currBs336) -∗ OptSessionStructureOwn m.Block (ab 0 + 296#64) .full curr) := by
              cases curr with
              | none =>
                dsimp only [OptSessionStructureOwn]; v5_unpack; rename_i tail336 h336p; have hl336 := h336p.2
                refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord); refine Entails.trans ?_ (sepExists_intro _ tail336)
                refine pure_sepConj_intro_left ⟨hl336, rfl⟩ ?_; simp only [BitVec.add_assoc, BitVec.reduceAdd]
                refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 1432#64) .full vecNoneNicheWord ∗ ptsTo (ab 0 + 1440#64) .full tail336 ∗ emp)
                  (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
                refine Entails.trans ?_ (sepExists_intro _ tail336); exact pure_sepConj_intro_left ⟨h296Bnd, hl336⟩ (by sep_perm)
              | some sd =>
                dsimp only [OptSessionStructureOwn]
                refine Entails.trans (RatchetEncrypt1.relocHead_sessionStructure m.Block sd (ab 0 + 1408#64 + 0x18#64) (ab 0 + 296#64) h296Bnd) ?_
                v5_unpack; rename_i currW0 currBs336 hP; rcases hP with ⟨hCap, hl336⟩
                refine Entails.trans ?_ (sepExists_intro _ currW0); refine Entails.trans ?_ (sepExists_intro _ currBs336)
                exact pure_sepConj_intro_left ⟨hl336, hCap⟩ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
            sep_rw [hCurrReloc]; v5_unpack; rename_i currW0 currBs336 hCurrP; rcases hCurrP with ⟨hl336, hCurrW0⟩
            rw [split_ptsTo_336_sess (ab 0 + 1440#64) hl336]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
            have hNe3 : BitVec.ofNat 64 prevCap + 3#64 ≠ 0#64 := by
              intro hEq; have ht := congrArg BitVec.toNat hEq
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : prevCap < 2 ^ 64)] at ht; omega
            refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 prevCap)); refine Entails.trans ?_ (sepExists_intro _ prevBuf)
            refine Entails.trans ?_ (sepExists_intro _ 0#64); refine Entails.trans ?_ (sepExists_intro _ currW0)
            refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE (currBs336.drop 16) 0)); refine Entails.trans ?_ (sepExists_intro _ (word128OfBytesLE currBs336 0))
            refine Entails.trans ?_ (sepExists_intro _ (currBs336.drop 24))
            refine Entails.trans ?_ (sepExists_intro _ ((if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗
              ((ptsToU64 (ab 0 + 296#64) .full currW0 ∗ ptsTo (ab 0 + 304#64) .full currBs336) -∗ OptSessionStructureOwn m.Block (ab 0 + 296#64) .full curr)))
            exact pure_sepConj_intro_left ⟨by simp [hl336], hNe3, prevCap, currBs336, rfl, rfl, hpv63, hpv24, hpvNe, hpvAl, hpvBnd, hl336, rfl, rfl, rfl, hCurrW0, Entails.rfl⟩ (by sep_perm)
      sep_rw [hAbortConv, hUnpack]
      v5_unpack; rename_i v84 v14 v16 v12 v6 v10 bs312 payloadP hLdAll
      rcases hLdAll with ⟨hl312, hv84Ne3, hLdUnpack⟩
      prog_pure
      have hFg0 : ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 80 ⊢ |==> ptsToUninit (ab 0) 88 := by enc_forget_uninit
      refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (bupd_frame_r_of hFg0 _) (elim_bupd_load ?_))
      prog_steps_block
      rw [show (!(v84 + 3#64 == 0#64)) = true by simp [beq_eq_false_iff_ne.mpr hv84Ne3], ite_true_eq]
      have h1128 : ptsTo (ab 0 + 1128#64) .full (Arm64.leBytes16 0#16) =
          ptsToU8 (ab 0 + 1128#64) .full 0#8 ∗ ptsToU8 (ab 0 + 1129#64) .full 0#8 := by
        have h := ptsTo_append (addr := ab 0 + 1128#64) (dq := .full) (bs1 := [0#8]) (bs2 := [0#8]) (by decide)
        simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
      dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.as64, ProofLib.V4.Val.asInt, ↓reduceDIte]
      sep_rw [Entails.of_eq h1128]
      have ⟨_, _, hPaL_ge, hPaL_sub⟩ := RatchetEncrypt5.enc_pa_bounds hPhysFlat hpaIn hmc24 hpaL
      have ⟨_, _, hSaL_ge, hSaL_sub⟩ := RatchetEncrypt5.enc_sa_bounds hSlotsFlat hsaIn hms24 hsaL
      have hMcR : mallocPhysCost rName.length ≤ 1093620 := by have := LibsignalBinary.Proofs.Cli.RatchetDefs.mallocPhysCost_le_linear rName.length; omega
      have hMsR : mallocSlotsCost rName.length ≤ 64 := LibsignalBinary.Proofs.Cli.RatchetDefs.mallocSlotsCost_le_const rName.length
      have hFinP : encFinishPhys sops rName.length ≤ 4337724 + sops.sessPollPhys + 2 * sops.pollPhys := by
        dsimp only [encFinishPhys]; rw [Nat.max_def]; split <;> omega
      have hFinS : encFinishSlots sops rName.length ≤ 256 + sops.sessPollSlots + 2 * sops.pollSlots := by
        dsimp only [encFinishSlots]; rw [Nat.max_def]; split <;> omega
      have hCostPhysBnd : encLoadPhys pops sops tree.entries chSess ptext.length rName rDev ≤
          6630000 + 2 * pops.callPhys + sops.sessPollPhys + 2 * sops.pollPhys + sops.otrPhys ptext.length := by
        dsimp only [encLoadPhys, encOptRecPhys, encCurrPhys, encSdUnackPhys]
        cases hLd : evalLoadSession sops.sessDec tree.entries chSess rName rDev with
        | none => dsimp only; omega
        | some opt => cases opt with | none => dsimp only; omega | some tup =>
          rcases tup with ⟨prev, curr⟩; cases curr with | none => dsimp only; omega | some sd =>
          dsimp only; have hCt : (match pops.unackEval sd with | none => 0 | some opt => encUnackKyberPhys opt) ≤ 1146880 := by
            cases hU : pops.unackEval sd with | none => dsimp only; omega | some uOpt => cases uOpt with | none => dsimp only [encUnackKyberPhys]; omega | some uTup =>
              rcases uTup with ⟨opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId⟩; dsimp only [encUnackKyberPhys]
              cases kpkId <;> cases kyberCtOpt <;> try (dsimp only; omega)
              rename_i id bs; have hbs := (((hloadDom prev (some sd) hLd).2 sd rfl).2.2.2 opkId (some id) tvSec tvNsec bk (some bs) spkId hU).2.2.2 bs rfl
              dsimp only; split <;> [omega; (have := LibsignalBinary.Proofs.Cli.RatchetDefs.mallocPhysCost_le_linear bs.length; omega)]
          exact Nat.max_le.mpr ⟨by omega, Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right hCt (sops.otrPhys ptext.length)) pops.callPhys) hFinP) pops.callPhys) (by omega)⟩
      have hCostSlotsBnd : encLoadSlots pops sops tree.entries chSess ptext.length rName rDev ≤
          384 + 2 * pops.callSlots + sops.sessPollSlots + 2 * sops.pollSlots + sops.otrSlots ptext.length := by
        dsimp only [encLoadSlots, encOptRecSlots, encCurrSlots, encSdUnackSlots]
        cases hLd : evalLoadSession sops.sessDec tree.entries chSess rName rDev with
        | none => dsimp only; omega
        | some opt => cases opt with | none => dsimp only; omega | some tup =>
          rcases tup with ⟨_, curr⟩; cases curr with | none => dsimp only; omega | some sd =>
          dsimp only; have hCt : (match pops.unackEval sd with | none => 0 | some opt => encUnackKyberSlots opt) ≤ 64 := by
            cases pops.unackEval sd with | none => dsimp only; omega | some uOpt => cases uOpt with | none => dsimp only [encUnackKyberSlots]; omega | some uTup =>
              rcases uTup with ⟨_, kpkId, _, _, _, kyberCtOpt, _⟩; dsimp only [encUnackKyberSlots]
              cases kpkId <;> cases kyberCtOpt <;> try (dsimp only; omega)
              rename_i _ bs; dsimp only; split <;> [omega; exact LibsignalBinary.Proofs.Cli.RatchetDefs.mallocSlotsCost_le_const bs.length]
          exact Nat.max_le.mpr ⟨by omega, Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right hCt (sops.otrSlots ptext.length)) pops.callSlots) hFinS) pops.callSlots) (by omega)⟩
      have hLoadDom5 : ∀ prev curr sd,
          evalLoadSession sops.sessDec tree.entries chSess rName rDev = some (some (prev, curr)) →
          curr = some sd → encSdDom F K pops sops ptext rName lName rDev lDev tape sd := by
        intro prev curr sd hLd hC; subst hC
        obtain ⟨hPrev, hSd⟩ := hloadDom prev (some sd) hLd; subst hPrev
        obtain ⟨hrikLt, hppkTs, hotrAll, hunackBnd⟩ := hSd sd rfl
        refine ⟨hrikLt, hppkTs, hotrAfterEq sd, hunackAfter sd, fun otr hExt => ?_⟩
        obtain ⟨hrikNe, hpqrLe, hsendN, hsendS, hser⟩ := hotrAll otr hExt
        refine ⟨hrikNe, hpqrLe, hpanAll [] sd otr hLd hExt, ?_⟩
        cases hU : pops.unackEval sd with
        | none => trivial
        | some uOpt =>
          cases uOpt with
          | none => exact ⟨hsendN hU, fun sm otr' hE => (hser none sm otr' hE).2.1⟩
          | some uTup =>
            rcases uTup with ⟨opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId⟩
            obtain ⟨hts0, htsLt, hnsec, hctMax⟩ := hunackBnd opkId kpkId tvSec tvNsec bk kyberCtOpt spkId hU
            refine ⟨hts0, htsLt, hnsec, ?_, hsendS ⟨opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId, hU⟩, ?_⟩
            · cases kyberCtOpt with | none => trivial | some bs => have := hctMax bs rfl; dsimp only [VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ]; omega
            · intro sm otr' hE; obtain ⟨_, hserSd, hpksm⟩ := hser _ sm otr' hE
              exact ⟨hpksm opkId kpkId tvSec tvNsec bk kyberCtOpt spkId hU
                (fun a ha => RatchetEncrypt5.serializeProtocolAddresses_len_le_64 _ _ _ _ _ a ha), hserSd⟩
      have hFoldArgs :
          ptsToU64 (ab 0 + 176#64) .full ptPtr ∗ ptsToU64 (ab 0 + 184#64) .full (BitVec.ofNat 64 ptext.length) ∗
          ptsToU64 (ab 0 + 192#64) .full remotePtr ∗ ptsToU64 (ab 0 + 200#64) .full localPtr ∗
          ptsToU64 (ab 0 + 208#64) .full sessPtr ∗ ptsToU64 (ab 0 + 216#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
          ptsToU64 (ab 0 + 224#64) .full idPtr ∗ ptsToU64 (ab 0 + 232#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
          ptsToU64 (ab 0 + 240#64) .full 0#64 ∗ ptsToU32 (ab 0 + 248#64) .full 0#32 =
          EncArgs pl (ab 0) ptPtr remotePtr localPtr sessPtr idPtr ptext.length := rfl
      sep_rw [Entails.of_eq hFoldArgs]
      refine' Entails.trans ?_
        (enc_b5 m F K pops sops abortPre (Q := Q) (chIdOwn := chIdOwn) (futPtr := futPtr)
          (v84 := v84) (v14 := v14) (v16 := v16) (v12 := v12) (v6 := v6) (v10 := v10) (bs312 := bs312)
          (pa := paL) (sa := saL) (payloadP := payloadP)
          (remP := ptsToU64 sp0 dqSp 0#64 ∗ ptsToU32 (sp0 + 8#64) dqSp 0#32 ∗ remP)
          hab habAl hsret248 hid80 hremNe hremAl hlocNe hptLt hrLen hchPeersLen hchSessLen hvalidPeers
          hl312 (fun prev curr hLd => (hloadDom prev curr hLd).1) hLdUnpack hLoadDom5
          (by omega) (by omega) ?_ ?_)
      · dsimp only [EncCallerRes, EncBaseRes]; sep_frame; exact Entails.rfl
      · enc_forget_uninit
      · intro hNoPan pa2 sa2 hpa2 hsa2
        refine Entails.trans ?_ (hQ hNoPan pa2 sa2 (by omega) (by omega)); dsimp only [EncBaseRes]; sep_cancel

end WaveDMain

/-- End-to-end AAPCS64 contract for `libsignal_cli_ratchet::encrypt`, parameterized over any
domain `hops.encDom` refining `ratchetEncFullDom`. -/
theorem ratchet_encrypt_of_dom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps)
    (abortEnv : SepProp) {abortPre : SepProp}
    (sretPtr ptPtr remotePtr localPtr sessPtr idPtr nextPtr : BitVec 64)
    (dqPt dqR dqL dqFs dqTape dqSp : Dfrac) (tree : FsTree)
    (ptext rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (habort : ∀ curTree : FsTree, abortEnv ∗ fsTreeOwn .full curTree ⊢ abortPre := by
      intro curTree; exact sepExists_intro (fun t => abortEnv ∗ fsTreeOwn .full t) curTree)
    (hdom : ∀ tr pt rn rd ln ld c1 c2 c3 tp, hops.encDom tr pt rn rd ln ld c1 c2 c3 tp →
      ratchetEncFullDom F K pops sops tr pt rn rd ln ld c1 c2 c3 tp)
    (heval : hops.encEval = ratchetEncEval F K pops sops := by rfl)
    (hphys : ratchetPhys pops sops ptext.length ≤ hops.hrmPhys ptext.length := by omega)
    (hslots : ratchetSlots pops sops ptext.length ≤ hops.hrmSlots ptext.length := by omega)
    (hstack : ratchetStack m.mallocStackNeed m.freeStackNeed pops sops ≤ hops.hrmStack := by omega) :
    AbiCallOk onExit (pl.symAddr ratchetEncryptSym) ctx
      (ratchetEncryptSpec m hops abortEnv sretPtr ptPtr remotePtr localPtr sessPtr idPtr nextPtr
        dqPt dqR dqL dqFs dqTape dqSp tree ptext rName rDev lName lDev
        chIdOwn chIdPeers chSess tape physAvail slotsAvail) := by
  rw [hpl.sym_encrypt]
  let ev := ratchetEncEval F K pops sops tree.entries ptext rName rDev lName lDev
    chIdOwn chIdPeers chSess tape
  let v4Spec : BitVec 64 → V4CallSpec SepProp := fun sp0 =>
    { cc := cliRatchetEncrypt_l1.cc
      pre := fun args =>
        ⌜args = [.int .w64 sretPtr, .int .w64 ptPtr, .int .w64 (BitVec.ofNat 64 ptext.length),
          .int .w64 remotePtr, .int .w64 localPtr, .int .w64 sessPtr,
          .int .w64 (pl.atomAddr sessionStoreVtAtom.id), .int .w64 idPtr,
          .int .w64 (pl.atomAddr identityStoreVtAtom.id)] ∧
          sretPtr.toNat + 248 ≤ 2 ^ 64 ∧ remotePtr ≠ 0#64 ∧ remotePtr.toNat % 8 = 0 ∧
          localPtr ≠ 0#64 ∧ idPtr.toNat + 80 ≤ 2 ^ 64 ∧ ptext.length < 2 ^ 30 ∧
          (ev.isPanic = true → dqFs = .full) ∧
          ratchetEncFullDom F K pops sops tree ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape ∧
          hops.hrmPhys ptext.length ≤ physAvail ∧ hops.hrmSlots ptext.length ≤ slotsAvail⌝ ∗
        RatchetEncRoCtx pl ∗
        ptsToUninit sretPtr 248 ∗
        ptsToU64 sp0 dqSp 0#64 ∗ ptsToU32 (sp0 + 8#64) dqSp 0#32 ∗
        ptsTo ptPtr dqPt ptext ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        LibsignalBinary.Proofs.Cli.Coins.CoinsState pl dqTape nextPtr tape ∗
        CliHwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
        m.Heap physAvail slotsAvail ∗ (if ev.isPanic then abortEnv else emp)
      post := fun _ _ =>
        let resTail (pa sa : Nat) (c1 c2 c3 : DirChanges) (np' : BitVec 64) (tp' : List (BitVec 8)) : SepProp :=
          ptsToU64 sp0 dqSp 0#64 ∗ ptsToU32 (sp0 + 8#64) dqSp 0#32 ∗ ptsTo ptPtr dqPt ptext ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
          DirOwn m.Block idPtr 1#64 0 .full c1 ∗
          DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
          LibsignalBinary.Proofs.Cli.Coins.CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa sa
        match ev with
        | .panic => ⌜False⌝
        | .err => ∃ₛ (pa sa : Nat) (c1 c2 c3 : DirChanges) (np' : BitVec 64) (tp' : List (BitVec 8)),
            ⌜physAvail - hops.hrmPhys ptext.length ≤ pa ∧ slotsAvail - hops.hrmSlots ptext.length ≤ sa⌝ ∗
            PollReadyCiphertextResultOwn m.Block sretPtr none ∗ resTail pa sa c1 c2 c3 np' tp'
        | .ok (cm, c1, c2, c3) => ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
            ⌜physAvail - hops.hrmPhys ptext.length ≤ pa ∧ slotsAvail - hops.hrmSlots ptext.length ≤ sa⌝ ∗
            PollReadyCiphertextResultOwn m.Block sretPtr (some cm) ∗ resTail pa sa c1 c2 c3 np' tp' }
  have hCore : AbiCallOk onExit (pl.atomAddr encryptAtom.id) ctx
      (ProofLib.Arm64.V4.V4CallSpec.toAbiSpecWithSp cliRatchetEncrypt_cc
        (3040 + encMaxCalleeStack m pops sops) v4Spec) .sysv := by
    refine abiCallOk_of_wpFnTerm_noTpidrAtSp
      (extFn := fun ab => ratchetEncEnv cliRatchetEncrypt_ccTable m F K pops sops abortPre (ab 0))
      (stackOf := fun _ => encMaxCalleeStack m pops sops)
      (callerSpOf := fun ab => ab 0)
      (fun _ ab _ => ratchetEnc_extSound cliRatchetEncrypt_ccTable rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        m F K pops sops abortPre (ab 0) hpl hctx hm hproto hs)
      (ratchetEnc_lowerSound m F K pops sops abortPre hpl hctx hs) ?_
    intro sp0 args ab hLay
    dsimp only [v4Spec, wpFnTerm]
    have hAlloca : midAllocaRes arm64V4Arch.logic cliRatchetEncrypt_l1.allocas ab ⊢
        ⌜(ab 0).toNat + 2944 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 2944 := by
      change (⌜(ab 0).toNat + 2944 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 2944 ∗ emp) ⊢ _
      simp only [AtomSep.sepConj_emp]; exact Entails.rfl
    refine Entails.trans (sepConj_mono_right _ hAlloca) ?_
    rw [AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hArgs, hsret248, hremNe, hremAl, hlocNe, hid80, hptLt, hpanFs, hdomFull, hpaIn, hsaIn⟩ => ?_
    subst hArgs
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 2944 ≤ 2 ^ 64⌝ ∗ _)
      (pure_sepConj_elim_left fun hab => ?_)
    have hSp0 : ab 0 + 3040#64 = sp0 := hLay.ab0_add_frameSize_eq_sp0 (by decide +kernel)
    have habAl : (ab 0).toNat % 16 = 0 := by
      have h1 := congrArg BitVec.toNat hSp0
      rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
      have hSpAl := hLay.1; omega
    refine Entails.trans (by dsimp only [EncCallerRes, EncBaseRes]; sep_cancel)
      (enc_b0 m F K pops sops abortPre (ptPtr := ptPtr) (sessPtr := sessPtr) (nextPtr := nextPtr)
        (dqPt := dqPt) (dqR := dqR) (dqL := dqL) (dqTape := dqTape)
        (remP := DirOwn m.Block idPtr 1#64 0 .full chIdOwn)
        hab habAl hsret248 hid80 hremNe hremAl hlocNe hptLt abortEnv (dqSp := dqSp)
        hSp0 hpanFs (habort tree) hdomFull (fun sd => hproto.otr_session_after_eq sd)
        (fun sd => (RatchetEncrypt5.otrSessionAfter_props hproto sd).2.1)
        hphys hslots hpaIn hsaIn fun hNoPan pa2 sa2 hpa2 hsa2 => ?_)
    refine Entails.trans ?_ (bupd_intro _)
    dsimp only [EncCoinsEx]; v5_unpack; rename_i np' tp'
    cases hEv : ratchetEncEval F K pops sops tree.entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape with
    | panic => rw [hEv] at hNoPan; cases hNoPan
    | err =>
      dsimp only [ev]; rw [hEv]; dsimp only [EncEvalPost]; v5_unpack; rename_i c2 c3
      refine Entails.trans ?_ (sepExists_intro _ pa2); refine Entails.trans ?_ (sepExists_intro _ sa2)
      refine Entails.trans ?_ (sepExists_intro _ chIdOwn); refine Entails.trans ?_ (sepExists_intro _ c2)
      refine Entails.trans ?_ (sepExists_intro _ c3); refine Entails.trans ?_ (sepExists_intro _ np'); refine Entails.trans ?_ (sepExists_intro _ tp')
      exact pure_sepConj_intro_left ⟨hpa2, hsa2⟩ (by dsimp only [EncBaseRes]; sep_perm)
    | ok tup =>
      rcases tup with ⟨cm, c1, c2, c3⟩; dsimp only [ev]; rw [hEv]
      have hFinC1 : ∀ prev sd cm' ik otr',
          ratchetEncFinish sops tree.entries rName rDev chIdOwn chIdPeers chSess prev sd cm' ik otr' = .ok (cm, c1, c2, c3) → c1 = chIdOwn := by
        intro prev sd cm' ik otr' hF; dsimp only [ratchetEncFinish] at hF
        cases hP : evalPeerIdentity tree.entries chIdPeers rName <;> rw [hP] at hF
        · cases hF
        · rename_i pi; cases pi with
          | none => dsimp only at hF; cases hS : sops.sessEnc prev (some (applyOtrProto otr' sd)) <;> rw [hS] at hF <;> [cases hF; (injection hF with hT; injection hT with _ hC; injection hC with hC1 _; exact hC1.symm)]
          | some _ =>
            dsimp only at hF; split at hF
            · cases hF
            · cases hS : sops.sessEnc prev (some (applyOtrProto otr' sd)) <;> rw [hS] at hF <;> [cases hF; (injection hF with hT; injection hT with _ hC; injection hC with hC1 _; exact hC1.symm)]
      have hc1 : c1 = chIdOwn := by
        dsimp only [ratchetEncEval] at hEv
        cases hLd : evalLoadSession sops.sessDec tree.entries chSess rName rDev <;> rw [hLd] at hEv
        · cases hEv
        · rename_i opt; cases opt with | none => cases hEv | some t =>
          rcases t with ⟨prev, curr⟩; cases curr with | none => cases hEv | some sd =>
          dsimp only at hEv; cases hExt : pops.otrExtract sd <;> rw [hExt] at hEv
          · cases hEv
          · rename_i otr; dsimp only at hEv
            cases hEmp : sd.remoteIdentityPublic.isEmpty <;> simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hEv
            · cases hIk : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey sd.remoteIdentityPublic <;> rw [hIk] at hEv
              · cases hEv
              · rename_i ik; dsimp only [Except.map, ratchetEncFromUnack] at hEv
                cases hUn : pops.unackEval sd <;> rw [hUn] at hEv
                · cases hEv
                · rename_i uOpt; cases uOpt with
                  | none =>
                    dsimp only at hEv; split at hEv; · cases hEv
                    cases hE : sops.otrEncryptEval F K otr ptext none (coinsTapePad tape) <;> rw [hE] at hEv <;> [cases hEv; exact hFinC1 prev sd _ ik _ hEv]
                  | some uTup =>
                    rcases uTup with ⟨opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId⟩
                    dsimp only at hEv; split at hEv; · cases hEv
                    split at hEv; · cases hEv
                    cases hE : sops.otrEncryptEval F K otr ptext _ (coinsTapePad tape) <;> rw [hE] at hEv
                    · cases hEv
                    · rename_i p; dsimp only at hEv
                      cases hPk : pops.pksmBuild p.2.sessionVersion sd.localRegistrationId opkId spkId _ bk p.2.localIdentityKey p.1 <;> rw [hPk] at hEv <;> [cases hEv; exact hFinC1 prev sd _ ik p.2 hEv]
            · cases hEv
      subst hc1
      refine Entails.trans ?_ (sepExists_intro _ pa2); refine Entails.trans ?_ (sepExists_intro _ sa2)
      refine Entails.trans ?_ (sepExists_intro _ np'); refine Entails.trans ?_ (sepExists_intro _ tp')
      exact pure_sepConj_intro_left ⟨hpa2, hsa2⟩ (by dsimp only [EncBaseRes, EncEvalPost]; sep_perm)
  have hNoRo := abiCallOk_elim_pers_pre (ratchetEncRoCtx_of_ctx hctx hproto hs)
    (spec := ratchetEncryptSpec m hops abortEnv sretPtr ptPtr remotePtr
      localPtr sessPtr idPtr nextPtr dqPt dqR dqL dqFs dqTape dqSp tree ptext rName rDev lName lDev
      chIdOwn chIdPeers chSess tape physAvail slotsAvail)
    (AbiCallOk.conseq
      (by dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpecWithSp, ratchetEncryptSpec, encMaxCalleeStack, ratchetStack] at hstack ⊢; omega)
      (fun rb => by
        dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpecWithSp, ratchetEncryptSpec, v4Spec,
          ProofLib.Arm64.V4.readCallConvArgs, cliRatchetEncrypt_cc, ProofLib.Arm64.V4.Arm64Loc.readMachineRegs]
        rw [heval]
        rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm (RatchetEncRoCtx pl), AtomSep.sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, _, _, hsret248,
            hremNe, hremAl, hlocNe, _, _, _, _, _, hid80, _, hptLt, hpanFs, hdomIn, hpaIn, hsaIn⟩ => ?_
        refine pure_sepConj_intro_left ?_ (by sep_perm)
        exact ⟨by simp only [List.map, ProofLib.Arm64.V4.Arm64Loc.readMachineRegs,
            AtomSep.MachineRegs.readGpr, hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7]; rfl, hsret248, hremNe, hremAl,
          hlocNe, hid80, hptLt, hpanFs, hdom tree ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape hdomIn,
          hpaIn, hsaIn⟩)
      (fun rb _ => by
        dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpecWithSp, ratchetEncryptSpec, v4Spec]
        rw [heval]; exact Entails.rfl)
      hCore)
  exact hNoRo

/-- End-to-end AAPCS64 contract for `libsignal_cli_ratchet::encrypt` at `ratchetEncFullDom`. -/
theorem ratchet_encrypt_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps)
    (abortEnv : SepProp) {abortPre : SepProp}
    (sretPtr ptPtr remotePtr localPtr sessPtr idPtr nextPtr : BitVec 64)
    (dqPt dqR dqL dqFs dqTape dqSp : Dfrac) (tree : FsTree)
    (ptext rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (habort : ∀ curTree : FsTree, abortEnv ∗ fsTreeOwn .full curTree ⊢ abortPre := by
      intro curTree; exact sepExists_intro (fun t => abortEnv ∗ fsTreeOwn .full t) curTree)
    (hdom : hops.encDom = ratchetEncFullDom F K pops sops := by rfl)
    (heval : hops.encEval = ratchetEncEval F K pops sops := by rfl)
    (hphys : ratchetPhys pops sops ptext.length ≤ hops.hrmPhys ptext.length := by omega)
    (hslots : ratchetSlots pops sops ptext.length ≤ hops.hrmSlots ptext.length := by omega)
    (hstack : ratchetStack m.mallocStackNeed m.freeStackNeed pops sops ≤ hops.hrmStack := by omega) :
    AbiCallOk onExit (pl.symAddr ratchetEncryptSym) ctx
      (ratchetEncryptSpec m hops abortEnv sretPtr ptPtr remotePtr localPtr sessPtr idPtr nextPtr
        dqPt dqR dqL dqFs dqTape dqSp tree ptext rName rDev lName lDev
        chIdOwn chIdPeers chSess tape physAvail slotsAvail) :=
  ratchet_encrypt_of_dom_ok m F K pops sops hops abortEnv sretPtr ptPtr remotePtr localPtr sessPtr idPtr nextPtr
    dqPt dqR dqL dqFs dqTape dqSp tree ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape physAvail slotsAvail
    hpl hctx hm hproto hs habort (fun _ _ _ _ _ _ _ _ _ _ h => hdom ▸ h) heval hphys hslots hstack

end LibsignalBinary.Proofs.Cli.RatchetEncrypt
