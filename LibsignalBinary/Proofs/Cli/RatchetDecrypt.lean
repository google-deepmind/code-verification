/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.SmallClonePool1
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt4
import LibsignalBinary.Proofs.Cli.RatchetDecrypt2
import LibsignalBinary.Proofs.Cli.RatchetDecrypt3a
import LibsignalBinary.Proofs.Cli.RatchetDecrypt4a
import GeneratedLean.CliAtoms
import GeneratedLean.VDec.CliV5RatchetDecryptDecomp
import LibsignalBinary.Proofs.Common.IpmBalance
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `libsignal_cli_ratchet::decrypt_signal` End-to-End Proof (`Cli.RatchetDecrypt`)

ProofLib V5 proof of `ratchet_decrypt_signal_of_try_ok` establishing
`HrmSpecs.ratchetDecryptSignalSpec` over `decryptSignalAtom` (`ratchetDecryptSignalSym`)
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

namespace LibsignalBinary.Proofs.Cli.RatchetDecrypt
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (AbiCallOk CodeAtomLoaded Dfrac Entails MachineRegs Reaches SepPersistent SepProp
  StackBelow bupd_frame_r bupd_intro bupd_mono emp emp_sepConj fsTreeOwn pers_dup ptsTo ptsToU128
  ptsToU32 ptsToU64 ptsToU8 ptsToUninit ptsTo_append pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_assoc sepConj_comm sepConj_elim_right sepConj_emp sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_intro sepImp_intro stackFrame_ptsTo_to_uninit_len)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (AtomVeneersLoaded CallSig atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (AllocaId BlockId CallConv V4CallSpec Val wpFnTerm)
open ProofLib.Core.V5 (midAllocaRes)
open ProofLib.Arm64.V4 (Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp Arm64EnvCtx Arm64Loc
  FrameChunksAbLayoutAt arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp arm64V4Arch
  callConvToCallSig? frameChunksCallerSp_eq_ab0)
open ProofLib.Arm64.V5 (aapcs64GprVals abiCallOk_of_wpFnTerm_noTpidrAtSp
  arm64ExtSoundAtSp_of_extSound machEnvCtxAtSp machEnvCtxAtSp_fnSpecAt)
open CryptoGames.LibsignalSession (ShaCompress SignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments listNatSum ptsToUninit_eq_segments)
open LibsignalBinary.Proofs.Protocol.DefsLayout (OptSessionStructureOwn RustVecU8SliceOwn
  RustVecVecU8Own SessionRecordRawOwn SignalMessageOwn SignalProtocolErrorAnyOwn
  resultOkNeg2Word vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps DirChanges HrmEval
  ratchetDecryptSignalSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliRatchetDecryptLoadedCtx CliHrmPlacement
  ratchetDecryptSignalSym)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn CliAddressRef DirOwn
  PollReadyVecResultOwn addressTextBytes CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (BoxedFuture24AddrOwn DirValidRead
  DynFutureVtableLoaded LoadSessionPollResultOwn dirGetOpt evalLoadSession identitiesDirBytes
  identityStoreVtAtom loadSessionFutVtAtom sessionStoreVtAtom sessionsDirBytes)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (boxed24AddrTraitSpec loadSessionPollSpec
  loadSessionSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (POOL_PHYS_POT_MAX POOL_PHYS_RESERVE
  POOL_SLOTS_RESERVE POOL_SLOTS_WARMUP SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS)
open LibsignalBinary.Proofs.Cli.RatchetDefs (decryptSignalAtom mallocPhysCost_le_linear
  mallocSlotsCost_le_const ratchetDecSignalDom ratchetDecSignalEval ratchetPhys ratchetSlots
  ratchetStack tryDecryptWithStateAtom)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (max_malloc_req_lt_pow63 pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (IsVecCapWord relocHead_sessionStructure
  relocHead_speAny split_ptsTo_word64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt4 (cliAddressOwn_as_ref)
open LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 (tryDecryptPhysCost tryDecryptSlotsCost
  tryDecryptWithStateSpec)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt1 (RatchetSmallPool sepImp_mp_swap split_ptsTo_word32)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt2 (DecArgSlots DecWakerCtx RdEnv RdHab ab0_align8
  ab0_bound ab0_ne_zero ab_add rdEnvCtx rdMcs rdRegsOfGprs rdRegsOfSret rdSymAddr
  rdSymAddr_callee rdWpBlock rdWpOps rd_bupd_elim rd_dataRefs_resolve_ok rd_envs_rhs
  rd_ext_sound rd_indCalls_ok rd_syms_resolve_ok rd_wpBlock_elimBupd_of_pures_load
  rd_wp_ind_1 rd_wp_ind_2 rd_wp_ind_sret)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3a (Words36At bupd_forget_decArgSlots
  bupd_forget_decWakerCtx bupd_pair bupd_u64_to_uninit bupd_u8_to_uninit bvInsertBits_8_24_lsr8
  ctx_extract dec_exit_b373_v5 ptsTo_40_eq_u32_words36 ptsTo_eq_words36 rd_ipm_ite_false
  rd_ipm_ite_true vt_slot_load_session)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt4a (DecSignalPost decSignalPost_err
  dec_load_copy_and_drop_b6_v5 dec_loaded_some_b10_v5 dec_session_not_found_b21_v5
  ratchetDecAfterTryEval ratchetDecLoadedEval split_u64_zero_u32_pair)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom)
open GeneratedLean.VDec.CliV5RatchetDecryptDecomp (cliRatchetDecrypt_atom_ok cliRatchetDecrypt_cc
  cliRatchetDecrypt_ccTable cliRatchetDecrypt_hints cliRatchetDecrypt_l1
  cliRatchetDecrypt_no_tpidr)

local macro "rd_br_true" t:tacticSeq : tactic => `(tactic| (apply rd_ipm_ite_true; · $t))
local macro "rd_br_false" t:tacticSeq : tactic => `(tactic| (apply rd_ipm_ite_false; · $t))
local macro "v5_ipm_do_pers" t:tactic : tactic =>
  `(tactic| v5_ipm_do ((try refine Entails.trans (sepConj_mono_left _ (AtomSep.pers_elim _)) ?_); $t))

/-! ## 1. V5 Lowering Bridge & Entry Helpers -/

private theorem rdSymAddr_0 (pl : LinkPlacement) :
    rdSymAddr pl 0 = pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom.id := by
  dsimp only [rdSymAddr, cliRatchetDecrypt_hints, List.find?]
  simp only [Nat.reduceBEq, beq_self_eq_true]
  exact LinkPlacement.resolveTarget_atom_zero _ _

private theorem rd_hints_syms_ok (d : ProofLib.Arm64.V4.Arm64AtomSymDesc)
    (hd : d ∈ cliRatchetDecrypt_hints.syms) (pl : LinkPlacement) :
    rdSymAddr pl d.sym = pl.resolveTarget d.target d.addend := by
  have hall := List.all_eq_true.mp rd_syms_resolve_ok d hd
  simp only [Bool.and_eq_true] at hall
  rcases hall with ⟨hnoC, hfindS⟩
  unfold rdSymAddr
  cases hfc : cliRatchetDecrypt_hints.callees.find? (fun c => c.sym == d.sym) with
  | some _ => rw [hfc] at hnoC; cases hnoC
  | none =>
    cases hfs : cliRatchetDecrypt_hints.syms.find? (fun d' => d'.sym == d.sym) with
    | none => rw [hfs] at hfindS; cases hfindS
    | some d' =>
      rw [hfs] at hfindS
      have heq : d' = d := LawfulBEq.eq_of_beq hfindS
      subst heq; rfl

private theorem rd_hints_dataRefs_ok (d : ProofLib.Arm64.V4.Arm64DataRefDesc)
    (hd : d ∈ cliRatchetDecrypt_hints.dataRefs) (pl : LinkPlacement) :
    rdSymAddr pl d.sym + BitVec.ofInt 64 d.symAddend = pl.resolveTarget d.target d.addend := by
  have hall := List.all_eq_true.mp rd_dataRefs_resolve_ok d hd
  simp only [Bool.and_eq_true] at hall
  rcases hall with ⟨⟨⟨hnoC, hnoS⟩, hfindD⟩, hadd0⟩
  have haddEq : d.symAddend = 0 := LawfulBEq.eq_of_beq hadd0
  rw [haddEq, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  unfold rdSymAddr
  cases hfc : cliRatchetDecrypt_hints.callees.find? (fun c => c.sym == d.sym) with
  | some _ => rw [hfc] at hnoC; cases hnoC
  | none =>
    cases hfs : cliRatchetDecrypt_hints.syms.find? (fun s => s.sym == d.sym) with
    | some _ => rw [hfs] at hnoS; cases hnoS
    | none =>
      cases hfd : cliRatchetDecrypt_hints.dataRefs.find? (fun d' => d'.sym == d.sym) with
      | none => rw [hfd] at hfindD; cases hfindD
      | some d' =>
        rw [hfd] at hfindD
        have heq : d' = d := LawfulBEq.eq_of_beq hfindD
        subst heq; rfl

private theorem callConvToCallSig?_of_zero_isSome {cc : CallConv Arm64Loc} (sn : Nat)
    (h : (callConvToCallSig? cc 0 .sysv).isSome = true) :
    ∃ sig, callConvToCallSig? cc sn .sysv = some sig := by
  dsimp only [callConvToCallSig?, ProofLib.Arm64.V4.callConvToCallSigAux] at h ⊢
  cases h1 : cc.argLocs.mapM ProofLib.Arm64.V4.arm64LocToRegLoc? with
  | none => rw [h1] at h; cases h
  | some a =>
    cases h2 : cc.retLocs.mapM ProofLib.Arm64.V4.arm64LocToRegLoc? with
    | none => rw [h1, h2] at h; cases h
    | some r => exact ⟨_, rfl⟩

set_option maxRecDepth 36368 in
private theorem rd_no_tls :
    ProofLib.Arm64.V4.fnUsesTlsBase cliRatchetDecrypt_l1 = false := by
  decide +kernel

set_option maxRecDepth 36368 in
private theorem rd_no_tailCall :
    ∀ (ab : AllocaId → BitVec 64) (desc : ProofLib.Arm64.V4.Arm64AtomCalleeDesc)
      (_calleeCc : CallConv Arm64Loc) (_sig : CallSig) (_spec : V4CallSpec SepProp),
      ProofLib.Arm64.V4.FrameChunksAbLayout cliRatchetDecrypt_hints.frameSize cliRatchetDecrypt_hints.chunks ab →
      (∃ b ∈ cliRatchetDecrypt_l1.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
      False := fun _ _ _ _ _ _ h =>
  ProofLib.Arm64.V4.no_tailCall_of_blocks_all (by decide +kernel) h

set_option maxRecDepth 36368 in
private theorem rd_lowerSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit (pl.atomAddr decryptSignalAtom.id) ctx
      (fun ab => machEnvCtxAtSp onExit ctx (rdEnvCtx pl ctx m pops sops)
        (fun _ => rdMcs m pops sops) (ab 0) .sysv)
      cliRatchetDecrypt_cc (3856 + rdMcs m pops sops) .sysv
      (fun sp0 ab => FrameChunksAbLayoutAt sp0 cliRatchetDecrypt_hints.frameSize cliRatchetDecrypt_hints.chunks ab)
      cliRatchetDecrypt_l1 := by
  have hCode : ctx ⊢ CodeAtomLoaded decryptSignalAtom pl :=
    Entails.trans hctx (by dsimp only [CliRatchetDecryptLoadedCtx]; sep_cancel)
  have hVen : ctx ⊢ AtomVeneersLoaded decryptSignalAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (atomVeneersLoaded_of_noVeneers (hpl.no_veneers decryptSignalAtom.id))
  have hSpEq : ∀ ab, ProofLib.Arm64.V4.frameChunksCallerSp cliRatchetDecrypt_hints.frameSize
      cliRatchetDecrypt_hints.chunks ab = ab 0 := fun _ =>
    frameChunksCallerSp_eq_ab0 (by decide +kernel)
  have hcc0 : cliRatchetDecrypt_ccTable.lookup cliRatchetDecrypt_l1.cc = some cliRatchetDecrypt_cc := by
    decide +kernel
  refine arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp
    onExit decryptSignalAtom pl ctx cliRatchetDecrypt_ccTable cliRatchetDecrypt_cc
    cliRatchetDecrypt_hints cliRatchetDecrypt_l1
    (fun ab => machEnvCtxAtSp onExit ctx (rdEnvCtx pl ctx m pops sops)
      (fun _ => rdMcs m pops sops) (ab 0) .sysv)
    (rdMcs m pops sops) (fun _ => rdMcs m pops sops)
    hcc0 (fun _ h => h) hCode hVen
    cliRatchetDecrypt_atom_ok (fun _ _ => Nat.le_refl _)
    (fun ab desc calleeCc sig spec _ _ hMem hLk hSig hCall => by
      obtain ⟨hAddr, hFlav, hWeak⟩ := rdSymAddr_callee pl hMem
      rw [hSpEq ab, ← hAddr]
      rw [hFlav] at hSig
      exact ⟨hWeak, machEnvCtxAtSp_fnSpecAt
        (ext := rdEnvCtx pl ctx m pops sops)
        (stackOf := fun _ => rdMcs m pops sops) hLk hSig hCall⟩)
    (hNoTls := rd_no_tls)
    (hTailCalls := fun ab desc calleeCc sig spec hLay hTail _ _ _ _ =>
      False.elim (rd_no_tailCall ab desc calleeCc sig spec hLay hTail))
    (hDataRefs := fun _ desc _ hMem => rd_hints_dataRefs_ok desc hMem pl)
    (indCalleeStack := fun _ => rdMcs m pops sops)
    (hIndStackLe := fun d hd => by
      have hall := List.all_eq_true.mp rd_indCalls_ok d hd
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hall
      rw [hall.1.1]; exact Nat.le_refl _)
    (hIndCalls := fun _ desc calleeCc targetPc spec _ hMem hLk hCall => by
      have hall := List.all_eq_true.mp rd_indCalls_ok desc hMem
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hall
      have hflav : desc.flavor = .sysv := by
        cases hfl : desc.flavor
        · rfl
        · rw [hfl] at hall; exact absurd hall.1.2 (by decide)
        · rw [hfl] at hall; exact absurd hall.1.2 (by decide)
      rw [hflav]
      have hIsSome := hall.2; rw [hLk] at hIsSome
      obtain ⟨sig, hSig⟩ := callConvToCallSig?_of_zero_isSome (rdMcs m pops sops) hIsSome
      exact ⟨sig, hSig, hCall calleeCc sig hLk hSig⟩)
    (hSyms := fun _ desc _ hMem => rd_hints_syms_ok desc hMem pl)

private theorem bupd_forget_words36 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 36) :
    Words36At p bs ⊢ |==> ptsToUninit p 36 := by
  rw [← ptsTo_eq_words36 p hl]; exact stackFrame_ptsTo_to_uninit_len hl

private theorem bupd_forget_entry_scratch (spF : BitVec 64) :
    (ptsToU64 spF .full 0#64 ∗ ptsToUninit (spF + 8#64) 184 ∗
      ptsToUninit (spF + 320#64) 424 ∗ ptsToU8 (spF + 744#64) .full 0#8 ∗
      ptsToUninit (spF + 745#64) 7) ⊢
      |==> (ptsToUninit spF 192 ∗ ptsToUninit (spF + 320#64) 432) := by
  have hm0 := ptsToUninit_eq_segments (base := spF) [8, 184] (by decide)
  have hm320 := ptsToUninit_eq_segments (base := spF + 320#64) [424, 1, 7] (by decide)
  dsimp only [UninitSegments, listNatSum] at hm0 hm320
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm0 hm320
  rw [hm0, hm320]
  refine Entails.trans (by sep_perm : _ ⊢
    ((ptsToU64 spF .full 0#64 ∗ ptsToUninit (spF + 8#64) 184) ∗
      (ptsToUninit (spF + 320#64) 424 ∗ ptsToU8 (spF + 744#64) .full 0#8 ∗
        ptsToUninit (spF + 745#64) 7))) ?_
  exact bupd_pair (bupd_pair (bupd_u64_to_uninit _ _) (bupd_intro _))
    (bupd_pair (bupd_intro _) (bupd_pair (bupd_u8_to_uninit _ _) (bupd_intro _)))

section
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}

local instance rd_elimBupd_blk6 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 6 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 1552, []), (.allocaAddr 0 1604, [])] .w32 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk21 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 21 args) :=
  ⟨ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (fuel := 16) (by decide +kernel)⟩

local instance rd_elimBupd_blk373 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 373 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 1440, [])] .w128 0 _ (by rfl) (by rfl)

/-! ## 2. Main Theorem (`ratchet_decrypt_signal_of_try_ok`) -/

set_option maxHeartbeats 1200000 in
/-- End-to-end AAPCS64 contract for `libsignal_cli_ratchet::decrypt_signal`, parameterized by
`try_decrypt_with_state<Coins>` (`tryDecryptWithStateSpec`) and `RatchetSmallPool`. -/
public theorem ratchet_decrypt_signal_of_try_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : RatchetSmallPool onExit pl ctx m)
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps)
    (abortEnv : SepProp) {abortPre : SepProp}
    (sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr : BitVec 64)
    (dqSm dqR dqL dqFs dqTape : Dfrac) (tree : FsTree)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (habort : ∀ curTree : FsTree, abortEnv ∗ fsTreeOwn .full curTree ⊢ abortPre := by
      intro curTree; exact sepExists_intro (fun c => abortEnv ∗ fsTreeOwn .full c) curTree)
    (htry : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretP stateP senderP receiverP smP nextP
          dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA))
    (hdom : hops.decSignalDom = ratchetDecSignalDom F K pops sops := by rfl)
    (heval : hops.decSignalEval = ratchetDecSignalEval F K pops sops := by rfl)
    (hphys : ratchetPhys pops sops sm.serialized.length ≤ hops.hrmPhys sm.serialized.length := by omega)
    (hslots : ratchetSlots pops sops sm.serialized.length ≤ hops.hrmSlots sm.serialized.length := by omega)
    (hstack : ratchetStack m.mallocStackNeed m.freeStackNeed pops sops ≤ hops.hrmStack := by omega) :
    AbiCallOk onExit (pl.symAddr ratchetDecryptSignalSym) ctx
      (ratchetDecryptSignalSpec m hops abortEnv
        sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr
        dqSm dqR dqL dqFs dqTape tree sm smAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSess tape physAvail slotsAvail) := by
  rw [hpl.sym_decrypt_signal]
  have E : RdEnv (ctx := ctx) m F K pops sops abortEnv abortPre :=
    ⟨hpl, hctx, hm, hproto, hs, habort, htry⟩
  let res := ratchetDecSignalEval F K pops sops tree.entries sm rName rDev lName lDev chIdOwn chIdPeers chSess tape
  let paOrig := physAvail - hops.hrmPhys sm.serialized.length
  let saOrig := slotsAvail - hops.hrmSlots sm.serialized.length
  let expectedArgs : List Val :=
    [sretPtr, smPtr, remotePtr, localPtr, sessPtr, pl.atomAddr sessionStoreVtAtom.id,
      idPtr, pl.atomAddr identityStoreVtAtom.id].map (Val.int .w64)
  let v4Spec (sp0 : BitVec 64) : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args =>
        ⌜args = expectedArgs ∧ 3856 ≤ sp0.toNat ∧
          sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
          smPtr ≠ 0#64 ∧ smPtr.toNat % 8 = 0 ∧ remotePtr ≠ 0#64 ∧ remotePtr.toNat % 8 = 0 ∧
          localPtr ≠ 0#64 ∧ localPtr.toNat % 8 = 0 ∧ sessPtr ≠ 0#64 ∧ sessPtr.toNat % 8 = 0 ∧
          idPtr ≠ 0#64 ∧ idPtr.toNat % 8 = 0 ∧ idPtr.toNat + 80 ≤ 2 ^ 64 ∧
          smAddrs = sm.addresses ∧
          (res.isPanic = true → dqFs = .full) ∧
          ratchetDecSignalDom F K pops sops tree sm rName rDev lName lDev chIdOwn chIdPeers chSess tape ∧
          hops.hrmPhys sm.serialized.length ≤ physAvail ∧
          hops.hrmSlots sm.serialized.length ≤ slotsAvail⌝ ∗
        ctx ∗ ptsToUninit sretPtr 48 ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
        fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail ∗ (if res.isPanic then abortEnv else emp)
      post := fun _ _ =>
        DecSignalPost m sretPtr smPtr remotePtr localPtr sessPtr idPtr
          dqSm dqR dqL dqFs dqTape tree sm smAddrs rName rDev lName lDev paOrig saOrig res }
  have hExt : ∀ sp0 ab, FrameChunksAbLayoutAt sp0 cliRatchetDecrypt_hints.frameSize cliRatchetDecrypt_hints.chunks ab →
      ProofLib.Arm64.V5.Arm64ExtSoundAtSp onExit ctx (rdEnvCtx pl ctx m pops sops)
        (fun _ => rdMcs m pops sops) (ab 0) .sysv :=
    fun _ _ _ => arm64ExtSoundAtSp_of_extSound (rd_ext_sound m pops sops)
  have hLower := rd_lowerSound m pops sops hpl hctx
  have hAbiV5 := abiCallOk_of_wpFnTerm_noTpidrAtSp (spec := v4Spec) hExt hLower ?_
  · intro rb cap hsp hcap
    dsimp only [ratchetDecryptSignalSpec] at hcap ⊢
    rw [hdom, heval]
    have hcap_v5 : 3856 + rdMcs m pops sops ≤ cap := by
      dsimp only [rdMcs]; dsimp only [ratchetStack] at hstack; omega
    apply Reaches.assert_pure (φ := cap ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
    intro hcap_le_sp
    have hAbiCall := hAbiV5 rb cap hsp hcap_v5
    refine Reaches.conseq ?_ ?_ hAbiCall
    · dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpecWithSp, v4Spec, expectedArgs, res]
      refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
        ⌜rb.x8 = sretPtr ∧ rb.x0 = smPtr ∧ rb.x1 = remotePtr ∧ rb.x2 = localPtr ∧
          rb.x3 = sessPtr ∧ rb.x4 = pl.atomAddr sessionStoreVtAtom.id ∧
          rb.x5 = idPtr ∧ rb.x6 = pl.atomAddr identityStoreVtAtom.id ∧
          sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
          smPtr ≠ 0#64 ∧ smPtr.toNat % 8 = 0 ∧ remotePtr ≠ 0#64 ∧ remotePtr.toNat % 8 = 0 ∧
          localPtr ≠ 0#64 ∧ localPtr.toNat % 8 = 0 ∧ sessPtr ≠ 0#64 ∧ sessPtr.toNat % 8 = 0 ∧
          idPtr ≠ 0#64 ∧ idPtr.toNat % 8 = 0 ∧ idPtr.toNat + 80 ≤ 2 ^ 64 ∧
          smAddrs = sm.addresses ∧ (res.isPanic = true → dqFs = .full) ∧
          ratchetDecSignalDom F K pops sops tree sm rName rDev lName lDev chIdOwn chIdPeers chSess tape ∧
          hops.hrmPhys sm.serialized.length ≤ physAvail ∧
          hops.hrmSlots sm.serialized.length ≤ slotsAvail⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hrest⟩ => ?_
      have hargs : ProofLib.Arm64.V4.readCallConvArgs cliRatchetDecrypt_cc rb = expectedArgs := by
        simp [ProofLib.Arm64.V4.readCallConvArgs, ProofLib.Arm64.V4.Arm64Loc.readMachineRegs,
          MachineRegs.readGpr, cliRatchetDecrypt_cc, expectedArgs,
          hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6]
      have hpure : ProofLib.Arm64.V4.readCallConvArgs cliRatchetDecrypt_cc rb = expectedArgs ∧
          3856 ≤ rb.sp.toNat ∧
          sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
          smPtr ≠ 0#64 ∧ smPtr.toNat % 8 = 0 ∧ remotePtr ≠ 0#64 ∧ remotePtr.toNat % 8 = 0 ∧
          localPtr ≠ 0#64 ∧ localPtr.toNat % 8 = 0 ∧ sessPtr ≠ 0#64 ∧ sessPtr.toNat % 8 = 0 ∧
          idPtr ≠ 0#64 ∧ idPtr.toNat % 8 = 0 ∧ idPtr.toNat + 80 ≤ 2 ^ 64 ∧
          smAddrs = sm.addresses ∧ (res.isPanic = true → dqFs = .full) ∧
          ratchetDecSignalDom F K pops sops tree sm rName rDev lName lDev chIdOwn chIdPeers chSess tape ∧
          hops.hrmPhys sm.serialized.length ≤ physAvail ∧
          hops.hrmSlots sm.serialized.length ≤ slotsAvail :=
        ⟨hargs, by omega, hrest⟩
      dsimp only [expectedArgs, res] at hpure
      exact Entails.trans
        (Entails.trans (Entails.of_eq (AtomSep.pers_dup_left ctx _))
          (pure_sepConj_intro_left hpure Entails.rfl))
        (by sep_perm)
    · intro r'
      dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpecWithSp, v4Spec, DecSignalPost, paOrig, saOrig, res]
      exact Entails.rfl
  · intro sp0 args ab hLay
    dsimp only [v4Spec, wpFnTerm]
    have hAlloca : midAllocaRes arm64V4Arch.logic cliRatchetDecrypt_l1.allocas ab ⊢
        ⌜(ab 0).toNat + 3744 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 3744 := by
      change (⌜(ab 0).toNat + 3744 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 3744 ∗ emp) ⊢ _
      simp only [sepConj_emp]; exact Entails.rfl
    refine Entails.trans (sepConj_mono_right _ hAlloca) ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hArgs, hSpGe,
      hsret_ne, hsret_al, hsret_48, hsm_ne, hsm_al, hrem_ne, hrem_al,
      hloc_ne, hloc_al, hsess_ne, hsess_al, hid_ne, hid_al, hid_80,
      hsm_addrs, hpanic_fs, hdom_ok, hpa_in, hsa_in⟩ => ?_
    subst hArgs
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 3744 ≤ 2 ^ 64⌝ ∗ _)
      (pure_sepConj_elim_left fun hab3744 => ?_)
    have hSp0 : ab 0 + 3856#64 = sp0 := hLay.ab0_add_frameSize_eq_sp0 (by decide +kernel)
    have hSpAl : sp0.toNat % 16 = 0 := hLay.1
    have hab : RdHab sp0 ab := by
      refine ⟨hSpAl, hSp0, ?_, ?_, hSpGe⟩
      · have h1 := congrArg BitVec.toNat hSp0
        rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
      · have h1 := congrArg BitVec.toNat hSp0
        rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
    obtain ⟨hrName_le, hlName_le, hr_sid, hl_sid, hsm_ser8, hsm_ser58, hsm_pq, hsm_ct_max, hsm_ct_ser,
      hdvr_sess, hdvr_id, hch_peers, hch_sess, hdeser_sess, hload_dom⟩ := hdom_ok
    have hpa_rat : ratchetPhys pops sops sm.serialized.length ≤ physAvail := Nat.le_trans hphys hpa_in
    have hsa_rat : ratchetSlots pops sops sm.serialized.length ≤ slotsAvail := Nat.le_trans hslots hsa_in
    simp only [ratchetPhys, ratchetSlots, show ∀ x y : Nat, x.max y = max x y from fun _ _ => rfl] at hphys hpa_rat hslots hsa_rat
    have hmaxP := Nat.le_max_right (sops.otrPhys sm.serialized.length)
      (pops.consumeMkPhys + pops.spqrRecvPhys + 7 * pops.callPhys + 5500000 + sm.serialized.length)
    have hmaxS := Nat.le_max_right (sops.otrSlots sm.serialized.length)
      (pops.consumeMkSlots + pops.spqrRecvSlots + 7 * pops.callSlots + 320)
    have hpc24 := mallocPhysCost_le_linear 24; have hsc24 := mallocSlotsCost_le_const 24
    have hpc33 := mallocPhysCost_le_linear 33; have hsc33 := mallocSlotsCost_le_const 33
    have hpc32 := mallocPhysCost_le_linear 32; have hsc32 := mallocSlotsCost_le_const 32
    have hpc23 := mallocPhysCost_le_linear 23; have hsc23 := mallocSlotsCost_le_const 23
    have hpc17 := mallocPhysCost_le_linear 17; have hsc17 := mallocSlotsCost_le_const 17
    have hpcCt := mallocPhysCost_le_linear sm.ciphertext.length
    have hscCt := mallocSlotsCost_le_const sm.ciphertext.length
    have hpcNm := mallocPhysCost_le_linear rName.length
    have hscNm := mallocSlotsCost_le_const rName.length
    let retPost : List Val → SepProp := fun _ =>
      |==> (midAllocaRes arm64V4Arch.logic cliRatchetDecrypt_l1.allocas ab ∗
        DecSignalPost m sretPtr smPtr remotePtr localPtr sessPtr idPtr
          dqSm dqR dqL dqFs dqTape tree sm smAddrs rName rDev lName lDev paOrig saOrig res)
    let tailPost : List Val → SepProp := fun _ =>
      |==> DecSignalPost m sretPtr smPtr remotePtr localPtr sessPtr idPtr
        dqSm dqR dqL dqFs dqTape tree sm smAddrs rName rDev lName lDev paOrig saOrig res
    have hret : (|==> (ptsToUninit (ab 0) 3744 ∗
        DecSignalPost m sretPtr smPtr remotePtr localPtr sessPtr idPtr
          dqSm dqR dqL dqFs dqTape tree sm smAddrs rName rDev lName lDev paOrig saOrig res)) ⊢
        retPost [] := by
      dsimp only [retPost]; refine bupd_mono ?_
      change (ptsToUninit (ab 0) 3744 ∗ _) ⊢ (⌜(ab 0).toNat + 3744 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 3744 ∗ emp) ∗ _
      rw [pure_eq_emp hab3744, emp_sepConj, sepConj_emp]; sep_perm
    have hspAll := ptsToUninit_eq_segments (base := ab 0)
      [8, 184, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
       424, 1, 7, 8, 8, 8, 8, 8, 8, 752, 368, 1824] (by decide)
    dsimp only [UninitSegments, listNatSum] at hspAll
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hspAll
    refine Entails.trans (by rw [hspAll]; sep_perm : _ ⊢
      ctx ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 184 ∗
      ptsToUninit (ab 0 + 192#64) 8 ∗ ptsToUninit (ab 0 + 200#64) 8 ∗
      ptsToUninit (ab 0 + 208#64) 8 ∗ ptsToUninit (ab 0 + 216#64) 8 ∗
      ptsToUninit (ab 0 + 224#64) 8 ∗ ptsToUninit (ab 0 + 232#64) 8 ∗
      ptsToUninit (ab 0 + 240#64) 8 ∗ ptsToUninit (ab 0 + 248#64) 8 ∗
      ptsToUninit (ab 0 + 256#64) 8 ∗ ptsToUninit (ab 0 + 264#64) 8 ∗
      ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 280#64) 8 ∗
      ptsToUninit (ab 0 + 288#64) 8 ∗ ptsToUninit (ab 0 + 296#64) 8 ∗
      ptsToUninit (ab 0 + 304#64) 8 ∗ ptsToUninit (ab 0 + 312#64) 8 ∗
      ptsToUninit (ab 0 + 320#64) 424 ∗ ptsToUninit (ab 0 + 744#64) 1 ∗ ptsToUninit (ab 0 + 745#64) 7 ∗
      ptsToUninit (ab 0 + 752#64) 8 ∗ ptsToUninit (ab 0 + 760#64) 8 ∗
      ptsToUninit (ab 0 + 768#64) 8 ∗ ptsToUninit (ab 0 + 776#64) 8 ∗
      ptsToUninit (ab 0 + 784#64) 8 ∗ ptsToUninit (ab 0 + 792#64) 8 ∗
      ptsToUninit (ab 0 + 800#64) 752 ∗ ptsToUninit (ab 0 + 1552#64) 368 ∗ ptsToUninit (ab 0 + 1920#64) 1824 ∗
      ptsToUninit sretPtr 48 ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
      CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
      fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail ∗ (if res.isPanic then abortEnv else emp)) ?_
    change _ ⊢ rdWpBlock pl ctx m pops sops ab retPost tailPost 0 expectedArgs
    dsimp only [expectedArgs, List.map]
    ipm enter as [hctxP, hu0, hu8,
      ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15,
      hu320, hu744, hu745, hu752, hu760, hu768, hu776, hu784, hu792, hu800, hu1552, hu1920,
      hsr, hsm, hrem, hloc, hdirOwn, hdirPeers, hdirSess, hcoins, hhw, hoa, hfs, hhp, habEnv]
    ipm have [hctxP, [pure _hvtAl, hvtLoad]] consuming [hctxP] by ctx_extract (vt_slot_load_session hctx)
    ipm have [hctxP, [pure _hvfAl, hlfDrp, hlfSz, hlfAl, hlfPol]] consuming [hctxP] by
      ctx_extract (Entails.trans hs.vt_load_session (Entails.of_eq (show DynFutureVtableLoaded pl _ _ _ = _ from rfl)))
    -- Step `b0` preamble stores + load `vt[24]` (`load_session`)
    v5_ipm_do_pers (prog_enter; repeat (first | prog_pure | prog_load | prog_store))
    -- Call `load_session` (`callInd cc 1`, `boxed24AddrTraitSpec`)
    have hloadSpec : AbiCallOk onExit (pl.symAddr ExtDepsStoresLayout.loadSessionSym) ctx
        (boxed24AddrTraitSpec m loadSessionFutVtAtom sessPtr remotePtr physAvail slotsAvail) :=
      hs.load_session_ok sessPtr remotePtr physAvail slotsAvail
    rd_ind 1, 2, 2, hloadSpec, boxed24AddrTraitSpec, [hhp] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, by omega, by omega⟩
      ipm frame
    ipm intro futPtr
    ipm intro futVt
    ipm intro [pure hfv, hfutOwn, hhp1]
    subst hfv
    -- Step `b0` between `load_session` and `poll_load_session`
    v5_ipm_do_pers (repeat (first | prog_pure | prog_load | prog_store))
    ipm have [hremRef, hremBack] consuming [hrem] by cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev
    have h1552_al : (ab 0 + 1552#64).toNat % 8 = 0 := ab0_align8 hab 1552 (by decide)
    have h1552_368 : (ab 0 + 1552#64).toNat + 368 ≤ 2 ^ 64 := ab0_bound hab 1552 368 (by decide)
    -- Call `poll_load_session` (`callInd cc 2`, `loadSessionPollSpec`)
    rd_ind_sret 2, 2,
        (hs.poll_load_session_ok (ab 0 + 1552#64) futPtr sessPtr remotePtr .full dqR dqFs
          tree chSess rName rDev (physAvail - mallocPhysCost 24) (slotsAvail - mallocSlotsCost 24)),
        loadSessionPollSpec, [hu1552, hfutOwn, hdirSess, hremRef, hoa, hfs, hhp1] by
      ipm goal split left []
      · ipm goal pure
        exact ⟨rfl, rfl, h1552_al, h1552_368, hrName_le, hdvr_sess, hdeser_sess, by omega, by omega⟩
      ipm frame
    ipm intro ⟨pure paL, pure saL, pure hpaLs, hpollRes, hfutOwn', hdirSess', hremRef', hoa', hfs', hhpL⟩
    rcases hpaLs with ⟨hpaL, hsaL⟩
    -- Shared helper for `b0` `DecArgSlots` + `DecWakerCtx` packing
    have hsym0 : (ProofLib.Core.V5.progArch arm64V4Arch .erased ProofLib.Core.V5.MidProg.empty
        (rdEnvCtx pl ctx m pops sops) {} (fun o _ => onExit o)).symAddr (rdEnvCtx pl ctx m pops sops) 0 =
        pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom.id := by
      change rdSymAddr pl 0 = _; exact rdSymAddr_0 pl
    cases hload : evalLoadSession sops.sessDec tree.entries chSess rName rDev with
    | none =>
      have hres_err : res = .err := by dsimp only [res, ratchetDecSignalEval]; rw [hload]
      ipm have hrem' consuming [hremRef', hremBack] by sepImp_mp_swap _ _
      ipm have ⟨pure tail312, pure htl312p, hw610, hspeRaw, htlPts⟩ consuming [hpollRes] by
        (Entails.of_eq (by dsimp only [LoadSessionPollResultOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd] :
          LoadSessionPollResultOwn m.Block (ab 0 + 1552#64) none =
            ∃ₛ tail312, ⌜(ab 0 + 1552#64).toNat + 368 ≤ 2 ^ 64 ∧ tail312.length = 312⌝ ∗
              ptsToU64 (ab 0 + 1552#64) .full resultOkNeg2Word ∗
              SignalProtocolErrorAnyOwn m.Block (ab 0 + 1560#64) .full ∗
              ptsTo (ab 0 + 1608#64) .full tail312))
      rcases htl312p with ⟨_, htl312⟩
      ipm have ⟨pure wSpe, pure bs40, pure hwSpeP, hwSpePts, hbs40Pts, hspeBack⟩ consuming [hspeRaw] by
        relocHead_speAny m.Block (ab 0 + 1560#64) sretPtr hsret_48
      rcases hwSpeP with ⟨hwSpe, hl40⟩
      ipm have [h1568w, hw1572] consuming [hbs40Pts] by
        (Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
          ptsTo_40_eq_u32_words36 (ab 0 + 1568#64) hl40 :
          ptsTo (ab 0 + 1560#64 + 8#64) .full bs40 =
            (ptsToU32 (ab 0 + 1568#64) .full (word32OfBytesLE bs40 0) ∗
              Words36At (ab 0 + 1572#64) (bs40.drop 4))))
      -- Finish `b0`: load `[1552]` (`resultOkNeg2Word`), branch `!(w + 3 == 0)` -> `b6`
      v5_ipm_do (repeat (first | prog_pure | prog_load))
      v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
      rd_br_true decide
      ipm exit
      refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      dsimp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128]; simp only [↓reduceDIte]
      rw [hsym0, hres_err, show HrmEval.err.isPanic = false from rfl]; simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp]
      refine Entails.trans ?_ rd_bupd_elim
      refine Entails.trans (by dsimp only [ptsToU64, ptsToU8]; sep_perm)
        (Entails.trans (sepConj_mono_left _ (bupd_forget_entry_scratch (ab 0)))
          (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
      have hargPack : (ptsTo (ab 0 + 192#64) .full (leBytes64 smPtr) ∗
          ptsTo (ab 0 + 200#64) .full (leBytes64 remotePtr) ∗ ptsTo (ab 0 + 208#64) .full (leBytes64 localPtr) ∗
          ptsTo (ab 0 + 216#64) .full (leBytes64 sessPtr) ∗
          ptsTo (ab 0 + 224#64) .full (leBytes64 (pl.atomAddr sessionStoreVtAtom.id)) ∗
          ptsTo (ab 0 + 232#64) .full (leBytes64 idPtr) ∗
          ptsTo (ab 0 + 240#64) .full (leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
          ptsTo (ab 0 + 248#64) .full (leBytes64 (ab 0 + 3727#64)) ∗
          ptsTo (ab 0 + 256#64) .full (leBytes64 smPtr) ∗
          ptsTo (ab 0 + 264#64) .full (leBytes64 remotePtr) ∗ ptsTo (ab 0 + 272#64) .full (leBytes64 localPtr) ∗
          ptsTo (ab 0 + 280#64) .full (leBytes64 sessPtr) ∗
          ptsTo (ab 0 + 288#64) .full (leBytes64 (pl.atomAddr sessionStoreVtAtom.id)) ∗
          ptsTo (ab 0 + 296#64) .full (leBytes64 idPtr) ∗
          ptsTo (ab 0 + 304#64) .full (leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
          ptsTo (ab 0 + 312#64) .full (leBytes64 (ab 0 + 3727#64))) =
          DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr := rfl
      have hwkPack : (ptsTo (ab 0 + 768#64) .full (leBytes64 (pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom.id)) ∗
          ptsTo (ab 0 + 776#64) .full (leBytes64 (pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom.id)) ∗
          ptsTo (ab 0 + 784#64) .full (leBytes64 0#64)) = DecWakerCtx (ab 0) pl := rfl
      refine Entails.trans (by rw [← hargPack, ← hwkPack]; dsimp only [ptsToU64]; sep_perm)
        (dec_load_copy_and_drop_b6_v5 E
          (futPtr := futPtr) (sessPtr := sessPtr) (remotePtr := remotePtr) (sretPtr := sretPtr)
          (fp := ab 0 + 3760#64) (w610 := resultOkNeg2Word) (w618 := wSpe) (w620 := word32OfBytesLE bs40 0)
          (pa := paL) (sa := saL) (mid36 := bs40.drop 4) (tail312 := tail312)
          (Frame := ptsToUninit (ab 0) 192 ∗ DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
            ptsToUninit (ab 0 + 320#64) 432 ∗ DecWakerCtx (ab 0) pl ∗ ptsToUninit (ab 0 + 792#64) 8 ∗
            ptsToUninit (ab 0 + 1920#64) 1824 ∗ ptsToUninit sretPtr 48 ∗
            ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
            DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
            DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
            DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
            CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree)
          hab (by simp [hl40]) htl312 ?_)
      -- Now at `b10` with `w610 = resultOkNeg2Word` -> `b11` -> `b373`
      have hsp1188 := ptsToUninit_eq_segments (base := ab 0 + 1188#64) [252, 16, 16, 4, 76] (by decide)
      dsimp only [UninitSegments, listNatSum] at hsp1188
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp1188
      rw [hsp1188]; dsimp only [Words36At]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
      ipm enter as [hctxP', hu752', hu800', h840', h1152', h1168', h1184',
        hu1188', hu1440', hu1456', hu1472', hu1476', hu1552', hhpL',
        hu0', harg', hu320', hwk', hu792', hu1920', hsr', hspeBack',
        hsm', hrem'', hloc', hdirOwn', hdirPeers', hdirSess', hcoins', hhw', hoa', hfs']
      v5_ipm_do prog_steps_block
      rd_br_false decide
      v5_ipm_do prog_steps_block
      ipm exit; refine Entails.trans (sepConj_mono_left _ (AtomSep.pers_elim _)) ?_
      dsimp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128]; simp only [↓reduceDIte]
      have h1440w : (ptsTo (ab 0 + 1440#64) .full (leBytes128 (word128OfBytesLE (bs40.drop 4) 0)) ∗
          ptsTo (ab 0 + 1456#64) .full (leBytes128 (word128OfBytesLE ((bs40.drop 4).drop 16) 0)) ∗
          ptsTo (ab 0 + 1472#64) .full (leBytes32 (word32OfBytesLE ((bs40.drop 4).drop 32) 0))) =
          Words36At (ab 0 + 1440#64) (bs40.drop 4) := by
        dsimp only [Words36At, ptsToU128, ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have h1152w : (ptsToU128 (ab 0 + 1152#64) .full (word128OfBytesLE (bs40.drop 4) 0) ∗
          ptsToU128 (ab 0 + 1168#64) .full (word128OfBytesLE ((bs40.drop 4).drop 16) 0) ∗
          ptsToU32 (ab 0 + 1184#64) .full (word32OfBytesLE ((bs40.drop 4).drop 32) 0)) =
          Words36At (ab 0 + 1152#64) (bs40.drop 4) := by
        dsimp only [Words36At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hm0 := ptsToUninit_eq_segments (base := ab 0) [192, 128, 432, 16, 24, 8, 40, 312, 36, 252] (by decide)
      have hm1476 := ptsToUninit_eq_segments (base := ab 0 + 1476#64) [76, 368, 1824] (by decide)
      dsimp only [UninitSegments, listNatSum] at hm0 hm1476
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm0 hm1476
      refine Entails.trans ?_ rd_bupd_elim
      refine Entails.trans (by rw [← h1152w]; sep_perm)
        (Entails.trans (sepConj_mono_left _ (bupd_pair (bupd_forget_decArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr)
          (bupd_pair (bupd_forget_decWakerCtx (ab 0) pl)
            (bupd_pair (stackFrame_ptsTo_to_uninit_len (addr := ab 0 + 840#64) htl312)
              (bupd_forget_words36 (ab 0 + 1152#64) (by simp [hl40]))))))
          (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
      refine Entails.trans (by rw [hm0, hm1476, ← h1440w]; sep_perm)
        (dec_exit_b373_v5 (pl := pl) (ctx := ctx) (m := m) (pops := pops) (sops := sops)
          (bs40 := bs40) hl40 hwSpe.2
          (by rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 (word32OfBytesLE bs40 0)) = word32OfBytesLE bs40 0 by bv_omega,
                  show BitVec.truncate 32 (BitVec.zeroExtend 64 (word32OfBytesLE bs40 0 >>> 8)) =
                    word32OfBytesLE bs40 0 >>> 8 by bv_omega, bvInsertBits_8_24_lsr8])
          (by simpa only [res, hres_err] using hret)
          (Frame := ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
            DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
            DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
            DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
            CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap paL saL)
          (by let rest := SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
                CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
                DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
                DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
                DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
                CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap paL saL
              refine Entails.trans (by dsimp only [rest]; sep_perm : _ ⊢
                ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) ∗
                  ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block sretPtr .full)) ∗ rest) ?_
              have hw := decSignalPost_err (m := m) (sretPtr := sretPtr) (smPtr := smPtr) (remotePtr := remotePtr)
                (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (np' := nextPtr)
                (dqSm := dqSm) (dqR := dqR) (dqL := dqL) (dqFs := dqFs) (dqTape := dqTape)
                (tree := tree) (sm := sm) (smAddrs := smAddrs) (rName := rName) (rDev := rDev)
                (lName := lName) (lDev := lDev) (c1 := chIdOwn) (c2 := chIdPeers) (c3 := chSess)
                (tp' := tape) (paOrig := paOrig) (saOrig := saOrig) (pa := paL) (sa := saL) (res := .err)
                rfl (by dsimp only [paOrig]; omega) (by dsimp only [saOrig]; omega)
              unfold PollReadyVecResultOwn at hw
              exact Entails.trans (sepConj_mono_left rest (sepImp_mp_swap _ _)) (Entails.trans (by dsimp only [rest]; sep_perm) hw)))
    | some optRec =>
      cases optRec with
      | none =>
        have hres_err : res = .err := by dsimp only [res, ratchetDecSignalEval]; rw [hload]
        ipm have ⟨pure tail360, pure htl360p, hw610, htl360Pts⟩ consuming [hpollRes] by
          (Entails.of_eq (by dsimp only [LoadSessionPollResultOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd] :
            LoadSessionPollResultOwn m.Block (ab 0 + 1552#64) (some none) =
              ∃ₛ tail360, ⌜(ab 0 + 1552#64).toNat + 368 ≤ 2 ^ 64 ∧ tail360.length = 360⌝ ∗
                ptsToU64 (ab 0 + 1552#64) .full vecNoneNicheWord ∗
                ptsTo (ab 0 + 1560#64) .full tail360))
        rcases htl360p with ⟨_, htl360⟩
        have h618_sp : ptsTo (ab 0 + 1560#64) .full tail360 =
            (ptsToU64 (ab 0 + 1560#64) .full (word64OfBytesLE tail360 0) ∗
              ptsToU32 (ab 0 + 1568#64) .full (word32OfBytesLE (tail360.drop 8) 0) ∗
              Words36At (ab 0 + 1572#64) ((tail360.drop 12).take 36) ∗
              ptsTo (ab 0 + 1608#64) .full (tail360.drop 48)) := by
          rw [split_ptsTo_word64 (ab 0 + 1560#64) (n := 352) htl360,
              split_ptsTo_word32 (ab 0 + 1560#64 + 8#64) (n := 348) (by simp [htl360])]
          simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
          conv_lhs => rw [(List.take_append_drop 36 (tail360.drop 12)).symm]
          rw [ptsTo_append (addr := ab 0 + 1572#64) (dq := .full) (by simp [htl360]),
              show ((tail360.drop 12).take 36).length = 36 by simp [htl360],
              ptsTo_eq_words36 (ab 0 + 1572#64) (by simp [htl360]), List.drop_drop]
          simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
        ipm have [h1560w, h1568w, hw1572, h1608t] consuming [htl360Pts] by Entails.of_eq h618_sp
        -- Finish `b0`: load `[1552]` (`vecNoneNicheWord`), branch `!(w + 3 == 0)` -> `b6`
        v5_ipm_do (repeat (first | prog_pure | prog_load))
        v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
        rd_br_true decide
        ipm exit
        refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
        dsimp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128]; simp only [↓reduceDIte]
        rw [hsym0, hres_err, show HrmEval.err.isPanic = false from rfl]; simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp]
        refine Entails.trans ?_ rd_bupd_elim
        refine Entails.trans (by dsimp only [ptsToU64, ptsToU8]; sep_perm)
          (Entails.trans (sepConj_mono_left _ (bupd_forget_entry_scratch (ab 0)))
            (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
        have hargPack : (ptsTo (ab 0 + 192#64) .full (leBytes64 smPtr) ∗
            ptsTo (ab 0 + 200#64) .full (leBytes64 remotePtr) ∗ ptsTo (ab 0 + 208#64) .full (leBytes64 localPtr) ∗
            ptsTo (ab 0 + 216#64) .full (leBytes64 sessPtr) ∗
            ptsTo (ab 0 + 224#64) .full (leBytes64 (pl.atomAddr sessionStoreVtAtom.id)) ∗
            ptsTo (ab 0 + 232#64) .full (leBytes64 idPtr) ∗
            ptsTo (ab 0 + 240#64) .full (leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
            ptsTo (ab 0 + 248#64) .full (leBytes64 (ab 0 + 3727#64)) ∗
            ptsTo (ab 0 + 256#64) .full (leBytes64 smPtr) ∗
            ptsTo (ab 0 + 264#64) .full (leBytes64 remotePtr) ∗ ptsTo (ab 0 + 272#64) .full (leBytes64 localPtr) ∗
            ptsTo (ab 0 + 280#64) .full (leBytes64 sessPtr) ∗
            ptsTo (ab 0 + 288#64) .full (leBytes64 (pl.atomAddr sessionStoreVtAtom.id)) ∗
            ptsTo (ab 0 + 296#64) .full (leBytes64 idPtr) ∗
            ptsTo (ab 0 + 304#64) .full (leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
            ptsTo (ab 0 + 312#64) .full (leBytes64 (ab 0 + 3727#64))) =
            DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr := rfl
        have hwkPack : (ptsTo (ab 0 + 768#64) .full (leBytes64 (pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom.id)) ∗
            ptsTo (ab 0 + 776#64) .full (leBytes64 (pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom.id)) ∗
            ptsTo (ab 0 + 784#64) .full (leBytes64 0#64)) = DecWakerCtx (ab 0) pl := rfl
        refine Entails.trans (by rw [← hargPack, ← hwkPack]; dsimp only [ptsToU64]; sep_perm)
          (dec_load_copy_and_drop_b6_v5 E
            (futPtr := futPtr) (sessPtr := sessPtr) (remotePtr := remotePtr) (sretPtr := sretPtr)
            (fp := ab 0 + 3760#64) (w610 := vecNoneNicheWord) (w618 := word64OfBytesLE tail360 0)
            (w620 := word32OfBytesLE (tail360.drop 8) 0) (pa := paL) (sa := saL)
            (mid36 := (tail360.drop 12).take 36) (tail312 := tail360.drop 48)
            (Frame := ptsToUninit (ab 0) 192 ∗ DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
              ptsToUninit (ab 0 + 320#64) 432 ∗ DecWakerCtx (ab 0) pl ∗ ptsToUninit (ab 0 + 792#64) 8 ∗
              ptsToUninit (ab 0 + 1920#64) 1824 ∗ ptsToUninit sretPtr 48 ∗
              CliAddressRef m.Block remotePtr dqR rName rDev ∗
              (CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev) ∗
              SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
              DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
              DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
              DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
              CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree)
            hab (by simp [htl360]) (by simp [htl360]) ?_)
        -- Now at `b10` (`vecNoneNicheWord ≠ -2` -> `b12`, `vecNoneNicheWord + 1 == 0` -> `b21`)
        ipm enter as [hctxP', hu752', hu800', h840', h1152', hu1188', hu1552', hhpL',
          hu0', harg', hu320', hwk', hu792', hu1920', hsr', hremRef'', hremBack',
          hsm', hloc', hdirOwn', hdirPeers', hdirSess', hcoins', hhw', hoa', hfs']
        ipm have [ha0', ha1', ha2', ha3', ha4', ha5', ha6', ha7', ha8', ha9', ha10', ha11', ha12', ha13', ha14', ha15']
          consuming [harg'] by (Entails.of_eq (show DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr = _ from rfl))
        v5_ipm_do prog_steps_block
        rd_br_true decide
        v5_ipm_do prog_steps_block
        rd_br_true decide
        ipm have harg'' consuming [ha0', ha1', ha2', ha3', ha4', ha5', ha6', ha7', ha8', ha9', ha10', ha11', ha12', ha13', ha14', ha15']
          by (Entails.of_eq (show _ = DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr from rfl))
        ipm exit; refine Entails.trans (sepConj_mono_left _ (AtomSep.pers_elim _)) ?_
        have hm320 := ptsToUninit_eq_segments (base := ab 0 + 320#64) [432, 16] (by decide)
        have hm792 := ptsToUninit_eq_segments (base := ab 0 + 792#64) [8, 40, 312, 36, 364, 368, 1824] (by decide)
        dsimp only [UninitSegments, listNatSum] at hm320 hm792
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm320 hm792
        refine Entails.trans ?_ rd_bupd_elim
        refine Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono_left _ (bupd_pair
            (stackFrame_ptsTo_to_uninit_len (addr := ab 0 + 840#64) (show (tail360.drop 48).length = 312 by simp [htl360]))
            (bupd_forget_words36 (ab 0 + 1152#64) (show ((tail360.drop 12).take 36).length = 36 by simp [htl360]))))
            (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
        refine Entails.trans (by rw [hm320, hm792]; sep_perm)
          (dec_session_not_found_b21_v5 E
            (sretPtr := sretPtr) (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr)
            (sessPtr := sessPtr) (idPtr := idPtr) (dqR := dqR) (rName := rName) (rDev := rDev)
            (pa := paL) (sa := saL)
            (Frame := (CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev) ∗
              SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
              DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
              DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
              DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
              CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree)
            hab hsret_48 hrem_ne hrem_al hrName_le (by omega) (by omega)
            (by simpa only [res, hres_err] using hret)
            fun pa' sa' hpa' hsa' => by
              let rest := PollReadyVecResultOwn m.Block sretPtr none ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
                CliAddressOwn m.Block localPtr dqL lName lDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
                DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
                DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
                CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa'
              refine Entails.trans (by dsimp only [rest]; sep_perm : _ ⊢
                (CliAddressRef m.Block remotePtr dqR rName rDev ∗
                  (CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev)) ∗ rest) ?_
              exact Entails.trans (sepConj_mono_left rest (sepImp_mp_swap _ _))
                (Entails.trans (by dsimp only [rest]; sep_perm)
                  (decSignalPost_err (c1 := chIdOwn) (c2 := chIdPeers) (c3 := chSess) (np' := nextPtr) (tp' := tape)
                    (pa := pa') (sa := sa') rfl (by dsimp only [paOrig]; omega) (by dsimp only [saOrig]; omega))))
      | some pair =>
        rcases pair with ⟨prev, curr⟩
        obtain ⟨hprev_nil, hcurr_dom⟩ := hload_dom prev curr hload
        subst hprev_nil
        have hres_ld : res = ratchetDecLoadedEval F K pops sops tree.entries sm rName rDev lName lDev chIdOwn chIdPeers chSess tape curr := by
          dsimp only [res, ratchetDecSignalEval, ratchetDecLoadedEval, ratchetDecAfterTryEval]
          rw [hload]; cases curr <;> rfl
        ipm have hrem' consuming [hremRef', hremBack] by sepImp_mp_swap _ _
        ipm have [pure h368, hprevVec, hoptCurr] consuming [hpollRes] by
          (Entails.of_eq (by
            dsimp only [LoadSessionPollResultOwn, SessionRecordRawOwn]
            simp only [BitVec.add_assoc, BitVec.reduceAdd] :
            LoadSessionPollResultOwn m.Block (ab 0 + 1552#64) (some (some ([], curr))) =
              ⌜(ab 0 + 1552#64).toNat + 368 ≤ 2 ^ 64⌝ ∗
              RustVecVecU8Own m.Block (ab 0 + 1552#64) .full [] ∗
              OptSessionStructureOwn m.Block (ab 0 + 1576#64) .full curr))
        ipm have ⟨pure prevCap, pure prevBuf, pure hpvP, h1552w, h1560w, h1568z, hprevBlk⟩ consuming [hprevVec] by
          (Entails.of_eq (by
            dsimp only [RustVecVecU8Own, RustVecU8SliceOwn]
            simp only [List.length_nil, Nat.sub_zero, Nat.mul_zero, BitVec.add_zero, ↓reduceIte,
              emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd] :
            RustVecVecU8Own m.Block (ab 0 + 1552#64) .full [] =
              ∃ₛ (prevCap : Nat) (prevBuf : BitVec 64),
                ⌜(ab 0 + 1552#64).toNat + 24 ≤ 2 ^ 64 ∧
                  0 ≤ prevCap ∧ prevCap < 2 ^ 63 ∧ 24 * prevCap < 2 ^ 63 ∧
                  prevBuf ≠ 0#64 ∧ prevBuf.toNat % 8 = 0 ∧ prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64⌝ ∗
                ptsToU64 (ab 0 + 1552#64) .full (BitVec.ofNat 64 prevCap) ∗
                ptsToU64 (ab 0 + 1560#64) .full prevBuf ∗
                ptsToU64 (ab 0 + 1568#64) .full 0#64 ∗
                (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap))))
        rcases hpvP with ⟨_, _, hpv_lt, hpv_24, hpv_ne, hpv_al, hpv_bnd⟩
        have hs344_344 : (ab 0 + 344#64).toNat + 344 ≤ 2 ^ 64 := ab0_bound hab 344 344 (by decide)
        have hrel_opt : OptSessionStructureOwn m.Block (ab 0 + 1576#64) .full curr ⊢
            ∃ₛ (wOpt0 : BitVec 64) (bs336 : List (BitVec 8)),
              ⌜(match curr with | none => wOpt0 = vecNoneNicheWord | some _ => IsVecCapWord wOpt0) ∧ bs336.length = 336⌝ ∗
              ptsToU64 (ab 0 + 1576#64) .full wOpt0 ∗ ptsTo (ab 0 + 1584#64) .full bs336 ∗
              ((ptsToU64 (ab 0 + 344#64) .full wOpt0 ∗ ptsTo (ab 0 + 352#64) .full bs336) -∗
                OptSessionStructureOwn m.Block (ab 0 + 344#64) .full curr) := by
          cases curr with
          | none =>
            dsimp only [OptSessionStructureOwn]; refine sepExists_elim fun tail336 => pure_sepConj_elim_left fun ⟨_, htl⟩ => ?_
            rw [ab_add (ab 0) (a := 1576) (b := 8) (c := 1584) rfl]
            refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
            refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord); refine Entails.trans ?_ (sepExists_intro _ tail336)
            rw [pure_eq_emp ⟨rfl, htl⟩, emp_sepConj, sepConj_assoc]
            refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
            rw [emp_sepConj, ← ab_add (ab 0) (a := 344) (b := 8) (c := 352) rfl]
            refine Entails.trans ?_ (sepExists_intro _ tail336); rw [pure_eq_emp ⟨hs344_344, htl⟩, emp_sepConj]; exact Entails.rfl
          | some sd =>
            dsimp only [OptSessionStructureOwn]
            simpa only [BitVec.add_assoc, BitVec.reduceAdd] using relocHead_sessionStructure m.Block sd (ab 0 + 1576#64) (ab 0 + 344#64) hs344_344
        ipm have ⟨pure wOpt0, pure bs336, pure hoptP, h1576w, h1584b, hoptBack⟩ consuming [hoptCurr] by hrel_opt
        rcases hoptP with ⟨hwOpt, hl336⟩
        let bs348 := leBytes32 0#32 ++ leBytes64 wOpt0 ++ bs336
        have hl348 : bs348.length = 348 := by dsimp only [bs348]; simp [hl336]
        have h620_pack : (ptsToU64 (ab 0 + 1568#64) .full 0#64 ∗ ptsToU64 (ab 0 + 1576#64) .full wOpt0 ∗ ptsTo (ab 0 + 1584#64) .full bs336) =
            (ptsToU32 (ab 0 + 1568#64) .full 0#32 ∗ Words36At (ab 0 + 1572#64) (bs348.take 36) ∗ ptsTo (ab 0 + 1608#64) .full (bs348.drop 36)) := by
          rw [split_u64_zero_u32_pair (ab 0 + 1568#64),
              ab_add (ab 0) (a := 1568) (b := 4) (c := 1572) rfl, sepConj_assoc]
          apply congrArg (ptsToU32 (ab 0 + 1568#64) .full 0#32 ∗ ·)
          dsimp only [ptsToU32, ptsToU64]
          have ha1 := (ptsTo_append (addr := ab 0 + 1576#64) (dq := .full) (bs1 := leBytes64 wOpt0) (bs2 := bs336) (by simp [hl336])).symm
          simp only [show (leBytes64 wOpt0).length = 8 by simp, BitVec.add_assoc, BitVec.reduceAdd] at ha1
          have ha2 := (ptsTo_append (addr := ab 0 + 1572#64) (dq := .full) (bs1 := leBytes32 0#32) (bs2 := leBytes64 wOpt0 ++ bs336) (by simp [hl336])).symm
          simp only [show (leBytes32 0#32).length = 4 by simp, BitVec.add_assoc, BitVec.reduceAdd] at ha2
          rw [ha1, ha2, ← List.append_assoc]; change ptsTo (ab 0 + 1572#64) .full bs348 = _
          conv_lhs => rw [(List.take_append_drop 36 bs348).symm]
          rw [ptsTo_append (addr := ab 0 + 1572#64) (dq := .full) (by simp [hl348]),
              show (bs348.take 36).length = 36 by simp [hl348], ptsTo_eq_words36 (ab 0 + 1572#64) (by simp [hl348])]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        ipm have [h1568w, hw1572, h1608t] consuming [h1568z, h1576w, h1584b] by Entails.of_eq h620_pack
        have hpv_ne3 : BitVec.ofNat 64 prevCap + 3#64 ≠ 0#64 := by
          intro h; have ht := congrArg BitVec.toNat h
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              show (0#64 : BitVec 64).toNat = 0 from rfl,
              Nat.mod_eq_of_lt (by omega : prevCap < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : prevCap + 3 < 2 ^ 64)] at ht; omega
        -- Finish `b0`: load `[1552]` (`prevCap`), branch `!(prevCap + 3 == 0)` -> `b6`
        v5_ipm_do (repeat (first | prog_pure | prog_load))
        v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
        rd_br_true (simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; exact hpv_ne3)
        ipm exit
        refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
        dsimp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128]; simp only [↓reduceDIte]
        rw [hsym0]
        refine Entails.trans ?_ rd_bupd_elim
        refine Entails.trans (by dsimp only [ptsToU64, ptsToU8]; sep_perm)
          (Entails.trans (sepConj_mono_left _ (bupd_forget_entry_scratch (ab 0)))
            (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
        have hargPack : (ptsTo (ab 0 + 192#64) .full (leBytes64 smPtr) ∗
            ptsTo (ab 0 + 200#64) .full (leBytes64 remotePtr) ∗ ptsTo (ab 0 + 208#64) .full (leBytes64 localPtr) ∗
            ptsTo (ab 0 + 216#64) .full (leBytes64 sessPtr) ∗
            ptsTo (ab 0 + 224#64) .full (leBytes64 (pl.atomAddr sessionStoreVtAtom.id)) ∗
            ptsTo (ab 0 + 232#64) .full (leBytes64 idPtr) ∗
            ptsTo (ab 0 + 240#64) .full (leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
            ptsTo (ab 0 + 248#64) .full (leBytes64 (ab 0 + 3727#64)) ∗
            ptsTo (ab 0 + 256#64) .full (leBytes64 smPtr) ∗
            ptsTo (ab 0 + 264#64) .full (leBytes64 remotePtr) ∗ ptsTo (ab 0 + 272#64) .full (leBytes64 localPtr) ∗
            ptsTo (ab 0 + 280#64) .full (leBytes64 sessPtr) ∗
            ptsTo (ab 0 + 288#64) .full (leBytes64 (pl.atomAddr sessionStoreVtAtom.id)) ∗
            ptsTo (ab 0 + 296#64) .full (leBytes64 idPtr) ∗
            ptsTo (ab 0 + 304#64) .full (leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
            ptsTo (ab 0 + 312#64) .full (leBytes64 (ab 0 + 3727#64))) =
            DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr := rfl
        have hwkPack : (ptsTo (ab 0 + 768#64) .full (leBytes64 (pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom.id)) ∗
            ptsTo (ab 0 + 776#64) .full (leBytes64 (pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom.id)) ∗
            ptsTo (ab 0 + 784#64) .full (leBytes64 0#64)) = DecWakerCtx (ab 0) pl := rfl
        refine Entails.trans (by rw [← hargPack, ← hwkPack]; dsimp only [ptsToU64]; sep_perm)
          (dec_load_copy_and_drop_b6_v5 E
            (futPtr := futPtr) (sessPtr := sessPtr) (remotePtr := remotePtr) (sretPtr := sretPtr)
            (fp := ab 0 + 3760#64) (w610 := BitVec.ofNat 64 prevCap) (w618 := prevBuf) (w620 := 0#32)
            (pa := paL) (sa := saL) (mid36 := bs348.take 36) (tail312 := bs348.drop 36)
            (Frame := ptsToUninit (ab 0) 192 ∗ DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
              ptsToUninit (ab 0 + 320#64) 432 ∗ DecWakerCtx (ab 0) pl ∗ ptsToUninit (ab 0 + 792#64) 8 ∗
              ptsToUninit (ab 0 + 1920#64) 1824 ∗ ptsToUninit sretPtr 48 ∗
              (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗
              ((ptsToU64 (ab 0 + 344#64) .full wOpt0 ∗ ptsTo (ab 0 + 352#64) .full bs336) -∗
                OptSessionStructureOwn m.Block (ab 0 + 344#64) .full curr) ∗
              SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
              CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
              DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
              DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
              DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
              CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
              fsTreeOwn dqFs tree ∗ (if res.isPanic then abortEnv else emp))
            hab (by simp [hl348]) (by simp [hl348]) ?_)
        -- Merge `[320..768]`, `[792..840]`, `[1552..3744]` and hand off to `dec_loaded_some_b10_v5`
        have hm320 := ptsToUninit_eq_segments (base := ab 0 + 320#64) [432, 16] (by decide)
        have hm792 := ptsToUninit_eq_segments (base := ab 0 + 792#64) [8, 40] (by decide)
        have hm1552 := ptsToUninit_eq_segments (base := ab 0 + 1552#64) [368, 1824] (by decide)
        dsimp only [UninitSegments, listNatSum] at hm320 hm792 hm1552
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm320 hm792 hm1552
        rw [hres_ld]
        exact Entails.trans (by rw [hm320, hm792, hm1552]; dsimp only [bs348]; sep_perm)
          (dec_loaded_some_b10_v5 E hpool
            (sretPtr := sretPtr) (fp := ab 0 + 3760#64) (smPtr := smPtr) (remotePtr := remotePtr)
            (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (nextPtr := nextPtr)
            (prevBuf := prevBuf) (wOpt0 := wOpt0) (pa := paL) (sa := saL)
            (paOrig := paOrig) (saOrig := saOrig) (prevCap := prevCap)
            (dqSm := dqSm) (dqR := dqR) (dqL := dqL) (dqFs := dqFs) (dqTape := dqTape) (tree := tree)
            (sm := sm) (smAddrs := smAddrs) (rName := rName) (rDev := rDev) (lName := lName) (lDev := lDev)
            (chIdOwn := chIdOwn) (chIdPeers := chIdPeers) (chSess := chSess) (tape := tape)
            (bs336 := bs336) (curr := curr)
            hab hsret_48 hsm_ne hsm_al hsm_addrs hrem_ne hrem_al hloc_ne hloc_al hid_80 hrName_le
            hdvr_id hch_peers hch_sess hpv_lt hpv_24 hpv_ne hpv_al hpv_bnd hl336
            (by cases curr <;> exact hwOpt)
            (fun sd hsd => by
              obtain ⟨h1, h2, h3, hpred, hset, hser, h4⟩ := hcurr_dom sd hsd
              exact ⟨h1, h2, h3, hser, ⟨Nat.lt_of_le_of_lt h1.1 max_malloc_req_lt_pow63,
                Nat.lt_of_le_of_lt h1.2.1 max_malloc_req_lt_pow63, by omega, hr_sid, hl_sid,
                hsm_ser8, hsm_ser58, hsm_pq, hsm_ct_max, fun sS tr htr => (h4 sS tr htr).2.2⟩,
                hpred, hset, fun sS tr htr => ⟨(h4 sS tr htr).1, (h4 sS tr htr).2.1⟩⟩)
            (fun hp => hpanic_fs (by rw [hres_ld]; exact hp))
            (by dsimp only [tryDecryptPhysCost, SMALL_POOL_ENTRY_PHYS, POOL_PHYS_POT_MAX, POOL_PHYS_RESERVE]; omega)
            (by dsimp only [tryDecryptSlotsCost, SMALL_POOL_ENTRY_SLOTS, POOL_SLOTS_WARMUP, POOL_SLOTS_RESERVE]; omega)
            (by dsimp only [paOrig, tryDecryptPhysCost, SMALL_POOL_ENTRY_PHYS, POOL_PHYS_POT_MAX, POOL_PHYS_RESERVE]; omega)
            (by dsimp only [saOrig, tryDecryptSlotsCost, SMALL_POOL_ENTRY_SLOTS, POOL_SLOTS_WARMUP, POOL_SLOTS_RESERVE]; omega)
            (by simpa only [res, hres_ld] using hret))

end

end LibsignalBinary.Proofs.Cli.RatchetDecrypt
