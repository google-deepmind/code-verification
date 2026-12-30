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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt -- proof-setup: allow-public-import
import ProofLib.Core.V5
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.SmallClonePool1
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2e
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev
import GeneratedLean.CliAtoms
import GeneratedLean.VDec.CliV5HsMsgDecryptPrekeyDecomp

/-!
# Top-Level `libsignal_cli_handshake::decrypt_prekey` Proof (`Cli.HandshakeDecryptPrekey`, ProofLib V5)

Lowers the ProofLib V5 decompilation `cliHsMsgDecryptPrekey_l1` via
`arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp` + `abiCallOk_of_wpFnTerm_noTpidrAtSp`,
composes Stage A + Stage B (`HandshakeDecryptPrekeyFront.mdp_closure_b0_of_prev`) with the
archived-sessions loop (`HandshakeDecryptPrekeyPrev.mdp_prev_loop_b307_to_b505` +
`HandshakeDecryptPrekey3a2.mdp_ver_mismatch_b505`), and composes with
`HandshakeDecryptPrekeyOuter.handshake_decrypt_prekey_of_closure_ok` to establish
`handshake_decrypt_prekey_of_try_dom_ok`, `handshake_decrypt_prekey_ok`, and
`handshake_decrypt_prekey_of_dom_ok` against `HrmSpecs.handshakeDecryptPrekeySpec` on `Arm64.FsTree`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey

open Arm64 (FsTree)
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiCallOk StackBelow Reaches
  emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit fsTreeOwn
  emp_sepConj sepConj_emp sepConj_mono_right sepExists_intro
  pure_sepConj_elim_left pure_sepConj_intro_left pers_dup
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (AllocaId Val V4CallSpec wpFnTerm)
open ProofLib.Core.V5 (midAllocaRes)
open ProofLib.Arm64.V4 (
  Arm64Loc FrameChunksAbLayoutAt arm64V4Arch
  arm64LocToRegLoc? callConvToCallSig? frameChunksCallerSp
  arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp
)
open LibsignalBinary.Generated.Cli (lanon_f338034f43cf1bed19add95adef97012_1Atom)
open ProofLib.Arm64.V5 (
  Arm64ExtSoundAtSp arm64ExtSoundAtSp_of_extSound
  machEnvCtxAtSp machEnvCtxAtSp_fnSpecAt abiCallOk_of_wpFnTerm_noTpidrAtSp
)
open GeneratedLean.VDec.CliV5HsMsgDecryptPrekeyDecomp (
  cliHsMsgDecryptPrekey_cc cliHsMsgDecryptPrekey_ccTable
  cliHsMsgDecryptPrekey_hints cliHsMsgDecryptPrekey_l1
  cliHsMsgDecryptPrekey_atom_ok
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges CliHrmModelOps handshakeDecryptPrekeySpec)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmPlacement CliHrmLoadedCtx CliTryDecryptCodeCtx handshakeDecryptPrekeySym
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost
  mallocPhysCost_le_linear mallocSlotsCost_le_const
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  messageDecryptPrekeyClosureAtom tryDecryptWithStateAtom hrm_ctx_mdp_closure
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (tryDecryptWithStateSpec)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt (try_decrypt_with_state_of_sdeps)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  handshakeDecPrekeyDom handshakeDecPrekeyEval handshakeDecPrekeyPhys
  handshakeDecPrekeySlots handshakeDecPrekeyStack
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpArgs MdpArgsValid MdpEnv MdpHab mdpMcs mdpSymAddr mdpEnvCtx mdpWpBlock
  mdp_syms_resolve_ok mdp_dataRefs_resolve_ok mdp_indCalls_ok mdpSymAddr_callee mdp_ext_sound
  u_split_ab u_reclaim8 forget_ptsTo_len
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (HandshakeSmallPool MdpArgsBlock)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b (u_reclaim4)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 (SpeSliceOwn)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (uninit_merge_off mdp_ver_mismatch_b505)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3 (
  MdpPrevLoopB307Pre MdpPrevLoopB307Ok mdpStageBEval handshakeDecPrekeyEval_eq_mdpStageBEval
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter (
  MdpFutureInitOwn MdpWakerCtxOwn MdpEnvOwn MdpClosureReadyPost
  messageDecryptPrekeyClosureStack messageDecryptPrekeyClosureSpec handshake_decrypt_prekey_of_closure_ok
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (u_reclaim1)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront (mdp_closure_b0_of_prev)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (
  encodeSessionStructure sessionDecodePhys sessionDecodeSlots
  sessionDecode_bounds_of_archiveBounded
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2e (PrevSpeSliceOwn)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev (mdp_prev_loop_b307_to_b505)

attribute [local irreducible] mallocPhysCost mallocSlotsCost sessionDecodePhys sessionDecodeSlots
  CliHwStorageInv amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost CliHrmLoadedCtx

/-! ## 1. V5 Lowering Certificate (`arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp`) -/

private theorem mdp_hints_syms_ok (pl : LinkPlacement) (desc : ProofLib.Arm64.V4.Arm64AtomSymDesc)
    (hd : desc ∈ cliHsMsgDecryptPrekey_hints.syms) :
    mdpSymAddr pl desc.sym = pl.resolveTarget desc.target desc.addend := by
  have hall := List.all_eq_true.mp mdp_syms_resolve_ok desc hd
  simp only [Bool.and_eq_true] at hall
  rcases hall with ⟨hnoneC, hfindS⟩
  unfold mdpSymAddr
  cases hfc : cliHsMsgDecryptPrekey_hints.callees.find? (fun d' => d'.sym == desc.sym) with
  | some _ => rw [hfc] at hnoneC; cases hnoneC
  | none =>
    cases hfs : cliHsMsgDecryptPrekey_hints.syms.find? (fun d' => d'.sym == desc.sym) with
    | none => rw [hfs] at hfindS; cases hfindS
    | some d' =>
      rw [hfs] at hfindS
      have heq : d' = desc := LawfulBEq.eq_of_beq hfindS
      subst heq; rfl

private theorem mdp_hints_dataRefs_ok (pl : LinkPlacement) (desc : ProofLib.Arm64.V4.Arm64DataRefDesc)
    (hd : desc ∈ cliHsMsgDecryptPrekey_hints.dataRefs) :
    mdpSymAddr pl desc.sym + BitVec.ofInt 64 desc.symAddend = pl.resolveTarget desc.target desc.addend := by
  have hall := List.all_eq_true.mp mdp_dataRefs_resolve_ok desc hd
  simp only [Bool.and_eq_true] at hall
  rcases hall with ⟨⟨⟨hnoneC, hnoneS⟩, hfindD⟩, hadd0⟩
  have hsa0 : desc.symAddend = 0 := LawfulBEq.eq_of_beq hadd0
  rw [hsa0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  unfold mdpSymAddr
  cases hfc : cliHsMsgDecryptPrekey_hints.callees.find? (fun d' => d'.sym == desc.sym) with
  | some _ => rw [hfc] at hnoneC; cases hnoneC
  | none =>
    cases hfs : cliHsMsgDecryptPrekey_hints.syms.find? (fun d' => d'.sym == desc.sym) with
    | some _ => rw [hfs] at hnoneS; cases hnoneS
    | none =>
      cases hfd : cliHsMsgDecryptPrekey_hints.dataRefs.find? (fun d' => d'.sym == desc.sym) with
      | none => rw [hfd] at hfindD; cases hfindD
      | some d' =>
        rw [hfd] at hfindD
        have heq : d' = desc := LawfulBEq.eq_of_beq hfindD
        subst heq; rfl

private theorem mdp_callConvToCallSig_of_isSome (cc : ProofLib.V4.CallConv Arm64Loc) (sn : Nat)
    (h : (callConvToCallSig? cc 0 .sysv).isSome = true) :
    ∃ sig, callConvToCallSig? cc sn .sysv = some sig := by
  unfold callConvToCallSig? at h ⊢
  cases ha : cc.argLocs.mapM arm64LocToRegLoc? with
  | none => rw [ha] at h; cases h
  | some argLocs =>
    cases hr : cc.retLocs.mapM arm64LocToRegLoc? with
    | none => rw [ha, hr] at h; cases h
    | some retLocs => exact ⟨{ argLocs := argLocs, retLocs := retLocs, stackNeed := sn, flavor := .sysv }, rfl⟩

private theorem mdp_layout_to_hab {sp0 : BitVec 64} {ab : AllocaId → BitVec 64}
    (hLay : FrameChunksAbLayoutAt sp0 cliHsMsgDecryptPrekey_hints.frameSize cliHsMsgDecryptPrekey_hints.chunks ab)
    (hge : 3312 ≤ sp0.toNat) :
    MdpHab sp0 ab := by
  have hOff : ProofLib.Arm64.V4.frameChunkAllocaOff cliHsMsgDecryptPrekey_hints.frameSize
      cliHsMsgDecryptPrekey_hints.chunks 0 = -(cliHsMsgDecryptPrekey_hints.frameSize : Int) := by
    decide +kernel
  have hAdd : ab 0 + 3312#64 = sp0 := hLay.ab0_add_frameSize_eq_sp0 hOff
  have hsp16 : sp0.toNat % 16 = 0 := hLay.1
  have hab0Eq : (ab 0).toNat = sp0.toNat - 3312 := by
    have hlt : sp0.toNat < 2 ^ 64 := sp0.isLt
    have hbv : ab 0 = sp0 - 3312#64 := by rw [← hAdd]; bv_omega
    rw [hbv]; bv_omega
  exact ⟨hsp16, hAdd, by omega, by have := sp0.isLt; omega, hge⟩

private theorem mdp_alloca_eq {sp0 : BitVec 64} {ab : AllocaId → BitVec 64}
    (hab : MdpHab sp0 ab) :
    midAllocaRes arm64V4Arch.logic cliHsMsgDecryptPrekey_l1.allocas ab = ptsToUninit (ab 0) 3200 := by
  dsimp only [midAllocaRes, ProofLib.Core.V5.midAllocaResAux, cliHsMsgDecryptPrekey_l1, arm64V4Arch]
  have hnw : (ab 0).toNat + 3200 ≤ 2 ^ 64 := by have := hab.2.2.2.1; omega
  change ⌜(ab 0).toNat + 3200 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 3200 ∗ emp) = ptsToUninit (ab 0) 3200
  rw [pure_eq_emp hnw, emp_sepConj, sepConj_emp]

private theorem mdp_noTls :
    ProofLib.Arm64.V4.fnUsesTlsBase cliHsMsgDecryptPrekey_l1 = false := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem mdp_no_tailCalls :
    cliHsMsgDecryptPrekey_l1.blocks.all (fun b =>
      match b.term with | .tailCall _ _ _ => false | _ => true) = true := by
  decide +kernel

set_option maxHeartbeats 800000 in
private theorem mdp_lowerSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) :
    ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp
      onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id) ctx
      (fun ab => machEnvCtxAtSp onExit ctx (mdpEnvCtx pl ctx m pops sops) (fun _ => mdpMcs m pops sops)
        (frameChunksCallerSp cliHsMsgDecryptPrekey_hints.frameSize cliHsMsgDecryptPrekey_hints.chunks ab) .sysv)
      cliHsMsgDecryptPrekey_cc (cliHsMsgDecryptPrekey_hints.frameSize + mdpMcs m pops sops) .sysv
      (fun sp0 ab => FrameChunksAbLayoutAt sp0 cliHsMsgDecryptPrekey_hints.frameSize cliHsMsgDecryptPrekey_hints.chunks ab)
      cliHsMsgDecryptPrekey_l1 := by
  have hCode : ctx ⊢ CodeAtomLoaded messageDecryptPrekeyClosureAtom pl := hrm_ctx_mdp_closure hctx
  have hVen : ctx ⊢ AtomVeneersLoaded messageDecryptPrekeyClosureAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (atomVeneersLoaded_of_noVeneers (hpl.no_veneers messageDecryptPrekeyClosureAtom.id))
  have hcc0 : cliHsMsgDecryptPrekey_ccTable.lookup cliHsMsgDecryptPrekey_l1.cc = some cliHsMsgDecryptPrekey_cc := by
    decide +kernel
  refine arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp
    onExit messageDecryptPrekeyClosureAtom pl ctx cliHsMsgDecryptPrekey_ccTable cliHsMsgDecryptPrekey_cc
    cliHsMsgDecryptPrekey_hints cliHsMsgDecryptPrekey_l1
    (fun ab => machEnvCtxAtSp onExit ctx (mdpEnvCtx pl ctx m pops sops) (fun _ => mdpMcs m pops sops)
      (frameChunksCallerSp cliHsMsgDecryptPrekey_hints.frameSize cliHsMsgDecryptPrekey_hints.chunks ab) .sysv)
    (mdpMcs m pops sops) (fun _ => mdpMcs m pops sops)
    hcc0 (fun _ h => h) hCode hVen cliHsMsgDecryptPrekey_atom_ok
    (fun _ _ => Nat.le_refl _)
    (fun ab desc calleeCc sig spec _ _ hMem hLk hSig hCall => by
      obtain ⟨hAddr, hFlav, hWeak⟩ := mdpSymAddr_callee pl hMem
      rw [← hAddr]; rw [hFlav] at hSig
      exact ⟨hWeak, machEnvCtxAtSp_fnSpecAt (ext := mdpEnvCtx pl ctx m pops sops)
        (stackOf := fun _ => mdpMcs m pops sops)
        (callerSp := frameChunksCallerSp cliHsMsgDecryptPrekey_hints.frameSize cliHsMsgDecryptPrekey_hints.chunks ab)
        hLk hSig hCall⟩)
    (hNoTls := mdp_noTls)
    (hTailCalls := fun _ _ _ _ _ _ h =>
      False.elim (ProofLib.Arm64.V4.no_tailCall_of_blocks_all mdp_no_tailCalls h))
    (hDataRefs := fun _ desc _ hMem => mdp_hints_dataRefs_ok pl desc hMem)
    (indCalleeStack := fun _ => mdpMcs m pops sops)
    (hIndStackLe := fun d hd => by
      have hall := List.all_eq_true.mp mdp_indCalls_ok d hd
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hall
      rw [hall.1.1]; exact Nat.le_refl _)
    (hIndCalls := fun _ desc calleeCc targetPc spec _ hMem hLk hCall => by
      have hall := List.all_eq_true.mp mdp_indCalls_ok desc hMem
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hall
      have hflav : desc.flavor = .sysv := by
        cases hfl : desc.flavor
        · rfl
        · rw [hfl] at hall; exact absurd hall.1.2 (by decide)
        · rw [hfl] at hall; exact absurd hall.1.2 (by decide)
      have hisSome : (callConvToCallSig? calleeCc 0 .sysv).isSome = true := by
        have h2 := hall.2; rw [hLk] at h2; exact h2
      obtain ⟨sig, hsig⟩ := mdp_callConvToCallSig_of_isSome calleeCc (mdpMcs m pops sops) hisSome
      refine ⟨sig, by rw [hflav]; exact hsig, hCall calleeCc sig hLk hsig⟩)
    (hSyms := fun _ desc _ hMem => mdp_hints_syms_ok pl desc hMem)

/-! ## 2. Archived-Sessions Loop (`b307 -> b505 -> retPost []`) & Budget Arithmetic -/

private theorem mdp_prev_budget_phys
    (callP cmP srP spP skP kpP kP pP serLen physAvail paOk pa1 clP decP m17P : Nat)
    (hpa_in : max 151000000 (54000000 + cmP + srP + serLen) + 11 * callP +
      2 * spP + skP + kpP + 3 * kP + 4 * pP ≤ physAvail)
    (hpaOk : physAvail - (8000000 + 3 * callP + spP + skP + kpP + 2 * kP + 2 * pP) ≤ paOk)
    (hpa1 : paOk - SMALL_POOL_ENTRY_PHYS - clP - callP ≤ pa1)
    (hcl : clP ≤ 33554432) (hdec : decP ≤ 108000000 + 5 * callP) (hm17 : m17P ≤ 1081344 + 17) :
    decP + callP ≤ pa1 ∧
    ∀ pa2, pa1 - decP - callP ≤ pa2 →
      m17P ≤ pa2 ∧
      ∀ pa'', pa2 - m17P ≤ pa'' →
        physAvail - (max 151000000 (54000000 + cmP + srP + serLen) + 11 * callP +
          2 * spP + skP + kpP + 3 * kP + 4 * pP) ≤ pa'' := by
  rw [show SMALL_POOL_ENTRY_PHYS = 295168 from rfl] at hpa1
  refine ⟨by omega, fun pa2 hp2 => ⟨by omega, fun pa'' hp'' => by omega⟩⟩

private theorem mdp_prev_budget_slots
    (callS cmS srS spS skS kpS kS pS slotsAvail saOk sa1 clS decS m17S : Nat)
    (hsa_in : max 61000 (18400 + cmS + srS) + 11 * callS +
      2 * spS + skS + kpS + 3 * kS + 4 * pS ≤ slotsAvail)
    (hsaOk : slotsAvail - (640 + 3 * callS + spS + skS + kpS + 2 * kS + 2 * pS) ≤ saOk)
    (hsa1 : saOk - SMALL_POOL_ENTRY_SLOTS - clS - callS ≤ sa1)
    (hcl : clS ≤ 16384) (hdec : decS ≤ 43800 + 5 * callS) (hm17 : m17S ≤ 64) :
    decS + callS ≤ sa1 ∧
    ∀ sa2, sa1 - decS - callS ≤ sa2 →
      m17S ≤ sa2 ∧
      ∀ sa'', sa2 - m17S ≤ sa'' →
        slotsAvail - (max 61000 (18400 + cmS + srS) + 11 * callS +
          2 * spS + skS + kpS + 3 * kS + 4 * pS) ≤ sa'' := by
  rw [show SMALL_POOL_ENTRY_SLOTS = 112 from rfl] at hsa1
  refine ⟨by omega, fun sa2 hs2 => ⟨by omega, fun sa'' hs'' => by omega⟩⟩

private theorem reclaim_argsBlock (pl : LinkPlacement) (a : MdpArgs) :
    MdpArgsBlock pl (a.futPtr + 0x70#64) a ⊢ |==> ptsToUninit (a.futPtr + 0x70#64) 0x70 := by
  ipm enter as [hargs]
  dsimp only [MdpArgsBlock]
  ipm have [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13] from hyp hargs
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
  let p := a.futPtr + 0x70#64
  ipm have a1 consuming [u0, u1] by Entails.of_eq (by simpa only [BitVec.add_zero] using uninit_merge_off p 0 8 8 8 16)
  ipm have a2 consuming [a1, u2] by Entails.of_eq (by simpa only [BitVec.add_zero] using uninit_merge_off p 0 16 8 16 24)
  ipm have a3 consuming [a2, u3] by Entails.of_eq (by simpa only [BitVec.add_zero] using uninit_merge_off p 0 24 8 24 32)
  ipm have a4 consuming [a3, u4] by Entails.of_eq (by simpa only [BitVec.add_zero] using uninit_merge_off p 0 32 8 32 40)
  ipm have a5 consuming [a4, u5] by Entails.of_eq (by simpa only [BitVec.add_zero] using uninit_merge_off p 0 40 8 40 48)
  ipm have a6 consuming [a5, u6] by Entails.of_eq (by simpa only [BitVec.add_zero] using uninit_merge_off p 0 48 8 48 56)
  ipm have a7 consuming [a6, u7] by Entails.of_eq (by simpa only [BitVec.add_zero] using uninit_merge_off p 0 56 8 56 64)
  ipm have a8 consuming [a7, u8] by Entails.of_eq (by simpa only [BitVec.add_zero] using uninit_merge_off p 0 64 8 64 72)
  ipm have a9 consuming [a8, u9] by Entails.of_eq (by simpa only [BitVec.add_zero] using uninit_merge_off p 0 72 8 72 80)
  ipm have a10 consuming [a9, u10] by Entails.of_eq (by simpa only [BitVec.add_zero] using uninit_merge_off p 0 80 8 80 88)
  ipm have a11 consuming [a10, u11] by Entails.of_eq (by simpa only [BitVec.add_zero] using uninit_merge_off p 0 88 8 88 96)
  ipm have a12 consuming [a11, u12] by Entails.of_eq (by simpa only [BitVec.add_zero] using uninit_merge_off p 0 96 8 96 104)
  ipm have a13 consuming [a12, u13] by Entails.of_eq (by simpa only [BitVec.add_zero] using uninit_merge_off p 0 104 8 104 0x70)
  ipm update intro; ipm goal exact a13

private theorem reclaim_b505_stack (spF : BitVec 64) (a : MdpArgs) (msgVer32 : BitVec 32)
    {tail40 : List (BitVec 8)} (ht40 : tail40.length = 40) :
    (ptsToUninit spF 0x58 ∗
     ptsToU64 (spF + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
     ptsToU64 (spF + 0x60#64) .full a.remoteAddrPtr ∗
     ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
     ptsToUninit (spF + 0x70#64) 0x18 ∗
     ptsToU64 (spF + 0x88#64) .full a.localAddrPtr ∗
     ptsToUninit (spF + 0x90#64) 0x18 ∗
     ptsToU64 (spF + 0xa8#64) .full a.ctPtr ∗
     ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
     ptsToU32 (spF + 0xb8#64) .full msgVer32 ∗
     ptsToUninit (spF + 0xbc#64) 4 ∗
     ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
     ptsToUninit (spF + 0xc8#64) 0x198 ∗
     ptsToUninit (spF + 0x260#64) 20 ∗
     ptsToUninit (spF + 0x274#64) 12 ∗
     ptsToUninit (spF + 0x280#64) 48 ∗
     ptsToUninit (spF + 0x2b0#64) 0xd0 ∗
     ptsTo (spF + 0x380#64) .full (tail40.drop 4) ∗
     ptsToUninit (spF + 0x3a4#64) 12 ∗
     ptsToU64 (spF + 0x3b0#64) .full a.remoteAddrPtr ∗
     ptsToUninit (spF + 0x3b8#64) 4 ∗
     ptsToU8 (spF + 0x3bc#64) .full 3#8 ∗
     ptsToUninit (spF + 0x3bd#64) 3 ∗
     ptsToU64 (spF + 0x3c0#64) .full (spF + 0x3bc#64) ∗
     ptsToU64 (spF + 0x3c8#64) .full a.ctPtr ∗
     ptsToU64 (spF + 0x3d0#64) .full (spF + 0x3b0#64) ∗
     ptsToUninit (spF + 0x3d8#64) 32 ∗
     ptsToUninit (spF + 0x3f8#64) 0x888) ⊢ |==> ptsToUninit spF 0xc80 := by
  ipm enter as [s00, s58, s60, s68, s70, s88, s90, sa8, sb0, sb8, sbc, sc0, sc8, s260, s274, s280,
                s2b0, s380, s3a4, s3b0, s3b8, s3bc, s3bd, s3c0, s3c8, s3d0, s3d8, s3f8]
  ipm update u58 consuming [s58] by u_reclaim8 _ _
  ipm update u60 consuming [s60] by u_reclaim8 _ _
  ipm update u68 consuming [s68] by u_reclaim8 _ _
  ipm update u88 consuming [s88] by u_reclaim8 _ _
  ipm update ua8 consuming [sa8] by u_reclaim8 _ _
  ipm update ub0 consuming [sb0] by u_reclaim8 _ _
  ipm update ub8 consuming [sb8] by u_reclaim4 _ _
  ipm update uc0 consuming [sc0] by u_reclaim8 _ _
  ipm update u380 consuming [s380] by forget_ptsTo_len (spF + 0x380#64) (tail40.drop 4) 36 (by simp [ht40])
  ipm update u3b0 consuming [s3b0] by u_reclaim8 _ _
  ipm update u3bc consuming [s3bc] by u_reclaim1 _ _
  ipm update u3c0 consuming [s3c0] by u_reclaim8 _ _
  ipm update u3c8 consuming [s3c8] by u_reclaim8 _ _
  ipm update u3d0 consuming [s3d0] by u_reclaim8 _ _
  ipm have m1 consuming [s00, u58] by Entails.of_eq (by simpa using uninit_merge_off spF 0 0x58 8 0x58 0x60)
  ipm have m2 consuming [m1, u60] by Entails.of_eq (by simpa using uninit_merge_off spF 0 0x60 8 0x60 0x68)
  ipm have m3 consuming [m2, u68] by Entails.of_eq (by simpa using uninit_merge_off spF 0 0x68 8 0x68 0x70)
  ipm have m4 consuming [m3, s70] by Entails.of_eq (by simpa using uninit_merge_off spF 0 0x70 0x18 0x70 0x88)
  ipm have m5 consuming [m4, u88] by Entails.of_eq (by simpa using uninit_merge_off spF 0 0x88 8 0x88 0x90)
  ipm have m6 consuming [m5, s90] by Entails.of_eq (by simpa using uninit_merge_off spF 0 0x90 0x18 0x90 0xa8)
  ipm have m7 consuming [m6, ua8] by Entails.of_eq (by simpa using uninit_merge_off spF 0 0xa8 8 0xa8 0xb0)
  ipm have m8 consuming [m7, ub0] by Entails.of_eq (by simpa using uninit_merge_off spF 0 0xb0 8 0xb0 0xb8)
  ipm have m9 consuming [m8, ub8] by Entails.of_eq (by simpa using uninit_merge_off spF 0 0xb8 4 0xb8 0xbc)
  ipm have m10 consuming [m9, sbc] by Entails.of_eq (by simpa using uninit_merge_off spF 0 0xbc 4 0xbc 0xc0)
  ipm have m11 consuming [m10, uc0] by Entails.of_eq (by simpa using uninit_merge_off spF 0 0xc0 8 0xc0 0xc8)
  ipm have m12 consuming [m11, sc8] by Entails.of_eq (by simpa using uninit_merge_off spF 0 0xc8 0x198 0xc8 0x260)
  ipm have m13 consuming [m12, s260] by Entails.of_eq (by simpa using uninit_merge_off spF 0 0x260 20 0x260 0x274)
  ipm have m14 consuming [m13, s274] by Entails.of_eq (by simpa using uninit_merge_off spF 0 0x274 12 0x274 0x280)
  ipm have m15 consuming [m14, s280] by Entails.of_eq (by simpa using uninit_merge_off spF 0 0x280 48 0x280 0x2b0)
  ipm have m16 consuming [m15, s2b0] by Entails.of_eq (by simpa using uninit_merge_off spF 0 0x2b0 0xd0 0x2b0 0x380)
  ipm have m17 consuming [m16, u380] by Entails.of_eq (by simpa using uninit_merge_off spF 0 0x380 36 0x380 0x3a4)
  ipm have m18 consuming [m17, s3a4] by Entails.of_eq (by simpa using uninit_merge_off spF 0 0x3a4 12 0x3a4 0x3b0)
  ipm have m19 consuming [m18, u3b0] by Entails.of_eq (by simpa using uninit_merge_off spF 0 0x3b0 8 0x3b0 0x3b8)
  ipm have m20 consuming [m19, s3b8] by Entails.of_eq (by simpa using uninit_merge_off spF 0 0x3b8 4 0x3b8 0x3bc)
  ipm have m21 consuming [m20, u3bc] by Entails.of_eq (by simpa using uninit_merge_off spF 0 0x3bc 1 0x3bc 0x3bd)
  ipm have m22 consuming [m21, s3bd] by Entails.of_eq (by simpa using uninit_merge_off spF 0 0x3bd 3 0x3bd 0x3c0)
  ipm have m23 consuming [m22, u3c0] by Entails.of_eq (by simpa using uninit_merge_off spF 0 0x3c0 8 0x3c0 0x3c8)
  ipm have m24 consuming [m23, u3c8] by Entails.of_eq (by simpa using uninit_merge_off spF 0 0x3c8 8 0x3c8 0x3d0)
  ipm have m25 consuming [m24, u3d0] by Entails.of_eq (by simpa using uninit_merge_off spF 0 0x3d0 8 0x3d0 0x3d8)
  ipm have m26 consuming [m25, s3d8] by Entails.of_eq (by simpa using uninit_merge_off spF 0 0x3d8 32 0x3d8 0x3f8)
  ipm have m27 consuming [m26, s3f8] by Entails.of_eq (by simpa using uninit_merge_off spF 0 0x3f8 0x888 0x3f8 0xc80)
  ipm update intro; ipm goal exact m27

set_option maxHeartbeats 800000 in
/-- Discharges the archived-sessions loop obligation `MdpPrevLoopB307Ok` via
`mdp_prev_loop_b307_to_b505` + `mdp_ver_mismatch_b505`. -/
private theorem mdp_prev_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP Out : SepProp}
    (E : MdpEnv ctx m F K pops sops abortP) (hpool : HandshakeSmallPool onExit pl ctx m)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp) [AtomSep.IPM.ElimBupd (retPost [])]
    (a : MdpArgs) {pa0 sa0 paOk saOk : Nat} {nextPtr : BitVec 64}
    {dqCt dqR dqL dqSpk dqFs dqTape : Dfrac} {tree : FsTree}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges}
    {tape : List (BitVec 8)} {prevFinal : List (List (BitVec 8))} {sd : ProtoSessionData}
    {kyberUsedOpt : Option (BitVec 32 × BitVec 32)} {opkUsedOpt : Option (BitVec 32)}
    {pko20 : List (BitVec 8)}
    (ha : MdpArgsValid a)
    (hpa_in : handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ pa0)
    (hsa_in : handshakeDecPrekeySlots pops sops pm.serialized.length ≤ sa0)
    (hpaOk : pa0 - (8000000 + 3 * pops.callPhys + sops.sessPollPhys + sops.spkPollPhys +
      sops.kpkPollPhys + 2 * sops.keyPollPhys + 2 * sops.pollPhys) ≤ paOk)
    (hsaOk : sa0 - (640 + 3 * pops.callSlots + sops.sessPollSlots + sops.spkPollSlots +
      sops.kpkPollSlots + 2 * sops.keyPollSlots + 2 * sops.pollSlots) ≤ saOk)
    (hcl_phys : amortizedSessionClonePhysCost sd ≤ 33554432)
    (hcl_slots : amortizedSessionCloneSlotsCost sd ≤ 16384)
    (hpko_len : pko20.length = 20)
    (hev_eq : handshakeDecPrekeyEval F K pops sops tree.entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape =
      mdpStageBEval F K pops sops tree.entries pm rName rDev lName lDev
        chIdOwn chIdPeers chKpkOt chKpkLr chOpk chSess tape prevFinal sd kyberUsedOpt opkUsedOpt)
    (hprev_arch : prevFinal = [] ∨
      ∃ oldSd, prevFinal = [encodeSessionStructure oldSd] ∧
        sd.sessionVersion = 4#32 ∧ oldSd.sessionVersion = 4#32 ∧
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.SessionStructureArchiveBounded oldSd)
    (hret_out : ptsToUninit (ab 0) 0xc80 ∗ Out ⊢ retPost [])
    (herr_out :
      handshakeDecPrekeyEval F K pops sops tree.entries pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape = .err →
      ∀ pa' sa',
        pa0 - handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ pa' →
        sa0 - handshakeDecPrekeySlots pops sops pm.serialized.length ≤ sa' →
        MdpClosureReadyPost m a.pollSretPtr a.futPtr a.cxPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
          a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr
          a.kyberPreKeyStorePtr a.wakerVt nextPtr dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs none
          rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape pa' sa' ⊢ Out) :
    MdpPrevLoopB307Ok ctx m pops sops ab retPost tailPost a paOk saOk nextPtr
      dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape prevFinal sd pko20 emp := by
  intro hver hp_ne errCap pa1 sa1 errBuf hc1 hc2 hb1 hb2 hb3 hpa1 hsa1
  rcases hprev_arch with rfl | ⟨oldSd, rfl, hsd4, hold4, harch⟩
  · exact False.elim (hp_ne rfl)
  · have hmsg_ne4 : pm.message.messageVersion.zeroExtend 32 ≠ 4#32 := by
      intro hm4; rw [hsd4, hm4] at hver; simp at hver
    have ⟨hd_phys, hd_slots⟩ := sessionDecode_bounds_of_archiveBounded pops harch
    have ⟨hdec_pa1, hdec_p_tail⟩ := mdp_prev_budget_phys
      pops.callPhys pops.consumeMkPhys pops.spqrRecvPhys
      sops.sessPollPhys sops.spkPollPhys sops.kpkPollPhys sops.keyPollPhys sops.pollPhys
      pm.serialized.length pa0 paOk pa1
      (amortizedSessionClonePhysCost sd) (sessionDecodePhys pops oldSd) (mallocPhysCost 17)
      hpa_in hpaOk hpa1 hcl_phys hd_phys (mallocPhysCost_le_linear 17)
    have ⟨hdec_sa1, hdec_s_tail⟩ := mdp_prev_budget_slots
      pops.callSlots pops.consumeMkSlots pops.spqrRecvSlots
      sops.sessPollSlots sops.spkPollSlots sops.kpkPollSlots sops.keyPollSlots sops.pollSlots
      sa0 saOk sa1
      (amortizedSessionCloneSlotsCost sd) (sessionDecodeSlots pops oldSd) (mallocSlotsCost 17)
      hsa_in hsaOk hsa1 hcl_slots hd_slots (mallocSlotsCost_le_const 17)
    have hev_err : handshakeDecPrekeyEval F K pops sops tree.entries pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape = .err := by
      rw [hev_eq]; unfold mdpStageBEval; dsimp only
      have hne : ((if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) !=
          pm.message.messageVersion.zeroExtend 32) = true := by simpa [bne] using hver
      rw [hne]; rfl
    ipm enter as [hpre]
    ipm have [hctx, hsret, hf0, hargs, hrec, hf250, hpko, hf2ac, hf2c0, hf2c1,
              s00, s58, s60, s68, s70, s88, s90, sa8, sb0, sb8, sbc, sc0, sc8,
              s3b0, s3b8, s3bc, s3bd, s3c0, s3c8, s3d0, s3d8, s3e0, s3e8, s3f0, s3f8,
              hspe1, hebuf_t, hebuf_blk, hwaker, henv, _hemp] consuming [hpre] by
      (show MdpPrevLoopB307Pre .. ⊢ _ from Entails.rfl)
    ipm have [e01, e02, e03, e04, e05, e06, e07, e08, e09, e10, e11, e12, e13, e14, hheap] consuming [henv] by
      (show MdpEnvOwn .. ⊢ _ from Entails.rfl)
    have hspe_eq : SpeSliceOwn m.Block errBuf 1 = PrevSpeSliceOwn m.Block errBuf 1 := rfl
    ipm have hspe1' consuming [hspe1] by Entails.of_eq hspe_eq
    have hloop := mdp_prev_loop_b307_to_b505 E hpool hab retPost tailPost a oldSd (some sd)
      (pm.message.messageVersion.zeroExtend 32) errBuf errCap pa1 sa1
      hold4 harch hmsg_ne4 hc1 hc2 hb1 hb2 hb3 hdec_pa1 hdec_sa1
    dsimp only [List.length] at *
    ipm goal apply by hloop
    ipm goal split left [hctx]; · ipm goal exact hctx
    ipm goal split left [hrec]; · ipm goal exact hrec
    ipm goal split left [s70]; · ipm goal exact s70
    ipm goal split left [s90]; · ipm goal exact s90
    ipm goal split left [sb8]; · ipm goal exact sb8
    ipm goal split left [sc8]; · ipm goal exact sc8
    ipm goal split left [s3d8]; · ipm goal exact s3d8
    ipm goal split left [s3e0]; · ipm goal exact s3e0
    ipm goal split left [s3e8]; · ipm goal exact s3e8
    ipm goal split left [s3f8]; · ipm goal exact s3f8
    ipm goal split left [hspe1']; · ipm goal exact hspe1'
    ipm goal split left [hebuf_t]; · ipm goal exact hebuf_t
    ipm goal split left [hebuf_blk]; · ipm goal exact hebuf_blk
    ipm goal split left [hheap]; · ipm goal exact hheap
    ipm intro pure errCap'; ipm intro pure pa2; ipm intro pure sa2; ipm intro pure errBuf'
    ipm intro [pure hp2, hctx2, hrec2, s70_2, s90_2, sb8_2, sc8_2, s3d8_2, s3e0_2, s3e8_2, s3f8_2,
               hspe2, hebuf_t2, hebuf_blk2, hheap2]
    rcases hp2 with ⟨hecap2, hecap48', hebuf_nz', _hebuf_al', hebuf_bd', hpa2, hsa2⟩
    have ⟨h17_pa2, hdec_p_end⟩ := hdec_p_tail pa2 hpa2
    have ⟨h17_sa2, hdec_s_end⟩ := hdec_s_tail sa2 hsa2
    have hc_ne : errCap' ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hecap2)
    -- Split ab 0 + 0xc8 (0x2e8) for mdp_ver_mismatch_b505
    ipm have [sc8_198, sr1] consuming [sc8_2] by u_split_ab (ab 0) 0xc8 0x198 0x150 0x260
    ipm have [s260, sr2] consuming [sr1] by u_split_ab (ab 0) 0x260 20 0x13c 0x274
    ipm have [s274, sr3] consuming [sr2] by u_split_ab (ab 0) 0x274 12 0x130 0x280
    ipm have [s280, sr4] consuming [sr3] by u_split_ab (ab 0) 0x280 48 0x100 0x2b0
    ipm have [s2b0, sr5] consuming [sr4] by u_split_ab (ab 0) 0x2b0 0xd0 48 0x380
    ipm have [s380, s3a4] consuming [sr5] by u_split_ab (ab 0) 0x380 36 12 0x3a4
    have hspe2_eq : PrevSpeSliceOwn m.Block errBuf' 2 = SpeSliceOwn m.Block errBuf' 2 := rfl
    ipm have hspe2' consuming [hspe2] by Entails.of_eq hspe2_eq
    have h505 := mdp_ver_mismatch_b505 E ab retPost tailPost a
      (pa := pa2) (sa := sa2) (errCap := errCap') (errLen := 2) (errBuf := errBuf')
      (v29 := ab 0 + 0xc90#64) (v22 := 1#64)
      (prev := [encodeSessionStructure oldSd]) (curr := some sd)
      ha h17_pa2 h17_sa2 hecap2 hecap48' (fun _ => hebuf_nz') (fun _ => hebuf_bd')
    ipm goal apply by h505
    ipm goal split left [hctx2]; · ipm goal exact hctx2
    ipm goal split left [hrec2]; · ipm goal exact hrec2
    ipm goal split left [hsret]; · ipm goal exact hsret
    ipm goal split left [hf2c0]; · ipm goal exact hf2c0
    ipm goal split left [s58]; · ipm goal exact s58
    ipm goal split left [sc0]; · ipm goal exact sc0
    ipm goal split left [s260]; · ipm goal exact s260
    ipm goal split left [s280]; · ipm goal exact s280
    ipm goal split left [s380]; · ipm goal exact s380
    ipm goal split left [s3bc]; · ipm goal exact s3bc
    ipm goal split left [s3d8_2]; · ipm goal exact s3d8_2
    ipm goal split left [s3e0_2]; · ipm goal exact s3e0_2
    ipm goal split left [s3e8_2]; · ipm goal exact s3e8_2
    ipm goal split left [s3f0]; · ipm goal exact s3f0
    ipm goal split left [hspe2', hebuf_t2, hebuf_blk2]
    · simp only [hc_ne, ↓reduceIte, show BitVec.ofNat 64 (48 * 2) = 96#64 from rfl]
      ipm frame
    ipm goal split left [hheap2]; · ipm goal exact hheap2
    ipm intro pure tail40
    ipm intro [pure ht40, hfe0, hres, hf2c0', s58', sc0', s260', s280', s380', s3bc', s3d8', hheap3]
    -- Reclaim futPtr [0..0x2c0) and stack [ab 0 .. ab 0 + 0xc80)
    ipm update hargs_u consuming [hargs] by reclaim_argsBlock pl a
    ipm update hpko_u consuming [hpko] by forget_ptsTo_len (a.futPtr + 0x298#64) pko20 20 hpko_len
    ipm have fm1 consuming [hf0, hargs_u] by Entails.of_eq (by simpa using uninit_merge_off a.futPtr 0 0x70 0x70 0x70 0xe0)
    ipm have fm2 consuming [fm1, hfe0] by Entails.of_eq (by simpa using uninit_merge_off a.futPtr 0 0xe0 368 0xe0 0x250)
    ipm have fm3 consuming [fm2, hf250] by Entails.of_eq (by simpa using uninit_merge_off a.futPtr 0 0x250 0x48 0x250 0x298)
    ipm have fm4 consuming [fm3, hpko_u] by Entails.of_eq (by simpa using uninit_merge_off a.futPtr 0 0x298 20 0x298 0x2ac)
    ipm have hfut_2c0 consuming [fm4, hf2ac] by Entails.of_eq (by simpa using uninit_merge_off a.futPtr 0 0x2ac 20 0x2ac 0x2c0)
    ipm update hsp_all consuming [s00, s58', s60, s68, s70_2, s88, s90_2, sa8, sb0, sb8_2, sbc, sc0',
      sc8_198, s260', s274, s280', s2b0, s380', s3a4, s3b0, s3b8, s3bc', s3bd, s3c0, s3c8, s3d0, s3d8', s3f8_2] by
      reclaim_b505_stack (ab 0) a (pm.message.messageVersion.zeroExtend 32) ht40
    ipm goal apply by hret_out
    ipm goal split left [hsp_all]; · ipm goal exact hsp_all
    ipm goal apply by herr_out hev_err (pa2 - mallocPhysCost 17) (sa2 - mallocSlotsCost 17)
      (hdec_p_end _ (Nat.le_refl _)) (hdec_s_end _ (Nat.le_refl _))
    dsimp only [MdpClosureReadyPost, MdpEnvOwn]
    ipm frame

/-! ## 3. `message_decrypt_prekey<Coins>` Closure & Outer `decrypt_prekey` Contracts -/

private theorem eval_eq_of_curr {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {entries : Arm64.FsPath → Option Arm64.FsEntry} {pm : PreKeySignalMessage}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges} {tape : List (BitVec 8)}
    {loadOpt : Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {curr : Option ProtoSessionData} {prev : List (List (BitVec 8))} {sd : ProtoSessionData}
    {kyberUsedOpt : Option (BitVec 32 × BitVec 32)} {opkUsedOpt : Option (BitVec 32)}
    (hcurr : curr = (match loadOpt with | none => none | some (_, cu) => cu))
    (hload : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession sops.sessDec entries chSess rName rDev = some loadOpt)
    (hpp : LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeProcessPrekeyEval pops entries pm rName lName
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr = some (prev, sd, kyberUsedOpt, opkUsedOpt)) :
    handshakeDecPrekeyEval F K pops sops entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape =
    mdpStageBEval F K pops sops entries pm rName rDev lName lDev
      chIdOwn chIdPeers chKpkOt chKpkLr chOpk chSess tape prev sd kyberUsedOpt opkUsedOpt := by
  subst hcurr
  exact handshakeDecPrekeyEval_eq_mdpStageBEval F K pops sops entries pm rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape hload (by cases loadOpt <;> exact hpp)

set_option maxHeartbeats 800000 in
/-- Verifies the `message_decrypt_prekey<Coins>` poll closure (`messageDecryptPrekeyClosureAtom`)
end-to-end parameterized over any `try_decrypt_with_state<Coins>` contract `htry`. -/
theorem message_decrypt_prekey_closure_of_try_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortEnv : SepProp) {abortPre : SepProp}
    (pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      csprngPtr wakerVt nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac) (tree : FsTree)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (htry : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
        mT sT sNm sDv rNm rDv tp pA sA,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretP stateP senderP receiverP
          smP nextP dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA))
    (habort : ∃ R, abortEnv ∗ fsTreeOwn .full tree ⊢ abortPre ∗ R := by
      first | exact ⟨fsTreeOwn .full tree, Entails.rfl⟩ | exact ⟨emp, by sep_perm⟩)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id) ctx
      (messageDecryptPrekeyClosureSpec m F K pops sops abortEnv
        pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
        csprngPtr wakerVt nextPtr dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs
        rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
        physAvail slotsAvail) := by
  let E : MdpEnv ctx m F K pops sops abortPre := ⟨hpl, hctx, hm, hproto, hs, hmlkem, htry⟩
  let a : MdpArgs :=
    { pollSretPtr := pollSretPtr, futPtr := futPtr, cxPtr := cxPtr, ctPtr := ctPtr,
      remoteAddrPtr := remotePtr, localAddrPtr := localPtr, sessionStorePtr := sessPtr,
      identityStorePtr := idPtr, preKeyStorePtr := opkPtr, signedPreKeyStorePtr := spkPtr,
      kyberPreKeyStorePtr := kpkPtr, csprngPtr := csprngPtr, wakerVt := wakerVt }
  let res := handshakeDecPrekeyEval F K pops sops tree.entries pm rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
  let expectedArgs : List Val := [Val.int .w64 pollSretPtr, Val.int .w64 futPtr, Val.int .w64 cxPtr]
  let outerPre (sp0 : BitVec 64) : SepProp :=
    ⌜3312 ≤ sp0.toNat ∧
      pollSretPtr ≠ 0#64 ∧ pollSretPtr.toNat % 8 = 0 ∧ pollSretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      futPtr ≠ 0#64 ∧ futPtr.toNat % 16 = 0 ∧ futPtr.toNat + 0x7d8 ≤ 2 ^ 64 ∧
      cxPtr ≠ 0#64 ∧ cxPtr.toNat % 8 = 0 ∧ cxPtr.toNat + 24 ≤ 2 ^ 64 ∧
      ctPtr ≠ 0#64 ∧ ctPtr.toNat % 8 = 0 ∧ ctPtr.toNat + 248 ≤ 2 ^ 64 ∧
      remotePtr ≠ 0#64 ∧ remotePtr.toNat % 8 = 0 ∧ localPtr ≠ 0#64 ∧ localPtr.toNat % 8 = 0 ∧
      sessPtr ≠ 0#64 ∧ sessPtr.toNat % 8 = 0 ∧ idPtr ≠ 0#64 ∧ idPtr.toNat % 8 = 0 ∧ idPtr.toNat + 80 ≤ 2 ^ 64 ∧
      opkPtr ≠ 0#64 ∧ opkPtr.toNat % 8 = 0 ∧ spkPtr ≠ 0#64 ∧ spkPtr.toNat % 8 = 0 ∧
      kpkPtr ≠ 0#64 ∧ kpkPtr.toNat % 8 = 0 ∧ kpkPtr.toNat + 80 ≤ 2 ^ 64 ∧
      csprngPtr ≠ 0#64 ∧ wakerVt = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id ∧
      innerAddrs = pm.message.addresses ∧ (res.isPanic = true → dqFs = .full) ∧
      handshakeDecPrekeyDom F K pops sops tree pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape ∧
      handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ physAvail ∧
      handshakeDecPrekeySlots pops sops pm.serialized.length ≤ slotsAvail⌝ ∗
    ctx ∗ ptsToUninit pollSretPtr 48 ∗
    MdpFutureInitOwn pl futPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr csprngPtr ∗
    MdpWakerCtxOwn cxPtr wakerVt ∗
    MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
      dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail ∗
    (if res.isPanic then abortEnv else emp)
  let outerPost : SepProp :=
    (messageDecryptPrekeyClosureSpec m F K pops sops abortEnv
      pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      csprngPtr wakerVt nextPtr dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs
      rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
      physAvail slotsAvail).post default default
  let v4Spec (sp0 : BitVec 64) : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args => ⌜args = expectedArgs⌝ ∗ outerPre sp0
      post := fun _ _ => outerPost }
  have hExt : ∀ sp0 ab, FrameChunksAbLayoutAt sp0 cliHsMsgDecryptPrekey_hints.frameSize cliHsMsgDecryptPrekey_hints.chunks ab →
      Arm64ExtSoundAtSp onExit ctx (mdpEnvCtx pl ctx m pops sops) (fun _ => mdpMcs m pops sops)
        (frameChunksCallerSp cliHsMsgDecryptPrekey_hints.frameSize cliHsMsgDecryptPrekey_hints.chunks ab) .sysv :=
    fun _ _ _ => arm64ExtSoundAtSp_of_extSound (mdp_ext_sound m pops sops)
  have hLower := mdp_lowerSound m pops sops hpl hctx
  have hAbiV5 := abiCallOk_of_wpFnTerm_noTpidrAtSp (spec := v4Spec) hExt hLower (by
    intro sp0 args ab hLay
    dsimp only [v4Spec, outerPre, wpFnTerm]
    ipm enter as [[pure hArgs, [pure hP, hctx0, hsret, hfutInit, hwaker, henv, hab0]], hu3200_raw]
    subst hArgs
    rcases hP with ⟨hspGe, hsret_ne, hsret_al, hsret_48, hfut_ne, hfut_al, hfut_bnd,
      hcx_ne, hcx_al, hcx_24, hct_ne, hct_al, hct_248,
      hrem_ne, hrem_al, hloc_ne, hloc_al, hsess_ne, hsess_al, hid_ne, hid_al, hid_80,
      hopk_ne, hopk_al, hspk_ne, hspk_al, hkpk_ne, hkpk_al, hkpk_80, hcsprng_ne, _hwaker_eq,
      hinner_addrs, hdqFs_panic, hdom_ok, hpa_in, hsa_in⟩
    have hab : MdpHab sp0 ab := mdp_layout_to_hab hLay hspGe
    have ha : MdpArgsValid a :=
      ⟨hsret_ne, hsret_al, hsret_48, hfut_ne, hfut_al, hfut_bnd, hcx_ne, hcx_al, hcx_24,
       hct_ne, hct_al, hct_248, hrem_ne, hrem_al, hloc_ne, hloc_al, hsess_ne, hsess_al,
       hid_ne, hid_al, hopk_ne, hopk_al, hspk_ne, hspk_al, hkpk_ne, hkpk_al, hcsprng_ne⟩
    ipm have hu3200 consuming [hu3200_raw] by Entails.of_eq (mdp_alloca_eq hab)
    rw [mdp_alloca_eq hab]
    let retPost : List Val → SepProp := fun _ => |==> (ptsToUninit (ab 0) 3200 ∗ outerPost)
    let tailPost : List Val → SepProp := fun _ => |==> outerPost
    have herr_out :
        handshakeDecPrekeyEval F K pops sops tree.entries pm rName rDev lName lDev
          chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape = .err →
        ∀ pa' sa' c1 c2 c4 c5 c6 c7 np' tp',
          physAvail - handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ pa' →
          slotsAvail - handshakeDecPrekeySlots pops sops pm.serialized.length ≤ sa' →
          MdpClosureReadyPost m a.pollSretPtr a.futPtr a.cxPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
            a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr
            a.kyberPreKeyStorePtr a.wakerVt np' dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs none
            rName rDev lName lDev c1 c2 chSpk c4 c5 c6 c7 tp' pa' sa' ⊢ outerPost := by
      intro herr_ev pa' sa' c1 c2 c4 c5 c6 c7 np' tp' hpa' hsa'
      dsimp only [outerPost, messageDecryptPrekeyClosureSpec]; rw [herr_ev]
      refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
      refine Entails.trans ?_ (sepExists_intro _ c1); refine Entails.trans ?_ (sepExists_intro _ c2)
      refine Entails.trans ?_ (sepExists_intro _ c4); refine Entails.trans ?_ (sepExists_intro _ c5)
      refine Entails.trans ?_ (sepExists_intro _ c6); refine Entails.trans ?_ (sepExists_intro _ c7)
      refine Entails.trans ?_ (sepExists_intro _ np'); refine Entails.trans ?_ (sepExists_intro _ tp')
      exact pure_sepConj_intro_left ⟨hpa', hsa'⟩ Entails.rfl
    have hok_out : ∀ pt c1 c2 c4 c5 c6 c7 pa' sa' np' tp',
        handshakeDecPrekeyEval F K pops sops tree.entries pm rName rDev lName lDev
          chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape = .ok (pt, c1, c2, c4, c5, c6, c7) →
        physAvail - handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ pa' →
        slotsAvail - handshakeDecPrekeySlots pops sops pm.serialized.length ≤ sa' →
        MdpClosureReadyPost m a.pollSretPtr a.futPtr a.cxPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
          a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr
          a.kyberPreKeyStorePtr a.wakerVt np' dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs (some pt)
          rName rDev lName lDev c1 c2 chSpk c4 c5 c6 c7 tp' pa' sa' ⊢ outerPost := by
      intro pt c1 c2 c4 c5 c6 c7 pa' sa' np' tp' hok_ev hpa' hsa'
      dsimp only [outerPost, messageDecryptPrekeyClosureSpec]; rw [hok_ev]
      refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
      refine Entails.trans ?_ (sepExists_intro _ np'); refine Entails.trans ?_ (sepExists_intro _ tp')
      exact pure_sepConj_intro_left ⟨hpa', hsa'⟩ Entails.rfl
    have hret_out : ptsToUninit (ab 0) 0xc80 ∗ outerPost ⊢ retPost [] := by
      dsimp only [retPost]; exact AtomSep.bupd_intro _
    dsimp only [cliHsMsgDecryptPrekey_l1, expectedArgs]
    have htop := mdp_closure_b0_of_prev E hpool hab retPost tailPost a
      (abortEnv := abortEnv) (Out := outerPost) (pa0 := physAvail) (sa0 := slotsAvail)
      (nextPtr := nextPtr) (dqCt := dqCt) (dqR := dqR) (dqL := dqL) (dqSpk := dqSpk)
      (dqFs := dqFs) (dqTape := dqTape) (tree := tree) (pm := pm) (innerAddrs := innerAddrs)
      (rName := rName) (rDev := rDev) (lName := lName) (lDev := lDev)
      (chIdOwn := chIdOwn) (chIdPeers := chIdPeers) (chSpk := chSpk)
      (chKpkOt := chKpkOt) (chKpkLr := chKpkLr) (chOpk := chOpk) (chSess := chSess)
      (tape := tape) ha hid_80 hkpk_80 hinner_addrs hdqFs_panic hdom_ok hpa_in hsa_in
      hret_out herr_out hok_out
      (fun loadOpt curr prevFinal sd kyberUsedOpt opkUsedOpt paOk saOk pko20
          hload hcurr hpp_some hready hprev_arch hbdom hpaOk hsaOk =>
        mdp_prev_loop_ok E hpool hab retPost tailPost a ha hpa_in hsa_in hpaOk hsaOk
          hready.2.2.1 hready.2.2.2.1 hbdom.2.2.2.2.2.2.2.2.2.2.2.2.1.1
          (eval_eq_of_curr hcurr hload hpp_some)
          hprev_arch hret_out
          (fun herr_ev pa' sa' hpa' hsa' =>
            herr_out herr_ev pa' sa' chIdOwn chIdPeers chKpkOt chKpkLr chOpk chSess nextPtr tape hpa' hsa'))
      habort
    dsimp only [mdpWpBlock] at htop
    ipm goal apply by htop
    ipm frame)
  intro rb cap hsp hcap
  have hcapV5 : cliHsMsgDecryptPrekey_hints.frameSize + mdpMcs m pops sops ≤ cap := by
    dsimp only [messageDecryptPrekeyClosureSpec, messageDecryptPrekeyClosureStack, mdpMcs,
      cliHsMsgDecryptPrekey_hints] at hcap ⊢
    omega
  apply Reaches.assert_pure (φ := cap ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hcapLeSp
  have hspGe : 3312 ≤ rb.sp.toNat := by dsimp only [cliHsMsgDecryptPrekey_hints] at hcapV5; omega
  have hAbiCall := hAbiV5 rb cap hsp hcapV5
  refine Reaches.conseq ?_ ?_ hAbiCall
  · dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpecWithSp, v4Spec, outerPre, expectedArgs,
      ProofLib.Arm64.V4.readCallConvArgs, cliHsMsgDecryptPrekey_cc, messageDecryptPrekeyClosureSpec]
    refine Entails.trans (by
      rw [pers_dup ctx]; sep_perm :
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ _ ⊢
      ⌜rb.x0 = pollSretPtr ∧ rb.x1 = futPtr ∧ rb.x2 = cxPtr ∧
        pollSretPtr ≠ 0#64 ∧ pollSretPtr.toNat % 8 = 0 ∧ pollSretPtr.toNat + 48 ≤ 2 ^ 64 ∧
        futPtr ≠ 0#64 ∧ futPtr.toNat % 16 = 0 ∧ futPtr.toNat + 0x7d8 ≤ 2 ^ 64 ∧
        cxPtr ≠ 0#64 ∧ cxPtr.toNat % 8 = 0 ∧ cxPtr.toNat + 24 ≤ 2 ^ 64 ∧
        ctPtr ≠ 0#64 ∧ ctPtr.toNat % 8 = 0 ∧ ctPtr.toNat + 248 ≤ 2 ^ 64 ∧
        remotePtr ≠ 0#64 ∧ remotePtr.toNat % 8 = 0 ∧ localPtr ≠ 0#64 ∧ localPtr.toNat % 8 = 0 ∧
        sessPtr ≠ 0#64 ∧ sessPtr.toNat % 8 = 0 ∧ idPtr ≠ 0#64 ∧ idPtr.toNat % 8 = 0 ∧ idPtr.toNat + 80 ≤ 2 ^ 64 ∧
        opkPtr ≠ 0#64 ∧ opkPtr.toNat % 8 = 0 ∧ spkPtr ≠ 0#64 ∧ spkPtr.toNat % 8 = 0 ∧
        kpkPtr ≠ 0#64 ∧ kpkPtr.toNat % 8 = 0 ∧ kpkPtr.toNat + 80 ≤ 2 ^ 64 ∧
        csprngPtr ≠ 0#64 ∧ wakerVt = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id ∧
        innerAddrs = pm.message.addresses ∧ (res.isPanic = true → dqFs = .full) ∧
        handshakeDecPrekeyDom F K pops sops tree pm rName rDev lName lDev
          chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape ∧
        handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ physAvail ∧
        handshakeDecPrekeySlots pops sops pm.serialized.length ≤ slotsAvail⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hrest⟩ => ?_
    have hArgsEq :
        [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2] =
        [Val.int .w64 pollSretPtr, Val.int .w64 futPtr, Val.int .w64 cxPtr] := by
      rw [hx0, hx1, hx2]
    refine Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left hArgsEq (pure_sepConj_intro_left ⟨hspGe, hrest⟩ Entails.rfl)))))
  · intro pc'
    dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpecWithSp, v4Spec, outerPost,
      messageDecryptPrekeyClosureSpec]
    exact Entails.rfl

/-- Verifies the `message_decrypt_prekey<Coins>` poll closure (`messageDecryptPrekeyClosureAtom`)
end-to-end by composing `message_decrypt_prekey_closure_of_try_ok` with
`try_decrypt_with_state_of_sdeps` (or an explicit `htry` override). -/
theorem message_decrypt_prekey_closure_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortEnv : SepProp) {abortPre : SepProp}
    (pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      csprngPtr wakerVt nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac) (tree : FsTree)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (htryCtx : ctx ⊢ CliTryDecryptCodeCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (habort : ∃ R, abortEnv ∗ fsTreeOwn .full tree ⊢ abortPre ∗ R := by
      first | exact ⟨fsTreeOwn .full tree, Entails.rfl⟩ | exact ⟨emp, by sep_perm⟩)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial)
    (htry : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
        mT sT sNm sDv rNm rDv tp pA sA,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretP stateP senderP receiverP
          smP nextP dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA) :=
      fun sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
          mT sT sNm sDv rNm rDv tp pA sA =>
        try_decrypt_with_state_of_sdeps m F K pops sops abortPre hpl hndef_mc hctx htryCtx hm hproto hs
          sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
          mT sT sNm sDv rNm rDv tp pA sA hevict hcommit hmlkem) :
    AbiCallOk onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id) ctx
      (messageDecryptPrekeyClosureSpec m F K pops sops abortEnv
        pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
        csprngPtr wakerVt nextPtr dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs
        rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
        physAvail slotsAvail) :=
  message_decrypt_prekey_closure_of_try_ok m hpool F K pops sops abortEnv
    pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
    csprngPtr wakerVt nextPtr dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs
    rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
    physAvail slotsAvail hpl hctx hm hproto hs htry habort hmlkem

/-- End-to-end AAPCS64 contract for `libsignal_cli_handshake::decrypt_prekey` at
`handshakeDecPrekeyDom`, parameterized over `htry` (no `CliTryDecryptCodeCtx` required). -/
theorem handshake_decrypt_prekey_of_try_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps) (abortEnv : SepProp) {abortPre : SepProp}
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac) (tree : FsTree)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (htry : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
        mT sT sNm sDv rNm rDv tp pA sA,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretP stateP senderP receiverP
          smP nextP dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA))
    (hdom : hops.decPrekeyDom = handshakeDecPrekeyDom F K pops sops := by rfl)
    (heval : hops.decPrekeyEval = handshakeDecPrekeyEval F K pops sops := by rfl)
    (hphys : handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ hops.hrmPhys pm.serialized.length := by omega)
    (hslots : handshakeDecPrekeySlots pops sops pm.serialized.length ≤ hops.hrmSlots pm.serialized.length := by omega)
    (hstack : handshakeDecPrekeyStack m pops sops ≤ hops.hrmStack := by omega)
    (habort : ∃ R, abortEnv ∗ fsTreeOwn .full tree ⊢ abortPre ∗ R := by
      first | exact ⟨fsTreeOwn .full tree, Entails.rfl⟩ | exact ⟨emp, by sep_perm⟩)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m hops abortEnv
        sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape dqSp tree pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) :=
  handshake_decrypt_prekey_of_closure_ok m F K pops sops hops abortEnv
    sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
    dqCt dqR dqL dqSpk dqFs dqTape dqSp tree pm innerAddrs rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail
    hpl hctx
    (fun pollSretPtr futPtr cxPtr csprngPtr =>
      message_decrypt_prekey_closure_of_try_ok m hpool F K pops sops abortEnv
        pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
        csprngPtr _ nextPtr dqCt dqR dqL dqSpk dqFs dqTape tree pm innerAddrs
        rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
        physAvail slotsAvail hpl hctx hm hproto hs htry habort hmlkem)
    hdom heval hphys hslots hstack

/-- Domain-monotonicity wrapper for `libsignal_cli_handshake::decrypt_prekey` over any
`hops.decPrekeyDom` refining `handshakeDecPrekeyDom`, parameterized over `htry`. -/
theorem handshake_decrypt_prekey_of_try_dom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps) (abortEnv : SepProp) {abortPre : SepProp}
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac) (tree : FsTree)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (htry : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
        mT sT sNm sDv rNm rDv tp pA sA,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretP stateP senderP receiverP
          smP nextP dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA))
    (hdom : ∀ ent pm0 rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp,
      hops.decPrekeyDom ent pm0 rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp →
      handshakeDecPrekeyDom F K pops sops ent pm0 rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp)
    (heval : hops.decPrekeyEval = handshakeDecPrekeyEval F K pops sops := by rfl)
    (hphys : handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ hops.hrmPhys pm.serialized.length := by omega)
    (hslots : handshakeDecPrekeySlots pops sops pm.serialized.length ≤ hops.hrmSlots pm.serialized.length := by omega)
    (hstack : handshakeDecPrekeyStack m pops sops ≤ hops.hrmStack := by omega)
    (habort : ∃ R, abortEnv ∗ fsTreeOwn .full tree ⊢ abortPre ∗ R := by
      first | exact ⟨fsTreeOwn .full tree, Entails.rfl⟩ | exact ⟨emp, by sep_perm⟩)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m hops abortEnv
        sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape dqSp tree pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) := by
  let hops' : CliHrmModelOps := { hops with decPrekeyDom := handshakeDecPrekeyDom F K pops sops }
  have hok := handshake_decrypt_prekey_of_try_ok m hpool F K pops sops hops' abortEnv
    sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
    dqCt dqR dqL dqSpk dqFs dqTape dqSp tree pm innerAddrs rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail
    hpl hctx hm hproto hs htry rfl heval hphys hslots hstack habort hmlkem
  refine AbiCallOk.conseq (by dsimp only [handshakeDecryptPrekeySpec, hops']; exact Nat.le_refl _)
    (fun rb => ?_) (fun _ _ => by dsimp only [handshakeDecryptPrekeySpec, hops']; exact Entails.rfl) hok
  dsimp only [handshakeDecryptPrekeySpec, hops']
  refine pure_sepConj_elim_left fun h => ?_
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32,
    hdom_in, hpa_in, hsa_in⟩
  exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32,
    hdom _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdom_in, hpa_in, hsa_in⟩ Entails.rfl

/-- End-to-end AAPCS64 contract for `libsignal_cli_handshake::decrypt_prekey` at `handshakeDecPrekeyDom`. -/
theorem handshake_decrypt_prekey_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps) (abortEnv : SepProp) {abortPre : SepProp}
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac) (tree : FsTree)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (htryCtx : ctx ⊢ CliTryDecryptCodeCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hdom : hops.decPrekeyDom = handshakeDecPrekeyDom F K pops sops := by rfl)
    (heval : hops.decPrekeyEval = handshakeDecPrekeyEval F K pops sops := by rfl)
    (hphys : handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ hops.hrmPhys pm.serialized.length := by omega)
    (hslots : handshakeDecPrekeySlots pops sops pm.serialized.length ≤ hops.hrmSlots pm.serialized.length := by omega)
    (hstack : handshakeDecPrekeyStack m pops sops ≤ hops.hrmStack := by omega)
    (habort : ∃ R, abortEnv ∗ fsTreeOwn .full tree ⊢ abortPre ∗ R := by
      first | exact ⟨fsTreeOwn .full tree, Entails.rfl⟩ | exact ⟨emp, by sep_perm⟩)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial)
    (htry : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
        mT sT sNm sDv rNm rDv tp pA sA,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretP stateP senderP receiverP
          smP nextP dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA) :=
      fun sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
          mT sT sNm sDv rNm rDv tp pA sA =>
        try_decrypt_with_state_of_sdeps m F K pops sops abortPre hpl hndef_mc hctx htryCtx hm hproto hs
          sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
          mT sT sNm sDv rNm rDv tp pA sA hevict hcommit hmlkem) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m hops abortEnv
        sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape dqSp tree pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) :=
  handshake_decrypt_prekey_of_try_ok m hpool F K pops sops hops abortEnv
    sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
    dqCt dqR dqL dqSpk dqFs dqTape dqSp tree pm innerAddrs rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail
    hpl hctx hm hproto hs htry hdom heval hphys hslots hstack habort hmlkem

/-- Domain-monotonicity wrapper for `libsignal_cli_handshake::decrypt_prekey` over any
`hops.decPrekeyDom` refining `handshakeDecPrekeyDom`. -/
theorem handshake_decrypt_prekey_of_dom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps) (abortEnv : SepProp) {abortPre : SepProp}
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac) (tree : FsTree)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (htryCtx : ctx ⊢ CliTryDecryptCodeCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hdom : ∀ ent pm0 rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp,
      hops.decPrekeyDom ent pm0 rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp →
      handshakeDecPrekeyDom F K pops sops ent pm0 rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp)
    (heval : hops.decPrekeyEval = handshakeDecPrekeyEval F K pops sops := by rfl)
    (hphys : handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ hops.hrmPhys pm.serialized.length := by omega)
    (hslots : handshakeDecPrekeySlots pops sops pm.serialized.length ≤ hops.hrmSlots pm.serialized.length := by omega)
    (hstack : handshakeDecPrekeyStack m pops sops ≤ hops.hrmStack := by omega)
    (habort : ∃ R, abortEnv ∗ fsTreeOwn .full tree ⊢ abortPre ∗ R := by
      first | exact ⟨fsTreeOwn .full tree, Entails.rfl⟩ | exact ⟨emp, by sep_perm⟩)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial)
    (htry : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
        mT sT sNm sDv rNm rDv tp pA sA,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretP stateP senderP receiverP
          smP nextP dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA) :=
      fun sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
          mT sT sNm sDv rNm rDv tp pA sA =>
        try_decrypt_with_state_of_sdeps m F K pops sops abortPre hpl hndef_mc hctx htryCtx hm hproto hs
          sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
          mT sT sNm sDv rNm rDv tp pA sA hevict hcommit hmlkem) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m hops abortEnv
        sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape dqSp tree pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) :=
  handshake_decrypt_prekey_of_try_dom_ok m hpool F K pops sops hops abortEnv
    sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
    dqCt dqR dqL dqSpk dqFs dqTape dqSp tree pm innerAddrs rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail
    hpl hctx hm hproto hs htry hdom heval hphys hslots hstack habort hmlkem

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey
