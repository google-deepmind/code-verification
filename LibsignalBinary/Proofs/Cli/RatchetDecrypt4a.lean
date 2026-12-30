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
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallClonePool1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt3a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt4
import LibsignalBinary.Proofs.Cli.RatchetDecrypt3
import GeneratedLean.CliAtoms
import GeneratedLean.VDec.CliV5RatchetDecryptDecomp
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `libsignal_cli_ratchet::decrypt_signal` Load Copy/Drop, `SessionNotFound`, & Loaded Dispatch (`Cli.RatchetDecrypt4a`)

ProofLib V5 proof of `DecSignalPost`, `dec_load_copy_and_drop_b6_v5`,
`dec_session_not_found_b21_v5`, `dec_try_and_tail_b50_v5`, and `dec_loaded_some_b10_v5`
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetDecrypt4a

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (Dfrac Entails SepPersistent SepProp emp emp_sepConj fsTreeOwn ptsTo ptsToU128 ptsToU32
  ptsToU64 ptsToU8 ptsToUninit ptsTo_append pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_assoc sepConj_comm sepConj_emp sepConj_elim_left sepConj_elim_right sepConj_mono_left
  sepConj_mono_right sepExists_elim sepExists_intro sepImp_intro sepImp_mp
  stackFrame_ptsTo_to_uninit_len bupd_intro bupd_mono bupd_frame_r bupd_sepConj)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (AllocaId Val)
open ProofLib.Arm64.V4 (arm64V4Arch)
open ProofLib.Arm64.V5 (aapcs64GprVals)
open CryptoGames.LibsignalSession (IdentityKey ShaCompress SignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments listNatSum ptsToUninit_eq_segments)
open LibsignalBinary.Proofs.Protocol.DefsLayout (OptBoxSliceOwn OptSessionStructureOwn
  ProtocolAddressOwn ProtoSessionData PublicKeyAt RustBoxSliceOwn RustVecU8Own RustVecU8SliceOwn
  RustVecVecU8Own SessionStructureOwn SignalMessageOwn SignalProtocolErrorAnyOwn
  resultOkNeg2Word vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliRatchetDecryptLoadedCtx CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn CliAddressRef DirOwn
  PollReadyVecResultOwn addressTextBytes CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (BoxedFuture24AddrOwn DirValidRead
  DynFutureVtableLoaded cliDropGlueGetIdentityClosureAtom dirUpsert evalPeerIdentity
  identitiesDirBytes loadSessionFutVtAtom noopRetSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS)
open LibsignalBinary.Proofs.Cli.RatchetDefs (SessionStructureCloneBounded
  amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost
  evalTryDecryptWithState mallocPhysCost_le_linear mallocSlotsCost_le_const)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (memcpy_in_rd ptsToU64_pair_eq pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (dealloc_no_refund_in_hrm_ctx freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (IsVecCapWord relocHead_vecU8)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (spe_sessionNotFound_some_own stringCloneVecSpec
  string_clone_vec_ok)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt4 (cliAddressOwn_as_ref)
open LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 (TryDecryptWithStateBounded
  cliAddressOwn_as_protocolAddr evalTryDecryptWithStateGen evalTryDecryptWithStateGen_whisper_eq
  evalTryDecryptWithState_ok_trExtract tryDecryptPhysCost tryDecryptSlotsCost
  tryDecryptStackNeed tryDecryptWithStateSpec)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt1 (RatchetSmallPool ptsToU32_pair_u64
  sepImp_mp_swap split_ptsTo_word32)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt2 (CloneScratchUninit DecArgSlots DecClosureEnv
  DecWakerCtx RdEnv RdHab ab0_align8 ab0_bound ab0_ne_zero ab_add dec_inline_session_clone_v5
  rdEnvCtx rdMcs rdRegsOfGprs rdRegsOfSret rdSymAddr rdWpBlock rdWpOps rd_bupd_elim rd_envs_rhs
  rd_materialize_post rd_wpBlock_elimBupd_of_pures_load
  rd_wp_abi_0 rd_wp_abi_1 rd_wp_abi_sret rd_wp_ind_1 rd_wp_ind_2 rd_wp_ind_sret
  instRdElimUninitWpOpsCall)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3a (DecSpeVecOwn DecSpillSlots Words36At
  bupd_forget_decArgSlots bupd_forget_decWakerCtx bupd_pair bupd_u32_to_uninit bupd_u64_to_uninit
  bupd_u8_to_uninit bupd_u128_to_uninit bvInsertBits_8_24_lsr8 ctx_extract dec_exit_b373_v5
  dec_fail_from_b60_v5 dec_try_err_b262_v5 dec_ver_mismatch_b56_v5 peek_speAny_word0
  ptsTo_eq_words36 rd_ipm_ite_false rd_ipm_ite_true)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3 (dec_store_tail_from_b51_v5)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_125Atom)
open GeneratedLean.VDec.CliV5RatchetDecryptDecomp (cliRatchetDecrypt_l1 cliRatchetDecrypt_hints)

local macro "rd_br_true" t:tacticSeq : tactic => `(tactic| (apply rd_ipm_ite_true; · $t))
local macro "rd_br_false" t:tacticSeq : tactic => `(tactic| (apply rd_ipm_ite_false; · $t))
local macro "v5_ipm_do_pers" t:tactic : tactic =>
  `(tactic| v5_ipm_do ((try refine Entails.trans (sepConj_mono_left _ (AtomSep.pers_elim _)) ?_); $t))
local macro "v5_ipm_steps_pers" : tactic =>
  `(tactic| (v5_ipm_do ((try refine Entails.trans (sepConj_mono_left _ (AtomSep.pers_elim _)) ?_); prog_steps_block); try (v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term))))

/-! ## 1. Postcondition Bundle, Evaluation Helpers, & Pure Peek/Pack Lemmas -/

@[expose] def DecSignalPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64)
    (dqSm dqR dqL dqFs dqTape : Dfrac) (tree : FsTree)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (paOrig saOrig : Nat)
    (res : HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges)) : SepProp :=
  match res with
  | .panic => ⌜False⌝
  | .err =>
    ∃ₛ (pa sa : Nat) (c1 c2 c3 : DirChanges) (np' : BitVec 64) (tp' : List (BitVec 8)),
      ⌜paOrig ≤ pa ∧ saOrig ≤ sa⌝ ∗
      PollReadyVecResultOwn m.Block sretPtr none ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 .full c1 ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
      CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa sa
  | .ok (pt, c1, c2, c3) =>
    ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
      ⌜paOrig ≤ pa ∧ saOrig ≤ sa⌝ ∗
      PollReadyVecResultOwn m.Block sretPtr (some pt) ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 .full c1 ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
      CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa sa

@[expose] def ratchetDecAfterTryEval (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (rName : List (BitVec 8)) (rDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges)
    (tryRes : HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey)) :
    HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges) :=
  match tryRes with
  | .panic => .panic
  | .err => .err
  | .ok (pt, sd'', remoteIk) =>
    match evalPeerIdentity entries chIdPeers rName with
    | none => .err
    | some peerOpt =>
      let trusted := match peerOpt with | none => true | some known => known == remoteIk
      if !trusted then .err
      else match sops.sessEnc [] (some sd'') with
        | none => .err
        | some serBs =>
          .ok (pt, chIdOwn, dirUpsert chIdPeers rName remoteIk.publicKey.serialize,
               dirUpsert chSess (addressTextBytes rName rDev) serBs)

@[expose] def ratchetDecLoadedEval (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (sm : SignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8))
    (curr : Option ProtoSessionData) :
    HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges) :=
  match curr with
  | none => .err
  | some sd =>
    let sessVer := if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion
    if sessVer != sm.messageVersion.zeroExtend 32 then .err
    else ratchetDecAfterTryEval sops entries rName rDev chIdOwn chIdPeers chSess
      (evalTryDecryptWithState F K pops sd sm rName rDev lName lDev tape)

private theorem ratchetDecAfterTryEval_isPanic (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (rName : List (BitVec 8)) (rDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges)
    (tryRes : HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey)) :
    (ratchetDecAfterTryEval sops entries rName rDev chIdOwn chIdPeers chSess tryRes).isPanic =
      tryRes.isPanic := by
  cases tryRes with
  | panic => rfl
  | err => rfl
  | ok v =>
    rcases v with ⟨_, _, _⟩; dsimp only [ratchetDecAfterTryEval]
    cases evalPeerIdentity entries chIdPeers rName with
    | none => rfl
    | some po =>
      dsimp only; cases (!(match po with | none => true | some known => known == _)) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> (try rfl); cases sops.sessEnc [] _ <;> rfl

private theorem signalMessage_peek_ver (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (sm : SignalMessage) (addrs : Option (List (BitVec 8))) :
    SignalMessageOwn block ptr dq sm addrs ⊢
      ⌜ptr.toNat + 120 ≤ 2 ^ 64⌝ ∗ ptsToU8 (ptr + 0x70#64) dq sm.messageVersion ∗
      (ptsToU8 (ptr + 0x70#64) dq sm.messageVersion -∗ SignalMessageOwn block ptr dq sm addrs) := by
  unfold SignalMessageOwn; refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨hbnd, hpad⟩ => ?_
  rw [pure_eq_emp hbnd, emp_sepConj]
  let Rest := RustVecU8Own block ptr dq sm.pqRatchet ∗
    RustBoxSliceOwn block (ptr + 0x18#64) dq sm.ciphertext ∗ RustBoxSliceOwn block (ptr + 0x28#64) dq sm.serialized ∗
    PublicKeyAt (ptr + 0x38#64) dq sm.senderRatchetKey ∗ OptBoxSliceOwn block (ptr + 0x58#64) dq addrs ∗
    ptsToU32 (ptr + 0x68#64) dq sm.counter ∗ ptsToU32 (ptr + 0x6c#64) dq sm.previousCounter ∗ ptsTo (ptr + 0x71#64) dq pad
  refine Entails.trans (by dsimp only [Rest]; sep_perm : _ ⊢ ptsToU8 (ptr + 0x70#64) dq sm.messageVersion ∗ Rest)
    (sepConj_mono_right _ (sepImp_intro ?_))
  dsimp only [Rest]; refine Entails.trans ?_ (sepExists_intro _ pad)
  rw [pure_eq_emp ⟨hbnd, hpad⟩, emp_sepConj]; sep_perm

theorem split_u64_zero_u32_pair (p : BitVec 64) :
    ptsToU64 p .full 0#64 = (ptsToU32 p .full 0#32 ∗ ptsToU32 (p + 4#64) .full 0#32) :=
  (ptsToU32_pair_u64 p 0#64).symm

private theorem isVecCapWord_ne_neg123 {w : BitVec 64} (hw : IsVecCapWord w) :
    w ≠ (-3#64 : BitVec 64) ∧ w ≠ resultOkNeg2Word ∧ w + 1#64 ≠ 0#64 := by
  rcases hw with ⟨hne1, hne2, hne3⟩; refine ⟨hne3, hne2, fun h1 => hne1 ?_⟩
  dsimp only [vecNoneNicheWord]; bv_omega

private theorem pack_empty_vecVec_from_parts (block : BitVec 64 → Nat → SepProp)
    (p prevBuf : BitVec 64) (prevCap : Nat)
    (hp24 : p.toNat + 24 ≤ 2 ^ 64) (hpv_lt : prevCap < 2 ^ 63) (hpv_24 : 24 * prevCap < 2 ^ 63)
    (hpv_ne : prevBuf ≠ 0#64) (hpv_al : prevBuf.toNat % 8 = 0)
    (hpv_bnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64) :
    (ptsToU64 p .full (BitVec.ofNat 64 prevCap) ∗ ptsToU64 (p + 8#64) .full prevBuf ∗
      ptsToU32 (p + 16#64) .full 0#32 ∗ ptsToU32 (p + 20#64) .full 0#32 ∗
      (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ block prevBuf (24 * prevCap))) ⊢
      RustVecVecU8Own block p .full [] := by
  have hlen0 : (ptsToU32 (p + 16#64) .full 0#32 ∗ ptsToU32 (p + 20#64) .full 0#32) =
      ptsToU64 (p + 16#64) .full 0#64 := by
    rw [show p + 20#64 = (p + 16#64) + 4#64 by bv_omega, ← split_u64_zero_u32_pair (p + 16#64)]
  dsimp only [RustVecVecU8Own, RustVecU8SliceOwn]
  refine Entails.trans ?_ (sepExists_intro _ prevCap); refine Entails.trans ?_ (sepExists_intro _ prevBuf)
  rw [pure_eq_emp ⟨hp24, Nat.zero_le _, hpv_lt, hpv_24, hpv_ne, hpv_al, hpv_bnd⟩, emp_sepConj]
  simp only [List.length_nil, Nat.sub_zero, Nat.mul_zero, BitVec.add_zero]
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToU32 (p + 16#64) .full 0#32 ∗ ptsToU32 (p + 20#64) .full 0#32) ∗ _) ?_
  rw [hlen0]
  by_cases hc0 : prevCap = 0 <;> simp only [hc0, ↓reduceIte, emp_sepConj] <;> sep_perm

private theorem optSessionStructure_some_eq (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    OptSessionStructureOwn block p dq (some sd) = SessionStructureOwn block p dq sd := rfl

private theorem bupd_forget_boxed24Addr (block : BitVec 64 → Nat → SepProp)
    (futPtr sessPtr remotePtr : BitVec 64) (b : BitVec 8) :
    BoxedFuture24AddrOwn block futPtr sessPtr remotePtr b ⊢
      |==> (⌜futPtr ≠ 0#64⌝ ∗ ptsToUninit futPtr 24 ∗ block futPtr 24) := by
  dsimp only [BoxedFuture24AddrOwn]
  refine pure_sepConj_elim_left fun ⟨hne, _, _⟩ => ?_
  have hm := ptsToUninit_eq_segments (base := futPtr) [8, 8, 1, 7] (by decide)
  dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (bupd_pair (bupd_u64_to_uninit futPtr sessPtr)
    (bupd_pair (bupd_u64_to_uninit (futPtr + 8#64) remotePtr)
      (bupd_pair (bupd_u8_to_uninit (futPtr + 16#64) b) (bupd_intro (ptsToUninit (futPtr + 17#64) 7))))))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
  rw [pure_eq_emp hne, emp_sepConj, hm]; sep_perm

private theorem bupd_forget_words36 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 36) :
    Words36At p bs ⊢ |==> ptsToUninit p 36 := by
  rw [← ptsTo_eq_words36 p hl]; exact stackFrame_ptsTo_to_uninit_len hl

private theorem rdSymAddr_6 (pl : LinkPlacement) :
    rdSymAddr pl 6 = pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_125Atom.id := by
  dsimp only [rdSymAddr, cliRatchetDecrypt_hints, List.find?]
  simp only [Nat.reduceBEq, beq_self_eq_true]
  exact AtomSep.ObjLink.LinkPlacement.resolveTarget_atom_zero _ _

/-! ## 2. `ElimBupd` / `ElimUninit` Instances & Post Helpers -/

section
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}

local instance rd_elimBupd_blk8 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 8 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.const .w64 8#64, []), (.bin .add .w64, [3, 0])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk11 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 11 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 1152, [])] .w128 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk12 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 12 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 264, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk10 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 10 args) := by
  refine ⟨?_⟩
  let A := ProofLib.Core.V5.progArch arm64V4Arch .erased ProofLib.Core.V5.MidProg.empty
    (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o)
  have hEq : rdWpBlock pl ctx m pops sops ab retPost tailPost 10 args =
      ProofLib.V4.wpBlockStep A .erased (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 }
        cliRatchetDecrypt_l1 ab retPost tailPost (fun o _ => onExit o)
        (rdWpBlock pl ctx m pops sops ab retPost tailPost) 10 args :=
    ProofLib.V4.wpBlockTerm_eq_step A .erased (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 }
      cliRatchetDecrypt_l1 ab retPost tailPost (fun o _ => onExit o) 10 args
  change (|==> rdWpBlock pl ctx m pops sops ab retPost tailPost 10 args) ⊢ _
  rw [hEq]; dsimp only [ProofLib.V4.wpBlockStep, cliRatchetDecrypt_l1, List.getElem?_cons_zero, List.getElem?_cons_succ]
  have hLeak : A.emitLeak .erased (.blockEntry 10) = emp := rfl
  rw [hLeak]; change (|==> (emp ∗ _)) ⊢ emp ∗ _; rw [emp_sepConj]
  dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpOp, ProofLib.V4.wpTerm]
  have hLeakAll : ∀ ev, A.emitLeak .erased ev = emp := fun _ => rfl
  simp only [ProofLib.V4.BinOp.isDiv, Bool.false_eq_true, ↓reduceIte, hLeakAll]
  change (|==> (emp ∗ _)) ⊢ emp ∗ _; rw [emp_sepConj]
  split
  · exact rd_elimBupd_blk12.elim_bupd
  · exact rd_elimBupd_blk11.elim_bupd

local instance rd_elimBupd_blk14 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 14 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 360, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk50 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 50 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 1488, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk51 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 51 args) :=
  rd_wpBlock_elimBupd_of_pures_load
    [(.symAddr 9 0, []), (.const .w64 18446744073709547520#64, []), (.bin .and .w64, [1, 0]),
     (.allocaAddr 0 192, []), (.symAddr 9 0, []), (.const .w64 4095#64, []),
     (.bin .and .w64, [1, 0]), (.bin .add .w64, [4, 0])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk56 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 56 args) :=
  ⟨ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (fuel := 16) (by decide +kernel)⟩

local instance rd_elimBupd_blk60 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 60 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 336, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk373 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 373 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 1440, [])] .w128 0 _ (by rfl) (by rfl)

theorem decSignalPost_err
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr np' : BitVec 64}
    {dqSm dqR dqL dqFs dqTape : Dfrac} {tree : FsTree}
    {sm : SignalMessage} {smAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {c1 c2 c3 : DirChanges} {tp' : List (BitVec 8)} {paOrig saOrig pa sa : Nat}
    {res : HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges)}
    (herr : res = .err) (hpa : paOrig ≤ pa) (hsa : saOrig ≤ sa) :
    PollReadyVecResultOwn m.Block sretPtr none ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 .full c1 ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
      CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa sa ⊢
      DecSignalPost m sretPtr smPtr remotePtr localPtr sessPtr idPtr
        dqSm dqR dqL dqFs dqTape tree sm smAddrs rName rDev lName lDev paOrig saOrig res := by
  dsimp only [DecSignalPost]; rw [herr]; dsimp only
  refine Entails.trans ?_ (sepExists_intro _ pa); refine Entails.trans ?_ (sepExists_intro _ sa)
  refine Entails.trans ?_ (sepExists_intro _ c1); refine Entails.trans ?_ (sepExists_intro _ c2)
  refine Entails.trans ?_ (sepExists_intro _ c3); refine Entails.trans ?_ (sepExists_intro _ np')
  refine Entails.trans ?_ (sepExists_intro _ tp')
  rw [pure_eq_emp ⟨hpa, hsa⟩, emp_sepConj]; sep_perm

private theorem decSignalPost_ok
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr np' : BitVec 64}
    {dqSm dqR dqL dqFs dqTape : Dfrac} {tree : FsTree}
    {sm : SignalMessage} {smAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {pt : List (BitVec 8)} {c1 c2 c3 : DirChanges} {tp' : List (BitVec 8)} {paOrig saOrig pa sa : Nat}
    {res : HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges)}
    (hok : res = .ok (pt, c1, c2, c3)) (hpa : paOrig ≤ pa) (hsa : saOrig ≤ sa) :
    PollReadyVecResultOwn m.Block sretPtr (some pt) ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 .full c1 ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
      CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa sa ⊢
      DecSignalPost m sretPtr smPtr remotePtr localPtr sessPtr idPtr
        dqSm dqR dqL dqFs dqTape tree sm smAddrs rName rDev lName lDev paOrig saOrig res := by
  dsimp only [DecSignalPost]; rw [hok]; dsimp only
  refine Entails.trans ?_ (sepExists_intro _ pa); refine Entails.trans ?_ (sepExists_intro _ sa)
  refine Entails.trans ?_ (sepExists_intro _ np'); refine Entails.trans ?_ (sepExists_intro _ tp')
  rw [pure_eq_emp ⟨hpa, hsa⟩, emp_sepConj]; sep_perm

private theorem dec_restore_remote_err
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr np' : BitVec 64}
    {dqSm dqR dqL dqFs dqTape : Dfrac} {tree : FsTree}
    {sm : SignalMessage} {smAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {c1 c2 c3 : DirChanges} {tp' : List (BitVec 8)} {paOrig saOrig pa2 sa2 : Nat}
    {res : HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges)}
    (herr : res = .err) (hpa2 : paOrig ≤ pa2) (hsa2 : saOrig ≤ sa2) :
    PollReadyVecResultOwn m.Block sretPtr none ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
      DirOwn m.Block idPtr 1#64 0 .full c1 ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2 ∗
      (CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev) ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ⊢
      DecSignalPost m sretPtr smPtr remotePtr localPtr sessPtr idPtr
        dqSm dqR dqL dqFs dqTape tree sm smAddrs rName rDev lName lDev paOrig saOrig res := by
  let rest := PollReadyVecResultOwn m.Block sretPtr none ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
    CliAddressOwn m.Block localPtr dqL lName lDev ∗ DirOwn m.Block idPtr 1#64 0 .full c1 ∗
    DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
    DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
    CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2
  refine Entails.trans (by dsimp only [rest]; sep_perm : _ ⊢
    (CliAddressRef m.Block remotePtr dqR rName rDev ∗
      (CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev)) ∗ rest) ?_
  exact Entails.trans (sepConj_mono_left rest (sepImp_mp_swap _ _))
    (Entails.trans (by dsimp only [rest]; sep_perm)
      (decSignalPost_err (c1 := c1) (c2 := c2) (c3 := c3) (np' := np') (tp' := tp') herr hpa2 hsa2))

/-! ## 3. Shared `load_session` Copy & Future Drop (`b6 -> b7? -> b8 -> b9 -> b10`) -/

set_option maxHeartbeats 400000 in
/-- Copies the 36+312 byte `load_session` poll payload out of `[1552..1920]` into `[840..1188]`,
runs the optional drop glue and `dealloc(futPtr, 24, 8)`, and reclaims `[752..768]` and `[1552..1920]`,
handing off at `b10`. -/
theorem dec_load_copy_and_drop_b6_v5 {F : ShaCompress} {K : MlKem} {abortEnv abortPre : SepProp}
    (E : RdEnv (ctx := ctx) m F K pops sops abortEnv abortPre)
    {sp0 futPtr sessPtr remotePtr sretPtr fp w610 w618 : BitVec 64} {w620 : BitVec 32}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {pa sa : Nat} {mid36 tail312 : List (BitVec 8)} {Frame : SepProp}
    (hab : RdHab sp0 ab) (hmid : mid36.length = 36) (htl : tail312.length = 312)
    (hk : (ctx ∗ ptsToUninit (ab 0 + 752#64) 16 ∗ ptsToUninit (ab 0 + 800#64) 40 ∗
        ptsTo (ab 0 + 840#64) .full tail312 ∗ Words36At (ab 0 + 1152#64) mid36 ∗
        ptsToUninit (ab 0 + 1188#64) 364 ∗ ptsToUninit (ab 0 + 1552#64) 368 ∗
        m.Heap pa sa ∗ Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 10
        [.int .w64 w610, .int .w64 sretPtr, .int .w64 fp, .int .w64 (w620.zeroExtend 64),
         .int .w64 (pl.atomAddr loadSessionFutVtAtom.id), .int .w64 (ab 0 + 1552#64), .int .w64 w618]) :
    (ctx ∗ ptsToU64 (ab 0 + 752#64) .full futPtr ∗
      ptsToU64 (ab 0 + 760#64) .full (pl.atomAddr loadSessionFutVtAtom.id) ∗
      ptsToUninit (ab 0 + 800#64) 752 ∗
      ptsToU64 (ab 0 + 1552#64) .full w610 ∗ ptsToU64 (ab 0 + 1560#64) .full w618 ∗
      ptsToU32 (ab 0 + 1568#64) .full w620 ∗ Words36At (ab 0 + 1572#64) mid36 ∗
      ptsTo (ab 0 + 1608#64) .full tail312 ∗
      BoxedFuture24AddrOwn m.Block futPtr sessPtr remotePtr 1#8 ∗ m.Heap pa sa ∗ Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 6
        [.int .w64 (ab 0 + 1552#64), .int .w64 w610, .int .w64 sretPtr, .int .w64 fp] := by
  have hsp800 := ptsToUninit_eq_segments (base := ab 0 + 800#64) [40, 312, 16, 16, 4, 364] (by decide)
  dsimp only [UninitSegments, listNatSum] at hsp800
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp800
  rw [hsp800]; dsimp only [Words36At]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  ipm enter as [hctxP, h752, h760, hu800, hu840, hu1152, hu1168, hu1184, hu1188,
    h1552, h1560, h1568, h1572, h1588, h1604, h1608, hbf, hhp, hfr]
  ipm have [hctxP, hvt] consuming [hctxP] by ctx_extract E.hs.vt_load_session
  ipm have [_, hlfDrop, hlfSz, hlfAl, hlfPoll] consuming [hvt] by
    Entails.of_eq (show DynFutureVtableLoaded pl loadSessionFutVtAtom _ 24 = _ from rfl)
  ipm have h1572 consuming [h1572] by
    Entails.of_eq (by rw [ab_add (ab 0) (a := 1552) (b := 20) (c := 1572) rfl] :
      ptsToU128 (ab 0 + 1572#64) .full _ = ptsToU128 (ab 0 + 1552#64 + 20#64) .full _)
  ipm have h1588 consuming [h1588] by
    Entails.of_eq (by rw [ab_add (ab 0) (a := 1552) (b := 36) (c := 1588) rfl] :
      ptsToU128 (ab 0 + 1588#64) .full _ = ptsToU128 (ab 0 + 1552#64 + 36#64) .full _)
  ipm have h1608 consuming [h1608] by
    Entails.of_eq (by rw [ab_add (ab 0) (a := 1552) (b := 56) (c := 1608) rfl] :
      ptsTo (ab 0 + 1608#64) .full tail312 = ptsTo (ab 0 + 1552#64 + 56#64) .full tail312)
  -- `b6` before `memcpy`: loads `[1604]`, `[1568]`, `[1552+20]`, `[1552+36]`, `[1560]`, stores `[1152..1188]`
  v5_ipm_do (prog_enter; repeat (first | prog_pure | prog_load | prog_store))
  rd_exec 2, 5, 3, 1, (memcpy_in_rd .full tail312 E.hpl E.hctx),
      memcpyUninitSpec, [hu840, h1608] by
    ipm goal split left []; · ipm goal pure; exact ⟨by rw [htl]; rfl, ab0_bound hab 840 312 (by decide), ab0_bound hab 1608 312 (by decide)⟩
    ipm frame
  ipm intro _mret
  ipm intro [h840, h1608']
  -- Finish `b6`: load `[760]`, `[752]`, `vt[0]`, branch `dropFn == 0` -> `b8` | `b7`
  v5_ipm_do_pers (repeat (first | prog_pure | prog_load))
  v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
  have hb8 : (ctx ∗ ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 8#64) .discarded 24#64 ∗
      ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 16#64) .discarded 8#64 ∗
      BoxedFuture24AddrOwn m.Block futPtr sessPtr remotePtr 1#8 ∗
      ptsToU64 (ab 0 + 752#64) .full futPtr ∗
      ptsToU64 (ab 0 + 760#64) .full (pl.atomAddr loadSessionFutVtAtom.id) ∗
      ptsToUninit (ab 0 + 800#64) 40 ∗ ptsTo (ab 0 + 840#64) .full tail312 ∗
      ptsTo (ab 0 + 1152#64) .full (leBytes128 (word128OfBytesLE mid36 0)) ∗
      ptsTo (ab 0 + 1168#64) .full (leBytes128 (word128OfBytesLE (mid36.drop 16) 0)) ∗
      ptsTo (ab 0 + 1184#64) .full (leBytes32 (word32OfBytesLE (mid36.drop 32) 0)) ∗
      ptsToUninit (ab 0 + 1188#64) 364 ∗
      ptsToU64 (ab 0 + 1552#64) .full w610 ∗ ptsToU64 (ab 0 + 1560#64) .full w618 ∗
      ptsToU32 (ab 0 + 1568#64) .full w620 ∗
      ptsToU128 (ab 0 + 1552#64 + 20#64) .full (word128OfBytesLE mid36 0) ∗
      ptsToU128 (ab 0 + 1552#64 + 36#64) .full (word128OfBytesLE (mid36.drop 16) 0) ∗
      ptsToU32 (ab 0 + 1604#64) .full (word32OfBytesLE (mid36.drop 32) 0) ∗
      ptsTo (ab 0 + 1552#64 + 56#64) .full tail312 ∗
      m.Heap pa sa ∗ Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 8
        [.int .w64 futPtr, .int .w64 w610, .int .w64 sretPtr, .int .w64 fp,
         .int .w64 (w620.zeroExtend 64), .int .w64 (pl.atomAddr loadSessionFutVtAtom.id),
         .int .w64 (ab 0 + 1552#64), .int .w64 w618] := by
    refine Entails.trans ?_ rd_bupd_elim
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (bupd_forget_boxed24Addr m.Block futPtr sessPtr remotePtr 1#8))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
    ipm enter as [[pure hfutNe, hfutU, hfutBlk], hctxP', hlfSz', hlfAl', h752', h760', hu800', h840',
      h1152', h1168', h1184', hu1188', h1552', h1560', h1568', h1572', h1588', h1604', h1608'', hhp', hfr']
    -- `b8` (`size = 24 ≠ 0` -> `b9`) + `b9` (`dealloc [futPtr, 24, 8]` -> `b10`)
    v5_ipm_steps_pers
    v5_ipm_do_pers (prog_enter; repeat (first | prog_pure | prog_load))
    rd_exec 1, 4, 3, 0, (dealloc_no_refund_in_hrm_ctx m futPtr 24 pa sa E.hpl E.hs.runtimeCtx E.hm),
        freeBlockNoRefundSpec, [hfutU, hfutBlk, hhp'] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, hfutNe⟩
      ipm frame
    ipm intro hhp1
    v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
    ipm exit
    refine Entails.trans (sepConj_mono_left _ (AtomSep.pers_elim _)) ?_
    rw [emp_sepConj]
    have hforg : (ptsToU64 (ab 0 + 752#64) .full futPtr ∗
        ptsToU64 (ab 0 + 760#64) .full (pl.atomAddr loadSessionFutVtAtom.id) ∗
        ptsToU64 (ab 0 + 1552#64) .full w610 ∗ ptsToU64 (ab 0 + 1560#64) .full w618 ∗
        ptsToU32 (ab 0 + 1568#64) .full w620 ∗
        ptsToU128 (ab 0 + 1552#64 + 20#64) .full (word128OfBytesLE mid36 0) ∗
        ptsToU128 (ab 0 + 1552#64 + 36#64) .full (word128OfBytesLE (mid36.drop 16) 0) ∗
        ptsToU32 (ab 0 + 1604#64) .full (word32OfBytesLE (mid36.drop 32) 0) ∗
        ptsTo (ab 0 + 1552#64 + 56#64) .full tail312) ⊢
        |==> (ptsToUninit (ab 0 + 752#64) 16 ∗ ptsToUninit (ab 0 + 1552#64) 368) := by
      have hm752 := ptsToUninit_eq_segments (base := ab 0 + 752#64) [8, 8] (by decide)
      have hm1552 := ptsToUninit_eq_segments (base := ab 0 + 1552#64) [8, 8, 4, 36, 312] (by decide)
      dsimp only [UninitSegments, listNatSum] at hm752 hm1552
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm752 hm1552
      have hw1572 : (ptsToU128 (ab 0 + 1552#64 + 20#64) .full (word128OfBytesLE mid36 0) ∗
          ptsToU128 (ab 0 + 1552#64 + 36#64) .full (word128OfBytesLE (mid36.drop 16) 0) ∗
          ptsToU32 (ab 0 + 1604#64) .full (word32OfBytesLE (mid36.drop 32) 0)) =
          Words36At (ab 0 + 1572#64) mid36 := by
        dsimp only [Words36At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have h1608eq : ptsTo (ab 0 + 1552#64 + 56#64) .full tail312 = ptsTo (ab 0 + 1608#64) .full tail312 := by
        rw [ab_add (ab 0) (a := 1552) (b := 56) (c := 1608) rfl]
      rw [hm752, hm1552, h1608eq]
      refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToU64 (ab 0 + 752#64) .full futPtr ∗ ptsToU64 (ab 0 + 760#64) .full (pl.atomAddr loadSessionFutVtAtom.id)) ∗
          (ptsToU64 (ab 0 + 1552#64) .full w610 ∗ ptsToU64 (ab 0 + 1560#64) .full w618 ∗
            ptsToU32 (ab 0 + 1568#64) .full w620 ∗
            (ptsToU128 (ab 0 + 1552#64 + 20#64) .full (word128OfBytesLE mid36 0) ∗
              ptsToU128 (ab 0 + 1552#64 + 36#64) .full (word128OfBytesLE (mid36.drop 16) 0) ∗
              ptsToU32 (ab 0 + 1604#64) .full (word32OfBytesLE (mid36.drop 32) 0)) ∗
            ptsTo (ab 0 + 1608#64) .full tail312))) ?_
      rw [hw1572]
      exact bupd_pair (bupd_pair (bupd_u64_to_uninit _ _) (bupd_u64_to_uninit _ _))
        (bupd_pair (bupd_u64_to_uninit _ _) (bupd_pair (bupd_u64_to_uninit _ _)
          (bupd_pair (bupd_u32_to_uninit _ _) (bupd_pair (bupd_forget_words36 (ab 0 + 1572#64) hmid)
            (stackFrame_ptsTo_to_uninit_len htl)))))
    have hw1152 : (ptsTo (ab 0 + 1152#64) .full (leBytes128 (word128OfBytesLE mid36 0)) ∗
        ptsTo (ab 0 + 1168#64) .full (leBytes128 (word128OfBytesLE (mid36.drop 16) 0)) ∗
        ptsTo (ab 0 + 1184#64) .full (leBytes32 (word32OfBytesLE (mid36.drop 32) 0))) =
        Words36At (ab 0 + 1152#64) mid36 := by
      dsimp only [Words36At, ptsToU128, ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans ?_ rd_bupd_elim
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hforg)
      (Entails.trans (bupd_frame_r _ _) (bupd_mono (Entails.trans (by rw [← hw1152]; sep_perm) hk))))
  by_cases hdrop : pl.atomAddr cliDropGlueGetIdentityClosureAtom.id = 0#64
  · rd_br_true (rw [beq_iff_eq]; exact hdrop)
    ipm exit
    refine Entails.trans (sepConj_mono_left _ (Entails.trans (AtomSep.pers_elim _) (by sep_cancel :
      _ ⊢ ctx ∗ ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 8#64) .discarded 24#64 ∗
        ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 16#64) .discarded 8#64))) ?_
    exact Entails.trans (by
      dsimp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128]
      simp only [↓reduceDIte]
      rw [← ab_add (ab 0) (a := 1552) (b := 56) (c := 1608) rfl]; sep_perm) hb8
  · rd_br_false (rw [beq_iff_eq]; exact hdrop)
    v5_ipm_do (prog_enter; repeat prog_pure)
    rd_ind 3, 1, 1, E.hs.fut_drop_noop_ok, noopRetSpec, [] by
      ipm exit; exact sepConj_elim_right _ _
    ipm intro _dret; ipm intro _demp
    v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
    ipm exit
    refine Entails.trans (sepConj_mono_left _ (Entails.trans (AtomSep.pers_elim _) (by sep_cancel :
      _ ⊢ ctx ∗ ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 8#64) .discarded 24#64 ∗
        ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 16#64) .discarded 8#64))) ?_
    exact Entails.trans (by
      dsimp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128]
      simp only [↓reduceDIte]
      rw [← ab_add (ab 0) (a := 1552) (b := 56) (c := 1608) rfl]; sep_perm) hb8

/-! ## 4. `SessionNotFound` Path (`b21 -> b373 -> b401`) -/

set_option maxHeartbeats 400000 in
/-- `b21 -> b373 -> b401`: clones `remote.name` via `String::clone`, constructs the
`SessionNotFound(remote)` SPE, and exits via `dec_exit_b373_v5`. -/
theorem dec_session_not_found_b21_v5 {F : ShaCompress} {K : MlKem} {abortEnv abortPre : SepProp}
    (E : RdEnv (ctx := ctx) m F K pops sops abortEnv abortPre)
    {sp0 sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {dqR : Dfrac} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {pa sa : Nat} {Frame Out : SepProp}
    (hab : RdHab sp0 ab) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0)
    (hrName_le : rName.length ≤ 8180)
    (hpa : mallocPhysCost rName.length ≤ pa) (hsa : mallocSlotsCost rName.length ≤ sa)
    (hret : (|==> (ptsToUninit (ab 0) 3744 ∗ Out)) ⊢ retPost [])
    (hwand : ∀ pa' sa', pa - mallocPhysCost rName.length ≤ pa' → sa - mallocSlotsCost rName.length ≤ sa' →
      PollReadyVecResultOwn m.Block sretPtr none ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
        m.Heap pa' sa' ∗ Frame ⊢ Out) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 192 ∗
      DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
      ptsToUninit (ab 0 + 320#64) 448 ∗ DecWakerCtx (ab 0) pl ∗
      ptsToUninit (ab 0 + 792#64) 2952 ∗
      CliAddressRef m.Block remotePtr dqR rName rDev ∗ m.Heap pa sa ∗ Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 21
        [.int .w64 remotePtr, .int .w64 sretPtr, .int .w64 (ab 0 + 1552#64)] := by
  have hsp792 := ptsToUninit_eq_segments (base := ab 0 + 792#64) [648, 16, 16, 4, 76, 24, 1, 7, 8, 8, 2144] (by decide)
  dsimp only [UninitSegments, listNatSum] at hsp792
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp792
  rw [hsp792]; simp only [sepConj_assoc]
  ipm enter as [hctxP, hsr, hu0, harg, hu320, hwk,
    hu792, hu1440, hu1456, hu1472, hu1476, hu1552, hu1576, hu1577, hu1584, hu1592, hu1600,
    hrem, hhp, hfr]
  v5_ipm_do (prog_enter; repeat prog_pure)
  ipm exit
  refine Entails.trans ?_ (rd_materialize_post (ab 0 + 1577#64) 7)
  refine Entails.trans (by sep_perm) (sepConj_mono_right _ (AtomSep.sepForall_intro fun pad7 => sepImp_intro ?_))
  refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left fun hpad7 => sepImp_intro ?_)
  simp only [sepConj_assoc]
  ipm enter as [_, hctxP, hsr, hu0, harg, hu320, hwk,
    hu792, hu1440, hu1456, hu1472, hu1476, hu1552, hu1576, hu1584, hu1592, hu1600,
    hrem, hhp, hfr, hpad7Pts]
  ipm have [pure hrem32, hremVec, hremDev] consuming [hrem] by
    Entails.of_eq (show CliAddressRef m.Block remotePtr dqR rName rDev = _ from rfl)
  have h1552_al : (ab 0 + 1552#64).toNat % 8 = 0 := ab0_align8 hab 1552 (by decide)
  have h1552_24 : (ab 0 + 1552#64).toNat + 24 ≤ 2 ^ 64 := ab0_bound hab 1552 24 (by decide)
  have hrName_max : rName.length ≤ MAX_MALLOC_REQ := by dsimp only [MAX_MALLOC_REQ]; omega
  rd_sret 5, 8, 1, (string_clone_vec_ok m remotePtr (ab 0 + 1552#64) dqR rName pa sa E.hs.runtime E.hs.runtimeCtx E.hm),
      stringCloneVecSpec, [hremVec, hu1552, hhp] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, hrem_ne, hrem_al, ab0_ne_zero hab 1552 (by decide), h1552_al, h1552_24, hrName_max, hpa, hsa⟩
    ipm frame
  ipm intro ⟨pure pa1, pure sa1, pure hpa1s, hremVec', hclnVec, hhp1⟩
  rcases hpa1s with ⟨hpa1, hsa1⟩
  ipm have ⟨pure wVec, pure bsVec16, pure hvecP, hwVec, hbsVec16, hvecBack⟩ consuming [hclnVec] by
    relocHead_vecU8 m.Block rName (ab 0 + 1552#64) sretPtr (by bv_omega)
  rcases hvecP with ⟨hwVecP, hlVec16⟩
  have h1560_sp : ptsTo (ab 0 + 1552#64 + 8#64) .full bsVec16 =
      (ptsToU32 (ab 0 + 1560#64) .full (word32OfBytesLE bsVec16 0) ∗
        ptsTo (ab 0 + 1564#64) .full (bsVec16.drop 4)) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split_ptsTo_word32 (ab 0 + 1560#64) (n := 12) hlVec16
  ipm have [h1560w, h1564b] consuming [hbsVec16] by Entails.of_eq h1560_sp
  -- Step `b21` up to `[1576]` store (stopping before `[1552+28]` / `[1552+12]` loads)
  v5_ipm_do (prog_pure_n 2; prog_load; prog_pure_n 5; prog_store; prog_pure; prog_load; prog_pure_n 2; prog_store; prog_pure_n 3; prog_load; prog_pure_n 2; prog_store)
  -- Pack `[1564..1600]` into `Words36At (ab 0 + 1564#64) (bs40.drop 4)`
  let w630 := pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_125Atom.id
  let tail24 := (rDev :: pad7) ++ leBytes64 w630 ++ leBytes64 22#64
  have htl24 : tail24.length = 24 := by dsimp only [tail24]; simp [hpad7]
  let bs40 := bsVec16 ++ tail24
  have hl40 : bs40.length = 40 := by dsimp only [bs40]; simp [hlVec16, htl24]
  have h1564_pack : (ptsTo (ab 0 + 1564#64) .full (bsVec16.drop 4) ∗
      ptsTo (ab 0 + 1576#64) .full (Val.encodeLE .w8 (.int .w8 rDev)) ∗
      ptsTo (ab 0 + 1577#64) .full pad7 ∗
      ptsTo (ab 0 + 1584#64) .full (Val.encodeLE .w64 (.int .w64 (rdSymAddr pl 6))) ∗
      ptsTo (ab 0 + 1592#64) .full (Val.encodeLE .w64 (.int .w64 22#64))) =
      (ptsToU128 (ab 0 + 1552#64 + 12#64) .full (word128OfBytesLE (bs40.drop 4) 0) ∗
        ptsToU128 (ab 0 + 1552#64 + 28#64) .full (word128OfBytesLE (bs40.drop 20) 0) ∗
        ptsToU32 (ab 0 + 1596#64) .full (word32OfBytesLE (bs40.drop 36) 0)) := by
    dsimp only [Val.encodeLE, Val.asInt, Val.as64]
    rw [rdSymAddr_6]
    have ha1 := (ptsTo_append (addr := ab 0 + 1576#64) (dq := .full) (bs1 := [rDev]) (bs2 := pad7) (by simp [hpad7])).symm
    have ha2 := (ptsTo_append (addr := ab 0 + 1584#64) (dq := .full) (bs1 := leBytes64 w630) (bs2 := leBytes64 22#64) (by simp)).symm
    simp only [List.singleton_append, List.length_singleton, show (leBytes64 w630).length = 8 by simp, BitVec.add_assoc, BitVec.reduceAdd] at ha1 ha2
    have ha3 := (ptsTo_append (addr := ab 0 + 1576#64) (dq := .full) (bs1 := rDev :: pad7) (bs2 := leBytes64 w630 ++ leBytes64 22#64) (by simp [hpad7])).symm
    simp only [List.length_cons, hpad7, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, ← List.append_assoc] at ha3
    have ha4 := (ptsTo_append (addr := ab 0 + 1564#64) (dq := .full) (bs1 := bsVec16.drop 4) (bs2 := tail24) (by simp [hlVec16, htl24])).symm
    simp only [List.length_drop, hlVec16, Nat.reduceSub, BitVec.add_assoc, BitVec.reduceAdd] at ha4
    have hd4 : bs40.drop 4 = bsVec16.drop 4 ++ tail24 := by dsimp only [bs40]; rw [List.drop_append_of_le_length (by simp [hlVec16])]
    trans (ptsTo (ab 0 + 1564#64) .full (bsVec16.drop 4) ∗
      (ptsTo (ab 0 + 1576#64) .full [rDev] ∗ ptsTo (ab 0 + 1577#64) .full pad7) ∗
      (ptsTo (ab 0 + 1584#64) .full (leBytes64 w630) ∗ ptsTo (ab 0 + 1592#64) .full (leBytes64 22#64)))
    · sep_perm
    · rw [ha1, ha2, show (ptsTo (ab 0 + 1564#64) .full (bsVec16.drop 4) ∗ ptsTo (ab 0 + 1576#64) .full (rDev :: pad7) ∗ ptsTo (ab 0 + 1584#64) .full (leBytes64 w630 ++ leBytes64 22#64)) =
          (ptsTo (ab 0 + 1564#64) .full (bsVec16.drop 4) ∗ (ptsTo (ab 0 + 1576#64) .full (rDev :: pad7) ∗ ptsTo (ab 0 + 1584#64) .full (leBytes64 w630 ++ leBytes64 22#64))) by sep_perm,
        ha3]; change ptsTo (ab 0 + 1564#64) .full (bsVec16.drop 4) ∗ ptsTo (ab 0 + 1576#64) .full tail24 = _
      rw [ha4, ← hd4, ptsTo_eq_words36 (ab 0 + 1564#64) (by simp [hl40])]
      dsimp only [Words36At]; simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  -- Finish `b21` after repacking `[1564..1600]`
  ipm exit; refine Entails.trans (sepConj_elim_right _ _) ?_
  have hsym6 : (ProofLib.Core.V5.progArch arm64V4Arch .erased ProofLib.Core.V5.MidProg.empty
      (rdEnvCtx pl ctx m pops sops) {} (fun o _ => onExit o)).symAddr (rdEnvCtx pl ctx m pops sops) 6 =
      rdSymAddr pl 6 := rfl
  rw [hsym6]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (ab 0 + 1564#64) .full (bsVec16.drop 4) ∗
      ptsTo (ab 0 + 1576#64) .full (Val.encodeLE .w8 (.int .w8 rDev)) ∗
      ptsTo (ab 0 + 1577#64) .full pad7 ∗
      ptsTo (ab 0 + 1584#64) .full (Val.encodeLE .w64 (.int .w64 (rdSymAddr pl 6))) ∗
      ptsTo (ab 0 + 1592#64) .full (Val.encodeLE .w64 (.int .w64 22#64))) ∗ _) ?_
  rw [h1564_pack]
  ipm enter as [[h1564w, h1580w, h1596w], hwVec', h1560w', hsr', hu0', harg', hu320', hwk',
    hu792', hu1440', hu1456', hu1472', hu1476', hu1600', hremVec'', hremDev', hhp1', hvecBack', hfr']
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
  ipm exit; refine Entails.trans (sepConj_elim_right _ _) ?_
  dsimp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128]
  have hw5c0 : BitVec.truncate 32 (BitVec.zeroExtend 64 22#32 >>> 32#64) =
      word32OfBytesLE ((bs40.drop 4).drop 32) 0 := by
    have hd36 : (bs40.drop 4).drop 32 = (leBytes64 22#64).drop 4 := by
      rw [List.drop_drop]; dsimp only [bs40, tail24]
      have hpre : (bsVec16 ++ (rDev :: pad7) ++ leBytes64 w630).length = 32 := by simp [hlVec16, hpad7]
      have hdl : (bsVec16 ++ (rDev :: pad7) ++ leBytes64 w630).drop 36 = [] := List.drop_eq_nil_of_le (by omega)
      rw [show bsVec16 ++ ((rDev :: pad7) ++ leBytes64 w630 ++ leBytes64 22#64) =
          (bsVec16 ++ (rDev :: pad7) ++ leBytes64 w630) ++ leBytes64 22#64 by simp [List.append_assoc],
        List.drop_append, hdl, hpre]; rfl
    rw [hd36]; decide
  have hw1440 : (ptsTo (ab 0 + 1440#64) .full (leBytes128 (word128OfBytesLE (bs40.drop 4) 0)) ∗
      ptsTo (ab 0 + 1456#64) .full (leBytes128 (word128OfBytesLE (bs40.drop 20) 0)) ∗
      ptsTo (ab 0 + 1472#64) .full (leBytes32 (BitVec.truncate 32 (BitVec.zeroExtend 64 22#32 >>> 32#64)))) =
      Words36At (ab 0 + 1440#64) (bs40.drop 4) := by
    rw [hw5c0]; dsimp only [Words36At, ptsToU128, ptsToU32]
    simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  have hremFold : (RustVecU8Own m.Block remotePtr dqR rName ∗ ptsToU8 (remotePtr + 24#64) dqR rDev) ⊢
      CliAddressRef m.Block remotePtr dqR rName rDev := by
    dsimp only [CliAddressRef]; rw [pure_eq_emp hrem32, emp_sepConj]; exact Entails.rfl
  have hforg1552 : (ptsToU64 (ab 0 + 1552#64) .full wVec ∗
      ptsToU32 (ab 0 + 1560#64) .full (word32OfBytesLE bsVec16 0) ∗
      ptsToU128 (ab 0 + 1552#64 + 12#64) .full (word128OfBytesLE (bs40.drop 4) 0) ∗
      ptsToU128 (ab 0 + 1552#64 + 28#64) .full (word128OfBytesLE (bs40.drop 20) 0) ∗
      ptsToU32 (ab 0 + 1596#64) .full (word32OfBytesLE (bs40.drop 36) 0)) ⊢
      |==> ptsToUninit (ab 0 + 1552#64) 48 := by
    have hm := ptsToUninit_eq_segments (base := ab 0 + 1552#64) [8, 4, 16, 16, 4] (by decide)
    dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
    rw [hm]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact bupd_pair (bupd_u64_to_uninit _ _) (bupd_pair (bupd_u32_to_uninit _ _)
      (bupd_pair (bupd_u128_to_uninit _ _) (bupd_pair (bupd_u128_to_uninit _ _) (bupd_u32_to_uninit _ _))))
  have hm0 := ptsToUninit_eq_segments (base := ab 0) [192, 128, 448, 24, 648] (by decide)
  have hm1476 := ptsToUninit_eq_segments (base := ab 0 + 1476#64) [76, 48, 2144] (by decide)
  dsimp only [UninitSegments, listNatSum] at hm0 hm1476
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm0 hm1476
  have hw0_bs40 : word32OfBytesLE bsVec16 0 = word32OfBytesLE bs40 0 := by
    have hle : leBytes32 (word32OfBytesLE bsVec16 0) = leBytes32 (word32OfBytesLE bs40 0) := by
      dsimp only [bs40]
      rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [hlVec16]),
          AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [hlVec16, htl24])]
      simp [List.take_append_of_le_length (by simp [hlVec16] : 4 ≤ bsVec16.length)]
    simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using congrArg (fun l => word32OfBytesLE l 0) hle
  refine Entails.trans ?_ rd_bupd_elim
  refine Entails.trans ?_ (bupd_mono (dec_exit_b373_v5 (pl := pl) (ctx := ctx) (m := m) (pops := pops) (sops := sops)
    (bs40 := bs40) hl40 hwVecP.2.2
    (by rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 (word32OfBytesLE bsVec16 0)) =
              word32OfBytesLE bsVec16 0 by bv_omega,
            show BitVec.truncate 32 (BitVec.zeroExtend 64 (word32OfBytesLE bsVec16 0 >>> 8)) =
              word32OfBytesLE bsVec16 0 >>> 8 by bv_omega, bvInsertBits_8_24_lsr8, hw0_bs40])
    hret (Frame := ((ptsToU64 sretPtr .full wVec ∗ ptsTo (sretPtr + 8#64) .full bsVec16) -∗ RustVecU8Own m.Block sretPtr .full rName) ∗
      CliAddressRef m.Block remotePtr dqR rName rDev ∗ m.Heap pa1 sa1 ∗ Frame)
    (by have happ := ptsTo_append (addr := sretPtr + 8#64) (dq := .full) (bs1 := bsVec16) (bs2 := tail24) (by simp [hlVec16, htl24])
        rw [show (bsVec16 : List (BitVec 8)).length = 16 from hlVec16,
            show (sretPtr + 8#64) + 16#64 = sretPtr + 24#64 by bv_omega] at happ
        dsimp only [bs40]; rw [happ]
        let rest := CliAddressRef m.Block remotePtr dqR rName rDev ∗ m.Heap pa1 sa1 ∗ Frame
        refine Entails.trans (by dsimp only [rest]; sep_perm : _ ⊢
          (((ptsToU64 sretPtr .full wVec ∗ ptsTo (sretPtr + 8#64) .full bsVec16) ∗
            ((ptsToU64 sretPtr .full wVec ∗ ptsTo (sretPtr + 8#64) .full bsVec16) -∗
              RustVecU8Own m.Block sretPtr .full rName)) ∗ ptsTo (sretPtr + 24#64) .full tail24) ∗ rest) ?_
        refine Entails.trans (sepConj_mono_left rest (Entails.trans (sepConj_mono_left _ (sepImp_mp_swap _ _))
          (spe_sessionNotFound_some_own m.Block sretPtr rName tail24 hsret_48 htl24))) ?_
        have hw := hwand pa1 sa1 hpa1 hsa1; unfold PollReadyVecResultOwn at hw
        exact Entails.trans (by dsimp only [rest]; sep_perm) hw)))
  refine Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_left _ (bupd_pair hforg1552
      (bupd_pair (bupd_forget_decArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr)
        (bupd_forget_decWakerCtx (ab 0) pl))))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono (by
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hremFold) ?_)
        rw [hm0, hm1476, ← hw1440]; sep_perm))))

/-! ## 5. `try_decrypt_with_state` Call (`b50 -> False | b262 | b51`) & Loaded Dispatch (`b10`) -/

set_option maxHeartbeats 600000 in
/-- Calls `try_decrypt_with_state<Coins>` at `b50`, dispatching `.panic` to `False`,
`.err` to `dec_try_err_b262_v5`, and `.ok` to `dec_store_tail_from_b51_v5`. -/
private theorem dec_try_and_tail_b50_v5 {F : ShaCompress} {K : MlKem} {abortEnv abortPre : SepProp}
    (E : RdEnv (ctx := ctx) m F K pops sops abortEnv abortPre)
    {sp0 v0 v1 fp v3 v4 v5 v6 sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr : BitVec 64}
    {msgVer32 : BitVec 32} {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {dqSm dqR dqL dqFs dqTape : Dfrac} {tree : FsTree}
    {sm : SignalMessage} {smAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges} {tape : List (BitVec 8)}
    {pa sa paOrig saOrig : Nat} {sd : ProtoSessionData}
    (hab : RdHab sp0 ab) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hsm_ne : smPtr ≠ 0#64) (hsm_al : smPtr.toNat % 8 = 0) (hsm_addrs : smAddrs = sm.addresses)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0)
    (hloc_ne : localPtr ≠ 0#64) (hloc_al : localPtr.toNat % 8 = 0)
    (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrName_le : rName.length ≤ 8180)
    (hdvr_id : DirValidRead tree identitiesDirBytes chIdPeers rName)
    (hch_peers : chIdPeers.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hser_all : ∀ pt sd'' rik, evalTryDecryptWithState F K pops sd sm rName rDev lName lDev tape = .ok (pt, sd'', rik) → sops.sessSerBounded [] (some sd''))
    (htry_bnd : TryDecryptWithStateBounded F K pops sd sm rName lName tape)
    (htd_pred : pops.tryDecryptPred sd sm .whisper rName rDev lName lDev tape)
    (hset : pops.allowSetSessionState)
    (hrik_all : ∀ selfS tr, pops.trExtract sd selfS = .ok tr → ¬ sd.remoteIdentityPublic.isEmpty ∧ decodeIdentityKey sd.remoteIdentityPublic = .ok tr.remoteIdentityKey)
    (hpanic_fs : (evalTryDecryptWithState F K pops sd sm rName rDev lName lDev tape).isPanic = true → dqFs = .full)
    (hpa : tryDecryptPhysCost pops sm.ciphertext.length + max (pops.callPhys + mallocPhysCost 17) (3 * 2165000 + 2 * sops.pollPhys + sops.sessPollPhys) ≤ pa)
    (hsa : tryDecryptSlotsCost pops sm.ciphertext.length + max (pops.callSlots + mallocSlotsCost 17) (3 * 128 + 2 * sops.pollSlots + sops.sessPollSlots) ≤ sa)
    (hpa_orig : paOrig ≤ pa - (tryDecryptPhysCost pops sm.ciphertext.length + max (pops.callPhys + mallocPhysCost 17) (3 * 2165000 + 2 * sops.pollPhys + sops.sessPollPhys)))
    (hsa_orig : saOrig ≤ sa - (tryDecryptSlotsCost pops sm.ciphertext.length + max (pops.callSlots + mallocSlotsCost 17) (3 * 128 + 2 * sops.pollSlots + sops.sessPollSlots)))
    (hret : (|==> (ptsToUninit (ab 0) 3744 ∗
      DecSignalPost m sretPtr smPtr remotePtr localPtr sessPtr idPtr
        dqSm dqR dqL dqFs dqTape tree sm smAddrs rName rDev lName lDev paOrig saOrig
        (ratchetDecAfterTryEval sops tree.entries rName rDev chIdOwn chIdPeers chSess
          (evalTryDecryptWithState F K pops sd sm rName rDev lName lDev tape)))) ⊢ retPost []) :
    let tryRes := evalTryDecryptWithState F K pops sd sm rName rDev lName lDev tape
    (ctx ∗ ptsToUninit sretPtr 48 ∗ DecSpillSlots (ab 0) sretPtr localPtr smPtr msgVer32 ∗
      DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
      RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
      OptSessionStructureOwn m.Block (ab 0 + 344#64) .full (some sd) ∗
      ptsToUninit (ab 0 + 688#64) 80 ∗ DecWakerCtx (ab 0) pl ∗
      ptsToUninit (ab 0 + 792#64) 696 ∗ DecClosureEnv (ab 0) smPtr remotePtr ∗
      DecSpeVecOwn m.Block (ab 0) false ∗ ptsToUninit (ab 0 + 1552#64) 1712 ∗
      SessionStructureOwn m.Block (ab 0 + 3264#64) .full sd ∗ ptsToUninit (ab 0 + 3608#64) 136 ∗
      SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
      CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
      fsTreeOwn dqFs tree ∗ m.Heap pa sa ∗ (if tryRes.isPanic then abortEnv else emp)) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 50
        [.int .w64 v0, .int .w64 v1, .int .w64 fp, .int .w64 v3, .int .w64 v4, .int .w64 v5, .int .w64 v6] := by
  intro tryRes
  let subRes := ratchetDecAfterTryEval sops tree.entries rName rDev chIdOwn chIdPeers chSess tryRes
  have hsp792 := ptsToUninit_eq_segments (base := ab 0 + 792#64) [440, 48, 208] (by decide)
  dsimp only [UninitSegments, listNatSum] at hsp792
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp792
  rw [hsp792]; simp only [sepConj_assoc]
  ipm enter as [hctxP, hsr, hsp, harg, hprev, hcurr, hu688, hwk,
    hu792, hu1232, hu1280, hclo, hspeVec, hu1552, hsd2, hu3608,
    hsm, hrem, hloc, hdirOwn, hdirPeers, hdirSess, hcoins, hhw, hoa, hfs, hhp, habEnv]
  ipm have ⟨pure rDev32, pure hrDev32, hremPA, hremBack⟩ consuming [hrem] by
    cliAddressOwn_as_protocolAddr m.Block remotePtr dqR rName rDev
  ipm have ⟨pure lDev32, pure hlDev32, hlocPA, hlocBack⟩ consuming [hloc] by
    cliAddressOwn_as_protocolAddr m.Block localPtr dqL lName lDev
  have hgen_eq := evalTryDecryptWithStateGen_whisper_eq F K pops sd sm rName rDev32 rDev lName lDev32 lDev tape hrDev32 hlDev32
  have hfold_abort : (fsTreeOwn dqFs tree ∗ (if tryRes.isPanic then abortEnv else emp)) ⊢
      ((if (evalTryDecryptWithStateGen F K pops sd sm .whisper rName rDev32 lName lDev32 tape).isPanic then abortPre else emp) ∗
       (if tryRes.isPanic then emp else fsTreeOwn dqFs tree)) := by
    rw [hgen_eq]; dsimp only [tryRes]
    cases hp : (evalTryDecryptWithState F K pops sd sm rName rDev lName lDev tape).isPanic
    · simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp, emp_sepConj]; exact Entails.rfl
    · simp only [↓reduceIte, sepConj_emp]; rw [hpanic_fs hp, sepConj_comm]; exact E.habort tree
  ipm have [habPre, hfsKeep] consuming [hfs, habEnv] by hfold_abort
  ipm have [hs0, hs88, hs96, hs120, hs128, hs152, hs160, hs164, hs168] consuming [hsp] by
    Entails.of_eq (show DecSpillSlots (ab 0) sretPtr localPtr smPtr msgVer32 = _ from rfl)
  ipm have [hc1488, hc1496, hc1500, hc1501, hc1504, hc1512, hc1520] consuming [hclo] by
    Entails.of_eq (show DecClosureEnv (ab 0) smPtr remotePtr = _ from rfl)
  v5_ipm_do (prog_enter; repeat (first | prog_pure | prog_load))
  ipm have hsp consuming [hs0, hs88, hs96, hs120, hs128, hs152, hs160, hs164, hs168] by
    Entails.of_eq (show _ = DecSpillSlots (ab 0) sretPtr localPtr smPtr msgVer32 from rfl)
  ipm have hclo consuming [hc1488, hc1496, hc1500, hc1501, hc1504, hc1512, hc1520] by
    Entails.of_eq (show _ = DecClosureEnv (ab 0) smPtr remotePtr from rfl)
  have h1232_ne : ab 0 + 1232#64 ≠ 0#64 := ab0_ne_zero hab 1232 (by decide)
  have h1232_al : (ab 0 + 1232#64).toNat % 8 = 0 := ab0_align8 hab 1232 (by decide)
  have h1232_48 : (ab 0 + 1232#64).toNat + 48 ≤ 2 ^ 64 := ab0_bound hab 1232 48 (by decide)
  have h3264_ne : ab 0 + 3264#64 ≠ 0#64 := ab0_ne_zero hab 3264 (by decide)
  have h3264_al : (ab 0 + 3264#64).toNat % 8 = 0 := ab0_align8 hab 3264 (by decide)
  have htd_pred' : pops.tryDecryptPred sd sm .whisper rName (rDev32.truncate 8) lName (lDev32.truncate 8) tape := by
    rw [hrDev32, hlDev32]; exact htd_pred
  refine rd_envs_rhs
    (rd_wp_abi_0 (xs := [_, _, _, _, _, _, _]) 8 9 7
      (by dsimp [tryDecryptWithStateSpec, tryDecryptStackNeed, rdMcs]; omega)
      (E.htry (ab 0 + 1232#64) (ab 0 + 3264#64) remotePtr localPtr smPtr nextPtr dqR dqL dqSm dqTape
        sd sm smAddrs .whisper 0#64 rName rDev32 lName lDev32 tape pa sa)
      (by
        dsimp only [rdSymAddr, cliRatchetDecrypt_hints, List.find?]
        simp only [Nat.reduceBEq, beq_self_eq_true]
        exact LinkPlacement.resolveTarget_atom_zero _ _)
      (by decide +kernel) (by rfl) rfl
      (fun _ => by dsimp only [tryDecryptWithStateSpec, rdRegsOfGprs, aapcs64GprVals, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; rfl)
      (fun _ _ => rfl)) ?_
  ipm goal split left [hu1232, hsd2, hremPA, hlocPA, hsm, hcoins, hhw, hhp, habPre]
  · dsimp only [tryDecryptWithStateSpec, rdRegsOfGprs, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    ipm goal split left []
    · ipm goal pure
      exact ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide, h1232_ne, h1232_al, h1232_48,
        h3264_ne, h3264_al, hrem_ne, hrem_al, hloc_ne, hloc_al, hsm_ne, hsm_al,
        hsm_addrs, htry_bnd, htd_pred', by omega, by omega⟩
    ipm frame
  dsimp only [tryDecryptWithStateSpec, rdRegsOfGprs, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD, rdWpOps]
  ipm intro htryPost
  cases htdG : evalTryDecryptWithStateGen F K pops sd sm .whisper rName rDev32 lName lDev32 tape with
  | panic =>
    ipm have pure hfalse consuming [htryPost] by Entails.rfl
    exact False.elim hfalse
  | err =>
    have htd : evalTryDecryptWithState F K pops sd sm rName rDev lName lDev tape = .err := hgen_eq.symm.trans htdG
    have hsub_err : subRes = .err := by dsimp only [subRes, tryRes, ratchetDecAfterTryEval]; rw [htd]
    ipm have ⟨pure pa1, pure sa1, pure sdErr, pure np', pure tp', pure hpa1s,
        hresErr, hsdErr, hremPA', hlocPA', hsm', hcoins', hhw', hhp1⟩ consuming [htryPost] by Entails.rfl
    rcases hpa1s with ⟨hpa1, hsa1⟩
    ipm have hfs' consuming [hfsKeep] by
      (Entails.of_eq (by simp only [tryRes, htd, HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte]) :
        (if tryRes.isPanic then emp else fsTreeOwn dqFs tree) ⊢ fsTreeOwn dqFs tree)
    ipm have hrem' consuming [hremBack, hremPA'] by sepImp_mp _ _
    ipm have hloc' consuming [hlocBack, hlocPA'] by sepImp_mp _ _
    ipm have ⟨pure w0, pure bs40, pure hw0p, hw0, hbs40, hwSpe⟩ consuming [hresErr] by
      (Entails.trans (Entails.of_eq (show PollReadyVecResultOwn m.Block (ab 0 + 1232#64) none =
          SignalProtocolErrorAnyOwn m.Block (ab 0 + 1232#64) .full from rfl))
        (peek_speAny_word0 m.Block (ab 0 + 1232#64) h1232_48))
    rcases hw0p with ⟨hw0_nr, hbs40Len⟩
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
    rd_br_true (simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; intro h; exact hw0_nr.1 (by dsimp only [resultOkNeg2Word]; bv_omega))
    ipm exit; refine Entails.trans (sepConj_mono_left _ (AtomSep.pers_elim _)) ?_
    exact Entails.trans (by rw [ab_add (ab 0) (a := 1232) (b := 8) (c := 1240) rfl]; sep_perm) (dec_try_err_b262_v5 E
      (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
      (msgVer32 := msgVer32) (pa := pa1) (sa := sa1) (curr := some sd) (sd' := sdErr) (bs40 := bs40)
      (Frame := SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree)
      hab hsret_48 hbs40Len hw0_nr (by omega) (by omega) hret fun pa2 sa2 hpa2 hsa2 =>
        Entails.trans (by sep_perm)
          (decSignalPost_err (c1 := chIdOwn) (c2 := chIdPeers) (c3 := chSess) (np' := np') (tp' := tp')
            (pa := pa2) (sa := sa2) hsub_err (by omega) (by omega)))
  | ok val =>
    rcases val with ⟨pt, sd'', remoteIk⟩
    have htd : evalTryDecryptWithState F K pops sd sm rName rDev lName lDev tape = .ok (pt, sd'', remoteIk) :=
      hgen_eq.symm.trans htdG
    ipm have ⟨pure pa1, pure sa1, pure np', pure tp', pure hpa1s,
        hresOk, hsd2', hremPA', hlocPA', hsm', hcoins', hhw', hhp1⟩ consuming [htryPost] by Entails.rfl
    rcases hpa1s with ⟨hpa1, hsa1⟩
    obtain ⟨tr, htr_ok, rfl, hrik_eq⟩ := evalTryDecryptWithState_ok_trExtract htd
    obtain ⟨hrik_ne0, hrik_dec0⟩ := hrik_all _ _ htr_ok
    have hrik_ne : ¬ sd''.remoteIdentityPublic.isEmpty := by rw [hrik_eq]; exact hrik_ne0
    have hrik_dec : decodeIdentityKey sd''.remoteIdentityPublic = .ok tr.remoteIdentityKey := by rw [hrik_eq]; exact hrik_dec0
    have hrik_63 : sd''.remoteIdentityPublic.length < 2 ^ 63 := by rw [hrik_eq]; exact htry_bnd.2.1
    ipm have hfs' consuming [hfsKeep] by
      (Entails.of_eq (by simp only [tryRes, htd, HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte]) :
        (if tryRes.isPanic then emp else fsTreeOwn dqFs tree) ⊢ fsTreeOwn dqFs tree)
    ipm have hrem' consuming [hremBack, hremPA'] by sepImp_mp _ _
    ipm have hloc' consuming [hlocBack, hlocPA'] by sepImp_mp _ _
    ipm have [hremRef, hremRefBack] consuming [hrem'] by cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev
    ipm have ⟨pure tail16, pure htl16, h1232w, h1240pt, h1264t⟩ consuming [hresOk] by
      (Entails.of_eq (by dsimp only [PollReadyVecResultOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd] :
        PollReadyVecResultOwn m.Block (ab 0 + 1232#64) (some pt) =
          ∃ₛ tail16, ⌜(ab 0 + 1232#64).toNat + 48 ≤ 2 ^ 64 ∧ tail16.length = 16⌝ ∗
            ptsToU64 (ab 0 + 1232#64) .full resultOkNeg2Word ∗
            RustVecU8Own m.Block (ab 0 + 1240#64) .full pt ∗
            ptsTo (ab 0 + 1264#64) .full tail16))
    rcases htl16 with ⟨_, htail16Len⟩
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
    rd_br_false decide
    ipm exit; refine Entails.trans (sepConj_mono_left _ (AtomSep.pers_elim _)) ?_
    have hsp792b := ptsToUninit_eq_segments (base := ab 0 + 792#64) [408, 32] (by decide)
    have hm1264 := ptsToUninit_eq_segments (base := ab 0 + 1264#64) [16, 208] (by decide)
    dsimp only [UninitSegments, listNatSum] at hsp792b hm1264
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp792b hm1264
    have hpc32 := mallocPhysCost_le_linear 32; have hsc32 := mallocSlotsCost_le_const 32
    have hpcNm := mallocPhysCost_le_linear rName.length; have hscNm := mallocSlotsCost_le_const rName.length
    refine Entails.trans ?_ rd_bupd_elim
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ (stackFrame_ptsTo_to_uninit_len (addr := ab 0 + 1264#64) htail16Len))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
    refine Entails.trans (by dsimp only [OptSessionStructureOwn]; rw [hsp792b, hm1264]; sep_perm)
      (dec_store_tail_from_b51_v5 E
        (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
        (msgVer32 := msgVer32) (dqR := dqR) (dqFs := dqFs) (tree := tree)
        (rName := rName) (rDev := rDev) (chIdPeers := chIdPeers) (chSess := chSess)
        (pa := pa1) (sa := sa1) (hasErr := false) (sd := sd) (sd'' := sd'') (pt := pt) (remoteIk := tr.remoteIdentityKey)
        (Frame := DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
          (CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev) ∗
          SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
          CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl)
        hab hsret_48 hrem_ne hrem_al hid_80 hrName_le hrik_ne hrik_dec hrik_63 hset
        hdvr_id hch_peers hch_sess (hser_all pt sd'' _ htd) (by omega) (by omega) hret
        fun pa2 sa2 hpa2 hsa2 => by
          cases hpeer : evalPeerIdentity tree.entries chIdPeers rName with
          | none =>
            have hsub_err : subRes = .err := by dsimp only [subRes, tryRes, ratchetDecAfterTryEval]; rw [htd, hpeer]
            dsimp only
            exact Entails.trans (by sep_perm)
              (dec_restore_remote_err (c1 := chIdOwn) (c2 := chIdPeers) (c3 := chSess) (np' := np') (tp' := tp')
                (pa2 := pa2) (sa2 := sa2) hsub_err (by omega) (by omega))
          | some peerOpt =>
            let trusted := match peerOpt with | none => true | some known => known == tr.remoteIdentityKey
            change (if (!trusted) = true then _ else _) ∗ _ ⊢ _
            cases htr : trusted with
            | false =>
              have hsub_err : subRes = .err := by
                dsimp only [subRes, tryRes, ratchetDecAfterTryEval]; rw [htd, hpeer]
                cases peerOpt <;> simp_all [trusted]
              simp only [Bool.not_false, ↓reduceIte]
              exact Entails.trans (by sep_perm)
                (dec_restore_remote_err (c1 := chIdOwn) (c2 := chIdPeers) (c3 := chSess) (np' := np') (tp' := tp')
                  (pa2 := pa2) (sa2 := sa2) hsub_err (by omega) (by omega))
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases hsess : sops.sessEnc [] (some sd'') with
              | none =>
                have hsub_err : subRes = .err := by
                  dsimp only [subRes, tryRes, ratchetDecAfterTryEval]; rw [htd, hpeer]
                  cases peerOpt <;> simp_all [trusted]
                dsimp only
                exact Entails.trans (by sep_perm)
                  (dec_restore_remote_err (c1 := chIdOwn) (c2 := dirUpsert chIdPeers rName tr.remoteIdentityKey.publicKey.serialize)
                    (c3 := chSess) (np' := np') (tp' := tp') (pa2 := pa2) (sa2 := sa2) hsub_err (by omega) (by omega))
              | some serBs =>
                have hsub_ok : subRes = .ok (pt, chIdOwn, dirUpsert chIdPeers rName tr.remoteIdentityKey.publicKey.serialize,
                    dirUpsert chSess (addressTextBytes rName rDev) serBs) := by
                  dsimp only [subRes, tryRes, ratchetDecAfterTryEval]; rw [htd, hpeer]
                  cases peerOpt <;> simp_all [trusted]
                let rest := PollReadyVecResultOwn m.Block sretPtr (some pt) ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
                  CliAddressOwn m.Block localPtr dqL lName lDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
                  DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
                    (dirUpsert chIdPeers rName tr.remoteIdentityKey.publicKey.serialize) ∗
                  DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
                  CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2
                refine Entails.trans (by dsimp only [rest]; sep_perm : _ ⊢
                  (CliAddressRef m.Block remotePtr dqR rName rDev ∗
                    (CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev)) ∗ rest) ?_
                exact Entails.trans (sepConj_mono_left rest (sepImp_mp_swap _ _))
                  (Entails.trans (by dsimp only [rest]; sep_perm)
                    (decSignalPost_ok (np' := np') (tp' := tp') (pa := pa2) (sa := sa2) hsub_ok (by omega) (by omega))))

omit [SepPersistent ctx] in
private theorem rd_wpOps_undef {ab : AllocaId → BitVec 64}
    {ty : ProofLib.V4.Ty} {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    {P : SepProp}
    (h : ∀ v : Val, v.ty = ty → P ⊢ rdWpOps pl ctx m pops sops ab rest (v :: env) k) :
    P ⊢ rdWpOps pl ctx m pops sops ab (.undef ty :: rest) env k := by
  change P ⊢ ∀ₛ v : Val, ⌜v.ty = ty⌝ -∗ rdWpOps pl ctx m pops sops ab rest (v :: env) k
  exact AtomSep.sepForall_intro fun v => sepImp_intro
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left fun hv => h v hv))

set_option maxHeartbeats 600000 in
/-- Steps `b10 -> b12 -> b13 -> b60 | b14` for a loaded `Some (SessionRecord)` with `prev = []`,
moving the 36+312 byte payload into `[320..688]`, setting up `DecSpillSlots`/`DecClosureEnv`/`DecSpeVecOwn`,
and branching on `curr = none` (`b60`) vs `curr = some sd` (`b14` inline clone). -/
private theorem dec_loaded_step_b10_v5 {F : ShaCompress} {K : MlKem} {abortEnv abortPre : SepProp}
    (E : RdEnv (ctx := ctx) m F K pops sops abortEnv abortPre)
    {sp0 sretPtr fp smPtr remotePtr localPtr sessPtr idPtr prevBuf wOpt0 : BitVec 64}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {prevCap : Nat} {dqSm : Dfrac} {sm : SignalMessage} {smAddrs : Option (List (BitVec 8))}
    {bs336 : List (BitVec 8)} {curr : Option ProtoSessionData} {Frame : SepProp}
    (hab : RdHab sp0 ab)
    (hpv_lt : prevCap < 2 ^ 63) (hpv_24 : 24 * prevCap < 2 ^ 63) (hpv_ne : prevBuf ≠ 0#64)
    (hpv_al : prevBuf.toNat % 8 = 0) (hpv_bnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64)
    (hl336 : bs336.length = 336)
    (hk_none : wOpt0 + 1#64 = 0#64 →
      ∀ p0 p1 p2 : BitVec 64,
        (ctx ∗ DecSpillSlots (ab 0) sretPtr localPtr smPtr (sm.messageVersion.zeroExtend 32) ∗
          DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
          RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
          OptSessionStructureOwn m.Block (ab 0 + 344#64) .full curr ∗
          ptsToUninit (ab 0 + 688#64) 80 ∗ DecWakerCtx (ab 0) pl ∗
          ptsToUninit (ab 0 + 792#64) 696 ∗ DecClosureEnv (ab 0) smPtr remotePtr ∗
          DecSpeVecOwn m.Block (ab 0) false ∗ ptsToUninit (ab 0 + 1552#64) 2192 ∗
          SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗ Frame) ⊢
        rdWpBlock pl ctx m pops sops ab retPost tailPost 60 [.int .w64 p0, .int .w64 p1, .int .w64 p2])
    (hk_some : wOpt0 + 1#64 ≠ 0#64 →
      ∀ v19 v20 v21 v22 : BitVec 64,
        (ctx ∗ DecSpillSlots (ab 0) sretPtr localPtr smPtr (sm.messageVersion.zeroExtend 32) ∗
          DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
          RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
          OptSessionStructureOwn m.Block (ab 0 + 344#64) .full curr ∗
          ptsToUninit (ab 0 + 688#64) 80 ∗ DecWakerCtx (ab 0) pl ∗
          ptsToUninit (ab 0 + 792#64) 696 ∗ DecClosureEnv (ab 0) smPtr remotePtr ∗
          DecSpeVecOwn m.Block (ab 0) false ∗ ptsToUninit (ab 0 + 1552#64) 2192 ∗
          SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗ Frame) ⊢
        rdWpBlock pl ctx m pops sops ab retPost tailPost 14
          [.int .w64 v19, .int .w64 v20, .int .w64 fp, .int .w64 v21, .int .w64 v22, .int .w64 (ab 0 + 1552#64)]) :
    let bs348 := leBytes32 0#32 ++ leBytes64 wOpt0 ++ bs336
    (ctx ∗ ptsToUninit (ab 0) 192 ∗ DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
      ptsToUninit (ab 0 + 320#64) 448 ∗ DecWakerCtx (ab 0) pl ∗
      ptsToUninit (ab 0 + 792#64) 48 ∗ ptsTo (ab 0 + 840#64) .full (bs348.drop 36) ∗
      Words36At (ab 0 + 1152#64) (bs348.take 36) ∗ ptsToUninit (ab 0 + 1188#64) 364 ∗
      ptsToUninit (ab 0 + 1552#64) 2192 ∗
      (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗
      ((ptsToU64 (ab 0 + 344#64) .full wOpt0 ∗ ptsTo (ab 0 + 352#64) .full bs336) -∗
        OptSessionStructureOwn m.Block (ab 0 + 344#64) .full curr) ∗
      SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗ Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 10
        [.int .w64 (BitVec.ofNat 64 prevCap), .int .w64 sretPtr, .int .w64 fp, .int .w64 0#64,
         .int .w64 (pl.atomAddr loadSessionFutVtAtom.id), .int .w64 (ab 0 + 1552#64), .int .w64 prevBuf] := by
  intro bs348
  have hpv_cap : IsVecCapWord (BitVec.ofNat 64 prevCap) := by
    have htn : (BitVec.ofNat 64 prevCap).toNat = prevCap := Nat.mod_eq_of_lt (by omega)
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> have ht := congrArg BitVec.toNat h <;> rw [htn] at ht
    · rw [show vecNoneNicheWord.toNat = 2 ^ 64 - 1 by decide] at ht; omega
    · rw [show resultOkNeg2Word.toNat = 2 ^ 64 - 2 by decide] at ht; omega
    · rw [show (-3#64 : BitVec 64).toNat = 2 ^ 64 - 3 by decide] at ht; omega
  have hpv_ne123 := isVecCapWord_ne_neg123 hpv_cap
  have hl348 : bs348.length = 348 := by dsimp only [bs348]; simp [hl336]
  have hsp0 := ptsToUninit_eq_segments (base := ab 0) [88, 8, 24, 8, 24, 8, 4, 4, 24] (by decide)
  have hsp320 := ptsToUninit_eq_segments (base := ab 0 + 320#64) [8, 8, 4, 16, 16, 4, 312, 80] (by decide)
  have hsp1188 := ptsToUninit_eq_segments (base := ab 0 + 1188#64) [300, 8, 4, 1, 3, 8, 8, 8, 8, 8, 8] (by decide)
  dsimp only [UninitSegments, listNatSum] at hsp0 hsp320 hsp1188
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp0 hsp320 hsp1188
  rw [hsp0, hsp320, hsp1188]; dsimp only [Words36At]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  ipm enter as [hctxP, hu0, hu88, hu96, hu120, hu128, hu152, hu160, hu164, hu168,
    harg, hu320, hu328, hu336, hu340, hu356, hu372, hu376, hu688, hwk,
    hu792, h840, h1152, h1168, h1184, hu1188, hu1488, hu1496, hu1500, hu1501, hu1504, hu1512, hu1520,
    hu1528, hu1536, hu1544, hu1552, hprevBlk, hoptBack, hsm, hfr]
  ipm have [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15] consuming [harg] by
    Entails.of_eq (show DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr = _ from rfl)
  ipm have [pure hsm120, hsmVer, hsmBack] consuming [hsm] by
    signalMessage_peek_ver m.Block smPtr dqSm sm smAddrs
  -- `b10`: `prevCap ≠ -2` -> `b12`; `b12`: load `remotePtr`, `prevCap ≠ -1` -> `b13`
  v5_ipm_do prog_steps_block
  rd_br_true (simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; intro h; exact hpv_ne123.2.1 (by dsimp only [resultOkNeg2Word]; bv_omega))
  v5_ipm_do prog_steps_block
  rd_br_false (simp only [beq_iff_eq]; exact hpv_ne123.2.2)
  v5_ipm_do (prog_enter; refine rd_wpOps_undef fun vUndef hvTy => ?_; cases vUndef <;> cases hvTy; dsimp only [rdWpOps]; repeat (first | prog_pure | prog_load | prog_store))
  rd_exec 2, 5, 3, 1, (memcpy_in_rd .full (bs348.drop 36) E.hpl E.hctx),
      memcpyUninitSpec, [hu376, h840] by
    ipm goal split left []; · ipm goal pure; exact ⟨by simp [hl348], ab0_bound hab 376 312 (by decide), ab0_bound hab 840 312 (by decide)⟩
    ipm frame
  ipm intro _mret
  ipm intro [h376, h840', pure _hmret]
  -- Repack `[340..688]` into `u32 [340] ∗ u64 [344] ∗ ptsTo [352] bs336`
  have h340_pack : (ptsTo (ab 0 + 340#64) .full (leBytes128 (word128OfBytesLE (bs348.take 36) 0)) ∗
      ptsTo (ab 0 + 356#64) .full (leBytes128 (word128OfBytesLE ((bs348.take 36).drop 16) 0)) ∗
      ptsTo (ab 0 + 372#64) .full (leBytes32 (word32OfBytesLE ((bs348.take 36).drop 32) 0)) ∗
      ptsTo (ab 0 + 376#64) .full (bs348.drop 36)) =
      (ptsToU32 (ab 0 + 340#64) .full 0#32 ∗ ptsToU64 (ab 0 + 344#64) .full wOpt0 ∗ ptsTo (ab 0 + 352#64) .full bs336) := by
    have hw36 := (ptsTo_eq_words36 (ab 0 + 340#64) (bs := bs348.take 36) (by simp [hl348])).symm
    dsimp only [Words36At, ptsToU128, ptsToU32] at hw36; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hw36
    rw [← sepConj_assoc, ← sepConj_assoc,
        show ((ptsTo (ab 0 + 340#64) .full (leBytes128 (word128OfBytesLE (bs348.take 36) 0)) ∗
          ptsTo (ab 0 + 356#64) .full (leBytes128 (word128OfBytesLE ((bs348.take 36).drop 16) 0))) ∗
          ptsTo (ab 0 + 372#64) .full (leBytes32 (word32OfBytesLE ((bs348.take 36).drop 32) 0))) =
          (ptsTo (ab 0 + 340#64) .full (leBytes128 (word128OfBytesLE (bs348.take 36) 0)) ∗
            ptsTo (ab 0 + 356#64) .full (leBytes128 (word128OfBytesLE ((bs348.take 36).drop 16) 0)) ∗
            ptsTo (ab 0 + 372#64) .full (leBytes32 (word32OfBytesLE ((bs348.take 36).drop 32) 0))) by sep_perm, hw36]
    have happ := (ptsTo_append (addr := ab 0 + 340#64) (dq := .full) (bs1 := bs348.take 36) (bs2 := bs348.drop 36) (by simp [hl348])).symm
    rw [show (bs348.take 36).length = 36 by simp [hl348], List.take_append_drop] at happ
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at happ; rw [happ]; dsimp only [bs348]
    rw [List.append_assoc, ptsTo_append (addr := ab 0 + 340#64) (dq := .full) (by simp [hl336]),
        ptsTo_append (addr := (ab 0 + 340#64) + BitVec.ofNat 64 (leBytes32 0#32).length) (dq := .full) (by simp [hl336])]
    simp only [show (leBytes32 0#32).length = 4 by simp, show (leBytes64 wOpt0).length = 8 by simp, BitVec.add_assoc, BitVec.reduceAdd]; rfl
  ipm exit; refine Entails.trans (sepConj_mono_left _ (AtomSep.pers_elim _)) ?_
  dsimp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128]; simp only [↓reduceDIte]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (ab 0 + 340#64) .full (leBytes128 (word128OfBytesLE (bs348.take 36) 0)) ∗
      ptsTo (ab 0 + 356#64) .full (leBytes128 (word128OfBytesLE ((bs348.take 36).drop 16) 0)) ∗
      ptsTo (ab 0 + 372#64) .full (leBytes32 (word32OfBytesLE ((bs348.take 36).drop 32) 0)) ∗
      ptsTo (ab 0 + 376#64) .full (bs348.drop 36)) ∗ _) ?_
  rw [h340_pack]
  ipm enter as [[h340, h344, h352], hctxP', h336, h328, h320, h840'', h1152', h1168', h1184',
    hu0', hu88', hu96', hu120', hu128', hu152', hu160', hu164', hu168',
    ha0', ha1', ha2', ha3', ha4', ha5', ha6', ha7', ha8', ha9', ha10', ha11', ha12', ha13', ha14', ha15',
    hu688', hwk', hu792', hu1188', hu1488', hu1496', hu1500', hu1501', hu1504', hu1512', hu1520',
    hu1528', hu1536', hu1544', hu1552', hprevBlk', hoptBack', hsmVer', hsmBack', hfr']
  -- Finish `b13`: setup `DecClosureEnv`, `DecSpeVecOwn false`, `DecSpillSlots`, load `[344]` (`wOpt0`) & `smPtr + 112`
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
  -- Shared cleanup before `b60` or `b14`
  have hcleanup : (ctx ∗
      ptsTo (ab 0 + 320#64) .full (leBytes64 (BitVec.ofNat 64 prevCap)) ∗
      ptsTo (ab 0 + 328#64) .full (leBytes64 prevBuf) ∗
      ptsTo (ab 0 + 336#64) .full (leBytes32 0#32) ∗
      ptsToU32 (ab 0 + 340#64) .full 0#32 ∗
      ptsToU64 (ab 0 + 344#64) .full wOpt0 ∗ ptsTo (ab 0 + 352#64) .full bs336 ∗
      ptsTo (ab 0 + 840#64) .full (bs348.drop 36) ∗
      ptsToU128 (ab 0 + 1152#64) .full (word128OfBytesLE (bs348.take 36) 0) ∗
      ptsToU128 (ab 0 + 1168#64) .full (word128OfBytesLE ((bs348.take 36).drop 16) 0) ∗
      ptsToU32 (ab 0 + 1184#64) .full (word32OfBytesLE ((bs348.take 36).drop 32) 0) ∗
      ptsToUninit (ab 0) 88 ∗ ptsTo (ab 0 + 88#64) .full (leBytes64 sretPtr) ∗
      ptsToUninit (ab 0 + 96#64) 24 ∗ ptsTo (ab 0 + 120#64) .full (leBytes64 localPtr) ∗
      ptsToUninit (ab 0 + 128#64) 24 ∗ ptsTo (ab 0 + 152#64) .full (leBytes64 smPtr) ∗
      ptsToUninit (ab 0 + 160#64) 4 ∗
      ptsTo (ab 0 + 164#64) .full (leBytes32 (sm.messageVersion.zeroExtend 32)) ∗
      ptsToUninit (ab 0 + 168#64) 24 ∗
      ptsToU64 (ab 0 + 192#64) .full smPtr ∗ ptsToU64 (ab 0 + 200#64) .full remotePtr ∗
      ptsToU64 (ab 0 + 208#64) .full localPtr ∗ ptsToU64 (ab 0 + 216#64) .full sessPtr ∗
      ptsToU64 (ab 0 + 224#64) .full (pl.atomAddr ExtDepsStoresLayout.sessionStoreVtAtom.id) ∗
      ptsToU64 (ab 0 + 232#64) .full idPtr ∗
      ptsToU64 (ab 0 + 240#64) .full (pl.atomAddr ExtDepsStoresLayout.identityStoreVtAtom.id) ∗
      ptsToU64 (ab 0 + 248#64) .full (ab 0 + 3727#64) ∗
      ptsToU64 (ab 0 + 256#64) .full smPtr ∗ ptsToU64 (ab 0 + 264#64) .full remotePtr ∗
      ptsToU64 (ab 0 + 272#64) .full localPtr ∗ ptsToU64 (ab 0 + 280#64) .full sessPtr ∗
      ptsToU64 (ab 0 + 288#64) .full (pl.atomAddr ExtDepsStoresLayout.sessionStoreVtAtom.id) ∗
      ptsToU64 (ab 0 + 296#64) .full idPtr ∗
      ptsToU64 (ab 0 + 304#64) .full (pl.atomAddr ExtDepsStoresLayout.identityStoreVtAtom.id) ∗
      ptsToU64 (ab 0 + 312#64) .full (ab 0 + 3727#64) ∗
      ptsToUninit (ab 0 + 688#64) 80 ∗ DecWakerCtx (ab 0) pl ∗
      ptsToUninit (ab 0 + 792#64) 48 ∗ ptsToUninit (ab 0 + 1188#64) 300 ∗
      ptsTo (ab 0 + 1488#64) .full (leBytes64 remotePtr) ∗ ptsToUninit (ab 0 + 1496#64) 4 ∗
      ptsTo (ab 0 + 1500#64) .full [2#8] ∗
      ptsToUninit (ab 0 + 1501#64) 3 ∗
      ptsTo (ab 0 + 1504#64) .full (leBytes64 (ab 0 + 1500#64)) ∗
      ptsTo (ab 0 + 1512#64) .full (leBytes64 smPtr) ∗
      ptsTo (ab 0 + 1520#64) .full (leBytes64 (ab 0 + 1488#64)) ∗
      ptsTo (ab 0 + 1528#64) .full (leBytes64 0#64) ∗
      ptsTo (ab 0 + 1536#64) .full (leBytes64 8#64) ∗
      ptsTo (ab 0 + 1544#64) .full (leBytes64 0#64) ∗
      ptsToUninit (ab 0 + 1552#64) 2192 ∗
      (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗
      ((ptsToU64 (ab 0 + 344#64) .full wOpt0 ∗ ptsTo (ab 0 + 352#64) .full bs336) -∗
        OptSessionStructureOwn m.Block (ab 0 + 344#64) .full curr) ∗
      ptsToU8 (smPtr + 112#64) dqSm sm.messageVersion ∗
      (ptsToU8 (smPtr + 112#64) dqSm sm.messageVersion -∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs) ∗
      Frame) ⊢
      |==> (ctx ∗ DecSpillSlots (ab 0) sretPtr localPtr smPtr (sm.messageVersion.zeroExtend 32) ∗
        DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
        OptSessionStructureOwn m.Block (ab 0 + 344#64) .full curr ∗
        ptsToUninit (ab 0 + 688#64) 80 ∗ DecWakerCtx (ab 0) pl ∗
        ptsToUninit (ab 0 + 792#64) 696 ∗ DecClosureEnv (ab 0) smPtr remotePtr ∗
        DecSpeVecOwn m.Block (ab 0) false ∗ ptsToUninit (ab 0 + 1552#64) 2192 ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗ Frame) := by
    have hforgMid : (ptsTo (ab 0 + 840#64) .full (bs348.drop 36) ∗
        ptsToU128 (ab 0 + 1152#64) .full (word128OfBytesLE (bs348.take 36) 0) ∗
        ptsToU128 (ab 0 + 1168#64) .full (word128OfBytesLE ((bs348.take 36).drop 16) 0) ∗
        ptsToU32 (ab 0 + 1184#64) .full (word32OfBytesLE ((bs348.take 36).drop 32) 0)) ⊢
        |==> (ptsToUninit (ab 0 + 840#64) 312 ∗ ptsToUninit (ab 0 + 1152#64) 36) := by
      have hw : (ptsToU128 (ab 0 + 1152#64) .full (word128OfBytesLE (bs348.take 36) 0) ∗
          ptsToU128 (ab 0 + 1168#64) .full (word128OfBytesLE ((bs348.take 36).drop 16) 0) ∗
          ptsToU32 (ab 0 + 1184#64) .full (word32OfBytesLE ((bs348.take 36).drop 32) 0)) =
          Words36At (ab 0 + 1152#64) (bs348.take 36) := by
        dsimp only [Words36At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 840#64) .full (bs348.drop 36) ∗ _) ?_
      rw [hw]
      exact bupd_pair (stackFrame_ptsTo_to_uninit_len (by simp [hl348]))
        (bupd_forget_words36 (ab 0 + 1152#64) (by simp [hl348]))
    have hm792 := ptsToUninit_eq_segments (base := ab 0 + 792#64) [48, 312, 36, 300] (by decide)
    dsimp only [UninitSegments, listNatSum] at hm792; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm792
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hforgMid)
      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
    have hpackPrev := pack_empty_vecVec_from_parts m.Block (ab 0 + 320#64) prevBuf prevCap
      (ab0_bound hab 320 24 (by decide)) hpv_lt hpv_24 hpv_ne hpv_al hpv_bnd
    dsimp only [ptsToU64, ptsToU32] at hpackPrev
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpackPrev
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ hpackPrev) ?_)
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (sepImp_mp
      (ptsToU64 (ab 0 + 344#64) .full wOpt0 ∗ ptsTo (ab 0 + 352#64) .full bs336)
      (OptSessionStructureOwn m.Block (ab 0 + 344#64) .full curr))) ?_)
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (sepImp_mp
      (ptsToU8 (smPtr + 112#64) dqSm sm.messageVersion)
      (SignalMessageOwn m.Block smPtr dqSm sm smAddrs))) ?_)
    rw [hm792]; dsimp only [DecSpillSlots, DecArgSlots, DecClosureEnv, DecSpeVecOwn, ptsToU64, ptsToU32, ptsToU8]
    sep_perm
  by_cases hopt : wOpt0 + 1#64 = 0#64
  · rd_br_true (rw [beq_iff_eq]; exact hopt)
    ipm exit; refine Entails.trans (sepConj_mono_left _ (AtomSep.pers_elim _)) ?_
    refine Entails.trans ?_ rd_bupd_elim
    exact Entails.trans (Entails.trans (by
      dsimp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128]; simp only [↓reduceDIte]
      rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 sm.messageVersion) = sm.messageVersion.zeroExtend 32 by bv_omega]
      sep_perm) hcleanup) (bupd_mono (hk_none hopt _ _ _))
  · rd_br_false (simp only [beq_iff_eq]; exact hopt)
    ipm exit; refine Entails.trans (sepConj_mono_left _ (AtomSep.pers_elim _)) ?_
    refine Entails.trans ?_ rd_bupd_elim
    exact Entails.trans (Entails.trans (by
      dsimp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128]; simp only [↓reduceDIte]
      rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 sm.messageVersion) = sm.messageVersion.zeroExtend 32 by bv_omega]
      sep_perm) hcleanup) (bupd_mono (hk_some hopt _ _ _ _))

set_option maxHeartbeats 600000 in
/-- End-to-end V5 dispatch from `b10` when `load_session` returned `Ok(Some (SessionRecord { prev := [], curr }))`. -/
theorem dec_loaded_some_b10_v5 {F : ShaCompress} {K : MlKem} {abortEnv abortPre : SepProp}
    (E : RdEnv (ctx := ctx) m F K pops sops abortEnv abortPre)
    (hpool : RatchetSmallPool onExit pl ctx m)
    {sp0 sretPtr fp smPtr remotePtr localPtr sessPtr idPtr nextPtr prevBuf wOpt0 : BitVec 64}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {pa sa paOrig saOrig prevCap : Nat}
    {dqSm dqR dqL dqFs dqTape : Dfrac} {tree : FsTree}
    {sm : SignalMessage} {smAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges} {tape bs336 : List (BitVec 8)}
    {curr : Option ProtoSessionData}
    (hab : RdHab sp0 ab) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hsm_ne : smPtr ≠ 0#64) (hsm_al : smPtr.toNat % 8 = 0) (hsm_addrs : smAddrs = sm.addresses)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0)
    (hloc_ne : localPtr ≠ 0#64) (hloc_al : localPtr.toNat % 8 = 0)
    (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrName_le : rName.length ≤ 8180)
    (hdvr_id : DirValidRead tree identitiesDirBytes chIdPeers rName)
    (hch_peers : chIdPeers.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hpv_lt : prevCap < 2 ^ 63) (hpv_24 : 24 * prevCap < 2 ^ 63)
    (hpv_ne : prevBuf ≠ 0#64) (hpv_al : prevBuf.toNat % 8 = 0)
    (hpv_bnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64) (hl336 : bs336.length = 336)
    (hwOpt : match curr with | none => wOpt0 = vecNoneNicheWord | some _ => IsVecCapWord wOpt0)
    (hdom_curr : ∀ sd, curr = some sd →
      SessionStructureCloneBounded sd ∧ amortizedSessionClonePhysCost sd ≤ 33554432 ∧
      amortizedSessionCloneSlotsCost sd ≤ 16384 ∧
      (∀ pt sd'' rik, evalTryDecryptWithState F K pops sd sm rName rDev lName lDev tape = .ok (pt, sd'', rik) → sops.sessSerBounded [] (some sd'')) ∧
      TryDecryptWithStateBounded F K pops sd sm rName lName tape ∧
      pops.tryDecryptPred sd sm .whisper rName rDev lName lDev tape ∧
      pops.allowSetSessionState ∧
      (∀ selfS tr, pops.trExtract sd selfS = .ok tr → ¬ sd.remoteIdentityPublic.isEmpty ∧ decodeIdentityKey sd.remoteIdentityPublic = .ok tr.remoteIdentityKey))
    (hpanic_fs : (ratchetDecLoadedEval F K pops sops tree.entries sm rName rDev lName lDev chIdOwn chIdPeers chSess tape curr).isPanic = true → dqFs = .full)
    (hpa : SMALL_POOL_ENTRY_PHYS + 33554432 + tryDecryptPhysCost pops sm.ciphertext.length +
      max (pops.callPhys + mallocPhysCost 17) (3 * 2165000 + 2 * sops.pollPhys + sops.sessPollPhys) ≤ pa)
    (hsa : SMALL_POOL_ENTRY_SLOTS + 16384 + tryDecryptSlotsCost pops sm.ciphertext.length +
      max (pops.callSlots + mallocSlotsCost 17) (3 * 128 + 2 * sops.pollSlots + sops.sessPollSlots) ≤ sa)
    (hpa_orig : paOrig ≤ pa - (SMALL_POOL_ENTRY_PHYS + 33554432 + tryDecryptPhysCost pops sm.ciphertext.length +
      max (pops.callPhys + mallocPhysCost 17) (3 * 2165000 + 2 * sops.pollPhys + sops.sessPollPhys)))
    (hsa_orig : saOrig ≤ sa - (SMALL_POOL_ENTRY_SLOTS + 16384 + tryDecryptSlotsCost pops sm.ciphertext.length +
      max (pops.callSlots + mallocSlotsCost 17) (3 * 128 + 2 * sops.pollSlots + sops.sessPollSlots)))
    (hret : (|==> (ptsToUninit (ab 0) 3744 ∗
      DecSignalPost m sretPtr smPtr remotePtr localPtr sessPtr idPtr
        dqSm dqR dqL dqFs dqTape tree sm smAddrs rName rDev lName lDev paOrig saOrig
        (ratchetDecLoadedEval F K pops sops tree.entries sm rName rDev lName lDev chIdOwn chIdPeers chSess tape curr))) ⊢ retPost []) :
    let loadedRes := ratchetDecLoadedEval F K pops sops tree.entries sm rName rDev lName lDev chIdOwn chIdPeers chSess tape curr
    let bs348 := leBytes32 0#32 ++ leBytes64 wOpt0 ++ bs336
    (ctx ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 192 ∗
      DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
      ptsToUninit (ab 0 + 320#64) 448 ∗ DecWakerCtx (ab 0) pl ∗
      ptsToUninit (ab 0 + 792#64) 48 ∗ ptsTo (ab 0 + 840#64) .full (bs348.drop 36) ∗
      Words36At (ab 0 + 1152#64) (bs348.take 36) ∗ ptsToUninit (ab 0 + 1188#64) 364 ∗
      ptsToUninit (ab 0 + 1552#64) 2192 ∗
      (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗
      ((ptsToU64 (ab 0 + 344#64) .full wOpt0 ∗ ptsTo (ab 0 + 352#64) .full bs336) -∗
        OptSessionStructureOwn m.Block (ab 0 + 344#64) .full curr) ∗
      SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
      CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
      fsTreeOwn dqFs tree ∗ m.Heap pa sa ∗ (if loadedRes.isPanic then abortEnv else emp)) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 10
        [.int .w64 (BitVec.ofNat 64 prevCap), .int .w64 sretPtr, .int .w64 fp, .int .w64 0#64,
         .int .w64 (pl.atomAddr loadSessionFutVtAtom.id), .int .w64 (ab 0 + 1552#64), .int .w64 prevBuf] := by
  intro loadedRes bs348
  let msgVer32 := sm.messageVersion.zeroExtend 32
  refine Entails.trans (by dsimp only [bs348]; sep_perm)
    (dec_loaded_step_b10_v5 E (sretPtr := sretPtr) (fp := fp) (smPtr := smPtr)
      (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
      (prevBuf := prevBuf) (wOpt0 := wOpt0) (prevCap := prevCap) (dqSm := dqSm) (sm := sm)
      (smAddrs := smAddrs) (bs336 := bs336) (curr := curr)
      (Frame := ptsToUninit sretPtr 48 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
        fsTreeOwn dqFs tree ∗ m.Heap pa sa ∗ (if loadedRes.isPanic then abortEnv else emp))
      hab hpv_lt hpv_24 hpv_ne hpv_al hpv_bnd hl336
      (fun hopt p0 p1 p2 => by
        cases curr with
        | some sd => exfalso; exact (isVecCapWord_ne_neg123 hwOpt).2.2 hopt
        | none =>
          have hld_err : loadedRes = .err := rfl
          rw [hld_err]; simp only [show HrmEval.err.isPanic = false from rfl, Bool.false_eq_true, ↓reduceIte, sepConj_emp]
          exact Entails.trans (by dsimp only [msgVer32]; sep_perm)
            (dec_fail_from_b60_v5 E (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr)
              (sessPtr := sessPtr) (idPtr := idPtr) (msgVer32 := msgVer32) (pa := pa) (sa := sa)
              (curr := none) (hasErr := false)
              (Frame := SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
                CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
                DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
                DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
                DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
                CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree)
              hab hsret_48 (have := mallocPhysCost_le_linear 17; by omega) (have := mallocSlotsCost_le_const 17; by omega)
              (by simpa only [loadedRes, hld_err] using hret)
              fun pa' sa' hpa' hsa' => Entails.trans (by sep_perm)
                (decSignalPost_err (c1 := chIdOwn) (c2 := chIdPeers) (c3 := chSess) (np' := nextPtr) (tp' := tape)
                  (pa := pa') (sa := sa') rfl
                  (have := mallocPhysCost_le_linear 17; by omega)
                  (have := mallocSlotsCost_le_const 17; by omega))))
      (fun hopt v19 v20 v21 v22 => by
        cases curr with
        | none =>
          exfalso; apply hopt; rw [hwOpt]; decide
        | some sd =>
          obtain ⟨hcl_bnd, hcl_pa, hcl_sa, hser_all, htry_bnd, htd_pred, hset, hrik_all⟩ := hdom_curr sd rfl
          obtain ⟨PoolHeap, hpoolFor⟩ := hpool
          have hsp0 := ptsToUninit_eq_segments (base := ab 0) [8, 8, 8, 4, 4, 8, 4, 4, 8, 8, 8, 8, 4, 4] (by decide)
          have hsp96 := ptsToUninit_eq_segments (base := ab 0 + 96#64) [8, 16] (by decide)
          have hsp128 := ptsToUninit_eq_segments (base := ab 0 + 128#64) [8, 16] (by decide)
          have hsp168 := ptsToUninit_eq_segments (base := ab 0 + 168#64) [8, 8, 8] (by decide)
          have hsp1552 := ptsToUninit_eq_segments (base := ab 0 + 1552#64) [104, 1256, 96, 256, 344, 136] (by decide)
          have hmerg1552 := ptsToUninit_eq_segments (base := ab 0 + 1552#64) [104, 1256, 96, 256] (by decide)
          dsimp only [UninitSegments, listNatSum] at hsp0 hsp96 hsp128 hsp168 hsp1552 hmerg1552
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp0 hsp96 hsp128 hsp168 hsp1552 hmerg1552
          -- Enter `RatchetSmallPoolFor` heap (`pa - SMALL_POOL_ENTRY_PHYS`, `sa - SMALL_POOL_ENTRY_SLOTS`)
          let paP := pa - SMALL_POOL_ENTRY_PHYS
          let saP := sa - SMALL_POOL_ENTRY_SLOTS
          let paCl := paP - amortizedSessionClonePhysCost sd
          let saCl := saP - amortizedSessionCloneSlotsCost sd
          have hpaE : paP + SMALL_POOL_ENTRY_PHYS = pa := by dsimp only [paP]; omega
          have hsaE : saP + SMALL_POOL_ENTRY_SLOTS = sa := by dsimp only [saP]; omega
          refine Entails.trans (by rw [← hpaE, ← hsaE]; sep_perm)
            (Entails.trans (sepConj_mono_left _ (hpoolFor.enter paP saP)) ?_)
          rw [optSessionStructure_some_eq, hsp1552]
          dsimp only [DecSpillSlots]
          rw [hsp0, hsp96, hsp128, hsp168]
          refine Entails.trans (by dsimp only [CloneScratchUninit, paP, saP, msgVer32]; sep_perm)
            (dec_inline_session_clone_v5 hpoolFor E.hpl E.hctx E.hs.runtimeCtx hab retPost tailPost
              v19 v20 fp v21 v22 msgVer32 paP saP sd
              (ctx ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 24#64) 4 ∗
                ptsToUninit (ab 0 + 80#64) 4 ∗ ptsToU64 (ab 0 + 88#64) .full sretPtr ∗
                ptsToUninit (ab 0 + 104#64) 16 ∗ ptsToU64 (ab 0 + 120#64) .full localPtr ∗
                ptsToUninit (ab 0 + 136#64) 16 ∗ ptsToU64 (ab 0 + 152#64) .full smPtr ∗
                ptsToUninit (ab 0 + 160#64) 4 ∗ ptsToUninit (ab 0 + 184#64) 8 ∗
                DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
                RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
                ptsToUninit (ab 0 + 688#64) 80 ∗ DecWakerCtx (ab 0) pl ∗
                ptsToUninit (ab 0 + 792#64) 696 ∗ DecClosureEnv (ab 0) smPtr remotePtr ∗
                DecSpeVecOwn m.Block (ab 0) false ∗ ptsToUninit (ab 0 + 1656#64) 1256 ∗
                ptsToUninit (ab 0 + 3008#64) 256 ∗ ptsToUninit (ab 0 + 3608#64) 136 ∗
                SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
                CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
                DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
                DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
                DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
                CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
                fsTreeOwn dqFs tree ∗ (if loadedRes.isPanic then abortEnv else emp))
              hcl_bnd (by dsimp only [paP]; omega) (by dsimp only [saP]; omega)
              (fun hne => by
                have hld_err : loadedRes = .err := by
                  dsimp only [loadedRes, ratchetDecLoadedEval]
                  have hneB : ((if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) != sm.messageVersion.zeroExtend 32) = true := by
                    dsimp only [msgVer32] at hne
                    cases hv0 : (sd.sessionVersion == 0#32)
                    · simp only [beq_eq_false_iff_ne] at hv0; simp only [hv0, ↓reduceIte] at hne
                      rw [bne_iff_ne]; exact hne
                    · simp only [beq_iff_eq] at hv0; simp only [hv0, ↓reduceIte] at hne
                      rw [bne_iff_ne]; exact hne
                  rw [hneB]; rfl
                refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (hpoolFor.exit paCl saCl)) ?_)
                rw [hld_err]; simp only [show HrmEval.err.isPanic = false from rfl, Bool.false_eq_true, ↓reduceIte, sepConj_emp]
                refine Entails.trans (by
                  dsimp only [CloneScratchUninit, DecSpillSlots, OptSessionStructureOwn, paCl, saCl, paP, saP]
                  rw [hsp0, hsp96, hsp128, hsp168, hmerg1552]; sep_perm)
                  (dec_ver_mismatch_b56_v5 E
                    (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
                    (msgVer32 := msgVer32) (pa := paCl) (sa := saCl) (curr := some sd) (sd' := sd)
                    (Frame := SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
                      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
                      DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
                      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
                      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
                      CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree)
                    hab hsret_48
                    (have := mallocPhysCost_le_linear 17; by dsimp only [paCl, paP]; omega)
                    (have := mallocSlotsCost_le_const 17; by dsimp only [saCl, saP]; omega)
                    (by simpa only [loadedRes, hld_err] using hret)
                    fun pa' sa' hpa' hsa' => Entails.trans (by sep_perm)
                      (decSignalPost_err (c1 := chIdOwn) (c2 := chIdPeers) (c3 := chSess) (np' := nextPtr) (tp' := tape)
                        (pa := pa') (sa := sa') rfl
                        (have := mallocPhysCost_le_linear 17; by dsimp only [paCl, paP] at hpa'; omega)
                        (have := mallocSlotsCost_le_const 17; by dsimp only [saCl, saP] at hsa'; omega))))
              (fun heq v0 v1 v3 v4 v5 => by
                have hld_eq : loadedRes = ratchetDecAfterTryEval sops tree.entries rName rDev chIdOwn chIdPeers chSess
                    (evalTryDecryptWithState F K pops sd sm rName rDev lName lDev tape) := by
                  dsimp only [loadedRes, ratchetDecLoadedEval]
                  have hneB : ((if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) != sm.messageVersion.zeroExtend 32) = false := by
                    dsimp only [msgVer32] at heq
                    cases hv0 : (sd.sessionVersion == 0#32)
                    · simp only [beq_eq_false_iff_ne] at hv0; simp only [hv0, ↓reduceIte] at heq
                      rw [bne_eq_false_iff_eq]; exact heq
                    · simp only [beq_iff_eq] at hv0; simp only [hv0, ↓reduceIte] at heq
                      rw [bne_eq_false_iff_eq]; exact heq
                  rw [hneB]; rfl
                refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (hpoolFor.exit paCl saCl)) ?_)
                rw [hld_eq, ratchetDecAfterTryEval_isPanic]
                refine Entails.trans (by
                  dsimp only [CloneScratchUninit, DecSpillSlots, OptSessionStructureOwn, paCl, saCl, paP, saP]
                  rw [hsp0, hsp96, hsp128, hsp168, hmerg1552]; sep_perm)
                  (dec_try_and_tail_b50_v5 E
                    (sretPtr := sretPtr) (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr)
                    (sessPtr := sessPtr) (idPtr := idPtr) (nextPtr := nextPtr) (msgVer32 := msgVer32)
                    (dqSm := dqSm) (dqR := dqR) (dqL := dqL) (dqFs := dqFs) (dqTape := dqTape) (tree := tree)
                    (sm := sm) (smAddrs := smAddrs) (rName := rName) (rDev := rDev) (lName := lName) (lDev := lDev)
                    (chIdOwn := chIdOwn) (chIdPeers := chIdPeers) (chSess := chSess) (tape := tape)
                    (pa := paCl) (sa := saCl) (paOrig := paOrig) (saOrig := saOrig) (sd := sd)
                    hab hsret_48 hsm_ne hsm_al hsm_addrs hrem_ne hrem_al hloc_ne hloc_al hid_80 hrName_le
                    hdvr_id hch_peers hch_sess hser_all htry_bnd htd_pred hset hrik_all
                    (fun hp => hpanic_fs (by change loadedRes.isPanic = true; rw [hld_eq, ratchetDecAfterTryEval_isPanic]; exact hp))
                    (by dsimp only [paCl, paP]; omega) (by dsimp only [saCl, saP]; omega)
                    (by dsimp only [paCl, paP]; omega) (by dsimp only [saCl, saP]; omega)
                    (by simpa only [loadedRes, hld_eq] using hret))))))

end

end LibsignalBinary.Proofs.Cli.RatchetDecrypt4a
