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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt2 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.NatTail.Bug37TryDecrypt -- proof-setup: allow-public-import
import ProofLib.Core.V4.Tactics
import ProofLib.Arm64.V4.Arm64AtomBridge
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.Cli.SmallClonePool1
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt4
import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0
import LibsignalBinary.Proofs.Cli.RatchetDecrypt3a
import LibsignalBinary.Proofs.Cli.RatchetDecrypt4a
import GeneratedLean.CliAtoms
import GeneratedLean.VDec.CliV5RatchetDecryptDecomp

/-!
# Panic-Only `libsignal_cli_ratchet::decrypt_signal` Proof for `Natural/Bug37` (`NatTail.Bug37Decrypt`)

Proves `bug37_decrypt_signal_ok` along `Natural/Bug37`'s underflow-panic path via ProofLib V5
(`cliRatchetDecrypt_l1`):
`load_session` (`.ok (some ([], some sd))`) → session version match → inline `SessionStructure`
clone (`RatchetDecrypt2.dec_inline_session_clone_v5`) → `Bug37TryDecrypt.bug37_ratchet_try_decrypt_ok`
→ `SIGABRT`, requiring zero `CliExtProtocol` and zero `CliExtStoresSpqr`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace BugInjection.Proofs.Computational.NatTail.Bug37Decrypt

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  AbiCallOk AbiSpec CalleeSavedPreserved Dfrac Entails MachineRegs Reaches
  SepPersistent SepProp StackBelow bupd_frame_r emp emp_sepConj fdCredit fsTreeOwn
  ptsTo ptsToU128 ptsToU32 ptsToU64 ptsToU8 ptsToUninit ptsTo_append
  pure_sepConj_elim_left regsOwn sepConj_assoc sepConj_comm sepConj_emp
  sepConj_elim_left sepConj_elim_right sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_intro sepImp_intro sepImp_mp sepOr_elim
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 ProofLib.Arm64.V4
open ProofLib.Arm64.V5 (aapcs64GprVals)
open CryptoGames.LibsignalSession (SignalMessage)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  OptBoxSliceOwn OptSessionStructureOwn ProtocolAddressOwn ProtoSessionData
  PublicKeyAt RustBoxSliceOwn RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  SessionRecordRawOwn SessionStructureOwn SignalMessageOwn
  resultOkNeg2Word vecNoneNicheWord
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmPlacement CliRatchetDecryptLoadedCtx ratchetDecryptSignalSym
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliAddressOwn CliAddressRef DirOwn addressTextBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  BoxedFuture24AddrOwn DirValidRead DynFutureVtableLoaded LoadSessionPollResultOwn
  cliDropGlueGetIdentityClosureAtom dirGetOpt evalLoadSession identityStoreVtAtom
  loadSessionFutVtAtom loadSessionPollAtom loadSessionSym noopRetSpec
  sessionStoreVtAtom sessionsDirBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed24AddrTraitSpec loadSessionPollSpec loadSessionSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (
  SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  SessionStructureCloneBounded amortizedSessionClonePhysCost
  amortizedSessionCloneSlotsCost decryptSignalAtom tryDecryptWithStateAtom
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  memcpy_in_rd ptsToU64_pair_eq pure_eq_emp
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  dealloc_no_refund_in_hrm_ctx freeBlockNoRefundSpec
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  IsVecCapWord relocHead_sessionStructure
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt4 (cliAddressOwn_as_ref)
open LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 (cliAddressOwn_as_protocolAddr)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt1 (
  RatchetSmallPool sepImp_mp_swap
)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt2 (
  CloneScratchUninit DecArgSlots DecClosureEnv DecWakerCtx RdHab
  ab0_align8 ab0_bound ab0_ne_zero dec_inline_session_clone_v5
  rdCheckCalleeGpr rdCheckIndGpr rdCheckIndSret
  rdEnvCtx rdMcs rdRegsOfGprs rdRegsOfSret rdSymAddr rdWpBlock rdWpOps
  rd_bupd_elim rd_callees_sym_unique rd_dataRefs_resolve_ok rd_envs_rhs
  rd_ext_sound rd_indCalls_ok rd_syms_resolve_ok rd_wpBlock_elimBupd_of_pures_load
  rd_wp_abi_0 rd_wp_abi_1 rd_wp_ind_1 rd_wp_ind_2 rd_wp_ind_sret u_merge u_split u_split_ab
)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3a (
  DecSpeVecOwn Words36At bupd_forget_u64_3 bupd_pair bupd_u8_to_uninit bupd_u32_to_uninit
  bupd_u64_to_uninit bupd_u128_to_uninit bupd_words36_to_uninit ctx_extract
  ptsTo_eq_words36 vt_slot_load_session
)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt4a (split_u64_zero_u32_pair)
open LibsignalBinary.Generated.Cli (
  cst8Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom
)
open GeneratedLean.VDec.CliV5RatchetDecryptDecomp (
  cliRatchetDecrypt_atom_ok cliRatchetDecrypt_cc cliRatchetDecrypt_ccTable
  cliRatchetDecrypt_hints cliRatchetDecrypt_l1 cliRatchetDecrypt_no_tpidr
)
open BugInjection.Proofs.Computational.NatTail.Bug37TryDecrypt (
  Bug37TryDecryptDom bug37TdPhys bug37TdSlots bug37TdStack bug37TdMcs bug37TryDecryptSpec
)

/-! ## 1. Minimal Store & `try_decrypt_with_state` Dependency Bundle & Spec -/

/-- Exact 4 store contracts needed to load the session before entering `Bug37TryDecrypt`
(matching the corresponding fields of `CliExtStoresSpqr`, with zero `spqr`/`kyber` deps). -/
structure Bug37DecryptStoreDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sops : CliStoresSpqrOps) : Prop where
  load_session_ok : ∀ s a pa sa,
    AbiCallOk onExit (pl.symAddr loadSessionSym) ctx (loadSessionSpec m s a pa sa)
  vt_load_session : ctx ⊢ DynFutureVtableLoaded pl loadSessionFutVtAtom loadSessionPollAtom 24
  poll_load_session_ok : ∀ sr fp sp ap d1 d2 d3 e ch nm dv pa sa,
    AbiCallOk onExit (pl.atomAddr loadSessionPollAtom.id) ctx
      (loadSessionPollSpec m sops.sessDec sops.sessDeserBounded sr fp sp ap d1 d2 d3 e ch nm dv
        pa sa sops.sessPollPhys sops.sessPollSlots sops.pollStack)
  fut_drop_noop_ok :
    AbiCallOk onExit (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ctx noopRetSpec

/-- Domain predicate selecting `Natural/Bug37`'s whisper `decrypt_signal` panic path. -/
@[expose] def Bug37DecryptDom (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (tree : FsTree) (sm : SignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8))
    (chSess : DirChanges) : Prop :=
  rName.length ≤ 8180 ∧
  DirValidRead tree sessionsDirBytes chSess (addressTextBytes rName rDev) ∧
  (∀ bs, dirGetOpt tree.entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
    bs ≠ [] → sops.sessDeserBounded bs) ∧
  ∃ sd : ProtoSessionData,
    evalLoadSession sops.sessDec tree.entries chSess rName rDev = some (some ([], some sd)) ∧
    SessionStructureCloneBounded sd ∧
    amortizedSessionClonePhysCost sd ≤ 33554432 ∧
    amortizedSessionCloneSlotsCost sd ≤ 16384 ∧
    (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) = sm.messageVersion.zeroExtend 32 ∧
    Bug37TryDecryptDom pops sd sm rName lName

@[expose] def bug37DecPhys (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  mallocPhysCost 24 + sops.sessPollPhys + SMALL_POOL_ENTRY_PHYS + 33554432 + bug37TdPhys pops

@[expose] def bug37DecSlots (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  mallocSlotsCost 24 + sops.sessPollSlots + SMALL_POOL_ENTRY_SLOTS + 16384 + bug37TdSlots pops

@[expose] def bug37DecStack (mStack fStack : Nat) (pops : CliProtocolModelOps)
    (sops : CliStoresSpqrOps) : Nat :=
  3856 + (12528 + mStack + fStack + pops.callStack + sops.pollStack)

/-- Panic-only `AbiSpec` for `libsignal_cli_ratchet::decrypt_signal` on `Bug37DecryptDom`. -/
@[expose] def bug37DecryptSignalSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (abortEnv : SepProp)
    (sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64)
    (dqSm dqR dqL : Dfrac) (tree : FsTree)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chSess : DirChanges) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := bug37DecStack m.mallocStackNeed m.freeStackNeed pops sops
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = smPtr ∧ rb.x1 = remotePtr ∧ rb.x2 = localPtr ∧
      rb.x3 = sessPtr ∧ rb.x4 = pl.atomAddr sessionStoreVtAtom.id ∧
      rb.x5 = idPtr ∧ rb.x6 = pl.atomAddr identityStoreVtAtom.id ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      smPtr ≠ 0#64 ∧ smPtr.toNat % 8 = 0 ∧
      remotePtr ≠ 0#64 ∧ remotePtr.toNat % 8 = 0 ∧
      localPtr ≠ 0#64 ∧ localPtr.toNat % 8 = 0 ∧
      Bug37DecryptDom pops sops tree sm rName rDev lName chSess ∧
      bug37DecPhys pops sops ≤ physAvail ∧ bug37DecSlots pops sops ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
    CliAddressOwn m.Block remotePtr dqR rName rDev ∗
    CliAddressOwn m.Block localPtr dqL lName lDev ∗
    DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
    openatCap ∗ fsTreeOwn .full tree ∗ m.Heap physAvail slotsAvail ∗ abortEnv
  post := fun _ _ => ⌜False⌝

@[simp] theorem bug37DecryptSignalSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (abortEnv : SepProp) (sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64)
    (dqSm dqR dqL : Dfrac) (tree : FsTree)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chSess : DirChanges) (pa sa : Nat) :
    (bug37DecryptSignalSpec m pops sops abortEnv sretPtr smPtr remotePtr localPtr sessPtr idPtr
      dqSm dqR dqL tree sm smAddrs rName rDev lName lDev chSess pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem bug37DecryptSignalSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (abortEnv : SepProp) (sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64)
    (dqSm dqR dqL : Dfrac) (tree : FsTree)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chSess : DirChanges) (pa sa : Nat) :
    (bug37DecryptSignalSpec m pops sops abortEnv sretPtr smPtr remotePtr localPtr sessPtr idPtr
      dqSm dqR dqL tree sm smAddrs rName rDev lName lDev chSess pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. V5 Lowering Bridge & Panic Proof (`b0 → b6 → b10 → b14 → b50 → try_decrypt_with_state`) -/

private theorem isVecCapWord_ne_neg123 {w : BitVec 64} (hw : IsVecCapWord w) :
    w ≠ (-3#64 : BitVec 64) ∧ w ≠ resultOkNeg2Word ∧ w + 1#64 ≠ 0#64 := by
  rcases hw with ⟨hne1, hne2, hne3⟩; refine ⟨hne3, hne2, fun h1 => hne1 ?_⟩
  dsimp only [vecNoneNicheWord]; bv_omega

private theorem signalMessage_peek_ver (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (sm : SignalMessage) (addrs : Option (List (BitVec 8))) :
    SignalMessageOwn block ptr dq sm addrs ⊢
      ⌜ptr.toNat + 120 ≤ 2 ^ 64⌝ ∗ ptsToU8 (ptr + 0x70#64) dq sm.messageVersion ∗
      (ptsToU8 (ptr + 0x70#64) dq sm.messageVersion -∗ SignalMessageOwn block ptr dq sm addrs) := by
  unfold SignalMessageOwn
  refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨hbnd, hpad⟩ => ?_
  rw [pure_eq_emp hbnd, emp_sepConj]
  let Rest := RustVecU8Own block ptr dq sm.pqRatchet ∗
    RustBoxSliceOwn block (ptr + 0x18#64) dq sm.ciphertext ∗
    RustBoxSliceOwn block (ptr + 0x28#64) dq sm.serialized ∗
    PublicKeyAt (ptr + 0x38#64) dq sm.senderRatchetKey ∗
    OptBoxSliceOwn block (ptr + 0x58#64) dq addrs ∗
    ptsToU32 (ptr + 0x68#64) dq sm.counter ∗
    ptsToU32 (ptr + 0x6c#64) dq sm.previousCounter ∗ ptsTo (ptr + 0x71#64) dq pad
  refine Entails.trans
    (by dsimp only [Rest]; sep_perm : _ ⊢ ptsToU8 (ptr + 0x70#64) dq sm.messageVersion ∗ Rest)
    (sepConj_mono_right _ (sepImp_intro ?_))
  dsimp only [Rest]; refine Entails.trans ?_ (sepExists_intro _ pad)
  rw [pure_eq_emp ⟨hbnd, hpad⟩, emp_sepConj]; sep_perm

private theorem rd_lower_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr decryptSignalAtom.id) ctx
      (ProofLib.Arm64.V5.machEnvCtx onExit ctx (rdEnvCtx pl ctx m pops sops) (fun _ => rdMcs m pops sops) .sysv)
      cliRatchetDecrypt_cc (3856 + rdMcs m pops sops) .sysv
      (FrameChunksAbLayoutMin (3856 + rdMcs m pops sops) 3856 cliRatchetDecrypt_hints.chunks)
      cliRatchetDecrypt_l1 := by
  have hcode : ctx ⊢ CodeAtomLoaded decryptSignalAtom pl :=
    Entails.trans hctx (by unfold CliRatchetDecryptLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded decryptSignalAtom pl :=
    Entails.trans (by sep_frame : ctx ⊢ emp)
      (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers decryptSignalAtom.id))
  exact arm64AtomBridge_abiLowerSoundTermNoTpidrWithMin onExit decryptSignalAtom pl ctx
    cliRatchetDecrypt_ccTable cliRatchetDecrypt_cc cliRatchetDecrypt_hints cliRatchetDecrypt_l1
    (ProofLib.Arm64.V5.machEnvCtx onExit ctx (rdEnvCtx pl ctx m pops sops) (fun _ => rdMcs m pops sops) .sysv)
    (rdMcs m pops sops) (fun _ => rdMcs m pops sops)
    rfl (fun _ h => h) hcode hven cliRatchetDecrypt_atom_ok cliRatchetDecrypt_no_tpidr
    (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hd hcc hsig hcall => by
      obtain ⟨haddr, hfl, hnw⟩ := LibsignalBinary.Proofs.Cli.RatchetDecrypt2.rdSymAddr_callee pl hd
      rw [hfl] at hsig
      refine ⟨hnw, ?_⟩
      rw [← haddr]
      exact ProofLib.Arm64.V5.machEnvCtx_fnSpecAt (stackOf := fun _ => rdMcs m pops sops) hcc hsig hcall)
    (fun desc hd => by
      have h := List.all_eq_true.mp rd_dataRefs_resolve_ok desc hd
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
      rcases h with ⟨⟨⟨hnc, hns⟩, hfind⟩, hadd⟩
      dsimp only [ProofLib.Arm64.V5.machEnvCtx, rdEnvCtx, rdSymAddr]
      rw [hnc, hns]
      cases hf : cliRatchetDecrypt_hints.dataRefs.find? (fun d' => d'.sym == desc.sym) with
      | none => rw [hf] at hfind; cases hfind
      | some d' =>
        rw [hf] at hfind; dsimp only at hfind
        have e : d' = desc := beq_iff_eq.mp hfind
        subst e; have hadd' : d'.symAddend = 0 := beq_iff_eq.mp hadd
        rw [hadd']; bv_omega)
    (fun desc calleeCc targetPc spec hd hcc hind => by
      have h := List.all_eq_true.mp rd_indCalls_ok desc hd
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases h with ⟨⟨hnt, hfl⟩, hccSig⟩
      have hfl' : desc.flavor = .sysv := by
        cases hf : desc.flavor
        · rfl
        · rw [hf] at hfl; cases hfl
        · rw [hf] at hfl; cases hfl
      rw [hcc] at hccSig
      obtain ⟨sig0, hsig0⟩ := Option.isSome_iff_exists.mp hccSig
      have hsigM : callConvToCallSig? calleeCc (rdMcs m pops sops) .sysv =
          some { sig0 with stackNeed := rdMcs m pops sops } := by
        unfold callConvToCallSig? callConvToCallSigAux at hsig0 ⊢
        cases hargs : calleeCc.argLocs.mapM arm64LocToRegLoc? with
        | none => rw [hargs] at hsig0; cases hsig0
        | some a =>
          cases hrets : calleeCc.retLocs.mapM arm64LocToRegLoc? with
          | none => rw [hargs, hrets] at hsig0; cases hsig0
          | some r => rw [hargs, hrets] at hsig0; injection hsig0 with hEq; subst hEq; rfl
      refine ⟨rdMcs m pops sops, { sig0 with stackNeed := rdMcs m pops sops }, ?_, ?_, ?_⟩
      · cases ht : desc.isTail <;> simp [ht] at hnt ⊢
      · rw [hfl']; exact hsigM
      · exact hind calleeCc _ hcc hsigM)
    (by intro _ h; cases h)
    (fun desc hd => by
      have h := List.all_eq_true.mp rd_syms_resolve_ok desc hd
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
      rcases h with ⟨hnc, hfind⟩
      dsimp only [ProofLib.Arm64.V5.machEnvCtx, rdEnvCtx, rdSymAddr]
      rw [hnc]
      cases hf : cliRatchetDecrypt_hints.syms.find? (fun d' => d'.sym == desc.sym) with
      | none => rw [hf] at hfind; cases hfind
      | some d' =>
        rw [hf] at hfind; dsimp only at hfind
        have e : d' = desc := beq_iff_eq.mp hfind
        subst e; rfl)
    (Or.inr (Or.inl (by decide +kernel)))

private theorem bupd_forget_boxed24 {block : BitVec 64 → Nat → SepProp}
    (futPtr selfPtr addrPtr : BitVec 64) (st : BitVec 8) :
    BoxedFuture24AddrOwn block futPtr selfPtr addrPtr st ⊢
      |==> (⌜futPtr ≠ 0#64 ∧ futPtr.toNat % 8 = 0 ∧ futPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
        ptsToUninit futPtr 24 ∗ block futPtr 24) := by
  unfold BoxedFuture24AddrOwn
  refine pure_sepConj_elim_left fun hbnd => ?_
  rw [pure_eq_emp hbnd, emp_sepConj]
  have h1 : ptsToU64 futPtr .full selfPtr ∗ ptsToU64 (futPtr + 8#64) .full addrPtr ∗
      ptsToU8 (futPtr + 16#64) .full st ∗ ptsToUninit (futPtr + 17#64) 7 ⊢
      |==> ptsToUninit futPtr 24 := by
    have ha := bupd_pair (bupd_u64_to_uninit futPtr selfPtr)
      (bupd_pair (bupd_u64_to_uninit (futPtr + 8#64) addrPtr) (bupd_u8_to_uninit (futPtr + 16#64) st))
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ ha) (Entails.trans (bupd_frame_r _ _) (AtomSep.bupd_mono ?_)))
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit futPtr 8 ∗ ptsToUninit (futPtr + 8#64) 8 ∗
        (ptsToUninit (futPtr + 16#64) 1 ∗ ptsToUninit (futPtr + 17#64) 7)) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (u_merge (p := futPtr + 16#64) (q := futPtr + 17#64) (k := 8) (m := 1) (n := 7) rfl (by bv_omega)))) ?_
    refine Entails.trans (sepConj_mono_right _ (u_merge (p := futPtr + 8#64) (q := futPtr + 16#64) (k := 16) (m := 8) (n := 8) rfl (by bv_omega))) ?_
    exact u_merge (p := futPtr) (q := futPtr + 8#64) (k := 24) (m := 8) (n := 16) rfl (by bv_omega)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ h1) (bupd_frame_r _ _))

private theorem bupd_ptsTo_len (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat} (hl : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n :=
  AtomSep.stackFrame_ptsTo_to_uninit_len hl

private theorem rdHab_of_layoutMin {sp0_in : BitVec 64} {minSp : Nat} {ab : AllocaId → BitVec 64}
    (hsp0_in : sp0_in.toNat % 16 = 0) (hmin : minSp ≤ sp0_in.toNat) (h3856 : 3856 ≤ minSp)
    (hLay : FrameChunksAbLayoutMin minSp 3856 cliRatchetDecrypt_hints.chunks ab) :
    ∃ sp0 : BitVec 64, RdHab sp0 ab := by
  rcases hLay with ⟨sp0, hAl, hMin, rfl⟩
  have hmax : minSp ≤ 0xfffffffffffffff0 := by
    have : sp0_in.toNat < 2 ^ 64 := sp0_in.isLt; omega
  have hGe : 3856 ≤ sp0.toNat := Nat.le_trans h3856 (hMin hmax)
  have hab0 : frameChunksAb sp0 3856 cliRatchetDecrypt_hints.chunks 0 = sp0 - 3856#64 := by
    have hOff : frameChunkAllocaOff 3856 cliRatchetDecrypt_hints.chunks 0 = -(3856 : Int) := by decide
    unfold frameChunksAb
    change sp0 + ProofLib.V4.L1.intToBv64 (frameChunkAllocaOff 3856 cliRatchetDecrypt_hints.chunks 0) = sp0 - 3856#64
    rw [hOff]; change sp0 + (-3856#64) = sp0 - 3856#64; bv_omega
  refine ⟨sp0, hAl, by rw [hab0]; bv_omega, by rw [hab0]; bv_omega, by rw [hab0]; bv_omega, hGe⟩

private local instance rd_elimBupd_blk14 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 14 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 360, [])] .w64 0
    [Op.pure (.allocaAddr 0 672) [], Op.load .w32 0, Op.pure (.zext .w32 .w64) [0],
     Op.pure (.const .w64 0#64) [], Op.pure (.cmp .eq .w64) [4, 0]]
    (by rfl) (by rfl)

private local instance rd_elimBupd_blk50 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 50 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 1488, [])] .w64 0
    [Op.pure (.allocaAddr 0 1500) [], Op.load .w8 0, Op.pure (.zext .w8 .w64) [0],
     Op.pure (.allocaAddr 0 1232) [], Op.pure (.allocaAddr 0 120) [], Op.load .w64 0,
     Op.pure (.allocaAddr 0 152) [], Op.load .w64 0, Op.pure (.allocaAddr 0 3264) [],
     Op.pure (.const .w32 0#32) [], Op.pure (.const .w32 0#32) [], Op.pure (.bin .or .w32) [1, 0],
     Op.pure (.zext .w32 .w64) [0], Op.call 8 9 [9, 4, 13, 7, 5, 10, 0],
     Op.pure (.allocaAddr 0 1232) [], Op.load .w64 0, Op.pure (.const .w64 2#64) [],
     Op.pure (.bin .add .w64) [1, 0], Op.pure (.const .w64 0#64) [], Op.pure (.cmp .slt .w64) [1, 0],
     Op.pure (.cmp .eq .w64) [2, 1], Op.pure (.ovf .addU .w64) [5, 4],
     Op.pure (.ovf .addS .w64) [6, 5], Op.pure .boolNot [2]]
    (by rfl) (by rfl)

private theorem bupd_uninit_3744_to_cloneScratch (spF : BitVec 64)
    (prevCap : Nat) (prevBuf : BitVec 64) (bs348 : List (BitVec 8)) (hl348 : bs348.length = 348) :
    (ptsToUninit (spF + 8#64) 80 ∗
      ptsToUninit (spF + 96#64) 24 ∗ ptsToUninit (spF + 128#64) 24 ∗
      ptsToUninit (spF + 168#64) 24 ∗ ptsToUninit (spF + 1188#64) 300 ∗
      ptsToU64 (spF + 1552#64) .full (BitVec.ofNat 64 prevCap) ∗
      ptsToU64 (spF + 1560#64) .full prevBuf ∗
      ptsToU32 (spF + 1568#64) .full 0#32 ∗
      Words36At (spF + 1572#64) (bs348.take 36) ∗
      ptsTo (spF + 1608#64) .full (bs348.drop 36) ∗
      ptsToUninit (spF + 1920#64) 1824) ⊢
    |==> (CloneScratchUninit spF ∗ ptsToUninit (spF + 1232#64) 48 ∗ ptsToUninit (spF + 3264#64) 344) := by
  have h1552 : ptsToU64 (spF + 1552#64) .full (BitVec.ofNat 64 prevCap) ∗
      ptsToU64 (spF + 1560#64) .full prevBuf ∗
      ptsToU32 (spF + 1568#64) .full 0#32 ∗
      Words36At (spF + 1572#64) (bs348.take 36) ∗
      ptsTo (spF + 1608#64) .full (bs348.drop 36) ⊢ |==> ptsToUninit (spF + 1552#64) 368 := by
    have hb1 := bupd_pair (bupd_u64_to_uninit (spF + 1552#64) (BitVec.ofNat 64 prevCap))
      (bupd_pair (bupd_u64_to_uninit (spF + 1560#64) prevBuf)
        (bupd_pair (bupd_u32_to_uninit (spF + 1568#64) 0#32)
          (bupd_pair (bupd_words36_to_uninit (spF + 1572#64) (bs := bs348.take 36) (by rw [List.length_take, hl348]; decide))
            (bupd_ptsTo_len (spF + 1608#64) (bs := bs348.drop 36) (n := 312) (by rw [List.length_drop, hl348])))))
    refine Entails.trans hb1 (AtomSep.bupd_mono ?_)
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (u_merge (p := spF + 1572#64) (q := spF + 1608#64) (k := 348) (m := 36) (n := 312) rfl (by bv_omega))))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
      (u_merge (p := spF + 1568#64) (q := spF + 1572#64) (k := 352) (m := 4) (n := 348) rfl (by bv_omega)))) ?_
    refine Entails.trans (sepConj_mono_right _
      (u_merge (p := spF + 1560#64) (q := spF + 1568#64) (k := 360) (m := 8) (n := 352) rfl (by bv_omega))) ?_
    exact u_merge (p := spF + 1552#64) (q := spF + 1560#64) (k := 368) (m := 8) (n := 360) rfl (by bv_omega)
  have h1552_104 : ptsToUninit (spF + 1552#64) 368 ⊢ ptsToUninit (spF + 1552#64) 104 :=
    Entails.trans (u_split (k := 368) (m := 104) (n := 264) rfl rfl) (sepConj_elim_left _ _)
  have h1920 : ptsToUninit (spF + 1920#64) 1824 ⊢
      ptsToUninit (spF + 2912#64) 96 ∗ ptsToUninit (spF + 3264#64) 344 := by
    refine Entails.trans (u_split (q := spF + 2912#64) (k := 1824) (m := 992) (n := 832) rfl (by bv_omega)) ?_
    refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans (u_split (q := spF + 3008#64) (k := 832) (m := 96) (n := 736) rfl (by bv_omega)) ?_
    refine sepConj_mono_right _ ?_
    refine Entails.trans (u_split (q := spF + 3264#64) (k := 736) (m := 256) (n := 480) rfl (by bv_omega)) ?_
    refine Entails.trans (sepConj_elim_right _ _) ?_
    exact Entails.trans (u_split (k := 480) (m := 344) (n := 136) rfl rfl) (sepConj_elim_left _ _)
  have h1188 : ptsToUninit (spF + 1188#64) 300 ⊢ ptsToUninit (spF + 1232#64) 48 := by
    refine Entails.trans (u_split (q := spF + 1232#64) (k := 300) (m := 44) (n := 256) rfl (by bv_omega)) ?_
    refine Entails.trans (sepConj_elim_right _ _) ?_
    exact Entails.trans (u_split (k := 256) (m := 48) (n := 208) rfl rfl) (sepConj_elim_left _ _)
  have h8 : ptsToUninit (spF + 8#64) 80 ⊢
      ptsToUninit (spF + 8#64) 8 ∗ ptsToUninit (spF + 16#64) 8 ∗ ptsToUninit (spF + 28#64) 4 ∗
      ptsToUninit (spF + 32#64) 8 ∗ ptsToUninit (spF + 40#64) 4 ∗ ptsToUninit (spF + 44#64) 4 ∗
      ptsToUninit (spF + 48#64) 8 ∗ ptsToUninit (spF + 56#64) 8 ∗ ptsToUninit (spF + 64#64) 8 ∗
      ptsToUninit (spF + 72#64) 8 ∗ ptsToUninit (spF + 84#64) 4 := by
    refine Entails.trans (u_split (q := spF + 16#64) (k := 80) (m := 8) (n := 72) rfl (by bv_omega)) (sepConj_mono_right _ ?_)
    refine Entails.trans (u_split (q := spF + 24#64) (k := 72) (m := 8) (n := 64) rfl (by bv_omega)) (sepConj_mono_right _ ?_)
    refine Entails.trans (u_split (q := spF + 28#64) (k := 64) (m := 4) (n := 60) rfl (by bv_omega)) (Entails.trans (sepConj_elim_right _ _) ?_)
    refine Entails.trans (u_split (q := spF + 32#64) (k := 60) (m := 4) (n := 56) rfl (by bv_omega)) (sepConj_mono_right _ ?_)
    refine Entails.trans (u_split (q := spF + 40#64) (k := 56) (m := 8) (n := 48) rfl (by bv_omega)) (sepConj_mono_right _ ?_)
    refine Entails.trans (u_split (q := spF + 44#64) (k := 48) (m := 4) (n := 44) rfl (by bv_omega)) (sepConj_mono_right _ ?_)
    refine Entails.trans (u_split (q := spF + 48#64) (k := 44) (m := 4) (n := 40) rfl (by bv_omega)) (sepConj_mono_right _ ?_)
    refine Entails.trans (u_split (q := spF + 56#64) (k := 40) (m := 8) (n := 32) rfl (by bv_omega)) (sepConj_mono_right _ ?_)
    refine Entails.trans (u_split (q := spF + 64#64) (k := 32) (m := 8) (n := 24) rfl (by bv_omega)) (sepConj_mono_right _ ?_)
    refine Entails.trans (u_split (q := spF + 72#64) (k := 24) (m := 8) (n := 16) rfl (by bv_omega)) (sepConj_mono_right _ ?_)
    refine Entails.trans (u_split (q := spF + 80#64) (k := 16) (m := 8) (n := 8) rfl (by bv_omega)) (sepConj_mono_right _ ?_)
    refine Entails.trans (u_split (q := spF + 84#64) (k := 8) (m := 4) (n := 4) rfl (by bv_omega)) (sepConj_elim_right _ _)
  have h96 : ptsToUninit (spF + 96#64) 24 ⊢ ptsToUninit (spF + 96#64) 8 :=
    Entails.trans (u_split (k := 24) (m := 8) (n := 16) rfl rfl) (sepConj_elim_left _ _)
  have h128 : ptsToUninit (spF + 128#64) 24 ⊢ ptsToUninit (spF + 128#64) 8 :=
    Entails.trans (u_split (k := 24) (m := 8) (n := 16) rfl rfl) (sepConj_elim_left _ _)
  have h168 : ptsToUninit (spF + 168#64) 24 ⊢ ptsToUninit (spF + 168#64) 8 ∗ ptsToUninit (spF + 176#64) 8 := by
    refine Entails.trans (u_split (q := spF + 176#64) (k := 24) (m := 8) (n := 16) rfl (by bv_omega)) (sepConj_mono_right _ ?_)
    exact Entails.trans (u_split (k := 16) (m := 8) (n := 8) rfl rfl) (sepConj_elim_left _ _)
  refine Entails.trans (by sep_cancel : _ ⊢
      (ptsToU64 (spF + 1552#64) .full (BitVec.ofNat 64 prevCap) ∗
        ptsToU64 (spF + 1560#64) .full prevBuf ∗
        ptsToU32 (spF + 1568#64) .full 0#32 ∗
        Words36At (spF + 1572#64) (bs348.take 36) ∗
        ptsTo (spF + 1608#64) .full (bs348.drop 36)) ∗
      (ptsToUninit (spF + 8#64) 80 ∗ ptsToUninit (spF + 96#64) 24 ∗
       ptsToUninit (spF + 128#64) 24 ∗ ptsToUninit (spF + 168#64) 24 ∗
       ptsToUninit (spF + 1188#64) 300 ∗ ptsToUninit (spF + 1920#64) 1824)) ?_
  refine Entails.trans (sepConj_mono_left _ h1552) (Entails.trans (bupd_frame_r _ _) (AtomSep.bupd_mono ?_))
  refine Entails.trans (sepConj_mono h1552_104 (sepConj_mono h8 (sepConj_mono h96 (sepConj_mono h128 (sepConj_mono h168 (sepConj_mono h1188 h1920)))))) ?_
  unfold CloneScratchUninit; sep_perm

private def WrapSep (P : SepProp) : SepProp := P
private theorem wrapSep_intro (P : SepProp) : P ⊢ WrapSep P := Entails.refl P
private theorem wrapSep_elim (P : SepProp) : WrapSep P ⊢ P := Entails.refl P

section
attribute [local irreducible] RustVecU8Own SessionStructureOwn
  OptSessionStructureOwn SignalMessageOwn ProtocolAddressOwn CliAddressOwn CliAddressRef
  DirOwn DecSpeVecOwn

set_option maxHeartbeats 800000 in
/-- Headline `AbiCallOk` proof for `libsignal_cli_ratchet::decrypt_signal` along `Natural/Bug37`'s
underflow-panic trigger (`Bug37DecryptDom`). -/
theorem bug37_decrypt_signal_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : RatchetSmallPool onExit pl ctx m)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (abortEnv abortPre : SepProp)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hstore : Bug37DecryptStoreDeps onExit pl ctx m sops)
    (habort : ∀ curTree : FsTree, abortEnv ∗ fsTreeOwn .full curTree ⊢ abortPre)
    (htry : ∀ sretP stateP senderP receiverP smP dS dR dSm sd0 sm0 smA mT sT sNm sDv rNm rDv pA sA,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (bug37TryDecryptSpec m pops abortPre sretP stateP senderP receiverP smP
          dS dR dSm sd0 sm0 smA mT sT sNm sDv rNm rDv pA sA))
    (sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64)
    (dqSm dqR dqL : Dfrac) (tree : FsTree)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chSess : DirChanges) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr ratchetDecryptSignalSym) ctx
      (bug37DecryptSignalSpec m pops sops abortEnv sretPtr smPtr remotePtr localPtr sessPtr idPtr
        dqSm dqR dqL tree sm smAddrs rName rDev lName lDev chSess physAvail slotsAvail) := by
  rw [hpl.sym_decrypt_signal]; apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [bug37DecryptSignalSpec]
  have hstk_eq : bug37DecStack m.mallocStackNeed m.freeStackNeed pops sops =
      3856 + rdMcs m pops sops := rfl
  rw [hstk_eq]
  refine Reaches.assert_pure (φ := 3856 + rdMcs m pops sops ≤ rb0.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame) fun hsp_cap => ?_
  have hLower := rd_lower_ok m pops sops hpl hctx
  obtain ⟨ab, hAbMin, hReach⟩ :=
    hLower 0#64 rb0 (3856 + rdMcs m pops sops) (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
      hsp0 (Nat.le_refl _)
  obtain ⟨sp0, hab⟩ := rdHab_of_layoutMin hsp0 hsp_cap (by omega) hAbMin
  refine Reaches.assert_pure (φ :=
      rb0.x8 = sretPtr ∧ rb0.x0 = smPtr ∧ rb0.x1 = remotePtr ∧ rb0.x2 = localPtr ∧
      rb0.x3 = sessPtr ∧ rb0.x4 = pl.atomAddr sessionStoreVtAtom.id ∧
      rb0.x5 = idPtr ∧ rb0.x6 = pl.atomAddr identityStoreVtAtom.id ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      smPtr ≠ 0#64 ∧ smPtr.toNat % 8 = 0 ∧
      remotePtr ≠ 0#64 ∧ remotePtr.toNat % 8 = 0 ∧
      localPtr ≠ 0#64 ∧ localPtr.toNat % 8 = 0 ∧
      Bug37DecryptDom pops sops tree sm rName rDev lName chSess ∧
      bug37DecPhys pops sops ≤ physAvail ∧ bug37DecSlots pops sops ≤ slotsAvail)
    (by sep_frame) fun ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6,
      hsret_al, hsret_48, hsm_ne, hsm_al, hrem_ne, hrem_al, hloc_ne, hloc_al,
      hdom, hpa_in, hsa_in⟩ => ?_
  refine Reaches.conseq ?_ (fun pc' =>
    sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepOr_elim (Entails.refl _) (Entails.refl _)))))
      (sepExists_intro (fun rb' => ⌜AtomSep.CalleeSavedPreservedFor .sysv rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (3856 + rdMcs m pops sops) ∗ ⌜False⌝) rb'))) hReach
  · sep_frame
    rcases hdom with ⟨hrName_le, hdvr_sess, hdeser_sess, sd, hload, hcl_bnd, hcl_pa, hcl_sa, hver_eq, htd_dom⟩
    refine sepImp_intro ?_
    refine Entails.trans ?_ (ProofLib.V4.uninitBupd_intro (L := arm64V4Arch.logic) _)
    refine Entails.trans ?_
      (ProofLib.Core.V5.wpFnTerm_midArch_to_env arm64V4Arch .erased
        (ProofLib.Arm64.V5.machCallWp onExit ctx (rdEnvCtx pl ctx m pops sops) (fun _ => rdMcs m pops sops) .sysv)
        (rdEnvCtx pl ctx m pops sops)
        (ProofLib.Arm64.V5.machEnvCtx onExit ctx (rdEnvCtx pl ctx m pops sops) (fun _ => rdMcs m pops sops) .sysv)
        { tlsBase := 0#64 } cliRatchetDecrypt_l1 ab _ _ (fun o _ => onExit o)
        rfl (fun _ _ _ hSpec => hSpec) (fun _ _ _ hInd => hInd) _)
    refine Entails.trans ?_
      (ProofLib.Core.V5.wpFnTerm_of_call_imp arm64V4Arch .erased
        (ProofLib.Arm64.V5.prog_link_sound (P := ProofLib.Core.V5.MidProg.empty) (tp := 0#64)
          { extSound := fun sym ccId cc sig spec _ hC hL hS => rd_ext_sound m pops sops sym ccId cc sig spec hC hL hS
            fnLower := fun _ _ _ _ hF => by cases hF })
        (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } cliRatchetDecrypt_l1 ab (fun o _ => onExit o)
        (fun _ => Entails.refl _) (fun _ => Entails.refl _) _)
    dsimp only [readCallConvArgs, cliRatchetDecrypt_cc, Arm64Loc.readMachineRegs, MachineRegs.readGpr,
      BitVec.toNat_ofNat, List.map]
    rw [hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6]
    change _ ⊢ rdWpBlock pl ctx m pops sops ab
      (fun rets => |==> (allocaRes cliRatchetDecrypt_l1.allocas ab ∗ ⌜False⌝))
      (fun rets => |==> (allocaRes cliRatchetDecrypt_l1.allocas ab ∗ ⌜False⌝))
      0 [.int .w64 sretPtr, .int .w64 smPtr, .int .w64 remotePtr, .int .w64 localPtr,
         .int .w64 sessPtr, .int .w64 (pl.atomAddr sessionStoreVtAtom.id),
         .int .w64 idPtr, .int .w64 (pl.atomAddr identityStoreVtAtom.id)]
    let spF := ab 0
    have hspF_eq : ab 0 = spF := rfl
    have hvt_ls : ctx ⊢ ⌜(pl.atomAddr sessionStoreVtAtom.id).toNat % 8 = 0 ∧
        (pl.atomAddr sessionStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
        ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x18#64) .discarded (pl.symAddr loadSessionSym) :=
      vt_slot_load_session hctx
    have hAlloca : allocaRes cliRatchetDecrypt_l1.allocas ab ⊢
        ptsToUninit spF 8 ∗ ptsToUninit (spF + 8#64) 184 ∗
        ptsToUninit (spF + 192#64) 8 ∗ ptsToUninit (spF + 200#64) 8 ∗
        ptsToUninit (spF + 208#64) 8 ∗ ptsToUninit (spF + 216#64) 8 ∗
        ptsToUninit (spF + 224#64) 8 ∗ ptsToUninit (spF + 232#64) 8 ∗
        ptsToUninit (spF + 240#64) 8 ∗ ptsToUninit (spF + 248#64) 8 ∗
        ptsToUninit (spF + 256#64) 8 ∗ ptsToUninit (spF + 264#64) 8 ∗
        ptsToUninit (spF + 272#64) 8 ∗ ptsToUninit (spF + 280#64) 8 ∗
        ptsToUninit (spF + 288#64) 8 ∗ ptsToUninit (spF + 296#64) 8 ∗
        ptsToUninit (spF + 304#64) 8 ∗ ptsToUninit (spF + 312#64) 8 ∗
        ptsToUninit (spF + 320#64) 424 ∗ ptsToUninit (spF + 744#64) 1 ∗
        ptsToUninit (spF + 745#64) 7 ∗ ptsToUninit (spF + 752#64) 8 ∗
        ptsToUninit (spF + 760#64) 8 ∗ ptsToUninit (spF + 768#64) 8 ∗
        ptsToUninit (spF + 776#64) 8 ∗ ptsToUninit (spF + 784#64) 8 ∗
        ptsToUninit (spF + 792#64) 760 ∗ ptsToUninit (spF + 1552#64) 368 ∗
        ptsToUninit (spF + 1920#64) 1824 := by
      dsimp only [allocaRes, allocaResAux, cliRatchetDecrypt_l1, spF]
      rw [sepConj_emp]
      refine Entails.trans (sepConj_elim_right _ _) ?_
      refine Entails.trans (u_split (q := ab 0 + 8#64) (k := 3744) (m := 8) (n := 3736) rfl rfl) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab (ab 0) 8 184 3552 192) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab (ab 0) 192 8 3544 200) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab (ab 0) 200 8 3536 208) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab (ab 0) 208 8 3528 216) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab (ab 0) 216 8 3520 224) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab (ab 0) 224 8 3512 232) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab (ab 0) 232 8 3504 240) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab (ab 0) 240 8 3496 248) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab (ab 0) 248 8 3488 256) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab (ab 0) 256 8 3480 264) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab (ab 0) 264 8 3472 272) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab (ab 0) 272 8 3464 280) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab (ab 0) 280 8 3456 288) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab (ab 0) 288 8 3448 296) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab (ab 0) 296 8 3440 304) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab (ab 0) 304 8 3432 312) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab (ab 0) 312 8 3424 320) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab (ab 0) 320 424 3000 744) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab (ab 0) 744 1 2999 745) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab (ab 0) 745 7 2992 752) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab (ab 0) 752 8 2984 760) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab (ab 0) 760 8 2976 768) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab (ab 0) 768 8 2968 776) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab (ab 0) 776 8 2960 784) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab (ab 0) 784 8 2952 792) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab (ab 0) 792 760 2192 1552) (sepConj_mono_right _ ?_)
      exact u_split_ab (ab 0) 1552 368 1824 1920
    have hctx_vt : ctx ⊢
        ptsTo (pl.atomAddr sessionStoreVtAtom.id + 24#64) .discarded (leBytes64 (pl.symAddr loadSessionSym)) ∗
        DynFutureVtableLoaded pl loadSessionFutVtAtom loadSessionPollAtom 24 :=
      Entails.trans (ctx_extract hvt_ls)
        (Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono_left _ (ctx_extract hstore.vt_load_session))
            (by dsimp only [ptsToU64]; sep_cancel)))
    ipm enter as [[hctx_h, hsret, hsm, hrem, hloc, hsess, hopen, hfs, hheap, habortE], halloca]
    ipm have [hvt_ls_slot, hvt_fut] consuming hctx_h by hctx_vt
    ipm have [hu0, hu8, ha192, ha200, ha208, ha216, ha224, ha232, ha240, ha248,
              ha256, ha264, ha272, ha280, ha288, ha296, ha304, ha312,
              hu320, hu744, hu745, hu752, hu760, hu768, hu776, hu784, hu792, hu1552, hu1920]
      consuming halloca by hAlloca
    v5_ipm_do prog_enter
    rd_step_ops
    rd_ind 1, 2, 2,
      (show AbiCallOk onExit (pl.symAddr loadSessionSym) ctx
        (boxed24AddrTraitSpec m loadSessionFutVtAtom sessPtr remotePtr physAvail slotsAvail) from
        hstore.load_session_ok sessPtr remotePtr physAvail slotsAvail),
      boxed24AddrTraitSpec, [hheap] by
      ipm goal split; · exact ⟨rfl, rfl, by dsimp [bug37DecPhys] at hpa_in; omega, by dsimp [bug37DecSlots] at hsa_in; omega⟩
      ipm goal exact hheap
    ipm intro pure futPtr, pure futVt, [pure hfut_vt, hfut_box, hheap]
    subst hfut_vt
    dsimp only [DynFutureVtableLoaded, ptsToU64]
    ipm have [pure _, hvt_drop, hvt_sz, hvt_al, hvt_poll] from hyp hvt_fut
    ipm have hvt_drop_w consuming hvt_drop by wrapSep_intro _
    ipm have hvt_sz_w consuming hvt_sz by wrapSep_intro _
    ipm have hvt_al_w consuming hvt_al by wrapSep_intro _
    ipm have [hrem_ref, hrem_wand] consuming hrem by cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev
    rd_step_ops
    rd_ind_sret 2, 2,
      (hstore.poll_load_session_ok (spF + 1552#64) futPtr sessPtr remotePtr .full dqR .full tree chSess rName rDev
        (physAvail - mallocPhysCost 24) (slotsAvail - mallocSlotsCost 24)),
      loadSessionPollSpec, [hu1552, hfut_box, hsess, hrem_ref, hopen, hfs, hheap] by
      ipm goal split
      · exact ⟨rfl, rfl, ab0_align8 hab 1552, ab0_bound hab 1552 368, hrName_le, hdvr_sess, hdeser_sess,
          by dsimp [bug37DecPhys] at hpa_in; omega, by dsimp [bug37DecSlots] at hsa_in; omega⟩
      ipm frame!
    ipm intro exists paL, exists saL, [pure hpsL, hpoll_res, hfut_box, hsess, hrem_ref, hopen, hfs, hheap]
    have ⟨hpaL, hsaL⟩ := hpsL
    ipm have hrem consuming [hrem_ref, hrem_wand] by sepImp_mp_swap _ _
    rw [hload]
    dsimp only [LoadSessionPollResultOwn, SessionRecordRawOwn, RustVecVecU8Own, RustVecU8SliceOwn]
    ipm have [pure _, hprev_vec, hopt_sd] from hyp hpoll_res
    ipm have exists prevCap, exists prevBuf, [pure hrec_pure, hpv_cap_w, hpv_buf_w, hpv_len_w, hpv_tail] from hyp hprev_vec
    have ⟨_, _, hpv_lt, _⟩ := hrec_pure
    have hrel_sd : OptSessionStructureOwn m.Block ((spF + 1552#64) + 0x18#64) .full (some sd) ⊢
        ∃ₛ (wOpt0 : BitVec 64) (bs336 : List (BitVec 8)),
          ⌜IsVecCapWord wOpt0 ∧ bs336.length = 336⌝ ∗
          ptsToU64 (spF + 1576#64) .full wOpt0 ∗ ptsTo (spF + 1584#64) .full bs336 ∗
          ((ptsToU64 (spF + 344#64) .full wOpt0 ∗ ptsTo (spF + 352#64) .full bs336) -∗
            SessionStructureOwn m.Block (spF + 344#64) .full sd) := by
      rw [show (spF + 1552#64) + 0x18#64 = spF + 1576#64 by bv_omega,
          show OptSessionStructureOwn m.Block (spF + 1576#64) .full (some sd) =
            SessionStructureOwn m.Block (spF + 1576#64) .full sd by delta OptSessionStructureOwn; rfl]
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
        relocHead_sessionStructure m.Block sd (spF + 1576#64) (spF + 344#64) (ab0_bound hab 344 344)
    ipm have exists wOpt0, exists bs336, [pure hwOpt_h, hwOpt_w, hbs336_w, hsd_wand] consuming hopt_sd by hrel_sd
    have ⟨hwOpt, hl336⟩ := hwOpt_h
    let bs348 := leBytes32 0#32 ++ leBytes64 wOpt0 ++ bs336
    have hl348 : bs348.length = 348 := by dsimp only [bs348]; simp [hl336]
    have hl312 : (bs348.drop 36).length = 312 := by simp [hl348]
    have h1568_pack : (ptsToU64 ((spF + 1552#64) + 16#64) .full 0#64 ∗
        ptsToU64 (spF + 1576#64) .full wOpt0 ∗ ptsTo (spF + 1584#64) .full bs336) =
        (ptsToU32 (spF + 1568#64) .full 0#32 ∗ Words36At (spF + 1572#64) (bs348.take 36) ∗
          ptsTo (spF + 1608#64) .full (bs348.drop 36)) := by
      rw [show (spF + 1552#64) + 16#64 = spF + 1568#64 by bv_omega, split_u64_zero_u32_pair (spF + 1568#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [sepConj_assoc]
      apply congrArg (ptsToU32 (spF + 1568#64) .full 0#32 ∗ ·)
      dsimp only [ptsToU32, ptsToU64]
      have ha1 := (ptsTo_append (addr := spF + 1576#64) (dq := .full) (bs1 := leBytes64 wOpt0) (bs2 := bs336) (by simp [hl336])).symm
      simp only [show (leBytes64 wOpt0).length = 8 by simp, BitVec.add_assoc, BitVec.reduceAdd] at ha1
      have ha2 := (ptsTo_append (addr := spF + 1572#64) (dq := .full) (bs1 := leBytes32 0#32) (bs2 := leBytes64 wOpt0 ++ bs336) (by simp [hl336])).symm
      simp only [show (leBytes32 0#32).length = 4 by simp, BitVec.add_assoc, BitVec.reduceAdd] at ha2
      rw [ha1, ha2, ← List.append_assoc]; change ptsTo (spF + 1572#64) .full bs348 = _
      conv_lhs => rw [(List.take_append_drop 36 bs348).symm]
      rw [ptsTo_append (addr := spF + 1572#64) (dq := .full) (by simp [hl348]),
          show (bs348.take 36).length = 36 by simp [hl348], ptsTo_eq_words36 (spF + 1572#64) (by simp [hl348])]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ipm have [h1568_z, hw36_1572, hbs312_1608] consuming [hpv_len_w, hwOpt_w, hbs336_w] by
      Entails.of_eq h1568_pack
    have hpv_cap : IsVecCapWord (BitVec.ofNat 64 prevCap) := by
      have htn : (BitVec.ofNat 64 prevCap).toNat = prevCap := Nat.mod_eq_of_lt (by omega)
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> have ht := congrArg BitVec.toNat h <;> rw [htn] at ht
      · rw [show vecNoneNicheWord.toNat = 2 ^ 64 - 1 by decide] at ht; omega
      · rw [show resultOkNeg2Word.toNat = 2 ^ 64 - 2 by decide] at ht; omega
      · rw [show (-3#64 : BitVec 64).toNat = 2 ^ 64 - 3 by decide] at ht; omega
    have hpv_ne123 := isVecCapWord_ne_neg123 hpv_cap
    rd_step_ops
    v5_ipm_do prog_branch_true by
      have hne3 : BitVec.ofNat 64 prevCap + 3#64 ≠ 0#64 := fun h => hpv_ne123.1 (by bv_omega)
      simp [hne3]
    have h792_split : ptsToUninit (spF + 792#64) 760 ⊢
        ptsToUninit (spF + 792#64) 48 ∗ ptsToUninit (spF + 840#64) 312 ∗
        ptsToUninit (spF + 1152#64) 16 ∗ ptsToUninit (spF + 1168#64) 16 ∗
        ptsToUninit (spF + 1184#64) 4 ∗ ptsToUninit (spF + 1188#64) 300 ∗
        ptsToUninit (spF + 1488#64) 8 ∗ ptsToUninit (spF + 1496#64) 4 ∗
        ptsToUninit (spF + 1500#64) 1 ∗ ptsToUninit (spF + 1501#64) 3 ∗
        ptsToUninit (spF + 1504#64) 8 ∗ ptsToUninit (spF + 1512#64) 8 ∗
        ptsToUninit (spF + 1520#64) 8 ∗ ptsToUninit (spF + 1528#64) 8 ∗
        ptsToUninit (spF + 1536#64) 8 ∗ ptsToUninit (spF + 1544#64) 8 := by
      refine Entails.trans (u_split_ab spF 792 48 712 840) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab spF 840 312 400 1152) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab spF 1152 16 384 1168) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab spF 1168 16 368 1184) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab spF 1184 4 364 1188) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab spF 1188 300 64 1488) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab spF 1488 8 56 1496) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab spF 1496 4 52 1500) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab spF 1500 1 51 1501) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab spF 1501 3 48 1504) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab spF 1504 8 40 1512) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab spF 1512 8 32 1520) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab spF 1520 8 24 1528) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab spF 1528 8 16 1536) (sepConj_mono_right _ ?_)
      exact u_split_ab spF 1536 8 8 1544
    ipm have [hu792, hu840, hu1152, hu1168, hu1184, hu1188,
              hu1488, hu1496, hu1500, hu1501, hu1504, hu1512, hu1520, hu1528, hu1536, hu1544]
      consuming hu792 by h792_split
    dsimp only [Words36At]
    ipm have [hw1572_0, hw1572_1, hw1572_2] from hyp hw36_1572
    v5_ipm_do prog_enter
    rd_step_ops
    rd_exec 2, 5, 3, 1, (memcpy_in_rd .full (bs348.drop 36) hpl hctx),
      VerifiedLibraries.MuslRust.memcpyUninitSpec, [hu840, hbs312_1608] by
      ipm goal split
      · exact ⟨by simp [hl312], ab0_bound hab 840 312, ab0_bound hab 1608 312⟩
      ipm frame!
    ipm intro pure _, [hbs312_840, hbs312_1608, pure _]
    ipm have hvt_drop consuming hvt_drop_w by wrapSep_elim _
    rd_step_ops
    have h154_pack : (ptsTo (spF + 340#64) .full (leBytes128 (word128OfBytesLE (bs348.take 36) 0)) ∗
        ptsTo (spF + 356#64) .full (leBytes128 (word128OfBytesLE ((bs348.take 36).drop 16) 0)) ∗
        ptsTo (spF + 372#64) .full (leBytes32 (word32OfBytesLE ((bs348.take 36).drop 32) 0)) ∗
        ptsTo (ab 0 + 376#64) .full (bs348.drop 36)) =
        (ptsTo (spF + 340#64) .full (leBytes32 0#32) ∗ ptsTo (spF + 344#64) .full (leBytes64 wOpt0) ∗
          ptsTo (spF + 352#64) .full bs336) := by
      have hw36 := (ptsTo_eq_words36 (spF + 340#64) (bs := bs348.take 36) (by simp [hl348])).symm
      dsimp only [Words36At, ptsToU128, ptsToU32] at hw36; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hw36
      rw [← sepConj_assoc, ← sepConj_assoc,
          show ((ptsTo (spF + 340#64) .full (leBytes128 (word128OfBytesLE (bs348.take 36) 0)) ∗
            ptsTo (spF + 356#64) .full (leBytes128 (word128OfBytesLE ((bs348.take 36).drop 16) 0))) ∗
            ptsTo (spF + 372#64) .full (leBytes32 (word32OfBytesLE ((bs348.take 36).drop 32) 0))) =
            (ptsTo (spF + 340#64) .full (leBytes128 (word128OfBytesLE (bs348.take 36) 0)) ∗
              ptsTo (spF + 356#64) .full (leBytes128 (word128OfBytesLE ((bs348.take 36).drop 16) 0)) ∗
              ptsTo (spF + 372#64) .full (leBytes32 (word32OfBytesLE ((bs348.take 36).drop 32) 0))) by sep_perm, hw36]
      have happ := (ptsTo_append (addr := spF + 340#64) (dq := .full) (bs1 := bs348.take 36) (bs2 := bs348.drop 36) (by simp [hl348])).symm
      rw [show (bs348.take 36).length = 36 by simp [hl348], List.take_append_drop] at happ
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at happ; rw [happ]; dsimp only [bs348]
      rw [List.append_assoc, ptsTo_append (addr := spF + 340#64) (dq := .full) (by simp [hl336]),
          ptsTo_append (addr := (spF + 340#64) + BitVec.ofNat 64 (leBytes32 0#32).length) (dq := .full) (by simp [hl336])]
      simp only [show (leBytes32 0#32).length = 4 by simp, show (leBytes64 wOpt0).length = 8 by simp, BitVec.add_assoc, BitVec.reduceAdd]
    have h8_split : ptsToUninit (spF + 8#64) 184 ⊢
        ptsToUninit (spF + 8#64) 80 ∗ ptsToUninit (spF + 88#64) 8 ∗
        ptsToUninit (spF + 96#64) 24 ∗ ptsToUninit (spF + 120#64) 8 ∗
        ptsToUninit (spF + 128#64) 24 ∗ ptsToUninit (spF + 152#64) 8 ∗
        ptsToUninit (spF + 160#64) 4 ∗ ptsToUninit (spF + 164#64) 4 ∗
        ptsToUninit (spF + 168#64) 24 := by
      refine Entails.trans (u_split_ab spF 8 80 104 88) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab spF 88 8 96 96) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab spF 96 24 72 120) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab spF 120 8 64 128) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab spF 128 24 40 152) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab spF 152 8 32 160) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab spF 160 4 28 164) (sepConj_mono_right _ ?_)
      exact u_split_ab spF 164 4 24 168
    have h320_split : ptsToUninit (spF + 320#64) 424 ⊢
        ptsToUninit (spF + 320#64) 8 ∗ ptsToUninit (spF + 328#64) 8 ∗
        ptsToUninit (spF + 336#64) 4 ∗ ptsToUninit (spF + 340#64) 16 ∗
        ptsToUninit (spF + 356#64) 16 ∗ ptsToUninit (spF + 372#64) 4 ∗
        ptsToUninit (spF + 376#64) 312 ∗ ptsToUninit (spF + 688#64) 56 := by
      refine Entails.trans (u_split_ab spF 320 8 416 328) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab spF 328 8 408 336) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab spF 336 4 404 340) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab spF 340 16 388 356) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab spF 356 16 372 372) (sepConj_mono_right _ ?_)
      refine Entails.trans (u_split_ab spF 372 4 368 376) (sepConj_mono_right _ ?_)
      exact u_split_ab spF 376 312 56 688
    have hBlk6_to_8 :
        rdWpBlock pl ctx m pops sops ab
          (fun rets => |==> (allocaRes cliRatchetDecrypt_l1.allocas ab ∗ ⌜False⌝))
          (fun rets => |==> (allocaRes cliRatchetDecrypt_l1.allocas ab ∗ ⌜False⌝)) 8
          [.int .w64 futPtr, .int .w64 (BitVec.ofNat 64 prevCap), .int .w64 sretPtr,
           .int .w64 (ab 0 + 3760#64), .int .w64 0#64, .int .w64 (pl.atomAddr loadSessionFutVtAtom.id),
           .int .w64 (ab 0 + 1552#64), .int .w64 prevBuf] ⊢
        (if (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id == 0#64) = true then
          rdWpBlock pl ctx m pops sops ab
            (fun rets => |==> (allocaRes cliRatchetDecrypt_l1.allocas ab ∗ ⌜False⌝))
            (fun rets => |==> (allocaRes cliRatchetDecrypt_l1.allocas ab ∗ ⌜False⌝)) 8
            [.int .w64 futPtr, .int .w64 (BitVec.ofNat 64 prevCap), .int .w64 sretPtr,
             .int .w64 (ab 0 + 3760#64), .int .w64 0#64, .int .w64 (pl.atomAddr loadSessionFutVtAtom.id),
             .int .w64 (ab 0 + 1552#64), .int .w64 prevBuf]
        else
          rdWpBlock pl ctx m pops sops ab
            (fun rets => |==> (allocaRes cliRatchetDecrypt_l1.allocas ab ∗ ⌜False⌝))
            (fun rets => |==> (allocaRes cliRatchetDecrypt_l1.allocas ab ∗ ⌜False⌝)) 7
            [.int .w64 (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id),
             .int .w64 futPtr, .int .w64 (BitVec.ofNat 64 prevCap), .int .w64 sretPtr,
             .int .w64 (ab 0 + 3760#64), .int .w64 0#64, .int .w64 (pl.atomAddr loadSessionFutVtAtom.id),
             .int .w64 (ab 0 + 1552#64), .int .w64 prevBuf]) := by
      by_cases hdrop0 : (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id == 0#64) = true <;>
        simp only [hdrop0, Bool.false_eq_true, ↓reduceIte]
      · exact Entails.refl _
      · ipm enter as h8
        v5_ipm_do prog_enter; rd_step_ops
        rd_ind 3, 1, 1, hstore.fut_drop_noop_ok, noopRetSpec, [] by ipm goal pure
        ipm intro pure _, _
        dsimp only [wpOps, wpTerm, envGetList, envGet, List.map]
        ipm goal exact h8
    refine rd_envs_rhs hBlk6_to_8 ?_
    v5_ipm_do prog_enter
    ipm have hvt_sz consuming hvt_sz_w by wrapSep_elim _
    rd_step_ops
    v5_ipm_do prog_enter
    ipm have hvt_al consuming hvt_al_w by wrapSep_elim _
    rd_step_ops
    ipm update [pure hfut_bnd, hfut_u24, hfut_blk] consuming hfut_box by
      bupd_forget_boxed24 futPtr sessPtr remotePtr 1#8
    rd_exec 1, 4, 3, 0, (dealloc_no_refund_in_hrm_ctx m futPtr 24 paL saL hpl hrt hm),
      freeBlockNoRefundSpec, [hfut_u24, hfut_blk, hheap] by
      ipm goal split; · exact ⟨rfl, hfut_bnd.1⟩
      ipm frame!
    ipm intro hheap
    dsimp only [wpOps, wpTerm, envGetList, envGet, List.map]
    v5_ipm_do prog_enter; rd_step_ops
    v5_ipm_do prog_branch_true by
      have hne2 : BitVec.ofNat 64 prevCap + 2#64 ≠ 0#64 := fun h => hpv_ne123.2.1 (by dsimp [resultOkNeg2Word]; bv_omega)
      simp [hne2]
    v5_ipm_do prog_enter; rd_step_ops
    v5_ipm_do prog_branch_false by simp [hpv_ne123.2.2]
    ipm have [hu8_80, hu88, hu96, hu120, hu128, hu152, hu160, hu164, hu168] consuming hu8 by h8_split
    ipm have [hu320, hu328, hu336, hu340, hu356, hu372, hu376, hu688] consuming hu320 by h320_split
    ipm have [pure hsm_120, hsm_ver, hsm_wand] consuming hsm by signalMessage_peek_ver m.Block smPtr dqSm sm smAddrs
    v5_ipm_do (prog_enter; wp_erased_step); rd_step_ops
    rd_exec 2, 5, 3, 1, (memcpy_in_rd .full (bs348.drop 36) hpl hctx),
      VerifiedLibraries.MuslRust.memcpyUninitSpec, [hu376, hbs312_840] by
      ipm goal split
      · exact ⟨by simp [hl312], ab0_bound hab 376 312, ab0_bound hab 840 312⟩
      ipm frame!
    ipm intro pure _, [h376_bs, hbs312_840, pure _]
    v5_ipm_do (dsimp only [Val.encodeLE]; sep_apply (Entails.of_eq h154_pack))
    rd_step_ops
    v5_ipm_do prog_branch_false by simp [(isVecCapWord_ne_neg123 hwOpt).2.2]
    v5_ipm_do (sep_apply (sepImp_mp_swap (ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion)
      (SignalMessageOwn m.Block smPtr dqSm sm smAddrs)))
    v5_ipm_do (sep_apply (Entails.trans (by dsimp only [ptsToU64]; sep_perm :
      (ptsTo (spF + 344#64) .full (leBytes64 wOpt0) ∗ ptsTo (spF + 352#64) .full bs336 ∗
        ((ptsToU64 (spF + 344#64) .full wOpt0 ∗ ptsTo (spF + 352#64) .full bs336) -∗
          SessionStructureOwn m.Block (spF + 344#64) .full sd)) ⊢
        ((ptsToU64 (spF + 344#64) .full wOpt0 ∗ ptsTo (spF + 352#64) .full bs336) ∗
        ((ptsToU64 (spF + 344#64) .full wOpt0 ∗ ptsTo (spF + 352#64) .full bs336) -∗
          SessionStructureOwn m.Block (spF + 344#64) .full sd)))
      (sepImp_mp_swap (ptsToU64 (spF + 344#64) .full wOpt0 ∗ ptsTo (spF + 352#64) .full bs336)
        (SessionStructureOwn m.Block (spF + 344#64) .full sd))))
    have hcl_bupd :
        (ptsToUninit (spF + 8#64) 80 ∗ ptsToUninit (spF + 96#64) 24 ∗
          ptsToUninit (spF + 128#64) 24 ∗ ptsToUninit (spF + 168#64) 24 ∗
          ptsToUninit (spF + 1188#64) 300 ∗
          ptsToU64 (spF + 1552#64) .full (BitVec.ofNat 64 prevCap) ∗
          ptsToU64 ((spF + 1552#64) + 8#64) .full prevBuf ∗
          ptsToU32 (spF + 1568#64) .full 0#32 ∗
          ptsToU128 (spF + 1572#64) .full (word128OfBytesLE (bs348.take 36) 0) ∗
          ptsToU128 ((spF + 1572#64) + 16#64) .full (word128OfBytesLE ((bs348.take 36).drop 16) 0) ∗
          ptsToU32 ((spF + 1572#64) + 32#64) .full (word32OfBytesLE ((bs348.take 36).drop 32) 0) ∗
          ptsTo (ab 0 + 1608#64) .full (bs348.drop 36) ∗
          ptsToUninit (spF + 1920#64) 1824) ⊢
        |==> (CloneScratchUninit spF ∗ ptsToUninit (spF + 1232#64) 48 ∗ ptsToUninit (spF + 3264#64) 344) :=
      Entails.trans (by dsimp only [Words36At, spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
        (bupd_uninit_3744_to_cloneScratch spF prevCap prevBuf bs348 hl348)
    ipm update [hscratch, hu1232, hu3264]
      consuming [hu8_80, hu96, hu128, hu168, hu1188,
                 hpv_cap_w, hpv_buf_w, h1568_z, hw1572_0, hw1572_1, hw1572_2, hbs312_1608, hu1920] by
      hcl_bupd
    rcases hpool with ⟨PoolHeap, hpFor⟩
    let paP := paL - SMALL_POOL_ENTRY_PHYS
    let saP := saL - SMALL_POOL_ENTRY_SLOTS
    have hpaP_eq : paL = paP + SMALL_POOL_ENTRY_PHYS := by dsimp [bug37DecPhys] at hpa_in; omega
    have hsaP_eq : saL = saP + SMALL_POOL_ENTRY_SLOTS := by dsimp [bug37DecSlots] at hsa_in; omega
    ipm have hpool_h consuming hheap by
      (by rw [hpaP_eq, hsaP_eq]; exact hpFor.enter paP saP : m.Heap paL saL ⊢ PoolHeap paP saP)
    let FrameB14 : SepProp :=
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗
      CliAddressOwn m.Block localPtr dqL lName lDev ∗
      SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
      fsTreeOwn .full tree ∗ abortEnv ∗ ptsToUninit (spF + 1232#64) 48 ∗
      ptsToU64 (spF + 1488#64) .full remotePtr ∗ ptsToU8 (spF + 1500#64) .full 2#8 ∗
      ptsToU64 (spF + 120#64) .full localPtr ∗ ptsToU64 (spF + 152#64) .full smPtr
    refine rd_envs_rhs
      (dec_inline_session_clone_v5 hpFor hpl hctx hrt hab _ _ _ _ _ _ _
        (sm.messageVersion.zeroExtend 32) paP saP sd FrameB14 hcl_bnd
        (by dsimp [paP, bug37DecPhys] at hpa_in ⊢; omega)
        (by dsimp [saP, bug37DecSlots] at hsa_in ⊢; omega)
        (fun hne => False.elim (hne (by simpa [beq_iff_eq] using hver_eq)))
        (fun _ v0 v1 v3 v4 v5 => ?_)) ?_
    · dsimp only [FrameB14]
      ipm enter as [hscr', hsd1', hsd_cl, h164', hpool',
                    hrem, hloc, hsm, hfs, habortE, hu1232, h1488, h1500, h120, h152]
      ipm have hheap_td consuming hpool' by hpFor.exit _ _
      ipm have habort_pre consuming [habortE, hfs] by habort tree
      ipm have exists rDev32, [pure hrDev32, hrem_pa_own, _] consuming hrem by cliAddressOwn_as_protocolAddr m.Block remotePtr dqR rName rDev
      ipm have exists lDev32, [pure hlDev32, hloc_pa_own, _] consuming hloc by cliAddressOwn_as_protocolAddr m.Block localPtr dqL lName lDev
      v5_ipm_do prog_enter; rd_step_ops
      have htd_call := htry (spF + 1232#64) (spF + 3264#64) remotePtr localPtr smPtr dqR dqL dqSm
        sd sm smAddrs .whisper 0#64 rName rDev32 lName lDev32
        (paP - amortizedSessionClonePhysCost sd) (saP - amortizedSessionCloneSlotsCost sd)
      refine rd_envs_rhs
        (rd_wp_abi_0 (xs := [_, _, _, _, _, _, _]) 8 9 7
          (by dsimp [bug37TryDecryptSpec, bug37TdStack, bug37TdMcs, rdMcs]; omega)
          htd_call
          (by dsimp only [rdSymAddr, cliRatchetDecrypt_hints, List.find?]
              simp only [Nat.reduceBEq, beq_self_eq_true]
              exact LinkPlacement.resolveTarget_atom_zero _ _)
          (by decide +kernel) (by rfl) rfl
          (fun _ => by dsimp only [bug37TryDecryptSpec, rdRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; rfl)
          (fun _ _ => rfl)) ?_
      ipm goal split left [hu1232, hsd_cl, hrem_pa_own, hloc_pa_own, hsm, hheap_td, habort_pre]
      · dsimp only [bug37TryDecryptSpec, rdRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
        ipm goal split
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            ab0_align8 hab 1232, ab0_bound hab 1232 48,
            hrem_ne, hsm_ne, hsm_al, htd_dom,
            by dsimp [paP, bug37DecPhys] at hpa_in ⊢; omega,
            by dsimp [saP, bug37DecSlots] at hsa_in ⊢; omega⟩
        ipm frame!
      dsimp only [bug37TryDecryptSpec, rdRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, rdWpOps]
      ipm intro pure hfalse
      exact False.elim hfalse
    · dsimp only [FrameB14, Val.encodeLE, ptsToU64, ptsToU8]; ipm frame!

end

end BugInjection.Proofs.Computational.NatTail.Bug37Decrypt
