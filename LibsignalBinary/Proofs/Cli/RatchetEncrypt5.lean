/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt3 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt4
import LibsignalBinary.Proofs.Cli.RatchetEncrypt5a
import GeneratedLean.CliAtoms

/-!
# `libsignal_cli_ratchet::encrypt` Trust Check & Save/Apply/Store Tail (`Cli.RatchetEncrypt5`)
Proves `encrypt_trust_and_finish` (`+0xa8c..exit`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetEncrypt5

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Qp Reaches ReachesAt SepPersistent SepProp StackBelow emp emp_sepConj fdCredit fsEntries ptsTo ptsToU128 ptsToU32 ptsToU64 ptsToU8 ptsToUninit ptsToUninit_add ptsTo_append pure_sepConj_elim_left pure_sepConj_intro_left regsOwn sepConj sepConj_assoc sepConj_emp sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro sepImp_mp)
open Carbon.ObjLink (LinkPlacement)
open CryptoGames.LibsignalSession (ShaCompress IdentityKey OutgoingTripleRatchet)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word speTagBaseWord SignalProtocolErrorAnyOwn RustVecU8Own RustVecVecU8Own IdentityKeyAt ProtoSessionData SessionStructureOwn OutgoingTripleRatchetOwn)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (addressTextBytes CliAddressRef CiphertextMessageVal CiphertextMessageOwn PollReadyCiphertextResultOwn DirOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (applyOtrProto otrApplyToSessionStateSpec_frameX16 otrApplyToSessionStateSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (saveIdentityFutVtAtom isTrustedIdentityFutVtAtom DynFutureVtableLoaded dirUpsert DirValidRead identitiesDirBytes evalPeerIdentity)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.RatchetDefs (encryptAtom ctx_encrypt_code ratchetEncFinish mallocPhysCost_le_linear mallocSlotsCost_le_const)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (dealloc_no_refund_in_hrm_ctx reaches_bind_framed reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (SavedRegs96 split_ptsTo_word64 split_ptsTo_word128 reaches_materialize_uninit reaches_ptsTo_lt_pow64 reaches_blr_call relocAt_of_relocHead relocHead_vecU8 relocHead_speAny relocHead_otr)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (Words192At spe_withString_own stringCloneVecSpec_frameX16 stringCloneVecSpec_frameX30 string_clone_vec_ok reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_boxed32Ptr3 reaches_forget_boxed32Trust)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq reaches_apply_sub OptOtrSlotOwn EncryptLocals EncryptPollSlots encrypt_drop_cm_cleanup_err)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt4 (simdCsEq_trans_cs reaches_pers_extract reaches_clean_ctx vt_slot_save_identity pollReadyBool_some word64_truncate8_cons applyOtrProto_otrSessionAfter neg2_add2_ne_zero_iff neg3_add3_ne_zero_iff sepImp_mp_swap split_ptsTo_40_off8 reaches_forget_poll48 reaches_forget_pair24 reaches_opt_drop_d90 encrypt_store_session_from_e04)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt5a (vt_slot_is_trusted_id ptsTo_eq_words192_u64 reaches_opt_drop_bc0)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom)

attribute [local simp] readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  otrApplyToSessionStateSpec_frameX16 otrApplyToSessionStateSpec_frameX30 stringCloneVecSpec_frameX16 stringCloneVecSpec_frameX30


/-! ## 2. `apply_to_session_state` (`+0xdb0`), `save_identity` (`+0xbf0`), & Untrusted Error (`+0xc94`) -/

@[expose] def EncryptFinishCore {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs) (sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr futVt wakerVt : BitVec 64)
    (sdCur : ProtoSessionData) (otr' : OutgoingTripleRatchet (List (BitVec 8))) (remoteIk : IdentityKey) (cm : CiphertextMessageVal) : SepProp :=
  let spF := rb0.sp - 3040#64
  ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x38 ∗ ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗
    ptsToU64 (spF + 0x40#64) .full (spF + 0x350#64) ∗ ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗ ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗
    EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗
    SessionStructureOwn m.Block (spF + 0x128#64) .full sdCur ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗
    OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr' ∗ IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗
    CiphertextMessageOwn m.Block (spF + 0x370#64) .full cm ∗ EncryptPollSlots spF 1#8 futPtr futVt wakerVt ∗
    ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗ ptsToUninit (spF + 0x580#64) 0x600 ∗ SavedRegs96 (spF + 0xb80#64) rb0

@[expose] def EncryptExitPost (rb0 : MachineRegs) (rem : Nat) (Out : SepProp) (pc' : BitVec 64) : SepProp :=
  ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3040) ∗ Out

set_option maxHeartbeats 400000 in
private theorem encrypt_apply_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {abortPre : SepProp} {rb0 rb : MachineRegs} {rem pa1 sa1 : Nat}
    {sretPtr : BitVec 64} {sd : ProtoSessionData} {otr' : OutgoingTripleRatchet (List (BitVec 8))}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 128 + max m.mallocStackNeed m.freeStackNeed ≤ rem)
    (hpa1 : mallocPhysCost 32 ≤ pa1) (hsa1 : mallocSlotsCost 32 ≤ sa1)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64)
    (hx27 : rb.x27 = resultOkNeg2Word) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimd : SimdCsEq rb0 rb) :
    let spF := rb0.sp - 3040#64
    ReachesAt onExit (pl.atomAddr encryptAtom.id + 0xdb0#64) (pl.atomAddr encryptAtom.id + 0xe04#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗
        SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd) ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗
        OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr' ∗ ptsToU8 (spF + 0x469#64) .full 1#8 ∗
        ptsToUninit (spF + 0x580#64) 200 ∗ m.Heap pa1 sa1)
      (∃ₛ r : MachineRegs, ⌜r.sp = spF ∧ r.x19 = sretPtr ∧ r.x20 = spF + 0x58#64 ∧ r.x25 = spF + 0x580#64 ∧
          r.x26 = spF + 0x9d0#64 ∧ r.x28 = spF + 0x4a0#64 ∧ SimdCsEq rb0 r⌝ ∗
        regsOwn r ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗
        SessionStructureOwn m.Block (spF + 0x128#64) .full (applyOtrProto otr' sd) ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗
        ptsToUninit (spF + 0x288#64) 200 ∗ ptsToU8 (spF + 0x469#64) .full 0#8 ∗
        ptsToUninit (spF + 0x580#64) 200 ∗ m.Heap (pa1 - mallocPhysCost 32) (sa1 - mallocSlotsCost 32)) := by
  have hcode := ctx_encrypt_code hctx; have hven_app := hpl.no_veneers encryptAtom.id 0xe00
  have _ := hcode; have _ := hven_app; have _ := hrem; have _ := hpa1; have _ := hsa1; intro spF; unfold ReachesAt
  have hs580_200 : (spF + 0x580#64).toNat + (8 + 192) ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  refine reaches_apply_sub (relocAt_of_relocHead (relocHead_otr m.Block otr') (by decide) (spF + 0x288#64) (spF + 0x580#64) hs580_200) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨bs200, hl200⟩
  refine reaches_apply_sub (Entails.of_eq (ptsTo_eq_words192_u64 (spF + 0x288#64) hl200)) (by sep_frame; exact Entails.rfl) ?_
  have hr : rb = ({ rb with sp := spF, x19 := sretPtr, x20 := spF + 0x58#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x27 := resultOkNeg2Word, x28 := spF + 0x4a0#64 }) := by
    cases rb; dsimp only at hsp hx19 hx20 hx25 hx26 hx27 hx28 ⊢; rw [hsp, hx19, hx20, hx25, hx26, hx27, hx28]
  rw [hr]; dsimp only [Words192At, spF]; sym_steps to 0xe00
  repeat rw [← ptsToU128_pair_eq]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hdst_otr : (Words192At ((rb0.sp - 3040#64) + 0x580#64) (bs200.take 192) ∗
      ptsToU64 ((rb0.sp - 3040#64) + 0x640#64) .full (word64OfBytesLE (bs200.drop 192) 0) ∗
      (ptsTo ((rb0.sp - 3040#64) + 0x580#64) .full bs200 -∗ OutgoingTripleRatchetOwn m.Block ((rb0.sp - 3040#64) + 0x580#64) .full otr')) ⊢
      OutgoingTripleRatchetOwn m.Block ((rb0.sp - 3040#64) + 0x580#64) .full otr' := by
    have heq := (ptsTo_eq_words192_u64 ((rb0.sp - 3040#64) + 0x580#64) hl200).symm
    rw [show ((rb0.sp - 3040#64) + 0x580#64) + 0xc0#64 = (rb0.sp - 3040#64) + 0x640#64 by bv_omega] at heq
    dsimp only [Words192At] at heq ⊢
    refine Entails.trans ?_ (sepImp_mp_swap (ptsTo ((rb0.sp - 3040#64) + 0x580#64) .full bs200) _); rw [← heq]; sep_perm
  have hsrc_otr := (ptsTo_eq_words192_u64 ((rb0.sp - 3040#64) + 0x288#64) hl200).symm
  dsimp only [Words192At] at hdst_otr hsrc_otr
  refine reaches_apply_sub hdst_otr (by dsimp only [ptsToU128, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (Entails.of_eq hsrc_otr) (by dsimp only [ptsToU128, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x288#64) 200 hl200 (by sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  sym_call (hproto.otr_apply_to_session_ok ((rb0.sp - 3040#64) + 0x580#64) ((rb0.sp - 3040#64) + 0x128#64) otr' (pops.otrSessionAfter sd) pa1 sa1)
  have hcsApp := ‹CalleeSavedPreserved _ _›
  rw [applyOtrProto_otrSessionAfter (hproto.otr_session_after_eq sd)]
  sym_bind_regs rOut
  have _ := simdCsEq_trans_cs hsimd hcsApp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  sym_pack_post [rOut]

set_option maxHeartbeats 400000 in
private theorem encrypt_apply_from_db0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa1 sa1 paOrig saOrig : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr1 wakerVt : BitVec 64} {dqR dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {rName : List (BitVec 8)} {rDev : BitVec 8} {chIdOwn chIdPeers' chSess : DirChanges}
    {sd : ProtoSessionData} {otr' : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey} {cm : CiphertextMessageVal}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hrem : 256 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hrName_le : rName.length ≤ 8180) (hch_sess : chSess.length ≤ 64) (hser_bnd : sops.sessSerBounded [] (some (applyOtrProto otr' sd)))
    (hpa1 : 3250000 + sops.sessPollPhys ≤ pa1) (hsa1 : 192 + sops.sessPollSlots ≤ sa1) (hpa_orig : paOrig ≤ pa1 - (3250000 + sops.sessPollPhys))
    (hsa_orig : saOrig ≤ sa1 - (192 + sops.sessPollSlots)) (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx27 : rb.x27 = resultOkNeg2Word)
    (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimd : SimdCsEq rb0 rb)
    (hwandOk : ∀ (pa' sa' : Nat) (serBs : List (BitVec 8)), sops.sessEnc [] (some (applyOtrProto otr' sd)) = some serBs → paOrig ≤ pa' → saOrig ≤ sa' →
      PollReadyCiphertextResultOwn m.Block sretPtr (some cm) ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers' ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out)
    (hwandErr : ∀ (pa' sa' : Nat) (c3 : DirChanges), sops.sessEnc [] (some (applyOtrProto otr' sd)) = none → paOrig ≤ pa' → saOrig ≤ sa' →
      PollReadyCiphertextResultOwn m.Block sretPtr none ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers' ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    Reaches onExit (pl.atomAddr encryptAtom.id + 0xdb0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 3040#64) rem ∗
        EncryptFinishCore m rb0 sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr1 (pl.atomAddr saveIdentityFutVtAtom.id) wakerVt
          (pops.otrSessionAfter sd) otr' remoteIk cm ∗
        CliAddressRef m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers' ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hpc32 := mallocPhysCost_le_linear 32; have hsc32 := mallocSlotsCost_le_const 32
  let spF := rb0.sp - 3040#64; dsimp only [EncryptFinishCore, EncryptPollSlots, EncryptExitPost]
  have h580_sp : ptsToUninit (spF + 0x580#64) 0x600 = (ptsToUninit (spF + 0x580#64) 200 ∗ ptsToUninit (spF + 0x648#64) 0x538) := by
    rw [ptsToUninit_add (m := 200) (n := 0x538) (by decide), show (spF + 0x580#64) + 200#64 = spF + 0x648#64 by bv_omega]
  refine reaches_apply_sub (Entails.of_eq h580_sp) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (encrypt_apply_step hpl hctx hproto hsp0 hf_le (by omega) (by omega) (by omega) hsp hx19 hx20 hx25 hx26 hx27 hx28 hsimd) ?_
  sym_open_inv as ⟨r1, ha_sp, ha_19, ha_20, ha_25, ha_26, ha_28, hsimdA⟩
  refine reaches_merge_uninit (spF + 0x580#64) 200 0x538 (by decide)
    (by rw [show (spF + 0x580#64) + 200#64 = spF + 0x648#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  simp only [Nat.reduceAdd]
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  exact Reaches.mono_pre (by dsimp only [EncryptPollSlots]; sep_cancel)
    (encrypt_store_session_from_e04 (m := m) (rb := r1) (pa1 := pa1 - mallocPhysCost 32) (sa1 := sa1 - mallocSlotsCost 32)
      (paOrig := paOrig) (saOrig := saOrig) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr)
      (sessPtr := sessPtr) (idPtr := idPtr) (futPtr1 := futPtr1) (wakerVt := wakerVt) (w38 := (rb0.sp - 3040#64) + 0x288#64)
      (sdAfter := applyOtrProto otr' sd) (remoteIk := remoteIk) (cm := cm) (Frame := Frame)
      hpl hctx hm hs hsp0 hf_le hrem hsret_al hsret_248 hrName_le hch_sess hser_bnd (by omega) (by omega) (by omega) (by omega)
      ha_sp ha_19 ha_20 ha_25 ha_26 ha_28 hsimdA hwandOk hwandErr)

private theorem split_ptsTo_bool_off8 (base : BitVec 64) (b : BitVec 8) {t : List (BitVec 8)} (ht : t.length = 39) :
    (ptsToU8 (base + 8#64) .full b ∗ ptsTo (base + 9#64) .full t) ⊢ ptsToU64 (base + 8#64) .full (word64OfBytesLE (b :: t) 0) ∗
      ptsToU64 (base + 16#64) .full (word64OfBytesLE ((b :: t).drop 8) 0) ∗ ptsToU128 (base + 24#64) .full (word128OfBytesLE ((b :: t).drop 16) 0) ∗
      ptsToU64 (base + 40#64) .full (word64OfBytesLE ((b :: t).drop 32) 0) := by
  have hm := (ptsTo_append (addr := base + 8#64) (dq := .full) (bs1 := [b]) (bs2 := t) (by simp [ht])).symm
  rw [show BitVec.ofNat 64 ([b] : List (BitVec 8)).length = 1#64 from rfl, show (base + 8#64) + 1#64 = base + 9#64 by bv_omega] at hm
  exact Entails.trans (Entails.of_eq hm) (split_ptsTo_40_off8 base (by simp [ht]))

set_option maxHeartbeats 400000 in
private theorem encrypt_save_post_poll {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa1 sa1 paOrig saOrig : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr1 wakerVt : BitVec 64} {dqR dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {rName : List (BitVec 8)} {rDev : BitVec 8} {bSave : Bool} {chIdOwn chIdPeers' chSess : DirChanges}
    {sd : ProtoSessionData} {otr' : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey} {cm : CiphertextMessageVal}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hrem : 256 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hrName_le : rName.length ≤ 8180) (hch_sess : chSess.length ≤ 64) (hser_bnd : sops.sessSerBounded [] (some (applyOtrProto otr' sd)))
    (hpa1 : 3250000 + sops.sessPollPhys ≤ pa1) (hsa1 : 192 + sops.sessPollSlots ≤ sa1) (hpa_orig : paOrig ≤ pa1 - (3250000 + sops.sessPollPhys))
    (hsa_orig : saOrig ≤ sa1 - (192 + sops.sessPollSlots)) (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx22 : rb.x22 = (rb0.sp - 3040#64) + 0x8b8#64) (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64)
    (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimd : SimdCsEq rb0 rb)
    (hwandOk : ∀ (pa' sa' : Nat) (serBs : List (BitVec 8)), sops.sessEnc [] (some (applyOtrProto otr' sd)) = some serBs → paOrig ≤ pa' → saOrig ≤ sa' →
      PollReadyCiphertextResultOwn m.Block sretPtr (some cm) ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers' ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out)
    (hwandErr : ∀ (pa' sa' : Nat) (c3 : DirChanges), sops.sessEnc [] (some (applyOtrProto otr' sd)) = none → paOrig ≤ pa' → saOrig ≤ sa' →
      PollReadyCiphertextResultOwn m.Block sretPtr none ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers' ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0xc1c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x38 ∗ ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗
        ptsToU64 (spF + 0x40#64) .full (spF + 0x350#64) ∗ ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗ ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd) ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗
        OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr' ∗ IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗
        CiphertextMessageOwn m.Block (spF + 0x370#64) .full cm ∗ EncryptPollSlots spF 1#8 futPtr1 (pl.atomAddr saveIdentityFutVtAtom.id) wakerVt ∗
        ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗ ExtDepsStoresLayout.PollReadyBoolResultOwn m.Block (spF + 0x580#64) (some bSave) ∗
        ptsToUninit (spF + 0x5b0#64) 0x3e0 ∗ ptsToUninit (spF + 0x990#64) 24 ∗ ptsToUninit (spF + 0x9a8#64) 0x1d8 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗
        ExtDepsStoresLayout.BoxedFuture32Ptr3Own m.Block futPtr1 idPtr remotePtr (spF + 0x350#64) 1#8 ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers' ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hven_d1 := hpl.no_veneers encryptAtom.id 0xdac; have _ := hcode; have _ := hven_d1
  intro spF; unfold EncryptExitPost; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  refine reaches_pers_extract hs.vt_save_identity ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  rw [pollReadyBool_some]; sym_open_inv as ⟨tail39, _, hl39⟩
  have hl40 : ((if bSave then (1#8 : BitVec 8) else 0#8) :: tail39).length = 40 := by simp [hl39]
  refine reaches_apply_sub (split_ptsTo_bool_off8 (spF + 0x580#64) _ hl39) (by sep_frame; exact Entails.rfl) ?_
  have hr : rb = ({ rb with sp := spF, x19 := sretPtr, x20 := spF + 0x58#64, x22 := spF + 0x8b8#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64 }) := by
    cases rb; dsimp only at hsp hx19 hx20 hx22 hx25 hx26 hx28 ⊢; rw [hsp, hx19, hx20, hx22, hx25, hx26, hx28]
  rw [hr]; dsimp only [EncryptLocals, EncryptPollSlots, spF]; sym_steps to 0xd90; sym_bind_regs rPreD1
  refine reaches_opt_drop_d90 (rb := rPreD1) (rem := rem) hctx hs.fut_drop_noop_ok (by dsimp only [rPreD1]; exact hspF_al) rfl
    (by rw [show rPreD1.sp = rb0.sp - 3040#64 from rfl]; sep_frame; exact Entails.rfl) fun rAfterD1 hcsD1 => ?_
  rw [show rPreD1.sp = rb0.sp - 3040#64 from rfl]
  refine reaches_forget_boxed32Ptr3 futPtr1 idPtr remotePtr ((rb0.sp - 3040#64) + 0x350#64) 1#8 (by sep_frame; exact Entails.rfl) fun _ => ?_
  have hd1_sp := hcsD1.sp_eq; have hd1_19 := hcsD1.x19_eq; have hd1_20 := hcsD1.x20_eq; have hd1_22 := hcsD1.x22_eq
  have hd1_24 := hcsD1.x24_eq; have hd1_25 := hcsD1.x25_eq; have hd1_26 := hcsD1.x26_eq; have hd1_27 := hcsD1.x27_eq; have hd1_28 := hcsD1.x28_eq
  have hrD1 : rAfterD1 = ({ rAfterD1 with sp := rb0.sp - 3040#64, x19 := sretPtr, x20 := (rb0.sp - 3040#64) + 0x58#64, x22 := futPtr1, x24 := pl.atomAddr saveIdentityFutVtAtom.id, x25 := (rb0.sp - 3040#64) + 0x580#64, x26 := (rb0.sp - 3040#64) + 0x9d0#64, x27 := resultOkNeg2Word, x28 := (rb0.sp - 3040#64) + 0x4a0#64 }) := by
    cases rAfterD1; dsimp only [rPreD1, resultOkNeg2Word] at hd1_sp hd1_19 hd1_20 hd1_22 hd1_24 hd1_25 hd1_26 hd1_27 hd1_28 ⊢; rw [hd1_sp, hd1_19, hd1_20, hd1_22, hd1_24, hd1_25, hd1_26, hd1_27, hd1_28]
  rw [hrD1]; sym_steps to 0xdac; (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  sym_call (dealloc_no_refund_in_hrm_ctx m futPtr1 32 pa1 sa1 hpl hs.runtimeCtx hm); have hcsF1 := ‹CalleeSavedPreserved _ _›
  refine reaches_forget_poll48 ((rb0.sp - 3040#64) + 0x580#64) hl40 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
    (reaches_forget_pair24 ((rb0.sp - 3040#64) + 0x990#64) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)
  refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 48 0x3e0 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x580#64) + 48#64 = (rb0.sp - 3040#64) + 0x5b0#64 by bv_omega]; sep_frame; exact Entails.rfl)
    (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 0x410 24 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x580#64) + 0x410#64 = (rb0.sp - 3040#64) + 0x990#64 by bv_omega]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 0x428 0x1d8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x580#64) + 0x428#64 = (rb0.sp - 3040#64) + 0x9a8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_))
  sym_bind_regs rDb0; simp only [Nat.reduceAdd]
  have hsimd_chain := simdCsEq_trans_cs (simdCsEq_trans_cs hsimd hcsD1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hcsF1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact Reaches.mono_pre (by dsimp only [EncryptFinishCore, EncryptLocals, EncryptPollSlots, ptsToU128, ptsToU64, ptsToU8, ptsToU32]; sep_cancel)
    (encrypt_apply_from_db0 (m := m) (rb := rDb0) (pa1 := pa1) (sa1 := sa1) (paOrig := paOrig) (saOrig := saOrig)
      (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
      (futPtr1 := futPtr1) (wakerVt := wakerVt) (sd := sd) (otr' := otr') (remoteIk := remoteIk) (cm := cm) (Frame := Frame)
      hpl hctx hm hproto hs hsp0 hf_le hrem hsret_al hsret_248 hrName_le hch_sess hser_bnd hpa1 hsa1 hpa_orig hsa_orig
      rfl rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, rDb0]; exact hsimd_chain) hwandOk hwandErr)

set_option maxHeartbeats 400000 in
private theorem encrypt_save_and_store_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa0 sa0 paOrig saOrig : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr0 futVt0 wakerVt : BitVec 64} {dqR dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {rName : List (BitVec 8)} {rDev : BitVec 8} {chIdOwn chIdPeers chSess : DirChanges}
    {peerOpt : Option IdentityKey} {sd : ProtoSessionData} {otr' : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey} {cm : CiphertextMessageVal}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hrem : 256 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrName_le : rName.length ≤ 8180) (hval_id : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hch_peers : chIdPeers.length ≤ 64) (hch_sess : chSess.length ≤ 64) (hser_bnd : sops.sessSerBounded [] (some (applyOtrProto otr' sd)))
    (heval : evalPeerIdentity entries chIdPeers rName = some peerOpt) (hpa0 : 4340000 + sops.sessPollPhys + sops.pollPhys ≤ pa0) (hsa0 : 256 + sops.sessPollSlots + sops.pollSlots ≤ sa0)
    (hpa_orig : paOrig ≤ pa0 - (4340000 + sops.sessPollPhys + sops.pollPhys)) (hsa_orig : saOrig ≤ sa0 - (256 + sops.sessPollSlots + sops.pollSlots))
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64) (hx22 : rb.x22 = (rb0.sp - 3040#64) + 0x8b8#64)
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimd : SimdCsEq rb0 rb)
    (hwandOk : ∀ (pa' sa' : Nat) (serBs : List (BitVec 8)), sops.sessEnc [] (some (applyOtrProto otr' sd)) = some serBs → paOrig ≤ pa' → saOrig ≤ sa' →
      PollReadyCiphertextResultOwn m.Block sretPtr (some cm) ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full (dirUpsert chIdPeers rName remoteIk.publicKey.serialize) ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out)
    (hwandErr : ∀ (pa' sa' : Nat) (c3 : DirChanges), sops.sessEnc [] (some (applyOtrProto otr' sd)) = none → paOrig ≤ pa' → saOrig ≤ sa' →
      PollReadyCiphertextResultOwn m.Block sretPtr none ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full (dirUpsert chIdPeers rName remoteIk.publicKey.serialize) ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    Reaches onExit (pl.atomAddr encryptAtom.id + 0xbf0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 3040#64) rem ∗
        EncryptFinishCore m rb0 sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr0 futVt0 wakerVt (pops.otrSessionAfter sd) otr' remoteIk cm ∗
        CliAddressRef m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa0 sa0 ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hpc32 := mallocPhysCost_le_linear 32; have hsc32 := mallocSlotsCost_le_const 32
  have _ := hcode; let spF := rb0.sp - 3040#64; dsimp only [EncryptFinishCore, EncryptExitPost]
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hs580_al : ((rb0.sp - 3040#64) + 0x580#64).toNat % 8 = 0 := by bv_omega
  have hs580_48 : ((rb0.sp - 3040#64) + 0x580#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  refine reaches_pers_extract (vt_slot_save_identity hctx) ?_; sym_open_inv
  have h580_sp : ptsToUninit (spF + 0x580#64) 0x600 =
      (ptsToUninit (spF + 0x580#64) 48 ∗ ptsToUninit (spF + 0x5b0#64) 0x3e0 ∗ ptsToUninit (spF + 0x990#64) 24 ∗ ptsToUninit (spF + 0x9a8#64) 0x1d8) := by
    rw [ptsToUninit_add (m := 48) (n := 0x5d0) (by decide), show (spF + 0x580#64) + 48#64 = spF + 0x5b0#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x5b0#64) (m := 0x3e0) (n := 0x1f0) (by decide), show (spF + 0x5b0#64) + 0x3e0#64 = spF + 0x990#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x990#64) (m := 24) (n := 0x1d8) (by decide), show (spF + 0x990#64) + 24#64 = spF + 0x9a8#64 by bv_omega]
  refine reaches_apply_sub (Entails.of_eq h580_sp) (by sep_frame; exact Entails.rfl) ?_
  have hr : rb = ({ rb with sp := spF, x19 := sretPtr, x20 := spF + 0x58#64, x22 := spF + 0x8b8#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64 }) := by
    cases rb; dsimp only at hsp hx19 hx20 hx22 hx25 hx26 hx28 ⊢; rw [hsp, hx19, hx20, hx22, hx25, hx26, hx28]
  rw [hr]; dsimp only [EncryptLocals, EncryptPollSlots, spF]; sym_steps; sym_step; sym_bind_regs rCall1
  refine reaches_blr_call (rb := rCall1) (cap := rem) (nextPc := pl.atomAddr encryptAtom.id + 0xc04#64)
    (hs.save_identity_ok idPtr remotePtr ((rb0.sp - 3040#64) + 0x350#64) pa0 sa0)
    hspF_al rfl (by dsimp only [ExtDepsStoresSpecs.saveIdentitySpec, ExtDepsStoresSpecs.boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [ExtDepsStoresSpecs.saveIdentitySpec, ExtDepsStoresSpecs.boxed32Ptr3TraitSpec]
        rw [show rCall1.sp = rb0.sp - 3040#64 from rfl, pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rRet1 hcs1 => ?_
  rw [show rCall1.sp = rb0.sp - 3040#64 from rfl]
  dsimp only [ExtDepsStoresSpecs.saveIdentitySpec, ExtDepsStoresSpecs.boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt1⟩
  refine reaches_pers_extract hs.vt_save_identity ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  have h1_sp := hcs1.sp_eq; have h1_19 := hcs1.x19_eq; have h1_20 := hcs1.x20_eq; have h1_22 := hcs1.x22_eq
  have h1_25 := hcs1.x25_eq; have h1_26 := hcs1.x26_eq; have h1_28 := hcs1.x28_eq
  have hx1_1 : rRet1 = ({ rRet1 with sp := rb0.sp - 3040#64, x1 := pl.atomAddr saveIdentityFutVtAtom.id }) := by
    cases rRet1; dsimp only [rCall1] at h1_sp hvt1 ⊢; rw [h1_sp, hvt1]
  rw [hx1_1]; sym_steps; sym_step; sym_bind_regs rPoll1
  refine reaches_blr_call (rb := rPoll1) (cap := rem) (nextPc := pl.atomAddr encryptAtom.id + 0xc1c#64)
    (hs.poll_save_identity_ok ((rb0.sp - 3040#64) + 0x580#64) rRet1.x0 idPtr remotePtr ((rb0.sp - 3040#64) + 0x350#64)
      dqR .full dqFs entries chIdPeers rName rDev remoteIk (pa0 - mallocPhysCost 32) (sa0 - mallocSlotsCost 32))
    hspF_al rfl (by dsimp only [ExtDepsStoresSpecs.saveIdentityPollSpec]; omega)
    (by dsimp only [ExtDepsStoresSpecs.saveIdentityPollSpec]
        rw [show rPoll1.sp = rb0.sp - 3040#64 from rfl, pure_eq_emp ⟨rfl, rfl, hs580_al, hs580_48, hid_80, hrName_le, hch_peers, hval_id, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rRet2 hcs2 => ?_
  rw [show rPoll1.sp = rb0.sp - 3040#64 from rfl]; dsimp only [ExtDepsStoresSpecs.saveIdentityPollSpec]; rw [heval]; dsimp only
  sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩
  have h2_sp := hcs2.sp_eq; have h2_19 := hcs2.x19_eq; have h2_20 := hcs2.x20_eq; have h2_22 := hcs2.x22_eq
  have h2_25 := hcs2.x25_eq; have h2_26 := hcs2.x26_eq; have h2_28 := hcs2.x28_eq
  dsimp only [rPoll1, rCall1] at h1_19 h1_20 h1_22 h1_25 h1_26 h1_28 h2_sp h2_19 h2_20 h2_22 h2_25 h2_26 h2_28
  have hr2 : rRet2 = ({ rRet2 with sp := rb0.sp - 3040#64, x19 := sretPtr, x20 := (rb0.sp - 3040#64) + 0x58#64, x22 := (rb0.sp - 3040#64) + 0x8b8#64, x25 := (rb0.sp - 3040#64) + 0x580#64, x26 := (rb0.sp - 3040#64) + 0x9d0#64, x28 := (rb0.sp - 3040#64) + 0x4a0#64 }) := by
    cases rRet2; dsimp only at h2_sp h2_19 h2_20 h2_22 h2_25 h2_26 h2_28 ⊢; rw [h2_sp, h2_19, h1_19, h2_20, h1_20, h2_22, h1_22, h2_25, h1_25, h2_26, h1_26, h2_28, h1_28]
  rw [hr2]; (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  have hsimd2 := simdCsEq_trans_cs (simdCsEq_trans_cs hsimd hcs1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hcs2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hnext := encrypt_save_post_poll (m := m) (rb := { rRet2 with sp := rb0.sp - 3040#64, x19 := sretPtr, x20 := (rb0.sp - 3040#64) + 0x58#64, x22 := (rb0.sp - 3040#64) + 0x8b8#64, x25 := (rb0.sp - 3040#64) + 0x580#64, x26 := (rb0.sp - 3040#64) + 0x9d0#64, x28 := (rb0.sp - 3040#64) + 0x4a0#64 })
    (pa1 := pa1) (sa1 := sa1) (paOrig := paOrig) (saOrig := saOrig) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr)
    (sessPtr := sessPtr) (idPtr := idPtr) (futPtr1 := rRet1.x0) (wakerVt := wakerVt) (bSave := peerOpt.elim false (· != remoteIk))
    (chIdPeers' := dirUpsert chIdPeers rName remoteIk.publicKey.serialize) (sd := sd) (otr' := otr') (remoteIk := remoteIk) (cm := cm) (Frame := Frame)
    hpl hctx hm hproto hs hsp0 hf_le hrem hsret_al hsret_248 hrName_le hch_sess hser_bnd (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl hsimd2 hwandOk hwandErr
  exact Reaches.mono_pre (by cases peerOpt <;> (dsimp only [Option.elim, EncryptLocals, EncryptPollSlots, ptsToU64, ptsToU32, ptsToU8]; sep_cancel)) hnext

set_option maxHeartbeats 400000 in
private theorem encrypt_untrusted_from_c94 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa1 sa1 : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr0 futVt0 wakerVt : BitVec 64}
    {dqR : Dfrac} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {sdCur : ProtoSessionData} {otr' : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey} {cm : CiphertextMessageVal}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 96 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hrName_le : rName.length ≤ 8180)
    (hpa1 : mallocPhysCost rName.length ≤ pa1) (hsa1 : mallocSlotsCost rName.length ≤ sa1)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64)
    (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : ∀ pa' sa', pa1 - mallocPhysCost rName.length ≤ pa' → sa1 - mallocSlotsCost rName.length ≤ sa' →
      PollReadyCiphertextResultOwn m.Block sretPtr none ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0xc94#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x50 ∗ ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x128#64) .full sdCur ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗
        OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr' ∗ IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗ CiphertextMessageOwn m.Block (spF + 0x370#64) .full cm ∗
        EncryptPollSlots spF 1#8 futPtr0 futVt0 wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗
        ptsToUninit (spF + 0x580#64) 0x600 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗ m.Heap pa1 sa1 ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hven_cl := hpl.no_veneers encryptAtom.id 0xd34; have _ := hcode; have _ := hven_cl; intro spF; unfold EncryptExitPost
  have hs580_ne : ((rb0.sp - 3040#64) + 0x580#64) ≠ 0#64 := by bv_omega
  have hs580_al : ((rb0.sp - 3040#64) + 0x580#64).toNat % 8 = 0 := by bv_omega
  have hs580_24 : ((rb0.sp - 3040#64) + 0x580#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hrName_max : rName.length ≤ MAX_MALLOC_REQ := by dsimp only [MAX_MALLOC_REQ]; omega
  refine reaches_pers_extract hproto.maxLogOff ?_; dsimp only [LibsignalBinary.Proofs.Protocol.DefsSpecsWire.MaxLogOffCtx]
  refine reaches_ptsTo_lt_pow64 (ptr := pl.symAddr maxLogLevelFilterSym) (bs := leBytes64 0#64) (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) fun hlog_va => ?_
  have h580_sp : ptsToUninit (spF + 0x580#64) 0x600 = (ptsToUninit (spF + 0x580#64) 24 ∗ ptsToUninit (spF + 0x598#64) 1 ∗ ptsToUninit (spF + 0x599#64) 7 ∗
      ptsToUninit (spF + 0x5a0#64) 0x430 ∗ ptsToUninit (spF + 0x9d0#64) 16 ∗ ptsToUninit (spF + 0x9e0#64) 8 ∗ ptsToUninit (spF + 0x9e8#64) 192 ∗ ptsToUninit (spF + 0xaa8#64) 0xd8) := by
    rw [ptsToUninit_add (m := 24) (n := 0x5e8) (by decide), show (spF + 0x580#64) + 24#64 = spF + 0x598#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x598#64) (m := 1) (n := 0x5e7) (by decide), show (spF + 0x598#64) + 1#64 = spF + 0x599#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x599#64) (m := 7) (n := 0x5e0) (by decide), show (spF + 0x599#64) + 7#64 = spF + 0x5a0#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x5a0#64) (m := 0x430) (n := 0x1b0) (by decide), show (spF + 0x5a0#64) + 0x430#64 = spF + 0x9d0#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x9d0#64) (m := 16) (n := 0x1a0) (by decide), show (spF + 0x9d0#64) + 16#64 = spF + 0x9e0#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x9e0#64) (m := 8) (n := 0x198) (by decide), show (spF + 0x9e0#64) + 8#64 = spF + 0x9e8#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x9e8#64) (m := 192) (n := 0xd8) (by decide), show (spF + 0x9e8#64) + 192#64 = spF + 0xaa8#64 by bv_omega]
  refine reaches_apply_sub (Entails.of_eq h580_sp) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [CliAddressRef]; sym_open_inv as ⟨hrem_32⟩
  have hr : rb = ({ rb with sp := spF, x19 := sretPtr, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64 }) := by
    cases rb; dsimp only at hsp hx19 hx25 hx26 hx28 ⊢; rw [hsp, hx19, hx25, hx26, hx28]
  rw [hr]; dsimp only [EncryptLocals, spF, maxLogLevelFilterSym] at hlog_va ⊢; sym_steps to 0xd34
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  sym_call (string_clone_vec_ok m remotePtr ((rb0.sp - 3040#64) + 0x580#64) dqR rName pa1 sa1 hs.runtime hs.runtimeCtx hm)
  have hcsCl := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa2, sa2, hpa2, hsa2⟩
  have hsret16_24 : (sretPtr + 16#64).toNat + (8 + 16) ≤ 2 ^ 64 := by bv_omega
  refine reaches_apply_sub (relocAt_of_relocHead (relocHead_vecU8 m.Block rName) (by decide) ((rb0.sp - 3040#64) + 0x580#64) (sretPtr + 16#64) hsret16_24) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨bsVec24, hlVec24⟩
  have hvec_sp : ptsTo ((rb0.sp - 3040#64) + 0x580#64) .full bsVec24 = (ptsToU64 ((rb0.sp - 3040#64) + 0x580#64) .full (word64OfBytesLE bsVec24 0) ∗
      ptsToU64 ((rb0.sp - 3040#64) + 0x588#64) .full (word64OfBytesLE (bsVec24.drop 8) 0) ∗ ptsTo ((rb0.sp - 3040#64) + 0x590#64) .full (bsVec24.drop 16)) := by
    rw [split_ptsTo_word64 ((rb0.sp - 3040#64) + 0x580#64) (n := 16) hlVec24, split_ptsTo_word64 (((rb0.sp - 3040#64) + 0x580#64) + 8#64) (n := 8) (by simp [hlVec24])]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_apply_sub (Entails.of_eq hvec_sp) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_materialize_uninit ((rb0.sp - 3040#64) + 0x599#64) 7 (by sep_frame; exact Entails.rfl) fun pad7 hpad7 => ?_
  refine reaches_materialize_uninit ((rb0.sp - 3040#64) + 0x9e0#64) 8 (by sep_frame; exact Entails.rfl) fun pad8 hpad8 => ?_
  have hp9e0 : ptsTo ((rb0.sp - 3040#64) + 0x9e0#64) .full pad8 = ptsToU64 ((rb0.sp - 3040#64) + 0x9e0#64) .full (word64OfBytesLE pad8 0) := by
    rw [split_ptsTo_word64 ((rb0.sp - 3040#64) + 0x9e0#64) (n := 0) hpad8]
    have hnil : pad8.drop 8 = [] := by apply List.eq_nil_of_length_eq_zero; simp [hpad8]
    rw [hnil, Carbon.ptsTo_nil, sepConj_emp]
  refine reaches_apply_sub (Entails.of_eq hp9e0) (by sep_frame; exact Entails.rfl) ?_; sym_steps to 0xd48
  have htr_dev : (BitVec.zeroExtend 64 rDev).truncate 8 = rDev := by bv_omega
  have h16_pack : (ptsTo ((rb0.sp - 3040#64) + 0x590#64) .full (bsVec24.drop 16) ∗
      ptsToU8 ((rb0.sp - 3040#64) + 0x598#64) .full ((BitVec.zeroExtend 64 rDev).truncate 8) ∗
      ptsTo ((rb0.sp - 3040#64) + 0x599#64) .full pad7) =
      ptsToU128 ((rb0.sp - 3040#64) + 0x590#64) .full (word128OfBytesLE (bsVec24.drop 16 ++ (rDev :: pad7)) 0) := by
    dsimp only [ptsToU8]; rw [htr_dev]
    have h1 : (ptsTo ((rb0.sp - 3040#64) + 0x598#64) .full [rDev] ∗ ptsTo ((rb0.sp - 3040#64) + 0x599#64) .full pad7) =
        ptsTo ((rb0.sp - 3040#64) + 0x598#64) .full (rDev :: pad7) := by
      have ha := (ptsTo_append (addr := (rb0.sp - 3040#64) + 0x598#64) (dq := .full) (bs1 := [rDev]) (bs2 := pad7) (by simp [hpad7])).symm
      rw [show BitVec.ofNat 64 ([rDev] : List (BitVec 8)).length = 1#64 from rfl,
        show ((rb0.sp - 3040#64) + 0x598#64) + 1#64 = (rb0.sp - 3040#64) + 0x599#64 by bv_omega] at ha; exact ha
    have h2 : (ptsTo ((rb0.sp - 3040#64) + 0x590#64) .full (bsVec24.drop 16) ∗ ptsTo ((rb0.sp - 3040#64) + 0x598#64) .full (rDev :: pad7)) =
        ptsTo ((rb0.sp - 3040#64) + 0x590#64) .full (bsVec24.drop 16 ++ (rDev :: pad7)) := by
      have ha := (ptsTo_append (addr := (rb0.sp - 3040#64) + 0x590#64) (dq := .full) (bs1 := bsVec24.drop 16) (bs2 := rDev :: pad7) (by simp [hlVec24, hpad7])).symm
      rw [show BitVec.ofNat 64 (bsVec24.drop 16).length = 8#64 by simp [hlVec24], show ((rb0.sp - 3040#64) + 0x590#64) + 8#64 = (rb0.sp - 3040#64) + 0x598#64 by bv_omega] at ha; exact ha
    rw [h1, h2, split_ptsTo_word128 ((rb0.sp - 3040#64) + 0x590#64) (n := 0) (by simp [hlVec24, hpad7])]
    have hnil : (bsVec24.drop 16 ++ (rDev :: pad7)).drop 16 = [] := by apply List.eq_nil_of_length_eq_zero; simp [hlVec24, hpad7]
    rw [hnil, Carbon.ptsTo_nil, sepConj_emp]
  refine reaches_apply_sub (Entails.of_eq h16_pack) (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0xd5c
  refine reaches_forget_u64 ((rb0.sp - 3040#64) + 0x580#64) _ (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x588#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x590#64) 16 rfl (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) ?_))
  refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 8 8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 8#64 = (rb0.sp - 3040#64) + 0x580#64 by bv_omega]; sep_frame; exact Entails.rfl)
    (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 16 8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 16#64 = (rb0.sp - 3040#64) + 0x588#64 by bv_omega]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 24 16 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 24#64 = (rb0.sp - 3040#64) + 0x590#64 by bv_omega]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 40 0x430 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 40#64 = (rb0.sp - 3040#64) + 0x5a0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_)))
  have hrem_repack : (RustVecU8Own m.Block remotePtr dqR rName ∗ ptsToU8 (remotePtr + 24#64) dqR rDev) ⊢ CliAddressRef m.Block remotePtr dqR rName rDev := by
    dsimp only [CliAddressRef]; rw [pure_eq_emp hrem_32, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hrem_repack (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rD5c; simp only [Nat.reduceAdd]
  let bs40 := bsVec24 ++ ([rDev] ++ pad7 ++ pad8)
  have hl40 : bs40.length = 40 := by simp [bs40, hlVec24, hpad7, hpad8]
  have hb40_0 : word64OfBytesLE bs40 0 = word64OfBytesLE bsVec24 0 := RatchetEncrypt3.word64OfBytesLE_append_prefix (by omega)
  have hb40_8 : word64OfBytesLE (bs40.drop 8) 0 = word64OfBytesLE (bsVec24.drop 8) 0 := by
    rw [show bs40.drop 8 = bsVec24.drop 8 ++ ([rDev] ++ pad7 ++ pad8) by simp [bs40, List.drop_append, hlVec24]]
    exact RatchetEncrypt3.word64OfBytesLE_append_prefix (by simp [hlVec24])
  have hb40_16 : word128OfBytesLE (bs40.drop 16) 0 = word128OfBytesLE (bsVec24.drop 16 ++ (rDev :: pad7)) 0 := by
    have hd16 : bs40.drop 16 = (bsVec24.drop 16 ++ (rDev :: pad7)) ++ pad8 := by
      simp [bs40, List.drop_append, hlVec24, List.append_assoc]
    have hle : leBytes128 (word128OfBytesLE (bs40.drop 16) 0) =
        leBytes128 (word128OfBytesLE (bsVec24.drop 16 ++ (rDev :: pad7)) 0) := by
      rw [hd16, Carbon.Pure.leBytes128_word128OfBytesLE (by simp [hlVec24, hpad7, hpad8]),
        Carbon.Pure.leBytes128_word128OfBytesLE (by simp [hlVec24, hpad7])]
      simp only [List.drop_zero, List.take_append_of_le_length (by simp [hlVec24, hpad7] : 16 ≤ (bsVec24.drop 16 ++ (rDev :: pad7)).length)]
    simpa only [Carbon.Pure.word128OfBytesLE_leBytes128] using congrArg (fun bs => word128OfBytesLE bs 0) hle
  have hb40_32 : word64OfBytesLE (bs40.drop 32) 0 = word64OfBytesLE pad8 0 := by
    have hd32 : bs40.drop 32 = pad8 := by
      rw [show bs40 = (bsVec24 ++ (rDev :: pad7)) ++ pad8 by simp [bs40, List.append_assoc],
        List.drop_append_of_le_length (by simp [hlVec24, hpad7]),
        List.drop_eq_nil_of_le (by simp [hlVec24, hpad7]), List.nil_append]
    rw [hd32]
  have hsimdC := simdCsEq_trans_cs hsimd hcsCl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hspe : (ptsToU64 (sretPtr + 8#64) .full rD5c.x27 ∗ ptsTo (sretPtr + 16#64) .full bs40) ∗
      (ptsTo (sretPtr + 16#64) .full bsVec24 -∗ RustVecU8Own m.Block (sretPtr + 16#64) .full rName) ⊢
      SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full := by
    have hx27_eq : rD5c.x27 = speTagBaseWord + BitVec.ofNat 64 12 := by
      dsimp only [rD5c, speTagBaseWord]; decide
    have happ := ptsTo_append (addr := sretPtr + 16#64) (dq := .full) (bs1 := bsVec24) (bs2 := [rDev] ++ pad7 ++ pad8) (by simp [hlVec24, hpad7, hpad8])
    rw [show BitVec.ofNat 64 bsVec24.length = 24#64 by simp [hlVec24], show (sretPtr + 16#64) + 24#64 = (sretPtr + 8#64) + 32#64 by bv_omega] at happ
    have h16 : sretPtr + 16#64 = (sretPtr + 8#64) + 8#64 := by bv_omega
    dsimp only [bs40]; rw [hx27_eq, happ]
    refine Entails.trans ?_ (spe_withString_own m.Block (sretPtr + 8#64) 12 rName ([rDev] ++ pad7 ++ pad8) (by bv_omega) (by decide) (by simp [hpad7, hpad8]))
    rw [← h16]
    have hp : ((ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + BitVec.ofNat 64 12) ∗ (ptsTo (sretPtr + 16#64) .full bsVec24 ∗ ptsTo ((sretPtr + 8#64) + 32#64) .full ([rDev] ++ pad7 ++ pad8))) ∗
        (ptsTo (sretPtr + 16#64) .full bsVec24 -∗ RustVecU8Own m.Block (sretPtr + 16#64) .full rName)) =
        (ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + BitVec.ofNat 64 12) ∗ ((ptsTo (sretPtr + 16#64) .full bsVec24 -∗ RustVecU8Own m.Block (sretPtr + 16#64) .full rName) ∗ ptsTo (sretPtr + 16#64) .full bsVec24) ∗
        ptsTo ((sretPtr + 8#64) + 32#64) .full ([rDev] ++ pad7 ++ pad8)) := by sep_perm
    rw [hp]; exact sepConj_mono_right _ (sepConj_mono_left _ (sepImp_mp _ _))
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  exact Reaches.mono_pre (by rw [← hb40_16, ← hb40_32]; dsimp only [EncryptLocals, OptOtrSlotOwn, EncryptPollSlots, ptsToU128, ptsToU64, ptsToU32, ptsToU8]; sep_cancel)
    (encrypt_drop_cm_cleanup_err (m := m) (rb := rD5c) (pa := pa2) (sa := sa2) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr)
      (sessPtr := sessPtr) (idPtr := idPtr) (futPtr := futPtr0) (futVt := futVt0) (wakerVt := wakerVt) (w280 := (rb0.sp - 3040#64) + 0x128#64)
      (sdCur := sdCur) (otrOpt := some otr') (remoteIk := remoteIk) (cm := cm) (bs40 := bs40)
      (SpeHeap := ptsTo (sretPtr + 16#64) .full bsVec24 -∗ RustVecU8Own m.Block (sretPtr + 16#64) .full rName) (Frame := CliAddressRef m.Block remotePtr dqR rName rDev ∗ Frame)
      hpl hctx hs.runtimeCtx hm hsp0 hf_le (by omega) hsret_al hsret_248 hl40 rfl rfl rfl rfl hb40_0.symm hb40_8.symm
      (by dsimp only [SimdCsEq, rD5c]; exact hsimdC) hspe (Entails.trans (by sep_perm) (hwand pa2 sa2 hpa2 hsa2)))

/-! ## 3. Unified `is_trusted_identity` + Finish Tail (`+0xa8c`) & OTR Call Bridge -/

private def TrustFinishPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (paOrig saOrig : Nat) (sretPtr remotePtr sessPtr idPtr : BitVec 64) (dqR dqFs : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (Frame Out : SepProp) (ev : HrmSpecs.HrmEval (CiphertextMessageVal × DirChanges × DirChanges × DirChanges)) : Prop :=
  match ev with
  | .panic => False
  | .err => ∀ (pa' sa' : Nat) (c1 c2 c3 : DirChanges), paOrig ≤ pa' → saOrig ≤ sa' →
      PollReadyCiphertextResultOwn m.Block sretPtr none ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block idPtr 1#64 0 .full c1 ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out
  | .ok (cmOut, c1, c2, c3) => ∀ pa' sa' : Nat, paOrig ≤ pa' → saOrig ≤ sa' →
      PollReadyCiphertextResultOwn m.Block sretPtr (some cmOut) ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block idPtr 1#64 0 .full c1 ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out

set_option maxHeartbeats 400000 in
private theorem encrypt_trust_err_branch {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre Frame Out : SepProp}
    {rb0 rb : MachineRegs} {rem paT saT paOrig saOrig : Nat} {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtrT wakerVt : BitVec 64} {dqR dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {rName : List (BitVec 8)} {rDev : BitVec 8} {chIdOwn chIdPeers chSess : DirChanges}
    {sd : ProtoSessionData} {otr' : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey} {cm : CiphertextMessageVal}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 96 + m.freeStackNeed ≤ rem) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hpa_orig : paOrig ≤ paT) (hsa_orig : saOrig ≤ saT) (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr)
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimdT0 : SimdCsEq rb0 rb)
    (hwand : TrustFinishPost m paOrig saOrig sretPtr remotePtr sessPtr idPtr dqR dqFs entries rName rDev Frame Out .err) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0xabc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x38 ∗ ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗
        ptsToU64 (spF + 0x40#64) .full (spF + 0x350#64) ∗ ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗ ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd) ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗
        OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr' ∗ IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗
        CiphertextMessageOwn m.Block (spF + 0x370#64) .full cm ∗ EncryptPollSlots spF 1#8 futPtrT (pl.atomAddr isTrustedIdentityFutVtAtom.id) wakerVt ∗
        ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗ SignalProtocolErrorAnyOwn m.Block (spF + 0x580#64) .full ∗
        ptsToUninit (spF + 0x5b0#64) 0x3c0 ∗ ptsToUninit (spF + 0x970#64) 24 ∗ ptsToUninit (spF + 0x988#64) 0x1f8 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗
        ExtDepsStoresLayout.BoxedFuture32TrustOwn m.Block futPtrT idPtr remotePtr (spF + 0x350#64) 0#8 1#8 ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap paT saT ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hven_d0 := hpl.no_veneers encryptAtom.id 0xbdc; have _ := hcode; have _ := hven_d0
  intro spF; unfold EncryptExitPost; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hsret48 : (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  refine reaches_pers_extract hs.vt_is_trusted_id ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  refine reaches_apply_sub (relocHead_speAny m.Block ((rb0.sp - 3040#64) + 0x580#64) (sretPtr + 8#64) hsret48) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wSpe, bs40, hwSpe, hl40⟩
  refine reaches_apply_sub (split_ptsTo_40_off8 ((rb0.sp - 3040#64) + 0x580#64) hl40) (by sep_frame; exact Entails.rfl) ?_
  have hr : rb = ({ rb with sp := spF, x19 := sretPtr, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64 }) := by
    cases rb; dsimp only at hsp hx19 hx25 hx26 hx28 ⊢; rw [hsp, hx19, hx25, hx26, hx28]
  rw [hr]; dsimp only [EncryptLocals, EncryptPollSlots, spF]; sym_steps to 0xac4; sym_branch hpend0
  · sym_steps to 0xbc0; sym_bind_regs rPreD0
    refine reaches_opt_drop_bc0 (rb := rPreD0) (rem := rem) hctx hs.fut_drop_noop_ok (by dsimp only [rPreD0]; exact hspF_al) rfl
      (by rw [show rPreD0.sp = rb0.sp - 3040#64 from rfl]; sep_frame; exact Entails.rfl) fun rAfterD0 hcsD0 => ?_
    rw [show rPreD0.sp = rb0.sp - 3040#64 from rfl]
    refine reaches_forget_boxed32Trust futPtrT idPtr remotePtr ((rb0.sp - 3040#64) + 0x350#64) 0#8 1#8 (by sep_frame; exact Entails.rfl) fun _ => ?_
    have hd0_sp := hcsD0.sp_eq; have hd0_19 := hcsD0.x19_eq; have hd0_21 := hcsD0.x21_eq; have hd0_22 := hcsD0.x22_eq
    have hd0_23 := hcsD0.x23_eq; have hd0_24 := hcsD0.x24_eq; have hd0_26 := hcsD0.x26_eq; have hd0_27 := hcsD0.x27_eq; have hd0_28 := hcsD0.x28_eq
    have hrD0 : rAfterD0 = ({ rAfterD0 with sp := rb0.sp - 3040#64, x19 := sretPtr, x21 := word64OfBytesLE bs40 0, x22 := pl.atomAddr isTrustedIdentityFutVtAtom.id, x23 := word64OfBytesLE (bs40.drop 8) 0, x24 := futPtrT, x26 := (rb0.sp - 3040#64) + 0x9d0#64, x27 := wSpe, x28 := (rb0.sp - 3040#64) + 0x4a0#64 }) := by
      cases rAfterD0; dsimp only [rPreD0] at hd0_sp hd0_19 hd0_21 hd0_22 hd0_23 hd0_24 hd0_26 hd0_27 hd0_28 ⊢; rw [hd0_sp, hd0_19, hd0_21, hd0_22, hd0_23, hd0_24, hd0_26, hd0_27, hd0_28]
    rw [hrD0]; sym_steps to 0xbdc; (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
    sym_call (dealloc_no_refund_in_hrm_ctx m futPtrT 32 paT saT hpl hs.runtimeCtx hm); have hcsF0 := ‹CalleeSavedPreserved _ _›
    have h988_sp : ptsToUninit ((rb0.sp - 3040#64) + 0x988#64) 0x1f8 = (ptsToUninit ((rb0.sp - 3040#64) + 0x988#64) 0x48 ∗ ptsToUninit ((rb0.sp - 3040#64) + 0x9d0#64) 16 ∗ ptsToUninit ((rb0.sp - 3040#64) + 0x9e0#64) 8 ∗ ptsToUninit ((rb0.sp - 3040#64) + 0x9e8#64) 192 ∗ ptsToUninit ((rb0.sp - 3040#64) + 0xaa8#64) 0xd8) := by
      rw [ptsToUninit_add (m := 0x48) (n := 0x1b0) (by decide), show ((rb0.sp - 3040#64) + 0x988#64) + 0x48#64 = (rb0.sp - 3040#64) + 0x9d0#64 by bv_omega, ptsToUninit_add (addr := ((rb0.sp - 3040#64) + 0x9d0#64)) (m := 16) (n := 0x1a0) (by decide), show ((rb0.sp - 3040#64) + 0x9d0#64) + 16#64 = (rb0.sp - 3040#64) + 0x9e0#64 by bv_omega, ptsToUninit_add (addr := ((rb0.sp - 3040#64) + 0x9e0#64)) (m := 8) (n := 0x198) (by decide), show ((rb0.sp - 3040#64) + 0x9e0#64) + 8#64 = (rb0.sp - 3040#64) + 0x9e8#64 by bv_omega, ptsToUninit_add (addr := ((rb0.sp - 3040#64) + 0x9e8#64)) (m := 192) (n := 0xd8) (by decide), show ((rb0.sp - 3040#64) + 0x9e8#64) + 192#64 = (rb0.sp - 3040#64) + 0xaa8#64 by bv_omega]
    refine reaches_apply_sub (Entails.of_eq h988_sp) (by sep_frame; exact Entails.rfl) ?_; sym_steps to 0xbe4; sym_branch herr0
    · sym_steps to 0xd5c
      refine reaches_forget_poll48 ((rb0.sp - 3040#64) + 0x580#64) hl40 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) (reaches_forget_pair24 ((rb0.sp - 3040#64) + 0x970#64) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)
      refine reaches_forget_u64 ((rb0.sp - 3040#64) + 0x38#64) _ (by sep_frame; exact Entails.rfl) (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x40#64) _ (by sep_frame; exact Entails.rfl) (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x48#64) _ (by sep_frame; exact Entails.rfl) ?_))
      refine reaches_merge_uninit (rb0.sp - 3040#64) 0x38 8 (by decide) (by sep_frame; exact Entails.rfl) (reaches_merge_uninit (rb0.sp - 3040#64) 0x40 8 (by decide) (by sep_frame; exact Entails.rfl) (reaches_merge_uninit (rb0.sp - 3040#64) 0x48 8 (by decide) (by sep_frame; exact Entails.rfl) ?_))
      refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 8 48 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 8#64 = (rb0.sp - 3040#64) + 0x580#64 by bv_omega]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 56 0x3c0 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 56#64 = (rb0.sp - 3040#64) + 0x5b0#64 by bv_omega]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 0x3f8 24 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 0x3f8#64 = (rb0.sp - 3040#64) + 0x970#64 by bv_omega]; sep_frame; exact Entails.rfl)
            (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 0x410 0x48 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 0x410#64 = (rb0.sp - 3040#64) + 0x988#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_)))
      sym_bind_regs rErr0; simp only [Nat.reduceAdd]
      have hsimdE := simdCsEq_trans_cs (simdCsEq_trans_cs hsimdT0 hcsD0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hcsF0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact Reaches.mono_pre (by dsimp only [EncryptLocals, EncryptPollSlots, OptOtrSlotOwn, ptsToU128, ptsToU64, ptsToU32, ptsToU8]; sep_cancel)
        (encrypt_drop_cm_cleanup_err (m := m) (rb := rErr0) (pa := paT) (sa := saT) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr)
          (sessPtr := sessPtr) (idPtr := idPtr) (futPtr := futPtrT) (futVt := pl.atomAddr isTrustedIdentityFutVtAtom.id) (wakerVt := wakerVt)
          (w280 := (rb0.sp - 3040#64) + 0x128#64) (sdCur := pops.otrSessionAfter sd) (otrOpt := some otr') (remoteIk := remoteIk) (cm := cm) (bs40 := bs40)
          (SpeHeap := (ptsToU64 (sretPtr + 8#64) .full wSpe ∗ ptsTo (sretPtr + 16#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full)
          (Frame := CliAddressRef m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗ DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ Frame)
          hpl hctx hs.runtimeCtx hm hsp0 hf_le hrem hsret_al hsret_248 hl40 rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, rErr0]; exact hsimdE) (by rw [show rErr0.x27 = wSpe from rfl]; exact sepImp_mp_swap _ _)
          (Entails.trans (by sep_perm) (hwand paT saT chIdOwn chIdPeers chSess hpa_orig hsa_orig)))
    · exact False.elim (neg2_add2_ne_zero_iff hwSpe.1 (bne_eq_false_iff_eq.mp herr0))
  · exact False.elim (neg3_add3_ne_zero_iff hwSpe.2 (bne_eq_false_iff_eq.mp hpend0))

private theorem word64_cons_bit0 (b : BitVec 8) (rest : List (BitVec 8)) : (word64OfBytesLE (b :: rest) 0).getLsbD 0 = b.getLsbD 0 := by
  unfold Arm64.word64OfBytesLE Arm64.word32OfBytesLE; simp only [BitVec.getLsbD_append, show (0 : Nat) < 32 by decide, show (0 : Nat) < 8 by decide, ↓reduceIte]; rfl

set_option maxHeartbeats 400000 in
private theorem encrypt_trust_post_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre Frame Out : SepProp}
    {rb0 rb : MachineRegs} {rem paT saT paOrig saOrig : Nat} {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtrT wakerVt : BitVec 64} {dqR dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {rName tail39 : List (BitVec 8)} {rDev : BitVec 8} {chIdOwn chIdPeers chSess : DirChanges}
    {peerOpt : Option IdentityKey} {trusted : Bool} {sd : ProtoSessionData} {otr' : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey} {cm : CiphertextMessageVal}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hrem : 256 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrName_le : rName.length ≤ 8180)
    (hval_id : DirValidRead entries identitiesDirBytes chIdPeers rName) (hch_peers : chIdPeers.length ≤ 64)
    (hch_sess : chSess.length ≤ 64) (hser_bnd : sops.sessSerBounded [] (some (applyOtrProto otr' sd))) (heval : evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (hpaT : 4340000 + sops.sessPollPhys + sops.pollPhys ≤ paT) (hsaT : 256 + sops.sessPollSlots + sops.pollSlots ≤ saT) (hpa_orig : paOrig ≤ paT - (4340000 + sops.sessPollPhys + sops.pollPhys))
    (hsa_orig : saOrig ≤ saT - (256 + sops.sessPollSlots + sops.pollSlots)) (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx21 : rb.x21 = word64OfBytesLE ((if trusted then (1#8 : BitVec 8) else 0#8) :: tail39) 0) (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64)
    (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx27 : rb.x27 = 0xfffffffffffffffe#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimdB : SimdCsEq rb0 rb)
    (hwand : TrustFinishPost m paOrig saOrig sretPtr remotePtr sessPtr idPtr dqR dqFs entries rName rDev Frame Out
      (if !trusted then .err else match sops.sessEnc [] (some (applyOtrProto otr' sd)) with
        | none => .err | some serBs => .ok (cm, chIdOwn, dirUpsert chIdPeers rName remoteIk.publicKey.serialize, dirUpsert chSess (addressTextBytes rName rDev) serBs))) :
    Reaches onExit (pl.atomAddr encryptAtom.id + 0xbe0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 3040#64) rem ∗
        EncryptFinishCore m rb0 sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtrT (pl.atomAddr isTrustedIdentityFutVtAtom.id) wakerVt (pops.otrSessionAfter sd) otr' remoteIk cm ∗
        CliAddressRef m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap paT saT ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hpcN := mallocPhysCost_le_linear rName.length; have hscN := mallocSlotsCost_le_const rName.length; have _ := hcode
  dsimp only [EncryptFinishCore, EncryptExitPost, TrustFinishPost] at hwand ⊢
  cases trusted
  · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte] at hx21 hwand
    have hr : rb = ({ rb with sp := rb0.sp - 3040#64, x19 := sretPtr, x20 := (rb0.sp - 3040#64) + 0x58#64, x21 := word64OfBytesLE (0#8 :: tail39) 0, x25 := (rb0.sp - 3040#64) + 0x580#64, x26 := (rb0.sp - 3040#64) + 0x9d0#64, x27 := 0xfffffffffffffffe#64, x28 := (rb0.sp - 3040#64) + 0x4a0#64 }) := by
      cases rb; dsimp only at hsp hx19 hx20 hx21 hx25 hx26 hx27 hx28 ⊢; rw [hsp, hx19, hx20, hx21, hx25, hx26, hx27, hx28]
    rw [hr]; sym_steps to 0xbec; sym_branch htbz
    · refine reaches_forget_u64 ((rb0.sp - 3040#64) + 0x38#64) _ (by sep_frame; exact Entails.rfl) (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x40#64) _ (by sep_frame; exact Entails.rfl) (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x48#64) _ (by sep_frame; exact Entails.rfl) ?_))
      refine reaches_merge_uninit (rb0.sp - 3040#64) 0x38 8 (by decide) (by sep_frame; exact Entails.rfl) (reaches_merge_uninit (rb0.sp - 3040#64) 0x40 8 (by decide) (by sep_frame; exact Entails.rfl) (reaches_merge_uninit (rb0.sp - 3040#64) 0x48 8 (by decide) (by sep_frame; exact Entails.rfl) ?_))
      sym_bind_regs rC94; simp only [Nat.reduceAdd]
      exact Reaches.mono_pre (by dsimp only [EncryptLocals, EncryptPollSlots, ptsToU64, ptsToU32, ptsToU8]; sep_cancel)
        (encrypt_untrusted_from_c94 (m := m) (rb := rC94) (pa1 := paT) (sa1 := saT) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr)
          (sessPtr := sessPtr) (idPtr := idPtr) (futPtr0 := futPtrT) (futVt0 := pl.atomAddr isTrustedIdentityFutVtAtom.id) (wakerVt := wakerVt)
          (sdCur := pops.otrSessionAfter sd) (otr' := otr') (remoteIk := remoteIk) (cm := cm)
          (Frame := DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗ DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ Frame)
          hpl hctx hm hproto hs hsp0 hf_le (by omega) hsret_al hsret_248 hrem_ne hrem_al hrName_le (by omega) (by omega) rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, rC94]; exact hsimdB)
          fun pa' sa' hpa' hsa' => Entails.trans (by sep_perm) (hwand pa' sa' chIdOwn chIdPeers chSess (by omega) (by omega)))
    · exfalso; rw [word64_cons_bit0] at htbz; simp at htbz
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hx21 hwand
    have hr : rb = ({ rb with sp := rb0.sp - 3040#64, x19 := sretPtr, x20 := (rb0.sp - 3040#64) + 0x58#64, x21 := word64OfBytesLE (1#8 :: tail39) 0, x25 := (rb0.sp - 3040#64) + 0x580#64, x26 := (rb0.sp - 3040#64) + 0x9d0#64, x27 := 0xfffffffffffffffe#64, x28 := (rb0.sp - 3040#64) + 0x4a0#64 }) := by
      cases rb; dsimp only at hsp hx19 hx20 hx21 hx25 hx26 hx27 hx28 ⊢; rw [hsp, hx19, hx20, hx21, hx25, hx26, hx27, hx28]
    rw [hr]; sym_steps to 0xbec; sym_branch htbz
    · exfalso; rw [word64_cons_bit0] at htbz; simp at htbz
    · sym_bind_regs rBf0; exact Reaches.mono_pre (by dsimp only [EncryptFinishCore, EncryptLocals, EncryptPollSlots, ptsToU64, ptsToU32, ptsToU8]; sep_cancel)
        (encrypt_save_and_store_tail (m := m) (rb := rBf0) (pa0 := paT) (sa0 := saT) (paOrig := paOrig) (saOrig := saOrig) (ptPtr := ptPtr) (ptLen := ptLen)
          (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (futPtr0 := futPtrT) (futVt0 := pl.atomAddr isTrustedIdentityFutVtAtom.id)
          (wakerVt := wakerVt) (peerOpt := peerOpt) (sd := sd) (otr' := otr') (remoteIk := remoteIk) (cm := cm) (Frame := Frame)
          hpl hctx hm hproto hs hsp0 hf_le hrem hsret_al hsret_248 hid_80 hrName_le hval_id hch_peers hch_sess hser_bnd heval hpaT hsaT hpa_orig hsa_orig
          rfl rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, rBf0]; exact hsimdB)
          (fun pa' sa' serBs hsess hpa' hsa' => by rw [hsess] at hwand; exact hwand pa' sa' hpa' hsa')
          (fun pa' sa' c3 hsess hpa' hsa' => by rw [hsess] at hwand; exact hwand pa' sa' chIdOwn (dirUpsert chIdPeers rName remoteIk.publicKey.serialize) c3 hpa' hsa'))
set_option maxHeartbeats 400000 in
private theorem encrypt_trust_some_branch {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre Frame Out : SepProp}
    {rb0 rb : MachineRegs} {rem paT saT paOrig saOrig : Nat} {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtrT wakerVt : BitVec 64} {dqR dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {rName : List (BitVec 8)} {rDev : BitVec 8} {chIdOwn chIdPeers chSess : DirChanges}
    {peerOpt : Option IdentityKey} {trusted : Bool} {sd : ProtoSessionData} {otr' : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey} {cm : CiphertextMessageVal}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hrem : 256 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrName_le : rName.length ≤ 8180)
    (hval_id : DirValidRead entries identitiesDirBytes chIdPeers rName) (hch_peers : chIdPeers.length ≤ 64)
    (hch_sess : chSess.length ≤ 64) (hser_bnd : sops.sessSerBounded [] (some (applyOtrProto otr' sd))) (heval : evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (hpaT : 4340000 + sops.sessPollPhys + sops.pollPhys ≤ paT) (hsaT : 256 + sops.sessPollSlots + sops.pollSlots ≤ saT) (hpa_orig : paOrig ≤ paT - (4340000 + sops.sessPollPhys + sops.pollPhys))
    (hsa_orig : saOrig ≤ saT - (256 + sops.sessPollSlots + sops.pollSlots)) (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimdT0 : SimdCsEq rb0 rb)
    (hwand : TrustFinishPost m paOrig saOrig sretPtr remotePtr sessPtr idPtr dqR dqFs entries rName rDev Frame Out
      (if !trusted then .err else match sops.sessEnc [] (some (applyOtrProto otr' sd)) with
        | none => .err | some serBs => .ok (cm, chIdOwn, dirUpsert chIdPeers rName remoteIk.publicKey.serialize, dirUpsert chSess (addressTextBytes rName rDev) serBs))) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0xabc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x38 ∗ ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗
        ptsToU64 (spF + 0x40#64) .full (spF + 0x350#64) ∗ ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗ ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd) ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗
        OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr' ∗ IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗
        CiphertextMessageOwn m.Block (spF + 0x370#64) .full cm ∗ EncryptPollSlots spF 1#8 futPtrT (pl.atomAddr isTrustedIdentityFutVtAtom.id) wakerVt ∗
        ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗ ExtDepsStoresLayout.PollReadyBoolResultOwn m.Block (spF + 0x580#64) (some trusted) ∗
        ptsToUninit (spF + 0x5b0#64) 0x3c0 ∗ ptsToUninit (spF + 0x970#64) 24 ∗ ptsToUninit (spF + 0x988#64) 0x1f8 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗
        ExtDepsStoresLayout.BoxedFuture32TrustOwn m.Block futPtrT idPtr remotePtr (spF + 0x350#64) 0#8 1#8 ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap paT saT ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hven_d0 := hpl.no_veneers encryptAtom.id 0xbdc; have _ := hcode; have _ := hven_d0
  intro spF; unfold EncryptExitPost; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  refine reaches_pers_extract hs.vt_is_trusted_id ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  rw [pollReadyBool_some]; sym_open_inv as ⟨tail39, _, hl39⟩
  have hl40 : ((if trusted then (1#8 : BitVec 8) else 0#8) :: tail39).length = 40 := by simp [hl39]
  refine reaches_apply_sub (split_ptsTo_bool_off8 (spF + 0x580#64) _ hl39) (by sep_frame; exact Entails.rfl) ?_
  have hr : rb = ({ rb with sp := spF, x19 := sretPtr, x20 := spF + 0x58#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64 }) := by
    cases rb; dsimp only at hsp hx19 hx20 hx25 hx26 hx28 ⊢; rw [hsp, hx19, hx20, hx25, hx26, hx28]
  rw [hr]; dsimp only [EncryptLocals, EncryptPollSlots, spF]; sym_steps to 0xbc0; sym_bind_regs rPreD0
  refine reaches_opt_drop_bc0 (rb := rPreD0) (rem := rem) hctx hs.fut_drop_noop_ok (by dsimp only [rPreD0]; exact hspF_al) rfl
    (by rw [show rPreD0.sp = rb0.sp - 3040#64 from rfl]; sep_frame; exact Entails.rfl) fun rAfterD0 hcsD0 => ?_
  rw [show rPreD0.sp = rb0.sp - 3040#64 from rfl]
  refine reaches_forget_boxed32Trust futPtrT idPtr remotePtr ((rb0.sp - 3040#64) + 0x350#64) 0#8 1#8 (by sep_frame; exact Entails.rfl) fun _ => ?_
  have hd0_sp := hcsD0.sp_eq; have hd0_19 := hcsD0.x19_eq; have hd0_20 := hcsD0.x20_eq; have hd0_21 := hcsD0.x21_eq; have hd0_22 := hcsD0.x22_eq
  have hd0_24 := hcsD0.x24_eq; have hd0_25 := hcsD0.x25_eq; have hd0_26 := hcsD0.x26_eq; have hd0_27 := hcsD0.x27_eq; have hd0_28 := hcsD0.x28_eq
  have hrD0 : rAfterD0 = ({ rAfterD0 with sp := rb0.sp - 3040#64, x19 := sretPtr, x20 := (rb0.sp - 3040#64) + 0x58#64, x21 := word64OfBytesLE ((if trusted then (1#8 : BitVec 8) else 0#8) :: tail39) 0, x22 := pl.atomAddr isTrustedIdentityFutVtAtom.id, x24 := futPtrT, x25 := (rb0.sp - 3040#64) + 0x580#64, x26 := (rb0.sp - 3040#64) + 0x9d0#64, x27 := 0xfffffffffffffffe#64, x28 := (rb0.sp - 3040#64) + 0x4a0#64 }) := by
    cases rAfterD0; dsimp only [rPreD0, resultOkNeg2Word] at hd0_sp hd0_19 hd0_20 hd0_21 hd0_22 hd0_24 hd0_25 hd0_26 hd0_27 hd0_28 ⊢; rw [hd0_sp, hd0_19, hd0_20, hd0_21, hd0_22, hd0_24, hd0_25, hd0_26, hd0_27, hd0_28]
  rw [hrD0]; sym_steps to 0xbdc; (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  sym_call (dealloc_no_refund_in_hrm_ctx m futPtrT 32 paT saT hpl hs.runtimeCtx hm); have hcsF0 := ‹CalleeSavedPreserved _ _›
  refine reaches_forget_poll48 ((rb0.sp - 3040#64) + 0x580#64) hl40 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) (reaches_forget_pair24 ((rb0.sp - 3040#64) + 0x970#64) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)
  refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 48 0x3c0 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x580#64) + 48#64 = (rb0.sp - 3040#64) + 0x5b0#64 by bv_omega]; sep_frame; exact Entails.rfl)
    (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 0x3f0 24 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x580#64) + 0x3f0#64 = (rb0.sp - 3040#64) + 0x970#64 by bv_omega]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 0x408 0x1f8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x580#64) + 0x408#64 = (rb0.sp - 3040#64) + 0x988#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_))
  sym_bind_regs rBe0; simp only [Nat.reduceAdd]
  have hsimdB := simdCsEq_trans_cs (simdCsEq_trans_cs hsimdT0 hcsD0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hcsF0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact Reaches.mono_pre (by dsimp only [EncryptFinishCore, EncryptLocals, EncryptPollSlots, ptsToU64, ptsToU32, ptsToU8]; sep_cancel)
    (encrypt_trust_post_dealloc (m := m) (rb := rBe0) (paT := paT) (saT := saT) (paOrig := paOrig) (saOrig := saOrig) (ptPtr := ptPtr) (ptLen := ptLen)
      (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (futPtrT := futPtrT) (wakerVt := wakerVt) (tail39 := tail39)
      (peerOpt := peerOpt) (trusted := trusted) (sd := sd) (otr' := otr') (remoteIk := remoteIk) (cm := cm) (Frame := Frame)
      hpl hctx hm hproto hs hsp0 hf_le hrem hsret_al hsret_248 hrem_ne hrem_al hid_80 hrName_le hval_id hch_peers hch_sess hser_bnd heval
      hpaT hsaT hpa_orig hsa_orig rfl rfl rfl rfl rfl rfl rfl rfl hsimdB hwand)

set_option maxHeartbeats 400000 in
theorem encrypt_trust_and_finish {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre Frame Out : SepProp}
    {rb0 rb : MachineRegs} {rem pa0 sa0 paOrig saOrig : Nat} {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr0 futVt0 wakerVt : BitVec 64} {dqR dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {rName : List (BitVec 8)} {rDev : BitVec 8} {chIdOwn chIdPeers chSess : DirChanges}
    {sd : ProtoSessionData} {otr' : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey} {cm : CiphertextMessageVal}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hrem : 256 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrName_le : rName.length ≤ 8180)
    (hval_id : DirValidRead entries identitiesDirBytes chIdPeers rName) (hch_peers : chIdPeers.length ≤ 64)
    (hch_sess : chSess.length ≤ 64) (hser_bnd : sops.sessSerBounded [] (some (applyOtrProto otr' sd))) (hpa0 : 5430000 + sops.sessPollPhys + 2 * sops.pollPhys ≤ pa0) (hsa0 : 320 + sops.sessPollSlots + 2 * sops.pollSlots ≤ sa0)
    (hpa_orig : paOrig ≤ pa0 - (5430000 + sops.sessPollPhys + 2 * sops.pollPhys)) (hsa_orig : saOrig ≤ sa0 - (320 + sops.sessPollSlots + 2 * sops.pollSlots))
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : match ratchetEncFinish sops entries rName rDev chIdOwn chIdPeers chSess [] sd cm remoteIk otr' with
      | .panic => False
      | .err => ∀ (pa' sa' : Nat) (c1 c2 c3 : DirChanges), paOrig ≤ pa' → saOrig ≤ sa' →
          PollReadyCiphertextResultOwn m.Block sretPtr none ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block idPtr 1#64 0 .full c1 ∗
          DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out
      | .ok (cmOut, c1, c2, c3) => ∀ pa' sa' : Nat, paOrig ≤ pa' → saOrig ≤ sa' →
          PollReadyCiphertextResultOwn m.Block sretPtr (some cmOut) ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block idPtr 1#64 0 .full c1 ∗
          DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    Reaches onExit (pl.atomAddr encryptAtom.id + 0xa8c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 3040#64) rem ∗
        EncryptFinishCore m rb0 sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr0 futVt0 wakerVt (pops.otrSessionAfter sd) otr' remoteIk cm ∗
        CliAddressRef m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa0 sa0 ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hpc32 := mallocPhysCost_le_linear 32; have hsc32 := mallocSlotsCost_le_const 32
  have _ := hcode; let spF := rb0.sp - 3040#64; dsimp only [EncryptFinishCore, EncryptExitPost]
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hs580_al : ((rb0.sp - 3040#64) + 0x580#64).toNat % 8 = 0 := by bv_omega
  have hs580_48 : ((rb0.sp - 3040#64) + 0x580#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  refine reaches_pers_extract (vt_slot_is_trusted_id hctx) ?_; sym_open_inv
  have h580_sp : ptsToUninit (spF + 0x580#64) 0x600 = (ptsToUninit (spF + 0x580#64) 48 ∗ ptsToUninit (spF + 0x5b0#64) 0x3c0 ∗ ptsToUninit (spF + 0x970#64) 24 ∗ ptsToUninit (spF + 0x988#64) 0x1f8) := by
    rw [ptsToUninit_add (m := 48) (n := 0x5d0) (by decide), show (spF + 0x580#64) + 48#64 = spF + 0x5b0#64 by bv_omega, ptsToUninit_add (addr := spF + 0x5b0#64) (m := 0x3c0) (n := 0x210) (by decide), show (spF + 0x5b0#64) + 0x3c0#64 = spF + 0x970#64 by bv_omega, ptsToUninit_add (addr := spF + 0x970#64) (m := 24) (n := 0x1f8) (by decide), show (spF + 0x970#64) + 24#64 = spF + 0x988#64 by bv_omega]
  refine reaches_apply_sub (Entails.of_eq h580_sp) (by sep_frame; exact Entails.rfl) ?_
  have hr : rb = ({ rb with sp := spF, x19 := sretPtr, x20 := spF + 0x58#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64 }) := by
    cases rb; dsimp only at hsp hx19 hx20 hx25 hx26 hx28 ⊢; rw [hsp, hx19, hx20, hx25, hx26, hx28]
  rw [hr]; dsimp only [EncryptLocals, EncryptPollSlots, spF]; sym_steps; sym_step; sym_bind_regs rCall0
  refine reaches_blr_call (rb := rCall0) (cap := rem) (nextPc := pl.atomAddr encryptAtom.id + 0xaa4#64) (hs.is_trusted_id_ok idPtr remotePtr ((rb0.sp - 3040#64) + 0x350#64) 0#8 pa0 sa0)
    hspF_al rfl (by dsimp only [ExtDepsStoresSpecs.isTrustedIdentitySpec]; omega)
    (by dsimp only [ExtDepsStoresSpecs.isTrustedIdentitySpec]; rw [show rCall0.sp = rb0.sp - 3040#64 from rfl, pure_eq_emp ⟨rfl, rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl) fun rRet0 hcs0 => ?_
  rw [show rCall0.sp = rb0.sp - 3040#64 from rfl]; dsimp only [ExtDepsStoresSpecs.isTrustedIdentitySpec]; sym_open_inv as ⟨hvt0⟩
  refine reaches_pers_extract hs.vt_is_trusted_id ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  have h0_sp := hcs0.sp_eq; have h0_19 := hcs0.x19_eq; have h0_20 := hcs0.x20_eq; have h0_25 := hcs0.x25_eq; have h0_26 := hcs0.x26_eq; have h0_28 := hcs0.x28_eq
  have hx1_0 : rRet0 = ({ rRet0 with sp := rb0.sp - 3040#64, x1 := pl.atomAddr isTrustedIdentityFutVtAtom.id }) := by
    cases rRet0; dsimp only [rCall0] at h0_sp hvt0 ⊢; rw [h0_sp, hvt0]
  rw [hx1_0]; sym_steps; sym_step; sym_bind_regs rPoll0
  refine reaches_blr_call (rb := rPoll0) (cap := rem) (nextPc := pl.atomAddr encryptAtom.id + 0xabc#64)
    (hs.poll_is_trusted_id_ok ((rb0.sp - 3040#64) + 0x580#64) rRet0.x0 idPtr remotePtr ((rb0.sp - 3040#64) + 0x350#64) 0#8 .full dqR .full dqFs entries chIdPeers rName rDev remoteIk (pa0 - mallocPhysCost 32) (sa0 - mallocSlotsCost 32))
    hspF_al rfl (by dsimp only [ExtDepsStoresSpecs.isTrustedIdentityPollSpec]; omega)
    (by dsimp only [ExtDepsStoresSpecs.isTrustedIdentityPollSpec]; rw [show rPoll0.sp = rb0.sp - 3040#64 from rfl, pure_eq_emp ⟨rfl, rfl, hs580_al, hs580_48, hid_80, hrName_le, hval_id, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl) fun rRetT hcsT => ?_
  rw [show rPoll0.sp = rb0.sp - 3040#64 from rfl]; dsimp only [ExtDepsStoresSpecs.isTrustedIdentityPollSpec]; sym_open_inv as ⟨paT, saT, hpaT, hsaT⟩
  have ht_sp := hcsT.sp_eq; have ht_19 := hcsT.x19_eq; have ht_20 := hcsT.x20_eq; have ht_25 := hcsT.x25_eq; have ht_26 := hcsT.x26_eq; have ht_28 := hcsT.x28_eq
  dsimp only [rPoll0, rCall0] at h0_19 h0_20 h0_25 h0_26 h0_28 ht_sp ht_19 ht_20 ht_25 ht_26 ht_28
  have hrT : rRetT = ({ rRetT with sp := rb0.sp - 3040#64, x19 := sretPtr, x20 := (rb0.sp - 3040#64) + 0x58#64, x25 := (rb0.sp - 3040#64) + 0x580#64, x26 := (rb0.sp - 3040#64) + 0x9d0#64, x28 := (rb0.sp - 3040#64) + 0x4a0#64 }) := by
    cases rRetT; dsimp only at ht_sp ht_19 ht_20 ht_25 ht_26 ht_28 ⊢; rw [ht_sp, ht_19, h0_19, ht_20, h0_20, ht_25, h0_25, ht_26, h0_26, ht_28, h0_28]
  rw [hrT]; have hsimdT0 := simdCsEq_trans_cs (simdCsEq_trans_cs hsimd hcs0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hcsT ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [ratchetEncFinish] at hwand; cases heval : evalPeerIdentity entries chIdPeers rName with
  | none =>
    rw [heval] at hwand; dsimp only [Option.map, ExtDepsStoresLayout.PollReadyBoolResultOwn] at hwand ⊢
    (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
    exact Reaches.mono_pre (by dsimp only [EncryptLocals, EncryptPollSlots, ptsToU64, ptsToU32, ptsToU8]; sep_cancel)
      (encrypt_trust_err_branch (m := m) (rb := { rRetT with sp := rb0.sp - 3040#64, x19 := sretPtr, x20 := (rb0.sp - 3040#64) + 0x58#64, x25 := (rb0.sp - 3040#64) + 0x580#64, x26 := (rb0.sp - 3040#64) + 0x9d0#64, x28 := (rb0.sp - 3040#64) + 0x4a0#64 })
        (paT := paT) (saT := saT) (paOrig := paOrig) (saOrig := saOrig) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr)
        (sessPtr := sessPtr) (idPtr := idPtr) (futPtrT := rRet0.x0) (wakerVt := wakerVt) (sd := sd) (otr' := otr') (remoteIk := remoteIk) (cm := cm) (Frame := Frame)
        hpl hctx hm hs hsp0 hf_le (by omega) hsret_al hsret_248 (by omega) (by omega) rfl rfl rfl rfl rfl hsimdT0 hwand)
  | some peerOpt =>
    rw [heval] at hwand; dsimp only [Option.map] at hwand ⊢
    (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
    have hnext := encrypt_trust_some_branch (m := m) (rb := { rRetT with sp := rb0.sp - 3040#64, x19 := sretPtr, x20 := (rb0.sp - 3040#64) + 0x58#64, x25 := (rb0.sp - 3040#64) + 0x580#64, x26 := (rb0.sp - 3040#64) + 0x9d0#64, x28 := (rb0.sp - 3040#64) + 0x4a0#64 })
      (paT := paT) (saT := saT) (paOrig := paOrig) (saOrig := saOrig) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr)
      (sessPtr := sessPtr) (idPtr := idPtr) (futPtrT := rRet0.x0) (wakerVt := wakerVt) (peerOpt := peerOpt) (trusted := peerOpt.elim true (· == remoteIk))
      (sd := sd) (otr' := otr') (remoteIk := remoteIk) (cm := cm) (Frame := Frame)
      hpl hctx hm hproto hs hsp0 hf_le hrem hsret_al hsret_248 hrem_ne hrem_al hid_80 hrName_le hval_id hch_peers hch_sess hser_bnd heval
      (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl rfl hsimdT0 (by cases peerOpt <;> exact hwand)
    exact Reaches.mono_pre (by cases peerOpt <;> (dsimp only [Option.elim, EncryptLocals, EncryptPollSlots, ptsToU64, ptsToU32, ptsToU8]; sep_cancel)) hnext

end LibsignalBinary.Proofs.Cli.RatchetEncrypt5
