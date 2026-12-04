/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4b -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `libsignal_cli_handshake::initiate` Sub-Step 4c (`+0x14ac..+0x1630`) (`Cli.HandshakeInitiate2b4c`)

Proves shared poll-cleanup helpers and the `get_local_registration_id` poll sub-step
(`+0x14ac..+0x1630`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4c

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk
  StackBelow Reaches regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit fdCredit fsEntries
  emp_sepConj sepConj_mono_left ptsTo_append ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress PrivateKey KeyPair IdentityKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word ProtoSessionData
  SessionStructureOwn SessionRecordRawOwn SignalProtocolErrorAnyOwn)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PreKeyBundleData PollReadyUnitResultOwn DirOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (BoxedFuture16SelfOwn
  getLocalRegistrationIdFutVtAtom DynFutureVtableLoaded noopRetSpec DirValidRead regIdFileBytes
  evalGetLocalRegId PollReadyU32ResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (boxed16SelfTraitSpec
  getLocalRegistrationIdSpec getLocalRegistrationIdPollSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeInitiateAtom hrm_ctx_initiate)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_hrm_ctx reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (SavedRegs96 reaches_blr_call relocHead_speAny)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_u64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (reaches_forget_boxed16Self InitiateLocals
  InitiateWakerSlots)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (regs_eq_of_fields simdCsEq_of_cs
  reaches_pers_extract reaches_clean_ctx neg2_add2_ne_zero_iff neg3_add3_ne_zero_iff
  sepImp_mp_swap split_ptsTo_40_5x64 pack_leBytes64_5 reaches_forget_poll48_5x64)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2a (vt_slot_get_local_reg)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4a (InitiateParams45a)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4b (initiate_err_184c_live)

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

/-! ## 1. Arithmetic & Shared Poll-Cleanup Helpers -/

@[local simp] private theorem readSlice_zero_leBytes64_pair (a b : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl
@[local simp] private theorem word64OfBytesLE_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp
@[local simp] private theorem word64OfBytesLE_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp

private theorem leBytes64_take4_eq_leBytes32 (w : BitVec 64) :
    (leBytes64 w).take 4 = leBytes32 (w.truncate 32) := by
  unfold leBytes64 leBytes32
  simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i hi; simp [BitVec.truncate_eq_setWidth]; omega)

private theorem word64_truncate32_leBytes32_append (id : BitVec 32) {rest : List (BitVec 8)}
    (hr : 4 ≤ rest.length) :
    (word64OfBytesLE (leBytes32 id ++ rest) 0).truncate 32 = id := by
  have hle := Carbon.Pure.leBytes64_word64OfBytesLE (xs := leBytes32 id ++ rest) (off := 0)
    (by simp [show (leBytes32 id).length = 4 from rfl]; omega)
  rw [List.drop_zero] at hle
  have ht4 : (leBytes64 (word64OfBytesLE (leBytes32 id ++ rest) 0)).take 4 =
      ((leBytes32 id ++ rest).take 8).take 4 := congrArg (List.take 4) hle
  have hrhs : ((leBytes32 id ++ rest).take 8).take 4 = leBytes32 id := by
    have h4 : (leBytes32 id).length = 4 := rfl
    rw [List.take_take, show min 4 8 = 4 from rfl,
      List.take_append_of_le_length (Nat.le_of_eq h4.symm),
      List.take_of_length_le (Nat.le_of_eq h4)]
  rw [leBytes64_take4_eq_leBytes32, hrhs] at ht4
  have hw := congrArg (fun xs => word32OfBytesLE xs 0) ht4
  simpa using hw

private theorem reaches_opt_drop_1608 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P Frame : SepProp} [SepPersistent ctx] {rb : MachineRegs} {dropFn : BitVec 64}
    {rem : Nat} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1614#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1608#64) P post := by
  have hcode := hrm_ctx_initiate hctx; have _ := hcode; refine Reaches.mono_pre hpre ?_
  rw [regs_eq_of_fields rb { rb with x8 := dropFn } (h8 := hx8)]; sym_branch hdz
  · sym_bind_regs r0
    exact hcont r0 { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl, d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl, d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }
  · sym_steps; sym_step; sym_bind_regs rC
    have hcs0 : CalleeSavedPreserved rb rC := { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl, d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl, d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }
    exact reaches_blr_call (Frame := Frame) (rb := rC) (cap := rem)
      (nextPc := pl.atomAddr handshakeInitiateAtom.id + 0x1614#64) hdrop hsp rfl (Nat.zero_le rem)
      (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm)
      fun rb' hcs => Reaches.mono_pre (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm)
        (hcont rb' (CalleeSavedPreserved.trans hcs0 hcs))

theorem reaches_opt_drop_1708 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P Frame : SepProp} [SepPersistent ctx] {rb : MachineRegs} {dropFn : BitVec 64}
    {rem : Nat} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1714#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1708#64) P post := by
  have hcode := hrm_ctx_initiate hctx; have _ := hcode; refine Reaches.mono_pre hpre ?_
  rw [regs_eq_of_fields rb { rb with x8 := dropFn } (h8 := hx8)]; sym_branch hdz
  · sym_bind_regs r0
    exact hcont r0 { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl, d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl, d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }
  · sym_steps; sym_step; sym_bind_regs rC
    have hcs0 : CalleeSavedPreserved rb rC := { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl, d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl, d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }
    exact reaches_blr_call (Frame := Frame) (rb := rC) (cap := rem)
      (nextPc := pl.atomAddr handshakeInitiateAtom.id + 0x1714#64) hdrop hsp rfl (Nat.zero_le rem)
      (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm)
      fun rb' hcs => Reaches.mono_pre (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm)
        (hcont rb' (CalleeSavedPreserved.trans hcs0 hcs))

theorem reaches_opt_drop_17e4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P Frame : SepProp} [SepPersistent ctx] {rb : MachineRegs} {dropFn : BitVec 64}
    {rem : Nat} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x17f0#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x17e4#64) P post := by
  have hcode := hrm_ctx_initiate hctx; have _ := hcode; refine Reaches.mono_pre hpre ?_
  rw [regs_eq_of_fields rb { rb with x8 := dropFn } (h8 := hx8)]; sym_branch hdz
  · sym_bind_regs r0
    exact hcont r0 { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl, d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl, d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }
  · sym_steps; sym_step; sym_bind_regs rC
    have hcs0 : CalleeSavedPreserved rb rC := { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl, d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl, d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }
    exact reaches_blr_call (Frame := Frame) (rb := rC) (cap := rem)
      (nextPc := pl.atomAddr handshakeInitiateAtom.id + 0x17f0#64) hdrop hsp rfl (Nat.zero_le rem)
      (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm)
      fun rb' hcs => Reaches.mono_pre (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm)
        (hcont rb' (CalleeSavedPreserved.trans hcs0 hcs))

private theorem reaches_reset_5c0_3x8 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (spF : BitVec 64) {v0 v1 v2 : BitVec 64} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToU64 (spF + 0x5c0#64) .full v0 ∗ ptsToU64 (spF + 0x5c8#64) .full v1 ∗
      ptsToU64 (spF + 0x5d0#64) .full v2) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x5c0#64) 24 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  refine reaches_forget_u64 (spF + 0x5c0#64) v0 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x5c8#64) v1 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x5d0#64) v2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x5c0#64) 8 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  exact reaches_merge_uninit (spF + 0x5c0#64) 16 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame) hk

theorem reaches_reset_5c0_2x8 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (spF : BitVec 64) {v0 v1 : BitVec 64} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToU64 (spF + 0x5c0#64) .full v0 ∗ ptsToU64 (spF + 0x5c8#64) .full v1 ∗
      ptsToUninit (spF + 0x5d0#64) 8) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x5c0#64) 24 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  refine reaches_forget_u64 (spF + 0x5c0#64) v0 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x5c8#64) v1 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x5c0#64) 8 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  exact reaches_merge_uninit (spF + 0x5c0#64) 16 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame) hk

theorem reaches_reset_5f0_poll48 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (spF : BitVec 64) {w0 : BitVec 64} {bs : List (BitVec 8)} (hl40 : bs.length = 40)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToUninit (spF + 0x5f0#64) 0x1010 ∗
      (ptsToU64 (spF + 0x1600#64) .full w0 ∗
        ptsToU64 (spF + 0x1608#64) .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (spF + 0x1610#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
        ptsToU64 (spF + 0x1618#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
        ptsToU64 (spF + 0x1620#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗
        ptsToU64 (spF + 0x1628#64) .full (word64OfBytesLE (bs.drop 32) 0)) ∗
      ptsToUninit (spF + 0x1630#64) 0x660) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  refine reaches_forget_poll48_5x64 (spF + 0x1600#64) hl40
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x5f0#64) 0x1010 48 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  exact reaches_merge_uninit (spF + 0x5f0#64) 0x1040 0x660 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame) hk

theorem poll_uninit_splits (spF : BitVec 64) :
    ptsToUninit (spF + 0x5c0#64) 24 =
      (ptsToUninit (spF + 0x5c0#64) 8 ∗ ptsToUninit (spF + 0x5c8#64) 8 ∗ ptsToUninit (spF + 0x5d0#64) 8) ∧
    ptsToUninit (spF + 0x5c8#64) 16 =
      (ptsToUninit (spF + 0x5c8#64) 8 ∗ ptsToUninit (spF + 0x5d0#64) 8) ∧
    ptsToUninit (spF + 0x5f0#64) 0x16a0 =
      (ptsToUninit (spF + 0x5f0#64) 0x1010 ∗ ptsToUninit (spF + 0x1600#64) 48 ∗ ptsToUninit (spF + 0x1630#64) 0x660) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ptsToUninit_add (m := 8) (n := 16) (by decide), ptsToUninit_add (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  · rw [ptsToUninit_add (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  · rw [ptsToUninit_add (m := 0x1010) (n := 0x690) (by decide), ptsToUninit_add (m := 48) (n := 0x660) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem poll_frame_bounds {sp0 : BitVec 64} (hsp0 : sp0.toNat % 16 = 0) (hf_le : 7408 ≤ sp0.toNat) :
    let spF := sp0 - 7408#64
    spF.toNat % 16 = 0 ∧ (spF + 0x1600#64).toNat % 8 = 0 ∧ (spF + 0x1600#64).toNat + 48 ≤ 2 ^ 64 := by
  dsimp only; exact ⟨by bv_omega, by bv_omega, by bv_omega⟩

theorem split_ptsTo_1608 (spF : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 40) :
    ptsTo (spF + 0x1608#64) .full bs =
      (ptsToU64 (spF + 0x1608#64) .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (spF + 0x1610#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
        ptsToU64 (spF + 0x1618#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
        ptsToU64 (spF + 0x1620#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗
        ptsToU64 (spF + 0x1628#64) .full (word64OfBytesLE (bs.drop 32) 0)) := by
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split_ptsTo_40_5x64 (spF + 0x1608#64) hl

theorem split_ptsTo_1600_plus_8 (spF : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 40) :
    ptsTo ((spF + 0x1600#64) + 8#64) .full bs =
      (ptsToU64 (spF + 0x1608#64) .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (spF + 0x1610#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
        ptsToU64 (spF + 0x1618#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
        ptsToU64 (spF + 0x1620#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗
        ptsToU64 (spF + 0x1628#64) .full (word64OfBytesLE (bs.drop 32) 0)) := by
  rw [show (spF + 0x1600#64) + 8#64 = spF + 0x1608#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  exact split_ptsTo_1608 spF hl

/-! ## 2. Sub-Step 4-1 (`+0x14ac..+0x1630`): `get_local_registration_id` Poll -/

set_option maxHeartbeats 400000 in
private theorem initiate_get_local_reg_none_14d8 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre TailF Out : SepProp} {rb0 r2 : MachineRegs} {rem pa9 sa9 : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr futPtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) (sd : ProtoSessionData)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hsp : r2.sp = rb0.sp - 7408#64) (hx19 : r2.x19 = sretPtr)
    (hx20 : r2.x20 = (rb0.sp - 7408#64) + 0x460#64)
    (hx29 : r2.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd2 : SimdCsEq rb0 r2)
    (herr_out : PollReadyUnitResultOwn m.Block sretPtr false ∗ m.Heap pa9 sa9 ∗ TailF ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x14d8#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        SessionStructureOwn m.Block (spF + 0x460#64) .full sd ∗
        ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗
        ptsToUninit (spF + 0x5ba#64) 6 ∗
        ptsToU64 (spF + 0x5c0#64) .full (spF + 0x460#64) ∗
        ptsToU64 (spF + 0x5c8#64) .full futPtr ∗
        ptsToU64 (spF + 0x5d0#64) .full (pl.atomAddr getLocalRegistrationIdFutVtAtom.id) ∗
        InitiateWakerSlots pl spF ∗
        ptsToUninit (spF + 0x5f0#64) 0x1010 ∗
        SignalProtocolErrorAnyOwn m.Block (spF + 0x1600#64) .full ∗
        ptsToUninit (spF + 0x1630#64) 0x660 ∗
        BoxedFuture16SelfOwn m.Block futPtr idPtr 1#8 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Heap pa9 sa9 ∗ TailF)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hrm_ctx_initiate hctx; have hv_d := hpl.no_veneers handshakeInitiateAtom.id 0x1624
  have ⟨hspF_al, _, _⟩ := poll_frame_bounds hsp0 hf_le
  have _ := hcode; have _ := hv_d; dsimp only
  refine reaches_pers_extract hs.vt_get_local_reg ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  rw [regs_eq_of_fields r2
    { r2 with sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
              x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h19 := hx19) (h20 := hx20) (h29 := hx29) (hsp := hsp)]
  refine reaches_apply_sub (relocHead_speAny m.Block ((rb0.sp - 7408#64) + 0x1600#64) sretPtr hsret_48)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wSpe, bs40, hw_nr, hl40⟩; rcases hw_nr with ⟨hw_ne2, hw_ne3⟩
  sep_rw [Entails.of_eq (split_ptsTo_1600_plus_8 (rb0.sp - 7408#64) hl40)]
  dsimp only [ptsToU64]; sym_steps to 0x14e0; sym_branch hne3
  · sym_steps to 0x1608; sym_bind_regs rD0
    refine reaches_opt_drop_1608 (rb := rD0) (rem := rem) hctx hs.fut_drop_noop_ok hspF_al rfl
      (by rw [show rD0.sp = rb0.sp - 7408#64 from rfl]; sep_frame; exact Entails.rfl) fun rD1 hcsD1 => ?_
    rw [show rD0.sp = rb0.sp - 7408#64 from rfl]
    rw [regs_eq_of_fields rD1
      { rD1 with sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
                 x21 := word64OfBytesLE (bs40.drop 32) 0, x22 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id,
                 x23 := futPtr, x24 := word64OfBytesLE (bs40.drop 24) 0, x25 := word64OfBytesLE (bs40.drop 8) 0,
                 x26 := wSpe, x27 := word64OfBytesLE bs40 0, x28 := word64OfBytesLE (bs40.drop 16) 0,
                 x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
      (h19 := hcsD1.x19_eq) (h20 := hcsD1.x20_eq) (h21 := hcsD1.x21_eq) (h22 := hcsD1.x22_eq)
      (h23 := hcsD1.x23_eq) (h24 := hcsD1.x24_eq) (h25 := hcsD1.x25_eq) (h26 := hcsD1.x26_eq)
      (h27 := hcsD1.x27_eq) (h28 := hcsD1.x28_eq) (h29 := hcsD1.x29_eq) (hsp := hcsD1.sp_eq)]
    refine reaches_forget_boxed16Self futPtr idPtr 1#8 (by sep_frame; exact Entails.rfl) fun hne_fut => ?_
    have _ := hne_fut; sym_steps to 0x1624
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (dealloc_no_refund_in_hrm_ctx m futPtr 16 pa9 sa9 hpl hs.runtimeCtx hm)
    have hcsF := ‹CalleeSavedPreserved _ _›
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_steps to 0x162c; sym_branch hne2
    · sym_bind_regs rE
      refine reaches_reset_5c0_3x8 (rb0.sp - 7408#64)
        (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
      refine reaches_reset_5f0_poll48 (rb0.sp - 7408#64) hl40
        (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
      have _ := hrem
      refine Reaches.mono_pre ?_
        (initiate_err_184c_live (rb0 := rb0) (rb := rE) (rem := rem) (pa := pa9) (sa := sa9)
          (Frame := ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗
              SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗ TailF)
          sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr
          ourIk ourIdSk baseKp bundle selfS sd prev curr hpl hctx hm hs hsp0 hf_le (by omega)
          hsret_al hsret_48 hkpk_len rfl rfl rfl hw_ne3
          (simdCsEq_of_cs (simdCsEq_of_cs hsimd2 hcsD1) hcsF) ?_)
      · sep_perm
      · rw [show rE.x26 = wSpe from rfl, show leBytes64 rE.x27 ++ leBytes64 rE.x25 ++ leBytes64 rE.x28 ++
            leBytes64 rE.x24 ++ leBytes64 rE.x21 = bs40 from pack_leBytes64_5 hl40]
        have hmp := sepConj_mono_left (m.Heap pa9 sa9 ∗ TailF)
          (sepImp_mp_swap (ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40)
            (SignalProtocolErrorAnyOwn m.Block sretPtr .full))
        refine Entails.trans ?_ (Entails.trans hmp ?_)
        · sep_perm
        · refine Entails.trans ?_ herr_out
          dsimp only [PollReadyUnitResultOwn]; simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm
    · exact False.elim (neg2_add2_ne_zero_iff hw_ne2 (bne_eq_false_iff_eq.mp hne2))
  · exact False.elim (neg3_add3_ne_zero_iff hw_ne3 (bne_eq_false_iff_eq.mp hne3))

set_option maxHeartbeats 400000 in
private theorem initiate_get_local_reg_some_14d8 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre P Keep : SepProp} {rb0 r2 : MachineRegs} {rem pa9 sa9 : Nat}
    {post : BitVec 64 → SepProp}
    (sretPtr idPtr futPtr : BitVec 64) (localRegId : BitVec 32)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : m.freeStackNeed ≤ rem)
    (hsp : r2.sp = rb0.sp - 7408#64) (hx19 : r2.x19 = sretPtr)
    (hx20 : r2.x20 = (rb0.sp - 7408#64) + 0x460#64)
    (hx29 : r2.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd2 : SimdCsEq rb0 r2)
    (hpre : P ⊢
      let spF := rb0.sp - 7408#64
      ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗
        ptsToU64 (spF + 0x5c0#64) .full (spF + 0x460#64) ∗
        ptsToU64 (spF + 0x5c8#64) .full futPtr ∗
        ptsToU64 (spF + 0x5d0#64) .full (pl.atomAddr getLocalRegistrationIdFutVtAtom.id) ∗
        ptsToUninit (spF + 0x5f0#64) 0x1010 ∗
        PollReadyU32ResultOwn m.Block (spF + 0x1600#64) (some localRegId) ∗
        ptsToUninit (spF + 0x1630#64) 0x660 ∗
        BoxedFuture16SelfOwn m.Block futPtr idPtr 1#8 ∗
        m.Heap pa9 sa9 ∗ Keep)
    (hok : ∀ (r12 : MachineRegs),
      let spF := rb0.sp - 7408#64
      r12.sp = spF → r12.x19 = sretPtr → r12.x20 = spF + 0x460#64 →
      r12.x27.truncate 32 = localRegId → r12.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r12 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1630#64)
        (ctx ∗ regsOwn r12 ∗ StackBelow spF rem ∗
          ptsToU64 (spF + 0x5c0#64) .full (spF + 0x460#64) ∗
          ptsToUninit (spF + 0x5c8#64) 16 ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
          m.Heap pa9 sa9 ∗ Keep) post) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x14d8#64) P post := by
  have hcode := hrm_ctx_initiate hctx; have hv_d := hpl.no_veneers handshakeInitiateAtom.id 0x1624
  have ⟨hspF_al, _, _⟩ := poll_frame_bounds hsp0 hf_le
  have _ := hcode; have _ := hv_d; have _ := hrem
  dsimp only at hpre; refine Reaches.mono_pre hpre ?_
  refine reaches_pers_extract hs.vt_get_local_reg ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  dsimp only [PollReadyU32ResultOwn]; sym_open_inv as ⟨tail36, _, hl36⟩
  let bs40 := leBytes32 localRegId ++ tail36
  have hl40 : bs40.length = 40 := by simp [bs40, hl36, show (leBytes32 localRegId).length = 4 from rfl]
  have h1608_40 :
      (ptsToU32 (((rb0.sp - 7408#64) + 0x1600#64) + 8#64) .full localRegId ∗
        ptsTo (((rb0.sp - 7408#64) + 0x1600#64) + 12#64) .full tail36) =
      ptsTo ((rb0.sp - 7408#64) + 0x1608#64) .full bs40 := by
    have ha := (ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1608#64) (dq := .full)
      (bs1 := leBytes32 localRegId) (bs2 := tail36)
      (by simp only [hl36, show (leBytes32 localRegId).length = 4 from rfl]; bv_omega)).symm
    dsimp only [ptsToU32, bs40]
    simpa only [show (leBytes32 localRegId).length = 4 from rfl, BitVec.add_assoc, BitVec.reduceAdd] using ha
  sep_rw [Entails.of_eq h1608_40]
  sep_rw [Entails.of_eq (split_ptsTo_1608 (rb0.sp - 7408#64) hl40)]
  rw [regs_eq_of_fields r2
    { r2 with sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
              x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h19 := hx19) (h20 := hx20) (h29 := hx29) (hsp := hsp)]
  dsimp only [resultOkNeg2Word, ptsToU64]; sym_steps to 0x1608; sym_bind_regs rD0
  refine reaches_opt_drop_1608 (rb := rD0) (rem := rem) hctx hs.fut_drop_noop_ok hspF_al rfl
    (by rw [show rD0.sp = rb0.sp - 7408#64 from rfl]; sep_frame; exact Entails.rfl) fun rD1 hcsD1 => ?_
  rw [show rD0.sp = rb0.sp - 7408#64 from rfl]
  rw [regs_eq_of_fields rD1
    { rD1 with sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
               x22 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id, x23 := futPtr,
               x26 := 0xfffffffffffffffe#64, x27 := word64OfBytesLE bs40 0,
               x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h19 := hcsD1.x19_eq) (h20 := hcsD1.x20_eq) (h22 := hcsD1.x22_eq) (h23 := hcsD1.x23_eq)
    (h26 := hcsD1.x26_eq) (h27 := hcsD1.x27_eq) (h29 := hcsD1.x29_eq) (hsp := hcsD1.sp_eq)]
  refine reaches_forget_boxed16Self futPtr idPtr 1#8 (by sep_frame; exact Entails.rfl) fun hne_fut => ?_
  have _ := hne_fut; sym_steps to 0x1624
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_hrm_ctx m futPtr 16 pa9 sa9 hpl hs.runtimeCtx hm)
  have hcsF := ‹CalleeSavedPreserved _ _›
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_steps to 0x1630; sym_bind_regs r12
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x5c8#64) futPtr
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x5d0#64) _
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x5c8#64) 8 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_reset_5f0_poll48 (rb0.sp - 7408#64) hl40
    (by dsimp only [resultOkNeg2Word, ptsToU64]; sep_frame; exact Entails.rfl) ?_
  have hx27_id : r12.x27.truncate 32 = localRegId :=
    word64_truncate32_leBytes32_append localRegId (by omega : 4 ≤ tail36.length)
  refine Reaches.mono_pre ?_
    (hok r12 rfl rfl rfl hx27_id rfl (simdCsEq_of_cs (simdCsEq_of_cs hsimd2 hcsD1) hcsF))
  dsimp only [ptsToU64]; sep_perm

set_option maxHeartbeats 400000 in
theorem initiate_get_local_reg_14ac_to_1630 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} {rb0 r11 : MachineRegs} {rem pa8 sa8 : Nat}
    {dqIdOwn dqFs : Dfrac} {entries : FsPath → Option FsEntry} {chIdOwn : DirChanges}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) (sd : ProtoSessionData)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hv_reg : DirValidRead entries [] chIdOwn regIdFileBytes)
    (hpa8 : 132224 + sops.pollPhys ≤ pa8) (hsa8 : 32 + sops.pollSlots ≤ sa8)
    (hsp : r11.sp = rb0.sp - 7408#64) (hx19 : r11.x19 = sretPtr)
    (hx20 : r11.x20 = (rb0.sp - 7408#64) + 0x460#64)
    (hx29 : r11.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r11)
    (herr : evalGetLocalRegId entries chIdOwn = none → ∀ pa' sa',
      pa8 - (132224 + sops.pollPhys) ≤ pa' → sa8 - (32 + sops.pollSlots) ≤ sa' →
      PollReadyUnitResultOwn m.Block sretPtr false ∗
        DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out)
    (hok : ∀ (localRegId : BitVec 32) pa9 sa9 (r12 : MachineRegs),
      let spF := rb0.sp - 7408#64
      evalGetLocalRegId entries chIdOwn = some localRegId →
      pa8 - (132224 + sops.pollPhys) ≤ pa9 → sa8 - (32 + sops.pollSlots) ≤ sa9 →
      r12.sp = spF → r12.x19 = sretPtr → r12.x20 = spF + 0x460#64 →
      r12.x27.truncate 32 = localRegId → r12.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r12 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1630#64)
        (ctx ∗ regsOwn r12 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
          InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          SessionStructureOwn m.Block (spF + 0x460#64) .full sd ∗
          ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗
          ptsToUninit (spF + 0x5ba#64) 6 ∗ ptsToU64 (spF + 0x5c0#64) .full (spF + 0x460#64) ∗
          ptsToUninit (spF + 0x5c8#64) 16 ∗ InitiateWakerSlots pl spF ∗
          ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
          DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa9 sa9 ∗ Frame)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out)) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x14ac#64)
      (ctx ∗ regsOwn r11 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        SessionStructureOwn m.Block (spF + 0x460#64) .full sd ∗
        ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗
        ptsToUninit (spF + 0x5ba#64) 6 ∗ ptsToUninit (spF + 0x5c0#64) 24 ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗ DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa8 sa8 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hrm_ctx_initiate hctx
  have ⟨hspF_al, h1600_al, h1600_48⟩ := poll_frame_bounds hsp0 hf_le
  have ⟨h5c0, _, h5f0⟩ := poll_uninit_splits (rb0.sp - 7408#64)
  have _ := hcode; dsimp only
  have hpa16 : mallocPhysCost 16 ≤ pa8 := Nat.le_trans (by decide : mallocPhysCost 16 ≤ 132224) (by omega)
  have hsa16 : mallocSlotsCost 16 ≤ sa8 := Nat.le_trans (by decide : mallocSlotsCost 16 ≤ 32) (by omega)
  refine reaches_pers_extract (vt_slot_get_local_reg hctx) ?_; sym_open_inv
  sep_rw [Entails.of_eq h5c0]; sep_rw [Entails.of_eq h5f0]
  rw [regs_eq_of_fields r11
    { r11 with sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
               x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h19 := hx19) (h20 := hx20) (h29 := hx29) (hsp := hsp)]
  dsimp only [InitiateLocals]
  sym_steps to 0x14b8; sym_step; sym_bind_regs rCall1
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rCall1) (cap := rem)
    (nextPc := pl.atomAddr handshakeInitiateAtom.id + 0x14bc#64)
    (hs.get_local_reg_ok idPtr pa8 sa8) hspF_al rfl
    (by dsimp [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]; omega)
    (by dsimp only [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]
        rw [show rCall1.sp = rb0.sp - 7408#64 from rfl, pure_eq_emp ⟨rfl, hpa16, hsa16⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun r1 hcs1 => ?_
  rw [show rCall1.sp = rb0.sp - 7408#64 from rfl]
  dsimp only [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]; sym_open_inv as ⟨hvt1⟩
  refine reaches_pers_extract hs.vt_get_local_reg ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  rw [regs_eq_of_fields r1
    { r1 with sp := rb0.sp - 7408#64, x1 := pl.atomAddr getLocalRegistrationIdFutVtAtom.id,
              x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h1 := hvt1) (h19 := hcs1.x19_eq) (h20 := hcs1.x20_eq) (h29 := hcs1.x29_eq) (hsp := hcs1.sp_eq)]
  sym_steps to 0x14d4; sym_step; sym_bind_regs rCall2
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  have hpaP : sops.pollPhys ≤ pa8 - mallocPhysCost 16 := by
    have : mallocPhysCost 16 = 131840 := by decide
    omega
  have hsaP : sops.pollSlots ≤ sa8 - mallocSlotsCost 16 := by
    have : mallocSlotsCost 16 = 32 := by decide
    omega
  refine reaches_blr_call (rb := rCall2) (cap := rem)
    (nextPc := pl.atomAddr handshakeInitiateAtom.id + 0x14d8#64)
    (hs.poll_get_local_reg_ok ((rb0.sp - 7408#64) + 0x1600#64) r1.x0 idPtr dqIdOwn dqFs entries chIdOwn
      (pa8 - mallocPhysCost 16) (sa8 - mallocSlotsCost 16))
    hspF_al rfl (by dsimp [getLocalRegistrationIdPollSpec]; omega)
    (by dsimp only [getLocalRegistrationIdPollSpec]
        rw [show rCall2.sp = rb0.sp - 7408#64 from rfl,
          pure_eq_emp ⟨rfl, rfl, h1600_al, h1600_48, hv_reg, hpaP, hsaP⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun r2 hcs2 => ?_
  rw [show rCall2.sp = rb0.sp - 7408#64 from rfl]
  dsimp only [getLocalRegistrationIdPollSpec]; sym_open_inv as ⟨pa9, sa9, hpa9, hsa9⟩
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  have hpa9_out : pa8 - (132224 + sops.pollPhys) ≤ pa9 := by
    have : mallocPhysCost 16 = 131840 := by decide
    omega
  have hsa9_out : sa8 - (32 + sops.pollSlots) ≤ sa9 := by
    have : mallocSlotsCost 16 = 32 := by decide
    omega
  have hsimd2 : SimdCsEq rb0 r2 := simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs1) hcs2
  cases hreg : evalGetLocalRegId entries chIdOwn with
  | none =>
    dsimp only [PollReadyU32ResultOwn]
    refine Reaches.mono_pre ?_
      (initiate_get_local_reg_none_14d8 (rb0 := rb0) (r2 := r2) (rem := rem) (pa9 := pa9) (sa9 := sa9)
        (TailF := DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ Frame)
        sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr r1.x0
        ourIk ourIdSk baseKp bundle selfS sd prev curr hpl hctx hm hs hsp0 hf_le (by omega)
        hsret_al hsret_48 hkpk_len hcs2.sp_eq hcs2.x19_eq hcs2.x20_eq hcs2.x29_eq hsimd2 ?_)
    · dsimp only [InitiateLocals, ptsToU64]; sep_perm
    · refine Entails.trans ?_ (herr hreg pa9 sa9 hpa9_out hsa9_out)
      sep_perm
  | some localRegId =>
    refine initiate_get_local_reg_some_14d8 (rb0 := rb0) (r2 := r2) (rem := rem) (pa9 := pa9) (sa9 := sa9)
      sretPtr idPtr r1.x0 localRegId hpl hctx hm hs hsp0 hf_le (by omega)
      hcs2.sp_eq hcs2.x19_eq hcs2.x20_eq hcs2.x29_eq hsimd2
      (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
      fun r12 hsp12 h19_12 h20_12 h27_12 h29_12 hsimd12 => ?_
    refine Reaches.mono_pre ?_
      (hok localRegId pa9 sa9 r12 hreg hpa9_out hsa9_out hsp12 h19_12 h20_12 h27_12 h29_12 hsimd12)
    dsimp only [InitiateLocals]; sep_perm

end LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4c
