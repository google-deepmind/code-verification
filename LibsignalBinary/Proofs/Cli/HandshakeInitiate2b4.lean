/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4d -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `libsignal_cli_handshake::initiate` Step 4 (`+0x14ac..+0x18bc`) (`Cli.HandshakeInitiate2b4`)

Proves `344`-byte `memcpy` + `SessionRecord::promote_state` + `store_session` poll
(`+0x1730..+0x180c`) and composes `HandshakeInitiate2b4c`, `HandshakeInitiate2b4d`, and
`HandshakeInitiate2b4b` into `initiate_step_14ac_to_ret` (`+0x14ac..+0x18bc`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  StackBelow Reaches regsOwn ptsTo ptsToU8 ptsToU64 ptsToUninit fdCredit fsEntries
  emp_sepConj sepConj_mono_left ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress PrivateKey KeyPair IdentityKey ChainKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word ProtoSessionData
  SessionStructureOwn SessionRecordRawOwn SignalProtocolErrorAnyOwn)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (addressTextBytes CliAddressRef CliAddressOwn
  PreKeyBundleData PreKeyBundleOwn PollReadyUnitResultOwn DirOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (sessionRecordPromoteStateSpec_frameX16
  sessionRecordPromoteStateSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (BoxedFuture32Ptr3Own storeSessionFutVtAtom
  DynFutureVtableLoaded dirUpsert DirValidRead regIdFileBytes identitiesDirBytes
  evalGetLocalRegId evalPeerIdentity)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (boxed32Ptr3TraitSpec storeSessionSpec
  storeSessionPollSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeInitiateAtom hrm_ctx_initiate
  hrm_memcpy_uninit_ok)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq pure_eq_emp ptsToU64_pair_eq
  reloc_sessionStructure)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_hrm_ctx reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (SavedRegs96 reaches_blr_call relocHead_speAny)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_boxed32Ptr3)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (initBuildSessionState InitiateLocals
  InitiateWakerSlots)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (regs_eq_of_fields simdCsEq_of_cs
  reaches_pers_extract reaches_clean_ctx cliAddressOwn_as_ref neg2_add2_ne_zero_iff
  neg3_add3_ne_zero_iff sepImp_mp_swap pack_leBytes64_5)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2a (vt_slot_store_session)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4a (InitiateParams45a initPreRegSessionState)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4b (initiate_err_184c_dropped
  initiate_ok_180c_to_ret)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4c (reaches_opt_drop_17e4 reaches_reset_5c0_2x8
  reaches_reset_5f0_poll48 split_ptsTo_1600_plus_8 initiate_get_local_reg_14ac_to_1630)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4d (initiate_save_id_1630_to_1730)

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  sessionRecordPromoteStateSpec_frameX16 sessionRecordPromoteStateSpec_frameX30

@[local simp] private theorem readSlice_zero_leBytes64_pair (a b : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl
@[local simp] private theorem word64OfBytesLE_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp
@[local simp] private theorem word64OfBytesLE_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp

private theorem promote_uninit_splits (spF : BitVec 64) :
    ptsToUninit (spF + 0x5c0#64) 24 =
      (ptsToUninit (spF + 0x5c0#64) 8 ∗ ptsToUninit (spF + 0x5c8#64) 8 ∗ ptsToUninit (spF + 0x5d0#64) 8) ∧
    ptsToUninit (spF + 0x5f0#64) 0x16a0 =
      (ptsToUninit (spF + 0x5f0#64) 0x1010 ∗ ptsToUninit (spF + 0x1600#64) 344 ∗ ptsToUninit (spF + 0x1758#64) 0x538) ∧
    ptsToUninit (spF + 0x1600#64) 344 =
      (ptsToUninit (spF + 0x1600#64) 48 ∗ ptsToUninit (spF + 0x1630#64) 296) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ptsToUninit_add (m := 8) (n := 16) (by decide), ptsToUninit_add (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  · rw [ptsToUninit_add (m := 0x1010) (n := 0x690) (by decide), ptsToUninit_add (m := 344) (n := 0x538) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  · rw [ptsToUninit_add (m := 48) (n := 296) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem promote_frame_bounds {sp0 : BitVec 64} (hsp0 : sp0.toNat % 16 = 0) (hf_le : 7408 ≤ sp0.toNat) :
    let spF := sp0 - 7408#64
    spF.toNat % 16 = 0 ∧ (spF + 0x128#64) ≠ 0#64 ∧ (spF + 0x128#64).toNat % 8 = 0 ∧
    (spF + 0x1600#64).toNat % 8 = 0 ∧
    (spF + 0x1600#64).toNat + 344 ≤ 2 ^ 64 ∧ (spF + 0x1600#64).toNat + 48 ≤ 2 ^ 64 := by
  dsimp only; exact ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩

/-! ## 1. Sub-Step 4-3 (`+0x1730..+0x18bc`): `promote_state` + `store_session` Poll & Cleanup -/

set_option maxHeartbeats 400000 in
private theorem initiate_store_none_178c {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre TailF Out : SepProp} {rb0 r2 : MachineRegs} {rem pa12 sa12 : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr futPtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool)
    (prev' : List (List (BitVec 8))) (curr' : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hsp : r2.sp = rb0.sp - 7408#64) (hx19 : r2.x19 = sretPtr)
    (hx29 : r2.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd2 : SimdCsEq rb0 r2)
    (herr_out : PollReadyUnitResultOwn m.Block sretPtr false ∗ m.Heap pa12 sa12 ∗ TailF ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x178c#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev' curr' ∗
        InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        ptsToUninit (spF + 0x460#64) 344 ∗
        ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 0#8 ∗
        ptsToUninit (spF + 0x5ba#64) 6 ∗
        ptsToU64 (spF + 0x5c0#64) .full futPtr ∗
        ptsToU64 (spF + 0x5c8#64) .full (pl.atomAddr storeSessionFutVtAtom.id) ∗
        ptsToUninit (spF + 0x5d0#64) 8 ∗
        InitiateWakerSlots pl spF ∗
        ptsToUninit (spF + 0x5f0#64) 0x1010 ∗
        SignalProtocolErrorAnyOwn m.Block (spF + 0x1600#64) .full ∗
        ptsToUninit (spF + 0x1630#64) 0x660 ∗
        BoxedFuture32Ptr3Own m.Block futPtr sessPtr remotePtr (spF + 0x128#64) 1#8 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Heap pa12 sa12 ∗ TailF)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hrm_ctx_initiate hctx; have hv_d := hpl.no_veneers handshakeInitiateAtom.id 0x1800
  have ⟨hspF_al, _, _, _, _, _⟩ := promote_frame_bounds hsp0 hf_le
  have _ := hcode; have _ := hv_d; dsimp only
  refine reaches_pers_extract hs.vt_store_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  refine reaches_apply_sub (relocHead_speAny m.Block ((rb0.sp - 7408#64) + 0x1600#64) sretPtr hsret_48)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wSpe, bs40, hw_nr, hl40⟩; rcases hw_nr with ⟨hw_ne2, hw_ne3⟩
  sep_rw [Entails.of_eq (split_ptsTo_1600_plus_8 (rb0.sp - 7408#64) hl40)]
  rw [regs_eq_of_fields r2
    { r2 with sp := rb0.sp - 7408#64, x19 := sretPtr, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h19 := hx19) (h29 := hx29) (hsp := hsp)]
  dsimp only [ptsToU64]; sym_steps to 0x1794; sym_branch hne3
  · sym_steps to 0x17e4; sym_bind_regs rD0
    refine reaches_opt_drop_17e4 (rb := rD0) (rem := rem) hctx hs.fut_drop_noop_ok hspF_al rfl
      (by rw [show rD0.sp = rb0.sp - 7408#64 from rfl]; sep_frame; exact Entails.rfl) fun rD1 hcsD1 => ?_
    rw [show rD0.sp = rb0.sp - 7408#64 from rfl]
    rw [regs_eq_of_fields rD1
      { rD1 with sp := rb0.sp - 7408#64, x19 := sretPtr,
                 x21 := word64OfBytesLE (bs40.drop 32) 0, x22 := pl.atomAddr storeSessionFutVtAtom.id,
                 x23 := futPtr, x24 := word64OfBytesLE (bs40.drop 24) 0, x25 := word64OfBytesLE (bs40.drop 8) 0,
                 x26 := wSpe, x27 := word64OfBytesLE bs40 0, x28 := word64OfBytesLE (bs40.drop 16) 0,
                 x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
      (h19 := hcsD1.x19_eq) (h21 := hcsD1.x21_eq) (h22 := hcsD1.x22_eq) (h23 := hcsD1.x23_eq)
      (h24 := hcsD1.x24_eq) (h25 := hcsD1.x25_eq) (h26 := hcsD1.x26_eq) (h27 := hcsD1.x27_eq)
      (h28 := hcsD1.x28_eq) (h29 := hcsD1.x29_eq) (hsp := hcsD1.sp_eq)]
    refine reaches_forget_boxed32Ptr3 futPtr sessPtr remotePtr ((rb0.sp - 7408#64) + 0x128#64) 1#8
      (by sep_frame; exact Entails.rfl) fun hne_fut => ?_
    have _ := hne_fut; sym_steps to 0x1800
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (dealloc_no_refund_in_hrm_ctx m futPtr 32 pa12 sa12 hpl hs.runtimeCtx hm)
    have hcsF := ‹CalleeSavedPreserved _ _›
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_steps to 0x1808; sym_branch hne2
    · sym_bind_regs rE
      refine reaches_reset_5c0_2x8 (rb0.sp - 7408#64)
        (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
      refine reaches_reset_5f0_poll48 (rb0.sp - 7408#64) hl40
        (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
      have _ := hrem
      refine Reaches.mono_pre ?_
        (initiate_err_184c_dropped (rb0 := rb0) (rb := rE) (rem := rem) (pa := pa12) (sa := sa12)
          (Frame := ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗
              SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗ TailF)
          sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr
          ourIk ourIdSk baseKp bundle selfS prev' curr'
          hpl hctx hm hs hsp0 hf_le (by omega) hsret_al hsret_48 hkpk_len rfl rfl hw_ne3
          (simdCsEq_of_cs (simdCsEq_of_cs hsimd2 hcsD1) hcsF) ?_)
      · sep_perm
      · rw [show rE.x26 = wSpe from rfl, show leBytes64 rE.x27 ++ leBytes64 rE.x25 ++ leBytes64 rE.x28 ++
            leBytes64 rE.x24 ++ leBytes64 rE.x21 = bs40 from pack_leBytes64_5 hl40]
        have hmp := sepConj_mono_left (m.Heap pa12 sa12 ∗ TailF)
          (sepImp_mp_swap (ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40)
            (SignalProtocolErrorAnyOwn m.Block sretPtr .full))
        refine Entails.trans ?_ (Entails.trans hmp ?_)
        · sep_perm
        · refine Entails.trans ?_ herr_out
          dsimp only [PollReadyUnitResultOwn]; simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm
    · exact False.elim (neg2_add2_ne_zero_iff hw_ne2 (bne_eq_false_iff_eq.mp hne2))
  · exact False.elim (neg3_add3_ne_zero_iff hw_ne3 (bne_eq_false_iff_eq.mp hne3))

set_option maxHeartbeats 400000 in
private theorem initiate_store_some_178c {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre TailF Out : SepProp} {rb0 r2 : MachineRegs} {rem pa12 sa12 : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr futPtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool)
    (prev' : List (List (BitVec 8))) (curr' : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hsp : r2.sp = rb0.sp - 7408#64) (hx19 : r2.x19 = sretPtr)
    (hx29 : r2.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd2 : SimdCsEq rb0 r2)
    (hok_out : PollReadyUnitResultOwn m.Block sretPtr true ∗ m.Heap pa12 sa12 ∗ TailF ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x178c#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev' curr' ∗
        InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        ptsToUninit (spF + 0x460#64) 344 ∗
        ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 0#8 ∗
        ptsToUninit (spF + 0x5ba#64) 6 ∗
        ptsToU64 (spF + 0x5c0#64) .full futPtr ∗
        ptsToU64 (spF + 0x5c8#64) .full (pl.atomAddr storeSessionFutVtAtom.id) ∗
        ptsToUninit (spF + 0x5d0#64) 8 ∗
        InitiateWakerSlots pl spF ∗
        ptsToUninit (spF + 0x5f0#64) 0x1010 ∗
        PollReadyUnitResultOwn m.Block (spF + 0x1600#64) true ∗
        ptsToUninit (spF + 0x1630#64) 0x660 ∗
        BoxedFuture32Ptr3Own m.Block futPtr sessPtr remotePtr (spF + 0x128#64) 1#8 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Heap pa12 sa12 ∗ TailF)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hrm_ctx_initiate hctx; have hv_d := hpl.no_veneers handshakeInitiateAtom.id 0x1800
  have ⟨hspF_al, _, _, _, _, _⟩ := promote_frame_bounds hsp0 hf_le
  have _ := hcode; have _ := hv_d; dsimp only
  refine reaches_pers_extract hs.vt_store_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  dsimp only [PollReadyUnitResultOwn]; simp only [↓reduceIte]
  sym_open_inv as ⟨tail40, _, hl40⟩
  sep_rw [Entails.of_eq (split_ptsTo_1600_plus_8 (rb0.sp - 7408#64) hl40)]
  rw [regs_eq_of_fields r2
    { r2 with sp := rb0.sp - 7408#64, x19 := sretPtr, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h19 := hx19) (h29 := hx29) (hsp := hsp)]
  dsimp only [resultOkNeg2Word, ptsToU64]; sym_steps to 0x17e4; sym_bind_regs rD0
  refine reaches_opt_drop_17e4 (rb := rD0) (rem := rem) hctx hs.fut_drop_noop_ok hspF_al rfl
    (by rw [show rD0.sp = rb0.sp - 7408#64 from rfl]; sep_frame; exact Entails.rfl) fun rD1 hcsD1 => ?_
  rw [show rD0.sp = rb0.sp - 7408#64 from rfl]
  rw [regs_eq_of_fields rD1
    { rD1 with sp := rb0.sp - 7408#64, x19 := sretPtr,
               x22 := pl.atomAddr storeSessionFutVtAtom.id, x23 := futPtr,
               x26 := 0xfffffffffffffffe#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h19 := hcsD1.x19_eq) (h22 := hcsD1.x22_eq) (h23 := hcsD1.x23_eq)
    (h26 := hcsD1.x26_eq) (h29 := hcsD1.x29_eq) (hsp := hcsD1.sp_eq)]
  refine reaches_forget_boxed32Ptr3 futPtr sessPtr remotePtr ((rb0.sp - 7408#64) + 0x128#64) 1#8
    (by sep_frame; exact Entails.rfl) fun hne_fut => ?_
  have _ := hne_fut; sym_steps to 0x1800
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_hrm_ctx m futPtr 32 pa12 sa12 hpl hs.runtimeCtx hm)
  have hcsF := ‹CalleeSavedPreserved _ _›
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_steps to 0x180c; sym_bind_regs rOk
  refine reaches_reset_5c0_2x8 (rb0.sp - 7408#64)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_reset_5f0_poll48 (rb0.sp - 7408#64) hl40
    (by dsimp only [resultOkNeg2Word, ptsToU64]; sep_frame; exact Entails.rfl) ?_
  have _ := hrem
  refine Reaches.mono_pre ?_
    (initiate_ok_180c_to_ret (rb0 := rb0) (rb := rOk) (rem := rem) (pa := pa12) (sa := sa12)
      (Frame := TailF) sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr
      ourIk ourIdSk baseKp bundle selfS prev' curr'
      hpl hctx hm hs hsp0 hf_le (by omega) hsret_al hsret_48 hkpk_len rfl rfl
      (simdCsEq_of_cs (simdCsEq_of_cs hsimd2 hcsD1) hcsF) hok_out)
  sep_perm

set_option maxHeartbeats 400000 in
private theorem initiate_promote_1730_to_175c {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {abortP P Keep : SepProp} {rb0 r13 : MachineRegs} {rem pa10 sa10 : Nat}
    {post : BitVec 64 → SepProp}
    (sretPtr : BitVec 64) (newSd : ProtoSessionData)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + pops.callStack ≤ rem)
    (hacb : pops.archiveCurrBounded curr)
    (hpa10 : pops.callPhys ≤ pa10) (hsa10 : pops.callSlots ≤ sa10)
    (hsp : r13.sp = rb0.sp - 7408#64) (hx19 : r13.x19 = sretPtr)
    (hx20 : r13.x20 = (rb0.sp - 7408#64) + 0x460#64)
    (hx29 : r13.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r13)
    (hpre : P ⊢
      let spF := rb0.sp - 7408#64
      ctx ∗ regsOwn r13 ∗ StackBelow spF rem ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        SessionStructureOwn m.Block (spF + 0x460#64) .full newSd ∗
        ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗
        ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        m.Heap pa10 sa10 ∗ Keep)
    (hok : ∀ pa11 sa11 (rP : MachineRegs),
      let spF := rb0.sp - 7408#64
      pa10 - pops.callPhys ≤ pa11 → sa10 - pops.callSlots ≤ sa11 →
      rP.sp = spF → rP.x19 = sretPtr → rP.x21 = spF + 0x80#64 →
      rP.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rP →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x175c#64)
        (ctx ∗ regsOwn rP ∗ StackBelow spF rem ∗
          SessionRecordRawOwn m.Block (spF + 0x128#64) .full (pops.promotePrev prev curr) (some newSd) ∗
          ptsToUninit (spF + 0x460#64) 344 ∗
          ptsToU8 (spF + 0x5b9#64) .full 0#8 ∗
          ptsToUninit (spF + 0x5f0#64) 0x1010 ∗
          ptsToUninit (spF + 0x1600#64) 48 ∗
          ptsToUninit (spF + 0x1630#64) 0x660 ∗
          m.Heap pa11 sa11 ∗ Keep) post) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1730#64) P post := by
  have hcode := hrm_ctx_initiate hctx
  have hv_m := hpl.no_veneers handshakeInitiateAtom.id 0x1744
  have hv_p := hpl.no_veneers handshakeInitiateAtom.id 0x1758
  have ⟨hspF_al, h128_ne, h128_al, _, h1600_344, _⟩ := promote_frame_bounds hsp0 hf_le
  have ⟨_, h5f0, h1600_sp⟩ := promote_uninit_splits (rb0.sp - 7408#64)
  have _ := hcode; have _ := hv_m; have _ := hv_p; have _ := hspF_al
  have _ := h128_ne; have _ := h128_al; have _ := hacb
  have _ := hrem; have _ := hpa10; have _ := hsa10
  dsimp only at hpre; refine Reaches.mono_pre hpre ?_
  refine reaches_apply_sub (reloc_sessionStructure m.Block .full newSd
    ((rb0.sp - 7408#64) + 0x460#64) ((rb0.sp - 7408#64) + 0x1600#64) h1600_344)
    (by sep_rw [Entails.of_eq h5f0]; sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨bs344, hl344⟩
  rw [regs_eq_of_fields r13
    { r13 with sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
               x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h19 := hx19) (h20 := hx20) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x1744
  sym_call (hrm_memcpy_uninit_ok .full bs344 hpl hctx); have hcsM := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨_⟩
  refine reaches_apply_sub
    (sepImp_mp_swap (ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full bs344)
      (SessionStructureOwn m.Block ((rb0.sp - 7408#64) + 0x1600#64) .full newSd))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x460#64) 344 hl344
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x1758
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.session_record_promote_state_ok ((rb0.sp - 7408#64) + 0x128#64)
    ((rb0.sp - 7408#64) + 0x1600#64) prev curr newSd pa10 sa10)
  have hcsP := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa11, sa11, hpa11, hsa11⟩
  sep_rw [Entails.of_eq h1600_sp]
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x1630#64) 296 0x538 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_bind_regs rP
  refine Reaches.mono_pre ?_
    (hok pa11 sa11 rP hpa11 hsa11 rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsM) hcsP))
  dsimp only [ptsToU8]; sep_perm

set_option maxHeartbeats 400000 in
private theorem initiate_promote_store_1730_to_ret {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Frame Out : SepProp} {rb0 r13 : MachineRegs} {rem pa10 sa10 : Nat}
    {dqR : Dfrac} {rName : List (BitVec 8)} {rDev : BitVec 8} {chSess : DirChanges}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) (newSd : ProtoSessionData)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hrn_len : rName.length ≤ 8180)
    (hacb : pops.archiveCurrBounded curr)
    (hsess_cap : chSess.length ≤ 64)
    (hsess_ser : sops.sessSerBounded (pops.promotePrev prev curr) (some newSd))
    (hpa10 : 132608 + pops.callPhys + sops.sessPollPhys ≤ pa10)
    (hsa10 : 32 + pops.callSlots + sops.sessPollSlots ≤ sa10)
    (hsp : r13.sp = rb0.sp - 7408#64) (hx19 : r13.x19 = sretPtr)
    (hx20 : r13.x20 = (rb0.sp - 7408#64) + 0x460#64)
    (hx29 : r13.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r13)
    (herr : sops.sessEnc (pops.promotePrev prev curr) (some newSd) = none → ∀ pa' sa',
      pa10 - (132608 + pops.callPhys + sops.sessPollPhys) ≤ pa' →
      sa10 - (32 + pops.callSlots + sops.sessPollSlots) ≤ sa' →
      PollReadyUnitResultOwn m.Block sretPtr false ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        m.Heap pa' sa' ∗ Frame ⊢ Out)
    (hok : ∀ (serBs : List (BitVec 8)) pa' sa',
      sops.sessEnc (pops.promotePrev prev curr) (some newSd) = some serBs →
      pa10 - (132608 + pops.callPhys + sops.sessPollPhys) ≤ pa' →
      sa10 - (32 + pops.callSlots + sops.sessPollSlots) ≤ sa' →
      PollReadyUnitResultOwn m.Block sretPtr true ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full
          (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
        m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1730#64)
      (ctx ∗ regsOwn r13 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        SessionStructureOwn m.Block (spF + 0x460#64) .full newSd ∗
        ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗
        ptsToUninit (spF + 0x5ba#64) 6 ∗ ptsToUninit (spF + 0x5c0#64) 24 ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        m.Heap pa10 sa10 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  dsimp only
  refine initiate_promote_1730_to_175c (rb0 := rb0) (r13 := r13) (rem := rem) (pa10 := pa10) (sa10 := sa10)
    sretPtr newSd prev curr hpl hctx hproto hsp0 hf_le (by omega) hacb (by omega) (by omega)
    hsp hx19 hx20 hx29 hsimd (by dsimp only; sep_frame; exact Entails.rfl)
    fun pa11 sa11 rP hpa11 hsa11 hspP h19P h21P h29P hsimdP => ?_
  have hcode := hrm_ctx_initiate hctx
  have ⟨hspF_al, _, _, h1600_al, _, h1600_48⟩ := promote_frame_bounds hsp0 hf_le
  have ⟨h5c0, _, _⟩ := promote_uninit_splits (rb0.sp - 7408#64)
  have _ := hcode
  refine reaches_pers_extract (vt_slot_store_session hctx) ?_; sym_open_inv
  refine reaches_apply_sub (cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev)
    (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq h5c0]; dsimp only [InitiateLocals]
  have hd0 := ptsToU64_pair_eq ((rb0.sp - 7408#64) + 0xd0#64) remotePtr localPtr
  sep_rw [Entails.of_eq hd0.symm]
  rw [regs_eq_of_fields rP
    { rP with sp := rb0.sp - 7408#64, x19 := sretPtr, x21 := (rb0.sp - 7408#64) + 0x80#64,
              x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h19 := h19P) (h21 := h21P) (h29 := h29P) (hsp := hspP)]
  have hpa32 : mallocPhysCost 32 ≤ pa11 := Nat.le_trans (by decide : mallocPhysCost 32 ≤ 132608) (by omega)
  have hsa32 : mallocSlotsCost 32 ≤ sa11 := Nat.le_trans (by decide : mallocSlotsCost 32 ≤ 32) (by omega)
  sym_steps to 0x176c; sym_step; sym_bind_regs rCall1
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rCall1) (cap := rem)
    (nextPc := pl.atomAddr handshakeInitiateAtom.id + 0x1770#64)
    (hs.store_session_ok sessPtr remotePtr ((rb0.sp - 7408#64) + 0x128#64) pa11 sa11) hspF_al rfl
    (by dsimp [storeSessionSpec, boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]
        have hx2_128 : rCall1.x2 = (rb0.sp - 7408#64) + 0x128#64 := by dsimp only
        rw [show rCall1.sp = rb0.sp - 7408#64 from rfl,
          pure_eq_emp ⟨rfl, rfl, hx2_128, hpa32, hsa32⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun r1 hcs1 => ?_
  rw [show rCall1.sp = rb0.sp - 7408#64 from rfl]
  dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt1⟩
  refine reaches_pers_extract hs.vt_store_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  rw [regs_eq_of_fields r1
    { r1 with sp := rb0.sp - 7408#64, x1 := pl.atomAddr storeSessionFutVtAtom.id,
              x19 := sretPtr, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h1 := hvt1) (h19 := hcs1.x19_eq) (h29 := hcs1.x29_eq) (hsp := hcs1.sp_eq)]
  sym_steps to 0x1788; sym_step; sym_bind_regs rCall2
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  have hpaP : sops.sessPollPhys ≤ pa11 - mallocPhysCost 32 := by
    have : mallocPhysCost 32 = 132608 := by decide
    omega
  have hsaP : sops.sessPollSlots ≤ sa11 - mallocSlotsCost 32 := by
    have : mallocSlotsCost 32 = 32 := by decide
    omega
  refine reaches_blr_call (rb := rCall2) (cap := rem)
    (nextPc := pl.atomAddr handshakeInitiateAtom.id + 0x178c#64)
    (hs.poll_store_session_ok ((rb0.sp - 7408#64) + 0x1600#64) r1.x0 sessPtr remotePtr
      ((rb0.sp - 7408#64) + 0x128#64) dqR .full chSess rName rDev
      (pops.promotePrev prev curr) (some newSd)
      (pa11 - mallocPhysCost 32) (sa11 - mallocSlotsCost 32))
    hspF_al rfl (by dsimp [storeSessionPollSpec]; omega)
    (by dsimp only [storeSessionPollSpec]
        rw [show rCall2.sp = rb0.sp - 7408#64 from rfl,
          pure_eq_emp ⟨rfl, rfl, h1600_al, h1600_48, hrn_len, hsess_cap, hsess_ser, hpaP, hsaP⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun r2 hcs2 => ?_
  rw [show rCall2.sp = rb0.sp - 7408#64 from rfl]
  dsimp only [storeSessionPollSpec]; sym_open_inv as ⟨pa12, sa12, hpa12, hsa12⟩
  have hpa12_out : pa10 - (132608 + pops.callPhys + sops.sessPollPhys) ≤ pa12 := by
    have : mallocPhysCost 32 = 132608 := by decide
    omega
  have hsa12_out : sa10 - (32 + pops.callSlots + sops.sessPollSlots) ≤ sa12 := by
    have : mallocSlotsCost 32 = 32 := by decide
    omega
  sep_rw [Entails.of_eq hd0]
  refine reaches_apply_sub
    (sepImp_mp_swap (CliAddressRef m.Block remotePtr dqR rName rDev)
      (CliAddressOwn m.Block remotePtr dqR rName rDev))
    (by sep_frame; exact Entails.rfl) ?_
  have hsimd2 : SimdCsEq rb0 r2 :=
    simdCsEq_of_cs (simdCsEq_of_cs hsimdP hcs1) hcs2
  cases hsess : sops.sessEnc (pops.promotePrev prev curr) (some newSd) with
  | none =>
    dsimp only [PollReadyUnitResultOwn]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine Reaches.mono_pre ?_
      (initiate_store_none_178c (rb0 := rb0) (r2 := r2) (rem := rem) (pa12 := pa12) (sa12 := sa12)
        (TailF := CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ Frame)
        sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr r1.x0
        ourIk ourIdSk baseKp bundle selfS (pops.promotePrev prev curr) (some newSd)
        hpl hctx hm hs hsp0 hf_le (by omega) hsret_al hsret_48 hkpk_len
        hcs2.sp_eq hcs2.x19_eq hcs2.x29_eq hsimd2 ?_)
    · dsimp only [InitiateLocals, ptsToU8, ptsToU64]; sep_perm
    · refine Entails.trans ?_ (herr hsess pa12 sa12 hpa12_out hsa12_out)
      sep_perm
  | some serBs =>
    refine Reaches.mono_pre ?_
      (initiate_store_some_178c (rb0 := rb0) (r2 := r2) (rem := rem) (pa12 := pa12) (sa12 := sa12)
        (TailF := CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full
            (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗ Frame)
        sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr r1.x0
        ourIk ourIdSk baseKp bundle selfS (pops.promotePrev prev curr) (some newSd)
        hpl hctx hm hs hsp0 hf_le (by omega) hsret_al hsret_48 hkpk_len
        hcs2.sp_eq hcs2.x19_eq hcs2.x29_eq hsimd2 ?_)
    · dsimp only [InitiateLocals, ptsToU8, ptsToU64]; sep_perm
    · refine Entails.trans ?_ (hok serBs pa12 sa12 hsess hpa12_out hsa12_out)
      sep_perm

/-! ## 2. Combined Step 4 (`+0x14ac..+0x18bc`): `initiate_step_14ac_to_ret` -/

set_option maxHeartbeats 400000 in
theorem initiate_step_14ac_to_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Frame Out : SepProp} {rb0 r11 : MachineRegs} {rem pa8 sa8 : Nat}
    {dqR dqB dqIdOwn dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges} {peerOpt : Option IdentityKey}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ctBs sendRk pqState : List (BitVec 8))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp sendKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) (ck sendCk : ChainKey)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrn_len : rName.length ≤ 8180)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hv_reg : DirValidRead entries [] chIdOwn regIdFileBytes)
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hacb : pops.archiveCurrBounded curr)
    (hpeers_cap : chIdPeers.length ≤ 64)
    (hsess_cap : chSess.length ≤ 64)
    (hsess_ser : ∀ localRegId, evalGetLocalRegId entries chIdOwn = some localRegId →
      sops.sessSerBounded (pops.promotePrev prev curr)
        (some (initBuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId)))
    (hpeer : evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (hpa8 : 400000 + pops.callPhys + 2 * sops.pollPhys + sops.sessPollPhys ≤ pa8)
    (hsa8 : 96 + pops.callSlots + 2 * sops.pollSlots + sops.sessPollSlots ≤ sa8)
    (hsp : r11.sp = rb0.sp - 7408#64) (hx19 : r11.x19 = sretPtr)
    (hx20 : r11.x20 = (rb0.sp - 7408#64) + 0x460#64)
    (hx29 : r11.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r11)
    (herr :
      (evalGetLocalRegId entries chIdOwn = none ∨
        ∃ localRegId, evalGetLocalRegId entries chIdOwn = some localRegId ∧
          sops.sessEnc (pops.promotePrev prev curr)
            (some (initBuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId)) = none) →
      ∀ (chIdPeersErr : DirChanges) pa' sa',
      pa8 - (400000 + pops.callPhys + 2 * sops.pollPhys + sops.sessPollPhys) ≤ pa' →
      sa8 - (96 + pops.callSlots + 2 * sops.pollSlots + sops.sessPollSlots) ≤ sa' →
      PollReadyUnitResultOwn m.Block sretPtr false ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeersErr ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out)
    (hok : ∀ (localRegId : BitVec 32) (serBs : List (BitVec 8)) pa' sa',
      let newSd := initBuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId
      evalGetLocalRegId entries chIdOwn = some localRegId →
      sops.sessEnc (pops.promotePrev prev curr) (some newSd) = some serBs →
      pa8 - (400000 + pops.callPhys + 2 * sops.pollPhys + sops.sessPollPhys) ≤ pa' →
      sa8 - (96 + pops.callSlots + 2 * sops.pollSlots + sops.sessPollSlots) ≤ sa' →
      PollReadyUnitResultOwn m.Block sretPtr true ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
          (dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize) ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full
          (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x14ac#64)
      (ctx ∗ regsOwn r11 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        SessionStructureOwn m.Block (spF + 0x460#64) .full
          (initPreRegSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs) ∗
        ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗
        ptsToUninit (spF + 0x5ba#64) 6 ∗ ptsToUninit (spF + 0x5c0#64) 24 ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa8 sa8 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  dsimp only
  refine Reaches.mono_pre ?_
    (initiate_get_local_reg_14ac_to_1630 (rb0 := rb0) (r11 := r11) (rem := rem) (pa8 := pa8) (sa8 := sa8)
      (dqIdOwn := dqIdOwn) (dqFs := dqFs) (entries := entries) (chIdOwn := chIdOwn)
      (Frame := CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block (idPtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ Frame)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr
      ourIk ourIdSk baseKp bundle selfS
      (initPreRegSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs)
      prev curr hpl hctx hm hs hsp0 hf_le (by omega) hsret_al hsret_48 hkpk_len hv_reg
      (by omega) (by omega) hsp hx19 hx20 hx29 hsimd ?_
      fun localRegId pa9 sa9 r12 hreg hpa9 hsa9 hsp12 h19_12 h20_12 h27_12 h29_12 hsimd12 => ?_)
  · sep_perm
  · intro hreg pa' sa' hpa' hsa'
    refine Entails.trans ?_ (herr (Or.inl hreg) chIdPeers pa' sa' (by omega) (by omega))
    sep_perm
  · refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (initiate_save_id_1630_to_1730 (rb0 := rb0) (r12 := r12) (rem := rem) (pa9 := pa9) (sa9 := sa9)
        (dqR := dqR) (dqB := dqB) (dqFs := dqFs) (entries := entries) (rName := rName) (rDev := rDev)
        (chIdPeers := chIdPeers) (peerOpt := peerOpt)
        sretPtr remotePtr localPtr sessPtr idPtr bundlePtr ctBs sendRk pqState
        ourIk baseKp.publicKey sendKp bundle ck sendCk localRegId
        hpl hctx hm hs hsp0 hf_le (by omega) hid_80 hrn_len hpeers_cap hv_peers hpeer
        (by omega) (by omega) hsp12 h19_12 h20_12 h27_12 h29_12 hsimd12
        fun pa10 sa10 r13 hpa10 hsa10 hsp13 h19_13 h20_13 h29_13 hsimd13 => ?_)
    refine Reaches.mono_pre ?_
      (initiate_promote_store_1730_to_ret (rb0 := rb0) (r13 := r13) (rem := rem) (pa10 := pa10) (sa10 := sa10)
        (dqR := dqR) (rName := rName) (rDev := rDev) (chSess := chSess)
        (Frame := DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
          DirOwn m.Block (idPtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
            (dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize) ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ Frame)
        sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr
        ourIk ourIdSk baseKp bundle selfS
        (initBuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId)
        prev curr hpl hctx hm hproto hs hsp0 hf_le hrem hsret_al hsret_48 hkpk_len hrn_len
        hacb hsess_cap (hsess_ser localRegId hreg)
        (by omega) (by omega) hsp13 h19_13 h20_13 h29_13 hsimd13 ?_ ?_)
    · sep_perm
    · intro hsess pa' sa' hpa' hsa'
      refine Entails.trans ?_
        (herr (Or.inr ⟨localRegId, hreg, hsess⟩)
          (dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize) pa' sa'
          (by omega) (by omega))
      sep_perm
    · intro serBs pa' sa' hsess hpa' hsa'
      refine Entails.trans ?_ (hok localRegId serBs pa' sa' hreg hsess (by omega) (by omega))
      sep_perm

end LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4
