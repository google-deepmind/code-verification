/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4c -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `libsignal_cli_handshake::initiate` Sub-Step 4d (`+0x1630..+0x1730`) (`Cli.HandshakeInitiate2b4d`)

Proves registration-ID stores (`[sp+0x5b0]`, `[sp+0x5b4]`) and the `save_identity` poll sub-step
(`+0x1630..+0x1730`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4d

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  StackBelow Reaches regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit fdCredit fsEntries
  emp_sepConj sepConj_mono_right pure_sepConj_elim_left sepImp_intro ptsTo_append)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress PublicKey KeyPair IdentityKey ChainKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (lanon_003f00a79e91920624d59726495b7b90_51Atom)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word IdentityKeyAt ProtoSessionData
  SessionStructureOwn)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressRef CliAddressOwn PreKeyBundleData
  PreKeyBundleOwn DirOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (BoxedFuture32Ptr3Own identityStoreVtAtom
  saveIdentityFutVtAtom DynFutureVtableLoaded dirUpsert DirValidRead identitiesDirBytes
  evalPeerIdentity PollReadyBoolResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (boxed32Ptr3TraitSpec saveIdentitySpec
  saveIdentityPollSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeInitiateAtom hrm_ctx_initiate)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq pure_eq_emp ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_hrm_ctx)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (reaches_blr_call)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_u64 reaches_forget_boxed32Ptr3)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (initBuildSessionState InitiateLocals
  InitiateWakerSlots)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (regs_eq_of_fields simdCsEq_of_cs
  reaches_pers_extract reaches_clean_ctx cliAddressOwn_as_ref sepImp_mp_swap)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2a (vt_slot_save_identity)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4a (initPreRegSessionState
  preKeyBundleOwn_ids_reg_ik_lens)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4c (reaches_opt_drop_1708 reaches_reset_5c0_2x8
  reaches_reset_5f0_poll48 poll_uninit_splits poll_frame_bounds split_ptsTo_1608)

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

@[local simp] private theorem readSlice_zero_leBytes64_pair (a b : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl
@[local simp] private theorem word64OfBytesLE_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp
@[local simp] private theorem word64OfBytesLE_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp

/-! ## 1. Registration-ID & Local-Slot Lens Helpers -/

private theorem sessionStructure_set_regs_460_lens (block : BitVec 64 → Nat → SepProp)
    (spF : BitVec 64) (sd : ProtoSessionData) (remReg locReg : BitVec 32) :
    SessionStructureOwn block (spF + 0x460#64) .full sd ⊢
      ⌜(spF + 0x460#64).toNat + 344 ≤ 2 ^ 64⌝ ∗
      (ptsToU32 (spF + 0x5b0#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (spF + 0x5b4#64) .full sd.localRegistrationId) ∗
      ((ptsToU32 (spF + 0x5b0#64) .full remReg ∗ ptsToU32 (spF + 0x5b4#64) .full locReg) -∗
        SessionStructureOwn block (spF + 0x460#64) .full
          { sd with remoteRegistrationId := remReg, localRegistrationId := locReg }) := by
  have h5b0 : (spF + 0x460#64) + 0x150#64 = spF + 0x5b0#64 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h5b4 : (spF + 0x460#64) + 0x154#64 = spF + 0x5b4#64 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]
  dsimp only [SessionStructureOwn]; refine pure_sepConj_elim_left fun hbnd => ?_
  rw [pure_eq_emp hbnd, emp_sepConj, h5b0, h5b4]
  let Borrow := ptsToU32 (spF + 0x5b0#64) .full sd.remoteRegistrationId ∗
    ptsToU32 (spF + 0x5b4#64) .full sd.localRegistrationId
  refine Entails.trans (by dsimp only [Borrow]; sep_frame; exact Entails.rfl : _ ⊢ Borrow ∗ _)
    (sepConj_mono_right Borrow (sepImp_intro ?_))
  rw [emp_sepConj]; sep_perm

private theorem save_id_slots_unpack (pl : LinkPlacement)
    (spF remotePtr localPtr idPtr bundlePtr : BitVec 64) :
    (ptsTo (spF + 0xd0#64) .full (leBytes64 remotePtr ++ leBytes64 localPtr) ∗
      ptsTo (spF + 0xf0#64) .full (leBytes64 idPtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
      ptsTo (spF + 0x100#64) .full (leBytes64 bundlePtr ++ leBytes64 0#64) ∗
      ptsTo (spF + 0x118#64) .full (leBytes64 (spF + 0x1c7f#64) ++ leBytes64 (bundlePtr + 0x78#64))) ⊢
    (ptsToU64 (spF + 0xd0#64) .full remotePtr ∗
      ptsToU64 (spF + 0xd8#64) .full localPtr ∗
      ptsToU64 (spF + 0xf0#64) .full idPtr ∗
      ptsTo (spF + 0xf8#64) .full (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 bundlePtr) ∗
      ptsToU64 (spF + 0x108#64) .full 0#64 ∗
      ptsToU64 (spF + 0x118#64) .full (spF + 0x1c7f#64) ∗
      ptsToU64 (spF + 0x120#64) .full (bundlePtr + 0x78#64)) := by
  rw [← ptsToU64_pair_eq (spF + 0xd0#64) remotePtr localPtr,
    ← ptsToU64_pair_eq (spF + 0xf0#64) idPtr (pl.atomAddr identityStoreVtAtom.id),
    ← ptsToU64_pair_eq (spF + 0x100#64) bundlePtr 0#64,
    ← ptsToU64_pair_eq (spF + 0x118#64) (spF + 0x1c7f#64) (bundlePtr + 0x78#64),
    ← ptsToU64_pair_eq (spF + 0xf8#64) (pl.atomAddr identityStoreVtAtom.id) bundlePtr]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem save_id_slots_repack (pl : LinkPlacement)
    (spF remotePtr localPtr idPtr bundlePtr : BitVec 64) :
    (ptsToU64 (spF + 0xd0#64) .full remotePtr ∗
      ptsToU64 (spF + 0xd8#64) .full localPtr ∗
      ptsToU64 (spF + 0xf0#64) .full idPtr ∗
      ptsTo (spF + 0xf8#64) .full (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 bundlePtr) ∗
      ptsToU64 (spF + 0x108#64) .full 0#64 ∗
      ptsToU64 (spF + 0x118#64) .full (spF + 0x1c7f#64) ∗
      ptsToU64 (spF + 0x120#64) .full (bundlePtr + 0x78#64)) ⊢
    (ptsTo (spF + 0xd0#64) .full (leBytes64 remotePtr ++ leBytes64 localPtr) ∗
      ptsTo (spF + 0xf0#64) .full (leBytes64 idPtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
      ptsTo (spF + 0x100#64) .full (leBytes64 bundlePtr ++ leBytes64 0#64) ∗
      ptsTo (spF + 0x118#64) .full (leBytes64 (spF + 0x1c7f#64) ++ leBytes64 (bundlePtr + 0x78#64))) := by
  rw [← ptsToU64_pair_eq (spF + 0xd0#64) remotePtr localPtr,
    ← ptsToU64_pair_eq (spF + 0xf0#64) idPtr (pl.atomAddr identityStoreVtAtom.id),
    ← ptsToU64_pair_eq (spF + 0x100#64) bundlePtr 0#64,
    ← ptsToU64_pair_eq (spF + 0x118#64) (spF + 0x1c7f#64) (bundlePtr + 0x78#64),
    ← ptsToU64_pair_eq (spF + 0xf8#64) (pl.atomAddr identityStoreVtAtom.id) bundlePtr]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

/-! ## 2. Sub-Step 4-2 (`+0x1630..+0x1730`): Registration-ID Stores & `save_identity` Poll -/

set_option maxHeartbeats 400000 in
private theorem initiate_save_id_finish_1674_to_1730 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre P Rest : SepProp} {rb0 r2 : MachineRegs} {rem pa10 sa10 : Nat}
    {bChanged : Bool} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr idPtr bundlePtr futPtr : BitVec 64)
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
        ptsToU64 (spF + 0x5c0#64) .full futPtr ∗
        ptsToU64 (spF + 0x5c8#64) .full (pl.atomAddr saveIdentityFutVtAtom.id) ∗
        ptsToUninit (spF + 0x5d0#64) 8 ∗
        ptsToUninit (spF + 0x5f0#64) 0x1010 ∗
        PollReadyBoolResultOwn m.Block (spF + 0x1600#64) (some bChanged) ∗
        ptsToUninit (spF + 0x1630#64) 0x660 ∗
        BoxedFuture32Ptr3Own m.Block futPtr idPtr remotePtr (bundlePtr + 0x78#64) 1#8 ∗
        m.Heap pa10 sa10 ∗ Rest)
    (hok : ∀ (r13 : MachineRegs),
      let spF := rb0.sp - 7408#64
      r13.sp = spF → r13.x19 = sretPtr → r13.x20 = spF + 0x460#64 →
      r13.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r13 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1730#64)
        (ctx ∗ regsOwn r13 ∗ StackBelow spF rem ∗
          ptsToUninit (spF + 0x5c0#64) 24 ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
          m.Heap pa10 sa10 ∗ Rest) post) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1674#64) P post := by
  have hcode := hrm_ctx_initiate hctx; have hv_d := hpl.no_veneers handshakeInitiateAtom.id 0x1724
  have ⟨hspF_al, _, _⟩ := poll_frame_bounds hsp0 hf_le
  have _ := hcode; have _ := hv_d; have _ := hrem
  dsimp only at hpre; refine Reaches.mono_pre hpre ?_
  refine reaches_pers_extract hs.vt_save_identity ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  dsimp only [PollReadyBoolResultOwn]; sym_open_inv as ⟨tail39, _, hl39⟩
  let bFlag : BitVec 8 := if bChanged then 1#8 else 0#8
  let bs40 := [bFlag] ++ tail39
  have hl40 : bs40.length = 40 := by simp [bs40, hl39]
  have h1608_40 :
      (ptsToU8 (((rb0.sp - 7408#64) + 0x1600#64) + 8#64) .full bFlag ∗
        ptsTo (((rb0.sp - 7408#64) + 0x1600#64) + 9#64) .full tail39) =
      ptsTo ((rb0.sp - 7408#64) + 0x1608#64) .full bs40 := by
    have ha := (ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1608#64) (dq := .full)
      (bs1 := [bFlag]) (bs2 := tail39) (by simp only [List.length_singleton, hl39]; bv_omega)).symm
    dsimp only [ptsToU8, bs40]
    simpa only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] using ha
  sep_rw [Entails.of_eq h1608_40]
  sep_rw [Entails.of_eq (split_ptsTo_1608 (rb0.sp - 7408#64) hl40)]
  rw [regs_eq_of_fields r2
    { r2 with sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
              x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h19 := hx19) (h20 := hx20) (h29 := hx29) (hsp := hsp)]
  dsimp only [resultOkNeg2Word, ptsToU64]; sym_steps to 0x1708; sym_bind_regs rD0
  refine reaches_opt_drop_1708 (rb := rD0) (rem := rem) hctx hs.fut_drop_noop_ok hspF_al rfl
    (by rw [show rD0.sp = rb0.sp - 7408#64 from rfl]; sep_frame; exact Entails.rfl) fun rD1 hcsD1 => ?_
  rw [show rD0.sp = rb0.sp - 7408#64 from rfl]
  rw [regs_eq_of_fields rD1
    { rD1 with sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
               x22 := pl.atomAddr saveIdentityFutVtAtom.id, x23 := futPtr,
               x26 := 0xfffffffffffffffe#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h19 := hcsD1.x19_eq) (h20 := hcsD1.x20_eq) (h22 := hcsD1.x22_eq) (h23 := hcsD1.x23_eq)
    (h26 := hcsD1.x26_eq) (h29 := hcsD1.x29_eq) (hsp := hcsD1.sp_eq)]
  refine reaches_forget_boxed32Ptr3 futPtr idPtr remotePtr (bundlePtr + 0x78#64) 1#8
    (by sep_frame; exact Entails.rfl) fun hne_fut => ?_
  have _ := hne_fut; sym_steps to 0x1724
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_hrm_ctx m futPtr 32 pa10 sa10 hpl hs.runtimeCtx hm)
  have hcsF := ‹CalleeSavedPreserved _ _›
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_steps to 0x1730; sym_bind_regs r13
  refine reaches_reset_5c0_2x8 (rb0.sp - 7408#64)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_reset_5f0_poll48 (rb0.sp - 7408#64) hl40
    (by dsimp only [resultOkNeg2Word, ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre ?_
    (hok r13 rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_of_cs hsimd2 hcsD1) hcsF))
  sep_perm

set_option maxHeartbeats 400000 in
theorem initiate_save_id_1630_to_1730 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Keep : SepProp} {rb0 r12 : MachineRegs} {rem pa9 sa9 : Nat}
    {dqR dqB dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chIdPeers : DirChanges}
    {peerOpt : Option IdentityKey} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    (ctBs sendRk pqState : List (BitVec 8))
    (ourIk : IdentityKey) (basePub : PublicKey) (sendKp : KeyPair)
    (bundle : PreKeyBundleData) (ck sendCk : ChainKey) (localRegId : BitVec 32)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrn_len : rName.length ≤ 8180)
    (hpeers_cap : chIdPeers.length ≤ 64)
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeer : evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (hpa9 : 132608 + sops.pollPhys ≤ pa9) (hsa9 : 32 + sops.pollSlots ≤ sa9)
    (hsp : r12.sp = rb0.sp - 7408#64) (hx19 : r12.x19 = sretPtr)
    (hx20 : r12.x20 = (rb0.sp - 7408#64) + 0x460#64)
    (hx27 : r12.x27.truncate 32 = localRegId)
    (hx29 : r12.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r12)
    (hok : ∀ pa10 sa10 (r13 : MachineRegs),
      let spF := rb0.sp - 7408#64
      pa9 - (132608 + sops.pollPhys) ≤ pa10 → sa9 - (32 + sops.pollSlots) ≤ sa10 →
      r13.sp = spF → r13.x19 = sretPtr → r13.x20 = spF + 0x460#64 →
      r13.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r13 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1730#64)
        (ctx ∗ regsOwn r13 ∗ StackBelow spF rem ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionStructureOwn m.Block (spF + 0x460#64) .full
            (initBuildSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs localRegId) ∗
          ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗ ptsToUninit (spF + 0x5c0#64) 24 ∗
          InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          DirOwn m.Block (idPtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
            (dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize) ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa10 sa10 ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1630#64)
      (ctx ∗ regsOwn r12 ∗ StackBelow spF rem ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionStructureOwn m.Block (spF + 0x460#64) .full
          (initPreRegSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) ∗
        ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗
        ptsToU64 (spF + 0x5c0#64) .full (spF + 0x460#64) ∗ ptsToUninit (spF + 0x5c8#64) 16 ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block (idPtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa9 sa9 ∗ Keep) post := by
  have hcode := hrm_ctx_initiate hctx
  have ⟨hspF_al, h1600_al, h1600_48⟩ := poll_frame_bounds hsp0 hf_le
  have ⟨_, h5c8, h5f0⟩ := poll_uninit_splits (rb0.sp - 7408#64)
  have _ := hcode; dsimp only
  have hpa32 : mallocPhysCost 32 ≤ pa9 := Nat.le_trans (by decide : mallocPhysCost 32 ≤ 132608) (by omega)
  have hsa32 : mallocSlotsCost 32 ≤ sa9 := Nat.le_trans (by decide : mallocSlotsCost 32 ≤ 32) (by omega)
  refine reaches_pers_extract (vt_slot_save_identity hctx) ?_; sym_open_inv
  refine reaches_apply_sub
    (sessionStructure_set_regs_460_lens m.Block (rb0.sp - 7408#64)
      (initPreRegSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs)
      bundle.registrationId localRegId)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨h460_bnd⟩; have _ := h460_bnd
  refine reaches_apply_sub (preKeyBundleOwn_ids_reg_ik_lens m.Block bundlePtr dqB bundle)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨hbnd_bundle⟩; have _ := hbnd_bundle
  refine reaches_apply_sub (cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev)
    (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq h5c8]; sep_rw [Entails.of_eq h5f0]; dsimp only [InitiateLocals]
  refine reaches_apply_sub
    (save_id_slots_unpack pl (rb0.sp - 7408#64) remotePtr localPtr idPtr bundlePtr)
    (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields r12
    { r12 with sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64,
               x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h19 := hx19) (h20 := hx20) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x1654; sym_step; sym_bind_regs rCall1
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rCall1) (cap := rem)
    (nextPc := pl.atomAddr handshakeInitiateAtom.id + 0x1658#64)
    (hs.save_identity_ok idPtr remotePtr (bundlePtr + 0x78#64) pa9 sa9) hspF_al rfl
    (by dsimp [saveIdentitySpec, boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]
        rw [show rCall1.sp = rb0.sp - 7408#64 from rfl, pure_eq_emp ⟨rfl, rfl, rfl, hpa32, hsa32⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun r1 hcs1 => ?_
  rw [show rCall1.sp = rb0.sp - 7408#64 from rfl]
  dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt1⟩
  refine reaches_pers_extract hs.vt_save_identity ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  have hpack_sd :
      (ptsTo ((rb0.sp - 7408#64) + 0x5b0#64) .full (leBytes32 bundle.registrationId) ∗
        ptsTo ((rb0.sp - 7408#64) + 0x5b4#64) .full (leBytes32 (r12.x27.truncate 32)) ∗
        ((ptsToU32 ((rb0.sp - 7408#64) + 0x5b0#64) .full bundle.registrationId ∗
            ptsToU32 ((rb0.sp - 7408#64) + 0x5b4#64) .full localRegId) -∗
          SessionStructureOwn m.Block ((rb0.sp - 7408#64) + 0x460#64) .full
            (initBuildSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs localRegId))) ⊢
      SessionStructureOwn m.Block ((rb0.sp - 7408#64) + 0x460#64) .full
        (initBuildSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs localRegId) := by
    rw [hx27]; dsimp only [ptsToU32]
    exact Entails.trans (by rw [← Carbon.sepConj_assoc]; exact Entails.rfl) (sepImp_mp_swap _ _)
  refine reaches_apply_sub hpack_sd
    (by dsimp only [initPreRegSessionState]; sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields r1
    { r1 with sp := rb0.sp - 7408#64, x1 := pl.atomAddr saveIdentityFutVtAtom.id,
              x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h1 := hvt1) (h19 := hcs1.x19_eq) (h20 := hcs1.x20_eq) (h29 := hcs1.x29_eq) (hsp := hcs1.sp_eq)]
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x5c0#64) _ (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x1670; sym_step; sym_bind_regs rCall2
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  have hpaP : sops.pollPhys ≤ pa9 - mallocPhysCost 32 := by
    have : mallocPhysCost 32 = 132608 := by decide
    omega
  have hsaP : sops.pollSlots ≤ sa9 - mallocSlotsCost 32 := by
    have : mallocSlotsCost 32 = 32 := by decide
    omega
  refine reaches_blr_call (rb := rCall2) (cap := rem)
    (nextPc := pl.atomAddr handshakeInitiateAtom.id + 0x1674#64)
    (hs.poll_save_identity_ok ((rb0.sp - 7408#64) + 0x1600#64) r1.x0 idPtr remotePtr
      (bundlePtr + 0x78#64) dqR dqB dqFs entries chIdPeers rName rDev bundle.identityKey
      (pa9 - mallocPhysCost 32) (sa9 - mallocSlotsCost 32))
    hspF_al rfl (by dsimp [saveIdentityPollSpec]; omega)
    (by dsimp only [saveIdentityPollSpec]
        rw [show rCall2.sp = rb0.sp - 7408#64 from rfl,
          pure_eq_emp ⟨rfl, rfl, h1600_al, h1600_48, hid_80, hrn_len, hpeers_cap, hv_peers, hpaP, hsaP⟩,
          emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun r2 hcs2 => ?_
  rw [show rCall2.sp = rb0.sp - 7408#64 from rfl]
  dsimp only [saveIdentityPollSpec]; rw [hpeer]; dsimp only
  sym_open_inv as ⟨pa10, sa10, hpa10, hsa10⟩
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_apply_sub
    (save_id_slots_repack pl (rb0.sp - 7408#64) remotePtr localPtr idPtr bundlePtr)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (sepImp_mp_swap (CliAddressRef m.Block remotePtr dqR rName rDev)
      (CliAddressOwn m.Block remotePtr dqR rName rDev))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (sepImp_mp_swap
      (ptsToU32 (bundlePtr + 0x38#64) dqB bundle.signedPreKeyId ∗
        ptsToU32 (bundlePtr + 0x68#64) dqB bundle.kyberPreKeyId ∗
        IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey ∗
        ptsToU32 (bundlePtr + 0x98#64) dqB bundle.registrationId)
      (PreKeyBundleOwn m.Block bundlePtr dqB bundle))
    (by sep_frame; exact Entails.rfl) ?_
  have hpa10_out : pa9 - (132608 + sops.pollPhys) ≤ pa10 := by
    have : mallocPhysCost 32 = 132608 := by decide
    omega
  have hsa10_out : sa9 - (32 + sops.pollSlots) ≤ sa10 := by
    have : mallocSlotsCost 32 = 32 := by decide
    omega
  refine initiate_save_id_finish_1674_to_1730 (rb0 := rb0) (r2 := r2) (rem := rem) (pa10 := pa10) (sa10 := sa10)
    sretPtr remotePtr idPtr bundlePtr r1.x0 hpl hctx hm hs hsp0 hf_le (by omega)
    hcs2.sp_eq hcs2.x19_eq hcs2.x20_eq hcs2.x29_eq (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs1) hcs2)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
    fun r13 hsp13 h19_13 h20_13 h29_13 hsimd13 => ?_
  refine Reaches.mono_pre ?_ (hok pa10 sa10 r13 hpa10_out hsa10_out hsp13 h19_13 h20_13 h29_13 hsimd13)
  dsimp only [InitiateLocals]; sep_perm

end LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4d
