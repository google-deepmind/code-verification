/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Cli.HandshakeDrops3
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `libsignal_cli_handshake::initiate` Step 4b Epilogues (`+0x180c..+0x18bc`, `+0x184c`) (`Cli.HandshakeInitiate2b4b`)

Proves the shared `+0x184c` error epilogue (`[sp + 0x5b9]` live vs dropped `SessionStructureOwn`)
and the `+0x180c..+0x18bc` success cleanup (`kpkClone` deallocation, `SessionRecordRawOwn` drop
loop, `resultOkNeg2Word`, and `initiate_epilogue_350`) for `libsignal_cli_handshake::initiate` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved CodeAtomLoaded
  StackBelow Reaches ReachesAt emp regsOwn ptsTo ptsToU8 ptsToU64 ptsToUninit emp_sepConj
  sepConj_emp sepConj_assoc sepConj_mono_left sepExists_intro ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word RustVecU8Own
  RustVecVecU8Own RustVecU8SliceOwn ProtoSessionData SessionStructureOwn OptSessionStructureOwn
  SessionRecordRawOwn)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSessionStructureSpec_frameX16
  dropGlueSessionStructureSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PreKeyBundleData PollReadyUnitResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeInitiateAtom hrm_ctx_initiate)
open LibsignalBinary.Proofs.Cli.HandshakeDrops3 (handshake_drop_glue_session_structure_hrm_ok)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq simdCsEq_upd simdCsEq_step pure_eq_emp
  ptsToU64_pair_eq ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_hrm_ctx reaches_bind_framed
  reaches_forget_vecHdr24 reaches_forget_vec_data reaches_merge_uninit ofNat64_sub_one)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (SavedRegs96)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_u64
  reaches_forget_u8)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub sessionStructure_peek_cap)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (InitiateLocals InitiateWakerSlots
  initiate_epilogue_350 mul24_bv_eq ss_cap_ne_neg1)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (regs_eq_of_fields simdCsEq_of_cs
  reaches_clean_ctx sepImp_mp_swap)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2a (reaches_forget_paramsStack_298
  initiate_err_12d4)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4a (InitiateParams45a initiateParams45a_to_75c)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30

@[local simp]
private theorem readSlice_zero_leBytes64_pair (a b : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl

@[local simp]
private theorem word64OfBytesLE_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp

@[local simp]
private theorem word64OfBytesLE_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp

/-! ## 1. Shared `+0x184c` Error Cleanup (`initiate_err_184c_live` & `initiate_err_184c_dropped`) -/

private theorem merge_460_slots (spF : BitVec 64) :
    ptsToUninit (spF + 0x460#64) 0x178 =
      (ptsToUninit (spF + 0x460#64) 344 ∗ ptsToUninit (spF + 0x5b8#64) 1 ∗
        ptsToUninit (spF + 0x5b9#64) 1 ∗ ptsToUninit (spF + 0x5ba#64) 6 ∗
        ptsToUninit (spF + 0x5c0#64) 24) := by
  rw [ptsToUninit_add (m := 344) (n := 32) (by decide), show (spF + 0x460#64) + 344#64 = spF + 0x5b8#64 by bv_omega,
    ptsToUninit_add (addr := spF + 0x5b8#64) (m := 1) (n := 31) (by decide), show (spF + 0x5b8#64) + 1#64 = spF + 0x5b9#64 by bv_omega,
    ptsToUninit_add (addr := spF + 0x5b9#64) (m := 1) (n := 30) (by decide), show (spF + 0x5b9#64) + 1#64 = spF + 0x5ba#64 by bv_omega,
    ptsToUninit_add (addr := spF + 0x5ba#64) (m := 6) (n := 24) (by decide), show (spF + 0x5ba#64) + 6#64 = spF + 0x5c0#64 by bv_omega]

set_option maxHeartbeats 400000 in
theorem initiate_err_184c_live {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) (sd : ProtoSessionData)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 7408#64) + 0x460#64)
    (hx26_ne3 : rb.x26 ≠ (-3#64 : BitVec 64)) (hsimd : SimdCsEq rb0 rb)
    (hwand : (ptsToU64 sretPtr .full rb.x26 ∗ ptsTo (sretPtr + 8#64) .full
      (leBytes64 rb.x27 ++ leBytes64 rb.x25 ++ leBytes64 rb.x28 ++
        leBytes64 rb.x24 ++ leBytes64 rb.x21)) ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x184c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        SessionStructureOwn m.Block (spF + 0x460#64) .full sd ∗
        ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 1#8 ∗
        ptsToUninit (spF + 0x5ba#64) 6 ∗ ptsToUninit (spF + 0x5c0#64) 24 ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hrm_ctx_initiate hctx; have hv_d := hpl.no_veneers handshakeInitiateAtom.id 0x1858
  have _ := hcode; have _ := hv_d; dsimp only
  rw [regs_eq_of_fields rb
    { rb with sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x460#64 }
    (h19 := hx19) (h20 := hx20) (hsp := hsp)]
  sym_steps to 0x1858
  sym_call (handshake_drop_glue_session_structure_hrm_ok m ((rb0.sp - 7408#64) + 0x460#64)
    sd pa sa hpl hctx hs.runtimeCtx hm)
  have hcsD := ‹CalleeSavedPreserved _ _›
  sym_steps to 0x12d4; sym_bind_regs r1
  refine reaches_forget_u8 ((rb0.sp - 7408#64) + 0x5b9#64) 1#8 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (Entails.of_eq (merge_460_slots (rb0.sp - 7408#64)).symm)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (initiateParams45a_to_75c m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS)
    (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre ?_
    (initiate_err_12d4 (rb := r1) (Frame := Frame) sretPtr remotePtr localPtr sessPtr idPtr
      bundlePtr kpkClonePtr ourIk ourIdSk baseKp bundle selfS prev curr hpl hctx hm hs hsp0 hf_le
      hrem hsret_al hsret_48 hkpk_len rfl rfl hx26_ne3 (simdCsEq_of_cs hsimd hcsD) hwand)
  sep_perm

set_option maxHeartbeats 400000 in
theorem initiate_err_184c_dropped {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr)
    (hx26_ne3 : rb.x26 ≠ (-3#64 : BitVec 64)) (hsimd : SimdCsEq rb0 rb)
    (hwand : (ptsToU64 sretPtr .full rb.x26 ∗ ptsTo (sretPtr + 8#64) .full
      (leBytes64 rb.x27 ++ leBytes64 rb.x25 ++ leBytes64 rb.x28 ++
        leBytes64 rb.x24 ++ leBytes64 rb.x21)) ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x184c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        ptsToUninit (spF + 0x460#64) 344 ∗
        ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 0#8 ∗
        ptsToUninit (spF + 0x5ba#64) 6 ∗ ptsToUninit (spF + 0x5c0#64) 24 ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hrm_ctx_initiate hctx; have _ := hcode; dsimp only
  rw [regs_eq_of_fields rb { rb with sp := rb0.sp - 7408#64, x19 := sretPtr } (h19 := hx19) (hsp := hsp)]
  sym_steps to 0x12d4; sym_bind_regs r1
  refine reaches_forget_u8 ((rb0.sp - 7408#64) + 0x5b9#64) 0#8 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (Entails.of_eq (merge_460_slots (rb0.sp - 7408#64)).symm)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (initiateParams45a_to_75c m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS)
    (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre ?_
    (initiate_err_12d4 (rb := r1) (Frame := Frame) sretPtr remotePtr localPtr sessPtr idPtr
      bundlePtr kpkClonePtr ourIk ourIdSk baseKp bundle selfS prev curr hpl hctx hm hs hsp0 hf_le
      hrem hsret_al hsret_48 hkpk_len rfl rfl hx26_ne3
      (by obtain ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩ := hsimd
          exact ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩) hwand)
  sep_perm

/-! ## 2. `RustVecU8SliceOwn` Deallocation Loop (`+0x1860..+0x189c`) -/

private theorem hs_drop_one_elem_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {spF elemPtr : BitVec 64} {v : List (BitVec 8)}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hspF : spF.toNat % 16 = 0) (hrem : m.freeStackNeed ≤ rem)
    (helem : elemPtr.toNat + 24 ≤ 2 ^ 64)
    (hsp : rb.sp = spF) (hx22 : rb.x22 = elemPtr + 8#64) (hsimd : SimdCsEq rb0 rb) :
    ReachesAt onExit (pl.atomAddr handshakeInitiateAtom.id + 0x186c#64)
      (pl.atomAddr handshakeInitiateAtom.id + 0x1860#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ RustVecU8Own m.Block elemPtr .full v ∗ m.Heap pa sa)
      (∃ₛ r : MachineRegs,
        ⌜r.sp = spF ∧ r.x19 = rb.x19 ∧ r.x20 = rb.x20 ∧ r.x21 = rb.x21 ∧
          r.x22 = elemPtr + 8#64 ∧ r.x23 = rb.x23 ∧ r.x24 = rb.x24 ∧
          r.x25 = rb.x25 ∧ r.x26 = rb.x26 ∧ r.x27 = rb.x27 ∧
          r.x28 = rb.x28 ∧ r.x29 = rb.x29 ∧ SimdCsEq rb0 r⌝ ∗
        regsOwn r ∗ StackBelow spF rem ∗ ptsToUninit elemPtr 24 ∗ m.Heap pa sa) := by
  have hcode : ctx ⊢ CodeAtomLoaded handshakeInitiateAtom pl := hrm_ctx_initiate hctx
  have hven := hpl.no_veneers handshakeInitiateAtom.id 0x187c
  have _ := hcode; have _ := hspF; have _ := hrem; have _ := helem; have _ := hven
  unfold ReachesAt
  have hr : rb = { rb with sp := spF, x22 := elemPtr + 8#64 } := by
    cases rb; dsimp only at hsp hx22 ⊢; rw [hsp, hx22]
  rw [hr]; dsimp only [RustVecU8Own]
  sym_open_inv as ⟨eCap, eBuf, _, heLe, he63, heNe, heBnd⟩; have _ := heBnd
  sym_steps to 0x1870; sym_branch he0
  · have hc0 : eCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp he0
    subst hc0; simp only [↓reduceIte]
    refine reaches_forget_vecHdr24 elemPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rOut; sym_pack_post [rOut]
  · have hc_ne : eCap ≠ 0 := fun h0 => by subst h0; simp at he0
    simp only [hc_ne, ↓reduceIte]; have _ := heNe
    refine reaches_forget_vec_data eBuf eCap v heLe (by omega) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x187c
    sym_call (dealloc_no_refund_in_hrm_ctx m eBuf eCap pa sa hpl hrt hm)
    have hcs := ‹CalleeSavedPreserved _ _›
    sym_steps to 0x1860
    refine reaches_forget_vecHdr24 elemPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rOut; sym_pack_post [rOut]
    exact simdCsEq_upd (simdCsEq_step (simdCsEq_upd hsimd rfl) hcs) rfl

private theorem hs_drop_prev_elems_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rb0 : MachineRegs} {rem pa sa : Nat} (spF : BitVec 64)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hspF : spF.toNat % 16 = 0) (hrem : m.freeStackNeed ≤ rem) :
    ∀ (rest : List (List (BitVec 8))) (v : List (BitVec 8)) (elemPtr : BitVec 64) (rb : MachineRegs),
      elemPtr.toNat + 24 * (rest.length + 1) ≤ 2 ^ 64 →
      rest.length + 1 < 2 ^ 63 →
      rb.sp = spF → rb.x22 = elemPtr + 8#64 →
      rb.x21 = BitVec.ofNat 64 (rest.length + 1) →
      SimdCsEq rb0 rb →
      ReachesAt onExit (pl.atomAddr handshakeInitiateAtom.id + 0x186c#64)
        (pl.atomAddr handshakeInitiateAtom.id + 0x189c#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
          RustVecU8SliceOwn m.Block elemPtr .full (v :: rest) ∗ m.Heap pa sa)
        (∃ₛ r : MachineRegs,
          ⌜r.sp = spF ∧ r.x19 = rb.x19 ∧ r.x20 = rb.x20 ∧ r.x23 = rb.x23 ∧
            r.x24 = rb.x24 ∧ r.x25 = rb.x25 ∧ r.x26 = rb.x26 ∧ r.x27 = rb.x27 ∧
            r.x28 = rb.x28 ∧ r.x29 = rb.x29 ∧ SimdCsEq rb0 r⌝ ∗
          regsOwn r ∗ StackBelow spF rem ∗
          ptsToUninit elemPtr (24 * (rest.length + 1)) ∗ m.Heap pa sa)
  | [], v, elemPtr, rb, hbnd, _, hsp, hx22, hx21, hsimd => by
    have hcode : ctx ⊢ CodeAtomLoaded handshakeInitiateAtom pl := hrm_ctx_initiate hctx
    have _ := hcode; unfold ReachesAt; dsimp only [RustVecU8SliceOwn]
    simp only [List.length_nil, Nat.zero_add, Nat.mul_one, sepConj_emp] at hbnd hx21 ⊢
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (hs_drop_one_elem_ok hpl hctx hrt hm hspF hrem hbnd hsp hx22 hsimd) ?_
    sym_open_inv as ⟨r1, hsp1, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hsimd1⟩
    have hr1 : r1 = { r1 with sp := spF, x21 := 1#64, x22 := elemPtr + 8#64 } := by
      cases r1; dsimp only at hsp1 h21 hx21 h22 ⊢; rw [hsp1, h21, hx21, h22]
    rw [hr1]; sym_steps to 0x189c; sym_bind_regs rOut
    have hsimdOut : SimdCsEq rb0 rOut := simdCsEq_upd hsimd1 rfl
    sym_pack_post [rOut]
  | v2 :: rest2, v, elemPtr, rb, hbnd, hlt, hsp, hx22, hx21, hsimd => by
    have hcode : ctx ⊢ CodeAtomLoaded handshakeInitiateAtom pl := hrm_ctx_initiate hctx
    have _ := hcode; unfold ReachesAt; dsimp only [RustVecU8SliceOwn]
    have hbnd1 : elemPtr.toNat + 24 ≤ 2 ^ 64 := by simp only [List.length_cons] at hbnd; omega
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (hs_drop_one_elem_ok hpl hctx hrt hm hspF hrem hbnd1 hsp hx22 hsimd) ?_
    sym_open_inv as ⟨r1, hsp1, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hsimd1⟩
    have hr1 : r1 = ({ r1 with sp := spF, x21 := BitVec.ofNat 64 ((v2 :: rest2).length + 1), x22 := elemPtr + 8#64 }) := by
      cases r1; dsimp only at hsp1 h21 hx21 h22 ⊢; rw [hsp1, h21, hx21, h22]
    rw [hr1]; sym_steps to 0x1868; sym_branch hbeq
    · exfalso
      have heq := congrArg BitVec.toNat (beq_iff_eq.mp hbeq)
      simp only [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by simp only [List.length_cons] at hlt; omega : rest2.length + 1 + 1 < 2 ^ 64)] at heq
      change rest2.length + 1 + 1 = 1 at heq; omega
    · sym_bind_regs rMid
      have hbnd_rest : (elemPtr + 24#64).toNat + 24 * (rest2.length + 1) ≤ 2 ^ 64 := by
        simp only [List.length_cons] at hbnd
        have hadd : (elemPtr + 24#64).toNat = elemPtr.toNat + 24 := by
          rw [BitVec.toNat_add]; change (elemPtr.toNat + 24) % 2 ^ 64 = elemPtr.toNat + 24
          exact Nat.mod_eq_of_lt (by omega)
        omega
      have hlt_rest : rest2.length + 1 < 2 ^ 63 := by simp only [List.length_cons] at hlt; omega
      have hx22_mid : rMid.x22 = (elemPtr + 24#64) + 8#64 := by dsimp only [rMid]; bv_omega
      have hx21_mid : rMid.x21 = BitVec.ofNat 64 (rest2.length + 1) := by
        dsimp only [rMid]
        exact ofNat64_sub_one (n := rest2.length + 1 + 1) (by omega)
          (by simp only [List.length_cons] at hlt; omega)
      refine reaches_bind_framed (by dsimp only [RustVecU8SliceOwn]; sep_frame; exact Entails.rfl)
        (hs_drop_prev_elems_ok spF hpl hctx hrt hm hspF hrem rest2 v2 (elemPtr + 24#64) rMid
          hbnd_rest hlt_rest rfl hx22_mid hx21_mid (simdCsEq_upd hsimd1 rfl)) ?_
      sym_open_inv as ⟨r2, hsp2, h19_2, h20_2, h23_2, h24_2, h25_2, h26_2, h27_2, h28_2, h29_2, hsimd2⟩
      refine reaches_merge_uninit elemPtr 24 (24 * (rest2.length + 1))
        (by simp only [List.length_cons] at hbnd; omega) (by sep_frame; exact Entails.rfl) ?_
      rw [show 24 + 24 * (rest2.length + 1) = 24 * ((v2 :: rest2).length + 1) by
        simp only [List.length_cons]; omega]
      have h19' : r2.x19 = rb.x19 := h19_2.trans h19
      have h20' : r2.x20 = rb.x20 := h20_2.trans h20
      have h23' : r2.x23 = rb.x23 := h23_2.trans h23
      have h24' : r2.x24 = rb.x24 := h24_2.trans h24
      have h25' : r2.x25 = rb.x25 := h25_2.trans h25
      have h26' : r2.x26 = rb.x26 := h26_2.trans h26
      have h27' : r2.x27 = rb.x27 := h27_2.trans h27
      have h28' : r2.x28 = rb.x28 := h28_2.trans h28
      have h29' : r2.x29 = rb.x29 := h29_2.trans h29
      sym_pack_post [r2]

/-! ## 3. Success Cleanup (`+0x180c..+0x18bc`): `initiate_ok_180c_to_ret` -/

set_option maxHeartbeats 400000 in
private theorem ok_1824_curr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rb0 rb : MachineRegs} {rem pa sa : Nat}
    (sretPtr : BitVec 64) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr) (hsimd : SimdCsEq rb0 rb) :
    let spF := rb0.sp - 7408#64
    ReachesAt onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1824#64)
      (pl.atomAddr handshakeInitiateAtom.id + 0x183c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
        OptSessionStructureOwn m.Block (spF + 0x140#64) .full curr ∗ m.Heap pa sa)
      (∃ₛ r1 : MachineRegs,
        ⌜r1.sp = spF ∧ r1.x19 = sretPtr ∧ SimdCsEq rb0 r1⌝ ∗
        regsOwn r1 ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x140#64) 344 ∗ m.Heap pa sa) := by
  have hcode := hrm_ctx_initiate hctx; have hv_ss := hpl.no_veneers handshakeInitiateAtom.id 0x1838
  have _ := hcode; have _ := hv_ss; have _ := hsp0; have _ := hf_le; have _ := hrem
  dsimp only; unfold ReachesAt
  rw [regs_eq_of_fields rb { rb with sp := rb0.sp - 7408#64, x19 := sretPtr } (h19 := hx19) (hsp := hsp)]
  cases curr with
  | none =>
    dsimp only [OptSessionStructureOwn]; sym_open_inv as ⟨tail336, _, hl336⟩
    sym_steps to 0x183c
    refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x140#64) vecNoneNicheWord (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x148#64) 336 hl336 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x140#64) 8 336 (by decide)
      (by rw [show ((rb0.sp - 7408#64) + 0x140#64) + 8#64 = (rb0.sp - 7408#64) + 0x148#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    sym_bind_regs r1; sym_pack_post [r1]
  | some sd =>
    dsimp only [OptSessionStructureOwn]
    refine reaches_apply_sub (sessionStructure_peek_cap (block := m.Block) ((rb0.sp - 7408#64) + 0x140#64) sd)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨ssCap, ssRest, hss63⟩
    sym_steps to 0x182c; sym_branch heq1
    · exact False.elim (ss_cap_ne_neg1 hss63 (beq_iff_eq.mp heq1))
    · have hrest :
          (ptsToU64 ((rb0.sp - 7408#64) + 0x140#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest ∗
            ((ptsToU64 ((rb0.sp - 7408#64) + 0x140#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest) -∗
              SessionStructureOwn m.Block ((rb0.sp - 7408#64) + 0x140#64) .full sd)) ⊢
          SessionStructureOwn m.Block ((rb0.sp - 7408#64) + 0x140#64) .full sd :=
        Entails.trans (by rw [← sepConj_assoc]; exact Entails.rfl) (sepImp_mp_swap _ _)
      refine reaches_apply_sub hrest (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x1838
      sym_call (handshake_drop_glue_session_structure_hrm_ok m ((rb0.sp - 7408#64) + 0x140#64)
        sd pa sa hpl hctx hrt hm)
      have hcsS := ‹CalleeSavedPreserved _ _›
      sym_bind_regs r1; sym_pack_post [r1]; exact simdCsEq_of_cs hsimd hcsS

set_option maxHeartbeats 400000 in
private theorem ok_183c_prev {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rb0 r1 : MachineRegs} {rem pa sa pCap : Nat}
    (sretPtr pBuf : BitVec 64) (prev : List (List (BitVec 8)))
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hpLe : prev.length ≤ pCap) (hp63 : pCap < 2 ^ 63) (hpBnd : pBuf.toNat + 24 * pCap ≤ 2 ^ 64)
    (hsp1 : r1.sp = rb0.sp - 7408#64) (h19_1 : r1.x19 = sretPtr) (hsimd1 : SimdCsEq rb0 r1) :
    let spF := rb0.sp - 7408#64
    ReachesAt onExit (pl.atomAddr handshakeInitiateAtom.id + 0x183c#64)
      (pl.atomAddr handshakeInitiateAtom.id + 0x189c#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗
        ptsToU64 ((spF + 0x128#64) + 8#64) .full pBuf ∗
        ptsToU64 ((spF + 0x128#64) + 16#64) .full (BitVec.ofNat 64 prev.length) ∗
        (if pCap = 0 then emp else RustVecU8SliceOwn m.Block pBuf .full prev ∗
          (ptsToUninit (pBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length)) ∗
            m.Block pBuf (24 * pCap))) ∗ m.Heap pa sa)
      (∃ₛ r2 : MachineRegs,
        ⌜r2.sp = spF ∧ r2.x19 = sretPtr ∧ r2.x20 = pBuf ∧ SimdCsEq rb0 r2⌝ ∗
        regsOwn r2 ∗ StackBelow spF rem ∗
        ptsToU64 ((spF + 0x128#64) + 8#64) .full pBuf ∗
        ptsToU64 ((spF + 0x128#64) + 16#64) .full (BitVec.ofNat 64 prev.length) ∗
        (if pCap = 0 then emp else ptsToUninit pBuf (24 * pCap) ∗ m.Block pBuf (24 * pCap)) ∗
        m.Heap pa sa) := by
  have hcode := hrm_ctx_initiate hctx; have _ := hcode; have _ := hsp0; have _ := hf_le
  dsimp only; have hspF_al : (rb0.sp - 7408#64).toNat % 16 = 0 := by bv_omega
  unfold ReachesAt
  rw [regs_eq_of_fields r1 { r1 with sp := rb0.sp - 7408#64, x19 := sretPtr } (h19 := h19_1) (hsp := hsp1)]
  have hp16 : (ptsToU64 (((rb0.sp - 7408#64) + 0x128#64) + 8#64) .full pBuf ∗
      ptsToU64 (((rb0.sp - 7408#64) + 0x128#64) + 16#64) .full (BitVec.ofNat 64 prev.length)) =
      ptsTo ((rb0.sp - 7408#64) + 0x130#64) .full (leBytes64 pBuf ++ leBytes64 (BitVec.ofNat 64 prev.length)) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      ptsToU64_pair_eq ((rb0.sp - 7408#64) + 0x130#64) pBuf (BitVec.ofNat 64 prev.length)
  sep_rw [Entails.of_eq hp16]
  cases prev with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, RustVecU8SliceOwn, emp_sepConj, BitVec.add_zero]
    sym_steps to 0x189c
    sep_rw [Entails.of_eq hp16.symm]; sym_bind_regs r2; sym_pack_post [r2]
  | cons v0 rest =>
    have hne0 : pCap ≠ 0 := by simp only [List.length_cons] at hpLe; omega
    simp only [hne0, ↓reduceIte]
    have hlen_ne : BitVec.ofNat 64 (v0 :: rest).length ≠ 0#64 := by
      intro heq; have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; simp at ht
    sym_steps to 0x1840; sym_branch hz
    · exact False.elim (hlen_ne (beq_iff_eq.mp hz))
    · sym_steps to 0x186c; sym_bind_regs rLoop
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (hs_drop_prev_elems_ok (rb0 := rb0) (pa := pa) (sa := sa) (rb0.sp - 7408#64)
          hpl hctx hrt hm hspF_al (by omega) rest v0 pBuf rLoop
          (by simp only [List.length_cons] at hpLe; omega)
          (by simp only [List.length_cons] at hpLe; omega)
          rfl rfl (by dsimp only [rLoop, List.length_cons])
          (by obtain ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩ := hsimd1
              exact ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩)) ?_
      sym_open_inv as ⟨r2, hsp2, h19_2, h20_2, _, _, _, _, _, _, _, hsimd2⟩
      refine reaches_merge_uninit pBuf (24 * (rest.length + 1)) (24 * (pCap - (v0 :: rest).length))
        (by simp only [List.length_cons] at hpLe ⊢; omega)
        (by simp only [List.length_cons]; sep_frame; exact Entails.rfl) ?_
      rw [show 24 * (rest.length + 1) + 24 * (pCap - (v0 :: rest).length) = 24 * pCap by
        simp only [List.length_cons] at hpLe ⊢; omega]
      sep_rw [Entails.of_eq hp16.symm]; sym_pack_post [r2]

set_option maxHeartbeats 400000 in
theorem initiate_ok_180c_to_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr) (hsimd : SimdCsEq rb0 rb)
    (hwand : PollReadyUnitResultOwn m.Block sretPtr true ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x180c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        ptsToUninit (spF + 0x460#64) 344 ∗
        ptsToUninit (spF + 0x5b8#64) 1 ∗ ptsToU8 (spF + 0x5b9#64) .full 0#8 ∗
        ptsToUninit (spF + 0x5ba#64) 6 ∗ ptsToUninit (spF + 0x5c0#64) 24 ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hrm_ctx_initiate hctx
  have hv_kpk := hpl.no_veneers handshakeInitiateAtom.id 0x1820
  have hv_df := hpl.no_veneers handshakeInitiateAtom.id 0x18b4
  have _ := hcode; have _ := hv_kpk; have _ := hv_df; dsimp only
  dsimp only [InitiateParams45a]; sym_open_inv as ⟨hkpk_ne, hkpk_bnd⟩
  have _ := hkpk_ne; have _ := hkpk_bnd
  refine reaches_forget_ptsTo_len kpkClonePtr 1568 hkpk_len (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields rb { rb with sp := rb0.sp - 7408#64, x19 := sretPtr } (h19 := hx19) (hsp := hsp)]
  sym_steps to 0x1820
  sym_call (dealloc_no_refund_in_hrm_ctx m kpkClonePtr 1568 pa sa hpl hs.runtimeCtx hm)
  have hcsKpk := ‹CalleeSavedPreserved _ _›
  refine reaches_forget_u8 ((rb0.sp - 7408#64) + 0x5b9#64) 0#8
    (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (Entails.of_eq (merge_460_slots (rb0.sp - 7408#64)).symm)
    (by sep_frame; exact Entails.rfl) ?_
  have hm_45a : ptsToUninit ((rb0.sp - 7408#64) + 0x45a#64) 0x17e =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x45a#64) 6 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x460#64) 0x178) := by
    rw [ptsToUninit_add (m := 6) (n := 0x178) (by decide),
      show ((rb0.sp - 7408#64) + 0x45a#64) + 6#64 = (rb0.sp - 7408#64) + 0x460#64 by bv_omega]
  refine reaches_apply_sub (Entails.of_eq hm_45a.symm) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_paramsStack_298 (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS
    (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rK
  dsimp only [SessionRecordRawOwn]; sym_open_inv as ⟨_⟩
  rw [show ((rb0.sp - 7408#64) + 0x128#64) + 0x18#64 = (rb0.sp - 7408#64) + 0x140#64 by bv_omega]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (ok_1824_curr (rb0 := rb0) (rb := rK) (rem := rem) (pa := pa) (sa := sa) sretPtr curr
      hpl hctx hs.runtimeCtx hm hsp0 hf_le hrem rfl rfl (simdCsEq_of_cs hsimd hcsKpk)) ?_
  sym_open_inv as ⟨r1, hsp1, h19_1, hsimd1⟩
  dsimp only [RustVecVecU8Own]; simp only [↓reduceIte]
  sym_open_inv as ⟨pCap, pBuf, _, hpLe, hp63, _, hpNe, _, hpBnd⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (ok_183c_prev (rb0 := rb0) (r1 := r1) (rem := rem) (pa := pa) (sa := sa) (pCap := pCap)
      sretPtr pBuf prev hpl hctx hs.runtimeCtx hm hsp0 hf_le hrem hpLe hp63 hpBnd hsp1 h19_1 hsimd1) ?_
  sym_open_inv as ⟨r2, hsp2, h19_2, h20_2, hsimd2⟩
  rw [regs_eq_of_fields r2 { r2 with sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := pBuf }
    (h19 := h19_2) (h20 := h20_2) (hsp := hsp2)]
  have hpack_ok : ∀ (a b c d e : BitVec 64),
      (ptsToU64 sretPtr .full resultOkNeg2Word ∗
        ptsTo (sretPtr + 8#64) .full (leBytes64 a ++ leBytes64 b ++ leBytes64 c ++ leBytes64 d ++ leBytes64 e)) ∗
        m.Heap pa sa ∗ Frame ⊢ Out := by
    intro a b c d e
    have hunit :
        ptsToU64 sretPtr .full resultOkNeg2Word ∗
          ptsTo (sretPtr + 8#64) .full (leBytes64 a ++ leBytes64 b ++ leBytes64 c ++ leBytes64 d ++ leBytes64 e) ⊢
        PollReadyUnitResultOwn m.Block sretPtr true := by
      dsimp only [PollReadyUnitResultOwn]; simp only [↓reduceIte]
      refine Entails.trans ?_ (sepExists_intro _ (leBytes64 a ++ leBytes64 b ++ leBytes64 c ++ leBytes64 d ++ leBytes64 e))
      rw [pure_eq_emp ⟨hsret_48, by simp⟩, emp_sepConj]; exact Entails.rfl
    exact Entails.trans (sepConj_mono_left _ hunit) hwand
  sym_steps to 0x18a0; sym_branch hc0
  · have hp0 : pCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mp hc0)
    subst hp0; simp only [↓reduceIte, emp_sepConj]
    sym_steps to 0x350
    refine reaches_forget_vecHdr24 ((rb0.sp - 7408#64) + 0x128#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x128#64) 24 344 (by decide)
      (by rw [show ((rb0.sp - 7408#64) + 0x128#64) + 24#64 = (rb0.sp - 7408#64) + 0x140#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x128#64) 368 0x340 (by decide)
      (by rw [show ((rb0.sp - 7408#64) + 0x128#64) + 368#64 = (rb0.sp - 7408#64) + 0x298#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rE
    refine Reaches.mono_pre ?_
      (initiate_epilogue_350 (rb := rE) (remotePtr := remotePtr) (localPtr := localPtr)
        (sessPtr := sessPtr) (idPtr := idPtr) (bundlePtr := bundlePtr)
        (Frame := m.Heap pa sa ∗ Frame) hctx hsp0 hf_le hsret_al hsret_48 rfl rfl
        (by obtain ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩ := hsimd2
            exact ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩)
        (hpack_ok rE.x27 rE.x25 rE.x28 rE.x24 rE.x21))
    · simp only [Nat.reduceAdd]; sep_perm
  · have hp_ne : pCap ≠ 0 := fun h0 => by subst h0; simp at hc0
    simp only [hp_ne, ↓reduceIte]; have _ := hpNe
    sym_steps to 0x18b4; sym_bind_regs rPreF
    rw [regs_eq_of_fields rPreF { rPreF with x1 := BitVec.ofNat 64 (24 * pCap) }
      (h1 := mul24_bv_eq pCap)]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (dealloc_no_refund_in_hrm_ctx m pBuf (24 * pCap) pa sa hpl hs.runtimeCtx hm)
    have hcsF := ‹CalleeSavedPreserved _ _›
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_steps to 0x350
    refine reaches_forget_vecHdr24 ((rb0.sp - 7408#64) + 0x128#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x128#64) 24 344 (by decide)
      (by rw [show ((rb0.sp - 7408#64) + 0x128#64) + 24#64 = (rb0.sp - 7408#64) + 0x140#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x128#64) 368 0x340 (by decide)
      (by rw [show ((rb0.sp - 7408#64) + 0x128#64) + 368#64 = (rb0.sp - 7408#64) + 0x298#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rE
    refine Reaches.mono_pre ?_
      (initiate_epilogue_350 (rb := rE) (remotePtr := remotePtr) (localPtr := localPtr)
        (sessPtr := sessPtr) (idPtr := idPtr) (bundlePtr := bundlePtr)
        (Frame := m.Heap pa sa ∗ Frame) hctx hsp0 hf_le hsret_al hsret_48 rfl rfl
        (by obtain ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩ := simdCsEq_of_cs hsimd2 hcsF
            exact ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩)
        (hpack_ok rE.x27 rE.x25 rE.x28 rE.x24 rE.x21))
    · simp only [Nat.reduceAdd]; sep_perm

end LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4b
