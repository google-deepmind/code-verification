/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunked -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbArm3a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice
import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm3b
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 3 Part C: `sending_ek` Dispatch & `PolyEncoder::from_pb` (`StatesFromPbArm3c`)

Proves `0x12c8..0x12e4` (`sending_ek = None` cleanup) and `0x037c..0x03e0` (`PolyEncoder::from_pb`
copy, call, and `Ok`/`Err` dispatch) for jump-table Arm `3` (`ct1Received`) in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm3c

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved emp ptsTo ptsToU64
  ptsToU8 ptsToUninit regsOwn StackBelow Reaches emp_sepConj sepConj_assoc sepConj_mono_left
  sepConj_mono_right sepExists_sepConj_left sepExists_sepConj_right ptsTo_uninit_of_full
  ptsToUninit_add)
open Carbon.Pure (readSlice writeSlice readSlice_length)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder V1State States pbToProtoPolyEncoder
  spqrPolyApi spqrAuthApi encoderFromPbStateDecode)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk (EkSentCt1Received)
open LibsignalBinary.Proofs.Spqr.Defs (ProtoPolyEncoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (polyEncoderFromPb_isOk)
open LibsignalBinary.Proofs.Spqr.StatesDefs (PolyEncoderTag64Own polyErrTagByte
  PolyEncoderFromPbOutOwn polyEncoderFromPbCallSpec_frameX16 polyEncoderFromPbCallSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbPlacement
  SpqrStatesFromPbDeps freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_ok add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (pure_sepConj_eq_exists reaches_bupd_in
  reaches_rw_in reaches_merge_uninit_in forget_u64 forget_optNiche_none cbz_zero_of_lt cbz_ne_zero
  jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (optCallAuthPhys optCallAuthSlots optEncPhys
  optEncSlots statesFromPbPhysNeed statesFromPbSlotsNeed statesSubStackNeed CsStatesFrame
  StatesCalleeSavedSlots StatesPostGoal csStatesFrame_step csStatesFrame_call)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (shiftStatesAt shiftStatesAt_addr)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (polyEncTag64 unpack_polyEncoderTag64)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (leBytes64_word64_readSlice8
  leBytes128_word128_readSlice16 readSlice_adj_append ws_split_at15)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ArmEntryBounds materialize_bytes_in)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunked (ekSentCt1RecvFromPbPhysNeed
  ekSentCt1RecvFromPbSlotsNeed)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm3a (arm3_033cAtom codeAtomLoaded_arm3_033c
  open_call2_post_in merge_pts_off slice_take23_off byte_readSlice1 readSlice_zero_all UcParts
  OptEncHeap repack_optPolyEncoder_some arm3_err_12f4 arm3_err_12e8)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm3b (zext64_trunc8 arm3_ok_1330 arm3_err_03e4)

attribute [local simp]
  polyEncoderFromPbCallSpec_frameX16 polyEncoderFromPbCallSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

theorem pull_ctx_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {state R1 R2 : SepProp} {post : BitVec 64 → SepProp}
    (h1 : state ⊢ ctx ∗ R1) (h2 : R1 ⊢ regsOwn rb ∗ R2)
    (hk : Reaches onExit pc (ctx ∗ regsOwn rb ∗ R2) post) :
    Reaches onExit pc state post :=
  Reaches.mono_pre (h1.trans (sepConj_mono_right ctx h2)) hk

theorem jump_with_rb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P : SepProp} {post : BitVec 64 → SepProp} {rb : MachineRegs}
    {Q : MachineRegs → SepProp}
    (hk : ∀ rbCur : MachineRegs, rbCur = rb → Reaches onExit pc (ctx ∗ regsOwn rbCur ∗ Q rbCur) post)
    (hperm : P ⊢ Q rb) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  jump_join (hk rb rfl) hperm

theorem open_call3_post_in {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {ctx : SepProp} {rb : MachineRegs} {P R : SepProp}
    {post : BitVec 64 → SepProp}
    (m : MallocngIface onExit pl) (pLo sLo : Nat) (Q1 Q2 : SepProp)
    (hperm : P ⊢
      (∃ₛ physAfter slotsAfter : Nat,
        ⌜pLo ≤ physAfter ∧ sLo ≤ slotsAfter⌝ ∗ Q1 ∗ Q2 ∗ m.Heap physAfter slotsAfter) ∗ R)
    (hk : ∀ pa1 sa1 : Nat, pLo ≤ pa1 → sLo ≤ sa1 →
      Reaches onExit pc (ctx ∗ regsOwn rb ∗ (Q1 ∗ Q2 ∗ m.Heap pa1 sa1) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := by
  refine Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb) hperm)) ?_
  conv in (_ ∗ _) => simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun pa1 => Reaches.exists_left fun sa1 =>
    Reaches.exists_left fun ⟨hpa1, hsa1⟩ => hk pa1 sa1 hpa1 hsa1

/-! ## 1. `sending_ek = None` Cleanup (`0x12c8..0x12e4`) -/

private theorem arm3_err_12e4 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64)
    (uc : EkSentCt1Received (spqrAuthApi F)) (up : UcParts m uc)
    (pb : V1State) (physAvail slotsAvail pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx0 : rb.x0 = up.bufMk) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = BitVec.ofNat 64 up.capMk) (hx22 : rb.x22 = up.bufDk)
    (hx26 : rb.x26 = BitVec.ofNat 64 up.capDk) (hx27 : rb.x27 = BitVec.ofNat 64 up.capCt1)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x12e4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit sp0 0xe8 ∗
        ptsToU64 (sp0 + 0xe8#64) .full up.bufCt1 ∗ ptsToUninit (sp0 + 0xf0#64) 0x820 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        (if up.capMk = 0 then emp else ptsToUninit up.bufMk up.capMk ∗ m.Block up.bufMk up.capMk) ∗
        (if up.capDk = 0 then emp else ptsToUninit up.bufDk up.capDk ∗ m.Block up.bufDk up.capDk) ∗
        (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x0 := up.bufMk, x19 := sretPtr,
        x20 := BitVec.ofNat 64 up.capMk, x22 := up.bufDk,
        x26 := BitVec.ofNat 64 up.capDk, x27 := BitVec.ofNat 64 up.capCt1 } := by
    cases rb; subst hsp hx0 hx19 hx20 hx22 hx26 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x12e4
  sym_branch hcond
  · have hmk0 : up.capMk = 0 := cbz_zero_of_lt up.mk63 hcond
    simp only [hmk0, ↓reduceIte, emp_sepConj]
    refine jump_join (arm3_err_12f4 deps rb0 _ pbPtr sretPtr up.bufDk up.bufCt1 up.capDk up.capCt1
      pb physAvail slotsAvail pa sa hpl hcode hb herr up.dk63 up.dk_ne up.ct63 up.ct_ne
      ?_ rfl rfl rfl rfl rfl hpa hsa) (by sep_perm)
    exact csStatesFrame_step hcsF _
  · have hmk_ne0 : up.capMk ≠ 0 := cbz_ne_zero hcond
    refine jump_join (arm3_err_12e8 deps rb0 _ pbPtr sretPtr up.bufMk up.bufDk up.bufCt1
      up.capMk up.capDk up.capCt1 pb physAvail slotsAvail pa sa hpl hcode hb herr
      hmk_ne0 up.mk_ne up.dk63 up.dk_ne up.ct63 up.ct_ne
      ?_ rfl rfl rfl rfl rfl rfl rfl hpa hsa) (by sep_perm)
    exact csStatesFrame_step hcsF _

theorem arm3_err_12c8 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64)
    (uc : EkSentCt1Received (spqrAuthApi F)) (up : UcParts m uc)
    (pb : V1State) (physAvail slotsAvail pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx0 : rb.x0 = up.bufMk) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = BitVec.ofNat 64 up.capMk) (hx21 : rb.x21 = BitVec.ofNat 64 up.capRk)
    (hx22 : rb.x22 = up.bufDk) (hx26 : rb.x26 = BitVec.ofNat 64 up.capDk)
    (hx27 : rb.x27 = BitVec.ofNat 64 up.capCt1)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x12c8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit sp0 0xe8 ∗
        ptsToU64 (sp0 + 0xe8#64) .full up.bufCt1 ∗
        ptsToU64 (sp0 + 0xf0#64) .full up.bufRk ∗
        ptsToUninit (sp0 + 0xf8#64) 0x818 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        up.liveHeaps ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound
  have hf0_bnd : ((rb0.sp - 0x980#64) + 0xf0#64).toNat + 8 ≤ 2 ^ 64 :=
    add_ofNat_bound hsp0_bnd (by decide)
  have hsn_dealloc : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hven := hpl.ven_states_from_pb 0x12dc (by decide)
  refine reaches_bupd_in up.reclaimHeaps (by sep_frame; exact Entails.rfl) ?_
  dsimp only [UcParts.dropHeaps]
  have hrk_ne := up.rk_ne
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x0 := up.bufMk, x19 := sretPtr,
        x20 := BitVec.ofNat 64 up.capMk, x21 := BitVec.ofNat 64 up.capRk,
        x22 := up.bufDk, x26 := BitVec.ofNat 64 up.capDk, x27 := BitVec.ofNat 64 up.capCt1 } := by
    cases rb; subst hsp hx0 hx19 hx20 hx21 hx22 hx26 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x12c8
  sym_branch hcond
  · have hrk0 : up.capRk = 0 := cbz_zero_of_lt up.rk63 hcond
    simp only [hrk0, ↓reduceIte, emp_sepConj]
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xf0#64) up.bufRk)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xf0#64) 8 0x818 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine jump_join (arm3_err_12e4 deps rb0 _ pbPtr sretPtr uc up pb physAvail slotsAvail pa sa
      hpl hcode hb herr ?_ rfl rfl rfl rfl rfl rfl rfl hpa hsa) (by simp only [Nat.reduceAdd]; sep_perm)
    exact csStatesFrame_step hcsF _
  · have hrk_ne0 : up.capRk ≠ 0 := cbz_ne_zero hcond
    simp only [hrk_ne0, ↓reduceIte]
    sym_steps to 0x12dc
    sym_call (dealloc_no_refund_ok deps up.bufRk up.capRk pa sa)
    have hcs1 := csStatesFrame_call hcsF ‹CalleeSavedPreserved _ _›
    sym_steps to 0x12e4
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xf0#64) up.bufRk)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xf0#64) 8 0x818 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine jump_join (arm3_err_12e4 deps rb0 _ pbPtr sretPtr uc up pb physAvail slotsAvail pa sa
      hpl hcode hb herr ?_ rfl rfl rfl rfl rfl rfl rfl hpa hsa) (by simp only [Nat.reduceAdd]; sep_perm)
    exact csStatesFrame_step hcs1 _

/-! ## 2. `PolyEncoder::from_pb` Call & Dispatch (`0x037c..0x03e0`) -/

theorem arm3_after_ek_037c {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ekW0 : BitVec 64)
    (ekTail48 : List (BitVec 8))
    (uc : EkSentCt1Received (spqrAuthApi F)) (up : UcParts m uc)
    (pb : V1State) (v : V1State.Chunked.Ct1Received)
    (u : V1State.Unchunked.EkSentCt1Received) (epb : PolynomialEncoder)
    (physAvail slotsAvail pa1 sa1 : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hek48 : ekTail48.length = 48)
    (hpb : pb.innerState = some (.ct1Received v)) (huc : v.uc = some u)
    (huc_res : EkSentCt1Received.from_pb (spqrAuthApi F) u = .ok uc)
    (hek : v.sendingEk = some epb)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx0 : rb.x0 = up.bufMk) (hx8 : rb.x8 = ekW0) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = BitVec.ofNat 64 up.capMk) (hx21 : rb.x21 = BitVec.ofNat 64 up.capRk)
    (hx22 : rb.x22 = up.bufDk) (hx23 : rb.x23 = (rb0.sp - 0x980#64) + 0x360#64)
    (hx24 : rb.x24 = BitVec.ofNat 64 uc.auth.rootKey.length)
    (hx25 : rb.x25 = (rb0.sp - 0x980#64) + 0x250#64)
    (hx26 : rb.x26 = BitVec.ofNat 64 up.capDk) (hx27 : rb.x27 = BitVec.ofNat 64 up.capCt1)
    (hx28 : rb.x28 = pbPtr) (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa1 : physAvail - ekSentCt1RecvFromPbPhysNeed deps u ≤ pa1)
    (hsa1 : slotsAvail - ekSentCt1RecvFromPbSlotsNeed deps u ≤ sa1) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x037c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0xe8 ∗
        ptsToU64 (sp0 + 0xe8#64) .full up.bufCt1 ∗
        ptsToU64 (sp0 + 0xf0#64) .full up.bufRk ∗
        ptsToUninit (sp0 + 0xf8#64) 0x4f0 ∗
        ptsToU64 (sp0 + 0x5e8#64) .full ekW0 ∗
        ptsTo (sp0 + 0x5f0#64) .full ekTail48 ∗
        ptsToUninit (sp0 + 0x620#64) 0x178 ∗
        ptsToU64 (sp0 + 0x798#64) .full (BitVec.ofNat 64 uc.auth.macKey.length) ∗
        ptsToUninit (sp0 + 0x7a0#64) 0x10 ∗
        ptsToU64 (sp0 + 0x7b0#64) .full (BitVec.ofNat 64 uc.dk.length) ∗
        ptsToUninit (sp0 + 0x7b8#64) 0x10 ∗
        ptsToU64 (sp0 + 0x7c8#64) .full (BitVec.ofNat 64 uc.ct1.length) ∗
        ptsToU64 (sp0 + 0x7d0#64) .full uc.epoch ∗
        ptsToUninit (sp0 + 0x7d8#64) 0x138 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        OptEncHeap m.Block (some epb) ekW0 ekTail48 ∗ up.liveHeaps ∗
        ptsToUninit pbPtr 0x78 ∗ ptsTo (pbPtr + 0x78#64) .full ekTail48 ∗
        ptsToUninit (pbPtr + 0xa8#64) 56 ∗ m.Heap pa1 sa1)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only []
  let sp0 := rb0.sp - 0x980#64
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound; have hpb_bnd := hb.hpb_bnd
  have hpb78_bnd : (pbPtr + 0x78#64).toNat + 48 ≤ 2 ^ 64 := add_ofNat_bound hpb_bnd (by decide)
  have h5f0_bnd : (sp0 + 0x5f0#64).toNat + 48 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h100_bnd : (sp0 + 0x100#64).toNat + 0x38 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h770_bnd : (sp0 + 0x770#64).toNat + 0x190 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hse8 : ptsToUninit sp0 0xe8 =
      (ptsToUninit sp0 0x78 ∗ ptsToUninit (sp0 + 0x78#64) 8 ∗ ptsToUninit (sp0 + 0x80#64) 0x20 ∗
        ptsToUninit (sp0 + 0xa0#64) 8 ∗ ptsToUninit (sp0 + 0xa8#64) 0x18 ∗
        ptsToUninit (sp0 + 0xc0#64) 8 ∗ ptsToUninit (sp0 + 0xc8#64) 8 ∗
        ptsToUninit (sp0 + 0xd0#64) 8 ∗ ptsToUninit (sp0 + 0xd8#64) 0x10) := by
    rw [ptsToUninit_add (addr := sp0) (m := 0x78) (n := 0x70) (by decide),
      ptsToUninit_add (addr := sp0 + 0x78#64) (m := 8) (n := 0x68) (by decide),
      ptsToUninit_add (addr := (sp0 + 0x78#64) + 8#64) (m := 0x20) (n := 0x48) (by decide),
      ptsToUninit_add (addr := ((sp0 + 0x78#64) + 8#64) + 0x20#64) (m := 8) (n := 0x40) (by decide),
      ptsToUninit_add (addr := (((sp0 + 0x78#64) + 8#64) + 0x20#64) + 8#64) (m := 0x18) (n := 0x28) (by decide),
      ptsToUninit_add (addr := ((((sp0 + 0x78#64) + 8#64) + 0x20#64) + 8#64) + 0x18#64) (m := 8) (n := 0x20) (by decide),
      ptsToUninit_add (addr := (((((sp0 + 0x78#64) + 8#64) + 0x20#64) + 8#64) + 0x18#64) + 8#64) (m := 8) (n := 0x18) (by decide),
      ptsToUninit_add (addr := ((((((sp0 + 0x78#64) + 8#64) + 0x20#64) + 8#64) + 0x18#64) + 8#64) + 8#64) (m := 8) (n := 0x10) (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hsf8 : ptsToUninit (sp0 + 0xf8#64) 0x4f0 =
      (ptsToUninit (sp0 + 0xf8#64) 8 ∗ ptsToUninit (sp0 + 0x100#64) 8 ∗
        ptsToUninit (sp0 + 0x108#64) 1 ∗ ptsToUninit (sp0 + 0x109#64) 23 ∗
        ptsToUninit (sp0 + 0x120#64) 16 ∗ ptsToUninit (sp0 + 0x130#64) 8 ∗
        ptsToUninit (sp0 + 0x138#64) 0x4b0) := by
    rw [ptsToUninit_add (addr := sp0 + 0xf8#64) (m := 8) (n := 0x4e8) (by decide),
      ptsToUninit_add (addr := (sp0 + 0xf8#64) + 8#64) (m := 8) (n := 0x4e0) (by decide),
      ptsToUninit_add (addr := ((sp0 + 0xf8#64) + 8#64) + 8#64) (m := 1) (n := 0x4df) (by decide),
      ptsToUninit_add (addr := (((sp0 + 0xf8#64) + 8#64) + 8#64) + 1#64) (m := 23) (n := 0x4c8) (by decide),
      ptsToUninit_add (addr := ((((sp0 + 0xf8#64) + 8#64) + 8#64) + 1#64) + 23#64) (m := 16) (n := 0x4b8) (by decide),
      ptsToUninit_add (addr := (((((sp0 + 0xf8#64) + 8#64) + 8#64) + 1#64) + 23#64) + 16#64) (m := 8) (n := 0x4b0) (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [hse8, hsf8]
  refine materialize_bytes_in (sp0 + 0x109#64) 23 (by sep_frame; exact Entails.rfl) fun u109 hu109 => ?_
  set u109a := u109.take 16; set u109b := u109.drop 16
  have hu109a : u109a.length = 16 := by simp [u109a, List.length_take, hu109]
  have hu109b : u109b.length = 7 := by simp [u109b, List.length_drop, hu109]
  have hu109_eq : u109 = u109a ++ u109b := (List.take_append_drop 16 u109).symm
  conv in ptsTo (sp0 + 0x109#64) _ _ => rw [hu109_eq]
  have hrb : rb =
      { rb with
        sp := sp0, x0 := up.bufMk, x8 := ekW0, x19 := sretPtr,
        x20 := BitVec.ofNat 64 up.capMk, x21 := BitVec.ofNat 64 up.capRk, x22 := up.bufDk,
        x23 := sp0 + 0x360#64, x24 := BitVec.ofNat 64 uc.auth.rootKey.length,
        x25 := sp0 + 0x250#64, x26 := BitVec.ofNat 64 up.capDk, x27 := BitVec.ofNat 64 up.capCt1,
        x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx0 hx8 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 ⊢
    subst hsp hx0 hx8 hx19 hx20 hx21 hx22 hx24 hx26 hx27 hx28; rw [hx23, hx25, hx29]
  conv in regsOwn _ => rw [hrb]
  have hsub : ctx ⊢ CodeAtomLoaded arm3_033cAtom (shiftStatesAt pl 0x33c#64) :=
    hcode.trans codeAtomLoaded_arm3_033c
  have _hven_enc := hpl.ven_states_from_pb 0x03d4 (by decide)
  have hcode_box : True ∧ (ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) := ⟨trivial, hcode⟩
  clear hcode
  rw [← shiftStatesAt_addr pl (id := arm3_033cAtom.id) 0x33c#64 0x0040#64 0x037c#64]
  dsimp only [sp0]
  sym_steps to 0x0098
  rw [shiftStatesAt_addr pl (id := arm3_033cAtom.id) 0x33c#64 0x0098#64 0x03d4#64]
  have hcode := hcode_box.2; clear hcode_box hsub
  have hm_ek :
      (ptsToU64 (sp0 + 0x100#64) .full ekW0 ∗
        ptsToU8 (sp0 + 0x108#64) .full ((BitVec.zeroExtend 64 ((readSlice ekTail48 0 1).getD 0 0#8)).truncate 8) ∗
        ptsTo (sp0 + 0x109#64) .full
          (writeSlice (leBytes128 (word128OfBytesLE (readSlice ekTail48 1 16) 0)) 15
            (readSlice (leBytes64 (word64OfBytesLE (readSlice ekTail48 16 8) 0)) 0 1) ++
            writeSlice u109b 0
              (readSlice (leBytes64 (word64OfBytesLE (readSlice ekTail48 16 8) 0)) 1 7)) ∗
        ptsTo (sp0 + 0x120#64) .full (leBytes128 (word128OfBytesLE (readSlice ekTail48 24 16) 0)) ∗
        ptsToU64 (sp0 + 0x130#64) .full (word64OfBytesLE (readSlice ekTail48 40 8) 0) ∗
        OptEncHeap m.Block (some epb) ekW0 ekTail48) ⊢
      ProtoPolyEncoderOwn m.Block (sp0 + 0x100#64) .full (pbToProtoPolyEncoder epb) := by
    have hb0 : ptsToU8 (sp0 + 0x108#64) .full
        ((BitVec.zeroExtend 64 ((readSlice ekTail48 0 1).getD 0 0#8)).truncate 8) =
        ptsTo (sp0 + 0x108#64) .full (readSlice ekTail48 0 1) := by
      unfold ptsToU8; rw [zext64_trunc8, byte_readSlice1 ekTail48 0 (by omega)]
    rw [hb0, leBytes128_word128_readSlice16 ekTail48 1 (by omega),
      leBytes64_word64_readSlice8 ekTail48 16 (by omega),
      ws_split_at15 (readSlice ekTail48 1 16) u109b (readSlice ekTail48 16 8)
        (readSlice_length (by omega)) hu109b (readSlice_length (by omega)),
      slice_take23_off ekTail48 1 (by omega),
      leBytes128_word128_readSlice16 ekTail48 24 (by omega),
      show ptsToU64 (sp0 + 0x130#64) .full (word64OfBytesLE (readSlice ekTail48 40 8) 0) =
        ptsTo (sp0 + 0x130#64) .full (readSlice ekTail48 40 8) by
        unfold ptsToU64; rw [leBytes64_word64_readSlice8 ekTail48 40 (by omega)]]
    have m2 := merge_pts_off (base := sp0) (o1 := 0x120) (o2 := 0x130) (n1 := 16) (n2 := 8)
      (readSlice ekTail48 24 16) (readSlice ekTail48 40 8)
      (readSlice_length (by omega)) (readSlice_length (by omega))
    rw [readSlice_adj_append ekTail48 24 16 8 (by omega)] at m2
    have m1 := merge_pts_off (base := sp0) (o1 := 0x109) (o2 := 0x120) (n1 := 23) (n2 := 24)
      (readSlice ekTail48 1 23) (readSlice ekTail48 24 24)
      (readSlice_length (by omega)) (readSlice_length (by omega))
    rw [readSlice_adj_append ekTail48 1 23 24 (by omega)] at m1
    have m0 := merge_pts_off (base := sp0) (o1 := 0x108) (o2 := 0x109) (n1 := 1) (n2 := 47)
      (readSlice ekTail48 0 1) (readSlice ekTail48 1 47)
      (readSlice_length (by omega)) (readSlice_length (by omega))
    rw [readSlice_adj_append ekTail48 0 1 47 (by omega), readSlice_zero_all ekTail48 48 hek48] at m0
    sep_rw [Entails.of_eq m2]; sep_rw [Entails.of_eq m1]; sep_rw [Entails.of_eq m0]
    rw [← show (sp0 + 0x100#64) + 8#64 = sp0 + 0x108#64 by rw [BitVec.add_assoc]; rfl]
    refine Entails.trans ?_ (repack_optPolyEncoder_some m.Block (sp0 + 0x100#64) epb ekW0 ekTail48 h100_bnd hek48)
    sep_perm
  refine Reaches.mono_pre (by dsimp only [sp0] at hm_ek ⊢; sep_rw [hm_ek]; exact Entails.rfl) ?_
  refine pull_ctx_regs (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in
    (show ptsTo (pbPtr + 0x78#64) .full ekTail48 ⊢ |==> ptsToUninit (pbPtr + 0x78#64) 48 by
      rw [← hek48]; exact ptsTo_uninit_of_full _ _)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in pbPtr 0x78 48 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in pbPtr 0xa8 56 (by decide) (by sep_frame; exact Entails.rfl) ?_
  have hfg5e8 := forget_optNiche_none (sp0 + 0x5e8#64) ekW0 ekTail48 0x38 (by decide) (by omega)
  rw [show (sp0 + 0x5e8#64) + 8#64 = sp0 + 0x5f0#64 by rw [BitVec.add_assoc]; rfl] at hfg5e8
  refine reaches_bupd_in hfg5e8 (by dsimp only [sp0]; sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0x798#64) (BitVec.ofNat 64 uc.auth.macKey.length))
    (by dsimp only [sp0]; sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0x7b0#64) (BitVec.ofNat 64 uc.dk.length))
    (by dsimp only [sp0]; sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0x7c8#64) (BitVec.ofNat 64 uc.ct1.length))
    (by dsimp only [sp0]; sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0x7d0#64) uc.epoch)
    (by dsimp only [sp0]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (sp0 + 0x138#64) 0x4b0 0x38 (by decide)
    (by dsimp only [sp0]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (sp0 + 0x138#64) 0x4e8 0x178 (by decide)
    (by dsimp only [sp0]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (sp0 + 0x798#64) 8 0x10 (by decide)
    (by dsimp only [sp0]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (sp0 + 0x798#64) 0x18 8 (by decide)
    (by dsimp only [sp0]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (sp0 + 0x798#64) 0x20 0x10 (by decide)
    (by dsimp only [sp0]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (sp0 + 0x798#64) 0x30 8 (by decide)
    (by dsimp only [sp0]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (sp0 + 0x798#64) 0x38 8 (by decide)
    (by dsimp only [sp0]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (sp0 + 0x798#64) 0x40 0x138 (by decide)
    (by dsimp only [sp0]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (sp0 + 0x138#64) 0x660 0x178 (by decide)
    (by dsimp only [sp0]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  rw [ptsToUninit_add (addr := sp0 + 0x138#64) (m := 0x638) (n := 0x1a0) (by decide),
    ptsToUninit_add (addr := (sp0 + 0x138#64) + 0x638#64) (m := 0x190) (n := 0x10) (by decide)]
  simp only [sp0, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hphys_need := hb.hphys; have hslots_need := hb.hslots
  have henc_pa : deps.encPhysNeed (pbToProtoPolyEncoder epb) ≤ pa1 := by
    cases h_au : u.auth <;>
      simp only [statesFromPbPhysNeed, optEncPhys, optCallAuthPhys, ekSentCt1RecvFromPbPhysNeed,
        hpb, huc, hek, h_au] at hphys_need hpa1 <;> omega
  have henc_sa : deps.encSlotsNeed (pbToProtoPolyEncoder epb) ≤ sa1 := by
    cases h_au : u.auth <;>
      simp only [statesFromPbSlotsNeed, optEncSlots, optCallAuthSlots, ekSentCt1RecvFromPbSlotsNeed,
        hpb, huc, hek, h_au] at hslots_need hsa1 <;> omega
  have hsn_enc : deps.encStackNeed ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  obtain ⟨res, hres⟩ := polyEncoderFromPb_isOk (pbToProtoPolyEncoder epb)
  sym_call (deps.poly_enc_from_pb_ok ((rb0.sp - 0x980#64) + 0x770#64) ((rb0.sp - 0x980#64) + 0x100#64)
    (pbToProtoPolyEncoder epb) res pa1 sa1)
  have hcs1 := csStatesFrame_call hcsF ‹CalleeSavedPreserved _ _›
  refine pull_ctx_regs (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
  refine open_call3_post_in m
    (pa1 - deps.encPhysNeed (pbToProtoPolyEncoder epb))
    (sa1 - deps.encSlotsNeed (pbToProtoPolyEncoder epb))
    (PolyEncoderFromPbOutOwn m.Block ((rb0.sp - 0x980#64) + 0x770#64) res)
    (ptsToUninit ((rb0.sp - 0x980#64) + 0x100#64) 0x38)
    (by sep_frame; exact Entails.rfl) fun pa2 sa2 hpa2 hsa2 => ?_
  have hpa_fin : physAvail - statesFromPbPhysNeed deps pb ≤ pa2 := by
    cases h_au : u.auth <;>
      simp only [statesFromPbPhysNeed, optEncPhys, optCallAuthPhys, ekSentCt1RecvFromPbPhysNeed,
        hpb, huc, hek, h_au] at hpa1 hpa2 ⊢ <;> omega
  have hsa_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa2 := by
    cases h_au : u.auth <;>
      simp only [statesFromPbSlotsNeed, optEncSlots, optCallAuthSlots, ekSentCt1RecvFromPbSlotsNeed,
        hpb, huc, hek, h_au] at hsa1 hsa2 ⊢ <;> omega
  refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xf8#64) 8 0x38 (by decide)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xf8#64) 0x40 0x638 (by decide)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  cases res with
  | error perr =>
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.from_pb, huc, huc_res,
        encoderFromPbStateDecode, hek, spqrPolyApi, hres, Except.mapError,
        CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
        Bind.bind, Except.bind, Functor.map, Except.map]
    dsimp only [PolyEncoderFromPbOutOwn]
    refine Reaches.mono_pre
      (show _ ⊢ ⌜((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x190 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun _ => ?_)
    refine pull_ctx_regs (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x03e4
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x78#64) uc.epoch)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xa0#64) (BitVec.ofNat 64 uc.dk.length))
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xc0#64) (BitVec.ofNat 64 uc.auth.macKey.length))
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x770#64) 2#64)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in
      (ptsTo_uninit_of_full (((rb0.sp - 0x980#64) + 0x770#64) + 8#64) [polyErrTagByte perr])
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x78 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x80 0x20 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xa0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xa8 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xc0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xc8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x770#64) 8 1 (by decide)
      (by simp only [List.length_singleton, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x770#64) 9 391 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xf8#64) 0x678 0x190 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xf8#64) 0x808 0x10 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine jump_with_rb
      (fun rbCur hrbCur => arm3_err_03e4 deps rb0 rbCur pbPtr sretPtr uc up pb physAvail slotsAvail pa2 sa2
        hpl hcode hb herr
        (by subst hrbCur; exact csStatesFrame_step hcs1 _)
        (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
        (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
        (by subst hrbCur; rfl) hpa_fin hsa_fin)
      (by dsimp only [ptsToU64]; try simp only [Nat.reduceAdd]; sep_perm)
  | ok enc =>
    dsimp only [PolyEncoderFromPbOutOwn]
    refine Reaches.mono_pre
      (by sep_rw [unpack_polyEncoderTag64 m.Block ((rb0.sp - 0x980#64) + 0x770#64) enc]; exact Entails.rfl) ?_
    simp only [sepExists_sepConj_left]
    refine Reaches.exists_left fun core388 => Reaches.exists_left fun pad4 => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ⌜((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x190 ≤ 2 ^ 64 ∧ core388.length = 388 ∧ pad4.length = 4⌝ ∗ _
        by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨_, hcore, hpad4⟩ => ?_)
    have hm392 := merge_pts_off (base := rb0.sp - 0x980#64) (o1 := 0x778) (o2 := 0x8fc) (n1 := 388) (n2 := 4)
      core388 pad4 hcore hpad4
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm392 ⊢
    refine Reaches.mono_pre (by sep_rw [Entails.of_eq hm392]; exact Entails.rfl) ?_
    refine pull_ctx_regs (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x03e0
    sym_branch hcond
    · refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x770#64) (polyEncTag64 enc))
        (by sep_frame; exact Entails.rfl) ?_
      refine jump_with_rb
        (fun rbCur hrbCur => arm3_ok_1330 deps rb0 rbCur pbPtr sretPtr uc up enc core388 pad4 pb v u epb
          physAvail slotsAvail pa2 sa2 hpl hcode hb hcore hpad4 hpb huc huc_res hek hres
          (by subst hrbCur; exact csStatesFrame_step hcs1 _)
          (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
          (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
          (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
          (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
          (by subst hrbCur; rfl) hpa_fin hsa_fin)
        (by sep_cancel)
    · exfalso; revert hcond; cases hs : enc.s <;> simp only [polyEncTag64, hs] <;> decide

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm3c
