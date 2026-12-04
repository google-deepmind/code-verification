/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunkedCt
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm9a
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm9d
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm9e
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm9g
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 9: `Ct1Acknowledged` (`StatesFromPbArm9`)

Proves `exec_arm9_ct1Acknowledged` (`0x019c`, 261 arm-local insns) for jump-table Arm `9` in
`LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm9

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_mono_left sepExists_sepConj_left sepExists_sepConj_right
  ptsTo_append ptsToUninit_add
)
open Carbon.Pure (readSlice writeSlice readSlice_length)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  V1State States StatesResult PolynomialDecoder pbToProtoPolyDecoder spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecSliceOwn SpqrNestedByteVecOwn ProtoPolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  ChunkedCt1AcknowledgedPBOwn OptUnchunkedCt1SentPBOwn OptPolyDecoderPBOwn PolynomialDecoderPBOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (Ct1SentResultOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  statesFromPbAtom ct1SentFromPbAtom SpqrStatesFromPbPlacement SpqrStatesFromPbDeps
  add_ofNat_bound ofNat64_ne_nicheMinus1 leBytes64_length unchunkedCt1SentPB_eq_ct1SentEkRecvPB
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (
  jump_join cmp_bne_ne cmp_bne_eq_of_lt cmn_minus1_beq_iff reaches_bupd_in reaches_rw_in
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (
  leBytes128_word128_readSlice16 readSlice_adj_append
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunkedCt (
  ct1SentFromPbPhysNeed ct1SentFromPbSlotsNeed ct1SentFromPbStackNeed ct1_sent_from_pb_atom_ok
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  spqrErrWitness_stateDecode spqrErrWitness_msgDecode
  statesFromPbPhysNeed statesFromPbSlotsNeed statesSubStackNeed
  CsStatesFrame StatesCalleeSavedSlots StatesPostGoal csStatesFrame_step csStatesFrame_call
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (
  ArmEntryRegs ArmEntryBounds materialize_bytes_in
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm9a (
  Ct1SentPBHeap unpack_unchunkedCt1SentPB repack_unchunkedCt1SentPB arm9_drop_dec_pts_1440
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm9d (merge_u8_pad7)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm9e (
  zext_byte0_truncate8
  bupd_uninit_pair bupd_uninit_pts bupd_uninit_u64 arm9_merge_588_600
  arm9_err_1438_none arm9_err_1438_some arm9_after_ct1_0afc_none
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm9g (arm9_after_ct1_0afc_some)

private theorem with_cur_rb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : (rbCur : MachineRegs) → rbCur = rb → Reaches onExit pc (ctx ∗ regsOwn rbCur ∗ P) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  hk rb rfl

private theorem reaches_pure_in {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {P R : SepProp} (φ : Prop) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ⌜φ⌝ ∗ R) (hk : φ → Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := by
  refine Reaches.mono_pre (Carbon.sepConj_mono_right ctx (Carbon.sepConj_mono_right (regsOwn rb) hperm)) ?_
  refine Reaches.mono_pre (show (ctx ∗ regsOwn rb ∗ (⌜φ⌝ ∗ R)) ⊢ ⌜φ⌝ ∗ (ctx ∗ regsOwn rb ∗ R) by sep_perm) ?_
  exact Reaches.pure_left hk

/-- Shared `0x0a9c..0x0af8` block when `v.uc = some u`: calls `ct1_sent_from_pb_atom_ok`. -/
private theorem arm9_call_ct1_0a9c_some {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (u : V1State.Unchunked.Ct1Sent) (R_dec : SepProp)
    (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hcode_ct1 : ctx ⊢ CodeAtomLoaded ct1SentFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hmax_u : StatesFromPbBase.OptAuthMaxOk u.auth)
    (hpa_ct1 : ct1SentFromPbPhysNeed deps u ≤ physAvail)
    (hsa_ct1 : ct1SentFromPbSlotsNeed deps u ≤ slotsAvail)
    (capHdrU : Nat) (mid120 : List (BitVec 8))
    (hcU63 : capHdrU < 2 ^ 63) (hmid120 : mid120.length = 120)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx8 : rb.x8 = BitVec.ofNat 64 capHdrU)
    (hx9 : rb.x9.truncate 8 = mid120.getD 0 0#8)
    (hx13 : rb.x13 = (rb0.sp - 0x980#64) + 0x500#64)
    (hx19 : rb.x19 = sretPtr) (hx28 : rb.x28 = pbPtr)
    (hk : ∀ (rbRet : MachineRegs) (pa1 sa1 : Nat),
      CsStatesFrame rb0 rbRet →
      CalleeSavedPreserved { rb with x27 := (rb0.sp - 0x980#64) + 0x710#64 } rbRet →
      physAvail - ct1SentFromPbPhysNeed deps u ≤ pa1 →
      slotsAvail - ct1SentFromPbSlotsNeed deps u ≤ sa1 →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0afc#64)
        (ctx ∗ regsOwn rbRet ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
          ptsToUninit sretPtr 0x3a0 ∗
          ptsToUninit (rb0.sp - 0x980#64) 0x770 ∗
          Ct1SentResultOwn (F := F) m.Block ((rb0.sp - 0x980#64) + 0x770#64) .full
            (Ct1Sent.from_pb (spqrAuthApi F) u) ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x7f0#64) 0x120 ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
          StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
          ptsToUninit pbPtr 0x88 ∗ R_dec ∗ m.Heap pa1 sa1)
        (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
          (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps))) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0a9c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x910 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        ptsToUninit pbPtr 8 ∗
        ptsToU64 (pbPtr + 8#64) .full (BitVec.ofNat 64 capHdrU) ∗
        ptsTo (pbPtr + 0x10#64) .full mid120 ∗
        Ct1SentPBHeap m.Block u capHdrU mid120 ∗
        R_dec ∗ m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only []
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound; have hpb_bnd := hb.hpb_bnd
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x8 := BitVec.ofNat 64 capHdrU,
        x13 := (rb0.sp - 0x980#64) + 0x500#64, x19 := sretPtr, x28 := pbPtr } := by
    cases rb; dsimp only at hsp hx8 hx13 hx19 hx28 ⊢
    subst hsp hx8 hx19 hx28; rw [hx13]
  conv in regsOwn _ => rw [hrb]
  rw [ptsToUninit_add (addr := rb0.sp - 0x980#64) (m := 0x580) (n := 0x390) (by decide),
    ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0x580#64) (m := 8) (n := 0x388) (by decide),
    ptsToUninit_add (addr := ((rb0.sp - 0x980#64) + 0x580#64) + 8#64) (m := 24) (n := 0x370) (by decide),
    ptsToUninit_add (addr := (((rb0.sp - 0x980#64) + 0x580#64) + 8#64) + 24#64) (m := 16) (n := 0x360) (by decide),
    ptsToUninit_add (addr := ((((rb0.sp - 0x980#64) + 0x580#64) + 8#64) + 24#64) + 16#64) (m := 16) (n := 0x350) (by decide),
    ptsToUninit_add (addr := (((((rb0.sp - 0x980#64) + 0x580#64) + 8#64) + 24#64) + 16#64) + 16#64) (m := 16) (n := 0x340) (by decide),
    ptsToUninit_add (addr := ((((((rb0.sp - 0x980#64) + 0x580#64) + 8#64) + 24#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 0x330) (by decide),
    ptsToUninit_add (addr := (((((((rb0.sp - 0x980#64) + 0x580#64) + 8#64) + 24#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 0x320) (by decide),
    ptsToUninit_add (addr := ((((((((rb0.sp - 0x980#64) + 0x580#64) + 8#64) + 24#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 0x310) (by decide),
    ptsToUninit_add (addr := (((((((((rb0.sp - 0x980#64) + 0x580#64) + 8#64) + 24#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 0x170) (n := 0x1a0) (by decide),
    ptsToUninit_add (addr := ((((((((((rb0.sp - 0x980#64) + 0x580#64) + 8#64) + 24#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 0x170#64) (m := 0x80) (n := 0x120) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine materialize_bytes_in ((rb0.sp - 0x980#64) + 0x588#64) 24 (by sep_frame; exact Entails.rfl)
    fun b588_24 hb588_24 => ?_
  sym_steps to 0x0aa0
  sym_branch hbr_uc
  · exact False.elim (ofNat64_ne_nicheMinus1 hcU63 ((cmn_minus1_beq_iff _).mp hbr_uc))
  · sym_steps to 0x0af0
    have hx9' : (rb.x9.truncate 32).truncate 8 = mid120.getD 0 0#8 := by
      rw [show (rb.x9.truncate 32).truncate 8 = rb.x9.truncate 8 by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]]
      exact hx9
    try rw [hx9']
    try rw [hx9]
    set ws588_1 := writeSlice b588_24 0 [mid120.getD 0 0#8]
    have hws588_1 : ws588_1.length = 24 := by
      rw [Carbon.Pure.writeSlice_length (by simp [hb588_24]), hb588_24]
    sym_steps to 0x0af4
    set ws588_2 := writeSlice ws588_1 1 (leBytes128 (word128OfBytesLE (readSlice mid120 1 16) 0))
    have hws588_2 : ws588_2.length = 24 := by
      rw [Carbon.Pure.writeSlice_length (by simp [hws588_1]), hws588_1]
    sym_steps to 0x0af8
    dsimp only [ws588_2, ws588_1]
    refine reaches_rw_in (Entails.of_eq (arm9_merge_588_600 (rb0.sp - 0x980#64) b588_24 mid120 hb588_24 hmid120))
      (by sep_frame; exact Entails.rfl) ?_
    have h580_bnd : ((rb0.sp - 0x980#64) + 0x580#64).toNat + 0x80 ≤ 2 ^ 64 :=
      add_ofNat_bound hsp0_bnd (by decide)
    have h770_bnd : ((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x80 ≤ 2 ^ 64 :=
      add_ofNat_bound hsp0_bnd (by decide)
    have hrepack := repack_unchunkedCt1SentPB m.Block ((rb0.sp - 0x980#64) + 0x580#64) u capHdrU mid120 h580_bnd
    dsimp only [ptsToU64] at hrepack ⊢
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrepack
    refine reaches_rw_in hrepack (by sep_frame; exact Entails.rfl) ?_
    have hpb88 : (ptsToUninit pbPtr 8 ∗
        ptsTo (pbPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 capHdrU)) ∗
        ptsTo (pbPtr + 0x10#64) .full mid120) ⊢ |==> ptsToUninit pbPtr 0x88 := by
      have p8 := bupd_uninit_pair (pbPtr + 8#64) 8 120 0x80
        (bupd_uninit_pts (pbPtr + 8#64) (leBytes64 (BitVec.ofNat 64 capHdrU)) 8 rfl)
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
          bupd_uninit_pts (pbPtr + 0x10#64) mid120 120 hmid120)
      exact bupd_uninit_pair pbPtr 8 0x80 0x88 (Carbon.bupd_intro _) p8
    refine reaches_bupd_in hpb88 (by sep_frame; exact Entails.rfl) ?_
    have hsn_ct1 : ct1SentFromPbStackNeed deps ≤ statesSubStackNeed deps := by
      unfold ct1SentFromPbStackNeed statesSubStackNeed; omega
    have _hven_af8 := hpl.ven_states_from_pb 0x0af8 (by decide)
    sym_call (ct1_sent_from_pb_atom_ok m deps ((rb0.sp - 0x980#64) + 0x770#64)
      ((rb0.sp - 0x980#64) + 0x580#64) u physAvail slotsAvail
      (ct1SentFromPbPhysNeed deps u) (ct1SentFromPbSlotsNeed deps u) (ct1SentFromPbStackNeed deps)
      hpl hcode_ct1 (Or.inl hmax_u))
    have hcs1 := csStatesFrame_call hcsF ‹CalleeSavedPreserved _ _›
    have hcs_raw : CalleeSavedPreserved _ _ := ‹CalleeSavedPreserved _ _›
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun pa1 => Reaches.exists_left fun sa1 => ?_
    refine reaches_pure_in
      (physAvail - ct1SentFromPbPhysNeed deps u ≤ pa1 ∧
        slotsAvail - ct1SentFromPbSlotsNeed deps u ≤ sa1)
      (by sep_frame; exact Entails.rfl) fun ⟨hpa1, hsa1⟩ => ?_
    refine with_cur_rb fun rbRet hrbRet => ?_
    have hm_770 : (ptsToUninit (rb0.sp - 0x980#64) 0x580 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x580#64) 0x80 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x600#64) 0x170) =
        ptsToUninit (rb0.sp - 0x980#64) 0x770 := by
      have h1 := (ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0x580#64) (m := 0x80) (n := 0x170) (by decide)).symm
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h1
      rw [h1, ← ptsToUninit_add (addr := rb0.sp - 0x980#64) (m := 0x580) (n := 0x1f0) (by decide)]
    refine reaches_rw_in (Entails.of_eq hm_770) (by sep_frame; exact Entails.rfl) ?_
    have hcs_goal : CalleeSavedPreserved { rb with x27 := (rb0.sp - 0x980#64) + 0x710#64 } rbRet := by
      subst hrbRet
      exact
        { x19_eq := hx19.symm, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl
          x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl
          x27_eq := rfl, x28_eq := hx28.symm, x29_eq := rfl, sp_eq := hsp.symm
          d8_eq := hcs_raw.d8_eq, d9_eq := hcs_raw.d9_eq
          d10_eq := hcs_raw.d10_eq, d11_eq := hcs_raw.d11_eq
          d12_eq := hcs_raw.d12_eq, d13_eq := hcs_raw.d13_eq
          d14_eq := hcs_raw.d14_eq, d15_eq := hcs_raw.d15_eq }
    have hcsF_ret : CsStatesFrame rb0 rbRet := by subst hrbRet; exact hcs1
    exact Reaches.mono_pre (by sep_perm) (hk rbRet pa1 sa1 hcsF_ret hcs_goal hpa1 hsa1)

/-! ## 2. Jump-Table Arm `9` (`0x019c`, `Some(InnerState::Ct1Acknowledged(v))`) -/

private theorem arm9_exec_none {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.Ct1Acknowledged)
    (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hcode_ct1 : ctx ⊢ CodeAtomLoaded ct1SentFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hr : ArmEntryRegs rb0 rb pbPtr sretPtr)
    (hpb : pb.innerState = some (.ct1Acknowledged v))
    (hdec : v.receivingEk = none) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x019c#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        ptsToUninit pbPtr 8 ∗
        OptUnchunkedCt1SentPBOwn m.Block (pbPtr + 8#64) .full v.uc ∗
        OptPolyDecoderPBOwn m.Block (pbPtr + 0x88#64) .full none ∗
        ptsToUninit (pbPtr + 0xb0#64) 48 ∗
        m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound; have hpb_bnd := hb.hpb_bnd
  have hrb_base : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x13 := (rb0.sp - 0x980#64) + 0x500#64,
        x19 := sretPtr, x25 := (rb0.sp - 0x980#64) + 0x250#64,
        x28 := pbPtr, x29 := (rb0.sp - 0x980#64) + 0x920#64 } := by
    have hsp := hr.hsp; have hx13 := hr.hx13; have hx19 := hr.hx19
    have hx25 := hr.hx25; have hx28 := hr.hx28; have hx29 := hr.hx29
    cases rb; dsimp only at hsp hx13 hx19 hx25 hx28 hx29 ⊢
    subst hsp hx19 hx28; rw [hx13, hx25, hx29]
  conv in regsOwn _ => rw [hrb_base]
  dsimp only [OptPolyDecoderPBOwn]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun decTail32 => ?_
  refine reaches_pure_in ((pbPtr + 0x88#64).toNat + 0x28 ≤ 2 ^ 64 ∧ decTail32.length = 32)
    (by sep_frame; exact Entails.rfl) fun ⟨_, hdecTail32⟩ => ?_
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hpb_dec58 : (ptsToU64 (pbPtr + 0x88#64) .full vecNoneNicheWord ∗
      ptsTo (pbPtr + 0x90#64) .full decTail32 ∗
      ptsToUninit (pbPtr + 0xb0#64) 48) ⊢ |==> ptsToUninit (pbPtr + 0x88#64) 0x58 := by
    have p90 := bupd_uninit_pair (pbPtr + 0x90#64) 32 48 80
      (bupd_uninit_pts _ decTail32 32 hdecTail32)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
        Carbon.bupd_intro (ptsToUninit (pbPtr + 0xb0#64) 48))
    exact bupd_uninit_pair (pbPtr + 0x88#64) 8 80 0x58
      (bupd_uninit_u64 _ vecNoneNicheWord)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p90)
  rcases huc : v.uc with _ | u
  · dsimp only [OptUnchunkedCt1SentPBOwn]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun ucTail120 => ?_
    refine reaches_pure_in ((pbPtr + 8#64).toNat + 0x80 ≤ 2 ^ 64 ∧ ucTail120.length = 120)
      (by sep_frame; exact Entails.rfl) fun ⟨_, hucTail120⟩ => ?_
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sym_steps to 0x01b8
    sym_branch hbr1
    sym_steps to 0x0aa0
    sym_branch hbr2
    sym_steps to 0x1438
    refine with_cur_rb fun rbCur hrbCur => ?_
    refine reaches_bupd_in hpb_dec58 (by sep_frame; exact Entails.rfl) ?_
    have hpb_all : (ptsToUninit pbPtr 8 ∗ ptsToU64 (pbPtr + 8#64) .full vecNoneNicheWord ∗
        ptsTo (pbPtr + 0x10#64) .full ucTail120 ∗ ptsToUninit (pbPtr + 0x88#64) 0x58) ⊢
        |==> ptsToUninit pbPtr 0xe0 := by
      have p10 := bupd_uninit_pair (pbPtr + 0x10#64) 120 0x58 208
        (bupd_uninit_pts _ ucTail120 120 hucTail120)
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
          Carbon.bupd_intro (ptsToUninit (pbPtr + 0x88#64) 0x58))
      have p8 := bupd_uninit_pair (pbPtr + 8#64) 8 208 216
        (bupd_uninit_u64 _ vecNoneNicheWord)
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p10)
      exact bupd_uninit_pair pbPtr 8 216 0xe0 (Carbon.bupd_intro _) p8
    refine reaches_bupd_in hpb_all (by sep_frame; exact Entails.rfl) ?_
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
        hdec, huc, Bind.bind, Except.bind, Functor.map, Except.map]
    have hcsCur : CsStatesFrame rb0 rbCur := by subst hrbCur; exact csStatesFrame_step hr.csF _
    exact Reaches.mono_pre
      (by subst hrbCur; dsimp only []
          sep_rw [← Carbon.emp_sepConj (ptsToUninit pbPtr 0xe0)]
          sep_rw [spqrErrWitness_stateDecode rb.x24 rb.x27]
          sep_perm)
      (arm9_err_1438_none rb0 rbCur pbPtr sretPtr pb .stateDecode physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)
        physAvail slotsAvail hcode hb.hsp0 hb.hsp980 hb.hsret_bnd herr_pb
        hcsCur (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
        (by omega) (by omega))
  · dsimp only [OptUnchunkedCt1SentPBOwn]
    refine reaches_rw_in (unpack_unchunkedCt1SentPB m.Block (pbPtr + 8#64) u)
      (by sep_frame; exact Entails.rfl) ?_
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun capHdrU => Reaches.exists_left fun mid120 => ?_
    refine reaches_pure_in
      ((pbPtr + 8#64).toNat + 0x80 ≤ 2 ^ 64 ∧ capHdrU < 2 ^ 63 ∧ mid120.length = 120)
      (by sep_frame; exact Entails.rfl) fun ⟨_, hcU63, hmid120⟩ => ?_
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sym_steps to 0x01b8
    sym_branch hbr1
    refine reaches_bupd_in hpb_dec58 (by sep_frame; exact Entails.rfl) ?_
    refine with_cur_rb fun rbMid hrbMid => ?_
    have hmax_u : StatesFromPbBase.OptAuthMaxOk u.auth := by
      have hm := hb.hmax; unfold StatesFromPbBase.V1StateAuthMaxOk at hm
      simpa [hpb, huc] using hm
    have hpa_ct1 : ct1SentFromPbPhysNeed deps u ≤ physAvail := by
      have hp := hb.hphys
      simp only [statesFromPbPhysNeed, hpb, huc, hdec, StatesFromPbCommon.optCallAuthPhys,
        StatesFromPbCommon.optDecPhys, ct1SentFromPbPhysNeed, Nat.add_zero] at hp ⊢
      exact hp
    have hsa_ct1 : ct1SentFromPbSlotsNeed deps u ≤ slotsAvail := by
      have hs := hb.hslots
      simp only [statesFromPbSlotsNeed, hpb, huc, hdec, StatesFromPbCommon.optCallAuthSlots,
        StatesFromPbCommon.optDecSlots, ct1SentFromPbSlotsNeed, Nat.add_zero] at hs ⊢
      exact hs
    have hcsMid : CsStatesFrame rb0 rbMid := by subst hrbMid; exact csStatesFrame_step hr.csF _
    refine Reaches.mono_pre (by sep_perm)
      (arm9_call_ct1_0a9c_some deps rb0 rbMid pbPtr sretPtr pb u
        (ptsToUninit (pbPtr + 0x88#64) 0x58) physAvail slotsAvail
        hpl hcode hcode_ct1 hb hmax_u hpa_ct1 hsa_ct1 capHdrU mid120 hcU63 hmid120
        hcsMid (by subst hrbMid; rfl) (by subst hrbMid; rfl)
        (by subst hrbMid; exact zext_byte0_truncate8 mid120 (by omega))
        (by subst hrbMid; rfl) (by subst hrbMid; rfl) (by subst hrbMid; rfl)
        fun rbRet pa1 sa1 hcsRet hcs_raw hpa1 hsa1 => ?_)
    have hm_pb : (ptsToUninit pbPtr 0x88 ∗ ptsToUninit (pbPtr + 0x88#64) 0x58) =
        ptsToUninit pbPtr 0xe0 :=
      (ptsToUninit_add (addr := pbPtr) (m := 0x88) (n := 0x58) (by decide)).symm
    refine reaches_rw_in (Entails.of_eq hm_pb) (by sep_frame; exact Entails.rfl) ?_
    have hpa_f : physAvail - statesFromPbPhysNeed deps pb ≤ pa1 := by
      simp only [statesFromPbPhysNeed, hpb, huc, hdec, StatesFromPbCommon.optCallAuthPhys,
        StatesFromPbCommon.optDecPhys, ct1SentFromPbPhysNeed, Nat.add_zero] at hpa1 ⊢
      exact hpa1
    have hsa_f : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa1 := by
      simp only [statesFromPbSlotsNeed, hpb, huc, hdec, StatesFromPbCommon.optCallAuthSlots,
        StatesFromPbCommon.optDecSlots, ct1SentFromPbSlotsNeed, Nat.add_zero] at hsa1 ⊢
      exact hsa1
    exact Reaches.mono_pre (by sep_perm)
      (arm9_after_ct1_0afc_none deps rb0 rbRet pbPtr sretPtr pb u physAvail slotsAvail pa1 sa1
        hpl hcode hb
        (fun err he => by
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
            hdec, huc, he, Bind.bind, Except.bind, Functor.map, Except.map])
        (fun uc hok => by
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
            CryptoVerification.LibsignalSpqrV1.decoderFromPbStateDecode, hdec, huc, hok,
            Bind.bind, Except.bind, Functor.map, Except.map])
        hcsRet
        (by subst hrbMid; exact hcs_raw.sp_eq)
        (by subst hrbMid; exact hcs_raw.x19_eq)
        (by subst hrbMid; exact hcs_raw.x21_eq)
        (by subst hrbMid; exact hcs_raw.x27_eq)
        hpa_f hsa_f)

private theorem arm9_exec_some {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.Ct1Acknowledged) (decPb : PolynomialDecoder)
    (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hcode_ct1 : ctx ⊢ CodeAtomLoaded ct1SentFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hr : ArmEntryRegs rb0 rb pbPtr sretPtr)
    (hpb : pb.innerState = some (.ct1Acknowledged v))
    (hdec : v.receivingEk = some decPb) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x019c#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        ptsToUninit pbPtr 8 ∗
        OptUnchunkedCt1SentPBOwn m.Block (pbPtr + 8#64) .full v.uc ∗
        OptPolyDecoderPBOwn m.Block (pbPtr + 0x88#64) .full (some decPb) ∗
        ptsToUninit (pbPtr + 0xb0#64) 48 ∗
        m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound; have hpb_bnd := hb.hpb_bnd
  have hrb_base : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x13 := (rb0.sp - 0x980#64) + 0x500#64,
        x19 := sretPtr, x25 := (rb0.sp - 0x980#64) + 0x250#64,
        x28 := pbPtr, x29 := (rb0.sp - 0x980#64) + 0x920#64 } := by
    have hsp := hr.hsp; have hx13 := hr.hx13; have hx19 := hr.hx19
    have hx25 := hr.hx25; have hx28 := hr.hx28; have hx29 := hr.hx29
    cases rb; dsimp only at hsp hx13 hx19 hx25 hx28 hx29 ⊢
    subst hsp hx19 hx28; rw [hx13, hx25, hx29]
  conv in regsOwn _ => rw [hrb_base]
  dsimp only [OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, ProtoPolyDecoderOwn, SpqrNestedByteVecOwn]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun pad7 => Reaches.exists_left fun capDec => Reaches.exists_left fun bufDec => ?_
  refine reaches_pure_in
    (((pbPtr + 0x88#64).toNat + 0x28 ≤ 2 ^ 64 ∧ pad7.length = 7) ∧
      (pbPtr + 0x88#64).toNat + 24 ≤ 2 ^ 64 ∧ (pbToProtoPolyDecoder decPb).pts.length ≤ capDec ∧
      capDec * 24 < 2 ^ 63 ∧ bufDec ≠ 0#64 ∧ bufDec.toNat % 8 = 0 ∧
      bufDec.toNat + capDec * 24 ≤ 2 ^ 64)
    (by sep_frame; exact Entails.rfl)
    fun ⟨⟨_, hpad7⟩, _, hdec_le, hdec_c24, hdec_ne, hdec_al, hdec_bnd⟩ => ?_
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hcapDec63 : capDec < 2 ^ 63 := by omega
  have ⟨hm_w23, _⟩ := merge_u8_pad7 (pbPtr + 0xa8#64)
    (if (pbToProtoPolyDecoder decPb).isComplete then 1#8 else 0#8) pad7 hpad7
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm_w23
  set w23 := word64OfBytesLE ([if (pbToProtoPolyDecoder decPb).isComplete then 1#8 else 0#8] ++ pad7) 0
  refine reaches_rw_in (Entails.of_eq hm_w23) (by sep_frame; exact Entails.rfl) ?_
  have hpb_dec58 :
      (ptsToU64 (pbPtr + 0x88#64) .full (BitVec.ofNat 64 capDec) ∗
        ptsToU64 (pbPtr + 0x90#64) .full bufDec ∗
        ptsToU64 (pbPtr + 0x98#64) .full (BitVec.ofNat 64 (pbToProtoPolyDecoder decPb).pts.length) ∗
        ptsToU32 (pbPtr + 0xa0#64) .full (pbToProtoPolyDecoder decPb).ptsNeeded ∗
        ptsToU32 (pbPtr + 0xa4#64) .full (pbToProtoPolyDecoder decPb).polys ∗
        ptsToU64 (pbPtr + 0xa8#64) .full w23 ∗
        ptsToUninit (pbPtr + 0xb0#64) 48) ⊢ |==> ptsToUninit (pbPtr + 0x88#64) 0x58 := by
    dsimp only [ptsToU32]
    have pa8 := bupd_uninit_pair (pbPtr + 0xa8#64) 8 48 56
      (bupd_uninit_u64 _ w23)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
        Carbon.bupd_intro (ptsToUninit (pbPtr + 0xb0#64) 48))
    have pa4 := bupd_uninit_pair (pbPtr + 0xa4#64) 4 56 60
      (bupd_uninit_pts (pbPtr + 0xa4#64) (leBytes32 (pbToProtoPolyDecoder decPb).polys) 4 rfl)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using pa8)
    have pa0 := bupd_uninit_pair (pbPtr + 0xa0#64) 4 60 64
      (bupd_uninit_pts (pbPtr + 0xa0#64) (leBytes32 (pbToProtoPolyDecoder decPb).ptsNeeded) 4 rfl)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using pa4)
    have p98 := bupd_uninit_pair (pbPtr + 0x98#64) 8 64 72
      (bupd_uninit_u64 (pbPtr + 0x98#64) (BitVec.ofNat 64 (pbToProtoPolyDecoder decPb).pts.length))
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using pa0)
    have p90 := bupd_uninit_pair (pbPtr + 0x90#64) 8 72 80
      (bupd_uninit_u64 (pbPtr + 0x90#64) bufDec)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p98)
    exact bupd_uninit_pair (pbPtr + 0x88#64) 8 80 0x58
      (bupd_uninit_u64 (pbPtr + 0x88#64) (BitVec.ofNat 64 capDec))
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p90)
  rcases huc : v.uc with _ | u
  · dsimp only [OptUnchunkedCt1SentPBOwn]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun ucTail120 => ?_
    refine reaches_pure_in ((pbPtr + 8#64).toNat + 0x80 ≤ 2 ^ 64 ∧ ucTail120.length = 120)
      (by sep_frame; exact Entails.rfl) fun ⟨_, hucTail120⟩ => ?_
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    have hpb_uc88 : (ptsToUninit pbPtr 8 ∗ ptsToU64 (pbPtr + 8#64) .full vecNoneNicheWord ∗
        ptsTo (pbPtr + 0x10#64) .full ucTail120 ∗ ptsToUninit (pbPtr + 0x88#64) 0x58) ⊢
        |==> ptsToUninit pbPtr 0xe0 := by
      have p10 := bupd_uninit_pair (pbPtr + 0x10#64) 120 0x58 208
        (bupd_uninit_pts _ ucTail120 120 hucTail120)
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
          Carbon.bupd_intro (ptsToUninit (pbPtr + 0x88#64) 0x58))
      have p8 := bupd_uninit_pair (pbPtr + 8#64) 8 208 216
        (bupd_uninit_u64 _ vecNoneNicheWord)
        (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p10)
      exact bupd_uninit_pair pbPtr 8 216 0xe0 (Carbon.bupd_intro _) p8
    have hsn_d : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
    sym_steps to 0x01b8
    sym_branch hbr1
    · exact False.elim (ofNat64_ne_nicheMinus1 hcapDec63 ((cmn_minus1_beq_iff _).mp hbr1))
    · sym_steps to 0x01c4
      sym_branch hbr_pts
      · have hpts576 : decPb.ptsNeeded.toNat = 576 := by
          have h576 : decPb.ptsNeeded = 576#32 := beq_iff_eq.mp hbr_pts
          rw [h576]; decide
        sym_steps to 0x0aa0
        sym_branch hbr_uc
        sym_steps to 0x1438
        refine with_cur_rb fun rbCur hrbCur => ?_
        refine reaches_bupd_in hpb_dec58 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_bupd_in hpb_uc88 (by sep_frame; exact Entails.rfl) ?_
        have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
            CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE, hdec, huc, hpts576,
            Bind.bind, Except.bind, Functor.map, Except.map]
        have hcsCur : CsStatesFrame rb0 rbCur := by subst hrbCur; exact csStatesFrame_step hr.csF _
        exact Reaches.mono_pre
          (by subst hrbCur; simp only [↓reduceIte]
              sep_rw [← Carbon.emp_sepConj (ptsToUninit pbPtr 0xe0)]
              sep_rw [spqrErrWitness_stateDecode rb.x24 rb.x27]
              sep_perm)
          (arm9_err_1438_some deps rb0 rbCur pbPtr sretPtr bufDec capDec
            (pbToProtoPolyDecoder decPb).pts pb .stateDecode physAvail slotsAvail
            (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)
            physAvail slotsAvail hpl hcode hb.hsp0 hb.hsp980 hb.hsret_bnd hsn_d herr_pb
            hdec_le hdec_c24 hdec_ne hdec_al hdec_bnd hcsCur
            (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
            (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by omega) (by omega))
      · have hpts_ne : decPb.ptsNeeded.toNat ≠ 576 := by
          intro h576
          have heq : decPb.ptsNeeded = 576#32 := BitVec.eq_of_toNat_eq h576
          exact Bool.noConfusion (hbr_pts.symm.trans (beq_iff_eq.mpr heq))
        sym_steps to 0x01cc
        sym_branch hbr_uc
        sym_steps to 0x1440
        refine with_cur_rb fun rbCur hrbCur => ?_
        refine reaches_bupd_in hpb_dec58 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_bupd_in hpb_uc88 (by sep_frame; exact Entails.rfl) ?_
        have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode) := by
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
            CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE, hdec, hpts_ne,
            Bind.bind, Except.bind, Functor.map, Except.map]
        have hcsCur : CsStatesFrame rb0 rbCur := by subst hrbCur; exact csStatesFrame_step hr.csF _
        exact Reaches.mono_pre
          (by subst hrbCur; simp only [↓reduceIte]
              sep_rw [← Carbon.emp_sepConj (ptsToUninit pbPtr 0xe0)]
              sep_rw [spqrErrWitness_msgDecode rb.x24 rb.x27]
              sep_perm)
          (arm9_drop_dec_pts_1440 deps rb0 rbCur pbPtr sretPtr bufDec capDec
            (pbToProtoPolyDecoder decPb).pts pb .msgDecode physAvail slotsAvail
            (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)
            physAvail slotsAvail hpl hcode hb.hsp0 hb.hsp980 hb.hsret_bnd hsn_d herr_pb
            hdec_le hdec_c24 hdec_ne hdec_al hdec_bnd hcsCur
            (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
            (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by omega) (by omega))
  · dsimp only [OptUnchunkedCt1SentPBOwn]
    refine reaches_rw_in (unpack_unchunkedCt1SentPB m.Block (pbPtr + 8#64) u)
      (by sep_frame; exact Entails.rfl) ?_
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun capHdrU => Reaches.exists_left fun mid120 => ?_
    refine reaches_pure_in
      ((pbPtr + 8#64).toNat + 0x80 ≤ 2 ^ 64 ∧ capHdrU < 2 ^ 63 ∧ mid120.length = 120)
      (by sep_frame; exact Entails.rfl) fun ⟨hpb8_bnd, hcU63, hmid120⟩ => ?_
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sym_steps to 0x01b8
    sym_branch hbr1
    · exact False.elim (ofNat64_ne_nicheMinus1 hcapDec63 ((cmn_minus1_beq_iff _).mp hbr1))
    · sym_steps to 0x01c4
      sym_branch hbr_pts
      · have hpts576 : decPb.ptsNeeded.toNat = 576 := by
          have h576 : decPb.ptsNeeded = 576#32 := beq_iff_eq.mp hbr_pts
          rw [h576]; decide
        have hm_mid24 :
            (ptsToU64 (pbPtr + 0x90#64) .full bufDec ∗
              ptsToU64 (pbPtr + 0x98#64) .full (BitVec.ofNat 64 (pbToProtoPolyDecoder decPb).pts.length) ∗
              ptsToU32 (pbPtr + 0xa0#64) .full (pbToProtoPolyDecoder decPb).ptsNeeded ∗
              ptsToU32 (pbPtr + 0xa4#64) .full (pbToProtoPolyDecoder decPb).polys) =
              ptsTo (pbPtr + 0x90#64) .full
                (leBytes64 bufDec ++ leBytes64 (BitVec.ofNat 64 (pbToProtoPolyDecoder decPb).pts.length) ++
                  leBytes32 (pbToProtoPolyDecoder decPb).ptsNeeded ++
                  leBytes32 (pbToProtoPolyDecoder decPb).polys) := by
          simp only [List.append_assoc]
          rw [ptsTo_append (by simp), leBytes64_length,
            ptsTo_append (by simp), leBytes64_length,
            ptsTo_append (by simp), show (leBytes32 (pbToProtoPolyDecoder decPb).ptsNeeded).length = 4 from rfl]
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
        refine reaches_rw_in (Entails.of_eq hm_mid24) (by sep_frame; exact Entails.rfl) ?_
        refine with_cur_rb fun rbMid hrbMid => ?_
        have hmax_u : StatesFromPbBase.OptAuthMaxOk u.auth := by
          have hm := hb.hmax; unfold StatesFromPbBase.V1StateAuthMaxOk at hm
          simpa [hpb, huc] using hm
        have hpa_all := hb.hphys
        have hsa_all := hb.hslots
        simp only [statesFromPbPhysNeed, hpb, huc, hdec, StatesFromPbCommon.optCallAuthPhys,
          StatesFromPbCommon.optDecPhys] at hpa_all
        simp only [statesFromPbSlotsNeed, hpb, huc, hdec, StatesFromPbCommon.optCallAuthSlots,
          StatesFromPbCommon.optDecSlots] at hsa_all
        have hpa_ct1 : ct1SentFromPbPhysNeed deps u ≤ physAvail := by
          cases h_au : u.auth <;>
            simp only [ct1SentFromPbPhysNeed, h_au] at hpa_all ⊢ <;> omega
        have hsa_ct1 : ct1SentFromPbSlotsNeed deps u ≤ slotsAvail := by
          cases h_au : u.auth <;>
            simp only [ct1SentFromPbSlotsNeed, h_au] at hsa_all ⊢ <;> omega
        have hcsMid : CsStatesFrame rb0 rbMid := by subst hrbMid; exact csStatesFrame_step hr.csF _
        set R_dec : SepProp :=
          ptsToU64 (pbPtr + 0x88#64) .full (BitVec.ofNat 64 capDec) ∗
          ptsTo (pbPtr + 0x90#64) .full
            (leBytes64 bufDec ++ leBytes64 (BitVec.ofNat 64 (pbToProtoPolyDecoder decPb).pts.length) ++
              leBytes32 (pbToProtoPolyDecoder decPb).ptsNeeded ++
              leBytes32 (pbToProtoPolyDecoder decPb).polys) ∗
          ptsToU64 (pbPtr + 0xa8#64) .full w23 ∗
          ptsToUninit (pbPtr + 0xb0#64) 0x30 ∗
          (if capDec = 0 then emp
           else SpqrByteVecSliceOwn m.Block bufDec .full (pbToProtoPolyDecoder decPb).pts ∗
             ptsToUninit (bufDec + BitVec.ofNat 64 ((pbToProtoPolyDecoder decPb).pts.length * 24))
               ((capDec - (pbToProtoPolyDecoder decPb).pts.length) * 24) ∗
             m.Block bufDec (capDec * 24))
        refine Reaches.mono_pre (by dsimp only [R_dec]; sep_perm)
          (arm9_call_ct1_0a9c_some deps rb0 rbMid pbPtr sretPtr pb u R_dec physAvail slotsAvail
            hpl hcode hcode_ct1 hb hmax_u hpa_ct1 hsa_ct1 capHdrU mid120 hcU63 hmid120
            hcsMid (by subst hrbMid; rfl) (by subst hrbMid; rfl)
            (by subst hrbMid; exact zext_byte0_truncate8 mid120 (by omega))
            (by subst hrbMid; rfl) (by subst hrbMid; rfl) (by subst hrbMid; rfl)
            fun rbRet pa1 sa1 hcsRet hcs_raw hpa1 hsa1 => ?_)
        have hpa_dec : deps.decPhysNeed (pbToProtoPolyDecoder decPb) ≤ pa1 := by
          cases h_au : u.auth <;>
            simp only [ct1SentFromPbPhysNeed, h_au] at hpa_all hpa1 <;> omega
        have hsa_dec : deps.decSlotsNeed (pbToProtoPolyDecoder decPb) ≤ sa1 := by
          cases h_au : u.auth <;>
            simp only [ct1SentFromPbSlotsNeed, h_au] at hsa_all hsa1 <;> omega
        have hpa_fin : physAvail - statesFromPbPhysNeed deps pb ≤
            pa1 - deps.decPhysNeed (pbToProtoPolyDecoder decPb) := by
          cases h_au : u.auth <;>
            simp only [statesFromPbPhysNeed, hpb, huc, hdec, StatesFromPbCommon.optCallAuthPhys,
              StatesFromPbCommon.optDecPhys, ct1SentFromPbPhysNeed, h_au] at hpa_all hpa1 ⊢ <;> omega
        have hsa_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤
            sa1 - deps.decSlotsNeed (pbToProtoPolyDecoder decPb) := by
          cases h_au : u.auth <;>
            simp only [statesFromPbSlotsNeed, hpb, huc, hdec, StatesFromPbCommon.optCallAuthSlots,
              StatesFromPbCommon.optDecSlots, ct1SentFromPbSlotsNeed, h_au] at hsa_all hsa1 ⊢ <;> omega
        exact Reaches.mono_pre (by dsimp only [R_dec]; sep_perm)
          (arm9_after_ct1_0afc_some deps rb0 rbRet pbPtr sretPtr bufDec capDec decPb pad7 w23
            pb u physAvail slotsAvail pa1 sa1 hpl hcode hb hpad7
            hdec_le hdec_c24 hdec_ne hdec_al hdec_bnd rfl
            (fun err he => by
              simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
                CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE, hdec, huc, hpts576, he,
                Bind.bind, Except.bind, Functor.map, Except.map])
            (fun uc e hok hde => by
              simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
                CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE,
                CryptoVerification.LibsignalSpqrV1.decoderFromPbStateDecode, spqrPolyApi,
                StatesResult.ofPanic, Except.mapError,
                hdec, huc, hpts576, hok, hde, Bind.bind, Except.bind, Functor.map, Except.map])
            (fun uc dec hok hdo => by
              simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
                CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE,
                CryptoVerification.LibsignalSpqrV1.decoderFromPbStateDecode, spqrPolyApi,
                StatesResult.ofPanic, Except.mapError,
                hdec, huc, hpts576, hok, hdo, Bind.bind, Except.bind, Functor.map, Except.map])
            hcsRet
            (by subst hrbMid; exact hcs_raw.sp_eq)
            (by subst hrbMid; exact hcs_raw.x19_eq)
            (by subst hrbMid; exact hcs_raw.x20_eq)
            (by subst hrbMid; exact hcs_raw.x21_eq)
            (by subst hrbMid; exact hcs_raw.x22_eq)
            (by subst hrbMid; exact hcs_raw.x23_eq)
            (by subst hrbMid; exact hcs_raw.x25_eq)
            (by subst hrbMid; exact hcs_raw.x27_eq)
            (by subst hrbMid; exact hcs_raw.x28_eq)
            (by subst hrbMid; exact hcs_raw.x29_eq)
            hpa_dec hsa_dec hpa_fin hsa_fin)
      · have hpts_ne : decPb.ptsNeeded.toNat ≠ 576 := by
          intro h576
          have heq : decPb.ptsNeeded = 576#32 := BitVec.eq_of_toNat_eq h576
          exact Bool.noConfusion (hbr_pts.symm.trans (beq_iff_eq.mpr heq))
        sym_steps to 0x01cc
        sym_branch hbr_uc
        · exact False.elim (ofNat64_ne_nicheMinus1 hcU63 ((cmn_minus1_beq_iff _).mp hbr_uc))
        · have hrepack := repack_unchunkedCt1SentPB m.Block (pbPtr + 8#64) u capHdrU mid120 hpb8_bnd
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrepack
          rw [unchunkedCt1SentPB_eq_ct1SentEkRecvPB] at hrepack
          refine reaches_rw_in hrepack (by sep_frame; exact Entails.rfl) ?_
          have hsn_drop : deps.dropPbCt1EkSN ≤ statesSubStackNeed deps := by
            unfold statesSubStackNeed; omega
          have hsn_d : deps.deallocSN ≤ statesSubStackNeed deps := by
            unfold statesSubStackNeed; omega
          have _hven_1d0 := hpl.ven_states_from_pb 0x01d0 (by decide)
          sym_call (deps.drop_pb_ct1_ek_ok (pbPtr + 8#64)
            { epoch := u.epoch, auth := u.auth, es := u.hdr, ek := u.es, ct1 := u.ct1 }
            physAvail slotsAvail)
          have hcs1 := csStatesFrame_call hr.csF ‹CalleeSavedPreserved _ _›
          have hcs_raw : CalleeSavedPreserved _ _ := ‹CalleeSavedPreserved _ _›
          simp only [sepExists_sepConj_left, sepExists_sepConj_right]
          refine Reaches.exists_left fun pa1 => ?_
          refine reaches_pure_in (physAvail ≤ pa1) (by sep_frame; exact Entails.rfl) fun hpa1 => ?_
          sym_steps to 0x1440
          refine with_cur_rb fun rbCur hrbCur => ?_
          refine reaches_bupd_in hpb_dec58 (by sep_frame; exact Entails.rfl) ?_
          have hm_pb : (ptsToUninit pbPtr 8 ∗ ptsToUninit (pbPtr + 8#64) 0x80 ∗
              ptsToUninit (pbPtr + 0x88#64) 0x58) = ptsToUninit pbPtr 0xe0 := by
            have h1 := (ptsToUninit_add (addr := pbPtr + 8#64) (m := 0x80) (n := 0x58) (by decide)).symm
            simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h1
            rw [h1, ← ptsToUninit_add (addr := pbPtr) (m := 8) (n := 0xd8) (by decide)]
          refine reaches_rw_in (Entails.of_eq hm_pb) (by sep_frame; exact Entails.rfl) ?_
          have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode) := by
            simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
              CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE, hdec, hpts_ne,
              Bind.bind, Except.bind, Functor.map, Except.map]
          have hcsCur : CsStatesFrame rb0 rbCur := by subst hrbCur; exact csStatesFrame_step hcs1 _
          exact Reaches.mono_pre
            (by subst hrbCur; simp only [↓reduceIte]
                sep_rw [← Carbon.emp_sepConj (ptsToUninit pbPtr 0xe0)]
                sep_rw [spqrErrWitness_msgDecode rb.x24 rb.x27]
                sep_perm)
            (arm9_drop_dec_pts_1440 deps rb0 rbCur pbPtr sretPtr bufDec capDec
              (pbToProtoPolyDecoder decPb).pts pb .msgDecode physAvail slotsAvail
              (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)
              pa1 slotsAvail hpl hcode hb.hsp0 hb.hsp980 hb.hsret_bnd hsn_d herr_pb
              hdec_le hdec_c24 hdec_ne hdec_al hdec_bnd hcsCur
              (by subst hrbCur; rfl)
              (by subst hrbCur; rfl)
              (by subst hrbCur; rfl)
              (by subst hrbCur; rfl)
              (by subst hrbCur; rfl)
              (by omega) (by omega))

/-- Jump-table Arm `9` (`0x019c`, `Some(InnerState::Ct1Acknowledged(v))`, 261 arm-local insns). -/
theorem exec_arm9_ct1Acknowledged {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.Ct1Acknowledged)
    (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hcode_ct1 : ctx ⊢ CodeAtomLoaded ct1SentFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hr : ArmEntryRegs rb0 rb pbPtr sretPtr)
    (hpb : pb.innerState = some (.ct1Acknowledged v)) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x019c#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        ptsToUninit pbPtr 8 ∗
        ChunkedCt1AcknowledgedPBOwn m.Block (pbPtr + 8#64) .full v ∗
        ptsToUninit (pbPtr + 0xb0#64) 48 ∗
        m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only [ChunkedCt1AcknowledgedPBOwn]
  refine reaches_pure_in ((pbPtr + 8#64).toNat + 0xa8 ≤ 2 ^ 64)
    (by sep_frame; exact Entails.rfl) fun _ => ?_
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rcases hdec : v.receivingEk with _ | decPb
  · exact Reaches.mono_pre (by sep_perm)
      (arm9_exec_none deps rb0 rb pbPtr sretPtr pb v physAvail slotsAvail
        hpl hcode hcode_ct1 hb hr hpb hdec)
  · exact Reaches.mono_pre (by sep_perm)
      (arm9_exec_some deps rb0 rb pbPtr sretPtr pb v decPb physAvail slotsAvail
        hpl hcode hcode_ct1 hb hr hpb hdec)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm9
