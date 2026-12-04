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
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbArm7a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 7 `sendingCt1` & `0x1b50` Error Drops (`StatesFromPbArm7b`)

Proves Arm `7` (`Ct1Sampled`) error-cleanup continuations `0x11d4..0x11ec`, `0x148c..0x14a4`,
and `0x1b50..0x1bb0` in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm7b

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  emp_sepConj sepConj_mono_left
  sepExists_sepConj_left sepExists_sepConj_right
  ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error V1State States PolynomialEncoder PolynomialDecoder
  pbToProtoPolyEncoder spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptPolyEncoderPBOwn PolynomialEncoderPBOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  dropGlueSpec dropGlueSpec_frameX16 dropGlueSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  statesFromPbAtom SpqrStatesFromPbPlacement SpqrStatesFromPbDeps
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok
  ofNat64_ne_nicheMinus1 cmn_minus1_iff
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (
  unpack_protoPolyEncoderOwn repack_protoPolyEncoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (
  reaches_bupd_in reaches_rw_in forget_u64
  cbz_zero_of_lt cbz_ne_zero cmn_minus1_beq_iff jump_join
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  CsStatesFrame StatesCalleeSavedSlots StatesPostGoal SpqrErrWitness
  csStatesFrame_step csStatesFrame_call
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm7a (
  Arm7DecOpenOwn arm7BfiWord sp0_align16_of
  arm7BfiWord_reconstruct bupd_uninit_pts bupd_uninit_pair
  arm7ErrWitness_stateDecode arm7_drop_dec_1bb4
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30

/-! ## 1. `sendingCt1` PB Error Drops (`0x11d4..0x11ec`, `0x148c..0x14a4`) -/

private theorem mov_w21_w27_bfi (ew0 : BitVec 64) :
    arm7BfiWord
      (BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 ew0))))
      (ew0 >>> 8) = ew0 := by
  have hz : BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 ew0))) =
      BitVec.zeroExtend 64 (ew0.truncate 32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; interval_cases i <;> simp
  rw [hz]; exact arm7BfiWord_reconstruct ew0

private theorem arm7_call_drop_proto_enc_11e8 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64)
    (encPb : PolynomialEncoder) (dec? : Option PolynomialDecoder)
    (pb : V1State) (err : Error)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hb80 : (pbPtr + 0x80#64).toNat + 0x38 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsub_d : deps.deallocSN ≤ subSN) (hsub_e : deps.dropProtoEncSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx0 : rb.x0 = pbPtr + 0x80#64) (hx19 : rb.x19 = sretPtr) (hx28 : rb.x28 = pbPtr)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x11e8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        SpqrErrWitness (arm7BfiWord rb.x21 rb.x23) rb.x26 rb.x24 err ∗
        ptsToUninit pbPtr 0x80 ∗
        PolynomialEncoderPBOwn m.Block (pbPtr + 0x80#64) .full encPb ∗
        Arm7DecOpenOwn m.Block pbPtr dec? rb.x22 ∗
        m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  have _hsp0_16 := sp0_align16_of rb0 hsp0 hsp980
  have _hb80 := hb80
  have _hven := hpl.ven_states_from_pb 0x11e8 (by decide)
  have hrb : rb =
      { rb with sp := rb0.sp - 0x980#64, x0 := pbPtr + 0x80#64, x19 := sretPtr, x28 := pbPtr } := by
    cases rb; dsimp only at hsp hx0 hx19 hx28 ⊢; subst hsp hx19 hx28; rw [hx0]
  conv in regsOwn _ => rw [hrb]
  dsimp only [PolynomialEncoderPBOwn]
  sym_call (deps.drop_proto_poly_enc_ok (pbPtr + 0x80#64) (pbToProtoPolyEncoder encPb) pa sa)
  have hcs_c := ‹CalleeSavedPreserved _ _›
  have hcs1 := csStatesFrame_call hcsF hcs_c
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun pa1 => ?_
  refine Reaches.mono_pre
    (show _ ⊢ ⌜pa ≤ pa1⌝ ∗ _ by sep_frame; try exact Entails.rfl)
    (Reaches.pure_left fun hpa1 => ?_)
  have hm_b8 : (ptsToUninit pbPtr 0x80 ∗ ptsToUninit (pbPtr + 0x80#64) 0x38) =
      ptsToUninit pbPtr 0xb8 :=
    (ptsToUninit_add (addr := pbPtr) (m := 0x80) (n := 0x38) (by decide)).symm
  refine reaches_rw_in (Entails.of_eq hm_b8) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (show _ ⊢ ctx ∗ regsOwn _ ∗ _ by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x1bb4
  refine jump_join
    (arm7_drop_dec_1bb4 deps rb0 _ pbPtr sretPtr dec? pb err physAvail slotsAvail
      physNeed slotsNeed subSN pa1 sa hpl hcode hsp0 hsp980 hsret hsub_d herr
      (csStatesFrame_step hcs1 _) rfl rfl rfl
      (by omega) hsa)
    (by dsimp only []; sep_perm)

theorem arm7_drop_enc_11d8 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64)
    (enc? : Option PolynomialEncoder) (dec? : Option PolynomialDecoder)
    (pb : V1State) (err : Error)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsub_d : deps.deallocSN ≤ subSN) (hsub_e : deps.dropProtoEncSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx28 : rb.x28 = pbPtr)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x11d8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        SpqrErrWitness (arm7BfiWord rb.x21 rb.x23) rb.x26 rb.x24 err ∗
        ptsToUninit pbPtr 0x80 ∗
        OptPolyEncoderPBOwn m.Block (pbPtr + 0x80#64) .full enc? ∗
        Arm7DecOpenOwn m.Block pbPtr dec? rb.x22 ∗
        m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr, x28 := pbPtr } := by
    cases rb; subst hsp hx19 hx28; rfl
  conv in regsOwn _ => rw [hrb]
  rcases enc? with _ | encPb
  · dsimp only [OptPolyEncoderPBOwn]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun encTail48 => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ⌜(pbPtr + 0x80#64).toNat + 0x38 ≤ 2 ^ 64 ∧ encTail48.length = 48⌝ ∗ _ by
        sep_frame; try exact Entails.rfl)
      (Reaches.pure_left fun ⟨_, htl48⟩ => ?_)
    refine Reaches.mono_pre (show _ ⊢ ctx ∗ regsOwn _ ∗ _ by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x1bb4
    have hpb_b8 : (ptsToUninit pbPtr 0x80 ∗
        ptsToU64 (pbPtr + 0x80#64) .full vecNoneNicheWord ∗
        ptsTo ((pbPtr + 0x80#64) + 8#64) .full encTail48) ⊢ |==> ptsToUninit pbPtr 0xb8 := by
      have p80 := bupd_uninit_pair (pbPtr + 0x80#64) 8 48 0x38
        (forget_u64 _ vecNoneNicheWord) (bupd_uninit_pts _ encTail48 48 htl48)
      exact bupd_uninit_pair pbPtr 0x80 0x38 0xb8 (Carbon.bupd_intro _) p80
    refine reaches_bupd_in hpb_b8 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    exact jump_join
      (arm7_drop_dec_1bb4 deps rb0 _ pbPtr sretPtr dec? pb err physAvail slotsAvail
        physNeed slotsNeed subSN pa sa hpl hcode hsp0 hsp980 hsret hsub_d herr
        (csStatesFrame_step hcsF _) rfl rfl rfl hpa hsa)
      (by sep_perm)
  · dsimp only [OptPolyEncoderPBOwn, PolynomialEncoderPBOwn]
    refine Reaches.mono_pre
      (show _ ⊢ Defs.ProtoPolyEncoderOwn m.Block (pbPtr + 0x80#64) .full (pbToProtoPolyEncoder encPb) ∗ _ by
        sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre
      (sepConj_mono_left _ (unpack_protoPolyEncoderOwn m.Block (pbPtr + 0x80#64) (pbToProtoPolyEncoder encPb))) ?_
    simp only [sepExists_sepConj_left]
    refine Reaches.exists_left fun cap0 =>
      Reaches.exists_left fun mid44 =>
      Reaches.exists_left fun pad4 => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ⌜(pbPtr + 0x80#64).toNat + 0x38 ≤ 2 ^ 64 ∧ cap0 < 2 ^ 63 ∧
          mid44.length = 44 ∧ pad4.length = 4⌝ ∗ _ by sep_frame; try exact Entails.rfl)
      (Reaches.pure_left fun ⟨hb80, hc0_63, _, hpad4⟩ => ?_)
    refine Reaches.mono_pre (show _ ⊢ ctx ∗ regsOwn _ ∗ _ by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x11e4
    sym_branch hbr_enc
    · exact False.elim (ofNat64_ne_nicheMinus1 hc0_63 ((cmn_minus1_beq_iff _).mp hbr_enc))
    · have hrep := repack_protoPolyEncoderOwn m.Block (pbPtr + 0x80#64)
        (pbToProtoPolyEncoder encPb) cap0 mid44 pad4 hb80 hpad4
      refine reaches_rw_in hrep (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
      exact jump_join
        (arm7_call_drop_proto_enc_11e8 deps rb0 _ pbPtr sretPtr encPb dec? pb err
          physAvail slotsAvail physNeed slotsNeed subSN pa sa hpl hcode hsp0 hsp980 hb80 hsret
          hsub_d hsub_e herr (csStatesFrame_step hcsF _) rfl rfl rfl rfl hpa hsa)
        (by dsimp only [PolynomialEncoderPBOwn]; sep_perm)

theorem arm7_err_11d4 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64)
    (enc? : Option PolynomialEncoder) (dec? : Option PolynomialDecoder) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsub_d : deps.deallocSN ≤ subSN) (hsub_e : deps.dropProtoEncSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx28 : rb.x28 = pbPtr)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x11d4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        ptsToUninit pbPtr 0x80 ∗
        OptPolyEncoderPBOwn m.Block (pbPtr + 0x80#64) .full enc? ∗
        Arm7DecOpenOwn m.Block pbPtr dec? rb.x22 ∗
        m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr, x28 := pbPtr } := by
    cases rb; subst hsp hx19 hx28; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x11d8
  refine reaches_rw_in (arm7ErrWitness_stateDecode 0#64 rb.x23 rb.x26 rb.x24 rfl)
    (by rw [← emp_sepConj (ptsToUninit pbPtr 0x80)]; sep_frame; exact Entails.rfl) ?_
  exact jump_join
    (arm7_drop_enc_11d8 deps rb0 _ pbPtr sretPtr enc? dec? pb .stateDecode
      physAvail slotsAvail physNeed slotsNeed subSN pa sa hpl hcode hsp0 hsp980 hsret
      hsub_d hsub_e herr (csStatesFrame_step hcsF _) rfl rfl rfl hpa hsa)
    (by sep_perm)

theorem arm7_err_148c {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ew0 ew1 ew2 : BitVec 64)
    (enc? : Option PolynomialEncoder) (dec? : Option PolynomialDecoder)
    (pb : V1State) (err : Error)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsub_d : deps.deallocSN ≤ subSN) (hsub_e : deps.dropProtoEncSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx24 : rb.x24 = ew2)
    (hx26 : rb.x26 = ew1) (hx27 : rb.x27 = ew0) (hx28 : rb.x28 = pbPtr)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x148c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        SpqrErrWitness ew0 ew1 ew2 err ∗
        ptsToUninit pbPtr 0x80 ∗
        OptPolyEncoderPBOwn m.Block (pbPtr + 0x80#64) .full enc? ∗
        Arm7DecOpenOwn m.Block pbPtr dec? rb.x22 ∗
        m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x19 := sretPtr, x24 := ew2,
        x26 := ew1, x27 := ew0, x28 := pbPtr } := by
    cases rb; subst hsp hx19 hx24 hx26 hx27 hx28; rfl
  conv in regsOwn _ => rw [hrb]
  rcases enc? with _ | encPb
  · dsimp only [OptPolyEncoderPBOwn]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun encTail48 => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ⌜(pbPtr + 0x80#64).toNat + 0x38 ≤ 2 ^ 64 ∧ encTail48.length = 48⌝ ∗ _ by
        sep_frame; try exact Entails.rfl)
      (Reaches.pure_left fun ⟨_, htl48⟩ => ?_)
    refine Reaches.mono_pre (show _ ⊢ ctx ∗ regsOwn _ ∗ _ by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x1bb4
    have hpb_b8 : (ptsToUninit pbPtr 0x80 ∗
        ptsToU64 (pbPtr + 0x80#64) .full vecNoneNicheWord ∗
        ptsTo ((pbPtr + 0x80#64) + 8#64) .full encTail48) ⊢ |==> ptsToUninit pbPtr 0xb8 := by
      have p80 := bupd_uninit_pair (pbPtr + 0x80#64) 8 48 0x38
        (forget_u64 _ vecNoneNicheWord) (bupd_uninit_pts _ encTail48 48 htl48)
      exact bupd_uninit_pair pbPtr 0x80 0x38 0xb8 (Carbon.bupd_intro _) p80
    refine reaches_bupd_in hpb_b8 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    exact jump_join
      (arm7_drop_dec_1bb4 deps rb0 _ pbPtr sretPtr dec? pb err physAvail slotsAvail
        physNeed slotsNeed subSN pa sa hpl hcode hsp0 hsp980 hsret hsub_d herr
        (csStatesFrame_step hcsF _) rfl rfl rfl hpa hsa)
      (by dsimp only []; rw [mov_w21_w27_bfi ew0]; sep_perm)
  · dsimp only [OptPolyEncoderPBOwn, PolynomialEncoderPBOwn]
    refine Reaches.mono_pre
      (show _ ⊢ Defs.ProtoPolyEncoderOwn m.Block (pbPtr + 0x80#64) .full (pbToProtoPolyEncoder encPb) ∗ _ by
        sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre
      (sepConj_mono_left _ (unpack_protoPolyEncoderOwn m.Block (pbPtr + 0x80#64) (pbToProtoPolyEncoder encPb))) ?_
    simp only [sepExists_sepConj_left]
    refine Reaches.exists_left fun cap0 =>
      Reaches.exists_left fun mid44 =>
      Reaches.exists_left fun pad4 => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ⌜(pbPtr + 0x80#64).toNat + 0x38 ≤ 2 ^ 64 ∧ cap0 < 2 ^ 63 ∧
          mid44.length = 44 ∧ pad4.length = 4⌝ ∗ _ by sep_frame; try exact Entails.rfl)
      (Reaches.pure_left fun ⟨hb80, hc0_63, _, hpad4⟩ => ?_)
    refine Reaches.mono_pre (show _ ⊢ ctx ∗ regsOwn _ ∗ _ by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x14a0
    sym_branch hbr_ne
    · have hrep := repack_protoPolyEncoderOwn m.Block (pbPtr + 0x80#64)
        (pbToProtoPolyEncoder encPb) cap0 mid44 pad4 hb80 hpad4
      refine reaches_rw_in hrep (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
      exact jump_join
        (arm7_call_drop_proto_enc_11e8 deps rb0 _ pbPtr sretPtr encPb dec? pb err
          physAvail slotsAvail physNeed slotsNeed subSN pa sa hpl hcode hsp0 hsp980 hb80 hsret
          hsub_d hsub_e herr (csStatesFrame_step hcsF _) rfl rfl rfl rfl hpa hsa)
        (by dsimp only [PolynomialEncoderPBOwn]; rw [mov_w21_w27_bfi ew0]; sep_perm)
    · exact False.elim (ofNat64_ne_nicheMinus1 hc0_63
        ((cmn_minus1_beq_iff _).mp (beq_iff_eq.mpr (bne_eq_false_iff_eq.mp hbr_ne))))

/-! ## 2. Stack `uc` Error Drop (`0x1b50..0x1bb0 -> 0x1bb4`) -/

@[expose] def Arm7UcDropBuf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (cap : Nat) : SepProp :=
  if cap = 0 then emp else ptsToUninit ptr cap ∗ m.Block ptr cap

@[expose] def Arm7StackUcSlots (sp0 ptrMk : BitVec 64) (capHdr : Nat) (ptrHdr : BitVec 64)
    (capEs : Nat) (ptrEs : BitVec 64) (capCt1 : Nat) (ptrCt1 : BitVec 64) : SepProp :=
  ptsToU64 (sp0 + 0x520#64) .full ptrMk ∗
  ptsToUninit (sp0 + 0x528#64) 8 ∗
  ptsToU64 (sp0 + 0x530#64) .full (BitVec.ofNat 64 capHdr) ∗
  ptsToU64 (sp0 + 0x538#64) .full ptrHdr ∗
  ptsToUninit (sp0 + 0x540#64) 8 ∗
  ptsToU64 (sp0 + 0x548#64) .full (BitVec.ofNat 64 capEs) ∗
  ptsToU64 (sp0 + 0x550#64) .full ptrEs ∗
  ptsToUninit (sp0 + 0x558#64) 8 ∗
  ptsToU64 (sp0 + 0x560#64) .full (BitVec.ofNat 64 capCt1) ∗
  ptsToU64 (sp0 + 0x568#64) .full ptrCt1 ∗
  ptsToUninit (sp0 + 0x570#64) 0x3a0

theorem forget_slot24 (sp0 : BitVec 64) (off : Nat) (w1 w2 : BitVec 64)
    (h64 : off + 24 ≤ 2 ^ 64 := by decide) :
    (ptsToUninit sp0 off ∗
      ptsToU64 (sp0 + BitVec.ofNat 64 off) .full w1 ∗
      ptsToU64 (sp0 + BitVec.ofNat 64 (off + 8)) .full w2 ∗
      ptsToUninit (sp0 + BitVec.ofNat 64 (off + 16)) 8) ⊢ |==> ptsToUninit sp0 (off + 24) := by
  have p2 := bupd_uninit_pair (sp0 + BitVec.ofNat 64 off + 8#64) 8 8 16
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using
      forget_u64 (sp0 + BitVec.ofNat 64 (off + 8)) w2)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using
      Carbon.bupd_intro (ptsToUninit (sp0 + BitVec.ofNat 64 (off + 16)) 8))
    rfl (by decide)
  have p1 := bupd_uninit_pair (sp0 + BitVec.ofNat 64 off) 8 16 24
    (forget_u64 _ w1) p2 rfl (by decide)
  exact bupd_uninit_pair sp0 off 24 (off + 24) (Carbon.bupd_intro _) p1 rfl h64

private theorem arm7_dealloc_1b9c {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrCt1 : BitVec 64) (capCt1 : Nat)
    (dec? : Option PolynomialDecoder) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hsub_d : deps.deallocSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcc63 : capCt1 < 2 ^ 63) (hpct1_ne : ptrCt1 ≠ 0#64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx28 : rb.x28 = pbPtr)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1b9c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x560 ∗
        ptsToU64 (sp0 + 0x560#64) .full (BitVec.ofNat 64 capCt1) ∗
        ptsToU64 (sp0 + 0x568#64) .full ptrCt1 ∗
        ptsToUninit (sp0 + 0x570#64) 0x3a0 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        Arm7UcDropBuf m ptrCt1 capCt1 ∗
        ptsToUninit pbPtr 0xb8 ∗
        Arm7DecOpenOwn m.Block pbPtr dec? rb.x22 ∗
        m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  dsimp only []
  have _hsp0_16 := sp0_align16_of rb0 hsp0 hsp980
  have _hven := hpl.ven_states_from_pb 0x1bac (by decide)
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr, x28 := pbPtr } := by
    cases rb; subst hsp hx19 hx28; rfl
  conv in regsOwn _ => rw [hrb]
  have hst910 : (ptsToUninit (rb0.sp - 0x980#64) 0x560 ∗
      ptsToU64 ((rb0.sp - 0x980#64) + 0x560#64) .full (BitVec.ofNat 64 capCt1) ∗
      ptsToU64 ((rb0.sp - 0x980#64) + 0x568#64) .full ptrCt1 ∗
      ptsToUninit ((rb0.sp - 0x980#64) + 0x570#64) 0x3a0) ⊢
      |==> ptsToUninit (rb0.sp - 0x980#64) 0x910 := by
    have p2 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x568#64) 8 0x3a0 0x3a8
      (forget_u64 _ ptrCt1)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
        Carbon.bupd_intro (ptsToUninit ((rb0.sp - 0x980#64) + 0x570#64) 0x3a0))
    have p1 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x560#64) 8 0x3a8 0x3b0
      (forget_u64 _ (BitVec.ofNat 64 capCt1))
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p2)
    exact bupd_uninit_pair (rb0.sp - 0x980#64) 0x560 0x3b0 0x910 (Carbon.bupd_intro _) p1
  dsimp only [Arm7UcDropBuf]
  sym_steps to 0x1ba0
  sym_branch hbr
  · have hc0 : capCt1 = 0 := cbz_zero_of_lt hcc63 hbr
    subst hc0; simp only [↓reduceIte, emp_sepConj]
    sym_steps to 0x1bb4
    refine reaches_bupd_in hst910 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (arm7ErrWitness_stateDecode 0#64 rb.x23 rb.x26 rb.x24 rfl)
      (by rw [← emp_sepConj (ptsToUninit pbPtr 0xb8)]; sep_frame; exact Entails.rfl) ?_
    exact jump_join
      (arm7_drop_dec_1bb4 deps rb0 _ pbPtr sretPtr dec? pb .stateDecode
        physAvail slotsAvail physNeed slotsNeed subSN pa sa hpl hcode hsp0 hsp980 hsret
        hsub_d herr (csStatesFrame_step hcsF _) rfl rfl rfl hpa hsa)
      (by sep_perm)
  · have hc_ne : capCt1 ≠ 0 := cbz_ne_zero hbr
    simp only [hc_ne, ↓reduceIte]
    sym_steps to 0x1bac
    refine reaches_bupd_in hst910 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    sym_call (dealloc_no_refund_ok deps ptrCt1 capCt1 pa sa)
    have hcs_c := ‹CalleeSavedPreserved _ _›
    have hcs1 := csStatesFrame_call hcsF hcs_c
    sym_steps to 0x1bb4
    refine reaches_rw_in
      (arm7ErrWitness_stateDecode 0#64 rb.x23 rb.x26 rb.x24 rfl)
      (by rw [← emp_sepConj (ptsToUninit pbPtr 0xb8)]; sep_frame; exact Entails.rfl) ?_
    refine jump_join
      (arm7_drop_dec_1bb4 deps rb0 _ pbPtr sretPtr dec? pb .stateDecode
        physAvail slotsAvail physNeed slotsNeed subSN pa sa hpl hcode hsp0 hsp980 hsret
        hsub_d herr (csStatesFrame_step hcs1 _) rfl rfl rfl hpa hsa)
      (by dsimp only []; sep_perm)

private theorem arm7_dealloc_1b88 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrEs ptrCt1 : BitVec 64) (capEs capCt1 : Nat)
    (dec? : Option PolynomialDecoder) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hsub_d : deps.deallocSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hces63 : capEs < 2 ^ 63) (hpes_ne : ptrEs ≠ 0#64)
    (hcc63 : capCt1 < 2 ^ 63) (hpct1_ne : ptrCt1 ≠ 0#64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx28 : rb.x28 = pbPtr)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1b88#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x548 ∗
        ptsToU64 (sp0 + 0x548#64) .full (BitVec.ofNat 64 capEs) ∗
        ptsToU64 (sp0 + 0x550#64) .full ptrEs ∗
        ptsToUninit (sp0 + 0x558#64) 8 ∗
        ptsToU64 (sp0 + 0x560#64) .full (BitVec.ofNat 64 capCt1) ∗
        ptsToU64 (sp0 + 0x568#64) .full ptrCt1 ∗
        ptsToUninit (sp0 + 0x570#64) 0x3a0 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        Arm7UcDropBuf m ptrEs capEs ∗ Arm7UcDropBuf m ptrCt1 capCt1 ∗
        ptsToUninit pbPtr 0xb8 ∗ Arm7DecOpenOwn m.Block pbPtr dec? rb.x22 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  dsimp only []
  have _hsp0_16 := sp0_align16_of rb0 hsp0 hsp980
  have _hven := hpl.ven_states_from_pb 0x1b98 (by decide)
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr, x28 := pbPtr } := by
    cases rb; subst hsp hx19 hx28; rfl
  conv in regsOwn _ => rw [hrb]
  have hf := forget_slot24 (rb0.sp - 0x980#64) 0x548 (BitVec.ofNat 64 capEs) ptrEs
  dsimp only [Arm7UcDropBuf]
  sym_steps to 0x1b8c
  sym_branch hbr
  · have hc0 : capEs = 0 := cbz_zero_of_lt hces63 hbr
    subst hc0; simp only [↓reduceIte, emp_sepConj]
    refine reaches_bupd_in hf (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    exact jump_join
      (arm7_dealloc_1b9c deps rb0 _ pbPtr sretPtr ptrCt1 capCt1 dec? pb
        physAvail slotsAvail physNeed slotsNeed subSN pa sa hpl hcode hsp0 hsp980 hsret hsub_d
        herr hcc63 hpct1_ne (csStatesFrame_step hcsF _) rfl rfl rfl hpa hsa)
      (by dsimp only [Arm7UcDropBuf]; sep_perm)
  · have hc_ne : capEs ≠ 0 := cbz_ne_zero hbr
    simp only [hc_ne, ↓reduceIte]
    sym_steps to 0x1b98
    refine reaches_bupd_in hf (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    sym_call (dealloc_no_refund_ok deps ptrEs capEs pa sa)
    have hcs_c := ‹CalleeSavedPreserved _ _›
    exact jump_join
      (arm7_dealloc_1b9c deps rb0 _ pbPtr sretPtr ptrCt1 capCt1 dec? pb
        physAvail slotsAvail physNeed slotsNeed subSN pa sa hpl hcode hsp0 hsp980 hsret hsub_d
        herr hcc63 hpct1_ne (csStatesFrame_step (csStatesFrame_call hcsF hcs_c) _)
        rfl rfl rfl hpa hsa)
      (by dsimp only [Arm7UcDropBuf]; sep_perm)

private theorem arm7_dealloc_1b74 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrHdr ptrEs ptrCt1 : BitVec 64)
    (capHdr capEs capCt1 : Nat) (dec? : Option PolynomialDecoder) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hsub_d : deps.deallocSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hch63 : capHdr < 2 ^ 63) (hph_ne : ptrHdr ≠ 0#64)
    (hces63 : capEs < 2 ^ 63) (hpes_ne : ptrEs ≠ 0#64)
    (hcc63 : capCt1 < 2 ^ 63) (hpct1_ne : ptrCt1 ≠ 0#64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx28 : rb.x28 = pbPtr)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1b74#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x530 ∗
        ptsToU64 (sp0 + 0x530#64) .full (BitVec.ofNat 64 capHdr) ∗
        ptsToU64 (sp0 + 0x538#64) .full ptrHdr ∗
        ptsToUninit (sp0 + 0x540#64) 8 ∗
        ptsToU64 (sp0 + 0x548#64) .full (BitVec.ofNat 64 capEs) ∗
        ptsToU64 (sp0 + 0x550#64) .full ptrEs ∗
        ptsToUninit (sp0 + 0x558#64) 8 ∗
        ptsToU64 (sp0 + 0x560#64) .full (BitVec.ofNat 64 capCt1) ∗
        ptsToU64 (sp0 + 0x568#64) .full ptrCt1 ∗
        ptsToUninit (sp0 + 0x570#64) 0x3a0 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        Arm7UcDropBuf m ptrHdr capHdr ∗ Arm7UcDropBuf m ptrEs capEs ∗ Arm7UcDropBuf m ptrCt1 capCt1 ∗
        ptsToUninit pbPtr 0xb8 ∗ Arm7DecOpenOwn m.Block pbPtr dec? rb.x22 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  dsimp only []
  have _hsp0_16 := sp0_align16_of rb0 hsp0 hsp980
  have _hven := hpl.ven_states_from_pb 0x1b84 (by decide)
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr, x28 := pbPtr } := by
    cases rb; subst hsp hx19 hx28; rfl
  conv in regsOwn _ => rw [hrb]
  have hf := forget_slot24 (rb0.sp - 0x980#64) 0x530 (BitVec.ofNat 64 capHdr) ptrHdr
  dsimp only [Arm7UcDropBuf]
  sym_steps to 0x1b78
  sym_branch hbr
  · have hc0 : capHdr = 0 := cbz_zero_of_lt hch63 hbr
    subst hc0; simp only [↓reduceIte, emp_sepConj]
    refine reaches_bupd_in hf (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    exact jump_join
      (arm7_dealloc_1b88 deps rb0 _ pbPtr sretPtr ptrEs ptrCt1 capEs capCt1 dec? pb
        physAvail slotsAvail physNeed slotsNeed subSN pa sa hpl hcode hsp0 hsp980 hsret hsub_d
        herr hces63 hpes_ne hcc63 hpct1_ne (csStatesFrame_step hcsF _) rfl rfl rfl hpa hsa)
      (by dsimp only [Arm7UcDropBuf]; sep_perm)
  · have hc_ne : capHdr ≠ 0 := cbz_ne_zero hbr
    simp only [hc_ne, ↓reduceIte]
    sym_steps to 0x1b84
    refine reaches_bupd_in hf (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    sym_call (dealloc_no_refund_ok deps ptrHdr capHdr pa sa)
    have hcs_c := ‹CalleeSavedPreserved _ _›
    exact jump_join
      (arm7_dealloc_1b88 deps rb0 _ pbPtr sretPtr ptrEs ptrCt1 capEs capCt1 dec? pb
        physAvail slotsAvail physNeed slotsNeed subSN pa sa hpl hcode hsp0 hsp980 hsret hsub_d
        herr hces63 hpes_ne hcc63 hpct1_ne (csStatesFrame_step (csStatesFrame_call hcsF hcs_c) _)
        rfl rfl rfl hpa hsa)
      (by dsimp only [Arm7UcDropBuf]; sep_perm)

theorem arm7_drop_uc_1b60 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrMk ptrHdr ptrEs ptrCt1 : BitVec 64)
    (capMk capHdr capEs capCt1 : Nat) (dec? : Option PolynomialDecoder) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hsub_d : deps.deallocSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcmk63 : capMk < 2 ^ 63) (hpmk_ne : ptrMk ≠ 0#64)
    (hch63 : capHdr < 2 ^ 63) (hph_ne : ptrHdr ≠ 0#64)
    (hces63 : capEs < 2 ^ 63) (hpes_ne : ptrEs ≠ 0#64)
    (hcc63 : capCt1 < 2 ^ 63) (hpct1_ne : ptrCt1 ≠ 0#64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx24 : rb.x24 = BitVec.ofNat 64 capMk) (hx28 : rb.x28 = pbPtr)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1b60#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x520 ∗
        Arm7StackUcSlots sp0 ptrMk capHdr ptrHdr capEs ptrEs capCt1 ptrCt1 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        Arm7UcDropBuf m ptrMk capMk ∗ Arm7UcDropBuf m ptrHdr capHdr ∗
        Arm7UcDropBuf m ptrEs capEs ∗ Arm7UcDropBuf m ptrCt1 capCt1 ∗
        ptsToUninit pbPtr 0xb8 ∗ Arm7DecOpenOwn m.Block pbPtr dec? rb.x22 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  dsimp only [Arm7StackUcSlots]
  have _hsp0_16 := sp0_align16_of rb0 hsp0 hsp980
  have _hven := hpl.ven_states_from_pb 0x1b70 (by decide)
  have hrb : rb =
      { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr, x24 := BitVec.ofNat 64 capMk, x28 := pbPtr } := by
    cases rb; subst hsp hx19 hx24 hx28; rfl
  conv in regsOwn _ => rw [hrb]
  have hf : (ptsToUninit (rb0.sp - 0x980#64) 0x520 ∗
      ptsToU64 ((rb0.sp - 0x980#64) + 0x520#64) .full ptrMk ∗
      ptsToUninit ((rb0.sp - 0x980#64) + 0x528#64) 8) ⊢
      |==> ptsToUninit (rb0.sp - 0x980#64) 0x530 := by
    have p1 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x520#64) 8 8 16
      (forget_u64 _ ptrMk)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
        Carbon.bupd_intro (ptsToUninit ((rb0.sp - 0x980#64) + 0x528#64) 8))
    exact bupd_uninit_pair (rb0.sp - 0x980#64) 0x520 16 0x530 (Carbon.bupd_intro _) p1
  dsimp only [Arm7UcDropBuf]
  sym_steps to 0x1b60
  sym_branch hbr
  · have hc0 : capMk = 0 := cbz_zero_of_lt hcmk63 hbr
    subst hc0; simp only [↓reduceIte, emp_sepConj]
    refine reaches_bupd_in hf (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    exact jump_join
      (arm7_dealloc_1b74 deps rb0 _ pbPtr sretPtr ptrHdr ptrEs ptrCt1 capHdr capEs capCt1 dec? pb
        physAvail slotsAvail physNeed slotsNeed subSN pa sa hpl hcode hsp0 hsp980 hsret hsub_d
        herr hch63 hph_ne hces63 hpes_ne hcc63 hpct1_ne (csStatesFrame_step hcsF _) rfl rfl rfl hpa hsa)
      (by dsimp only [Arm7UcDropBuf]; sep_perm)
  · have hc_ne : capMk ≠ 0 := cbz_ne_zero hbr
    simp only [hc_ne, ↓reduceIte]
    sym_steps to 0x1b70
    refine reaches_bupd_in hf (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    sym_call (dealloc_no_refund_ok deps ptrMk capMk pa sa)
    have hcs_c := ‹CalleeSavedPreserved _ _›
    exact jump_join
      (arm7_dealloc_1b74 deps rb0 _ pbPtr sretPtr ptrHdr ptrEs ptrCt1 capHdr capEs capCt1 dec? pb
        physAvail slotsAvail physNeed slotsNeed subSN pa sa hpl hcode hsp0 hsp980 hsret hsub_d
        herr hch63 hph_ne hces63 hpes_ne hcc63 hpct1_ne
        (csStatesFrame_step (csStatesFrame_call hcsF hcs_c) _)
        rfl rfl rfl hpa hsa)
      (by dsimp only [Arm7UcDropBuf]; sep_perm)

theorem arm7_drop_uc_1b54 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrRk ptrMk ptrHdr ptrEs ptrCt1 : BitVec 64)
    (capRk capMk capHdr capEs capCt1 : Nat) (dec? : Option PolynomialDecoder) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hsub_d : deps.deallocSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (_hcrk_ne : capRk ≠ 0) (_hcrk63 : capRk < 2 ^ 63) (hprk_ne : ptrRk ≠ 0#64)
    (hcmk63 : capMk < 2 ^ 63) (hpmk_ne : ptrMk ≠ 0#64)
    (hch63 : capHdr < 2 ^ 63) (hph_ne : ptrHdr ≠ 0#64)
    (hces63 : capEs < 2 ^ 63) (hpes_ne : ptrEs ≠ 0#64)
    (hcc63 : capCt1 < 2 ^ 63) (hpct1_ne : ptrCt1 ≠ 0#64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx1 : rb.x1 = BitVec.ofNat 64 capRk) (hx19 : rb.x19 = sretPtr)
    (hx24 : rb.x24 = BitVec.ofNat 64 capMk) (hx27 : rb.x27 = ptrRk) (hx28 : rb.x28 = pbPtr)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1b54#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x520 ∗
        Arm7StackUcSlots sp0 ptrMk capHdr ptrHdr capEs ptrEs capCt1 ptrCt1 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        ptsToUninit ptrRk capRk ∗ m.Block ptrRk capRk ∗
        Arm7UcDropBuf m ptrMk capMk ∗ Arm7UcDropBuf m ptrHdr capHdr ∗
        Arm7UcDropBuf m ptrEs capEs ∗ Arm7UcDropBuf m ptrCt1 capCt1 ∗
        ptsToUninit pbPtr 0xb8 ∗ Arm7DecOpenOwn m.Block pbPtr dec? rb.x22 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  dsimp only []
  have _hsp0_16 := sp0_align16_of rb0 hsp0 hsp980
  have _hven := hpl.ven_states_from_pb 0x1b5c (by decide)
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x1 := BitVec.ofNat 64 capRk, x19 := sretPtr,
        x24 := BitVec.ofNat 64 capMk, x27 := ptrRk, x28 := pbPtr } := by
    cases rb; subst hsp hx1 hx19 hx24 hx27 hx28; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x1b5c
  sym_call (dealloc_no_refund_ok deps ptrRk capRk pa sa)
  have hcs_c := ‹CalleeSavedPreserved _ _›
  exact jump_join
    (arm7_drop_uc_1b60 deps rb0 _ pbPtr sretPtr ptrMk ptrHdr ptrEs ptrCt1
      capMk capHdr capEs capCt1 dec? pb physAvail slotsAvail physNeed slotsNeed subSN pa sa
      hpl hcode hsp0 hsp980 hsret hsub_d herr hcmk63 hpmk_ne hch63 hph_ne hces63 hpes_ne
      hcc63 hpct1_ne (csStatesFrame_step (csStatesFrame_call hcsF hcs_c) _)
      rfl rfl rfl rfl hpa hsa)
    (by dsimp only []; sep_perm)

theorem arm7_drop_uc_1b50 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrRk ptrMk ptrHdr ptrEs ptrCt1 : BitVec 64)
    (capRk capMk capHdr capEs capCt1 : Nat) (dec? : Option PolynomialDecoder) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hsub_d : deps.deallocSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcrk63 : capRk < 2 ^ 63) (hprk_ne : ptrRk ≠ 0#64)
    (hcmk63 : capMk < 2 ^ 63) (hpmk_ne : ptrMk ≠ 0#64)
    (hch63 : capHdr < 2 ^ 63) (hph_ne : ptrHdr ≠ 0#64)
    (hces63 : capEs < 2 ^ 63) (hpes_ne : ptrEs ≠ 0#64)
    (hcc63 : capCt1 < 2 ^ 63) (hpct1_ne : ptrCt1 ≠ 0#64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx1 : rb.x1 = BitVec.ofNat 64 capRk) (hx19 : rb.x19 = sretPtr)
    (hx24 : rb.x24 = BitVec.ofNat 64 capMk) (hx27 : rb.x27 = ptrRk) (hx28 : rb.x28 = pbPtr)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1b50#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x520 ∗
        Arm7StackUcSlots sp0 ptrMk capHdr ptrHdr capEs ptrEs capCt1 ptrCt1 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        Arm7UcDropBuf m ptrRk capRk ∗ Arm7UcDropBuf m ptrMk capMk ∗ Arm7UcDropBuf m ptrHdr capHdr ∗
        Arm7UcDropBuf m ptrEs capEs ∗ Arm7UcDropBuf m ptrCt1 capCt1 ∗
        ptsToUninit pbPtr 0xb8 ∗ Arm7DecOpenOwn m.Block pbPtr dec? rb.x22 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  dsimp only [Arm7UcDropBuf]
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x1 := BitVec.ofNat 64 capRk, x19 := sretPtr,
        x24 := BitVec.ofNat 64 capMk, x27 := ptrRk, x28 := pbPtr } := by
    cases rb; subst hsp hx1 hx19 hx24 hx27 hx28; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x1b50
  sym_branch hbr
  · have hc0 : capRk = 0 := cbz_zero_of_lt hcrk63 hbr
    subst hc0; simp only [↓reduceIte, emp_sepConj]
    exact jump_join
      (arm7_drop_uc_1b60 deps rb0 _ pbPtr sretPtr ptrMk ptrHdr ptrEs ptrCt1
        capMk capHdr capEs capCt1 dec? pb physAvail slotsAvail physNeed slotsNeed subSN pa sa
        hpl hcode hsp0 hsp980 hsret hsub_d herr hcmk63 hpmk_ne hch63 hph_ne hces63 hpes_ne
        hcc63 hpct1_ne (csStatesFrame_step hcsF _) rfl rfl rfl rfl hpa hsa)
      (by dsimp only [Arm7UcDropBuf]; sep_perm)
  · have hc_ne : capRk ≠ 0 := cbz_ne_zero hbr
    simp only [hc_ne, ↓reduceIte]
    exact jump_join
      (arm7_drop_uc_1b54 deps rb0 _ pbPtr sretPtr ptrRk ptrMk ptrHdr ptrEs ptrCt1
        capRk capMk capHdr capEs capCt1 dec? pb physAvail slotsAvail physNeed slotsNeed subSN pa sa
        hpl hcode hsp0 hsp980 hsret hsub_d herr hc_ne hcrk63 hprk_ne hcmk63 hpmk_ne
        hch63 hph_ne hces63 hpes_ne hcc63 hpct1_ne
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl hpa hsa)
      (by dsimp only [Arm7UcDropBuf]; sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm7b
