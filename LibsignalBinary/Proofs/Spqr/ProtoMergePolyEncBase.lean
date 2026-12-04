/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Prost -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolynomialEncoder` Base Exit, Dealloc, Tag 1, & Skip Helpers (`ProtoMergePolyEncBase`)

Unified error exits (`0x7c`, `0x74`, `0x344`), scratch-`Vec<u8>` dealloc paths (`0x2c0`, `0x304`),
tag 1 (`idx: u32`), unknown-tag `skip_field`, and push helpers for `ProtoMergePolyEnc` over both
`.linear` (`MallocngIface`) and `.canon` (`DeserHeap0`) in `LibsignalBinary`
Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergePolyEncBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU32 ptsToU64 ptsToUninit emp emp_sepConj regsOwn StackBelow Reaches
  sepExists_intro pure_sepConj_intro_left sepConj_mono_left
  bupd_mono bupd_frame_r length_leBytes64)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder pbToProtoPolyEncoder)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr
  decodeVarint decodeKey skipField mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (decodeVarint_length_lt
  mergeLoopBin protoPrefixStep_polynomialEncoder_mergeField)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  ProtoPolyEncoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (PolynomialEncoderPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergePolyEncoderAtom skipField_suffix
  ProstSubCursorOwn prostErrStepPhys prostErrStepSlots prostDecodeErrOwn_mono)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers veneerAt_of_all)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (CsAboveX25 SavedFrame160X25
  regs_x25_norm regs_with_x0 regs_with_x0_x1 w_lsr3_trunc_eq err_ptr_ne_zero
  reaches_forget_sub_cursor join_pts_8_1_1 nonown_init_append spFrame_align16)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeUint32_ne mergeUint32_err mergeUint32_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyVec (spFrame160_bounds
  errOff32_uninit_tail errOff32_box_to_uninit uninit80_join
  spqrByteVecOwn_empty_unpack cap_eq_zero_of_cbz cap_ne_zero_of_not_cbz scratch24_hdr_to_uninit
  scratch24_q_u64_to_uninit spqrByteVecOwn_unpack_q_u64 uninit_push_slot_split elem_slot_bound)
open LibsignalBinary.Proofs.Spqr.PoolAlloc4b1 (polyCapAt)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode msgPhysNeedU msgSlotsNeedU
  LoopBudgetU loopBudgetU_has_step_lin loopU_step_not_canon loopU_err_of_field loopU_ok_of_field
  MaybeExactNestedByteVecOwn PolyEncFlexOwn polyEncFlexOwn_to_own
  prostMessageMergeUnifiedSpec SpqrProtoCodecDepsU
  err_from_uninit_u_ok err_push_wrap_u_ok sub_decode_varint_u_ok sub_skip_field_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (stackNeedU_varint_le loopBudgetU_varint_le
  maybeExactNestedByteVec_push polyEncStepCanon)

@[expose] def polyEncoderCallOffs : List Nat :=
  [0x34, 0x74, 0xb4, 0x108, 0x124, 0x168, 0x184, 0x1b8, 0x1d8, 0x258, 0x294, 0x2b8, 0x2d8, 0x31c, 0x344]

section PolynomialEncoderBase

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : PolynomialEncoder) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

theorem peFlexOwn_intro (exact : Bool) (pb : PolynomialEncoder) (pad : List (BitVec 8))
    (hb : msgPtr.toNat + 0x38 ≤ 2 ^ 64) (hp : pad.length = 4) :
    (MaybeExactNestedByteVecOwn exact block msgPtr pb.pts ∗
      MaybeExactNestedByteVecOwn exact block (msgPtr + 0x18#64) pb.polys ∗
      ptsToU32 (msgPtr + 0x30#64) .full pb.idx ∗
      ptsTo (msgPtr + 0x34#64) .full pad) ⊢
      PolyEncFlexOwn exact block msgPtr pb := by
  unfold PolyEncFlexOwn pbToProtoPolyEncoder
  refine Entails.trans ?_ (sepExists_intro _ pad)
  exact pure_sepConj_intro_left ⟨hb, hp⟩ Entails.rfl

theorem peOwn_intro (pb : PolynomialEncoder) (pad : List (BitVec 8))
    (hb : msgPtr.toNat + 0x38 ≤ 2 ^ 64) (hp : pad.length = 4) :
    (SpqrNestedByteVecOwn block msgPtr .full pb.pts ∗
      SpqrNestedByteVecOwn block (msgPtr + 0x18#64) .full pb.polys ∗
      ptsToU32 (msgPtr + 0x30#64) .full pb.idx ∗
      ptsTo (msgPtr + 0x34#64) .full pad) ⊢
      PolynomialEncoderPBOwn block msgPtr .full pb := by
  unfold PolynomialEncoderPBOwn ProtoPolyEncoderOwn pbToProtoPolyEncoder
  refine Entails.trans ?_ (sepExists_intro _ pad)
  exact pure_sepConj_intro_left ⟨hb, hp⟩ Entails.rfl

abbrev pePost (wt : WireType) (rb0 : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
    StackBelow rb0.sp (deps.stackNeedU 0 5424) ∗
    (prostMessageMergeUnifiedSpec (fun b p _ d => PolyEncFlexOwn (mode == .canon) b p d)
      PolynomialEncoderPBOwn PolynomialEncoder.mergeField
      heap block wt 98 1 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      (msgPhysNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98)
      (msgSlotsNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98)
      (deps.stackNeedU 0 5424)).post rb0 rb'

abbrev PeIH (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs) (fuel : Nat) : Prop :=
  ∀ (curM : PolynomialEncoder) (cur : List (BitVec 8)) (curPhys curSlots : Nat) (rb : MachineRegs),
    cur.length - (rest0.length - len.toNat) ≤ fuel → cur.length ≤ rest0.length →
    curM.pts.length + cur.length ≤ deps.maxVecCap →
    curM.polys.length + cur.length ≤ deps.maxVecCap →
    rb.sp = rb0.sp - 160#64 → rb.x19 = bufPtrPtr → rb.x20 = msgPtr → rb.x21 = slicePtr →
    rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat) →
    rb.x23 = 1#64 → rb.x24 = 24#64 → CsAboveX25 rb0 rb →
    mergeLoopBin PolynomialEncoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
      mergeLoopBin PolynomialEncoder.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97 →
    LoopBudgetU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 98 () curM cur (rest0.length - len.toNat) 97 curPhys curSlots →
    Reaches onExit (pl.atomAddr mergePolyEncoderAtom.id + 0xa4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 160#64) (deps.stackNeedU 0 5424 - 160) ∗
        ptsToUninit (rb0.sp - 160#64) 8 ∗ ptsToUninit ((rb0.sp - 160#64) + 8#64) 24 ∗
        ptsToUninit ((rb0.sp - 160#64) + 32#64) 48 ∗ SavedFrame160X25 (rb0.sp - 160#64) rb0 ∗
        PolyEncFlexOwn (mode == .canon) block msgPtr curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (pePost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0)

set_option linter.unusedSectionVars false in
theorem pe_err7c (hlin : mode = .linear) (wt : WireType) (mErr : PolynomialEncoder)
    (pa' sa' : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyEncoderAtom pl)
    (hmm : mergeMessage PolynomialEncoder.mergeField wt msg bs 98 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 160 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 160#64) (hcs0 : CsAboveX25 rb0 rb)
    (hpa' : physAvail - msgPhysNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98 ≤ pa')
    (hsa' : slotsAvail - msgSlotsNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98 ≤ sa') :
    Reaches onExit (pl.atomAddr mergePolyEncoderAtom.id + 0x7c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 160#64) (deps.stackNeedU 0 5424 - 160) ∗
        ptsToUninit (rb0.sp - 160#64) 8 ∗ ptsToUninit ((rb0.sp - 160#64) + 8#64) 24 ∗
        ptsToUninit ((rb0.sp - 160#64) + 32#64) 48 ∗ SavedFrame160X25 (rb0.sp - 160#64) rb0 ∗
        PolynomialEncoderPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb.x1 1 ∗ heap pa' sa')
      (pePost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
  subst hlin
  have ⟨hsp_al, _, _, _⟩ := spFrame_align16 160 hsp0 hsp_bound
  unfold pePost prostMessageMergeUnifiedSpec; rw [hmm]
  rcases hcs0 with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 160#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sep_rw [Entails.of_eq (uninit80_join (rb0.sp - 160#64))]
  dsimp only [SavedFrame160X25]; sym_steps; sym_stack_free; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ mErr))
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ pa'))
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ sa'))
  have hp := And.intro hpa' hsa'; sep_frame

theorem pe_err74 (hlin : mode = .linear) (wt : WireType) (mErr : PolynomialEncoder)
    (initBytes : List (BitVec 8)) (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyEncoderAtom pl)
    (hven : AtomNoVeneers pl mergePolyEncoderAtom.id polyEncoderCallOffs)
    (hmm : mergeMessage PolynomialEncoder.mergeField wt msg bs 98 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 160 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 160#64) (hx0 : rb.x0 = (rb0.sp - 160#64) + 32#64) (hcs0 : CsAboveX25 rb0 rb)
    (hinit : initBytes.length ≤ 48 ∧ 8 ≤ initBytes.length ∧
      ∃ k : Nat, k < 11 ∧ initBytes.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k))
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98 ≤ sa - prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergePolyEncoderAtom.id + 0x74#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 160#64) (deps.stackNeedU 0 5424 - 160) ∗
        ptsToUninit (rb0.sp - 160#64) 8 ∗ ptsToUninit ((rb0.sp - 160#64) + 8#64) 24 ∗
        ptsTo ((rb0.sp - 160#64) + 32#64) .full initBytes ∗
        ptsToUninit (((rb0.sp - 160#64) + 32#64) + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗
        SavedFrame160X25 (rb0.sp - 160#64) rb0 ∗ PolynomialEncoderPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa)
      (pePost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
  subst hlin
  have hv74 := veneerAt_of_all hven (off := 0x74); have hstk := deps.baseCalleeStack_bounds
  have ⟨hsp_al, _, _, _, herr48, _, _⟩ := spFrame160_bounds hsp0 hsp_bound
  obtain ⟨hl48, hl8, hkind⟩ := hinit
  have hneed_le : 32 + deps.allocStack ≤ deps.stackNeedU 0 5424 - 160 := by
    dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 160#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  rw [errOff32_uninit_tail (rb0.sp - 160#64) initBytes.length]
  sym_call (err_from_uninit_u_ok deps rfl ((rb0.sp - 160#64) + 32#64) initBytes 1 pa sa)
  sym_steps to 0x7c; sym_bind_regs rb7c
  exact Reaches.mono_pre (by sep_perm) (pe_err7c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
    physAvail slotsAvail rfl wt mErr (pa - prostErrStepPhys) (sa - prostErrStepSlots) e rb0 rb7c
    hcode hmm hsp0 hsp_bound rfl (hcs0.of_sym_call rb7c hcs) hpa' hsa')

theorem pe_err344 (hlin : mode = .linear) (wt : WireType) (mErr : PolynomialEncoder) (boxPtr : BitVec 64)
    (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyEncoderAtom pl)
    (hven : AtomNoVeneers pl mergePolyEncoderAtom.id polyEncoderCallOffs)
    (hmm : mergeMessage PolynomialEncoder.mergeField wt msg bs 98 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 160 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 160#64) (hx0 : rb.x0 = (rb0.sp - 160#64) + 32#64) (hcs0 : CsAboveX25 rb0 rb)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98 ≤ sa - prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergePolyEncoderAtom.id + 0x344#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 160#64) (deps.stackNeedU 0 5424 - 160) ∗
        ptsToUninit (rb0.sp - 160#64) 8 ∗ ptsToUninit ((rb0.sp - 160#64) + 8#64) 24 ∗
        ptsToU64 ((rb0.sp - 160#64) + 32#64) .full boxPtr ∗
        ptsToUninit (((rb0.sp - 160#64) + 32#64) + 8#64) 40 ∗
        SavedFrame160X25 (rb0.sp - 160#64) rb0 ∗ PolynomialEncoderPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block boxPtr 0 ∗ heap pa sa)
      (pePost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
  subst hlin
  have hv344 := veneerAt_of_all hven (off := 0x344); have hstk := deps.baseCalleeStack_bounds
  have ⟨hsp_al, _, _, _, _, _, _⟩ := spFrame160_bounds hsp0 hsp_bound
  have hneed_le : 176 + Nat.max deps.allocStack deps.reallocStack ≤ deps.stackNeedU 0 5424 - 160 := by
    dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
  let entry : ProstStackEntry := ⟨rb.x1, rb.x2, rb.x3, rb.x4⟩
  have hpure_push : rb.x0 = (rb0.sp - 160#64) + 32#64 ∧ rb.x1 = entry.msgPtr ∧ rb.x2 = entry.msgLen ∧
      rb.x3 = entry.fieldPtr ∧ rb.x4 = entry.fieldLen ∧ (0 : Nat) ≤ 5 ∧ prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa :=
    ⟨hx0, rfl, rfl, rfl, rfl, by decide, hp_step, hs_step⟩
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 160#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_call (err_push_wrap_u_ok deps rfl ((rb0.sp - 160#64) + 32#64) boxPtr entry 0 pa sa)
  sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
  sym_steps to 0x7c; sym_bind_regs rb7c
  refine Reaches.bupd_left (Entails.trans
    (by sep_frame; exact Entails.rfl : _ ⊢
      (ptsToU64 ((rb0.sp - 160#64) + 32#64) .full boxPtr ∗
        ptsToUninit (((rb0.sp - 160#64) + 32#64) + 8#64) 40) ∗ _)
    (Entails.trans (sepConj_mono_left _ (errOff32_box_to_uninit (rb0.sp - 160#64) boxPtr))
      (bupd_frame_r _ _))) ?_
  exact Reaches.mono_pre (by sep_perm) (pe_err7c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
    physAvail slotsAvail rfl wt mErr pa' sa' e rb0 rb7c hcode hmm hsp0 hsp_bound rfl
    (hcs0.of_sym_call rb7c hcs) (by omega) (by omega))

set_option linter.unusedSectionVars false in
theorem pe_err2c0 (hlin : mode = .linear) (mErr : PolynomialEncoder) (boxPtr : BitVec 64)
    (pa' sa' : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyEncoderAtom pl)
    (hven : AtomNoVeneers pl mergePolyEncoderAtom.id polyEncoderCallOffs)
    (hmm : mergeMessage PolynomialEncoder.mergeField .lengthDelimited msg bs 98 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 160 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 160#64) (hx0 : rb.x0 = boxPtr) (hcs0 : CsAboveX25 rb0 rb)
    (hp_step : prostErrStepPhys ≤ pa') (hs_step : prostErrStepSlots ≤ sa')
    (hpa' : physAvail - msgPhysNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys 1 .lengthDelimited () msg bs 98 ≤ pa' - prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepSlots deps.errSlots 1 .lengthDelimited () msg bs 98 ≤ sa' - prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergePolyEncoderAtom.id + 0x2c0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 160#64) (deps.stackNeedU 0 5424 - 160) ∗
        ptsToUninit (rb0.sp - 160#64) 8 ∗ SpqrByteVecOwn block ((rb0.sp - 160#64) + 8#64) .full [] ∗
        ptsToUninit ((rb0.sp - 160#64) + 32#64) 48 ∗ SavedFrame160X25 (rb0.sp - 160#64) rb0 ∗
        PolynomialEncoderPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block boxPtr 0 ∗ heap pa' sa')
      (pePost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  subst hlin
  have hv2d8 := veneerAt_of_all hven (off := 0x2d8); have hstk := deps.baseCalleeStack_bounds
  have ⟨hsp_al, _, hb_sc24, _, _, _, _⟩ := spFrame160_bounds hsp0 hsp_bound
  have hneed_fr : deps.freeStack ≤ deps.stackNeedU 0 5424 - 160 := by
    dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
  sep_rw [spqrByteVecOwn_empty_unpack block (rb0.sp - 160#64)]
  sym_open_inv as ⟨cap, bufPtr, _, hcap63, hbnz⟩
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 160#64, x0 := boxPtr } := by cases rb; subst hrb_sp hx0; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x2c4; sym_branch hcap0
  · have hc0 := cap_eq_zero_of_cbz hcap63 (by simpa using hcap0)
    simp only [hc0, ↓reduceIte, emp_sepConj]
    refine Reaches.bupd_left (Entails.trans
      (by sep_frame; exact Entails.rfl : _ ⊢
        (ptsToU64 ((rb0.sp - 160#64) + 8#64) .full (BitVec.ofNat 64 0) ∗
          ptsToU64 ((rb0.sp - 160#64) + 16#64) .full bufPtr ∗
          ptsToU64 ((rb0.sp - 160#64) + 24#64) .full 0#64) ∗ _)
      (Entails.trans (sepConj_mono_left _ (scratch24_hdr_to_uninit (rb0.sp - 160#64) _ _ _ hb_sc24))
        (bupd_frame_r _ _))) ?_
    sym_steps to 0x344; sym_bind_regs rb344
    exact Reaches.mono_pre (by sep_perm) (pe_err344 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
      physAvail slotsAvail rfl .lengthDelimited mErr boxPtr pa' sa' e rb0 rb344 hcode hven hmm hsp0 hsp_bound
      rfl rfl (hcs0.of_step rb344) hp_step hs_step hpa' hsa')
  · have hc_nz := cap_ne_zero_of_not_cbz (by simpa using hcap0)
    simp only [hc_nz, ↓reduceIte]; sym_steps to 0x2d8
    sym_call (deps.dealloc_ok rfl bufPtr cap pa' sa')
    refine Reaches.bupd_left (Entails.trans
      (by sep_frame; exact Entails.rfl : _ ⊢
        (ptsToU64 ((rb0.sp - 160#64) + 8#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 ((rb0.sp - 160#64) + 16#64) .full bufPtr ∗
          ptsToU64 ((rb0.sp - 160#64) + 24#64) .full 0#64) ∗ _)
      (Entails.trans (sepConj_mono_left _ (scratch24_hdr_to_uninit (rb0.sp - 160#64) _ _ _ hb_sc24))
        (bupd_frame_r _ _))) ?_
    sym_steps to 0x344; sym_bind_regs rb344
    exact Reaches.mono_pre (by sep_perm) (pe_err344 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
      physAvail slotsAvail rfl .lengthDelimited mErr boxPtr pa' sa' e rb0 rb344 hcode hven hmm hsp0 hsp_bound
      rfl rfl (hcs0.of_sym_call rb344 hcs) hp_step hs_step hpa' hsa')

set_option linter.unusedSectionVars false in
theorem pe_err304 (hlin : mode = .linear) (mErr : PolynomialEncoder) (boxPtr : BitVec 64)
    (pa' sa' : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyEncoderAtom pl)
    (hven : AtomNoVeneers pl mergePolyEncoderAtom.id polyEncoderCallOffs)
    (hmm : mergeMessage PolynomialEncoder.mergeField .lengthDelimited msg bs 98 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 160 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 160#64) (hx0 : rb.x0 = boxPtr) (hcs0 : CsAboveX25 rb0 rb)
    (hp_step : prostErrStepPhys ≤ pa') (hs_step : prostErrStepSlots ≤ sa')
    (hpa' : physAvail - msgPhysNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys 1 .lengthDelimited () msg bs 98 ≤ pa' - prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepSlots deps.errSlots 1 .lengthDelimited () msg bs 98 ≤ sa' - prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergePolyEncoderAtom.id + 0x304#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 160#64) (deps.stackNeedU 0 5424 - 160) ∗
        ptsToUninit (rb0.sp - 160#64) 8 ∗ SpqrByteVecOwn block ((rb0.sp - 160#64) + 8#64) .full [] ∗
        ptsToUninit ((rb0.sp - 160#64) + 32#64) 48 ∗ SavedFrame160X25 (rb0.sp - 160#64) rb0 ∗
        PolynomialEncoderPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block boxPtr 0 ∗ heap pa' sa')
      (pePost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  subst hlin
  have hv31c := veneerAt_of_all hven (off := 0x31c); have hstk := deps.baseCalleeStack_bounds
  have ⟨hsp_al, _, hb_sc24, _, _, _, _⟩ := spFrame160_bounds hsp0 hsp_bound
  have hneed_fr : deps.freeStack ≤ deps.stackNeedU 0 5424 - 160 := by
    dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
  sep_rw [spqrByteVecOwn_empty_unpack block (rb0.sp - 160#64)]
  sym_open_inv as ⟨cap, bufPtr, _, hcap63, hbnz⟩
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 160#64, x0 := boxPtr } := by cases rb; subst hrb_sp hx0; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x308; sym_branch hcap0
  · have hc0 := cap_eq_zero_of_cbz hcap63 (by simpa using hcap0)
    simp only [hc0, ↓reduceIte, emp_sepConj]
    refine Reaches.bupd_left (Entails.trans
      (by sep_frame; exact Entails.rfl : _ ⊢
        (ptsToU64 ((rb0.sp - 160#64) + 8#64) .full (BitVec.ofNat 64 0) ∗
          ptsToU64 ((rb0.sp - 160#64) + 16#64) .full bufPtr ∗
          ptsToU64 ((rb0.sp - 160#64) + 24#64) .full 0#64) ∗ _)
      (Entails.trans (sepConj_mono_left _ (scratch24_hdr_to_uninit (rb0.sp - 160#64) _ _ _ hb_sc24))
        (bupd_frame_r _ _))) ?_
    sym_steps to 0x344; sym_bind_regs rb344
    exact Reaches.mono_pre (by sep_perm) (pe_err344 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
      physAvail slotsAvail rfl .lengthDelimited mErr boxPtr pa' sa' e rb0 rb344 hcode hven hmm hsp0 hsp_bound
      rfl rfl (hcs0.of_step rb344) hp_step hs_step hpa' hsa')
  · have hc_nz := cap_ne_zero_of_not_cbz (by simpa using hcap0)
    simp only [hc_nz, ↓reduceIte]; sym_steps to 0x31c
    sym_call (deps.dealloc_ok rfl bufPtr cap pa' sa')
    refine Reaches.bupd_left (Entails.trans
      (by sep_frame; exact Entails.rfl : _ ⊢
        (ptsToU64 ((rb0.sp - 160#64) + 8#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 ((rb0.sp - 160#64) + 16#64) .full bufPtr ∗
          ptsToU64 ((rb0.sp - 160#64) + 24#64) .full 0#64) ∗ _)
      (Entails.trans (sepConj_mono_left _ (scratch24_hdr_to_uninit (rb0.sp - 160#64) _ _ _ hb_sc24))
        (bupd_frame_r _ _))) ?_
    sym_steps to 0x344; sym_bind_regs rb344
    exact Reaches.mono_pre (by sep_perm) (pe_err344 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
      physAvail slotsAvail rfl .lengthDelimited mErr boxPtr pa' sa' e rb0 rb344 hcode hven hmm hsp0 hsp_bound
      rfl rfl (hcs0.of_sym_call rb344 hcs) hp_step hs_step hpa' hsa')

set_option linter.unusedSectionVars false in
theorem pe_tag1 (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyEncoderAtom pl)
    (hven : AtomNoVeneers pl mergePolyEncoderAtom.id polyEncoderCallOffs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 160 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.maxWireLen) (hdv0 : decodeVarint bs = .ok (len, rest0))
    (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
    (fuel : Nat) (ih : PeIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : PolynomialEncoder) (cur rest : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType)
    (curPhys curSlots : Nat) (rb : MachineRegs)
    (hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1) (hcur_le : cur.length ≤ rest0.length)
    (hpts_cur : curM.pts.length + cur.length ≤ deps.maxVecCap)
    (hpolys_cur : curM.polys.length + cur.length ≤ deps.maxVecCap)
    (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
    (hwt0 : ((keyVal &&& 7#64) == 0#64) = true ↔ wt_f = .varint)
    (hdk : decodeKey cur = .ok ((1#32, wt_f), rest))
    (hrb_sp : rb.sp = rb0.sp - 160#64) (hx0 : rb.x0 = keyVal &&& 7#64)
    (hx19 : rb.x19 = bufPtrPtr) (hx20 : rb.x20 = msgPtr) (hx21 : rb.x21 = slicePtr)
    (hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat))
    (hx23 : rb.x23 = 1#64) (hx24 : rb.x24 = 24#64) (hcs_dv : CsAboveX25 rb0 rb)
    (hloop_eq : mergeLoopBin PolynomialEncoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
      mergeLoopBin PolynomialEncoder.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97)
    (hb : LoopBudgetU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 98 () curM cur (rest0.length - len.toNat) 97 curPhys curSlots) :
    Reaches onExit (pl.atomAddr mergePolyEncoderAtom.id + 0x1b0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 160#64) (deps.stackNeedU 0 5424 - 160) ∗
        ptsToUninit (rb0.sp - 160#64) 8 ∗ ptsToUninit ((rb0.sp - 160#64) + 8#64) 24 ∗
        ptsToUninit ((rb0.sp - 160#64) + 32#64) 48 ∗ SavedFrame160X25 (rb0.sp - 160#64) rb0 ∗
        PolyEncFlexOwn (mode == .canon) block msgPtr curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (pePost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have ⟨hsp_al, _, _, _, herr48, _, herr10⟩ := spFrame160_bounds hsp0 hsp_bound
  have hv1b8 := veneerAt_of_all hven (off := 0x1b8); have hv258 := veneerAt_of_all hven (off := 0x258)
  have hstk := deps.baseCalleeStack_bounds; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps hgt hb
  have hneed_dv : deps.varintStack ≤ deps.stackNeedU 0 5424 - 160 :=
    stackNeedU_varint_le deps 0 5424 160 (by omega) (by omega)
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 160#64, x0 := keyVal &&& 7#64, x19 := bufPtrPtr, x20 := msgPtr,
        x21 := slicePtr, x22 := BitVec.ofNat 64 (rest0.length - len.toNat),
        x23 := 1#64, x24 := 24#64 } := by
    cases rb; subst hrb_sp hx0 hx19 hx20 hx21 hx22 hx23 hx24; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_branch hwt_nz
  · have hwt_ne : wt_f ≠ .varint := fun heq =>
      (by simpa using hwt_nz : keyVal &&& 7#64 ≠ 0#64) (beq_iff_eq.mp (hwt0.mpr heq))
    have hmf : PolynomialEncoder.mergeField curM 1#32 wt_f rest 97 = .error (.unexpectedWireType .varint wt_f) := by
      simp only [PolynomialEncoder.mergeField, show (1#32 == 1#32) = true from rfl, ↓reduceIte,
        mergeUint32_ne rest hwt_ne, Bind.bind, Except.bind]
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ :=
      loopU_err_of_field protoPrefixStep_polynomialEncoder_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq hb
    have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt hlin hb
    subst hlin
    sym_steps to 0x258; simp only [BitVec.add_assoc]
    sep_rw [Entails.of_eq (join_pts_8_1_1 ((rb0.sp - 160#64) + 32#64) 0x8000000000000006#64
      ((keyVal &&& 7#64).truncate 8) 0#8 herr10)]
    obtain ⟨hl48, hl8, hkind⟩ :=
      nonown_init_append 0x8000000000000006#64 [(keyVal &&& 7#64).truncate 8, 0#8] 6 (by simp)
    have hp_f : prostErrStepPhys ≤ curPhys := by omega
    have hs_f : prostErrStepSlots ≤ curSlots := by omega
    have hneed_le : 32 + deps.allocStack ≤ deps.stackNeedU 0 5424 - 160 := by
      dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
    sym_call (err_from_uninit_u_ok deps rfl ((rb0.sp - 160#64) + 32#64)
      (leBytes64 0x8000000000000006#64 ++ [(keyVal &&& 7#64).truncate 8, 0#8]) 0 curPhys curSlots)
    sym_steps to 0x344; sym_bind_regs rb344
    sep_rw [polyEncFlexOwn_to_own false block msgPtr curM]
    refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
      (pe_err344 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
        .lengthDelimited curM rb_ret.x0 (curPhys - prostErrStepPhys) (curSlots - prostErrStepSlots)
        e rb0 rb344 hcode hven hmm hsp0 hsp_bound rfl rfl (hcs_dv.of_sym_call rb344 ‹_›)
        (by omega) (by omega) (by omega) (by omega)))
  · have hwt_eq : wt_f = .varint := hwt0.mp (beq_iff_eq.mpr (by simpa using hwt_nz))
    subst hwt_eq; sym_steps to 0x1b8
    have hdv_ok : mode = .linear ∨ ∃ v r, decodeVarint rest = .ok (v, r) := by
      cases mode with
      | linear => exact Or.inl rfl
      | canon =>
        rcases hdv_chk : decodeVarint rest with edv | ⟨v, r⟩
        · have hmf_e : PolynomialEncoder.mergeField curM 1#32 .varint rest 97 = .error edv := by
            simp only [PolynomialEncoder.mergeField, show (1#32 == 1#32) = true from rfl, ↓reduceIte,
              mergeUint32_err hdv_chk, Bind.bind, Except.bind]
          obtain ⟨hlin, _⟩ := loopU_err_of_field protoPrefixStep_polynomialEncoder_mergeField
            hdv0 hlen_le hgt hdk hmf_e hloop_eq hb
          nomatch hlin
        · exact Or.inr ⟨v, r, rfl⟩
    sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega) hdv_ok)
    rcases hdv_f : decodeVarint rest with edv | ⟨v, rest'⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_f, hpa_sub, hsa_sub⟩
      sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x1) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
      have hmf : PolynomialEncoder.mergeField curM 1#32 .varint rest 97 = .error edv := by
        simp only [PolynomialEncoder.mergeField, show (1#32 == 1#32) = true from rfl, ↓reduceIte,
          mergeUint32_err hdv_f, Bind.bind, Except.bind]
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ :=
        loopU_err_of_field protoPrefixStep_polynomialEncoder_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq hb
      subst hlin
      conv in regsOwn _ => rw [regs_with_x0 hx0_f]
      sym_steps to 0x1c4; sym_branch hcbnz
      · sym_steps to 0x344; sym_bind_regs rb344
        sep_rw [polyEncFlexOwn_to_own false block msgPtr curM]
        exact Reaches.mono_pre (by sep_perm) (pe_err344 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
          physAvail slotsAvail rfl .lengthDelimited curM rb_ret.x1 pa' sa' e rb0 rb344 hcode hven hmm hsp0 hsp_bound
          rfl rfl (hcs_dv.of_sym_call rb344 ‹_›) (by omega) (by omega) (by omega) (by omega))
      · exfalso; exact hbox_ne (by simpa using hcbnz)
    · dsimp only; sym_open_inv as ⟨hx0_f, hx1_f⟩; have hlt_v := decodeVarint_length_lt hdv_f
      have hmf : PolynomialEncoder.mergeField curM 1#32 .varint rest 97 =
          .ok ({ curM with idx := v.truncate 32 }, rest') := by
        simp only [PolynomialEncoder.mergeField, show (1#32 == 1#32) = true from rfl, ↓reduceIte,
          mergeUint32_ok hdv_f, Bind.bind, Except.bind]
      have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_polynomialEncoder_mergeField hgt hdk hmf
        (costP := 0) (costS := 0) (nextF := ()) (nextPhys := curPhys) (nextSlots := curSlots)
        (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun _ => by simp [polyEncStepCanon])
        (Nat.sub_le _ _) (Nat.sub_le _ _) hloop_eq hb
      sym_open_inv [PolyEncFlexOwn] as ⟨pad, hb56, hpad4⟩
      dsimp only [pbToProtoPolyEncoder]
      conv in regsOwn _ => rw [regs_with_x0_x1 hx0_f hx1_f]
      sym_steps to 0xa4; sym_bind_regs rbNext
      sep_rw [peFlexOwn_intro (block := block) msgPtr (mode == .canon) { curM with idx := v.truncate 32 } pad hb56 hpad4]
      exact Reaches.mono_pre (by sep_perm) (ih { curM with idx := v.truncate 32 } rest' curPhys curSlots rbNext
        (by omega) (by omega) (by dsimp only; omega) (by dsimp only; omega) rfl rfl rfl rfl rfl rfl rfl
        (hcs_dv.of_sym_call rbNext ‹_›) hloop' hb')

set_option linter.unusedSectionVars false in
theorem pe_skip (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyEncoderAtom pl)
    (hven : AtomNoVeneers pl mergePolyEncoderAtom.id polyEncoderCallOffs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 160 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.maxWireLen) (hdv0 : decodeVarint bs = .ok (len, rest0))
    (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
    (fuel : Nat) (ih : PeIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : PolynomialEncoder) (cur rest : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType)
    (curPhys curSlots : Nat) (rb : MachineRegs)
    (hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1) (hcur_le : cur.length ≤ rest0.length)
    (hpts_cur : curM.pts.length + cur.length ≤ deps.maxVecCap)
    (hpolys_cur : curM.polys.length + cur.length ≤ deps.maxVecCap)
    (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (ht1 : (keyVal.truncate 32) >>> 3 ≠ 1#32) (ht2 : (keyVal.truncate 32) >>> 3 ≠ 2#32)
    (ht3 : (keyVal.truncate 32) >>> 3 ≠ 3#32)
    (hdk : decodeKey cur = .ok (((keyVal.truncate 32) >>> 3, wt_f), rest))
    (hrb_sp : rb.sp = rb0.sp - 160#64) (hx0 : rb.x0 = keyVal &&& 7#64)
    (hx1 : rb.x1 = BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal.truncate 32) >>> 3)))
    (hx19 : rb.x19 = bufPtrPtr) (hx20 : rb.x20 = msgPtr) (hx21 : rb.x21 = slicePtr)
    (hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat))
    (hx23 : rb.x23 = 1#64) (hx24 : rb.x24 = 24#64) (hcs_dv : CsAboveX25 rb0 rb)
    (hloop_eq : mergeLoopBin PolynomialEncoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
      mergeLoopBin PolynomialEncoder.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97)
    (hb : LoopBudgetU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 98 () curM cur (rest0.length - len.toNat) 97 curPhys curSlots) :
    Reaches onExit (pl.atomAddr mergePolyEncoderAtom.id + 0x1d0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 160#64) (deps.stackNeedU 0 5424 - 160) ∗
        ptsToUninit (rb0.sp - 160#64) 8 ∗ ptsToUninit ((rb0.sp - 160#64) + 8#64) 24 ∗
        ptsToUninit ((rb0.sp - 160#64) + 32#64) 48 ∗ SavedFrame160X25 (rb0.sp - 160#64) rb0 ∗
        PolyEncFlexOwn (mode == .canon) block msgPtr curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (pePost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have hlin : mode = .linear :=
    loopU_step_not_canon hgt hdk (by simp [polyEncStepCanon, beq_iff_eq, ht1, ht2, ht3]) hb
  have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt hlin hb
  subst hlin
  have hv1d8 := veneerAt_of_all hven (off := 0x1d8); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds; have htr_wt := hwt_tr8.symm
  have htr_tag := w_lsr3_trunc_eq keyVal
  have hsk_p : deps.skipPhys ≤ curPhys := by omega
  have hsk_s : deps.skipSlots ≤ curSlots := by omega
  have hneed_sk : deps.skipStack ≤ deps.stackNeedU 0 5424 - 160 := by
    dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 160#64, x0 := keyVal &&& 7#64,
        x1 := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal.truncate 32) >>> 3)),
        x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
        x22 := BitVec.ofNat 64 (rest0.length - len.toNat),
        x23 := 1#64, x24 := 24#64 } := by
    cases rb; subst hrb_sp hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x1d8
  sym_call (sub_skip_field_u_ok deps rfl wt_f ((keyVal.truncate 32) >>> 3) 97 bufPtrPtr slicePtr dataPtr dq
    bs rest curPhys curSlots (by omega))
  rcases hsk : skipField wt_f ((keyVal.truncate 32) >>> 3) rest 97 with esk | rest'
  · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
    sep_rw [prostDecodeErrOwn_mono block rb_ret.x0 (by decide : 0 ≤ 1)]
    have hmf : PolynomialEncoder.mergeField curM ((keyVal.truncate 32) >>> 3) wt_f rest 97 = .error esk := by
      simp only [PolynomialEncoder.mergeField, beq_iff_eq, ht1, ht2, ht3, ↓reduceIte,
        Bind.bind, Except.bind, hsk]
    obtain ⟨_, e, hmm, hbp_err, hbs_err⟩ :=
      loopU_err_of_field protoPrefixStep_polynomialEncoder_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq hb
    sym_steps to 0x1e0; sym_branch hcbz
    · exfalso; exact hbox_ne (by simpa using hcbz)
    · sym_steps to 0x7c; sym_bind_regs rb7c
      sep_rw [polyEncFlexOwn_to_own false block msgPtr curM]
      exact Reaches.mono_pre (by sep_perm) (pe_err7c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
        physAvail slotsAvail rfl .lengthDelimited curM pa' sa' e rb0 rb7c hcode hmm hsp0 hsp_bound
        rfl (hcs_dv.of_sym_call rb7c ‹_›) (by omega) (by omega))
  · dsimp only; sym_open_inv as ⟨hx0_sk⟩; have ⟨hle_sk, _⟩ := skipField_suffix hsk
    have hmf : PolynomialEncoder.mergeField curM ((keyVal.truncate 32) >>> 3) wt_f rest 97 = .ok (curM, rest') := by
      simp only [PolynomialEncoder.mergeField, beq_iff_eq, ht1, ht2, ht3, ↓reduceIte,
        Bind.bind, Except.bind, hsk]
    have ⟨hloop', hb'⟩ := loopU_ok_of_field (mode := .linear) protoPrefixStep_polynomialEncoder_mergeField hgt hdk hmf
      (costP := 0) (costS := 0) (nextF := ()) (nextPhys := curPhys) (nextSlots := curSlots)
      (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun h => nomatch h)
      (Nat.sub_le _ _) (Nat.sub_le _ _) hloop_eq hb
    conv in regsOwn _ => rw [regs_with_x0 hx0_sk]
    sym_steps to 0xa4; sym_bind_regs rbNext
    exact Reaches.mono_pre (by sep_perm) (ih curM rest' curPhys curSlots rbNext
      (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl
      (hcs_dv.of_sym_call rbNext ‹_›) hloop' hb')

set_option linter.unusedSectionVars false in
theorem pe_tag2_push (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyEncoderAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 160 ≤ rb0.sp.toNat)
    (fuel : Nat) (ih : PeIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : PolynomialEncoder) (newBs rest' : List (BitVec 8)) (pad : List (BitVec 8))
    (newCap pa2 sa2 : Nat) (newPtr : BitVec 64) (rb : MachineRegs)
    (hb56 : msgPtr.toNat + 0x38 ≤ 2 ^ 64) (hpad4 : pad.length = 4)
    (hlt_cap : curM.pts.length < newCap) (hcap63 : newCap * 24 < 2 ^ 63)
    (hnz : newPtr ≠ 0#64) (hal8 : newPtr.toNat % 8 = 0) (hbnd : newPtr.toNat + newCap * 24 ≤ 2 ^ 64)
    (hex : (mode == .canon) = true → newCap = polyCapAt (curM.pts.length + 1) ∧ curM.pts.length < 16)
    (hfuel' : rest'.length - (rest0.length - len.toNat) ≤ fuel) (hrest_le : rest'.length ≤ rest0.length)
    (hpts_next : ({ curM with pts := curM.pts ++ [newBs] } : PolynomialEncoder).pts.length + rest'.length ≤ deps.maxVecCap)
    (hpolys_next : ({ curM with pts := curM.pts ++ [newBs] } : PolynomialEncoder).polys.length + rest'.length ≤ deps.maxVecCap)
    (hrb_sp : rb.sp = rb0.sp - 160#64) (hx19 : rb.x19 = bufPtrPtr) (hx20 : rb.x20 = msgPtr)
    (hx21 : rb.x21 = slicePtr) (hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat))
    (hx23 : rb.x23 = 1#64) (hx24 : rb.x24 = 24#64)
    (hx25 : rb.x25 = BitVec.ofNat 64 curM.pts.length) (hcs : CsAboveX25 rb0 rb)
    (hloop' : mergeLoopBin PolynomialEncoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
      mergeLoopBin PolynomialEncoder.mergeField (rest'.length - (rest0.length - len.toNat)) { curM with pts := curM.pts ++ [newBs] } rest' (rest0.length - len.toNat) 97)
    (hb' : LoopBudgetU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 98 () { curM with pts := curM.pts ++ [newBs] } rest' (rest0.length - len.toNat) 97 pa2 sa2) :
    Reaches onExit (pl.atomAddr mergePolyEncoderAtom.id + 0x188#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 160#64) (deps.stackNeedU 0 5424 - 160) ∗
        ptsToUninit (rb0.sp - 160#64) 8 ∗ SpqrByteVecOwn block ((rb0.sp - 160#64) + 8#64) .full newBs ∗
        ptsToUninit ((rb0.sp - 160#64) + 32#64) 48 ∗ SavedFrame160X25 (rb0.sp - 160#64) rb0 ∗
        ptsToU64 msgPtr .full (BitVec.ofNat 64 newCap) ∗
        ptsToU64 (msgPtr + 8#64) .full newPtr ∗
        ptsToU64 (msgPtr + 16#64) .full (BitVec.ofNat 64 curM.pts.length) ∗
        SpqrByteVecSliceOwn block newPtr .full curM.pts ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (curM.pts.length * 24)) ((newCap - curM.pts.length) * 24) ∗
        block newPtr (newCap * 24) ∗
        MaybeExactNestedByteVecOwn (mode == .canon) block (msgPtr + 0x18#64) curM.polys ∗
        ptsToU32 (msgPtr + 0x30#64) .full curM.idx ∗
        ptsTo (msgPtr + 0x34#64) .full pad ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs ∗ heap pa2 sa2)
      (pePost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have ⟨hsp_al, _, hb_sc24, _, _, _, _⟩ := spFrame160_bounds hsp0 hsp_bound
  sep_rw [spqrByteVecOwn_unpack_q_u64 block (rb0.sp - 160#64) newBs]
  sym_open_inv as ⟨q0, wLen, B, hpack⟩
  sep_rw [Entails.of_eq (uninit_push_slot_split newPtr hlt_cap hbnd)]
  have hmadd : BitVec.ofNat 64 (curM.pts.length * 24) = BitVec.ofNat 64 curM.pts.length * 24#64 :=
    BitVec.ofNat_mul _ 24
  rw [hmadd]
  conv in regsOwn _ => rw [regs_x25_norm hrb_sp hx19 hx20 hx21 hx22 hx23 hx24 hx25]
  sym_steps to 0xa4; sym_bind_regs rbNext
  rw [← hmadd, ← BitVec.ofNat_add _ 1]
  have helem_bnd := elem_slot_bound hlt_cap hbnd
  have hhdr24 : msgPtr.toNat + 24 ≤ 2 ^ 64 := by omega
  sep_rw [hpack (newPtr + BitVec.ofNat 64 (curM.pts.length * 24)) helem_bnd]
  sep_rw [maybeExactNestedByteVec_push (mode == .canon) block msgPtr newPtr newCap curM.pts newBs
    hhdr24 hlt_cap hcap63 hnz hal8 hbnd hex]
  sep_rw [peFlexOwn_intro (block := block) msgPtr (mode == .canon) { curM with pts := curM.pts ++ [newBs] } pad hb56 hpad4]
  refine Reaches.bupd_left (Entails.trans
    (by sep_frame; exact Entails.rfl : _ ⊢
      (ptsTo ((rb0.sp - 160#64) + 8#64) .full (leBytes128 q0) ∗
        ptsTo ((rb0.sp - 160#64) + 24#64) .full (leBytes64 wLen)) ∗ _)
    (Entails.trans (sepConj_mono_left _ (scratch24_q_u64_to_uninit (rb0.sp - 160#64) q0 wLen hb_sc24))
      (bupd_frame_r _ _))) ?_
  exact Reaches.mono_pre (by sep_perm) (ih { curM with pts := curM.pts ++ [newBs] } rest' pa2 sa2 rbNext
    hfuel' hrest_le hpts_next hpolys_next rfl rfl rfl rfl rfl rfl rfl (hcs.of_step rbNext) hloop' hb')

set_option linter.unusedSectionVars false in
theorem pe_tag3_push (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyEncoderAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 160 ≤ rb0.sp.toNat)
    (fuel : Nat) (ih : PeIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : PolynomialEncoder) (newBs rest' : List (BitVec 8)) (pad : List (BitVec 8))
    (newCap pa2 sa2 : Nat) (newPtr : BitVec 64) (rb : MachineRegs)
    (hb56 : msgPtr.toNat + 0x38 ≤ 2 ^ 64) (hpad4 : pad.length = 4)
    (hlt_cap : curM.polys.length < newCap) (hcap63 : newCap * 24 < 2 ^ 63)
    (hnz : newPtr ≠ 0#64) (hal8 : newPtr.toNat % 8 = 0) (hbnd : newPtr.toNat + newCap * 24 ≤ 2 ^ 64)
    (hex : (mode == .canon) = true → newCap = polyCapAt (curM.polys.length + 1) ∧ curM.polys.length < 16)
    (hfuel' : rest'.length - (rest0.length - len.toNat) ≤ fuel) (hrest_le : rest'.length ≤ rest0.length)
    (hpts_next : ({ curM with polys := curM.polys ++ [newBs] } : PolynomialEncoder).pts.length + rest'.length ≤ deps.maxVecCap)
    (hpolys_next : ({ curM with polys := curM.polys ++ [newBs] } : PolynomialEncoder).polys.length + rest'.length ≤ deps.maxVecCap)
    (hrb_sp : rb.sp = rb0.sp - 160#64) (hx19 : rb.x19 = bufPtrPtr) (hx20 : rb.x20 = msgPtr)
    (hx21 : rb.x21 = slicePtr) (hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat))
    (hx23 : rb.x23 = 1#64) (hx24 : rb.x24 = 24#64)
    (hx25 : rb.x25 = BitVec.ofNat 64 curM.polys.length) (hcs : CsAboveX25 rb0 rb)
    (hloop' : mergeLoopBin PolynomialEncoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
      mergeLoopBin PolynomialEncoder.mergeField (rest'.length - (rest0.length - len.toNat)) { curM with polys := curM.polys ++ [newBs] } rest' (rest0.length - len.toNat) 97)
    (hb' : LoopBudgetU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 98 () { curM with polys := curM.polys ++ [newBs] } rest' (rest0.length - len.toNat) 97 pa2 sa2) :
    Reaches onExit (pl.atomAddr mergePolyEncoderAtom.id + 0x128#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 160#64) (deps.stackNeedU 0 5424 - 160) ∗
        ptsToUninit (rb0.sp - 160#64) 8 ∗ SpqrByteVecOwn block ((rb0.sp - 160#64) + 8#64) .full newBs ∗
        ptsToUninit ((rb0.sp - 160#64) + 32#64) 48 ∗ SavedFrame160X25 (rb0.sp - 160#64) rb0 ∗
        MaybeExactNestedByteVecOwn (mode == .canon) block msgPtr curM.pts ∗
        ptsToU64 (msgPtr + 0x18#64) .full (BitVec.ofNat 64 newCap) ∗
        ptsToU64 ((msgPtr + 0x18#64) + 8#64) .full newPtr ∗
        ptsToU64 ((msgPtr + 0x18#64) + 16#64) .full (BitVec.ofNat 64 curM.polys.length) ∗
        SpqrByteVecSliceOwn block newPtr .full curM.polys ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (curM.polys.length * 24)) ((newCap - curM.polys.length) * 24) ∗
        block newPtr (newCap * 24) ∗
        ptsToU32 (msgPtr + 0x30#64) .full curM.idx ∗
        ptsTo (msgPtr + 0x34#64) .full pad ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs ∗ heap pa2 sa2)
      (pePost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have ⟨hsp_al, _, hb_sc24, _, _, _, _⟩ := spFrame160_bounds hsp0 hsp_bound
  have h32 : (msgPtr + 0x18#64) + 8#64 = msgPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
  have h40 : (msgPtr + 0x18#64) + 16#64 = msgPtr + 0x28#64 := by rw [BitVec.add_assoc]; rfl
  rw [h32, h40]
  sep_rw [spqrByteVecOwn_unpack_q_u64 block (rb0.sp - 160#64) newBs]
  sym_open_inv as ⟨q0, wLen, B, hpack⟩
  sep_rw [Entails.of_eq (uninit_push_slot_split newPtr hlt_cap hbnd)]
  have hmadd : BitVec.ofNat 64 (curM.polys.length * 24) = BitVec.ofNat 64 curM.polys.length * 24#64 :=
    BitVec.ofNat_mul _ 24
  rw [hmadd]
  conv in regsOwn _ => rw [regs_x25_norm hrb_sp hx19 hx20 hx21 hx22 hx23 hx24 hx25]
  sym_steps to 0xa4; sym_bind_regs rbNext
  rw [← hmadd, ← BitVec.ofNat_add _ 1]
  have helem_bnd := elem_slot_bound hlt_cap hbnd
  have hhdr24 : (msgPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; have : (0x18#64).toNat = 24 := rfl; rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [← h32, ← h40]
  sep_rw [hpack (newPtr + BitVec.ofNat 64 (curM.polys.length * 24)) helem_bnd]
  sep_rw [maybeExactNestedByteVec_push (mode == .canon) block (msgPtr + 0x18#64) newPtr newCap curM.polys newBs
    hhdr24 hlt_cap hcap63 hnz hal8 hbnd hex]
  sep_rw [peFlexOwn_intro (block := block) msgPtr (mode == .canon) { curM with polys := curM.polys ++ [newBs] } pad hb56 hpad4]
  refine Reaches.bupd_left (Entails.trans
    (by sep_frame; exact Entails.rfl : _ ⊢
      (ptsTo ((rb0.sp - 160#64) + 8#64) .full (leBytes128 q0) ∗
        ptsTo ((rb0.sp - 160#64) + 24#64) .full (leBytes64 wLen)) ∗ _)
    (Entails.trans (sepConj_mono_left _ (scratch24_q_u64_to_uninit (rb0.sp - 160#64) q0 wLen hb_sc24))
      (bupd_frame_r _ _))) ?_
  exact Reaches.mono_pre (by sep_perm) (ih { curM with polys := curM.polys ++ [newBs] } rest' pa2 sa2 rbNext
    hfuel' hrest_le hpts_next hpolys_next rfl rfl rfl rfl rfl rfl rfl (hcs.of_step rbNext) hloop' hb')

end PolynomialEncoderBase

end LibsignalBinary.Proofs.Spqr.ProtoMergePolyEncBase
