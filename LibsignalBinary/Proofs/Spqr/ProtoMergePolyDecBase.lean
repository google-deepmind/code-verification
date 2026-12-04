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
# SPQR v1.6.0 `PolynomialDecoder` Base Exit, Dealloc, & Scalar Field Helpers (`ProtoMergePolyDecBase`)

Unified error exits (`0x7c`, `0x74`, `0x380`), scratch-`Vec<u8>` dealloc (`0x340`), and scalar
field arms (tags `1`, `2`, `4`) for `ProtoMergePolyDec` over both `.linear` (`MallocngIface`) and
`.canon` (`DeserHeap0`) in `LibsignalBinary`
Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergePolyDecBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit emp emp_sepConj regsOwn StackBelow Reaches
  sepExists_intro pure_sepConj_intro_left sepConj_mono_left
  bupd_mono bupd_frame_r length_leBytes64)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1 (PolynomialDecoder pbToProtoPolyDecoder)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr
  decodeVarint decodeKey mergeBool mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (decodeVarint_length_lt
  mergeLoopBin protoPrefixStep_polynomialDecoder_mergeField)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn SpqrNestedByteVecOwn ProtoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (PolynomialDecoderPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergePolyDecoderAtom
  ProstSubCursorOwn prostErrStepPhys prostErrStepSlots)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers veneerAt_of_all)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (CsAboveX25 SavedFrame160X25
  regs_with_x0 regs_with_x0_x1 err_ptr_ne_zero reaches_forget_sub_cursor
  join_pts_8_1_1 nonown_init_append spFrame_align16)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeUint32_ne mergeUint32_err mergeUint32_ok
  mergeBool_err mergeBool_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyVec (spFrame160_bounds
  errOff32_uninit_tail errOff32_box_to_uninit uninit80_join
  spqrByteVecOwn_empty_unpack cap_eq_zero_of_cbz cap_ne_zero_of_not_cbz scratch24_hdr_to_uninit)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode msgPhysNeedU msgSlotsNeedU
  LoopBudgetU loopBudgetU_has_step_lin loopU_err_of_field loopU_step_canon_info loopU_ok_of_field
  MaybeExactNestedByteVecOwn PolyDecFlexOwn polyDecFlexOwn_to_own
  prostMessageMergeUnifiedSpec SpqrProtoCodecDepsU
  err_from_uninit_u_ok err_push_wrap_u_ok sub_decode_varint_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (stackNeedU_varint_le loopBudgetU_varint_le
  polyDecStepCanon)

@[expose] def polyDecoderCallOffs : List Nat :=
  [0x34, 0x74, 0xb4, 0xf8, 0x128, 0x148, 0x160, 0x190, 0x1ac, 0x268, 0x2ac, 0x2f0, 0x338, 0x358, 0x380]

theorem mergeBool_ne {wt : WireType} (bs : List (BitVec 8)) (h : wt ≠ .varint) :
    mergeBool wt bs = .error (.unexpectedWireType .varint wt) := by
  cases wt <;> first | exact absurd rfl h | rfl

section PolynomialDecoderBase

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : PolynomialDecoder) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

theorem pdFlexOwn_intro (exact : Bool) (pb : PolynomialDecoder) (pad : List (BitVec 8))
    (hb : msgPtr.toNat + 0x28 ≤ 2 ^ 64) (hp : pad.length = 7) :
    (MaybeExactNestedByteVecOwn exact block msgPtr pb.pts ∗
      ptsToU32 (msgPtr + 0x18#64) .full pb.ptsNeeded ∗
      ptsToU32 (msgPtr + 0x1c#64) .full pb.polys ∗
      ptsToU8 (msgPtr + 0x20#64) .full (if pb.isComplete then 1#8 else 0#8) ∗
      ptsTo (msgPtr + 0x21#64) .full pad) ⊢
      PolyDecFlexOwn exact block msgPtr pb := by
  unfold PolyDecFlexOwn pbToProtoPolyDecoder
  refine Entails.trans ?_ (sepExists_intro _ pad)
  exact pure_sepConj_intro_left ⟨hb, hp⟩ Entails.rfl

theorem pdOwn_intro (pb : PolynomialDecoder) (pad : List (BitVec 8))
    (hb : msgPtr.toNat + 0x28 ≤ 2 ^ 64) (hp : pad.length = 7) :
    (SpqrNestedByteVecOwn block msgPtr .full pb.pts ∗
      ptsToU32 (msgPtr + 0x18#64) .full pb.ptsNeeded ∗
      ptsToU32 (msgPtr + 0x1c#64) .full pb.polys ∗
      ptsToU8 (msgPtr + 0x20#64) .full (if pb.isComplete then 1#8 else 0#8) ∗
      ptsTo (msgPtr + 0x21#64) .full pad) ⊢
      PolynomialDecoderPBOwn block msgPtr .full pb := by
  unfold PolynomialDecoderPBOwn ProtoPolyDecoderOwn pbToProtoPolyDecoder
  refine Entails.trans ?_ (sepExists_intro _ pad)
  exact pure_sepConj_intro_left ⟨hb, hp⟩ Entails.rfl

abbrev pdPost (wt : WireType) (rb0 : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
    StackBelow rb0.sp (deps.stackNeedU 0 5424) ∗
    (prostMessageMergeUnifiedSpec (fun b p _ d => PolyDecFlexOwn (mode == .canon) b p d)
      PolynomialDecoderPBOwn PolynomialDecoder.mergeField
      heap block wt 98 1 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      (msgPhysNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98)
      (msgSlotsNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98)
      (deps.stackNeedU 0 5424)).post rb0 rb'

abbrev PdIH (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs) (fuel : Nat) : Prop :=
  ∀ (curM : PolynomialDecoder) (cur : List (BitVec 8)) (curPhys curSlots : Nat) (rb : MachineRegs),
    cur.length - (rest0.length - len.toNat) ≤ fuel → cur.length ≤ rest0.length →
    curM.pts.length + cur.length ≤ deps.maxVecCap →
    rb.sp = rb0.sp - 160#64 → rb.x19 = bufPtrPtr → rb.x20 = msgPtr → rb.x21 = slicePtr →
    rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat) →
    rb.x23 = 1#64 → rb.x24 = 24#64 → CsAboveX25 rb0 rb →
    mergeLoopBin PolynomialDecoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
      mergeLoopBin PolynomialDecoder.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97 →
    LoopBudgetU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 98 () curM cur (rest0.length - len.toNat) 97 curPhys curSlots →
    Reaches onExit (pl.atomAddr mergePolyDecoderAtom.id + 0xa4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 160#64) (deps.stackNeedU 0 5424 - 160) ∗
        ptsToUninit (rb0.sp - 160#64) 8 ∗ ptsToUninit ((rb0.sp - 160#64) + 8#64) 24 ∗
        ptsToUninit ((rb0.sp - 160#64) + 32#64) 48 ∗ SavedFrame160X25 (rb0.sp - 160#64) rb0 ∗
        PolyDecFlexOwn (mode == .canon) block msgPtr curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (pdPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0)

set_option linter.unusedSectionVars false in
theorem pd_err7c (hlin : mode = .linear) (wt : WireType) (mErr : PolynomialDecoder)
    (pa' sa' : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl)
    (hmm : mergeMessage PolynomialDecoder.mergeField wt msg bs 98 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 160 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 160#64) (hcs0 : CsAboveX25 rb0 rb)
    (hpa' : physAvail - msgPhysNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98 ≤ pa')
    (hsa' : slotsAvail - msgSlotsNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98 ≤ sa') :
    Reaches onExit (pl.atomAddr mergePolyDecoderAtom.id + 0x7c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 160#64) (deps.stackNeedU 0 5424 - 160) ∗
        ptsToUninit (rb0.sp - 160#64) 8 ∗ ptsToUninit ((rb0.sp - 160#64) + 8#64) 24 ∗
        ptsToUninit ((rb0.sp - 160#64) + 32#64) 48 ∗ SavedFrame160X25 (rb0.sp - 160#64) rb0 ∗
        PolynomialDecoderPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb.x1 1 ∗ heap pa' sa')
      (pdPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
  subst hlin
  have ⟨hsp_al, _, _, _⟩ := spFrame_align16 160 hsp0 hsp_bound
  unfold pdPost prostMessageMergeUnifiedSpec; rw [hmm]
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

theorem pd_err74 (hlin : mode = .linear) (wt : WireType) (mErr : PolynomialDecoder)
    (initBytes : List (BitVec 8)) (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl)
    (hven : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs)
    (hmm : mergeMessage PolynomialDecoder.mergeField wt msg bs 98 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 160 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 160#64) (hx0 : rb.x0 = (rb0.sp - 160#64) + 32#64) (hcs0 : CsAboveX25 rb0 rb)
    (hinit : initBytes.length ≤ 48 ∧ 8 ≤ initBytes.length ∧
      ∃ k : Nat, k < 11 ∧ initBytes.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k))
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98 ≤ sa - prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergePolyDecoderAtom.id + 0x74#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 160#64) (deps.stackNeedU 0 5424 - 160) ∗
        ptsToUninit (rb0.sp - 160#64) 8 ∗ ptsToUninit ((rb0.sp - 160#64) + 8#64) 24 ∗
        ptsTo ((rb0.sp - 160#64) + 32#64) .full initBytes ∗
        ptsToUninit (((rb0.sp - 160#64) + 32#64) + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗
        SavedFrame160X25 (rb0.sp - 160#64) rb0 ∗ PolynomialDecoderPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa)
      (pdPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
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
  exact Reaches.mono_pre (by sep_perm) (pd_err7c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
    physAvail slotsAvail rfl wt mErr (pa - prostErrStepPhys) (sa - prostErrStepSlots) e rb0 rb7c
    hcode hmm hsp0 hsp_bound rfl (hcs0.of_sym_call rb7c hcs) hpa' hsa')

theorem pd_err380 (hlin : mode = .linear) (wt : WireType) (mErr : PolynomialDecoder)
    (boxPtr : BitVec 64) (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl)
    (hven : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs)
    (hmm : mergeMessage PolynomialDecoder.mergeField wt msg bs 98 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 160 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 160#64) (hx0 : rb.x0 = (rb0.sp - 160#64) + 32#64) (hcs0 : CsAboveX25 rb0 rb)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98 ≤ sa - prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergePolyDecoderAtom.id + 0x380#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 160#64) (deps.stackNeedU 0 5424 - 160) ∗
        ptsToUninit (rb0.sp - 160#64) 8 ∗ ptsToUninit ((rb0.sp - 160#64) + 8#64) 24 ∗
        ptsToU64 ((rb0.sp - 160#64) + 32#64) .full boxPtr ∗
        ptsToUninit (((rb0.sp - 160#64) + 32#64) + 8#64) 40 ∗
        SavedFrame160X25 (rb0.sp - 160#64) rb0 ∗ PolynomialDecoderPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block boxPtr 0 ∗ heap pa sa)
      (pdPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
  subst hlin
  have hv380 := veneerAt_of_all hven (off := 0x380); have hstk := deps.baseCalleeStack_bounds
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
  exact Reaches.mono_pre (by sep_perm) (pd_err7c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
    physAvail slotsAvail rfl wt mErr pa' sa' e rb0 rb7c hcode hmm hsp0 hsp_bound rfl
    (hcs0.of_sym_call rb7c hcs) (by omega) (by omega))

set_option linter.unusedSectionVars false in
theorem pd_tag3_err340 (hlin : mode = .linear) (mErr : PolynomialDecoder) (boxPtr : BitVec 64)
    (pa' sa' : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl)
    (hven : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs)
    (hmm : mergeMessage PolynomialDecoder.mergeField .lengthDelimited msg bs 98 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 160 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 160#64) (hx0 : rb.x0 = boxPtr) (hcs0 : CsAboveX25 rb0 rb)
    (hp_step : prostErrStepPhys ≤ pa') (hs_step : prostErrStepSlots ≤ sa')
    (hpa' : physAvail - msgPhysNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys 1 .lengthDelimited () msg bs 98 ≤ pa' - prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepSlots deps.errSlots 1 .lengthDelimited () msg bs 98 ≤ sa' - prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergePolyDecoderAtom.id + 0x340#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 160#64) (deps.stackNeedU 0 5424 - 160) ∗
        ptsToUninit (rb0.sp - 160#64) 8 ∗ SpqrByteVecOwn block ((rb0.sp - 160#64) + 8#64) .full [] ∗
        ptsToUninit ((rb0.sp - 160#64) + 32#64) 48 ∗ SavedFrame160X25 (rb0.sp - 160#64) rb0 ∗
        PolynomialDecoderPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block boxPtr 0 ∗ heap pa' sa')
      (pdPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  subst hlin
  have hv358 := veneerAt_of_all hven (off := 0x358); have hstk := deps.baseCalleeStack_bounds
  have ⟨hsp_al, _, hb_sc24, _, _, _, _⟩ := spFrame160_bounds hsp0 hsp_bound
  have hneed_fr : deps.freeStack ≤ deps.stackNeedU 0 5424 - 160 := by
    dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
  sep_rw [spqrByteVecOwn_empty_unpack block (rb0.sp - 160#64)]
  sym_open_inv as ⟨cap, bufPtr, _, hcap63, hbnz⟩
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 160#64, x0 := boxPtr } := by cases rb; subst hrb_sp hx0; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x344; sym_branch hcap0
  · have hc0 := cap_eq_zero_of_cbz hcap63 (by simpa using hcap0)
    simp only [hc0, ↓reduceIte, emp_sepConj]
    refine Reaches.bupd_left (Entails.trans
      (by sep_frame; exact Entails.rfl : _ ⊢
        (ptsToU64 ((rb0.sp - 160#64) + 8#64) .full (BitVec.ofNat 64 0) ∗
          ptsToU64 ((rb0.sp - 160#64) + 16#64) .full bufPtr ∗
          ptsToU64 ((rb0.sp - 160#64) + 24#64) .full 0#64) ∗ _)
      (Entails.trans (sepConj_mono_left _ (scratch24_hdr_to_uninit (rb0.sp - 160#64) _ _ _ hb_sc24))
        (bupd_frame_r _ _))) ?_
    sym_steps to 0x380; sym_bind_regs rb380
    exact Reaches.mono_pre (by sep_perm) (pd_err380 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
      physAvail slotsAvail rfl .lengthDelimited mErr boxPtr pa' sa' e rb0 rb380 hcode hven hmm hsp0 hsp_bound
      rfl rfl (hcs0.of_step rb380) hp_step hs_step hpa' hsa')
  · have hc_nz := cap_ne_zero_of_not_cbz (by simpa using hcap0)
    simp only [hc_nz, ↓reduceIte]; sym_steps to 0x358
    sym_call (deps.dealloc_ok rfl bufPtr cap pa' sa')
    refine Reaches.bupd_left (Entails.trans
      (by sep_frame; exact Entails.rfl : _ ⊢
        (ptsToU64 ((rb0.sp - 160#64) + 8#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 ((rb0.sp - 160#64) + 16#64) .full bufPtr ∗
          ptsToU64 ((rb0.sp - 160#64) + 24#64) .full 0#64) ∗ _)
      (Entails.trans (sepConj_mono_left _ (scratch24_hdr_to_uninit (rb0.sp - 160#64) _ _ _ hb_sc24))
        (bupd_frame_r _ _))) ?_
    sym_steps to 0x380; sym_bind_regs rb380
    exact Reaches.mono_pre (by sep_perm) (pd_err380 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
      physAvail slotsAvail rfl .lengthDelimited mErr boxPtr pa' sa' e rb0 rb380 hcode hven hmm hsp0 hsp_bound
      rfl rfl (hcs0.of_sym_call rb380 hcs) hp_step hs_step hpa' hsa')

set_option linter.unusedSectionVars false in
theorem pd_tag1 (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl)
    (hven : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 160 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.maxWireLen) (hdv0 : decodeVarint bs = .ok (len, rest0))
    (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
    (fuel : Nat) (ih : PdIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : PolynomialDecoder) (cur rest : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType)
    (curPhys curSlots : Nat) (rb : MachineRegs)
    (hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1) (hcur_le : cur.length ≤ rest0.length)
    (hpts_cur : curM.pts.length + cur.length ≤ deps.maxVecCap)
    (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
    (hwt0 : ((keyVal &&& 7#64) == 0#64) = true ↔ wt_f = .varint)
    (hdk : decodeKey cur = .ok ((1#32, wt_f), rest))
    (hrb_sp : rb.sp = rb0.sp - 160#64) (hx0 : rb.x0 = keyVal &&& 7#64)
    (hx19 : rb.x19 = bufPtrPtr) (hx20 : rb.x20 = msgPtr) (hx21 : rb.x21 = slicePtr)
    (hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat))
    (hx23 : rb.x23 = 1#64) (hx24 : rb.x24 = 24#64) (hcs_dv : CsAboveX25 rb0 rb)
    (hloop_eq : mergeLoopBin PolynomialDecoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
      mergeLoopBin PolynomialDecoder.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97)
    (hb : LoopBudgetU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 98 () curM cur (rest0.length - len.toNat) 97 curPhys curSlots) :
    Reaches onExit (pl.atomAddr mergePolyDecoderAtom.id + 0x158#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 160#64) (deps.stackNeedU 0 5424 - 160) ∗
        ptsToUninit (rb0.sp - 160#64) 8 ∗ ptsToUninit ((rb0.sp - 160#64) + 8#64) 24 ∗
        ptsToUninit ((rb0.sp - 160#64) + 32#64) 48 ∗ SavedFrame160X25 (rb0.sp - 160#64) rb0 ∗
        PolyDecFlexOwn (mode == .canon) block msgPtr curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (pdPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have ⟨hsp_al, _, _, _, herr48, _, herr10⟩ := spFrame160_bounds hsp0 hsp_bound
  have hv160 := veneerAt_of_all hven (off := 0x160); have hv2ac := veneerAt_of_all hven (off := 0x2ac)
  have hstk := deps.baseCalleeStack_bounds; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps hgt hb
  have hneed_dv := stackNeedU_varint_le deps 0 5424 160 (by decide) (by decide)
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
    have hmf : PolynomialDecoder.mergeField curM 1#32 wt_f rest 97 = .error (.unexpectedWireType .varint wt_f) := by
      simp only [PolynomialDecoder.mergeField, show (1#32 == 1#32) = true from rfl, ↓reduceIte,
        mergeUint32_ne rest hwt_ne, Bind.bind, Except.bind]
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ :=
      loopU_err_of_field protoPrefixStep_polynomialDecoder_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq hb
    subst hlin; have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
    sym_steps to 0x2ac; simp only [BitVec.add_assoc]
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
    sym_steps to 0x380; sym_bind_regs rb380
    sep_rw [polyDecFlexOwn_to_own false block msgPtr curM]
    refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
      (pd_err380 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
        .lengthDelimited curM rb_ret.x0 (curPhys - prostErrStepPhys) (curSlots - prostErrStepSlots)
        e rb0 rb380 hcode hven hmm hsp0 hsp_bound rfl rfl (hcs_dv.of_sym_call rb380 ‹_›)
        (by omega) (by omega) (by omega) (by omega)))
  · have hwt_eq : wt_f = .varint := hwt0.mp (beq_iff_eq.mpr (by simpa using hwt_nz))
    subst hwt_eq; sym_steps to 0x160
    sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega)
      (by cases mode with
        | linear => exact Or.inl rfl
        | canon =>
          obtain ⟨_, _, _, _, _, _, hmf_ok, _, _⟩ := loopU_step_canon_info hgt hdk hb
          rcases hdv : decodeVarint rest with _ | ⟨v, r⟩
          · simp [PolynomialDecoder.mergeField, mergeUint32_err hdv, Bind.bind, Except.bind] at hmf_ok
          · exact Or.inr ⟨v, r, rfl⟩))
    rcases hdv_f : decodeVarint rest with edv | ⟨v, rest'⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_f, hpa_sub, hsa_sub⟩
      sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x1) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
      have hmf : PolynomialDecoder.mergeField curM 1#32 .varint rest 97 = .error edv := by
        simp only [PolynomialDecoder.mergeField, show (1#32 == 1#32) = true from rfl, ↓reduceIte,
          mergeUint32_err hdv_f, Bind.bind, Except.bind]
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ :=
        loopU_err_of_field protoPrefixStep_polynomialDecoder_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq hb
      subst hlin
      conv in regsOwn _ => rw [regs_with_x0 hx0_f]
      sym_steps to 0x16c; sym_branch hcbnz
      · sym_steps to 0x380; sym_bind_regs rb380
        sep_rw [polyDecFlexOwn_to_own false block msgPtr curM]
        exact Reaches.mono_pre (by sep_perm) (pd_err380 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
          physAvail slotsAvail rfl .lengthDelimited curM rb_ret.x1 pa' sa' e rb0 rb380 hcode hven hmm hsp0 hsp_bound
          rfl rfl (hcs_dv.of_sym_call rb380 ‹_›) (by omega) (by omega) (by omega) (by omega))
      · exfalso; exact hbox_ne (by simpa using hcbnz)
    · dsimp only; sym_open_inv as ⟨hx0_f, hx1_f⟩; have hlt_v := decodeVarint_length_lt hdv_f
      have hmf : PolynomialDecoder.mergeField curM 1#32 .varint rest 97 =
          .ok ({ curM with ptsNeeded := v.truncate 32 }, rest') := by
        simp only [PolynomialDecoder.mergeField, show (1#32 == 1#32) = true from rfl, ↓reduceIte,
          mergeUint32_ok hdv_f, Bind.bind, Except.bind]
      have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_polynomialDecoder_mergeField hgt hdk hmf
        (costP := 0) (costS := 0) (nextF := ()) (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
        (fun _ => rfl) (Nat.sub_le _ _) (Nat.sub_le _ _) hloop_eq hb
      sym_open_inv [PolyDecFlexOwn] as ⟨pad, hb40, hpad7⟩
      dsimp only [pbToProtoPolyDecoder]
      conv in regsOwn _ => rw [regs_with_x0_x1 hx0_f hx1_f]
      sym_steps to 0xa4; sym_bind_regs rbNext
      sep_rw [pdFlexOwn_intro (block := block) msgPtr (mode == .canon) { curM with ptsNeeded := v.truncate 32 } pad hb40 hpad7]
      exact Reaches.mono_pre (by sep_perm) (ih { curM with ptsNeeded := v.truncate 32 } rest' curPhys curSlots rbNext
        (by omega) (by omega) (by dsimp only; omega) rfl rfl rfl rfl rfl rfl rfl
        (hcs_dv.of_sym_call rbNext ‹_›) hloop' hb')

set_option linter.unusedSectionVars false in
theorem pd_tag2 (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl)
    (hven : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 160 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.maxWireLen) (hdv0 : decodeVarint bs = .ok (len, rest0))
    (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
    (fuel : Nat) (ih : PdIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : PolynomialDecoder) (cur rest : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType)
    (curPhys curSlots : Nat) (rb : MachineRegs)
    (hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1) (hcur_le : cur.length ≤ rest0.length)
    (hpts_cur : curM.pts.length + cur.length ≤ deps.maxVecCap)
    (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
    (hwt0 : ((keyVal &&& 7#64) == 0#64) = true ↔ wt_f = .varint)
    (hdk : decodeKey cur = .ok ((2#32, wt_f), rest))
    (hrb_sp : rb.sp = rb0.sp - 160#64) (hx0 : rb.x0 = keyVal &&& 7#64)
    (hx19 : rb.x19 = bufPtrPtr) (hx20 : rb.x20 = msgPtr) (hx21 : rb.x21 = slicePtr)
    (hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat))
    (hx23 : rb.x23 = 1#64) (hx24 : rb.x24 = 24#64) (hcs_dv : CsAboveX25 rb0 rb)
    (hloop_eq : mergeLoopBin PolynomialDecoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
      mergeLoopBin PolynomialDecoder.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97)
    (hb : LoopBudgetU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 98 () curM cur (rest0.length - len.toNat) 97 curPhys curSlots) :
    Reaches onExit (pl.atomAddr mergePolyDecoderAtom.id + 0xf0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 160#64) (deps.stackNeedU 0 5424 - 160) ∗
        ptsToUninit (rb0.sp - 160#64) 8 ∗ ptsToUninit ((rb0.sp - 160#64) + 8#64) 24 ∗
        ptsToUninit ((rb0.sp - 160#64) + 32#64) 48 ∗ SavedFrame160X25 (rb0.sp - 160#64) rb0 ∗
        PolyDecFlexOwn (mode == .canon) block msgPtr curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (pdPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have ⟨hsp_al, _, _, _, herr48, _, herr10⟩ := spFrame160_bounds hsp0 hsp_bound
  have hvf8 := veneerAt_of_all hven (off := 0xf8); have hv2f0 := veneerAt_of_all hven (off := 0x2f0)
  have hstk := deps.baseCalleeStack_bounds; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps hgt hb
  have hneed_dv := stackNeedU_varint_le deps 0 5424 160 (by decide) (by decide)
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
    have hmf : PolynomialDecoder.mergeField curM 2#32 wt_f rest 97 = .error (.unexpectedWireType .varint wt_f) := by
      simp only [PolynomialDecoder.mergeField, show (2#32 == 1#32) = false from rfl,
        show (2#32 == 2#32) = true from rfl, Bool.false_eq_true, ↓reduceIte,
        mergeUint32_ne rest hwt_ne, Bind.bind, Except.bind]
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ :=
      loopU_err_of_field protoPrefixStep_polynomialDecoder_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq hb
    subst hlin; have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
    sym_steps to 0x2f0; simp only [BitVec.add_assoc]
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
    sym_steps to 0x380; sym_bind_regs rb380
    sep_rw [polyDecFlexOwn_to_own false block msgPtr curM]
    refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
      (pd_err380 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
        .lengthDelimited curM rb_ret.x0 (curPhys - prostErrStepPhys) (curSlots - prostErrStepSlots)
        e rb0 rb380 hcode hven hmm hsp0 hsp_bound rfl rfl (hcs_dv.of_sym_call rb380 ‹_›)
        (by omega) (by omega) (by omega) (by omega)))
  · have hwt_eq : wt_f = .varint := hwt0.mp (beq_iff_eq.mpr (by simpa using hwt_nz))
    subst hwt_eq; sym_steps to 0xf8
    sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega)
      (by cases mode with
        | linear => exact Or.inl rfl
        | canon =>
          obtain ⟨_, _, _, _, _, _, hmf_ok, _, _⟩ := loopU_step_canon_info hgt hdk hb
          rcases hdv : decodeVarint rest with _ | ⟨v, r⟩
          · simp [PolynomialDecoder.mergeField, mergeUint32_err hdv, Bind.bind, Except.bind] at hmf_ok
          · exact Or.inr ⟨v, r, rfl⟩))
    rcases hdv_f : decodeVarint rest with edv | ⟨v, rest'⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_f, hpa_sub, hsa_sub⟩
      sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x1) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
      have hmf : PolynomialDecoder.mergeField curM 2#32 .varint rest 97 = .error edv := by
        simp only [PolynomialDecoder.mergeField, show (2#32 == 1#32) = false from rfl,
          show (2#32 == 2#32) = true from rfl, Bool.false_eq_true, ↓reduceIte,
          mergeUint32_err hdv_f, Bind.bind, Except.bind]
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ :=
        loopU_err_of_field protoPrefixStep_polynomialDecoder_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq hb
      subst hlin
      conv in regsOwn _ => rw [regs_with_x0 hx0_f]
      sym_steps to 0x104; sym_branch hcbnz
      · sym_steps to 0x380; sym_bind_regs rb380
        sep_rw [polyDecFlexOwn_to_own false block msgPtr curM]
        exact Reaches.mono_pre (by sep_perm) (pd_err380 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
          physAvail slotsAvail rfl .lengthDelimited curM rb_ret.x1 pa' sa' e rb0 rb380 hcode hven hmm hsp0 hsp_bound
          rfl rfl (hcs_dv.of_sym_call rb380 ‹_›) (by omega) (by omega) (by omega) (by omega))
      · exfalso; exact hbox_ne (by simpa using hcbnz)
    · dsimp only; sym_open_inv as ⟨hx0_f, hx1_f⟩; have hlt_v := decodeVarint_length_lt hdv_f
      have hmf : PolynomialDecoder.mergeField curM 2#32 .varint rest 97 =
          .ok ({ curM with polys := v.truncate 32 }, rest') := by
        simp only [PolynomialDecoder.mergeField, show (2#32 == 1#32) = false from rfl,
          show (2#32 == 2#32) = true from rfl, Bool.false_eq_true, ↓reduceIte,
          mergeUint32_ok hdv_f, Bind.bind, Except.bind]
      have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_polynomialDecoder_mergeField hgt hdk hmf
        (costP := 0) (costS := 0) (nextF := ()) (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
        (fun _ => rfl) (Nat.sub_le _ _) (Nat.sub_le _ _) hloop_eq hb
      sym_open_inv [PolyDecFlexOwn] as ⟨pad, hb40, hpad7⟩
      dsimp only [pbToProtoPolyDecoder]
      conv in regsOwn _ => rw [regs_with_x0_x1 hx0_f hx1_f]
      sym_steps to 0xa4; sym_bind_regs rbNext
      sep_rw [pdFlexOwn_intro (block := block) msgPtr (mode == .canon) { curM with polys := v.truncate 32 } pad hb40 hpad7]
      exact Reaches.mono_pre (by sep_perm) (ih { curM with polys := v.truncate 32 } rest' curPhys curSlots rbNext
        (by omega) (by omega) (by dsimp only; omega) rfl rfl rfl rfl rfl rfl rfl
        (hcs_dv.of_sym_call rbNext ‹_›) hloop' hb')

set_option linter.unusedSectionVars false in
theorem pd_tag4 (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl)
    (hven : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 160 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.maxWireLen) (hdv0 : decodeVarint bs = .ok (len, rest0))
    (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
    (fuel : Nat) (ih : PdIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : PolynomialDecoder) (cur rest : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType)
    (curPhys curSlots : Nat) (rb : MachineRegs)
    (hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1) (hcur_le : cur.length ≤ rest0.length)
    (hpts_cur : curM.pts.length + cur.length ≤ deps.maxVecCap)
    (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
    (hwt0 : ((keyVal &&& 7#64) == 0#64) = true ↔ wt_f = .varint)
    (hdk : decodeKey cur = .ok ((4#32, wt_f), rest))
    (hrb_sp : rb.sp = rb0.sp - 160#64) (hx0 : rb.x0 = keyVal &&& 7#64)
    (hx19 : rb.x19 = bufPtrPtr) (hx20 : rb.x20 = msgPtr) (hx21 : rb.x21 = slicePtr)
    (hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat))
    (hx23 : rb.x23 = 1#64) (hx24 : rb.x24 = 24#64) (hcs_dv : CsAboveX25 rb0 rb)
    (hloop_eq : mergeLoopBin PolynomialDecoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
      mergeLoopBin PolynomialDecoder.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97)
    (hb : LoopBudgetU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 98 () curM cur (rest0.length - len.toNat) 97 curPhys curSlots) :
    Reaches onExit (pl.atomAddr mergePolyDecoderAtom.id + 0x120#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 160#64) (deps.stackNeedU 0 5424 - 160) ∗
        ptsToUninit (rb0.sp - 160#64) 8 ∗ ptsToUninit ((rb0.sp - 160#64) + 8#64) 24 ∗
        ptsToUninit ((rb0.sp - 160#64) + 32#64) 48 ∗ SavedFrame160X25 (rb0.sp - 160#64) rb0 ∗
        PolyDecFlexOwn (mode == .canon) block msgPtr curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (pdPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have ⟨hsp_al, _, _, _, herr48, _, herr10⟩ := spFrame160_bounds hsp0 hsp_bound
  have hv128 := veneerAt_of_all hven (off := 0x128); have hv268 := veneerAt_of_all hven (off := 0x268)
  have hstk := deps.baseCalleeStack_bounds; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps hgt hb
  have hneed_dv := stackNeedU_varint_le deps 0 5424 160 (by decide) (by decide)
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
    have hmf : PolynomialDecoder.mergeField curM 4#32 wt_f rest 97 = .error (.unexpectedWireType .varint wt_f) := by
      simp only [PolynomialDecoder.mergeField, show (4#32 == 1#32) = false from rfl,
        show (4#32 == 2#32) = false from rfl, show (4#32 == 3#32) = false from rfl,
        show (4#32 == 4#32) = true from rfl, Bool.false_eq_true, ↓reduceIte,
        mergeBool_ne rest hwt_ne, Bind.bind, Except.bind]
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ :=
      loopU_err_of_field protoPrefixStep_polynomialDecoder_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq hb
    subst hlin; have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
    sym_steps to 0x268; simp only [BitVec.add_assoc]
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
    sym_steps to 0x380; sym_bind_regs rb380
    sep_rw [polyDecFlexOwn_to_own false block msgPtr curM]
    refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
      (pd_err380 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
        .lengthDelimited curM rb_ret.x0 (curPhys - prostErrStepPhys) (curSlots - prostErrStepSlots)
        e rb0 rb380 hcode hven hmm hsp0 hsp_bound rfl rfl (hcs_dv.of_sym_call rb380 ‹_›)
        (by omega) (by omega) (by omega) (by omega)))
  · have hwt_eq : wt_f = .varint := hwt0.mp (beq_iff_eq.mpr (by simpa using hwt_nz))
    subst hwt_eq; sym_steps to 0x128
    sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega)
      (by cases mode with
        | linear => exact Or.inl rfl
        | canon =>
          obtain ⟨_, _, _, _, _, _, hmf_ok, _, _⟩ := loopU_step_canon_info hgt hdk hb
          rcases hdv : decodeVarint rest with _ | ⟨v, r⟩
          · simp [PolynomialDecoder.mergeField, mergeBool_err hdv, Bind.bind, Except.bind] at hmf_ok
          · exact Or.inr ⟨v, r, rfl⟩))
    rcases hdv_f : decodeVarint rest with edv | ⟨v, rest'⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_f, hpa_sub, hsa_sub⟩
      sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x1) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
      have hmf : PolynomialDecoder.mergeField curM 4#32 .varint rest 97 = .error edv := by
        simp only [PolynomialDecoder.mergeField, show (4#32 == 1#32) = false from rfl,
          show (4#32 == 2#32) = false from rfl, show (4#32 == 3#32) = false from rfl,
          show (4#32 == 4#32) = true from rfl, Bool.false_eq_true, ↓reduceIte,
          mergeBool_err hdv_f, Bind.bind, Except.bind]
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ :=
        loopU_err_of_field protoPrefixStep_polynomialDecoder_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq hb
      subst hlin
      conv in regsOwn _ => rw [regs_with_x0 hx0_f]
      sym_steps to 0x134; sym_branch hcbnz
      · sym_steps to 0x380; sym_bind_regs rb380
        sep_rw [polyDecFlexOwn_to_own false block msgPtr curM]
        exact Reaches.mono_pre (by sep_perm) (pd_err380 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
          physAvail slotsAvail rfl .lengthDelimited curM rb_ret.x1 pa' sa' e rb0 rb380 hcode hven hmm hsp0 hsp_bound
          rfl rfl (hcs_dv.of_sym_call rb380 ‹_›) (by omega) (by omega) (by omega) (by omega))
      · exfalso; exact hbox_ne (by simpa using hcbnz)
    · dsimp only; sym_open_inv as ⟨hx0_f, hx1_f⟩; have hlt_v := decodeVarint_length_lt hdv_f
      have hmf : PolynomialDecoder.mergeField curM 4#32 .varint rest 97 =
          .ok ({ curM with isComplete := (v != 0#64) }, rest') := by
        simp only [PolynomialDecoder.mergeField, show (4#32 == 1#32) = false from rfl,
          show (4#32 == 2#32) = false from rfl, show (4#32 == 3#32) = false from rfl,
          show (4#32 == 4#32) = true from rfl, Bool.false_eq_true, ↓reduceIte,
          mergeBool_ok hdv_f, Bind.bind, Except.bind]
      have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_polynomialDecoder_mergeField hgt hdk hmf
        (costP := 0) (costS := 0) (nextF := ()) (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
        (fun _ => rfl) (Nat.sub_le _ _) (Nat.sub_le _ _) hloop_eq hb
      sym_open_inv [PolyDecFlexOwn] as ⟨pad, hb40, hpad7⟩
      dsimp only [pbToProtoPolyDecoder]
      conv in regsOwn _ => rw [regs_with_x0_x1 hx0_f hx1_f]
      sym_steps to 0xa4; sym_bind_regs rbNext
      have hcset : BitVec.truncate 8
          (BitVec.zeroExtend 64
            (BitVec.truncate 32
              (if (v == 0#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
              else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64))) =
          (if (v != 0#64) = true then 1#8 else 0#8) := by
        cases h : (v == 0#64) <;> simp [bne, h]
      rw [hcset]
      sep_rw [pdFlexOwn_intro (block := block) msgPtr (mode == .canon) { curM with isComplete := (v != 0#64) } pad hb40 hpad7]
      exact Reaches.mono_pre (by sep_perm) (ih { curM with isComplete := (v != 0#64) } rest' curPhys curSlots rbNext
        (by omega) (by omega) (by dsimp only; omega) rfl rfl rfl rfl rfl rfl rfl
        (hcs_dv.of_sym_call rbNext ‹_›) hloop' hb')

end PolynomialDecoderBase

end LibsignalBinary.Proofs.Spqr.ProtoMergePolyDecBase
