/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Prost -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `EpochDirection` `prost::encoding::message::merge` Proof (`ProtoMergeEpoch`)

Proves `0-sorry` unified `AbiCallOk` contract `merge_epoch_direction_unified_atom_ok`
(parameterized over `BudgetMode`, freshness `Bool × Bool`, and `SpqrProtoCodecDepsU`) and legacy
`merge_epoch_direction_atom_ok` matching `prostMessageMergeSpec` for `EpochDirection`
(`depth = 98`, `maxStack = 1`) in `LibsignalBinary`
Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeEpoch

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepExists_intro pure_sepConj_intro_left bupd_mono length_leBytes64)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (EpochDirectionPB)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr
  decodeVarint decodeKey checkWireType skipField mergeUint32 mergeBytes mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (decodeVarint_length_lt
  mergeLoopBin mergeMessageBin protoPrefixStep_epochDirectionPB_mergeField)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn EpochDirectionPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstDecodeErrOwn prostMessageMergeSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeEpochDirectionAtom
  decodeVarint_suffix skipField_suffix mergeBytes_suffix
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6 decodeKey_err_of_zero_tag decodeKey_ok_of_checks
  ProstSubCursorOwn prostSubCursorOwn_init prostErrStepPhys prostErrStepSlots
  prostDecodeErrOwn_mono mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers veneerAt_of_all SpqrProtoCodecDeps
  mergeMessage_of_bin_none prostSubCursorOwn_finish_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (CsAboveX22 SavedFrame96 regs96_norm regs_with_x0
  regs_with_x0_x1 wt_ne2_of_branch wt_eq2_of_branch subs_hs_iff_le ofNat_le_iff ofNat_lt_iff
  ofNat_eq_iff wt_not_lt6 wt_lt6 w_lsr3_eq w_lsr3_trunc_eq
  err_ptr_ne_zero reaches_forget_sub_cursor reaches_forget_buf_cursor refold_sub_cursor
  join_pts_8_8 join_pts_8_1_1 uninit_8_eq uninit_8_8_eq uninit_9_1_eq
  nonown_init_8 nonown_init_append spFrame_align16)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon msgPhysNeedU
  msgSlotsNeedU LoopBudgetU loopBudgetU_init loopBudgetU_has_step_lin
  loopBudgetU_decode_varint_ok_or_lin loopU_exit_ok loopU_err_of_eof loopU_err_of_dk
  loopU_err_of_field loopU_step_not_canon loopU_step_canon_info loopU_ok_of_field
  MaybeZeroCapByteVecOwn maybeZeroCapByteVec_to_spqrByteVecOwn EpochDirFlexOwn
  epochDirFlexOwn_to_own prostMessageMergeUnifiedSpec bytesCostP bytesCostS SpqrProtoCodecDepsU
  err_from_uninit_u_ok err_push_wrap_u_ok sub_decode_varint_u_ok sub_skip_field_u_ok
  sub_bytes_merge_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (spqrProtoCodecDepsToU
  stackNeedU_frame_le stackNeedU_varint_le stackNeedU_bytes_le need_ge_varint_u loopBudgetU_varint_le
  entry_err_wt_is_linear entry_dv_ok_or_lin entry_err_dv_is_linear entry_err_len_is_linear
  sub_len_bv_u epochDirStepCanon)

@[expose] def epochDirectionCallOffs : List Nat := [0x2c, 0x6c, 0x94, 0xb0, 0xf4, 0x10c, 0x124, 0x1fc, 0x224]

section EpochDirection

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
  (dq : Dfrac) (fr0 : Bool × Bool) (msg : EpochDirectionPB)
  (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

private theorem edFlexOwn_intro (fr : Bool × Bool) (pb : EpochDirectionPB) (pad : List (BitVec 8))
    (hb : msgPtr.toNat + 0x38 ≤ 2 ^ 64) (hp : pad.length = 4) :
    (MaybeZeroCapByteVecOwn fr.1 block msgPtr pb.next ∗
     MaybeZeroCapByteVecOwn fr.2 block (msgPtr + 0x18#64) pb.prev ∗
     ptsToU32 (msgPtr + 0x30#64) .full pb.ctr ∗ ptsTo (msgPtr + 0x34#64) .full pad) ⊢
      EpochDirFlexOwn fr block msgPtr pb := by
  unfold EpochDirFlexOwn
  refine Entails.trans ?_ (sepExists_intro _ pad)
  exact pure_sepConj_intro_left ⟨hb, hp⟩ Entails.rfl

private theorem edOwn_intro (pb : EpochDirectionPB) (pad : List (BitVec 8))
    (hb : msgPtr.toNat + 0x38 ≤ 2 ^ 64) (hp : pad.length = 4) :
    (SpqrByteVecOwn block msgPtr .full pb.next ∗ SpqrByteVecOwn block (msgPtr + 0x18#64) .full pb.prev ∗
     ptsToU32 (msgPtr + 0x30#64) .full pb.ctr ∗ ptsTo (msgPtr + 0x34#64) .full pad) ⊢
      EpochDirectionPBOwn block msgPtr .full pb := by
  unfold EpochDirectionPBOwn
  refine Entails.trans ?_ (sepExists_intro _ pad)
  exact pure_sepConj_intro_left ⟨hb, hp⟩ Entails.rfl

private abbrev edPost (wt : WireType) (rb0 : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
    StackBelow rb0.sp (deps.stackNeedU 0 5360) ∗
    (prostMessageMergeUnifiedSpec (fun b p _ m => EpochDirFlexOwn fr0 b p m) EpochDirectionPBOwn
      EpochDirectionPB.mergeField heap block wt 98 1 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
      physAvail slotsAvail
      (msgPhysNeedU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepPhys deps.errPhys 1 wt fr0 msg bs 98)
      (msgSlotsNeedU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepSlots deps.errSlots 1 wt fr0 msg bs 98)
      (deps.stackNeedU 0 5360)).post rb0 rb'

private abbrev EdIH (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs) (fuel : Nat) : Prop :=
  ∀ (curF : Bool × Bool) (curM : EpochDirectionPB) (cur : List (BitVec 8))
    (curPhys curSlots : Nat) (rb : MachineRegs),
    cur.length - (rest0.length - len.toNat) ≤ fuel → cur.length ≤ rest0.length →
    rb.sp = rb0.sp - 96#64 → rb.x19 = bufPtrPtr → rb.x20 = msgPtr → rb.x21 = slicePtr →
    rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat) → CsAboveX22 rb0 rb →
    mergeLoopBin EpochDirectionPB.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
      mergeLoopBin EpochDirectionPB.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97 →
    LoopBudgetU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail fr0 msg bs 98 curF curM cur (rest0.length - len.toNat) 97 curPhys curSlots →
    Reaches onExit (pl.atomAddr mergeEpochDirectionAtom.id + 0xa0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 96#64) (deps.stackNeedU 0 5360 - 96) ∗
        ptsToUninit (rb0.sp - 96#64) 48 ∗ SavedFrame96 (rb0.sp - 96#64) rb0 ∗
        EpochDirFlexOwn curF block msgPtr curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (edPost deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail .lengthDelimited rb0)

private theorem ed_err74 (hlin : mode = .linear) (wt : WireType) (mErr : EpochDirectionPB)
    (pa' sa' : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergeEpochDirectionAtom pl)
    (hmm : mergeMessage EpochDirectionPB.mergeField wt msg bs 98 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 96#64) (hcs0 : CsAboveX22 rb0 rb)
    (hpa' : physAvail - msgPhysNeedU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepPhys deps.errPhys 1 wt fr0 msg bs 98 ≤ pa')
    (hsa' : slotsAvail - msgSlotsNeedU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepSlots deps.errSlots 1 wt fr0 msg bs 98 ≤ sa') :
    Reaches onExit (pl.atomAddr mergeEpochDirectionAtom.id + 0x74#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 96#64) (deps.stackNeedU 0 5360 - 96) ∗
        ptsToUninit (rb0.sp - 96#64) 48 ∗ SavedFrame96 (rb0.sp - 96#64) rb0 ∗
        EpochDirectionPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb.x1 1 ∗ heap pa' sa')
      (edPost deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail wt rb0) := by
  subst hlin
  have ⟨hsp_al, _, _, _⟩ := spFrame_align16 96 hsp0 hsp_bound
  unfold edPost prostMessageMergeUnifiedSpec; rw [hmm]
  rcases hcs0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hrb_eq : rb = { rb with sp := rb0.sp - 96#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  dsimp only [SavedFrame96]; sym_steps; sym_stack_free; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ mErr))
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ pa'))
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ sa'))
  have hp := And.intro hpa' hsa'; sep_frame

private theorem ed_err6c (hlin : mode = .linear) (wt : WireType) (mErr : EpochDirectionPB)
    (initBytes : List (BitVec 8)) (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergeEpochDirectionAtom pl)
    (hven : AtomNoVeneers pl mergeEpochDirectionAtom.id epochDirectionCallOffs)
    (hmm : mergeMessage EpochDirectionPB.mergeField wt msg bs 98 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 96#64) (hx0 : rb.x0 = rb0.sp - 96#64) (hcs0 : CsAboveX22 rb0 rb)
    (hinit : initBytes.length ≤ 48 ∧ 8 ≤ initBytes.length ∧
      ∃ k : Nat, k < 11 ∧ initBytes.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k))
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepPhys deps.errPhys 1 wt fr0 msg bs 98 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepSlots deps.errSlots 1 wt fr0 msg bs 98 ≤ sa - prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergeEpochDirectionAtom.id + 0x6c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 96#64) (deps.stackNeedU 0 5360 - 96) ∗
        ptsTo (rb0.sp - 96#64) .full initBytes ∗
        ptsToUninit ((rb0.sp - 96#64) + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗
        SavedFrame96 (rb0.sp - 96#64) rb0 ∗ EpochDirectionPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa)
      (edPost deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail wt rb0) := by
  subst hlin
  have hv6c := veneerAt_of_all hven (off := 0x6c); have hstk := deps.baseCalleeStack_bounds
  have ⟨hsp_al, hsp48, _, _⟩ := spFrame_align16 96 hsp0 hsp_bound; obtain ⟨hl48, hl8, hkind⟩ := hinit
  have hneed_le : 32 + deps.allocStack ≤ deps.stackNeedU 0 5360 - 96 := by
    dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
  have hrb_eq : rb = { rb with sp := rb0.sp - 96#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_call (err_from_uninit_u_ok deps rfl (rb0.sp - 96#64) initBytes 1 pa sa)
  sym_steps to 0x74; sym_bind_regs rb74
  exact Reaches.mono_pre (by sep_perm) (ed_err74 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs
    physAvail slotsAvail rfl wt mErr (pa - prostErrStepPhys) (sa - prostErrStepSlots) e rb0 rb74 hcode hmm hsp0 hsp_bound rfl (hcs0.of_sym_call rb74 hcs) hpa' hsa')

private theorem ed_err224 (hlin : mode = .linear) (wt : WireType) (mErr : EpochDirectionPB)
    (boxPtr : BitVec 64) (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergeEpochDirectionAtom pl)
    (hven : AtomNoVeneers pl mergeEpochDirectionAtom.id epochDirectionCallOffs)
    (hmm : mergeMessage EpochDirectionPB.mergeField wt msg bs 98 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 96#64) (hx0 : rb.x0 = rb0.sp - 96#64) (hcs0 : CsAboveX22 rb0 rb)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepPhys deps.errPhys 1 wt fr0 msg bs 98 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepSlots deps.errSlots 1 wt fr0 msg bs 98 ≤ sa - prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergeEpochDirectionAtom.id + 0x224#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 96#64) (deps.stackNeedU 0 5360 - 96) ∗
        ptsToU64 (rb0.sp - 96#64) .full boxPtr ∗ ptsToUninit ((rb0.sp - 96#64) + 8#64) 40 ∗
        SavedFrame96 (rb0.sp - 96#64) rb0 ∗ EpochDirectionPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block boxPtr 0 ∗ heap pa sa)
      (edPost deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail wt rb0) := by
  subst hlin
  have hv224 := veneerAt_of_all hven (off := 0x224); have hstk := deps.baseCalleeStack_bounds
  have ⟨hsp_al, _, _, _⟩ := spFrame_align16 96 hsp0 hsp_bound
  have hneed_le : 176 + Nat.max deps.allocStack deps.reallocStack ≤ deps.stackNeedU 0 5360 - 96 := by
    dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
  let entry : ProstStackEntry := ⟨rb.x1, rb.x2, rb.x3, rb.x4⟩
  have hpure_push : rb.x0 = rb0.sp - 96#64 ∧ rb.x1 = entry.msgPtr ∧ rb.x2 = entry.msgLen ∧
      rb.x3 = entry.fieldPtr ∧ rb.x4 = entry.fieldLen ∧ (0 : Nat) ≤ 5 ∧ prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa :=
    ⟨hx0, rfl, rfl, rfl, rfl, by decide, hp_step, hs_step⟩
  have hrb_eq : rb = { rb with sp := rb0.sp - 96#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_call (err_push_wrap_u_ok deps rfl (rb0.sp - 96#64) boxPtr entry 0 pa sa)
  sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩; unfold edPost prostMessageMergeUnifiedSpec; rw [hmm]
  have hcs_ret := hcs0.of_call hcs
  rcases hcs0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hcs_ret with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only [SavedFrame96]; sym_steps; sym_stack_free; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ mErr))
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ pa'))
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ sa'))
  have hp : physAvail - msgPhysNeedU .linear EpochDirectionPB.mergeField epochDirStepCanon deps.stepPhys deps.errPhys 1 wt fr0 msg bs 98 ≤ pa' ∧
      slotsAvail - msgSlotsNeedU .linear EpochDirectionPB.mergeField epochDirStepCanon deps.stepSlots deps.errSlots 1 wt fr0 msg bs 98 ≤ sa' := ⟨by omega, by omega⟩
  sep_frame

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 350000 in
private theorem ed_dispatch (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergeEpochDirectionAtom pl)
    (hven : AtomNoVeneers pl mergeEpochDirectionAtom.id epochDirectionCallOffs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.maxWireLen) (hdv0 : decodeVarint bs = .ok (len, rest0))
    (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
    (fuel : Nat) (ih : EdIH deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curF : Bool × Bool) (curM : EpochDirectionPB) (cur rest : List (BitVec 8))
    (keyVal : BitVec 64) (wt_f : WireType) (curPhys curSlots : Nat) (rb : MachineRegs)
    (hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1) (hcur_le : cur.length ≤ rest0.length)
    (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hwt0 : ((keyVal &&& 7#64) == 0#64) = true ↔ wt_f = .varint)
    (hdk : decodeKey cur = .ok (((keyVal.truncate 32) >>> 3, wt_f), rest))
    (hrb_sp : rb.sp = rb0.sp - 96#64) (hx0 : rb.x0 = keyVal &&& 7#64)
    (hx1 : rb.x1 = BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal.truncate 32) >>> 3)))
    (hx19 : rb.x19 = bufPtrPtr) (hx20 : rb.x20 = msgPtr) (hx21 : rb.x21 = slicePtr)
    (hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat)) (hcs_dv : CsAboveX22 rb0 rb)
    (hloop_eq : mergeLoopBin EpochDirectionPB.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
      mergeLoopBin EpochDirectionPB.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97)
    (hb : LoopBudgetU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail fr0 msg bs 98 curF curM cur (rest0.length - len.toNat) 97 curPhys curSlots) :
    Reaches onExit (pl.atomAddr mergeEpochDirectionAtom.id + 0xd4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 96#64) (deps.stackNeedU 0 5360 - 96) ∗
        ptsToUninit (rb0.sp - 96#64) 48 ∗ SavedFrame96 (rb0.sp - 96#64) rb0 ∗
        EpochDirFlexOwn curF block msgPtr curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (edPost deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have ⟨hsp_al, hsp48, _, hsp10⟩ := spFrame_align16 96 hsp0 hsp_bound
  have hv94 := veneerAt_of_all hven (off := 0x94); have hvf4 := veneerAt_of_all hven (off := 0xf4)
  have hv10c := veneerAt_of_all hven (off := 0x10c); have hv124 := veneerAt_of_all hven (off := 0x124)
  have hv1fc := veneerAt_of_all hven (off := 0x1fc); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds; have htr_wt := hwt_tr8.symm
  have hneed_bm := stackNeedU_bytes_le deps 0 5360 96 (by decide) (by decide)
  have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps hgt hb
  have hneed_dv := stackNeedU_varint_le deps 0 5360 96 (by decide) (by decide)
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 96#64, x0 := keyVal &&& 7#64,
        x1 := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal.truncate 32) >>> 3)),
        x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr, x22 := BitVec.ofNat 64 (rest0.length - len.toNat) } := by
    cases rb; subst hrb_sp hx0 hx1 hx19 hx20 hx21 hx22; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0xd8; sym_branch htag1
  · have ht1 : (keyVal.truncate 32) >>> 3 = 1#32 := by rw [← w_lsr3_eq]; simpa using htag1
    rw [ht1] at hdk; sym_branch hwt_nz
    · have hwt_ne : wt_f ≠ .varint := fun heq =>
        (by simpa using hwt_nz : keyVal &&& 7#64 ≠ 0#64) (beq_iff_eq.mp (hwt0.mpr heq))
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field (ef := .unexpectedWireType .varint wt_f)
        protoPrefixStep_epochDirectionPB_mergeField hdv0 hlen_le hgt hdk
        (by cases wt_f <;> first | exact absurd rfl hwt_ne | rfl) hloop_eq hb
      subst hlin; have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
      sym_steps to 0x1fc
      have h10 : (rb0.sp - 96#64) + 9#64 + 1#64 = (rb0.sp - 96#64) + 10#64 := by rw [BitVec.add_assoc]; rfl
      rw [h10]
      sep_rw [Entails.of_eq (join_pts_8_1_1 (rb0.sp - 96#64) 0x8000000000000006#64 ((keyVal &&& 7#64).truncate 8) 0#8 hsp10)]
      obtain ⟨hl48, hl8, hkind⟩ := nonown_init_append 0x8000000000000006#64 [(keyVal &&& 7#64).truncate 8, 0#8] 6 (by simp)
      have hp_f : prostErrStepPhys ≤ curPhys := by omega
      have hs_f : prostErrStepSlots ≤ curSlots := by omega
      have hneed_le : 32 + deps.allocStack ≤ deps.stackNeedU 0 5360 - 96 := by
        dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
      sym_call (err_from_uninit_u_ok deps rfl (rb0.sp - 96#64) (leBytes64 0x8000000000000006#64 ++ [(keyVal &&& 7#64).truncate 8, 0#8]) 0 curPhys curSlots)
      sym_steps to 0x224; sym_bind_regs rb224
      sep_rw [epochDirFlexOwn_to_own curF block msgPtr curM]
      refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
        (ed_err224 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rfl
          .lengthDelimited curM rb_ret.x0 (curPhys - prostErrStepPhys) (curSlots - prostErrStepSlots)
          e rb0 rb224 hcode hven hmm hsp0 hsp_bound rfl rfl (hcs_dv.of_sym_call rb224 ‹_›) (by omega) (by omega) (by omega) (by omega)))
    · have hwt_eq : wt_f = .varint := hwt0.mp (beq_iff_eq.mpr (by simpa using hwt_nz))
      subst hwt_eq; sym_steps to 0x124
      sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega)
        (by cases mode with
          | linear => exact Or.inl rfl
          | canon =>
            obtain ⟨_, _, _, _, _, _, hmf_ok, _, _⟩ := loopU_step_canon_info hgt hdk hb
            rcases hdv : decodeVarint rest with _ | ⟨v, r⟩
            · simp [EpochDirectionPB.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind, hdv] at hmf_ok
            · exact Or.inr ⟨v, r, rfl⟩))
      have hcw0 : checkWireType .varint .varint = .ok () := rfl
      rcases hdv_f : decodeVarint rest with edv | ⟨v, rest'⟩
      · dsimp only; sym_open_inv as ⟨pa', sa', hx0_f, hpa_sub, hsa_sub⟩
        sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x1) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
        have hmf : EpochDirectionPB.mergeField curM 1#32 .varint rest 97 = .error edv := by
          simp only [EpochDirectionPB.mergeField, mergeUint32, hcw0, Bind.bind, Except.bind, hdv_f]; rfl
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_epochDirectionPB_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq hb
        subst hlin
        conv in regsOwn _ => rw [regs_with_x0 hx0_f]
        sym_steps to 0x130; sym_branch hcbnz
        · sym_steps to 0x224; sym_bind_regs rb224
          sep_rw [epochDirFlexOwn_to_own curF block msgPtr curM]
          exact Reaches.mono_pre (by sep_perm) (ed_err224 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs
            physAvail slotsAvail rfl .lengthDelimited curM rb_ret.x1 pa' sa' e rb0 rb224 hcode hven hmm hsp0 hsp_bound
            rfl rfl (hcs_dv.of_sym_call rb224 ‹_›) (by omega) (by omega) (by omega) (by omega))
        · exfalso; exact hbox_ne (by simpa using hcbnz)
      · dsimp only; sym_open_inv as ⟨hx0_f, hx1_f⟩; have hlt_v := decodeVarint_length_lt hdv_f
        have hmf : EpochDirectionPB.mergeField curM 1#32 .varint rest 97 = .ok ({ curM with ctr := v.truncate 32 }, rest') := by
          simp only [EpochDirectionPB.mergeField, mergeUint32, hcw0, Bind.bind, Except.bind, hdv_f]; rfl
        have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_epochDirectionPB_mergeField hgt hdk hmf
          (costP := 0) (costS := 0) (nextF := curF) (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
          (fun _ => rfl) (Nat.sub_le _ _) (Nat.sub_le _ _) hloop_eq hb
        sym_open_inv [EpochDirFlexOwn] as ⟨pad, hb56, hpad4⟩
        conv in regsOwn _ => rw [regs_with_x0_x1 hx0_f hx1_f]
        sym_steps to 0xa0; sym_bind_regs rbNext
        sep_rw [edFlexOwn_intro (block := block) msgPtr curF { curM with ctr := v.truncate 32 } pad hb56 hpad4]
        exact Reaches.mono_pre (by sep_perm) (ih curF { curM with ctr := v.truncate 32 } rest' curPhys curSlots rbNext
          (by omega) (by omega) rfl rfl rfl rfl rfl (hcs_dv.of_sym_call rbNext ‹_›) hloop' hb')
  · have ht1_ne : (keyVal.truncate 32) >>> 3 ≠ 1#32 := by rw [← w_lsr3_eq]; simpa using htag1
    sym_steps to 0xe0; sym_branch htag2
    · have ht2 : (keyVal.truncate 32) >>> 3 = 2#32 := by rw [← w_lsr3_eq]; simpa using htag2
      rw [ht2] at hdk; sym_open_inv [EpochDirFlexOwn] as ⟨pad, hb56, hpad4⟩; sym_steps to 0x10c
      have ⟨hbm_p, hbm_s, hbm_can⟩ :
          bytesCostP mode deps.bytesPhys wt_f rest ≤ curPhys ∧
          bytesCostS mode deps.bytesSlots wt_f rest ≤ curSlots ∧
          (mode = .canon → curF.1 = true ∧ ∃ newBs cur', mergeBytes wt_f rest = .ok (newBs, cur')) := by
        cases mode with
        | linear =>
          have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
          dsimp only [bytesCostP, bytesCostS]
          exact ⟨by omega, by omega, fun h => nomatch h⟩
        | canon =>
          obtain ⟨_, cp, cs, _, _, hsc, _, hcp, hcs⟩ := loopU_step_canon_info hgt hdk hb
          unfold epochDirStepCanon at hsc
          simp only [show (2#32 == 1#32) = false from rfl, Bool.false_eq_true, ↓reduceIte,
            beq_self_eq_true] at hsc
          rcases hfr1 : curF.1 with _ | _
          · simp [hfr1] at hsc
          · rcases hmb : mergeBytes wt_f rest with _ | ⟨newBs, cur'⟩
            · simp [hfr1, hmb, Except.toOption] at hsc
            · simp only [hfr1, hmb, Except.toOption, Option.isSome_some, Bool.and_self, ↓reduceIte,
                Option.some.injEq, Prod.mk.injEq] at hsc
              rcases hsc with ⟨_, rfl, rfl⟩
              exact ⟨hcp, hcs, fun _ => ⟨rfl, newBs, cur', rfl⟩⟩
      sym_call (sub_bytes_merge_u_ok deps curF.1 wt_f msgPtr bufPtrPtr slicePtr dataPtr dq curM.next bs rest curPhys curSlots (by omega) hbm_can)
      rcases hmb : mergeBytes wt_f rest with emb | ⟨newBs, rest'⟩
      · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
        sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
        have hmf : EpochDirectionPB.mergeField curM 2#32 wt_f rest 97 = .error emb := by
          simp only [EpochDirectionPB.mergeField, Bind.bind, Except.bind, hmb]; rfl
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_epochDirectionPB_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq hb
        subst hlin
        dsimp only [bytesCostP, bytesCostS] at hpa_sub hsa_sub
        sym_branch hcbnz
        · sym_steps to 0x224; sym_bind_regs rb224
          sep_rw [maybeZeroCapByteVec_to_spqrByteVecOwn curF.2 block (msgPtr + 0x18#64) curM.prev]
          sep_rw [edOwn_intro (block := block) msgPtr curM pad hb56 hpad4]
          exact Reaches.mono_pre (by sep_perm) (ed_err224 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rfl
            .lengthDelimited curM rb_ret.x0 pa' sa' e rb0 rb224 hcode hven hmm hsp0 hsp_bound rfl rfl
            (hcs_dv.of_sym_call rb224 ‹_›) (by omega) (by omega) (by omega) (by omega))
        · exfalso; exact hbox_ne (by simpa using hcbnz)
      · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩; have ⟨hlt_mb, _⟩ := mergeBytes_suffix hmb
        have hmf : EpochDirectionPB.mergeField curM 2#32 wt_f rest 97 = .ok ({ curM with next := newBs }, rest') := by
          simp only [EpochDirectionPB.mergeField, Bind.bind, Except.bind, hmb]; rfl
        have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_epochDirectionPB_mergeField hgt hdk hmf
          (costP := bytesCostP mode deps.bytesPhys wt_f rest) (costS := bytesCostS mode deps.bytesSlots wt_f rest)
          (nextF := (false, curF.2))
          (fun hlin => by
            subst hlin
            have h1 := Nat.mul_le_mul_left deps.stepPhys (show 1 ≤ cur.length - rest'.length by omega)
            have h2 := Nat.mul_le_mul_left deps.stepSlots (show 1 ≤ cur.length - rest'.length by omega)
            exact ⟨by dsimp only [bytesCostP]; omega, by dsimp only [bytesCostS]; omega⟩)
          (fun hcan => by
            have ⟨hfr1, _⟩ := hbm_can hcan
            simp [epochDirStepCanon, hfr1, hmb, Except.toOption, bytesCostP, bytesCostS, hcan])
          hpa_sub hsa_sub hloop_eq hb
        conv in regsOwn _ => rw [regs_with_x0 hx0_ok]
        sym_steps to 0xa0; sym_bind_regs rbNext
        sep_rw [Entails.of_eq (show SpqrByteVecOwn block msgPtr .full newBs = MaybeZeroCapByteVecOwn false block msgPtr newBs from rfl)]
        sep_rw [edFlexOwn_intro (block := block) msgPtr (false, curF.2) { curM with next := newBs } pad hb56 hpad4]
        exact Reaches.mono_pre (by sep_perm) (ih (false, curF.2) { curM with next := newBs } rest' pa' sa' rbNext
          (by omega) (by omega) rfl rfl rfl rfl rfl (hcs_dv.of_sym_call rbNext ‹_›) hloop' hb')
    · have ht2_ne : (keyVal.truncate 32) >>> 3 ≠ 2#32 := by rw [← w_lsr3_eq]; simpa using htag2
      sym_steps to 0xe8; sym_branch htag3_ne
      · have ht3_ne : (keyVal.truncate 32) >>> 3 ≠ 3#32 := by rw [← w_lsr3_eq]; simpa using htag3_ne
        have hlin := loopU_step_not_canon hgt hdk (by simp [epochDirStepCanon, ht1_ne, ht2_ne, ht3_ne]) hb
        subst hlin; have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
        sym_steps to 0x94; have htr_tag := w_lsr3_trunc_eq keyVal
        have hsk_p : deps.skipPhys ≤ curPhys := by omega
        have hsk_s : deps.skipSlots ≤ curSlots := by omega
        have hneed_sk : deps.skipStack ≤ deps.stackNeedU 0 5360 - 96 := by
          dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
        sym_call (sub_skip_field_u_ok deps rfl wt_f ((keyVal.truncate 32) >>> 3) 97 bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega))
        rcases hsk : skipField wt_f ((keyVal.truncate 32) >>> 3) rest 97 with esk | rest'
        · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
          sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
          sep_rw [prostDecodeErrOwn_mono block rb_ret.x0 (by decide : 0 ≤ 1)]
          have hmf : EpochDirectionPB.mergeField curM ((keyVal.truncate 32) >>> 3) wt_f rest 97 = .error esk := by
            simp only [EpochDirectionPB.mergeField, beq_iff_eq, ht1_ne, ht2_ne, ht3_ne, ↓reduceIte, Bind.bind, Except.bind, hsk]
          obtain ⟨_, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_epochDirectionPB_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq hb
          sym_steps to 0x9c; sym_branch hcbnz
          · sym_bind_regs rb74
            sep_rw [epochDirFlexOwn_to_own curF block msgPtr curM]
            exact Reaches.mono_pre (by sep_perm) (ed_err74 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0
              msg bs physAvail slotsAvail rfl .lengthDelimited curM pa' sa' e rb0 rb74 hcode hmm hsp0 hsp_bound rfl (hcs_dv.of_sym_call rb74 ‹_›) (by omega) (by omega))
          · exfalso; exact hbox_ne (by simpa using hcbnz)
        · dsimp only; sym_open_inv as ⟨hx0_sk⟩; have ⟨hle_sk, _⟩ := skipField_suffix hsk
          have hmf : EpochDirectionPB.mergeField curM ((keyVal.truncate 32) >>> 3) wt_f rest 97 = .ok (curM, rest') := by
            simp only [EpochDirectionPB.mergeField, beq_iff_eq, ht1_ne, ht2_ne, ht3_ne, ↓reduceIte, Bind.bind, Except.bind, hsk]
          have ⟨hloop', hb'⟩ := loopU_ok_of_field (mode := .linear) protoPrefixStep_epochDirectionPB_mergeField hgt hdk hmf
            (costP := 0) (costS := 0) (nextF := curF) (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
            (fun h => nomatch h) (Nat.sub_le _ _) (Nat.sub_le _ _) hloop_eq hb
          conv in regsOwn _ => rw [regs_with_x0 hx0_sk]
          sym_steps to 0xa0; sym_bind_regs rbNext
          exact Reaches.mono_pre (by sep_perm) (ih curF curM rest' curPhys curSlots rbNext
            (by omega) (by omega) rfl rfl rfl rfl rfl (hcs_dv.of_sym_call rbNext ‹_›) hloop' hb')
      · have ht3 : (keyVal.truncate 32) >>> 3 = 3#32 := by rw [← w_lsr3_eq]; simpa using htag3_ne
        rw [ht3] at hdk; sym_open_inv [EpochDirFlexOwn] as ⟨pad, hb56, hpad4⟩; sym_steps to 0xf4
        have ⟨hbm_p, hbm_s, hbm_can⟩ :
            bytesCostP mode deps.bytesPhys wt_f rest ≤ curPhys ∧
            bytesCostS mode deps.bytesSlots wt_f rest ≤ curSlots ∧
            (mode = .canon → curF.2 = true ∧ ∃ newBs cur', mergeBytes wt_f rest = .ok (newBs, cur')) := by
          cases mode with
          | linear =>
            have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
            dsimp only [bytesCostP, bytesCostS]
            exact ⟨by omega, by omega, fun h => nomatch h⟩
          | canon =>
            obtain ⟨_, cp, cs, _, _, hsc, _, hcp, hcs⟩ := loopU_step_canon_info hgt hdk hb
            unfold epochDirStepCanon at hsc
            simp only [show (3#32 == 1#32) = false from rfl, show (3#32 == 2#32) = false from rfl,
              Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hsc
            rcases hfr2 : curF.2 with _ | _
            · simp [hfr2] at hsc
            · rcases hmb : mergeBytes wt_f rest with _ | ⟨newBs, cur'⟩
              · simp [hfr2, hmb, Except.toOption] at hsc
              · simp only [hfr2, hmb, Except.toOption, Option.isSome_some, Bool.and_self, ↓reduceIte,
                  Option.some.injEq, Prod.mk.injEq] at hsc
                rcases hsc with ⟨_, rfl, rfl⟩
                exact ⟨hcp, hcs, fun _ => ⟨rfl, newBs, cur', rfl⟩⟩
        sym_call (sub_bytes_merge_u_ok deps curF.2 wt_f (msgPtr + 24#64) bufPtrPtr slicePtr dataPtr dq curM.prev bs rest curPhys curSlots (by omega) hbm_can)
        rcases hmb : mergeBytes wt_f rest with emb | ⟨newBs, rest'⟩
        · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
          sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
          have hmf : EpochDirectionPB.mergeField curM 3#32 wt_f rest 97 = .error emb := by
            simp only [EpochDirectionPB.mergeField, Bind.bind, Except.bind, hmb]; rfl
          obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_epochDirectionPB_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq hb
          subst hlin
          dsimp only [bytesCostP, bytesCostS] at hpa_sub hsa_sub
          sym_branch hcbnz
          · sym_steps to 0x224; sym_bind_regs rb224
            sep_rw [maybeZeroCapByteVec_to_spqrByteVecOwn curF.1 block msgPtr curM.next]
            sep_rw [edOwn_intro (block := block) msgPtr curM pad hb56 hpad4]
            exact Reaches.mono_pre (by sep_perm) (ed_err224 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rfl
              .lengthDelimited curM rb_ret.x0 pa' sa' e rb0 rb224 hcode hven hmm hsp0 hsp_bound rfl rfl
              (hcs_dv.of_sym_call rb224 ‹_›) (by omega) (by omega) (by omega) (by omega))
          · exfalso; exact hbox_ne (by simpa using hcbnz)
        · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩; have ⟨hlt_mb, _⟩ := mergeBytes_suffix hmb
          have hmf : EpochDirectionPB.mergeField curM 3#32 wt_f rest 97 = .ok ({ curM with prev := newBs }, rest') := by
            simp only [EpochDirectionPB.mergeField, Bind.bind, Except.bind, hmb]; rfl
          have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_epochDirectionPB_mergeField hgt hdk hmf
            (costP := bytesCostP mode deps.bytesPhys wt_f rest) (costS := bytesCostS mode deps.bytesSlots wt_f rest)
            (nextF := (curF.1, false))
            (fun hlin => by
              subst hlin
              have h1 := Nat.mul_le_mul_left deps.stepPhys (show 1 ≤ cur.length - rest'.length by omega)
              have h2 := Nat.mul_le_mul_left deps.stepSlots (show 1 ≤ cur.length - rest'.length by omega)
              exact ⟨by dsimp only [bytesCostP]; omega, by dsimp only [bytesCostS]; omega⟩)
            (fun hcan => by
              have ⟨hfr2, _⟩ := hbm_can hcan
              simp [epochDirStepCanon, hfr2, hmb, Except.toOption, bytesCostP, bytesCostS, hcan])
            hpa_sub hsa_sub hloop_eq hb
          conv in regsOwn _ => rw [regs_with_x0 hx0_ok]
          sym_steps to 0xa0; sym_bind_regs rbNext
          sep_rw [Entails.of_eq (show SpqrByteVecOwn block (msgPtr + 24#64) .full newBs = MaybeZeroCapByteVecOwn false block (msgPtr + 0x18#64) newBs from rfl)]
          sep_rw [edFlexOwn_intro (block := block) msgPtr (curF.1, false) { curM with prev := newBs } pad hb56 hpad4]
          exact Reaches.mono_pre (by sep_perm) (ih (curF.1, false) { curM with prev := newBs } rest' pa' sa' rbNext
            (by omega) (by omega) rfl rfl rfl rfl rfl (hcs_dv.of_sym_call rbNext ‹_›) hloop' hb')

set_option linter.unusedSectionVars false in
private theorem ed_loop (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergeEpochDirectionAtom pl)
    (hven : AtomNoVeneers pl mergeEpochDirectionAtom.id epochDirectionCallOffs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.maxWireLen) (hdv0 : decodeVarint bs = .ok (len, rest0))
    (hr0_sub : rest0 = bs.drop (bs.length - rest0.length)) (hr0_le : rest0.length ≤ bs.length)
    (hlen_le : len.toNat ≤ rest0.length) (fuel : Nat) :
    EdIH deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rest0 len rb0 fuel := by
  refine Nat.strongRecOn fuel (fun fuel ih_strong curF curM cur curPhys curSlots rb hfuel hcur_le hrb_sp hx19 hx20 hx21 hx22 hcs0 hloop_eq hb => ?_)
  have hmax_lt := deps.h_maxWireLen_lt; have ⟨hsp_al, hsp48, hsp16, _⟩ := spFrame_align16 96 hsp0 hsp_bound
  have hvb0 := veneerAt_of_all hven (off := 0xb0)
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hcur_lt64 : cur.length < 2 ^ 64 := by omega
  have hlim_lt64 : rest0.length - len.toNat < 2 ^ 64 := by omega
  sym_open_inv [ProstSubCursorOwn, ProstBufCursorOwn]
  conv in regsOwn _ => rw [regs96_norm hrb_sp hx19 hx20 hx21 hx22]
  sym_steps to 0xa8; sep_rw [refold_sub_cursor bufPtrPtr slicePtr dataPtr bs cur ⟨‹_›, ‹_›, ‹_›⟩ ⟨‹_›, ‹_›, ‹_›⟩]
  sym_branch hls
  · sym_branch hne
    · have hle_lim : cur.length ≤ rest0.length - len.toNat := by simpa [ofNat_le_iff hcur_lt64 hlim_lt64] using hls
      have hne_lim : cur.length ≠ rest0.length - len.toNat := by simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using hne
      obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ := loopU_err_of_eof protoPrefixStep_epochDirectionPB_mergeField hdv0 hlen_le hle_lim hne_lim hloop_eq hb
      sym_steps to 0x6c; sep_rw [Entails.of_eq (uninit_8_eq (rb0.sp - 96#64) 0x8000000000000008#64)]; sym_bind_regs rb6c
      sep_rw [epochDirFlexOwn_to_own curF block msgPtr curM]
      refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
        (ed_err6c deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail hlin .lengthDelimited curM
          (leBytes64 0x8000000000000008#64) curPhys curSlots e rb0 rb6c hcode hven hmm hsp0 hsp_bound rfl rfl
          (hcs0.of_step rb6c) (nonown_init_8 0x8000000000000008#64 8) (by omega) (by omega) (by omega) (by omega)))
    · have heq_lim : cur.length = rest0.length - len.toNat := by simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using hne
      have ⟨hmm, hpa_ok, hsa_ok⟩ := loopU_exit_ok protoPrefixStep_epochDirectionPB_mergeField hdv0 hlen_le heq_lim hloop_eq hb
      sep_rw [prostSubCursorOwn_finish_ok bufPtrPtr slicePtr dataPtr bs rest0 cur len.toNat hr0_sub hr0_le hlen_le heq_lim]
      sym_open_inv as ⟨_⟩; unfold edPost prostMessageMergeUnifiedSpec; rw [hmm]
      sep_rw [epochDirFlexOwn_to_own curF block msgPtr curM]
      rcases hcs0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
      dsimp only [SavedFrame96]; sym_steps; sym_stack_free; sym_ret
      refine Entails.trans ?_ (bupd_mono (sepExists_intro _ curPhys))
      refine Entails.trans ?_ (bupd_mono (sepExists_intro _ curSlots))
      have hp := And.intro (rfl : 0#64 = 0#64) (And.intro hpa_ok hsa_ok); sep_frame
  · have hgt : rest0.length - len.toNat < cur.length := by
      have : ¬ (cur.length ≤ rest0.length - len.toNat) := by simpa [ofNat_le_iff hcur_lt64 hlim_lt64, ofNat_lt_iff hlim_lt64 hcur_lt64] using hls
      omega
    have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps hgt hb
    have hneed_dv := stackNeedU_varint_le deps 0 5360 96 (by decide) (by decide)
    sym_steps to 0xb0
    sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs cur curPhys curSlots (by omega)
      (loopBudgetU_decode_varint_ok_or_lin hgt hb))
    rcases hdv_k : decodeVarint cur with edv | ⟨keyVal, rest⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
      sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 1)]
      obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ := loopU_err_of_dk protoPrefixStep_epochDirectionPB_mergeField hdv0 hlen_le hgt
        (by simp [decodeKey, hdv_k, Bind.bind, Except.bind, Except.toOption]) hloop_eq hb
      conv in regsOwn _ => rw [regs_with_x0 hx0_ret]
      sym_steps to 0x74; sym_bind_regs rb74
      sep_rw [epochDirFlexOwn_to_own curF block msgPtr curM]
      exact Reaches.mono_pre (by sep_perm) (ed_err74 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs
        physAvail slotsAvail hlin .lengthDelimited curM pa' sa' e rb0 rb74 hcode hmm hsp0 hsp_bound rfl (hcs0.of_sym_call rb74 hcs) (by omega) (by omega))
    · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩; have hlt_dv := decodeVarint_length_lt hdv_k
      conv in regsOwn _ => rw [regs_with_x0_x1 hx0_ret hx1_ret]
      sym_steps to 0xbc; sym_branch hhi32
      · obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ := loopU_err_of_dk protoPrefixStep_epochDirectionPB_mergeField hdv0 hlen_le hgt
          (decodeKey_err_of_hi32 hdv_k (by simpa using hhi32)) hloop_eq hb
        sym_steps to 0x6c
        sep_rw [Entails.of_eq (join_pts_8_8 (rb0.sp - 96#64) 0x8000000000000004#64 keyVal hsp16),
                Entails.of_eq (uninit_8_8_eq (rb0.sp - 96#64) 0x8000000000000004#64 keyVal)]; sym_bind_regs rb6c
        sep_rw [epochDirFlexOwn_to_own curF block msgPtr curM]
        refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
          (ed_err6c deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail hlin .lengthDelimited curM
            (leBytes64 0x8000000000000004#64 ++ leBytes64 keyVal) curPhys curSlots e rb0 rb6c hcode hven hmm hsp0 hsp_bound
            rfl rfl (hcs0.of_sym_call rb6c hcs) (nonown_init_append 0x8000000000000004#64 (leBytes64 keyVal) 4 (by rw [length_leBytes64]; decide))
            (by omega) (by omega) (by omega) (by omega)))
      · have hhi_eq : keyVal >>> 32 = 0#64 := by simpa using hhi32
        sym_steps to 0xc8; sym_branch hwt6
        · obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ := loopU_err_of_dk protoPrefixStep_epochDirectionPB_mergeField hdv0 hlen_le hgt
            (decodeKey_err_of_wt_ge6 hdv_k hhi_eq (wt_not_lt6 (by simpa using hwt6))) hloop_eq hb
          sym_steps to 0x6c
          sep_rw [Entails.of_eq (join_pts_8_8 (rb0.sp - 96#64) 0x8000000000000003#64 (keyVal &&& 7#64) hsp16),
                  Entails.of_eq (uninit_8_8_eq (rb0.sp - 96#64) 0x8000000000000003#64 (keyVal &&& 7#64))]; sym_bind_regs rb6c
          sep_rw [epochDirFlexOwn_to_own curF block msgPtr curM]
          refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
            (ed_err6c deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail hlin .lengthDelimited curM
              (leBytes64 0x8000000000000003#64 ++ leBytes64 (keyVal &&& 7#64)) curPhys curSlots e rb0 rb6c hcode hven hmm hsp0 hsp_bound
              rfl rfl (hcs0.of_sym_call rb6c hcs) (nonown_init_append 0x8000000000000003#64 (leBytes64 (keyVal &&& 7#64)) 3 (by rw [length_leBytes64]; decide))
              (by omega) (by omega) (by omega) (by omega)))
        · have hwt_lt : (keyVal &&& 7#64).toNat < 6 := wt_lt6 (by simpa using hwt6)
          sym_steps to 0xd0; sym_branch htag0
          · have ht0 : (keyVal.truncate 32) >>> 3 = 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
            obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ := loopU_err_of_dk protoPrefixStep_epochDirectionPB_mergeField hdv0 hlen_le hgt
              (decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt ht0) hloop_eq hb
            sym_steps to 0x6c; sep_rw [Entails.of_eq (uninit_8_eq (rb0.sp - 96#64) 0x8000000000000005#64)]; sym_bind_regs rb6c
            sep_rw [epochDirFlexOwn_to_own curF block msgPtr curM]
            refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
              (ed_err6c deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail hlin .lengthDelimited curM
                (leBytes64 0x8000000000000005#64) curPhys curSlots e rb0 rb6c hcode hven hmm hsp0 hsp_bound rfl rfl
                (hcs0.of_sym_call rb6c hcs) (nonown_init_8 0x8000000000000005#64 5) (by omega) (by omega) (by omega) (by omega)))
          · have htag_ne0 : (keyVal.truncate 32) >>> 3 ≠ 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
            obtain ⟨wt_f, hwt_tr8, hwt0, _hwt2, hdk⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
            sym_bind_regs rbd4
            exact Reaches.mono_pre (by sep_perm)
              (ed_dispatch deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail
                rest0 len rb0 hcode hven hsp0 hsp_bound hbs_max hdv0 hr0_le hlen_le (fuel - 1)
                (fun f' m' c' p' s' r' hf => ih_strong (fuel - 1) (by omega) f' m' c' p' s' r' hf)
                curF curM cur rest keyVal wt_f curPhys curSlots rbd4 (by omega) hcur_le hgt hlt_dv hwt_tr8 hwt0 hdk
                rfl rfl rfl rfl rfl rfl rfl (hcs0.of_sym_call rbd4 hcs) hloop_eq hb)

/-- Unified `0-sorry` `AbiCallOk` contract for `prost::encoding::message::merge<EpochDirection>`
(`depth = 98`, `maxStack = 1`) over both `.linear` (`MallocngIface`) and `.canon` (`DeserHeap0`). -/
theorem merge_epoch_direction_unified_atom_ok (wt : WireType) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hcan : mode = .canon → (mergeMsgCanon EpochDirectionPB.mergeField epochDirStepCanon wt fr0 msg bs 98).isSome = true)
    (hcode : ctx ⊢ CodeAtomLoaded mergeEpochDirectionAtom pl)
    (hven : AtomNoVeneers pl mergeEpochDirectionAtom.id epochDirectionCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergeEpochDirectionAtom.id) ctx
      (prostMessageMergeUnifiedSpec (fun b p _ m => EpochDirFlexOwn fr0 b p m) EpochDirectionPBOwn
        EpochDirectionPB.mergeField heap block wt 98 1 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
        physAvail slotsAvail
        (msgPhysNeedU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepPhys deps.errPhys 1 wt fr0 msg bs 98)
        (msgSlotsNeedU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepSlots deps.errSlots 1 wt fr0 msg bs 98)
        (deps.stackNeedU 0 5360)) := by
  have hv2c := veneerAt_of_all hven (off := 0x2c)
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [prostMessageMergeUnifiedSpec]
  sym_open_inv as ⟨hx0_wt, hx1_msg, hx2_buf, _hdepth, hbs_lt62, hphys, hslots⟩
  have hrb0 : rb0 = { rb0 with x1 := msgPtr, x2 := bufPtrPtr } := by cases rb0; subst hx1_msg hx2_buf; rfl
  have hneed96 := stackNeedU_frame_le deps 0 5360 96 (by decide) (by decide)
  conv in regsOwn _ => rw [hrb0]
  sym_stack_alloc 96; have ⟨hsp_al, hsp48, _, hsp10⟩ := spFrame_align16 96 hsp0 hsp_bound; sym_steps to 0x1c
  have h80 : rb0.sp - 96#64 + 64#64 + 16#64 = rb0.sp - 96#64 + 80#64 := by rw [BitVec.add_assoc]; rfl
  rw [h80]; sym_branch hwt_ne2
  · have hwt_ne := wt_ne2_of_branch hx0_wt hwt_ne2
    have hlin := entry_err_wt_is_linear hwt_ne hcan; subst hlin
    have hmm : mergeMessage EpochDirectionPB.mergeField wt msg bs 98 = .error (.unexpectedWireType .lengthDelimited wt) := by
      simp [mergeMessage, checkWireType, Bind.bind, Except.bind, Ne.symm hwt_ne]
    unfold msgPhysNeedU mergePhysNeed at hphys; rw [hmm] at hphys; dsimp only at hphys
    unfold msgSlotsNeedU mergeSlotsNeed mergePhysNeed at hslots; rw [hmm] at hslots; dsimp only at hslots
    sym_steps to 0x6c
    sep_rw [Entails.of_eq (join_pts_8_1_1 (rb0.sp - 96#64) 0x8000000000000006#64 (rb0.x0.truncate 8) 2#8 hsp10),
            Entails.of_eq (uninit_9_1_eq (rb0.sp - 96#64) 0x8000000000000006#64 (rb0.x0.truncate 8) 2#8)]
    sym_bind_regs rb6c
    sep_rw [epochDirFlexOwn_to_own fr0 block msgPtr msg]
    refine reaches_forget_buf_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by dsimp only [SavedFrame96]; sep_perm)
      (ed_err6c deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rfl wt msg
        (leBytes64 0x8000000000000006#64 ++ [rb0.x0.truncate 8, 2#8]) physAvail slotsAvail _ rb0 rb6c
        hcode hven hmm hsp0 hsp_bound rfl rfl ((CsAboveX22.refl rb0).of_step rb6c)
        (nonown_init_append 0x8000000000000006#64 [rb0.x0.truncate 8, 2#8] 6 (by simp)) (by omega) (by omega)
        (by unfold msgPhysNeedU mergePhysNeed; rw [hmm]; dsimp only; omega)
        (by unfold msgSlotsNeedU mergeSlotsNeed mergePhysNeed; rw [hmm]; dsimp only; omega)))
  · have hwt2 := wt_eq2_of_branch hx0_wt hwt_ne2; subst hwt2
    sep_rw [prostSubCursorOwn_init bufPtrPtr slicePtr dataPtr bs]; sym_steps to 0x2c
    have ⟨hp_dv0, hs_dv0⟩ := need_ge_varint_u deps (by decide : 1 ≤ 1) hphys hslots
    have hneed_dv0 := stackNeedU_varint_le deps 0 5360 96 (by decide) (by decide)
    sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs bs physAvail slotsAvail hbs_max
      (entry_dv_ok_or_lin hcan))
    rcases hdv0 : decodeVarint bs with edv | ⟨len, rest0⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
      have hlin := entry_err_dv_is_linear hdv0 hcan; subst hlin
      sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 1)]
      have hmm : mergeMessage EpochDirectionPB.mergeField .lengthDelimited msg bs 98 = .error edv := by
        simp [mergeMessage, checkWireType, Bind.bind, Except.bind, hdv0]
      unfold msgPhysNeedU mergePhysNeed at hphys; rw [hmm] at hphys; dsimp only at hphys
      unfold msgSlotsNeedU mergeSlotsNeed mergePhysNeed at hslots; rw [hmm] at hslots; dsimp only at hslots
      conv in regsOwn _ => rw [regs_with_x0 hx0_ret]
      sym_steps to 0x74; sym_bind_regs rb74
      sep_rw [epochDirFlexOwn_to_own fr0 block msgPtr msg]
      exact Reaches.mono_pre (by dsimp only [SavedFrame96, rb74]; sep_perm)
        (ed_err74 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rfl .lengthDelimited msg pa' sa' edv
          rb0 rb74 hcode hmm hsp0 hsp_bound rfl ((CsAboveX22.refl rb0).of_sym_call rb74 hcs)
          (by unfold msgPhysNeedU mergePhysNeed; rw [hmm]; dsimp only; omega)
          (by unfold msgSlotsNeedU mergeSlotsNeed mergePhysNeed; rw [hmm]; dsimp only; omega))
    · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩; have ⟨hlt0, hr0_sub⟩ := decodeVarint_suffix hdv0
      have hr0_lt64 : rest0.length < 2 ^ 64 := by omega
      sym_open_inv [ProstSubCursorOwn, ProstBufCursorOwn]
      conv in regsOwn _ => rw [regs_with_x0_x1 hx0_ret hx1_ret]
      sym_steps to 0x40; sep_rw [refold_sub_cursor bufPtrPtr slicePtr dataPtr bs rest0 ⟨‹_›, ‹_›, ‹_›⟩ ⟨‹_›, ‹_›, ‹_›⟩]
      sym_branch hhs
      · have hlen_le : len.toNat ≤ rest0.length := (subs_hs_iff_le hr0_lt64).mp (by simpa using hhs)
        have hb0 := loopBudgetU_init protoPrefixStep_epochDirectionPB_mergeField hdv0 hlen_le hcan hphys hslots
        sym_bind_regs rba0
        exact Reaches.mono_pre (by dsimp only [SavedFrame96]; sep_perm)
          (ed_loop deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rest0 len
            rb0 hcode hven hsp0 hsp_bound hbs_max hdv0 hr0_sub (Nat.le_of_lt hlt0) hlen_le
            (rest0.length - (rest0.length - len.toNat)) fr0 msg rest0 physAvail slotsAvail rba0
            (Nat.le_refl _) (Nat.le_refl _) rfl rfl rfl rfl (sub_len_bv_u hr0_lt64 hlen_le)
            ((CsAboveX22.refl rb0).of_sym_call rba0 hcs) rfl hb0)
      · have hlt_len : rest0.length < len.toNat := by
          have : ¬ (len.toNat ≤ rest0.length) := fun hle => by have := (subs_hs_iff_le hr0_lt64).mpr hle; simp [this] at hhs
          omega
        have hlin := entry_err_len_is_linear hdv0 hlt_len hcan; subst hlin
        obtain ⟨e, hmm⟩ := mergeMessage_of_bin_none protoPrefixStep_epochDirectionPB_mergeField
          (show mergeMessageBin EpochDirectionPB.mergeField .lengthDelimited msg bs 97 = none by
            unfold mergeMessageBin; simp [hdv0, Except.toOption, hlt_len])
        unfold msgPhysNeedU mergePhysNeed at hphys; rw [hmm] at hphys; dsimp only at hphys
        unfold msgSlotsNeedU mergeSlotsNeed mergePhysNeed at hslots; rw [hmm] at hslots; dsimp only at hslots
        sym_steps to 0x6c; sep_rw [Entails.of_eq (uninit_8_eq (rb0.sp - 96#64) 0x8000000000000007#64)]; sym_bind_regs rb6c
        sep_rw [epochDirFlexOwn_to_own fr0 block msgPtr msg]
        refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by dsimp only [SavedFrame96]; sep_perm)
          (ed_err6c deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rfl .lengthDelimited msg
            (leBytes64 0x8000000000000007#64) physAvail slotsAvail e rb0 rb6c hcode hven hmm hsp0 hsp_bound rfl rfl
            ((CsAboveX22.refl rb0).of_sym_call rb6c hcs) (nonown_init_8 0x8000000000000007#64 7) (by omega) (by omega)
            (by unfold msgPhysNeedU mergePhysNeed; rw [hmm]; dsimp only; omega)
            (by unfold msgSlotsNeedU mergeSlotsNeed mergePhysNeed; rw [hmm]; dsimp only; omega)))

end EpochDirection

/-- Verified `0-sorry` `AbiCallOk` contract for `prost::encoding::message::merge<EpochDirection>`
(`depth = 98`, `maxStack = 1`). -/
theorem merge_epoch_direction_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrProtoCodecDeps onExit pl ctx m) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (msg : EpochDirectionPB) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (wt : WireType) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hcode : ctx ⊢ CodeAtomLoaded mergeEpochDirectionAtom pl)
    (hven : AtomNoVeneers pl mergeEpochDirectionAtom.id epochDirectionCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergeEpochDirectionAtom.id) ctx
      (prostMessageMergeSpec EpochDirectionPBOwn EpochDirectionPB.mergeField
        m.Heap m.Block wt 98 1 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (mergePhysNeed EpochDirectionPB.mergeField deps.stepPhys deps.errPhys 1 wt msg bs 98)
        (mergeSlotsNeed EpochDirectionPB.mergeField deps.stepSlots deps.errSlots 1 wt msg bs 98)
        (deps.levelStackNeed 0)) :=
  merge_epoch_direction_unified_atom_ok (spqrProtoCodecDepsToU deps) msgPtr bufPtrPtr slicePtr
    dataPtr dq (false, false) msg bs physAvail slotsAvail wt hbs_max (fun h => nomatch h) hcode hven

end LibsignalBinary.Proofs.Spqr.ProtoMergeEpoch
