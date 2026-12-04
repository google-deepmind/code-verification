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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `V1State::merge` Prologue, Loop Header, `skip_field`, & Jump-Table Dispatch (`ProtoMergeV1Loop`)

Proves `merge_v1_state_deps_ok` (`0-sorry` `AbiCallOk` for `mergeV1StateAtom` at `depth = 100`,
`maxStack = 4`) given `V1MergeDeps` and the 11 tag-arm proofs `V1Branches` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeV1Loop

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs emp
  StackBelow Reaches ptsTo ptsToU64 ptsToUninit regsOwn
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepExists_sepConj_left pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_nil ptsTo_append ptsToUninit_merge_step length_leBytes64 pers_dup)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded ObjDataAtom
  roDataAtomLoaded_bounds roDataAtomLoaded_extract_slice)
open CryptoVerification.LibsignalSpqrV1 (V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr
  decodeVarint decodeKey checkWireType skipField mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (decodeVarint_length_lt
  mergeMessageBin mergeLoopBin protoPrefixStep_v1State_mergeField)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeV1StateAtom mergeV1StateJtAtom
  prostErrStepPhys prostErrStepSlots ProstSubCursorOwn prostSubCursorOwn_init
  prostDecodeErrOwn_mono decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6
  decodeKey_err_of_zero_tag decodeKey_ok_of_checks skipField_suffix
  mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (veneerAt_of_all
  prostSubCursorOwn_finish_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (regs_with_x0 regs_with_x0_x1
  wt_ne2_of_branch wt_eq2_of_branch subs_hs_iff_le ofNat_le_iff ofNat_lt_iff ofNat_eq_iff
  wt_not_lt6 wt_lt6 w_lsr3_eq w_lsr3_trunc_eq err_ptr_ne_zero
  reaches_forget_sub_cursor reaches_forget_buf_cursor refold_sub_cursor
  loopBudget_has_step mergeMessageBin_of_loop
  loop_err_of_field loop_ok_of_field)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (sub_len_bv)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (v1MaxVecLen)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec (V1Word0Spec v1StatePBOwn_peek_word0_spec)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon LoopBudgetU
  msgPhysNeedU msgSlotsNeedU prostMessageMergeUnifiedSpec
  loopBudgetU_init loopBudgetU_decode_varint_ok_or_lin loopU_exit_ok loopU_err_of_eof
  loopU_err_of_dk loopU_step_not_canon sub_decode_varint_u_ok sub_skip_field_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (v1StateStepCanon
  need_ge_varint_u loopBudgetU_varint_le entry_err_wt_is_linear entry_dv_ok_or_lin
  entry_err_dv_is_linear entry_err_len_is_linear)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base (V1MergeDepsU SimdPreserved SavedFrameV1
  V1LoopRegs v1Regs_norm v1_sp_bounds split_f0_err48
  v1Post V1IH v1_ret80_ok v1_ret80_err v1_err70)

/-! ## 1. 11-Tag Branch Contract Bundle (`V1BranchArm`, `V1Branches`) -/

@[expose] def V1BranchArm {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : V1MergeDepsU onExit pl ctx mode heap block)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : V1State) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (tag : BitVec 32) (armOff : BitVec 64) : Prop :=
  ∀ {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} {fuel : Nat},
    V1IH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel →
    ∀ (curM : V1State) (cur rest : List (BitVec 8)) (wt_f : WireType)
      (curPhys curSlots : Nat) (rb : MachineRegs),
      decodeVarint bs = .ok (len, rest0) → len.toNat ≤ rest0.length → rb0.sp.toNat % 16 = 0 →
      0x330 ≤ rb0.sp.toNat → bs.length ≤ deps.codec.maxWireLen →
      cur.length - (rest0.length - len.toNat) ≤ fuel + 1 → cur.length ≤ rest0.length →
      v1MaxVecLen curM + cur.length ≤ deps.codec.maxVecCap → rest0.length - len.toNat < cur.length →
      decodeKey cur = .ok ((tag, wt_f), rest) →
      V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat) →
      rb.x0 = wt_f.toU32.setWidth 64 →
      V1Word0Spec curM.innerState rb.x9 →
      mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0
          (rest0.length - len.toNat) 99 =
        mergeLoopBin V1State.mergeField (cur.length - (rest0.length - len.toNat)) curM cur
          (rest0.length - len.toNat) 99 →
      LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
        deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 ()
        curM cur (rest0.length - len.toNat) 99 curPhys curSlots →
      Reaches onExit (pl.atomAddr mergeV1StateAtom.id + armOff)
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
          ptsToUninit (rb0.sp - 0x330#64) 0x2d0 ∗ SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗
          V1StatePBOwn block msgPtr .full curM ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗
          heap curPhys curSlots)
        (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
          .lengthDelimited rb0)

structure V1Branches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : V1MergeDepsU onExit pl ctx mode heap block)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : V1State) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : Prop where
  tag1  : V1BranchArm deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail 1#32  0x12c#64
  tag2  : V1BranchArm deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail 2#32  0x234#64
  tag3  : V1BranchArm deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail 3#32  0x1ac#64
  tag4  : V1BranchArm deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail 4#32  0x1dc#64
  tag5  : V1BranchArm deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail 5#32  0x150#64
  tag6  : V1BranchArm deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail 6#32  0x25c#64
  tag7  : V1BranchArm deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail 7#32  0x28c#64
  tag8  : V1BranchArm deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail 8#32  0x204#64
  tag9  : V1BranchArm deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail 9#32  0x2ec#64
  tag10 : V1BranchArm deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail 10#32 0x17c#64
  tag11 : V1BranchArm deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail 11#32 0x2bc#64

/-! ## 2. Pure BitVec, Scratch-Error Framing, & `.rodata` Jump-Table Helpers -/

private theorem and7_eq_wt_u64 {keyVal : BitVec 64} {wt : WireType}
    (hlt6 : (keyVal &&& 7#64).toNat < 6) (htr8 : wt.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8) :
    keyVal &&& 7#64 = wt.toU32.setWidth 64 := by
  cases wt <;> (dsimp only [WireType.toU32, BitVec.truncate] at htr8 ⊢; bv_omega)

private theorem wt_setWidth_tr8 (wt : WireType) :
    (wt.toU32.setWidth 64).truncate 8 = wt.toU32.truncate 8 := by cases wt <;> rfl

private theorem lsr3_x8_eq (keyVal : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal.truncate 32) >>> 3)) =
      BitVec.zeroExtend 64 ((keyVal.truncate 32) >>> 3) := by bv_omega

private theorem tag_out_of_range_of_ge60 {keyVal : BitVec 64}
    (hhi : keyVal >>> 32 = 0#64) (hge : decide (96#64 ≤ keyVal) = true) :
    (((keyVal.truncate 32) >>> 3 ≥ 1#32) && ((keyVal.truncate 32) >>> 3 ≤ 11#32)) = false := by
  have h12 : ¬ ((keyVal.truncate 32) >>> 3 ≤ 11#32) := by simp only [decide_eq_true_eq] at hge; bv_omega
  simp [h12]

private theorem tag_cases_of_lt60 {keyVal : BitVec 64}
    (hhi : keyVal >>> 32 = 0#64) (hne0 : (keyVal.truncate 32) >>> 3 ≠ 0#32)
    (hlt : decide (96#64 ≤ keyVal) = false) :
    let t := (keyVal.truncate 32) >>> 3
    t = 1#32 ∨ t = 2#32 ∨ t = 3#32 ∨ t = 4#32 ∨ t = 5#32 ∨ t = 6#32 ∨
      t = 7#32 ∨ t = 8#32 ∨ t = 9#32 ∨ t = 10#32 ∨ t = 11#32 := by
  dsimp only
  have hbounds : 1 ≤ ((keyVal.truncate 32) >>> 3).toNat ∧ ((keyVal.truncate 32) >>> 3).toNat ≤ 11 := by
    simp only [decide_eq_false_iff_not] at hlt; bv_omega
  rcases (show ((keyVal.truncate 32) >>> 3).toNat = 1 ∨
      ((keyVal.truncate 32) >>> 3).toNat = 2 ∨ ((keyVal.truncate 32) >>> 3).toNat = 3 ∨
      ((keyVal.truncate 32) >>> 3).toNat = 4 ∨ ((keyVal.truncate 32) >>> 3).toNat = 5 ∨
      ((keyVal.truncate 32) >>> 3).toNat = 6 ∨ ((keyVal.truncate 32) >>> 3).toNat = 7 ∨
      ((keyVal.truncate 32) >>> 3).toNat = 8 ∨ ((keyVal.truncate 32) >>> 3).toNat = 9 ∨
      ((keyVal.truncate 32) >>> 3).toNat = 10 ∨ ((keyVal.truncate 32) >>> 3).toNat = 11 by omega) with
    h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
  · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h))))))))))

private theorem split_2d0_err0 (sp : BitVec 64) :
    ptsToUninit sp 0x2d0 =
      (ptsToUninit sp 0xf0 ∗ ptsToUninit (sp + 0xf0#64) 8 ∗
       ptsTo (sp + 0xf8#64) .full ([] : List (BitVec 8)) ∗
       ptsToUninit ((sp + 0xf8#64) + BitVec.ofNat 64 ([] : List (BitVec 8)).length)
         (40 - ([] : List (BitVec 8)).length) ∗
       ptsToUninit (sp + 0x120#64) 0x1b0) := by
  have h0 := split_f0_err48 sp
  have m1 := (ptsToUninit_merge_step (base := sp + 0xf0#64) (m := 8) (n := 40) (by decide)).symm
  rw [BitVec.add_assoc, show (0xf0#64 + BitVec.ofNat 64 8) = 0xf8#64 from rfl] at m1
  simp only [List.length_nil, BitVec.add_zero, Nat.sub_zero, ptsTo_nil, emp_sepConj]
  rw [h0, m1]; simp only [← sepConj_assoc]

private theorem split_2d0_err8 (sp : BitVec 64) :
    ptsToUninit sp 0x2d0 =
      (ptsToUninit sp 0xf0 ∗ ptsToUninit (sp + 0xf0#64) 8 ∗
       ptsToUninit (sp + 0xf8#64) 8 ∗ ptsToUninit (sp + 0x100#64) 32 ∗
       ptsToUninit (sp + 0x120#64) 0x1b0) := by
  have h0 := split_f0_err48 sp
  have m1 := (ptsToUninit_merge_step (base := sp + 0xf0#64) (m := 8) (n := 40) (by decide)).symm
  have m2 := (ptsToUninit_merge_step (base := sp + 0xf8#64) (m := 8) (n := 32) (by decide)).symm
  rw [BitVec.add_assoc, show (0xf0#64 + BitVec.ofNat 64 8) = 0xf8#64 from rfl] at m1
  rw [BitVec.add_assoc, show (0xf8#64 + BitVec.ofNat 64 8) = 0x100#64 from rfl] at m2
  rw [h0, m1, m2]; simp only [← sepConj_assoc]

private theorem split_2d0_err2 (sp : BitVec 64) :
    ptsToUninit sp 0x2d0 =
      (ptsToUninit sp 0xf0 ∗ ptsToUninit (sp + 0xf0#64) 8 ∗
       ptsToUninit (sp + 0xf8#64) 1 ∗ ptsToUninit (sp + 0xf9#64) 1 ∗
       ptsToUninit (sp + 0xfa#64) 38 ∗ ptsToUninit (sp + 0x120#64) 0x1b0) := by
  have h0 := split_f0_err48 sp
  have m1 := (ptsToUninit_merge_step (base := sp + 0xf0#64) (m := 8) (n := 40) (by decide)).symm
  have m2 := (ptsToUninit_merge_step (base := sp + 0xf8#64) (m := 1) (n := 39) (by decide)).symm
  have m3 := (ptsToUninit_merge_step (base := sp + 0xf9#64) (m := 1) (n := 38) (by decide)).symm
  rw [BitVec.add_assoc, show (0xf0#64 + BitVec.ofNat 64 8) = 0xf8#64 from rfl] at m1
  rw [BitVec.add_assoc, show (0xf8#64 + BitVec.ofNat 64 1) = 0xf9#64 from rfl] at m2
  rw [BitVec.add_assoc, show (0xf9#64 + BitVec.ofNat 64 1) = 0xfa#64 from rfl] at m3
  rw [h0, m1, m2, m3]; simp only [← sepConj_assoc]

private theorem roData_ptsTo_full {atom : ObjDataAtom} {pl : LinkPlacement}
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by rfl) :
    RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  simpa [List.take_of_length_le (Nat.le_of_eq hlen)] using
    roDataAtomLoaded_extract_slice (atom := atom) (pl := pl) (off := 0) (len := atom.size) (by omega) hrel hlen

private theorem reaches_with_roData {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {atom : ObjDataAtom} {pl : LinkPlacement}
    {ctx rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hk : (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64 →
      Reaches onExit pc ((ctx ∗ rest) ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) post)
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by rfl) :
    Reaches onExit pc (ctx ∗ rest) post := by
  have hsplit : (ctx ∗ rest) ⊢ (ctx ∗ rest) ∗ ctx := by
    conv_lhs => rw [pers_dup ctx]
    sep_perm
  have hout : ctx ⊢ (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono (Entails.trans hro (roDataAtomLoaded_bounds atom pl))
        (Entails.trans hro (roData_ptsTo_full hrel hlen)))
  have hpre : (ctx ∗ rest) ⊢ (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      ((ctx ∗ rest) ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes)) :=
    Entails.trans hsplit (Entails.trans (sepConj_mono_right (ctx ∗ rest) hout) (by sep_perm))
  exact Reaches.mono_pre hpre (Reaches.pure_left fun ⟨_, h48⟩ => hk (by omega))

private theorem discard_ptsTo (addr : BitVec 64) (roBytes : List (BitVec 8)) :
    ptsTo addr .discarded roBytes ⊢ emp :=
  Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_elim_left emp _)

private abbrev trunc64 := @BitVec.truncate 128 64

private theorem v1Regs_step {rb0 rb : MachineRegs} {pl : LinkPlacement}
    {msgPtr bufPtrPtr slicePtr : BitVec 64} {endLen : Nat}
    (h : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr endLen) (rb' : MachineRegs)
    (hsp : rb'.sp = rb0.sp - 0x330#64 := by rfl)
    (hx29 : rb'.x29 = (rb0.sp - 0x330#64) + 0x2d0#64 := by rfl)
    (hx19 : rb'.x19 = bufPtrPtr := by rfl) (hx20 : rb'.x20 = msgPtr := by rfl)
    (hx22 : rb'.x22 = 0x8000000000000000#64 := by rfl)
    (hx23 : rb'.x23 = vecNoneNicheWord := by rfl)
    (hx24 : rb'.x24 = pl.atomAddr mergeV1StateJtAtom.id := by rfl)
    (hx25 : rb'.x25 = (rb0.sp - 0x330#64) + 0xf0#64 := by rfl)
    (hx26 : rb'.x26 = slicePtr := by rfl) (hx27 : rb'.x27 = nicheMinus2Word := by rfl)
    (hx28 : rb'.x28 = BitVec.ofNat 64 endLen := by rfl)
    (hv8 : trunc64 rb'.simd.v8 = trunc64 rb.simd.v8 := by rfl)
    (hv9 : trunc64 rb'.simd.v9 = trunc64 rb.simd.v9 := by rfl)
    (hv10 : trunc64 rb'.simd.v10 = trunc64 rb.simd.v10 := by rfl)
    (hv11 : trunc64 rb'.simd.v11 = trunc64 rb.simd.v11 := by rfl)
    (hv12 : trunc64 rb'.simd.v12 = trunc64 rb.simd.v12 := by rfl)
    (hv13 : trunc64 rb'.simd.v13 = trunc64 rb.simd.v13 := by rfl)
    (hv14 : trunc64 rb'.simd.v14 = trunc64 rb.simd.v14 := by rfl)
    (hv15 : trunc64 rb'.simd.v15 = trunc64 rb.simd.v15 := by rfl) :
    V1LoopRegs rb0 rb' pl msgPtr bufPtrPtr slicePtr endLen :=
  ⟨hsp, hx29, hx19, hx20, hx22, hx23, hx24, hx25, hx26, hx27, hx28,
   h.2.2.2.2.2.2.2.2.2.2.2.of_step rb' hv8 hv9 hv10 hv11 hv12 hv13 hv14 hv15⟩

private theorem v1Regs_call {rb0 rb rb_call rb_ret : MachineRegs} {pl : LinkPlacement}
    {msgPtr bufPtrPtr slicePtr : BitVec 64} {endLen : Nat}
    (h : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr endLen)
    (hcs : Carbon.CalleeSavedPreserved rb_call rb_ret) (rb' : MachineRegs)
    (hr_sp : rb'.sp = rb0.sp - 0x330#64 := by rfl)
    (hr29 : rb'.x29 = (rb0.sp - 0x330#64) + 0x2d0#64 := by rfl)
    (hr19 : rb'.x19 = bufPtrPtr := by rfl) (hr20 : rb'.x20 = msgPtr := by rfl)
    (hr22 : rb'.x22 = 0x8000000000000000#64 := by rfl)
    (hr23 : rb'.x23 = vecNoneNicheWord := by rfl)
    (hr24 : rb'.x24 = pl.atomAddr mergeV1StateJtAtom.id := by rfl)
    (hr25 : rb'.x25 = (rb0.sp - 0x330#64) + 0xf0#64 := by rfl)
    (hr26 : rb'.x26 = slicePtr := by rfl) (hr27 : rb'.x27 = nicheMinus2Word := by rfl)
    (hr28 : rb'.x28 = BitVec.ofNat 64 endLen := by rfl)
    (hc8 : trunc64 rb_call.simd.v8 = trunc64 rb.simd.v8 := by rfl)
    (hc9 : trunc64 rb_call.simd.v9 = trunc64 rb.simd.v9 := by rfl)
    (hc10 : trunc64 rb_call.simd.v10 = trunc64 rb.simd.v10 := by rfl)
    (hc11 : trunc64 rb_call.simd.v11 = trunc64 rb.simd.v11 := by rfl)
    (hc12 : trunc64 rb_call.simd.v12 = trunc64 rb.simd.v12 := by rfl)
    (hc13 : trunc64 rb_call.simd.v13 = trunc64 rb.simd.v13 := by rfl)
    (hc14 : trunc64 rb_call.simd.v14 = trunc64 rb.simd.v14 := by rfl)
    (hc15 : trunc64 rb_call.simd.v15 = trunc64 rb.simd.v15 := by rfl)
    (hr8 : rb'.simd.v8 = rb_ret.simd.v8 := by rfl) (hr9 : rb'.simd.v9 = rb_ret.simd.v9 := by rfl)
    (hr10 : rb'.simd.v10 = rb_ret.simd.v10 := by rfl) (hr11 : rb'.simd.v11 = rb_ret.simd.v11 := by rfl)
    (hr12 : rb'.simd.v12 = rb_ret.simd.v12 := by rfl) (hr13 : rb'.simd.v13 = rb_ret.simd.v13 := by rfl)
    (hr14 : rb'.simd.v14 = rb_ret.simd.v14 := by rfl) (hr15 : rb'.simd.v15 = rb_ret.simd.v15 := by rfl) :
    V1LoopRegs rb0 rb' pl msgPtr bufPtrPtr slicePtr endLen :=
  ⟨hr_sp, hr29, hr19, hr20, hr22, hr23, hr24, hr25, hr26, hr27, hr28,
   h.2.2.2.2.2.2.2.2.2.2.2.of_sym_call rb' hcs hc8 hc9 hc10 hc11 hc12 hc13 hc14 hc15
     hr8 hr9 hr10 hr11 hr12 hr13 hr14 hr15⟩

/-! ## 3. `skip_field` (`0xc0`), Jump-Table Dispatch (`0x114`), & Loop Body (`0xd8`) -/

section V1Loop

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : V1MergeDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : V1State) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
  (brs : V1Branches deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail)
include brs

omit brs in
private theorem v1_skip_c0 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} {fuel : Nat}
    (ih : V1IH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : V1State) (cur rest : List (BitVec 8)) (tag : BitVec 32) (wt_f : WireType)
    (curPhys curSlots : Nat) (rb : MachineRegs)
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1)
    (hcur_le : cur.length ≤ rest0.length)
    (hvec_cur : v1MaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
    (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (hout : ((tag ≥ 1#32) && (tag ≤ 11#32)) = false)
    (hregs : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat))
    (hx0 : rb.x0 = wt_f.toU32.setWidth 64) (hx8 : rb.x8 = BitVec.zeroExtend 64 tag)
    (hloop : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 99)
    (hb : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 ()
      curM cur (rest0.length - len.toNat) 99 curPhys curSlots) :
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0xc0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
        ptsToUninit (rb0.sp - 0x330#64) 0x2d0 ∗ SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗
        V1StatePBOwn block msgPtr .full curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have hlin : mode = .linear := loopU_step_not_canon hgt hdk
    (by
      have hne : ∀ t : BitVec 32, 1 ≤ t.toNat → t.toNat ≤ 11 → (tag == t) = false := by
        intro t ht1 ht11
        simp only [beq_eq_false_iff_ne]
        intro heq; subst heq
        have : ((tag ≥ 1#32) && (tag ≤ 11#32)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor <;> bv_omega
        rw [this] at hout; cases hout
      unfold v1StateStepCanon
      cases curM.innerState.isNone
      · rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hne 1#32 (by decide) (by decide), hne 2#32 (by decide) (by decide),
          hne 3#32 (by decide) (by decide), hne 4#32 (by decide) (by decide),
          hne 5#32 (by decide) (by decide), hne 6#32 (by decide) (by decide),
          hne 7#32 (by decide) (by decide), hne 8#32 (by decide) (by decide),
          hne 9#32 (by decide) (by decide), hne 10#32 (by decide) (by decide),
          hne 11#32 (by decide) (by decide)])
    hb
  subst hlin
  have ⟨hbp, hbs⟩ := hb
  have _hcode := deps.h_code_v1; have hvcc := veneerAt_of_all deps.h_ven_v1 (off := 0xcc)
  have ⟨hsp_al, _, _, _, _, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  have hstk := deps.calleeStackU_bounds; have hbstk := deps.codec.baseCalleeStack_bounds
  have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
  have hsp_c := deps.codec.stepPhys_bounds; have hss_c := deps.codec.stepSlots_bounds
  have hlt_dv0 := decodeVarint_length_lt hdv0
  have hc_p := loopBudget_has_step hgt hbp; have hc_s := loopBudget_has_step hgt hbs
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 0x330#64, x0 := wt_f.toU32.setWidth 64, x8 := BitVec.zeroExtend 64 tag,
        x29 := (rb0.sp - 0x330#64) + 0x2d0#64,
        x19 := bufPtrPtr, x20 := msgPtr, x22 := 0x8000000000000000#64,
        x23 := vecNoneNicheWord, x24 := pl.atomAddr mergeV1StateJtAtom.id,
        x25 := (rb0.sp - 0x330#64) + 0xf0#64, x26 := slicePtr,
        x27 := nicheMinus2Word, x28 := BitVec.ofNat 64 (rest0.length - len.toNat) } := by
    have hn := v1Regs_norm hregs; (conv_lhs => rw [hn]); cases rb; subst hx0 hx8; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0xcc
  have hx1_cc : BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 tag)) =
      BitVec.zeroExtend 64 tag := by simp [BitVec.zero_or]
  conv in regsOwn _ => rw [hx1_cc]
  have hneed_sk : deps.codec.skipStack ≤ deps.calleeStackU := Nat.le_trans hbstk.2.1 (hstk.2.2.2.1 rfl)
  have htr_wt := wt_setWidth_tr8 wt_f; have htr_tag : (BitVec.zeroExtend 64 tag).truncate 32 = tag := by simp
  have hsk_p : deps.codec.skipPhys ≤ curPhys := by omega
  have hsk_s : deps.codec.skipSlots ≤ curSlots := by omega
  sym_call (sub_skip_field_u_ok deps.codec rfl wt_f tag 99 bufPtrPtr slicePtr dataPtr dq bs rest
    curPhys curSlots (by omega))
  rcases hsk : skipField wt_f tag rest 99 with esk | rest'
  · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 0)]
    sym_open_inv as ⟨hbox_ne⟩
    sep_rw [prostDecodeErrOwn_mono block rb_ret.x0 (by decide : 0 ≤ 4)]
    have hmf : V1State.mergeField curM tag wt_f rest 99 = .error esk := by
      simp only [V1State.mergeField, hout, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, hsk]
    obtain ⟨e, hmm, hpa_rem, hsa_rem⟩ := loop_err_of_field
      protoPrefixStep_v1State_mergeField hdv0 hlen_le hgt hdk hmf hloop hbp hbs
    sym_steps to 0xd4; sym_branch hcbnz
    · sym_bind_regs rb80
      exact Reaches.mono_pre (by sep_perm)
        (v1_ret80_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
          .lengthDelimited curM pa' sa' e rb0 rb80 hmm hsp0 hsp_b rfl
          (hregs.2.2.2.2.2.2.2.2.2.2.2.of_sym_call rb80 hcs) (by omega) (by omega))
    · exfalso; exact hbox_ne (by simpa using hcbnz)
  · dsimp only; sym_open_inv as ⟨hx0_sk⟩
    have ⟨hle_sk, _⟩ := skipField_suffix hsk
    have hmf : V1State.mergeField curM tag wt_f rest 99 = .ok (curM, rest') := by
      simp only [V1State.mergeField, hout, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, hsk]
    have ⟨hloop', hbp', hbs'⟩ := loop_ok_of_field protoPrefixStep_v1State_mergeField hgt hdk hmf
      (costP := 0) (Nat.zero_le _) (Nat.sub_le _ _) (costS := 0) (Nat.zero_le _) (Nat.sub_le _ _)
      hloop hbp hbs
    conv in regsOwn _ => rw [regs_with_x0 hx0_sk]
    sym_steps to 0xd8; sym_bind_regs rbNext
    exact Reaches.mono_pre (by sep_perm)
      (ih curM rest' curPhys curSlots rbNext (by omega) (by omega) (by omega)
        (v1Regs_call hregs hcs rbNext) hloop' ⟨hbp', hbs'⟩)

private theorem v1_jt_114 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} {fuel : Nat}
    (ih : V1IH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : V1State) (cur rest : List (BitVec 8)) (tag : BitVec 32) (wt_f : WireType)
    (curPhys curSlots : Nat) (rb : MachineRegs)
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1)
    (hcur_le : cur.length ≤ rest0.length)
    (hvec_cur : v1MaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hgt : rest0.length - len.toNat < cur.length)
    (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (htag_in : tag = 1#32 ∨ tag = 2#32 ∨ tag = 3#32 ∨ tag = 4#32 ∨ tag = 5#32 ∨ tag = 6#32 ∨
      tag = 7#32 ∨ tag = 8#32 ∨ tag = 9#32 ∨ tag = 10#32 ∨ tag = 11#32)
    (hregs : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat))
    (hx0 : rb.x0 = wt_f.toU32.setWidth 64) (hx8 : rb.x8 = BitVec.zeroExtend 64 tag)
    (hloop : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 99)
    (hb : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 ()
      curM cur (rest0.length - len.toNat) 99 curPhys curSlots) :
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x114#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
        ptsToUninit (rb0.sp - 0x330#64) 0x2d0 ∗ SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗
        V1StatePBOwn block msgPtr .full curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have _hcode := deps.h_code_v1; have ⟨hsp_al, _, _, _, _, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  sep_rw [v1StatePBOwn_peek_word0_spec block msgPtr curM]
  sym_open_inv as ⟨w0, MsgRest, hb_msg, hw0, hreclose⟩
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 0x330#64, x0 := wt_f.toU32.setWidth 64, x8 := BitVec.zeroExtend 64 tag,
        x29 := (rb0.sp - 0x330#64) + 0x2d0#64,
        x19 := bufPtrPtr, x20 := msgPtr, x22 := 0x8000000000000000#64,
        x23 := vecNoneNicheWord, x24 := pl.atomAddr mergeV1StateJtAtom.id,
        x25 := (rb0.sp - 0x330#64) + 0xf0#64, x26 := slicePtr,
        x27 := nicheMinus2Word, x28 := BitVec.ofNat 64 (rest0.length - len.toNat) } := by
    have hn := v1Regs_norm hregs; (conv_lhs => rw [hn]); cases rb; subst hx0 hx8; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x11c; sym_bind_regs rb11c
  sep_rw [hreclose]
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ctx ∗ (regsOwn rb11c ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
    ptsToUninit (rb0.sp - 0x330#64) 0x2d0 ∗ SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗
    V1StatePBOwn block msgPtr .full curM ∗ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗
    ptsTo dataPtr dq bs ∗ heap curPhys curSlots)) ?_
  refine reaches_with_roData deps.h_ro_jt fun _hro_b => ?_
  have hd_ro := discard_ptsTo (pl.atomAddr mergeV1StateJtAtom.id) mergeV1StateJtAtom.bytes
  rcases htag_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · sym_steps 4; sym_bind_regs rbArm; simp only [BitVec.add_assoc]; sep_rw [hd_ro]
    exact Reaches.mono_pre (by sep_perm)
      (V1Branches.tag1 brs ih curM cur rest wt_f curPhys curSlots rbArm hdv0 hlen_le hsp0 hsp_b hbs_max hfuel hcur_le hvec_cur hgt hdk (v1Regs_step hregs rbArm) rfl hw0 hloop hb)
  · sym_steps 4; sym_bind_regs rbArm; simp only [BitVec.add_assoc]; sep_rw [hd_ro]
    exact Reaches.mono_pre (by sep_perm)
      (V1Branches.tag2 brs ih curM cur rest wt_f curPhys curSlots rbArm hdv0 hlen_le hsp0 hsp_b hbs_max hfuel hcur_le hvec_cur hgt hdk (v1Regs_step hregs rbArm) rfl hw0 hloop hb)
  · sym_steps 4; sym_bind_regs rbArm; simp only [BitVec.add_assoc]; sep_rw [hd_ro]
    exact Reaches.mono_pre (by sep_perm)
      (V1Branches.tag3 brs ih curM cur rest wt_f curPhys curSlots rbArm hdv0 hlen_le hsp0 hsp_b hbs_max hfuel hcur_le hvec_cur hgt hdk (v1Regs_step hregs rbArm) rfl hw0 hloop hb)
  · sym_steps 4; sym_bind_regs rbArm; simp only [BitVec.add_assoc]; sep_rw [hd_ro]
    exact Reaches.mono_pre (by sep_perm)
      (V1Branches.tag4 brs ih curM cur rest wt_f curPhys curSlots rbArm hdv0 hlen_le hsp0 hsp_b hbs_max hfuel hcur_le hvec_cur hgt hdk (v1Regs_step hregs rbArm) rfl hw0 hloop hb)
  · sym_steps 4; sym_bind_regs rbArm; simp only [BitVec.add_assoc]; sep_rw [hd_ro]
    exact Reaches.mono_pre (by sep_perm)
      (V1Branches.tag5 brs ih curM cur rest wt_f curPhys curSlots rbArm hdv0 hlen_le hsp0 hsp_b hbs_max hfuel hcur_le hvec_cur hgt hdk (v1Regs_step hregs rbArm) rfl hw0 hloop hb)
  · sym_steps 4; sym_bind_regs rbArm; simp only [BitVec.add_assoc]; sep_rw [hd_ro]
    exact Reaches.mono_pre (by sep_perm)
      (V1Branches.tag6 brs ih curM cur rest wt_f curPhys curSlots rbArm hdv0 hlen_le hsp0 hsp_b hbs_max hfuel hcur_le hvec_cur hgt hdk (v1Regs_step hregs rbArm) rfl hw0 hloop hb)
  · sym_steps 4; sym_bind_regs rbArm; simp only [BitVec.add_assoc]; sep_rw [hd_ro]
    exact Reaches.mono_pre (by sep_perm)
      (V1Branches.tag7 brs ih curM cur rest wt_f curPhys curSlots rbArm hdv0 hlen_le hsp0 hsp_b hbs_max hfuel hcur_le hvec_cur hgt hdk (v1Regs_step hregs rbArm) rfl hw0 hloop hb)
  · sym_steps 4; sym_bind_regs rbArm; simp only [BitVec.add_assoc]; sep_rw [hd_ro]
    exact Reaches.mono_pre (by sep_perm)
      (V1Branches.tag8 brs ih curM cur rest wt_f curPhys curSlots rbArm hdv0 hlen_le hsp0 hsp_b hbs_max hfuel hcur_le hvec_cur hgt hdk (v1Regs_step hregs rbArm) rfl hw0 hloop hb)
  · sym_steps 4; sym_bind_regs rbArm; simp only [BitVec.add_assoc]; sep_rw [hd_ro]
    exact Reaches.mono_pre (by sep_perm)
      (V1Branches.tag9 brs ih curM cur rest wt_f curPhys curSlots rbArm hdv0 hlen_le hsp0 hsp_b hbs_max hfuel hcur_le hvec_cur hgt hdk (v1Regs_step hregs rbArm) rfl hw0 hloop hb)
  · sym_steps 4; sym_bind_regs rbArm; simp only [BitVec.add_assoc]; sep_rw [hd_ro]
    exact Reaches.mono_pre (by sep_perm)
      (V1Branches.tag10 brs ih curM cur rest wt_f curPhys curSlots rbArm hdv0 hlen_le hsp0 hsp_b hbs_max hfuel hcur_le hvec_cur hgt hdk (v1Regs_step hregs rbArm) rfl hw0 hloop hb)
  · sym_steps 4; sym_bind_regs rbArm; simp only [BitVec.add_assoc]; sep_rw [hd_ro]
    exact Reaches.mono_pre (by sep_perm)
      (V1Branches.tag11 brs ih curM cur rest wt_f curPhys curSlots rbArm hdv0 hlen_le hsp0 hsp_b hbs_max hfuel hcur_le hvec_cur hgt hdk (v1Regs_step hregs rbArm) rfl hw0 hloop hb)

private theorem v1_key_f0 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} {fuel : Nat}
    (ih : V1IH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : V1State) (cur rest : List (BitVec 8)) (keyVal : BitVec 64)
    (curPhys curSlots : Nat) (rb : MachineRegs)
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1)
    (hcur_le : cur.length ≤ rest0.length)
    (hvec_cur : v1MaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hgt : rest0.length - len.toNat < cur.length)
    (hdv_k : decodeVarint cur = .ok (keyVal, rest))
    (hregs : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat))
    (hx0 : rb.x0 = 0#64) (hx1 : rb.x1 = keyVal)
    (hloop : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 99)
    (hb : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 ()
      curM cur (rest0.length - len.toNat) 99 curPhys curSlots) :
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0xf0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
        ptsToUninit (rb0.sp - 0x330#64) 0x2d0 ∗ SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗
        V1StatePBOwn block msgPtr .full curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have _hcode := deps.h_code_v1
  have ⟨hsp_al, _, _, _, hb_f0, hal_f0, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
  have hlt_dv := decodeVarint_length_lt hdv_k
  let sp := rb0.sp - 0x330#64
  have hrb_eq : rb =
      { rb with
        sp := sp, x0 := 0#64, x1 := keyVal, x29 := sp + 0x2d0#64,
        x19 := bufPtrPtr, x20 := msgPtr, x22 := 0x8000000000000000#64,
        x23 := vecNoneNicheWord, x24 := pl.atomAddr mergeV1StateJtAtom.id,
        x25 := sp + 0xf0#64, x26 := slicePtr,
        x27 := nicheMinus2Word, x28 := BitVec.ofNat 64 (rest0.length - len.toNat) } := by
    have hn := v1Regs_norm hregs; (conv_lhs => rw [hn]); cases rb; subst hx0 hx1; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0xf4; sym_branch hhi32
  · obtain ⟨hlin, e, hmm, hp_ge, hpa_rem, hs_ge, hsa_rem⟩ := loopU_err_of_dk
      protoPrefixStep_v1State_mergeField hdv0 hlen_le hgt
      (decodeKey_err_of_hi32 hdv_k (by simpa using hhi32)) hloop hb
    subst hlin; dsimp only [msgPhysNeedU, msgSlotsNeedU] at hpa_rem hsa_rem
    sep_rw [Entails.of_eq (split_2d0_err8 sp)]
    sym_steps to 0x70; sym_bind_regs rb70
    have ha_eq : (sp + 0x100#64) = (sp + 0xf8#64) + BitVec.ofNat 64 (leBytes64 keyVal).length := by
      rw [length_leBytes64, BitVec.add_assoc]; rfl
    have hn_eq : (32 : Nat) = 40 - (leBytes64 keyVal).length := by rw [length_leBytes64]
    rw [ha_eq, hn_eq]
    refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by dsimp only [sp]; sep_perm)
      (v1_err70 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        .lengthDelimited curM (leBytes64 keyVal) curPhys curSlots e rb0 rb70 hmm hsp0 hsp_b rfl
        (hregs.2.2.2.2.2.2.2.2.2.2.2.of_step rb70) (by rw [length_leBytes64]; decide)
        ⟨4, by decide, rfl⟩ (by omega) (by omega) (by omega) (by omega)))
  · have hhi_eq : keyVal >>> 32 = 0#64 := by simpa using hhi32
    sym_steps to 0x100; sym_branch hwt6
    · obtain ⟨hlin, e, hmm, hp_ge, hpa_rem, hs_ge, hsa_rem⟩ := loopU_err_of_dk
        protoPrefixStep_v1State_mergeField hdv0 hlen_le hgt
        (decodeKey_err_of_wt_ge6 hdv_k hhi_eq (wt_not_lt6 (by simpa using hwt6))) hloop hb
      subst hlin; dsimp only [msgPhysNeedU, msgSlotsNeedU] at hpa_rem hsa_rem
      sep_rw [Entails.of_eq (split_2d0_err8 sp)]
      sym_steps to 0x70; sym_bind_regs rb70
      have ha_eq : (sp + 0x100#64) = (sp + 0xf8#64) + BitVec.ofNat 64 (leBytes64 (keyVal &&& 7#64)).length := by
        rw [length_leBytes64, BitVec.add_assoc]; rfl
      have hn_eq : (32 : Nat) = 40 - (leBytes64 (keyVal &&& 7#64)).length := by rw [length_leBytes64]
      rw [ha_eq, hn_eq]
      refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by dsimp only [sp]; sep_perm)
        (v1_err70 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
          .lengthDelimited curM (leBytes64 (keyVal &&& 7#64)) curPhys curSlots e rb0 rb70 hmm hsp0 hsp_b rfl
          (hregs.2.2.2.2.2.2.2.2.2.2.2.of_step rb70) (by rw [length_leBytes64]; decide)
          ⟨3, by decide, rfl⟩ (by omega) (by omega) (by omega) (by omega)))
    · have hwt_lt : (keyVal &&& 7#64).toNat < 6 := wt_lt6 (by simpa using hwt6)
      sym_steps to 0x108; sym_branch htag0
      · have ht0 : (keyVal.truncate 32) >>> 3 = 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
        obtain ⟨hlin, e, hmm, hp_ge, hpa_rem, hs_ge, hsa_rem⟩ := loopU_err_of_dk
          protoPrefixStep_v1State_mergeField hdv0 hlen_le hgt
          (decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt ht0) hloop hb
        subst hlin; dsimp only [msgPhysNeedU, msgSlotsNeedU] at hpa_rem hsa_rem
        sym_steps to 0x70; sym_bind_regs rb70
        sep_rw [Entails.of_eq (split_2d0_err0 sp)]
        refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by dsimp only [sp]; sep_perm)
          (v1_err70 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
            .lengthDelimited curM [] curPhys curSlots e rb0 rb70 hmm hsp0 hsp_b rfl
            (hregs.2.2.2.2.2.2.2.2.2.2.2.of_step rb70) (by simp)
            ⟨5, by decide, rfl⟩ (by omega) (by omega) (by omega) (by omega)))
      · have htag_ne0 : (keyVal.truncate 32) >>> 3 ≠ 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
        obtain ⟨wt_f, hwt_tr8, _, _, hdk⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
        have hx0_wt := and7_eq_wt_u64 hwt_lt hwt_tr8
        have hx8_tag := lsr3_x8_eq keyVal
        sym_steps to 0x110; sym_branch hge60
        · sym_bind_regs rbc0
          exact v1_skip_c0 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ih
            curM cur rest ((keyVal.truncate 32) >>> 3) wt_f curPhys curSlots rbc0
            hdv0 hlen_le hsp0 hsp_b hbs_max hfuel hcur_le hvec_cur hgt hlt_dv hdk
            (tag_out_of_range_of_ge60 hhi_eq hge60)
            (v1Regs_step hregs rbc0) hx0_wt hx8_tag hloop hb
        · sym_bind_regs rb114
          exact v1_jt_114 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail brs ih
            curM cur rest ((keyVal.truncate 32) >>> 3) wt_f curPhys curSlots rb114
            hdv0 hlen_le hsp0 hsp_b hbs_max hfuel hcur_le hvec_cur hgt hdk
            (tag_cases_of_lt60 hhi_eq htag_ne0 hge60)
            (v1Regs_step hregs rb114) hx0_wt hx8_tag hloop hb

private theorem v1_loop_d8 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hr0_le : rest0.length ≤ bs.length) (hr0_sub : rest0 = bs.drop (bs.length - rest0.length))
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen) (fuel : Nat) :
    V1IH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih_strong =>
    intro curM cur curPhys curSlots rb hfuel hcur_le hvec_cur hregs hloop hb
    have _hcode := deps.h_code_v1; have hve8 := veneerAt_of_all deps.h_ven_v1 (off := 0xe8)
    have ⟨hsp_al, _, _, _, _, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
    have hstk := deps.calleeStackU_bounds
    have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
    have hmax_lt := deps.codec.h_maxWireLen_lt
    have hcur_lt64 : cur.length < 2 ^ 64 := by omega
    have hlim_lt64 : rest0.length - len.toNat < 2 ^ 64 := by omega
    let sp := rb0.sp - 0x330#64
    sym_open_inv [ProstSubCursorOwn, ProstBufCursorOwn]
    conv in regsOwn _ => rw [v1Regs_norm hregs]
    sym_steps to 0xe0
    sep_rw [refold_sub_cursor bufPtrPtr slicePtr dataPtr bs cur ⟨‹_›, ‹_›, ‹_›⟩ ⟨‹_›, ‹_›, ‹_›⟩]
    sym_branch hls
    · sym_branch hne
      · have hle_lim : cur.length ≤ rest0.length - len.toNat := by
          simpa [ofNat_le_iff hcur_lt64 hlim_lt64] using hls
        have hne_lim : cur.length ≠ rest0.length - len.toNat := by
          simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using hne
        obtain ⟨hlin, e, hmm, hp_ge, hpa_rem, hs_ge, hsa_rem⟩ := loopU_err_of_eof
          protoPrefixStep_v1State_mergeField hdv0 hlen_le hle_lim hne_lim hloop hb
        subst hlin; dsimp only [msgPhysNeedU, msgSlotsNeedU] at hpa_rem hsa_rem
        sym_steps to 0x70; sym_bind_regs rb70
        sep_rw [Entails.of_eq (split_2d0_err0 sp)]
        refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by dsimp only [sp]; sep_perm)
          (v1_err70 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
            .lengthDelimited curM [] curPhys curSlots e rb0 rb70 hmm hsp0 hsp_b rfl
            (hregs.2.2.2.2.2.2.2.2.2.2.2.of_step rb70) (by simp)
            ⟨8, by decide, rfl⟩ (by omega) (by omega) (by omega) (by omega)))
      · have heq_lim : cur.length = rest0.length - len.toNat := by
          simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using hne
        have ⟨hmm, hpa_ok, hsa_ok⟩ := loopU_exit_ok
          protoPrefixStep_v1State_mergeField hdv0 hlen_le heq_lim hloop hb
        sep_rw [prostSubCursorOwn_finish_ok bufPtrPtr slicePtr dataPtr bs rest0 cur len.toNat
          hr0_sub hr0_le hlen_le heq_lim]
        sym_open_inv as ⟨_⟩; sym_steps to 0x80; sym_bind_regs rb80
        exact Reaches.mono_pre (by sep_perm)
          (v1_ret80_ok deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
            curM (rest0.drop len.toNat) curPhys curSlots rb0 rb80 hmm hsp0 hsp_b rfl rfl
            (hregs.2.2.2.2.2.2.2.2.2.2.2.of_step rb80) hpa_ok hsa_ok)
    · have hgt : rest0.length - len.toNat < cur.length := by
        have : ¬ (cur.length ≤ rest0.length - len.toNat) := by
          simpa [ofNat_le_iff hcur_lt64 hlim_lt64, ofNat_lt_iff hlim_lt64 hcur_lt64] using hls
        omega
      have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps.codec hgt hb
      sym_steps to 0xe8
      have hneed_dv : deps.codec.varintStack ≤ deps.calleeStackU := hstk.2.2.1
      sym_call (sub_decode_varint_u_ok deps.codec bufPtrPtr slicePtr dataPtr dq bs cur
        curPhys curSlots (by omega) (loopBudgetU_decode_varint_ok_or_lin hgt hb))
      rcases hdv_k : decodeVarint cur with edv | ⟨keyVal, rest⟩
      · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
        sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 4)]
        obtain ⟨hlin, e, hmm, hp_ge, hpa_rem, hs_ge, hsa_rem⟩ := loopU_err_of_dk
          protoPrefixStep_v1State_mergeField hdv0 hlen_le hgt
          (by simp [decodeKey, hdv_k, Bind.bind, Except.bind, Except.toOption]) hloop hb
        subst hlin; dsimp only [msgPhysNeedU, msgSlotsNeedU] at hpa_rem hsa_rem
        conv in regsOwn _ => rw [regs_with_x0 hx0_ret]
        sym_steps to 0x80; sym_bind_regs rb80
        exact Reaches.mono_pre (by sep_perm)
          (v1_ret80_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
            .lengthDelimited curM pa' sa' e rb0 rb80 hmm hsp0 hsp_b rfl
            (hregs.2.2.2.2.2.2.2.2.2.2.2.of_sym_call rb80 hcs) (by omega) (by omega))
      · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩
        conv in regsOwn _ => rw [regs_with_x0 hx0_ret]
        sym_steps to 0xf0; sym_bind_regs rbf0
        exact Reaches.mono_pre (by sep_perm)
          (v1_key_f0 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail brs
            (fuel := fuel - 1) (fun m' c' p' s' r' hf => ih_strong (fuel - 1) (by omega) m' c' p' s' r' hf)
            curM cur rest keyVal curPhys curSlots rbf0 hdv0 hlen_le hsp0 hsp_b hbs_max
            (by omega) hcur_le hvec_cur hgt hdv_k (v1Regs_call hregs hcs rbf0) rfl hx1_ret hloop hb)

/-! ## 4. Top-Level `AbiCallOk` (`merge_v1_state_deps_u_ok`) -/

/-- Verified unified `0-sorry` `AbiCallOk` contract for `prost::encoding::message::merge<V1State>`
(`mergeV1StateAtom`, `depth = 100`, `maxStack = 4`) given `deps` and `brs`. -/
theorem merge_v1_state_deps_u_ok (wt : WireType)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hvec_init : v1MaxVecLen msg + bs.length ≤ deps.codec.maxVecCap)
    (hcan : mode = .canon →
      (mergeMsgCanon V1State.mergeField v1StateStepCanon wt () msg bs 100).isSome = true) :
    AbiCallOk onExit (pl.atomAddr mergeV1StateAtom.id) ctx
      (prostMessageMergeUnifiedSpec V1StatePBOwn V1StatePBOwn V1State.mergeField
        heap block wt 100 4 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (msgPhysNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys 4 wt () msg bs 100)
        (msgSlotsNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepSlots deps.codec.errSlots 4 wt () msg bs 100)
        deps.stackNeedU) := by
  have _hcode := deps.h_code_v1; have hv38 := veneerAt_of_all deps.h_ven_v1 (off := 0x38)
  have hstk := deps.calleeStackU_bounds
  have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [prostMessageMergeUnifiedSpec]
  sym_open_inv as ⟨hx0_wt, hx1_msg, hx2_buf, _hdepth, hbs_lt62, hphys, hslots⟩
  have hrb0 : rb0 = { rb0 with x1 := msgPtr, x2 := bufPtrPtr } := by
    cases rb0; subst hx1_msg hx2_buf; rfl
  have hneed330 : 0x330 ≤ deps.stackNeedU := by dsimp only [V1MergeDepsU.stackNeedU]; omega
  have hstk_sub : deps.stackNeedU - 0x330 = deps.calleeStackU := by
    dsimp only [V1MergeDepsU.stackNeedU]; omega
  conv in regsOwn _ => rw [hrb0]
  sym_stack_alloc 0x330
  let sp := rb0.sp - 0x330#64
  have ⟨hsp_al, _, _, _, hb_f0, _, _, _, h2d0_eq, _⟩ := v1_sp_bounds hsp0 hsp_bound
  have hsp_sub : (rb0.sp - 0x60#64) - 0x2d0#64 = rb0.sp - 0x330#64 := by bv_omega
  sym_steps to 0x28; simp only [BitVec.add_assoc]; try rw [hsp_sub]
  rw [hstk_sub, h2d0_eq]
  have hs1 : (16#64 + 16#64 : BitVec 64) = 32#64 := rfl; have hs2 : (16#64 + 32#64 : BitVec 64) = 48#64 := rfl
  have hs3 : (16#64 + 48#64 : BitVec 64) = 64#64 := rfl
  simp only [hs1, hs2, hs3]
  sym_branch hwt_ne2
  · have hwt_ne := wt_ne2_of_branch hx0_wt hwt_ne2
    have hlin : mode = .linear := entry_err_wt_is_linear hwt_ne hcan
    subst hlin
    dsimp only [msgPhysNeedU, msgSlotsNeedU] at hphys hslots ⊢
    have hmm : mergeMessage V1State.mergeField wt msg bs 100 =
        .error (.unexpectedWireType .lengthDelimited wt) := by
      simp [mergeMessage, checkWireType, Bind.bind, Except.bind, Ne.symm hwt_ne]
    unfold mergePhysNeed at hphys; rw [hmm] at hphys; dsimp only at hphys
    unfold mergeSlotsNeed mergePhysNeed at hslots; rw [hmm] at hslots; dsimp only at hslots
    sep_rw [Entails.of_eq (split_2d0_err2 (rb0.sp - 0x330#64))]
    sym_steps to 0x70; sym_bind_regs rb70
    have hjoin2 : (ptsTo ((rb0.sp - 0x330#64) + 0xf8#64) .full [rb0.x0.truncate 8] ∗
        ptsTo ((rb0.sp - 0x330#64) + 0xf9#64) .full [2#8]) =
        ptsTo ((rb0.sp - 0x330#64) + 0xf8#64) .full [rb0.x0.truncate 8, 2#8] := by
      have h := ptsTo_append (addr := (rb0.sp - 0x330#64) + 0xf8#64) (dq := .full)
        (bs1 := [rb0.x0.truncate 8]) (bs2 := [2#8]) (show 1 + 1 ≤ 2 ^ 64 by decide)
      rw [show ((rb0.sp - 0x330#64) + 0xf8#64) + BitVec.ofNat 64 ([rb0.x0.truncate 8] : List (BitVec 8)).length =
        (rb0.sp - 0x330#64) + 0xf9#64 by change ((rb0.sp - 0x330#64) + 0xf8#64) + 1#64 = (rb0.sp - 0x330#64) + 0xf9#64; rw [BitVec.add_assoc]; rfl] at h
      exact h.symm
    sep_rw [Entails.of_eq hjoin2]
    have ha_eq : ((rb0.sp - 0x330#64) + 0xfa#64) = ((rb0.sp - 0x330#64) + 0xf8#64) + BitVec.ofNat 64 ([rb0.x0.truncate 8, 2#8] : List (BitVec 8)).length := by
      change (rb0.sp - 0x330#64) + 0xfa#64 = ((rb0.sp - 0x330#64) + 0xf8#64) + 2#64; rw [BitVec.add_assoc]; rfl
    have hn_eq : (38 : Nat) = 40 - ([rb0.x0.truncate 8, 2#8] : List (BitVec 8)).length := rfl
    rw [ha_eq, hn_eq]
    refine reaches_forget_buf_cursor (by sep_frame; exact Entails.rfl)
      (Reaches.mono_pre (by dsimp only [SavedFrameV1, sp]; sep_perm)
        (v1_err70 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt msg
          [rb0.x0.truncate 8, 2#8] physAvail slotsAvail _ rb0 rb70 hmm hsp0 hsp_bound rfl
          ((SimdPreserved.refl rb0).of_step rb70) (by simp) ⟨6, by decide, rfl⟩
          (by omega) (by omega)
          (by unfold mergePhysNeed; rw [hmm]; dsimp only; omega)
          (by unfold mergeSlotsNeed mergePhysNeed; rw [hmm]; dsimp only; omega)))
  · have hwt2 := wt_eq2_of_branch hx0_wt hwt_ne2; subst hwt2
    sep_rw [prostSubCursorOwn_init bufPtrPtr slicePtr dataPtr bs]
    sym_steps to 0x38
    have ⟨hp_dv0, hs_dv0⟩ := need_ge_varint_u deps.codec (by decide : 1 ≤ 4) hphys hslots
    have hneed_dv0 : deps.codec.varintStack ≤ deps.calleeStackU := hstk.2.2.1
    sym_call (sub_decode_varint_u_ok deps.codec bufPtrPtr slicePtr dataPtr dq bs bs
      physAvail slotsAvail hbs_max (entry_dv_ok_or_lin hcan))
    rcases hdv0 : decodeVarint bs with edv | ⟨len, rest0⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
      have hlin : mode = .linear := entry_err_dv_is_linear hdv0 hcan
      subst hlin
      dsimp only [msgPhysNeedU, msgSlotsNeedU] at hphys hslots ⊢
      sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 4)]
      have hmm : mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .error edv := by
        simp [mergeMessage, checkWireType, Bind.bind, Except.bind, hdv0]
      unfold mergePhysNeed at hphys; rw [hmm] at hphys; dsimp only at hphys
      unfold mergeSlotsNeed mergePhysNeed at hslots; rw [hmm] at hslots; dsimp only at hslots
      conv in regsOwn _ => rw [regs_with_x0 hx0_ret]
      sym_steps to 0x80; sym_bind_regs rb80
      exact Reaches.mono_pre (by dsimp only [SavedFrameV1, sp]; sep_perm)
        (v1_ret80_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
          .lengthDelimited msg pa' sa' edv rb0 rb80 hmm hsp0 hsp_bound rfl
          (((SimdPreserved.refl rb0).of_sym_call rb80 hcs))
          (by unfold mergePhysNeed; rw [hmm]; dsimp only; omega)
          (by unfold mergeSlotsNeed mergePhysNeed; rw [hmm]; dsimp only; omega))
    · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩
      have hlt_dv0 := decodeVarint_length_lt hdv0
      have hr0_lt64 : rest0.length < 2 ^ 64 := by omega
      sym_open_inv [ProstSubCursorOwn, ProstBufCursorOwn] as ⟨hr0_le, h1b, hr0_sub, h2a, h2b, h2c⟩
      conv in regsOwn _ => rw [regs_with_x0_x1 hx0_ret hx1_ret]
      sym_steps to 0x4c
      sep_rw [refold_sub_cursor bufPtrPtr slicePtr dataPtr bs rest0 ⟨hr0_le, h1b, hr0_sub⟩ ⟨h2a, h2b, h2c⟩]
      sym_branch hhs0
      · have hlen_le : len.toNat ≤ rest0.length := (subs_hs_iff_le hr0_lt64).mp (by simpa using hhs0)
        sym_steps to 0xd8; sym_bind_regs rbd8
        have hregs0 : V1LoopRegs rb0 rbd8 pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat) :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, sub_len_bv hr0_lt64 hlen_le,
           (SimdPreserved.refl rb0).of_sym_call rbd8 hcs⟩
        have hb0 := loopBudgetU_init protoPrefixStep_v1State_mergeField hdv0 hlen_le hcan hphys hslots
        exact Reaches.mono_pre (by dsimp only [SavedFrameV1, sp]; sep_perm)
          (v1_loop_d8 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail brs
            hdv0 hlen_le hr0_le hr0_sub hsp0 hsp_bound hbs_max
            (rest0.length - (rest0.length - len.toNat)) msg rest0 physAvail slotsAvail rbd8
            (Nat.le_refl _) (Nat.le_refl _) (by omega) hregs0 rfl hb0)
      · have hlt_len : rest0.length < len.toNat := by
          have : ¬ (len.toNat ≤ rest0.length) := fun hle => by
            have := (subs_hs_iff_le hr0_lt64).mpr hle; simp [this] at hhs0
          omega
        have hlin : mode = .linear := entry_err_len_is_linear hdv0 hlt_len hcan
        subst hlin
        dsimp only [msgPhysNeedU, msgSlotsNeedU] at hphys hslots ⊢
        obtain ⟨e, hmm⟩ := LibsignalBinary.Proofs.Spqr.ProtoMergeStep.mergeMessage_of_bin_none
          protoPrefixStep_v1State_mergeField
          (show mergeMessageBin V1State.mergeField .lengthDelimited msg bs 99 = none by
            unfold mergeMessageBin; simp [hdv0, Except.toOption, hlt_len])
        unfold mergePhysNeed at hphys; rw [hmm] at hphys; dsimp only at hphys
        unfold mergeSlotsNeed mergePhysNeed at hslots; rw [hmm] at hslots; dsimp only at hslots
        sym_steps to 0x70; sym_bind_regs rb70
        sep_rw [Entails.of_eq (split_2d0_err0 (rb0.sp - 0x330#64))]
        refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl)
          (Reaches.mono_pre (by dsimp only [SavedFrameV1, sp]; sep_perm)
            (v1_err70 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
              .lengthDelimited msg [] physAvail slotsAvail e rb0 rb70 hmm hsp0 hsp_bound
              rfl ((SimdPreserved.refl rb0).of_sym_call rb70 hcs) (by simp)
              ⟨7, by decide, rfl⟩ (by omega) (by omega)
              (by unfold mergePhysNeed; rw [hmm]; dsimp only; omega)
              (by unfold mergeSlotsNeed mergePhysNeed; rw [hmm]; dsimp only; omega)))

end V1Loop
end LibsignalBinary.Proofs.Spqr.ProtoMergeV1Loop
