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
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyDecBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolynomialDecoder` `prost::encoding::message::merge` Proof (`ProtoMergePolyDec`)

Proves `0-sorry` unified `AbiCallOk` contract `merge_polynomial_decoder_unified_atom_ok`
(parameterized over `BudgetMode` and `SpqrProtoCodecDepsU`) and legacy
`merge_polynomial_decoder_atom_ok` matching `prostMessageMergeSpec` for `PolynomialDecoder`
(`depth = 98`, `maxStack = 1`) and `polyDec_mergeMessage_pts_le` in `LibsignalBinary`
Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepExists_intro sepConj_mono_left bupd_mono bupd_frame_r length_leBytes64)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (PolynomialDecoder pbToProtoPolyDecoder)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr
  decodeVarint decodeKey checkWireType skipField mergeUint32 mergeBool
  mergeBytes mergeRepeatedBytes mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (decodeVarint_length_lt
  mergeLoopBin mergeMessageBin protoPrefixStep_polynomialDecoder_mergeField)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn SpqrByteVecSliceOwn)
open LibsignalBinary.Proofs.Spqr.RawVec (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (PolynomialDecoderPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn prostMessageMergeSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergePolyDecoderAtom
  decodeVarint_suffix skipField_suffix mergeBytes_suffix
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6 decodeKey_err_of_zero_tag decodeKey_ok_of_checks
  ProstSubCursorOwn prostSubCursorOwn_init prostErrStepPhys prostErrStepSlots
  prostDecodeErrOwn_mono mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers veneerAt_of_all SpqrProtoCodecDeps
  mergeMessage_of_bin_none prostSubCursorOwn_finish_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (CsAboveX25 SavedFrame160X25
  regs_x24_norm regs_x25_norm regs_with_x0 regs_with_x0_x1 wt_ne2_of_branch wt_eq2_of_branch
  subs_hs_iff_le ofNat_le_iff ofNat_lt_iff ofNat_eq_iff wt_not_lt6 wt_lt6
  w_lsr3_eq w_lsr3_trunc_eq err_ptr_ne_zero reaches_forget_sub_cursor reaches_forget_buf_cursor
  refold_sub_cursor join_pts_8_8 join_pts_8_1_1 uninit_8_eq uninit_8_8_eq uninit_9_1_eq
  nonown_init_8 nonown_init_append)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeRepeatedBytes_ne mergeRepeatedBytes_err
  mergeRepeatedBytes_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyVec (spFrame160_bounds uninit80_split uninit80_join
  scratch24_q_u64_to_uninit spqrByteVecOwn_unpack_q_u64
  nestedVec_ne_iff_lt nestedVec_eq_of_not_ne nestedVecBody_of_eq
  uninit_push_slot_split elem_slot_bound polyDec_pts_bound_step mergeMessage_count_le)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyDecBase (polyDecoderCallOffs
  pdFlexOwn_intro pdPost PdIH pd_err7c pd_err74 pd_err380 pd_tag3_err340 pd_tag1 pd_tag2 pd_tag4)
open LibsignalBinary.Proofs.Spqr.PoolAlloc4b1 (polyCapAt)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon msgPhysNeedU
  msgSlotsNeedU LoopBudgetU loopBudgetU_init loopBudgetU_has_step_lin
  loopBudgetU_decode_varint_ok_or_lin loopU_exit_ok loopU_err_of_eof loopU_err_of_dk
  loopU_err_of_field loopU_step_not_canon loopU_step_canon_info loopU_ok_of_field
  polyCapAt_eq_self_iff polyCapAt_succ_of_eq polyCapAt_succ_of_lt
  PolyDecFlexOwn polyDecFlexOwn_to_own prostMessageMergeUnifiedSpec
  bytesCostP bytesCostS growVecCostP growVecCostS SpqrProtoCodecDepsU
  err_from_uninit_u_ok sub_decode_varint_u_ok sub_skip_field_u_ok sub_bytes_merge_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (spqrProtoCodecDepsToU
  stackNeedU_frame_le stackNeedU_varint_le stackNeedU_bytes_le stackNeedU_growVec_le
  need_ge_varint_u loopBudgetU_varint_le entry_err_wt_is_linear entry_dv_ok_or_lin
  entry_err_dv_is_linear entry_err_len_is_linear sub_len_bv_u
  maybeZeroCapByteVec_of_stp_str maybeExactNestedByteVec_open maybeExactNestedByteVec_push
  polyDecStepCanon)

export LibsignalBinary.Proofs.Spqr.ProtoMergePolyDecBase (polyDecoderCallOffs)

/-! ## 1. Pure `mergeMessage` `pts` Length-Bound Preservation -/

private theorem polyDec_mergeField_pts_step (m : PolynomialDecoder) (tag : BitVec 32)
    (wt : WireType) (rest : List (BitVec 8)) (d : Nat)
    (m' : PolynomialDecoder) (rest' : List (BitVec 8))
    (hok : PolynomialDecoder.mergeField m tag wt rest d = .ok (m', rest')) :
    m'.pts.length + rest'.length ≤ m.pts.length + rest.length + 1 := by
  have hle := (protoPrefixStep_polynomialDecoder_mergeField m tag wt d).length_le hok
  unfold PolynomialDecoder.mergeField at hok
  by_cases h1 : tag == 1#32
  · simp only [h1, ↓reduceIte] at hok
    rcases hm : mergeUint32 wt rest with _ | ⟨_, _⟩ <;> simp [hm, Bind.bind, Except.bind] at hok
    rcases hok with ⟨rfl, rfl⟩; dsimp only; omega
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h2 : tag == 2#32
    · simp only [h2, ↓reduceIte] at hok
      rcases hm : mergeUint32 wt rest with _ | ⟨_, _⟩ <;> simp [hm, Bind.bind, Except.bind] at hok
      rcases hok with ⟨rfl, rfl⟩; dsimp only; omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases h3 : tag == 3#32
      · simp only [h3, ↓reduceIte] at hok; unfold mergeRepeatedBytes at hok
        rcases hm : mergeBytes wt rest with _ | ⟨_, _⟩ <;> simp [hm, Bind.bind, Except.bind] at hok
        rcases hok with ⟨rfl, rfl⟩; have ⟨hlt, _⟩ := mergeBytes_suffix hm
        dsimp only; rw [List.length_append, List.length_singleton]; omega
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases h4 : tag == 4#32
        · simp only [h4, ↓reduceIte] at hok
          rcases hm : mergeBool wt rest with _ | ⟨_, _⟩ <;> simp [hm, Bind.bind, Except.bind] at hok
          rcases hok with ⟨rfl, rfl⟩; dsimp only; omega
        · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hok
          rcases hm : skipField wt tag rest d with _ | _ <;> simp [hm, Bind.bind, Except.bind] at hok
          rcases hok with ⟨rfl, rfl⟩; omega

theorem polyDec_mergeMessage_pts_le {wt : WireType} {m m' : PolynomialDecoder}
    {bs rest' : List (BitVec 8)} {d : Nat}
    (hok : mergeMessage PolynomialDecoder.mergeField wt m bs d = .ok (m', rest')) :
    m'.pts.length + rest'.length ≤ m.pts.length + bs.length :=
  mergeMessage_count_le protoPrefixStep_polynomialDecoder_mergeField polyDec_mergeField_pts_step hok

/-! ## 2. Tag 3 (`pts`), `skipField`, Dispatch, Loop, & Top-Level `AbiCallOk` -/

section PolynomialDecoder

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : PolynomialDecoder) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

set_option linter.unusedSectionVars false in
private theorem pd_tag3_push (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 160 ≤ rb0.sp.toNat)
    (fuel : Nat) (ih : PdIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : PolynomialDecoder) (newBs rest' : List (BitVec 8)) (pad : List (BitVec 8))
    (newCap pa2 sa2 : Nat) (newPtr : BitVec 64) (rb : MachineRegs)
    (hb40 : msgPtr.toNat + 0x28 ≤ 2 ^ 64) (hpad7 : pad.length = 7)
    (hlt_cap : curM.pts.length < newCap) (hcap63 : newCap * 24 < 2 ^ 63)
    (hnz : newPtr ≠ 0#64) (hal8 : newPtr.toNat % 8 = 0) (hbnd : newPtr.toNat + newCap * 24 ≤ 2 ^ 64)
    (hex : (mode == .canon) = true → newCap = polyCapAt (curM.pts.length + 1) ∧ curM.pts.length < 16)
    (hfuel' : rest'.length - (rest0.length - len.toNat) ≤ fuel) (hrest_le : rest'.length ≤ rest0.length)
    (hpts_next : ({ curM with pts := curM.pts ++ [newBs] } : PolynomialDecoder).pts.length + rest'.length ≤ deps.maxVecCap)
    (hrb_sp : rb.sp = rb0.sp - 160#64) (hx19 : rb.x19 = bufPtrPtr) (hx20 : rb.x20 = msgPtr)
    (hx21 : rb.x21 = slicePtr) (hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat))
    (hx23 : rb.x23 = 1#64) (hx24 : rb.x24 = 24#64)
    (hx25 : rb.x25 = BitVec.ofNat 64 curM.pts.length) (hcs : CsAboveX25 rb0 rb)
    (hloop' : mergeLoopBin PolynomialDecoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
      mergeLoopBin PolynomialDecoder.mergeField (rest'.length - (rest0.length - len.toNat)) { curM with pts := curM.pts ++ [newBs] } rest' (rest0.length - len.toNat) 97)
    (hb' : LoopBudgetU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 98 () { curM with pts := curM.pts ++ [newBs] } rest' (rest0.length - len.toNat) 97 pa2 sa2) :
    Reaches onExit (pl.atomAddr mergePolyDecoderAtom.id + 0x1b0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 160#64) (deps.stackNeedU 0 5424 - 160) ∗
        ptsToUninit (rb0.sp - 160#64) 8 ∗ SpqrByteVecOwn block ((rb0.sp - 160#64) + 8#64) .full newBs ∗
        ptsToUninit ((rb0.sp - 160#64) + 32#64) 48 ∗ SavedFrame160X25 (rb0.sp - 160#64) rb0 ∗
        ptsToU64 msgPtr .full (BitVec.ofNat 64 newCap) ∗
        ptsToU64 (msgPtr + 8#64) .full newPtr ∗
        ptsToU64 (msgPtr + 16#64) .full (BitVec.ofNat 64 curM.pts.length) ∗
        SpqrByteVecSliceOwn block newPtr .full curM.pts ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (curM.pts.length * 24)) ((newCap - curM.pts.length) * 24) ∗
        block newPtr (newCap * 24) ∗
        ptsToU32 (msgPtr + 0x18#64) .full curM.ptsNeeded ∗
        ptsToU32 (msgPtr + 0x1c#64) .full curM.polys ∗
        ptsToU8 (msgPtr + 0x20#64) .full (if curM.isComplete then 1#8 else 0#8) ∗
        ptsTo (msgPtr + 0x21#64) .full pad ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs ∗ heap pa2 sa2)
      (pdPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have ⟨hsp_al, _, hb_sc24, _, _, _, _⟩ := spFrame160_bounds hsp0 hsp_bound
  sep_rw [spqrByteVecOwn_unpack_q_u64 block (rb0.sp - 160#64) newBs]
  sym_open_inv as ⟨q0, wLen, B, hpack⟩
  sep_rw [Entails.of_eq (uninit_push_slot_split newPtr hlt_cap hbnd)]
  have hmadd : BitVec.ofNat 64 (curM.pts.length * 24) = BitVec.ofNat 64 curM.pts.length * 24#64 :=
    BitVec.ofNat_mul _ 24
  rw [hmadd]
  conv in regsOwn _ => rw [regs_x25_norm hrb_sp hx19 hx20 hx21 hx22 hx23 hx24 hx25]
  sym_steps to 0xa4; sym_bind_regs rbNext
  rw [← hmadd, ← BitVec.ofNat_add curM.pts.length 1]
  have helem_bnd := elem_slot_bound hlt_cap hbnd
  have hhdr24 : msgPtr.toNat + 24 ≤ 2 ^ 64 := by omega
  sep_rw [hpack (newPtr + BitVec.ofNat 64 (curM.pts.length * 24)) helem_bnd]
  sep_rw [maybeExactNestedByteVec_push (mode == .canon) block msgPtr newPtr newCap curM.pts newBs
    hhdr24 hlt_cap hcap63 hnz hal8 hbnd hex]
  sep_rw [pdFlexOwn_intro (block := block) msgPtr (mode == .canon) { curM with pts := curM.pts ++ [newBs] } pad hb40 hpad7]
  refine Reaches.bupd_left (Entails.trans
    (by sep_frame; exact Entails.rfl : _ ⊢
      (ptsTo ((rb0.sp - 160#64) + 8#64) .full (leBytes128 q0) ∗
        ptsTo ((rb0.sp - 160#64) + 24#64) .full (leBytes64 wLen)) ∗ _)
    (Entails.trans (sepConj_mono_left _ (scratch24_q_u64_to_uninit (rb0.sp - 160#64) q0 wLen hb_sc24))
      (bupd_frame_r _ _))) ?_
  exact Reaches.mono_pre (by sep_perm) (ih { curM with pts := curM.pts ++ [newBs] } rest' pa2 sa2 rbNext
    hfuel' hrest_le hpts_next rfl rfl rfl rfl rfl rfl rfl (hcs.of_step rbNext) hloop' hb')

set_option linter.unusedSectionVars false in
private theorem pd_tag3 (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl)
    (hven : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs)
    (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 160 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.maxWireLen) (hdv0 : decodeVarint bs = .ok (len, rest0))
    (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
    (fuel : Nat) (ih : PdIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : PolynomialDecoder) (cur rest : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType)
    (curPhys curSlots : Nat) (rb : MachineRegs)
    (hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1) (hcur_le : cur.length ≤ rest0.length)
    (hpts_cur : curM.pts.length + cur.length ≤ deps.maxVecCap)
    (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hwt2 : ((keyVal &&& 7#64) == 2#64) = true ↔ wt_f = .lengthDelimited)
    (hdk : decodeKey cur = .ok ((3#32, wt_f), rest))
    (hrb_sp : rb.sp = rb0.sp - 160#64) (hx0 : rb.x0 = keyVal &&& 7#64)
    (hx19 : rb.x19 = bufPtrPtr) (hx20 : rb.x20 = msgPtr) (hx21 : rb.x21 = slicePtr)
    (hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat))
    (hx23 : rb.x23 = 1#64) (hx24 : rb.x24 = 24#64) (hcs_dv : CsAboveX25 rb0 rb)
    (hloop_eq : mergeLoopBin PolynomialDecoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
      mergeLoopBin PolynomialDecoder.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97)
    (hb : LoopBudgetU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 98 () curM cur (rest0.length - len.toNat) 97 curPhys curSlots) :
    Reaches onExit (pl.atomAddr mergePolyDecoderAtom.id + 0x178#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 160#64) (deps.stackNeedU 0 5424 - 160) ∗
        ptsToUninit (rb0.sp - 160#64) 8 ∗ ptsToUninit ((rb0.sp - 160#64) + 8#64) 24 ∗
        ptsToUninit ((rb0.sp - 160#64) + 32#64) 48 ∗ SavedFrame160X25 (rb0.sp - 160#64) rb0 ∗
        PolyDecFlexOwn (mode == .canon) block msgPtr curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (pdPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have ⟨hsp_al, _, hb_sc24, _, herr48, _, herr10⟩ := spFrame160_bounds hsp0 hsp_bound
  have hv190 := veneerAt_of_all hven (off := 0x190); have hv1ac := veneerAt_of_all hven (off := 0x1ac)
  have hv338 := veneerAt_of_all hven (off := 0x338); have hmax_lt := deps.h_maxWireLen_lt
  have hstk := deps.baseCalleeStack_bounds; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds; have htr_wt := hwt_tr8.symm
  have hneed_bm := stackNeedU_bytes_le deps 0 5424 160 (by decide) (by decide)
  have hneed_gr := stackNeedU_growVec_le deps 0 5424 160 (by decide) (by decide)
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 160#64, x0 := keyVal &&& 7#64, x19 := bufPtrPtr, x20 := msgPtr,
        x21 := slicePtr, x22 := BitVec.ofNat 64 (rest0.length - len.toNat),
        x23 := 1#64, x24 := 24#64 } := by
    cases rb; subst hrb_sp hx0 hx19 hx20 hx21 hx22 hx23 hx24; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x17c; sym_branch hwt_ne2
  · have hwt_ne : wt_f ≠ .lengthDelimited := fun heq =>
      (by simpa using hwt_ne2 : keyVal &&& 7#64 ≠ 2#64) (beq_iff_eq.mp (hwt2.mpr heq))
    have hmf : PolynomialDecoder.mergeField curM 3#32 wt_f rest 97 =
        .error (.unexpectedWireType .lengthDelimited wt_f) := by
      simp only [PolynomialDecoder.mergeField, show (3#32 == 1#32) = false from rfl,
        show (3#32 == 2#32) = false from rfl, show (3#32 == 3#32) = true from rfl,
        Bool.false_eq_true, ↓reduceIte, mergeRepeatedBytes_ne curM.pts rest hwt_ne, Bind.bind, Except.bind]
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ :=
      loopU_err_of_field protoPrefixStep_polynomialDecoder_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq hb
    subst hlin; have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
    sym_steps to 0x338; simp only [BitVec.add_assoc]
    sep_rw [Entails.of_eq (join_pts_8_1_1 ((rb0.sp - 160#64) + 32#64) 0x8000000000000006#64
      ((keyVal &&& 7#64).truncate 8) 2#8 herr10)]
    obtain ⟨hl48, hl8, hkind⟩ :=
      nonown_init_append 0x8000000000000006#64 [(keyVal &&& 7#64).truncate 8, 2#8] 6 (by simp)
    have hp_f : prostErrStepPhys ≤ curPhys := by omega
    have hs_f : prostErrStepSlots ≤ curSlots := by omega
    have hneed_le : 32 + deps.allocStack ≤ deps.stackNeedU 0 5424 - 160 := by
      dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
    sym_call (err_from_uninit_u_ok deps rfl ((rb0.sp - 160#64) + 32#64)
      (leBytes64 0x8000000000000006#64 ++ [(keyVal &&& 7#64).truncate 8, 2#8]) 0 curPhys curSlots)
    sym_steps to 0x380; sym_bind_regs rb380
    sep_rw [polyDecFlexOwn_to_own false block msgPtr curM]
    refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
      (pd_err380 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
        .lengthDelimited curM rb_ret.x0 (curPhys - prostErrStepPhys) (curSlots - prostErrStepSlots)
        e rb0 rb380 hcode hven hmm hsp0 hsp_bound rfl rfl (hcs_dv.of_sym_call rb380 ‹_›)
        (by omega) (by omega) (by omega) (by omega)))
  · have ⟨hbg_p, hbg_s, hpts16_can, hbm_can⟩ :
        bytesCostP mode deps.bytesPhys wt_f rest + growVecCostP mode deps.growVecPhys curM.pts.length ≤ curPhys ∧
        bytesCostS mode deps.bytesSlots wt_f rest + growVecCostS mode deps.growVecSlots curM.pts.length ≤ curSlots ∧
        (mode = .canon → curM.pts.length < 16) ∧
        (mode = .canon → (mode == .canon) = true ∧ ∃ newBs cur', mergeBytes wt_f rest = .ok (newBs, cur')) := by
      cases mode with
      | linear =>
        have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
        dsimp only [bytesCostP, bytesCostS, growVecCostP, growVecCostS]
        exact ⟨by omega, by omega, (fun h => nomatch h), (fun h => nomatch h)⟩
      | canon =>
        obtain ⟨_, cp, cs, _, _, hsc, _, hcp, hcs⟩ := loopU_step_canon_info hgt hdk hb
        unfold polyDecStepCanon at hsc
        simp only [show (3#32 == 1#32) = false from rfl, show (3#32 == 2#32) = false from rfl,
          show (3#32 == 4#32) = false from rfl, show (3#32 == 3#32) = true from rfl,
          Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hsc
        by_cases h16 : curM.pts.length < 16
        · rcases hmb : mergeBytes wt_f rest with _ | ⟨newBs, cur'⟩
          · simp [h16, hmb, Except.toOption] at hsc
          · simp only [h16, decide_true, hmb, Except.toOption, Option.isSome_some, Bool.and_self,
              ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsc
            rcases hsc with ⟨_, rfl, rfl⟩
            exact ⟨hcp, hcs, fun _ => h16, fun _ => ⟨rfl, newBs, cur', rfl⟩⟩
        · simp [h16] at hsc
    have hbm_p : bytesCostP mode deps.bytesPhys wt_f rest ≤ curPhys := by omega
    have hbm_s : bytesCostS mode deps.bytesSlots wt_f rest ≤ curSlots := by omega
    sym_steps to 0x190; simp only [BitVec.add_assoc]
    sep_rw [maybeZeroCapByteVec_of_stp_str (mode == .canon) block (rb0.sp - 160#64) hb_sc24]
    sym_call (sub_bytes_merge_u_ok deps (mode == .canon) wt_f ((rb0.sp - 160#64) + 8#64) bufPtrPtr slicePtr dataPtr dq
      [] bs rest curPhys curSlots (by omega) hbm_can)
    rcases hmb : mergeBytes wt_f rest with emb | ⟨newBs, rest'⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
      sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
      have hmf : PolynomialDecoder.mergeField curM 3#32 wt_f rest 97 = .error emb := by
        simp only [PolynomialDecoder.mergeField, show (3#32 == 1#32) = false from rfl,
          show (3#32 == 2#32) = false from rfl, show (3#32 == 3#32) = true from rfl,
          Bool.false_eq_true, ↓reduceIte, mergeRepeatedBytes_err curM.pts hmb, Bind.bind, Except.bind]
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ :=
        loopU_err_of_field protoPrefixStep_polynomialDecoder_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq hb
      subst hlin
      dsimp only [bytesCostP, bytesCostS] at hpa_sub hsa_sub
      sym_branch hcbnz
      · sym_bind_regs rb340
        sep_rw [polyDecFlexOwn_to_own false block msgPtr curM]
        exact Reaches.mono_pre (by sep_perm) (pd_tag3_err340 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
          physAvail slotsAvail rfl curM rb_ret.x0 pa' sa' e rb0 rb340 hcode hven hmm hsp0 hsp_bound
          rfl rfl (hcs_dv.of_sym_call rb340 ‹_›) (by omega) (by omega) (by omega) (by omega))
      · exfalso; exact hbox_ne (by simpa using hcbnz)
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩
      have ⟨hlt_mb, _⟩ := mergeBytes_suffix hmb
      have ⟨hpts_le_cap, hpts_next⟩ := polyDec_pts_bound_step newBs hpts_cur hlt_dv hlt_mb
      have hmf : PolynomialDecoder.mergeField curM 3#32 wt_f rest 97 =
          .ok ({ curM with pts := curM.pts ++ [newBs] }, rest') := by
        simp only [PolynomialDecoder.mergeField, show (3#32 == 1#32) = false from rfl,
          show (3#32 == 2#32) = false from rfl, show (3#32 == 3#32) = true from rfl,
          Bool.false_eq_true, ↓reduceIte, mergeRepeatedBytes_ok curM.pts hmb, Bind.bind, Except.bind]
      have hcost_lin : mode = .linear →
          bytesCostP mode deps.bytesPhys wt_f rest + growVecCostP mode deps.growVecPhys curM.pts.length ≤
            deps.stepPhys * (cur.length - rest'.length) ∧
          bytesCostS mode deps.bytesSlots wt_f rest + growVecCostS mode deps.growVecSlots curM.pts.length ≤
            deps.stepSlots * (cur.length - rest'.length) := by
        intro hlin; subst hlin
        have h1 := Nat.mul_le_mul_left deps.stepPhys (show 1 ≤ cur.length - rest'.length by omega)
        have h2 := Nat.mul_le_mul_left deps.stepSlots (show 1 ≤ cur.length - rest'.length by omega)
        dsimp only [bytesCostP, bytesCostS, growVecCostP, growVecCostS]; omega
      have hcost_can : mode = .canon →
          polyDecStepCanon () curM 3#32 wt_f rest =
            some ((),
              bytesCostP mode deps.bytesPhys wt_f rest + growVecCostP mode deps.growVecPhys curM.pts.length,
              bytesCostS mode deps.bytesSlots wt_f rest + growVecCostS mode deps.growVecSlots curM.pts.length) := by
        intro hcan
        have h16 := hpts16_can hcan
        simp [polyDecStepCanon, h16, hmb, Except.toOption, bytesCostP, bytesCostS,
          growVecCostP, growVecCostS, hcan]
      conv in regsOwn _ => rw [regs_with_x0 hx0_ok]
      sym_open_inv [PolyDecFlexOwn] as ⟨pad, hb40, hpad7⟩
      dsimp only [pbToProtoPolyDecoder]
      sep_rw [maybeExactNestedByteVec_open (mode == .canon) block msgPtr curM.pts]
      sym_open_inv as ⟨cap, bufPtr, hex_cap, hhdr24, hlen_cap, hcap63, hbnz, hal8, hbbnd⟩
      sym_steps to 0x1a4; sym_branch hne_cap
      · have hlt_cap := nestedVec_ne_iff_lt hlen_cap (by simpa using hne_cap)
        simp only [show cap ≠ 0 by omega, ↓reduceIte]
        have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_polynomialDecoder_mergeField hgt hdk hmf
          (costP := bytesCostP mode deps.bytesPhys wt_f rest + growVecCostP mode deps.growVecPhys curM.pts.length)
          (costS := bytesCostS mode deps.bytesSlots wt_f rest + growVecCostS mode deps.growVecSlots curM.pts.length)
          (nextF := ()) (nextPhys := pa') (nextSlots := sa')
          hcost_lin hcost_can (by omega) (by omega) hloop_eq hb
        sym_bind_regs rb1b0
        exact Reaches.mono_pre (by sep_perm) (pd_tag3_push deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
          physAvail slotsAvail rest0 len rb0 hcode hsp0 hsp_bound fuel ih curM newBs rest' pad
          cap pa' sa' bufPtr rb1b0 hb40 hpad7 hlt_cap hcap63 hbnz hal8 hbbnd
          (fun hm => by
            have hm_eq : mode = .canon := by cases mode <;> simp at hm ⊢
            obtain ⟨rfl, _⟩ := hex_cap hm
            have h16 := hpts16_can hm_eq
            exact ⟨(polyCapAt_succ_of_lt h16 hlt_cap).symm, h16⟩)
          (by omega) (by omega) hpts_next rfl rfl rfl rfl rfl rfl rfl rfl
          (hcs_dv.of_sym_call rb1b0 ‹_›) hloop' hb')
      · have hcap_eq := nestedVec_eq_of_not_ne hcap63 hlen_cap (by simpa using hne_cap)
        subst hcap_eq
        rw [nestedVecBody_of_eq]; sym_steps to 0x1ac
        sym_bind_regs rb_pre_gr; have hcs1 := hcs_dv.of_sym_call rb_pre_gr hcs
        have hgp : growVecCostP mode deps.growVecPhys curM.pts.length ≤ pa' := by omega
        have hgs : growVecCostS mode deps.growVecSlots curM.pts.length ≤ sa' := by omega
        have hcan_grow : mode = .canon → curM.pts.length = 0 ∨ curM.pts.length = 4 ∨ curM.pts.length = 8 := by
          intro hm
          obtain ⟨hce, _⟩ := hex_cap (by simp [hm])
          exact (polyCapAt_eq_self_iff (hpts16_can hm)).mp hce
        sym_call (deps.grow_vec_ok msgPtr bufPtr curM.pts pa' sa' hpts_le_cap hgrow_min hcan_grow)
        sym_open_inv as ⟨newPtr, pa2, sa2, hlt_cap, hnew63, hnnz, hnal8, hnbnd, hpa2, hsa2⟩
        have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_polynomialDecoder_mergeField hgt hdk hmf
          (costP := bytesCostP mode deps.bytesPhys wt_f rest + growVecCostP mode deps.growVecPhys curM.pts.length)
          (costS := bytesCostS mode deps.bytesSlots wt_f rest + growVecCostS mode deps.growVecSlots curM.pts.length)
          (nextF := ()) (nextPhys := pa2) (nextSlots := sa2)
          hcost_lin hcost_can (by omega) (by omega) hloop_eq hb
        sym_bind_regs rb1b0
        exact Reaches.mono_pre (by sep_perm) (pd_tag3_push deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
          physAvail slotsAvail rest0 len rb0 hcode hsp0 hsp_bound fuel ih curM newBs rest' pad
          (rawVecGrowOneCap curM.pts.length) pa2 sa2 newPtr rb1b0 hb40 hpad7 hlt_cap hnew63 hnnz hnal8 hnbnd
          (fun hm => by
            have hm_eq : mode = .canon := by cases mode <;> simp at hm ⊢
            exact ⟨polyCapAt_succ_of_eq (hcan_grow hm_eq), hpts16_can hm_eq⟩)
          (by omega) (by omega) hpts_next rfl rfl rfl rfl rfl rfl rfl rfl
          (hcs1.of_sym_call rb1b0 hcs) hloop' hb')

set_option linter.unusedSectionVars false in
private theorem pd_skip (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs)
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
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (ht1 : (keyVal.truncate 32) >>> 3 ≠ 1#32) (ht2 : (keyVal.truncate 32) >>> 3 ≠ 2#32)
    (ht3 : (keyVal.truncate 32) >>> 3 ≠ 3#32) (ht4 : (keyVal.truncate 32) >>> 3 ≠ 4#32)
    (hdk : decodeKey cur = .ok (((keyVal.truncate 32) >>> 3, wt_f), rest))
    (hrb_sp : rb.sp = rb0.sp - 160#64) (hx0 : rb.x0 = keyVal &&& 7#64)
    (hx1 : rb.x1 = BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal.truncate 32) >>> 3)))
    (hx19 : rb.x19 = bufPtrPtr) (hx20 : rb.x20 = msgPtr) (hx21 : rb.x21 = slicePtr)
    (hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat))
    (hx23 : rb.x23 = 1#64) (hx24 : rb.x24 = 24#64) (hcs_dv : CsAboveX25 rb0 rb)
    (hloop_eq : mergeLoopBin PolynomialDecoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
      mergeLoopBin PolynomialDecoder.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97)
    (hb : LoopBudgetU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 98 () curM cur (rest0.length - len.toNat) 97 curPhys curSlots) :
    Reaches onExit (pl.atomAddr mergePolyDecoderAtom.id + 0x140#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 160#64) (deps.stackNeedU 0 5424 - 160) ∗
        ptsToUninit (rb0.sp - 160#64) 8 ∗ ptsToUninit ((rb0.sp - 160#64) + 8#64) 24 ∗
        ptsToUninit ((rb0.sp - 160#64) + 32#64) 48 ∗ SavedFrame160X25 (rb0.sp - 160#64) rb0 ∗
        PolyDecFlexOwn (mode == .canon) block msgPtr curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (pdPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have hlin := loopU_step_not_canon hgt hdk (by simp [polyDecStepCanon, ht1, ht2, ht3, ht4]) hb
  subst hlin
  have hv148 := veneerAt_of_all hven (off := 0x148); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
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
  sym_steps to 0x148
  sym_call (sub_skip_field_u_ok deps rfl wt_f ((keyVal.truncate 32) >>> 3) 97 bufPtrPtr slicePtr dataPtr dq
    bs rest curPhys curSlots (by omega))
  rcases hsk : skipField wt_f ((keyVal.truncate 32) >>> 3) rest 97 with esk | rest'
  · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
    sep_rw [prostDecodeErrOwn_mono block rb_ret.x0 (by decide : 0 ≤ 1)]
    have hmf : PolynomialDecoder.mergeField curM ((keyVal.truncate 32) >>> 3) wt_f rest 97 = .error esk := by
      simp only [PolynomialDecoder.mergeField, beq_iff_eq, ht1, ht2, ht3, ht4, ↓reduceIte,
        Bind.bind, Except.bind, hsk]
    obtain ⟨_, e, hmm, hbp_err, hbs_err⟩ :=
      loopU_err_of_field protoPrefixStep_polynomialDecoder_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq hb
    sym_steps to 0x150; sym_branch hcbz
    · exfalso; exact hbox_ne (by simpa using hcbz)
    · sym_steps to 0x7c; sym_bind_regs rb7c
      sep_rw [polyDecFlexOwn_to_own false block msgPtr curM]
      exact Reaches.mono_pre (by sep_perm) (pd_err7c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
        physAvail slotsAvail rfl .lengthDelimited curM pa' sa' e rb0 rb7c hcode hmm hsp0 hsp_bound
        rfl (hcs_dv.of_sym_call rb7c ‹_›) (by omega) (by omega))
  · dsimp only; sym_open_inv as ⟨hx0_sk⟩; have ⟨hle_sk, _⟩ := skipField_suffix hsk
    have hmf : PolynomialDecoder.mergeField curM ((keyVal.truncate 32) >>> 3) wt_f rest 97 = .ok (curM, rest') := by
      simp only [PolynomialDecoder.mergeField, beq_iff_eq, ht1, ht2, ht3, ht4, ↓reduceIte,
        Bind.bind, Except.bind, hsk]
    have ⟨hloop', hb'⟩ := loopU_ok_of_field (mode := .linear) protoPrefixStep_polynomialDecoder_mergeField hgt hdk hmf
      (costP := 0) (costS := 0) (nextF := ()) (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
      (fun h => nomatch h) (Nat.sub_le _ _) (Nat.sub_le _ _) hloop_eq hb
    conv in regsOwn _ => rw [regs_with_x0 hx0_sk]
    sym_steps to 0xa4; sym_bind_regs rbNext
    exact Reaches.mono_pre (by sep_perm) (ih curM rest' curPhys curSlots rbNext
      (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl
      (hcs_dv.of_sym_call rbNext ‹_›) hloop' hb')

set_option linter.unusedSectionVars false in
private theorem pd_dispatch (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl)
    (hven : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs)
    (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 160 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.maxWireLen) (hdv0 : decodeVarint bs = .ok (len, rest0))
    (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
    (fuel : Nat) (ih : PdIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : PolynomialDecoder) (cur rest : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType)
    (curPhys curSlots : Nat) (rb : MachineRegs)
    (hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1) (hcur_le : cur.length ≤ rest0.length)
    (hpts_cur : curM.pts.length + cur.length ≤ deps.maxVecCap)
    (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hwt0 : ((keyVal &&& 7#64) == 0#64) = true ↔ wt_f = .varint)
    (hwt2 : ((keyVal &&& 7#64) == 2#64) = true ↔ wt_f = .lengthDelimited)
    (hdk : decodeKey cur = .ok (((keyVal.truncate 32) >>> 3, wt_f), rest))
    (hrb_sp : rb.sp = rb0.sp - 160#64) (hx0 : rb.x0 = keyVal &&& 7#64)
    (hx1 : rb.x1 = BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal.truncate 32) >>> 3)))
    (hx19 : rb.x19 = bufPtrPtr) (hx20 : rb.x20 = msgPtr) (hx21 : rb.x21 = slicePtr)
    (hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat))
    (hx23 : rb.x23 = 1#64) (hx24 : rb.x24 = 24#64) (hcs_dv : CsAboveX25 rb0 rb)
    (hloop_eq : mergeLoopBin PolynomialDecoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
      mergeLoopBin PolynomialDecoder.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97)
    (hb : LoopBudgetU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 98 () curM cur (rest0.length - len.toNat) 97 curPhys curSlots) :
    Reaches onExit (pl.atomAddr mergePolyDecoderAtom.id + 0xd8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 160#64) (deps.stackNeedU 0 5424 - 160) ∗
        ptsToUninit (rb0.sp - 160#64) 8 ∗ ptsToUninit ((rb0.sp - 160#64) + 8#64) 24 ∗
        ptsToUninit ((rb0.sp - 160#64) + 32#64) 48 ∗ SavedFrame160X25 (rb0.sp - 160#64) rb0 ∗
        PolyDecFlexOwn (mode == .canon) block msgPtr curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (pdPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 160#64, x0 := keyVal &&& 7#64,
        x1 := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal.truncate 32) >>> 3)),
        x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
        x22 := BitVec.ofNat 64 (rest0.length - len.toNat),
        x23 := 1#64, x24 := 24#64 } := by
    cases rb; subst hrb_sp hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0xdc; sym_branch hgt2
  · have ht1_ne : (keyVal.truncate 32) >>> 3 ≠ 1#32 := by
      intro h; simp only [w_lsr3_trunc_eq, h] at hgt2; revert hgt2; decide
    have ht2_ne : (keyVal.truncate 32) >>> 3 ≠ 2#32 := by
      intro h; simp only [w_lsr3_trunc_eq, h] at hgt2; revert hgt2; decide
    sym_steps to 0x114; sym_branch htag3
    · have ht3 : (keyVal.truncate 32) >>> 3 = 3#32 := by rw [← w_lsr3_eq]; simpa using htag3
      rw [ht3] at hdk; sym_bind_regs rb178
      exact Reaches.mono_pre (by sep_perm) (pd_tag3 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
        physAvail slotsAvail rest0 len rb0 hcode hven hgrow_min hsp0 hsp_bound hbs_max hdv0 hr0_le hlen_le
        fuel ih curM cur rest keyVal wt_f curPhys curSlots rb178 hfuel hcur_le hpts_cur hgt hlt_dv
        hwt_tr8 hwt2 hdk rfl rfl rfl rfl rfl rfl rfl rfl (hcs_dv.of_step rb178) hloop_eq hb)
    · have ht3_ne : (keyVal.truncate 32) >>> 3 ≠ 3#32 := by rw [← w_lsr3_eq]; simpa using htag3
      sym_steps to 0x11c; sym_branch htag4_ne
      · have ht4_ne : (keyVal.truncate 32) >>> 3 ≠ 4#32 := by rw [← w_lsr3_eq]; simpa using htag4_ne
        sym_bind_regs rb140
        exact Reaches.mono_pre (by sep_perm) (pd_skip deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
          physAvail slotsAvail rest0 len rb0 hcode hven hsp0 hsp_bound hbs_max hdv0 hr0_le hlen_le
          fuel ih curM cur rest keyVal wt_f curPhys curSlots rb140 hfuel hcur_le hpts_cur hgt hlt_dv
          hwt_tr8 ht1_ne ht2_ne ht3_ne ht4_ne hdk rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (hcs_dv.of_step rb140) hloop_eq hb)
      · have ht4 : (keyVal.truncate 32) >>> 3 = 4#32 := by rw [← w_lsr3_eq]; simpa using htag4_ne
        rw [ht4] at hdk; sym_bind_regs rb120
        exact Reaches.mono_pre (by sep_perm) (pd_tag4 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
          physAvail slotsAvail rest0 len rb0 hcode hven hsp0 hsp_bound hbs_max hdv0 hr0_le hlen_le
          fuel ih curM cur rest keyVal wt_f curPhys curSlots rb120 hfuel hcur_le hpts_cur hgt hlt_dv
          hwt0 hdk rfl rfl rfl rfl rfl rfl rfl rfl (hcs_dv.of_step rb120) hloop_eq hb)
  · have ht3_ne : (keyVal.truncate 32) >>> 3 ≠ 3#32 := by
      intro h; simp only [w_lsr3_trunc_eq, h] at hgt2; revert hgt2; decide
    have ht4_ne : (keyVal.truncate 32) >>> 3 ≠ 4#32 := by
      intro h; simp only [w_lsr3_trunc_eq, h] at hgt2; revert hgt2; decide
    sym_steps to 0xe4; sym_branch htag1
    · have ht1 : (keyVal.truncate 32) >>> 3 = 1#32 := by rw [← w_lsr3_eq]; simpa using htag1
      rw [ht1] at hdk; sym_bind_regs rb158
      exact Reaches.mono_pre (by sep_perm) (pd_tag1 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
        physAvail slotsAvail rest0 len rb0 hcode hven hsp0 hsp_bound hbs_max hdv0 hr0_le hlen_le
        fuel ih curM cur rest keyVal wt_f curPhys curSlots rb158 hfuel hcur_le hpts_cur hgt hlt_dv
        hwt0 hdk rfl rfl rfl rfl rfl rfl rfl rfl (hcs_dv.of_step rb158) hloop_eq hb)
    · have ht1_ne : (keyVal.truncate 32) >>> 3 ≠ 1#32 := by rw [← w_lsr3_eq]; simpa using htag1
      sym_steps to 0xec; sym_branch htag2_ne
      · have ht2_ne : (keyVal.truncate 32) >>> 3 ≠ 2#32 := by rw [← w_lsr3_eq]; simpa using htag2_ne
        sym_bind_regs rb140
        exact Reaches.mono_pre (by sep_perm) (pd_skip deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
          physAvail slotsAvail rest0 len rb0 hcode hven hsp0 hsp_bound hbs_max hdv0 hr0_le hlen_le
          fuel ih curM cur rest keyVal wt_f curPhys curSlots rb140 hfuel hcur_le hpts_cur hgt hlt_dv
          hwt_tr8 ht1_ne ht2_ne ht3_ne ht4_ne hdk rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (hcs_dv.of_step rb140) hloop_eq hb)
      · have ht2 : (keyVal.truncate 32) >>> 3 = 2#32 := by rw [← w_lsr3_eq]; simpa using htag2_ne
        rw [ht2] at hdk; sym_bind_regs rbf0
        exact Reaches.mono_pre (by sep_perm) (pd_tag2 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
          physAvail slotsAvail rest0 len rb0 hcode hven hsp0 hsp_bound hbs_max hdv0 hr0_le hlen_le
          fuel ih curM cur rest keyVal wt_f curPhys curSlots rbf0 hfuel hcur_le hpts_cur hgt hlt_dv
          hwt0 hdk rfl rfl rfl rfl rfl rfl rfl rfl (hcs_dv.of_step rbf0) hloop_eq hb)

set_option linter.unusedSectionVars false in
private theorem pd_loop (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl)
    (hven : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs)
    (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 160 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.maxWireLen) (hdv0 : decodeVarint bs = .ok (len, rest0))
    (hr0_sub : rest0 = bs.drop (bs.length - rest0.length)) (hr0_le : rest0.length ≤ bs.length)
    (hlen_le : len.toNat ≤ rest0.length) (fuel : Nat) :
    PdIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel := by
  refine Nat.strongRecOn fuel (fun fuel ih_strong curM cur curPhys curSlots rb
    hfuel hcur_le hpts_cur hrb_sp hx19 hx20 hx21 hx22 hx23 hx24 hcs0 hloop_eq hb => ?_)
  have hmax_lt := deps.h_maxWireLen_lt
  have ⟨hsp_al, _, _, _, _, herr16, _⟩ := spFrame160_bounds hsp0 hsp_bound
  have hvb4 := veneerAt_of_all hven (off := 0xb4)
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hcur_lt64 : cur.length < 2 ^ 64 := by omega
  have hlim_lt64 : rest0.length - len.toNat < 2 ^ 64 := by omega
  sym_open_inv [ProstSubCursorOwn, ProstBufCursorOwn]
  conv in regsOwn _ => rw [regs_x24_norm hrb_sp hx19 hx20 hx21 hx22 hx23 hx24]
  sym_steps to 0xac; sep_rw [refold_sub_cursor bufPtrPtr slicePtr dataPtr bs cur ⟨‹_›, ‹_›, ‹_›⟩ ⟨‹_›, ‹_›, ‹_›⟩]
  sym_branch hls
  · sym_branch hne
    · have hle_lim : cur.length ≤ rest0.length - len.toNat := by simpa [ofNat_le_iff hcur_lt64 hlim_lt64] using hls
      have hne_lim : cur.length ≠ rest0.length - len.toNat := by simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using hne
      obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ :=
        loopU_err_of_eof protoPrefixStep_polynomialDecoder_mergeField hdv0 hlen_le hle_lim hne_lim hloop_eq hb
      sym_steps to 0x74; simp only [BitVec.add_assoc]
      sep_rw [Entails.of_eq (uninit_8_eq ((rb0.sp - 160#64) + 32#64) 0x8000000000000008#64)]; sym_bind_regs rb74
      sep_rw [polyDecFlexOwn_to_own (mode == .canon) block msgPtr curM]
      refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
        (pd_err74 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail hlin .lengthDelimited curM
          (leBytes64 0x8000000000000008#64) curPhys curSlots e rb0 rb74 hcode hven hmm hsp0 hsp_bound
          rfl rfl (hcs0.of_step rb74) (nonown_init_8 0x8000000000000008#64 8)
          (by omega) (by omega) (by omega) (by omega)))
    · have heq_lim : cur.length = rest0.length - len.toNat := by simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using hne
      have ⟨hmm, hpa_ok, hsa_ok⟩ :=
        loopU_exit_ok protoPrefixStep_polynomialDecoder_mergeField hdv0 hlen_le heq_lim hloop_eq hb
      sep_rw [prostSubCursorOwn_finish_ok bufPtrPtr slicePtr dataPtr bs rest0 cur len.toNat hr0_sub hr0_le hlen_le heq_lim]
      sym_open_inv as ⟨_⟩; unfold pdPost prostMessageMergeUnifiedSpec; rw [hmm]
      sep_rw [polyDecFlexOwn_to_own (mode == .canon) block msgPtr curM]
      rcases hcs0 with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
      sep_rw [Entails.of_eq (uninit80_join (rb0.sp - 160#64))]
      dsimp only [SavedFrame160X25]; sym_steps; sym_stack_free; sym_ret
      refine Entails.trans ?_ (bupd_mono (sepExists_intro _ curPhys))
      refine Entails.trans ?_ (bupd_mono (sepExists_intro _ curSlots))
      have hp := And.intro (rfl : 0#64 = 0#64) (And.intro hpa_ok hsa_ok); sep_frame
  · have hgt : rest0.length - len.toNat < cur.length := by
      have : ¬ (cur.length ≤ rest0.length - len.toNat) := by
        simpa [ofNat_le_iff hcur_lt64 hlim_lt64, ofNat_lt_iff hlim_lt64 hcur_lt64] using hls
      omega
    have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps hgt hb
    have hneed_dv := stackNeedU_varint_le deps 0 5424 160 (by decide) (by decide)
    sym_steps to 0xb4
    sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs cur curPhys curSlots (by omega)
      (loopBudgetU_decode_varint_ok_or_lin hgt hb))
    rcases hdv_k : decodeVarint cur with edv | ⟨keyVal, rest⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
      sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 1)]
      obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ := loopU_err_of_dk protoPrefixStep_polynomialDecoder_mergeField hdv0 hlen_le hgt
        (by simp [decodeKey, hdv_k, Bind.bind, Except.bind, Except.toOption]) hloop_eq hb
      conv in regsOwn _ => rw [regs_with_x0 hx0_ret]
      sym_steps to 0x7c; sym_bind_regs rb7c
      sep_rw [polyDecFlexOwn_to_own (mode == .canon) block msgPtr curM]
      exact Reaches.mono_pre (by sep_perm) (pd_err7c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
        physAvail slotsAvail hlin .lengthDelimited curM pa' sa' e rb0 rb7c hcode hmm hsp0 hsp_bound
        rfl (hcs0.of_sym_call rb7c hcs) (by omega) (by omega))
    · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩; have hlt_dv := decodeVarint_length_lt hdv_k
      conv in regsOwn _ => rw [regs_with_x0_x1 hx0_ret hx1_ret]
      sym_steps to 0xc0; sym_branch hhi32
      · obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ := loopU_err_of_dk protoPrefixStep_polynomialDecoder_mergeField hdv0 hlen_le hgt
          (decodeKey_err_of_hi32 hdv_k (by simpa using hhi32)) hloop_eq hb
        sym_steps to 0x74; simp only [BitVec.add_assoc]
        sep_rw [Entails.of_eq (join_pts_8_8 ((rb0.sp - 160#64) + 32#64) 0x8000000000000004#64 keyVal herr16),
                Entails.of_eq (uninit_8_8_eq ((rb0.sp - 160#64) + 32#64) 0x8000000000000004#64 keyVal)]
        sym_bind_regs rb74
        sep_rw [polyDecFlexOwn_to_own (mode == .canon) block msgPtr curM]
        refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
          (pd_err74 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail hlin .lengthDelimited curM
            (leBytes64 0x8000000000000004#64 ++ leBytes64 keyVal) curPhys curSlots e rb0 rb74 hcode hven hmm hsp0 hsp_bound
            rfl rfl (hcs0.of_sym_call rb74 hcs)
            (nonown_init_append 0x8000000000000004#64 (leBytes64 keyVal) 4 (by rw [length_leBytes64]; decide))
            (by omega) (by omega) (by omega) (by omega)))
      · have hhi_eq : keyVal >>> 32 = 0#64 := by simpa using hhi32
        sym_steps to 0xcc; sym_branch hwt6
        · obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ := loopU_err_of_dk protoPrefixStep_polynomialDecoder_mergeField hdv0 hlen_le hgt
            (decodeKey_err_of_wt_ge6 hdv_k hhi_eq (wt_not_lt6 (by simpa using hwt6))) hloop_eq hb
          sym_steps to 0x74; simp only [BitVec.add_assoc]
          sep_rw [Entails.of_eq (join_pts_8_8 ((rb0.sp - 160#64) + 32#64) 0x8000000000000003#64 (keyVal &&& 7#64) herr16),
                  Entails.of_eq (uninit_8_8_eq ((rb0.sp - 160#64) + 32#64) 0x8000000000000003#64 (keyVal &&& 7#64))]
          sym_bind_regs rb74
          sep_rw [polyDecFlexOwn_to_own (mode == .canon) block msgPtr curM]
          refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
            (pd_err74 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail hlin .lengthDelimited curM
              (leBytes64 0x8000000000000003#64 ++ leBytes64 (keyVal &&& 7#64)) curPhys curSlots e rb0 rb74 hcode hven hmm hsp0 hsp_bound
              rfl rfl (hcs0.of_sym_call rb74 hcs)
              (nonown_init_append 0x8000000000000003#64 (leBytes64 (keyVal &&& 7#64)) 3 (by rw [length_leBytes64]; decide))
              (by omega) (by omega) (by omega) (by omega)))
        · have hwt_lt : (keyVal &&& 7#64).toNat < 6 := wt_lt6 (by simpa using hwt6)
          sym_steps to 0xd4; sym_branch htag0
          · have ht0 : (keyVal.truncate 32) >>> 3 = 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
            obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ := loopU_err_of_dk protoPrefixStep_polynomialDecoder_mergeField hdv0 hlen_le hgt
              (decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt ht0) hloop_eq hb
            sym_steps to 0x74; simp only [BitVec.add_assoc]
            sep_rw [Entails.of_eq (uninit_8_eq ((rb0.sp - 160#64) + 32#64) 0x8000000000000005#64)]
            sym_bind_regs rb74
            sep_rw [polyDecFlexOwn_to_own (mode == .canon) block msgPtr curM]
            refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
              (pd_err74 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail hlin .lengthDelimited curM
                (leBytes64 0x8000000000000005#64) curPhys curSlots e rb0 rb74 hcode hven hmm hsp0 hsp_bound
                rfl rfl (hcs0.of_sym_call rb74 hcs) (nonown_init_8 0x8000000000000005#64 5)
                (by omega) (by omega) (by omega) (by omega)))
          · have htag_ne0 : (keyVal.truncate 32) >>> 3 ≠ 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
            obtain ⟨wt_f, hwt_tr8, hwt0, hwt2, hdk⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
            sym_bind_regs rbd8
            exact Reaches.mono_pre (by sep_perm)
              (pd_dispatch deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
                rest0 len rb0 hcode hven hgrow_min hsp0 hsp_bound hbs_max hdv0 hr0_le hlen_le (fuel - 1)
                (fun m' c' p' s' r' hf => ih_strong (fuel - 1) (by omega) m' c' p' s' r' hf)
                curM cur rest keyVal wt_f curPhys curSlots rbd8 (by omega) hcur_le hpts_cur hgt hlt_dv
                hwt_tr8 hwt0 hwt2 hdk rfl rfl rfl rfl rfl rfl rfl rfl rfl
                (hcs0.of_sym_call rbd8 hcs) hloop_eq hb)

/-- Unified `0-sorry` `AbiCallOk` contract for `prost::encoding::message::merge<PolynomialDecoder>`
(`depth = 98`, `maxStack = 1`) over both `.linear` (`MallocngIface`) and `.canon` (`DeserHeap0`). -/
theorem merge_polynomial_decoder_unified_atom_ok (wt : WireType)
    (hbs_max : bs.length ≤ deps.maxWireLen)
    (hpts_max : msg.pts.length + bs.length ≤ deps.maxVecCap)
    (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
    (hcan : mode = .canon → (mergeMsgCanon PolynomialDecoder.mergeField polyDecStepCanon wt () msg bs 98).isSome = true)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl)
    (hven : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergePolyDecoderAtom.id) ctx
      (prostMessageMergeUnifiedSpec (fun b p _ d => PolyDecFlexOwn (mode == .canon) b p d)
        PolynomialDecoderPBOwn PolynomialDecoder.mergeField
        heap block wt 98 1 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (msgPhysNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98)
        (msgSlotsNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98)
        (deps.stackNeedU 0 5424)) := by
  have hv34 := veneerAt_of_all hven (off := 0x34)
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [prostMessageMergeUnifiedSpec]
  sym_open_inv as ⟨hx0_wt, hx1_msg, hx2_buf, _hdepth, hbs_lt62, hphys, hslots⟩
  have hrb0 : rb0 =
      { rb0 with
        x1 := msgPtr, x2 := bufPtrPtr } := by cases rb0; subst hx1_msg hx2_buf; rfl
  have hneed160 := stackNeedU_frame_le deps 0 5424 160 (by decide) (by decide)
  conv in regsOwn _ => rw [hrb0]
  sym_stack_alloc 160
  have ⟨hsp_al, _, _, _, _, _, herr10⟩ := spFrame160_bounds hsp0 hsp_bound
  sym_steps to 0x24; simp only [BitVec.add_assoc]
  sep_rw [Entails.of_eq (uninit80_split (rb0.sp - 160#64))]
  sym_branch hwt_ne2
  · have hwt_ne := wt_ne2_of_branch hx0_wt hwt_ne2
    have hlin := entry_err_wt_is_linear hwt_ne hcan; subst hlin
    have hmm : mergeMessage PolynomialDecoder.mergeField wt msg bs 98 =
        .error (.unexpectedWireType .lengthDelimited wt) := by
      simp [mergeMessage, checkWireType, Bind.bind, Except.bind, Ne.symm hwt_ne]
    unfold msgPhysNeedU mergePhysNeed at hphys; rw [hmm] at hphys; dsimp only at hphys
    unfold msgSlotsNeedU mergeSlotsNeed mergePhysNeed at hslots; rw [hmm] at hslots; dsimp only at hslots
    sym_steps to 0x74; simp only [BitVec.add_assoc]
    sep_rw [Entails.of_eq (join_pts_8_1_1 ((rb0.sp - 160#64) + 32#64) 0x8000000000000006#64
              (rb0.x0.truncate 8) 2#8 herr10),
            Entails.of_eq (uninit_9_1_eq ((rb0.sp - 160#64) + 32#64) 0x8000000000000006#64
              (rb0.x0.truncate 8) 2#8)]
    sym_bind_regs rb74
    sep_rw [polyDecFlexOwn_to_own false block msgPtr msg]
    refine reaches_forget_buf_cursor (by sep_frame; exact Entails.rfl)
      (Reaches.mono_pre (by dsimp only [SavedFrame160X25]; sep_perm)
        (pd_err74 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl wt msg
          (leBytes64 0x8000000000000006#64 ++ [rb0.x0.truncate 8, 2#8]) physAvail slotsAvail _ rb0 rb74
          hcode hven hmm hsp0 hsp_bound rfl rfl ((CsAboveX25.refl rb0).of_step rb74)
          (nonown_init_append 0x8000000000000006#64 [rb0.x0.truncate 8, 2#8] 6 (by simp))
          (by omega) (by omega)
          (by unfold msgPhysNeedU mergePhysNeed; rw [hmm]; dsimp only; omega)
          (by unfold msgSlotsNeedU mergeSlotsNeed mergePhysNeed; rw [hmm]; dsimp only; omega)))
  · have hwt2 := wt_eq2_of_branch hx0_wt hwt_ne2; subst hwt2
    sep_rw [prostSubCursorOwn_init bufPtrPtr slicePtr dataPtr bs]; sym_steps to 0x34
    have ⟨hp_dv0, hs_dv0⟩ := need_ge_varint_u deps (by decide : 1 ≤ 1) hphys hslots
    have hneed_dv0 := stackNeedU_varint_le deps 0 5424 160 (by decide) (by decide)
    sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs bs physAvail slotsAvail hbs_max
      (entry_dv_ok_or_lin hcan))
    rcases hdv0 : decodeVarint bs with edv | ⟨len, rest0⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
      have hlin := entry_err_dv_is_linear hdv0 hcan; subst hlin
      sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 1)]
      have hmm : mergeMessage PolynomialDecoder.mergeField .lengthDelimited msg bs 98 = .error edv := by
        simp [mergeMessage, checkWireType, Bind.bind, Except.bind, hdv0]
      unfold msgPhysNeedU mergePhysNeed at hphys; rw [hmm] at hphys; dsimp only at hphys
      unfold msgSlotsNeedU mergeSlotsNeed mergePhysNeed at hslots; rw [hmm] at hslots; dsimp only at hslots
      conv in regsOwn _ => rw [regs_with_x0 hx0_ret]
      sym_steps to 0x7c; sym_bind_regs rb7c
      sep_rw [polyDecFlexOwn_to_own false block msgPtr msg]
      exact Reaches.mono_pre (by dsimp only [SavedFrame160X25, rb7c]; sep_perm)
        (pd_err7c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
          .lengthDelimited msg pa' sa' edv rb0 rb7c hcode hmm hsp0 hsp_bound rfl
          ((CsAboveX25.refl rb0).of_sym_call rb7c hcs)
          (by unfold msgPhysNeedU mergePhysNeed; rw [hmm]; dsimp only; omega)
          (by unfold msgSlotsNeedU mergeSlotsNeed mergePhysNeed; rw [hmm]; dsimp only; omega))
    · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩; have ⟨hlt0, hr0_sub⟩ := decodeVarint_suffix hdv0
      have hr0_lt64 : rest0.length < 2 ^ 64 := by omega
      sym_open_inv [ProstSubCursorOwn, ProstBufCursorOwn]
      conv in regsOwn _ => rw [regs_with_x0_x1 hx0_ret hx1_ret]
      sym_steps to 0x48; sep_rw [refold_sub_cursor bufPtrPtr slicePtr dataPtr bs rest0 ⟨‹_›, ‹_›, ‹_›⟩ ⟨‹_›, ‹_›, ‹_›⟩]
      sym_branch hhs
      · have hlen_le : len.toNat ≤ rest0.length := (subs_hs_iff_le hr0_lt64).mp (by simpa using hhs)
        have hb0 := loopBudgetU_init protoPrefixStep_polynomialDecoder_mergeField hdv0 hlen_le hcan hphys hslots
        sym_steps to 0xa4; sym_bind_regs rba4
        exact Reaches.mono_pre (by dsimp only [SavedFrame160X25]; sep_perm)
          (pd_loop deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len
            rb0 hcode hven hgrow_min hsp0 hsp_bound hbs_max hdv0 hr0_sub (Nat.le_of_lt hlt0) hlen_le
            (rest0.length - (rest0.length - len.toNat)) msg rest0 physAvail slotsAvail rba4
            (Nat.le_refl _) (Nat.le_refl _) (by omega) rfl rfl rfl rfl (sub_len_bv_u hr0_lt64 hlen_le)
            rfl rfl ((CsAboveX25.refl rb0).of_sym_call rba4 hcs) rfl hb0)
      · have hlt_len : rest0.length < len.toNat := by
          have : ¬ (len.toNat ≤ rest0.length) := fun hle => by
            have := (subs_hs_iff_le hr0_lt64).mpr hle; simp [this] at hhs
          omega
        have hlin := entry_err_len_is_linear hdv0 hlt_len hcan; subst hlin
        obtain ⟨e, hmm⟩ := mergeMessage_of_bin_none protoPrefixStep_polynomialDecoder_mergeField
          (show mergeMessageBin PolynomialDecoder.mergeField .lengthDelimited msg bs 97 = none by
            unfold mergeMessageBin; simp [hdv0, Except.toOption, hlt_len])
        unfold msgPhysNeedU mergePhysNeed at hphys; rw [hmm] at hphys; dsimp only at hphys
        unfold msgSlotsNeedU mergeSlotsNeed mergePhysNeed at hslots; rw [hmm] at hslots; dsimp only at hslots
        sym_steps to 0x74; simp only [BitVec.add_assoc]
        sep_rw [Entails.of_eq (uninit_8_eq ((rb0.sp - 160#64) + 32#64) 0x8000000000000007#64)]
        sym_bind_regs rb74
        sep_rw [polyDecFlexOwn_to_own false block msgPtr msg]
        refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl)
          (Reaches.mono_pre (by dsimp only [SavedFrame160X25]; sep_perm)
            (pd_err74 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited msg
              (leBytes64 0x8000000000000007#64) physAvail slotsAvail e rb0 rb74 hcode hven hmm hsp0 hsp_bound
              rfl rfl ((CsAboveX25.refl rb0).of_sym_call rb74 hcs)
              (nonown_init_8 0x8000000000000007#64 7) (by omega) (by omega)
              (by unfold msgPhysNeedU mergePhysNeed; rw [hmm]; dsimp only; omega)
              (by unfold msgSlotsNeedU mergeSlotsNeed mergePhysNeed; rw [hmm]; dsimp only; omega)))

end PolynomialDecoder

/-- Verified `0-sorry` `AbiCallOk` contract for `prost::encoding::message::merge<PolynomialDecoder>`
(`depth = 98`, `maxStack = 1`). -/
theorem merge_polynomial_decoder_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrProtoCodecDeps onExit pl ctx m)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : PolynomialDecoder) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (wt : WireType) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hpts_max : msg.pts.length + bs.length ≤ deps.maxVecCap)
    (hgrow_min : 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl)
    (hven : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergePolyDecoderAtom.id) ctx
      (prostMessageMergeSpec PolynomialDecoderPBOwn PolynomialDecoder.mergeField
        m.Heap m.Block wt 98 1 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (mergePhysNeed PolynomialDecoder.mergeField deps.stepPhys deps.errPhys 1 wt msg bs 98)
        (mergeSlotsNeed PolynomialDecoder.mergeField deps.stepSlots deps.errSlots 1 wt msg bs 98)
        (deps.levelStackNeed 0)) :=
  merge_polynomial_decoder_unified_atom_ok (spqrProtoCodecDepsToU deps) msgPtr bufPtrPtr slicePtr
    dataPtr dq msg bs physAvail slotsAvail wt hbs_max hpts_max (fun _ => hgrow_min)
    (fun h => nomatch h) hcode hven

end LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec
