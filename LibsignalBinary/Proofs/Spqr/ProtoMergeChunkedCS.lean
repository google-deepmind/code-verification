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
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeUnchunkedB -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSInner -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append
import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame
import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop
import LibsignalBinary.Proofs.Spqr.ProtoMergeUnchunkedBBase
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSBase
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked

/-!
# SPQR v1.6.0 `chunked::Ct1Sampled` `prost::encoding::message::merge` Proof (`ProtoMergeChunkedCS`)

Verified `0-sorry` `AbiCallOk` contract (`depth = 99`, `maxStack = 3`, `deps.levelStackNeed 2` / `5600`)
for `prost::encoding::message::merge<pqrpb::v1_state::chunked::Ct1Sampled>` in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCS

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails bupd_mono sepConj_elim_left
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit length_leBytes64
  sepExists_intro MachineRegs regsOwn StackBelow Reaches AbiCallOk)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (PolynomialDecoder V1State pbToProtoPolyDecoder)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType RECURSION_LIMIT
  checkWireType decodeVarint decodeKey skipField mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (
  decodeVarint_length_lt mergeMessageBin
  protoPrefixStep_chunked_ct1Sampled_mergeField)
open LibsignalBinary.Generated.Spqr (cst16_off0Atom cst8_off48Atom)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrNestedByteVecOwn ProtoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptPolyEncoderPBOwn PolynomialDecoderPBOwn OptPolyDecoderPBOwn
  OptUnchunkedCt1SentPBOwn ChunkedCt1SampledPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn prostMessageMergeSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  mergeAuthenticatorAtom mergePolyDecoderAtom mergePolyEncoderAtom mergeUnchunkedCt1SentAtom
  mergeChunkedCt1SampledAtom
  ProstSubCursorOwn prostSubCursorOwn_init decodeVarint_suffix skipField_suffix mergeMessage_suffix
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6 decodeKey_err_of_zero_tag decodeKey_ok_of_checks
  prostDecodeErrOwn_mono mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers veneerAt_of_all SpqrProtoCodecDeps
  mergeMessage_of_bin_none prostSubCursorOwn_finish_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (CsAboveX24 SavedFrame128X24
  regs_x24_norm regs_with_x0 regs_with_x0_x1
  wt_ne2_of_branch wt_eq2_of_branch subs_hs_iff_le ofNat_le_iff ofNat_lt_iff ofNat_eq_iff
  wt_not_lt6 wt_lt6 w_lsr3_eq w_lsr3_trunc_eq err_ptr_ne_zero
  reaches_forget_sub_cursor reaches_forget_buf_cursor refold_sub_cursor
  join_pts_8_8 join_pts_8_1_1 uninit_8_eq uninit_8_8_eq uninit_9_1_eq
  nonown_init_8 nonown_init_append
  cap_add_one_ne_zero)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeOptMessage_err mergeOptMessage_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch (authenticatorCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec (polyDecoderCallOffs
  merge_polynomial_decoder_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc (polyEncoderCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergeUnchunkedBBase (unchunkedCt1SentCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSBase (
  cst16NicheBytes leBytes128_cst16NicheBytes reaches_with_cst16_niche
  spFrame128_bounds uninit64_split uninit64_join reaches_uninit16
  sub_msg_err_rem
  spqrNestedByteVecOwn_open spqrNestedByteVecOwn_close
  reaches_optPolyDec_none_to_uninit)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSInner (
  chunkedCt1SampledCallOffs chunkedCt1SampledMaxVecLen
  csMf chunkedCS_mergeField_vec_step chunkedCS_mergeMessage_vec_le
  csPost CsStep CsIH CsLoopEnv CsFieldEnv
  cs_err78 cs_err70 cs_err260 cs_tag1 cs_tag2)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU prostMessageMergeUnifiedSpec
  PolyDecFlexOwn SpqrProtoCodecDepsU
  sub_decode_varint_u_ok sub_skip_field_u_ok sub_message_merge_u_ok
  loopBudgetU_init loopBudgetU_has_step_lin
  loopU_err_of_eof loopU_exit_ok loopU_err_of_dk loopU_err_of_field
  loopU_ok_of_field loopU_step_not_canon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (spqrProtoCodecDepsToU
  stackNeedU_frame_le stackNeedU_varint_le stackNeedU_sub_le
  need_ge_varint_u loopBudgetU_varint_le
  entry_err_wt_is_linear entry_err_dv_is_linear entry_err_len_is_linear
  entry_dv_ok_or_lin sub_len_bv_u polyDecStepCanon chunkedCSStepCanon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit (sub_msg_need_le_u sub_msg_ok_loopU)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked (polyDecFlexOwn_default_of_stps)

export LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSInner (
  chunkedCt1SampledCallOffs chunkedCt1SampledMaxVecLen chunkedCS_mergeMessage_vec_le)

section Ct1Sampled

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : V1State.Chunked.Ct1Sampled) (bs : List (BitVec 8))
  (physAvail slotsAvail : Nat)

set_option linter.unusedSectionVars false in
private theorem cs_tag3_call {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (env : CsLoopEnv deps bs rest0 len rb0)
    {fuel : Nat} (ih : CsIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    {curM : V1State.Chunked.Ct1Sampled} {decInit : PolynomialDecoder}
    {cur rest : List (BitVec 8)} {keyVal : BitVec 64} {wt_f : WireType} {curPhys curSlots : Nat} {rb : MachineRegs}
    (fe : CsFieldEnv deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail rest0 len rb0 fuel curM cur rest keyVal curPhys curSlots rb)
    (hb_msg : msgPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hdec_init : decInit = curM.receivingEk.getD default)
    (hdec_can : mode = .canon → curM.receivingEk = none)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok ((3#32, wt_f), rest)) :
    Reaches onExit (pl.atomAddr mergeChunkedCt1SampledAtom.id + 0x124#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 128#64) (deps.stackNeedU 2 5600 - 128) ∗
        ptsTo (rb0.sp - 128#64) .full cst16NicheBytes ∗
        ptsToUninit ((rb0.sp - 128#64) + 16#64) 48 ∗ SavedFrame128X24 (rb0.sp - 128#64) rb0 ∗
        OptUnchunkedCt1SentPBOwn block msgPtr .full curM.uc ∗
        OptPolyEncoderPBOwn block (msgPtr + 0x80#64) .full curM.sendingCt1 ∗
        PolyDecFlexOwn (mode == .canon) block (msgPtr + 0xb8#64) decInit ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (csPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have hcode := env.hcode; have hcode_dec := env.hcode_dec; have hven := env.hven
  have hven_dec := env.hven_dec; have hgrow_min := env.hgrow_min
  have hsp0 := env.hsp0; have hsp_bound := env.hsp_bound
  have hbs_max := env.hbs_max; have hdv0 := env.hdv0; have hr0_le := env.hr0_le; have hlen_le := env.hlen_le
  have hfuel := fe.hfuel; have hcur_le := fe.hcur_le; have hvec_cur := fe.hvec_cur
  have hgt := fe.hgt; have hlt_dv := fe.hlt_dv
  have hrb_sp := fe.hrb_sp; have hx0 := fe.hx0; have hx19 := fe.hx19; have hx20 := fe.hx20
  have hx21 := fe.hx21; have hx22 := fe.hx22; have hx23 := fe.hx23; have hx24 := fe.hx24
  have hcs_dv := fe.hcs_dv; have hloop_eq := fe.hloop_eq; have hb := fe.hb
  have hv12c := veneerAt_of_all hven (off := 0x12c)
  have ⟨hsp_al, _, _, _, herr48, _, _⟩ := spFrame128_bounds hsp0 hsp_bound
  have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have htr_wt := hwt_tr8.symm
  have hneed_sub : deps.stackNeedU 0 5424 ≤ deps.stackNeedU 2 5600 - 128 :=
    stackNeedU_sub_le deps 0 2 5424 5600 128 (by omega) (by omega) (by omega)
  have hpts_max : decInit.pts.length + rest.length ≤ deps.maxVecCap := by
    subst hdec_init
    cases hopt : curM.receivingEk
    · change 0 + rest.length ≤ deps.maxVecCap; omega
    · dsimp only [Option.getD]
      dsimp only [chunkedCt1SampledMaxVecLen] at hvec_cur; rw [hopt] at hvec_cur
      simp only [Nat.max_def] at hvec_cur; split_ifs at hvec_cur <;> omega
  have herr_imp : ∀ e, mergeMessage PolynomialDecoder.mergeField wt_f decInit rest 98 = .error e →
      csMf curM 3#32 wt_f rest 98 = .error e := by
    intro e he; subst hdec_init
    simp only [csMf, V1State.Chunked.Ct1Sampled.mergeField,
      show (3#32 == 1#32) = false from rfl, show (3#32 == 2#32) = false from rfl,
      show (3#32 == 3#32) = true from rfl, Bool.false_eq_true, ↓reduceIte,
      mergeOptMessage_err he, Bind.bind, Except.bind]
  have hok_imp : ∀ d' rest', mergeMessage PolynomialDecoder.mergeField wt_f decInit rest 98 = .ok (d', rest') →
      ∃ nextM, csMf curM 3#32 wt_f rest 98 = .ok (nextM, rest') := by
    intro d' rest' hok; subst hdec_init
    exact ⟨{ curM with receivingEk := some d' }, by
      simp only [csMf, V1State.Chunked.Ct1Sampled.mergeField,
        show (3#32 == 1#32) = false from rfl, show (3#32 == 2#32) = false from rfl,
        show (3#32 == 3#32) = true from rfl, Bool.false_eq_true, ↓reduceIte,
        mergeOptMessage_ok hok, Bind.bind, Except.bind]⟩
  have ⟨hsub_p, hsub_s, hsub_can, hcan_eq⟩ := sub_msg_need_le_u
    (subSc := polyDecStepCanon) (subF0 := ()) (nextF := ())
    (by decide : 1 ≤ 3) hgt hlt_dv hdk
    herr_imp hok_imp
    (fun hcan f' p s hsc => by
      have hnone := hdec_can hcan
      have hinit_eq : decInit = default := by rw [hdec_init, hnone]; rfl
      subst hinit_eq
      simp only [chunkedCSStepCanon, show (3#32 == 1#32) = false from rfl,
        show (3#32 == 2#32) = false from rfl, show (3#32 == 3#32) = true from rfl,
        hnone, Option.isNone_none, Bool.false_and, Bool.false_eq_true, Bool.and_self, ↓reduceIte] at hsc
      rcases hmc : mergeMsgCanon PolynomialDecoder.mergeField polyDecStepCanon wt_f () default rest 98 with _ | ⟨rf, p0, s0⟩
      · simp [hmc] at hsc
      · rw [hmc] at hsc; simp only [Option.some.injEq, Prod.mk.injEq] at hsc
        rcases hsc with ⟨_, rfl, rfl⟩; exact ⟨rfl, rf, rfl⟩)
    hb
  have hdepth98 : (98 : Nat) ≤ RECURSION_LIMIT := by decide
  have hrest_lt62 : rest.length < 2 ^ 62 := by omega
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 128#64, x0 := keyVal &&& 7#64,
        x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
        x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64, x24 := 8#64 } := by
    cases rb; subst hrb_sp hx0 hx19 hx20 hx21 hx22 hx23 hx24; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x12c
  sym_call (sub_message_merge_u_ok (merge_polynomial_decoder_unified_atom_ok deps (msgPtr + 0xb8#64) bufPtrPtr slicePtr
    (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq decInit rest
    curPhys curSlots wt_f (by omega) hpts_max hgrow_min hsub_can hcode_dec hven_dec))
  rcases hsub : mergeMessage PolynomialDecoder.mergeField wt_f decInit rest 98 with esub | ⟨d', rest'⟩
  · dsimp only; sym_open_inv as ⟨mErrDec, pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 1)]; sym_open_inv as ⟨hbox_ne⟩
    obtain ⟨hlin, e, hmm, _, _⟩ :=
      loopU_err_of_field protoPrefixStep_chunked_ct1Sampled_mergeField hdv0 hlen_le hgt hdk (herr_imp esub hsub) hloop_eq hb
    subst hlin
    obtain ⟨hbp, hbs⟩ := hb
    dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed] at hpa_sub hsa_sub
    have ⟨hep_rem, hpa_rem⟩ := sub_msg_err_rem (by decide : 1 < 3) hgt hdk hsub (herr_imp esub hsub) hpa_sub hbp
    have ⟨hes_rem, hsa_rem⟩ := sub_msg_err_rem (by decide : 1 < 3) hgt hdk hsub (herr_imp esub hsub) hsa_sub hbs
    sym_branch hcbnz
    · sym_steps to 0x260; simp only [BitVec.add_assoc]; sym_bind_regs rb260
      refine reaches_uninit16 (rb0.sp - 128#64) (by sep_frame; exact Entails.rfl) ?_
      refine Reaches.mono_pre ?_
        (cs_err260 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
          .lengthDelimited { curM with receivingEk := some mErrDec } rb_ret.x0 1 pa' sa' e rb0 rb260
          hcode hven hmm hsp0 hsp_bound rfl rfl (hcs_dv.of_sym_call rb260 ‹_›)
          (by decide) (by omega) (by omega)
          (by dsimp only [msgPhysNeedU, csMf] at hpa_rem ⊢; omega)
          (by dsimp only [msgSlotsNeedU, csMf, mergeSlotsNeed] at hsa_rem ⊢; omega))
      dsimp only [ChunkedCt1SampledPBOwn, OptPolyDecoderPBOwn]; sep_frame
    · exfalso; exact hbox_ne (by simpa using hcbnz)
  · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩; have ⟨_, _⟩ := mergeMessage_suffix hsub
    have hmf : csMf curM 3#32 wt_f rest 98 = .ok ({ curM with receivingEk := some d' }, rest') := by
      subst hdec_init
      simp only [csMf, V1State.Chunked.Ct1Sampled.mergeField,
        show (3#32 == 1#32) = false from rfl, show (3#32 == 2#32) = false from rfl,
        show (3#32 == 3#32) = true from rfl, Bool.false_eq_true, ↓reduceIte,
        mergeOptMessage_ok hsub, Bind.bind, Except.bind]
    have hvec_next := chunkedCS_mergeField_vec_step curM 3#32 wt_f rest 98 _ rest' hmf
    have ⟨hloop', hb'⟩ := sub_msg_ok_loopU protoPrefixStep_chunked_ct1Sampled_mergeField
      hgt hlt_dv hdk hsub hmf hcan_eq hpa_sub hsa_sub hloop_eq hb
    conv in regsOwn _ => rw [regs_with_x0 hx0_ok]
    sym_steps to 0xc0; sym_bind_regs rbNext
    refine Reaches.mono_pre ?_ (ih { curM with receivingEk := some d' } rest' pa' sa' rbNext
      (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl (hcs_dv.of_sym_call rbNext ‹_›) hloop' hb')
    dsimp only [ChunkedCt1SampledPBOwn, OptPolyDecoderPBOwn]; sep_frame

set_option linter.unusedSectionVars false in
private theorem cs_tag3 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (env : CsLoopEnv deps bs rest0 len rb0)
    {fuel : Nat} (ih : CsIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    {curM : V1State.Chunked.Ct1Sampled} {cur rest : List (BitVec 8)}
    {keyVal : BitVec 64} {wt_f : WireType} {curPhys curSlots : Nat} {rb : MachineRegs}
    (fe : CsFieldEnv deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail rest0 len rb0 fuel curM cur rest keyVal curPhys curSlots rb)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok ((3#32, wt_f), rest)) :
    CsStep deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail 0x10c#64 rb0 rb curM rest curPhys curSlots := by
  have hcode := env.hcode
  have hrb_sp := fe.hrb_sp; have hx0 := fe.hx0; have hx19 := fe.hx19; have hx20 := fe.hx20
  have hx21 := fe.hx21; have hx22 := fe.hx22; have hx23 := fe.hx23; have hx24 := fe.hx24
  have hcs_dv := fe.hcs_dv
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 128#64, x0 := keyVal &&& 7#64,
        x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
        x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64, x24 := 8#64 } := by
    cases rb; subst hrb_sp hx0 hx19 hx20 hx21 hx22 hx23 hx24; rfl
  dsimp only [CsStep]
  conv in regsOwn _ => rw [hrb_eq]
  sym_open_inv [ChunkedCt1SampledPBOwn] as ⟨hb_msg⟩
  rcases hdec : curM.receivingEk with _ | d
  · dsimp only [OptPolyDecoderPBOwn]; sym_open_inv as ⟨tail, hb_dec, htail⟩
    have hbb8 : (msgPtr + 0xb8#64).toNat + 16 ≤ 2 ^ 64 := by omega
    have hbc8 : (msgPtr + 0xc8#64).toNat + 16 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hbd8 : (msgPtr + 0xd8#64).toNat + 1 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    sym_steps to 0x118
    refine reaches_optPolyDec_none_to_uninit (msgPtr + 0xb8#64) htail (by sep_frame; exact Entails.rfl)
      (fun pad7 hpad7 => ?_)
    have hc8 : (msgPtr + 0xb8#64) + 16#64 = msgPtr + 0xc8#64 := by rw [BitVec.add_assoc]; rfl
    have hd8 : (msgPtr + 0xb8#64) + 32#64 = msgPtr + 0xd8#64 := by rw [BitVec.add_assoc]; rfl
    rw [hc8, hd8]
    sym_steps to 0x124; sym_bind_regs rb124
    have hinit_dec := polyDecFlexOwn_default_of_stps (mode == .canon) block (msgPtr + 0xb8#64) pad7 hb_dec hpad7
    rw [hc8, hd8] at hinit_dec
    sep_rw [hinit_dec]
    refine Reaches.mono_pre (by sep_perm)
      (cs_tag3_call deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail env ih
        (decInit := default)
        { fe with
          hrb_sp := rfl, hx0 := rfl, hx19 := rfl, hx20 := rfl,
          hx21 := rfl, hx22 := rfl, hx23 := rfl, hx24 := rfl, hcs_dv := hcs_dv.of_step rb124 }
        hb_msg (by rw [hdec]; rfl) (fun _ => hdec) hwt_tr8 hdk)
  · have hlin := loopU_step_not_canon fe.hgt hdk (by simp [chunkedCSStepCanon, hdec]) fe.hb
    subst hlin
    dsimp only [OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, ProtoPolyDecoderOwn]
    sym_open_inv as ⟨pad, hb_dec, hpad⟩
    sep_rw [spqrNestedByteVecOwn_open block (msgPtr + 0xb8#64) (pbToProtoPolyDecoder d).pts]
    sym_open_inv as ⟨cap, bufPtr, hcap_lt⟩
    have hbb8 : (msgPtr + 0xb8#64).toNat + 8 ≤ 2 ^ 64 := by omega
    sym_steps to 0x114; sym_branch hne
    · sym_bind_regs rb124
      sep_rw [spqrNestedByteVecOwn_close block (msgPtr + 0xb8#64) (pbToProtoPolyDecoder d).pts cap bufPtr]
      have hfold_dec :
          (SpqrNestedByteVecOwn block (msgPtr + 0xb8#64) .full (pbToProtoPolyDecoder d).pts ∗
            ptsToU32 ((msgPtr + 0xb8#64) + 0x18#64) .full (pbToProtoPolyDecoder d).ptsNeeded ∗
            ptsToU32 ((msgPtr + 0xb8#64) + 0x1c#64) .full (pbToProtoPolyDecoder d).polys ∗
            ptsToU8 ((msgPtr + 0xb8#64) + 0x20#64) .full (if (pbToProtoPolyDecoder d).isComplete then 1#8 else 0#8) ∗
            ptsTo ((msgPtr + 0xb8#64) + 0x21#64) .full pad) ⊢
          PolyDecFlexOwn (BudgetMode.linear == BudgetMode.canon) block (msgPtr + 0xb8#64) d := by
        rw [show PolyDecFlexOwn (BudgetMode.linear == BudgetMode.canon) block (msgPtr + 0xb8#64) d =
          PolynomialDecoderPBOwn block (msgPtr + 0xb8#64) .full d from rfl]
        unfold PolynomialDecoderPBOwn ProtoPolyDecoderOwn
        refine Entails.trans ?_ (sepExists_intro _ pad)
        have hp := And.intro hb_dec hpad; sep_frame
      sep_rw [hfold_dec]
      refine Reaches.mono_pre (by sep_perm)
        (cs_tag3_call deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail env ih
          (decInit := d)
          { fe with
            hrb_sp := rfl, hx0 := rfl, hx19 := rfl, hx20 := rfl,
            hx21 := rfl, hx22 := rfl, hx23 := rfl, hx24 := rfl, hcs_dv := hcs_dv.of_step rb124 }
          hb_msg (by rw [hdec]; rfl) (fun h => nomatch h) hwt_tr8 hdk)
    · exfalso; exact cap_add_one_ne_zero hcap_lt (by simpa using hne)

set_option linter.unusedSectionVars false in
private theorem cs_skip {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (env : CsLoopEnv deps bs rest0 len rb0)
    {fuel : Nat} (ih : CsIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    {curM : V1State.Chunked.Ct1Sampled} {cur rest : List (BitVec 8)}
    {keyVal : BitVec 64} {wt_f : WireType} {curPhys curSlots : Nat} {rb : MachineRegs}
    (fe : CsFieldEnv deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail rest0 len rb0 fuel curM cur rest keyVal curPhys curSlots rb)
    (hx1 : rb.x1 = BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal.truncate 32) >>> 3)))
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (ht1_ne : (keyVal.truncate 32) >>> 3 ≠ 1#32)
    (ht2_ne : (keyVal.truncate 32) >>> 3 ≠ 2#32)
    (ht3_ne : (keyVal.truncate 32) >>> 3 ≠ 3#32)
    (hdk : decodeKey cur = .ok (((keyVal.truncate 32) >>> 3, wt_f), rest)) :
    CsStep deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail 0xac#64 rb0 rb curM rest curPhys curSlots := by
  have hlin := loopU_step_not_canon fe.hgt hdk (by simp [chunkedCSStepCanon, ht1_ne, ht2_ne, ht3_ne]) fe.hb
  subst hlin
  have hcode := env.hcode; have hven := env.hven; have hsp0 := env.hsp0; have hsp_bound := env.hsp_bound
  have hbs_max := env.hbs_max; have hdv0 := env.hdv0; have hr0_le := env.hr0_le; have hlen_le := env.hlen_le
  have hfuel := fe.hfuel; have hcur_le := fe.hcur_le; have hvec_cur := fe.hvec_cur
  have hgt := fe.hgt; have hlt_dv := fe.hlt_dv
  have hrb_sp := fe.hrb_sp; have hx0 := fe.hx0; have hx19 := fe.hx19; have hx20 := fe.hx20
  have hx21 := fe.hx21; have hx22 := fe.hx22; have hx23 := fe.hx23; have hx24 := fe.hx24
  have hcs_dv := fe.hcs_dv; have hloop_eq := fe.hloop_eq; have hb := fe.hb
  have hvb4 := veneerAt_of_all hven (off := 0xb4); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds; have htr_wt := hwt_tr8.symm
  have hsk_p : deps.skipPhys ≤ curPhys := by omega
  have hsk_s : deps.skipSlots ≤ curSlots := by omega
  have hneed_sk : deps.skipStack ≤ deps.stackNeedU 2 5600 - 128 := by
    dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 128#64, x0 := keyVal &&& 7#64,
        x1 := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal.truncate 32) >>> 3)),
        x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
        x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64, x24 := 8#64 } := by
    cases rb; subst hrb_sp hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24; rfl
  dsimp only [CsStep]
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0xb4; have htr_tag := w_lsr3_trunc_eq keyVal
  sym_call (sub_skip_field_u_ok deps rfl wt_f ((keyVal.truncate 32) >>> 3) 98 bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega))
  rcases hsk : skipField wt_f ((keyVal.truncate 32) >>> 3) rest 98 with esk | rest'
  · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
    sep_rw [prostDecodeErrOwn_mono block rb_ret.x0 (by decide : 0 ≤ 3)]
    have hmf : csMf curM ((keyVal.truncate 32) >>> 3) wt_f rest 98 = .error esk := by
      simp only [csMf, V1State.Chunked.Ct1Sampled.mergeField, beq_iff_eq, ht1_ne, ht2_ne, ht3_ne,
        ↓reduceIte, Bind.bind, Except.bind, hsk]
    obtain ⟨_, e, hmm, hbp_err, hbs_err⟩ :=
      loopU_err_of_field protoPrefixStep_chunked_ct1Sampled_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq hb
    sym_steps to 0xbc; sym_branch hcbnz
    · sym_bind_regs rb78
      refine reaches_uninit16 (rb0.sp - 128#64) (by sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by sep_perm)
        (cs_err78 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
          .lengthDelimited curM pa' sa' e rb0 rb78 hcode hmm hsp0 hsp_bound rfl
          (hcs_dv.of_sym_call rb78 ‹_›)
          (by dsimp only [csMf] at hbp_err ⊢; omega)
          (by dsimp only [csMf] at hbs_err ⊢; omega))
    · exfalso; exact hbox_ne (by simpa using hcbnz)
  · dsimp only; sym_open_inv as ⟨hx0_sk⟩; have ⟨hle_sk, _⟩ := skipField_suffix hsk
    have hmf : csMf curM ((keyVal.truncate 32) >>> 3) wt_f rest 98 = .ok (curM, rest') := by
      simp only [csMf, V1State.Chunked.Ct1Sampled.mergeField, beq_iff_eq, ht1_ne, ht2_ne, ht3_ne,
        ↓reduceIte, Bind.bind, Except.bind, hsk]
    have ⟨hloop', hb'⟩ :=
      loopU_ok_of_field (mode := .linear) protoPrefixStep_chunked_ct1Sampled_mergeField hgt hdk hmf
        (costP := 0) (costS := 0) (nextF := ()) (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
        (fun h => nomatch h) (Nat.sub_le _ _) (Nat.sub_le _ _) hloop_eq hb
    conv in regsOwn _ => rw [regs_with_x0 hx0_sk]
    sym_steps to 0xc0; sym_bind_regs rbNext
    exact Reaches.mono_pre (by sep_perm) (ih curM rest' curPhys curSlots rbNext
      (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl (hcs_dv.of_sym_call rbNext ‹_›) hloop' hb')

set_option linter.unusedSectionVars false in
private theorem cs_dispatch {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (env : CsLoopEnv deps bs rest0 len rb0)
    {fuel : Nat} (ih : CsIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    {curM : V1State.Chunked.Ct1Sampled} {cur rest : List (BitVec 8)}
    {keyVal : BitVec 64} {wt_f : WireType} {curPhys curSlots : Nat} {rb : MachineRegs}
    (fe : CsFieldEnv deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail rest0 len rb0 fuel curM cur rest keyVal curPhys curSlots rb)
    (hx1 : rb.x1 = BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal.truncate 32) >>> 3)))
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok (((keyVal.truncate 32) >>> 3, wt_f), rest)) :
    CsStep deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail 0xf4#64 rb0 rb curM rest curPhys curSlots := by
  have hcode := env.hcode
  have hrb_sp := fe.hrb_sp; have hx0 := fe.hx0; have hx19 := fe.hx19; have hx20 := fe.hx20
  have hx21 := fe.hx21; have hx22 := fe.hx22; have hx23 := fe.hx23; have hx24 := fe.hx24
  have hcs_dv := fe.hcs_dv
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 128#64, x0 := keyVal &&& 7#64,
        x1 := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal.truncate 32) >>> 3)),
        x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
        x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64, x24 := 8#64 } := by
    cases rb; subst hrb_sp hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24; rfl
  dsimp only [CsStep]
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0xf8; sym_branch htag1
  · have ht1 : (keyVal.truncate 32) >>> 3 = 1#32 := by rw [← w_lsr3_eq]; simpa using htag1
    rw [ht1] at hdk; sym_bind_regs rb170
    exact Reaches.mono_pre (by sep_perm)
      (cs_tag1 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail env ih
        { fe with
          hrb_sp := rfl, hx0 := rfl, hx19 := rfl, hx20 := rfl,
          hx21 := rfl, hx22 := rfl, hx23 := rfl, hx24 := rfl, hcs_dv := hcs_dv.of_step rb170 }
        hwt_tr8 hdk)
  · have ht1_ne : (keyVal.truncate 32) >>> 3 ≠ 1#32 := by rw [← w_lsr3_eq]; simpa using htag1
    sym_steps to 0x100; sym_branch htag2
    · have ht2 : (keyVal.truncate 32) >>> 3 = 2#32 := by rw [← w_lsr3_eq]; simpa using htag2
      rw [ht2] at hdk; sym_bind_regs rb13c
      exact Reaches.mono_pre (by sep_perm)
        (cs_tag2 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail env ih
          { fe with
            hrb_sp := rfl, hx0 := rfl, hx19 := rfl, hx20 := rfl,
            hx21 := rfl, hx22 := rfl, hx23 := rfl, hx24 := rfl, hcs_dv := hcs_dv.of_step rb13c }
          hwt_tr8 hdk)
    · have ht2_ne : (keyVal.truncate 32) >>> 3 ≠ 2#32 := by rw [← w_lsr3_eq]; simpa using htag2
      sym_steps to 0x108; sym_branch htag3_ne
      · have ht3_ne : (keyVal.truncate 32) >>> 3 ≠ 3#32 := by rw [← w_lsr3_eq]; simpa using htag3_ne
        sym_bind_regs rbac
        exact Reaches.mono_pre (by sep_perm)
          (cs_skip deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail env ih
            { fe with
              hrb_sp := rfl, hx0 := rfl, hx19 := rfl, hx20 := rfl,
              hx21 := rfl, hx22 := rfl, hx23 := rfl, hx24 := rfl, hcs_dv := hcs_dv.of_step rbac }
            rfl hwt_tr8 ht1_ne ht2_ne ht3_ne hdk)
      · have ht3 : (keyVal.truncate 32) >>> 3 = 3#32 := by rw [← w_lsr3_eq]; simpa using htag3_ne
        rw [ht3] at hdk; sym_bind_regs rb10c
        exact Reaches.mono_pre (by sep_perm)
          (cs_tag3 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail env ih
            { fe with
              hrb_sp := rfl, hx0 := rfl, hx19 := rfl, hx20 := rfl,
              hx21 := rfl, hx22 := rfl, hx23 := rfl, hx24 := rfl, hcs_dv := hcs_dv.of_step rb10c }
            hwt_tr8 hdk)

set_option linter.unusedSectionVars false in
private theorem cs_loop {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (env : CsLoopEnv deps bs rest0 len rb0)
    (hr0_sub : rest0 = bs.drop (bs.length - rest0.length)) (fuel : Nat) :
    CsIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel := by
  refine Nat.strongRecOn fuel (fun fuel ih_strong curM cur curPhys curSlots rb hfuel hcur_le hvec_cur
      hrb_sp hx19 hx20 hx21 hx22 hx23 hx24 hcs0 hloop_eq hb => ?_)
  have hcode := env.hcode; have hven := env.hven; have hsp0 := env.hsp0; have hsp_bound := env.hsp_bound
  have hbs_max := env.hbs_max; have hdv0 := env.hdv0; have hr0_le := env.hr0_le; have hlen_le := env.hlen_le
  have hmax_lt := deps.h_maxWireLen_lt
  have ⟨hsp_al, _, _, _, herr48, herr16, _⟩ := spFrame128_bounds hsp0 hsp_bound
  have hvd0 := veneerAt_of_all hven (off := 0xd0); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hcur_lt64 : cur.length < 2 ^ 64 := by omega
  have hlim_lt64 : rest0.length - len.toNat < 2 ^ 64 := by omega
  dsimp only [CsStep]
  sym_open_inv [ProstSubCursorOwn, ProstBufCursorOwn]
  conv in regsOwn _ => rw [regs_x24_norm hrb_sp hx19 hx20 hx21 hx22 hx23 hx24]
  sym_steps to 0xc8; sep_rw [refold_sub_cursor bufPtrPtr slicePtr dataPtr bs cur ⟨‹_›, ‹_›, ‹_›⟩ ⟨‹_›, ‹_›, ‹_›⟩]
  sym_branch hls
  · sym_branch hne
    · have hle_lim : cur.length ≤ rest0.length - len.toNat := by simpa [ofNat_le_iff hcur_lt64 hlim_lt64] using hls
      have hne_lim : cur.length ≠ rest0.length - len.toNat := by simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using hne
      obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ :=
        loopU_err_of_eof protoPrefixStep_chunked_ct1Sampled_mergeField hdv0 hlen_le hle_lim hne_lim hloop_eq hb
      subst hlin
      sym_steps to 0x70; simp only [BitVec.add_assoc]
      sep_rw [Entails.of_eq (uninit_8_eq ((rb0.sp - 128#64) + 16#64) 0x8000000000000008#64)]
      sym_bind_regs rb70
      refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) ?_
      refine reaches_uninit16 (rb0.sp - 128#64) (by sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by sep_perm)
        (cs_err70 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited curM
          (leBytes64 0x8000000000000008#64) curPhys curSlots e rb0 rb70 hcode hven hmm hsp0 hsp_bound
          rfl rfl (hcs0.of_step rb70) (nonown_init_8 0x8000000000000008#64 8) (by omega) (by omega)
          (by dsimp only [csMf] at hpa_rem ⊢; omega) (by dsimp only [csMf] at hsa_rem ⊢; omega))
    · have heq_lim : cur.length = rest0.length - len.toNat := by simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using hne
      have ⟨hmm, hpa_ok, hsa_ok⟩ :=
        loopU_exit_ok protoPrefixStep_chunked_ct1Sampled_mergeField hdv0 hlen_le heq_lim hloop_eq hb
      sep_rw [prostSubCursorOwn_finish_ok bufPtrPtr slicePtr dataPtr bs rest0 cur len.toNat hr0_sub hr0_le hlen_le heq_lim]
      sym_open_inv as ⟨_⟩
      refine reaches_uninit16 (rb0.sp - 128#64) (by sep_frame; exact Entails.rfl) ?_
      sep_rw [Entails.of_eq (uninit64_join (rb0.sp - 128#64))]
      unfold csPost prostMessageMergeUnifiedSpec; rw [hmm]
      cases hcs0; dsimp only [SavedFrame128X24]; sym_steps; sym_stack_free; sym_ret
      refine Entails.trans ?_ (bupd_mono (sepExists_intro _ curPhys))
      refine Entails.trans ?_ (bupd_mono (sepExists_intro _ curSlots))
      have hp := And.intro (rfl : 0#64 = 0#64) (And.intro hpa_ok hsa_ok); sep_frame
  · have hgt : rest0.length - len.toNat < cur.length := by
      have : ¬ (cur.length ≤ rest0.length - len.toNat) := by
        simpa [ofNat_le_iff hcur_lt64 hlim_lt64, ofNat_lt_iff hlim_lt64 hcur_lt64] using hls
      omega
    have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps hgt hb; sym_steps to 0xd0
    have hneed_dv : deps.varintStack ≤ deps.stackNeedU 2 5600 - 128 :=
      stackNeedU_varint_le deps 2 5600 128 (by omega) (by omega)
    have hdv_ok : mode = .linear ∨ ∃ v r, decodeVarint cur = .ok (v, r) := by
      cases mode
      · exact Or.inl rfl
      · rcases hdv_c : decodeVarint cur with edv | ⟨kv, r⟩
        · exfalso
          exact nomatch (loopU_err_of_dk protoPrefixStep_chunked_ct1Sampled_mergeField hdv0 hlen_le hgt
            (by simp [decodeKey, hdv_c, Bind.bind, Except.bind, Except.toOption]) hloop_eq hb).1
        · exact Or.inr ⟨kv, r, rfl⟩
    sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs cur curPhys curSlots (by omega) hdv_ok)
    rcases hdv_k : decodeVarint cur with edv | ⟨keyVal, rest⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
      obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ :=
        loopU_err_of_dk protoPrefixStep_chunked_ct1Sampled_mergeField hdv0 hlen_le hgt
          (by simp [decodeKey, hdv_k, Bind.bind, Except.bind, Except.toOption]) hloop_eq hb
      subst hlin
      sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 3)]
      conv in regsOwn _ => rw [regs_with_x0 hx0_ret]
      sym_steps to 0x78; sym_bind_regs rb78
      refine reaches_uninit16 (rb0.sp - 128#64) (by sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by sep_perm)
        (cs_err78 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
          .lengthDelimited curM pa' sa' e rb0 rb78 hcode hmm hsp0 hsp_bound rfl
          (hcs0.of_sym_call rb78 hcs)
          (by dsimp only [csMf] at hpa_rem ⊢; omega) (by dsimp only [csMf] at hsa_rem ⊢; omega))
    · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩; have hlt_dv := decodeVarint_length_lt hdv_k
      conv in regsOwn _ => rw [regs_with_x0_x1 hx0_ret hx1_ret]
      sym_steps to 0xdc; sym_branch hhi32
      · obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ :=
          loopU_err_of_dk protoPrefixStep_chunked_ct1Sampled_mergeField hdv0 hlen_le hgt
            (decodeKey_err_of_hi32 hdv_k (by simpa using hhi32)) hloop_eq hb
        subst hlin
        sym_steps to 0x70; simp only [BitVec.add_assoc]
        sep_rw [Entails.of_eq (join_pts_8_8 ((rb0.sp - 128#64) + 16#64) 0x8000000000000004#64 keyVal herr16),
                Entails.of_eq (uninit_8_8_eq ((rb0.sp - 128#64) + 16#64) 0x8000000000000004#64 keyVal)]
        sym_bind_regs rb70
        refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) ?_
        refine reaches_uninit16 (rb0.sp - 128#64) (by sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by sep_perm)
          (cs_err70 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited curM
            (leBytes64 0x8000000000000004#64 ++ leBytes64 keyVal) curPhys curSlots e rb0 rb70 hcode hven hmm hsp0 hsp_bound
            rfl rfl (hcs0.of_sym_call rb70 hcs)
            (nonown_init_append 0x8000000000000004#64 (leBytes64 keyVal) 4 (by rw [length_leBytes64]; decide))
            (by omega) (by omega)
            (by dsimp only [csMf] at hpa_rem ⊢; omega) (by dsimp only [csMf] at hsa_rem ⊢; omega))
      · have hhi_eq : keyVal >>> 32 = 0#64 := by simpa using hhi32
        sym_steps to 0xe8; sym_branch hwt6
        · obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ :=
            loopU_err_of_dk protoPrefixStep_chunked_ct1Sampled_mergeField hdv0 hlen_le hgt
              (decodeKey_err_of_wt_ge6 hdv_k hhi_eq (wt_not_lt6 (by simpa using hwt6))) hloop_eq hb
          subst hlin
          sym_steps to 0x70; simp only [BitVec.add_assoc]
          sep_rw [Entails.of_eq (join_pts_8_8 ((rb0.sp - 128#64) + 16#64) 0x8000000000000003#64 (keyVal &&& 7#64) herr16),
                  Entails.of_eq (uninit_8_8_eq ((rb0.sp - 128#64) + 16#64) 0x8000000000000003#64 (keyVal &&& 7#64))]
          sym_bind_regs rb70
          refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) ?_
          refine reaches_uninit16 (rb0.sp - 128#64) (by sep_frame; exact Entails.rfl) ?_
          exact Reaches.mono_pre (by sep_perm)
            (cs_err70 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited curM
              (leBytes64 0x8000000000000003#64 ++ leBytes64 (keyVal &&& 7#64)) curPhys curSlots e rb0 rb70 hcode hven hmm hsp0 hsp_bound
              rfl rfl (hcs0.of_sym_call rb70 hcs)
              (nonown_init_append 0x8000000000000003#64 (leBytes64 (keyVal &&& 7#64)) 3 (by rw [length_leBytes64]; decide))
              (by omega) (by omega)
              (by dsimp only [csMf] at hpa_rem ⊢; omega) (by dsimp only [csMf] at hsa_rem ⊢; omega))
        · have hwt_lt : (keyVal &&& 7#64).toNat < 6 := wt_lt6 (by simpa using hwt6)
          sym_steps to 0xf0; sym_branch htag0
          · have ht0 : (keyVal.truncate 32) >>> 3 = 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
            obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ :=
              loopU_err_of_dk protoPrefixStep_chunked_ct1Sampled_mergeField hdv0 hlen_le hgt
                (decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt ht0) hloop_eq hb
            subst hlin
            sym_steps to 0x70; simp only [BitVec.add_assoc]
            sep_rw [Entails.of_eq (uninit_8_eq ((rb0.sp - 128#64) + 16#64) 0x8000000000000005#64)]
            sym_bind_regs rb70
            refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) ?_
            refine reaches_uninit16 (rb0.sp - 128#64) (by sep_frame; exact Entails.rfl) ?_
            exact Reaches.mono_pre (by sep_perm)
              (cs_err70 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited curM
                (leBytes64 0x8000000000000005#64) curPhys curSlots e rb0 rb70 hcode hven hmm hsp0 hsp_bound rfl rfl
                (hcs0.of_sym_call rb70 hcs) (nonown_init_8 0x8000000000000005#64 5) (by omega) (by omega)
                (by dsimp only [csMf] at hpa_rem ⊢; omega) (by dsimp only [csMf] at hsa_rem ⊢; omega))
          · have htag_ne0 : (keyVal.truncate 32) >>> 3 ≠ 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
            obtain ⟨wt_f, hwt_tr8, _hwt0, _hwt2, hdk⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
            sym_bind_regs rbf4
            exact Reaches.mono_pre (by sep_perm)
              (cs_dispatch deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail env
                (fun m' c' p' s' r' hf => ih_strong (fuel - 1) (by omega) m' c' p' s' r' hf)
                ⟨by omega, hcur_le, hvec_cur, hgt, hlt_dv, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                 hcs0.of_sym_call rbf4 hcs, hloop_eq, hb⟩
                rfl hwt_tr8 hdk)

set_option linter.unusedSectionVars false in
/-- Unified `.linear`/`.canon` `AbiCallOk` contract for
`prost::encoding::message::merge<V1State.Chunked.Ct1Sampled>` (`depth = 99`, `maxStack = 3`). -/
theorem merge_chunked_ct1_sampled_unified_atom_ok (wt : WireType)
    (hbs_max : bs.length ≤ deps.maxWireLen)
    (hvec_max : chunkedCt1SampledMaxVecLen msg + bs.length ≤ deps.maxVecCap)
    (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
    (hcan : mode = .canon → (mergeMsgCanon csMf chunkedCSStepCanon wt () msg bs 99).isSome = true)
    (hcode : ctx ⊢ CodeAtomLoaded mergeChunkedCt1SampledAtom pl)
    (hcode_uc : ctx ⊢ CodeAtomLoaded mergeUnchunkedCt1SentAtom pl)
    (hcode_enc : ctx ⊢ CodeAtomLoaded mergePolyEncoderAtom pl)
    (hcode_dec : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl)
    (hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl)
    (h_ro_cst16_0 : ctx ⊢ RODataAtomLoaded cst16_off0Atom pl)
    (h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl)
    (hven : AtomNoVeneers pl mergeChunkedCt1SampledAtom.id chunkedCt1SampledCallOffs)
    (hven_uc : AtomNoVeneers pl mergeUnchunkedCt1SentAtom.id unchunkedCt1SentCallOffs)
    (hven_enc : AtomNoVeneers pl mergePolyEncoderAtom.id polyEncoderCallOffs)
    (hven_dec : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs)
    (hven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergeChunkedCt1SampledAtom.id) ctx
      (prostMessageMergeUnifiedSpec ChunkedCt1SampledPBOwn ChunkedCt1SampledPBOwn
        V1State.Chunked.Ct1Sampled.mergeField
        heap block wt 99 3 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (msgPhysNeedU mode csMf chunkedCSStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99)
        (msgSlotsNeedU mode csMf chunkedCSStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99)
        (deps.stackNeedU 2 5600)) := by
  have hv30 := veneerAt_of_all hven (off := 0x30); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [prostMessageMergeUnifiedSpec]
  sym_open_inv as ⟨hx0_wt, hx1_msg, hx2_buf, _hdepth, hbs_lt62, hphys, hslots⟩
  have hrb0 : rb0 = { rb0 with x1 := msgPtr, x2 := bufPtrPtr } := by
    cases rb0; subst hx1_msg hx2_buf; rfl
  have hneed128 : 128 ≤ deps.stackNeedU 2 5600 :=
    stackNeedU_frame_le deps 2 5600 128 (by omega) (by omega)
  conv in regsOwn _ => rw [hrb0]
  sym_stack_alloc 128
  have ⟨hsp_al, _, hsp16, _, _, _, herr10⟩ := spFrame128_bounds hsp0 hsp_bound
  sym_steps to 0x20; simp only [BitVec.add_assoc]
  sep_rw [Entails.of_eq (uninit64_split (rb0.sp - 128#64))]
  sym_branch hwt_ne2
  · have hwt_ne := wt_ne2_of_branch hx0_wt hwt_ne2
    have hlin := entry_err_wt_is_linear hwt_ne hcan
    subst hlin
    have hmm : mergeMessage csMf wt msg bs 99 = .error (.unexpectedWireType .lengthDelimited wt) := by
      simp [mergeMessage, checkWireType, Bind.bind, Except.bind, Ne.symm hwt_ne]
    dsimp only [msgPhysNeedU, msgSlotsNeedU] at hphys hslots
    unfold mergePhysNeed at hphys; rw [hmm] at hphys; dsimp only at hphys
    unfold mergeSlotsNeed mergePhysNeed at hslots; rw [hmm] at hslots; dsimp only at hslots
    sym_steps to 0x70; simp only [BitVec.add_assoc]
    sep_rw [Entails.of_eq (join_pts_8_1_1 ((rb0.sp - 128#64) + 16#64) 0x8000000000000006#64
              (rb0.x0.truncate 8) 2#8 herr10),
            Entails.of_eq (uninit_9_1_eq ((rb0.sp - 128#64) + 16#64) 0x8000000000000006#64
              (rb0.x0.truncate 8) 2#8)]
    sym_bind_regs rb70
    refine reaches_forget_buf_cursor (by sep_frame; exact Entails.rfl)
      (Reaches.mono_pre (by dsimp only [SavedFrame128X24]; sep_perm)
        (cs_err70 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl wt msg
          (leBytes64 0x8000000000000006#64 ++ [rb0.x0.truncate 8, 2#8]) physAvail slotsAvail _ rb0 rb70
          hcode hven hmm hsp0 hsp_bound rfl rfl ((CsAboveX24.refl rb0).of_step rb70)
          (nonown_init_append 0x8000000000000006#64 [rb0.x0.truncate 8, 2#8] 6 (by simp))
          (by omega) (by omega)
          (by dsimp only [msgPhysNeedU]; unfold mergePhysNeed; rw [hmm]; dsimp only; omega)
          (by dsimp only [msgSlotsNeedU]; unfold mergeSlotsNeed mergePhysNeed; rw [hmm]; dsimp only; omega)))
  · have hwt2 := wt_eq2_of_branch hx0_wt hwt_ne2; subst hwt2
    sep_rw [prostSubCursorOwn_init bufPtrPtr slicePtr dataPtr bs]; sym_steps to 0x30
    have ⟨hp_dv0, hs_dv0⟩ := need_ge_varint_u deps (by omega) hphys hslots
    have hneed_dv0 : deps.varintStack ≤ deps.stackNeedU 2 5600 - 128 :=
      stackNeedU_varint_le deps 2 5600 128 (by omega) (by omega)
    have hdv_ok0 := entry_dv_ok_or_lin hcan
    sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs bs physAvail slotsAvail hbs_max hdv_ok0)
    rcases hdv0 : decodeVarint bs with edv | ⟨len, rest0⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
      have hlin := entry_err_dv_is_linear hdv0 hcan
      subst hlin
      sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 3)]
      have hmm : mergeMessage csMf .lengthDelimited msg bs 99 = .error edv := by
        simp [mergeMessage, checkWireType, Bind.bind, Except.bind, hdv0]
      dsimp only [msgPhysNeedU, msgSlotsNeedU] at hphys hslots
      unfold mergePhysNeed at hphys; rw [hmm] at hphys; dsimp only at hphys
      unfold mergeSlotsNeed mergePhysNeed at hslots; rw [hmm] at hslots; dsimp only at hslots
      conv in regsOwn _ => rw [regs_with_x0 hx0_ret]
      sym_steps to 0x78; sym_bind_regs rb78
      exact Reaches.mono_pre (by dsimp only [SavedFrame128X24, rb78]; sep_perm)
        (cs_err78 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
          .lengthDelimited msg pa' sa' edv rb0 rb78 hcode hmm hsp0 hsp_bound rfl
          ((CsAboveX24.refl rb0).of_sym_call rb78 hcs)
          (by dsimp only [msgPhysNeedU]; unfold mergePhysNeed; rw [hmm]; dsimp only; omega)
          (by dsimp only [msgSlotsNeedU]; unfold mergeSlotsNeed mergePhysNeed; rw [hmm]; dsimp only; omega))
    · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩; have ⟨hlt0, hr0_sub⟩ := decodeVarint_suffix hdv0
      have hr0_lt64 : rest0.length < 2 ^ 64 := by omega
      sym_open_inv [ProstSubCursorOwn, ProstBufCursorOwn]
      conv in regsOwn _ => rw [regs_with_x0_x1 hx0_ret hx1_ret]
      sym_steps to 0x44; sep_rw [refold_sub_cursor bufPtrPtr slicePtr dataPtr bs rest0 ⟨‹_›, ‹_›, ‹_›⟩ ⟨‹_›, ‹_›, ‹_›⟩]
      sym_branch hhs
      · have hlen_le : len.toNat ≤ rest0.length := (subs_hs_iff_le hr0_lt64).mp (by simpa using hhs)
        have hb0 := loopBudgetU_init protoPrefixStep_chunked_ct1Sampled_mergeField hdv0 hlen_le hcan hphys hslots
        refine reaches_with_cst16_niche cst16_off0Atom h_ro_cst16_0 (fun hro_al hro_b => ?_)
        sym_steps to 0xc0; sym_bind_regs rbc0
        rw [leBytes128_cst16NicheBytes]
        refine Reaches.mono_pre
          (Entails.trans (by sep_frame; exact Entails.rfl :
            _ ⊢ _ ∗ ptsTo (pl.atomAddr cst16_off0Atom.id) .discarded cst16NicheBytes)
            (sepConj_elim_left _ _))
          (Reaches.mono_pre (by dsimp only [SavedFrame128X24]; sep_perm)
            (cs_loop deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
              ⟨hcode, hcode_uc, hcode_enc, hcode_dec, hcode_auth, h_ro_cst8_48, hven, hven_uc, hven_enc,
               hven_dec, hven_auth, hgrow_min, hsp0, hsp_bound, hbs_max, hdv0, Nat.le_of_lt hlt0, hlen_le⟩
              hr0_sub (rest0.length - (rest0.length - len.toNat)) msg rest0 physAvail slotsAvail rbc0
              (Nat.le_refl _) (Nat.le_refl _) (by omega) rfl rfl rfl rfl (sub_len_bv_u hr0_lt64 hlen_le)
              rfl rfl ((CsAboveX24.refl rb0).of_sym_call rbc0 hcs) rfl hb0))
      · have hlt_len : rest0.length < len.toNat := by
          have : ¬ (len.toNat ≤ rest0.length) := fun hle => by
            have := (subs_hs_iff_le hr0_lt64).mpr hle; simp [this] at hhs
          omega
        have hlin := entry_err_len_is_linear hdv0 hlt_len hcan
        subst hlin
        obtain ⟨e, hmm⟩ := mergeMessage_of_bin_none protoPrefixStep_chunked_ct1Sampled_mergeField
          (show mergeMessageBin csMf .lengthDelimited msg bs 98 = none by
            unfold mergeMessageBin; simp [hdv0, Except.toOption, hlt_len])
        dsimp only [msgPhysNeedU, msgSlotsNeedU] at hphys hslots
        unfold mergePhysNeed at hphys; rw [hmm] at hphys; dsimp only at hphys
        unfold mergeSlotsNeed mergePhysNeed at hslots; rw [hmm] at hslots; dsimp only at hslots
        sym_steps to 0x70; simp only [BitVec.add_assoc]
        sep_rw [Entails.of_eq (uninit_8_eq ((rb0.sp - 128#64) + 16#64) 0x8000000000000007#64)]
        sym_bind_regs rb70
        refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl)
          (Reaches.mono_pre (by dsimp only [SavedFrame128X24]; sep_perm)
            (cs_err70 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited msg
              (leBytes64 0x8000000000000007#64) physAvail slotsAvail e rb0 rb70 hcode hven hmm hsp0 hsp_bound
              rfl rfl ((CsAboveX24.refl rb0).of_sym_call rb70 hcs)
              (nonown_init_8 0x8000000000000007#64 7) (by omega) (by omega)
              (by dsimp only [msgPhysNeedU]; unfold mergePhysNeed; rw [hmm]; dsimp only; omega)
              (by dsimp only [msgSlotsNeedU]; unfold mergeSlotsNeed mergePhysNeed; rw [hmm]; dsimp only; omega)))

end Ct1Sampled

/-- Verified `0-sorry` `AbiCallOk` contract for
`prost::encoding::message::merge<V1State.Chunked.Ct1Sampled>` (`depth = 99`, `maxStack = 3`). -/
theorem merge_chunked_ct1_sampled_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrProtoCodecDeps onExit pl ctx m)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : V1State.Chunked.Ct1Sampled) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (wt : WireType)
    (hbs_max : bs.length ≤ deps.maxWireLen)
    (hvec_max : chunkedCt1SampledMaxVecLen msg + bs.length ≤ deps.maxVecCap)
    (hgrow_min : 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
    (hcode : ctx ⊢ CodeAtomLoaded mergeChunkedCt1SampledAtom pl)
    (hcode_uc : ctx ⊢ CodeAtomLoaded mergeUnchunkedCt1SentAtom pl)
    (hcode_enc : ctx ⊢ CodeAtomLoaded mergePolyEncoderAtom pl)
    (hcode_dec : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl)
    (hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl)
    (h_ro_cst16_0 : ctx ⊢ RODataAtomLoaded cst16_off0Atom pl)
    (h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl)
    (hven : AtomNoVeneers pl mergeChunkedCt1SampledAtom.id chunkedCt1SampledCallOffs)
    (hven_uc : AtomNoVeneers pl mergeUnchunkedCt1SentAtom.id unchunkedCt1SentCallOffs)
    (hven_enc : AtomNoVeneers pl mergePolyEncoderAtom.id polyEncoderCallOffs)
    (hven_dec : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs)
    (hven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergeChunkedCt1SampledAtom.id) ctx
      (prostMessageMergeSpec ChunkedCt1SampledPBOwn
        V1State.Chunked.Ct1Sampled.mergeField
        m.Heap m.Block wt 99 3 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (mergePhysNeed V1State.Chunked.Ct1Sampled.mergeField deps.stepPhys deps.errPhys 3 wt msg bs 99)
        (mergeSlotsNeed V1State.Chunked.Ct1Sampled.mergeField deps.stepSlots deps.errSlots 3 wt msg bs 99)
        (deps.levelStackNeed 2)) :=
  merge_chunked_ct1_sampled_unified_atom_ok (spqrProtoCodecDepsToU deps)
    msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt
    hbs_max hvec_max (fun _ => hgrow_min) (fun h => nomatch h)
    hcode hcode_uc hcode_enc hcode_dec hcode_auth h_ro_cst16_0 h_ro_cst8_48
    hven hven_uc hven_enc hven_dec hven_auth

end LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCS
