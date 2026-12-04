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
public import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedHSBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append
import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame
import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedHSTags
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked

/-!
# SPQR v1.6.0 `Chunked::HeaderSent` `prost::encoding::message::merge` Proof (`ProtoMergeChunkedHS`)

Proves `0-sorry` `AbiCallOk` contract matching `prostMessageMergeSpec` for
`V1State.Chunked.HeaderSent` (`depth = 99`, `maxStack = 3`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedHS

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs ptsTo ptsToU64
  ptsToUninit regsOwn StackBelow Reaches sepConj_elim_left sepExists_intro
  pure_sepConj_intro_left bupd_mono length_leBytes64)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (pbToProtoPolyEncoder pbToProtoPolyDecoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr
  decodeVarint decodeKey checkWireType skipField mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (decodeVarint_length_lt mergeMessageBin
  protoPrefixStep_chunked_headerSent_mergeField)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrNestedByteVecOwn ProtoPolyEncoderOwn ProtoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (PolynomialEncoderPBOwn OptPolyEncoderPBOwn
  PolynomialDecoderPBOwn OptPolyDecoderPBOwn UnchunkedEkSentPBOwn OptUnchunkedEkSentPBOwn
  ChunkedHeaderSentPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn prostMessageMergeSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeAuthenticatorAtom mergePolyDecoderAtom
  mergePolyEncoderAtom mergeChunkedHeaderSentAtom decodeVarint_suffix skipField_suffix
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6 decodeKey_err_of_zero_tag
  decodeKey_ok_of_checks ProstSubCursorOwn prostSubCursorOwn_init prostErrStepPhys prostErrStepSlots
  prostDecodeErrOwn_mono mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers veneerAt_of_all SpqrProtoCodecDeps
  mergeMessage_of_bin_none prostSubCursorOwn_finish_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (CsAboveX25 SavedFrame144X25 regs_x24_norm
  regs_with_x0 regs_with_x0_x1 wt_ne2_of_branch wt_eq2_of_branch subs_hs_iff_le ofNat_le_iff
  ofNat_lt_iff ofNat_eq_iff wt_not_lt6 wt_lt6 w_lsr3_eq w_lsr3_trunc_eq err_ptr_ne_zero
  reaches_forget_sub_cursor reaches_forget_buf_cursor refold_sub_cursor join_pts_8_8 join_pts_8_1_1
  uninit_8_eq uninit_8_8_eq uninit_9_1_eq nonown_init_8 nonown_init_append cap_add_one_ne_zero)
open LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch (authenticatorCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec (polyDecoderCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc (polyEncoderCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedHSBase (chunkedHeaderSentCallOffs
  chunkedHeaderSentMaxVecLen chunkedHS_mergeMessage_vec_le q0ZeroNeg1Bytes q0ZeroNeg1_w128_eq
  uninit64_split16_48 uninit16_48_join64 spFrame144_bounds reaches_forget_sp16
  byteVec_open byteVec_close hsPost OuterCtx HsOuterIH hs_err7c hs_err70)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedHSTags (reaches_with_cst16_off10
  reaches_optPrefix_to_uninit reaches_optEkSent_to_uninit nestedVec_open nestedVec_close
  OuterStep hsOuterAt hs_outer_tag3_at114 hs_outer_tag2_at148 hs_outer_tag1_at17c)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU LoopBudgetU prostMessageMergeUnifiedSpec
  PolyDecFlexOwn PolyEncFlexOwn SpqrProtoCodecDepsU
  sub_decode_varint_u_ok sub_skip_field_u_ok
  loopBudgetU_init loopBudgetU_has_step_lin
  loopU_err_of_eof loopU_exit_ok loopU_err_of_dk loopU_err_of_field
  loopU_ok_of_field loopU_step_not_canon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (spqrProtoCodecDepsToU
  stackNeedU_frame_le stackNeedU_varint_le need_ge_varint_u loopBudgetU_varint_le
  entry_err_wt_is_linear entry_err_dv_is_linear entry_err_len_is_linear
  entry_dv_ok_or_lin sub_len_bv_u UcEkSentFlexOwn chunkedHSStepCanon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked (polyDecFlexOwn_default_of_stps
  polyEncFlexOwn_default_of_stps ucEkSentFlexOwn_default_of_stps)
open LibsignalBinary.Generated.Spqr (cst8_off48Atom cst16_off10Atom)

export ProtoMergeChunkedHSBase (chunkedHeaderSentCallOffs
  chunkedHeaderSentMaxVecLen chunkedHS_mergeMessage_vec_le)

section ChunkedHeaderSent

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : V1State.Chunked.HeaderSent) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

private theorem to_hs_err70 (hlin : mode = .linear) {P : SepProp} {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 rb70 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) (curM : V1State.Chunked.HeaderSent) (sub initBytes : List (BitVec 8))
    (pa sa : Nat) (e : DecodeErr)
    (hmm : mergeMessage V1State.Chunked.HeaderSent.mergeField .lengthDelimited msg bs 99 = .error e)
    (hrb_sp : rb70.sp = rb0.sp - 144#64) (hcs70 : CsAboveX25 rb0 rb70)
    (hinit : initBytes.length ≤ 48 ∧ 8 ≤ initBytes.length ∧
      ∃ k : Nat, k < 11 ∧ initBytes.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k))
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode V1State.Chunked.HeaderSent.mergeField chunkedHSStepCanon deps.stepPhys deps.errPhys 3 .lengthDelimited () msg bs 99 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode V1State.Chunked.HeaderSent.mergeField chunkedHSStepCanon deps.stepSlots deps.errSlots 3 .lengthDelimited () msg bs 99 ≤ sa - prostErrStepSlots)
    (hperm : P ⊢ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs sub ∗
      (ptsTo (rb0.sp - 144#64) .full q0ZeroNeg1Bytes ∗
        (ctx ∗ regsOwn rb70 ∗ StackBelow (rb0.sp - 144#64) (deps.stackNeedU 2 5600 - 144) ∗
          ptsTo ((rb0.sp - 144#64) + 16#64) .full initBytes ∗
          ptsToUninit (((rb0.sp - 144#64) + 16#64) + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗
          SavedFrame144X25 (rb0.sp - 144#64) rb0 ∗ ChunkedHeaderSentPBOwn block msgPtr .full curM ∗
          ptsTo dataPtr dq bs ∗ heap pa sa))) :
    Reaches onExit (pl.atomAddr mergeChunkedHeaderSentAtom.id + 0x70#64) P
      (hsPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) :=
  reaches_forget_sub_cursor hperm <|
    reaches_forget_sp16 (rb0.sp - 144#64) (by decide : q0ZeroNeg1Bytes.length = 16)
      (by sep_frame; exact Entails.rfl) <| Reaches.mono_pre (by sep_perm)
        (hs_err70 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail hlin
          .lengthDelimited curM initBytes pa sa e rb0 rb70 oc.hcode oc.hven hmm oc.hsp0 oc.hsp_bound
          hrb_sp hcs70 hinit hp_step hs_step hpa' hsa')

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 380000 in
private theorem hs_outer_dispatch {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) (fuel : Nat)
    (ih : HsOuterIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : V1State.Chunked.HeaderSent) (cur rest : List (BitVec 8))
    (keyVal : BitVec 64) (wt_f : WireType) (curPhys curSlots : Nat) (rb : MachineRegs)
    (st : OuterStep deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail oc fuel curM cur curPhys curSlots rb)
    (hlt_dv : rest.length < cur.length) (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hwt2 : ((keyVal &&& 7#64) == 2#64) = true ↔ wt_f = .lengthDelimited)
    (hdk : decodeKey cur = .ok (((keyVal.truncate 32) >>> 3, wt_f), rest)) (hx0 : rb.x0 = keyVal &&& 7#64)
    (hx1 : rb.x1 = BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal.truncate 32) >>> 3))) :
    hsOuterAt deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail 0xe4#64 rb0 rb
      (ChunkedHeaderSentPBOwn block msgPtr .full curM) rest curPhys curSlots := by
  unfold hsOuterAt
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le
  have hcur_le := st.hcur_le; have hvec_cur := st.hvec_cur; have hfuel := st.hfuel
  have ⟨hsp_al, hsp16, _, _, _, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
  have hv1a4 := veneerAt_of_all oc.hven (off := 0x1a4); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  conv in regsOwn _ => rw [st.rb_x0_x1_eq deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail hx0 hx1]
  sym_steps to 0xe8; sym_branch htag1
  · have ht1 : (keyVal.truncate 32) >>> 3 = 1#32 := by rw [← w_lsr3_eq]; simpa using htag1
    rw [ht1] at hdk; sym_open_inv [ChunkedHeaderSentPBOwn] as ⟨hb176⟩
    rcases huc : curM.uc with _ | u
    · dsimp only [OptUnchunkedEkSentPBOwn]; sym_open_inv as ⟨tail72, hb80, ht72⟩
      sym_steps to 0x16c
      refine reaches_optEkSent_to_uninit msgPtr ht72 (by unfold ptsToU64 at *; sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x17c; sym_bind_regs rb17c
      have hdef_u : curM.uc.getD default = default := by rw [huc]; rfl
      have ht40 : ((tail72.drop 24).take 40).length = 40 := by simp [ht72]
      refine Reaches.mono_pre ?_ (hs_outer_tag1_at17c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc fuel ih
        curM cur rest keyVal wt_f (mode == .canon) curPhys curSlots rb17c
        (st.withRegs deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail rb17c rfl rfl rfl rfl rfl rfl rfl (st.hcs0.of_step rb17c))
        hb176 (fun h => ⟨huc, by simp [h]⟩) hlt_dv hwt2 hdk rfl)
      rw [hdef_u, show leBytes128 (Defs.vecNoneNicheWord ++ 0#64) = q0ZeroNeg1Bytes by decide]
      sep_rw [ucEkSentFlexOwn_default_of_stps (mode == .canon) block msgPtr ((tail72.drop 24).take 40) hb80 ht40]; sep_perm
    · have hlin : mode = .linear := loopU_step_not_canon st.hgt hdk
        (by simp [chunkedHSStepCanon, huc]) st.hb
      subst hlin
      dsimp only [OptUnchunkedEkSentPBOwn]; sym_open_inv [UnchunkedEkSentPBOwn] as ⟨hb80⟩
      sep_rw [byteVec_open block msgPtr u.dk]; sym_open_inv as ⟨cap, hcap63⟩
      sym_steps to 0x168; sym_branch hcmn1
      · sym_bind_regs rb17c; have hdef_u : curM.uc.getD default = u := by rw [huc]; rfl
        refine Reaches.mono_pre ?_ (hs_outer_tag1_at17c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc fuel ih
          curM cur rest keyVal wt_f false curPhys curSlots rb17c
          (st.withRegs deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail rb17c rfl rfl rfl rfl rfl rfl rfl (st.hcs0.of_step rb17c))
          hb176 (fun h => nomatch h) hlt_dv hwt2 hdk rfl)
        rw [hdef_u, show UcEkSentFlexOwn false block msgPtr u = UnchunkedEkSentPBOwn block msgPtr .full u from rfl]
        sep_rw [byteVec_close block msgPtr u.dk cap hcap63]
        sep_rw [(pure_sepConj_intro_left hb80 Entails.rfl :
          (Defs.SpqrByteVecOwn block msgPtr .full u.dk ∗ ProtoPBDefs.OptProtoAuthenticatorOwn block (msgPtr + 0x18#64) .full u.auth ∗
            ptsToU64 (msgPtr + 0x48#64) .full u.epoch) ⊢ UnchunkedEkSentPBOwn block msgPtr .full u)]
        unfold UnchunkedEkSentPBOwn; sep_perm
      · exfalso; exact cap_add_one_ne_zero hcap63 (by simpa using hcmn1)
  · have ht1_ne : (keyVal.truncate 32) >>> 3 ≠ 1#32 := by rw [← w_lsr3_eq]; simpa using htag1
    sym_steps to 0xf0; sym_branch htag2
    · have ht2 : (keyVal.truncate 32) >>> 3 = 2#32 := by rw [← w_lsr3_eq]; simpa using htag2
      rw [ht2] at hdk; sym_open_inv [ChunkedHeaderSentPBOwn] as ⟨hb176⟩
      rcases hek : curM.sendingEk with _ | enc
      · dsimp only [OptPolyEncoderPBOwn]; sym_open_inv as ⟨tail48, hb56, ht48⟩
        sym_steps to 0x138
        refine reaches_optPrefix_to_uninit (msgPtr + 0x50#64) 52 48 ht48 (by decide) (by decide) (by decide) (by decide)
          (by unfold ptsToU64 at *; sep_frame; exact Entails.rfl) ?_
        sym_steps to 0x148; sym_bind_regs rb148
        have hdef_e : curM.sendingEk.getD default = default := by rw [hek]; rfl
        have hpad4 : (tail48.drop 44).length = 4 := by simp [ht48]
        have he32 : ((msgPtr + 0x50#64) + 16#64) + 16#64 = (msgPtr + 0x50#64) + 32#64 := by rw [BitVec.add_assoc]; rfl
        have he48 : ((msgPtr + 0x50#64) + 32#64) + 16#64 = (msgPtr + 0x50#64) + 48#64 := by rw [BitVec.add_assoc]; rfl
        refine Reaches.mono_pre ?_ (hs_outer_tag2_at148 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc fuel ih
          curM cur rest keyVal wt_f curPhys curSlots rb148
          (st.withRegs deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail rb148 rfl rfl rfl rfl rfl rfl rfl (st.hcs0.of_step rb148))
          hb176 (fun _ => hek) hlt_dv hwt_tr8 hdk rfl)
        rw [hdef_e, he32, he48]
        have hpe := polyEncFlexOwn_default_of_stps (mode == .canon) block (msgPtr + 0x50#64) (tail48.drop 44) hb56 hpad4
        unfold Carbon.ptsToU32 at hpe; sep_rw [hpe]; sep_perm
      · have hlin : mode = .linear := loopU_step_not_canon st.hgt hdk
          (by simp [chunkedHSStepCanon, hek]) st.hb
        subst hlin
        dsimp only [OptPolyEncoderPBOwn, PolynomialEncoderPBOwn, ProtoPolyEncoderOwn, pbToProtoPolyEncoder]
        sym_open_inv as ⟨pad4, hb56, hpad4⟩
        sep_rw [nestedVec_open block (msgPtr + 0x50#64) enc.pts]; sym_open_inv as ⟨cap, hcap63⟩
        sym_steps to 0x134; sym_branch hcmn1
        · sym_bind_regs rb148; have hdef_e : curM.sendingEk.getD default = enc := by rw [hek]; rfl
          refine Reaches.mono_pre ?_ (hs_outer_tag2_at148 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc fuel ih
            curM cur rest keyVal wt_f curPhys curSlots rb148
            (st.withRegs deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail rb148 rfl rfl rfl rfl rfl rfl rfl (st.hcs0.of_step rb148))
            hb176 (fun h => nomatch h) hlt_dv hwt_tr8 hdk rfl)
          rw [hdef_e, show PolyEncFlexOwn (BudgetMode.linear == BudgetMode.canon) block (msgPtr + 0x50#64) enc =
            PolynomialEncoderPBOwn block (msgPtr + 0x50#64) .full enc from rfl]
          sep_rw [nestedVec_close block (msgPtr + 0x50#64) enc.pts cap]
          have he_own : (SpqrNestedByteVecOwn block (msgPtr + 0x50#64) .full enc.pts ∗
              SpqrNestedByteVecOwn block ((msgPtr + 0x50#64) + 24#64) .full enc.polys ∗
              Carbon.ptsToU32 ((msgPtr + 0x50#64) + 48#64) .full enc.idx ∗
              ptsTo ((msgPtr + 0x50#64) + 52#64) .full pad4) ⊢ PolynomialEncoderPBOwn block (msgPtr + 0x50#64) .full enc := by
            unfold PolynomialEncoderPBOwn ProtoPolyEncoderOwn pbToProtoPolyEncoder
            refine Entails.trans ?_ (sepExists_intro _ pad4); exact pure_sepConj_intro_left ⟨hb56, hpad4⟩ Entails.rfl
          sep_rw [he_own]; sep_perm
        · exfalso; exact cap_add_one_ne_zero hcap63 (by simpa using hcmn1)
    · have ht2_ne : (keyVal.truncate 32) >>> 3 ≠ 2#32 := by rw [← w_lsr3_eq]; simpa using htag2
      sym_steps to 0xf8; sym_branch htag3_ne
      · have ht3_ne : (keyVal.truncate 32) >>> 3 ≠ 3#32 := by rw [← w_lsr3_eq]; simpa using htag3_ne
        have hlin : mode = .linear := loopU_step_not_canon st.hgt hdk
          (by simp [chunkedHSStepCanon, ht1_ne, ht2_ne, ht3_ne]) st.hb
        subst hlin
        have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin st.hgt rfl st.hb
        sym_steps to 0x1a4; have htr_wt := hwt_tr8.symm; have htr_tag := w_lsr3_trunc_eq keyVal
        have hsk_p : deps.skipPhys ≤ curPhys := by omega
        have hsk_s : deps.skipSlots ≤ curSlots := by omega
        have hneed_sk : deps.skipStack ≤ deps.stackNeedU 2 5600 - 144 := by dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
        sym_call (sub_skip_field_u_ok deps rfl wt_f ((keyVal.truncate 32) >>> 3) 98
          bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega))
        rcases hsk : skipField wt_f ((keyVal.truncate 32) >>> 3) rest 98 with esk | rest'
        · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
          sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
          sep_rw [prostDecodeErrOwn_mono block rb_ret.x0 (by decide : 0 ≤ 3)]
          have hmf : V1State.Chunked.HeaderSent.mergeField curM ((keyVal.truncate 32) >>> 3) wt_f rest 98 = .error esk := by
            simp only [V1State.Chunked.HeaderSent.mergeField, beq_iff_eq, ht1_ne, ht2_ne, ht3_ne, ↓reduceIte, Bind.bind, Except.bind, hsk]
          obtain ⟨_, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field
            protoPrefixStep_chunked_headerSent_mergeField oc.hdv0 oc.hlen_le st.hgt hdk hmf st.hloop_eq st.hb
          sym_steps to 0x1ac; sym_branch hcbz
          · exfalso; exact hbox_ne (by simpa using hcbz)
          · sym_steps to 0x7c; sym_bind_regs rb7c
            refine reaches_forget_sp16 (rb0.sp - 144#64) (by decide : q0ZeroNeg1Bytes.length = 16)
              (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
                (hs_err7c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
                  .lengthDelimited curM pa' sa' e rb0 rb7c hcode hmm oc.hsp0 oc.hsp_bound rfl
                  (st.hcs0.of_sym_call rb7c hcs) (by omega) (by omega)))
        · dsimp only; sym_open_inv as ⟨hx0_sk⟩; have ⟨hle_sk, _⟩ := skipField_suffix hsk
          have hmf : V1State.Chunked.HeaderSent.mergeField curM ((keyVal.truncate 32) >>> 3) wt_f rest 98 = .ok (curM, rest') := by
            simp only [V1State.Chunked.HeaderSent.mergeField, beq_iff_eq, ht1_ne, ht2_ne, ht3_ne, ↓reduceIte, Bind.bind, Except.bind, hsk]
          have ⟨hloop', hb'⟩ := loopU_ok_of_field (mode := .linear) protoPrefixStep_chunked_headerSent_mergeField st.hgt hdk hmf
            (costP := 0) (costS := 0) (nextF := ()) (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun h => nomatch h)
            (Nat.sub_le _ _) (Nat.sub_le _ _) st.hloop_eq st.hb
          conv in regsOwn _ => rw [regs_with_x0 hx0_sk]
          sym_steps to 0xb0; sym_bind_regs rbNext
          exact Reaches.mono_pre (by sep_perm)
            (ih curM rest' curPhys curSlots rbNext (by omega) (by omega) (by omega)
              rfl rfl rfl rfl rfl rfl rfl (st.hcs0.of_sym_call rbNext hcs) hloop' hb')
      · have ht3 : (keyVal.truncate 32) >>> 3 = 3#32 := by rw [← w_lsr3_eq]; simpa using htag3_ne
        rw [ht3] at hdk; sym_open_inv [ChunkedHeaderSentPBOwn] as ⟨hb176⟩
        rcases hct1 : curM.receivingCt1 with _ | dec
        · dsimp only [OptPolyDecoderPBOwn]; sym_open_inv as ⟨tail32, hb40, ht32⟩
          sym_steps to 0x108
          refine reaches_optPrefix_to_uninit (msgPtr + 0x88#64) 33 32 ht32 (by decide) (by decide) (by decide) (by decide)
            (by unfold ptsToU64 at *; sep_frame; exact Entails.rfl) ?_
          sym_steps to 0x114; sym_bind_regs rb114
          have hdef_d : curM.receivingCt1.getD default = default := by rw [hct1]; rfl
          have hpad7 : (tail32.drop 25).length = 7 := by simp [ht32]
          have hd32 : ((msgPtr + 0x88#64) + 16#64) + 16#64 = (msgPtr + 0x88#64) + 32#64 := by rw [BitVec.add_assoc]; rfl
          refine Reaches.mono_pre ?_ (hs_outer_tag3_at114 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc fuel ih
            curM cur rest keyVal wt_f curPhys curSlots rb114
            (st.withRegs deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail rb114 rfl rfl rfl rfl rfl rfl rfl (st.hcs0.of_step rb114))
            hb176 (fun _ => hct1) hlt_dv hwt_tr8 hdk rfl)
          rw [hdef_d, hd32]
          sep_rw [polyDecFlexOwn_default_of_stps (mode == .canon) block (msgPtr + 0x88#64) (tail32.drop 25) hb40 hpad7]; sep_perm
        · have hlin : mode = .linear := loopU_step_not_canon st.hgt hdk
            (by simp [chunkedHSStepCanon, hct1]) st.hb
          subst hlin
          dsimp only [OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, ProtoPolyDecoderOwn, pbToProtoPolyDecoder]
          sym_open_inv as ⟨pad7, hb40, hpad7⟩
          sep_rw [nestedVec_open block (msgPtr + 0x88#64) dec.pts]; sym_open_inv as ⟨cap, hcap63⟩
          sym_steps to 0x104; sym_branch hcmn1
          · sym_bind_regs rb114; have hdef_d : curM.receivingCt1.getD default = dec := by rw [hct1]; rfl
            refine Reaches.mono_pre ?_ (hs_outer_tag3_at114 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc fuel ih
              curM cur rest keyVal wt_f curPhys curSlots rb114
              (st.withRegs deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail rb114 rfl rfl rfl rfl rfl rfl rfl (st.hcs0.of_step rb114))
              hb176 (fun h => nomatch h) hlt_dv hwt_tr8 hdk rfl)
            rw [hdef_d, show PolyDecFlexOwn (BudgetMode.linear == BudgetMode.canon) block (msgPtr + 0x88#64) dec =
              PolynomialDecoderPBOwn block (msgPtr + 0x88#64) .full dec from rfl]
            sep_rw [nestedVec_close block (msgPtr + 0x88#64) dec.pts cap]
            have hd_own : (SpqrNestedByteVecOwn block (msgPtr + 0x88#64) .full dec.pts ∗
                Carbon.ptsToU32 ((msgPtr + 0x88#64) + 24#64) .full dec.ptsNeeded ∗
                Carbon.ptsToU32 ((msgPtr + 0x88#64) + 28#64) .full dec.polys ∗
                Carbon.ptsToU8 ((msgPtr + 0x88#64) + 32#64) .full (if dec.isComplete then 1#8 else 0#8) ∗
                ptsTo ((msgPtr + 0x88#64) + 33#64) .full pad7) ⊢ PolynomialDecoderPBOwn block (msgPtr + 0x88#64) .full dec := by
              unfold PolynomialDecoderPBOwn ProtoPolyDecoderOwn pbToProtoPolyDecoder
              refine Entails.trans ?_ (sepExists_intro _ pad7); exact pure_sepConj_intro_left ⟨hb40, hpad7⟩ Entails.rfl
            sep_rw [hd_own]; sep_perm
          · exfalso; exact cap_add_one_ne_zero hcap63 (by simpa using hcmn1)

set_option linter.unusedSectionVars false in
private theorem hs_outer_key_checks {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) (fuel : Nat)
    (ih : HsOuterIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : V1State.Chunked.HeaderSent) (cur rest : List (BitVec 8))
    (keyVal : BitVec 64) (curPhys curSlots : Nat) (rb : MachineRegs)
    (st : OuterStep deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail oc fuel curM cur curPhys curSlots rb)
    (hdv_k : decodeVarint cur = .ok (keyVal, rest)) (hx0 : rb.x0 = 0#64) (hx1 : rb.x1 = keyVal) :
    hsOuterAt deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail 0xc4#64 rb0 rb
      (ChunkedHeaderSentPBOwn block msgPtr .full curM) rest curPhys curSlots := by
  unfold hsOuterAt
  have hcode := oc.hcode; have ⟨_, _, _, _, herr16, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hlt_dv := decodeVarint_length_lt hdv_k
  conv in regsOwn _ => rw [st.rb_x0_x1_eq deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail hx0 hx1]
  sym_steps to 0xcc; sym_branch hhi32
  · obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ := loopU_err_of_dk protoPrefixStep_chunked_headerSent_mergeField
      oc.hdv0 oc.hlen_le st.hgt (decodeKey_err_of_hi32 hdv_k (by simpa using hhi32)) st.hloop_eq st.hb
    subst hlin
    sym_steps to 0x70
    sep_rw [Entails.of_eq (join_pts_8_8 ((rb0.sp - 144#64) + 16#64) 0x8000000000000004#64 keyVal herr16),
            Entails.of_eq (uninit_8_8_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000004#64 keyVal)]; sym_bind_regs rb70
    exact to_hs_err70 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl oc curM rest
      (leBytes64 0x8000000000000004#64 ++ leBytes64 keyVal) curPhys curSlots e hmm rfl (st.hcs0.of_step rb70)
      (nonown_init_append 0x8000000000000004#64 (leBytes64 keyVal) 4 (by rw [length_leBytes64]; decide))
      (by omega) (by omega) (by omega) (by omega) (by sep_perm)
  · have hhi_eq : keyVal >>> 32 = 0#64 := by simpa using hhi32
    sym_steps to 0xd8; sym_branch hwt6
    · obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ := loopU_err_of_dk protoPrefixStep_chunked_headerSent_mergeField
        oc.hdv0 oc.hlen_le st.hgt (decodeKey_err_of_wt_ge6 hdv_k hhi_eq (wt_not_lt6 (by simpa using hwt6))) st.hloop_eq st.hb
      subst hlin
      sym_steps to 0x70
      sep_rw [Entails.of_eq (join_pts_8_8 ((rb0.sp - 144#64) + 16#64) 0x8000000000000003#64 (keyVal &&& 7#64) herr16),
              Entails.of_eq (uninit_8_8_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000003#64 (keyVal &&& 7#64))]; sym_bind_regs rb70
      exact to_hs_err70 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl oc curM rest
        (leBytes64 0x8000000000000003#64 ++ leBytes64 (keyVal &&& 7#64)) curPhys curSlots e hmm rfl (st.hcs0.of_step rb70)
        (nonown_init_append 0x8000000000000003#64 (leBytes64 (keyVal &&& 7#64)) 3 (by rw [length_leBytes64]; decide))
        (by omega) (by omega) (by omega) (by omega) (by sep_perm)
    · have hwt_lt : (keyVal &&& 7#64).toNat < 6 := wt_lt6 (by simpa using hwt6)
      sym_steps to 0xe0; sym_branch htag0
      · have ht0 : (keyVal.truncate 32) >>> 3 = 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
        obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ := loopU_err_of_dk protoPrefixStep_chunked_headerSent_mergeField
          oc.hdv0 oc.hlen_le st.hgt (decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt ht0) st.hloop_eq st.hb
        subst hlin
        sym_steps to 0x70
        sep_rw [Entails.of_eq (uninit_8_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000005#64)]; sym_bind_regs rb70
        exact to_hs_err70 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl oc curM rest
          (leBytes64 0x8000000000000005#64) curPhys curSlots e hmm rfl (st.hcs0.of_step rb70)
          (nonown_init_8 0x8000000000000005#64 5) (by omega) (by omega) (by omega) (by omega) (by sep_perm)
      · have htag_ne0 : (keyVal.truncate 32) >>> 3 ≠ 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
        obtain ⟨wt_f, hwt_tr8, _hwt0, hwt2, hdk⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
        sym_bind_regs rbe4
        exact Reaches.mono_pre (by sep_perm)
          (hs_outer_dispatch deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc fuel ih
            curM cur rest keyVal wt_f curPhys curSlots rbe4
            (st.withRegs deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail rbe4 rfl rfl rfl rfl rfl rfl rfl (st.hcs0.of_step rbe4))
            hlt_dv hwt_tr8 hwt2 hdk rfl rfl)

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 390000 in
private theorem hs_outer_loop {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) (fuel : Nat) :
    HsOuterIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel := by
  refine Nat.strongRecOn fuel (fun fuel ih_strong curM cur curPhys curSlots rb
    hfuel hcur_le hvec_cur hrb_sp hx19 hx20 hx21 hx22 hx23 hx24 hcs0 hloop_eq hb => ?_)
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hmax_lt := deps.h_maxWireLen_lt
  have ⟨hsp_al, _, _, _, _, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
  have hvc0 := veneerAt_of_all oc.hven (off := 0xc0); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hcur_lt64 : cur.length < 2 ^ 64 := by omega
  have hlim_lt64 : rest0.length - len.toNat < 2 ^ 64 := by omega
  sym_open_inv [ProstSubCursorOwn, ProstBufCursorOwn]
  conv in regsOwn _ => rw [regs_x24_norm hrb_sp hx19 hx20 hx21 hx22 hx23 hx24]
  sym_steps to 0xb8; sep_rw [refold_sub_cursor bufPtrPtr slicePtr dataPtr bs cur ⟨‹_›, ‹_›, ‹_›⟩ ⟨‹_›, ‹_›, ‹_›⟩]
  sym_branch hls
  · sym_branch hne
    · have hle_lim : cur.length ≤ rest0.length - len.toNat := by simpa [ofNat_le_iff hcur_lt64 hlim_lt64] using hls
      have hne_lim : cur.length ≠ rest0.length - len.toNat := by simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using hne
      obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ := loopU_err_of_eof
        protoPrefixStep_chunked_headerSent_mergeField oc.hdv0 oc.hlen_le hle_lim hne_lim hloop_eq hb
      subst hlin
      sym_steps to 0x70
      sep_rw [Entails.of_eq (uninit_8_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000008#64)]; sym_bind_regs rb70
      exact to_hs_err70 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl oc curM cur
        (leBytes64 0x8000000000000008#64) curPhys curSlots e hmm rfl (hcs0.of_step rb70)
        (nonown_init_8 0x8000000000000008#64 8) (by omega) (by omega) (by omega) (by omega) (by sep_perm)
    · have heq_lim : cur.length = rest0.length - len.toNat := by simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using hne
      have ⟨hmm, hpa_ok, hsa_ok⟩ := loopU_exit_ok
        protoPrefixStep_chunked_headerSent_mergeField oc.hdv0 oc.hlen_le heq_lim hloop_eq hb
      sep_rw [prostSubCursorOwn_finish_ok bufPtrPtr slicePtr dataPtr bs rest0 cur len.toNat oc.hr0_sub oc.hr0_le oc.hlen_le heq_lim]
      sym_open_inv as ⟨_⟩
      refine reaches_forget_sp16 (rb0.sp - 144#64) (by decide : q0ZeroNeg1Bytes.length = 16)
        (by sep_frame; exact Entails.rfl) ?_
      sep_rw [Entails.of_eq (uninit16_48_join64 (rb0.sp - 144#64))]
      unfold hsPost prostMessageMergeUnifiedSpec; rw [hmm]
      rcases hcs0 with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
      dsimp only [SavedFrame144X25]; sym_steps; sym_stack_free; sym_ret
      refine Entails.trans ?_ (bupd_mono (sepExists_intro _ curPhys))
      refine Entails.trans ?_ (bupd_mono (sepExists_intro _ curSlots))
      have hp := And.intro (rfl : 0#64 = 0#64) (And.intro hpa_ok hsa_ok); sep_frame
  · have hgt : rest0.length - len.toNat < cur.length := by
      have : ¬ (cur.length ≤ rest0.length - len.toNat) := by
        simpa [ofNat_le_iff hcur_lt64 hlim_lt64, ofNat_lt_iff hlim_lt64 hcur_lt64] using hls
      omega
    have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps hgt hb; sym_steps to 0xc0
    have hneed_dv : deps.varintStack ≤ deps.stackNeedU 2 5600 - 144 :=
      stackNeedU_varint_le deps 2 5600 144 (by omega) (by omega)
    have hdv_ok : mode = .linear ∨ ∃ v r, decodeVarint cur = .ok (v, r) := by
      cases mode
      · exact Or.inl rfl
      · rcases hdv_c : decodeVarint cur with edv | ⟨v, r⟩
        · exfalso
          exact nomatch (loopU_err_of_dk protoPrefixStep_chunked_headerSent_mergeField oc.hdv0 oc.hlen_le hgt
            (by simp [decodeKey, hdv_c, Bind.bind, Except.bind, Except.toOption]) hloop_eq hb).1
        · exact Or.inr ⟨v, r, rfl⟩
    sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs cur curPhys curSlots (by omega) hdv_ok)
    rcases hdv_k : decodeVarint cur with edv | ⟨keyVal, rest⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
      sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 3)]
      obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ := loopU_err_of_dk
        protoPrefixStep_chunked_headerSent_mergeField oc.hdv0 oc.hlen_le hgt
        (by simp [decodeKey, hdv_k, Bind.bind, Except.bind, Except.toOption]) hloop_eq hb
      subst hlin
      conv in regsOwn _ => rw [regs_with_x0 hx0_ret]
      sym_steps to 0x7c; sym_bind_regs rb7c
      refine reaches_forget_sp16 (rb0.sp - 144#64) (by decide : q0ZeroNeg1Bytes.length = 16)
        (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
          (hs_err7c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
            .lengthDelimited curM pa' sa' e rb0 rb7c hcode hmm oc.hsp0 oc.hsp_bound rfl
            (hcs0.of_sym_call rb7c hcs) (by omega) (by omega)))
    · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩; sym_bind_regs rbc4
      exact Reaches.mono_pre (by sep_perm)
        (hs_outer_key_checks deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc
          (fuel - 1) (fun m' c' p' s' r' hf => ih_strong (fuel - 1) (by omega) m' c' p' s' r' hf)
          curM cur rest keyVal curPhys curSlots rbc4
          ⟨by omega, hcur_le, hvec_cur, hgt, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            hcs0.of_sym_call rbc4 hcs, hloop_eq, hb⟩
          hdv_k hx0_ret hx1_ret)

set_option maxHeartbeats 380000 in
/-- Unified `.linear`/`.canon` `0-sorry` `AbiCallOk` contract for
`prost::encoding::message::merge<V1State.Chunked.HeaderSent>` (`depth = 99`, `maxStack = 3`). -/
theorem merge_chunked_header_sent_unified_atom_ok (wt : WireType)
    (hbs_max : bs.length ≤ deps.maxWireLen)
    (hvec_max : chunkedHeaderSentMaxVecLen msg + bs.length ≤ deps.maxVecCap)
    (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
    (hcan : mode = .canon → (mergeMsgCanon V1State.Chunked.HeaderSent.mergeField chunkedHSStepCanon wt () msg bs 99).isSome = true)
    (hcode : ctx ⊢ CodeAtomLoaded mergeChunkedHeaderSentAtom pl)
    (hcode_pe : ctx ⊢ CodeAtomLoaded mergePolyEncoderAtom pl)
    (hcode_pd : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl)
    (hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl)
    (h_ro_cst16_10 : ctx ⊢ RODataAtomLoaded cst16_off10Atom pl)
    (h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl)
    (hven : AtomNoVeneers pl mergeChunkedHeaderSentAtom.id chunkedHeaderSentCallOffs)
    (hven_pe : AtomNoVeneers pl mergePolyEncoderAtom.id polyEncoderCallOffs)
    (hven_pd : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs)
    (hven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergeChunkedHeaderSentAtom.id) ctx
      (prostMessageMergeUnifiedSpec ChunkedHeaderSentPBOwn ChunkedHeaderSentPBOwn
        V1State.Chunked.HeaderSent.mergeField
        heap block wt 99 3 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (msgPhysNeedU mode V1State.Chunked.HeaderSent.mergeField chunkedHSStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99)
        (msgSlotsNeedU mode V1State.Chunked.HeaderSent.mergeField chunkedHSStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99)
        (deps.stackNeedU 2 5600)) := by
  have hv34 := veneerAt_of_all hven (off := 0x34); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [prostMessageMergeUnifiedSpec]
  sym_open_inv as ⟨hx0_wt, hx1_msg, hx2_buf, _hdepth, hbs_lt62, hphys, hslots⟩
  have hrb0 : rb0 = { rb0 with x1 := msgPtr, x2 := bufPtrPtr } := by cases rb0; subst hx1_msg hx2_buf; rfl
  have hneed144 : 144 ≤ deps.stackNeedU 2 5600 := stackNeedU_frame_le deps 2 5600 144 (by omega) (by omega)
  conv in regsOwn _ => rw [hrb0]
  sym_stack_alloc 144
  have ⟨hsp_al, hsp16, herr_al, herr48, _, herr10⟩ := spFrame144_bounds hsp0 hsp_bound
  sym_steps to 0x24; simp only [BitVec.add_assoc]
  sep_rw [Entails.of_eq (uninit64_split16_48 (rb0.sp - 144#64))]
  sym_branch hwt_ne2
  · have hwt_ne := wt_ne2_of_branch hx0_wt hwt_ne2
    have hlin : mode = .linear := entry_err_wt_is_linear hwt_ne hcan
    subst hlin
    have hmm : mergeMessage V1State.Chunked.HeaderSent.mergeField wt msg bs 99 =
        .error (.unexpectedWireType .lengthDelimited wt) := by
      simp [mergeMessage, checkWireType, Bind.bind, Except.bind, Ne.symm hwt_ne]
    dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hphys hslots
    rw [hmm] at hphys hslots; dsimp only at hphys hslots
    sym_steps to 0x70
    sep_rw [Entails.of_eq (join_pts_8_1_1 ((rb0.sp - 144#64) + 16#64) 0x8000000000000006#64 (rb0.x0.truncate 8) 2#8 herr10),
      Entails.of_eq (uninit_9_1_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000006#64 (rb0.x0.truncate 8) 2#8)]
    sym_bind_regs rb70
    refine reaches_forget_buf_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by dsimp only [SavedFrame144X25]; sep_perm)
      (hs_err70 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl wt msg
        (leBytes64 0x8000000000000006#64 ++ [rb0.x0.truncate 8, 2#8]) physAvail slotsAvail _
        rb0 rb70 hcode hven hmm hsp0 hsp_bound rfl ((CsAboveX25.refl rb0).of_step rb70)
        (nonown_init_append 0x8000000000000006#64 [rb0.x0.truncate 8, 2#8] 6 (by simp)) (by omega) (by omega)
        (by dsimp only [msgPhysNeedU, mergePhysNeed]; rw [hmm]; dsimp only; omega)
        (by dsimp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed]; rw [hmm]; dsimp only; omega)))
  · have hwt2 := wt_eq2_of_branch hx0_wt hwt_ne2; subst hwt2
    sep_rw [prostSubCursorOwn_init bufPtrPtr slicePtr dataPtr bs]; sym_steps to 0x34
    have ⟨hp_dv0, hs_dv0⟩ := need_ge_varint_u deps (by decide : 1 ≤ 3) hphys hslots
    have hneed_dv0 : deps.varintStack ≤ deps.stackNeedU 2 5600 - 144 :=
      stackNeedU_varint_le deps 2 5600 144 (by omega) (by omega)
    sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs bs physAvail slotsAvail hbs_max (entry_dv_ok_or_lin hcan))
    rcases hdv0 : decodeVarint bs with edv | ⟨len, rest0⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
      have hlin : mode = .linear := entry_err_dv_is_linear hdv0 hcan
      subst hlin
      sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 3)]
      have hmm : mergeMessage V1State.Chunked.HeaderSent.mergeField .lengthDelimited msg bs 99 = .error edv := by
        simp [mergeMessage, checkWireType, Bind.bind, Except.bind, hdv0]
      dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hphys hslots
      rw [hmm] at hphys hslots; dsimp only at hphys hslots
      conv in regsOwn _ => rw [regs_with_x0 hx0_ret]
      sym_steps to 0x7c; sym_bind_regs rb7c
      exact Reaches.mono_pre (by dsimp only [SavedFrame144X25, rb7c]; sep_perm)
        (hs_err7c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
          msg pa' sa' edv rb0 rb7c hcode hmm hsp0 hsp_bound rfl ((CsAboveX25.refl rb0).of_sym_call rb7c hcs)
          (by dsimp only [msgPhysNeedU, mergePhysNeed]; rw [hmm]; dsimp only; omega)
          (by dsimp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed]; rw [hmm]; dsimp only; omega))
    · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩; have ⟨hlt0, hr0_sub⟩ := decodeVarint_suffix hdv0
      have hr0_lt64 : rest0.length < 2 ^ 64 := by omega
      sym_open_inv [ProstSubCursorOwn, ProstBufCursorOwn]
      conv in regsOwn _ => rw [regs_with_x0_x1 hx0_ret hx1_ret]
      sym_steps to 0x48
      sep_rw [refold_sub_cursor bufPtrPtr slicePtr dataPtr bs rest0 ⟨‹_›, ‹_›, ‹_›⟩ ⟨‹_›, ‹_›, ‹_›⟩]
      sym_branch hhs
      · have hlen_le : len.toNat ≤ rest0.length := (subs_hs_iff_le hr0_lt64).mp (by simpa using hhs)
        have hb0 := loopBudgetU_init protoPrefixStep_chunked_headerSent_mergeField hdv0 hlen_le hcan hphys hslots
        let oc : OuterCtx deps bs rest0 len rb0 :=
          ⟨hcode, hcode_pe, hcode_pd, hcode_auth, h_ro_cst8_48, hven, hven_pe, hven_pd, hven_auth,
           hgrow_min, hsp0, hsp_bound, hbs_max, hdv0, hr0_sub, Nat.le_of_lt hlt0, hlen_le⟩
        refine reaches_with_cst16_off10 h_ro_cst16_10 fun hal_ro hbnd_ro => ?_
        have hro64 : (pl.atomAddr cst16_off10Atom.id).toNat + 16 ≤ 2 ^ 64 := by omega
        sym_steps to 0xb0
        rw [show leBytes128 (Defs.vecNoneNicheWord ++ 0#64) = q0ZeroNeg1Bytes by decide]
        sym_bind_regs rbb0
        refine Reaches.mono_pre (Entails.trans (by dsimp only [SavedFrame144X25]; sep_perm : _ ⊢
            ((ctx ∗ regsOwn rbb0 ∗ StackBelow (rb0.sp - 144#64) (deps.stackNeedU 2 5600 - 144) ∗
              ptsTo (rb0.sp - 144#64) .full q0ZeroNeg1Bytes ∗
              ptsToUninit ((rb0.sp - 144#64) + 16#64) 48 ∗ SavedFrame144X25 (rb0.sp - 144#64) rb0 ∗
              ChunkedHeaderSentPBOwn block msgPtr .full msg ∗
              ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest0 ∗ ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) ∗
             ptsTo (pl.atomAddr cst16_off10Atom.id) .discarded q0ZeroNeg1Bytes))
            (sepConj_elim_left _ _))
          (hs_outer_loop deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc
            (rest0.length - (rest0.length - len.toNat)) msg rest0 physAvail slotsAvail rbb0
            (Nat.le_refl _) (Nat.le_refl _) (by omega) rfl rfl rfl rfl (sub_len_bv_u hr0_lt64 hlen_le)
            rfl rfl ((CsAboveX25.refl rb0).of_sym_call rbb0 hcs) rfl hb0)
      · have hlt_len : rest0.length < len.toNat := by
          have : ¬ (len.toNat ≤ rest0.length) := fun hle => by
            have := (subs_hs_iff_le hr0_lt64).mpr hle; simp [this] at hhs
          omega
        have hlin : mode = .linear := entry_err_len_is_linear hdv0 hlt_len hcan
        subst hlin
        obtain ⟨e, hmm⟩ := mergeMessage_of_bin_none protoPrefixStep_chunked_headerSent_mergeField
          (show mergeMessageBin V1State.Chunked.HeaderSent.mergeField .lengthDelimited msg bs 98 = none by
            unfold mergeMessageBin; simp [hdv0, Except.toOption, hlt_len])
        dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hphys hslots
        rw [hmm] at hphys hslots; dsimp only at hphys hslots
        sym_steps to 0x70
        sep_rw [Entails.of_eq (uninit_8_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000007#64)]; sym_bind_regs rb70
        refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by dsimp only [SavedFrame144X25]; sep_perm)
          (hs_err70 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
            msg (leBytes64 0x8000000000000007#64) physAvail slotsAvail e rb0 rb70 hcode hven hmm hsp0 hsp_bound
            rfl ((CsAboveX25.refl rb0).of_sym_call rb70 hcs) (nonown_init_8 0x8000000000000007#64 7) (by omega) (by omega)
            (by dsimp only [msgPhysNeedU, mergePhysNeed]; rw [hmm]; dsimp only; omega)
            (by dsimp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed]; rw [hmm]; dsimp only; omega)))

end ChunkedHeaderSent

/-- Verified `0-sorry` `AbiCallOk` contract for
`prost::encoding::message::merge<V1State.Chunked.HeaderSent>` (`depth = 99`, `maxStack = 3`). -/
theorem merge_chunked_header_sent_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrProtoCodecDeps onExit pl ctx m)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : V1State.Chunked.HeaderSent) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (wt : WireType)
    (hbs_max : bs.length ≤ deps.maxWireLen)
    (hvec_max : chunkedHeaderSentMaxVecLen msg + bs.length ≤ deps.maxVecCap)
    (hgrow_min : 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
    (hcode : ctx ⊢ CodeAtomLoaded mergeChunkedHeaderSentAtom pl)
    (hcode_pe : ctx ⊢ CodeAtomLoaded mergePolyEncoderAtom pl)
    (hcode_pd : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl)
    (hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl)
    (h_ro_cst16_10 : ctx ⊢ RODataAtomLoaded cst16_off10Atom pl)
    (h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl)
    (hven : AtomNoVeneers pl mergeChunkedHeaderSentAtom.id chunkedHeaderSentCallOffs)
    (hven_pe : AtomNoVeneers pl mergePolyEncoderAtom.id polyEncoderCallOffs)
    (hven_pd : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs)
    (hven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergeChunkedHeaderSentAtom.id) ctx
      (prostMessageMergeSpec ChunkedHeaderSentPBOwn V1State.Chunked.HeaderSent.mergeField
        m.Heap m.Block wt 99 3 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (mergePhysNeed V1State.Chunked.HeaderSent.mergeField deps.stepPhys deps.errPhys 3 wt msg bs 99)
        (mergeSlotsNeed V1State.Chunked.HeaderSent.mergeField deps.stepSlots deps.errSlots 3 wt msg bs 99)
        (deps.levelStackNeed 2)) :=
  merge_chunked_header_sent_unified_atom_ok (spqrProtoCodecDepsToU deps) msgPtr bufPtrPtr slicePtr
    dataPtr dq msg bs physAvail slotsAvail wt hbs_max hvec_max (fun _ => hgrow_min)
    (fun h => nomatch h) hcode hcode_pe hcode_pd hcode_auth h_ro_cst16_10 h_ro_cst8_48
    hven hven_pe hven_pd hven_auth

end LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedHS
