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
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedKUBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedKUInner
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked

/-!
# SPQR v1.6.0 `Chunked::KeysUnsampled` `prost::encoding::message::merge` Proof (`ProtoMergeChunkedKU`)

Proves `0-sorry` `AbiCallOk` contract matching `prostMessageMergeSpec` for
`V1State.Chunked.KeysUnsampled` (`depth = 99`, `maxStack = 3`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedKU

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepExists_intro pure_sepConj_intro_left bupd_mono length_leBytes64)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType decodeVarint decodeKey checkWireType
  skipField mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (decodeVarint_length_lt mergeLoopBin
  mergeMessageBin protoPrefixStep_unchunked_keysUnsampled_mergeField
  protoPrefixStep_chunked_keysUnsampled_mergeField)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord ProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn
  UnchunkedKeysUnsampledPBOwn OptUnchunkedKeysUnsampledPBOwn ChunkedKeysUnsampledPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn prostMessageMergeSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeAuthenticatorAtom
  mergeChunkedKeysUnsampledAtom decodeVarint_suffix skipField_suffix
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6 decodeKey_err_of_zero_tag decodeKey_ok_of_checks
  ProstSubCursorOwn prostSubCursorOwn_init prostDecodeErrOwn_mono mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers veneerAt_of_all SpqrProtoCodecDeps
  mergeMessage_of_bin_none prostSubCursorOwn_finish_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (CsAboveX25 SavedFrame128X25
  regs_x24_norm regs_with_x0 regs_with_x0_x1 wt_ne2_of_branch wt_eq2_of_branch
  subs_hs_iff_le ofNat_le_iff ofNat_lt_iff ofNat_eq_iff wt_not_lt6 wt_lt6
  w_lsr3_eq w_lsr3_trunc_eq err_ptr_ne_zero reaches_forget_sub_cursor reaches_forget_buf_cursor
  refold_sub_cursor join_pts_8_8 join_pts_8_1_1 uninit_8_eq uninit_8_8_eq uninit_9_1_eq
  nonown_init_8 nonown_init_append spFrame_align16)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeOptMessage_err)
open LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch (authenticatorCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedKUBase (chunkedKeysUnsampledCallOffs
  cap_add_two_ne_zero split_uc_none_tail uc_some_none_intro protoAuth_open protoAuth_close
  w0_from_x8_tr8 ku_hcan_sc kuPost OuterCtx InnerCtx KuOuterIH ku_err80 ku_err78 ku_err268 ku_err25c)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedKUInner (ku_inner_loop)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU LoopBudgetU prostMessageMergeUnifiedSpec SpqrProtoCodecDepsU
  sub_decode_varint_u_ok sub_skip_field_u_ok
  loopBudgetU_init loopBudgetU_has_step_lin
  loopU_err_of_eof loopU_exit_ok loopU_err_of_dk loopU_err_of_field
  loopU_ok_of_field loopU_step_not_canon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (spqrProtoCodecDepsToU
  stackNeedU_frame_le stackNeedU_varint_le need_ge_varint_u loopBudgetU_varint_le
  entry_err_wt_is_linear entry_err_dv_is_linear entry_err_len_is_linear
  entry_dv_ok_or_lin sub_len_bv_u ucKeysUnsampledStepCanon chunkedKUStepCanon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked (innerBudgetU_init)
open LibsignalBinary.Generated.Spqr (cst8_off48Atom)

export ProtoMergeChunkedKUBase (chunkedKeysUnsampledCallOffs)

section ChunkedKeysUnsampled

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : V1State.Chunked.KeysUnsampled) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

private theorem ucOwn_of_some_auth (u : V1State.Unchunked.KeysUnsampled) (a : ProtoAuthenticator)
    (hau : u.auth = some a) (hb : msgPtr.toNat + 0x38 ≤ 2 ^ 64) :
    (ProtoAuthenticatorOwn block msgPtr .full a ∗ ptsToU64 (msgPtr + 0x30#64) .full u.epoch) ⊢
      UnchunkedKeysUnsampledPBOwn block msgPtr .full u := by
  unfold UnchunkedKeysUnsampledPBOwn OptProtoAuthenticatorOwn; rw [hau]
  exact pure_sepConj_intro_left hb Entails.rfl

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 380000 in
private theorem ku_outer_tag1_at114 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) (fuel : Nat)
    (ih : KuOuterIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : V1State.Chunked.KeysUnsampled) (cur rest : List (BitVec 8))
    (keyVal : BitVec 64) (wt_f : WireType) (curPhys curSlots : Nat) (rb : MachineRegs)
    (hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1) (hcur_le : cur.length ≤ rest0.length)
    (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
    (huc_can : mode = .canon → curM.uc = none)
    (hwt2 : ((keyVal &&& 7#64) == 2#64) = true ↔ wt_f = .lengthDelimited)
    (hdk : decodeKey cur = .ok ((1#32, wt_f), rest))
    (hrb_sp : rb.sp = rb0.sp - 128#64) (hx8 : rb.x8 = keyVal &&& 7#64)
    (hx19 : rb.x19 = bufPtrPtr) (hx20 : rb.x20 = msgPtr) (hx21 : rb.x21 = slicePtr)
    (hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat)) (hx23 : rb.x23 = vecNoneNicheWord)
    (hx24 : rb.x24 = 1#64) (hcs0 : CsAboveX25 rb0 rb)
    (hloop_eq : mergeLoopBin V1State.Chunked.KeysUnsampled.mergeField
        (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
      mergeLoopBin V1State.Chunked.KeysUnsampled.mergeField
        (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98)
    (hb : LoopBudgetU mode V1State.Chunked.KeysUnsampled.mergeField chunkedKUStepCanon
      deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 3 physAvail slotsAvail
      () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots) :
    Reaches onExit (pl.atomAddr mergeChunkedKeysUnsampledAtom.id + 0x114#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 128#64) (deps.stackNeedU 2 5600 - 128) ∗
        ptsToUninit (rb0.sp - 128#64) 48 ∗ SavedFrame128X25 (rb0.sp - 128#64) rb0 ∗
        UnchunkedKeysUnsampledPBOwn block msgPtr .full (curM.uc.getD default) ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (kuPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hmax_lt := deps.h_maxWireLen_lt
  have ⟨hsp_al, _, _, hsp10⟩ := spFrame_align16 128 oc.hsp0 oc.hsp_bound
  have hv120 := veneerAt_of_all oc.hven (off := 0x120); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 128#64, x8 := keyVal &&& 7#64, x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
        x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := vecNoneNicheWord, x24 := 1#64 } := by
    cases rb; subst hrb_sp hx8 hx19 hx20 hx21 hx22 hx23 hx24; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x118; sym_branch hwt_ne2
  · have hwt_ne : wt_f ≠ .lengthDelimited := fun heq => (by simpa using hwt_ne2 : keyVal &&& 7#64 ≠ 2#64) (beq_iff_eq.mp (hwt2.mpr heq))
    have hmm_in : mergeMessage V1State.Unchunked.KeysUnsampled.mergeField wt_f (curM.uc.getD default) rest 98 =
        .error (.unexpectedWireType .lengthDelimited wt_f) := by
      simp [mergeMessage, checkWireType, Bind.bind, Except.bind, Ne.symm hwt_ne]
    have hmf : V1State.Chunked.KeysUnsampled.mergeField curM 1#32 wt_f rest 98 = .error (.unexpectedWireType .lengthDelimited wt_f) := by
      simp only [V1State.Chunked.KeysUnsampled.mergeField, beq_self_eq_true, ↓reduceIte, mergeOptMessage_err hmm_in, Bind.bind, Except.bind]
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field
      protoPrefixStep_chunked_keysUnsampled_mergeField oc.hdv0 oc.hlen_le hgt hdk hmf hloop_eq hb
    subst hlin
    sym_steps to 0x25c
    sep_rw [Entails.of_eq (join_pts_8_1_1 (rb0.sp - 128#64) 0x8000000000000006#64 ((keyVal &&& 7#64).truncate 8) 2#8 hsp10),
      Entails.of_eq (uninit_9_1_eq (rb0.sp - 128#64) 0x8000000000000006#64 ((keyVal &&& 7#64).truncate 8) 2#8)]
    sym_bind_regs rb25c
    refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl)
      (Reaches.mono_pre (by dsimp only [ChunkedKeysUnsampledPBOwn, OptUnchunkedKeysUnsampledPBOwn]; sep_perm)
        (ku_err25c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
          .lengthDelimited { uc := some (curM.uc.getD default) }
          (leBytes64 0x8000000000000006#64 ++ [(keyVal &&& 7#64).truncate 8, 2#8])
          curPhys curSlots e rb0 rb25c hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_step rb25c)
          (nonown_init_append 0x8000000000000006#64 [(keyVal &&& 7#64).truncate 8, 2#8] 6 (by simp))
          (by omega) (by omega) (by omega) (by omega)))
  · have hwt_eq : wt_f = .lengthDelimited := hwt2.mp (beq_iff_eq.mpr (by simpa using hwt_ne2))
    subst hwt_eq; sym_steps to 0x120
    have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps hgt hb
    have hneed_dv : deps.varintStack ≤ deps.stackNeedU 2 5600 - 128 :=
      stackNeedU_varint_le deps 2 5600 128 (by omega) (by omega)
    have hdv_in_ok : mode = .linear ∨ ∃ v r, decodeVarint rest = .ok (v, r) := by
      cases mode
      · exact Or.inl rfl
      · rcases hdv_c : decodeVarint rest with edv | ⟨v, r⟩
        · exfalso
          have hmm_c : mergeMessage V1State.Unchunked.KeysUnsampled.mergeField .lengthDelimited (curM.uc.getD default) rest 98 = .error edv := by
            simp [mergeMessage, checkWireType, Bind.bind, Except.bind, hdv_c]
          have hmf_c : V1State.Chunked.KeysUnsampled.mergeField curM 1#32 .lengthDelimited rest 98 = .error edv := by
            simp only [V1State.Chunked.KeysUnsampled.mergeField, beq_self_eq_true, ↓reduceIte, mergeOptMessage_err hmm_c, Bind.bind, Except.bind]
          exact nomatch (loopU_err_of_field protoPrefixStep_chunked_keysUnsampled_mergeField
            oc.hdv0 oc.hlen_le hgt hdk hmf_c hloop_eq hb).1
        · exact Or.inr ⟨v, r, rfl⟩
    sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega) hdv_in_ok)
    rcases hdv_in : decodeVarint rest with edv | ⟨innerLen, innerRest0⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_in, hpa_sub, hsa_sub⟩
      have hmm_in : mergeMessage V1State.Unchunked.KeysUnsampled.mergeField .lengthDelimited (curM.uc.getD default) rest 98 = .error edv := by
        simp [mergeMessage, checkWireType, Bind.bind, Except.bind, hdv_in]
      have hmf : V1State.Chunked.KeysUnsampled.mergeField curM 1#32 .lengthDelimited rest 98 = .error edv := by
        simp only [V1State.Chunked.KeysUnsampled.mergeField, beq_self_eq_true, ↓reduceIte, mergeOptMessage_err hmm_in, Bind.bind, Except.bind]
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field
        protoPrefixStep_chunked_keysUnsampled_mergeField oc.hdv0 oc.hlen_le hgt hdk hmf hloop_eq hb
      subst hlin
      sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x1) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
      sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 2)]
      conv in regsOwn _ => rw [regs_with_x0 hx0_in]
      sym_steps to 0x128; sym_branch hcbnz
      · sym_bind_regs rb268
        exact Reaches.mono_pre (by dsimp only [ChunkedKeysUnsampledPBOwn, OptUnchunkedKeysUnsampledPBOwn, rb268]; sep_perm)
          (ku_err268 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
            .lengthDelimited { uc := some (curM.uc.getD default) } pa' sa' e rb0 rb268
            hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_sym_call rb268 hcs)
            (by omega) (by omega) (by omega) (by omega))
      · exfalso; exact hbox_ne (by simpa using hcbnz)
    · dsimp only; sym_open_inv as ⟨hx0_in, hx1_in⟩; have hlt_dvin := decodeVarint_length_lt hdv_in
      have hir_lt64 : innerRest0.length < 2 ^ 64 := by omega
      sym_open_inv [ProstSubCursorOwn, ProstBufCursorOwn] as ⟨hir_le, h1b, hir_sub, h2a, h2b, h2c⟩
      conv in regsOwn _ => rw [regs_with_x0_x1 hx0_in hx1_in]
      sym_steps to 0x13c
      sep_rw [refold_sub_cursor bufPtrPtr slicePtr dataPtr bs innerRest0 ⟨hir_le, h1b, hir_sub⟩ ⟨h2a, h2b, h2c⟩]
      sym_branch hhs_in
      · have hlen_in : innerLen.toNat ≤ innerRest0.length := (subs_hs_iff_le hir_lt64).mp (by simpa using hhs_in)
        let ic : InnerCtx deps msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen curPhys curSlots :=
          ⟨hcur_le, hgt, hdk, hdv_in, hir_sub, hir_le, hlen_in, huc_can, hloop_eq, hb⟩
        have hb_in0 := innerBudgetU_init
          (inMf := V1State.Unchunked.KeysUnsampled.mergeField) (inSc := ucKeysUnsampledStepCanon)
          (nextFOut := ()) (inF0 := ()) (inM0 := curM.uc.getD default)
          hgt hdk hdv_in hlen_in (ku_hcan_sc huc_can) hb
        sym_bind_regs rb158
        exact Reaches.mono_pre (by sep_perm)
          (ku_inner_loop deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc fuel ih ic hfuel
            (innerRest0.length - (innerRest0.length - innerLen.toNat))
            (curM.uc.getD default) innerRest0 curPhys curSlots rb158
            (Nat.le_refl _) (Nat.le_refl _) rfl rfl rfl rfl rfl rfl rfl
            (sub_len_bv_u hir_lt64 hlen_in) (hcs0.of_sym_call rb158 hcs) rfl hb_in0)
      · have hlt_len_in : innerRest0.length < innerLen.toNat := by
          have : ¬ (innerLen.toNat ≤ innerRest0.length) := fun hle => by
            have := (subs_hs_iff_le hir_lt64).mpr hle; simp [this] at hhs_in
          omega
        obtain ⟨ef, hmm_in⟩ := mergeMessage_of_bin_none protoPrefixStep_unchunked_keysUnsampled_mergeField
          (show mergeMessageBin V1State.Unchunked.KeysUnsampled.mergeField .lengthDelimited
              (curM.uc.getD default) rest 97 = none by unfold mergeMessageBin; simp [hdv_in, Except.toOption, hlt_len_in])
        have hmf : V1State.Chunked.KeysUnsampled.mergeField curM 1#32 .lengthDelimited rest 98 = .error ef := by
          simp only [V1State.Chunked.KeysUnsampled.mergeField, beq_self_eq_true, ↓reduceIte, mergeOptMessage_err hmm_in, Bind.bind, Except.bind]
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field
          protoPrefixStep_chunked_keysUnsampled_mergeField oc.hdv0 oc.hlen_le hgt hdk hmf hloop_eq hb
        subst hlin
        sym_steps to 0x25c; sep_rw [Entails.of_eq (uninit_8_eq (rb0.sp - 128#64) 0x8000000000000007#64)]; sym_bind_regs rb25c
        refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl)
          (Reaches.mono_pre (by dsimp only [ChunkedKeysUnsampledPBOwn, OptUnchunkedKeysUnsampledPBOwn]; sep_perm)
            (ku_err25c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
              .lengthDelimited { uc := some (curM.uc.getD default) } (leBytes64 0x8000000000000007#64)
              curPhys curSlots e rb0 rb25c hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_sym_call rb25c hcs)
              (nonown_init_8 0x8000000000000007#64 7) (by omega) (by omega) (by omega) (by omega)))

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 380000 in
private theorem ku_outer_dispatch {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) (fuel : Nat)
    (ih : KuOuterIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : V1State.Chunked.KeysUnsampled) (cur rest : List (BitVec 8))
    (keyVal : BitVec 64) (wt_f : WireType) (curPhys curSlots : Nat) (rb : MachineRegs)
    (hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1) (hcur_le : cur.length ≤ rest0.length)
    (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hwt2 : ((keyVal &&& 7#64) == 2#64) = true ↔ wt_f = .lengthDelimited)
    (hdk : decodeKey cur = .ok (((keyVal.truncate 32) >>> 3, wt_f), rest))
    (hrb_sp : rb.sp = rb0.sp - 128#64)
    (hx1 : rb.x1 = BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal.truncate 32) >>> 3)))
    (hx8 : rb.x8 = keyVal &&& 7#64) (hx19 : rb.x19 = bufPtrPtr) (hx20 : rb.x20 = msgPtr)
    (hx21 : rb.x21 = slicePtr) (hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat))
    (hx23 : rb.x23 = vecNoneNicheWord) (hx24 : rb.x24 = 1#64) (hcs0 : CsAboveX25 rb0 rb)
    (hloop_eq : mergeLoopBin V1State.Chunked.KeysUnsampled.mergeField
        (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
      mergeLoopBin V1State.Chunked.KeysUnsampled.mergeField
        (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98)
    (hb : LoopBudgetU mode V1State.Chunked.KeysUnsampled.mergeField chunkedKUStepCanon
      deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 3 physAvail slotsAvail
      () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots) :
    Reaches onExit (pl.atomAddr mergeChunkedKeysUnsampledAtom.id + 0xf8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 128#64) (deps.stackNeedU 2 5600 - 128) ∗
        ptsToUninit (rb0.sp - 128#64) 48 ∗ SavedFrame128X25 (rb0.sp - 128#64) rb0 ∗
        ChunkedKeysUnsampledPBOwn block msgPtr .full curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (kuPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le
  have ⟨hsp_al, _, _, _⟩ := spFrame_align16 128 oc.hsp0 oc.hsp_bound
  have hvb4 := veneerAt_of_all oc.hven (off := 0xb4); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 128#64,
        x1 := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal.truncate 32) >>> 3)),
        x8 := keyVal &&& 7#64, x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
        x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := vecNoneNicheWord, x24 := 1#64 } := by
    cases rb; subst hrb_sp hx1 hx8 hx19 hx20 hx21 hx22 hx23 hx24; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0xfc; sym_branch htag1_ne
  · have ht1_ne : (keyVal.truncate 32) >>> 3 ≠ 1#32 := by rw [← w_lsr3_eq]; simpa using htag1_ne
    have hlin := loopU_step_not_canon hgt hdk (by simp [chunkedKUStepCanon, ht1_ne]) hb
    subst hlin
    have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
    sym_steps to 0xb4; have htr_wt := w0_from_x8_tr8 hwt_tr8; have htr_tag := w_lsr3_trunc_eq keyVal
    have hsk_p : deps.skipPhys ≤ curPhys := by omega
    have hsk_s : deps.skipSlots ≤ curSlots := by omega
    have hneed_sk : deps.skipStack ≤ deps.stackNeedU 2 5600 - 128 := by
      dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
    sym_call (sub_skip_field_u_ok deps rfl wt_f ((keyVal.truncate 32) >>> 3) 98
      bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega))
    rcases hsk : skipField wt_f ((keyVal.truncate 32) >>> 3) rest 98 with esk | rest'
    · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
      sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
      sep_rw [prostDecodeErrOwn_mono block rb_ret.x0 (by decide : 0 ≤ 3)]
      have hmf : V1State.Chunked.KeysUnsampled.mergeField curM ((keyVal.truncate 32) >>> 3) wt_f rest 98 = .error esk := by
        simp only [V1State.Chunked.KeysUnsampled.mergeField, beq_iff_eq, ht1_ne, ↓reduceIte, Bind.bind, Except.bind, hsk]
      obtain ⟨_, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field
        protoPrefixStep_chunked_keysUnsampled_mergeField oc.hdv0 oc.hlen_le hgt hdk hmf hloop_eq hb
      sym_branch hcbnz
      · sym_bind_regs rb80
        exact Reaches.mono_pre (by sep_perm)
          (ku_err80 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
            .lengthDelimited curM pa' sa' e rb0 rb80 hcode hmm oc.hsp0 oc.hsp_bound rfl
            (hcs0.of_sym_call rb80 hcs) (by omega) (by omega))
      · exfalso; exact hbox_ne (by simpa using hcbnz)
    · dsimp only; sym_open_inv as ⟨hx0_sk⟩; have ⟨hle_sk, _⟩ := skipField_suffix hsk
      have hmf : V1State.Chunked.KeysUnsampled.mergeField curM ((keyVal.truncate 32) >>> 3) wt_f rest 98 = .ok (curM, rest') := by
        simp only [V1State.Chunked.KeysUnsampled.mergeField, beq_iff_eq, ht1_ne, ↓reduceIte, Bind.bind, Except.bind, hsk]
      have ⟨hloop', hb'⟩ := loopU_ok_of_field (mode := .linear)
        protoPrefixStep_chunked_keysUnsampled_mergeField hgt hdk hmf
        (costP := 0) (costS := 0) (nextF := ()) (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
        (fun h => nomatch h) (Nat.sub_le _ _) (Nat.sub_le _ _) hloop_eq hb
      conv in regsOwn _ => rw [regs_with_x0 hx0_sk]
      sym_steps to 0xbc; sym_bind_regs rbNext
      exact Reaches.mono_pre (by sep_perm)
        (ih curM rest' curPhys curSlots rbNext (by omega) (by omega)
          rfl rfl rfl rfl rfl rfl rfl (hcs0.of_sym_call rbNext hcs) hloop' hb')
  · have ht1 : (keyVal.truncate 32) >>> 3 = 1#32 := by rw [← w_lsr3_eq]; simpa using htag1_ne
    rw [ht1] at hdk; dsimp only [ChunkedKeysUnsampledPBOwn]
    rcases huc : curM.uc with _ | u
    · dsimp only [OptUnchunkedKeysUnsampledPBOwn]; sym_open_inv as ⟨tail48, hb56, ht48⟩
      sep_rw [split_uc_none_tail msgPtr tail48 ht48]
      have hdrop8 : (tail48.drop 40).length = 8 := by simp [ht48]
      have htake40 : (tail48.take 40).length = 40 := by simp [ht48]
      sym_steps to 0x114; sym_bind_regs rb114
      have hdef_u : curM.uc.getD default = { epoch := 0#64, auth := none } := by rw [huc]; rfl
      refine Reaches.mono_pre ?_
        (ku_outer_tag1_at114 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc fuel ih
          curM cur rest keyVal wt_f curPhys curSlots rb114 hfuel hcur_le hgt hlt_dv (fun _ => huc) hwt2 hdk
          rfl rfl rfl rfl rfl rfl rfl rfl (hcs0.of_step rb114) hloop_eq hb)
      rw [hdef_u]; sep_rw [uc_some_none_intro block msgPtr 0#64 (tail48.take 40) hb56 htake40]; sep_perm
    · have hlin := loopU_step_not_canon hgt hdk (by simp [chunkedKUStepCanon, huc]) hb
      subst hlin
      dsimp only [OptUnchunkedKeysUnsampledPBOwn]; sym_open_inv [UnchunkedKeysUnsampledPBOwn] as ⟨hb56⟩
      have hdef_u : curM.uc.getD default = u := by rw [huc]; rfl
      rcases hau : u.auth with _ | a
      · dsimp only [OptProtoAuthenticatorOwn]; sym_open_inv as ⟨tail40, hb48, ht40⟩
        sym_steps to 0x114; sym_bind_regs rb114
        have hu_eq : u = { epoch := u.epoch, auth := none } := by cases u; subst hau; rfl
        refine Reaches.mono_pre ?_
          (ku_outer_tag1_at114 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc fuel ih
            curM cur rest keyVal wt_f curPhys curSlots rb114 hfuel hcur_le hgt hlt_dv (fun h => nomatch h) hwt2 hdk
            rfl rfl rfl rfl rfl rfl rfl rfl (hcs0.of_step rb114) hloop_eq hb)
        rw [hdef_u, hu_eq]; dsimp only [Carbon.ptsToU64] at *
        sep_rw [uc_some_none_intro block msgPtr u.epoch tail40 hb56 ht40]; sep_perm
      · dsimp only [OptProtoAuthenticatorOwn]
        sep_rw [protoAuth_open block msgPtr a]; sym_open_inv as ⟨cap, hcap63⟩
        sym_steps to 0x108; sym_branch hcmn2
        · sym_bind_regs rb114
          refine Reaches.mono_pre ?_
            (ku_outer_tag1_at114 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc fuel ih
              curM cur rest keyVal wt_f curPhys curSlots rb114 hfuel hcur_le hgt hlt_dv (fun h => nomatch h) hwt2 hdk
              rfl rfl rfl rfl rfl rfl rfl rfl (hcs0.of_step rb114) hloop_eq hb)
          rw [hdef_u]; sep_rw [protoAuth_close block msgPtr a cap hcap63]
          sep_rw [ucOwn_of_some_auth (block := block) msgPtr u a hau hb56]; sep_perm
        · exfalso; exact cap_add_two_ne_zero hcap63 (by simpa using hcmn2)

set_option linter.unusedSectionVars false in
private theorem ku_outer_key_checks {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) (fuel : Nat)
    (ih : KuOuterIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : V1State.Chunked.KeysUnsampled) (cur rest : List (BitVec 8))
    (keyVal : BitVec 64) (curPhys curSlots : Nat) (rb : MachineRegs)
    (hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1) (hcur_le : cur.length ≤ rest0.length)
    (hgt : rest0.length - len.toNat < cur.length) (hdv_k : decodeVarint cur = .ok (keyVal, rest))
    (hrb_sp : rb.sp = rb0.sp - 128#64) (hx0 : rb.x0 = 0#64) (hx1 : rb.x1 = keyVal)
    (hx19 : rb.x19 = bufPtrPtr) (hx20 : rb.x20 = msgPtr) (hx21 : rb.x21 = slicePtr)
    (hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat))
    (hx23 : rb.x23 = vecNoneNicheWord) (hx24 : rb.x24 = 1#64) (hcs0 : CsAboveX25 rb0 rb)
    (hloop_eq : mergeLoopBin V1State.Chunked.KeysUnsampled.mergeField
        (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
      mergeLoopBin V1State.Chunked.KeysUnsampled.mergeField
        (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98)
    (hb : LoopBudgetU mode V1State.Chunked.KeysUnsampled.mergeField chunkedKUStepCanon
      deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 3 physAvail slotsAvail
      () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots) :
    Reaches onExit (pl.atomAddr mergeChunkedKeysUnsampledAtom.id + 0xd0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 128#64) (deps.stackNeedU 2 5600 - 128) ∗
        ptsToUninit (rb0.sp - 128#64) 48 ∗ SavedFrame128X25 (rb0.sp - 128#64) rb0 ∗
        ChunkedKeysUnsampledPBOwn block msgPtr .full curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (kuPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have hcode := oc.hcode; have ⟨_, _, hsp16, _⟩ := spFrame_align16 128 oc.hsp0 oc.hsp_bound
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hlt_dv := decodeVarint_length_lt hdv_k
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 128#64, x0 := 0#64, x1 := keyVal, x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
        x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := vecNoneNicheWord, x24 := 1#64 } := by
    cases rb; subst hrb_sp hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0xe0; sym_branch hhi32
  · obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ := loopU_err_of_dk
      protoPrefixStep_chunked_keysUnsampled_mergeField oc.hdv0 oc.hlen_le hgt
      (decodeKey_err_of_hi32 hdv_k (by simpa using hhi32)) hloop_eq hb
    subst hlin
    sym_steps to 0x78
    sep_rw [Entails.of_eq (join_pts_8_8 (rb0.sp - 128#64) 0x8000000000000004#64 keyVal hsp16),
            Entails.of_eq (uninit_8_8_eq (rb0.sp - 128#64) 0x8000000000000004#64 keyVal)]; sym_bind_regs rb78
    refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
      (ku_err78 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
        .lengthDelimited curM (leBytes64 0x8000000000000004#64 ++ leBytes64 keyVal)
        curPhys curSlots e rb0 rb78 hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_step rb78)
        (nonown_init_append 0x8000000000000004#64 (leBytes64 keyVal) 4 (by rw [length_leBytes64]; decide))
        (by omega) (by omega) (by omega) (by omega)))
  · have hhi_eq : keyVal >>> 32 = 0#64 := by simpa using hhi32
    sym_steps to 0xec; sym_branch hwt6
    · obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ := loopU_err_of_dk
        protoPrefixStep_chunked_keysUnsampled_mergeField oc.hdv0 oc.hlen_le hgt
        (decodeKey_err_of_wt_ge6 hdv_k hhi_eq (wt_not_lt6 (by simpa using hwt6))) hloop_eq hb
      subst hlin
      sym_steps to 0x78
      have hun16 : ptsToUninit ((rb0.sp - 128#64) + 16#64) 32 =
          ptsToUninit ((rb0.sp - 128#64) + BitVec.ofNat 64
            (leBytes64 0x8000000000000003#64 ++ leBytes64 (keyVal &&& 7#64)).length)
            (48 - (leBytes64 0x8000000000000003#64 ++ leBytes64 (keyVal &&& 7#64)).length) := by
        rw [List.length_append, length_leBytes64, length_leBytes64]
      sep_rw [Entails.of_eq hun16]; sym_bind_regs rb78
      refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
        (ku_err78 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
          .lengthDelimited curM (leBytes64 0x8000000000000003#64 ++ leBytes64 (keyVal &&& 7#64))
          curPhys curSlots e rb0 rb78 hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_step rb78)
          (nonown_init_append 0x8000000000000003#64 (leBytes64 (keyVal &&& 7#64)) 3 (by rw [length_leBytes64]; decide))
          (by omega) (by omega) (by omega) (by omega)))
    · have hwt_lt : (keyVal &&& 7#64).toNat < 6 := wt_lt6 (by simpa using hwt6)
      sym_steps to 0xf4; sym_branch htag0
      · have ht0 : (keyVal.truncate 32) >>> 3 = 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
        obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ := loopU_err_of_dk
          protoPrefixStep_chunked_keysUnsampled_mergeField oc.hdv0 oc.hlen_le hgt
          (decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt ht0) hloop_eq hb
        subst hlin
        sym_steps to 0x78; sep_rw [Entails.of_eq (uninit_8_eq (rb0.sp - 128#64) 0x8000000000000005#64)]; sym_bind_regs rb78
        refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
          (ku_err78 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
            .lengthDelimited curM (leBytes64 0x8000000000000005#64) curPhys curSlots e rb0 rb78
            hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_step rb78)
            (nonown_init_8 0x8000000000000005#64 5) (by omega) (by omega) (by omega) (by omega)))
      · have htag_ne0 : (keyVal.truncate 32) >>> 3 ≠ 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
        obtain ⟨wt_f, hwt_tr8, _hwt0, hwt2, hdk⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
        sym_bind_regs rbf8
        exact Reaches.mono_pre (by sep_perm)
          (ku_outer_dispatch deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc
            fuel ih curM cur rest keyVal wt_f curPhys curSlots rbf8 hfuel hcur_le hgt hlt_dv
            hwt_tr8 hwt2 hdk rfl rfl rfl rfl rfl rfl rfl rfl rfl (hcs0.of_step rbf8) hloop_eq hb)

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 350000 in
private theorem ku_outer_loop {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) (fuel : Nat) :
    KuOuterIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel := by
  refine Nat.strongRecOn fuel (fun fuel ih_strong curM cur curPhys curSlots rb
    hfuel hcur_le hrb_sp hx19 hx20 hx21 hx22 hx23 hx24 hcs0 hloop_eq hb => ?_)
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hmax_lt := deps.h_maxWireLen_lt
  have ⟨hsp_al, _, _, _⟩ := spFrame_align16 128 oc.hsp0 oc.hsp_bound
  have hvcc := veneerAt_of_all oc.hven (off := 0xcc); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hcur_lt64 : cur.length < 2 ^ 64 := by omega
  have hlim_lt64 : rest0.length - len.toNat < 2 ^ 64 := by omega
  sym_open_inv [ProstSubCursorOwn, ProstBufCursorOwn]
  conv in regsOwn _ => rw [regs_x24_norm hrb_sp hx19 hx20 hx21 hx22 hx23 hx24]
  sym_steps to 0xc4; sep_rw [refold_sub_cursor bufPtrPtr slicePtr dataPtr bs cur ⟨‹_›, ‹_›, ‹_›⟩ ⟨‹_›, ‹_›, ‹_›⟩]
  sym_branch hls
  · sym_branch hne
    · have hle_lim : cur.length ≤ rest0.length - len.toNat := by simpa [ofNat_le_iff hcur_lt64 hlim_lt64] using hls
      have hne_lim : cur.length ≠ rest0.length - len.toNat := by simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using hne
      obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ := loopU_err_of_eof
        protoPrefixStep_chunked_keysUnsampled_mergeField oc.hdv0 oc.hlen_le hle_lim hne_lim hloop_eq hb
      subst hlin
      sym_steps to 0x78; sep_rw [Entails.of_eq (uninit_8_eq (rb0.sp - 128#64) 0x8000000000000008#64)]; sym_bind_regs rb78
      refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
        (ku_err78 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
          .lengthDelimited curM (leBytes64 0x8000000000000008#64) curPhys curSlots e rb0 rb78
          hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_step rb78)
          (nonown_init_8 0x8000000000000008#64 8) (by omega) (by omega) (by omega) (by omega)))
    · have heq_lim : cur.length = rest0.length - len.toNat := by simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using hne
      have ⟨hmm, hpa_ok, hsa_ok⟩ := loopU_exit_ok
        protoPrefixStep_chunked_keysUnsampled_mergeField oc.hdv0 oc.hlen_le heq_lim hloop_eq hb
      sep_rw [prostSubCursorOwn_finish_ok bufPtrPtr slicePtr dataPtr bs rest0 cur len.toNat oc.hr0_sub oc.hr0_le oc.hlen_le heq_lim]
      sym_open_inv as ⟨_⟩; unfold kuPost prostMessageMergeUnifiedSpec; rw [hmm]
      rcases hcs0 with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
      dsimp only [SavedFrame128X25]; sym_steps; sym_stack_free; sym_ret
      refine Entails.trans ?_ (bupd_mono (sepExists_intro _ curPhys))
      refine Entails.trans ?_ (bupd_mono (sepExists_intro _ curSlots))
      have hp := And.intro (rfl : 0#64 = 0#64) (And.intro hpa_ok hsa_ok); sep_frame
  · have hgt : rest0.length - len.toNat < cur.length := by
      have : ¬ (cur.length ≤ rest0.length - len.toNat) := by
        simpa [ofNat_le_iff hcur_lt64 hlim_lt64, ofNat_lt_iff hlim_lt64 hcur_lt64] using hls
      omega
    have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps hgt hb; sym_steps to 0xcc
    have hneed_dv : deps.varintStack ≤ deps.stackNeedU 2 5600 - 128 :=
      stackNeedU_varint_le deps 2 5600 128 (by omega) (by omega)
    have hdv_ok : mode = .linear ∨ ∃ v r, decodeVarint cur = .ok (v, r) := by
      cases mode
      · exact Or.inl rfl
      · rcases hdv_c : decodeVarint cur with edv | ⟨kv, r⟩
        · exfalso
          exact nomatch (loopU_err_of_dk protoPrefixStep_chunked_keysUnsampled_mergeField oc.hdv0 oc.hlen_le hgt
            (by simp [decodeKey, hdv_c, Bind.bind, Except.bind, Except.toOption]) hloop_eq hb).1
        · exact Or.inr ⟨kv, r, rfl⟩
    sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs cur curPhys curSlots (by omega) hdv_ok)
    rcases hdv_k : decodeVarint cur with edv | ⟨keyVal, rest⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
      obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ := loopU_err_of_dk
        protoPrefixStep_chunked_keysUnsampled_mergeField oc.hdv0 oc.hlen_le hgt
        (by simp [decodeKey, hdv_k, Bind.bind, Except.bind, Except.toOption]) hloop_eq hb
      subst hlin
      sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 3)]
      conv in regsOwn _ => rw [regs_with_x0 hx0_ret]
      sym_steps to 0x80; sym_bind_regs rb80
      exact Reaches.mono_pre (by sep_perm)
        (ku_err80 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
          .lengthDelimited curM pa' sa' e rb0 rb80 hcode hmm oc.hsp0 oc.hsp_bound rfl
          (hcs0.of_sym_call rb80 hcs) (by omega) (by omega))
    · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩; sym_bind_regs rbd0
      exact Reaches.mono_pre (by sep_perm)
        (ku_outer_key_checks deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc
          (fuel - 1) (fun m' c' p' s' r' hf => ih_strong (fuel - 1) (by omega) m' c' p' s' r' hf)
          curM cur rest keyVal curPhys curSlots rbd0 (by omega) hcur_le hgt hdv_k
          rfl hx0_ret hx1_ret rfl rfl rfl rfl rfl rfl (hcs0.of_sym_call rbd0 hcs) hloop_eq hb)

set_option maxHeartbeats 380000 in
/-- Unified `.linear`/`.canon` `AbiCallOk` contract for
`prost::encoding::message::merge<V1State.Chunked.KeysUnsampled>` (`depth = 99`, `maxStack = 3`). -/
theorem merge_chunked_keys_unsampled_unified_atom_ok (wt : WireType) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hcan : mode = .canon → (mergeMsgCanon V1State.Chunked.KeysUnsampled.mergeField chunkedKUStepCanon wt () msg bs 99).isSome = true)
    (hcode : ctx ⊢ CodeAtomLoaded mergeChunkedKeysUnsampledAtom pl)
    (hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl)
    (h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl)
    (hven : AtomNoVeneers pl mergeChunkedKeysUnsampledAtom.id chunkedKeysUnsampledCallOffs)
    (hven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergeChunkedKeysUnsampledAtom.id) ctx
      (prostMessageMergeUnifiedSpec ChunkedKeysUnsampledPBOwn ChunkedKeysUnsampledPBOwn
        V1State.Chunked.KeysUnsampled.mergeField
        heap block wt 99 3 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (msgPhysNeedU mode V1State.Chunked.KeysUnsampled.mergeField chunkedKUStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99)
        (msgSlotsNeedU mode V1State.Chunked.KeysUnsampled.mergeField chunkedKUStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99)
        (deps.stackNeedU 2 5600)) := by
  have hv34 := veneerAt_of_all hven (off := 0x34); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [prostMessageMergeUnifiedSpec]
  sym_open_inv as ⟨hx0_wt, hx1_msg, hx2_buf, _hdepth, hbs_lt62, hphys, hslots⟩
  have hrb0 : rb0 =
      { rb0 with
        x1 := msgPtr, x2 := bufPtrPtr } := by cases rb0; subst hx1_msg hx2_buf; rfl
  have hneed128 : 128 ≤ deps.stackNeedU 2 5600 :=
    stackNeedU_frame_le deps 2 5600 128 (by omega) (by omega)
  conv in regsOwn _ => rw [hrb0]
  sym_stack_alloc 128
  have ⟨hsp_al, hsp48, _, hsp10⟩ := spFrame_align16 128 hsp0 hsp_bound
  sym_steps to 0x24; simp only [BitVec.add_assoc]; sym_branch hwt_ne2
  · have hwt_ne := wt_ne2_of_branch hx0_wt hwt_ne2
    have hlin := entry_err_wt_is_linear hwt_ne hcan
    subst hlin
    have hmm : mergeMessage V1State.Chunked.KeysUnsampled.mergeField wt msg bs 99 =
        .error (.unexpectedWireType .lengthDelimited wt) := by
      simp [mergeMessage, checkWireType, Bind.bind, Except.bind, Ne.symm hwt_ne]
    dsimp only [msgPhysNeedU, msgSlotsNeedU] at hphys hslots
    unfold mergePhysNeed at hphys; rw [hmm] at hphys; dsimp only at hphys
    unfold mergeSlotsNeed mergePhysNeed at hslots; rw [hmm] at hslots; dsimp only at hslots
    sym_steps to 0x78
    sep_rw [Entails.of_eq (join_pts_8_1_1 (rb0.sp - 128#64) 0x8000000000000006#64 (rb0.x0.truncate 8) 2#8 hsp10),
      Entails.of_eq (uninit_9_1_eq (rb0.sp - 128#64) 0x8000000000000006#64 (rb0.x0.truncate 8) 2#8)]
    sym_bind_regs rb78
    refine reaches_forget_buf_cursor (by sep_frame; exact Entails.rfl)
      (Reaches.mono_pre (by dsimp only [SavedFrame128X25]; sep_perm)
        (ku_err78 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl wt msg
          (leBytes64 0x8000000000000006#64 ++ [rb0.x0.truncate 8, 2#8]) physAvail slotsAvail _
          rb0 rb78 hcode hven hmm hsp0 hsp_bound rfl ((CsAboveX25.refl rb0).of_step rb78)
          (nonown_init_append 0x8000000000000006#64 [rb0.x0.truncate 8, 2#8] 6 (by simp))
          (by omega) (by omega)
          (by dsimp only [msgPhysNeedU]; unfold mergePhysNeed; rw [hmm]; dsimp only; omega)
          (by dsimp only [msgSlotsNeedU]; unfold mergeSlotsNeed mergePhysNeed; rw [hmm]; dsimp only; omega)))
  · have hwt2 := wt_eq2_of_branch hx0_wt hwt_ne2; subst hwt2
    sep_rw [prostSubCursorOwn_init bufPtrPtr slicePtr dataPtr bs]; sym_steps to 0x34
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
      have hmm : mergeMessage V1State.Chunked.KeysUnsampled.mergeField .lengthDelimited msg bs 99 = .error edv := by
        simp [mergeMessage, checkWireType, Bind.bind, Except.bind, hdv0]
      dsimp only [msgPhysNeedU, msgSlotsNeedU] at hphys hslots
      unfold mergePhysNeed at hphys; rw [hmm] at hphys; dsimp only at hphys
      unfold mergeSlotsNeed mergePhysNeed at hslots; rw [hmm] at hslots; dsimp only at hslots
      conv in regsOwn _ => rw [regs_with_x0 hx0_ret]
      sym_steps to 0x80; sym_bind_regs rb80
      exact Reaches.mono_pre (by dsimp only [SavedFrame128X25, rb80]; sep_perm)
        (ku_err80 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
          .lengthDelimited msg pa' sa' edv rb0 rb80 hcode hmm hsp0 hsp_bound rfl
          ((CsAboveX25.refl rb0).of_sym_call rb80 hcs)
          (by dsimp only [msgPhysNeedU]; unfold mergePhysNeed; rw [hmm]; dsimp only; omega)
          (by dsimp only [msgSlotsNeedU]; unfold mergeSlotsNeed mergePhysNeed; rw [hmm]; dsimp only; omega))
    · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩; have ⟨hlt0, hr0_sub⟩ := decodeVarint_suffix hdv0
      have hr0_lt64 : rest0.length < 2 ^ 64 := by omega
      sym_open_inv [ProstSubCursorOwn, ProstBufCursorOwn]
      conv in regsOwn _ => rw [regs_with_x0_x1 hx0_ret hx1_ret]
      sym_steps to 0x50
      sep_rw [refold_sub_cursor bufPtrPtr slicePtr dataPtr bs rest0 ⟨‹_›, ‹_›, ‹_›⟩ ⟨‹_›, ‹_›, ‹_›⟩]
      sym_branch hhs
      · have hlen_le : len.toNat ≤ rest0.length := (subs_hs_iff_le hr0_lt64).mp (by simpa using hhs)
        have hb0 := loopBudgetU_init protoPrefixStep_chunked_keysUnsampled_mergeField hdv0 hlen_le hcan hphys hslots
        let oc : OuterCtx deps bs rest0 len rb0 :=
          ⟨hcode, hcode_auth, h_ro_cst8_48, hven, hven_auth, hsp0, hsp_bound, hbs_max,
           hdv0, hr0_sub, Nat.le_of_lt hlt0, hlen_le⟩
        sym_steps to 0xbc; sym_bind_regs rbbc
        exact Reaches.mono_pre (by dsimp only [SavedFrame128X25]; sep_perm)
          (ku_outer_loop deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc
            (rest0.length - (rest0.length - len.toNat)) msg rest0 physAvail slotsAvail rbbc
            (Nat.le_refl _) (Nat.le_refl _) rfl rfl rfl rfl (sub_len_bv_u hr0_lt64 hlen_le)
            rfl rfl ((CsAboveX25.refl rb0).of_sym_call rbbc hcs) rfl hb0)
      · have hlt_len : rest0.length < len.toNat := by
          have : ¬ (len.toNat ≤ rest0.length) := fun hle => by
            have := (subs_hs_iff_le hr0_lt64).mpr hle; simp [this] at hhs
          omega
        have hlin := entry_err_len_is_linear hdv0 hlt_len hcan
        subst hlin
        obtain ⟨e, hmm⟩ := mergeMessage_of_bin_none protoPrefixStep_chunked_keysUnsampled_mergeField
          (show mergeMessageBin V1State.Chunked.KeysUnsampled.mergeField .lengthDelimited msg bs 98 = none by
            unfold mergeMessageBin; simp [hdv0, Except.toOption, hlt_len])
        dsimp only [msgPhysNeedU, msgSlotsNeedU] at hphys hslots
        unfold mergePhysNeed at hphys; rw [hmm] at hphys; dsimp only at hphys
        unfold mergeSlotsNeed mergePhysNeed at hslots; rw [hmm] at hslots; dsimp only at hslots
        sym_steps to 0x78; sep_rw [Entails.of_eq (uninit_8_eq (rb0.sp - 128#64) 0x8000000000000007#64)]; sym_bind_regs rb78
        refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl)
          (Reaches.mono_pre (by dsimp only [SavedFrame128X25]; sep_perm)
            (ku_err78 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
              .lengthDelimited msg (leBytes64 0x8000000000000007#64) physAvail slotsAvail e
              rb0 rb78 hcode hven hmm hsp0 hsp_bound rfl ((CsAboveX25.refl rb0).of_sym_call rb78 hcs)
              (nonown_init_8 0x8000000000000007#64 7) (by omega) (by omega)
              (by dsimp only [msgPhysNeedU]; unfold mergePhysNeed; rw [hmm]; dsimp only; omega)
              (by dsimp only [msgSlotsNeedU]; unfold mergeSlotsNeed mergePhysNeed; rw [hmm]; dsimp only; omega)))

end ChunkedKeysUnsampled

/-- Verified `0-sorry` `AbiCallOk` contract for
`prost::encoding::message::merge<V1State.Chunked.KeysUnsampled>` (`depth = 99`, `maxStack = 3`). -/
theorem merge_chunked_keys_unsampled_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrProtoCodecDeps onExit pl ctx m)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : V1State.Chunked.KeysUnsampled) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (wt : WireType) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hcode : ctx ⊢ CodeAtomLoaded mergeChunkedKeysUnsampledAtom pl)
    (hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl)
    (h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl)
    (hven : AtomNoVeneers pl mergeChunkedKeysUnsampledAtom.id chunkedKeysUnsampledCallOffs)
    (hven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergeChunkedKeysUnsampledAtom.id) ctx
      (prostMessageMergeSpec ChunkedKeysUnsampledPBOwn V1State.Chunked.KeysUnsampled.mergeField
        m.Heap m.Block wt 99 3 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (mergePhysNeed V1State.Chunked.KeysUnsampled.mergeField deps.stepPhys deps.errPhys 3 wt msg bs 99)
        (mergeSlotsNeed V1State.Chunked.KeysUnsampled.mergeField deps.stepSlots deps.errSlots 3 wt msg bs 99)
        (deps.levelStackNeed 2)) :=
  merge_chunked_keys_unsampled_unified_atom_ok (spqrProtoCodecDepsToU deps)
    msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt
    hbs_max (fun h => nomatch h) hcode hcode_auth h_ro_cst8_48 hven hven_auth

end LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedKU
