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
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame
import LibsignalBinary.Proofs.Spqr.ProtoMergeReloc
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Copy
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1DropLeaf
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1BranchesB3

/-!
# SPQR v1.6.0 `V1State::merge` Tag-Dispatch Branches B2: Tags 2 & 6 (`ProtoMergeV1BranchesB2`)

Proves `0-sorry` branch lemmas `v1_branch_tag2` (`KeysSampled`, `+0x234`) and `v1_branch_tag6`
(`NoHeaderReceived`, `+0x25c`) of `mergeV1StateAtom` (`prost::encoding::message::merge` for
`pqrpb::V1State`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeV1BranchesB2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs
  StackBelow Reaches ptsTo ptsToU64 ptsToUninit regsOwn
  ptsToUninit_merge_step sepExists_intro pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType RECURSION_LIMIT
  decodeVarint decodeKey mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (decodeVarint_length_lt decodeKey_length_lt
  mergeLoopBin protoPrefixStep_v1State_mergeField)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  ChunkedKeysSampledPBOwn ChunkedNoHeaderReceivedPBOwn V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeV1StateAtom
  ProstSubCursorOwn mergeMessage_suffix mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (veneerAt_of_all LoopBudget)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (err_ptr_ne_zero loop_ok_of_field)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (reaches_materialize_uninit
  optEncMax optDecMax v1InnerMaxVecLen v1MaxVecLen)
open LibsignalBinary.Proofs.Spqr.ProtoMergeReloc (relocatable_chunkedKeysSampled
  relocatable_chunkedNoHeaderReceived)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec (chunkedKS_mergeMessage_vec_le
  chunkedNHR_mergeMessage_vec_le V1Word0Spec v1StatePBOwn_peek_word0_spec)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon LoopBudgetU
  loopU_step_not_canon sub_message_merge_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (chunkedKSStepCanon chunkedNHRStepCanon v1StateStepCanon)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base (V1MergeDepsU drop_no_refund_u_ok
  SavedFrameV1 V1LoopRegs v1_sp_bounds split_v1_scratch
  v1Post V1IH v1_join_a8c_ok v1_join_a8c_err v1_sub_need_le v1_sub_need_le_u
  v1_sub_ok_loopU v1_sub_err_rem_u)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Copy (qChunk stp128_split reaches_uninit_ptsTo
  reaches_uninit_u64 reaches_default_ks reaches_default_nhr)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1DropLeaf (v1_drop_ks_668 v1_drop_nhr_6ac)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1BranchesB3 (wt_setWidth64_tr8
  v1Regs_x21 v1Regs_x0 v1Regs_x0_x9 v1Regs_after_step
  ptsTo_160_q128 ptsTo_160_of_stp ptsTo_96_q128 ptsTo_96_of_stp
  split_160_init split_160_copy1 split_160_copy2 split_msg_160
  split_nhr_init split_nhr_copy1 split_nhr_copy2 split_msg_96
  v1_mf_tag2 v1_mf_tag6 v1_tag2_word0_dichotomy v1_tag6_word0_dichotomy)

attribute [local irreducible] qChunk

section BranchesB2

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : V1MergeDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : V1State) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

/-! ## 1. Tag 2 (`KeysSampled`) Branch (`v1_branch_tag2`) -/

set_option maxHeartbeats 400000 in
private theorem v1_tag2_ok_install
    {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} {fuel : Nat}
    (ih : V1IH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : V1State) (v' : V1State.Chunked.KeysSampled) (rest' raw : List (BitVec 8))
    (Hraw : SepProp) (pa' sa' : Nat) (rb : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hb_msg : msgPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hraw_len : raw.length = 160)
    (hraw_rebuild : ∀ dst : BitVec 64, dst.toNat + 160 ≤ 2 ^ 64 →
      (ptsTo dst .full raw ∗ Hraw) ⊢ ChunkedKeysSampledPBOwn block dst .full v')
    (hfuel : rest'.length - (rest0.length - len.toNat) ≤ fuel)
    (hcur_le : rest'.length ≤ rest0.length)
    (hvec_le : v1MaxVecLen { curM with innerState := some (.keysSampled v') } + rest'.length ≤ deps.codec.maxVecCap)
    (hregs : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat))
    (hx21 : rb.x21 = 0#64)
    (hloop : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (rest'.length - (rest0.length - len.toNat)) { curM with innerState := some (.keysSampled v') } rest' (rest0.length - len.toNat) 99)
    (hb : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 ()
      { curM with innerState := some (.keysSampled v') } rest' (rest0.length - len.toNat) 99 pa' sa') :
    let sp := rb0.sp - 0x330#64
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0xa98#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0x10 ∗ ptsTo (sp + 0x10#64) .full raw ∗ ptsToUninit (sp + 0xb0#64) 64 ∗
        ptsToUninit (sp + 0xf0#64) 0xf0 ∗ ptsToUninit (sp + 0x1e0#64) 0xf0 ∗
        Hraw ∗ SavedFrameV1 sp rb0 ∗ V1StatePBOwn block msgPtr .full curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs ∗ heap pa' sa')
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  intro sp
  have _hcode := deps.h_code_v1; have hvac4 := veneerAt_of_all deps.h_ven_v1 (off := 0xac4)
  have hneed_drop : deps.dropInnerStack ≤ deps.calleeStackU := deps.calleeStackU_bounds.2.1
  have ⟨hsp_al, _, _, _, _, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  conv in regsOwn _ => rw [v1Regs_x21 sp rfl hregs hx21]
  sep_rw [Entails.of_eq (ptsTo_160_q128 (sp + 0x10#64) raw hraw_len),
          Entails.of_eq (split_160_copy2 (sp + 0x1e0#64))]
  simp only [BitVec.add_assoc]
  sym_steps to 0xac4
  sym_call (drop_no_refund_u_ok deps.codec (deps.drop_opt_inner_ok msgPtr curM pa' sa'))
  sep_rw [Entails.of_eq (stp128_split (sp + 0x1e0#64) (qChunk raw 0) (qChunk raw 1)),
          Entails.of_eq (stp128_split (sp + 0x200#64) (qChunk raw 2) (qChunk raw 3)),
          Entails.of_eq (stp128_split (sp + 0x220#64) (qChunk raw 4) (qChunk raw 5)),
          Entails.of_eq (stp128_split (sp + 0x240#64) (qChunk raw 6) (qChunk raw 7)),
          Entails.of_eq (stp128_split (sp + 0x260#64) (qChunk raw 8) (qChunk raw 9)),
          Entails.of_eq (split_msg_160 msgPtr)]
  simp only [BitVec.add_assoc]
  sym_steps to 0xa8c; sym_bind_regs rba8c
  have hj_s10 := (ptsTo_160_q128 (sp + 0x10#64) raw hraw_len).symm; simp only [BitVec.add_assoc] at hj_s10
  have hj_s1e0 := (ptsTo_160_q128 (sp + 0x1e0#64) raw hraw_len).symm; simp only [BitVec.add_assoc] at hj_s1e0
  have hj_msg := (ptsTo_160_q128 (msgPtr + 8#64) raw hraw_len).symm; simp only [BitVec.add_assoc] at hj_msg
  have hb_msg8 : (msgPtr + 8#64).toNat + 160 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  sep_rw [Entails.of_eq hj_s10, Entails.of_eq hj_s1e0, Entails.of_eq hj_msg]
  sep_rw [hraw_rebuild (msgPtr + 8#64) hb_msg8]
  apply reaches_uninit_ptsTo (sp + 0x10#64) raw 160 hraw_len (by sep_frame; exact Entails.rfl)
  apply reaches_uninit_ptsTo (sp + 0x1e0#64) raw 160 hraw_len (by sep_frame; exact Entails.rfl)
  apply reaches_materialize_uninit (msgPtr + 0xa8#64) 56 (by sep_frame; exact Entails.rfl)
  intro tail htail_len
  have hbuild :
      (ptsToU64 msgPtr .full 0x8000000000000001#64 ∗
       ChunkedKeysSampledPBOwn block (msgPtr + 8#64) .full v' ∗
       ptsTo (msgPtr + 0xa8#64) .full tail) ⊢
      V1StatePBOwn block msgPtr .full { curM with innerState := some (.keysSampled v') } := by
    unfold V1StatePBOwn; dsimp only
    refine Entails.trans ?_ (sepExists_intro _ tail)
    exact pure_sepConj_intro_left (φ := msgPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = 56) ⟨hb_msg, htail_len⟩ Entails.rfl
  sep_rw [hbuild]
  have hm_10 := ptsToUninit_merge_step (base := sp + 0x10#64) (m := 160) (n := 64) (by decide)
  have hm_1e0 := ptsToUninit_merge_step (base := sp + 0x1e0#64) (m := 160) (n := 80) (by decide)
  rw [BitVec.add_assoc] at hm_10 hm_1e0
  sep_rw [Entails.of_eq hm_10, Entails.of_eq hm_1e0, Entails.of_eq (split_v1_scratch sp).symm]
  exact Reaches.mono_pre (by dsimp only [sp]; sep_perm)
    (v1_join_a8c_ok deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail (len := len)
      ih { curM with innerState := some (.keysSampled v') } rest' pa' sa' rba8c
      hsp0 hsp_b hfuel hcur_le hvec_le
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       hregs.2.2.2.2.2.2.2.2.2.2.2.of_sym_call rba8c hcs⟩
      rfl hloop hb)

set_option maxHeartbeats 400000 in
private theorem v1_tag2_mismatch
    {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} {fuel : Nat}
    (ih : V1IH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : V1State) (cur rest : List (BitVec 8)) (wt_f : WireType)
    (curPhys curSlots : Nat) (rb : MachineRegs)
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1)
    (hcur_le : cur.length ≤ rest0.length)
    (hvec_cur : v1MaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hgt : rest0.length - len.toNat < cur.length)
    (hdk : decodeKey cur = .ok ((2#32, wt_f), rest))
    (hinit : (match curM.innerState with | some (.keysSampled v) => v | _ => default) = default)
    (hregs : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat))
    (hx0 : rb.x0 = wt_f.toU32.setWidth 64)
    (hloop : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 99)
    (hb : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 () curM cur
      (rest0.length - len.toNat) 99 curPhys curSlots) :
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x620#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
        ptsToUninit (rb0.sp - 0x330#64) 0x2d0 ∗ SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗
        V1StatePBOwn block msgPtr .full curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  let sp := rb0.sp - 0x330#64
  change Reaches onExit _ (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
    ptsToUninit sp 0x2d0 ∗ SavedFrameV1 sp rb0 ∗ V1StatePBOwn block msgPtr .full curM ∗
    ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) _
  have _hcode := deps.h_code_v1; have hv630 := veneerAt_of_all deps.h_ven_v1 (off := 0x630)
  have hneed_sub : deps.codec.stackNeedU 2 5600 ≤ deps.calleeStackU := deps.calleeStackU_bounds.1
  have ⟨hsp_al, _, hb_10, _, hb_f0, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  have hb_10_a0 : (sp + 0x10#64).toNat + 0xa0 ≤ 2 ^ 64 := by dsimp only [sp]; omega
  have hb_f0_a0 : (sp + 0xf0#64).toNat + 0xa0 ≤ 2 ^ 64 := by dsimp only [sp]; omega
  have hlt_dv := decodeVarint_length_lt hdv0; have hlt_dk := decodeKey_length_lt hdk
  have hmax_lt := deps.codec.h_maxWireLen_lt
  have hrest_max : rest.length ≤ deps.codec.maxWireLen := by omega
  have hrest_lt62 : rest.length < 2 ^ 62 := by omega
  have hvec_def : optEncMax (default : V1State.Chunked.KeysSampled).sendingHdr + rest.length ≤ deps.codec.maxVecCap := by
    change 0 + rest.length ≤ deps.codec.maxVecCap; omega
  have hmf_eq : ∀ d, V1State.mergeField curM 2#32 wt_f rest d =
      (mergeMessage V1State.Chunked.KeysSampled.mergeField wt_f default rest d >>=
        fun (v', rest') => .ok ({ curM with innerState := some (.keysSampled v') }, rest')) := by
    intro d; rw [v1_mf_tag2]
    exact congrArg (fun v => mergeMessage V1State.Chunked.KeysSampled.mergeField wt_f v rest d >>= _)
      (by revert hinit; cases curM.innerState with | none => intro _; rfl | some st => cases st <;> (intro h; exact h))
  have ⟨hsub_p, hsub_s, hsub_can, hcan_eq⟩ := v1_sub_need_le_u deps msg bs physAvail slotsAvail
    chunkedKSStepCanon hgt hdk hmf_eq
    (fun _ f' p s hsc => by
      simp only [v1StateStepCanon,
        show (2#32 == 1#32) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hsc
      split at hsc
      · cases hsc
      · rcases hmc : mergeMsgCanon V1State.Chunked.KeysSampled.mergeField chunkedKSStepCanon wt_f () default rest 99 with _ | ⟨rf, p0, s0⟩
        · simp [hmc] at hsc
        · rw [hmc] at hsc; simp only [Option.some.injEq, Prod.mk.injEq] at hsc
          rcases hsc with ⟨_, rfl, rfl⟩; exact ⟨rfl, rf, rfl⟩)
    hb
  have htr_wt := wt_setWidth64_tr8 wt_f
  sep_rw [v1StatePBOwn_peek_word0_spec block msgPtr curM]
  sym_open_inv as ⟨w_msg, Rest_msg, hb_msg, _, hre_msg⟩
  sep_rw [hre_msg]
  conv in regsOwn _ => rw [v1Regs_x0 sp rfl hregs hx0]
  sep_rw [Entails.of_eq (split_v1_scratch sp),
          Entails.of_eq (split_160_init (sp + 0x10#64)),
          Entails.of_eq (split_160_copy1 (sp + 0xf0#64))]
  simp only [BitVec.add_assoc]
  sym_steps to 0x630
  apply reaches_default_ks block (sp + 0x10#64) hb_10_a0
    (by simp only [BitVec.add_assoc]; sep_frame; exact Entails.rfl)
  sym_call (sub_message_merge_u_ok (deps.merge_ks_ok wt_f (sp + 0x10#64) bufPtrPtr slicePtr
    (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq default rest
    curPhys curSlots hrest_max hvec_def hsub_can))
  rcases hsub : mergeMessage V1State.Chunked.KeysSampled.mergeField wt_f default rest 99 with esub | ⟨v', rest'⟩
  · dsimp only; sym_open_inv as ⟨ksErr, pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [relocatable_chunkedKeysSampled block ksErr (sp + 0x10#64) hb_10_a0]
    sym_open_inv as ⟨raw, Hraw, hraw_len, hraw_rebuild⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 3)]
    sym_open_inv as ⟨hx0_ne⟩
    sep_rw [Entails.of_eq (ptsTo_160_q128 (sp + 0x10#64) raw hraw_len)]
    simp only [BitVec.add_assoc]
    sym_steps to 0x664
    sym_branch hcbz
    · exfalso; exact hx0_ne (beq_iff_eq.mp hcbz)
    · sym_bind_regs rb668
      have hj_s10 := (ptsTo_160_q128 (sp + 0x10#64) raw hraw_len).symm; simp only [BitVec.add_assoc] at hj_s10
      have hj_sf0 := ptsTo_160_of_stp (sp + 0xf0#64) raw hraw_len; simp only [BitVec.add_assoc] at hj_sf0
      sep_rw [Entails.of_eq hj_s10, Entails.of_eq hj_sf0]
      sep_rw [hraw_rebuild (sp + 0xf0#64) hb_f0_a0]
      apply reaches_uninit_ptsTo (sp + 0x10#64) raw 160 hraw_len (by sep_frame; exact Entails.rfl)
      have m0 := ptsToUninit_merge_step (base := sp + 0x10#64) (m := 160) (n := 64) (by decide)
      have m1 := ptsToUninit_merge_step (base := sp) (m := 0x10) (n := 0xe0) (by decide)
      have hm_198 := ptsToUninit_merge_step (base := sp + 0x198#64) (m := 72) (n := 0xf0) (by decide)
      rw [BitVec.add_assoc] at m0 hm_198
      sep_rw [Entails.of_eq m0, Entails.of_eq m1, Entails.of_eq hm_198]
      obtain ⟨hlin, e, hmm, hp_step, hs_step, hpa_rem, hsa_rem⟩ :=
        v1_sub_err_rem_u deps msg bs physAvail slotsAvail hdv0 hlen_le hgt hdk (hmf_eq 99) hsub hloop hb hpa_sub hsa_sub
      subst hlin
      exact Reaches.mono_pre (by dsimp only [rb668, sp]; sep_perm)
        (v1_drop_ks_668 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
          curM ksErr pa' sa' e rb0 rb668 hmm hsp0 hsp_b rfl
          (hregs.2.2.2.2.2.2.2.2.2.2.2.of_sym_call rb668 hcs)
          hp_step hs_step hpa_rem hsa_rem)
  · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩
    sep_rw [relocatable_chunkedKeysSampled block v' (sp + 0x10#64) hb_10_a0]
    sym_open_inv as ⟨raw, Hraw, hraw_len, hraw_rebuild⟩
    have hrb_ret_eq : rb_ret = { rb_ret with x0 := 0#64 } := by cases rb_ret; subst hx0_ok; rfl
    conv in regsOwn _ => rw [hrb_ret_eq]
    sep_rw [Entails.of_eq (ptsTo_160_q128 (sp + 0x10#64) raw hraw_len)]
    simp only [BitVec.add_assoc]
    sym_steps to 0xa98; sym_bind_regs rba98
    have hj_s10 := (ptsTo_160_q128 (sp + 0x10#64) raw hraw_len).symm; simp only [BitVec.add_assoc] at hj_s10
    have hj_sf0 := ptsTo_160_of_stp (sp + 0xf0#64) raw hraw_len; simp only [BitVec.add_assoc] at hj_sf0
    sep_rw [Entails.of_eq hj_s10, Entails.of_eq hj_sf0]
    apply reaches_uninit_ptsTo (sp + 0xf0#64) raw 160 hraw_len (by sep_frame; exact Entails.rfl)
    apply reaches_uninit_u64 (sp + 0x190#64) msgPtr (by sep_frame; exact Entails.rfl)
    have m0 := ptsToUninit_merge_step (base := sp + 0x190#64) (m := 8) (n := 72) (by decide)
    have m1 := ptsToUninit_merge_step (base := sp + 0xf0#64) (m := 160) (n := 80) (by decide)
    rw [BitVec.add_assoc] at m0 m1
    sep_rw [Entails.of_eq m0, Entails.of_eq m1]
    have ⟨hlt_s, _⟩ := mergeMessage_suffix hsub
    have hv_le := chunkedKS_mergeMessage_vec_le hsub
    obtain ⟨hloop', hb'⟩ := v1_sub_ok_loopU deps msg bs physAvail slotsAvail
      hgt hdk (hmf_eq 99) hsub hcan_eq hpa_sub hsa_sub hloop hb
    have hvec_next : v1MaxVecLen { curM with innerState := some (.keysSampled v') } + rest'.length ≤ deps.codec.maxVecCap := by
      dsimp only [v1MaxVecLen, v1InnerMaxVecLen]
      change _ ≤ 0 + rest.length at hv_le; omega
    exact Reaches.mono_pre (by dsimp only [sp]; sep_perm)
      (v1_tag2_ok_install deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail (len := len)
        ih curM v' rest' raw Hraw pa' sa' rba98 hsp0 hsp_b hb_msg hraw_len hraw_rebuild
        (by omega) (by omega) hvec_next
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         hregs.2.2.2.2.2.2.2.2.2.2.2.of_sym_call rba98 hcs⟩
        rfl hloop' hb')

/-- Tag 2 (`KeysSampled`) dispatch branch at `mergeV1StateAtom + 0x234`. -/
theorem v1_branch_tag2 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} {fuel : Nat}
    (ih : V1IH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : V1State) (cur rest : List (BitVec 8)) (wt_f : WireType)
    (curPhys curSlots : Nat) (rb : MachineRegs)
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1)
    (hcur_le : cur.length ≤ rest0.length)
    (hvec_cur : v1MaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hgt : rest0.length - len.toNat < cur.length)
    (hdk : decodeKey cur = .ok ((2#32, wt_f), rest))
    (hregs : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat))
    (hx0 : rb.x0 = wt_f.toU32.setWidth 64)
    (hw0 : V1Word0Spec curM.innerState rb.x9)
    (hloop : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 99)
    (hb : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 () curM cur
      (rest0.length - len.toNat) 99 curPhys curSlots) :
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x234#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
        ptsToUninit (rb0.sp - 0x330#64) 0x2d0 ∗ SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗
        V1StatePBOwn block msgPtr .full curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have _hcode := deps.h_code_v1
  have ⟨hsp_al, _, _, _, _, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  rcases v1_tag2_word0_dichotomy curM.innerState rb.x9 hw0 with ⟨v0, his, hx9⟩ | ⟨hinit, hbr⟩
  · have hlin : mode = .linear := loopU_step_not_canon hgt hdk
      (by simp [v1StateStepCanon, his]) hb
    subst hlin
    have ⟨hbp, hbs⟩ := hb
    have hv250 := veneerAt_of_all deps.h_ven_v1 (off := 0x250)
    have hneed_sub : deps.codec.stackNeedU 2 5600 ≤ deps.calleeStackU := deps.calleeStackU_bounds.1
    have hlt_dv := decodeVarint_length_lt hdv0; have hlt_dk := decodeKey_length_lt hdk
    have hmax_lt := deps.codec.h_maxWireLen_lt
    have hrest_max : rest.length ≤ deps.codec.maxWireLen := by omega
    have hrest_lt62 : rest.length < 2 ^ 62 := by omega
    have hvec_v0 : optEncMax v0.sendingHdr + rest.length ≤ deps.codec.maxVecCap := by
      dsimp only [v1MaxVecLen] at hvec_cur; rw [his] at hvec_cur
      dsimp only [v1InnerMaxVecLen] at hvec_cur; omega
    have hmf_eq : ∀ d, V1State.mergeField curM 2#32 wt_f rest d =
        (mergeMessage V1State.Chunked.KeysSampled.mergeField wt_f v0 rest d >>=
          fun (v', rest') => .ok ({ curM with innerState := some (.keysSampled v') }, rest')) := by
      intro d; rw [v1_mf_tag2, his]
    have hsub_p := v1_sub_need_le msg bs hgt hdk hmf_eq hbp
    have hsub_s := v1_sub_need_le msg bs hgt hdk hmf_eq hbs
    have htr_wt := wt_setWidth64_tr8 wt_f
    conv in regsOwn _ => rw [v1Regs_x0_x9 hregs hx0 hx9]
    have hvis : V1StatePBOwn block msgPtr .full curM =
        (∃ₛ tail : List (BitVec 8),
          ⌜msgPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = 56⌝ ∗
          ptsToU64 msgPtr .full 0x8000000000000001#64 ∗
          ChunkedKeysSampledPBOwn block (msgPtr + 8#64) .full v0 ∗
          ptsTo (msgPtr + 0xa8#64) .full tail) := by
      unfold V1StatePBOwn; rw [his]
    sep_rw [Entails.of_eq hvis]
    sym_open_inv as ⟨tail, hb_msg, htail_len⟩
    sym_steps to 0x250
    sym_call (sub_message_merge_u_ok (deps.merge_ks_ok wt_f (msgPtr + 8#64) bufPtrPtr slicePtr
      (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq v0 rest
      curPhys curSlots hrest_max hvec_v0 (fun h => nomatch h)))
    rcases hsub : mergeMessage V1State.Chunked.KeysSampled.mergeField wt_f v0 rest 99 with esub | ⟨v', rest'⟩
    · dsimp only; sym_open_inv as ⟨ksErr, pa', sa', hpa_sub, hsa_sub⟩
      sym_steps to 0xa8c; sym_bind_regs rba8c
      have hbuild :
          (ptsToU64 msgPtr .full 0x8000000000000001#64 ∗
           ChunkedKeysSampledPBOwn block (msgPtr + 8#64) .full ksErr ∗
           ptsTo (msgPtr + 0xa8#64) .full tail) ⊢
          V1StatePBOwn block msgPtr .full { curM with innerState := some (.keysSampled ksErr) } := by
        unfold V1StatePBOwn; dsimp only
        refine Entails.trans ?_ (sepExists_intro _ tail)
        exact pure_sepConj_intro_left (φ := msgPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = 56) ⟨hb_msg, htail_len⟩ Entails.rfl
      sep_rw [hbuild]
      obtain ⟨_, e, hmm, hp_step, hs_step, hpa_rem, hsa_rem⟩ :=
        v1_sub_err_rem_u deps msg bs physAvail slotsAvail hdv0 hlen_le hgt hdk (hmf_eq 99) hsub hloop ⟨hbp, hbs⟩ hpa_sub hsa_sub
      exact Reaches.mono_pre (by dsimp only [rba8c]; sep_perm)
        (v1_join_a8c_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
          { curM with innerState := some (.keysSampled ksErr) } pa' sa' e rb0 rba8c hmm hsp0 hsp_b
          rfl (hregs.2.2.2.2.2.2.2.2.2.2.2.of_sym_call rba8c hcs)
          hp_step hs_step hpa_rem hsa_rem)
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩
      have hrb_ret_eq : rb_ret = { rb_ret with x0 := 0#64 } := by cases rb_ret; subst hx0_ok; rfl
      conv in regsOwn _ => rw [hrb_ret_eq]
      sym_steps to 0xa8c; sym_bind_regs rba8c
      have hbuild :
          (ptsToU64 msgPtr .full 0x8000000000000001#64 ∗
           ChunkedKeysSampledPBOwn block (msgPtr + 8#64) .full v' ∗
           ptsTo (msgPtr + 0xa8#64) .full tail) ⊢
          V1StatePBOwn block msgPtr .full { curM with innerState := some (.keysSampled v') } := by
        unfold V1StatePBOwn; dsimp only
        refine Entails.trans ?_ (sepExists_intro _ tail)
        exact pure_sepConj_intro_left (φ := msgPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = 56) ⟨hb_msg, htail_len⟩ Entails.rfl
      sep_rw [hbuild]
      have ⟨hlt_s, _⟩ := mergeMessage_suffix hsub
      have hv_le := chunkedKS_mergeMessage_vec_le hsub
      have hmf_ok : V1State.mergeField curM 2#32 wt_f rest 99 =
          .ok ({ curM with innerState := some (.keysSampled v') }, rest') := by
        rw [hmf_eq 99, hsub]; rfl
      have hcostP : mergePhysNeed V1State.Chunked.KeysSampled.mergeField deps.codec.stepPhys deps.codec.errPhys 3 wt_f v0 rest 99 ≤
          deps.codec.stepPhys * (cur.length - rest'.length) := by
        unfold mergePhysNeed; rw [hsub]; dsimp only; exact Nat.mul_le_mul_left _ (by omega)
      have hcostS : mergeSlotsNeed V1State.Chunked.KeysSampled.mergeField deps.codec.stepSlots deps.codec.errSlots 3 wt_f v0 rest 99 ≤
          deps.codec.stepSlots * (cur.length - rest'.length) := by
        unfold mergeSlotsNeed mergePhysNeed; rw [hsub]; dsimp only; exact Nat.mul_le_mul_left _ (by omega)
      obtain ⟨hloop', hbp', hbs'⟩ :=
        loop_ok_of_field protoPrefixStep_v1State_mergeField hgt hdk hmf_ok hcostP hpa_sub hcostS hsa_sub hloop hbp hbs
      have hvec_next : v1MaxVecLen { curM with innerState := some (.keysSampled v') } + rest'.length ≤ deps.codec.maxVecCap := by
        dsimp only [v1MaxVecLen, v1InnerMaxVecLen]; omega
      exact Reaches.mono_pre (by sep_perm)
        (v1_join_a8c_ok deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail (len := len)
          ih { curM with innerState := some (.keysSampled v') } rest' pa' sa' rba8c
          hsp0 hsp_b (by omega) (by omega) hvec_next
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           hregs.2.2.2.2.2.2.2.2.2.2.2.of_sym_call rba8c hcs⟩
          rfl hloop' ⟨hbp', hbs'⟩)
  · conv in regsOwn _ => rw [v1Regs_x0 (rb0.sp - 0x330#64) rfl hregs hx0]
    sym_steps to 0x238
    sym_branch hbeq
    · sym_bind_regs rb620
      exact v1_tag2_mismatch deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail (len := len)
        ih curM cur rest wt_f curPhys curSlots rb620 hdv0 hlen_le hsp0 hsp_b hbs_max hfuel hcur_le
        hvec_cur hgt hdk hinit (v1Regs_after_step hregs rb620) rfl hloop hb
    · have hne2 : rb.x9 + 2#64 ≠ 0#64 := fun heq => by simp [heq] at hbeq
      have hne1 : rb.x9 ≠ 0x8000000000000001#64 := hbr.resolve_left hne2
      sym_steps to 0x244
      sym_branch hbne
      · sym_bind_regs rb620
        exact v1_tag2_mismatch deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail (len := len)
          ih curM cur rest wt_f curPhys curSlots rb620 hdv0 hlen_le hsp0 hsp_b hbs_max hfuel hcur_le
          hvec_cur hgt hdk hinit (v1Regs_after_step hregs rb620) rfl hloop hb
      · exfalso; exact hne1 (bne_eq_false_iff_eq.mp hbne)

/-! ## 2. Tag 6 (`NoHeaderReceived`) Branch (`v1_branch_tag6`) -/

set_option maxHeartbeats 400000 in
private theorem v1_tag6_ok_install
    {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} {fuel : Nat}
    (ih : V1IH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : V1State) (v' : V1State.Chunked.NoHeaderReceived) (rest' raw : List (BitVec 8))
    (Hraw : SepProp) (pa' sa' : Nat) (rb : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hb_msg : msgPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hraw_len : raw.length = 96)
    (hraw_rebuild : ∀ dst : BitVec 64, dst.toNat + 96 ≤ 2 ^ 64 →
      (ptsTo dst .full raw ∗ Hraw) ⊢ ChunkedNoHeaderReceivedPBOwn block dst .full v')
    (hfuel : rest'.length - (rest0.length - len.toNat) ≤ fuel)
    (hcur_le : rest'.length ≤ rest0.length)
    (hvec_le : v1MaxVecLen { curM with innerState := some (.noHeaderReceived v') } + rest'.length ≤ deps.codec.maxVecCap)
    (hregs : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat))
    (hx21 : rb.x21 = 0#64)
    (hloop : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (rest'.length - (rest0.length - len.toNat)) { curM with innerState := some (.noHeaderReceived v') } rest' (rest0.length - len.toNat) 99)
    (hb : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 ()
      { curM with innerState := some (.noHeaderReceived v') } rest' (rest0.length - len.toNat) 99 pa' sa') :
    let sp := rb0.sp - 0x330#64
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0xb10#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0x10 ∗ ptsTo (sp + 0x10#64) .full raw ∗ ptsToUninit (sp + 0x70#64) 128 ∗
        ptsToUninit (sp + 0xf0#64) 0xf0 ∗ ptsToUninit (sp + 0x1e0#64) 0xf0 ∗
        Hraw ∗ SavedFrameV1 sp rb0 ∗ V1StatePBOwn block msgPtr .full curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs ∗ heap pa' sa')
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  intro sp
  have _hcode := deps.h_code_v1; have hvb2c := veneerAt_of_all deps.h_ven_v1 (off := 0xb2c)
  have hneed_drop : deps.dropInnerStack ≤ deps.calleeStackU := deps.calleeStackU_bounds.2.1
  have ⟨hsp_al, _, _, _, _, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  conv in regsOwn _ => rw [v1Regs_x21 sp rfl hregs hx21]
  sep_rw [Entails.of_eq (ptsTo_96_q128 (sp + 0x10#64) raw hraw_len),
          Entails.of_eq (split_nhr_copy2 (sp + 0x1e0#64))]
  simp only [BitVec.add_assoc]
  sym_steps to 0xb2c
  sym_call (drop_no_refund_u_ok deps.codec (deps.drop_opt_inner_ok msgPtr curM pa' sa'))
  sep_rw [Entails.of_eq (stp128_split (sp + 0x1e0#64) (qChunk raw 0) (qChunk raw 1)),
          Entails.of_eq (stp128_split (sp + 0x200#64) (qChunk raw 2) (qChunk raw 3)),
          Entails.of_eq (stp128_split (sp + 0x220#64) (qChunk raw 4) (qChunk raw 5)),
          Entails.of_eq (split_msg_96 msgPtr)]
  simp only [BitVec.add_assoc]
  sym_steps to 0xa8c; sym_bind_regs rba8c
  have hj_s10 := (ptsTo_96_q128 (sp + 0x10#64) raw hraw_len).symm; simp only [BitVec.add_assoc] at hj_s10
  have hj_s1e0 := (ptsTo_96_q128 (sp + 0x1e0#64) raw hraw_len).symm; simp only [BitVec.add_assoc] at hj_s1e0
  have hj_msg := (ptsTo_96_q128 (msgPtr + 8#64) raw hraw_len).symm; simp only [BitVec.add_assoc] at hj_msg
  have hb_msg8 : (msgPtr + 8#64).toNat + 96 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  sep_rw [Entails.of_eq hj_s10, Entails.of_eq hj_s1e0, Entails.of_eq hj_msg]
  sep_rw [hraw_rebuild (msgPtr + 8#64) hb_msg8]
  apply reaches_uninit_ptsTo (sp + 0x10#64) raw 96 hraw_len (by sep_frame; exact Entails.rfl)
  apply reaches_uninit_ptsTo (sp + 0x1e0#64) raw 96 hraw_len (by sep_frame; exact Entails.rfl)
  apply reaches_materialize_uninit (msgPtr + 0x68#64) 120 (by sep_frame; exact Entails.rfl)
  intro tail htail_len
  have hbuild :
      (ptsToU64 msgPtr .full 0x8000000000000005#64 ∗
       ChunkedNoHeaderReceivedPBOwn block (msgPtr + 8#64) .full v' ∗
       ptsTo (msgPtr + 0x68#64) .full tail) ⊢
      V1StatePBOwn block msgPtr .full { curM with innerState := some (.noHeaderReceived v') } := by
    unfold V1StatePBOwn; dsimp only
    refine Entails.trans ?_ (sepExists_intro _ tail)
    exact pure_sepConj_intro_left (φ := msgPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = 120) ⟨hb_msg, htail_len⟩ Entails.rfl
  sep_rw [hbuild]
  have hm_10 := ptsToUninit_merge_step (base := sp + 0x10#64) (m := 96) (n := 128) (by decide)
  have hm_1e0 := ptsToUninit_merge_step (base := sp + 0x1e0#64) (m := 96) (n := 144) (by decide)
  rw [BitVec.add_assoc] at hm_10 hm_1e0
  sep_rw [Entails.of_eq hm_10, Entails.of_eq hm_1e0, Entails.of_eq (split_v1_scratch sp).symm]
  exact Reaches.mono_pre (by dsimp only [sp]; sep_perm)
    (v1_join_a8c_ok deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail (len := len)
      ih { curM with innerState := some (.noHeaderReceived v') } rest' pa' sa' rba8c
      hsp0 hsp_b hfuel hcur_le hvec_le
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       hregs.2.2.2.2.2.2.2.2.2.2.2.of_sym_call rba8c hcs⟩
      rfl hloop hb)

set_option maxHeartbeats 400000 in
private theorem v1_tag6_mismatch
    {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} {fuel : Nat}
    (ih : V1IH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : V1State) (cur rest : List (BitVec 8)) (wt_f : WireType)
    (curPhys curSlots : Nat) (rb : MachineRegs)
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1)
    (hcur_le : cur.length ≤ rest0.length)
    (hvec_cur : v1MaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hgt : rest0.length - len.toNat < cur.length)
    (hdk : decodeKey cur = .ok ((6#32, wt_f), rest))
    (hinit : (match curM.innerState with | some (.noHeaderReceived v) => v | _ => default) = default)
    (hregs : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat))
    (hx0 : rb.x0 = wt_f.toU32.setWidth 64)
    (hloop : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 99)
    (hb : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 () curM cur
      (rest0.length - len.toNat) 99 curPhys curSlots) :
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x674#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
        ptsToUninit (rb0.sp - 0x330#64) 0x2d0 ∗ SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗
        V1StatePBOwn block msgPtr .full curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  let sp := rb0.sp - 0x330#64
  change Reaches onExit _ (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
    ptsToUninit sp 0x2d0 ∗ SavedFrameV1 sp rb0 ∗ V1StatePBOwn block msgPtr .full curM ∗
    ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) _
  have _hcode := deps.h_code_v1; have hv684 := veneerAt_of_all deps.h_ven_v1 (off := 0x684)
  have hneed_sub : deps.codec.stackNeedU 2 5600 ≤ deps.calleeStackU := deps.calleeStackU_bounds.1
  have ⟨hsp_al, _, hb_10, _, hb_f0, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  have hb_10_60 : (sp + 0x10#64).toNat + 0x60 ≤ 2 ^ 64 := by dsimp only [sp]; omega
  have hb_f0_60 : (sp + 0xf0#64).toNat + 0x60 ≤ 2 ^ 64 := by dsimp only [sp]; omega
  have hlt_dv := decodeVarint_length_lt hdv0; have hlt_dk := decodeKey_length_lt hdk
  have hmax_lt := deps.codec.h_maxWireLen_lt
  have hrest_max : rest.length ≤ deps.codec.maxWireLen := by omega
  have hrest_lt62 : rest.length < 2 ^ 62 := by omega
  have hvec_def : optDecMax (default : V1State.Chunked.NoHeaderReceived).receivingHdr + rest.length ≤ deps.codec.maxVecCap := by
    change 0 + rest.length ≤ deps.codec.maxVecCap; omega
  have hmf_eq : ∀ d, V1State.mergeField curM 6#32 wt_f rest d =
      (mergeMessage V1State.Chunked.NoHeaderReceived.mergeField wt_f default rest d >>=
        fun (v', rest') => .ok ({ curM with innerState := some (.noHeaderReceived v') }, rest')) := by
    intro d; rw [v1_mf_tag6]
    exact congrArg (fun v => mergeMessage V1State.Chunked.NoHeaderReceived.mergeField wt_f v rest d >>= _)
      (by revert hinit; cases curM.innerState with | none => intro _; rfl | some st => cases st <;> (intro h; exact h))
  have ⟨hsub_p, hsub_s, hsub_can, hcan_eq⟩ := v1_sub_need_le_u deps msg bs physAvail slotsAvail
    chunkedNHRStepCanon hgt hdk hmf_eq
    (fun _ f' p s hsc => by
      simp only [v1StateStepCanon,
        show (6#32 == 1#32) = false from rfl, show (6#32 == 2#32) = false from rfl, show (6#32 == 3#32) = false from rfl, show (6#32 == 4#32) = false from rfl, show (6#32 == 5#32) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hsc
      split at hsc
      · cases hsc
      · rcases hmc : mergeMsgCanon V1State.Chunked.NoHeaderReceived.mergeField chunkedNHRStepCanon wt_f () default rest 99 with _ | ⟨rf, p0, s0⟩
        · simp [hmc] at hsc
        · rw [hmc] at hsc; simp only [Option.some.injEq, Prod.mk.injEq] at hsc
          rcases hsc with ⟨_, rfl, rfl⟩; exact ⟨rfl, rf, rfl⟩)
    hb
  have htr_wt := wt_setWidth64_tr8 wt_f
  sep_rw [v1StatePBOwn_peek_word0_spec block msgPtr curM]
  sym_open_inv as ⟨w_msg, Rest_msg, hb_msg, _, hre_msg⟩
  sep_rw [hre_msg]
  conv in regsOwn _ => rw [v1Regs_x0 sp rfl hregs hx0]
  sep_rw [Entails.of_eq (split_v1_scratch sp),
          Entails.of_eq (split_nhr_init (sp + 0x10#64)),
          Entails.of_eq (split_nhr_copy1 (sp + 0xf0#64))]
  simp only [BitVec.add_assoc]
  sym_steps to 0x684
  apply reaches_default_nhr block (sp + 0x10#64) hb_10_60
    (by simp only [BitVec.add_assoc]; sep_frame; exact Entails.rfl)
  sym_call (sub_message_merge_u_ok (deps.merge_nhr_ok wt_f (sp + 0x10#64) bufPtrPtr slicePtr
    (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq default rest
    curPhys curSlots hrest_max hvec_def hsub_can))
  rcases hsub : mergeMessage V1State.Chunked.NoHeaderReceived.mergeField wt_f default rest 99 with esub | ⟨v', rest'⟩
  · dsimp only; sym_open_inv as ⟨nhrErr, pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [relocatable_chunkedNoHeaderReceived block nhrErr (sp + 0x10#64) hb_10_60]
    sym_open_inv as ⟨raw, Hraw, hraw_len, hraw_rebuild⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 3)]
    sym_open_inv as ⟨hx0_ne⟩
    sep_rw [Entails.of_eq (ptsTo_96_q128 (sp + 0x10#64) raw hraw_len)]
    simp only [BitVec.add_assoc]
    sym_steps to 0x6a8
    sym_branch hcbz
    · exfalso; exact hx0_ne (beq_iff_eq.mp hcbz)
    · sym_bind_regs rb6ac
      have hj_s10 := (ptsTo_96_q128 (sp + 0x10#64) raw hraw_len).symm; simp only [BitVec.add_assoc] at hj_s10
      have hj_sf0 := ptsTo_96_of_stp (sp + 0xf0#64) raw hraw_len; simp only [BitVec.add_assoc] at hj_sf0
      sep_rw [Entails.of_eq hj_s10, Entails.of_eq hj_sf0]
      sep_rw [hraw_rebuild (sp + 0xf0#64) hb_f0_60]
      apply reaches_uninit_ptsTo (sp + 0x10#64) raw 96 hraw_len (by sep_frame; exact Entails.rfl)
      have m0 := ptsToUninit_merge_step (base := sp + 0x10#64) (m := 96) (n := 128) (by decide)
      have m1 := ptsToUninit_merge_step (base := sp) (m := 0x10) (n := 0xe0) (by decide)
      have hm_158 := ptsToUninit_merge_step (base := sp + 0x158#64) (m := 136) (n := 0xf0) (by decide)
      rw [BitVec.add_assoc] at m0 hm_158
      sep_rw [Entails.of_eq m0, Entails.of_eq m1, Entails.of_eq hm_158]
      obtain ⟨hlin, e, hmm, hp_step, hs_step, hpa_rem, hsa_rem⟩ :=
        v1_sub_err_rem_u deps msg bs physAvail slotsAvail hdv0 hlen_le hgt hdk (hmf_eq 99) hsub hloop hb hpa_sub hsa_sub
      subst hlin
      exact Reaches.mono_pre (by dsimp only [rb6ac, sp]; sep_perm)
        (v1_drop_nhr_6ac deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
          curM nhrErr pa' sa' e rb0 rb6ac hmm hsp0 hsp_b rfl
          (hregs.2.2.2.2.2.2.2.2.2.2.2.of_sym_call rb6ac hcs)
          hp_step hs_step hpa_rem hsa_rem)
  · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩
    sep_rw [relocatable_chunkedNoHeaderReceived block v' (sp + 0x10#64) hb_10_60]
    sym_open_inv as ⟨raw, Hraw, hraw_len, hraw_rebuild⟩
    have hrb_ret_eq : rb_ret = { rb_ret with x0 := 0#64 } := by cases rb_ret; subst hx0_ok; rfl
    conv in regsOwn _ => rw [hrb_ret_eq]
    sep_rw [Entails.of_eq (ptsTo_96_q128 (sp + 0x10#64) raw hraw_len)]
    simp only [BitVec.add_assoc]
    sym_steps to 0xb10; sym_bind_regs rbb10
    have hj_s10 := (ptsTo_96_q128 (sp + 0x10#64) raw hraw_len).symm; simp only [BitVec.add_assoc] at hj_s10
    have hj_sf0 := ptsTo_96_of_stp (sp + 0xf0#64) raw hraw_len; simp only [BitVec.add_assoc] at hj_sf0
    sep_rw [Entails.of_eq hj_s10, Entails.of_eq hj_sf0]
    apply reaches_uninit_ptsTo (sp + 0xf0#64) raw 96 hraw_len (by sep_frame; exact Entails.rfl)
    apply reaches_uninit_u64 (sp + 0x150#64) msgPtr (by sep_frame; exact Entails.rfl)
    have m0 := ptsToUninit_merge_step (base := sp + 0x150#64) (m := 8) (n := 136) (by decide)
    have m1 := ptsToUninit_merge_step (base := sp + 0xf0#64) (m := 96) (n := 144) (by decide)
    rw [BitVec.add_assoc] at m0 m1
    sep_rw [Entails.of_eq m0, Entails.of_eq m1]
    have ⟨hlt_s, _⟩ := mergeMessage_suffix hsub
    have hv_le := chunkedNHR_mergeMessage_vec_le hsub
    obtain ⟨hloop', hb'⟩ := v1_sub_ok_loopU deps msg bs physAvail slotsAvail
      hgt hdk (hmf_eq 99) hsub hcan_eq hpa_sub hsa_sub hloop hb
    have hvec_next : v1MaxVecLen { curM with innerState := some (.noHeaderReceived v') } + rest'.length ≤ deps.codec.maxVecCap := by
      dsimp only [v1MaxVecLen, v1InnerMaxVecLen]
      change _ ≤ 0 + rest.length at hv_le; omega
    exact Reaches.mono_pre (by dsimp only [sp]; sep_perm)
      (v1_tag6_ok_install deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail (len := len)
        ih curM v' rest' raw Hraw pa' sa' rbb10 hsp0 hsp_b hb_msg hraw_len hraw_rebuild
        (by omega) (by omega) hvec_next
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         hregs.2.2.2.2.2.2.2.2.2.2.2.of_sym_call rbb10 hcs⟩
        rfl hloop' hb')

/-- Tag 6 (`NoHeaderReceived`) dispatch branch at `mergeV1StateAtom + 0x25c`. -/
theorem v1_branch_tag6 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} {fuel : Nat}
    (ih : V1IH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : V1State) (cur rest : List (BitVec 8)) (wt_f : WireType)
    (curPhys curSlots : Nat) (rb : MachineRegs)
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1)
    (hcur_le : cur.length ≤ rest0.length)
    (hvec_cur : v1MaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hgt : rest0.length - len.toNat < cur.length)
    (hdk : decodeKey cur = .ok ((6#32, wt_f), rest))
    (hregs : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat))
    (hx0 : rb.x0 = wt_f.toU32.setWidth 64)
    (hw0 : V1Word0Spec curM.innerState rb.x9)
    (hloop : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 99)
    (hb : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 () curM cur
      (rest0.length - len.toNat) 99 curPhys curSlots) :
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x25c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
        ptsToUninit (rb0.sp - 0x330#64) 0x2d0 ∗ SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗
        V1StatePBOwn block msgPtr .full curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have _hcode := deps.h_code_v1
  have ⟨hsp_al, _, _, _, _, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  rcases v1_tag6_word0_dichotomy curM.innerState rb.x9 hw0 with ⟨v0, his, hx9⟩ | ⟨hinit, hbr⟩
  · have hlin : mode = .linear := loopU_step_not_canon hgt hdk
      (by simp [v1StateStepCanon, his]) hb
    subst hlin
    have ⟨hbp, hbs⟩ := hb
    have hv280 := veneerAt_of_all deps.h_ven_v1 (off := 0x280)
    have hneed_sub : deps.codec.stackNeedU 2 5600 ≤ deps.calleeStackU := deps.calleeStackU_bounds.1
    have hlt_dv := decodeVarint_length_lt hdv0; have hlt_dk := decodeKey_length_lt hdk
    have hmax_lt := deps.codec.h_maxWireLen_lt
    have hrest_max : rest.length ≤ deps.codec.maxWireLen := by omega
    have hrest_lt62 : rest.length < 2 ^ 62 := by omega
    have hvec_v0 : optDecMax v0.receivingHdr + rest.length ≤ deps.codec.maxVecCap := by
      dsimp only [v1MaxVecLen] at hvec_cur; rw [his] at hvec_cur
      dsimp only [v1InnerMaxVecLen] at hvec_cur; omega
    have hmf_eq : ∀ d, V1State.mergeField curM 6#32 wt_f rest d =
        (mergeMessage V1State.Chunked.NoHeaderReceived.mergeField wt_f v0 rest d >>=
          fun (v', rest') => .ok ({ curM with innerState := some (.noHeaderReceived v') }, rest')) := by
      intro d; rw [v1_mf_tag6, his]
    have hsub_p := v1_sub_need_le msg bs hgt hdk hmf_eq hbp
    have hsub_s := v1_sub_need_le msg bs hgt hdk hmf_eq hbs
    have htr_wt := wt_setWidth64_tr8 wt_f
    conv in regsOwn _ => rw [v1Regs_x0_x9 hregs hx0 hx9]
    have hvis : V1StatePBOwn block msgPtr .full curM =
        (∃ₛ tail : List (BitVec 8),
          ⌜msgPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = 120⌝ ∗
          ptsToU64 msgPtr .full 0x8000000000000005#64 ∗
          ChunkedNoHeaderReceivedPBOwn block (msgPtr + 8#64) .full v0 ∗
          ptsTo (msgPtr + 0x68#64) .full tail) := by
      unfold V1StatePBOwn; rw [his]
    sep_rw [Entails.of_eq hvis]
    sym_open_inv as ⟨tail, hb_msg, htail_len⟩
    sym_steps to 0x280
    sym_call (sub_message_merge_u_ok (deps.merge_nhr_ok wt_f (msgPtr + 8#64) bufPtrPtr slicePtr
      (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq v0 rest
      curPhys curSlots hrest_max hvec_v0 (fun h => nomatch h)))
    rcases hsub : mergeMessage V1State.Chunked.NoHeaderReceived.mergeField wt_f v0 rest 99 with esub | ⟨v', rest'⟩
    · dsimp only; sym_open_inv as ⟨nhrErr, pa', sa', hpa_sub, hsa_sub⟩
      sym_steps to 0xa8c; sym_bind_regs rba8c
      have hbuild :
          (ptsToU64 msgPtr .full 0x8000000000000005#64 ∗
           ChunkedNoHeaderReceivedPBOwn block (msgPtr + 8#64) .full nhrErr ∗
           ptsTo (msgPtr + 0x68#64) .full tail) ⊢
          V1StatePBOwn block msgPtr .full { curM with innerState := some (.noHeaderReceived nhrErr) } := by
        unfold V1StatePBOwn; dsimp only
        refine Entails.trans ?_ (sepExists_intro _ tail)
        exact pure_sepConj_intro_left (φ := msgPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = 120) ⟨hb_msg, htail_len⟩ Entails.rfl
      sep_rw [hbuild]
      obtain ⟨_, e, hmm, hp_step, hs_step, hpa_rem, hsa_rem⟩ :=
        v1_sub_err_rem_u deps msg bs physAvail slotsAvail hdv0 hlen_le hgt hdk (hmf_eq 99) hsub hloop ⟨hbp, hbs⟩ hpa_sub hsa_sub
      exact Reaches.mono_pre (by dsimp only [rba8c]; sep_perm)
        (v1_join_a8c_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
          { curM with innerState := some (.noHeaderReceived nhrErr) } pa' sa' e rb0 rba8c hmm hsp0 hsp_b
          rfl (hregs.2.2.2.2.2.2.2.2.2.2.2.of_sym_call rba8c hcs)
          hp_step hs_step hpa_rem hsa_rem)
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩
      have hrb_ret_eq : rb_ret = { rb_ret with x0 := 0#64 } := by cases rb_ret; subst hx0_ok; rfl
      conv in regsOwn _ => rw [hrb_ret_eq]
      sym_steps to 0xa8c; sym_bind_regs rba8c
      have hbuild :
          (ptsToU64 msgPtr .full 0x8000000000000005#64 ∗
           ChunkedNoHeaderReceivedPBOwn block (msgPtr + 8#64) .full v' ∗
           ptsTo (msgPtr + 0x68#64) .full tail) ⊢
          V1StatePBOwn block msgPtr .full { curM with innerState := some (.noHeaderReceived v') } := by
        unfold V1StatePBOwn; dsimp only
        refine Entails.trans ?_ (sepExists_intro _ tail)
        exact pure_sepConj_intro_left (φ := msgPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = 120) ⟨hb_msg, htail_len⟩ Entails.rfl
      sep_rw [hbuild]
      have ⟨hlt_s, _⟩ := mergeMessage_suffix hsub
      have hv_le := chunkedNHR_mergeMessage_vec_le hsub
      have hmf_ok : V1State.mergeField curM 6#32 wt_f rest 99 =
          .ok ({ curM with innerState := some (.noHeaderReceived v') }, rest') := by
        rw [hmf_eq 99, hsub]; rfl
      have hcostP : mergePhysNeed V1State.Chunked.NoHeaderReceived.mergeField deps.codec.stepPhys deps.codec.errPhys 3 wt_f v0 rest 99 ≤
          deps.codec.stepPhys * (cur.length - rest'.length) := by
        unfold mergePhysNeed; rw [hsub]; dsimp only; exact Nat.mul_le_mul_left _ (by omega)
      have hcostS : mergeSlotsNeed V1State.Chunked.NoHeaderReceived.mergeField deps.codec.stepSlots deps.codec.errSlots 3 wt_f v0 rest 99 ≤
          deps.codec.stepSlots * (cur.length - rest'.length) := by
        unfold mergeSlotsNeed mergePhysNeed; rw [hsub]; dsimp only; exact Nat.mul_le_mul_left _ (by omega)
      obtain ⟨hloop', hbp', hbs'⟩ :=
        loop_ok_of_field protoPrefixStep_v1State_mergeField hgt hdk hmf_ok hcostP hpa_sub hcostS hsa_sub hloop hbp hbs
      have hvec_next : v1MaxVecLen { curM with innerState := some (.noHeaderReceived v') } + rest'.length ≤ deps.codec.maxVecCap := by
        dsimp only [v1MaxVecLen, v1InnerMaxVecLen]; omega
      exact Reaches.mono_pre (by sep_perm)
        (v1_join_a8c_ok deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail (len := len)
          ih { curM with innerState := some (.noHeaderReceived v') } rest' pa' sa' rba8c
          hsp0 hsp_b (by omega) (by omega) hvec_next
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           hregs.2.2.2.2.2.2.2.2.2.2.2.of_sym_call rba8c hcs⟩
          rfl hloop' ⟨hbp', hbs'⟩)
  · conv in regsOwn _ => rw [v1Regs_x0 (rb0.sp - 0x330#64) rfl hregs hx0]
    sym_steps to 0x260
    sym_branch hbeq
    · sym_bind_regs rb674
      exact v1_tag6_mismatch deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail (len := len)
        ih curM cur rest wt_f curPhys curSlots rb674 hdv0 hlen_le hsp0 hsp_b hbs_max hfuel hcur_le
        hvec_cur hgt hdk hinit (v1Regs_after_step hregs rb674) rfl hloop hb
    · have hne2 : rb.x9 + 2#64 ≠ 0#64 := fun heq => by simp [heq] at hbeq
      have hne5 : rb.x9 ≠ 0x8000000000000005#64 := hbr.resolve_left hne2
      sym_steps to 0x274
      sym_branch hbne
      · sym_bind_regs rb674
        exact v1_tag6_mismatch deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail (len := len)
          ih curM cur rest wt_f curPhys curSlots rb674 hdv0 hlen_le hsp0 hsp_b hbs_max hfuel hcur_le
          hvec_cur hgt hdk hinit (v1Regs_after_step hregs rb674) rfl hloop hb
      · exfalso; exact hne5 (bne_eq_false_iff_eq.mp hbne)

end BranchesB2

end LibsignalBinary.Proofs.Spqr.ProtoMergeV1BranchesB2
