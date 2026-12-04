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
public import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame
import LibsignalBinary.Proofs.Spqr.ProtoMergeReloc
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Copy
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1DropVec

/-!
# SPQR v1.6.0 `V1State::merge` Tag-Dispatch Branch A2: Tag 10 (`ProtoMergeV1BranchesA2`)

Proves the tag-dispatch branch theorem `v1_branch_tag10` (`Ct1Acknowledged`, `0x17c`) of
`mergeV1StateAtom` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeV1BranchesA2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs StackBelow Reaches
  ptsTo ptsToU64 ptsToUninit regsOwn
  sepConj_emp sepConj_assoc sepConj_mono_left
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr RECURSION_LIMIT
  decodeVarint decodeKey mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (decodeVarint_length_lt decodeKey_length_lt
  mergeLoopBin protoPrefixStep_v1State_mergeField)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word
  ChunkedCt1AcknowledgedPBOwn V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeV1StateAtom mergeV1StateJtAtom
  ProstSubCursorOwn prostErrStepPhys prostErrStepSlots mergeMessage_suffix
  mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (veneerAt_of_all LoopBudget)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (err_ptr_ne_zero loop_ok_of_field)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (optDecMax v1InnerMaxVecLen v1MaxVecLen)
open LibsignalBinary.Proofs.Spqr.ProtoMergeReloc (relocatable_chunkedCt1Acknowledged)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon LoopBudgetU
  loopU_step_not_canon sub_message_merge_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (chunkedCAStepCanon v1StateStepCanon)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base (V1MergeDepsU SavedFrameV1 V1LoopRegs
  SimdPreserved v1Regs_norm v1_sp_bounds split_v1_scratch drop_no_refund_u_ok
  v1Post V1IH v1_join_a8c_ok v1_join_a8c_err v1_sub_need_le v1_sub_need_le_u
  v1_sub_ok_loopU v1_sub_err_rem_u)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec (V1Word0Spec v1StatePBOwn_peek_word0_spec
  chunkedCA_mergeMessage_vec_le)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Copy (qChunk u64At stp128_split stp64_split
  ptsToQ ptsTo_eq_ptsToQ_u64 uninitChunks ptsToUninit_eq_chunks
  reaches_uninit_ptsTo reaches_uninit_u64 reaches_build_tagged_v1 reaches_default_ca)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1DropVec (v1_drop_ca_3bc)

/-! ## 1. Pure & Separation-Logic Bridge Helpers -/

private theorem wt_trunc8_eq (wt : WireType) :
    (wt.toU32.setWidth 64).truncate 8 = wt.toU32.truncate 8 := by
  cases wt <;> rfl

private theorem reaches_sep_replace {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre A B R : SepProp} {post : BitVec 64 → SepProp}
    (hAB : A ⊢ B) (hsplit : Pre ⊢ A ∗ R)
    (hk : Reaches onExit pc (B ∗ R) post) :
    Reaches onExit pc Pre post :=
  Reaches.mono_pre (Entails.trans hsplit (sepConj_mono_left R hAB)) hk

private theorem v1StatePBOwn_bounds (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (v : V1State) :
    V1StatePBOwn block ptr .full v ⊢
      ⌜ptr.toNat + 0xe0 ≤ 2 ^ 64⌝ ∗ V1StatePBOwn block ptr .full v := by
  refine Entails.trans (v1StatePBOwn_peek_word0_spec block ptr v) ?_
  apply sepExists_elim; intro w; apply sepExists_elim; intro Rest
  apply pure_sepConj_elim_left; rintro ⟨hb, _, hre⟩
  exact pure_sepConj_intro_left hb hre

private theorem v1_word0_ca (cur : Option V1State.InnerState) (w0 : BitVec 64)
    (hw0 : V1Word0Spec cur w0) :
    (∃ v0, cur = some (.ct1Acknowledged v0) ∧ w0 = 0x8000000000000009#64) ∨
    ((match cur with | some (.ct1Acknowledged v) => v | _ => default) = default ∧
      w0 ≠ 0x8000000000000009#64) := by
  rcases cur with _ | st
  · right; refine ⟨rfl, ?_⟩; rw [hw0]; decide
  · cases st with
    | ct1Acknowledged v0 => left; exact ⟨v0, rfl, hw0⟩
    | ct1Sampled _ => right; refine ⟨rfl, fun h => ?_⟩; rw [h] at hw0; exact absurd hw0.2 (by decide)
    | _ => right; refine ⟨rfl, ?_⟩; rw [hw0]; decide

private theorem v1_mf_ca_eq (curM : V1State) (subInit : V1State.Chunked.Ct1Acknowledged)
    (wt_f : WireType) (rest : List (BitVec 8))
    (hinit : (match curM.innerState with | some (.ct1Acknowledged v) => v | _ => default) = subInit) :
    ∀ d, V1State.mergeField curM 10#32 wt_f rest d =
      (mergeMessage V1State.Chunked.Ct1Acknowledged.mergeField wt_f subInit rest d >>= fun (v', rest') =>
        .ok ({ curM with innerState := some (.ct1Acknowledged v') }, rest')) := by
  subst hinit; intro d; unfold V1State.mergeField V1State.InnerState.merge
  simp only [show (decide (10#32 ≥ 1#32) && decide (10#32 ≤ 11#32)) = true from rfl,
    show (10#32 == 1#32) = false from rfl, show (10#32 == 2#32) = false from rfl,
    show (10#32 == 3#32) = false from rfl, show (10#32 == 4#32) = false from rfl,
    show (10#32 == 5#32) = false from rfl, show (10#32 == 6#32) = false from rfl,
    show (10#32 == 7#32) = false from rfl, show (10#32 == 8#32) = false from rfl,
    show (10#32 == 9#32) = false from rfl, show (10#32 == 10#32) = true from rfl,
    Bool.false_eq_true, ↓reduceIte]
  rcases curM.innerState with _ | st
  · dsimp only; rcases mergeMessage V1State.Chunked.Ct1Acknowledged.mergeField wt_f default rest d with _ | ⟨_, _⟩ <;> rfl
  · cases st <;> (dsimp only; rcases mergeMessage V1State.Chunked.Ct1Acknowledged.mergeField wt_f _ rest d with _ | ⟨_, _⟩ <;> rfl)

/-! ## 2. Tag 10 (`Ct1Acknowledged`, `0x17c`) -/

section BranchesA2

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : V1MergeDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : V1State) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

set_option maxHeartbeats 300000 in
private theorem v1_tag10_copy3_install {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} {fuel : Nat}
    (ih : V1IH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : V1State) (rest' raw : List (BitVec 8)) (H : SepProp)
    (v' : V1State.Chunked.Ct1Acknowledged) (pa' sa' : Nat) (rb : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hb_msg : msgPtr.toNat + 0xe0 ≤ 2 ^ 64) (hraw_len : raw.length = 0xa8)
    (hraw_rebuild : ∀ dst : BitVec 64, dst.toNat + 0xa8 ≤ 2 ^ 64 →
      (ptsTo dst .full raw ∗ H) ⊢ ChunkedCt1AcknowledgedPBOwn block dst .full v')
    (hfuel : rest'.length - (rest0.length - len.toNat) ≤ fuel)
    (hcur_le : rest'.length ≤ rest0.length)
    (hvec_le : v1MaxVecLen { curM with innerState := some (.ct1Acknowledged v') } + rest'.length ≤
      deps.codec.maxVecCap)
    (hloop' : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (rest'.length - (rest0.length - len.toNat))
        { curM with innerState := some (.ct1Acknowledged v') } rest' (rest0.length - len.toNat) 99)
    (hb' : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 ()
      { curM with innerState := some (.ct1Acknowledged v') } rest' (rest0.length - len.toNat) 99 pa' sa')
    (hregs : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat))
    (hx21 : rb.x21 = 0#64) :
    let sp := rb0.sp - 0x330#64
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x8f0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0x1e0 ∗ ptsTo (sp + 0x1e0#64) .full raw ∗ H ∗
        ptsToUninit (sp + 0x288#64) 72 ∗ SavedFrameV1 sp rb0 ∗
        ptsToUninit msgPtr 0xe0 ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗
        ptsTo dataPtr dq bs ∗ heap pa' sa')
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  intro sp
  have _hcode := deps.h_code_v1
  have ⟨hsp_al, _, _, _, _, _, hb1e0, hal1e0, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  have hq1e0 := ptsTo_eq_ptsToQ_u64 (sp + 0x1e0#64) raw 10 (by decide) hraw_len
  dsimp only [ptsToQ] at hq1e0; simp only [BitVec.add_assoc, sepConj_emp] at hq1e0
  have hsplit_msg : ptsToUninit msgPtr 0xe0 =
      (ptsToUninit msgPtr 8 ∗
       ptsToUninit (msgPtr + 8#64) 16 ∗ ptsToUninit (msgPtr + 0x18#64) 16 ∗
       ptsToUninit (msgPtr + 0x28#64) 16 ∗ ptsToUninit (msgPtr + 0x38#64) 16 ∗
       ptsToUninit (msgPtr + 0x48#64) 16 ∗ ptsToUninit (msgPtr + 0x58#64) 16 ∗
       ptsToUninit (msgPtr + 0x68#64) 16 ∗ ptsToUninit (msgPtr + 0x78#64) 16 ∗
       ptsToUninit (msgPtr + 0x88#64) 16 ∗ ptsToUninit (msgPtr + 0x98#64) 16 ∗
       ptsToUninit (msgPtr + 0xa8#64) 8 ∗ ptsToUninit (msgPtr + 0xb0#64) 48) := by
    have h := ptsToUninit_eq_chunks msgPtr [8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8, 48] (by decide)
    dsimp only [uninitChunks, List.sum_cons, List.sum_nil] at h
    simp only [BitVec.add_zero, sepConj_emp] at h; exact h
  sep_rw [Entails.of_eq hq1e0, Entails.of_eq hsplit_msg]
  have hrb_eq : rb =
      { rb with
        sp := sp, x29 := sp + 0x2d0#64, x19 := bufPtrPtr, x20 := msgPtr, x21 := 0#64,
        x22 := 0x8000000000000000#64, x23 := vecNoneNicheWord,
        x24 := pl.atomAddr mergeV1StateJtAtom.id, x25 := sp + 0xf0#64, x26 := slicePtr,
        x27 := nicheMinus2Word, x28 := BitVec.ofNat 64 (rest0.length - len.toNat) } := by
    have hn := v1Regs_norm hregs; (conv_lhs => rw [hn]); cases rb; dsimp only [sp] at *; subst hx21; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0xa8c; sym_bind_regs rba8c
  have hj_msg := (ptsTo_eq_ptsToQ_u64 (msgPtr + 8#64) raw 10 (by decide) hraw_len).symm
  dsimp only [ptsToQ] at hj_msg; simp only [BitVec.add_assoc, sepConj_emp] at hj_msg
  apply reaches_sep_replace (Entails.of_eq hj_msg) (by sep_frame; exact Entails.rfl)
  have hb_dst : (msgPtr + 8#64).toNat + 0xa8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  apply reaches_sep_replace (hraw_rebuild (msgPtr + 8#64) hb_dst) (by sep_frame; exact Entails.rfl)
  let nextM : V1State := { curM with innerState := some (.ct1Acknowledged v') }
  apply reaches_build_tagged_v1 block msgPtr 0x8000000000000009#64 0xa8 48 nextM hb_msg
    (by dsimp only [V1StatePBOwn, nextM]; exact Entails.rfl) (by sep_frame; exact Entails.rfl)
  apply reaches_sep_replace (Entails.of_eq hq1e0.symm) (by sep_frame; exact Entails.rfl)
  apply reaches_uninit_ptsTo (sp + 0x1e0#64) raw 0xa8 hraw_len (by sep_frame; exact Entails.rfl)
  have hm_sp :
      (ptsToUninit sp 0x1e0 ∗ ptsToUninit (sp + 0x1e0#64) 0xa8 ∗ ptsToUninit (sp + 0x288#64) 72) =
      ptsToUninit sp 0x2d0 := by
    have h := (ptsToUninit_eq_chunks sp [0x1e0, 0xa8, 72] (by decide)).symm
    dsimp only [uninitChunks, List.sum_cons, List.sum_nil] at h
    simp only [BitVec.add_zero, sepConj_emp] at h; exact h
  apply reaches_sep_replace (Entails.of_eq hm_sp) (by sep_frame; exact Entails.rfl)
  exact Reaches.mono_pre (by dsimp only [sp]; sep_perm)
    (v1_join_a8c_ok deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      ih nextM rest' pa' sa' rba8c hsp0 hsp_b hfuel hcur_le hvec_le
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hregs.2.2.2.2.2.2.2.2.2.2.2.of_step rba8c⟩
      rfl hloop' hb')

set_option maxHeartbeats 300000 in
private theorem v1_tag10_ok_install {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} {fuel : Nat}
    (ih : V1IH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : V1State) (rest' raw : List (BitVec 8)) (H : SepProp)
    (v' : V1State.Chunked.Ct1Acknowledged) (pa' sa' : Nat) (rb : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hraw_len : raw.length = 0xa8)
    (hraw_rebuild : ∀ dst : BitVec 64, dst.toNat + 0xa8 ≤ 2 ^ 64 →
      (ptsTo dst .full raw ∗ H) ⊢ ChunkedCt1AcknowledgedPBOwn block dst .full v')
    (hfuel : rest'.length - (rest0.length - len.toNat) ≤ fuel)
    (hcur_le : rest'.length ≤ rest0.length)
    (hvec_le : v1MaxVecLen { curM with innerState := some (.ct1Acknowledged v') } + rest'.length ≤
      deps.codec.maxVecCap)
    (hloop' : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (rest'.length - (rest0.length - len.toNat))
        { curM with innerState := some (.ct1Acknowledged v') } rest' (rest0.length - len.toNat) 99)
    (hb' : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 ()
      { curM with innerState := some (.ct1Acknowledged v') } rest' (rest0.length - len.toNat) 99 pa' sa')
    (hregs : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat))
    (hx21 : rb.x21 = 0#64) :
    let sp := rb0.sp - 0x330#64
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x8b8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0x10 ∗ ptsTo (sp + 0x10#64) .full raw ∗ H ∗
        ptsToUninit (sp + 0xb8#64) 56 ∗ ptsToUninit (sp + 0xf0#64) 0xa8 ∗
        ptsToUninit (sp + 0x198#64) 8 ∗ ptsToUninit (sp + 0x1a0#64) 64 ∗
        ptsToUninit (sp + 0x1e0#64) 0xf0 ∗ SavedFrameV1 sp rb0 ∗
        V1StatePBOwn block msgPtr .full curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗
        ptsTo dataPtr dq bs ∗ heap pa' sa')
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  intro sp
  have _hcode := deps.h_code_v1; have hv8ec := veneerAt_of_all deps.h_ven_v1 (off := 0x8ec)
  have hstk := deps.calleeStackU_bounds
  have ⟨hsp_al, _, _, _, _, _, hb1e0, hal1e0, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  have hneed_drop : deps.dropInnerStack ≤ deps.calleeStackU := hstk.2.1
  sep_rw [v1StatePBOwn_bounds block msgPtr curM]; sym_open_inv
  have hb_msg : msgPtr.toNat + 0xe0 ≤ 2 ^ 64 := ‹_›
  have hq10 := ptsTo_eq_ptsToQ_u64 (sp + 0x10#64) raw 10 (by decide) hraw_len
  dsimp only [ptsToQ] at hq10; simp only [BitVec.add_assoc, sepConj_emp] at hq10
  have hsplit_1e0 : ptsToUninit (sp + 0x1e0#64) 0xf0 =
      (ptsToUninit (sp + 0x1e0#64) 32 ∗ ptsToUninit (sp + 0x200#64) 32 ∗
       ptsToUninit (sp + 0x220#64) 32 ∗ ptsToUninit (sp + 0x240#64) 32 ∗
       ptsToUninit (sp + 0x260#64) 32 ∗ ptsToUninit (sp + 0x280#64) 8 ∗
       ptsToUninit (sp + 0x288#64) 72) := by
    have h := ptsToUninit_eq_chunks (sp + 0x1e0#64) [32, 32, 32, 32, 32, 8, 72] (by decide)
    dsimp only [uninitChunks, List.sum_cons, List.sum_nil] at h
    simp only [BitVec.add_assoc, sepConj_emp] at h; exact h
  sep_rw [Entails.of_eq hq10, Entails.of_eq hsplit_1e0]
  have hrb_eq : rb =
      { rb with
        sp := sp, x29 := sp + 0x2d0#64, x19 := bufPtrPtr, x20 := msgPtr, x21 := 0#64,
        x22 := 0x8000000000000000#64, x23 := vecNoneNicheWord,
        x24 := pl.atomAddr mergeV1StateJtAtom.id, x25 := sp + 0xf0#64, x26 := slicePtr,
        x27 := nicheMinus2Word, x28 := BitVec.ofNat 64 (rest0.length - len.toNat) } := by
    have hn := v1Regs_norm hregs; (conv_lhs => rw [hn]); cases rb; dsimp only [sp] at *; subst hx21; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x8ec
  sym_call (drop_no_refund_u_ok deps.codec (deps.drop_opt_inner_ok msgPtr curM pa' sa'))
  sym_bind_regs rb8f0
  have hs0 := stp128_split (sp + 0x1e0#64) (qChunk raw 0) (qChunk raw 1)
  have hs1 := stp128_split (sp + 0x200#64) (qChunk raw 2) (qChunk raw 3)
  have hs2 := stp128_split (sp + 0x220#64) (qChunk raw 4) (qChunk raw 5)
  have hs3 := stp128_split (sp + 0x240#64) (qChunk raw 6) (qChunk raw 7)
  have hs4 := stp128_split (sp + 0x260#64) (qChunk raw 8) (qChunk raw 9)
  simp only [BitVec.add_assoc] at hs0 hs1 hs2 hs3 hs4
  sep_rw [Entails.of_eq hs0, Entails.of_eq hs1, Entails.of_eq hs2, Entails.of_eq hs3, Entails.of_eq hs4]
  have hj_1e0 := (ptsTo_eq_ptsToQ_u64 (sp + 0x1e0#64) raw 10 (by decide) hraw_len).symm
  dsimp only [ptsToQ] at hj_1e0; simp only [BitVec.add_assoc, sepConj_emp] at hj_1e0
  apply reaches_sep_replace (Entails.of_eq hj_1e0) (by sep_frame; exact Entails.rfl)
  apply reaches_sep_replace (Entails.of_eq hq10.symm) (by sep_frame; exact Entails.rfl)
  apply reaches_uninit_ptsTo (sp + 0x10#64) raw 0xa8 hraw_len (by sep_frame; exact Entails.rfl)
  have hm_1e0 :
      (ptsToUninit sp 0x10 ∗ ptsToUninit (sp + 0x10#64) 0xa8 ∗ ptsToUninit (sp + 0xb8#64) 56 ∗
       ptsToUninit (sp + 0xf0#64) 0xa8 ∗ ptsToUninit (sp + 0x198#64) 8 ∗
       ptsToUninit (sp + 0x1a0#64) 64) =
      ptsToUninit sp 0x1e0 := by
    have h := (ptsToUninit_eq_chunks sp [0x10, 0xa8, 56, 0xa8, 8, 64] (by decide)).symm
    dsimp only [uninitChunks, List.sum_cons, List.sum_nil] at h
    simp only [BitVec.add_zero, sepConj_emp] at h; exact h
  apply reaches_sep_replace (Entails.of_eq hm_1e0) (by sep_frame; exact Entails.rfl)
  exact Reaches.mono_pre (by dsimp only [sp]; sep_perm)
    (v1_tag10_copy3_install deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      ih curM rest' raw H v' pa' sa' rb8f0 hsp0 hsp_b hb_msg hraw_len hraw_rebuild
      hfuel hcur_le hvec_le hloop' hb'
      ⟨rfl, rfl, rfl, rfl, rfl, rfl,
       rfl, rfl, rfl, rfl, rfl,
       hregs.2.2.2.2.2.2.2.2.2.2.2.of_sym_call rb8f0 hcs⟩
      rfl)

private theorem v1_tag10_copy1_step (rb0 rb : MachineRegs) (sp : BitVec 64)
    (vOut : V1State.Chunked.Ct1Acknowledged) (R384 : SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hsp_def : sp = rb0.sp - 0x330#64) (hrb_sp : rb.sp = sp) (hrb_x20 : rb.x20 = msgPtr)
    (hk :
      ∀ (raw : List (BitVec 8)) (H : SepProp) (rb3b8 : MachineRegs),
        raw.length = 0xa8 →
        (∀ dst : BitVec 64, dst.toNat + 0xa8 ≤ 2 ^ 64 →
          (ptsTo dst .full raw ∗ H) ⊢ ChunkedCt1AcknowledgedPBOwn block dst .full vOut) →
        rb3b8.sp = sp → rb3b8.x0 = rb.x0 → rb3b8.x21 = rb.x0 →
        rb3b8.x29 = rb.x29 → rb3b8.x19 = rb.x19 → rb3b8.x20 = msgPtr →
        rb3b8.x22 = rb.x22 → rb3b8.x23 = rb.x23 → rb3b8.x24 = rb.x24 →
        rb3b8.x25 = rb.x25 → rb3b8.x26 = rb.x26 → rb3b8.x27 = rb.x27 → rb3b8.x28 = rb.x28 →
        (SimdPreserved rb0 rb → SimdPreserved rb0 rb3b8) →
        Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x3b8#64)
          (ctx ∗ regsOwn rb3b8 ∗ ptsTo (sp + 0x10#64) .full raw ∗
            ptsTo (sp + 0xf0#64) .full raw ∗ H ∗
            ptsToU64 (sp + 0x198#64) .full msgPtr ∗
            ptsToUninit (sp + 0x1a0#64) 64 ∗ R384)
          (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0)) :
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x384#64)
      (ctx ∗ regsOwn rb ∗ ChunkedCt1AcknowledgedPBOwn block (sp + 0x10#64) .full vOut ∗
        ptsToUninit (sp + 0xf0#64) 0xf0 ∗ R384)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  subst hsp_def
  let sp := rb0.sp - 0x330#64
  have _hcode := deps.h_code_v1
  have ⟨hsp_al, _, hb10_e0, hal10, hb_f0, hal_f0, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  have hb10_a8 : (sp + 0x10#64).toNat + 0xa8 ≤ 2 ^ 64 := by dsimp only [sp]; omega
  sep_rw [relocatable_chunkedCt1Acknowledged block vOut (sp + 0x10#64) hb10_a8]
  sym_open_inv as ⟨raw, H⟩
  have hraw_len : raw.length = 0xa8 := ‹_›
  have hraw_rebuild : ∀ dst : BitVec 64, dst.toNat + 0xa8 ≤ 2 ^ 64 →
      (ptsTo dst .full raw ∗ H) ⊢ ChunkedCt1AcknowledgedPBOwn block dst .full vOut := ‹_›
  have hq10 := ptsTo_eq_ptsToQ_u64 (sp + 0x10#64) raw 10 (by decide) hraw_len
  dsimp only [ptsToQ] at hq10; simp only [BitVec.add_assoc, sepConj_emp] at hq10
  have hsplit_f0 : ptsToUninit (sp + 0xf0#64) 0xf0 =
      (ptsToUninit (sp + 0xf0#64) 32 ∗ ptsToUninit (sp + 0x110#64) 32 ∗
       ptsToUninit (sp + 0x130#64) 32 ∗ ptsToUninit (sp + 0x150#64) 32 ∗
       ptsToUninit (sp + 0x170#64) 32 ∗ ptsToUninit (sp + 0x190#64) 16 ∗
       ptsToUninit (sp + 0x1a0#64) 64) := by
    have h := ptsToUninit_eq_chunks (sp + 0xf0#64) [32, 32, 32, 32, 32, 16, 64] (by decide)
    dsimp only [uninitChunks, List.sum_cons, List.sum_nil] at h
    simp only [BitVec.add_assoc, sepConj_emp] at h; exact h
  sep_rw [Entails.of_eq hq10, Entails.of_eq hsplit_f0]
  have hrb_eq : rb = { rb with sp := sp, x20 := msgPtr } := by
    cases rb; dsimp only [sp] at *; subst hrb_sp hrb_x20; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x3b8; sym_bind_regs rb3b8
  have hs0 := stp128_split (sp + 0xf0#64) (qChunk raw 0) (qChunk raw 1)
  have hs1 := stp128_split (sp + 0x110#64) (qChunk raw 2) (qChunk raw 3)
  have hs2 := stp128_split (sp + 0x130#64) (qChunk raw 4) (qChunk raw 5)
  have hs3 := stp128_split (sp + 0x150#64) (qChunk raw 6) (qChunk raw 7)
  have hs4 := stp128_split (sp + 0x170#64) (qChunk raw 8) (qChunk raw 9)
  have hs5 := stp64_split (sp + 0x190#64) (u64At raw 160) msgPtr
  simp only [BitVec.add_assoc] at hs0 hs1 hs2 hs3 hs4 hs5
  sep_rw [Entails.of_eq hs0, Entails.of_eq hs1, Entails.of_eq hs2, Entails.of_eq hs3,
          Entails.of_eq hs4, Entails.of_eq hs5]
  have hj_f0 := (ptsTo_eq_ptsToQ_u64 (sp + 0xf0#64) raw 10 (by decide) hraw_len).symm
  dsimp only [ptsToQ] at hj_f0; simp only [BitVec.add_assoc, sepConj_emp] at hj_f0
  apply reaches_sep_replace (Entails.of_eq hj_f0) (by sep_frame; exact Entails.rfl)
  apply reaches_sep_replace (Entails.of_eq hq10.symm) (by sep_frame; exact Entails.rfl)
  exact Reaches.mono_pre (by dsimp only [sp]; sep_perm)
    (hk raw H rb3b8 hraw_len hraw_rebuild rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun hs => hs.of_step rb3b8))

private theorem v1_tag10_mismatch {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} {fuel : Nat}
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
    (hdk : decodeKey cur = .ok ((10#32, wt_f), rest))
    (hdef : (match curM.innerState with | some (.ct1Acknowledged v) => v | _ => default) = default)
    (hregs : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat))
    (hx0 : rb.x0 = wt_f.toU32.setWidth 64)
    (hloop : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 99)
    (hb : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 () curM cur
      (rest0.length - len.toNat) 99 curPhys curSlots) :
    let sp := rb0.sp - 0x330#64
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x370#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0x2d0 ∗ SavedFrameV1 sp rb0 ∗
        V1StatePBOwn block msgPtr .full curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  intro sp
  have _hcode := deps.h_code_v1; have hv380 := veneerAt_of_all deps.h_ven_v1 (off := 0x380)
  have hstk := deps.calleeStackU_bounds
  have ⟨hsp_al, _, hb10_e0, hal10, hb_f0, hal_f0, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  have hlt_dk := decodeKey_length_lt hdk; have hlt_dv0 := decodeVarint_length_lt hdv0
  have hrest_max : rest.length ≤ deps.codec.maxWireLen := by omega
  have hrest_lt62 : rest.length < 2 ^ 62 := Nat.lt_of_le_of_lt hrest_max deps.codec.h_maxWireLen_lt
  have hvec_def : optDecMax (default : V1State.Chunked.Ct1Acknowledged).receivingEk + rest.length ≤
      deps.codec.maxVecCap := by change 0 + rest.length ≤ _; omega
  have hneed_lvl : deps.codec.stackNeedU 2 5600 ≤ deps.calleeStackU := hstk.1
  have hmf_eq := v1_mf_ca_eq curM default wt_f rest hdef
  have ⟨hp_need, hs_need, hsub_can, hcan_eq⟩ := v1_sub_need_le_u deps msg bs physAvail slotsAvail
    chunkedCAStepCanon hgt hdk hmf_eq
    (fun _ f' p s hsc => by
      simp only [v1StateStepCanon,
        show (10#32 == 1#32) = false from rfl, show (10#32 == 2#32) = false from rfl,
        show (10#32 == 3#32) = false from rfl, show (10#32 == 4#32) = false from rfl,
        show (10#32 == 5#32) = false from rfl, show (10#32 == 6#32) = false from rfl,
        show (10#32 == 7#32) = false from rfl, show (10#32 == 8#32) = false from rfl,
        show (10#32 == 9#32) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hsc
      split at hsc
      · cases hsc
      · rcases hmc : mergeMsgCanon V1State.Chunked.Ct1Acknowledged.mergeField chunkedCAStepCanon wt_f () default rest 99 with _ | ⟨rf, p0, s0⟩
        · simp [hmc] at hsc
        · rw [hmc] at hsc; simp only [Option.some.injEq, Prod.mk.injEq] at hsc
          rcases hsc with ⟨_, rfl, rfl⟩; exact ⟨rfl, rf, rfl⟩)
    hb
  have hb10_a8 : (sp + 0x10#64).toNat + 0xa8 ≤ 2 ^ 64 := by dsimp only [sp]; omega
  have hbf0_a8 : (sp + 0xf0#64).toNat + 0xa8 ≤ 2 ^ 64 := by dsimp only [sp]; omega
  have hwt8 := wt_trunc8_eq wt_f; have h99 : 99 ≤ RECURSION_LIMIT := by decide
  have hsplit_10 : ptsToUninit (sp + 0x10#64) 0xe0 =
      (ptsToUninit (sp + 0x10#64) 8 ∗ ptsToUninit (sp + 0x18#64) 120 ∗
       ptsToUninit (sp + 0x90#64) 8 ∗ ptsToUninit (sp + 0x98#64) 32 ∗
       ptsToUninit (sp + 0xb8#64) 56) := by
    have h := ptsToUninit_eq_chunks (sp + 0x10#64) [8, 120, 8, 32, 56] (by decide)
    dsimp only [uninitChunks, List.sum_cons, List.sum_nil] at h
    simp only [BitVec.add_assoc, sepConj_emp] at h; exact h
  sep_rw [Entails.of_eq (split_v1_scratch sp), Entails.of_eq hsplit_10]
  have hrb_eq : rb =
      { rb with
        sp := sp, x29 := sp + 0x2d0#64, x0 := wt_f.toU32.setWidth 64,
        x19 := bufPtrPtr, x20 := msgPtr, x22 := 0x8000000000000000#64,
        x23 := vecNoneNicheWord, x24 := pl.atomAddr mergeV1StateJtAtom.id,
        x25 := sp + 0xf0#64, x26 := slicePtr, x27 := nicheMinus2Word,
        x28 := BitVec.ofNat 64 (rest0.length - len.toNat) } := by
    have hn := v1Regs_norm hregs; (conv_lhs => rw [hn]); cases rb; subst hx0; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x380
  apply reaches_default_ca block (sp + 0x10#64) hb10_a8
    (by simp only [BitVec.add_assoc]; sep_frame; exact Entails.rfl)
  sym_call (sub_message_merge_u_ok (baseBs := bs)
    (deps.merge_ca_ok wt_f (sp + 0x10#64) bufPtrPtr slicePtr
      (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq default rest curPhys curSlots
      hrest_max hvec_def hsub_can))
  rcases hsub : mergeMessage V1State.Chunked.Ct1Acknowledged.mergeField wt_f default rest 99 with esub | ⟨v', rest'⟩
  · dsimp only
    sym_open_inv as ⟨caErr, pa', sa'⟩; sym_bind_regs rb384
    obtain ⟨hlin, e, hmm, hp_step, hs_step, hpa', hsa'⟩ :=
      v1_sub_err_rem_u deps msg bs physAvail slotsAvail hdv0 hlen_le hgt hdk
        (hmf_eq 99) hsub hloop hb ‹_› ‹_›
    subst hlin
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb384.x0) (k := 3)]; sym_open_inv
    have hx0_ne : rb384.x0 ≠ 0#64 := ‹_›
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (v1_tag10_copy1_step deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        rb0 rb384 sp caErr _ hsp0 hsp_b rfl rfl rfl ?_)
    intro raw H rb3b8 hraw_len hraw_rebuild hsp3b8 hx0_3b8 hx21_3b8 _ _ _ _ _ _ _ _ _ _ hsimd3b8
    have hrb3b8 : rb3b8 = { rb3b8 with sp := sp, x0 := rb384.x0 } := by
      cases rb3b8; dsimp only [sp] at *; subst hsp3b8 hx0_3b8; rfl
    conv in regsOwn _ => rw [hrb3b8]
    sym_branch hcbz0
    · exfalso; exact hx0_ne (eq_of_beq hcbz0)
    · sym_bind_regs rb3bc
      apply reaches_sep_replace (hraw_rebuild (sp + 0xf0#64) hbf0_a8) (by sep_frame; exact Entails.rfl)
      apply reaches_uninit_ptsTo (sp + 0x10#64) raw 0xa8 hraw_len (by sep_frame; exact Entails.rfl)
      have hm_low :
          (ptsToUninit sp 0x10 ∗ ptsToUninit (sp + 0x10#64) 0xa8 ∗ ptsToUninit (sp + 0xb8#64) 56) =
          ptsToUninit sp 0xf0 := by
        have h := (ptsToUninit_eq_chunks sp [0x10, 0xa8, 56] (by decide)).symm
        dsimp only [uninitChunks, List.sum_cons, List.sum_nil] at h
        simp only [BitVec.add_zero, sepConj_emp] at h; exact h
      have hm_high :
          (ptsToUninit (sp + 0x1a0#64) 64 ∗ ptsToUninit (sp + 0x1e0#64) 0xf0) =
          ptsToUninit (sp + 0x1a0#64) 0x130 := by
        have h := (ptsToUninit_eq_chunks (sp + 0x1a0#64) [64, 0xf0] (by decide)).symm
        dsimp only [uninitChunks, List.sum_cons, List.sum_nil] at h
        simp only [BitVec.add_assoc, sepConj_emp] at h; exact h
      apply reaches_sep_replace (Entails.of_eq hm_low) (by sep_frame; exact Entails.rfl)
      apply reaches_sep_replace (Entails.of_eq hm_high) (by sep_frame; exact Entails.rfl)
      have hx21_eq : rb3bc.x21 = rb384.x0 := hx21_3b8
      rw [← hx21_eq]
      exact Reaches.mono_pre (by dsimp only [sp]; sep_perm)
        (v1_drop_ca_3bc deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
          curM caErr (rest0.length - len.toNat) pa' sa' e rb0 rb3bc hmm hsp0 hsp_b rfl
          ((hsimd3b8 (hregs.2.2.2.2.2.2.2.2.2.2.2.of_sym_call rb384 hcs)).of_step rb3bc)
          hp_step hs_step hpa' hsa')
  · dsimp only
    sym_open_inv as ⟨pa', sa'⟩; sym_bind_regs rb384
    have hx0_ret : rb384.x0 = 0#64 := ‹_›
    obtain ⟨hloop', hb'⟩ := v1_sub_ok_loopU deps msg bs physAvail slotsAvail
      hgt hdk (hmf_eq 99) hsub hcan_eq ‹_› ‹_› hloop hb
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (v1_tag10_copy1_step deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        rb0 rb384 sp v' _ hsp0 hsp_b rfl rfl rfl ?_)
    intro raw H rb3b8 hraw_len hraw_rebuild hsp3b8 hx0_3b8 hx21_3b8 h29 h19 h20 h22 h23 h24 h25 h26 h27 h28 hsimd3b8
    have hx0_z : rb3b8.x0 = 0#64 := hx0_3b8.trans hx0_ret
    have hrb3b8 : rb3b8 = { rb3b8 with sp := sp, x0 := 0#64 } := by
      cases rb3b8; dsimp only [sp] at *; subst hsp3b8 hx0_z; rfl
    conv in regsOwn _ => rw [hrb3b8]
    sym_steps to 0x8b8; sym_bind_regs rb8b8
    apply reaches_uninit_ptsTo (sp + 0xf0#64) raw 0xa8 hraw_len (by sep_frame; exact Entails.rfl)
    apply reaches_uninit_u64 (sp + 0x198#64) msgPtr (by sep_frame; exact Entails.rfl)
    have ⟨hlt_s, _⟩ := mergeMessage_suffix hsub
    have hv_sub := chunkedCA_mergeMessage_vec_le hsub
    exact Reaches.mono_pre (by dsimp only [sp]; sep_perm)
      (v1_tag10_ok_install deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        ih curM rest' raw H v' pa' sa' rb8b8 hsp0 hsp_b hraw_len hraw_rebuild
        (by omega) (by omega)
        (by dsimp only [v1MaxVecLen, v1InnerMaxVecLen]; change optDecMax v'.receivingEk + rest'.length ≤ 0 + rest.length at hv_sub; omega)
        hloop' hb'
        ⟨rfl, h29, h19, h20, h22, h23, h24, h25, h26, h27, h28,
         (hsimd3b8 (hregs.2.2.2.2.2.2.2.2.2.2.2.of_sym_call rb384 hcs)).of_step rb8b8⟩
        (hx21_3b8.trans hx0_ret))

theorem v1_branch_tag10 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} {fuel : Nat}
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
    (hdk : decodeKey cur = .ok ((10#32, wt_f), rest))
    (hregs : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat))
    (hx0 : rb.x0 = wt_f.toU32.setWidth 64)
    (hw0 : V1Word0Spec curM.innerState rb.x9)
    (hloop : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 99)
    (hb : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 () curM cur
      (rest0.length - len.toNat) 99 curPhys curSlots) :
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x17c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
        ptsToUninit (rb0.sp - 0x330#64) 0x2d0 ∗ SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗
        V1StatePBOwn block msgPtr .full curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have _hcode := deps.h_code_v1
  have ⟨hsp_al, _, _, _, _, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  rcases v1_word0_ca curM.innerState rb.x9 hw0 with ⟨v0, hcur, hx9⟩ | ⟨hdef, hx9_ne⟩
  · have hlin : mode = .linear := loopU_step_not_canon hgt hdk
      (by simp [v1StateStepCanon, hcur]) hb
    subst hlin
    have ⟨hbp, hbs⟩ := hb
    have hv1a0 := veneerAt_of_all deps.h_ven_v1 (off := 0x1a0)
    have hstk := deps.calleeStackU_bounds
    have hlt_dk := decodeKey_length_lt hdk; have hlt_dv0 := decodeVarint_length_lt hdv0
    have hrest_max : rest.length ≤ deps.codec.maxWireLen := by omega
    have hrest_lt62 : rest.length < 2 ^ 62 := Nat.lt_of_le_of_lt hrest_max deps.codec.h_maxWireLen_lt
    have hvec_v0 : optDecMax v0.receivingEk + rest.length ≤ deps.codec.maxVecCap := by
      dsimp only [v1MaxVecLen] at hvec_cur; rw [hcur] at hvec_cur
      dsimp only [v1InnerMaxVecLen] at hvec_cur; omega
    have hneed_lvl : deps.codec.stackNeedU 2 5600 ≤ deps.calleeStackU := hstk.1
    have hmf_eq := v1_mf_ca_eq curM v0 wt_f rest (by rw [hcur])
    have hp_need := v1_sub_need_le msg bs hgt hdk hmf_eq hbp
    have hs_need := v1_sub_need_le msg bs hgt hdk hmf_eq hbs
    have hwt8 := wt_trunc8_eq wt_f; have h99 : 99 ≤ RECURSION_LIMIT := by decide
    dsimp only [V1StatePBOwn]; rw [hcur]; dsimp only
    sym_open_inv as ⟨tail⟩
    have hb_msg : msgPtr.toNat + 0xe0 ≤ 2 ^ 64 := ‹_›
    have htail : tail.length = 48 := ‹_›
    have hrb_eq : rb =
        { rb with
          sp := rb0.sp - 0x330#64, x29 := (rb0.sp - 0x330#64) + 0x2d0#64,
          x0 := wt_f.toU32.setWidth 64, x9 := 0x8000000000000009#64,
          x19 := bufPtrPtr, x20 := msgPtr, x22 := 0x8000000000000000#64,
          x23 := vecNoneNicheWord, x24 := pl.atomAddr mergeV1StateJtAtom.id,
          x25 := (rb0.sp - 0x330#64) + 0xf0#64, x26 := slicePtr,
          x27 := nicheMinus2Word, x28 := BitVec.ofNat 64 (rest0.length - len.toNat) } := by
      have hn := v1Regs_norm hregs; (conv_lhs => rw [hn]); cases rb; subst hx0 hx9; rfl
    conv in regsOwn _ => rw [hrb_eq]
    sym_steps to 0x1a0
    sym_call (sub_message_merge_u_ok (baseBs := bs)
      (deps.merge_ca_ok wt_f (msgPtr + 8#64) bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq v0 rest curPhys curSlots
        hrest_max hvec_v0 (fun h => nomatch h)))
    rcases hsub : mergeMessage V1State.Chunked.Ct1Acknowledged.mergeField wt_f v0 rest 99 with esub | ⟨v', rest'⟩
    · dsimp only; sym_open_inv as ⟨caErr, pa', sa'⟩
      sym_steps to 0xa8c; sym_bind_regs rba8c
      let mErr : V1State := { curM with innerState := some (.ct1Acknowledged caErr) }
      have hwrap :
          (ptsToU64 msgPtr .full 0x8000000000000009#64 ∗
           ChunkedCt1AcknowledgedPBOwn block (msgPtr + 8#64) .full caErr ∗
           ptsTo (msgPtr + 0xb0#64) .full tail) ⊢
          V1StatePBOwn block msgPtr .full mErr := by
        dsimp only [V1StatePBOwn, mErr]
        refine Entails.trans ?_ (sepExists_intro _ tail)
        exact pure_sepConj_intro_left (And.intro hb_msg htail) Entails.rfl
      apply reaches_sep_replace hwrap (by sep_frame; exact Entails.rfl)
      obtain ⟨_, e, hmm, hp_step, hs_step, hpa', hsa'⟩ :=
        v1_sub_err_rem_u deps msg bs physAvail slotsAvail hdv0 hlen_le hgt hdk
          (hmf_eq 99) hsub hloop ⟨hbp, hbs⟩ ‹_› ‹_›
      exact Reaches.mono_pre (by dsimp only [rba8c]; sep_perm)
        (v1_join_a8c_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
          mErr pa' sa' e rb0 rba8c hmm hsp0 hsp_b rfl
          ((hregs.2.2.2.2.2.2.2.2.2.2.2.of_sym_call _ hcs).of_step rba8c) hp_step hs_step hpa' hsa')
    · dsimp only; sym_open_inv as ⟨pa', sa'⟩
      have hx0_ret : _ = 0#64 := ‹_›
      sym_steps to 0xa8c; sym_bind_regs rba8c
      let nextM : V1State := { curM with innerState := some (.ct1Acknowledged v') }
      have hwrap :
          (ptsToU64 msgPtr .full 0x8000000000000009#64 ∗
           ChunkedCt1AcknowledgedPBOwn block (msgPtr + 8#64) .full v' ∗
           ptsTo (msgPtr + 0xb0#64) .full tail) ⊢
          V1StatePBOwn block msgPtr .full nextM := by
        dsimp only [V1StatePBOwn, nextM]
        refine Entails.trans ?_ (sepExists_intro _ tail)
        exact pure_sepConj_intro_left (And.intro hb_msg htail) Entails.rfl
      apply reaches_sep_replace hwrap (by sep_frame; exact Entails.rfl)
      have ⟨hlt_s, _⟩ := mergeMessage_suffix hsub
      have hv_sub := chunkedCA_mergeMessage_vec_le hsub
      have hok_f : V1State.mergeField curM 10#32 wt_f rest 99 = .ok (nextM, rest') := by
        rw [hmf_eq 99, hsub]; rfl
      have hcostP : mergePhysNeed V1State.Chunked.Ct1Acknowledged.mergeField
          deps.codec.stepPhys deps.codec.errPhys 3 wt_f v0 rest 99 ≤
          deps.codec.stepPhys * (cur.length - rest'.length) := by
        unfold mergePhysNeed; rw [hsub]; dsimp only; exact Nat.mul_le_mul_left _ (by omega)
      have hcostS : mergeSlotsNeed V1State.Chunked.Ct1Acknowledged.mergeField
          deps.codec.stepSlots deps.codec.errSlots 3 wt_f v0 rest 99 ≤
          deps.codec.stepSlots * (cur.length - rest'.length) := by
        unfold mergeSlotsNeed mergePhysNeed; rw [hsub]; dsimp only; exact Nat.mul_le_mul_left _ (by omega)
      obtain ⟨hloop', hbp', hbs'⟩ := loop_ok_of_field protoPrefixStep_v1State_mergeField
        hgt hdk hok_f hcostP ‹_› hcostS ‹_› hloop hbp hbs
      exact Reaches.mono_pre (by sep_perm)
        (v1_join_a8c_ok deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
          ih nextM rest' pa' sa' rba8c hsp0 hsp_b (by omega) (by omega)
          (by dsimp only [v1MaxVecLen, v1InnerMaxVecLen, nextM]; omega)
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           (hregs.2.2.2.2.2.2.2.2.2.2.2.of_sym_call _ hcs).of_step rba8c⟩
          hx0_ret hloop' ⟨hbp', hbs'⟩)
  · have hrb_eq : rb =
        { rb with
          sp := rb0.sp - 0x330#64, x29 := (rb0.sp - 0x330#64) + 0x2d0#64,
          x0 := wt_f.toU32.setWidth 64, x19 := bufPtrPtr, x20 := msgPtr,
          x22 := 0x8000000000000000#64, x23 := vecNoneNicheWord,
          x24 := pl.atomAddr mergeV1StateJtAtom.id, x25 := (rb0.sp - 0x330#64) + 0xf0#64,
          x26 := slicePtr, x27 := nicheMinus2Word, x28 := BitVec.ofNat 64 (rest0.length - len.toNat) } := by
      have hn := v1Regs_norm hregs; (conv_lhs => rw [hn]); cases rb; subst hx0; rfl
    conv in regsOwn _ => rw [hrb_eq]
    sym_steps to 0x180; sym_branch hcmn
    · sym_bind_regs rb370
      exact v1_tag10_mismatch deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        ih curM cur rest wt_f curPhys curSlots rb370 hdv0 hlen_le hsp0 hsp_b hbs_max hfuel hcur_le
        hvec_cur hgt hdk hdef
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hregs.2.2.2.2.2.2.2.2.2.2.2.of_step rb370⟩
        rfl hloop hb
    · sym_steps to 0x194; sym_branch hcmp
      · sym_bind_regs rb370
        exact v1_tag10_mismatch deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
          ih curM cur rest wt_f curPhys curSlots rb370 hdv0 hlen_le hsp0 hsp_b hbs_max hfuel hcur_le
          hvec_cur hgt hdk hdef
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hregs.2.2.2.2.2.2.2.2.2.2.2.of_step rb370⟩
          rfl hloop hb
      · exact absurd (bne_eq_false_iff_eq.mp hcmp) hx9_ne

end BranchesA2

end LibsignalBinary.Proofs.Spqr.ProtoMergeV1BranchesA2
