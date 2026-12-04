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
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1DropAuth

/-!
# SPQR v1.6.0 `V1State::merge` Tag-Dispatch Branch A1: Tag 1 (`ProtoMergeV1BranchesA1`)

Proves the tag-dispatch branch theorem `v1_branch_tag1` (`KeysUnsampled`, `0x12c`) of
`mergeV1StateAtom` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeV1BranchesA1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs StackBelow Reaches
  ptsTo ptsToU64 ptsToUninit regsOwn sepConj_emp sepConj_mono_left
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr RECURSION_LIMIT
  decodeVarint decodeKey mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (decodeVarint_length_lt decodeKey_length_lt
  mergeLoopBin protoPrefixStep_v1State_mergeField)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word
  ChunkedKeysUnsampledPBOwn V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeV1StateAtom mergeV1StateJtAtom
  ProstSubCursorOwn mergeMessage_suffix mergePhysNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (veneerAt_of_all LoopBudget)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (loop_ok_of_field)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (v1InnerMaxVecLen v1MaxVecLen)
open LibsignalBinary.Proofs.Spqr.ProtoMergeReloc (relocatable_chunkedKeysUnsampled)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon LoopBudgetU
  loopU_step_not_canon sub_message_merge_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (chunkedKUStepCanon v1StateStepCanon)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base (V1MergeDepsU SavedFrameV1 V1LoopRegs
  SimdPreserved v1Regs_norm v1_sp_bounds drop_no_refund_u_ok
  v1Post V1IH v1_join_a8c_ok v1_join_a8c_err v1_sub_need_le v1_sub_need_le_u
  v1_sub_ok_loopU v1_sub_err_rem_u)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec (V1Word0Spec v1StatePBOwn_peek_word0_spec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Copy (u64At stp64_split ptsTo_56_ku
  uninitChunks ptsToUninit_eq_chunks reaches_uninit_ptsTo reaches_uninit_u64
  reaches_build_tagged_v1 reaches_default_ku)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1DropAuth (v1_drop_ku_5d8_err)

/-! ## 1. Pure & Separation-Logic Bridge Helpers -/

private theorem wt_trunc8_eq (wt : WireType) :
    (wt.toU32.setWidth 64).truncate 8 = wt.toU32.truncate 8 := by cases wt <;> rfl

private theorem reaches_sep_replace {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre A B R : SepProp} {post : BitVec 64 → SepProp}
    (hAB : A ⊢ B) (hsplit : Pre ⊢ A ∗ R) (hk : Reaches onExit pc (B ∗ R) post) :
    Reaches onExit pc Pre post :=
  Reaches.mono_pre (Entails.trans hsplit (sepConj_mono_left R hAB)) hk

private theorem v1StatePBOwn_bounds (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (v : V1State) :
    V1StatePBOwn block ptr .full v ⊢ ⌜ptr.toNat + 0xe0 ≤ 2 ^ 64⌝ ∗ V1StatePBOwn block ptr .full v := by
  refine Entails.trans (v1StatePBOwn_peek_word0_spec block ptr v) ?_
  apply sepExists_elim; intro w; apply sepExists_elim; intro Rest
  apply pure_sepConj_elim_left; rintro ⟨hb, _, hre⟩
  exact pure_sepConj_intro_left hb hre

private theorem v1_sub_cost_le {M : Type}
    {subMf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {C E : Nat} {wt_f : WireType} {subInit v' : M} {cur rest rest' : List (BitVec 8)}
    (hlt : rest.length < cur.length) (hsub : mergeMessage subMf wt_f subInit rest 99 = .ok (v', rest')) :
    mergePhysNeed subMf C E 3 wt_f subInit rest 99 ≤ C * (cur.length - rest'.length) := by
  unfold mergePhysNeed; rw [hsub]; dsimp only; exact Nat.mul_le_mul_left _ (by omega)

private theorem v1Regs_x0 {rb0 rb : MachineRegs} {pl : LinkPlacement}
    {msgPtr bufPtrPtr slicePtr x0v : BitVec 64} {endLen : Nat}
    (h : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr endLen) (hx0 : rb.x0 = x0v) :
    rb =
      { rb with
        sp := rb0.sp - 0x330#64, x29 := (rb0.sp - 0x330#64) + 0x2d0#64, x0 := x0v,
        x19 := bufPtrPtr, x20 := msgPtr, x22 := 0x8000000000000000#64, x23 := vecNoneNicheWord,
        x24 := pl.atomAddr mergeV1StateJtAtom.id, x25 := (rb0.sp - 0x330#64) + 0xf0#64,
        x26 := slicePtr, x27 := nicheMinus2Word, x28 := BitVec.ofNat 64 endLen } := by
  have hn := v1Regs_norm h; (conv_lhs => rw [hn]); cases rb; subst hx0; rfl

private theorem v1Regs_x0_x9 {rb0 rb : MachineRegs} {pl : LinkPlacement}
    {msgPtr bufPtrPtr slicePtr x0v x9v : BitVec 64} {endLen : Nat}
    (h : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr endLen) (hx0 : rb.x0 = x0v) (hx9 : rb.x9 = x9v) :
    rb =
      { rb with
        sp := rb0.sp - 0x330#64, x29 := (rb0.sp - 0x330#64) + 0x2d0#64, x0 := x0v, x9 := x9v,
        x19 := bufPtrPtr, x20 := msgPtr, x22 := 0x8000000000000000#64, x23 := vecNoneNicheWord,
        x24 := pl.atomAddr mergeV1StateJtAtom.id, x25 := (rb0.sp - 0x330#64) + 0xf0#64,
        x26 := slicePtr, x27 := nicheMinus2Word, x28 := BitVec.ofNat 64 endLen } := by
  have hn := v1Regs_norm h; (conv_lhs => rw [hn]); cases rb; subst hx0 hx9; rfl

private theorem v1_word0_ku (cur : Option V1State.InnerState) (w0 : BitVec 64)
    (hw0 : V1Word0Spec cur w0) :
    (∃ v0, cur = some (.keysUnsampled v0) ∧ w0 = 0x8000000000000000#64) ∨
    ((match cur with | some (.keysUnsampled v) => v | _ => default) = default ∧
      w0 ≠ 0x8000000000000000#64) := by
  rcases cur with _ | st
  · right; refine ⟨rfl, ?_⟩; rw [hw0]; decide
  · cases st with
    | keysUnsampled v0 => left; exact ⟨v0, rfl, hw0⟩
    | ct1Sampled _ => right; refine ⟨rfl, fun h => ?_⟩; rw [h] at hw0; exact absurd hw0.2 (by decide)
    | _ => right; refine ⟨rfl, ?_⟩; rw [hw0]; decide

private theorem v1_mf_ku_eq (curM : V1State) (subInit : V1State.Chunked.KeysUnsampled)
    (wt_f : WireType) (rest : List (BitVec 8))
    (hinit : (match curM.innerState with | some (.keysUnsampled v) => v | _ => default) = subInit) :
    ∀ d, V1State.mergeField curM 1#32 wt_f rest d =
      (mergeMessage V1State.Chunked.KeysUnsampled.mergeField wt_f subInit rest d >>= fun (v', rest') =>
        .ok ({ curM with innerState := some (.keysUnsampled v') }, rest')) := by
  subst hinit; intro d; unfold V1State.mergeField V1State.InnerState.merge
  simp only [show (decide (1#32 ≥ 1#32) && decide (1#32 ≤ 11#32)) = true from rfl,
    show (1#32 == 1#32) = true from rfl, ↓reduceIte]
  rcases curM.innerState with _ | st
  · dsimp only; rcases mergeMessage V1State.Chunked.KeysUnsampled.mergeField wt_f default rest d with _ | ⟨_, _⟩ <;> rfl
  · cases st <;> (dsimp only; rcases mergeMessage V1State.Chunked.KeysUnsampled.mergeField wt_f _ rest d with _ | ⟨_, _⟩ <;> rfl)

/-! ## 2. Tag 1 (`KeysUnsampled`, `0x12c`) -/

section BranchesA1

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : V1MergeDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : V1State) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

private theorem v1_tag1_ok_install {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} {fuel : Nat}
    (ih : V1IH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : V1State) (rest' : List (BitVec 8)) (v' : V1State.Chunked.KeysUnsampled)
    (pa' sa' : Nat) (rb : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hfuel : rest'.length - (rest0.length - len.toNat) ≤ fuel) (hcur_le : rest'.length ≤ rest0.length)
    (hvec_le : v1MaxVecLen { curM with innerState := some (.keysUnsampled v') } + rest'.length ≤ deps.codec.maxVecCap)
    (hloop' : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (rest'.length - (rest0.length - len.toNat))
        { curM with innerState := some (.keysUnsampled v') } rest' (rest0.length - len.toNat) 99)
    (hb' : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 ()
      { curM with innerState := some (.keysUnsampled v') } rest' (rest0.length - len.toNat) 99 pa' sa')
    (hrb_sp : rb.sp = rb0.sp - 0x330#64) (hrb_x29 : rb.x29 = (rb0.sp - 0x330#64) + 0x2d0#64)
    (hrb_x0 : rb.x0 = 0#64) (hrb_x19 : rb.x19 = bufPtrPtr) (hrb_x20 : rb.x20 = msgPtr)
    (hrb_x26 : rb.x26 = slicePtr) (hrb_x27 : rb.x27 = pl.atomAddr mergeV1StateJtAtom.id)
    (hrb_x28 : rb.x28 = BitVec.ofNat 64 (rest0.length - len.toNat)) (hsimd : SimdPreserved rb0 rb) :
    let sp := rb0.sp - 0x330#64
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x5d8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗ ptsToUninit sp 0xf0 ∗
        ChunkedKeysUnsampledPBOwn block (sp + 0xf0#64) .full v' ∗
        ptsToUninit (sp + 0x128#64) 0x1a8 ∗ SavedFrameV1 sp rb0 ∗ V1StatePBOwn block msgPtr .full curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs ∗ heap pa' sa')
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  intro sp
  have _hcode := deps.h_code_v1; have hva54 := veneerAt_of_all deps.h_ven_v1 (off := 0xa54)
  have hstk := deps.calleeStackU_bounds
  have ⟨hsp_al, _, _, _, hb_f0, hal_f0, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  have hneed_drop : deps.dropInnerStack ≤ deps.calleeStackU := hstk.2.1
  have hb_ku : (sp + 0xf0#64).toNat + 0x38 ≤ 2 ^ 64 := by dsimp only [sp]; omega
  sep_rw [v1StatePBOwn_bounds block msgPtr curM]; sym_open_inv
  have hb_msg : msgPtr.toNat + 0xe0 ≤ 2 ^ 64 := ‹_›
  sep_rw [relocatable_chunkedKeysUnsampled block v' (sp + 0xf0#64) hb_ku]; sym_open_inv as ⟨raw, H⟩
  have hraw_len : raw.length = 0x38 := ‹_›
  have hraw_rebuild : ∀ dst : BitVec 64, dst.toNat + 0x38 ≤ 2 ^ 64 →
      (ptsTo dst .full raw ∗ H) ⊢ ChunkedKeysUnsampledPBOwn block dst .full v' := ‹_›
  have hsplit_sp0 := ptsToUninit_eq_chunks sp [8, 8, 224] (by decide)
  dsimp only [uninitChunks, List.sum_cons, List.sum_nil] at hsplit_sp0
  simp only [BitVec.add_zero, sepConj_emp] at hsplit_sp0
  have hsplit_ku := ptsTo_56_ku (sp + 0xf0#64) raw hraw_len
  simp only [BitVec.add_assoc] at hsplit_ku
  sep_rw [Entails.of_eq hsplit_sp0, Entails.of_eq hsplit_ku]
  have hrb_eq : rb =
      { rb with
        sp := sp, x29 := sp + 0x2d0#64, x0 := 0#64, x19 := bufPtrPtr, x20 := msgPtr,
        x26 := slicePtr, x27 := pl.atomAddr mergeV1StateJtAtom.id,
        x28 := BitVec.ofNat 64 (rest0.length - len.toNat) } := by
    cases rb; dsimp only [sp] at *; subst hrb_sp hrb_x29 hrb_x0 hrb_x19 hrb_x20 hrb_x26 hrb_x27 hrb_x28; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0xa54
  sym_call (drop_no_refund_u_ok deps.codec (deps.drop_opt_inner_ok msgPtr curM pa' sa'))
  have hsplit_msg := ptsToUninit_eq_chunks msgPtr [16, 16, 16, 16, 160] (by decide)
  dsimp only [uninitChunks, List.sum_cons, List.sum_nil] at hsplit_msg
  simp only [BitVec.add_zero, sepConj_emp] at hsplit_msg
  sep_rw [Entails.of_eq hsplit_msg]
  sym_steps to 0xa8c; sym_bind_regs rba8c
  have hs0 := stp64_split msgPtr 0x8000000000000000#64 (u64At raw 0)
  have hs1 := stp64_split (msgPtr + 0x10#64) (u64At raw 8) (u64At raw 16)
  have hs2 := stp64_split (msgPtr + 0x20#64) (u64At raw 24) (u64At raw 32)
  simp only [BitVec.add_assoc] at hs1 hs2
  sep_rw [Entails.of_eq hs0, Entails.of_eq hs1, Entails.of_eq hs2]
  have hj_msg := (ptsTo_56_ku (msgPtr + 8#64) raw hraw_len).symm
  simp only [BitVec.add_assoc] at hj_msg
  apply reaches_sep_replace (Entails.of_eq hj_msg) (by sep_frame; exact Entails.rfl)
  have hb_dst : (msgPtr + 8#64).toNat + 0x38 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  apply reaches_sep_replace (hraw_rebuild (msgPtr + 8#64) hb_dst) (by sep_frame; exact Entails.rfl)
  let nextM : V1State := { curM with innerState := some (.keysUnsampled v') }
  apply reaches_build_tagged_v1 block msgPtr 0x8000000000000000#64 0x38 160 nextM hb_msg
    (by dsimp only [V1StatePBOwn, nextM]; exact Entails.rfl) (by sep_frame; exact Entails.rfl)
  apply reaches_sep_replace (Entails.of_eq hsplit_ku.symm) (by sep_frame; exact Entails.rfl)
  apply reaches_uninit_ptsTo (sp + 0xf0#64) raw 56 hraw_len (by sep_frame; exact Entails.rfl)
  apply reaches_uninit_u64 (sp + 8#64) (u64At raw 16) (by sep_frame; exact Entails.rfl)
  have hm_sp := (ptsToUninit_eq_chunks sp [8, 8, 224, 56, 0x1a8] (by decide)).symm
  dsimp only [uninitChunks, List.sum_cons, List.sum_nil] at hm_sp
  simp only [BitVec.add_zero, sepConj_emp] at hm_sp
  apply reaches_sep_replace (Entails.of_eq hm_sp) (by sep_frame; exact Entails.rfl)
  exact Reaches.mono_pre (by dsimp only [sp]; sep_perm)
    (v1_join_a8c_ok deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      ih nextM rest' pa' sa' rba8c hsp0 hsp_b hfuel hcur_le hvec_le
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (hsimd.of_sym_call _ hcs).of_step rba8c⟩
      rfl hloop' hb')

private theorem v1_tag1_mismatch {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} {fuel : Nat}
    (ih : V1IH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : V1State) (cur rest : List (BitVec 8)) (wt_f : WireType) (curPhys curSlots : Nat) (rb : MachineRegs)
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1) (hcur_le : cur.length ≤ rest0.length)
    (hvec_cur : v1MaxVecLen curM + cur.length ≤ deps.codec.maxVecCap) (hgt : rest0.length - len.toNat < cur.length)
    (hdk : decodeKey cur = .ok ((1#32, wt_f), rest))
    (hdef : (match curM.innerState with | some (.keysUnsampled v) => v | _ => default) = default)
    (hregs : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat))
    (hx0 : rb.x0 = wt_f.toU32.setWidth 64)
    (hloop : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 99)
    (hb : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 () curM cur
      (rest0.length - len.toNat) 99 curPhys curSlots) :
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x5c0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
        ptsToUninit (rb0.sp - 0x330#64) 0x2d0 ∗ SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗
        V1StatePBOwn block msgPtr .full curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have _hcode := deps.h_code_v1; have hv5d4 := veneerAt_of_all deps.h_ven_v1 (off := 0x5d4)
  have hstk := deps.calleeStackU_bounds
  have ⟨hsp_al, _, _, _, hb_f0, hal_f0, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  have hlt_dk := decodeKey_length_lt hdk; have hlt_dv0 := decodeVarint_length_lt hdv0
  have hrest_max : rest.length ≤ deps.codec.maxWireLen := by omega
  have hrest_lt62 : rest.length < 2 ^ 62 := Nat.lt_of_le_of_lt hrest_max deps.codec.h_maxWireLen_lt
  have hneed_lvl : deps.codec.stackNeedU 2 5600 ≤ deps.calleeStackU := hstk.1
  have hmf_eq := v1_mf_ku_eq curM default wt_f rest hdef
  have ⟨hp_need, hs_need, hsub_can, hcan_eq⟩ := v1_sub_need_le_u deps msg bs physAvail slotsAvail
    chunkedKUStepCanon hgt hdk hmf_eq
    (fun _ f' p s hsc => by
      simp only [v1StateStepCanon, beq_self_eq_true, ↓reduceIte] at hsc
      split at hsc
      · cases hsc
      · rcases hmc : mergeMsgCanon V1State.Chunked.KeysUnsampled.mergeField chunkedKUStepCanon wt_f () default rest 99 with _ | ⟨rf, p0, s0⟩
        · simp [hmc] at hsc
        · rw [hmc] at hsc; simp only [Option.some.injEq, Prod.mk.injEq] at hsc
          rcases hsc with ⟨_, rfl, rfl⟩; exact ⟨rfl, rf, rfl⟩)
    hb
  have hb_ku : ((rb0.sp - 0x330#64) + 0xf0#64).toNat + 0x38 ≤ 2 ^ 64 := by omega
  have hwt8 := wt_trunc8_eq wt_f; have h99 : 99 ≤ RECURSION_LIMIT := by decide
  have hsplit_2d0 :
      ptsToUninit (rb0.sp - 0x330#64) 0x2d0 =
        (ptsToUninit (rb0.sp - 0x330#64) 0xf0 ∗
         ptsToUninit ((rb0.sp - 0x330#64) + 0xf0#64) 8 ∗
         ptsToUninit ((rb0.sp - 0x330#64) + 0xf8#64) 48 ∗
         ptsToUninit ((rb0.sp - 0x330#64) + 0x128#64) 0x1a8) := by
    have h := ptsToUninit_eq_chunks (rb0.sp - 0x330#64) [0xf0, 8, 48, 0x1a8] (by decide)
    dsimp only [uninitChunks, List.sum_cons, List.sum_nil] at h
    simpa only [Nat.zero_add, Nat.reduceAdd, BitVec.ofNat_eq_ofNat, BitVec.add_zero, sepConj_emp] using h
  sep_rw [Entails.of_eq hsplit_2d0]
  conv in regsOwn _ => rw [v1Regs_x0 hregs hx0]
  sym_steps to 0x5d4
  apply reaches_default_ku block ((rb0.sp - 0x330#64) + 0xf0#64) hb_ku
    (by simp only [BitVec.add_assoc]; sep_frame; exact Entails.rfl)
  sym_call (sub_message_merge_u_ok (baseBs := bs)
    (deps.merge_ku_ok wt_f ((rb0.sp - 0x330#64) + 0xf0#64) bufPtrPtr slicePtr
      (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq default rest curPhys curSlots hrest_max hsub_can))
  rcases hsub : mergeMessage V1State.Chunked.KeysUnsampled.mergeField wt_f default rest 99 with esub | ⟨v', rest'⟩
  · dsimp only; sym_open_inv as ⟨kuErr, pa', sa'⟩; sym_bind_regs rb5d8
    obtain ⟨hlin, e, hmm, hp_step, hs_step, hpa', hsa'⟩ :=
      v1_sub_err_rem_u deps msg bs physAvail slotsAvail hdv0 hlen_le hgt hdk
        (hmf_eq 99) hsub hloop hb ‹_› ‹_›
    subst hlin
    exact Reaches.mono_pre (by sep_perm)
      (v1_drop_ku_5d8_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        curM kuErr pa' sa' e rb0 rb5d8 hmm hsp0 hsp_b rfl
        (hregs.2.2.2.2.2.2.2.2.2.2.2.of_sym_call rb5d8 hcs) hp_step hs_step hpa' hsa')
  · dsimp only; sym_open_inv as ⟨pa', sa'⟩; sym_bind_regs rb5d8
    have ⟨hlt_s, _⟩ := mergeMessage_suffix hsub
    obtain ⟨hloop', hb'⟩ := v1_sub_ok_loopU deps msg bs physAvail slotsAvail
      hgt hdk (hmf_eq 99) hsub hcan_eq ‹_› ‹_› hloop hb
    exact Reaches.mono_pre (by sep_perm)
      (v1_tag1_ok_install deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        ih curM rest' v' pa' sa' rb5d8 hsp0 hsp_b (by omega) (by omega)
        (by dsimp only [v1MaxVecLen, v1InnerMaxVecLen]; omega)
        hloop' hb' rfl rfl ‹_› rfl rfl rfl rfl rfl
        (hregs.2.2.2.2.2.2.2.2.2.2.2.of_sym_call rb5d8 hcs))

theorem v1_branch_tag1 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} {fuel : Nat}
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
    (hdk : decodeKey cur = .ok ((1#32, wt_f), rest))
    (hregs : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat))
    (hx0 : rb.x0 = wt_f.toU32.setWidth 64)
    (hw0 : V1Word0Spec curM.innerState rb.x9)
    (hloop : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 99)
    (hb : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 () curM cur
      (rest0.length - len.toNat) 99 curPhys curSlots) :
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x12c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
        ptsToUninit (rb0.sp - 0x330#64) 0x2d0 ∗ SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗
        V1StatePBOwn block msgPtr .full curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have _hcode := deps.h_code_v1
  have ⟨hsp_al, _, _, _, _, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  rcases v1_word0_ku curM.innerState rb.x9 hw0 with ⟨v0, hcur, hx9⟩ | ⟨hdef, hx9_ne⟩
  · have hlin : mode = .linear := loopU_step_not_canon hgt hdk
      (by simp [v1StateStepCanon, hcur]) hb
    subst hlin
    have ⟨hbp, hbs⟩ := hb
    have hv144 := veneerAt_of_all deps.h_ven_v1 (off := 0x144)
    have hstk := deps.calleeStackU_bounds
    have hlt_dk := decodeKey_length_lt hdk; have hlt_dv0 := decodeVarint_length_lt hdv0
    have hrest_max : rest.length ≤ deps.codec.maxWireLen := by omega
    have hrest_lt62 : rest.length < 2 ^ 62 := Nat.lt_of_le_of_lt hrest_max deps.codec.h_maxWireLen_lt
    have hneed_lvl : deps.codec.stackNeedU 2 5600 ≤ deps.calleeStackU := hstk.1
    have hmf_eq := v1_mf_ku_eq curM v0 wt_f rest (by rw [hcur])
    have hp_need := v1_sub_need_le msg bs hgt hdk hmf_eq hbp
    have hs_need := v1_sub_need_le msg bs hgt hdk hmf_eq hbs
    have hwt8 := wt_trunc8_eq wt_f; have h99 : 99 ≤ RECURSION_LIMIT := by decide
    dsimp only [V1StatePBOwn]; rw [hcur]; dsimp only; sym_open_inv as ⟨tail⟩
    have hb_msg : msgPtr.toNat + 0xe0 ≤ 2 ^ 64 := ‹_›
    have htail : tail.length = 160 := ‹_›
    conv in regsOwn _ => rw [v1Regs_x0_x9 hregs hx0 hx9]
    sym_steps to 0x144
    sym_call (sub_message_merge_u_ok (baseBs := bs)
      (deps.merge_ku_ok wt_f (msgPtr + 8#64) bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq v0 rest curPhys curSlots hrest_max (fun h => nomatch h)))
    rcases hsub : mergeMessage V1State.Chunked.KeysUnsampled.mergeField wt_f v0 rest 99 with esub | ⟨v', rest'⟩
    · dsimp only; sym_open_inv as ⟨kuErr, pa', sa'⟩; sym_steps to 0xa8c; sym_bind_regs rba8c
      let mErr : V1State := { curM with innerState := some (.keysUnsampled kuErr) }
      have hwrap :
          (ptsToU64 msgPtr .full 0x8000000000000000#64 ∗
           ChunkedKeysUnsampledPBOwn block (msgPtr + 8#64) .full kuErr ∗
           ptsTo (msgPtr + 0x40#64) .full tail) ⊢ V1StatePBOwn block msgPtr .full mErr := by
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
      let nextM : V1State := { curM with innerState := some (.keysUnsampled v') }
      have hwrap :
          (ptsToU64 msgPtr .full 0x8000000000000000#64 ∗
           ChunkedKeysUnsampledPBOwn block (msgPtr + 8#64) .full v' ∗
           ptsTo (msgPtr + 0x40#64) .full tail) ⊢ V1StatePBOwn block msgPtr .full nextM := by
        dsimp only [V1StatePBOwn, nextM]
        refine Entails.trans ?_ (sepExists_intro _ tail)
        exact pure_sepConj_intro_left (And.intro hb_msg htail) Entails.rfl
      apply reaches_sep_replace hwrap (by sep_frame; exact Entails.rfl)
      have ⟨hlt_s, _⟩ := mergeMessage_suffix hsub
      have hok_f : V1State.mergeField curM 1#32 wt_f rest 99 = .ok (nextM, rest') := by rw [hmf_eq 99, hsub]; rfl
      obtain ⟨hloop', hbp', hbs'⟩ := loop_ok_of_field protoPrefixStep_v1State_mergeField
        hgt hdk hok_f (v1_sub_cost_le hlt_dk hsub) ‹_› (v1_sub_cost_le hlt_dk hsub) ‹_› hloop hbp hbs
      exact Reaches.mono_pre (by sep_perm)
        (v1_join_a8c_ok deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
          ih nextM rest' pa' sa' rba8c hsp0 hsp_b (by omega) (by omega)
          (by dsimp only [v1MaxVecLen, v1InnerMaxVecLen, nextM]; omega)
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           (hregs.2.2.2.2.2.2.2.2.2.2.2.of_sym_call _ hcs).of_step rba8c⟩
          hx0_ret hloop' ⟨hbp', hbs'⟩)
  · conv in regsOwn _ => rw [v1Regs_x0 hregs hx0]
    sym_steps to 0x130; sym_branch hcmn
    · sym_bind_regs rb5c0
      exact v1_tag1_mismatch deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        ih curM cur rest wt_f curPhys curSlots rb5c0 hdv0 hlen_le hsp0 hsp_b hbs_max hfuel hcur_le
        hvec_cur hgt hdk hdef
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hregs.2.2.2.2.2.2.2.2.2.2.2.of_step rb5c0⟩
        rfl hloop hb
    · sym_steps to 0x138; sym_branch hcmp
      · sym_bind_regs rb5c0
        exact v1_tag1_mismatch deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
          ih curM cur rest wt_f curPhys curSlots rb5c0 hdv0 hlen_le hsp0 hsp_b hbs_max hfuel hcur_le
          hvec_cur hgt hdk hdef
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hregs.2.2.2.2.2.2.2.2.2.2.2.of_step rb5c0⟩
          rfl hloop hb
      · exact absurd (bne_eq_false_iff_eq.mp hcmp) hx9_ne

end BranchesA1

end LibsignalBinary.Proofs.Spqr.ProtoMergeV1BranchesA1
