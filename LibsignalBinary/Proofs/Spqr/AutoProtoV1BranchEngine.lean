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
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Copy -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoProtoEngine -- proof-setup: allow-public-import

/-!
# Parametric `V1State::merge` Tag-Dispatch Engine (`AutoProtoV1BranchEngine`)

Unifies all 11 jump-table tag branches (`v1_branch_tag1..11`) of `mergeV1StateAtom` in
`LibsignalBinary` into reusable parametric combinators:
1. Generic `ptsToStp` pair-folding & `uninitChunks` / `V1LoopRegs` step-and-call preservation helpers;
2. Generic `V1StatePBOwn` bounds & `V1Word0Spec` tagged/untagged dichotomy helpers;
3. Generic match-path (`v1_match_after_sub_tagged`, `v1_match_after_sub_untagged`),
   mismatch-subcall budget (`v1_mismatch_prep`), and post-copy3 install (`v1_install_finish_tagged`,
   `v1_install_finish_untagged`) combinators that discharge all loop, budget, vector-bound,
   separation-logic re-wrapping, and `v1_join_a8c_{ok,err}` obligations once for all 11 tags.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.AutoProtoV1BranchEngine

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  StackBelow Reaches emp ptsTo ptsToU64 ptsToUninit regsOwn
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left)
open AtomSep.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr RECURSION_LIMIT
  decodeVarint decodeKey mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (decodeVarint_length_lt decodeKey_length_lt
  mergeLoopBin protoPrefixStep_v1State_mergeField)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeV1StateAtom mergeV1StateJtAtom
  ProstSubCursorOwn prostErrStepPhys prostErrStepSlots mergeMessage_suffix
  mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (LoopBudget)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (loop_ok_of_field)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (v1InnerMaxVecLen v1MaxVecLen)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU LoopBudgetU loopU_step_not_canon subMessageMergeUnifiedSpec)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (v1StateStepCanon)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base (V1MergeDepsU SavedFrameV1 V1LoopRegs
  SimdPreserved trunc64 v1Regs_norm v1_sp_bounds split_v1_scratch
  v1Post V1IH v1_join_a8c_ok v1_join_a8c_err v1_sub_need_le v1_sub_need_le_u
  v1_sub_ok_loopU v1_sub_err_rem_u)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec (V1Word0Spec v1StatePBOwn_peek_word0_spec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Copy (qChunk u64At stp128_split stp64_split
  ptsToQ ptsTo_eq_ptsToQ ptsTo_eq_ptsToQ_u64 uninitChunks ptsToUninit_eq_chunks
  reaches_uninit_ptsTo reaches_uninit_u64 reaches_build_tagged_v1)
open LibsignalBinary.Proofs.Spqr.AutoProtoEngine (wt_trunc8_eq reaches_sep_replace)

/-! ## §1. `V1LoopRegs` Helpers, `ptsToStp` Folding, & `V1StatePBOwn` Bounds -/

theorem v1StatePBOwn_bounds (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (v : V1State) :
    V1StatePBOwn block ptr .full v ⊢
      ⌜ptr.toNat + 0xe0 ≤ 2 ^ 64⌝ ∗ V1StatePBOwn block ptr .full v := by
  refine Entails.trans (v1StatePBOwn_peek_word0_spec block ptr v) ?_
  apply sepExists_elim; intro w; apply sepExists_elim; intro Rest
  apply pure_sepConj_elim_left; rintro ⟨hb, _, hre⟩
  exact pure_sepConj_intro_left hb hre

theorem v1Regs_x0 {rb0 rb : MachineRegs} {pl : LinkPlacement}
    {msgPtr bufPtrPtr slicePtr v0 : BitVec 64} {endLen : Nat}
    (h : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr endLen) (hx0 : rb.x0 = v0) :
    rb =
      { rb with
        sp := rb0.sp - 0x330#64, x0 := v0, x29 := (rb0.sp - 0x330#64) + 0x2d0#64,
        x19 := bufPtrPtr, x20 := msgPtr, x22 := 0x8000000000000000#64,
        x23 := vecNoneNicheWord, x24 := pl.atomAddr mergeV1StateJtAtom.id,
        x25 := (rb0.sp - 0x330#64) + 0xf0#64, x26 := slicePtr,
        x27 := nicheMinus2Word, x28 := BitVec.ofNat 64 endLen } := by
  have hn := v1Regs_norm h; (conv_lhs => rw [hn]); cases rb; subst hx0; rfl

theorem v1Regs_x0_x9 {rb0 rb : MachineRegs} {pl : LinkPlacement}
    {msgPtr bufPtrPtr slicePtr v0 v9 : BitVec 64} {endLen : Nat}
    (h : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr endLen) (hx0 : rb.x0 = v0) (hx9 : rb.x9 = v9) :
    rb =
      { rb with
        sp := rb0.sp - 0x330#64, x0 := v0, x9 := v9, x29 := (rb0.sp - 0x330#64) + 0x2d0#64,
        x19 := bufPtrPtr, x20 := msgPtr, x22 := 0x8000000000000000#64,
        x23 := vecNoneNicheWord, x24 := pl.atomAddr mergeV1StateJtAtom.id,
        x25 := (rb0.sp - 0x330#64) + 0xf0#64, x26 := slicePtr,
        x27 := nicheMinus2Word, x28 := BitVec.ofNat 64 endLen } := by
  have hn := v1Regs_norm h; (conv_lhs => rw [hn]); cases rb; subst hx0 hx9; rfl

theorem v1Regs_x21 {rb0 rb : MachineRegs} {pl : LinkPlacement}
    {msgPtr bufPtrPtr slicePtr v21 : BitVec 64} {endLen : Nat}
    (h : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr endLen) (hx21 : rb.x21 = v21) :
    rb =
      { rb with
        sp := rb0.sp - 0x330#64, x29 := (rb0.sp - 0x330#64) + 0x2d0#64,
        x19 := bufPtrPtr, x20 := msgPtr, x21 := v21, x22 := 0x8000000000000000#64,
        x23 := vecNoneNicheWord, x24 := pl.atomAddr mergeV1StateJtAtom.id,
        x25 := (rb0.sp - 0x330#64) + 0xf0#64, x26 := slicePtr,
        x27 := nicheMinus2Word, x28 := BitVec.ofNat 64 endLen } := by
  have hn := v1Regs_norm h; (conv_lhs => rw [hn]); cases rb; subst hx21; rfl

theorem v1Regs_step {rb0 rb : MachineRegs} {pl : LinkPlacement}
    {msgPtr bufPtrPtr slicePtr : BitVec 64} {endLen : Nat}
    (h : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr endLen) (rb' : MachineRegs)
    (hsp : rb'.sp = rb0.sp - 0x330#64 := by rfl)
    (hx29 : rb'.x29 = (rb0.sp - 0x330#64) + 0x2d0#64 := by rfl)
    (hx19 : rb'.x19 = bufPtrPtr := by rfl) (hx20 : rb'.x20 = msgPtr := by rfl)
    (hx22 : rb'.x22 = 0x8000000000000000#64 := by rfl) (hx23 : rb'.x23 = vecNoneNicheWord := by rfl)
    (hx24 : rb'.x24 = pl.atomAddr mergeV1StateJtAtom.id := by rfl)
    (hx25 : rb'.x25 = (rb0.sp - 0x330#64) + 0xf0#64 := by rfl)
    (hx26 : rb'.x26 = slicePtr := by rfl) (hx27 : rb'.x27 = nicheMinus2Word := by rfl)
    (hx28 : rb'.x28 = BitVec.ofNat 64 endLen := by rfl)
    (hd8 : trunc64 rb'.simd.v8 = trunc64 rb.simd.v8 := by rfl)
    (hd9 : trunc64 rb'.simd.v9 = trunc64 rb.simd.v9 := by rfl)
    (hd10 : trunc64 rb'.simd.v10 = trunc64 rb.simd.v10 := by rfl)
    (hd11 : trunc64 rb'.simd.v11 = trunc64 rb.simd.v11 := by rfl)
    (hd12 : trunc64 rb'.simd.v12 = trunc64 rb.simd.v12 := by rfl)
    (hd13 : trunc64 rb'.simd.v13 = trunc64 rb.simd.v13 := by rfl)
    (hd14 : trunc64 rb'.simd.v14 = trunc64 rb.simd.v14 := by rfl)
    (hd15 : trunc64 rb'.simd.v15 = trunc64 rb.simd.v15 := by rfl) :
    V1LoopRegs rb0 rb' pl msgPtr bufPtrPtr slicePtr endLen :=
  ⟨hsp, hx29, hx19, hx20, hx22, hx23, hx24, hx25, hx26, hx27, hx28,
   h.2.2.2.2.2.2.2.2.2.2.2.of_step rb' hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15⟩

theorem v1Regs_call {rb0 rb rb_call rb_ret : MachineRegs} {pl : LinkPlacement}
    {msgPtr bufPtrPtr slicePtr : BitVec 64} {endLen : Nat}
    (h : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr endLen) (rb' : MachineRegs)
    (hcs : CalleeSavedPreserved rb_call rb_ret)
    (hsp : rb'.sp = rb0.sp - 0x330#64 := by rfl)
    (hx29 : rb'.x29 = (rb0.sp - 0x330#64) + 0x2d0#64 := by rfl)
    (hx19 : rb'.x19 = bufPtrPtr := by rfl) (hx20 : rb'.x20 = msgPtr := by rfl)
    (hx22 : rb'.x22 = 0x8000000000000000#64 := by rfl) (hx23 : rb'.x23 = vecNoneNicheWord := by rfl)
    (hx24 : rb'.x24 = pl.atomAddr mergeV1StateJtAtom.id := by rfl)
    (hx25 : rb'.x25 = (rb0.sp - 0x330#64) + 0xf0#64 := by rfl)
    (hx26 : rb'.x26 = slicePtr := by rfl) (hx27 : rb'.x27 = nicheMinus2Word := by rfl)
    (hx28 : rb'.x28 = BitVec.ofNat 64 endLen := by rfl)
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
  ⟨hsp, hx29, hx19, hx20, hx22, hx23, hx24, hx25, hx26, hx27, hx28,
   h.2.2.2.2.2.2.2.2.2.2.2.of_sym_call rb' hcs hc8 hc9 hc10 hc11 hc12 hc13 hc14 hc15
     hr8 hr9 hr10 hr11 hr12 hr13 hr14 hr15⟩

/-- Pairwise 32-byte `stp qA, qB` chunk view of `bs` starting at `p + 32*j`. -/
@[expose] def ptsToStp (p : BitVec 64) (bs : List (BitVec 8)) : Nat → Nat → SepProp
  | 0, _ => emp
  | m + 1, j =>
    ptsTo (p + BitVec.ofNat 64 (32 * j)) .full (leBytes128 (qChunk bs (2 * j)) ++ leBytes128 (qChunk bs (2 * j + 1))) ∗
    ptsToStp p bs m (j + 1)

theorem ptsToStp_eq_ptsToQ (p : BitVec 64) (bs : List (BitVec 8)) :
    ∀ (m j : Nat), ptsToStp p bs m j = ptsToQ p bs (2 * m) (2 * j)
  | 0, _ => rfl
  | m + 1, j => by
    dsimp only [ptsToStp]
    rw [stp128_split, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [ptsToStp_eq_ptsToQ p bs m (j + 1)]
    have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    have h1 : 32 * j = 16 * (2 * j) := by omega
    have h2 : 16 * (2 * j) + 16 = 16 * (2 * j + 1) := by omega
    have h3 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
    rw [h2m]; dsimp only [ptsToQ]
    rw [h1, h2, h3, sepConj_assoc]

private theorem ptsToQ_snoc (p : BitVec 64) (bs : List (BitVec 8)) :
    ∀ (k i : Nat),
      (ptsToQ p bs k i ∗ ptsTo (p + BitVec.ofNat 64 (16 * (i + k))) .full (leBytes128 (qChunk bs (i + k)))) =
        ptsToQ p bs (k + 1) i
  | 0, i => by dsimp only [ptsToQ]; simp only [Nat.add_zero, emp_sepConj, sepConj_emp]
  | k + 1, i => by
    change (ptsTo (p + BitVec.ofNat 64 (16 * i)) .full (leBytes128 (qChunk bs i)) ∗ ptsToQ p bs k (i + 1)) ∗ _ = _
    rw [sepConj_assoc, show i + (k + 1) = (i + 1) + k by omega, ptsToQ_snoc p bs k (i + 1)]; rfl

theorem ptsTo_of_stp_even (p : BitVec 64) (bs : List (BitVec 8)) (m : Nat)
    (hm : 2 * m < 2 ^ 59) (hbs : bs.length = 32 * m) :
    ptsToStp p bs m 0 = ptsTo p .full bs := by
  rw [ptsToStp_eq_ptsToQ, show 2 * 0 = 0 from rfl,
    ← ptsTo_eq_ptsToQ p bs (2 * m) hm (by omega)]

theorem ptsTo_of_stp_odd (p : BitVec 64) (bs : List (BitVec 8)) (m : Nat)
    (hm : 2 * m + 1 < 2 ^ 59) (hbs : bs.length = 32 * m + 16) :
    (ptsToStp p bs m 0 ∗ ptsTo (p + BitVec.ofNat 64 (32 * m)) .full (leBytes128 (qChunk bs (2 * m)))) =
      ptsTo p .full bs := by
  have hq := ptsTo_eq_ptsToQ p bs (2 * m + 1) hm (by omega)
  have hsn := ptsToQ_snoc p bs (2 * m) 0
  simp only [Nat.zero_add] at hsn
  rw [ptsToStp_eq_ptsToQ, show 2 * 0 = 0 from rfl, show 32 * m = 16 * (2 * m) by omega, hsn, ← hq]

theorem ptsTo_of_stp_even_u64 (p : BitVec 64) (bs : List (BitVec 8)) (m : Nat)
    (hm : 2 * m < 2 ^ 59) (hbs : bs.length = 32 * m + 8) :
    (ptsToStp p bs m 0 ∗ ptsToU64 (p + BitVec.ofNat 64 (32 * m)) .full (u64At bs (32 * m))) =
      ptsTo p .full bs := by
  rw [ptsToStp_eq_ptsToQ, show 2 * 0 = 0 from rfl, show 32 * m = 16 * (2 * m) by omega,
    ← ptsTo_eq_ptsToQ_u64 p bs (2 * m) hm (by omega)]

theorem ptsTo_of_stp_odd_u64 (p : BitVec 64) (bs : List (BitVec 8)) (m : Nat)
    (hm : 2 * m + 1 < 2 ^ 59) (hbs : bs.length = 32 * m + 24) :
    (ptsToStp p bs m 0 ∗
     ptsTo (p + BitVec.ofNat 64 (32 * m)) .full (leBytes128 (qChunk bs (2 * m))) ∗
     ptsToU64 (p + BitVec.ofNat 64 (32 * m + 16)) .full (u64At bs (32 * m + 16))) =
      ptsTo p .full bs := by
  have hsn := ptsToQ_snoc p bs (2 * m) 0
  simp only [Nat.zero_add] at hsn
  rw [← sepConj_assoc, ptsToStp_eq_ptsToQ, show 2 * 0 = 0 from rfl,
    show 32 * m = 16 * (2 * m) by omega, hsn,
    show 16 * (2 * m) + 16 = 16 * (2 * m + 1) by omega,
    ← ptsTo_eq_ptsToQ_u64 p bs (2 * m + 1) hm (by omega)]

theorem v1_sub_cost_le {M : Type}
    {subMf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {C E : Nat} {wt_f : WireType} {subInit v' : M} {cur rest rest' : List (BitVec 8)}
    (hlt : rest.length < cur.length) (hsub : mergeMessage subMf wt_f subInit rest 99 = .ok (v', rest')) :
    mergePhysNeed subMf C E 3 wt_f subInit rest 99 ≤ C * (cur.length - rest'.length) := by
  unfold mergePhysNeed; rw [hsub]; dsimp only; exact Nat.mul_le_mul_left _ (by omega)

theorem v1_sub_slots_le {M : Type}
    {subMf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {C E : Nat} {wt_f : WireType} {subInit v' : M} {cur rest rest' : List (BitVec 8)}
    (hlt : rest.length < cur.length) (hsub : mergeMessage subMf wt_f subInit rest 99 = .ok (v', rest')) :
    mergeSlotsNeed subMf C E 3 wt_f subInit rest 99 ≤ C * (cur.length - rest'.length) :=
  v1_sub_cost_le hlt hsub

/-! ## §2. Generic Match-Path & Mismatch-Install Combinators -/

section V1BranchCombinators

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : V1MergeDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : V1State) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

/-- Finish the match-path (`curM.innerState = some (ctor v0)`) right after the `sym_call` to
    `sub_message_merge_u_ok` returns, handling both `.error` and `.ok` branches uniformly across
    all 11 tags (tagged via `Tail`, or untagged tag 8 with `Tail = emp`). -/
theorem v1_match_finish_after_call {V : Type}
    {subMf : V → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (V × List (BitVec 8))}
    {SubOwn : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → V → SepProp}
    {subVec : V → Nat} {ctor : V → V1State.InnerState} {tag : BitVec 32}
    {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 rb rb_ret : MachineRegs} {fuel : Nat}
    {curM : V1State} {v0 : V} {cur rest : List (BitVec 8)} {wt_f : WireType}
    {curPhys curSlots : Nat} {payloadPtr : BitVec 64} {Tail : SepProp} {retOff : BitVec 64}
    (ih : V1IH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (hlin : mode = .linear)
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1)
    (hcur_le : cur.length ≤ rest0.length)
    (hvec_cur : v1MaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hgt : rest0.length - len.toNat < cur.length)
    (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (hmf_eq : ∀ d, V1State.mergeField curM tag wt_f rest d =
      (mergeMessage subMf wt_f v0 rest d >>= fun (v', rest') =>
        .ok ({ curM with innerState := some (ctor v') }, rest')))
    (hvec_v0 : subVec v0 ≤ v1MaxVecLen curM)
    (hvec_le_fn : ∀ {v' : V} {rest' : List (BitVec 8)},
      mergeMessage subMf wt_f v0 rest 99 = .ok (v', rest') →
      subVec v' + rest'.length ≤ subVec v0 + rest.length)
    (hvec_ctor : ∀ v', v1MaxVecLen { curM with innerState := some (ctor v') } = subVec v')
    (hwrap : ∀ v', (SubOwn block payloadPtr .full v' ∗ Tail) ⊢
      V1StatePBOwn block msgPtr .full { curM with innerState := some (ctor v') })
    (hregs : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat))
    (hsimd_call : SimdPreserved rb0 rb_ret)
    (hregs_ret :
      rb_ret.sp = rb0.sp - 0x330#64 ∧ rb_ret.x29 = (rb0.sp - 0x330#64) + 0x2d0#64 ∧
      rb_ret.x19 = bufPtrPtr ∧ rb_ret.x20 = msgPtr ∧ rb_ret.x22 = 0x8000000000000000#64 ∧
      rb_ret.x23 = vecNoneNicheWord ∧ rb_ret.x24 = pl.atomAddr mergeV1StateJtAtom.id ∧
      rb_ret.x25 = (rb0.sp - 0x330#64) + 0xf0#64 ∧ rb_ret.x26 = slicePtr ∧
      rb_ret.x27 = nicheMinus2Word ∧ rb_ret.x28 = BitVec.ofNat 64 (rest0.length - len.toNat))
    (hloop : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 99)
    (hbp : LoopBudget V1State.mergeField deps.codec.stepPhys deps.codec.errPhys 4 physAvail msg bs 100
      curM cur (rest0.length - len.toNat) 99 curPhys)
    (hbs_b : LoopBudget V1State.mergeField deps.codec.stepSlots deps.codec.errSlots 4 slotsAvail msg bs 100
      curM cur (rest0.length - len.toNat) 99 curSlots)
    (hjump_a8c : ∀ (r : MachineRegs) (R : SepProp),
      (∀ r' : MachineRegs, r'.sp = r.sp → r'.x21 = r.x0 → r'.x29 = r.x29 →
        r'.x19 = r.x19 → r'.x20 = r.x20 → r'.x22 = r.x22 → r'.x23 = r.x23 →
        r'.x24 = r.x24 → r'.x25 = r.x25 → r'.x26 = r.x26 → r'.x27 = r.x27 → r'.x28 = r.x28 →
        (SimdPreserved rb0 r → SimdPreserved rb0 r') →
        Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0xa8c#64) (ctx ∗ regsOwn r' ∗ R)
          (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0)) →
      Reaches onExit (pl.atomAddr mergeV1StateAtom.id + retOff) (ctx ∗ regsOwn r ∗ R)
        (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0)) :
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + retOff)
      (ctx ∗ regsOwn rb_ret ∗
        (subMessageMergeUnifiedSpec SubOwn SubOwn subMf heap block wt_f 99 3
          payloadPtr bufPtrPtr slicePtr dataPtr dq v0 bs rest curPhys curSlots
          (mergePhysNeed subMf deps.codec.stepPhys deps.codec.errPhys 3 wt_f v0 rest 99)
          (mergeSlotsNeed subMf deps.codec.stepSlots deps.codec.errSlots 3 wt_f v0 rest 99)
          (deps.codec.stackNeedU 2 5600)).post rb0 rb_ret ∗
        StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
        ptsToUninit (rb0.sp - 0x330#64) 0x2d0 ∗ SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗ Tail)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  subst hlin
  have _ := hregs
  have hlt_dk := decodeKey_length_lt hdk
  dsimp only [subMessageMergeUnifiedSpec]
  rcases hsub : mergeMessage subMf wt_f v0 rest 99 with esub | ⟨v', rest'⟩
  · dsimp only; sym_open_inv as ⟨mErr, pa', sa', hpa_sub, hsa_sub⟩
    refine hjump_a8c rb_ret _ fun rba8c hr_sp hr_x21 hr29 hr19 hr20 hr22 hr23 hr24 hr25 hr26 hr27 hr28 hsimd_s => ?_
    let errM : V1State := { curM with innerState := some (ctor mErr) }
    apply reaches_sep_replace (hwrap mErr) (by sep_frame; exact Entails.rfl)
    obtain ⟨_, e, hmm, hp_step, hs_step, hpa', hsa'⟩ :=
      v1_sub_err_rem_u (subSc := fun _ _ _ _ _ => none) deps msg bs physAvail slotsAvail hdv0 hlen_le hgt hdk
        (hmf_eq 99) hsub hloop ⟨hbp, hbs_b⟩ hpa_sub hsa_sub
    rw [← hr_x21]
    exact Reaches.mono_pre (by sep_perm)
      (v1_join_a8c_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        errM pa' sa' e rb0 rba8c hmm hsp0 hsp_b (hr_sp.trans hregs_ret.1)
        (hsimd_s hsimd_call) hp_step hs_step hpa' hsa')
  · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩
    refine hjump_a8c rb_ret _ fun rba8c hr_sp hr_x21 hr29 hr19 hr20 hr22 hr23 hr24 hr25 hr26 hr27 hr28 hsimd_s => ?_
    let nextM : V1State := { curM with innerState := some (ctor v') }
    apply reaches_sep_replace (hwrap v') (by sep_frame; exact Entails.rfl)
    have ⟨hlt_s, _⟩ := mergeMessage_suffix hsub
    have hv_sub := hvec_le_fn hsub
    have hok_f : V1State.mergeField curM tag wt_f rest 99 = .ok (nextM, rest') := by
      rw [hmf_eq 99, hsub]; rfl
    obtain ⟨hloop', hbp', hbs'⟩ := loop_ok_of_field protoPrefixStep_v1State_mergeField
      hgt hdk hok_f (v1_sub_cost_le hlt_dk hsub) hpa_sub (v1_sub_slots_le hlt_dk hsub) hsa_sub hloop hbp hbs_b
    exact Reaches.mono_pre (by sep_perm)
      (v1_join_a8c_ok deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        ih nextM rest' pa' sa' rba8c hsp0 hsp_b (by omega) (by omega)
        (by rw [hvec_ctor v']; omega)
        ⟨hr_sp.trans hregs_ret.1, hr29.trans hregs_ret.2.1, hr19.trans hregs_ret.2.2.1,
         hr20.trans hregs_ret.2.2.2.1, hr22.trans hregs_ret.2.2.2.2.1, hr23.trans hregs_ret.2.2.2.2.2.1,
         hr24.trans hregs_ret.2.2.2.2.2.2.1, hr25.trans hregs_ret.2.2.2.2.2.2.2.1,
         hr26.trans hregs_ret.2.2.2.2.2.2.2.2.1, hr27.trans hregs_ret.2.2.2.2.2.2.2.2.2.1,
         hr28.trans hregs_ret.2.2.2.2.2.2.2.2.2.2, hsimd_s hsimd_call⟩
        (hr_x21.trans hx0_ok) hloop' ⟨hbp', hbs'⟩)

/-- Finish a tagged mismatch-install at `0xa8c` after `copy3` has copied `raw` to `msgPtr + 8#64`
    and written `tagWord` at `msgPtr`, rebuilding `V1StatePBOwn` and rejoining `v1_join_a8c_ok`. -/
theorem v1_install_a8c_tagged {V : Type}
    {SubOwn : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → V → SepProp}
    {ctor : V → V1State.InnerState}
    {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 rba8c : MachineRegs} {fuel : Nat}
    (ih : V1IH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : V1State) (rest' raw : List (BitVec 8)) (H : SepProp) (v' : V)
    (tagWord : BitVec 64) (innerSz tailSz : Nat) (pa' sa' : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hb_msg : msgPtr.toNat + 0xe0 ≤ 2 ^ 64) (hsz_le : 8 + innerSz ≤ 0xe0)
    (hraw_len : raw.length = innerSz)
    (hraw_rebuild : ∀ dst : BitVec 64, dst.toNat + innerSz ≤ 2 ^ 64 →
      (ptsTo dst .full raw ∗ H) ⊢ SubOwn block dst .full v')
    (hwrap : (∃ₛ tail : List (BitVec 8),
        ⌜msgPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = tailSz⌝ ∗
        ptsToU64 msgPtr .full tagWord ∗ SubOwn block (msgPtr + 8#64) .full v' ∗
        ptsTo (msgPtr + BitVec.ofNat 64 (8 + innerSz)) .full tail) ⊢
      V1StatePBOwn block msgPtr .full { curM with innerState := some (ctor v') })
    (hfuel : rest'.length - (rest0.length - len.toNat) ≤ fuel)
    (hcur_le : rest'.length ≤ rest0.length)
    (hvec_le : v1MaxVecLen { curM with innerState := some (ctor v') } + rest'.length ≤ deps.codec.maxVecCap)
    (hregs : V1LoopRegs rb0 rba8c pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat))
    (hx21 : rba8c.x21 = 0#64)
    (hloop' : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (rest'.length - (rest0.length - len.toNat))
        { curM with innerState := some (ctor v') } rest' (rest0.length - len.toNat) 99)
    (hb' : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 ()
      { curM with innerState := some (ctor v') } rest' (rest0.length - len.toNat) 99 pa' sa') :
    let sp := rb0.sp - 0x330#64
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0xa8c#64)
      (ctx ∗ regsOwn rba8c ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0x2d0 ∗ SavedFrameV1 sp rb0 ∗
        ptsToU64 msgPtr .full tagWord ∗ ptsTo (msgPtr + 8#64) .full raw ∗ H ∗
        ptsToUninit (msgPtr + BitVec.ofNat 64 (8 + innerSz)) tailSz ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗
        ptsTo dataPtr dq bs ∗ heap pa' sa')
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  intro sp
  have hb_dst : (msgPtr + 8#64).toNat + innerSz ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  apply reaches_sep_replace (hraw_rebuild (msgPtr + 8#64) hb_dst) (by sep_frame; exact Entails.rfl)
  apply reaches_build_tagged_v1 block msgPtr tagWord innerSz tailSz
    { curM with innerState := some (ctor v') } hb_msg hwrap (by sep_frame; exact Entails.rfl)
  exact Reaches.mono_pre (by dsimp only [sp]; sep_perm)
    (v1_join_a8c_ok deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      ih { curM with innerState := some (ctor v') } rest' pa' sa' rba8c hsp0 hsp_b
      hfuel hcur_le hvec_le hregs hx21 hloop' hb')

/-- Complete match+mismatch dispatcher for any tagged `V1State` variant (`tags 2..7, 9..11`):
    takes the `V1Word0Spec` dichotomy, match-path call hook, mismatch-dispatch hook, and mismatch
    sub-hooks, discharging ALL pure/budget/loop/framing obligations once. -/
theorem v1_branch_tagged_driver {V : Type} [Inhabited V]
    {subMf : V → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (V × List (BitVec 8))}
    {subSc : Unit → V → BitVec 32 → WireType → List (BitVec 8) → Option (Unit × Nat × Nat)}
    {SubOwn : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → V → SepProp}
    {subVec : V → Nat} {ctor : V → V1State.InnerState} {tag : BitVec 32}
    {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 rb : MachineRegs} {fuel : Nat}
    (ih : V1IH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : V1State) (cur rest : List (BitVec 8)) (wt_f : WireType)
    (curPhys curSlots : Nat)
    (tagWord : BitVec 64) (innerSz tailSz : Nat)
    (branchOff matchRetOff mismatchOff subRetOff copy1EndOff dropErrOff copy2Off copy3Off : BitVec 64)
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1)
    (hcur_le : cur.length ≤ rest0.length)
    (hvec_cur : v1MaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hgt : rest0.length - len.toNat < cur.length)
    (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (hregs : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat))
    (hx0 : rb.x0 = wt_f.toU32.setWidth 64)
    (hloop : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 99)
    (hb : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 () curM cur
      (rest0.length - len.toNat) 99 curPhys curSlots)
    (hsz_le : 8 + innerSz ≤ 0xe0)
    (hvec_def0 : subVec default = 0)
    (hvec_le_fn : ∀ {v0 v' : V} {rest' : List (BitVec 8)},
      mergeMessage subMf wt_f v0 rest 99 = .ok (v', rest') →
      subVec v' + rest'.length ≤ subVec v0 + rest.length)
    (hvec_ctor : ∀ v', v1MaxVecLen { curM with innerState := some (ctor v') } = subVec v')
    (hword0 : (∃ v0, curM.innerState = some (ctor v0) ∧ rb.x9 = tagWord) ∨
      ((∀ d, V1State.mergeField curM tag wt_f rest d =
          (mergeMessage subMf wt_f default rest d >>= fun (v', rest') =>
            .ok ({ curM with innerState := some (ctor v') }, rest'))) ∧ rb.x9 ≠ tagWord))
    (hmf_match : ∀ v0, curM.innerState = some (ctor v0) → ∀ d,
      V1State.mergeField curM tag wt_f rest d =
        (mergeMessage subMf wt_f v0 rest d >>= fun (v', rest') =>
          .ok ({ curM with innerState := some (ctor v') }, rest')))
    (hcan_match_none : ∀ v0, curM.innerState = some (ctor v0) →
      v1StateStepCanon () curM tag wt_f rest = none)
    (hcan_step : ∀ (f' : Unit) (p s : Nat),
      rb.x9 ≠ tagWord →
      v1StateStepCanon () curM tag wt_f rest = some (f', p, s) →
      mergeMsgCanon subMf subSc wt_f () default rest 99 = some ((), p, s))
    (hreloc : ∀ (v : V) (p : BitVec 64), p.toNat + innerSz ≤ 2 ^ 64 →
      SubOwn block p .full v ⊢
        ∃ₛ (raw : List (BitVec 8)) (H : SepProp),
          ⌜raw.length = innerSz ∧
            ∀ dst : BitVec 64, dst.toNat + innerSz ≤ 2 ^ 64 → (ptsTo dst .full raw ∗ H) ⊢ SubOwn block dst .full v⌝ ∗
          ptsTo p .full raw ∗ H)
    (hopen_match : ∀ v0, curM.innerState = some (ctor v0) →
      V1StatePBOwn block msgPtr .full curM ⊢
        ∃ₛ tail : List (BitVec 8),
          ⌜msgPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = tailSz⌝ ∗
          ptsToU64 msgPtr .full tagWord ∗ SubOwn block (msgPtr + 8#64) .full v0 ∗
          ptsTo (msgPtr + BitVec.ofNat 64 (8 + innerSz)) .full tail)
    (hwrap : ∀ v', (∃ₛ tail : List (BitVec 8),
        ⌜msgPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = tailSz⌝ ∗
        ptsToU64 msgPtr .full tagWord ∗ SubOwn block (msgPtr + 8#64) .full v' ∗
        ptsTo (msgPtr + BitVec.ofNat 64 (8 + innerSz)) .full tail) ⊢
      V1StatePBOwn block msgPtr .full { curM with innerState := some (ctor v') })
    (hmatch_call :
      mode = .linear →
      ∀ (v0 : V) (Tail : SepProp),
        rb.x9 = tagWord →
        rest.length ≤ deps.codec.maxWireLen →
        subVec v0 + rest.length ≤ deps.codec.maxVecCap →
        mergePhysNeed subMf deps.codec.stepPhys deps.codec.errPhys 3 wt_f v0 rest 99 ≤ curPhys →
        mergeSlotsNeed subMf deps.codec.stepSlots deps.codec.errSlots 3 wt_f v0 rest 99 ≤ curSlots →
        (∀ (rb_ret : MachineRegs),
          SimdPreserved rb0 rb_ret →
          (rb_ret.sp = rb0.sp - 0x330#64 ∧ rb_ret.x29 = (rb0.sp - 0x330#64) + 0x2d0#64 ∧
           rb_ret.x19 = bufPtrPtr ∧ rb_ret.x20 = msgPtr ∧ rb_ret.x22 = 0x8000000000000000#64 ∧
           rb_ret.x23 = vecNoneNicheWord ∧ rb_ret.x24 = pl.atomAddr mergeV1StateJtAtom.id ∧
           rb_ret.x25 = (rb0.sp - 0x330#64) + 0xf0#64 ∧ rb_ret.x26 = slicePtr ∧
           rb_ret.x27 = nicheMinus2Word ∧ rb_ret.x28 = BitVec.ofNat 64 (rest0.length - len.toNat)) →
          Reaches onExit (pl.atomAddr mergeV1StateAtom.id + matchRetOff)
            (ctx ∗ regsOwn rb_ret ∗
              (subMessageMergeUnifiedSpec SubOwn SubOwn subMf heap block wt_f 99 3
                (msgPtr + 8#64) bufPtrPtr slicePtr dataPtr dq v0 bs rest curPhys curSlots
                (mergePhysNeed subMf deps.codec.stepPhys deps.codec.errPhys 3 wt_f v0 rest 99)
                (mergeSlotsNeed subMf deps.codec.stepSlots deps.codec.errSlots 3 wt_f v0 rest 99)
                (deps.codec.stackNeedU 2 5600)).post rb0 rb_ret ∗
              StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
              ptsToUninit (rb0.sp - 0x330#64) 0x2d0 ∗ SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗ Tail)
            (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0)) →
        Reaches onExit (pl.atomAddr mergeV1StateAtom.id + branchOff)
          (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
            ptsToUninit (rb0.sp - 0x330#64) 0x2d0 ∗ SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗
            SubOwn block (msgPtr + 8#64) .full v0 ∗ Tail ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
          (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0))
    (hmatch_jump_a8c : ∀ (r : MachineRegs) (R : SepProp),
      (∀ r' : MachineRegs, r'.sp = r.sp → r'.x21 = r.x0 → r'.x29 = r.x29 →
        r'.x19 = r.x19 → r'.x20 = r.x20 → r'.x22 = r.x22 → r'.x23 = r.x23 →
        r'.x24 = r.x24 → r'.x25 = r.x25 → r'.x26 = r.x26 → r'.x27 = r.x27 → r'.x28 = r.x28 →
        (SimdPreserved rb0 r → SimdPreserved rb0 r') →
        Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0xa8c#64) (ctx ∗ regsOwn r' ∗ R)
          (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0)) →
      Reaches onExit (pl.atomAddr mergeV1StateAtom.id + matchRetOff) (ctx ∗ regsOwn r ∗ R)
        (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0))
    (hdispatch_mismatch : ∀ (R : SepProp), rb.x9 ≠ tagWord →
      (∀ rM : MachineRegs,
        V1LoopRegs rb0 rM pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat) →
        rM.x0 = wt_f.toU32.setWidth 64 →
        Reaches onExit (pl.atomAddr mergeV1StateAtom.id + mismatchOff) (ctx ∗ regsOwn rM ∗ R)
          (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0)) →
      Reaches onExit (pl.atomAddr mergeV1StateAtom.id + branchOff) (ctx ∗ regsOwn rb ∗ R)
        (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0))
    (hinit_and_call :
      ∀ (rM : MachineRegs),
        V1LoopRegs rb0 rM pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat) →
        rM.x0 = wt_f.toU32.setWidth 64 →
        msgPhysNeedU mode subMf subSc deps.codec.stepPhys deps.codec.errPhys 3 wt_f () default rest 99 ≤ curPhys →
        msgSlotsNeedU mode subMf subSc deps.codec.stepSlots deps.codec.errSlots 3 wt_f () default rest 99 ≤ curSlots →
        (mode = .canon → (mergeMsgCanon subMf subSc wt_f () default rest 99).isSome = true) →
        rest.length ≤ deps.codec.maxWireLen →
        subVec default + rest.length ≤ deps.codec.maxVecCap →
      (∀ (rb_ret : MachineRegs),
        V1LoopRegs rb0 rb_ret pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat) →
        Reaches onExit (pl.atomAddr mergeV1StateAtom.id + subRetOff)
          (ctx ∗ regsOwn rb_ret ∗
            (subMessageMergeUnifiedSpec SubOwn SubOwn subMf heap block wt_f 99 3
              ((rb0.sp - 0x330#64) + 0x10#64) bufPtrPtr slicePtr dataPtr dq default bs rest curPhys curSlots
              (msgPhysNeedU mode subMf subSc deps.codec.stepPhys deps.codec.errPhys 3 wt_f () default rest 99)
              (msgSlotsNeedU mode subMf subSc deps.codec.stepSlots deps.codec.errSlots 3 wt_f () default rest 99)
              (deps.codec.stackNeedU 2 5600)).post rb0 rb_ret ∗
            StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
            ptsToUninit (rb0.sp - 0x330#64) 0x10 ∗ ptsToUninit ((rb0.sp - 0x330#64) + BitVec.ofNat 64 (0x10 + innerSz)) (0xe0 - innerSz) ∗
            ptsToUninit ((rb0.sp - 0x330#64) + 0xf0#64) 0xf0 ∗ ptsToUninit ((rb0.sp - 0x330#64) + 0x1e0#64) 0xf0 ∗
            SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗ V1StatePBOwn block msgPtr .full curM)
          (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0)) →
      Reaches onExit (pl.atomAddr mergeV1StateAtom.id + mismatchOff)
        (ctx ∗ regsOwn rM ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
          ptsToUninit (rb0.sp - 0x330#64) 0x2d0 ∗ SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗
          V1StatePBOwn block msgPtr .full curM ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
        (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0))
    (hcopy1 :
      ∀ (rb_ret : MachineRegs) (raw : List (BitVec 8)) (Rest : SepProp),
      raw.length = innerSz →
      V1LoopRegs rb0 rb_ret pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat) →
      (∀ rb1 : MachineRegs,
        V1LoopRegs rb0 rb1 pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat) →
        rb1.x0 = rb_ret.x0 → rb1.x21 = rb_ret.x0 →
        Reaches onExit (pl.atomAddr mergeV1StateAtom.id + copy1EndOff)
          (ctx ∗ regsOwn rb1 ∗
            ptsTo ((rb0.sp - 0x330#64) + 0x10#64) .full raw ∗ ptsTo ((rb0.sp - 0x330#64) + 0xf0#64) .full raw ∗
            ptsToU64 ((rb0.sp - 0x330#64) + BitVec.ofNat 64 (0xf0 + innerSz)) .full msgPtr ∗
            ptsToUninit ((rb0.sp - 0x330#64) + BitVec.ofNat 64 (0xf8 + innerSz)) (0xe8 - innerSz) ∗ Rest)
          (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0)) →
      Reaches onExit (pl.atomAddr mergeV1StateAtom.id + subRetOff)
        (ctx ∗ regsOwn rb_ret ∗
          ptsTo ((rb0.sp - 0x330#64) + 0x10#64) .full raw ∗ ptsToUninit ((rb0.sp - 0x330#64) + 0xf0#64) 0xf0 ∗ Rest)
        (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0))
    (hbr_err :
      ∀ (rb1 : MachineRegs) (Rest : SepProp),
      rb1.x0 ≠ 0#64 →
      (∀ rbErr : MachineRegs,
        rbErr.sp = rb1.sp → rbErr.x21 = rb1.x21 → rbErr.x25 = rb1.x25 →
        (SimdPreserved rb0 rb1 → SimdPreserved rb0 rbErr) →
        Reaches onExit (pl.atomAddr mergeV1StateAtom.id + dropErrOff) (ctx ∗ regsOwn rbErr ∗ Rest)
          (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0)) →
      Reaches onExit (pl.atomAddr mergeV1StateAtom.id + copy1EndOff) (ctx ∗ regsOwn rb1 ∗ Rest)
        (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0))
    (hbr_ok :
      ∀ (rb1 : MachineRegs) (Rest : SepProp),
      rb1.x0 = 0#64 → rb1.x21 = 0#64 →
      V1LoopRegs rb0 rb1 pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat) →
      (∀ rb2 : MachineRegs,
        V1LoopRegs rb0 rb2 pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat) →
        rb2.x21 = 0#64 →
        Reaches onExit (pl.atomAddr mergeV1StateAtom.id + copy2Off) (ctx ∗ regsOwn rb2 ∗ Rest)
          (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0)) →
      Reaches onExit (pl.atomAddr mergeV1StateAtom.id + copy1EndOff) (ctx ∗ regsOwn rb1 ∗ Rest)
        (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0))
    (hdrop_err :
      mode = .linear →
      ∀ (mErr : V) (pa' sa' : Nat) (e : DecodeErr) (rbErr : MachineRegs),
      mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .error e →
      rbErr.sp = rb0.sp - 0x330#64 → rbErr.x25 = (rb0.sp - 0x330#64) + 0xf0#64 → SimdPreserved rb0 rbErr →
      prostErrStepPhys ≤ pa' → prostErrStepSlots ≤ sa' →
      physAvail - mergePhysNeed V1State.mergeField deps.codec.stepPhys deps.codec.errPhys 4 .lengthDelimited msg bs 100 ≤ pa' - prostErrStepPhys →
      slotsAvail - mergeSlotsNeed V1State.mergeField deps.codec.stepSlots deps.codec.errSlots 4 .lengthDelimited msg bs 100 ≤ sa' - prostErrStepSlots →
      Reaches onExit (pl.atomAddr mergeV1StateAtom.id + dropErrOff)
        (ctx ∗ regsOwn rbErr ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
          ptsToUninit (rb0.sp - 0x330#64) 0xf0 ∗ SubOwn block ((rb0.sp - 0x330#64) + 0xf0#64) .full mErr ∗
          ptsToU64 ((rb0.sp - 0x330#64) + BitVec.ofNat 64 (0xf0 + innerSz)) .full msgPtr ∗
          ptsToUninit ((rb0.sp - 0x330#64) + BitVec.ofNat 64 (0xf8 + innerSz)) (0x1d8 - innerSz) ∗
          SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗ V1StatePBOwn block msgPtr .full curM ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
          ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block rbErr.x21 3 ∗ heap pa' sa')
        (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0))
    (hcopy2_drop :
      ∀ (rb2 : MachineRegs) (raw : List (BitVec 8)) (pa' sa' : Nat) (Rest : SepProp),
      raw.length = innerSz →
      V1LoopRegs rb0 rb2 pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat) →
      rb2.x21 = 0#64 → msgPtr.toNat + 0xe0 ≤ 2 ^ 64 →
      (∀ rb3 : MachineRegs,
        V1LoopRegs rb0 rb3 pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat) →
        rb3.x21 = 0#64 →
        Reaches onExit (pl.atomAddr mergeV1StateAtom.id + copy3Off)
          (ctx ∗ regsOwn rb3 ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
            ptsTo ((rb0.sp - 0x330#64) + 0x10#64) .full raw ∗ ptsTo ((rb0.sp - 0x330#64) + 0x1e0#64) .full raw ∗
            ptsToUninit ((rb0.sp - 0x330#64) + BitVec.ofNat 64 (0x1e0 + innerSz)) (0xf0 - innerSz) ∗
            ptsToUninit msgPtr 0xe0 ∗ heap pa' sa' ∗ Rest)
          (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0)) →
      Reaches onExit (pl.atomAddr mergeV1StateAtom.id + copy2Off)
        (ctx ∗ regsOwn rb2 ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
          ptsTo ((rb0.sp - 0x330#64) + 0x10#64) .full raw ∗ ptsToUninit ((rb0.sp - 0x330#64) + 0x1e0#64) 0xf0 ∗
          V1StatePBOwn block msgPtr .full curM ∗ heap pa' sa' ∗ Rest)
        (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0))
    (hcopy3_a8c :
      ∀ (rb3 : MachineRegs) (raw : List (BitVec 8)) (Rest : SepProp),
      raw.length = innerSz →
      V1LoopRegs rb0 rb3 pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat) →
      rb3.x21 = 0#64 →
      msgPtr.toNat + 0xe0 ≤ 2 ^ 64 →
      (∀ rba8c : MachineRegs,
        V1LoopRegs rb0 rba8c pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat) →
        rba8c.x21 = 0#64 →
        Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0xa8c#64)
          (ctx ∗ regsOwn rba8c ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
            ptsToUninit (rb0.sp - 0x330#64) 0x2d0 ∗
            ptsToU64 msgPtr .full tagWord ∗ ptsTo (msgPtr + 8#64) .full raw ∗
            ptsToUninit (msgPtr + BitVec.ofNat 64 (8 + innerSz)) tailSz ∗ Rest)
          (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0)) →
      Reaches onExit (pl.atomAddr mergeV1StateAtom.id + copy3Off)
        (ctx ∗ regsOwn rb3 ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
          ptsToUninit (rb0.sp - 0x330#64) 0x1e0 ∗ ptsTo ((rb0.sp - 0x330#64) + 0x1e0#64) .full raw ∗
          ptsToUninit ((rb0.sp - 0x330#64) + BitVec.ofNat 64 (0x1e0 + innerSz)) (0xf0 - innerSz) ∗
          ptsToUninit msgPtr 0xe0 ∗ Rest)
        (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0)) :
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + branchOff)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
        ptsToUninit (rb0.sp - 0x330#64) 0x2d0 ∗ SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗
        V1StatePBOwn block msgPtr .full curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have _ := hx0
  rcases hword0 with ⟨v0, hcur, hx9⟩ | ⟨hmf_def, hx9_ne⟩
  · have hlin : mode = .linear := loopU_step_not_canon hgt hdk (hcan_match_none v0 hcur) hb
    subst hlin
    have ⟨hbp, hbs_b⟩ := hb
    have hlt_dk := decodeKey_length_lt hdk; have hlt_dv0 := decodeVarint_length_lt hdv0
    have hrest_max : rest.length ≤ deps.codec.maxWireLen := by omega
    have hvec_v0_le : subVec v0 ≤ v1MaxVecLen curM := by
      have h1 := hvec_ctor v0; cases curM; dsimp only at hcur h1; subst hcur; exact le_of_eq h1.symm
    have hvec_v0 : subVec v0 + rest.length ≤ deps.codec.maxVecCap := by omega
    have hmf_eq := hmf_match v0 hcur
    have hp_need := v1_sub_need_le msg bs hgt hdk hmf_eq hbp
    have hs_need := v1_sub_need_le msg bs hgt hdk hmf_eq hbs_b
    sep_rw [hopen_match v0 hcur]; sym_open_inv as ⟨tail, hb_msg, htail⟩
    let Tail := ptsToU64 msgPtr .full tagWord ∗ ptsTo (msgPtr + BitVec.ofNat 64 (8 + innerSz)) .full tail
    refine Reaches.mono_pre (by dsimp only [Tail]; sep_perm)
      (hmatch_call rfl v0 Tail hx9 hrest_max hvec_v0 hp_need hs_need fun rb_ret hsimd hregs_ret => ?_)
    exact v1_match_finish_after_call (subVec := subVec) deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
      physAvail slotsAvail ih rfl hdv0 hlen_le hsp0 hsp_b hfuel hcur_le hvec_cur hgt hdk hmf_eq
      hvec_v0_le hvec_le_fn hvec_ctor
      (fun v' => Entails.trans (by dsimp only [Tail]; sep_perm :
          (SubOwn block (msgPtr + 8#64) .full v' ∗ Tail) ⊢
            ptsToU64 msgPtr .full tagWord ∗ SubOwn block (msgPtr + 8#64) .full v' ∗
              ptsTo (msgPtr + BitVec.ofNat 64 (8 + innerSz)) .full tail)
        (Entails.trans (pure_sepConj_intro_left (And.intro hb_msg htail) Entails.rfl)
          (Entails.trans (sepExists_intro (fun tail =>
            ⌜msgPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = tailSz⌝ ∗
            ptsToU64 msgPtr .full tagWord ∗ SubOwn block (msgPtr + 8#64) .full v' ∗
            ptsTo (msgPtr + BitVec.ofNat 64 (8 + innerSz)) .full tail) tail) (hwrap v'))))
      hregs hsimd hregs_ret hloop hbp hbs_b hmatch_jump_a8c
  · refine hdispatch_mismatch _ hx9_ne fun rM hregsM hx0M => ?_
    let sp := rb0.sp - 0x330#64
    have ⟨_, _, hb10_e0, _, hb_f0, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
    have hlt_dk := decodeKey_length_lt hdk; have hlt_dv0 := decodeVarint_length_lt hdv0
    have hrest_max : rest.length ≤ deps.codec.maxWireLen := by omega
    have hvec_def : subVec default + rest.length ≤ deps.codec.maxVecCap := by omega
    have ⟨hp_need, hs_need, hsub_can, hcan_eq⟩ := v1_sub_need_le_u deps msg bs physAvail slotsAvail
      subSc hgt hdk hmf_def
      (fun _ f' p s hsc => ⟨rfl, (), hcan_step f' p s hx9_ne hsc⟩) hb
    have hb10_sz : (sp + 0x10#64).toNat + innerSz ≤ 2 ^ 64 := by dsimp only [sp]; omega
    have hbf0_sz : (sp + 0xf0#64).toNat + innerSz ≤ 2 ^ 64 := by dsimp only [sp]; omega
    refine hinit_and_call rM hregsM hx0M hp_need hs_need hsub_can hrest_max hvec_def fun rb_ret hregs_ret => ?_
    dsimp only [subMessageMergeUnifiedSpec]
    rcases hsub : mergeMessage subMf wt_f default rest 99 with esub | ⟨v', rest'⟩
    · dsimp only; sym_open_inv as ⟨mErr, pa', sa', hpa_sub, hsa_sub⟩
      obtain ⟨hlin, e, hmm, hp_step, hs_step, hpa', hsa'⟩ :=
        v1_sub_err_rem_u deps msg bs physAvail slotsAvail hdv0 hlen_le hgt hdk
          (hmf_def 99) hsub hloop hb hpa_sub hsa_sub
      subst hlin
      sep_rw [ProtoMergeFrame.err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 3)]
      sym_open_inv as ⟨hx0_ne⟩
      sep_rw [hreloc mErr (sp + 0x10#64) hb10_sz]; sym_open_inv as ⟨raw, H, hraw_len, hraw_rebuild⟩
      refine Reaches.mono_pre (by dsimp only [sp]; sep_frame; exact Entails.rfl)
        (hcopy1 rb_ret raw _ hraw_len hregs_ret fun rb1 hregs1 hx0_1 hx21_1 => ?_)
      refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
        (hbr_err rb1 _ (by rw [hx0_1]; exact hx0_ne) fun rbErr hspE hx21E hx25E hsimdE => ?_)
      apply reaches_sep_replace (hraw_rebuild (sp + 0xf0#64) hbf0_sz) (by sep_frame; exact Entails.rfl)
      apply reaches_uninit_ptsTo (sp + 0x10#64) raw innerSz hraw_len (by sep_frame; exact Entails.rfl)
      have hm_low : (ptsToUninit sp 0x10 ∗ ptsToUninit (sp + 0x10#64) innerSz ∗
          ptsToUninit (sp + BitVec.ofNat 64 (0x10 + innerSz)) (0xe0 - innerSz)) = ptsToUninit sp 0xf0 := by
        have h := (ptsToUninit_eq_chunks sp [0x10, innerSz, 0xe0 - innerSz]
          (by simp only [List.sum_cons, List.sum_nil]; omega)).symm
        dsimp only [uninitChunks, List.sum_cons, List.sum_nil] at h
        simp only [Nat.add_zero, BitVec.add_zero, sepConj_emp] at h
        rw [show (0x10 + (innerSz + (0xe0 - innerSz))) = 0xf0 by omega] at h; exact h
      have hm_high : (ptsToUninit (sp + BitVec.ofNat 64 (0xf8 + innerSz)) (0xe8 - innerSz) ∗
          ptsToUninit (sp + 0x1e0#64) 0xf0) =
          ptsToUninit (sp + BitVec.ofNat 64 (0xf8 + innerSz)) (0x1d8 - innerSz) := by
        have h := AtomSep.ptsToUninit_merge_step (base := sp + BitVec.ofNat 64 (0xf8 + innerSz))
          (m := 0xe8 - innerSz) (n := 0xf0) (by omega)
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show (0xf8 + innerSz) + (0xe8 - innerSz) = 0x1e0 by omega,
          show (0xe8 - innerSz) + 0xf0 = 0x1d8 - innerSz by omega] at h; exact h
      apply reaches_sep_replace (Entails.of_eq hm_low) (by sep_frame; exact Entails.rfl)
      apply reaches_sep_replace (Entails.of_eq hm_high) (by sep_frame; exact Entails.rfl)
      have hx21_eq : rbErr.x21 = rb_ret.x0 := hx21E.trans hx21_1
      rw [← hx21_eq]
      exact Reaches.mono_pre (by dsimp only [sp]; sep_cancel)
        (hdrop_err rfl mErr pa' sa' e rbErr hmm (hspE.trans hregs1.1)
          (hx25E.trans hregs1.2.2.2.2.2.2.2.1)
          (hsimdE hregs1.2.2.2.2.2.2.2.2.2.2.2) hp_step hs_step hpa' hsa')
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩
      obtain ⟨hloop', hb'⟩ := v1_sub_ok_loopU deps msg bs physAvail slotsAvail
        hgt hdk (hmf_def 99) hsub hcan_eq hpa_sub hsa_sub hloop hb
      sep_rw [hreloc v' (sp + 0x10#64) hb10_sz]; sym_open_inv as ⟨raw, H, hraw_len, hraw_rebuild⟩
      refine Reaches.mono_pre (by dsimp only [sp]; sep_frame; exact Entails.rfl)
        (hcopy1 rb_ret raw _ hraw_len hregs_ret fun rb1 hregs1 hx0_1 hx21_1 => ?_)
      refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
        (hbr_ok rb1 _ (hx0_1.trans hx0_ok) (hx21_1.trans hx0_ok) hregs1 fun rb2 hregs2 hx21_2 => ?_)
      apply reaches_uninit_ptsTo (sp + 0xf0#64) raw innerSz hraw_len (by sep_frame; exact Entails.rfl)
      apply reaches_uninit_u64 (sp + BitVec.ofNat 64 (0xf0 + innerSz)) msgPtr (by sep_frame; exact Entails.rfl)
      have hm_mid : (ptsToUninit (sp + BitVec.ofNat 64 (0x10 + innerSz)) (0xe0 - innerSz) ∗
          ptsToUninit (sp + 0xf0#64) innerSz ∗
          ptsToUninit (sp + BitVec.ofNat 64 (0xf0 + innerSz)) 8 ∗
          ptsToUninit (sp + BitVec.ofNat 64 (0xf8 + innerSz)) (0xe8 - innerSz)) =
          ptsToUninit (sp + BitVec.ofNat 64 (0x10 + innerSz)) (0x1d0 - innerSz) := by
        have h1 := AtomSep.ptsToUninit_merge_step (base := sp + BitVec.ofNat 64 (0xf0 + innerSz))
          (m := 8) (n := 0xe8 - innerSz) (by omega)
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show (0xf0 + innerSz) + 8 = 0xf8 + innerSz by omega,
          show 8 + (0xe8 - innerSz) = 0xf0 - innerSz by omega] at h1
        have h2 := AtomSep.ptsToUninit_merge_step (base := sp + 0xf0#64) (m := innerSz) (n := 0xf0 - innerSz) (by omega)
        rw [BitVec.add_assoc, show (0xf0#64 : BitVec 64) + BitVec.ofNat 64 innerSz = BitVec.ofNat 64 (0xf0 + innerSz) by
          change BitVec.ofNat 64 0xf0 + BitVec.ofNat 64 innerSz = _; rw [← BitVec.ofNat_add],
          show innerSz + (0xf0 - innerSz) = 0xf0 by omega] at h2
        have h3 := AtomSep.ptsToUninit_merge_step (base := sp + BitVec.ofNat 64 (0x10 + innerSz))
          (m := 0xe0 - innerSz) (n := 0xf0) (by omega)
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show (0x10 + innerSz) + (0xe0 - innerSz) = 0xf0 by omega,
          show (0xe0 - innerSz) + 0xf0 = 0x1d0 - innerSz by omega] at h3
        rw [h1, h2, h3]
      apply reaches_sep_replace (Entails.of_eq hm_mid) (by sep_frame; exact Entails.rfl)
      have ⟨hlt_s, _⟩ := mergeMessage_suffix hsub
      have hv_sub := hvec_le_fn hsub
      sep_rw [v1StatePBOwn_bounds block msgPtr curM]; sym_open_inv as ⟨hb_msg⟩
      refine Reaches.mono_pre (by dsimp only [sp]; sep_cancel)
        (hcopy2_drop rb2 raw pa' sa'
          (ptsToUninit sp 0x10 ∗ ptsToUninit (sp + BitVec.ofNat 64 (0x10 + innerSz)) (0x1d0 - innerSz) ∗
            H ∗ SavedFrameV1 sp rb0 ∗ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs)
          hraw_len hregs2 hx21_2 hb_msg fun rb3 hregs3 hx21_3 => ?_)
      apply reaches_uninit_ptsTo (sp + 0x10#64) raw innerSz hraw_len (by sep_frame; exact Entails.rfl)
      have hm_1e0 : (ptsToUninit sp 0x10 ∗ ptsToUninit (sp + 0x10#64) innerSz ∗
          ptsToUninit (sp + BitVec.ofNat 64 (0x10 + innerSz)) (0x1d0 - innerSz)) = ptsToUninit sp 0x1e0 := by
        have h := (ptsToUninit_eq_chunks sp [0x10, innerSz, 0x1d0 - innerSz]
          (by simp only [List.sum_cons, List.sum_nil]; omega)).symm
        dsimp only [uninitChunks, List.sum_cons, List.sum_nil] at h
        simp only [Nat.add_zero, BitVec.add_zero, sepConj_emp] at h
        rw [show (0x10 + (innerSz + (0x1d0 - innerSz))) = 0x1e0 by omega] at h; exact h
      apply reaches_sep_replace (Entails.of_eq hm_1e0) (by sep_frame; exact Entails.rfl)
      refine Reaches.mono_pre (by dsimp only [sp]; sep_perm)
        (hcopy3_a8c rb3 raw
          (H ∗ SavedFrameV1 sp rb0 ∗ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs ∗ heap pa' sa')
          hraw_len hregs3 hx21_3 hb_msg fun rba8c hregsa8c hx21_a8c => ?_)
      exact Reaches.mono_pre (by dsimp only [sp]; sep_perm)
        (v1_install_a8c_tagged deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
          ih curM rest' raw H v' tagWord innerSz tailSz pa' sa' hsp0 hsp_b hb_msg hsz_le hraw_len
          hraw_rebuild (hwrap v') (by omega) (by omega) (by rw [hvec_ctor v']; omega)
          hregsa8c hx21_a8c hloop' hb')

end V1BranchCombinators

end LibsignalBinary.Proofs.Spqr.AutoProtoV1BranchEngine
