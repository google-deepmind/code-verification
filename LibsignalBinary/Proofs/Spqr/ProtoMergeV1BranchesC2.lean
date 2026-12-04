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
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame
import LibsignalBinary.Proofs.Spqr.ProtoMergeReloc
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Copy
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1DropLeaf

/-!
# SPQR v1.6.0 `V1State::merge` Tag 9 Branch Proof (`ProtoMergeV1BranchesC2`)

Proves `0-sorry` symbolic execution theorem `v1_branch_tag9` (`EkReceivedCt1Sampled`, `0x2ec`,
`184` B) inside `mergeV1StateAtom` for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeV1BranchesC2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  StackBelow Reaches ptsTo ptsToU64 ptsToUninit ptsToUninit_merge_step regsOwn
  sepConj_emp sepConj_assoc sepConj_mono_right sepExists_intro pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType RECURSION_LIMIT
  decodeVarint decodeKey mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (decodeVarint_length_lt decodeKey_length_lt
  mergeLoopBin protoPrefixStep_v1State_mergeField)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word
  ChunkedEkReceivedCt1SampledPBOwn V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeV1StateAtom mergeV1StateJtAtom
  ProstSubCursorOwn mergeMessage_suffix mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (veneerAt_of_all LoopBudget)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (err_ptr_ne_zero loop_ok_of_field)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (optEncMax v1InnerMaxVecLen v1MaxVecLen)
open LibsignalBinary.Proofs.Spqr.ProtoMergeReloc (relocatable_chunkedEkReceivedCt1Sampled)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec (V1Word0Spec v1StatePBOwn_peek_word0_spec
  chunkedERCS_mergeMessage_vec_le)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon LoopBudgetU
  loopU_step_not_canon sub_message_merge_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (chunkedERCSStepCanon v1StateStepCanon)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base (V1MergeDepsU drop_no_refund_u_ok trunc64
  SavedFrameV1 V1LoopRegs v1Regs_norm v1_sp_bounds split_v1_scratch
  v1Post V1IH v1_join_a8c_ok v1_join_a8c_err v1_sub_need_le v1_sub_need_le_u
  v1_sub_ok_loopU v1_sub_err_rem_u)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Copy (qChunk u64At stp128_split stp64_split
  ptsToQ ptsTo_eq_ptsToQ_u64 uninitChunks ptsToUninit_eq_chunks
  reaches_uninit_ptsTo reaches_uninit_u64 reaches_build_tagged_v1 reaches_default_ercs)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1DropLeaf (v1_drop_ercs_7ec)

/-! ## 1. Register, `WireType`, & Tag-9 Helpers -/

private theorem wt_setWidth_tr8 (wt : WireType) :
    (wt.toU32.setWidth 64).truncate 8 = wt.toU32.truncate 8 := by
  cases wt <;> rfl

private theorem reaches_fold_eq {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre A B R : SepProp} {post : BitVec 64 → SepProp}
    (heq : A = B) (hsplit : Pre ⊢ A ∗ R)
    (hk : Reaches onExit pc (B ∗ R) post) :
    Reaches onExit pc Pre post :=
  Reaches.mono_pre (Entails.trans hsplit (by rw [heq]; exact Entails.rfl)) hk

private theorem uninit_merge2 (sp o0 o1 : BitVec 64) (m n tot : Nat)
    (hm : m + n = tot := by rfl) (hlt : m + n ≤ 2 ^ 64 := by decide)
    (hoff : o0 + BitVec.ofNat 64 m = o1 := by rfl) :
    (ptsToUninit (sp + o0) m ∗ ptsToUninit (sp + o1) n) = ptsToUninit (sp + o0) tot := by
  subst hm hoff
  have h := ptsToUninit_merge_step (base := sp + o0) (m := m) (n := n) hlt
  rwa [BitVec.add_assoc] at h

private theorem uninit_merge3_sp (sp o1 o2 : BitVec 64) (a b c tot : Nat)
    (habc : (a + b) + c = tot := by rfl)
    (hlt1 : a + b ≤ 2 ^ 64 := by decide) (hlt2 : (a + b) + c ≤ 2 ^ 64 := by decide)
    (ho1 : BitVec.ofNat 64 a = o1 := by rfl) (ho2 : BitVec.ofNat 64 (a + b) = o2 := by rfl) :
    (ptsToUninit sp a ∗ ptsToUninit (sp + o1) b ∗ ptsToUninit (sp + o2) c) = ptsToUninit sp tot := by
  subst habc ho1 ho2
  rw [← sepConj_assoc, ptsToUninit_merge_step hlt1, ptsToUninit_merge_step hlt2]

private theorem uninit_merge3_off (sp o0 o1 o2 : BitVec 64) (a b c tot : Nat)
    (habc : (a + b) + c = tot := by rfl)
    (hlt1 : a + b ≤ 2 ^ 64 := by decide) (hlt2 : (a + b) + c ≤ 2 ^ 64 := by decide)
    (ho1 : o0 + BitVec.ofNat 64 a = o1 := by rfl)
    (ho2 : o0 + BitVec.ofNat 64 (a + b) = o2 := by rfl) :
    (ptsToUninit (sp + o0) a ∗ ptsToUninit (sp + o1) b ∗ ptsToUninit (sp + o2) c) =
      ptsToUninit (sp + o0) tot := by
  subst habc ho1 ho2
  have h1 := ptsToUninit_merge_step (base := sp + o0) (m := a) (n := b) hlt1
  have h2 := ptsToUninit_merge_step (base := sp + o0) (m := a + b) (n := c) hlt2
  rw [BitVec.add_assoc] at h1 h2
  rw [← sepConj_assoc, h1, h2]

private theorem v1Regs_step {rb0 rb rb' : MachineRegs} {pl : LinkPlacement}
    {msgPtr bufPtrPtr slicePtr : BitVec 64} {endLen : Nat}
    (h : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr endLen)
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

private theorem v1Regs_call {rb0 rb rb_call rb_ret rb' : MachineRegs} {pl : LinkPlacement}
    {msgPtr bufPtrPtr slicePtr : BitVec 64} {endLen : Nat}
    (h : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr endLen)
    (hcs : CalleeSavedPreserved rb_call rb_ret)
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

private theorem v1_mf_tag9 (curM : V1State) (wt_f : WireType) (rest : List (BitVec 8)) (d : Nat) :
    V1State.mergeField curM 9#32 wt_f rest d =
      (mergeMessage V1State.Chunked.EkReceivedCt1Sampled.mergeField wt_f
        (match curM.innerState with | some (.ekReceivedCt1Sampled v) => v | _ => default) rest d >>=
        fun (v', rest') => .ok ({ curM with innerState := some (.ekReceivedCt1Sampled v') }, rest')) := by
  unfold V1State.mergeField V1State.InnerState.merge
  simp only [show (9#32 ≥ 1#32 && 9#32 ≤ 11#32) = true from rfl,
    show (9#32 == 1#32) = false from rfl, show (9#32 == 2#32) = false from rfl,
    show (9#32 == 3#32) = false from rfl, show (9#32 == 4#32) = false from rfl,
    show (9#32 == 5#32) = false from rfl, show (9#32 == 6#32) = false from rfl,
    show (9#32 == 7#32) = false from rfl, show (9#32 == 8#32) = false from rfl,
    show (9#32 == 9#32) = true from rfl, Bool.false_eq_true, ↓reduceIte]
  have hb : ∀ (x x' : Except CryptoVerification.LibsignalSpqrV1.Proto.DecodeErr
      (V1State.Chunked.EkReceivedCt1Sampled × List (BitVec 8))), x = x' →
      ((x >>= fun v => Except.ok (some (.ekReceivedCt1Sampled v.1), v.2)) >>=
        fun (v : Option V1State.InnerState × List (BitVec 8)) =>
          Except.ok ({ innerState := v.1 : V1State }, v.2)) =
      (x' >>= fun (v', rest') =>
        Except.ok ({ curM with innerState := some (.ekReceivedCt1Sampled v') }, rest')) := by
    rintro (_ | ⟨_, _⟩) _ rfl <;> rfl
  exact hb _ _ rfl

private theorem v1_word0_tag9 {cur : Option V1State.InnerState} {w0 : BitVec 64}
    (hw0 : V1Word0Spec cur w0) :
    (∃ v0, cur = some (.ekReceivedCt1Sampled v0) ∧ w0 = 0x8000000000000008#64) ∨
    ((match cur with | some (.ekReceivedCt1Sampled v) => v | _ => default) = default ∧
     w0 ≠ 0x8000000000000008#64) := by
  rcases cur with _ | st
  · right; exact ⟨rfl, by rw [hw0]; decide⟩
  · cases st with
    | ekReceivedCt1Sampled v0 => left; exact ⟨v0, rfl, hw0⟩
    | ct1Sampled _ =>
      right; refine ⟨rfl, fun h => ?_⟩
      have hsle := hw0.2; rw [h] at hsle; revert hsle; decide
    | _ => right; exact ⟨rfl, by rw [hw0]; decide⟩

private theorem ptsTo_184_at (base o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 : BitVec 64)
    (raw : List (BitVec 8)) (h : raw.length = 184)
    (h1 : o0 + 0x10#64 = o1 := by rfl) (h2 : o0 + 0x20#64 = o2 := by rfl)
    (h3 : o0 + 0x30#64 = o3 := by rfl) (h4 : o0 + 0x40#64 = o4 := by rfl)
    (h5 : o0 + 0x50#64 = o5 := by rfl) (h6 : o0 + 0x60#64 = o6 := by rfl)
    (h7 : o0 + 0x70#64 = o7 := by rfl) (h8 : o0 + 0x80#64 = o8 := by rfl)
    (h9 : o0 + 0x90#64 = o9 := by rfl) (h10 : o0 + 0xa0#64 = o10 := by rfl)
    (h11 : o0 + 0xb0#64 = o11 := by rfl) :
    ptsTo (base + o0) .full raw =
      (ptsTo (base + o0) .full (leBytes128 (qChunk raw 0)) ∗
       ptsTo (base + o1) .full (leBytes128 (qChunk raw 1)) ∗
       ptsTo (base + o2) .full (leBytes128 (qChunk raw 2)) ∗
       ptsTo (base + o3) .full (leBytes128 (qChunk raw 3)) ∗
       ptsTo (base + o4) .full (leBytes128 (qChunk raw 4)) ∗
       ptsTo (base + o5) .full (leBytes128 (qChunk raw 5)) ∗
       ptsTo (base + o6) .full (leBytes128 (qChunk raw 6)) ∗
       ptsTo (base + o7) .full (leBytes128 (qChunk raw 7)) ∗
       ptsTo (base + o8) .full (leBytes128 (qChunk raw 8)) ∗
       ptsTo (base + o9) .full (leBytes128 (qChunk raw 9)) ∗
       ptsTo (base + o10) .full (leBytes128 (qChunk raw 10)) ∗
       ptsToU64 (base + o11) .full (u64At raw 176)) := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have hq := ptsTo_eq_ptsToQ_u64 (base + o0) raw 11 (by decide) h
  dsimp only [ptsToQ] at hq
  rw [show (0 + 1 : Nat) = 1 from rfl, show (1 + 1 : Nat) = 2 from rfl,
      show (2 + 1 : Nat) = 3 from rfl, show (3 + 1 : Nat) = 4 from rfl,
      show (4 + 1 : Nat) = 5 from rfl, show (5 + 1 : Nat) = 6 from rfl,
      show (6 + 1 : Nat) = 7 from rfl, show (7 + 1 : Nat) = 8 from rfl,
      show (8 + 1 : Nat) = 9 from rfl, show (9 + 1 : Nat) = 10 from rfl,
      show (16 * 0 : Nat) = 0 from rfl, show (16 * 1 : Nat) = 0x10 from rfl,
      show (16 * 2 : Nat) = 0x20 from rfl, show (16 * 3 : Nat) = 0x30 from rfl,
      show (16 * 4 : Nat) = 0x40 from rfl, show (16 * 5 : Nat) = 0x50 from rfl,
      show (16 * 6 : Nat) = 0x60 from rfl, show (16 * 7 : Nat) = 0x70 from rfl,
      show (16 * 8 : Nat) = 0x80 from rfl, show (16 * 9 : Nat) = 0x90 from rfl,
      show (16 * 10 : Nat) = 0xa0 from rfl, show (16 * 11 : Nat) = 0xb0 from rfl] at hq
  simpa only [BitVec.add_zero, BitVec.add_assoc, sepConj_emp, sepConj_assoc] using hq

/-! ## 2. Tag 9 (`EkReceivedCt1Sampled`, `0x2ec`, `184` B) -/

section BranchesC2

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : V1MergeDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : V1State) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

set_option linter.unusedSectionVars false in
private theorem v1_tag9_copy1 (deps : V1MergeDepsU onExit pl ctx mode heap block) {endLen : Nat} {rb0 rb : MachineRegs}
    (vOut : V1State.Chunked.EkReceivedCt1Sampled) (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hregs : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr endLen)
    (hk :
      let sp := rb0.sp - 0x330#64
      ∀ (raw : List (BitVec 8)) (Hv : SepProp) (rb7e8 : MachineRegs),
        raw.length = 184 →
        (∀ dst, dst.toNat + 184 ≤ 2 ^ 64 →
          (ptsTo dst .full raw ∗ Hv) ⊢ ChunkedEkReceivedCt1SampledPBOwn block dst .full vOut) →
        V1LoopRegs rb0 rb7e8 pl msgPtr bufPtrPtr slicePtr endLen →
        rb7e8.x0 = rb.x0 → rb7e8.x21 = rb.x0 →
        Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x7e8#64)
          (ctx ∗ regsOwn rb7e8 ∗
            ptsTo (sp + 0x10#64) .full raw ∗ ptsTo (sp + 0xf0#64) .full raw ∗ Hv ∗
            ptsToU64 (sp + 0x1a8#64) .full msgPtr ∗ ptsToUninit (sp + 0x1b0#64) 0x30 ∗ R)
          post) :
    let sp := rb0.sp - 0x330#64
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x7ac#64)
      (ctx ∗ regsOwn rb ∗
        ChunkedEkReceivedCt1SampledPBOwn block (sp + 0x10#64) .full vOut ∗
        ptsToUninit (sp + 0xf0#64) 0xf0 ∗ R)
      post := by
  intro sp
  dsimp only [sp]
  have _hcode := deps.h_code_v1
  have ⟨hsp_al, _, hb10, _, _, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  have hb10_b8 : ((rb0.sp - 0x330#64) + 0x10#64).toNat + 184 ≤ 2 ^ 64 := by omega
  sep_rw [relocatable_chunkedEkReceivedCt1Sampled block vOut ((rb0.sp - 0x330#64) + 0x10#64) hb10_b8]
  sym_open_inv as ⟨raw, Hv⟩
  have hraw_len : raw.length = 184 := ‹_›
  have hraw_rebuild : ∀ dst, dst.toNat + 184 ≤ 2 ^ 64 →
      (ptsTo dst .full raw ∗ Hv) ⊢ ChunkedEkReceivedCt1SampledPBOwn block dst .full vOut := ‹_›
  have hdst_split : ptsToUninit ((rb0.sp - 0x330#64) + 0xf0#64) 0xf0 =
      uninitChunks ((rb0.sp - 0x330#64) + 0xf0#64) [32, 32, 32, 32, 32, 16, 16, 0x30] 0 :=
    ptsToUninit_eq_chunks ((rb0.sp - 0x330#64) + 0xf0#64) [32, 32, 32, 32, 32, 16, 16, 0x30] (by decide)
  dsimp only [uninitChunks] at hdst_split
  simp only [BitVec.add_zero, BitVec.add_assoc, sepConj_emp] at hdst_split
  have hsrc_split := ptsTo_184_at (rb0.sp - 0x330#64) 0x10#64 0x20#64 0x30#64 0x40#64 0x50#64 0x60#64
    0x70#64 0x80#64 0x90#64 0xa0#64 0xb0#64 0xc0#64 raw hraw_len
  sep_rw [Entails.of_eq hsrc_split, Entails.of_eq hdst_split]
  conv in regsOwn _ => rw [v1Regs_norm hregs]
  sym_steps to 0x7e8; sym_bind_regs rb7e8
  have hs0 := stp128_split ((rb0.sp - 0x330#64) + 0xf0#64) (qChunk raw 0) (qChunk raw 1)
  have hs1 := stp128_split ((rb0.sp - 0x330#64) + 0x110#64) (qChunk raw 2) (qChunk raw 3)
  have hs2 := stp128_split ((rb0.sp - 0x330#64) + 0x130#64) (qChunk raw 4) (qChunk raw 5)
  have hs3 := stp128_split ((rb0.sp - 0x330#64) + 0x150#64) (qChunk raw 6) (qChunk raw 7)
  have hs4 := stp128_split ((rb0.sp - 0x330#64) + 0x170#64) (qChunk raw 8) (qChunk raw 9)
  have hs64 := stp64_split ((rb0.sp - 0x330#64) + 0x1a0#64) (u64At raw 176) msgPtr
  simp only [BitVec.add_assoc] at hs0 hs1 hs2 hs3 hs4 hs64
  sep_rw [Entails.of_eq hs0, Entails.of_eq hs1, Entails.of_eq hs2, Entails.of_eq hs3,
          Entails.of_eq hs4, Entails.of_eq hs64]
  have hdst_fold := (ptsTo_184_at (rb0.sp - 0x330#64) 0xf0#64 0x100#64 0x110#64 0x120#64 0x130#64 0x140#64
    0x150#64 0x160#64 0x170#64 0x180#64 0x190#64 0x1a0#64 raw hraw_len).symm
  apply reaches_fold_eq hsrc_split.symm (by sep_frame; exact Entails.rfl)
  apply reaches_fold_eq hdst_fold (by sep_frame; exact Entails.rfl)
  exact Reaches.mono_pre (by sep_perm)
    (hk raw Hv rb7e8 hraw_len hraw_rebuild (v1Regs_step hregs (rb' := rb7e8)) rfl rfl)

set_option linter.unusedSectionVars false in
private theorem v1_tag9_copy2 (deps : V1MergeDepsU onExit pl ctx mode heap block) {endLen : Nat} {rb0 rb : MachineRegs}
    (raw : List (BitVec 8)) (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hraw_len : raw.length = 184)
    (hregs : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr endLen) (hx21 : rb.x21 = 0#64)
    (hk :
      let sp := rb0.sp - 0x330#64
      ∀ rb_c84 : MachineRegs,
        V1LoopRegs rb0 rb_c84 pl msgPtr bufPtrPtr slicePtr endLen →
        rb_c84.x0 = msgPtr → rb_c84.x21 = 0#64 →
        Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0xc84#64)
          (ctx ∗ regsOwn rb_c84 ∗ ptsToUninit (sp + 0x10#64) 184 ∗
            ptsTo (sp + 0x1e0#64) .full raw ∗ ptsToUninit (sp + 0x298#64) 56 ∗ R)
          post) :
    let sp := rb0.sp - 0x330#64
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0xc48#64)
      (ctx ∗ regsOwn rb ∗
        ptsTo (sp + 0x10#64) .full raw ∗ ptsToUninit (sp + 0x1e0#64) 0xf0 ∗ R)
      post := by
  intro sp
  have _hcode := deps.h_code_v1
  have ⟨hsp_al, _, _, _, _, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  have hsrc_split := ptsTo_184_at sp 0x10#64 0x20#64 0x30#64 0x40#64 0x50#64 0x60#64
    0x70#64 0x80#64 0x90#64 0xa0#64 0xb0#64 0xc0#64 raw hraw_len
  have h1e0_split : ptsToUninit (sp + 0x1e0#64) 0xf0 =
      uninitChunks (sp + 0x1e0#64) [32, 32, 32, 32, 32, 16, 8, 56] 0 :=
    ptsToUninit_eq_chunks (sp + 0x1e0#64) [32, 32, 32, 32, 32, 16, 8, 56] (by decide)
  dsimp only [uninitChunks] at h1e0_split
  simp only [BitVec.add_zero, BitVec.add_assoc, sepConj_emp] at h1e0_split
  sep_rw [Entails.of_eq hsrc_split, Entails.of_eq h1e0_split]
  have hrb_eq : rb =
      { rb with
        sp := sp, x29 := sp + 0x2d0#64,
        x19 := bufPtrPtr, x20 := msgPtr, x21 := 0#64, x22 := 0x8000000000000000#64,
        x23 := vecNoneNicheWord, x24 := pl.atomAddr mergeV1StateJtAtom.id,
        x25 := sp + 0xf0#64, x26 := slicePtr,
        x27 := nicheMinus2Word, x28 := BitVec.ofNat 64 endLen } := by
    have hn := v1Regs_norm hregs; (conv_lhs => rw [hn]); cases rb; subst hx21; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0xc84; sym_bind_regs rbc84
  have hs0 := stp128_split (sp + 0x1e0#64) (qChunk raw 0) (qChunk raw 1)
  have hs1 := stp128_split (sp + 0x200#64) (qChunk raw 2) (qChunk raw 3)
  have hs2 := stp128_split (sp + 0x220#64) (qChunk raw 4) (qChunk raw 5)
  have hs3 := stp128_split (sp + 0x240#64) (qChunk raw 6) (qChunk raw 7)
  have hs4 := stp128_split (sp + 0x260#64) (qChunk raw 8) (qChunk raw 9)
  simp only [BitVec.add_assoc] at hs0 hs1 hs2 hs3 hs4
  sep_rw [Entails.of_eq hs0, Entails.of_eq hs1, Entails.of_eq hs2, Entails.of_eq hs3, Entails.of_eq hs4]
  have h1e0_fold := (ptsTo_184_at sp 0x1e0#64 0x1f0#64 0x200#64 0x210#64 0x220#64 0x230#64
    0x240#64 0x250#64 0x260#64 0x270#64 0x280#64 0x290#64 raw hraw_len).symm
  apply reaches_fold_eq hsrc_split.symm (by sep_frame; exact Entails.rfl)
  apply reaches_fold_eq h1e0_fold (by sep_frame; exact Entails.rfl)
  apply reaches_uninit_ptsTo (sp + 0x10#64) raw 184 hraw_len (by sep_frame; exact Entails.rfl)
  exact Reaches.mono_pre (by dsimp only [sp]; sep_perm)
    (hk rbc84 (v1Regs_step hregs (rb' := rbc84)) rfl rfl)

set_option maxHeartbeats 320000 in
private theorem v1_tag9_ok_install {rest0 : List (BitVec 8)} {len : BitVec 64}
    {rb0 rb : MachineRegs} {fuel : Nat}
    (ih : V1IH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : V1State) (v' : V1State.Chunked.EkReceivedCt1Sampled)
    (rest' raw : List (BitVec 8)) (Hv : SepProp) (pa' sa' : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hfuel : rest'.length - (rest0.length - len.toNat) ≤ fuel)
    (hcur_le : rest'.length ≤ rest0.length)
    (hvec_le : v1MaxVecLen { curM with innerState := some (.ekReceivedCt1Sampled v') } + rest'.length ≤
      deps.codec.maxVecCap)
    (hraw_len : raw.length = 184)
    (hraw_rebuild : ∀ dst, dst.toNat + 184 ≤ 2 ^ 64 →
      (ptsTo dst .full raw ∗ Hv) ⊢ ChunkedEkReceivedCt1SampledPBOwn block dst .full v')
    (hregs : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat))
    (hx21 : rb.x21 = 0#64)
    (hloop : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (rest'.length - (rest0.length - len.toNat))
        { curM with innerState := some (.ekReceivedCt1Sampled v') } rest' (rest0.length - len.toNat) 99)
    (hb : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 ()
      { curM with innerState := some (.ekReceivedCt1Sampled v') } rest' (rest0.length - len.toNat) 99 pa' sa') :
    let sp := rb0.sp - 0x330#64
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0xc48#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0x10 ∗ ptsTo (sp + 0x10#64) .full raw ∗ ptsToUninit (sp + 0xc8#64) 40 ∗
        ptsToUninit (sp + 0xf0#64) 0xf0 ∗ ptsToUninit (sp + 0x1e0#64) 0xf0 ∗
        Hv ∗ SavedFrameV1 sp rb0 ∗ V1StatePBOwn block msgPtr .full curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs ∗ heap pa' sa')
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  intro sp
  refine Reaches.mono_pre (sepConj_mono_right ctx (by dsimp only [sp]; sep_frame; exact Entails.rfl))
    (v1_tag9_copy2 msgPtr bufPtrPtr slicePtr deps raw _ _ hsp0 hsp_b hraw_len hregs hx21
      fun rbc84 hregsc84 hx0_c84 hx21_c84 => ?_)
  have _hcode := deps.h_code_v1
  have hvc84 := veneerAt_of_all deps.h_ven_v1 (off := 0xc84)
  have hstk := deps.calleeStackU_bounds
  have ⟨hsp_al, _, _, _, _, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  have hneed_drop : deps.dropInnerStack ≤ deps.calleeStackU := hstk.2.1
  sep_rw [v1StatePBOwn_peek_word0_spec block msgPtr curM]
  sym_open_inv as ⟨w_m, Rest_m⟩
  have hb_msg : msgPtr.toNat + 0xe0 ≤ 2 ^ 64 := ‹_›
  have hre_m : (ptsToU64 msgPtr .full w_m ∗ Rest_m) ⊢ V1StatePBOwn block msgPtr .full curM := ‹_›
  sep_rw [hre_m]
  have hrb_eq : rbc84 =
      { rbc84 with
        sp := rb0.sp - 0x330#64, x0 := msgPtr, x29 := (rb0.sp - 0x330#64) + 0x2d0#64,
        x19 := bufPtrPtr, x20 := msgPtr, x21 := 0#64, x22 := 0x8000000000000000#64,
        x23 := vecNoneNicheWord, x24 := pl.atomAddr mergeV1StateJtAtom.id,
        x25 := (rb0.sp - 0x330#64) + 0xf0#64, x26 := slicePtr,
        x27 := nicheMinus2Word, x28 := BitVec.ofNat 64 (rest0.length - len.toNat) } := by
    have hn := v1Regs_norm hregsc84; (conv_lhs => rw [hn]); cases rbc84; subst hx0_c84 hx21_c84; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_call (drop_no_refund_u_ok deps.codec (deps.drop_opt_inner_ok msgPtr curM pa' sa'))
  have h1e0_q := ptsTo_184_at (rb0.sp - 0x330#64) 0x1e0#64 0x1f0#64 0x200#64 0x210#64 0x220#64 0x230#64
    0x240#64 0x250#64 0x260#64 0x270#64 0x280#64 0x290#64 raw hraw_len
  have hmsg_split : ptsToUninit msgPtr 0xe0 =
      uninitChunks msgPtr [8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8, 32] 0 :=
    ptsToUninit_eq_chunks msgPtr [8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8, 32] (by decide)
  dsimp only [uninitChunks] at hmsg_split
  simp only [BitVec.add_zero, sepConj_emp] at hmsg_split
  sep_rw [Entails.of_eq h1e0_q, Entails.of_eq hmsg_split]
  sym_steps to 0xa8c; sym_bind_regs rba8c
  have hmsg_fold := (ptsTo_184_at msgPtr 0x8#64 0x18#64 0x28#64 0x38#64 0x48#64 0x58#64
    0x68#64 0x78#64 0x88#64 0x98#64 0xa8#64 0xb8#64 raw hraw_len).symm
  apply reaches_fold_eq h1e0_q.symm (by sep_frame; exact Entails.rfl)
  apply reaches_fold_eq hmsg_fold (by sep_frame; exact Entails.rfl)
  have hb_msg8 : (msgPtr + 8#64).toNat + 184 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  sep_rw [hraw_rebuild (msgPtr + 8#64) hb_msg8]
  apply reaches_uninit_ptsTo ((rb0.sp - 0x330#64) + 0x1e0#64) raw 184 hraw_len (by sep_frame; exact Entails.rfl)
  apply reaches_fold_eq (uninit_merge2 (rb0.sp - 0x330#64) 0x10#64 0xc8#64 184 40 0xe0)
    (by sep_frame; exact Entails.rfl)
  apply reaches_fold_eq (uninit_merge2 (rb0.sp - 0x330#64) 0x1e0#64 0x298#64 184 56 0xf0)
    (by sep_frame; exact Entails.rfl)
  apply reaches_fold_eq (split_v1_scratch (rb0.sp - 0x330#64)).symm (by sep_frame; exact Entails.rfl)
  let nextM : V1State := { curM with innerState := some (.ekReceivedCt1Sampled v') }
  apply reaches_build_tagged_v1 block msgPtr 0x8000000000000008#64 0xb8 32 nextM hb_msg
    (P := ChunkedEkReceivedCt1SampledPBOwn block (msgPtr + 8#64) .full v')
    (by dsimp only [V1StatePBOwn, nextM]; exact Entails.rfl)
    (by show _ ⊢ ptsToUninit (msgPtr + 0xc0#64) 32 ∗ _; sep_frame; exact Entails.rfl)
  exact Reaches.mono_pre (by sep_perm)
    (v1_join_a8c_ok deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ih
      nextM rest' pa' sa' rba8c hsp0 hsp_b hfuel hcur_le hvec_le
      (v1Regs_call hregsc84 hcs (rb' := rba8c)) rfl hloop hb)

private theorem v1_tag9_mismatch {rest0 : List (BitVec 8)} {len : BitVec 64}
    {rb0 rb : MachineRegs} {fuel : Nat}
    (ih : V1IH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (curM : V1State) (cur rest : List (BitVec 8)) (wt_f : WireType)
    (curPhys curSlots : Nat)
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1)
    (hcur_le : cur.length ≤ rest0.length)
    (hvec_cur : v1MaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hgt : rest0.length - len.toNat < cur.length)
    (hdk : decodeKey cur = .ok ((9#32, wt_f), rest))
    (hdef : (match curM.innerState with | some (.ekReceivedCt1Sampled v) => v | _ => default) = default)
    (hregs : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat))
    (hx0 : rb.x0 = wt_f.toU32.setWidth 64)
    (hloop : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 99)
    (hb : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 () curM cur
      (rest0.length - len.toNat) 99 curPhys curSlots) :
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x798#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
        ptsToUninit (rb0.sp - 0x330#64) 0x2d0 ∗ SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗
        V1StatePBOwn block msgPtr .full curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have _hcode := deps.h_code_v1
  have hv7a8 := veneerAt_of_all deps.h_ven_v1 (off := 0x7a8)
  have hstk := deps.calleeStackU_bounds
  have ⟨hsp_al, _, hb10, _, _, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  let sp := rb0.sp - 0x330#64
  have hlt_dk := decodeKey_length_lt hdk
  have hlt_dv0 := decodeVarint_length_lt hdv0
  have hmw_lt := deps.codec.h_maxWireLen_lt
  have hrest_max : rest.length ≤ deps.codec.maxWireLen := by omega
  have hrest_lt62 : rest.length < 2 ^ 62 := by omega
  have hdef_vec : optEncMax (default : V1State.Chunked.EkReceivedCt1Sampled).sendingCt1 + rest.length ≤
      deps.codec.maxVecCap := by change 0 + rest.length ≤ deps.codec.maxVecCap; omega
  have hmf_def : ∀ d, V1State.mergeField curM 9#32 wt_f rest d =
      (mergeMessage V1State.Chunked.EkReceivedCt1Sampled.mergeField wt_f default rest d >>=
        fun (v', rest') => .ok ({ curM with innerState := some (.ekReceivedCt1Sampled v') }, rest')) := by
    intro d; rw [v1_mf_tag9, hdef]
  have ⟨hp_need, hs_need, hsub_can, hcan_eq⟩ := v1_sub_need_le_u deps msg bs physAvail slotsAvail
    chunkedERCSStepCanon hgt hdk hmf_def
    (fun _ f' p s hsc => by
      simp only [v1StateStepCanon,
        show (9#32 == 1#32) = false from rfl, show (9#32 == 2#32) = false from rfl, show (9#32 == 3#32) = false from rfl, show (9#32 == 4#32) = false from rfl, show (9#32 == 5#32) = false from rfl, show (9#32 == 6#32) = false from rfl, show (9#32 == 7#32) = false from rfl, show (9#32 == 8#32) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hsc
      split at hsc
      · cases hsc
      · rcases hmc : mergeMsgCanon V1State.Chunked.EkReceivedCt1Sampled.mergeField chunkedERCSStepCanon wt_f () default rest 99 with _ | ⟨rf, p0, s0⟩
        · simp [hmc] at hsc
        · rw [hmc] at hsc; simp only [Option.some.injEq, Prod.mk.injEq] at hsc
          rcases hsc with ⟨_, rfl, rfl⟩; exact ⟨rfl, rf, rfl⟩)
    hb
  have hneed_lvl : deps.codec.stackNeedU 2 5600 ≤ deps.calleeStackU := hstk.1
  have h10_chunks : ptsToUninit (sp + 0x10#64) 0xe0 =
      uninitChunks (sp + 0x10#64) [8, 120, 8, 48, 40] 0 :=
    ptsToUninit_eq_chunks (sp + 0x10#64) [8, 120, 8, 48, 40] (by decide)
  dsimp only [uninitChunks] at h10_chunks
  simp only [BitVec.add_zero, BitVec.add_assoc, sepConj_emp] at h10_chunks
  change Reaches onExit _ (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
    ptsToUninit sp 0x2d0 ∗ SavedFrameV1 sp rb0 ∗ V1StatePBOwn block msgPtr .full curM ∗
    ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) _
  sep_rw [Entails.of_eq (split_v1_scratch sp), Entails.of_eq h10_chunks]
  have hrb_eq : rb =
      { rb with
        sp := sp, x0 := wt_f.toU32.setWidth 64, x29 := sp + 0x2d0#64,
        x19 := bufPtrPtr, x20 := msgPtr, x22 := 0x8000000000000000#64,
        x23 := vecNoneNicheWord, x24 := pl.atomAddr mergeV1StateJtAtom.id,
        x25 := sp + 0xf0#64, x26 := slicePtr,
        x27 := nicheMinus2Word, x28 := BitVec.ofNat 64 (rest0.length - len.toNat) } := by
    have hn := v1Regs_norm hregs; (conv_lhs => rw [hn]); cases rb; subst hx0; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x7a8
  apply reaches_default_ercs block (sp + 0x10#64) (by dsimp only [sp] at hb10 ⊢; omega)
    (by simp only [BitVec.add_assoc]; sep_frame; exact Entails.rfl)
  have htr8 := wt_setWidth_tr8 wt_f
  have hrec : (99 : Nat) ≤ RECURSION_LIMIT := by decide
  sym_call (sub_message_merge_u_ok (deps.merge_ercs_ok wt_f (sp + 0x10#64) bufPtrPtr slicePtr
    (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq default rest curPhys curSlots
    hrest_max hdef_vec hsub_can))
  rcases hsub : mergeMessage V1State.Chunked.EkReceivedCt1Sampled.mergeField wt_f default rest 99 with
      esub | ⟨v', rest'⟩
  · dsimp only; sym_open_inv as ⟨ercsErr, pa', sa', hpa_sub, hsa_sub⟩
    obtain ⟨hlin, e, hmm, hp_step, hs_step, hpa', hsa'⟩ :=
      v1_sub_err_rem_u deps msg bs physAvail slotsAvail hdv0 hlen_le hgt hdk (hmf_def 99)
        hsub hloop hb hpa_sub hsa_sub
    subst hlin
    refine Reaches.mono_pre (sepConj_mono_right ctx (by dsimp only [sp]; sep_frame; exact Entails.rfl))
      (v1_tag9_copy1 msgPtr bufPtrPtr slicePtr deps ercsErr _ _ hsp0 hsp_b (v1Regs_call hregs hcs)
        fun raw Hv rb7e8 hraw_len hraw_rebuild hregs7e8 hx0_7e8 hx21_7e8 => ?_)
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 3)]
    sym_open_inv
    have hne : rb_ret.x0 ≠ 0#64 := ‹_›
    have hx0_e : rb7e8.x0 = rb_ret.x0 := hx0_7e8
    have hx21_e : rb7e8.x21 = rb_ret.x0 := hx21_7e8
    have hrb7e8_eq : rb7e8 =
        { rb7e8 with sp := sp, x0 := rb_ret.x0, x21 := rb_ret.x0, x25 := sp + 0xf0#64 } := by
      have hs := hregs7e8.1; have h25 := hregs7e8.2.2.2.2.2.2.2.1
      cases rb7e8; dsimp only [sp] at hs h25 hx0_e hx21_e ⊢
      subst hs h25 hx0_e hx21_e; rfl
    conv in regsOwn _ => rw [hrb7e8_eq]
    sym_branch hcbz
    · exfalso; exact hne (eq_of_beq hcbz)
    · sym_bind_regs rb7ec
      have hbf0 : (sp + 0xf0#64).toNat + 184 ≤ 2 ^ 64 := by
        have ⟨_, _, _, _, hbf, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
        dsimp only [sp] at hbf ⊢; omega
      sep_rw [hraw_rebuild (sp + 0xf0#64) hbf0]
      apply reaches_uninit_ptsTo (sp + 0x10#64) raw 184 hraw_len (by sep_frame; exact Entails.rfl)
      apply reaches_fold_eq (uninit_merge3_sp sp 0x10#64 0xc8#64 0x10 184 40 0xf0)
        (by sep_frame; exact Entails.rfl)
      apply reaches_fold_eq (uninit_merge2 sp 0x1b0#64 0x1e0#64 0x30 0xf0 0x120)
        (by sep_frame; exact Entails.rfl)
      exact Reaches.mono_pre (by dsimp only [rb7ec, sp]; sep_perm)
        (v1_drop_ercs_7ec deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
          curM ercsErr pa' sa' e rb0 rb7ec hmm hsp0 hsp_b rfl rfl
          (hregs7e8.2.2.2.2.2.2.2.2.2.2.2.of_step rb7ec) hp_step hs_step hpa' hsa')
  · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩
    refine Reaches.mono_pre (sepConj_mono_right ctx (by dsimp only [sp]; sep_frame; exact Entails.rfl))
      (v1_tag9_copy1 msgPtr bufPtrPtr slicePtr deps v' _ _ hsp0 hsp_b (v1Regs_call hregs hcs)
        fun raw Hv rb7e8 hraw_len hraw_rebuild hregs7e8 hx0_7e8 hx21_7e8 => ?_)
    have hx0_z : rb7e8.x0 = 0#64 := hx0_7e8.trans hx0_ok
    have hx21_z : rb7e8.x21 = 0#64 := hx21_7e8.trans hx0_ok
    have hrb7e8_eq : rb7e8 =
        { rb7e8 with
          sp := sp, x0 := 0#64, x29 := sp + 0x2d0#64,
          x19 := bufPtrPtr, x20 := msgPtr, x21 := 0#64, x22 := 0x8000000000000000#64,
          x23 := vecNoneNicheWord, x24 := pl.atomAddr mergeV1StateJtAtom.id,
          x25 := sp + 0xf0#64, x26 := slicePtr,
          x27 := nicheMinus2Word, x28 := BitVec.ofNat 64 (rest0.length - len.toNat) } := by
      have hn := v1Regs_norm hregs7e8; (conv_lhs => rw [hn]); cases rb7e8; subst hx0_z hx21_z; rfl
    conv in regsOwn _ => rw [hrb7e8_eq]
    sym_branch hcbz
    sym_bind_regs rbc48
    apply reaches_uninit_ptsTo (sp + 0xf0#64) raw 184 hraw_len (by sep_frame; exact Entails.rfl)
    apply reaches_uninit_u64 (sp + 0x1a8#64) msgPtr (by sep_frame; exact Entails.rfl)
    apply reaches_fold_eq (uninit_merge3_off sp 0xf0#64 0x1a8#64 0x1b0#64 184 8 0x30 0xf0)
      (by sep_frame; exact Entails.rfl)
    have ⟨hlt_s, _⟩ := mergeMessage_suffix hsub
    have hvec_next : v1MaxVecLen { curM with innerState := some (.ekReceivedCt1Sampled v') } + rest'.length ≤
        deps.codec.maxVecCap := by
      have hv := chunkedERCS_mergeMessage_vec_le hsub
      dsimp only [v1MaxVecLen, v1InnerMaxVecLen] at hv ⊢
      change optEncMax v'.sendingCt1 + rest'.length ≤ 0 + rest.length at hv; omega
    obtain ⟨hloop', hb'⟩ := v1_sub_ok_loopU deps msg bs physAvail slotsAvail
      hgt hdk (hmf_def 99) hsub hcan_eq hpa_sub hsa_sub hloop hb
    exact Reaches.mono_pre (by dsimp only [sp]; sep_perm)
      (v1_tag9_ok_install deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ih
        curM v' rest' raw Hv pa' sa' hsp0 hsp_b (by omega) (by omega) hvec_next hraw_len hraw_rebuild
        (v1Regs_step hregs7e8 (rb' := rbc48)) rfl hloop' hb')

theorem v1_branch_tag9 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} {fuel : Nat}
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
    (hdk : decodeKey cur = .ok ((9#32, wt_f), rest))
    (hregs : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat))
    (hx0 : rb.x0 = wt_f.toU32.setWidth 64)
    (hw0 : V1Word0Spec curM.innerState rb.x9)
    (hloop : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 99)
    (hb : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 () curM cur
      (rest0.length - len.toNat) 99 curPhys curSlots) :
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x2ec#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
        ptsToUninit (rb0.sp - 0x330#64) 0x2d0 ∗ SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗
        V1StatePBOwn block msgPtr .full curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have _hcode := deps.h_code_v1
  have hv310 := veneerAt_of_all deps.h_ven_v1 (off := 0x310)
  have hstk := deps.calleeStackU_bounds
  have ⟨hsp_al, _, _, _, _, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  rcases v1_word0_tag9 hw0 with ⟨v0, hin, hx9⟩ | ⟨hdef, hne⟩
  · have hlin : mode = .linear := loopU_step_not_canon hgt hdk
      (by simp [v1StateStepCanon, hin]) hb
    subst hlin
    have ⟨hbp, hbs⟩ := hb
    have hlt_dk := decodeKey_length_lt hdk
    have hlt_dv0 := decodeVarint_length_lt hdv0
    have hmw_lt := deps.codec.h_maxWireLen_lt
    have hrest_max : rest.length ≤ deps.codec.maxWireLen := by omega
    have hrest_lt62 : rest.length < 2 ^ 62 := by omega
    have hv0_vec : optEncMax v0.sendingCt1 + rest.length ≤ deps.codec.maxVecCap := by
      dsimp only [v1MaxVecLen] at hvec_cur; rw [hin] at hvec_cur
      dsimp only [v1InnerMaxVecLen] at hvec_cur; omega
    have hmf_v0 : ∀ d, V1State.mergeField curM 9#32 wt_f rest d =
        (mergeMessage V1State.Chunked.EkReceivedCt1Sampled.mergeField wt_f v0 rest d >>=
          fun (v', rest') => .ok ({ curM with innerState := some (.ekReceivedCt1Sampled v') }, rest')) := by
      intro d; rw [v1_mf_tag9, hin]
    have hp_need := v1_sub_need_le msg bs hgt hdk hmf_v0 hbp
    have hs_need := v1_sub_need_le msg bs hgt hdk hmf_v0 hbs
    have hneed_lvl : deps.codec.stackNeedU 2 5600 ≤ deps.calleeStackU := hstk.1
    dsimp only [V1StatePBOwn]; rw [hin]; dsimp only
    sym_open_inv as ⟨tail⟩
    have hb_msg : msgPtr.toNat + 0xe0 ≤ 2 ^ 64 := ‹_›
    have htail : tail.length = 32 := ‹_›
    have hrb_eq : rb =
        { rb with
          sp := rb0.sp - 0x330#64, x0 := wt_f.toU32.setWidth 64, x9 := 0x8000000000000008#64,
          x29 := (rb0.sp - 0x330#64) + 0x2d0#64,
          x19 := bufPtrPtr, x20 := msgPtr, x22 := 0x8000000000000000#64,
          x23 := vecNoneNicheWord, x24 := pl.atomAddr mergeV1StateJtAtom.id,
          x25 := (rb0.sp - 0x330#64) + 0xf0#64, x26 := slicePtr,
          x27 := nicheMinus2Word, x28 := BitVec.ofNat 64 (rest0.length - len.toNat) } := by
      have hn := v1Regs_norm hregs; (conv_lhs => rw [hn]); cases rb; subst hx0 hx9; rfl
    conv in regsOwn _ => rw [hrb_eq]
    sym_steps to 0x310
    have htr8 := wt_setWidth_tr8 wt_f
    have hrec : (99 : Nat) ≤ RECURSION_LIMIT := by decide
    sym_call (sub_message_merge_u_ok (deps.merge_ercs_ok wt_f (msgPtr + 8#64) bufPtrPtr slicePtr
      (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq v0 rest curPhys curSlots
      hrest_max hv0_vec (fun h => nomatch h)))
    rcases hsub : mergeMessage V1State.Chunked.EkReceivedCt1Sampled.mergeField wt_f v0 rest 99 with
        esub | ⟨v', rest'⟩
    · dsimp only; sym_open_inv as ⟨ercsErr, pa', sa', hpa_sub, hsa_sub⟩
      sym_steps to 0xa8c; sym_bind_regs rba8c
      have ⟨_, e, hmm, hp_step, hs_step, hpa', hsa'⟩ :=
        v1_sub_err_rem_u deps msg bs physAvail slotsAvail hdv0 hlen_le hgt hdk (hmf_v0 99)
          hsub hloop ⟨hbp, hbs⟩ hpa_sub hsa_sub
      let mErr : V1State := { curM with innerState := some (.ekReceivedCt1Sampled ercsErr) }
      have hwrap : (ptsToU64 msgPtr .full 0x8000000000000008#64 ∗
          ChunkedEkReceivedCt1SampledPBOwn block (msgPtr + 8#64) .full ercsErr ∗
          ptsTo (msgPtr + 0xc0#64) .full tail) ⊢ V1StatePBOwn block msgPtr .full mErr := by
        dsimp only [V1StatePBOwn, mErr]
        refine Entails.trans ?_ (sepExists_intro _ tail)
        exact pure_sepConj_intro_left ⟨hb_msg, htail⟩ Entails.rfl
      sep_rw [hwrap]
      exact Reaches.mono_pre (by dsimp only [rba8c]; sep_perm)
        (v1_join_a8c_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
          mErr pa' sa' e rb0 rba8c hmm hsp0 hsp_b rfl
          (hregs.2.2.2.2.2.2.2.2.2.2.2.of_sym_call rba8c hcs) hp_step hs_step hpa' hsa')
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩
      sym_steps to 0xa8c; sym_bind_regs rba8c
      have ⟨hlt_s, _⟩ := mergeMessage_suffix hsub
      let nextM : V1State := { curM with innerState := some (.ekReceivedCt1Sampled v') }
      have hvec_next : v1MaxVecLen nextM + rest'.length ≤ deps.codec.maxVecCap := by
        have hv := chunkedERCS_mergeMessage_vec_le hsub
        dsimp only [v1MaxVecLen, v1InnerMaxVecLen, nextM] at hv ⊢; omega
      have hmf_ok : V1State.mergeField curM 9#32 wt_f rest 99 = .ok (nextM, rest') := by
        rw [hmf_v0 99, hsub]; rfl
      have hcostP : mergePhysNeed V1State.Chunked.EkReceivedCt1Sampled.mergeField
          deps.codec.stepPhys deps.codec.errPhys 3 wt_f v0 rest 99 ≤
          deps.codec.stepPhys * (cur.length - rest'.length) := by
        unfold mergePhysNeed; rw [hsub]; exact Nat.mul_le_mul_left _ (by omega)
      have hcostS : mergeSlotsNeed V1State.Chunked.EkReceivedCt1Sampled.mergeField
          deps.codec.stepSlots deps.codec.errSlots 3 wt_f v0 rest 99 ≤
          deps.codec.stepSlots * (cur.length - rest'.length) := by
        unfold mergeSlotsNeed mergePhysNeed; rw [hsub]; exact Nat.mul_le_mul_left _ (by omega)
      have ⟨hloop', hbp', hbs'⟩ := loop_ok_of_field protoPrefixStep_v1State_mergeField
        hgt hdk hmf_ok hcostP hpa_sub hcostS hsa_sub hloop hbp hbs
      have hwrap : (ptsToU64 msgPtr .full 0x8000000000000008#64 ∗
          ChunkedEkReceivedCt1SampledPBOwn block (msgPtr + 8#64) .full v' ∗
          ptsTo (msgPtr + 0xc0#64) .full tail) ⊢ V1StatePBOwn block msgPtr .full nextM := by
        dsimp only [V1StatePBOwn, nextM]
        refine Entails.trans ?_ (sepExists_intro _ tail)
        exact pure_sepConj_intro_left ⟨hb_msg, htail⟩ Entails.rfl
      sep_rw [hwrap]
      exact Reaches.mono_pre (by sep_perm)
        (v1_join_a8c_ok deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ih
          nextM rest' pa' sa' rba8c hsp0 hsp_b (by omega) (by omega) hvec_next
          (v1Regs_call hregs hcs (rb' := rba8c)) hx0_ok hloop' ⟨hbp', hbs'⟩)
  · let x9Save := rb.x9
    have hrb_eq : rb =
        { rb with
          sp := rb0.sp - 0x330#64, x0 := wt_f.toU32.setWidth 64, x9 := x9Save,
          x29 := (rb0.sp - 0x330#64) + 0x2d0#64,
          x19 := bufPtrPtr, x20 := msgPtr, x22 := 0x8000000000000000#64,
          x23 := vecNoneNicheWord, x24 := pl.atomAddr mergeV1StateJtAtom.id,
          x25 := (rb0.sp - 0x330#64) + 0xf0#64, x26 := slicePtr,
          x27 := nicheMinus2Word, x28 := BitVec.ofNat 64 (rest0.length - len.toNat) } := by
      have hn := v1Regs_norm hregs; (conv_lhs => rw [hn]); cases rb; subst hx0; rfl
    conv in regsOwn _ => rw [hrb_eq]
    sym_steps to 0x2f0; sym_branch hcmn
    · sym_bind_regs rb798
      exact v1_tag9_mismatch deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        ih curM cur rest wt_f curPhys curSlots hdv0 hlen_le hsp0 hsp_b hbs_max hfuel hcur_le
        hvec_cur hgt hdk hdef (v1Regs_step hregs (rb' := rb798)) rfl hloop hb
    · sym_steps to 0x304; sym_branch hcmp
      · sym_bind_regs rb798
        exact v1_tag9_mismatch deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
          ih curM cur rest wt_f curPhys curSlots hdv0 hlen_le hsp0 hsp_b hbs_max hfuel hcur_le
          hvec_cur hgt hdk hdef (v1Regs_step hregs (rb' := rb798)) rfl hloop hb
      · exfalso; simp at hcmp; exact hne hcmp

end BranchesC2

end LibsignalBinary.Proofs.Spqr.ProtoMergeV1BranchesC2
