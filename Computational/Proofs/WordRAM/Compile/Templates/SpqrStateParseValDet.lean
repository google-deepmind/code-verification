/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesIte
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrCore
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac

/-!
# Macro-free SPQR State Parser Value Dispatcher `DetB` (`SpqrStateParseValDet`, lane L1e)

Untrusted. Proves `valDisp_det` for the 402-instruction value/submessage dispatch tree `valDisp oV`
(`mode ∈ 1 .. 8`, including `enterSubDisp` for `mode = 3` across all `target ∈ 1 .. 13`), together
with pure bridge lemmas connecting `spqrValRamOut` to `spqrFinishVal` and `spqrPopAll`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseValDet

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond
  Fits wordsFor)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll
  execs_cons execs_nil execs_queries)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (det_param DetB.len_eq)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (blob_facts)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length fits_64)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes (SliceRef setSlot clearRange
  SpqrMState spqrMFail spqrEnterSub spqrFinishVal spqrMStep SliceChain)
open Computational.Proofs.WordRAM.Compile.Templates.SignalMsgParse (rW rMask rPtr rBuf rRem
  rEnd rPos rDepth rMode rAcc rShift t1 t2 t3 det_mono_len ite_true_det1 ite_false_detP
  SmBufSync SmRegKeep smSync_det smBufSync_of_eq)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse (KeyTableAt KeyTableAt_upd
  MsgStkMem MsgStkMem_upd MsgStkMem_vt_irrel SliceChain_mono_hi SliceChain_upd_out SpqrCoreInv
  SpqrMInv SpqrV1MemRel SpqrV1MemRel_upd_nonV1 ValidMsgTiers ValidParent c0_rMode c106_t2 c1_t1
  c232_t2 c350_t3 c361_t2 c361_t2_length ctxTier ctxTier_le_four encCtx encMT encMTMode3
  enterKind1 enterKind1Init enterKind1Ite enterKind1Pre enterKind1or2 enterKind2 enterKind2Init
  enterKind2Ite enterKind2Pre enterKind3 enterKind8 enterKind8Ge enterKind8Ite enterKind8Lt
  enterKind8Pre enterKindDir enterKindGe8 enterKindLt7 enterKindNot3 enterKindTree enterOneFlag
  enterRowLoadMeta enterRowLoadMeta_length enterRowOk enterRowPushCode enterRowPushIte
  enterRowPushIte_length enterRowSub enterSub10Ok enterSub10Push enterSub10PushIte
  enterSub10PushIte_length enterSub10Tail enterSub5Ok enterSub5Push enterSub5PushIte
  enterSub5PushIte_length enterSub5Tail enterSub7Disp enterSub7FlipCode enterSub7FlipIte
  enterSub7Ok enterSub7Push enterSub7PushIte enterSub7PushIte_length enterSub7VtPre
  enterSub7VtPre_length isV1ScalarSlot mode8Disp mode8OkBlock mode8WriteCode mode8WriteCode_length
  rowFlagSlot rowMeta126 rowOf rowOf_le_twenty rowOf_lt_seven skipBytesAdvSync skipBytesTail
  spqrAuthInv spqrFailCode spqrFailCode_length spqrFusedInv spqrMInv_curEnd_le
  spqrMInv_msgDepth_le spqrMStep_authInv spqrMStep_preserves spqrMStep_targetCtxInv
  spqrMStep_ucSliceInv spqrPopAll spqrTargetCtxInv spqrUcSliceInv subPosPre val103orU64
  val103to107 val103to218 val103to231 val233to361Ok valBoolClamp valBoolClamp_length valBoolCode
  valBoolStore valDisp valGe232 valGe232Ok valGe250Choose valGe250Choose_length valGe250Ok
  valLt232 valLt400 valSliceDirect valSliceDirectPre valSliceLinkCode valSliceStampIte
  valSliceStampTail valSliceWrite valU32Code valU32Direct valU32DirectPre valU32KindIte
  valU32LinkCode valU32MaskPre valU32StampIte valU32StampTail valU64Disp valU64Hi valU64_12
  valU64_15 valU64_83 validMsgTiers_len)

/-! ## 1. Step bound `valDispStepBound`, RAM post-state `spqrValRamOut`, and pure bridges -/

/-- Exact worst-case step bound of `valDisp` on `(val, s)`. -/
@[expose] def valDispStepBound (val : Nat) (s : SpqrMState) : Nat :=
  let p1 := s.pos + 1
  if s.mode = 1 then 20
  else if s.mode = 2 then
    if s.curEnd - p1 < val then 22 else if val = 0 then 18 else 34
  else if s.mode = 3 then
    if s.curEnd - p1 < val then 26
    else if s.target = 5 then (if val = 0 then 21 else 28)
    else if s.target = 6 then
      if s.slots 19 < 4 then (if val = 0 then 34 else 40) else (if val = 0 then 31 else 37)
    else if s.target = 7 then (if val = 0 then 28 else 37)
    else if s.target = 10 then (if val = 0 then 21 else 34)
    else if s.target = 11 then (if val = 0 then 33 else 39)
    else if s.target = 12 then (if val = 0 then 32 else 38)
    else if s.target = 13 then (if val = 0 then 21 else 27)
    else (if val = 0 then 24 else 30)
  else if s.mode = 4 then 32
  else if s.mode = 5 then 34
  else if s.mode = 6 then 26
  else if s.mode = 7 then
    if s.curEnd - p1 < val then 22 else if val = 0 then 36 else 52
  else
    if s.curEnd - p1 < val then 23 else if val = 0 then 22 else 38

/-- Post-state of `valDisp`: coincides with `spqrFinishVal` everywhere except when entering a
0-byte submessage (`s.mode = 3 ∧ ¬ (s.curEnd - p1 < val) ∧ val = 0`), where `valDisp` elides
pushing and immediately popping the empty `[p1, p1)` frame. -/
@[expose] def spqrValRamOut (topEnd p1 val : Nat) (s : SpqrMState) : SpqrMState :=
  let s1 := spqrFinishVal topEnd p1 val s
  if s.mode = 3 ∧ ¬ (s.curEnd - p1 < val) ∧ val = 0 then
    { s1 with ctx := s.ctx, curEnd := s.curEnd, msgDepth := s.msgDepth, msgStk := s.msgStk }
  else s1

theorem spqrValRamOut_eq_finishVal {topEnd p1 val : Nat} {s : SpqrMState}
    (h : ¬ (s.mode = 3 ∧ ¬ (s.curEnd - p1 < val) ∧ val = 0)) :
    spqrValRamOut topEnd p1 val s = spqrFinishVal topEnd p1 val s := by
  unfold spqrValRamOut
  dsimp only
  exact ite_eq_right h

set_option linter.unusedSimpArgs false in
private theorem spqrEnterSub_fields {p1 val : Nat} {s0 : SpqrMState} :
    let s1 := spqrEnterSub p1 val s0
    s1.pos = p1 ∧ s1.curEnd = p1 + val ∧ s1.mode = s0.mode ∧
      s1.shift = s0.shift ∧ s1.grpDepth = s0.grpDepth ∧
      s1.msgDepth = s0.msgDepth + 1 ∧ s1.msgStk = (s0.ctx, s0.curEnd) :: s0.msgStk := by
  dsimp only
  by_cases h1 : s0.target = 1; · simp [spqrEnterSub, h1]
  by_cases h2 : s0.target = 2; · simp [spqrEnterSub, h1, h2]
  by_cases h3 : s0.target = 3; · simp [spqrEnterSub, h1, h2, h3]
  by_cases h4 : s0.target = 4; · simp [spqrEnterSub, h1, h2, h3, h4]
  by_cases h5 : s0.target = 5; · simp [spqrEnterSub, h1, h2, h3, h4, h5]
  by_cases h6 : s0.target = 6; · simp [spqrEnterSub, h1, h2, h3, h4, h5, h6]
  by_cases h7 : s0.target = 7
  · simp only [spqrEnterSub, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
    split_ifs <;> simp
  by_cases h8 : s0.target = 8; · simp [spqrEnterSub, h1, h2, h3, h4, h5, h6, h7, h8]
  by_cases h9 : s0.target = 9; · simp [spqrEnterSub, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  by_cases h10 : s0.target = 10; · simp [spqrEnterSub, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  by_cases h11 : s0.target = 11; · simp [spqrEnterSub, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  by_cases h12 : s0.target = 12; · simp [spqrEnterSub, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  simp [spqrEnterSub, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

theorem spqrValRamOut_mode_zero {topEnd p1 val : Nat} {s : SpqrMState} :
    (spqrValRamOut topEnd p1 val s).mode = 0 := by
  have hm1 : (spqrFinishVal topEnd p1 val s).mode = 0 := by
    unfold spqrFinishVal
    dsimp only
    repeat (first | rfl | exact spqrEnterSub_fields.2.2.1 | split)
  unfold spqrValRamOut
  dsimp only
  split <;> exact hm1

theorem spqrValRamOut_fusedInv {topEnd p1 val : Nat} {s : SpqrMState} :
    spqrFusedInv (spqrValRamOut topEnd p1 val s) := by
  intro _ hm
  exact absurd spqrValRamOut_mode_zero hm

/-- When `s.mode = 3 ∧ ¬ (s.curEnd - p1 < val) ∧ val = 0`, `spqrValRamOut` equals one pop step
`spqrMStep bs bs.length` from `spqrFinishVal bs.length p1 val s`. -/
theorem spqrValRamOut_eq_step (bs : Bytes) {p1 val : Nat} {s : SpqrMState}
    (hInv : SpqrMInv bs.length s)
    (hm3 : s.mode = 3 ∧ ¬ (s.curEnd - p1 < val) ∧ val = 0) :
    spqrValRamOut bs.length p1 val s =
      spqrMStep bs bs.length (spqrFinishVal bs.length p1 val s) := by
  rcases hm3 with ⟨hm, hrem, rfl⟩
  have hce : s.curEnd ≤ bs.length := spqrMInv_curEnd_le hInv
  have hgd : s.grpDepth = 0 := hInv.mt_ok.2.1 (by omega)
  have hcond : s.mode = 3 ∧ ¬ (s.curEnd - p1 < 0) ∧ (0 : Nat) = 0 := ⟨hm, hrem, rfl⟩
  unfold spqrValRamOut
  rw [ite_eq_left hcond]
  have hf1 : spqrFinishVal bs.length p1 0 s =
      spqrEnterSub p1 0 { s with pos := p1, acc := 0, shift := 0, mode := 0 } := by
    simp [spqrFinishVal, hm]
  rw [hf1]
  set s0 : SpqrMState := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  obtain ⟨hpos1, hce1, hmd1, hsh1, hgd1, hdep1, hstk1⟩ :=
    spqrEnterSub_fields (p1 := p1) (val := 0) (s0 := s0)
  have hnl : ¬ (spqrEnterSub p1 0 s0).pos < (spqrEnterSub p1 0 s0).curEnd := by
    rw [hpos1, hce1]; omega
  have hok : (spqrEnterSub p1 0 s0).shift = 0 ∧ (spqrEnterSub p1 0 s0).mode = 0 ∧
      (spqrEnterSub p1 0 s0).grpDepth = 0 := by
    rw [hsh1, hmd1, hgd1]; exact ⟨rfl, rfl, hgd⟩
  unfold spqrMStep
  rw [ite_eq_right hnl, ite_eq_left hok, hstk1, hdep1]
  dsimp only [List.headD_cons, List.tail_cons]
  rw [ite_eq_left hce]
  rfl

private theorem spqrPopAll_idle (bs : Bytes) (topEnd : Nat) :
    ∀ (k : Nat) (s : SpqrMState), ¬ (¬ s.pos < s.curEnd ∧ 0 < s.msgDepth) →
      spqrPopAll bs topEnd k s = s
  | 0, _, _ => rfl
  | _ + 1, _, hp => by unfold spqrPopAll; exact ite_eq_right hp

private theorem spqrPopAll_succ (bs : Bytes) (topEnd k : Nat) (s : SpqrMState) :
    spqrPopAll bs topEnd (k + 1) s =
      if ¬ s.pos < s.curEnd ∧ 0 < s.msgDepth then
        spqrPopAll bs topEnd k (spqrMStep bs topEnd s)
      else s := rfl

private theorem spqrPopAll_stabilize (bs : Bytes) (topEnd : Nat) :
    ∀ (k : Nat) (s : SpqrMState), s.msgDepth ≤ k →
      spqrPopAll bs topEnd (k + 1) s = spqrPopAll bs topEnd k s
  | 0, s, hd => by
    have hd0 : s.msgDepth = 0 := by omega
    simp [spqrPopAll, hd0]
  | k + 1, s, hd => by
    by_cases hp : ¬ s.pos < s.curEnd ∧ 0 < s.msgDepth
    · rw [spqrPopAll_succ bs topEnd (k + 1) s, ite_eq_left hp,
        spqrPopAll_succ bs topEnd k s, ite_eq_left hp]
      have hdec : (spqrMStep bs topEnd s).msgDepth ≤ k := by
        unfold spqrMStep
        rw [ite_eq_right hp.1]
        split <;> (try split) <;> dsimp only [spqrMFail] <;> omega
      exact spqrPopAll_stabilize bs topEnd k (spqrMStep bs topEnd s) hdec
    · rw [spqrPopAll_idle bs topEnd (k + 1 + 1) s hp, spqrPopAll_idle bs topEnd (k + 1) s hp]

/-- `spqrPopAll bs bs.length 4` produces the identical loop-tail state from `spqrValRamOut` and
`spqrFinishVal`. -/
theorem spqrPopAll_valRamOut_eq (bs : Bytes) {p1 val : Nat} {s : SpqrMState}
    (hInv : SpqrMInv bs.length s) (herr : s.err = 0) :
    spqrPopAll bs bs.length 4 (spqrValRamOut bs.length p1 val s) =
      spqrPopAll bs bs.length 4 (spqrFinishVal bs.length p1 val s) := by
  by_cases hm3 : s.mode = 3 ∧ ¬ (s.curEnd - p1 < val) ∧ val = 0
  · rcases hm3 with ⟨hm, hrem, rfl⟩
    have hstep := spqrValRamOut_eq_step bs hInv ⟨hm, hrem, rfl⟩
    have hvp := (hInv.mt_ok.2.2.1 hm).2.2.1
    have ht_le : ctxTier s.target ≤ 4 := ctxTier_le_four s.target
    have hd_eq : ctxTier s.ctx = s.msgDepth := (hInv.ctx_ok herr).2
    have hd3 : s.msgDepth ≤ 3 := by
      have := hvp.1; omega
    have hr_depth : (spqrValRamOut bs.length p1 0 s).msgDepth ≤ 3 := by
      unfold spqrValRamOut
      rw [ite_eq_left ⟨hm, hrem, rfl⟩]
      exact hd3
    set s1 := spqrFinishVal bs.length p1 0 s
    have hs1_eq : s1 = spqrEnterSub p1 0 { s with pos := p1, acc := 0, shift := 0, mode := 0 } := by
      simp [s1, spqrFinishVal, hm]
    obtain ⟨hpos1, hce1, _, _, _, hdep1, _⟩ :=
      spqrEnterSub_fields (p1 := p1) (val := 0)
        (s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 })
    have hp1_act : ¬ s1.pos < s1.curEnd ∧ 0 < s1.msgDepth := by
      rw [hs1_eq, hpos1, hce1, hdep1]; dsimp only; omega
    have hpop4 : spqrPopAll bs bs.length 4 s1 = spqrPopAll bs bs.length 3 (spqrMStep bs bs.length s1) := by
      simp only [spqrPopAll, ite_eq_left hp1_act]
    rw [hpop4, ← hstep]
    exact spqrPopAll_stabilize bs bs.length 3 _ hr_depth
  · rw [spqrValRamOut_eq_finishVal hm3]

/-- Transfers all 5 pure parser invariants from `spqrFinishVal` to `spqrValRamOut`. -/
theorem spqrValRamOut_all_invs (bs : Bytes) {p1 val : Nat} {s : SpqrMState}
    (hInv : SpqrMInv bs.length s)
    (hF_inv : SpqrMInv bs.length (spqrFinishVal bs.length p1 val s))
    (hF_auth : spqrAuthInv (spqrFinishVal bs.length p1 val s))
    (hF_uc : spqrUcSliceInv (spqrFinishVal bs.length p1 val s))
    (hF_tc : spqrTargetCtxInv (spqrFinishVal bs.length p1 val s)) :
    let sOut := spqrValRamOut bs.length p1 val s
    SpqrMInv bs.length sOut ∧
      spqrAuthInv sOut ∧
      spqrUcSliceInv sOut ∧
      spqrTargetCtxInv sOut ∧
      spqrFusedInv sOut := by
  dsimp only
  by_cases hm3 : s.mode = 3 ∧ ¬ (s.curEnd - p1 < val) ∧ val = 0
  · have hact : 0 < (spqrFinishVal bs.length p1 val s).msgDepth := by
      rcases hm3 with ⟨hm, _, rfl⟩
      have hf1 : spqrFinishVal bs.length p1 0 s =
          spqrEnterSub p1 0 { s with pos := p1, acc := 0, shift := 0, mode := 0 } := by
        simp [spqrFinishVal, hm]
      rw [hf1, spqrEnterSub_fields.2.2.2.2.2.1]; dsimp only; omega
    refine ⟨?_, ?_, ?_, ?_, spqrValRamOut_fusedInv⟩ <;> rw [spqrValRamOut_eq_step bs hInv hm3]
    · exact (spqrMStep_preserves bs hF_inv (Or.inr hact)).1
    · exact spqrMStep_authInv bs hF_inv hF_auth (Or.inr hact)
    · exact spqrMStep_ucSliceInv bs hF_inv hF_uc (Or.inr hact)
    · exact spqrMStep_targetCtxInv bs hF_inv hF_tc (Or.inr hact)
  · refine ⟨?_, ?_, ?_, ?_, spqrValRamOut_fusedInv⟩ <;> rw [spqrValRamOut_eq_finishVal hm3]
    · exact hF_inv
    · exact hF_auth
    · exact hF_uc
    · exact hF_tc

/-! ## 2. `BlockAt` / `iteCode` combinators and `SpqrCoreInv` / `SpqrV1MemRel` update helpers -/

section Helpers

set_option linter.unusedSimpArgs false

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore (AvoidRegs detMonoEx detSeqEx
  execs_avoidRegs execs_noStore)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesIte (iteElseBlk iteThenBlk)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrCore (spqrNonTempRegs
  execs_keep_lt13 execs_keep_lt13_neMode smBufSync_avoid KeyTableAt_of_agree MsgStkMem_of_agree
  SliceChain_of_agree SpqrV1MemRel_of_agree spqrCore_regOnly spqrCore_sameMem spqrCore_updMem)

private theorem encMT_with_pos (auxBase p1 : Nat) (s : SpqrMState) :
    encMT auxBase { s with pos := p1 } = encMT auxBase s := rfl

private theorem vSeq {o la lb oB l tA tB t : Nat} {Pre Mid Post : RAMCfg numRegs → Prop}
    (hA : ∃ gA, DetB (spec := spec) w M p o la Pre gA (fun _ c' => Mid c') tA)
    (hB : ∃ gB, DetB (spec := spec) w M p oB lb Mid gB (fun _ c'' => Post c'') tB)
    (ho : o + la = oB := by first | rfl | omega)
    (hl : la + lb = l := by first | rfl | omega)
    (ht : tA + tB ≤ t := by first | exact Nat.le_refl _ | omega) :
    ∃ g, DetB (spec := spec) w M p o l Pre g (fun _ c'' => Post c'') t :=
  detSeqEx hA hB ho hl ht

private theorem vStr {code : List (RAMInstr numRegs)} {o len : Nat}
    {Pre Post : RAMCfg numRegs → Prop} (hb : BlockAt p o code)
    (hS : ∀ c, Pre c → SafeAll w code c) (hQ : ∀ c, Pre c → Post (execs code c))
    (hlen : code.length = len := by first | rfl | simp) :
    ∃ g, DetB (spec := spec) w M p o len Pre g (fun _ c' => Post c') len :=
  ⟨execs code, hlen ▸ (det_straight (spec := spec) (w := w) (M := M) (p := p) code o hb).mono'
    hS (fun c _ h _ => hQ c h) le_rfl⟩

private theorem vIteT' {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)}
    {o L oT lt tT tB : Nat} {Pre PreT Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (iteCode cnd e t o))
    (hT : ∃ gT, DetB (spec := spec) w M p oT lt PreT gT (fun _ c' => Post c') tT)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = true)
    (hPT : ∀ c, c.pc = o → Pre c → PreT (goto c oT))
    (hoT : o + e.length + 2 = oT := by first | rfl | (simp; try omega))
    (hlt : t.length = lt := by first | rfl | (simp; try omega))
    (hL : e.length + 2 + lt = L := by first | rfl | (simp; try omega))
    (ht : tT + 1 ≤ tB := by first | exact Nat.le_refl _ | omega | (simp; try omega)) :
    ∃ g, DetB (spec := spec) w M p o L Pre g (fun _ c' => Post c') tB := by
  obtain ⟨gT, hgT⟩ := hT
  obtain ⟨gI, hgI⟩ := ite_true_det1 (spec := spec) (M := M) cnd e t o hb Pre hgT hc hPT hoT hlt
  exact ⟨gI, det_mono_len hgI hL (fun _ h => h) (fun _ _ _ h => h) ht⟩

private theorem vIteF' {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)}
    {o L le tE tB : Nat} {Pre PreE Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (iteCode cnd e t o))
    (hE : ∃ gE, DetB (spec := spec) w M p (o + 1) le PreE gE (fun _ c' => Post c') tE)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hPE : ∀ c, c.pc = o → Pre c → PreE (goto c (o + 1)))
    (hPost : ∀ c pc', Post c → Post (goto c pc') := by exact fun _ _ h => h)
    (hle : e.length = le := by first | rfl | (simp; try omega))
    (hL : le + 2 + t.length = L := by first | rfl | (simp; try omega))
    (ht : tE + 2 ≤ tB := by first | exact Nat.le_refl _ | omega | (simp; try omega)) :
    ∃ g, DetB (spec := spec) w M p o L Pre g (fun _ c' => Post c') tB := by
  obtain ⟨gE, hgE⟩ := hE
  obtain ⟨gI, hgI⟩ := ite_false_detP (spec := spec) (M := M) cnd e t o hb Pre hPost hgE hc hPE hle
  exact ⟨gI, det_mono_len hgI hL (fun _ h => h) (fun _ _ _ h => h) ht⟩

private theorem vIteT {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)}
    {o L oT lt tT tB : Nat} {Pre Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (iteCode cnd e t o))
    (hT : ∃ gT, DetB (spec := spec) w M p oT lt Pre gT (fun _ c' => Post c') tT)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = true)
    (hPT : ∀ c, c.pc = o → Pre c → Pre (goto c oT) := by exact fun _ _ h => h)
    (hoT : o + e.length + 2 = oT := by first | rfl | (simp; try omega))
    (hlt : t.length = lt := by first | rfl | (simp; try omega))
    (hL : e.length + 2 + lt = L := by first | rfl | (simp; try omega))
    (ht : tT + 1 ≤ tB := by first | exact Nat.le_refl _ | omega | (simp; try omega)) :
    ∃ g, DetB (spec := spec) w M p o L Pre g (fun _ c' => Post c') tB :=
  vIteT' hb hT hc hPT hoT hlt hL ht

private theorem vIteF {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)}
    {o L le tE tB : Nat} {Pre Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (iteCode cnd e t o))
    (hE : ∃ gE, DetB (spec := spec) w M p (o + 1) le Pre gE (fun _ c' => Post c') tE)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hPE : ∀ c, c.pc = o → Pre c → Pre (goto c (o + 1)) := by exact fun _ _ h => h)
    (hPost : ∀ c pc', Post c → Post (goto c pc') := by exact fun _ _ h => h)
    (hle : e.length = le := by first | rfl | (simp; try omega))
    (hL : le + 2 + t.length = L := by first | rfl | (simp; try omega))
    (ht : tE + 2 ≤ tB := by first | exact Nat.le_refl _ | omega | (simp; try omega)) :
    ∃ g, DetB (spec := spec) w M p o L Pre g (fun _ c' => Post c') tB :=
  vIteF' hb hE hc hPE hPost hle hL ht

/-- Entry precondition for `valDisp` and its internal dispatch nodes (independent of `t2`, `t3`, `pc`). -/
private def ValPre (w fp hp x topEnd q0 : Nat) (m0 : Nat → Nat)
    (sPre : SpqrMState) (p1 val : Nat) (c : RAMCfg numRegs) : Prop :=
  SpqrCoreInv w fp hp x topEnd q0 m0 { sPre with pos := p1 } c.queries c.data.regs c.data.mem ∧
  c.data.regs regFp ≤ hp + 256 + 3 * sPre.pos ∧
  c.data.mem hp ≤ 1 + sPre.pos ∧
  c.data.regs t1 = val ∧
  (p1 < topEnd → SmBufSync w x m0 p1 c)

/-- Exit postcondition for `valDisp` on target state `sOut`. -/
private def ValPost (w fp hp x topEnd q0 : Nat) (m0 : Nat → Nat)
    (sOut : SpqrMState) (c : RAMCfg numRegs) : Prop :=
  SpqrCoreInv w fp hp x topEnd q0 m0 sOut c.queries c.data.regs c.data.mem ∧
  (sOut.pos < topEnd → SmBufSync w x m0 sOut.pos c)

private theorem core_set_t23 {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat}
    {s : SpqrMState} {q : Nat} {regs : Fin numRegs → Nat} {mem : Nat → Nat}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 s q regs mem)
    (r : Fin numRegs) (hr : r = t2 ∨ r = t3) (v : Nat) :
    SpqrCoreInv w fp hp x topEnd q0 m0 s q (Function.update regs r v) mem := by
  have hne : ∀ u : Fin numRegs, u.val < 14 → u ≠ r := fun u hu heq => by
    subst heq; rcases hr with rfl | rfl <;> simp +decide at hu
  have hu := fun u (h : u.val < 14) => Function.update_of_ne (hne u h) v regs
  exact spqrCore_sameMem hc rfl rfl (hu regHp (by decide)) (hu regFp (by decide))
    (hu rW (by decide)) (hu rMask (by decide))
    ((hu rEnd (by decide)).trans hc.reg_end) ((hu rPos (by decide)).trans hc.reg_pos)
    ((hu rDepth (by decide)).trans hc.reg_depth) ((hu rMode (by decide)).trans hc.reg_mode)
    ((hu rAcc (by decide)).trans hc.reg_acc) ((hu rShift (by decide)).trans hc.reg_shift)

private theorem valPre_exec_const_t23 {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat}
    {sPre : SpqrMState} {p1 val : Nat} {c : RAMCfg numRegs}
    (h : ValPre w fp hp x topEnd q0 m0 sPre p1 val c)
    (r : Fin numRegs) (hr : r = t2 ∨ r = t3) (v : Nat) :
    ValPre w fp hp x topEnd q0 m0 sPre p1 val (exec (.const r v) c) := by
  have hne : ∀ u : Fin numRegs, u.val < 14 → u ≠ r := fun u hu heq => by
    subst heq; rcases hr with rfl | rfl <;> simp +decide at hu
  refine ⟨core_set_t23 h.1 r hr v, ?_, h.2.2.1, ?_, fun hp1 =>
    smBufSync_of_eq (h.2.2.2.2 hp1) (by simp [exec, set_regs, hne rPtr (by decide)])
      (by simp [exec, set_regs, hne rBuf (by decide)]) (by simp [exec, set_regs, hne rRem (by decide)])⟩
  · simpa [exec, set_regs, Function.update_of_ne (hne regFp (by decide))] using h.2.1
  · simpa [exec, set_regs, Function.update_of_ne (hne t1 (by decide))] using h.2.2.2.1

private theorem genConstIteT {r : Fin numRegs} {K : Nat} {cnd : RAMCond numRegs}
    {e t : List (RAMInstr numRegs)} {o len ot lt tT tB : Nat} {Pre Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o ([RAMInstr.const r K] ++ iteCode cnd e t (o + 1))) (hw : 64 ≤ w)
    (hStep : ∀ c, Pre c → Pre (exec (.const r K) c))
    (hGoto : ∀ c pc', Pre c → Pre (goto c pc'))
    (hT : ∃ gT, DetB (spec := spec) w M p ot lt Pre gT (fun _ c' => Post c') tT)
    (hcnd : ∀ c, Pre c → c.data.regs r = K → condHolds c cnd = true)
    (hK : K < 2 ^ 64 := by decide)
    (hot : (o + 1) + e.length + 2 = ot := by first | rfl | (simp; try omega))
    (hlt : t.length = lt := by first | rfl | (simp; try omega))
    (hlen : 1 + (e.length + 2 + lt) = len := by first | rfl | (simp; try omega))
    (htB : tT + 2 ≤ tB := by first | exact Nat.le_refl _ | omega | (simp; try omega)) :
    ∃ g, DetB (spec := spec) w M p o len Pre g (fun _ c' => Post c') tB := by
  let Mid : RAMCfg numRegs → Prop := fun c1 => Pre c1 ∧ c1.data.regs r = K
  have hC : ∃ g, DetB (spec := spec) w M p o 1 Pre g (fun _ c1 => Mid c1) 1 :=
    vStr (len := 1) hb.left (fun _ _ => ⟨fits_64 hw hK, trivial⟩) (fun c hc => ⟨hStep c hc, by det_simp []⟩) rfl
  exact vSeq hC
    (vIteT' (Pre := Mid) hb.right hT (fun c1 _ ⟨hv, hrK⟩ => hcnd c1 hv hrK)
      (fun c1 _ ⟨hv, _⟩ => hGoto c1 ot hv) hot hlt rfl le_rfl) rfl hlen (by omega)

private theorem genConstIteF {r : Fin numRegs} {K : Nat} {cnd : RAMCond numRegs}
    {e t : List (RAMInstr numRegs)} {o len le tE tB : Nat} {Pre Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o ([RAMInstr.const r K] ++ iteCode cnd e t (o + 1))) (hw : 64 ≤ w)
    (hStep : ∀ c, Pre c → Pre (exec (.const r K) c))
    (hGoto : ∀ c pc', Pre c → Pre (goto c pc'))
    (hPostGoto : ∀ c pc', Post c → Post (goto c pc'))
    (hE : ∃ gE, DetB (spec := spec) w M p ((o + 1) + 1) le Pre gE (fun _ c' => Post c') tE)
    (hcnd : ∀ c, Pre c → c.data.regs r = K → condHolds c cnd = false)
    (hK : K < 2 ^ 64 := by decide)
    (hle : e.length = le := by first | rfl | (simp; try omega))
    (hlen : 1 + (le + 2 + t.length) = len := by first | rfl | (simp; try omega))
    (htB : tE + 3 ≤ tB := by first | exact Nat.le_refl _ | omega | (simp; try omega)) :
    ∃ g, DetB (spec := spec) w M p o len Pre g (fun _ c' => Post c') tB := by
  let Mid : RAMCfg numRegs → Prop := fun c1 => Pre c1 ∧ c1.data.regs r = K
  have hC : ∃ g, DetB (spec := spec) w M p o 1 Pre g (fun _ c1 => Mid c1) 1 :=
    vStr (len := 1) hb.left (fun _ _ => ⟨fits_64 hw hK, trivial⟩) (fun c hc => ⟨hStep c hc, by det_simp []⟩) rfl
  exact vSeq hC
    (vIteF' (Pre := Mid) hb.right hE (fun c1 _ ⟨hv, hrK⟩ => hcnd c1 hv hrK)
      (fun c1 _ ⟨hv, _⟩ => hGoto c1 _ hv) hPostGoto hle rfl le_rfl) rfl hlen (by omega)

private theorem vConstT {r : Fin numRegs} {K : Nat} {cnd : RAMCond numRegs}
    {e t : List (RAMInstr numRegs)} {o len ot lt tT tB : Nat}
    {fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {sPre sOut : SpqrMState} {p1 val : Nat}
    (hb : BlockAt p o ([RAMInstr.const r K] ++ iteCode cnd e t (o + 1))) (hw : 64 ≤ w)
    (hT : ∃ gT, DetB (spec := spec) w M p ot lt (ValPre w fp hp x topEnd q0 m0 sPre p1 val) gT
      (fun _ c' => ValPost w fp hp x topEnd q0 m0 sOut c') tT)
    (hcnd : ∀ c, ValPre w fp hp x topEnd q0 m0 sPre p1 val c → c.data.regs r = K → condHolds c cnd = true)
    (hr : r = t2 ∨ r = t3 := by decide) (hK : K < 2 ^ 64 := by decide)
    (hot : (o + 1) + e.length + 2 = ot := by first | rfl | (simp; try omega))
    (hlt : t.length = lt := by first | rfl | (simp; try omega))
    (hlen : 1 + (e.length + 2 + lt) = len := by first | rfl | (simp; try omega))
    (htB : tT + 2 ≤ tB := by first | exact Nat.le_refl _ | omega | (simp; try omega)) :
    ∃ g, DetB (spec := spec) w M p o len (ValPre w fp hp x topEnd q0 m0 sPre p1 val) g
      (fun _ c' => ValPost w fp hp x topEnd q0 m0 sOut c') tB :=
  genConstIteT hb hw (fun _ h => valPre_exec_const_t23 h r hr K) (fun _ _ h => h) hT hcnd hK hot hlt hlen htB

private theorem vConstF {r : Fin numRegs} {K : Nat} {cnd : RAMCond numRegs}
    {e t : List (RAMInstr numRegs)} {o len le tE tB : Nat}
    {fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {sPre sOut : SpqrMState} {p1 val : Nat}
    (hb : BlockAt p o ([RAMInstr.const r K] ++ iteCode cnd e t (o + 1))) (hw : 64 ≤ w)
    (hE : ∃ gE, DetB (spec := spec) w M p ((o + 1) + 1) le (ValPre w fp hp x topEnd q0 m0 sPre p1 val) gE
      (fun _ c' => ValPost w fp hp x topEnd q0 m0 sOut c') tE)
    (hcnd : ∀ c, ValPre w fp hp x topEnd q0 m0 sPre p1 val c → c.data.regs r = K → condHolds c cnd = false)
    (hr : r = t2 ∨ r = t3 := by decide) (hK : K < 2 ^ 64 := by decide)
    (hle : e.length = le := by first | rfl | (simp; try omega))
    (hlen : 1 + (le + 2 + t.length) = len := by first | rfl | (simp; try omega))
    (htB : tE + 3 ≤ tB := by first | exact Nat.le_refl _ | omega | (simp; try omega)) :
    ∃ g, DetB (spec := spec) w M p o len (ValPre w fp hp x topEnd q0 m0 sPre p1 val) g
      (fun _ c' => ValPost w fp hp x topEnd q0 m0 sOut c') tB :=
  genConstIteF hb hw (fun _ h => valPre_exec_const_t23 h r hr K) (fun _ _ h => h) (fun _ _ h => h) hE hcnd hK hle hlen htB

private theorem SpqrV1MemRel_congr {mem : Nat → Nat} {hp hpDyn : Nat} {s1 s2 : SpqrMState}
    (hv1 : SpqrV1MemRel mem hp hpDyn s1)
    (hpos : s1.pos ≤ s2.pos := by dsimp only; omega)
    (hsl : s2.slots = s1.slots := by rfl)
    (hep : s2.encPtsRev = s1.encPtsRev := by rfl)
    (hepo : s2.encPolysRev = s1.encPolysRev := by rfl)
    (hdp : s2.decPtsRev = s1.decPtsRev := by rfl) :
    SpqrV1MemRel mem hp hpDyn s2 :=
  SpqrV1MemRel_of_agree hv1 (fun _ _ => rfl) hpos
    (by simp [hsl]) (by simp [hsl]) (fun _ _ => by simp [hsl]) (by simp [hsl]) (by simp [hsl]) hep hepo hdp

private theorem core_set_queries {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat}
    {s : SpqrMState} {q1 q2 : Nat} {regs : Fin numRegs → Nat} {mem : Nat → Nat}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 s q1 regs mem) (hq2 : q2 = q0) :
    SpqrCoreInv w fp hp x topEnd q0 m0 s q2 regs mem :=
  spqrCore_sameMem hc (hq2.trans hc.queries_eq.symm) rfl rfl rfl rfl rfl
    hc.reg_end hc.reg_pos hc.reg_depth hc.reg_mode hc.reg_acc hc.reg_shift

private theorem core_reset_ash {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat}
    {s : SpqrMState} {q1 q2 : Nat} {regs : Fin numRegs → Nat} {mem : Nat → Nat}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 s q1 regs mem)
    (hq2 : q2 = q0) (hsh0 : s.shift = 0) (ha0 : s.acc = 0) :
    SpqrCoreInv w fp hp x topEnd q0 m0 { s with acc := 0, shift := 0 } q2 regs mem :=
  spqrCore_sameMem hc (hq2.trans hc.queries_eq.symm) rfl rfl rfl rfl rfl
    hc.reg_end hc.reg_pos hc.reg_depth hc.reg_mode hc.reg_acc (hc.reg_shift.trans hsh0) (hAccV := ha0.symm)

private theorem core_keep_regs {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat}
    {s : SpqrMState} {q1 q2 : Nat} {regs regs' : Fin numRegs → Nat} {mem : Nat → Nat}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 s q1 regs mem) (hq2 : q2 = q0)
    (hkeep : ∀ u : Fin numRegs, u.val < 13 → regs' u = regs u) :
    SpqrCoreInv w fp hp x topEnd q0 m0 s q2 regs' mem :=
  spqrCore_sameMem hc (hq2.trans hc.queries_eq.symm) rfl
    (hkeep regHp (by decide)) (hkeep regFp (by decide)) (hkeep rW (by decide)) (hkeep rMask (by decide))
    ((hkeep rEnd (by decide)).trans hc.reg_end) ((hkeep rPos (by decide)).trans hc.reg_pos)
    ((hkeep rDepth (by decide)).trans hc.reg_depth) ((hkeep rMode (by decide)).trans hc.reg_mode)
    ((hkeep rAcc (by decide)).trans hc.reg_acc) ((hkeep rShift (by decide)).trans hc.reg_shift)

private theorem core_clr_mode_raw {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat}
    {s : SpqrMState} {q1 q2 : Nat} {regs regs' : Fin numRegs → Nat} {mem : Nat → Nat}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 s q1 regs mem) (hq2 : q2 = q0)
    (hkeep : ∀ u : Fin numRegs, u.val < 13 → u ≠ rMode → regs' u = regs u) (hrM0 : regs' rMode = 0) :
    SpqrCoreInv w fp hp x topEnd q0 m0 { s with mode := 0 } q2 regs' mem :=
  spqrCore_sameMem hc (hq2.trans hc.queries_eq.symm) rfl
    (hkeep regHp (by decide) (by decide)) (hkeep regFp (by decide) (by decide))
    (hkeep rW (by decide) (by decide)) (hkeep rMask (by decide) (by decide))
    ((hkeep rEnd (by decide) (by decide)).trans hc.reg_end) ((hkeep rPos (by decide) (by decide)).trans hc.reg_pos)
    ((hkeep rDepth (by decide) (by decide)).trans hc.reg_depth) (by simp [encMT, hrM0])
    ((hkeep rAcc (by decide) (by decide)).trans hc.reg_acc) ((hkeep rShift (by decide) (by decide)).trans hc.reg_shift)

private theorem core_clr_mode {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat}
    {s : SpqrMState} {q1 q2 : Nat} {regs regs' : Fin numRegs → Nat} {mem : Nat → Nat}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 s q1 regs mem)
    (hq2 : q2 = q0) (hsh0 : s.shift = 0) (ha0 : s.acc = 0)
    (hkeep : ∀ u : Fin numRegs, u.val < 13 → u ≠ rMode → regs' u = regs u)
    (hrM0 : regs' rMode = 0) :
    SpqrCoreInv w fp hp x topEnd q0 m0 { s with acc := 0, shift := 0, mode := 0 } q2 regs' mem :=
  core_clr_mode_raw (core_reset_ash hc hq2 hsh0 ha0) hq2 hkeep hrM0

private theorem vC0Keep {w fp hp x topEnd q0 o : Nat} {m0 : Nat → Nat} {s : SpqrMState}
    {Pre : RAMCfg numRegs → Prop} (hb : BlockAt p o c0_rMode) (hw : 64 ≤ w)
    (hEx : ∀ c, Pre c → ∃ c0, SpqrCoreInv w fp hp x topEnd q0 m0 s c0.queries c0.data.regs c0.data.mem ∧
      c.queries = q0 ∧ c.data.mem = c0.data.mem ∧
      (∀ u : Fin numRegs, u.val < 13 → u ≠ rMode → c.data.regs u = c0.data.regs u) ∧
      (s.pos < topEnd → SmBufSync w x m0 s.pos c0)) :
    ∃ g, DetB (spec := spec) w M p o 1 Pre g
      (fun _ c' => SpqrCoreInv w fp hp x topEnd q0 m0 { s with mode := 0 } c'.queries c'.data.regs c'.data.mem ∧
        (s.pos < topEnd → SmBufSync w x m0 s.pos c')) 1 :=
  vStr hb (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩) fun c hP => by
    obtain ⟨c0, hc, hq, hm, hk, hsync⟩ := hEx c hP
    have hk' : ∀ u : Fin numRegs, u.val < 13 → u ≠ rMode → (execs c0_rMode c).data.regs u = c0.data.regs u :=
      fun u hu hne => (execs_keep_lt13_neMode (by rfl) u hu hne).trans (hk u hu hne)
    exact ⟨hm ▸ core_clr_mode_raw hc ((execs_queries c0_rMode c).trans hq) hk' (by det_simp [c0_rMode]),
      fun hp_lt => smBufSync_of_eq (hsync hp_lt) (hk' rPtr (by decide) (by decide))
        (hk' rBuf (by decide) (by decide)) (hk' rRem (by decide) (by decide))⟩

/-- Updating a stamped V1 scalar slot `k` (`isV1ScalarSlot k`) and its generation stamp `hp + 49 + k`. -/
private theorem SpqrV1MemRel_setScalar {mem : Nat → Nat} {hp hpDyn k v : Nat} {s : SpqrMState}
    (hv1 : SpqrV1MemRel mem hp hpDyn s) (hk : isV1ScalarSlot k) :
    SpqrV1MemRel
      (Function.update (Function.update mem (hp + k) v) (hp + 49 + k) (mem hp))
      hp hpDyn { s with slots := setSlot s.slots k v } := by
  have hk_rng : 82 ≤ k ∧ k ≤ 103 ∧ k ≠ 95 ∧ k ≠ 97 ∧ k ≠ 98 ∧ k ≠ 99 ∧ k ≠ 102 := by unfold isV1ScalarSlot at hk; omega
  set m2 := Function.update (Function.update mem (hp + k) v) (hp + 49 + k) (mem hp)
  have hout : ∀ a, a ≠ hp + k → a ≠ hp + 49 + k → m2 a = mem a := fun _ h1 h2 => by simp [m2, h1, h2]
  have hhp : m2 hp = mem hp := hout hp (by omega) (by omega)
  exact
    { gen_pos := hhp ▸ hv1.gen_pos
      slot80 := by rw [hout _ (by omega) (by omega)]; simp [setSlot, show (80 : Nat) ≠ k by omega, hv1.slot80]
      slot81 := by rw [hout _ (by omega) (by omega)]; simp [setSlot, show (81 : Nat) ≠ k by omega, hv1.slot81]
      stamps_le := fun j hj1 hj2 => by
        rw [hhp]; by_cases hjk : j = k
        · subst hjk; simp [m2]
        · rw [hout _ (by omega) (by omega)]; exact hv1.stamps_le j hj1 hj2
      scalars := fun j hj => by
        have : 82 ≤ j ∧ j ≤ 103 := by unfold isV1ScalarSlot at hj; omega
        rw [hhp]; by_cases hjk : j = k
        · subst hjk; exact ⟨fun _ => by simp [m2, setSlot, show hp + j ≠ hp + 49 + j by omega], fun hlt => by simp [m2] at hlt⟩
        · rw [hout _ (by omega) (by omega), hout _ (by omega) (by omega)]; simp [setSlot, hjk]; exact hv1.scalars j hj
      enc_le := by rw [hhp, hout _ (by omega) (by omega)]; exact hv1.enc_le
      enc_on := fun h95 => by
        simp [setSlot, show (95 : Nat) ≠ k by omega] at h95; obtain ⟨he, c1, c2⟩ := hv1.enc_on h95
        rw [hhp, hout _ (by omega) (by omega), hout _ (by omega) (by omega), hout _ (by omega) (by omega)]
        exact ⟨he, SliceChain_of_agree (fun _ _ _ => hout _ (by omega) (by omega)) c1, SliceChain_of_agree (fun _ _ _ => hout _ (by omega) (by omega)) c2⟩
      enc_off := fun h95 => by
        simp [setSlot, show (95 : Nat) ≠ k by omega] at h95
        rw [hhp, hout _ (by omega) (by omega), hout _ (by omega) (by omega), hout _ (by omega) (by omega)]; exact hv1.enc_off h95
      dec_le := by rw [hhp, hout _ (by omega) (by omega)]; exact hv1.dec_le
      dec_on := fun h99 => by
        simp [setSlot, show (99 : Nat) ≠ k by omega] at h99; obtain ⟨hd, c3⟩ := hv1.dec_on h99
        rw [hhp, hout _ (by omega) (by omega), hout _ (by omega) (by omega)]
        exact ⟨hd, SliceChain_of_agree (fun _ _ _ => hout _ (by omega) (by omega)) c3⟩
      dec_off := fun h99 => by
        simp [setSlot, show (99 : Nat) ≠ k by omega] at h99
        rw [hhp, hout _ (by omega) (by omega), hout _ (by omega) (by omega)]; exact hv1.dec_off h99 }

/-- Generic `SpqrCoreInv` transfer when registers `< 13` except `rMode := 0` are preserved,
`s' = { s with mode := 0, curLinkIdx := idx', slots := sl' }` keeps slot `81`, and memory
outside a predicate `Dirty` (disjoint from `[0, hp)`, `104..115`, `117..130`, `≥ hp+256`) agrees. -/
private theorem spqrCore_updMode0 {w fp hp x topEnd q0 idx' : Nat} {m0 : Nat → Nat}
    {s : SpqrMState} {sl' : Nat → Nat} {q q' : Nat}
    {regs regs' : Fin numRegs → Nat} {mem mem' : Nat → Nat}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 s q regs mem)
    (Dirty : Nat → Prop) (hag : ∀ a, ¬ Dirty a → mem' a = mem a)
    (hD : ∀ a, Dirty a → hp ≤ a ∧ a ≠ hp + 9 ∧ ¬ (hp + 104 ≤ a ∧ a ≤ hp + 115) ∧
      ¬ (hp + 117 ≤ a ∧ a ≤ hp + 130) ∧ a ≤ hp + 152)
    (hD_msg : ∀ a, hp + 104 ≤ a → a < hp + 104 + 2 * s.msgStk.length → ¬ Dirty a)
    (hq : q' = q)
    (hr_keep : ∀ u : Fin numRegs, u.val < 13 → u ≠ rMode → regs' u = regs u)
    (hr_mode : regs' rMode = 0) (h81 : sl' 81 = s.slots 81)
    (hvn : ∀ j, 1 ≤ j → j ≤ 8 → mem' (hp + j) = sl' j)
    (hch : ∀ j, 10 ≤ j → j ≤ 67 → mem' (hp + j) = sl' j)
    (hlnk : mem' (hp + 116) = hp + 12 * idx')
    (hv1 : SpqrV1MemRel mem' hp (regs regFp) { s with mode := 0, curLinkIdx := idx', slots := sl' }) :
    SpqrCoreInv w fp hp x topEnd q0 m0 { s with mode := 0, curLinkIdx := idx', slots := sl' } q' regs' mem' :=
  have hfp := hr_keep regFp (by decide) (by decide)
  spqrCore_updMem hc Dirty hag (fun a ha => (hD a ha).1)
    (fun a ha => by have := hD a ha; omega) (fun a ha => by have := hD a ha; omega)
    hq ((hr_keep regHp (by decide) (by decide)).trans hc.reg_hp) (hfp ▸ hc.hp_dyn_lo) (hfp ▸ hc.hp_dyn_hi)
    ((hr_keep rW (by decide) (by decide)).trans hc.reg_w) ((hr_keep rMask (by decide) (by decide)).trans hc.reg_mask)
    ((hr_keep rEnd (by decide) (by decide)).trans hc.reg_end) ((hr_keep rPos (by decide) (by decide)).trans hc.reg_pos)
    ((hr_keep rDepth (by decide) (by decide)).trans hc.reg_depth) (by simp [encMT, hr_mode])
    (by rw [hr_keep rAcc (by decide) (by decide)]; simpa [encCtx, h81] using hc.reg_acc)
    ((hr_keep rShift (by decide) (by decide)).trans hc.reg_shift) hvn hch
    ((hag _ (fun h => by have := hD _ h; omega)).trans hc.acc_slot)
    ((hag _ (fun h => by have := hD _ h; omega)).trans hc.err_slot)
    (fun hgd => by rw [hag _ (fun h => by have := hD _ h; omega)]; simpa [h81] using hc.saved_ctx hgd)
    hlnk (by dsimp only; rw [h81]; exact MsgStkMem_of_agree hc.msg_stk (fun a h1 h2 => hag a (hD_msg a h1 h2)))
    (fun j h1 h2 => (hag _ (fun h => by have := hD _ h; omega)).trans (hc.grp_stk j h1 h2)) (hfp ▸ hv1)

private theorem core_upd_low_slot {w fp hp x topEnd q0 k v : Nat} {m0 : Nat → Nat}
    {s : SpqrMState} {q : Nat} {regs regs' : Fin numRegs → Nat} {mem : Nat → Nat}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 s q regs mem)
    (hk : (1 ≤ k ∧ k ≤ 8) ∨ (10 ≤ k ∧ k ≤ 79))
    (hr_keep : ∀ u : Fin numRegs, u.val < 13 → u ≠ rMode → regs' u = regs u) (hr_mode : regs' rMode = 0) :
    SpqrCoreInv w fp hp x topEnd q0 m0
      { s with mode := 0, slots := setSlot s.slots k v } q regs' (Function.update mem (hp + k) v) :=
  have h81 : setSlot s.slots k v 81 = s.slots 81 := by simp [setSlot, show (81 : Nat) ≠ k by omega]
  spqrCore_updMode0 hc (· = hp + k) (fun _ h => Function.update_of_ne h _ _)
    (fun _ h => by omega) (fun _ _ _ h => by omega) rfl hr_keep hr_mode h81
    (fun j h1 h2 => by by_cases h : j = k <;> [subst h; simp [setSlot, show hp + j ≠ hp + k by omega, h, hc.vn_slots j h1 h2]]; simp [setSlot])
    (fun j h1 h2 => by by_cases h : j = k <;> [subst h; simp [setSlot, show hp + j ≠ hp + k by omega, h, hc.ch_slots j h1 h2]]; simp [setSlot])
    (by rw [Function.update_of_ne (by omega)]; exact hc.link_slot)
    (SpqrV1MemRel_of_agree hc.v1_rel (fun a ha => Function.update_of_ne (by rcases ha with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega) _ _)
      le_rfl (by simp [setSlot, show (80 : Nat) ≠ k by omega]) h81
      (fun j hj => by unfold isV1ScalarSlot at hj; simp [setSlot, show j ≠ k by omega])
      (by simp [setSlot, show (95 : Nat) ≠ k by omega]) (by simp [setSlot, show (99 : Nat) ≠ k by omega]))

private theorem core_upd_two_low {w fp hp x topEnd q0 k v1 v2 : Nat} {m0 : Nat → Nat}
    {s : SpqrMState} {q : Nat} {regs regs' : Fin numRegs → Nat} {mem : Nat → Nat}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 s q regs mem)
    (hk1 : (1 ≤ k ∧ k ≤ 8) ∨ (10 ≤ k ∧ k ≤ 79)) (hk2 : (1 ≤ k + 1 ∧ k + 1 ≤ 8) ∨ (10 ≤ k + 1 ∧ k + 1 ≤ 79))
    (hr_keep : ∀ u : Fin numRegs, u.val < 13 → u ≠ rMode → regs' u = regs u) (hr_mode : regs' rMode = 0) :
    SpqrCoreInv w fp hp x topEnd q0 m0
      { s with mode := 0, slots := setSlot (setSlot s.slots k v1) (k + 1) v2 }
      q regs' (Function.update (Function.update mem (hp + k) v1) (hp + (k + 1)) v2) :=
  core_upd_low_slot
    (core_upd_low_slot hc hk1 (regs' := Function.update regs rMode 0) (fun _ _ hne => by simp [hne]) (by simp))
    hk2 (fun u hu hne => (hr_keep u hu hne).trans (Function.update_of_ne hne _ _).symm) hr_mode

private theorem core_upd_v1_scalar {w fp hp x topEnd q0 k v : Nat} {m0 : Nat → Nat}
    {s : SpqrMState} {q : Nat} {regs regs' : Fin numRegs → Nat} {mem : Nat → Nat}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 s q regs mem)
    (hk : isV1ScalarSlot k) (hstk4 : s.msgStk.length ≤ 4)
    (hr_keep : ∀ u : Fin numRegs, u.val < 13 → u ≠ rMode → regs' u = regs u) (hr_mode : regs' rMode = 0) :
    SpqrCoreInv w fp hp x topEnd q0 m0
      { s with mode := 0, slots := setSlot s.slots k v }
      q regs' (Function.update (Function.update mem (hp + k) v) (hp + 49 + k) (mem hp)) :=
  have hk_rng : 82 ≤ k ∧ k ≤ 103 := by unfold isV1ScalarSlot at hk; omega
  have hag : ∀ a, ¬(a = hp + k ∨ a = hp + 49 + k) →
      Function.update (Function.update mem (hp + k) v) (hp + 49 + k) (mem hp) a = mem a := fun _ _ => by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  spqrCore_updMode0 hc (fun a => a = hp + k ∨ a = hp + 49 + k) hag
    (fun _ h => by omega) (fun _ _ _ h => by omega) rfl hr_keep hr_mode
    (by simp [setSlot, show (81 : Nat) ≠ k by omega])
    (fun j h1 h2 => by rw [hag _ (by omega)]; simp [setSlot, show j ≠ k by omega, hc.vn_slots j h1 h2])
    (fun j h1 h2 => by rw [hag _ (by omega)]; simp [setSlot, show j ≠ k by omega, hc.ch_slots j h1 h2])
    ((hag _ (by omega)).trans hc.link_slot) (SpqrV1MemRel_congr (SpqrV1MemRel_setScalar hc.v1_rel hk))

/-! ## 3. Shared fail/skip combinators and scalar/slice/`mode8` leaf proofs -/

/-- `spqrFailCode` (`14` instrs, `14` steps) transitions `ValPre` to `spqrMFail`. -/
private theorem spqrFail_det (o : Nat) (hb : BlockAt p o spqrFailCode)
    {fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {sPre : SpqrMState} {p1 val : Nat}
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * topEnd + 3200))
    (hp1_le : p1 ≤ topEnd) (_hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0) :
    DetB (spec := spec) w M p o 14
      (ValPre w fp hp x topEnd q0 m0 sPre p1 val)
      (execs spqrFailCode)
      (fun _ c' => ValPost w fp hp x topEnd q0 m0
        (spqrMFail topEnd { sPre with pos := p1, acc := 0, shift := 0, mode := 0 }) c')
      14 := by
  set s0 : SpqrMState := { sPre with pos := p1, acc := 0, shift := 0, mode := 0 }
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) spqrFailCode o hb).mono'
    (Pre' := ValPre w fp hp x topEnd q0 m0 sPre p1 val)
    (Q' := fun _ c' => ValPost w fp hp x topEnd q0 m0 (spqrMFail topEnd s0) c')
    (fun c ⟨hc, _, _, _, _⟩ => by
      have hH := hc.reg_hp; have h114 := hc.top_slot
      det_simp [spqrFailCode, hH, show hp + 112 + 2 = hp + 114 by omega, show hp + 114 ≠ hp + 112 by omega, h114]
      and_intros <;> fits_close)
    (fun c _ ⟨hc, _, _, _, _⟩ _ => by
      have hH := hc.reg_hp; have h114 := hc.top_slot
      set c' := execs spqrFailCode c
      have hmem : c'.data.mem = Function.update c.data.mem (hp + 112) 1 := by det_simp [c', spqrFailCode, hH]
      have hkeep := execs_avoidRegs [regHp, regFp, rW, rMask, rAcc] spqrFailCode c (by rfl)
      have hag : ∀ a, a ≠ hp + 112 → c'.data.mem a = c.data.mem a := fun a h => by rw [hmem, Function.update_of_ne h]
      refine ⟨spqrCore_updMem hc (· = hp + 112) hag (fun _ h => by omega) (fun _ h => by omega) (fun _ h => by omega)
        (execs_queries spqrFailCode c) ((hkeep regHp (by decide)).trans hc.reg_hp)
        (by rw [hkeep regFp (by decide)]; exact hc.hp_dyn_lo)
        (by rw [hkeep regFp (by decide)]; exact le_trans hc.hp_dyn_hi (by dsimp only [spqrMFail]; omega))
        ((hkeep rW (by decide)).trans hc.reg_w) ((hkeep rMask (by decide)).trans hc.reg_mask)
        (by dsimp only [spqrMFail]; det_simp [c', spqrFailCode, hH]; omega)
        (by dsimp only [spqrMFail]; det_simp [c', spqrFailCode, hH, show hp + 112 + 2 = hp + 114 by omega, show hp + 114 ≠ hp + 112 by omega, h114])
        (by dsimp only [spqrMFail]; det_simp [c', spqrFailCode, hH, show hp + 112 + 2 = hp + 114 by omega, show hp + 114 ≠ hp + 112 by omega, h114])
        (by det_simp [c', spqrFailCode, spqrMFail, encMT])
        ((hkeep rAcc (by decide)).trans hc.reg_acc) (by det_simp [c', spqrFailCode, spqrMFail])
        (fun k h1 h2 => (hag _ (by omega)).trans (hc.vn_slots k h1 h2))
        (fun k h1 h2 => (hag _ (by omega)).trans (hc.ch_slots k h1 h2))
        ((hag _ (by omega)).trans (by simpa [spqrMFail, s0, ha0] using hc.acc_slot))
        (by rw [hmem, Function.update_self]; rfl)
        (fun hgd => (hag _ (by omega)).trans (hc.saved_ctx hgd))
        ((hag _ (by omega)).trans hc.link_slot) trivial
        (fun j h1 h2 => (hag _ (by omega)).trans (hc.grp_stk j h1 h2))
        (by rw [hkeep regFp (by decide)]
            exact SpqrV1MemRel_of_agree hc.v1_rel (fun a ha => hag a (by rcases ha with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega))
              (by dsimp only [spqrMFail]; omega)),
        fun hlt => by simp [spqrMFail] at hlt⟩)
    le_rfl

/-- Helper for `det_straight` blocks that preserve `u < 13 ∧ u ≠ rMode`, set `rMode := 0`,
and write a single low slot `k` (checked by `execs_keep_lt13_neMode` + `smBufSync_avoid`). -/
private theorem exec_val_low_slot {w fp hp x topEnd q0 k v : Nat} {m0 : Nat → Nat}
    {s : SpqrMState} {p1 : Nat} {code : List (RAMInstr numRegs)} {c : RAMCfg numRegs}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 { s with pos := p1 } c.queries c.data.regs c.data.mem)
    (hsync : p1 < topEnd → SmBufSync w x m0 p1 c)
    (hsh0 : s.shift = 0) (ha0 : s.acc = 0)
    (hk : (1 ≤ k ∧ k ≤ 8) ∨ (10 ≤ k ∧ k ≤ 79))
    (hnoM : AvoidRegs (spqrNonTempRegs.erase rMode) code = true)
    (hmem : (execs code c).data.mem = Function.update c.data.mem (hp + k) v)
    (hrM : (execs code c).data.regs rMode = 0) :
    ValPost w fp hp x topEnd q0 m0
      { s with pos := p1, acc := 0, shift := 0, mode := 0, slots := setSlot s.slots k v }
      (execs code c) := by
  have hkeep := execs_keep_lt13_neMode (code := code) (c := c) hnoM
  have hc0 := core_reset_ash hc ((execs_queries code c).trans hc.queries_eq) hsh0 ha0
  have hc' := core_upd_low_slot (v := v) hc0 hk hkeep hrM
  rw [← hmem] at hc'
  exact ⟨hc', fun hp_lt => smBufSync_of_eq (hsync hp_lt)
    (hkeep rPtr (by decide) (by decide)) (hkeep rBuf (by decide) (by decide)) (hkeep rRem (by decide) (by decide))⟩

private theorem exec_val_v1_scalar {w fp hp x topEnd q0 k v : Nat} {m0 : Nat → Nat}
    {s : SpqrMState} {p1 : Nat} {code : List (RAMInstr numRegs)} {c : RAMCfg numRegs}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 { s with pos := p1 } c.queries c.data.regs c.data.mem)
    (hsync : p1 < topEnd → SmBufSync w x m0 p1 c)
    (hsh0 : s.shift = 0) (ha0 : s.acc = 0) (hk : isV1ScalarSlot k) (hstk4 : s.msgStk.length ≤ 4)
    (hnoM : AvoidRegs (spqrNonTempRegs.erase rMode) code = true)
    (hmem : (execs code c).data.mem =
      Function.update (Function.update c.data.mem (hp + k) v) (hp + 49 + k) (c.data.mem hp))
    (hrM : (execs code c).data.regs rMode = 0) :
    ValPost w fp hp x topEnd q0 m0
      { s with pos := p1, acc := 0, shift := 0, mode := 0, slots := setSlot s.slots k v }
      (execs code c) := by
  have hkeep := execs_keep_lt13_neMode (code := code) (c := c) hnoM
  have hc0 := core_reset_ash hc ((execs_queries code c).trans hc.queries_eq) hsh0 ha0
  have hc' := core_upd_v1_scalar (v := v) hc0 hk hstk4 hkeep hrM
  rw [← hmem] at hc'
  exact ⟨hc', fun hp_lt => smBufSync_of_eq (hsync hp_lt)
    (hkeep rPtr (by decide) (by decide)) (hkeep rBuf (by decide) (by decide)) (hkeep rRem (by decide) (by decide))⟩

private theorem skipBytesTail_det (o : Nat) (hb : BlockAt p o (skipBytesTail o))
    {hb0 fp hp x q0 : Nat} {m0 : Nat → Nat} {bs : Bytes} {sMid : SpqrMState} {p1 val : Nat}
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hfit : Fits w (hp + 9 * bs.length + 3200))
    (hs_pos : sMid.pos = p1) (hs_mode : sMid.mode = 0) (hval_le : p1 + val ≤ bs.length) :
    let PreT : RAMCfg numRegs → Prop := fun c =>
      SpqrCoreInv w fp hp x bs.length q0 m0 sMid c.queries c.data.regs c.data.mem ∧
      c.data.regs t1 = val ∧ (p1 < bs.length → SmBufSync w x m0 p1 c)
    ∃ g, DetB (spec := spec) w M p o 17 PreT g
      (fun _ c' => ValPost w fp hp x bs.length q0 m0 { sMid with pos := p1 + val } c')
      (if val = 0 then 1 else 17) := by
  dsimp only
  let PreT : RAMCfg numRegs → Prop := fun c =>
    SpqrCoreInv w fp hp x bs.length q0 m0 sMid c.queries c.data.regs c.data.mem ∧
    c.data.regs t1 = val ∧ (p1 < bs.length → SmBufSync w x m0 p1 c)
  by_cases hv0 : val = 0
  · subst hv0
    refine vIteT hb (vStr (iteThenBlk (o' := o + 17) hb) (fun _ _ => trivial) fun _ ⟨hc, _, hsync⟩ => by
        have hs_eq : { sMid with pos := p1 + 0 } = sMid := by cases sMid; dsimp only at hs_pos ⊢; congr; omega
        rw [hs_eq]; exact ⟨hc, fun hp_lt => by rw [hs_pos] at hp_lt ⊢; exact hsync hp_lt⟩)
      (fun c _ ⟨hc, ht1, _⟩ => by simp only [condHolds, decide_eq_true_eq]; rw [ht1, hc.reg_mode, encMT, ite_eq_left hs_mode])
      (ht := by simp)
  · have hw0 : 0 < w := by omega
    obtain ⟨_, _, hxh⟩ := blob_facts hw0 hBlob
    set pos' := p1 + val
    have hdiv_mono : (9 * pos') / w ≤ (9 * bs.length) / w := Nat.div_le_div_right (by omega)
    have hdiv_le : (9 * pos') / w ≤ 9 * bs.length := le_trans (Nat.div_le_self _ _) (by omega)
    have hx_le : x + 1 + (9 * pos') / w < hp := by omega
    have hAdv : ∃ g, DetB (spec := spec) w M p (o + 1) 15 PreT g
        (fun _ c' => ValPost w fp hp x bs.length q0 m0 { sMid with pos := pos' } c') 15 :=
      vStr (iteElseBlk hb)
        (fun c ⟨hc, ht1, _⟩ => by
          have hP : c.data.regs rPos = p1 := hc.reg_pos.trans hs_pos
          have hdiv_le' : (9 * (p1 + val)) / w ≤ 9 * bs.length := hdiv_le
          have hx_le' : x + 1 + (9 * (p1 + val)) / w < hp := hx_le
          have hmod_lt : (9 * pos') % w < w := Nat.mod_lt _ hw0
          have hmw : (c.data.mem (x + 1 + (9 * pos') / w) &&& (2 ^ w - 1)) < 2 ^ w := by
            rw [and_two_pow_sub_one]; exact Nat.mod_lt _ (Nat.two_pow_pos w)
          det_simp [skipBytesAdvSync, hc.reg_hp, hc.reg_w, hc.reg_mask, hP, ht1, hc.x1_slot]
          exact ⟨fits_mono hfit (by omega), fits_64 hw (by decide), fits_mono hfit (by omega),
            fits_mono hfit (by omega), fits_mono Nat.lt_two_pow_self (le_of_lt hmod_lt),
            fits_mono Nat.lt_two_pow_self (Nat.sub_le _ _), fits_64 hw (by decide),
            fits_mono hfit (by omega), fits_mono hfit (by omega), hmw,
            fits_mono hmw (Nat.shiftRight_le _ _), fits_64 hw (by decide), fits_mono hfit (by omega)⟩)
        fun c ⟨hc, ht1, _⟩ => by
          have hP : c.data.regs rPos = p1 := hc.reg_pos.trans hs_pos
          have hkeep := execs_avoidRegs [regHp, regFp, rW, rMask, rEnd, rDepth, rMode, rAcc, rShift] skipBytesAdvSync c (by rfl)
          have hmem : (execs skipBytesAdvSync c).data.mem = c.data.mem := execs_noStore skipBytesAdvSync c (by rfl)
          exact ⟨spqrCore_sameMem hc (execs_queries skipBytesAdvSync c) hmem
              (hkeep regHp (by decide)) (hkeep regFp (by decide)) (hkeep rW (by decide)) (hkeep rMask (by decide))
              ((hkeep rEnd (by decide)).trans hc.reg_end) (by det_simp [skipBytesAdvSync, hP, ht1, pos'])
              ((hkeep rDepth (by decide)).trans hc.reg_depth) ((hkeep rMode (by decide)).trans hc.reg_mode)
              ((hkeep rAcc (by decide)).trans hc.reg_acc) ((hkeep rShift (by decide)).trans hc.reg_shift)
              (hPosLe := by rw [hs_pos]; dsimp only [pos']; omega),
            fun _ => by
              have hm_src : c.data.mem (x + 1 + (9 * pos') / w) = m0 (x + 1 + (9 * pos') / w) := hc.mem_low _ hx_le
              det_simp [SmBufSync, skipBytesAdvSync, hc.reg_hp, hc.reg_w, hc.reg_mask, hP, ht1, hc.x1_slot, pos', hm_src]⟩
    exact vIteF hb hAdv
      (fun c _ ⟨hc, ht1, _⟩ => by simp only [condHolds, decide_eq_false_iff_not]; rw [ht1, hc.reg_mode, encMT, ite_eq_left hs_mode]; exact hv0)
      (ht := by simp [hv0])

/-- Generic `subPosPre ++ iteCode (.lt t3 t1) okArm spqrFailCode (o + 1)` guard:
takes `16` steps to `spqrMFail` when `sPre.curEnd - p1 < val`, else `tOk + 3` steps via `okArm`. -/
private theorem subPos_ite_det (okArm : List (RAMInstr numRegs)) (o len le tOk tBound : Nat)
    (hb : BlockAt p o (subPosPre ++ iteCode (.lt t3 t1) okArm spqrFailCode (o + 1)))
    {fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {sPre sOut : SpqrMState} {p1 val : Nat}
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * topEnd + 3200))
    (hce : sPre.curEnd ≤ topEnd) (hp1_ce : p1 ≤ sPre.curEnd)
    (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0)
    (hFail_eq : sPre.curEnd - p1 < val →
      sOut = spqrMFail topEnd { sPre with pos := p1, acc := 0, shift := 0, mode := 0 })
    (hFail_t : sPre.curEnd - p1 < val → 16 ≤ tBound)
    (hOk : ¬ (sPre.curEnd - p1 < val) →
      (∃ gOk, DetB (spec := spec) w M p ((o + 1) + 1) le
        (ValPre w fp hp x topEnd q0 m0 sPre p1 val) gOk
        (fun _ c' => ValPost w fp hp x topEnd q0 m0 sOut c') tOk) ∧
      tOk + 3 ≤ tBound)
    (hle : okArm.length = le := by simp; try omega)
    (hlen : 1 + (le + 2 + 14) = len := by simp; try omega) :
    ∃ g, DetB (spec := spec) w M p o len
      (ValPre w fp hp x topEnd q0 m0 sPre p1 val) g
      (fun _ c' => ValPost w fp hp x topEnd q0 m0 sOut c') tBound := by
  let Mid : RAMCfg numRegs → Prop := fun c1 =>
    ValPre w fp hp x topEnd q0 m0 sPre p1 val c1 ∧ c1.data.regs t3 = sPre.curEnd - p1
  have hSub : ∃ g, DetB (spec := spec) w M p o 1
      (ValPre w fp hp x topEnd q0 m0 sPre p1 val) g (fun _ c1 => Mid c1) 1 :=
    vStr hb.left (fun c ⟨hc, _⟩ => by det_simp [subPosPre, hc.reg_depth, hc.reg_pos]; fits_close)
      fun c ⟨hc, hfp_b, hmhp_b, ht1, hsync⟩ =>
        ⟨⟨core_set_t23 hc t3 (Or.inr rfl) _, by det_simp [subPosPre]; exact hfp_b, hmhp_b,
          by det_simp [subPosPre, ht1], fun hp_lt => smBufSync_of_eq (hsync hp_lt) rfl rfl rfl⟩,
          by det_simp [subPosPre, hc.reg_depth, hc.reg_pos]⟩
  by_cases hrem : sPre.curEnd - p1 < val
  · have hF := spqrFail_det (spec := spec) (M := M) (fp := fp) (hp := hp) (x := x) (q0 := q0)
      (m0 := m0) (p1 := p1) (val := val) ((o + 1) + le + 2) (iteThenBlk hb.right (ho := by simp [subPosPre, hle]))
      hw hfit (le_trans hp1_ce hce) hsh0 ha0
    rw [← hFail_eq hrem] at hF
    have ht16 := hFail_t hrem
    exact vSeq hSub (vIteT' (L := le + 2 + 14) hb.right ⟨_, hF⟩
      (fun _ _ ⟨⟨_, _, _, ht1, _⟩, ht3⟩ => by simp only [condHolds, decide_eq_true_eq]; rw [ht3, ht1]; exact hrem)
      (fun _ _ ⟨hv, _⟩ => hv) (by simp [subPosPre, hle]) rfl (by rw [hle]) le_rfl) rfl hlen (by omega)
  · obtain ⟨hOkD, htOk⟩ := hOk hrem
    exact vSeq hSub (vIteF' (L := le + 2 + 14) hb.right hOkD
      (fun _ _ ⟨⟨_, _, _, ht1, _⟩, ht3⟩ => by simp only [condHolds, decide_eq_false_iff_not]; rw [ht3, ht1]; exact hrem)
      (fun _ _ ⟨hv, _⟩ => hv) (fun _ _ h => h) hle (by simp [spqrFailCode_length]) le_rfl) rfl hlen (by omega)

/-- `mode = 1` leaf (`c0_rMode`, 1 instr, 1 step). -/
private theorem mode1_c0_det (o : Nat) (hb : BlockAt p o c0_rMode)
    {fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {sPre : SpqrMState} {p1 val : Nat}
    (hw : 64 ≤ w) (hm1 : sPre.mode = 1) (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0) :
    ∃ g, DetB (spec := spec) w M p o 1
      (ValPre w fp hp x topEnd q0 m0 sPre p1 val) g
      (fun _ c' => ValPost w fp hp x topEnd q0 m0 (spqrValRamOut topEnd p1 val sPre) c') 1 := by
  rw [show spqrValRamOut topEnd p1 val sPre = { sPre with pos := p1, acc := 0, shift := 0, mode := 0 } by
    simp [spqrValRamOut, spqrFinishVal, hm1]]
  exact vStr hb (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩) fun c ⟨hc, _, _, _, hsync⟩ =>
    ⟨core_clr_mode hc hc.queries_eq hsh0 ha0 (execs_keep_lt13_neMode (code := c0_rMode) (c := c) (by rfl))
      (by det_simp [c0_rMode]), fun hp_lt => smBufSync_avoid (hsync hp_lt) (by rfl)⟩

/-- `mode = 6` leaf (`valBoolCode o`, 11 instrs, 10 steps). -/
private theorem mode6_det (o : Nat) (hb : BlockAt p o (valBoolCode o))
    {fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {sPre : SpqrMState} {p1 val : Nat}
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * topEnd + 3200))
    (hInv : SpqrMInv topEnd sPre) (hm6 : sPre.mode = 6) (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0) :
    ∃ g, DetB (spec := spec) w M p o 11
      (ValPre w fp hp x topEnd q0 m0 sPre p1 val) g
      (fun _ c' => ValPost w fp hp x topEnd q0 m0 (spqrValRamOut topEnd p1 val sPre) c') 10 := by
  have htgt : sPre.target = 103 := (hInv.mt_ok.2.2.2.2.2.1 hm6).1
  have hstk4 : sPre.msgStk.length ≤ 4 := by rw [validMsgTiers_len hInv.tiers_ok]; exact spqrMInv_msgDepth_le hInv
  set bv := if val = 0 then 0 else 1
  rw [show spqrValRamOut topEnd p1 val sPre =
      { sPre with pos := p1, acc := 0, shift := 0, mode := 0, slots := setSlot sPre.slots 103 bv } by
    simp [spqrValRamOut, spqrFinishVal, hm6, htgt, bv]]
  have hbSt : BlockAt p (o + 3) valBoolStore := by simpa only [valBoolClamp_length] using hb.right
  let MidB : RAMCfg numRegs → Prop := fun c1 =>
    SpqrCoreInv w fp hp x topEnd q0 m0 { sPre with pos := p1 } c1.queries c1.data.regs c1.data.mem ∧
    c1.data.regs t1 = bv ∧ (p1 < topEnd → SmBufSync w x m0 p1 c1)
  have hCl : ∃ gCl, DetB (spec := spec) w M p o 3 (ValPre w fp hp x topEnd q0 m0 sPre p1 val) gCl (fun _ c1 => MidB c1) 2 := by
    by_cases hv0 : val = 0
    · exact vIteF hb.left (vStr (iteElseBlk hb.left) (fun _ _ => trivial) fun _ ⟨hc, _, _, ht1, hsync⟩ =>
          ⟨hc, by simpa [bv, hv0] using ht1, hsync⟩)
        (fun c _ ⟨hc, _, _, ht1, _⟩ => by simp only [condHolds, decide_eq_false_iff_not]; rw [hc.reg_shift, hsh0, ht1, hv0]; omega)
    · exact vIteT hb.left (vStr (iteThenBlk hb.left) (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩) fun c ⟨hc, _, _, _, hsync⟩ =>
          ⟨core_keep_regs hc hc.queries_eq (execs_keep_lt13 (code := c1_t1) (c := c) (by rfl)),
            by det_simp [c1_t1, bv, hv0], fun hp_lt => smBufSync_avoid (hsync hp_lt) (by rfl)⟩)
        (fun c _ ⟨hc, _, _, ht1, _⟩ => by simp only [condHolds, decide_eq_true_eq]; rw [hc.reg_shift, hsh0, ht1]; omega)
  exact vSeq hCl (vStr hbSt (fun c1 ⟨hc, _, _⟩ => by det_simp [valBoolStore, hc.reg_hp]; and_intros <;> fits_close)
    fun c1 ⟨hc, ht1, hsync⟩ => exec_val_v1_scalar hc hsync hsh0 ha0 (by unfold isV1ScalarSlot; omega) hstk4 (by rfl)
      (by det_simp [valBoolStore, hc.reg_hp, ht1, show hp ≠ hp + 103 by omega, show hp + 103 + 49 = hp + 49 + 103 by omega])
      (by det_simp [valBoolStore]))

/-- `mode = 5` subtree (`valU64Disp o`, 22 instrs, `≤ 14` steps). -/
private theorem mode5_det (o : Nat) (hb : BlockAt p o (valU64Disp o))
    {fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {sPre : SpqrMState} {p1 val : Nat}
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * topEnd + 3200))
    (hInv : SpqrMInv topEnd sPre) (hm5 : sPre.mode = 5) (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0) :
    ∃ g, DetB (spec := spec) w M p o 22
      (ValPre w fp hp x topEnd q0 m0 sPre p1 val) g
      (fun _ c' => ValPost w fp hp x topEnd q0 m0 (spqrValRamOut topEnd p1 val sPre) c') 14 := by
  have hstk4 : sPre.msgStk.length ≤ 4 := by rw [validMsgTiers_len hInv.tiers_ok]; exact spqrMInv_msgDepth_le hInv
  rw [show spqrValRamOut topEnd p1 val sPre =
      { sPre with pos := p1, acc := 0, shift := 0, mode := 0, slots := setSlot sPre.slots sPre.target val } by
    simp [spqrValRamOut, spqrFinishVal, hm5]]
  rcases hInv.mt_ok.2.2.2.2.1 hm5 with ht12 | ht15 | ⟨ht83, _⟩
  · exact vConstT hb hw
      (vStr (iteThenBlk hb.right) (fun c ⟨hc, _⟩ => by det_simp [valU64_12, hc.reg_hp]; and_intros <;> fits_close)
        fun c ⟨hc, _, _, ht1, hsync⟩ => exec_val_low_slot (k := sPre.target) (v := val) hc hsync hsh0 ha0
          (Or.inr ⟨by omega, by omega⟩) (by rfl) (by det_simp [valU64_12, hc.reg_hp, ht1, ht12]) (by det_simp [valU64_12]))
      (fun c ⟨hc, _⟩ hrK => by simp only [condHolds, decide_eq_true_eq]; rw [hc.reg_mode, encMT_with_pos, hrK]; simp [encMT, hm5, ht12])
  · have hbHi : BlockAt p (o + 2) (valU64Hi (o + 2)) := iteElseBlk hb.right
    exact vConstF hb hw (vConstT (tB := 6) hbHi hw
      (vStr (iteThenBlk hbHi.right) (fun c ⟨hc, _⟩ => by det_simp [valU64_15, hc.reg_hp]; and_intros <;> fits_close)
        fun c ⟨hc, _, _, ht1, hsync⟩ => exec_val_low_slot (k := sPre.target) (v := val) hc hsync hsh0 ha0
          (Or.inr ⟨by omega, by omega⟩) (by rfl) (by det_simp [valU64_15, hc.reg_hp, ht1, ht15]) (by det_simp [valU64_15]))
      (fun c ⟨hc, _⟩ hrK => by simp only [condHolds, decide_eq_true_eq]; rw [hc.reg_mode, encMT_with_pos, hrK]; simp [encMT, hm5, ht15]))
      (fun c ⟨hc, _⟩ hrK => by simp only [condHolds, decide_eq_false_iff_not]; rw [hc.reg_mode, encMT_with_pos, hrK]; simp [encMT, hm5, ht15])
  · have hbHi : BlockAt p (o + 2) (valU64Hi (o + 2)) := iteElseBlk hb.right
    exact vConstF hb hw (vConstF (tB := 11) hbHi hw
      (vStr (iteElseBlk hbHi.right) (fun c ⟨hc, _⟩ => by det_simp [valU64_83, hc.reg_hp]; and_intros <;> fits_close)
        fun c ⟨hc, _, _, ht1, hsync⟩ => exec_val_v1_scalar (k := sPre.target) (v := val) hc hsync hsh0 ha0
          (by unfold isV1ScalarSlot; omega) hstk4 (by rfl)
          (by det_simp [valU64_83, hc.reg_hp, ht1, ht83, show hp ≠ hp + 83 by omega, show hp + 83 + 49 = hp + 49 + 83 by omega])
          (by det_simp [valU64_83]))
      (fun c ⟨hc, _⟩ hrK => by simp only [condHolds, decide_eq_false_iff_not]; rw [hc.reg_mode, encMT_with_pos, hrK]; simp [encMT, hm5, ht83]))
      (fun c ⟨hc, _⟩ hrK => by simp only [condHolds, decide_eq_false_iff_not]; rw [hc.reg_mode, encMT_with_pos, hrK]; simp [encMT, hm5, ht83])

/-- `mode = 4` subtree (`valU32Code o`, 29 instrs, `≤ 19` steps). -/
private theorem mode4_det (o : Nat) (hb : BlockAt p o (valU32Code o))
    {fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {sPre : SpqrMState} {p1 val : Nat}
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * topEnd + 3200))
    (hInv : SpqrMInv topEnd sPre) (hTc : spqrTargetCtxInv sPre)
    (hm4 : sPre.mode = 4) (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0) :
    ∃ g, DetB (spec := spec) w M p o 29
      (ValPre w fp hp x topEnd q0 m0 sPre p1 val) g
      (fun _ c' => ValPost w fp hp x topEnd q0 m0 (spqrValRamOut topEnd p1 val sPre) c') 19 := by
  have hstk4 : sPre.msgStk.length ≤ 4 := by rw [validMsgTiers_len hInv.tiers_ok]; exact spqrMInv_msgDepth_le hInv
  have h19 := hInv.link_cnt.1; have hidx4 := hInv.link_cnt.2.1
  set v32 := val % 2 ^ 32
  rw [show spqrValRamOut topEnd p1 val sPre =
      { sPre with pos := p1, acc := 0, shift := 0, mode := 0, slots := setSlot sPre.slots sPre.target v32 } by
    simp [spqrValRamOut, spqrFinishVal, hm4, v32]]
  have hbKind : BlockAt p (o + 6) (valU32KindIte (o + 6)) := hb.right
  let MidU : RAMCfg numRegs → Prop := fun c1 =>
    SpqrCoreInv w fp hp x topEnd q0 m0 { sPre with pos := p1 } c1.queries c1.data.regs c1.data.mem ∧
    c1.data.regs t1 = v32 ∧ c1.data.regs t3 = 211 ∧ (p1 < topEnd → SmBufSync w x m0 p1 c1)
  have hMask : ∃ g, DetB (spec := spec) w M p o 6 (ValPre w fp hp x topEnd q0 m0 sPre p1 val) g (fun _ c1 => MidU c1) 6 :=
    vStr hb.left (fun c _ => by
        have hv32_lt : (c.data.regs t1 &&& (1 <<< 32 - 1)) < 2 ^ 64 := by
          rw [show 1 <<< 32 - 1 = 2 ^ 32 - 1 by decide, and_two_pow_sub_one]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
        det_simp [valU32MaskPre]; and_intros <;> fits_close)
      fun c ⟨hc, _, _, ht1, hsync⟩ =>
        ⟨core_keep_regs hc ((execs_queries valU32MaskPre c).trans hc.queries_eq) (execs_keep_lt13 (code := valU32MaskPre) (c := c) (by rfl)),
          by det_simp [valU32MaskPre, ht1, show 1 <<< 32 - 1 = 2 ^ 32 - 1 by decide, and_two_pow_sub_one, v32],
          by det_simp [valU32MaskPre], fun hp_lt => smBufSync_avoid (hsync hp_lt) (by rfl)⟩
  by_cases hlink : 20 ≤ sPre.target ∧ sPre.target < 80
  · have htc4 := hTc.2.1 ⟨hm4, hlink.1, hlink.2⟩
    have hrM_gt : 211 < encMT (hp + 400 + 3 * topEnd) { sPre with pos := p1 } := by
      rw [encMT_with_pos]; simp only [encMT, hm4, hlink, and_self, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> decide
    have hrM_le : encMT (hp + 400 + 3 * topEnd) { sPre with pos := p1 } ≤ 218 := by
      rw [encMT_with_pos]; simp only [encMT, hm4, hlink, and_self, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> decide
    have hoff_eq : 12 * sPre.curLinkIdx + (encMT (hp + 400 + 3 * topEnd) { sPre with pos := p1 } - 191) = sPre.target := by
      rw [encMT_with_pos]
      have hidx_c : sPre.curLinkIdx = 0 ∨ sPre.curLinkIdx = 1 ∨ sPre.curLinkIdx = 2 ∨ sPre.curLinkIdx = 3 ∨ sPre.curLinkIdx = 4 := by omega
      rcases htc4 with ht | ht <;> rcases hidx_c with hi | hi | hi | hi | hi <;> simp [encMT, hm4, hlink, ht, hi]
    exact vSeq hMask (vIteT (tB := 13) hbKind
      (vStr (iteThenBlk hbKind) (fun c1 ⟨hc, _⟩ => by
          det_simp [valU32LinkCode, hc.reg_hp, hc.link_slot, hc.reg_mode]
          and_intros <;> first | exact fits_64 hw (by omega) | exact fits_mono hfit (by omega))
        fun c1 ⟨hc, ht1, _, hsync⟩ =>
          exec_val_low_slot hc hsync hsh0 ha0 (Or.inr ⟨by omega, by omega⟩) (by rfl)
            (by det_simp [valU32LinkCode, hc.reg_hp, hc.link_slot, hc.reg_mode, ht1,
              show (hp + 12 * sPre.curLinkIdx) + (encMT (hp + 400 + 3 * topEnd) { sPre with pos := p1 } - 191) = hp + sPre.target by omega])
            (by det_simp [valU32LinkCode]))
      (fun _ _ ⟨hc, _, ht3, _⟩ => by simp only [condHolds, decide_eq_true_eq]; rw [ht3, hc.reg_mode]; exact hrM_gt))
  · have hm4_cases := hInv.mt_ok.2.2.2.1 hm4
    have ht_cases : ((1 ≤ sPre.target ∧ sPre.target ≤ 8) ∨ (10 ≤ sPre.target ∧ sPre.target ≤ 18)) ∨
        (sPre.target = 96 ∨ sPre.target = 100 ∨ sPre.target = 101) := by omega
    have hrM_eq : encMT (hp + 400 + 3 * topEnd) { sPre with pos := p1 } = 110 + sPre.target := by simp [encMT, hm4, hlink]
    have hbDir : BlockAt p (o + 7) (valU32Direct (o + 7)) := iteElseBlk hbKind
    have hbDSt : BlockAt p (o + 12) (valU32StampIte (o + 12)) := hbDir.right
    let MidD : RAMCfg numRegs → Prop := fun c2 =>
      c2.queries = q0 ∧ c2.data.regs t2 = hp + sPre.target ∧ c2.data.regs t3 = 205 ∧
      c2.data.regs rMode = 110 + sPre.target ∧
      ∃ c1, MidU c1 ∧ c2.data.mem = Function.update c1.data.mem (hp + sPre.target) v32 ∧
        (∀ u : Fin numRegs, u.val < 13 → c2.data.regs u = c1.data.regs u)
    have hDP : ∃ g, DetB (spec := spec) w M p (o + 7) 5 MidU g (fun _ c2 => MidD c2) 5 :=
      vStr hbDir.left (fun c1 ⟨hc, _⟩ => by det_simp [valU32DirectPre, hc.reg_hp, hc.reg_mode, hrM_eq]; and_intros <;> fits_close)
        fun c1 hmU => by
          have ⟨hc, ht1, _, _⟩ := hmU; have hkeep := execs_keep_lt13 (code := valU32DirectPre) (c := c1) (by rfl)
          exact ⟨(execs_queries valU32DirectPre c1).trans hc.queries_eq,
            by det_simp [valU32DirectPre, hc.reg_hp, hc.reg_mode, hrM_eq]; omega,
            by det_simp [valU32DirectPre], (hkeep rMode (by decide)).trans (hc.reg_mode.trans hrM_eq),
            c1, hmU, by det_simp [valU32DirectPre, hc.reg_hp, hc.reg_mode, hrM_eq, ht1, show 110 + sPre.target - 110 = sPre.target by omega], hkeep⟩
    have hStIte : ∃ gS, DetB (spec := spec) w M p (o + 12) 8 MidD gS
        (fun _ c' => ValPost w fp hp x topEnd q0 m0 { sPre with pos := p1, acc := 0, shift := 0, mode := 0, slots := setSlot sPre.slots sPre.target v32 } c') 6 := by
      rcases ht_cases with hlow | hv1_t
      · exact vIteF hbDSt (vStr (iteElseBlk hbDSt) (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩) fun c2 ⟨hq2, _, _, _, c1, ⟨hc, _, _, hsync⟩, hmem2, hkeep2⟩ => by
            have hkeep' : ∀ u : Fin numRegs, u.val < 13 → u ≠ rMode → (execs c0_rMode c2).data.regs u = c1.data.regs u :=
              fun u hu hne => (execs_keep_lt13_neMode (by rfl) u hu hne).trans (hkeep2 u hu)
            have hc' := core_upd_low_slot (core_reset_ash hc ((execs_queries c0_rMode c2).trans hq2) hsh0 ha0) (k := sPre.target) (v := v32) (by omega) hkeep' (by det_simp [c0_rMode])
            rw [← (execs_noStore c0_rMode c2 (by rfl)).trans hmem2] at hc'
            exact ⟨hc', fun hp_lt => smBufSync_of_eq (hsync hp_lt) (hkeep' rPtr (by decide) (by decide)) (hkeep' rBuf (by decide) (by decide)) (hkeep' rRem (by decide) (by decide))⟩)
          (fun _ _ ⟨_, _, ht3, hrM2, _⟩ => by simp only [condHolds, decide_eq_false_iff_not]; rw [ht3, hrM2]; omega)
      · exact vIteT hbDSt (vStr (iteThenBlk hbDSt) (fun c2 ⟨_, ht2, _, _, c1, ⟨hc, _⟩, _, hkeep2⟩ => by
            have hH : c2.data.regs regHp = hp := (hkeep2 regHp (by decide)).trans hc.reg_hp
            det_simp [valU32StampTail, hH, ht2]; and_intros <;> fits_close)
          fun c2 ⟨hq2, ht2, _, _, c1, ⟨hc, _, _, hsync⟩, hmem2, hkeep2⟩ => by
            have hH : c2.data.regs regHp = hp := (hkeep2 regHp (by decide)).trans hc.reg_hp
            have hkeep' : ∀ u : Fin numRegs, u.val < 13 → u ≠ rMode → (execs valU32StampTail c2).data.regs u = c1.data.regs u :=
              fun u hu hne => (execs_keep_lt13_neMode (by rfl) u hu hne).trans (hkeep2 u hu)
            have hc' := core_upd_v1_scalar (core_reset_ash hc ((execs_queries valU32StampTail c2).trans hq2) hsh0 ha0)
              (k := sPre.target) (v := v32) (by unfold isV1ScalarSlot; omega) hstk4 hkeep' (by det_simp [valU32StampTail])
            have hmem' : (execs valU32StampTail c2).data.mem = Function.update (Function.update c1.data.mem (hp + sPre.target) v32) (hp + 49 + sPre.target) (c1.data.mem hp) := by
              det_simp [valU32StampTail, hH, ht2, hmem2, show hp ≠ hp + sPre.target by omega, show hp + sPre.target + 49 = hp + 49 + sPre.target by omega]
            rw [← hmem'] at hc'
            exact ⟨hc', fun hp_lt => smBufSync_of_eq (hsync hp_lt) (hkeep' rPtr (by decide) (by decide)) (hkeep' rBuf (by decide) (by decide)) (hkeep' rRem (by decide) (by decide))⟩)
          (fun _ _ ⟨_, _, ht3, hrM2, _⟩ => by simp only [condHolds, decide_eq_true_eq]; rw [ht3, hrM2]; omega)
    exact vSeq hMask (vIteF (tB := 13) hbKind (vSeq hDP hStIte)
      (fun _ _ ⟨hc, _, ht3, _⟩ => by simp only [condHolds, decide_eq_false_iff_not]; rw [ht3, hc.reg_mode, hrM_eq]; omega))

/-- `mode = 8` subtree (`mode8Disp o`, 45 instrs). -/
private theorem mode8_det (o : Nat) (hb : BlockAt p o (mode8Disp o))
    {hb0 fp hp x q0 : Nat} {m0 : Nat → Nat} {bs : Bytes} {sPre : SpqrMState} {p1 val : Nat}
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hfit : Fits w (hp + 9 * bs.length + 3200)) (hInv : SpqrMInv bs.length sPre)
    (hm8 : sPre.mode = 8) (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0)
    (hp1_eq : p1 = sPre.pos + 1) (hlt_ce : sPre.pos < sPre.curEnd) :
    let tB := if sPre.curEnd - p1 < val then 16 else if val = 0 then 15 else 31
    ∃ g, DetB (spec := spec) w M p o 45
      (ValPre w fp hp x bs.length q0 m0 sPre p1 val) g
      (fun _ c' => ValPost w fp hp x bs.length q0 m0 (spqrValRamOut bs.length p1 val sPre) c') tB := by
  dsimp only
  have hce : sPre.curEnd ≤ bs.length := spqrMInv_curEnd_le hInv
  refine subPos_ite_det (mode8OkBlock (o + 2)) o 45 28 (if val = 0 then 12 else 28) _
    hb hw hfit hce (by omega) hsh0 ha0 (fun hrem => by simp [spqrValRamOut, spqrFinishVal, hm8, hrem])
    (fun hrem => by simp [hrem]) (fun hrem => ?_)
  have hval_le : p1 + val ≤ bs.length := by omega
  have hbOk : BlockAt p (o + 2) (mode8OkBlock (o + 2)) := iteElseBlk hb.right
  have hbSk : BlockAt p (o + 13) (skipBytesTail (o + 13)) := by simpa only [mode8WriteCode_length, Nat.add_assoc] using hbOk.right
  set sl : SliceRef := ⟨p1, val⟩
  let sMid : SpqrMState :=
    let s0 := { sPre with pos := p1, acc := 0, shift := 0, mode := 0 }
    if sPre.target = 0 then { s0 with encPtsRev := sl :: sPre.encPtsRev }
    else if sPre.target = 1 then { s0 with encPolysRev := sl :: sPre.encPolysRev }
    else { s0 with decPtsRev := sl :: sPre.decPtsRev }
  have hsMid_pos : sMid.pos = p1 := by dsimp only [sMid]; split_ifs <;> rfl
  have hsMid_mode : sMid.mode = 0 := by dsimp only [sMid]; split_ifs <;> rfl
  have hsOut_eq : { sMid with pos := p1 + val } = spqrValRamOut bs.length p1 val sPre := by
    simp only [spqrValRamOut, spqrFinishVal, hm8, Nat.reduceEqDiff, hrem, ↓reduceIte, sMid, sl]; split_ifs <;> rfl
  let MidW : RAMCfg numRegs → Prop := fun c1 =>
    SpqrCoreInv w fp hp x bs.length q0 m0 sMid c1.queries c1.data.regs c1.data.mem ∧
    c1.data.regs t1 = val ∧ (p1 < bs.length → SmBufSync w x m0 p1 c1)
  have hWr : ∃ g, DetB (spec := spec) w M p (o + 2) 11 (ValPre w fp hp x bs.length q0 m0 sPre p1 val) g (fun _ c1 => MidW c1) 11 := by
    have hm8_tgt := hInv.mt_ok.2.2.2.2.2.2.2 hm8
    refine vStr hbOk.left (fun c ⟨hc, hfp_b, _, _, _⟩ => by
        have hrM_le : encMT (hp + 400 + 3 * bs.length) { sPre with pos := p1 } ≤ 102 := by
          rw [encMT_with_pos]; simp only [encMT, hm8, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> decide
        det_simp [mode8WriteCode, hc.reg_hp, hc.reg_mode]; and_intros <;> fits_close)
      fun c ⟨hc, hfp_b, _, ht1, hsync⟩ => by
        set c1 := execs mode8WriteCode c; set fp0 := c.data.regs regFp
        have hfp0_lo : hp + 256 ≤ fp0 := hc.hp_dyn_lo; have hfp3_hi : fp0 + 3 ≤ hp + 256 + 3 * p1 := by omega
        set headOff := if sPre.target = 0 then 97 else if sPre.target = 1 then 98 else 102
        have hrM_eq : encMT (hp + 400 + 3 * bs.length) { sPre with pos := p1 } = headOff := by rw [encMT_with_pos]; simp [encMT, hm8, headOff]
        have hhead_rng : headOff = 97 ∨ headOff = 98 ∨ headOff = 102 := by dsimp only [headOff]; split_ifs <;> omega
        have hmem : c1.data.mem = Function.update (Function.update (Function.update
            (Function.update c.data.mem (hp + headOff) fp0) fp0 p1) (fp0 + 1) val) (fp0 + 2) (c.data.mem (hp + headOff)) := by
          det_simp [c1, mode8WriteCode, hc.reg_hp, hc.reg_mode, hrM_eq, hc.reg_pos, ht1, fp0, show fp0 + 1 + 1 = fp0 + 2 by omega]
        have hkeep := execs_avoidRegs [regHp, rW, rMask, rEnd, rPos, rDepth, rAcc, rShift, rPtr, rBuf, rRem] mode8WriteCode c (by rfl)
        have hfp1 : c1.data.regs regFp = fp0 + 3 := by det_simp [c1, mode8WriteCode, fp0, Nat.add_assoc]
        have hupd : ∀ a, a ≠ hp + headOff → a ≠ fp0 → a ≠ fp0 + 1 → a ≠ fp0 + 2 → c1.data.mem a = c.data.mem a :=
          fun a h1 h2 h3 h4 => by rw [hmem, Function.update_of_ne h4, Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]
        have hgd0 : sPre.grpDepth = 0 := hInv.mt_ok.2.1 (by omega)
        have hfields : (∀ k, sMid.slots k = sPre.slots k) ∧ sMid.ctx = sPre.ctx ∧ sMid.grpDepth = 0 ∧
            sMid.msgDepth = sPre.msgDepth ∧ sMid.curEnd = sPre.curEnd ∧ sMid.msgStk = sPre.msgStk ∧
            sMid.shift = 0 ∧ sMid.acc = 0 ∧ sMid.err = sPre.err ∧ sMid.curLinkIdx = sPre.curLinkIdx := by
          dsimp only [sMid]; split_ifs <;> exact ⟨fun _ => rfl, rfl, hgd0, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨hsl_eq, hsMid_ctx, hsMid_gd, hsMid_md, hsMid_ce, hsMid_stk, hsMid_sh, hsMid_acc, hsMid_err, hsMid_idx⟩ := hfields
        have hv1 := hc.v1_rel
        have hsc_pres : ∀ {ptr xs}, SliceChain c.data.mem (hp + 256) fp0 ptr xs → SliceChain c1.data.mem (hp + 256) (fp0 + 3) ptr xs :=
          fun hch => SliceChain_mono_hi (by omega) (SliceChain_of_agree (fun a h1 h2 => hupd a (by omega) (by omega) (by omega) (by omega)) hch)
        have hcons_chain : ∀ {xs}, SliceChain c.data.mem (hp + 256) fp0 (c.data.mem (hp + headOff)) xs →
            SliceChain c1.data.mem (hp + 256) (fp0 + 3) (c1.data.mem (hp + headOff)) (sl :: xs) := fun hch => by
          have hhd : c1.data.mem (hp + headOff) = fp0 := by rw [hmem]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self]
          rw [hhd]
          exact ⟨hfp0_lo, le_rfl, by dsimp only [sl]; rw [hmem]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self],
            by dsimp only [sl]; rw [hmem]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self],
            by rw [show c1.data.mem (fp0 + 2) = c.data.mem (hp + headOff) by rw [hmem, Function.update_self]]; exact hsc_pres hch⟩
        have hstk4 : sPre.msgStk.length ≤ 4 := by rw [validMsgTiers_len hInv.tiers_ok]; exact spqrMInv_msgDepth_le hInv
        refine ⟨spqrCore_updMem hc (fun a => a = hp + headOff ∨ a = fp0 ∨ a = fp0 + 1 ∨ a = fp0 + 2)
            (fun a ha => hupd a (fun h => ha (Or.inl h)) (fun h => ha (Or.inr (Or.inl h)))
              (fun h => ha (Or.inr (Or.inr (Or.inl h)))) (fun h => ha (Or.inr (Or.inr (Or.inr h)))))
            (fun a ha => by rcases ha with h | h | h | h <;> omega) (fun a ha => by rcases ha with h | h | h | h <;> omega)
            (fun a ha => by rcases ha with h | h | h | h <;> omega)
            (execs_queries mode8WriteCode c) ((hkeep regHp (by decide)).trans hc.reg_hp)
            (by rw [hfp1]; omega) (by rw [hfp1, hsMid_pos]; exact hfp3_hi)
            ((hkeep rW (by decide)).trans hc.reg_w) ((hkeep rMask (by decide)).trans hc.reg_mask)
            (by rw [hkeep rEnd (by decide), hsMid_md]; exact hc.reg_end) (by rw [hkeep rPos (by decide), hsMid_pos]; exact hc.reg_pos)
            (by rw [hkeep rDepth (by decide), hsMid_ce]; exact hc.reg_depth) (by rw [encMT, ite_eq_left hsMid_mode]; det_simp [c1, mode8WriteCode])
            (by rw [hkeep rAcc (by decide)]; simpa [encCtx, hsMid_gd, hsMid_ctx, hsl_eq, hgd0] using hc.reg_acc)
            (by rw [hkeep rShift (by decide), hsMid_sh]; exact hc.reg_shift.trans hsh0)
            (fun k h1 h2 => by rw [hsl_eq, hupd _ (by omega) (by omega) (by omega) (by omega)]; exact hc.vn_slots k h1 h2)
            (fun k h1 h2 => by rw [hsl_eq, hupd _ (by omega) (by omega) (by omega) (by omega)]; exact hc.ch_slots k h1 h2)
            (by rw [hsMid_acc, hupd _ (by omega) (by omega) (by omega) (by omega)]; exact hc.acc_slot.trans ha0)
            (by rw [hsMid_err, hupd _ (by omega) (by omega) (by omega) (by omega)]; exact hc.err_slot)
            (fun h => absurd hsMid_gd h) (by rw [hsMid_idx, hupd _ (by omega) (by omega) (by omega) (by omega)]; exact hc.link_slot)
            (by rw [hsl_eq, hsMid_stk]; exact MsgStkMem_of_agree hc.msg_stk (fun a h1 h2 => hupd a (by omega) (by omega) (by omega) (by omega)))
            (fun j _ h2 => by rw [hsMid_gd] at h2; omega)
            (by
              rw [hfp1]
              refine
                { gen_pos := by rw [hupd hp (by omega) (by omega) (by omega) (by omega), hsMid_pos]; exact hv1.gen_pos
                  slot80 := by rw [hupd _ (by omega) (by omega) (by omega) (by omega), hsl_eq]; exact hv1.slot80
                  slot81 := by rw [hupd _ (by omega) (by omega) (by omega) (by omega), hsl_eq]; exact hv1.slot81
                  stamps_le := fun k hk1 hk2 => by rw [hupd _ (by omega) (by omega) (by omega) (by omega), hupd hp (by omega) (by omega) (by omega) (by omega)]; exact hv1.stamps_le k hk1 hk2
                  scalars := fun k hk => by
                    have : 82 ≤ k ∧ k ≤ 103 ∧ k ≠ 97 ∧ k ≠ 98 ∧ k ≠ 102 := by unfold isV1ScalarSlot at hk; omega
                    rw [hupd (hp + 49 + k) (by omega) (by omega) (by omega) (by omega), hupd hp (by omega) (by omega) (by omega) (by omega),
                      hupd (hp + k) (by omega) (by omega) (by omega) (by omega), hsl_eq]; exact hv1.scalars k hk
                  enc_le := by rw [hupd _ (by omega) (by omega) (by omega) (by omega), hupd hp (by omega) (by omega) (by omega) (by omega)]; exact hv1.enc_le
                  enc_on := fun h95 => by
                    rw [hsl_eq] at h95; obtain ⟨he, hc97, hc98⟩ := hv1.enc_on h95
                    rw [hupd (hp + 95) (by omega) (by omega) (by omega) (by omega), hupd hp (by omega) (by omega) (by omega) (by omega)]
                    rcases hm8_tgt with ⟨ht01, _⟩ | ⟨ht2, _⟩
                    · rcases (show sPre.target = 0 ∨ sPre.target = 1 by omega) with ht0 | ht1
                      · have hho : headOff = 97 := by simp [headOff, ht0]
                        rw [show sMid.encPtsRev = sl :: sPre.encPtsRev by simp [sMid, ht0], show sMid.encPolysRev = sPre.encPolysRev by simp [sMid, ht0],
                          hupd (hp + 98) (by omega) (by omega) (by omega) (by omega)]
                        exact ⟨he, by rw [← hho]; exact hcons_chain (by rw [hho]; exact hc97), hsc_pres hc98⟩
                      · have hho : headOff = 98 := by simp [headOff, ht1]
                        rw [show sMid.encPtsRev = sPre.encPtsRev by simp [sMid, ht1], show sMid.encPolysRev = sl :: sPre.encPolysRev by simp [sMid, ht1],
                          hupd (hp + 97) (by omega) (by omega) (by omega) (by omega)]
                        exact ⟨he, hsc_pres hc97, by rw [← hho]; exact hcons_chain (by rw [hho]; exact hc98)⟩
                    · have hho : headOff = 102 := by simp [headOff, ht2]
                      rw [show sMid.encPtsRev = sPre.encPtsRev by simp [sMid, ht2], show sMid.encPolysRev = sPre.encPolysRev by simp [sMid, ht2],
                        hupd (hp + 97) (by omega) (by omega) (by omega) (by omega), hupd (hp + 98) (by omega) (by omega) (by omega) (by omega)]
                      exact ⟨he, hsc_pres hc97, hsc_pres hc98⟩
                  enc_off := fun h95 => by
                    rw [hsl_eq] at h95
                    rcases hm8_tgt with ⟨_, _⟩ | ⟨ht2, _⟩
                    · omega
                    · have hho : headOff = 102 := by simp [headOff, ht2]
                      rw [hupd (hp + 95) (by omega) (by omega) (by omega) (by omega), hupd hp (by omega) (by omega) (by omega) (by omega),
                        hupd (hp + 97) (by omega) (by omega) (by omega) (by omega), hupd (hp + 98) (by omega) (by omega) (by omega) (by omega)]
                      exact hv1.enc_off h95
                  dec_le := by rw [hupd _ (by omega) (by omega) (by omega) (by omega), hupd hp (by omega) (by omega) (by omega) (by omega)]; exact hv1.dec_le
                  dec_on := fun h99 => by
                    rw [hsl_eq] at h99; obtain ⟨hd, hc102⟩ := hv1.dec_on h99
                    rw [hupd (hp + 99) (by omega) (by omega) (by omega) (by omega), hupd hp (by omega) (by omega) (by omega) (by omega)]
                    rcases hm8_tgt with ⟨_, _⟩ | ⟨ht2, _⟩
                    · have hho_ne : headOff ≠ 102 := by dsimp only [headOff]; split_ifs <;> omega
                      rw [show sMid.decPtsRev = sPre.decPtsRev by dsimp only [sMid]; split_ifs <;> first | rfl | omega,
                        hupd (hp + 102) (by omega) (by omega) (by omega) (by omega)]
                      exact ⟨hd, hsc_pres hc102⟩
                    · have hho : headOff = 102 := by simp [headOff, ht2]
                      rw [show sMid.decPtsRev = sl :: sPre.decPtsRev by simp [sMid, ht2]]
                      exact ⟨hd, by rw [← hho]; exact hcons_chain (by rw [hho]; exact hc102)⟩
                  dec_off := fun h99 => by
                    rw [hsl_eq] at h99
                    rcases hm8_tgt with ⟨_, _⟩ | ⟨_, _⟩
                    · have hho_ne : headOff ≠ 102 := by dsimp only [headOff]; split_ifs <;> omega
                      rw [hupd (hp + 99) (by omega) (by omega) (by omega) (by omega), hupd hp (by omega) (by omega) (by omega) (by omega),
                        hupd (hp + 102) (by omega) (by omega) (by omega) (by omega)]
                      exact hv1.dec_off h99
                    · omega }),
          by det_simp [c1, mode8WriteCode, ht1],
          fun hp_lt => smBufSync_of_eq (hsync hp_lt) (hkeep rPtr (by decide)) (hkeep rBuf (by decide)) (hkeep rRem (by decide))⟩
  have hSk := skipBytesTail_det (spec := spec) (M := M) (fp := fp) (q0 := q0) (o + 13) hbSk hw hBlob hfit hsMid_pos hsMid_mode hval_le
  rw [hsOut_eq] at hSk
  exact ⟨vSeq hWr hSk (ht := by split_ifs <;> omega), by simp only [hrem, ↓reduceIte]; split_ifs <;> omega⟩

/-- `mode ∈ {2, 7}` OK subtree (`valGe250Ok o`, 54 instrs). -/
private theorem mode2_7_ok_det (o : Nat) (hb : BlockAt p o (valGe250Ok o))
    {hb0 fp hp x q0 : Nat} {m0 : Nat → Nat} {bs : Bytes} {sPre : SpqrMState} {p1 val : Nat}
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hfit : Fits w (hp + 9 * bs.length + 3200))
    (hInv : SpqrMInv bs.length sPre) (hTc : spqrTargetCtxInv sPre)
    (hm27 : sPre.mode = 2 ∨ sPre.mode = 7)
    (hrem : ¬ (sPre.curEnd - p1 < val)) (hval_le : p1 + val ≤ bs.length)
    (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0) :
    let tB := if sPre.mode = 2 then (if val = 0 then 5 else 21) else (if val = 0 then 23 else 39)
    ∃ g, DetB (spec := spec) w M p o 54
      (ValPre w fp hp x bs.length q0 m0 sPre p1 val) g
      (fun _ c' => ValPost w fp hp x bs.length q0 m0 (spqrValRamOut bs.length p1 val sPre) c') tB := by
  dsimp only
  have hstk4 : sPre.msgStk.length ≤ 4 := by rw [validMsgTiers_len hInv.tiers_ok]; exact spqrMInv_msgDepth_le hInv
  have hbHead : BlockAt p o (c361_t2 ++ valGe250Choose (o + 1)) := hb.left
  have hbSk : BlockAt p (o + 37) (skipBytesTail (o + 37)) := by
    simpa only [List.length_append, c361_t2_length, valGe250Choose_length] using hb.right
  let MidT2 : RAMCfg numRegs → Prop := fun c0 => ValPre w fp hp x bs.length q0 m0 sPre p1 val c0 ∧ c0.data.regs t2 = 361
  have hT2 : ∃ g, DetB (spec := spec) w M p o 1 (ValPre w fp hp x bs.length q0 m0 sPre p1 val) g (fun _ c0 => MidT2 c0) 1 :=
    vStr hbHead.left (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩) fun c hv => ⟨valPre_exec_const_t23 hv t2 (Or.inl rfl) 361, by det_simp [c361_t2]⟩
  rcases hm27 with hm2 | hm7
  · let sMid : SpqrMState := { sPre with pos := p1, acc := 0, shift := 0, mode := 0 }
    have hsOut_eq : { sMid with pos := p1 + val } = spqrValRamOut bs.length p1 val sPre := by simp [spqrValRamOut, spqrFinishVal, hm2, hrem, sMid]
    let Mid2 : RAMCfg numRegs → Prop := fun c1 =>
      SpqrCoreInv w fp hp x bs.length q0 m0 sMid c1.queries c1.data.regs c1.data.mem ∧ c1.data.regs t1 = val ∧ (p1 < bs.length → SmBufSync w x m0 p1 c1)
    have hHead : ∃ g, DetB (spec := spec) w M p o 37 (ValPre w fp hp x bs.length q0 m0 sPre p1 val) g (fun _ c1 => Mid2 c1) 4 :=
      vSeq hT2 (vIteF (Post := Mid2) hbHead.right
        (vStr (iteElseBlk hbHead.right) (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩) fun c ⟨⟨hc, _, _, ht1, hsync⟩, _⟩ =>
          ⟨core_clr_mode hc hc.queries_eq hsh0 ha0 (execs_keep_lt13_neMode (code := c0_rMode) (c := c) (by rfl)) (by det_simp [c0_rMode]),
            by det_simp [c0_rMode, ht1], fun hp_lt => smBufSync_avoid (hsync hp_lt) (by rfl)⟩)
        (fun _ _ ⟨⟨hc, _⟩, ht2⟩ => by simp only [condHolds, decide_eq_false_iff_not]; rw [hc.reg_mode, encMT_with_pos, ht2]; simp [encMT, hm2]))
    have hSk := skipBytesTail_det (spec := spec) (M := M) (fp := fp) (q0 := q0) (sMid := sMid) (o + 37) hbSk hw hBlob hfit rfl rfl hval_le
    rw [hsOut_eq] at hSk
    exact vSeq hHead hSk (ht := by simp only [hm2, ↓reduceIte]; split_ifs <;> omega)
  · let sMid : SpqrMState :=
      { sPre with pos := p1, acc := 0, shift := 0, mode := 0,
                  slots := setSlot (setSlot sPre.slots sPre.target p1) (sPre.target + 1) val }
    have hsOut_eq : { sMid with pos := p1 + val } = spqrValRamOut bs.length p1 val sPre := by simp [spqrValRamOut, spqrFinishVal, hm7, hrem, sMid]
    let Mid7 : RAMCfg numRegs → Prop := fun c1 =>
      SpqrCoreInv w fp hp x bs.length q0 m0 sMid c1.queries c1.data.regs c1.data.mem ∧ c1.data.regs t1 = val ∧ (p1 < bs.length → SmBufSync w x m0 p1 c1)
    have hbWr : BlockAt p (o + 4) (valSliceWrite (o + 4)) := iteThenBlk hbHead.right
    have hm7_c := hInv.mt_ok.2.2.2.2.2.2.1 hm7; have h19 := hInv.link_cnt.1; have hidx4 := hInv.link_cnt.2.1
    have hrM_lt361 : encMT (hp + 400 + 3 * bs.length) { sPre with pos := p1 } < 361 := by
      by_cases hl : 20 ≤ sPre.target ∧ sPre.target < 80
      · have htc := hTc.2.2 ⟨hm7, hl.1, hl.2⟩; rw [encMT_with_pos]; simp only [encMT, hm7, hl, and_self, Nat.reduceEqDiff, ↓reduceIte]; rcases htc with h | h | h | h <;> omega
      · rw [encMT_with_pos]; simp only [encMT, hm7, hl, Nat.reduceEqDiff, ↓reduceIte]; omega
    let Mid350 : RAMCfg numRegs → Prop := fun c0 => ValPre w fp hp x bs.length q0 m0 sPre p1 val c0 ∧ c0.data.regs t3 = 350
    have h350 : ∃ g, DetB (spec := spec) w M p (o + 4) 1 (ValPre w fp hp x bs.length q0 m0 sPre p1 val) g (fun _ c0 => Mid350 c0) 1 :=
      vStr hbWr.left (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩) fun c hv => ⟨valPre_exec_const_t23 hv t3 (Or.inr rfl) 350, by det_simp [c350_t3]⟩
    have hWr : ∃ gW, DetB (spec := spec) w M p (o + 4) 33 (ValPre w fp hp x bs.length q0 m0 sPre p1 val) gW (fun _ c1 => Mid7 c1) 20 := by
      by_cases hlink : 20 ≤ sPre.target ∧ sPre.target < 80
      · have htc7 := hTc.2.2 ⟨hm7, hlink.1, hlink.2⟩
        have hrM_gt350 : 350 < encMT (hp + 400 + 3 * bs.length) { sPre with pos := p1 } := by
          rw [encMT_with_pos]; simp only [encMT, hm7, hlink, and_self, Nat.reduceEqDiff, ↓reduceIte]; rcases htc7 with ht | ht | ht | ht <;> omega
        have hoff_eq : 12 * sPre.curLinkIdx + (encMT (hp + 400 + 3 * bs.length) { sPre with pos := p1 } - 330) = sPre.target := by
          rw [encMT_with_pos]; simp only [encMT, hm7, hlink, and_self, Nat.reduceEqDiff, ↓reduceIte]; rcases htc7 with ht | ht | ht | ht <;> omega
        have ht_hi : sPre.target ≤ 78 := by rcases htc7 with ht | ht | ht | ht <;> omega
        exact vSeq h350 (vIteT (tB := 19) hbWr.right
          (vStr (iteThenBlk hbWr.right) (fun c ⟨⟨hc, _⟩, _⟩ => by
              det_simp [valSliceLinkCode, hc.reg_hp, hc.link_slot, hc.reg_mode]
              and_intros <;> first | exact fits_64 hw (by omega) | exact fits_mono hfit (by omega))
            fun c ⟨⟨hc, _, _, ht1, hsync⟩, _⟩ => by
              have hmem : (execs valSliceLinkCode c).data.mem =
                  Function.update (Function.update c.data.mem (hp + sPre.target) p1) (hp + (sPre.target + 1)) val := by
                det_simp [valSliceLinkCode, hc.reg_hp, hc.link_slot, hc.reg_mode, hc.reg_pos, ht1,
                  show (hp + 12 * sPre.curLinkIdx) + (encMT (hp + 400 + 3 * bs.length) { sPre with pos := p1 } - 330) = hp + sPre.target by omega,
                  show (hp + sPre.target) + 1 = hp + (sPre.target + 1) by omega]
              have hcB := core_upd_two_low (core_reset_ash hc ((execs_queries valSliceLinkCode c).trans hc.queries_eq) hsh0 ha0)
                (k := sPre.target) (v1 := p1) (v2 := val)
                (Or.inr ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
                (execs_keep_lt13_neMode (code := valSliceLinkCode) (c := c) (by rfl)) (by det_simp [valSliceLinkCode])
              rw [← hmem] at hcB
              exact ⟨hcB, by det_simp [valSliceLinkCode, ht1], fun hp_lt => smBufSync_avoid (hsync hp_lt) (by rfl)⟩)
          (fun _ _ ⟨⟨hc, _⟩, ht3⟩ => by simp only [condHolds, decide_eq_true_eq]; rw [ht3, hc.reg_mode]; exact hrM_gt350))
      · have ht_cases : (sPre.target = 2 ∨ sPre.target = 13) ∨
            (sPre.target = 85 ∨ sPre.target = 87 ∨ sPre.target = 89 ∨ sPre.target = 91 ∨ sPre.target = 93) := by omega
        have hrM_eq : encMT (hp + 400 + 3 * bs.length) { sPre with pos := p1 } = 250 + sPre.target := by simp [encMT, hm7, hlink]
        have hbDir : BlockAt p (o + 6) (valSliceDirect (o + 6)) := iteElseBlk hbWr.right
        have hbDSt : BlockAt p (o + 14) (valSliceStampIte (o + 14)) := hbDir.right
        let MidSD : RAMCfg numRegs → Prop := fun c2 =>
          c2.queries = q0 ∧ c2.data.regs t2 = hp + sPre.target ∧ c2.data.regs t3 = 334 ∧
          c2.data.regs rMode = 250 + sPre.target ∧ c2.data.regs t1 = val ∧
          ∃ c0, ValPre w fp hp x bs.length q0 m0 sPre p1 val c0 ∧
            c2.data.mem = Function.update (Function.update c0.data.mem (hp + sPre.target) p1) (hp + (sPre.target + 1)) val ∧
            (∀ u : Fin numRegs, u.val < 13 → c2.data.regs u = c0.data.regs u)
        have hDP : ∃ g, DetB (spec := spec) w M p (o + 6) 8 (ValPre w fp hp x bs.length q0 m0 sPre p1 val) g (fun _ c2 => MidSD c2) 8 :=
          vStr hbDir.left (fun c ⟨hc, _⟩ => by
              det_simp [valSliceDirectPre, hc.reg_hp, hc.reg_mode, hrM_eq]
              and_intros <;> first | exact fits_64 hw (by omega) | exact fits_mono hfit (by omega))
            fun c hv => by
              have ⟨hc, _, _, ht1, _⟩ := hv; have hkeep := execs_keep_lt13 (code := valSliceDirectPre) (c := c) (by rfl)
              exact ⟨(execs_queries valSliceDirectPre c).trans hc.queries_eq,
                by det_simp [valSliceDirectPre, hc.reg_hp, hc.reg_mode, hrM_eq]; omega,
                by det_simp [valSliceDirectPre], (hkeep rMode (by decide)).trans (hc.reg_mode.trans hrM_eq),
                by det_simp [valSliceDirectPre, ht1], c, hv,
                by det_simp [valSliceDirectPre, hc.reg_hp, hc.reg_mode, hrM_eq, hc.reg_pos, ht1,
                  show 250 + sPre.target - 250 = sPre.target by omega, show (hp + sPre.target) + 1 = hp + (sPre.target + 1) by omega], hkeep⟩
        have hStIte : ∃ gS, DetB (spec := spec) w M p (o + 14) 11 MidSD gS (fun _ c1 => Mid7 c1) 9 := by
          rcases ht_cases with hlow | hv1_t
          · exact vIteF hbDSt (vStr (iteElseBlk hbDSt) (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩)
                fun c2 ⟨hq2, _, _, _, ht1_2, c0, ⟨hc, _, _, _, hsync⟩, hmem2, hkeep2⟩ => by
                  have hkeep' : ∀ u : Fin numRegs, u.val < 13 → u ≠ rMode → (execs c0_rMode c2).data.regs u = c0.data.regs u :=
                    fun u hu hne => (execs_keep_lt13_neMode (by rfl) u hu hne).trans (hkeep2 u hu)
                  have hcB := core_upd_two_low (core_reset_ash hc ((execs_queries c0_rMode c2).trans hq2) hsh0 ha0)
                    (k := sPre.target) (v1 := p1) (v2 := val) (by omega) (by omega) hkeep' (by det_simp [c0_rMode])
                  rw [← (execs_noStore c0_rMode c2 (by rfl)).trans hmem2] at hcB
                  exact ⟨hcB, by det_simp [c0_rMode, ht1_2], fun hp_lt => smBufSync_of_eq (hsync hp_lt)
                    (hkeep' rPtr (by decide) (by decide)) (hkeep' rBuf (by decide) (by decide)) (hkeep' rRem (by decide) (by decide))⟩)
              (fun _ _ ⟨_, _, ht3, hrM2, _⟩ => by simp only [condHolds, decide_eq_false_iff_not]; rw [ht3, hrM2]; omega)
          · exact vIteT hbDSt (vStr (iteThenBlk hbDSt) (fun c2 ⟨_, ht2, _, _, _, c0, ⟨hc, _⟩, _, hkeep2⟩ => by
                have hH : c2.data.regs regHp = hp := (hkeep2 regHp (by decide)).trans hc.reg_hp
                det_simp [valSliceStampTail, hH, ht2]; and_intros <;> fits_close)
              fun c2 ⟨hq2, ht2, _, _, ht1_2, c0, ⟨hc, _, _, _, hsync⟩, hmem2, hkeep2⟩ => by
                have hH : c2.data.regs regHp = hp := (hkeep2 regHp (by decide)).trans hc.reg_hp
                have hkeep' : ∀ u : Fin numRegs, u.val < 13 → u ≠ rMode → (execs valSliceStampTail c2).data.regs u = c0.data.regs u :=
                  fun u hu hne => (execs_keep_lt13_neMode (by rfl) u hu hne).trans (hkeep2 u hu)
                have hcA := core_upd_v1_scalar (core_reset_ash hc ((execs_queries valSliceStampTail c2).trans hq2) hsh0 ha0)
                  (k := sPre.target) (v := p1) (by unfold isV1ScalarSlot; omega) hstk4 (regs' := Function.update c0.data.regs rMode 0)
                  (fun _ _ hne => by simp [hne]) (by simp)
                have hcB := core_upd_v1_scalar hcA (k := sPre.target + 1) (v := val) (by unfold isV1ScalarSlot; omega) hstk4
                  (fun u hu hne => (hkeep' u hu hne).trans (Function.update_of_ne hne _ _).symm) (by det_simp [valSliceStampTail])
                have hmem_eq : (execs valSliceStampTail c2).data.mem =
                    Function.update (Function.update (Function.update (Function.update c0.data.mem (hp + sPre.target) p1)
                      (hp + 49 + sPre.target) (c0.data.mem hp)) (hp + (sPre.target + 1)) val) (hp + 49 + (sPre.target + 1))
                      (Function.update (Function.update c0.data.mem (hp + sPre.target) p1) (hp + 49 + sPre.target) (c0.data.mem hp) hp) := by
                  have h1 : (execs valSliceStampTail c2).data.mem =
                      Function.update (Function.update c2.data.mem (hp + sPre.target + 49) (c0.data.mem hp)) (hp + sPre.target + 49 + 1) (c0.data.mem hp) := by
                    det_simp [valSliceStampTail, hH, ht2, hmem2, show hp ≠ hp + (sPre.target + 1) by omega, show hp ≠ hp + sPre.target by omega]
                  rw [h1, hmem2]; ext a; simp only [Function.update_apply]; split_ifs <;> omega
                rw [← hmem_eq] at hcB
                exact ⟨hcB, by det_simp [valSliceStampTail, ht1_2], fun hp_lt => smBufSync_of_eq (hsync hp_lt)
                  (hkeep' rPtr (by decide) (by decide)) (hkeep' rBuf (by decide) (by decide)) (hkeep' rRem (by decide) (by decide))⟩)
              (fun _ _ ⟨_, _, ht3, hrM2, _⟩ => by simp only [condHolds, decide_eq_true_eq]; rw [ht3, hrM2]; omega)
        exact vSeq h350 (vIteF' (tB := 19) hbWr.right (vSeq hDP hStIte)
          (fun _ _ ⟨⟨hc, _⟩, ht3⟩ => by simp only [condHolds, decide_eq_false_iff_not]; rw [ht3, hc.reg_mode, hrM_eq]; omega)
          (fun _ _ ⟨hv, _⟩ => hv))
    have hHead := vSeq hT2 (vIteT' hbHead.right hWr
      (fun _ _ ⟨⟨hc, _⟩, ht2⟩ => by simp only [condHolds, decide_eq_true_eq]; rw [hc.reg_mode, ht2]; exact hrM_lt361)
      (fun _ _ ⟨hv, _⟩ => hv))
    have hSk := skipBytesTail_det (spec := spec) (M := M) (fp := fp) (q0 := q0) (sMid := sMid) (o + 37) hbSk hw hBlob hfit rfl rfl hval_le
    rw [hsOut_eq] at hSk
    exact vSeq hHead hSk (ht := by simp only [hm7, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> omega)

/-! ## 4. `mode = 3` submessage entry proofs (`enterSub7`, `enterSub10`, `enterSub5`, `enterRowSub`) -/

private def frameAfterPush (p1 val nextCtx : Nat) (sPre : SpqrMState) : SpqrMState :=
  let s0 := { sPre with pos := p1, acc := 0, shift := 0 }
  if val = 0 then s0
  else
    { s0 with curEnd := p1 + val, ctx := nextCtx,
              msgDepth := sPre.msgDepth + 1,
              msgStk := (sPre.ctx, sPre.curEnd) :: sPre.msgStk }

private theorem msgStk_ctx_le_six :
    ∀ {d c : Nat} {stk : List (Nat × Nat)},
      ValidMsgTiers d c stk → d ≤ 2 →
      ∀ pCtx pEnd, (pCtx, pEnd) ∈ stk → pCtx ≤ 6
  | 0, _, [], _, _, _, _, hm => nomatch hm
  | _ + 1, _, [], h, _, _, _, _ => nomatch h
  | 0, _, _ :: _, h, _, _, _, _ => h.elim
  | d + 1, _, (pCtx, pEnd) :: rest, ⟨hct, _, hrest⟩, hd2, qC, qE, hm => by
    rcases List.mem_cons.mp hm with heq | htl
    · cases heq
      have hd1 : d ≤ 1 := by omega
      rw [← hct] at hd1
      unfold ctxTier at hd1
      split_ifs at hd1 <;> omega
    · exact msgStk_ctx_le_six hrest (by omega) qC qE htl

/-- Core invariant transfer for the common submessage stack push (`0 < val`). -/
private theorem core_push_frame {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat}
    {sPre : SpqrMState} {p1 val nextCtx : Nat}
    {q : Nat} {regs regs' : Fin numRegs → Nat} {mem : Nat → Nat}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 { sPre with pos := p1 } q regs mem)
    (hgd : sPre.grpDepth = 0) (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0)
    (hlen : sPre.msgStk.length = sPre.msgDepth) (hd3 : sPre.msgDepth ≤ 3)
    (hr_keep : ∀ u : Fin numRegs, u.val < 13 → u ≠ rEnd → u ≠ rDepth → u ≠ rAcc → regs' u = regs u)
    (hr_end : regs' rEnd = hp + 104 + 2 * (sPre.msgDepth + 1))
    (hr_dep : regs' rDepth = p1 + val)
    (hr_acc : regs' rAcc = (hp + 400 + 3 * topEnd) + 128 * rowOf nextCtx (sPre.slots 81)) :
    let mPush := Function.update (Function.update mem (hp + 104 + 2 * sPre.msgDepth) (regs rAcc))
      (hp + 104 + 2 * sPre.msgDepth + 1) sPre.curEnd
    SpqrCoreInv w fp hp x topEnd q0 m0
      { sPre with pos := p1, acc := 0, shift := 0, curEnd := p1 + val, ctx := nextCtx,
                  msgDepth := sPre.msgDepth + 1, msgStk := (sPre.ctx, sPre.curEnd) :: sPre.msgStk }
      q regs' mPush := by
  dsimp only
  set a0 := hp + 104 + 2 * sPre.msgDepth; set a1 := hp + 104 + 2 * sPre.msgDepth + 1
  set mPush := Function.update (Function.update mem a0 (regs rAcc)) a1 sPre.curEnd
  have hout : ∀ a, a ≠ a0 ∧ a ≠ a1 → mPush a = mem a := fun a h => by
    dsimp only [mPush]; rw [Function.update_of_ne h.2, Function.update_of_ne h.1]
  have hfp := hr_keep regFp (by decide) (by decide) (by decide) (by decide)
  exact spqrCore_updMem hc (fun a => a = a0 ∨ a = a1)
    (fun a h => hout a ⟨fun e => h (Or.inl e), fun e => h (Or.inr e)⟩)
    (fun _ h => by rcases h with h | h <;> omega) (fun _ h => by rcases h with h | h <;> omega)
    (fun _ h => by rcases h with h | h <;> omega)
    rfl ((hr_keep regHp (by decide) (by decide) (by decide) (by decide)).trans hc.reg_hp)
    (by rw [hfp]; exact hc.hp_dyn_lo) (by rw [hfp]; exact hc.hp_dyn_hi)
    ((hr_keep rW (by decide) (by decide) (by decide) (by decide)).trans hc.reg_w)
    ((hr_keep rMask (by decide) (by decide) (by decide) (by decide)).trans hc.reg_mask)
    hr_end ((hr_keep rPos (by decide) (by decide) (by decide) (by decide)).trans hc.reg_pos)
    hr_dep ((hr_keep rMode (by decide) (by decide) (by decide) (by decide)).trans hc.reg_mode)
    (by simpa [encCtx, hgd] using hr_acc)
    (by rw [hr_keep rShift (by decide) (by decide) (by decide) (by decide)]; exact hc.reg_shift.trans hsh0)
    (fun k h1 h2 => (hout _ ⟨by omega, by omega⟩).trans (hc.vn_slots k h1 h2))
    (fun k h1 h2 => (hout _ ⟨by omega, by omega⟩).trans (hc.ch_slots k h1 h2))
    ((hout _ ⟨by omega, by omega⟩).trans (hc.acc_slot.trans ha0))
    ((hout _ ⟨by omega, by omega⟩).trans hc.err_slot)
    (fun h => absurd hgd h)
    ((hout _ ⟨by omega, by omega⟩).trans hc.link_slot)
    (by
      dsimp only [MsgStkMem]; rw [hlen]
      exact ⟨by dsimp only [mPush, a0, a1]
                rw [Function.update_of_ne (by omega), Function.update_self]
                simpa [encCtx, hgd] using hc.reg_acc,
        by dsimp only [mPush, a1]; exact Function.update_self ..,
        MsgStkMem_of_agree hc.msg_stk (fun a h1 h2 => hout a ⟨by omega, by omega⟩)⟩)
    (fun j _ h2 => by dsimp only at h2; omega)
    (by
      rw [hfp]
      exact SpqrV1MemRel_of_agree hc.v1_rel
        (fun a ha => hout a (by rcases ha with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩)))

/-- Helper for `frame_push_ite_det` push arm (`0 < val`). -/
private theorem exec_push_frame_step {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat}
    {sPre : SpqrMState} {p1 val nextCtx : Nat} {code : List (RAMInstr numRegs)} {c : RAMCfg numRegs}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 { sPre with pos := p1 } c.queries c.data.regs c.data.mem)
    (hsync : p1 < topEnd → SmBufSync w x m0 p1 c)
    (hv0 : val ≠ 0) (hgd : sPre.grpDepth = 0) (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0)
    (hlen : sPre.msgStk.length = sPre.msgDepth) (hd3 : sPre.msgDepth ≤ 3)
    (hAvoid : AvoidRegs [regHp, regFp, rW, rMask, rPtr, rBuf, rRem, rPos, rMode, rShift] code = true)
    (hmem : (execs code c).data.mem = Function.update (Function.update c.data.mem
      (hp + 104 + 2 * sPre.msgDepth) (c.data.regs rAcc)) (hp + 104 + 2 * sPre.msgDepth + 1) sPre.curEnd)
    (hr_end : (execs code c).data.regs rEnd = hp + 104 + 2 * (sPre.msgDepth + 1))
    (hr_dep : (execs code c).data.regs rDepth = p1 + val)
    (hr_acc : (execs code c).data.regs rAcc = (hp + 400 + 3 * topEnd) + 128 * rowOf nextCtx (sPre.slots 81)) :
    SpqrCoreInv w fp hp x topEnd q0 m0 (frameAfterPush p1 val nextCtx sPre)
      (execs code c).queries (execs code c).data.regs (execs code c).data.mem ∧
    (p1 < topEnd → SmBufSync w x m0 p1 (execs code c)) := by
  have hkeep : ∀ u : Fin numRegs, u.val < 13 → u ≠ rEnd → u ≠ rDepth → u ≠ rAcc → (execs code c).data.regs u = c.data.regs u :=
    fun u hu h1 h2 h3 => execs_avoidRegs [regHp, regFp, rW, rMask, rPtr, rBuf, rRem, rPos, rMode, rShift] code c hAvoid u (by
      fin_cases u <;> simp_all [regHp, regFp, rW, rMask, rPtr, rBuf, rRem, rEnd, rPos, rDepth, rMode, rAcc, rShift])
  have hc' := core_push_frame (val := val) (nextCtx := nextCtx) hc hgd hsh0 ha0 hlen hd3 hkeep hr_end hr_dep hr_acc
  rw [← hmem] at hc'
  exact ⟨core_set_queries (by simpa only [frameAfterPush, hv0, ↓reduceIte] using hc') ((execs_queries code c).trans hc.queries_eq),
    fun hp_lt => smBufSync_of_eq (hsync hp_lt)
      (hkeep rPtr (by decide) (by decide) (by decide) (by decide))
      (hkeep rBuf (by decide) (by decide) (by decide) (by decide))
      (hkeep rRem (by decide) (by decide) (by decide) (by decide))⟩

/-- Shared `iteCode (.lt rShift t1) [] pushCode o` helper for `enterSub10`, `enterSub5`, `enterRowSub`. -/
private theorem frame_push_ite_det (pushCode : List (RAMInstr numRegs)) (o len tPush : Nat)
    (hb : BlockAt p o (iteCode (.lt rShift t1) [] pushCode o))
    {fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {sPre : SpqrMState} {p1 val nextCtx : Nat}
    (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0)
    (hPush : val ≠ 0 →
      ∃ g, DetB (spec := spec) w M p (o + 2) tPush
        (ValPre w fp hp x topEnd q0 m0 sPre p1 val) g
        (fun _ c1 => SpqrCoreInv w fp hp x topEnd q0 m0 (frameAfterPush p1 val nextCtx sPre)
          c1.queries c1.data.regs c1.data.mem ∧ (p1 < topEnd → SmBufSync w x m0 p1 c1)) tPush)
    (htP : pushCode.length = tPush := by simp) (hlen : 2 + tPush = len := by simp; try omega) :
    ∃ gP, DetB (spec := spec) w M p o len
      (ValPre w fp hp x topEnd q0 m0 sPre p1 val) gP
      (fun _ c1 => SpqrCoreInv w fp hp x topEnd q0 m0 (frameAfterPush p1 val nextCtx sPre)
        c1.queries c1.data.regs c1.data.mem ∧ (p1 < topEnd → SmBufSync w x m0 p1 c1))
      (if val = 0 then 2 else tPush + 1) := by
  by_cases hv0 : val = 0
  · exact vIteF hb (vStr (iteElseBlk hb) (fun _ _ => trivial) fun _ ⟨hc, _, _, _, hsync⟩ => by
        rw [show frameAfterPush p1 val nextCtx sPre = { sPre with pos := p1, acc := 0, shift := 0 } by simp [frameAfterPush, hv0]]
        exact ⟨core_reset_ash hc hc.queries_eq hsh0 ha0, hsync⟩)
      (fun c _ ⟨hc, _, _, ht1, _⟩ => by simp only [condHolds, decide_eq_false_iff_not]; rw [hc.reg_shift, hsh0, ht1, hv0]; omega)
      (hL := by simp [htP, hlen]) (ht := by simp [hv0])
  · exact vIteT hb (hPush hv0)
      (fun c _ ⟨hc, _, _, ht1, _⟩ => by simp only [condHolds, decide_eq_true_eq]; rw [hc.reg_shift, hsh0, ht1]; omega)
      (hoT := rfl) (hlt := htP) (hL := by simp [hlen]) (ht := by simp [hv0])

/-- `mode = 3, target = 7` (`V1State -> Chunked.*`, `enterSub7Disp o`, 43 instrs). -/
private theorem enterSub7_det (o : Nat) (hb : BlockAt p o (enterSub7Disp o))
    {fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {sPre : SpqrMState} {p1 val : Nat}
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * topEnd + 3200))
    (hInv : SpqrMInv topEnd sPre) (herr : sPre.err = 0) (hm3 : sPre.mode = 3) (ht7 : sPre.target = 7)
    (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0) (hp1_eq : p1 = sPre.pos + 1) (hlt_ce : sPre.pos < sPre.curEnd) :
    let tB := if sPre.curEnd - p1 < val then 16 else if val = 0 then 18 else 27
    ∃ g, DetB (spec := spec) w M p o 43 (ValPre w fp hp x topEnd q0 m0 sPre p1 val) g
      (fun _ c' => ValPost w fp hp x topEnd q0 m0 (spqrValRamOut topEnd p1 val sPre) c') tB := by
  dsimp only
  have hce : sPre.curEnd ≤ topEnd := spqrMInv_curEnd_le hInv
  have hgd : sPre.grpDepth = 0 := hInv.mt_ok.2.1 (by omega)
  have ht3_info := hInv.mt_ok.2.2.1 hm3
  have hvt_rng : 1 ≤ sPre.nextVarTag ∧ sPre.nextVarTag ≤ 11 := ht3_info.2.2.2.1 ht7
  have hvp : ValidParent 7 sPre.ctx := by simpa [ht7] using ht3_info.2.2.1
  have hct_ctx : ctxTier sPre.ctx = 1 := by have := hvp.1; have h7 : ctxTier 7 = 2 := (by decide); omega
  have hctx_le3 : sPre.ctx ≤ 3 := by have := hct_ctx; unfold ctxTier at this; split_ifs at this <;> omega
  have hd_eq : sPre.msgDepth = 1 := by have := (hInv.ctx_ok herr).2; omega
  have hlen : sPre.msgStk.length = sPre.msgDepth := validMsgTiers_len hInv.tiers_ok
  refine subPos_ite_det (enterSub7Ok (o + 2)) o 43 26 (if val = 0 then 15 else 24) _
    hb hw hfit hce (by omega) hsh0 ha0 (fun hrem => by simp [spqrValRamOut, spqrFinishVal, hm3, hrem])
    (fun hrem => by simp [hrem]) (fun hrem => ?_)
  have hval_le : p1 + val ≤ topEnd := by omega
  have hbOk : BlockAt p (o + 2) (enterSub7Ok (o + 2)) := iteElseBlk hb.right
  have hbVtPre : BlockAt p (o + 14) enterSub7VtPre := by simpa only [enterSub7PushIte_length, Nat.add_assoc] using hbOk.left.right
  have hbFlip : BlockAt p (o + 19) (enterSub7FlipIte (o + 19)) := by
    simpa only [List.length_append, enterSub7PushIte_length, enterSub7VtPre_length, Nat.add_assoc] using hbOk.right
  set vt := sPre.nextVarTag
  have hrM_eq : encMT (hp + 400 + 3 * topEnd) { sPre with pos := p1 } = 220 + vt := by rw [encMT_with_pos]; simp [encMT, encMTMode3, hm3, ht7, vt]
  set sF := frameAfterPush p1 val 7 sPre
  have hsF_all : sF.pos = p1 ∧ sF.grpDepth = 0 ∧ sF.shift = 0 ∧ sF.acc = 0 ∧ sF.err = 0 ∧ sF.slots = sPre.slots ∧ sF.curLinkIdx = sPre.curLinkIdx := by
    dsimp only [sF, frameAfterPush]; split_ifs <;> exact ⟨rfl, hgd, rfl, rfl, herr, rfl, rfl⟩
  obtain ⟨hsF_pos, hsF_gd, hsF_sh, hsF_acc, hsF_err, hsF_sl, hsF_idx⟩ := hsF_all
  let Mid7P : RAMCfg numRegs → Prop := fun c1 =>
    SpqrCoreInv w fp hp x topEnd q0 m0 { sF with slots := sPre.slots } c1.queries
      (Function.update c1.data.regs rAcc ((hp + 400 + 3 * topEnd) + 128 * rowOf sF.ctx (sPre.slots 81))) c1.data.mem ∧
    c1.data.mem hp ≤ 1 + sPre.pos ∧ c1.data.regs rMode = 220 + vt ∧
    c1.data.regs rAcc = (hp + 400 + 3 * topEnd) + 128 * rowOf sF.ctx vt ∧
    MsgStkMem c1.data.mem hp (hp + 400 + 3 * topEnd) vt sF.msgStk ∧ (p1 < topEnd → SmBufSync w x m0 p1 c1)
  have hPush : ∃ gP, DetB (spec := spec) w M p (o + 2) 12 (ValPre w fp hp x topEnd q0 m0 sPre p1 val) gP
      (fun _ c1 => Mid7P c1) (if val = 0 then 2 else 11) := by
    by_cases hv0 : val = 0
    · exact vIteF hbOk.left.left (vStr (iteElseBlk hbOk.left.left) (fun _ _ => trivial) fun c ⟨hc, _, hmhp, _, hsync⟩ => by
          have hsF0 : sF = { sPre with pos := p1, acc := 0, shift := 0 } := by simp [sF, frameAfterPush, hv0]
          have hrAcc0 : c.data.regs rAcc = (hp + 400 + 3 * topEnd) + 128 * rowOf sPre.ctx (sPre.slots 81) := by simpa [encCtx, hgd] using hc.reg_acc
          have hupd_id : Function.update c.data.regs rAcc ((hp + 400 + 3 * topEnd) + 128 * rowOf sF.ctx (sPre.slots 81)) = c.data.regs := by
            ext u; simp only [Function.update_apply]; split_ifs with h <;> [subst h; rfl]; rw [hsF0]; exact hrAcc0.symm
          have hR := core_reset_ash hc hc.queries_eq hsh0 ha0
          exact ⟨by simp only [execs_nil]; rw [hupd_id, hsF0]; exact hR, hmhp, hc.reg_mode.trans hrM_eq,
            by rw [hsF0]; rwa [rowOf_lt_seven (by omega) (vt2 := vt)] at hrAcc0,
            by rw [hsF0]; exact MsgStkMem_vt_irrel hc.msg_stk (msgStk_ctx_le_six hInv.tiers_ok (by omega)), hsync⟩)
        (fun c _ ⟨hc, _, _, ht1, _⟩ => by simp only [condHolds, decide_eq_false_iff_not]; rw [hc.reg_shift, hsh0, ht1, hv0]; omega) (ht := by simp [hv0])
    · exact vIteT hbOk.left.left (vStr (iteThenBlk hbOk.left.left)
        (fun c ⟨hc, _, _, ht1, _⟩ => by det_simp [enterSub7Push, hc.reg_hp, hc.reg_end, hc.reg_pos, hc.reg_mode, hrM_eq, ht1]; and_intros <;> fits_close)
        fun c ⟨hc, _, hmhp, ht1, hsync⟩ => by
          set c1 := execs enterSub7Push c
          have hsF1 : sF = { sPre with pos := p1, acc := 0, shift := 0, curEnd := p1 + val, ctx := 7, msgDepth := sPre.msgDepth + 1, msgStk := (sPre.ctx, sPre.curEnd) :: sPre.msgStk } := by
            simp [sF, frameAfterPush, hv0]
          have hmem : c1.data.mem = Function.update (Function.update c.data.mem (hp + 104 + 2 * sPre.msgDepth) (c.data.regs rAcc)) (hp + 104 + 2 * sPre.msgDepth + 1) sPre.curEnd := by
            det_simp [c1, enterSub7Push, hc.reg_end, hc.reg_depth]
          have hkeep : ∀ u : Fin numRegs, u.val < 13 → u ≠ rEnd → u ≠ rDepth → u ≠ rAcc → c1.data.regs u = c.data.regs u :=
            fun u hu h1 h2 h3 => execs_avoidRegs [regHp, regFp, rW, rMask, rPtr, rBuf, rRem, rPos, rMode, rShift] enterSub7Push c (by rfl) u (by
              fin_cases u <;> simp_all [regHp, regFp, rW, rMask, rPtr, rBuf, rRem, rEnd, rPos, rDepth, rMode, rAcc, rShift])
          have hrAcc1 : c1.data.regs rAcc = (hp + 400 + 3 * topEnd) + 128 * rowOf 7 vt := by
            det_simp [c1, enterSub7Push, hc.reg_hp, hc.reg_end, hc.reg_mode, hrM_eq,
              show hp + (220 + vt - 102) = hp + 118 + vt by omega, show hp + 118 + vt ≠ hp + 104 + 2 * sPre.msgDepth + 1 by omega,
              show hp + 118 + vt ≠ hp + 104 + 2 * sPre.msgDepth by omega, hc.tbl_rel.chk_ptrs vt hvt_rng.1 hvt_rng.2]
          have hc_pushed := core_push_frame (val := val) (nextCtx := 7) hc hgd hsh0 ha0 hlen (by omega)
            (regs' := Function.update c1.data.regs rAcc ((hp + 400 + 3 * topEnd) + 128 * rowOf 7 (sPre.slots 81)))
            (fun u hu h1 h2 h3 => by simp [h3, hkeep u hu h1 h2 h3])
            (by det_simp [c1, enterSub7Push, hc.reg_end]; omega) (by det_simp [c1, enterSub7Push, hc.reg_pos, ht1]) (by simp)
          rw [← hmem] at hc_pushed
          refine ⟨by rw [hsF1]; exact core_set_queries hc_pushed ((execs_queries enterSub7Push c).trans hc.queries_eq),
            by rw [hmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hmhp,
            (hkeep rMode (by decide) (by decide) (by decide) (by decide)).trans (hc.reg_mode.trans hrM_eq), by rw [hsF1]; exact hrAcc1,
            by
              rw [hsF1]
              exact MsgStkMem_vt_irrel hc_pushed.msg_stk fun pC pE hm => by
                rcases List.mem_cons.mp hm with heq | htl
                · cases heq; omega
                · exact msgStk_ctx_le_six hInv.tiers_ok (by omega) pC pE htl,
            fun hp_lt => smBufSync_avoid (hsync hp_lt) (by rfl)⟩)
        (fun c _ ⟨hc, _, _, ht1, _⟩ => by simp only [condHolds, decide_eq_true_eq]; rw [hc.reg_shift, hsh0, ht1]; omega) (ht := by simp [hv0])
  let Mid7V : RAMCfg numRegs → Prop := fun c2 =>
    Mid7P (exec (.const rMode (220 + vt)) c2) ∧ c2.queries = q0 ∧
    c2.data.regs rMode = vt ∧ c2.data.regs t2 = sPre.slots 81 ∧ c2.data.regs t3 = hp + 81
  have hVt : ∃ g, DetB (spec := spec) w M p (o + 14) 5 Mid7P g (fun _ c2 => Mid7V c2) 5 :=
    vStr hbVtPre (fun c1 ⟨hc1, _, hrM1, _⟩ => by
        have hH1 : c1.data.regs regHp = hp := by simpa [show regHp ≠ rAcc by decide] using hc1.reg_hp
        det_simp [enterSub7VtPre, hH1, hrM1]; and_intros <;> first | exact fits_64 hw (by omega) | exact fits_mono hfit (by omega))
      fun c1 ⟨hc1, hmhp, hrM1, hrA1, hms1, hsync⟩ => by
        set c2 := execs enterSub7VtPre c1
        have hH1 : c1.data.regs regHp = hp := by simpa [show regHp ≠ rAcc by decide] using hc1.reg_hp
        have hkeep : ∀ u : Fin numRegs, u.val < 13 → (exec (.const rMode (220 + vt)) c2).data.regs u = c1.data.regs u := fun u hu => by
          by_cases huM : u = rMode
          · subst huM; simp [exec, set_regs, hrM1]
          · simpa [exec, set_regs, huM] using execs_keep_lt13_neMode (code := enterSub7VtPre) (c := c1) (by rfl) u hu huM
        have hkeepU : ∀ u : Fin numRegs, u.val < 13 →
            Function.update (exec (.const rMode (220 + vt)) c2).data.regs rAcc ((hp + 400 + 3 * topEnd) + 128 * rowOf sF.ctx (sPre.slots 81)) u =
            Function.update c1.data.regs rAcc ((hp + 400 + 3 * topEnd) + 128 * rowOf sF.ctx (sPre.slots 81)) u := fun u hu => by
          by_cases hA : u = rAcc <;> simp [hA, hkeep u hu]
        have hq2 : c2.queries = q0 := (execs_queries enterSub7VtPre c1).trans hc1.queries_eq
        exact ⟨⟨core_keep_regs hc1 (by simpa [exec] using hq2) hkeepU, hmhp, by simp [exec, set_regs],
          (hkeep rAcc (by decide)).trans hrA1, hms1,
          fun hp_lt => smBufSync_of_eq (hsync hp_lt) (hkeep rPtr (by decide)) (hkeep rBuf (by decide)) (hkeep rRem (by decide))⟩,
          hq2, by det_simp [c2, enterSub7VtPre, hrM1]; omega, by det_simp [c2, enterSub7VtPre, hH1, hc1.v1_rel.slot81], by det_simp [c2, enterSub7VtPre, hH1]⟩
  have hFl : ∃ gF, DetB (spec := spec) w M p (o + 19) 9 Mid7V gF
      (fun _ c' => ValPost w fp hp x topEnd q0 m0 (spqrValRamOut topEnd p1 val sPre) c') 8 := by
    by_cases heq81 : sPre.slots 81 = vt
    · rw [show spqrValRamOut topEnd p1 val sPre = { sF with mode := 0 } by
        by_cases hv0 : val = 0 <;> simp [spqrValRamOut, spqrFinishVal, spqrEnterSub, hm3, hrem, ht7, heq81, sF, frameAfterPush, vt, hv0]]
      exact vIteT (tB := 8) hbFlip (vStr (iteThenBlk hbFlip) (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩) fun c2 ⟨⟨hc1, _, _, hrA1, hms1, hsync⟩, hq2, _, _, _⟩ => by
          set c' := execs c0_rMode c2
          have hk : ∀ u : Fin numRegs, u.val < 13 → u ≠ rMode → u ≠ rAcc →
              c'.data.regs u = Function.update (exec (.const rMode (220 + vt)) c2).data.regs rAcc ((hp + 400 + 3 * topEnd) + 128 * rowOf sF.ctx (sPre.slots 81)) u :=
            fun u _ hne hA => by det_simp [c', c0_rMode, hne, hA]
          exact ⟨spqrCore_sameMem hc1 (by simp [c', c0_rMode, execs_queries, exec, hq2, hc1.queries_eq]) rfl
              (hk regHp (by decide) (by decide) (by decide)) (hk regFp (by decide) (by decide) (by decide))
              (hk rW (by decide) (by decide) (by decide)) (hk rMask (by decide) (by decide) (by decide))
              ((hk rEnd (by decide) (by decide) (by decide)).trans hc1.reg_end) ((hk rPos (by decide) (by decide) (by decide)).trans hc1.reg_pos)
              ((hk rDepth (by decide) (by decide) (by decide)).trans hc1.reg_depth) (by det_simp [c', c0_rMode, encMT])
              (by det_simp [c', c0_rMode]; simpa [encCtx, hsF_gd, hsF_sl, heq81, exec, set_regs] using hrA1)
              ((hk rShift (by decide) (by decide) (by decide)).trans hc1.reg_shift)
              (hSl := hsF_sl) (hSaved := by simpa [hsF_sl] using hc1.saved_ctx)
              (hMsg := by dsimp only; rw [hsF_sl, heq81]; exact hms1) (hGrp := hc1.grp_stk),
            fun hp_lt => by
              dsimp only at hp_lt ⊢; rw [hsF_pos] at hp_lt ⊢
              exact smBufSync_of_eq (hsync hp_lt)
                (by det_simp [c', c0_rMode, exec, set_regs])
                (by det_simp [c', c0_rMode, exec, set_regs])
                (by det_simp [c', c0_rMode, exec, set_regs])⟩)
        (fun _ _ ⟨_, _, hrM2, ht2_2, _⟩ => by simp only [condHolds, decide_eq_true_eq]; rw [ht2_2, hrM2]; exact heq81)
    · set sFlip : SpqrMState := { sF with mode := 0, slots := setSlot (clearRange sPre.slots 82 22) 81 vt, encPtsRev := [], encPolysRev := [], decPtsRev := [] }
      rw [show spqrValRamOut topEnd p1 val sPre = sFlip by
        by_cases hv0 : val = 0 <;> simp [spqrValRamOut, spqrFinishVal, spqrEnterSub, hm3, hrem, ht7, heq81, sFlip, sF, frameAfterPush, vt, hv0]]
      exact vIteF hbFlip (vStr (iteElseBlk hbFlip) (fun c2 ⟨⟨hc1, hmhp, _⟩, _, _, _, ht3_2⟩ => by
          have hmhp' : c2.data.mem hp ≤ 1 + sPre.pos := hmhp
          have hH : c2.data.regs regHp = hp := by simpa [exec, set_regs, show regHp ≠ rAcc by decide, show regHp ≠ rMode by decide] using hc1.reg_hp
          det_simp [enterSub7FlipCode, hH, ht3_2, show hp ≠ hp + 81 by omega]; and_intros <;> exact fits_mono hfit (by omega))
        fun c2 ⟨⟨hc1, hmhp, _, hrA1, hms1, hsync⟩, hq2, hrM2, _, ht3_2⟩ => by
          set c' := execs enterSub7FlipCode c2
          have hH_c2 : c2.data.regs regHp = hp := by simpa [exec, set_regs, show regHp ≠ rAcc by decide, show regHp ≠ rMode by decide] using hc1.reg_hp
          have hmem : c'.data.mem = Function.update (Function.update c2.data.mem (hp + 81) vt) hp (c2.data.mem hp + 1) := by
            det_simp [c', enterSub7FlipCode, hH_c2, ht3_2, hrM2, show hp ≠ hp + 81 by omega]
          have hkeep : ∀ u : Fin numRegs, u.val < 13 → u ≠ rMode → c'.data.regs u = (exec (.const rMode (220 + vt)) c2).data.regs u :=
            fun u hu hne => by simpa [exec, set_regs, hne] using execs_keep_lt13_neMode (code := enterSub7FlipCode) (c := c2) (by rfl) u hu hne
          have hk : ∀ u : Fin numRegs, u.val < 13 → u ≠ rMode → u ≠ rAcc →
              c'.data.regs u = Function.update (exec (.const rMode (220 + vt)) c2).data.regs rAcc ((hp + 400 + 3 * topEnd) + 128 * rowOf sF.ctx (sPre.slots 81)) u :=
            fun u hu hne hA => by rw [Function.update_of_ne hA]; exact hkeep u hu hne
          have hout : ∀ a, a ≠ hp → a ≠ hp + 81 → c'.data.mem a = c2.data.mem a := fun a h1 h2 => by rw [hmem, Function.update_of_ne h1, Function.update_of_ne h2]
          have hv1 : SpqrV1MemRel c2.data.mem hp _ { sF with slots := sPre.slots } := hc1.v1_rel
          have hgen1 : 1 ≤ c2.data.mem hp := hv1.gen_pos.1
          have hmhp0 : c2.data.mem hp ≤ 1 + sPre.pos := hmhp
          have hmhp' : c'.data.mem hp = c2.data.mem hp + 1 := by rw [hmem, Function.update_self]
          have hfl_low : ∀ k, k < 81 → sFlip.slots k = sPre.slots k := fun k hk => by
            simp [sFlip, setSlot, clearRange, show k ≠ 81 by omega, show ¬ (82 ≤ k ∧ k < 82 + 22) by omega]
          have hfp := hk regFp (by decide) (by decide) (by decide)
          refine ⟨spqrCore_updMem hc1 (fun a => a = hp ∨ a = hp + 81)
              (fun a ha => hout a (fun e => ha (Or.inl e)) (fun e => ha (Or.inr e)))
              (fun _ h => by rcases h with h | h <;> omega) (fun _ h => by rcases h with h | h <;> omega) (fun _ h => by rcases h with h | h <;> omega)
              (by simp [c', enterSub7FlipCode, execs_queries, exec, hq2, hc1.queries_eq])
              ((hk regHp (by decide) (by decide) (by decide)).trans hc1.reg_hp) (hfp ▸ hc1.hp_dyn_lo) (hfp ▸ hc1.hp_dyn_hi)
              ((hk rW (by decide) (by decide) (by decide)).trans hc1.reg_w) ((hk rMask (by decide) (by decide) (by decide)).trans hc1.reg_mask)
              ((hk rEnd (by decide) (by decide) (by decide)).trans hc1.reg_end) ((hk rPos (by decide) (by decide) (by decide)).trans hc1.reg_pos)
              ((hk rDepth (by decide) (by decide) (by decide)).trans hc1.reg_depth) (by det_simp [c', enterSub7FlipCode, encMT, sFlip])
              (by rw [hkeep rAcc (by decide) (by decide)]; simpa [encCtx, hsF_gd, sFlip, setSlot] using hrA1)
              ((hk rShift (by decide) (by decide) (by decide)).trans hc1.reg_shift)
              (fun k h1 h2 => by rw [hfl_low k (by omega), hout _ (by omega) (by omega)]; exact hc1.vn_slots k h1 h2)
              (fun k h1 h2 => by rw [hfl_low k (by omega), hout _ (by omega) (by omega)]; exact hc1.ch_slots k h1 h2)
              ((hout _ (by omega) (by omega)).trans hc1.acc_slot) ((hout _ (by omega) (by omega)).trans hc1.err_slot)
              (fun h => absurd hsF_gd h) ((hout _ (by omega) (by omega)).trans hc1.link_slot)
              (by dsimp only [sFlip]; simp only [setSlot, Function.update_self]; exact MsgStkMem_of_agree hms1 (fun a h1 h2 => hout a (by omega) (by omega)))
              (fun j _ h2 => by dsimp only [sFlip] at h2; rw [hsF_gd] at h2; omega)
              { gen_pos := by rw [hmhp']; have := hv1.gen_pos.1; dsimp only [sFlip]; rw [hsF_pos]; omega
                slot80 := by rw [hout (hp + 80) (by omega) (by omega), hfl_low 80 (by decide)]; exact hv1.slot80
                slot81 := by rw [hmem, Function.update_of_ne (by omega), Function.update_self]; simp [sFlip, setSlot]
                stamps_le := fun k hk1 hk2 => by rw [hout (hp + 49 + k) (by omega) (by omega), hmhp']; have := hv1.stamps_le k hk1 hk2; omega
                scalars := fun k hk => by
                  have hk_rng : 82 ≤ k ∧ k ≤ 103 := by unfold isV1ScalarSlot at hk; omega
                  have hst_lt : c'.data.mem (hp + 49 + k) < c'.data.mem hp := by
                    rw [hout (hp + 49 + k) (by omega) (by omega), hmhp']; have := hv1.stamps_le k hk_rng.1 hk_rng.2; omega
                  exact ⟨fun heq => by omega, fun _ => ⟨by simp [sFlip, setSlot, clearRange, show k ≠ 81 by omega, show 82 ≤ k ∧ k < 82 + 22 by omega], fun h1 => by omega⟩⟩
                enc_le := by rw [hout (hp + 95) (by omega) (by omega), hmhp']; have := hv1.enc_le; omega
                enc_on := fun h95 => by simp [sFlip, setSlot, clearRange] at h95
                enc_off := fun _ => by rw [hout (hp + 95) (by omega) (by omega), hmhp']; have := hv1.enc_le; exact ⟨by omega, fun h1 => by omega⟩
                dec_le := by rw [hout (hp + 99) (by omega) (by omega), hmhp']; have := hv1.dec_le; omega
                dec_on := fun h99 => by simp [sFlip, setSlot, clearRange] at h99
                dec_off := fun _ => by rw [hout (hp + 99) (by omega) (by omega), hmhp']; have := hv1.dec_le; exact ⟨by omega, fun h1 => by omega⟩ },
            fun hp_lt => by dsimp only [sFlip] at hp_lt ⊢; rw [hsF_pos] at hp_lt ⊢
                            exact smBufSync_of_eq (hsync hp_lt) (hkeep rPtr (by decide) (by decide)) (hkeep rBuf (by decide) (by decide)) (hkeep rRem (by decide) (by decide))⟩)
        (fun _ _ ⟨_, _, hrM2, ht2_2, _⟩ => by simp only [condHolds, decide_eq_false_iff_not]; rw [ht2_2, hrM2]; exact heq81)
  exact ⟨vSeq (vSeq hPush hVt) hFl (ht := by split_ifs <;> omega), by simp only [hrem, ↓reduceIte]; split_ifs <;> omega⟩

/-- `mode = 3, target = 10` (`Chunked.* -> Unchunked.*`, `enterSub10Ok o`, 25 instrs). -/
private theorem enterSub10_ok_det (o : Nat) (hb : BlockAt p o (enterSub10Ok o))
    {fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {sPre : SpqrMState} {p1 val : Nat}
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * topEnd + 3200))
    (hInv : SpqrMInv topEnd sPre) (herr : sPre.err = 0) (hm3 : sPre.mode = 3) (ht10 : sPre.target = 10)
    (hrem : ¬ (sPre.curEnd - p1 < val)) (hval_le : p1 + val ≤ topEnd) (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0) :
    ∃ g, DetB (spec := spec) w M p o 25 (ValPre w fp hp x topEnd q0 m0 sPre p1 val) g
      (fun _ c' => ValPost w fp hp x topEnd q0 m0 (spqrValRamOut topEnd p1 val sPre) c') (if val = 0 then 11 else 24) := by
  have hgd : sPre.grpDepth = 0 := hInv.mt_ok.2.1 (by omega)
  have hvp : ValidParent 10 sPre.ctx := by simpa [ht10] using (hInv.mt_ok.2.2.1 hm3).2.2.1
  have hd3 : sPre.msgDepth ≤ 3 := by have := hvp.1; have := (hInv.ctx_ok herr).2; have := ctxTier_le_four 10; omega
  have hlen : sPre.msgStk.length = sPre.msgDepth := validMsgTiers_len hInv.tiers_ok
  have h81_le : sPre.slots 81 ≤ 11 := hInv.var_tag.1
  set sF := frameAfterPush p1 val 10 sPre
  have hsF_stk4 : sF.msgStk.length ≤ 4 := by dsimp only [sF, frameAfterPush]; split_ifs <;> simp [hlen] <;> omega
  rw [show spqrValRamOut topEnd p1 val sPre = { sF with mode := 0, slots := setSlot sF.slots 82 1 } by
    by_cases hv0 : val = 0 <;> simp [spqrValRamOut, spqrFinishVal, spqrEnterSub, hm3, hrem, ht10, sF, frameAfterPush, hv0]]
  have hbTail : BlockAt p (o + 16) enterSub10Tail := by simpa only [enterSub10PushIte_length] using hb.right
  have hPush := frame_push_ite_det (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (x := x) (topEnd := topEnd) (q0 := q0) (m0 := m0)
    (p1 := p1) (val := val) (nextCtx := 10) enterSub10Push o 16 14 hb.left hsh0 ha0 fun hv0 =>
    vStr (iteThenBlk hb.left) (fun c ⟨hc, _, _, ht1, _⟩ => by
        det_simp [enterSub10Push, hc.reg_hp, hc.reg_end, hc.reg_pos, ht1,
          show hp + 81 ≠ hp + 104 + 2 * sPre.msgDepth + 1 by omega, show hp + 81 ≠ hp + 104 + 2 * sPre.msgDepth by omega,
          show hp + 255 ≠ hp + 104 + 2 * sPre.msgDepth + 1 by omega, show hp + 255 ≠ hp + 104 + 2 * sPre.msgDepth by omega,
          hc.v1_rel.slot81, hc.tbl_rel.uc_cached]; and_intros <;> fits_close)
      fun c ⟨hc, _, _, ht1, hsync⟩ => exec_push_frame_step hc hsync hv0 hgd hsh0 ha0 hlen hd3 (by rfl)
        (by det_simp [enterSub10Push, hc.reg_end, hc.reg_depth])
        (by det_simp [enterSub10Push, hc.reg_end]; omega) (by det_simp [enterSub10Push, hc.reg_pos, ht1])
        (by det_simp [enterSub10Push, hc.reg_hp, hc.reg_end,
              show hp + 81 ≠ hp + 104 + 2 * sPre.msgDepth + 1 by omega, show hp + 81 ≠ hp + 104 + 2 * sPre.msgDepth by omega,
              show hp + 255 ≠ hp + 104 + 2 * sPre.msgDepth + 1 by omega, show hp + 255 ≠ hp + 104 + 2 * sPre.msgDepth by omega,
              show (hp + 400 + 3 * topEnd + 2688) + sPre.slots 81 ≠ hp + 104 + 2 * sPre.msgDepth + 1 by omega,
              show (hp + 400 + 3 * topEnd + 2688) + sPre.slots 81 ≠ hp + 104 + 2 * sPre.msgDepth by omega,
              hc.v1_rel.slot81, hc.tbl_rel.uc_cached, hc.tbl_rel.uc_ptrs (sPre.slots 81) h81_le])
  exact vSeq hPush (vStr hbTail (fun c1 ⟨hc1, _⟩ => by det_simp [enterSub10Tail, hc1.reg_hp]; and_intros <;> fits_close)
    fun c1 ⟨hc1, hsync⟩ => by
      have hmem : (execs enterSub10Tail c1).data.mem = Function.update (Function.update c1.data.mem (hp + 82) 1) (hp + 49 + 82) (c1.data.mem hp) := by
        det_simp [enterSub10Tail, hc1.reg_hp, show hp ≠ hp + 82 by omega, show hp + 82 + 49 = hp + 49 + 82 by omega]
      have hc' := core_upd_v1_scalar (core_set_queries hc1 ((execs_queries enterSub10Tail c1).trans hc1.queries_eq))
        (k := 82) (v := 1) (by unfold isV1ScalarSlot; omega) hsF_stk4 (execs_keep_lt13_neMode (code := enterSub10Tail) (by rfl)) (by det_simp [enterSub10Tail])
      rw [← hmem] at hc'
      have hsF_pos : sF.pos = p1 := by dsimp only [sF, frameAfterPush]; split_ifs <;> rfl
      exact ⟨hc', fun hp_lt => by dsimp only at hp_lt ⊢; rw [hsF_pos] at hp_lt ⊢; exact smBufSync_avoid (hsync hp_lt) (by rfl)⟩)
    (ht := by simp only [enterSub10Tail, List.length_cons, List.length_nil]; split_ifs <;> omega)

/-- `mode = 3, target = 5` (`Chain -> Chain.params`, `enterSub5Ok o`, 15 instrs). -/
private theorem enterSub5_ok_det (o : Nat) (hb : BlockAt p o (enterSub5Ok o))
    {fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {sPre : SpqrMState} {p1 val : Nat}
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * topEnd + 3200))
    (hInv : SpqrMInv topEnd sPre) (hTc : spqrTargetCtxInv sPre)
    (herr : sPre.err = 0) (hm3 : sPre.mode = 3) (ht5 : sPre.target = 5)
    (hrem : ¬ (sPre.curEnd - p1 < val)) (hval_le : p1 + val ≤ topEnd) (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0) :
    ∃ g, DetB (spec := spec) w M p o 15 (ValPre w fp hp x topEnd q0 m0 sPre p1 val) g
      (fun _ c' => ValPost w fp hp x topEnd q0 m0 (spqrValRamOut topEnd p1 val sPre) c') (if val = 0 then 7 else 14) := by
  have hgd : sPre.grpDepth = 0 := hInv.mt_ok.2.1 (by omega)
  have hctx2 : sPre.ctx = 2 := hTc.1 ⟨hm3, ht5⟩
  have hd3 : sPre.msgDepth ≤ 3 := by have := (hInv.ctx_ok herr).2; rw [hctx2] at this; simp [ctxTier] at this; omega
  have hlen : sPre.msgStk.length = sPre.msgDepth := validMsgTiers_len hInv.tiers_ok
  set sF := frameAfterPush p1 val 5 sPre
  rw [show spqrValRamOut topEnd p1 val sPre = { sF with mode := 0, slots := setSlot sF.slots 16 1 } by
    by_cases hv0 : val = 0 <;> simp [spqrValRamOut, spqrFinishVal, spqrEnterSub, hm3, hrem, ht5, sF, frameAfterPush, hv0]]
  have hbTail : BlockAt p (o + 10) enterSub5Tail := by simpa only [enterSub5PushIte_length] using hb.right
  have hPush := frame_push_ite_det (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (x := x) (topEnd := topEnd) (q0 := q0) (m0 := m0)
    (p1 := p1) (val := val) (nextCtx := 5) enterSub5Push o 10 8 hb.left hsh0 ha0 fun hv0 =>
    vStr (iteThenBlk hb.left) (fun c ⟨hc, _, _, ht1, _⟩ => by
        have hrAcc_val : c.data.regs rAcc = (hp + 400 + 3 * topEnd) + 256 := by simpa [encCtx, hgd, hctx2, rowOf] using hc.reg_acc
        det_simp [enterSub5Push, hc.reg_end, hc.reg_pos, hrAcc_val, ht1]; and_intros <;> fits_close)
      fun c ⟨hc, _, _, ht1, hsync⟩ =>
        have hrAcc_val : c.data.regs rAcc = (hp + 400 + 3 * topEnd) + 256 := by simpa [encCtx, hgd, hctx2, rowOf] using hc.reg_acc
        exec_push_frame_step hc hsync hv0 hgd hsh0 ha0 hlen hd3 (by rfl)
          (by det_simp [enterSub5Push, hc.reg_end, hc.reg_depth])
          (by det_simp [enterSub5Push, hc.reg_end]; omega) (by det_simp [enterSub5Push, hc.reg_pos, ht1])
          (by det_simp [enterSub5Push, hrAcc_val, rowOf]; try omega)
  exact vSeq hPush (vStr hbTail (fun c1 ⟨hc1, _⟩ => by det_simp [enterSub5Tail, hc1.reg_hp]; and_intros <;> fits_close)
    fun c1 ⟨hc1, hsync⟩ => by
      have hmem : (execs enterSub5Tail c1).data.mem = Function.update c1.data.mem (hp + 16) 1 := by det_simp [enterSub5Tail, hc1.reg_hp]
      have hc' := core_upd_low_slot (core_set_queries hc1 ((execs_queries enterSub5Tail c1).trans hc1.queries_eq))
        (k := 16) (v := 1) (Or.inr ⟨by decide, by decide⟩) (execs_keep_lt13_neMode (code := enterSub5Tail) (by rfl)) (by det_simp [enterSub5Tail])
      rw [← hmem] at hc'
      have hsF_pos : sF.pos = p1 := by dsimp only [sF, frameAfterPush]; split_ifs <;> rfl
      exact ⟨hc', fun hp_lt => by dsimp only at hp_lt ⊢; rw [hsF_pos] at hp_lt ⊢; exact smBufSync_avoid (hsync hp_lt) (by rfl)⟩)
    (ht := by simp only [enterSub5Tail, List.length_cons, List.length_nil]; split_ifs <;> omega)

/-! ### 4b. Row-driven `mode = 3` entry (`enterRowSub`, `target ∈ {1,2,3,4,6,8,9,11,12,13}`) -/

private theorem frameAfterPush_props {p1 val nextCtx : Nat} {sPre : SpqrMState} :
    let sF := frameAfterPush p1 val nextCtx sPre
    sF.pos = p1 ∧ sF.mode = sPre.mode ∧ sF.target = sPre.target ∧
    sF.nextVarTag = sPre.nextVarTag ∧ sF.curLinkIdx = sPre.curLinkIdx ∧
    sF.grpDepth = sPre.grpDepth ∧ sF.grpStk = sPre.grpStk ∧ sF.err = sPre.err ∧
    sF.acc = 0 ∧ sF.shift = 0 ∧ sF.slots = sPre.slots ∧
    sF.encPtsRev = sPre.encPtsRev ∧ sF.encPolysRev = sPre.encPolysRev ∧
    sF.decPtsRev = sPre.decPtsRev := by
  dsimp only [frameAfterPush]
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Transfer `SpqrCoreInv` when `rMode := 0` and unstamped V1 outer presence slot `80` is set to `1`. -/
private theorem core_upd_slot80 {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat}
    {s : SpqrMState} {q : Nat} {regs regs' : Fin numRegs → Nat} {mem : Nat → Nat}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 s q regs mem)
    (hr_keep : ∀ u : Fin numRegs, u.val < 13 → u ≠ rMode → regs' u = regs u)
    (hr_mode : regs' rMode = 0) :
    SpqrCoreInv w fp hp x topEnd q0 m0
      { s with mode := 0, slots := setSlot s.slots 80 1 }
      q regs' (Function.update mem (hp + 80) 1) := by
  have hout : ∀ a, a ≠ hp + 80 → Function.update mem (hp + 80) 1 a = mem a := fun _ h => Function.update_of_ne h _ _
  have hv1 := hc.v1_rel
  exact spqrCore_updMode0 hc (· = hp + 80) hout (fun _ h => by omega) (fun _ _ _ h => by omega)
    rfl hr_keep hr_mode (by simp [setSlot])
    (fun j h1 h2 => by rw [hout _ (by omega)]; simp [setSlot, Function.update_apply, show j ≠ 80 by omega, hc.vn_slots j h1 h2])
    (fun j h1 h2 => by rw [hout _ (by omega)]; simp [setSlot, Function.update_apply, show j ≠ 80 by omega, hc.ch_slots j h1 h2])
    ((hout _ (by omega)).trans hc.link_slot)
    { gen_pos := by rw [hout _ (by omega)]; exact hv1.gen_pos
      slot80 := by simp [setSlot]
      slot81 := by rw [hout _ (by omega)]; simpa [setSlot] using hv1.slot81
      stamps_le := fun j h1 h2 => by rw [hout _ (by omega), hout _ (by omega)]; exact hv1.stamps_le j h1 h2
      scalars := fun j hj => by have : 82 ≤ j ∧ j ≤ 103 := by unfold isV1ScalarSlot at hj; omega
                                rw [hout _ (by omega), hout _ (by omega), hout _ (by omega)]; simp [setSlot, show j ≠ 80 by omega]; exact hv1.scalars j hj
      enc_le := by rw [hout _ (by omega), hout _ (by omega)]; exact hv1.enc_le
      enc_on := fun h95 => by simp [setSlot] at h95; obtain ⟨he, c1, c2⟩ := hv1.enc_on h95
                              rw [hout _ (by omega), hout _ (by omega), hout _ (by omega), hout _ (by omega)]
                              exact ⟨he, SliceChain_of_agree (fun a _ _ => hout a (by omega)) c1, SliceChain_of_agree (fun a _ _ => hout a (by omega)) c2⟩
      enc_off := fun h95 => by simp [setSlot] at h95; rw [hout _ (by omega), hout _ (by omega), hout _ (by omega), hout _ (by omega)]; exact hv1.enc_off h95
      dec_le := by rw [hout _ (by omega), hout _ (by omega)]; exact hv1.dec_le
      dec_on := fun h99 => by simp [setSlot] at h99; obtain ⟨hd, c3⟩ := hv1.dec_on h99
                              rw [hout _ (by omega), hout _ (by omega), hout _ (by omega)]
                              exact ⟨hd, SliceChain_of_agree (fun a _ _ => hout a (by omega)) c3⟩
      dec_off := fun h99 => by simp [setSlot] at h99; rw [hout _ (by omega), hout _ (by omega), hout _ (by omega)]; exact hv1.dec_off h99 }

private def MidTree (w fp hp x topEnd q0 : Nat) (m0 : Nat → Nat)
    (sF : SpqrMState) (metaVal p1 : Nat) (c : RAMCfg numRegs) : Prop :=
  SpqrCoreInv w fp hp x topEnd q0 m0 sF c.queries c.data.regs c.data.mem ∧
  c.data.regs t2 = metaVal ∧ (p1 < topEnd → SmBufSync w x m0 p1 c)

private theorem midTree_exec_const_t3 {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat}
    {sF : SpqrMState} {metaVal p1 : Nat} {c : RAMCfg numRegs}
    (h : MidTree w fp hp x topEnd q0 m0 sF metaVal p1 c) (v : Nat) :
    MidTree w fp hp x topEnd q0 m0 sF metaVal p1 (exec (.const t3 v) c) :=
  ⟨core_set_t23 h.1 t3 (Or.inr rfl) v, by simp +decide [exec, set_regs, h.2.1],
    fun hp_lt => smBufSync_of_eq (h.2.2 hp_lt) (by simp +decide [exec, set_regs])
      (by simp +decide [exec, set_regs]) (by simp +decide [exec, set_regs])⟩

private theorem mConstT {K : Nat} {cnd : RAMCond numRegs}
    {e t : List (RAMInstr numRegs)} {o len ot lt tT tB : Nat}
    {fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {sF sOut : SpqrMState} {metaVal p1 : Nat}
    (hb : BlockAt p o ([RAMInstr.const t3 K] ++ iteCode cnd e t (o + 1))) (hw : 64 ≤ w)
    (hT : ∃ gT, DetB (spec := spec) w M p ot lt (MidTree w fp hp x topEnd q0 m0 sF metaVal p1) gT
      (fun _ c' => ValPost w fp hp x topEnd q0 m0 sOut c') tT)
    (hcnd : ∀ c, MidTree w fp hp x topEnd q0 m0 sF metaVal p1 c → c.data.regs t3 = K → condHolds c cnd = true)
    (hK : K < 2 ^ 64 := by decide)
    (hot : (o + 1) + e.length + 2 = ot := by first | rfl | (simp; try omega))
    (hlt : t.length = lt := by first | rfl | (simp; try omega))
    (hlen : 1 + (e.length + 2 + lt) = len := by first | rfl | (simp; try omega))
    (htB : tT + 2 ≤ tB := by omega) :
    ∃ g, DetB (spec := spec) w M p o len (MidTree w fp hp x topEnd q0 m0 sF metaVal p1) g
      (fun _ c' => ValPost w fp hp x topEnd q0 m0 sOut c') tB :=
  genConstIteT hb hw (fun _ h => midTree_exec_const_t3 h K) (fun _ _ h => h) hT hcnd hK hot hlt hlen htB

private theorem mConstF {K : Nat} {cnd : RAMCond numRegs}
    {e t : List (RAMInstr numRegs)} {o len le tE tB : Nat}
    {fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {sF sOut : SpqrMState} {metaVal p1 : Nat}
    (hb : BlockAt p o ([RAMInstr.const t3 K] ++ iteCode cnd e t (o + 1))) (hw : 64 ≤ w)
    (hE : ∃ gE, DetB (spec := spec) w M p ((o + 1) + 1) le (MidTree w fp hp x topEnd q0 m0 sF metaVal p1) gE
      (fun _ c' => ValPost w fp hp x topEnd q0 m0 sOut c') tE)
    (hcnd : ∀ c, MidTree w fp hp x topEnd q0 m0 sF metaVal p1 c → c.data.regs t3 = K → condHolds c cnd = false)
    (hK : K < 2 ^ 64 := by decide)
    (hle : e.length = le := by first | rfl | (simp; try omega))
    (hlen : 1 + (le + 2 + t.length) = len := by first | rfl | (simp; try omega))
    (htB : tE + 3 ≤ tB := by omega) :
    ∃ g, DetB (spec := spec) w M p o len (MidTree w fp hp x topEnd q0 m0 sF metaVal p1) g
      (fun _ c' => ValPost w fp hp x topEnd q0 m0 sOut c') tB :=
  genConstIteF hb hw (fun _ h => midTree_exec_const_t3 h K) (fun _ _ h => h) (fun _ _ h => h) hE hcnd hK hle hlen htB

set_option linter.unusedSimpArgs false in
private theorem enterKind3_det (o : Nat) (hb : BlockAt p o enterKind3)
    {fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {sF : SpqrMState} {metaVal p1 : Nat}
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * topEnd + 3200)) (hsF_pos : sF.pos = p1) (hstk4 : sF.msgStk.length ≤ 4) :
    ∃ g, DetB (spec := spec) w M p o 9 (MidTree w fp hp x topEnd q0 m0 sF metaVal p1) g
      (fun _ c' => ValPost w fp hp x topEnd q0 m0 { sF with mode := 0, slots := setSlot sF.slots 84 1 } c') 9 :=
  vStr hb (fun c ⟨hc, _, _⟩ => by det_simp [enterKind3, hc.reg_hp]; and_intros <;> fits_close)
    fun c ⟨hc, _, hsync⟩ => by
      have hmem : (execs enterKind3 c).data.mem = Function.update (Function.update c.data.mem (hp + 84) 1) (hp + 49 + 84) (c.data.mem hp) := by
        det_simp [enterKind3, hc.reg_hp, show hp ≠ hp + 84 by omega, show hp + 84 + 49 = hp + 49 + 84 by omega]
      have hc' := core_upd_v1_scalar (core_set_queries hc ((execs_queries enterKind3 c).trans hc.queries_eq))
        (k := 84) (v := 1) (by unfold isV1ScalarSlot; omega) hstk4 (execs_keep_lt13_neMode (code := enterKind3) (by rfl)) (by det_simp [enterKind3])
      rw [← hmem] at hc'
      exact ⟨hc', fun hp_lt => by dsimp only at hp_lt ⊢; rw [hsF_pos] at hp_lt ⊢; exact smBufSync_avoid (hsync hp_lt) (by rfl)⟩

set_option linter.unusedSimpArgs false in
private theorem enterOneFlag_det (o : Nat) (hb : BlockAt p o enterOneFlag)
    {fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {sF : SpqrMState} {metaVal p1 r : Nat}
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * topEnd + 3200)) (hsF_pos : sF.pos = p1) (hr_rng : 1 ≤ r ∧ r ≤ 4)
    (hrM_eq : encMT (hp + 400 + 3 * topEnd) sF = (hp + 400 + 3 * topEnd) + 128 * r) :
    ∃ g, DetB (spec := spec) w M p o 6 (MidTree w fp hp x topEnd q0 m0 sF metaVal p1) g
      (fun _ c' => ValPost w fp hp x topEnd q0 m0 { sF with mode := 0, slots := setSlot sF.slots (rowFlagSlot r) 1 } c') 6 :=
  vStr hb (fun c ⟨hc, _, _⟩ => by det_simp [enterOneFlag, hc.reg_mode, hrM_eq]; and_intros <;> fits_close)
    fun c ⟨hc, _, hsync⟩ => by
      have hmem : (execs enterOneFlag c).data.mem = Function.update c.data.mem (hp + rowFlagSlot r) 1 := by
        det_simp [enterOneFlag, hc.reg_mode, hrM_eq, hc.tbl_rel.flag_cells r hr_rng.1 (by omega)]
      have hkeep := execs_keep_lt13_neMode (code := enterOneFlag) (c := c) (by rfl)
      have hrM0 : (execs enterOneFlag c).data.regs rMode = 0 := by det_simp [enterOneFlag]
      have hc0 := core_set_queries hc ((execs_queries enterOneFlag c).trans hc.queries_eq)
      refine ⟨by rw [hmem]; by_cases hr3 : r = 3; · subst hr3; exact core_upd_slot80 hc0 hkeep hrM0
                 · exact core_upd_low_slot hc0 (by unfold rowFlagSlot; split_ifs <;> omega) hkeep hrM0,
        fun hp_lt => by dsimp only at hp_lt ⊢; rw [hsF_pos] at hp_lt ⊢; exact smBufSync_avoid (hsync hp_lt) (by rfl)⟩

set_option linter.unusedSimpArgs false in
private theorem enterKindDir_det (o : Nat) (hb : BlockAt p o enterKindDir)
    {fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {sF : SpqrMState} {metaVal p1 : Nat}
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * topEnd + 3200)) (hsF_pos : sF.pos = p1) (hidx4 : sF.curLinkIdx ≤ 4)
    (hmv : metaVal = 20 ∨ metaVal = 26) :
    ∃ g, DetB (spec := spec) w M p o 7 (MidTree w fp hp x topEnd q0 m0 sF metaVal p1) g
      (fun _ c' => ValPost w fp hp x topEnd q0 m0 { sF with mode := 0, slots := setSlot sF.slots (metaVal + 12 * sF.curLinkIdx) 1 } c') 7 :=
  vStr hb (fun c ⟨hc, ht2, _⟩ => by det_simp [enterKindDir, hc.reg_hp, hc.link_slot, ht2]; and_intros <;> fits_close)
    fun c ⟨hc, ht2, hsync⟩ => by
      have hmem : (execs enterKindDir c).data.mem = Function.update c.data.mem (hp + (metaVal + 12 * sF.curLinkIdx)) 1 := by
        det_simp [enterKindDir, hc.reg_hp, hc.link_slot, ht2, show (hp + 12 * sF.curLinkIdx) + metaVal = hp + (metaVal + 12 * sF.curLinkIdx) by omega]
      have hc' := core_upd_low_slot (core_set_queries hc ((execs_queries enterKindDir c).trans hc.queries_eq))
        (k := metaVal + 12 * sF.curLinkIdx) (v := 1) (Or.inr ⟨by omega, by omega⟩) (execs_keep_lt13_neMode (code := enterKindDir) (by rfl)) (by det_simp [enterKindDir])
      rw [← hmem] at hc'
      exact ⟨hc', fun hp_lt => by dsimp only at hp_lt ⊢; rw [hsF_pos] at hp_lt ⊢; exact smBufSync_avoid (hsync hp_lt) (by rfl)⟩

private theorem enterKind8_det (o : Nat) (hb : BlockAt p o (enterKind8 o))
    {fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {sF : SpqrMState} {metaVal p1 : Nat}
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * topEnd + 3200)) (hsF_pos : sF.pos = p1) (hstk4 : sF.msgStk.length ≤ 4)
    (h19_le : sF.slots 19 ≤ 4) (h19_zero : ∀ k, 20 + 12 * sF.slots 19 ≤ k → k < 68 → sF.slots k = 0) :
    let cnt := sF.slots 19; let idx := if cnt < 4 then cnt else 4
    let cnt' := if cnt < 4 then cnt + 1 else 4
    let sl1 := clearRange (setSlot sF.slots 19 cnt') (20 + 12 * idx) 12
    ∃ g, DetB (spec := spec) w M p o 22 (MidTree w fp hp x topEnd q0 m0 sF metaVal p1) g
      (fun _ c' => ValPost w fp hp x topEnd q0 m0 { sF with mode := 0, curLinkIdx := idx, slots := sl1 } c')
      (if cnt < 4 then 15 else 12) := by
  dsimp only
  set cnt := sF.slots 19; set idx := if cnt < 4 then cnt else 4
  set cnt' := if cnt < 4 then cnt + 1 else 4; set sl1 := clearRange (setSlot sF.slots 19 cnt') (20 + 12 * idx) 12
  let Mid8 : RAMCfg numRegs → Prop := fun c1 =>
    SpqrCoreInv w fp hp x topEnd q0 m0 sF c1.queries c1.data.regs c1.data.mem ∧
    c1.data.regs t1 = cnt ∧ c1.data.regs t2 = 4 ∧ c1.data.regs t3 = hp + 19 ∧ (p1 < topEnd → SmBufSync w x m0 p1 c1)
  have hPre : ∃ g, DetB (spec := spec) w M p o 4 (MidTree w fp hp x topEnd q0 m0 sF metaVal p1) g (fun _ c1 => Mid8 c1) 4 :=
    vStr hb.left (fun c ⟨hc, _, _⟩ => by det_simp [enterKind8Pre, hc.reg_hp]; and_intros <;> fits_close)
      fun c ⟨hc, _, hsync⟩ =>
        ⟨spqrCore_regOnly hc (by rfl), by det_simp [enterKind8Pre, hc.reg_hp, hc.ch_slots 19 (by decide) (by decide)]; rfl,
          by det_simp [enterKind8Pre], by det_simp [enterKind8Pre, hc.reg_hp], fun h => smBufSync_avoid (hsync h) (by rfl)⟩
  by_cases hlt4 : cnt < 4
  · have hsl1_eq : sl1 = setSlot sF.slots 19 (cnt + 1) := by
      ext k; simp only [sl1, idx, cnt', hlt4, ↓reduceIte, clearRange, setSlot, Function.update_apply]
      by_cases hk : 20 + 12 * cnt ≤ k ∧ k < 20 + 12 * cnt + 12
      · rw [ite_eq_left hk, ite_eq_right (by omega)]; exact (h19_zero k hk.1 (by omega)).symm
      · rw [ite_eq_right hk]
    have hidx_eq : idx = cnt := by simp [idx, hlt4]
    rw [hsl1_eq, hidx_eq]
    exact vSeq hPre (vIteT hb.right (vStr (iteThenBlk hb.right)
        (fun c1 ⟨hc1, ht1, _, ht3, _⟩ => by det_simp [enterKind8Lt, hc1.reg_hp, ht1, ht3]; and_intros <;> fits_close)
        fun c1 ⟨hc1, ht1, _, ht3, hsync⟩ => by
          set c' := execs enterKind8Lt c1
          have hmem : c'.data.mem = Function.update (Function.update c1.data.mem (hp + 19) (cnt + 1)) (hp + 116) (hp + 12 * cnt) := by
            det_simp [c', enterKind8Lt, hc1.reg_hp, ht1, ht3, Nat.mul_comm cnt 12, Nat.add_comm hp]
          have hout : ∀ a, ¬(a = hp + 19 ∨ a = hp + 116) → c'.data.mem a = c1.data.mem a := fun a h => by
            rw [hmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact ⟨spqrCore_updMode0 hc1 (fun a => a = hp + 19 ∨ a = hp + 116) hout (fun _ h => by omega) (fun _ _ _ h => by omega)
              (execs_queries enterKind8Lt c1) (execs_keep_lt13_neMode (by rfl)) (by det_simp [c', enterKind8Lt]) (by simp [setSlot])
              (fun k h1 h2 => by rw [hout _ (by omega)]; simp [setSlot, show k ≠ 19 by omega, hc1.vn_slots k h1 h2])
              (fun k h1 h2 => by by_cases hk : k = 19 <;> [subst hk; (rw [hout _ (by omega)]; simp [setSlot, hk, hc1.ch_slots k h1 h2])]; rw [hmem, Function.update_of_ne (by omega), Function.update_self]; simp [setSlot])
              (by rw [hmem, Function.update_self])
              (SpqrV1MemRel_of_agree hc1.v1_rel (fun a ha => hout a (by rcases ha with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega))
                le_rfl (by simp [setSlot]) (by simp [setSlot]) (fun j hj => by unfold isV1ScalarSlot at hj; simp [setSlot, show j ≠ 19 by omega]) (by simp [setSlot]) (by simp [setSlot])),
            fun hp_lt => by dsimp only at hp_lt ⊢; rw [hsF_pos] at hp_lt ⊢; exact smBufSync_avoid (hsync hp_lt) (by rfl)⟩)
      (fun _ _ ⟨_, ht1, ht2, _, _⟩ => by simp only [condHolds, decide_eq_true_eq]; rw [ht1, ht2]; exact hlt4)) (ht := by simp [hlt4])
  · have hcnt4 : cnt = 4 := by omega
    have hsl1_out : ∀ k, (k < 68 ∨ 80 ≤ k) → sl1 k = sF.slots k := fun k hk => by
      simp only [sl1, idx, cnt', hlt4, ↓reduceIte, clearRange, setSlot, Function.update_apply]; rw [ite_eq_right (by omega)]
      split_ifs with h19 <;> [subst h19; rfl]; exact hcnt4.symm
    rw [show idx = 4 by simp [idx, hlt4]]
    exact vSeq hPre (vIteF hb.right (vStr (iteElseBlk hb.right)
        (fun c1 ⟨hc1, _, _, _, _⟩ => by det_simp [enterKind8Ge, hc1.reg_hp]; and_intros <;> fits_close)
        fun c1 ⟨hc1, _, _, _, hsync⟩ => by
          set c' := execs enterKind8Ge c1
          have hmem : c'.data.mem = Function.update c1.data.mem (hp + 116) (hp + 48) := by det_simp [c', enterKind8Ge, hc1.reg_hp, Nat.add_comm hp]
          have hout : ∀ a, a ≠ hp + 116 → c'.data.mem a = c1.data.mem a := fun a h => by rw [hmem, Function.update_of_ne h]
          exact ⟨spqrCore_updMode0 hc1 (· = hp + 116) hout (fun _ h => by omega) (fun _ _ _ h => by omega)
              (execs_queries enterKind8Ge c1) (execs_keep_lt13_neMode (by rfl)) (by det_simp [c', enterKind8Ge]) (hsl1_out 81 (Or.inr (by decide)))
              (fun k h1 h2 => by rw [hsl1_out k (Or.inl (by omega)), hout _ (by omega)]; exact hc1.vn_slots k h1 h2)
              (fun k h1 h2 => by rw [hsl1_out k (Or.inl (by omega)), hout _ (by omega)]; exact hc1.ch_slots k h1 h2)
              (by rw [hmem, Function.update_self])
              (SpqrV1MemRel_of_agree hc1.v1_rel (fun a ha => hout a (by rcases ha with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega))
                le_rfl (hsl1_out 80 (Or.inr (by decide))) (hsl1_out 81 (Or.inr (by decide)))
                (fun k hk => hsl1_out k (Or.inr (by unfold isV1ScalarSlot at hk; omega))) (hsl1_out 95 (Or.inr (by decide))) (hsl1_out 99 (Or.inr (by decide)))),
            fun hp_lt => by dsimp only at hp_lt ⊢; rw [hsF_pos] at hp_lt ⊢; exact smBufSync_avoid (hsync hp_lt) (by rfl)⟩)
      (fun _ _ ⟨_, ht1, ht2, _, _⟩ => by simp only [condHolds, decide_eq_false_iff_not]; rw [ht1, ht2]; exact hlt4)) (ht := by simp [hlt4])

set_option linter.unusedSimpArgs false in
private theorem enterKind1_det (o : Nat) (hb : BlockAt p o (enterKind1 o))
    {fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {sF : SpqrMState} {p1 : Nat}
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * topEnd + 3200)) (hsF_pos : sF.pos = p1) (h95_le : sF.slots 95 ≤ 1)
    (h95_zero : sF.slots 95 = 0 → sF.encPtsRev = [] ∧ sF.encPolysRev = []) :
    ∃ g, DetB (spec := spec) w M p o 14 (MidTree w fp hp x topEnd q0 m0 sF 1 p1) g
      (fun _ c' => ValPost w fp hp x topEnd q0 m0 { sF with mode := 0, slots := setSlot sF.slots 95 1 } c') 13 := by
  let MidK1 : RAMCfg numRegs → Prop := fun c1 =>
    c1.queries = q0 ∧ c1.data.regs t1 = c1.data.mem hp ∧ c1.data.regs t2 = 1 ∧
    c1.data.regs t3 = hp + 95 ∧ c1.data.regs rMode = c1.data.mem (hp + 95) ∧
    ∃ c0, MidTree w fp hp x topEnd q0 m0 sF 1 p1 c0 ∧ c1.data.mem = c0.data.mem ∧
      (∀ u : Fin numRegs, u.val < 13 → u ≠ rMode → c1.data.regs u = c0.data.regs u)
  have hPre : ∃ g, DetB (spec := spec) w M p o 4 (MidTree w fp hp x topEnd q0 m0 sF 1 p1) g (fun _ c1 => MidK1 c1) 4 :=
    vStr hb.left (fun c ⟨hc, _, _⟩ => by det_simp [enterKind1Pre, hc.reg_hp]; and_intros <;> fits_close)
      fun c hm0 => ⟨(execs_queries enterKind1Pre c).trans hm0.1.queries_eq, by det_simp [enterKind1Pre, hm0.1.reg_hp],
        by det_simp [enterKind1Pre, hm0.2.1], by det_simp [enterKind1Pre, hm0.1.reg_hp],
        by det_simp [enterKind1Pre, hm0.1.reg_hp], c, hm0, rfl, execs_keep_lt13_neMode (by rfl)⟩
  by_cases h95 : sF.slots 95 = 1
  · rw [show setSlot sF.slots 95 1 = sF.slots by ext k; simp only [setSlot, Function.update_apply]; split_ifs with hk <;> [subst hk; rfl]; exact h95.symm]
    exact vSeq hPre (vIteT (tB := 9) hb.right (vC0Keep (iteThenBlk hb.right) hw fun c1 ⟨hq1, _, _, _, _, c0, ⟨hc, _, hsync⟩, hmem1, hkeep1⟩ =>
        ⟨c0, hc, hq1, hmem1, hkeep1, by rwa [hsF_pos]⟩)
      (fun _ _ ⟨_, ht1, _, _, hrM, _, ⟨hc, _⟩, hmem1, _⟩ => by simp only [condHolds, decide_eq_true_eq]; rw [hrM, ht1, hmem1]; exact (hc.v1_rel.enc_on h95).1))
  · obtain ⟨hep0, hepo0⟩ := h95_zero (by omega)
    exact vSeq hPre (vIteF hb.right (vStr (iteElseBlk hb.right)
        (fun c1 ⟨_, _, ht2, ht3, _, _⟩ => by det_simp [enterKind1Init, ht2, ht3]; and_intros <;> fits_close)
        fun c1 ⟨hq1, ht1, ht2, ht3, _, c0, ⟨hc, _, hsync⟩, hmem1, hkeep1⟩ => by
          set c' := execs enterKind1Init c1
          have hmem : c'.data.mem = Function.update (Function.update (Function.update c0.data.mem (hp + 95) (c0.data.mem hp)) (hp + 97) 0) (hp + 98) 0 := by
            det_simp [c', enterKind1Init, ht1, ht2, ht3, hmem1, show hp + 95 + 1 + 1 = hp + 97 by omega, show hp + 97 + 1 = hp + 98 by omega]
          have hk' : ∀ u : Fin numRegs, u.val < 13 → u ≠ rMode → c'.data.regs u = c0.data.regs u :=
            fun u hu hne => (execs_keep_lt13_neMode (by rfl) u hu hne).trans (hkeep1 u hu hne)
          have hout : ∀ a, ¬(a = hp + 95 ∨ a = hp + 97 ∨ a = hp + 98) → c'.data.mem a = c0.data.mem a := fun a h => by
            rw [hmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          have hv1 := hc.v1_rel
          refine ⟨spqrCore_updMode0 hc (fun a => a = hp + 95 ∨ a = hp + 97 ∨ a = hp + 98) hout (fun _ h => by omega) (fun _ _ _ h => by omega)
              ((execs_queries enterKind1Init c1).trans (hq1.trans hc.queries_eq.symm)) hk' (by det_simp [c', enterKind1Init]) (by simp [setSlot])
              (fun k h1 h2 => by rw [hout _ (by omega)]; simp [setSlot, show k ≠ 95 by omega, hc.vn_slots k h1 h2])
              (fun k h1 h2 => by rw [hout _ (by omega)]; simp [setSlot, show k ≠ 95 by omega, hc.ch_slots k h1 h2])
              ((hout _ (by omega)).trans hc.link_slot)
              { gen_pos := by rw [hout hp (by omega)]; exact hv1.gen_pos
                slot80 := by rw [hout _ (by omega)]; simpa [setSlot] using hv1.slot80
                slot81 := by rw [hout _ (by omega)]; simpa [setSlot] using hv1.slot81
                stamps_le := fun k h1 h2 => by rw [hout _ (by omega), hout hp (by omega)]; exact hv1.stamps_le k h1 h2
                scalars := fun k hk => by have : 82 ≤ k ∧ k ≤ 103 ∧ k ≠ 95 ∧ k ≠ 97 ∧ k ≠ 98 := by unfold isV1ScalarSlot at hk; omega
                                          rw [hout _ (by omega), hout hp (by omega), hout _ (by omega)]; simp [setSlot, this.2.2.1]; exact hv1.scalars k hk
                enc_le := by rw [hout hp (by omega), hmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
                enc_on := fun _ => by dsimp only; rw [hep0, hepo0, hout hp (by omega), hmem]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self]; exact ⟨trivial, rfl, rfl⟩
                enc_off := fun h => by simp [setSlot] at h
                dec_le := by rw [hout _ (by omega), hout hp (by omega)]; exact hv1.dec_le
                dec_on := fun h99 => by simp [setSlot] at h99; obtain ⟨hd, hc102⟩ := hv1.dec_on h99
                                        rw [hout _ (by omega), hout hp (by omega), hout _ (by omega)]; exact ⟨hd, SliceChain_of_agree (fun a _ _ => hout a (by omega)) hc102⟩
                dec_off := fun h99 => by simp [setSlot] at h99; rw [hout _ (by omega), hout hp (by omega), hout _ (by omega)]; exact hv1.dec_off h99 },
            fun hp_lt => by dsimp only at hp_lt ⊢; rw [hsF_pos] at hp_lt ⊢
                            exact smBufSync_of_eq (hsync hp_lt) (hk' rPtr (by decide) (by decide)) (hk' rBuf (by decide) (by decide)) (hk' rRem (by decide) (by decide))⟩)
      (fun _ _ ⟨_, ht1, _, _, hrM, _, ⟨hc, _⟩, hmem1, _⟩ => by
        simp only [condHolds, decide_eq_false_iff_not]; rw [hrM, ht1, hmem1]; have := (hc.v1_rel.enc_off (by omega)).1; omega))

set_option linter.unusedSimpArgs false in
private theorem enterKind2_det (o : Nat) (hb : BlockAt p o (enterKind2 o))
    {fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {sF : SpqrMState} {metaVal p1 : Nat}
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * topEnd + 3200)) (hsF_pos : sF.pos = p1) (h99_le : sF.slots 99 ≤ 1)
    (h99_zero : sF.slots 99 = 0 → sF.decPtsRev = []) :
    ∃ g, DetB (spec := spec) w M p o 12 (MidTree w fp hp x topEnd q0 m0 sF metaVal p1) g
      (fun _ c' => ValPost w fp hp x topEnd q0 m0 { sF with mode := 0, slots := setSlot sF.slots 99 1 } c') 11 := by
  let MidK2 : RAMCfg numRegs → Prop := fun c1 =>
    c1.queries = q0 ∧ c1.data.regs t1 = c1.data.mem hp ∧
    c1.data.regs t2 = c1.data.mem (hp + 99) ∧ c1.data.regs t3 = hp + 99 ∧
    ∃ c0, MidTree w fp hp x topEnd q0 m0 sF metaVal p1 c0 ∧ c1.data.mem = c0.data.mem ∧
      (∀ u : Fin numRegs, u.val < 13 → c1.data.regs u = c0.data.regs u)
  have hPre : ∃ g, DetB (spec := spec) w M p o 4 (MidTree w fp hp x topEnd q0 m0 sF metaVal p1) g (fun _ c1 => MidK2 c1) 4 :=
    vStr hb.left (fun c ⟨hc, _, _⟩ => by det_simp [enterKind2Pre, hc.reg_hp]; and_intros <;> fits_close)
      fun c hm0 => ⟨(execs_queries enterKind2Pre c).trans hm0.1.queries_eq, by det_simp [enterKind2Pre, hm0.1.reg_hp],
        by det_simp [enterKind2Pre, hm0.1.reg_hp], by det_simp [enterKind2Pre, hm0.1.reg_hp], c, hm0, rfl, execs_keep_lt13 (by rfl)⟩
  by_cases h99 : sF.slots 99 = 1
  · rw [show setSlot sF.slots 99 1 = sF.slots by ext k; simp only [setSlot, Function.update_apply]; split_ifs with hk <;> [subst hk; rfl]; exact h99.symm]
    exact vSeq hPre (vIteT (tB := 7) hb.right (vC0Keep (iteThenBlk hb.right) hw fun c1 ⟨hq1, _, _, _, c0, ⟨hc, _, hsync⟩, hmem1, hkeep1⟩ =>
        ⟨c0, hc, hq1, hmem1, fun u hu _ => hkeep1 u hu, by rwa [hsF_pos]⟩)
      (fun _ _ ⟨_, ht1, ht2, _, _, ⟨hc, _⟩, hmem1, _⟩ => by simp only [condHolds, decide_eq_true_eq]; rw [ht2, ht1, hmem1]; exact (hc.v1_rel.dec_on h99).1))
  · have hdp0 := h99_zero (by omega)
    exact vSeq hPre (vIteF hb.right (vStr (iteElseBlk hb.right)
        (fun c1 ⟨_, _, _, ht3, _⟩ => by det_simp [enterKind2Init, ht3]; and_intros <;> fits_close)
        fun c1 ⟨hq1, ht1, _, ht3, c0, ⟨hc, _, hsync⟩, hmem1, hkeep1⟩ => by
          set c' := execs enterKind2Init c1
          have hmem : c'.data.mem = Function.update (Function.update c0.data.mem (hp + 99) (c0.data.mem hp)) (hp + 102) 0 := by
            det_simp [c', enterKind2Init, ht1, ht3, hmem1, show hp + 99 + 3 = hp + 102 by omega]
          have hk' : ∀ u : Fin numRegs, u.val < 13 → u ≠ rMode → c'.data.regs u = c0.data.regs u :=
            fun u hu hne => (execs_keep_lt13_neMode (by rfl) u hu hne).trans (hkeep1 u hu)
          have hout : ∀ a, ¬(a = hp + 99 ∨ a = hp + 102) → c'.data.mem a = c0.data.mem a := fun a h => by
            rw [hmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          have hv1 := hc.v1_rel
          refine ⟨spqrCore_updMode0 hc (fun a => a = hp + 99 ∨ a = hp + 102) hout (fun _ h => by omega) (fun _ _ _ h => by omega)
              ((execs_queries enterKind2Init c1).trans (hq1.trans hc.queries_eq.symm)) hk' (by det_simp [c', enterKind2Init]) (by simp [setSlot])
              (fun k h1 h2 => by rw [hout _ (by omega)]; simp [setSlot, show k ≠ 99 by omega, hc.vn_slots k h1 h2])
              (fun k h1 h2 => by rw [hout _ (by omega)]; simp [setSlot, show k ≠ 99 by omega, hc.ch_slots k h1 h2])
              ((hout _ (by omega)).trans hc.link_slot)
              { gen_pos := by rw [hout hp (by omega)]; exact hv1.gen_pos
                slot80 := by rw [hout _ (by omega)]; simpa [setSlot] using hv1.slot80
                slot81 := by rw [hout _ (by omega)]; simpa [setSlot] using hv1.slot81
                stamps_le := fun k h1 h2 => by rw [hout _ (by omega), hout hp (by omega)]; exact hv1.stamps_le k h1 h2
                scalars := fun k hk => by have : 82 ≤ k ∧ k ≤ 103 ∧ k ≠ 99 ∧ k ≠ 102 := by unfold isV1ScalarSlot at hk; omega
                                          rw [hout _ (by omega), hout hp (by omega), hout _ (by omega)]; simp [setSlot, this.2.2.1]; exact hv1.scalars k hk
                enc_le := by rw [hout _ (by omega), hout hp (by omega)]; exact hv1.enc_le
                enc_on := fun h95 => by simp [setSlot] at h95; obtain ⟨he, hc97, hc98⟩ := hv1.enc_on h95
                                        rw [hout _ (by omega), hout hp (by omega), hout _ (by omega), hout _ (by omega)]
                                        exact ⟨he, SliceChain_of_agree (fun a _ _ => hout a (by omega)) hc97, SliceChain_of_agree (fun a _ _ => hout a (by omega)) hc98⟩
                enc_off := fun h95 => by simp [setSlot] at h95; rw [hout _ (by omega), hout hp (by omega), hout _ (by omega), hout _ (by omega)]; exact hv1.enc_off h95
                dec_le := by rw [hout hp (by omega), hmem, Function.update_of_ne (by omega), Function.update_self]
                dec_on := fun _ => by dsimp only; rw [hdp0, hout hp (by omega), hmem]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self]; exact ⟨trivial, rfl⟩
                dec_off := fun h => by simp [setSlot] at h },
            fun hp_lt => by dsimp only at hp_lt ⊢; rw [hsF_pos] at hp_lt ⊢
                            exact smBufSync_of_eq (hsync hp_lt) (hk' rPtr (by decide) (by decide)) (hk' rBuf (by decide) (by decide)) (hk' rRem (by decide) (by decide))⟩)
      (fun _ _ ⟨_, ht1, ht2, _, _, ⟨hc, _⟩, hmem1, _⟩ => by
        simp only [condHolds, decide_eq_false_iff_not]; rw [ht2, ht1, hmem1]; have := (hc.v1_rel.dec_off (by omega)).1; omega))

/-- `enterRowSub o` (`114` instrs) for `mode = 3` and `target ∈ {1, 2, 3, 4, 6, 8, 9, 11, 12, 13}`. -/
private theorem enterRowSub_det (o : Nat) (hb : BlockAt p o (enterRowSub o))
    {fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {sPre : SpqrMState} {p1 val : Nat}
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * topEnd + 3200)) (hInv : SpqrMInv topEnd sPre)
    (herr : sPre.err = 0) (hm3 : sPre.mode = 3) (ht_not : sPre.target ≠ 5 ∧ sPre.target ≠ 7 ∧ sPre.target ≠ 10)
    (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0) (hp1_eq : p1 = sPre.pos + 1) (hlt_ce : sPre.pos < sPre.curEnd) :
    let tRow :=
      if sPre.curEnd - p1 < val then 16
      else if sPre.target = 6 then if sPre.slots 19 < 4 then (if val = 0 then 32 else 38) else (if val = 0 then 29 else 35)
      else if sPre.target = 11 then (if val = 0 then 31 else 37)
      else if sPre.target = 12 then (if val = 0 then 30 else 36)
      else if sPre.target = 13 then (if val = 0 then 19 else 25)
      else (if val = 0 then 22 else 28)
    ∃ g, DetB (spec := spec) w M p o 114 (ValPre w fp hp x topEnd q0 m0 sPre p1 val) g
      (fun _ c' => ValPost w fp hp x topEnd q0 m0 (spqrValRamOut topEnd p1 val sPre) c') tRow := by
  dsimp only
  have hce : sPre.curEnd ≤ topEnd := spqrMInv_curEnd_le hInv
  have hgd : sPre.grpDepth = 0 := hInv.mt_ok.2.1 (by omega)
  have ht_rng : 1 ≤ sPre.target ∧ sPre.target ≤ 13 := ⟨(hInv.mt_ok.2.2.1 hm3).1, (hInv.mt_ok.2.2.1 hm3).2.1⟩
  have hvp : ValidParent sPre.target sPre.ctx := (hInv.mt_ok.2.2.1 hm3).2.2.1
  have hd3 : sPre.msgDepth ≤ 3 := by have := hvp.1; have := (hInv.ctx_ok herr).2; have := ctxTier_le_four sPre.target; omega
  have hlen : sPre.msgStk.length = sPre.msgDepth := validMsgTiers_len hInv.tiers_ok
  set tTree :=
    if sPre.target = 6 then (if sPre.slots 19 < 4 then 24 else 21)
    else if sPre.target = 11 then 23 else if sPre.target = 12 then 22 else if sPre.target = 13 then 11 else 14
  refine subPos_ite_det (enterRowOk (o + 2)) o 114 97 ((if val = 0 then 5 else 11) + tTree) _
    hb hw hfit hce (by omega) hsh0 ha0 (fun hrem => by simp [spqrValRamOut, spqrFinishVal, hm3, hrem])
    (fun hrem => by simp [hrem]) (fun hrem => ?_)
  have hbOk : BlockAt p (o + 2) (enterRowOk (o + 2)) := iteElseBlk hb.right
  have hbMeta : BlockAt p (o + 11) enterRowLoadMeta := by simpa only [enterRowPushIte_length, Nat.add_assoc] using hbOk.left.right
  have hbTree : BlockAt p (o + 14) (enterKindTree (o + 14)) := by
    simpa only [List.length_append, enterRowPushIte_length, enterRowLoadMeta_length, Nat.add_assoc] using hbOk.right
  set r := rowOf sPre.target (sPre.slots 81)
  have hr20 : r ≤ 20 := rowOf_le_twenty ht_rng.2
  have hrM_row : encMT (hp + 400 + 3 * topEnd) { sPre with pos := p1 } = (hp + 400 + 3 * topEnd) + 128 * r := by
    have : sPre.target = 1 ∨ sPre.target = 2 ∨ sPre.target = 3 ∨ sPre.target = 4 ∨ sPre.target = 6 ∨
        sPre.target = 8 ∨ sPre.target = 9 ∨ sPre.target = 11 ∨ sPre.target = 12 ∨ sPre.target = 13 := by omega
    rcases this with ht | ht | ht | ht | ht | ht | ht | ht | ht | ht <;> (rw [encMT_with_pos]; simp [encMT, encMTMode3, hm3, r, rowOf, ht])
  set sF := frameAfterPush p1 val sPre.target sPre with hsF_def
  obtain ⟨hsF_pos, hsF_mode, hsF_tgt, hsF_vt, hsF_idx, _, _, _, _, _, hsF_sl, hsF_ep, hsF_epo, hsF_dp⟩ :=
    frameAfterPush_props (p1 := p1) (val := val) (nextCtx := sPre.target) (sPre := sPre)
  rw [← hsF_def] at hsF_pos hsF_mode hsF_tgt hsF_vt hsF_idx hsF_sl hsF_ep hsF_epo hsF_dp
  have hsF_stk4 : sF.msgStk.length ≤ 4 := by dsimp only [sF, frameAfterPush]; split_ifs <;> simp [hlen] <;> omega
  have hrM_sF : encMT (hp + 400 + 3 * topEnd) sF = (hp + 400 + 3 * topEnd) + 128 * r := by
    rw [← hrM_row, encMT_with_pos]; unfold encMT; rw [hsF_mode, hsF_tgt, hsF_vt]
  have hPush := frame_push_ite_det (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (x := x) (topEnd := topEnd) (q0 := q0) (m0 := m0)
    (p1 := p1) (val := val) (nextCtx := sPre.target) enterRowPushCode (o + 2) 9 7 hbOk.left.left hsh0 ha0 fun hv0 =>
    vStr (iteThenBlk hbOk.left.left) (fun c ⟨hc, _, _, ht1, _⟩ => by det_simp [enterRowPushCode, hc.reg_end, hc.reg_pos, ht1]; and_intros <;> fits_close)
      fun c ⟨hc, _, _, ht1, hsync⟩ => exec_push_frame_step hc hsync hv0 hgd hsh0 ha0 hlen hd3 (by rfl)
        (by det_simp [enterRowPushCode, hc.reg_end, hc.reg_depth])
        (by det_simp [enterRowPushCode, hc.reg_end]; omega) (by det_simp [enterRowPushCode, hc.reg_pos, ht1])
        (by det_simp [enterRowPushCode, hc.reg_mode, hrM_row, r])
  have hMeta : ∃ g, DetB (spec := spec) w M p (o + 11) 3
      (fun c1 => SpqrCoreInv w fp hp x topEnd q0 m0 sF c1.queries c1.data.regs c1.data.mem ∧ (p1 < topEnd → SmBufSync w x m0 p1 c1))
      g (fun _ c2 => MidTree w fp hp x topEnd q0 m0 sF (rowMeta126 r) p1 c2) 3 :=
    vStr hbMeta (fun c1 ⟨hc1, _⟩ => by det_simp [enterRowLoadMeta, hc1.reg_mode, hrM_sF]; and_intros <;> fits_close)
      fun c1 ⟨hc1, hsync⟩ => ⟨core_keep_regs hc1 ((execs_queries enterRowLoadMeta c1).trans hc1.queries_eq) (execs_keep_lt13 (by rfl)),
        by det_simp [enterRowLoadMeta, hc1.reg_mode, hrM_sF, hc1.tbl_rel.meta_cells r hr20],
        fun hp_lt => smBufSync_avoid (hsync hp_lt) (by rfl)⟩
  have hTree : ∃ gT, DetB (spec := spec) w M p (o + 14) 85
      (MidTree w fp hp x topEnd q0 m0 sF (rowMeta126 r) p1) gT
      (fun _ c' => ValPost w fp hp x topEnd q0 m0 (spqrValRamOut topEnd p1 val sPre) c') tTree := by
    have hbN3 : BlockAt p (o + 16) (enterKindNot3 (o + 16)) := iteElseBlk hbTree.right
    have hbGe8 : BlockAt p ((o + 17) + 54 + 2) (enterKindGe8 ((o + 17) + 54 + 2)) := iteThenBlk hbN3.right
    have hbLt7 : BlockAt p (o + 18) (enterKindLt7 (o + 18)) := iteElseBlk hbN3.right
    have hb12 : BlockAt p ((o + 19) + 22 + 2) (enterKind1or2 ((o + 19) + 22 + 2)) := iteThenBlk hbLt7.right
    have wrapNot3 : ∀ {sOut t0}, rowMeta126 r ≠ 3 →
        (∃ g0, DetB (spec := spec) w M p (o + 16) 73 (MidTree w fp hp x topEnd q0 m0 sF (rowMeta126 r) p1) g0 (fun _ c' => ValPost w fp hp x topEnd q0 m0 sOut c') t0) →
        ∃ g, DetB (spec := spec) w M p (o + 14) 85 (MidTree w fp hp x topEnd q0 m0 sF (rowMeta126 r) p1) g (fun _ c' => ValPost w fp hp x topEnd q0 m0 sOut c') (t0 + 3) :=
      fun hne3 h => mConstF hbTree hw h (fun _ ⟨_, ht2, _⟩ hrK => by simp only [condHolds, decide_eq_false_iff_not]; rw [ht2, hrK]; exact hne3)
    have wrapGe8 : ∀ {sOut t0}, 7 < rowMeta126 r →
        (∃ g0, DetB (spec := spec) w M p ((o + 17) + 54 + 2) 16 (MidTree w fp hp x topEnd q0 m0 sF (rowMeta126 r) p1) g0 (fun _ c' => ValPost w fp hp x topEnd q0 m0 sOut c') t0) →
        ∃ g, DetB (spec := spec) w M p (o + 14) 85 (MidTree w fp hp x topEnd q0 m0 sF (rowMeta126 r) p1) g (fun _ c' => ValPost w fp hp x topEnd q0 m0 sOut c') (t0 + 5) :=
      fun hgt7 h => wrapNot3 (by omega) (mConstT hbN3 hw h (fun _ ⟨_, ht2, _⟩ hrK => by simp only [condHolds, decide_eq_true_eq]; rw [hrK, ht2]; exact hgt7))
    have wrapLt7 : ∀ {sOut t0}, rowMeta126 r ≤ 7 → rowMeta126 r ≠ 3 →
        (∃ g0, DetB (spec := spec) w M p (o + 18) 54 (MidTree w fp hp x topEnd q0 m0 sF (rowMeta126 r) p1) g0 (fun _ c' => ValPost w fp hp x topEnd q0 m0 sOut c') t0) →
        ∃ g, DetB (spec := spec) w M p (o + 14) 85 (MidTree w fp hp x topEnd q0 m0 sF (rowMeta126 r) p1) g (fun _ c' => ValPost w fp hp x topEnd q0 m0 sOut c') (t0 + 6) :=
      fun hle7 hne3 h => wrapNot3 hne3 (mConstF hbN3 hw h (fun _ ⟨_, ht2, _⟩ hrK => by simp only [condHolds, decide_eq_false_iff_not]; rw [hrK, ht2]; omega))
    have wrap12 : ∀ {sOut t0}, rowMeta126 r < 3 →
        (∃ g0, DetB (spec := spec) w M p ((o + 19) + 22 + 2) 29 (MidTree w fp hp x topEnd q0 m0 sF (rowMeta126 r) p1) g0 (fun _ c' => ValPost w fp hp x topEnd q0 m0 sOut c') t0) →
        ∃ g, DetB (spec := spec) w M p (o + 14) 85 (MidTree w fp hp x topEnd q0 m0 sF (rowMeta126 r) p1) g (fun _ c' => ValPost w fp hp x topEnd q0 m0 sOut c') (t0 + 8) :=
      fun hlt3 h => wrapLt7 (by omega) (by omega) (mConstT hbLt7 hw h (fun _ ⟨_, ht2, _⟩ hrK => by simp only [condHolds, decide_eq_true_eq]; rw [ht2, hrK]; exact hlt3))
    rcases (show sPre.target = 13 ∨ (1 ≤ sPre.target ∧ sPre.target ≤ 4) ∨ (sPre.target = 8 ∨ sPre.target = 9) ∨
        sPre.target = 6 ∨ sPre.target = 11 ∨ sPre.target = 12 by omega) with ht13 | ht14 | ht89 | ht6 | ht11 | ht12
    · have hmv : rowMeta126 r = 3 := by simp [r, rowOf, ht13, rowMeta126]
      rw [show spqrValRamOut topEnd p1 val sPre = { sF with mode := 0, slots := setSlot sF.slots 84 1 } by
            by_cases hv0 : val = 0 <;> simp [spqrValRamOut, spqrFinishVal, spqrEnterSub, hm3, hrem, ht13, sF, frameAfterPush, hv0],
          show tTree = 11 by simp [tTree, ht13]]
      exact mConstT hbTree hw (enterKind3_det (spec := spec) (M := M) (metaVal := rowMeta126 r) _ (iteThenBlk hbTree.right) hw hfit hsF_pos hsF_stk4)
        (fun _ ⟨_, ht2, _⟩ hrK => by simp only [condHolds, decide_eq_true_eq]; rw [ht2, hrK, hmv])
    · have hr_eq : r = sPre.target := by simp [r, rowOf, show sPre.target ≤ 6 by omega]
      have hmv : rowMeta126 r = 8 := by rw [hr_eq]; unfold rowMeta126; split_ifs <;> omega
      rw [show spqrValRamOut topEnd p1 val sPre = { sF with mode := 0, slots := setSlot sF.slots (rowFlagSlot r) 1 } by
            rcases (show sPre.target = 1 ∨ sPre.target = 2 ∨ sPre.target = 3 ∨ sPre.target = 4 by omega) with ht | ht | ht | ht <;>
            · by_cases hv0 : val = 0 <;> simp [spqrValRamOut, spqrFinishVal, spqrEnterSub, hm3, hrem, hr_eq, ht, rowFlagSlot, sF, frameAfterPush, hv0],
          show tTree = 9 + 5 by dsimp only [tTree]; split_ifs <;> omega]
      exact wrapGe8 (by omega) (mConstF hbGe8 hw
        (enterOneFlag_det (spec := spec) (M := M) (metaVal := rowMeta126 r) _ (iteElseBlk hbGe8.right) hw hfit hsF_pos (by omega) hrM_sF)
        (fun _ ⟨_, ht2, _⟩ hrK => by simp only [condHolds, decide_eq_false_iff_not]; rw [hrK, ht2, hmv]; omega))
    · have hmv_or : rowMeta126 r = 20 ∨ rowMeta126 r = 26 := by rcases ht89 with ht | ht <;> [left; right] <;> simp [r, rowOf, rowMeta126, ht]
      rw [show spqrValRamOut topEnd p1 val sPre = { sF with mode := 0, slots := setSlot sF.slots (rowMeta126 r + 12 * sF.curLinkIdx) 1 } by
            rcases ht89 with ht | ht <;>
            · have hmv : rowMeta126 r = if sPre.target = 8 then 20 else 26 := by simp [r, rowOf, rowMeta126, ht]
              by_cases hv0 : val = 0 <;> simp [spqrValRamOut, spqrFinishVal, spqrEnterSub, hm3, hrem, ht, hmv, hsF_idx, sF, frameAfterPush, hv0],
          show tTree = 9 + 5 by dsimp only [tTree]; split_ifs <;> omega]
      exact wrapGe8 (by omega) (mConstT hbGe8 hw
        (enterKindDir_det (spec := spec) (M := M) (metaVal := rowMeta126 r) _ (iteThenBlk hbGe8.right) hw hfit hsF_pos (by rw [hsF_idx]; exact hInv.link_cnt.2.1) hmv_or)
        (fun _ ⟨_, ht2, _⟩ hrK => by simp only [condHolds, decide_eq_true_eq]; rw [hrK, ht2]; omega))
    · have hmv : rowMeta126 r = 4 := by simp [r, rowOf, rowMeta126, ht6]
      let cnt := sF.slots 19; let idx := if cnt < 4 then cnt else 4
      let cnt' := if cnt < 4 then cnt + 1 else 4; let sl1 := clearRange (setSlot sF.slots 19 cnt') (20 + 12 * idx) 12
      rw [show spqrValRamOut topEnd p1 val sPre = { sF with mode := 0, curLinkIdx := idx, slots := sl1 } by
            have hcnt_eq : cnt = sPre.slots 19 := by simp [cnt, hsF_sl]
            by_cases hv0 : val = 0 <;> simp [spqrValRamOut, spqrFinishVal, spqrEnterSub, hm3, hrem, ht6, sl1, idx, cnt', hcnt_eq, hsF_sl, sF, frameAfterPush, hv0],
          show tTree = (if cnt < 4 then 18 else 15) + 6 by simp only [tTree, ht6, cnt, hsF_sl, ↓reduceIte]; split_ifs <;> rfl]
      exact wrapLt7 (by omega) (by omega) (mConstF hbLt7 hw
        (enterKind8_det (spec := spec) (M := M) (metaVal := rowMeta126 r) _ (iteElseBlk hbLt7.right) hw hfit hsF_pos hsF_stk4
          (by rw [hsF_sl]; exact hInv.link_cnt.1) (by rw [hsF_sl]; exact hInv.link_cnt.2.2.2))
        (fun _ ⟨_, ht2, _⟩ hrK => by simp only [condHolds, decide_eq_false_iff_not]; rw [ht2, hrK, hmv]; decide)
        (htB := by split_ifs <;> omega))
    · have hmv : rowMeta126 r = 1 := by simp [r, rowOf, rowMeta126, ht11]
      rw [show spqrValRamOut topEnd p1 val sPre = { sF with mode := 0, slots := setSlot sF.slots 95 1 } by
            by_cases hv0 : val = 0 <;> simp [spqrValRamOut, spqrFinishVal, spqrEnterSub, hm3, hrem, ht11, sF, frameAfterPush, hv0],
          show tTree = 15 + 8 by simp [tTree, ht11]]
      have hK1 : ∃ g, DetB (spec := spec) w M p (((o + 19) + 22 + 2 + 1) + 12 + 2) 14
          (MidTree w fp hp x topEnd q0 m0 sF (rowMeta126 r) p1) g
          (fun _ c' => ValPost w fp hp x topEnd q0 m0 { sF with mode := 0, slots := setSlot sF.slots 95 1 } c') 13 := by
        rw [hmv]
        exact enterKind1_det (spec := spec) (M := M) (fp := fp) (hp := hp) (x := x) (q0 := q0) (m0 := m0)
          (sF := sF) (p1 := p1) (((o + 19) + 22 + 2 + 1) + 12 + 2) (iteThenBlk hb12.right) hw hfit hsF_pos
          (by rw [hsF_sl]; exact hInv.v1_flags.2.1) (fun h0 => by rw [hsF_sl] at h0; rw [hsF_ep, hsF_epo]; exact ⟨(hInv.enc_zero h0).2.1, (hInv.enc_zero h0).2.2⟩)
      exact wrap12 (t0 := 15) (by omega) (mConstT hb12 hw hK1 (fun _ ⟨_, ht2, _⟩ hrK => by simp only [condHolds, decide_eq_true_eq]; rw [ht2, hrK, hmv]))
    · have hmv : rowMeta126 r = 2 := by simp [r, rowOf, rowMeta126, ht12]
      rw [show spqrValRamOut topEnd p1 val sPre = { sF with mode := 0, slots := setSlot sF.slots 99 1 } by
            by_cases hv0 : val = 0 <;> simp [spqrValRamOut, spqrFinishVal, spqrEnterSub, hm3, hrem, ht12, sF, frameAfterPush, hv0],
          show tTree = 14 + 8 by simp [tTree, ht12]]
      exact wrap12 (t0 := 14) (by omega) (mConstF hb12 hw
        (enterKind2_det (spec := spec) (M := M) (metaVal := rowMeta126 r) _ (iteElseBlk hb12.right) hw hfit hsF_pos
          (by rw [hsF_sl]; exact hInv.v1_flags.2.2.1) (fun h0 => by rw [hsF_sl] at h0; rw [hsF_dp]; exact (hInv.dec_zero h0).2))
        (fun _ ⟨_, ht2, _⟩ hrK => by simp only [condHolds, decide_eq_false_iff_not]; rw [ht2, hrK, hmv]; decide))
  exact ⟨vSeq hPush (vSeq hMeta hTree) (ht := by split_ifs <;> omega), by simp only [hrem, ↓reduceIte, tTree]; split_ifs <;> omega⟩

/-! ## 5. Top-level `valDisp` dispatch assembly (`valDisp_det`) -/

private theorem valDispStepBound_ge18 (val : Nat) (s : SpqrMState) :
    18 ≤ valDispStepBound val s := by
  have h : ∀ {p : Prop} [Decidable p] {a b : Nat}, 18 ≤ a → 18 ≤ b → 18 ≤ if p then a else b :=
    fun ha hb => by split_ifs <;> assumption
  unfold valDispStepBound; dsimp only; repeat first | decide | apply h

private theorem encMT_range_lt232 {topEnd tbl : Nat} {sPre : SpqrMState} (hInv : SpqrMInv topEnd sPre)
    (hm : (sPre.mode = 1 ∨ sPre.mode = 5 ∨ sPre.mode = 6) ∨ sPre.mode = 4 ∨ (sPre.mode = 3 ∧ sPre.target = 7)) :
    103 ≤ encMT tbl sPre ∧ encMT tbl sPre < 232 := by
  rcases hm with (h | h | h) | h | ⟨hm3, ht7⟩
  · simp [encMT, h]
  · simp only [encMT, h, Nat.reduceEqDiff, ↓reduceIte]; (try split_ifs) <;> decide
  · simp [encMT, h]
  · have := hInv.mt_ok.2.2.2.1 h; have := hInv.link_cnt.1
    simp only [encMT, h, Nat.reduceEqDiff, ↓reduceIte]; (try split_ifs) <;> omega
  · have := (hInv.mt_ok.2.2.1 hm3).2.2.2.1 ht7; simp [encMT, encMTMode3, hm3, ht7]; omega

private theorem encMT_range_ge232 {topEnd tbl : Nat} {sPre : SpqrMState} (hInv : SpqrMInv topEnd sPre)
    (hm : (sPre.mode = 3 ∧ sPre.target = 10) ∨ (sPre.mode = 3 ∧ sPre.target = 5) ∨ (sPre.mode = 2 ∨ sPre.mode = 7)) :
    232 ≤ encMT tbl sPre ∧ encMT tbl sPre ≤ 399 := by
  rcases hm with ⟨hm3, ht10⟩ | ⟨hm3, ht5⟩ | hm2 | hm7
  · simp [encMT, encMTMode3, hm3, ht10]
  · simp [encMT, encMTMode3, hm3, ht5]
  · simp [encMT, hm2]
  · have := hInv.mt_ok.2.2.2.2.2.2.1 hm7; have := hInv.link_cnt.1
    simp only [encMT, hm7, Nat.reduceEqDiff, ↓reduceIte]; (try split_ifs) <;> omega

/-- `val103to107 o` (`40` instrs, `mode ∈ {1, 5, 6}`). -/
private theorem val103to107_det (o : Nat) (hb : BlockAt p o (val103to107 o))
    {fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {sPre : SpqrMState} {p1 val : Nat}
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * topEnd + 3200)) (hInv : SpqrMInv topEnd sPre)
    (hm156 : sPre.mode = 1 ∨ sPre.mode = 5 ∨ sPre.mode = 6) (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0) :
    let tB := if sPre.mode = 1 then 6 else if sPre.mode = 6 then 12 else 20
    ∃ g, DetB (spec := spec) w M p o 40 (ValPre w fp hp x topEnd q0 m0 sPre p1 val) g
      (fun _ c' => ValPost w fp hp x topEnd q0 m0 (spqrValRamOut topEnd p1 val sPre) c') tB := by
  dsimp only
  rcases hm156 with hm1 | hm5 | hm6
  · have hbOr : BlockAt p (o + 2) (val103orU64 (o + 2)) := iteElseBlk hb.right
    exact vConstF hb hw (vConstT (tB := 3) hbOr hw (mode1_c0_det _ (iteThenBlk hbOr.right) hw hm1 hsh0 ha0)
        (fun c ⟨hc, _⟩ hrK => by simp only [condHolds, decide_eq_true_eq]; rw [hc.reg_mode, hrK, encMT_with_pos]; simp [encMT, hm1]))
      (fun c ⟨hc, _⟩ hrK => by simp only [condHolds, decide_eq_false_iff_not]; rw [hc.reg_mode, hrK, encMT_with_pos]; simp [encMT, hm1]) (htB := by simp [hm1])
  · have hbOr : BlockAt p (o + 2) (val103orU64 (o + 2)) := iteElseBlk hb.right
    exact vConstF hb hw (vConstF (tB := 17) hbOr hw (mode5_det _ (iteElseBlk hbOr.right) hw hfit hInv hm5 hsh0 ha0)
        (fun c ⟨hc, _⟩ hrK => by simp only [condHolds, decide_eq_false_iff_not]; rw [hc.reg_mode, hrK, encMT_with_pos, encMT]; simp only [hm5, Nat.reduceEqDiff, ↓reduceIte]; (try split_ifs) <;> decide))
      (fun c ⟨hc, _⟩ hrK => by simp only [condHolds, decide_eq_false_iff_not]; rw [hc.reg_mode, hrK, encMT_with_pos, encMT]; simp only [hm5, Nat.reduceEqDiff, ↓reduceIte]; (try split_ifs) <;> decide) (htB := by simp [hm5])
  · exact vConstT hb hw (mode6_det _ (iteThenBlk hb.right) hw hfit hInv hm6 hsh0 ha0)
      (fun c ⟨hc, _⟩ hrK => by simp only [condHolds, decide_eq_true_eq]; rw [hc.reg_mode, hrK, encMT_with_pos]; simp [encMT, hm6]) (htB := by simp [hm6])

/-- `val103to231 o` (`118` instrs, `mode ∈ {1, 4, 5, 6}` or `mode = 3 ∧ target = 7`). -/
private theorem val103to231_det (o : Nat) (hb : BlockAt p o (val103to231 o))
    {fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {sPre : SpqrMState} {p1 val : Nat}
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * topEnd + 3200)) (hInv : SpqrMInv topEnd sPre) (hTc : spqrTargetCtxInv sPre)
    (herr : sPre.err = 0) (hm_c : (sPre.mode = 1 ∨ sPre.mode = 5 ∨ sPre.mode = 6) ∨ sPre.mode = 4 ∨ (sPre.mode = 3 ∧ sPre.target = 7))
    (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0) (hp1_eq : p1 = sPre.pos + 1) (hlt_ce : sPre.pos < sPre.curEnd) :
    ∃ g, DetB (spec := spec) w M p o 118 (ValPre w fp hp x topEnd q0 m0 sPre p1 val) g
      (fun _ c' => ValPost w fp hp x topEnd q0 m0 (spqrValRamOut topEnd p1 val sPre) c') (valDispStepBound val sPre - 8) := by
  rcases hm_c with hm156 | hm4 | ⟨hm3, ht7⟩
  · have hb218 : BlockAt p (o + 2) (val103to218 (o + 2)) := iteElseBlk hb.right
    have hrM_le107 : encMT (hp + 400 + 3 * topEnd) { sPre with pos := p1 } ≤ 107 := by
      rw [encMT_with_pos]; rcases hm156 with h | h | h <;> (simp only [encMT, h, Nat.reduceEqDiff, ↓reduceIte]; (try split_ifs) <;> omega)
    exact vConstF hb hw (vConstF (tB := if sPre.mode = 1 then 9 else if sPre.mode = 6 then 15 else 23) hb218 hw
        (val103to107_det _ (iteElseBlk hb218.right) hw hfit hInv hm156 hsh0 ha0)
        (fun c ⟨hc, _⟩ hrK => by simp only [condHolds, decide_eq_false_iff_not]; rw [hrK, hc.reg_mode]; omega) (htB := by split_ifs <;> omega))
      (fun c ⟨hc, _⟩ hrK => by simp only [condHolds, decide_eq_false_iff_not]; rw [hrK, hc.reg_mode]; omega)
      (htB := by rcases hm156 with h | h | h <;> simp [valDispStepBound, h])
  · have hb218 : BlockAt p (o + 2) (val103to218 (o + 2)) := iteElseBlk hb.right
    have hm4_t := hInv.mt_ok.2.2.2.1 hm4; have h19 := hInv.link_cnt.1
    have hrM_4 : 114 ≤ encMT (hp + 400 + 3 * topEnd) { sPre with pos := p1 } ∧ encMT (hp + 400 + 3 * topEnd) { sPre with pos := p1 } ≤ 218 := by
      rw [encMT_with_pos]; simp only [encMT, hm4, Nat.reduceEqDiff, ↓reduceIte]; (try split_ifs) <;> omega
    exact vConstF hb hw (vConstT (tB := 21) hb218 hw (mode4_det _ (iteThenBlk hb218.right) hw hfit hInv hTc hm4 hsh0 ha0)
        (fun c ⟨hc, _⟩ hrK => by simp only [condHolds, decide_eq_true_eq]; rw [hrK, hc.reg_mode]; omega))
      (fun c ⟨hc, _⟩ hrK => by simp only [condHolds, decide_eq_false_iff_not]; rw [hrK, hc.reg_mode]; omega)
      (htB := by simp [valDispStepBound, hm4])
  · have hvt := (hInv.mt_ok.2.2.1 hm3).2.2.2.1 ht7
    have hrM_7 : 221 ≤ encMT (hp + 400 + 3 * topEnd) { sPre with pos := p1 } := by rw [encMT_with_pos]; simp [encMT, encMTMode3, hm3, ht7]; omega
    exact vConstT hb hw (enterSub7_det _ (iteThenBlk hb.right) hw hfit hInv herr hm3 ht7 hsh0 ha0 hp1_eq hlt_ce)
      (fun c ⟨hc, _⟩ hrK => by simp only [condHolds, decide_eq_true_eq]; rw [hrK, hc.reg_mode]; omega)
      (htB := by simp only [valDispStepBound, hm3, ht7, ← hp1_eq, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> omega)

/-- `valLt232 o` (`166` instrs, `rMode < 232`). -/
private theorem valLt232_det (o : Nat) (hb : BlockAt p o (valLt232 o))
    {hb0 fp hp x q0 : Nat} {m0 : Nat → Nat} {bs : Bytes} {sPre : SpqrMState} {p1 val : Nat}
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs)) (hfit : Fits w (hp + 9 * bs.length + 3200))
    (hInv : SpqrMInv bs.length sPre) (hTc : spqrTargetCtxInv sPre) (herr : sPre.err = 0)
    (hm_lt : sPre.mode = 8 ∨ (sPre.mode = 1 ∨ sPre.mode = 5 ∨ sPre.mode = 6) ∨ sPre.mode = 4 ∨ (sPre.mode = 3 ∧ sPre.target = 7))
    (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0) (hp1_eq : p1 = sPre.pos + 1) (hlt_ce : sPre.pos < sPre.curEnd) :
    ∃ g, DetB (spec := spec) w M p o 166 (ValPre w fp hp x bs.length q0 m0 sPre p1 val) g
      (fun _ c' => ValPost w fp hp x bs.length q0 m0 (spqrValRamOut bs.length p1 val sPre) c') (valDispStepBound val sPre - 5) := by
  rcases hm_lt with hm8 | hm103
  · exact vConstT hb hw (mode8_det _ (iteThenBlk hb.right) hw hBlob hfit hInv hm8 hsh0 ha0 hp1_eq hlt_ce)
      (fun c ⟨hc, _⟩ hrK => by simp only [condHolds, decide_eq_true_eq]; rw [hc.reg_mode, hrK, encMT_with_pos, encMT]; simp only [hm8, Nat.reduceEqDiff, ↓reduceIte]; (try split_ifs) <;> decide)
      (htB := by simp only [valDispStepBound, hm8, ← hp1_eq, Nat.reduceEqDiff, ↓reduceIte]; (try split_ifs) <;> omega)
  · have hrM_ge103 : 103 ≤ encMT (hp + 400 + 3 * bs.length) { sPre with pos := p1 } := by rw [encMT_with_pos]; exact (encMT_range_lt232 hInv hm103).1
    have hge8 : 8 ≤ valDispStepBound val sPre := le_trans (by decide) (valDispStepBound_ge18 val sPre)
    exact vConstF hb hw (val103to231_det _ (iteElseBlk hb.right) hw hfit hInv hTc herr hm103 hsh0 ha0 hp1_eq hlt_ce)
      (fun c ⟨hc, _⟩ hrK => by simp only [condHolds, decide_eq_false_iff_not]; rw [hc.reg_mode, hrK]; omega)

/-- `valGe232 o` (`116` instrs, `232 ≤ rMode ≤ 399`, entered with `t2 = 232`). -/
private theorem valGe232_det (o : Nat) (hb : BlockAt p o (valGe232 o))
    {hb0 fp hp x q0 : Nat} {m0 : Nat → Nat} {bs : Bytes} {sPre : SpqrMState} {p1 val : Nat}
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs)) (hfit : Fits w (hp + 9 * bs.length + 3200))
    (hInv : SpqrMInv bs.length sPre) (hTc : spqrTargetCtxInv sPre) (herr : sPre.err = 0)
    (hm_ge : (sPre.mode = 3 ∧ sPre.target = 10) ∨ (sPre.mode = 3 ∧ sPre.target = 5) ∨ (sPre.mode = 2 ∨ sPre.mode = 7))
    (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0) (hp1_eq : p1 = sPre.pos + 1) (hlt_ce : sPre.pos < sPre.curEnd) :
    let Pre232 : RAMCfg numRegs → Prop := fun c => ValPre w fp hp x bs.length q0 m0 sPre p1 val c ∧ c.data.regs t2 = 232
    ∃ g, DetB (spec := spec) w M p o 116 Pre232 g
      (fun _ c' => ValPost w fp hp x bs.length q0 m0 (spqrValRamOut bs.length p1 val sPre) c') (valDispStepBound val sPre - 6) := by
  dsimp only
  have hce : sPre.curEnd ≤ bs.length := spqrMInv_curEnd_le hInv
  let Pre232 : RAMCfg numRegs → Prop := fun c => ValPre w fp hp x bs.length q0 m0 sPre p1 val c ∧ c.data.regs t2 = 232
  let MidSub : RAMCfg numRegs → Prop := fun c1 => Pre232 c1 ∧ c1.data.regs t3 = sPre.curEnd - p1
  have hSub : ∃ g, DetB (spec := spec) w M p o 1 Pre232 g (fun _ c1 => MidSub c1) 1 :=
    vStr hb.left (fun c ⟨⟨hc, _⟩, _⟩ => by det_simp [subPosPre, hc.reg_depth, hc.reg_pos]; fits_close)
      fun c ⟨⟨hc, hfp_b, hmhp_b, ht1, hsync⟩, ht2⟩ =>
        ⟨⟨⟨core_set_t23 hc t3 (Or.inr rfl) _, by det_simp [subPosPre]; exact hfp_b, hmhp_b,
          by det_simp [subPosPre, ht1], fun hp_lt => smBufSync_of_eq (hsync hp_lt) rfl rfl rfl⟩, by det_simp [subPosPre, ht2]⟩,
          by det_simp [subPosPre, hc.reg_depth, hc.reg_pos]⟩
  by_cases hrem : sPre.curEnd - p1 < val
  · have hFail_eq : spqrValRamOut bs.length p1 val sPre = spqrMFail bs.length { sPre with pos := p1, acc := 0, shift := 0, mode := 0 } := by
      rcases hm_ge with ⟨hm, _⟩ | ⟨hm, _⟩ | hm | hm <;> simp [spqrValRamOut, spqrFinishVal, hm, hrem]
    have hF := spqrFail_det (spec := spec) (M := M) (fp := fp) (hp := hp) (x := x) (q0 := q0) (m0 := m0) (p1 := p1) (val := val)
      ((o + 1) + 99 + 2) (iteThenBlk hb.right) hw hfit (by omega) hsh0 ha0
    rw [← hFail_eq] at hF
    have ht16 : 16 ≤ valDispStepBound val sPre - 6 := by rcases hm_ge with ⟨hm, _⟩ | ⟨hm, _⟩ | hm | hm <;> simp [valDispStepBound, hm, ← hp1_eq, hrem]
    exact vSeq hSub (vIteT' hb.right ⟨_, hF⟩
      (fun _ _ ⟨⟨⟨_, _, _, ht1, _⟩, _⟩, ht3⟩ => by simp only [condHolds, decide_eq_true_eq]; rw [ht3, ht1]; exact hrem)
      (fun _ _ ⟨⟨hv, _⟩, _⟩ => hv)) (ht := by omega)
  · have hval_le : p1 + val ≤ bs.length := by omega
    have hbOk : BlockAt p (o + 2) (valGe232Ok (o + 2)) := iteElseBlk hb.right
    have hOk : ∃ gOk, DetB (spec := spec) w M p (o + 2) 99 Pre232 gOk
        (fun _ c' => ValPost w fp hp x bs.length q0 m0 (spqrValRamOut bs.length p1 val sPre) c') (valDispStepBound val sPre - 9) := by
      rcases hm_ge with ⟨hm3, ht10⟩ | h233
      · exact vIteT' hbOk (enterSub10_ok_det _ (iteThenBlk hbOk) hw hfit hInv herr hm3 ht10 hrem hval_le hsh0 ha0)
          (fun _ _ ⟨⟨hc, _⟩, ht2⟩ => by simp only [condHolds, decide_eq_true_eq]; rw [hc.reg_mode, ht2, encMT_with_pos]; simp [encMT, encMTMode3, hm3, ht10])
          (fun _ _ ⟨hv, _⟩ => hv) (ht := by simp only [valDispStepBound, hm3, ht10, ← hp1_eq, hrem, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> omega)
      · have hb233 : BlockAt p (o + 3) (val233to361Ok (o + 3)) := iteElseBlk hbOk
        have h233_det : ∃ g233, DetB (spec := spec) w M p (o + 3) 72 (ValPre w fp hp x bs.length q0 m0 sPre p1 val) g233
            (fun _ c' => ValPost w fp hp x bs.length q0 m0 (spqrValRamOut bs.length p1 val sPre) c') (valDispStepBound val sPre - 11) := by
          rcases h233 with ⟨hm3, ht5⟩ | hm27
          · exact vConstF hb233 hw (enterSub5_ok_det _ (iteElseBlk hb233.right) hw hfit hInv hTc herr hm3 ht5 hrem hval_le hsh0 ha0)
              (fun c ⟨hc, _⟩ hrK => by simp only [condHolds, decide_eq_false_iff_not]; rw [hrK, hc.reg_mode, encMT_with_pos]; simp [encMT, encMTMode3, hm3, ht5])
              (htB := by simp only [valDispStepBound, hm3, ht5, ← hp1_eq, hrem, Nat.reduceEqDiff, ↓reduceIte]; (try split_ifs) <;> omega)
          · have hrM_gt233 : 233 < encMT (hp + 400 + 3 * bs.length) { sPre with pos := p1 } := by
              rw [encMT_with_pos]; rcases hm27 with hm2 | hm7
              · simp [encMT, hm2]
              · have := hInv.mt_ok.2.2.2.2.2.2.1 hm7; have := hInv.link_cnt.1; simp only [encMT, hm7, Nat.reduceEqDiff, ↓reduceIte]; (try split_ifs) <;> omega
            exact vConstT hb233 hw (mode2_7_ok_det _ (iteThenBlk hb233.right) hw hBlob hfit hInv hTc hm27 hrem hval_le hsh0 ha0)
              (fun c ⟨hc, _⟩ hrK => by simp only [condHolds, decide_eq_true_eq]; rw [hrK, hc.reg_mode]; exact hrM_gt233)
              (htB := by rcases hm27 with hm | hm <;> (simp only [valDispStepBound, hm, ← hp1_eq, hrem, Nat.reduceEqDiff, ↓reduceIte]; (try split_ifs) <;> omega))
        have hrM_gt232 : 232 < encMT (hp + 400 + 3 * bs.length) { sPre with pos := p1 } := by
          rw [encMT_with_pos]; rcases h233 with ⟨hm3, ht5⟩ | hm2 | hm7
          · simp [encMT, encMTMode3, hm3, ht5]
          · simp [encMT, hm2]
          · have := hInv.mt_ok.2.2.2.2.2.2.1 hm7; have := hInv.link_cnt.1; simp only [encMT, hm7, Nat.reduceEqDiff, ↓reduceIte]; (try split_ifs) <;> omega
        have hge11 : 11 ≤ valDispStepBound val sPre := le_trans (by decide) (valDispStepBound_ge18 val sPre)
        exact vIteF' hbOk h233_det
          (fun _ _ ⟨⟨hc, _⟩, ht2⟩ => by simp only [condHolds, decide_eq_false_iff_not]; rw [hc.reg_mode, ht2]; omega)
          (fun _ _ ⟨hv, _⟩ => hv)
    have hge9 : 9 ≤ valDispStepBound val sPre := le_trans (by decide) (valDispStepBound_ge18 val sPre)
    exact vSeq hSub (vIteF' hb.right hOk
      (fun _ _ ⟨⟨⟨_, _, _, ht1, _⟩, _⟩, ht3⟩ => by simp only [condHolds, decide_eq_false_iff_not]; rw [ht3, ht1]; exact hrem)
      (fun _ _ ⟨⟨hv, ht2⟩, _⟩ => ⟨hv, ht2⟩))

end Helpers

open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesIte (iteElseBlk iteThenBlk)

set_option linter.unusedSimpArgs false in
/-- Main value/submessage dispatcher theorem `DetB` for `valDisp oV` (`402` instructions). -/
theorem valDisp_det {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs}
    (oV : Nat) (hb : BlockAt p oV (valDisp oV))
    {hb0 fp hp x q0 : Nat} {m0 : Nat → Nat} {bs : Bytes}
    (sPre : SpqrMState) (p1 val : Nat)
    (hw : 64 ≤ w)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hfit : Fits w (hp + 9 * bs.length + 3200))
    (hInv : SpqrMInv bs.length sPre)
    (_hAuth : spqrAuthInv sPre)
    (_hUc : spqrUcSliceInv sPre)
    (hTc : spqrTargetCtxInv sPre)
    (herr : sPre.err = 0) (hm_ne0 : sPre.mode ≠ 0)
    (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0)
    (hp1_eq : p1 = sPre.pos + 1) (hlt_ce : sPre.pos < sPre.curEnd)
    (_hval_lt : val < 2 ^ 64) :
    let Pre : RAMCfg numRegs → Prop := fun c =>
      SpqrCoreInv w fp hp x bs.length q0 m0 { sPre with pos := p1 }
        c.queries c.data.regs c.data.mem ∧
      c.data.regs regFp ≤ hp + 256 + 3 * sPre.pos ∧
      c.data.mem hp ≤ 1 + sPre.pos ∧
      c.data.regs t1 = val ∧
      (p1 < bs.length → SmBufSync w x m0 p1 c)
    let sOut := spqrValRamOut bs.length p1 val sPre
    ∃ g, DetB (spec := spec) w M p oV 402 Pre g
      (fun _ c' =>
        SpqrCoreInv w fp hp x bs.length q0 m0 sOut
          c'.queries c'.data.regs c'.data.mem ∧
        (sOut.pos < bs.length → SmBufSync w x m0 sOut.pos c'))
      (valDispStepBound val sPre) := by
  dsimp only
  have hm_le8 : sPre.mode ≤ 8 := hInv.mt_ok.1
  let Mid399 : RAMCfg numRegs → Prop := fun c1 => ValPre w fp hp x bs.length q0 m0 sPre p1 val c1 ∧ c1.data.regs t2 = 399
  have h399 : ∃ g, DetB (spec := spec) w M p oV 1 (ValPre w fp hp x bs.length q0 m0 sPre p1 val) g (fun _ c1 => Mid399 c1) 1 :=
    vStr hb.left (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩) fun c hv => ⟨valPre_exec_const_t23 hv t2 (Or.inl rfl) 399, by det_simp [SpqrStateParse.c399_t2]⟩
  have hbIte : BlockAt p (oV + 1) (iteCode (.lt t2 rMode) (valLt400 (oV + 1 + 1)) (enterRowSub (oV + 1 + 287)) (oV + 1)) := hb.right
  by_cases hrow : sPre.mode = 3 ∧ sPre.target ≠ 5 ∧ sPre.target ≠ 7 ∧ sPre.target ≠ 10
  · rcases hrow with ⟨hm3, ht_not⟩
    have ht_rng : 1 ≤ sPre.target ∧ sPre.target ≤ 13 := ⟨(hInv.mt_ok.2.2.1 hm3).1, (hInv.mt_ok.2.2.1 hm3).2.1⟩
    have hrM_gt399 : 399 < encMT (hp + 400 + 3 * bs.length) { sPre with pos := p1 } := by
      rw [encMT_with_pos]; simp only [encMT, encMTMode3, hm3, Nat.reduceEqDiff, ↓reduceIte]; (try split_ifs) <;> omega
    exact vSeq h399 (vIteT' hbIte (enterRowSub_det _ (iteThenBlk hbIte (ho := by simp only [SpqrStateParse.valLt400_length])) hw hfit hInv herr hm3 ht_not hsh0 ha0 hp1_eq hlt_ce)
        (fun _ _ ⟨⟨hc, _⟩, ht2⟩ => by simp only [condHolds, decide_eq_true_eq]; rw [ht2, hc.reg_mode]; exact hrM_gt399)
        (fun _ _ ⟨hv, _⟩ => hv) (hoT := by simp only [SpqrStateParse.valLt400_length]) (hlt := by simp only [SpqrStateParse.enterRowSub_length]))
      (hl := by simp only [SpqrStateParse.c399_t2, List.length_cons, List.length_nil, SpqrStateParse.valLt400_length, SpqrStateParse.enterRowSub_length])
      (ht := by
        by_cases hr_lt : sPre.curEnd - p1 < val
        · simp [valDispStepBound, hm3, ← hp1_eq, hr_lt]
        · rcases (show sPre.target = 6 ∨ sPre.target = 11 ∨ sPre.target = 12 ∨ sPre.target = 13 ∨
              (sPre.target ≠ 5 ∧ sPre.target ≠ 6 ∧ sPre.target ≠ 7 ∧ sPre.target ≠ 10 ∧
               sPre.target ≠ 11 ∧ sPre.target ≠ 12 ∧ sPre.target ≠ 13) by omega)
            with ht | ht | ht | ht | ⟨h5, h6, h7, h10, h11, h12, h13⟩
          · simp only [valDispStepBound, hm3, ← hp1_eq, hr_lt, ht, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> omega
          · simp only [valDispStepBound, hm3, ← hp1_eq, hr_lt, ht, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> omega
          · simp only [valDispStepBound, hm3, ← hp1_eq, hr_lt, ht, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> omega
          · simp only [valDispStepBound, hm3, ← hp1_eq, hr_lt, ht, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> omega
          · simp only [valDispStepBound, hm3, ← hp1_eq, hr_lt, h5, h6, h7, h10, h11, h12, h13, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> omega)
  · have hb400 : BlockAt p (oV + 2) (valLt400 (oV + 2)) := iteElseBlk hbIte
    have hm_split : (sPre.mode = 8 ∨ (sPre.mode = 1 ∨ sPre.mode = 5 ∨ sPre.mode = 6) ∨ sPre.mode = 4 ∨ (sPre.mode = 3 ∧ sPre.target = 7)) ∨
        ((sPre.mode = 3 ∧ sPre.target = 10) ∨ (sPre.mode = 3 ∧ sPre.target = 5) ∨ (sPre.mode = 2 ∨ sPre.mode = 7)) := by
      by_cases hm3 : sPre.mode = 3 <;> omega
    let Mid232 : RAMCfg numRegs → Prop := fun c1 => ValPre w fp hp x bs.length q0 m0 sPre p1 val c1 ∧ c1.data.regs t2 = 232
    have h232 : ∃ g, DetB (spec := spec) w M p (oV + 2) 1 (ValPre w fp hp x bs.length q0 m0 sPre p1 val) g (fun _ c1 => Mid232 c1) 1 :=
      vStr hb400.left (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩) fun c hv => ⟨valPre_exec_const_t23 hv t2 (Or.inl rfl) 232, by det_simp [c232_t2]⟩
    have h400 : ∃ g400, DetB (spec := spec) w M p (oV + 2) 285 (ValPre w fp hp x bs.length q0 m0 sPre p1 val) g400
        (fun _ c' => ValPost w fp hp x bs.length q0 m0 (spqrValRamOut bs.length p1 val sPre) c') (valDispStepBound val sPre - 3) := by
      rcases hm_split with hm_lt | hm_ge
      · have hrM_lt232 : encMT (hp + 400 + 3 * bs.length) { sPre with pos := p1 } < 232 := by
          rw [encMT_with_pos]; rcases hm_lt with hm8 | hm103
          · simp only [encMT, hm8, Nat.reduceEqDiff, ↓reduceIte]; (try split_ifs) <;> decide
          · exact (encMT_range_lt232 hInv hm103).2
        have hge5 : 5 ≤ valDispStepBound val sPre := le_trans (by decide) (valDispStepBound_ge18 val sPre)
        exact vSeq h232 (vIteT' hb400.right (valLt232_det _ (iteThenBlk hb400.right) hw hBlob hfit hInv hTc herr hm_lt hsh0 ha0 hp1_eq hlt_ce)
          (fun _ _ ⟨⟨hc, _⟩, ht2⟩ => by simp only [condHolds, decide_eq_true_eq]; rw [hc.reg_mode, ht2]; exact hrM_lt232)
          (fun _ _ ⟨hv, _⟩ => hv)) (hl := by simp) (ht := by omega)
      · have hrM_ge232 : 232 ≤ encMT (hp + 400 + 3 * bs.length) { sPre with pos := p1 } := by
          rw [encMT_with_pos]; exact (encMT_range_ge232 hInv hm_ge).1
        have hge6 : 6 ≤ valDispStepBound val sPre := le_trans (by decide) (valDispStepBound_ge18 val sPre)
        exact vSeq h232 (vIteF hb400.right (valGe232_det _ (iteElseBlk hb400.right) hw hBlob hfit hInv hTc herr hm_ge hsh0 ha0 hp1_eq hlt_ce)
          (fun _ _ ⟨⟨hc, _⟩, ht2⟩ => by simp only [condHolds, decide_eq_false_iff_not]; rw [hc.reg_mode, ht2]; omega))
          (hl := by simp) (ht := by omega)
    have hrM_le399 : encMT (hp + 400 + 3 * bs.length) { sPre with pos := p1 } ≤ 399 := by
      rw [encMT_with_pos]; rcases hm_split with (hm8 | hm103) | hm_ge
      · simp only [encMT, hm8, Nat.reduceEqDiff, ↓reduceIte]; (try split_ifs) <;> decide
      · exact le_of_lt (lt_trans (encMT_range_lt232 hInv hm103).2 (by decide))
      · exact (encMT_range_ge232 hInv hm_ge).2
    have hge3 : 3 ≤ valDispStepBound val sPre := le_trans (by decide) (valDispStepBound_ge18 val sPre)
    exact vSeq h399 (vIteF' hbIte h400
      (fun _ _ ⟨⟨hc, _⟩, ht2⟩ => by simp only [condHolds, decide_eq_false_iff_not]; rw [ht2, hc.reg_mode]; omega)
      (fun _ _ ⟨hv, _⟩ => hv) (hle := by simp only [SpqrStateParse.valLt400_length]))
      (hl := by simp only [SpqrStateParse.c399_t2, List.length_cons, List.length_nil, SpqrStateParse.valLt400_length, SpqrStateParse.enterRowSub_length]) (ht := by omega)

end Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseValDet
