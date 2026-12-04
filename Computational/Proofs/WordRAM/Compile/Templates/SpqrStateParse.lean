/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SignalMsgParse -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesIte
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac

/-!
# Macro-free SPQR State `prost` Wire Parser (`SpqrStateParse`, lane L1d)

Untrusted. Macro-free Word-RAM parser block `spqrParseBlock` executing `spqrMDecode bs` from
`BlobAt w m0 hb0 hp x (BitCodec.encode bs)` into `SpqrParseMPost fp hp x q0 m0 bs c'` (plus
`c'.data.regs rHpBase = hp`) within `spqrParseTimeBound bs` steps and `0` wide bits.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond
  Fits wordsFor)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.WordRAM.RamLib.Run (InR obind_pure_some)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_pc condHolds spec_branch)
open Computational.Proofs.WordRAM.RamLib.Control (jumpAfter)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll
  execs_cons execs_nil execs_queries)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append
  wideSum_of_smallP)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_of det_straight det_seq det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT loopT_zero loopT_succ det_loopK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (det_param)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one
  shift_one_lt shift_mask_full shift_mask_full_lt)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len blob_facts)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length fits_64)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes (SliceRef FlatPqState
  slotsToFlat setSlot clearRange v1MaxBytesTag v1EncTag v1DecTag SpqrMState spqrMInit spqrMFail
  spqrSkipNonEnd spqrEnterSub spqrFinishVal spqrDispatchSchema spqrFinishKey spqrMStep
  spqrMMeasure spqrMRunAux spqrMDecode rSpqrOk SliceChain FlatSpqrSlots SpqrParseMPost)
open Computational.Proofs.WordRAM.Compile.Templates.SignalMsgParse (rW rMask rPtr rBuf rRem
  rEnd rPos rDepth rMode rAcc rShift t1 t2 t3 fastReadCode slowReadCode readByteBlock
  readByteBlock_length smallP_iteCode det_mono_len ite_true_det1 ite_false_detP
  SmBufSync SmRegKeep readByte_det loopT_telescope)

/-! ## 1. Exported cost reservations, pure invariants, and `spqrMacroStep` equivalence -/

/-- Register (`xF = ⟨10, _⟩`) preserving the initial scratch frame base `hp` across `spqrParseBlock`. -/
abbrev rHpBase : Fin numRegs := ⟨10, by decide⟩

/-- List-reversal and payload-sum step reservation for downstream `SpqrStateSplitOut`. -/
@[expose] def spqrV1ListCost (st : FlatPqState) : Nat :=
  17 * (st.v1.encPts.length + st.v1.encPolys.length + st.v1.decPts.length) +
  (st.v1.encPts.map SliceRef.len).sum +
  (st.v1.encPolys.map SliceRef.len).sum +
  (st.v1.decPts.map SliceRef.len).sum

/-- Total step bound of `spqrParseBlock` on input `bs`. -/
@[expose] def spqrParseTimeBound (bs : CryptoVerification.E2E.Bytes) : Nat :=
  43 * bs.length + 50000 -
  match spqrMDecode bs with
  | some st => spqrV1ListCost st
  | none => 0

section PureInvariants

@[expose] def spqrStateListCost (s : SpqrMState) : Nat :=
  17 * (s.encPtsRev.length + s.encPolysRev.length + s.decPtsRev.length) +
  (s.encPtsRev.map SliceRef.len).sum +
  (s.encPolysRev.map SliceRef.len).sum +
  (s.decPtsRev.map SliceRef.len).sum

theorem spqrV1ListCost_slotsToFlat (slots : Nat → Nat) (ep epo dp : List SliceRef) :
    spqrV1ListCost (slotsToFlat slots ep epo dp) =
      17 * (ep.length + epo.length + dp.length) +
      (ep.map SliceRef.len).sum + (epo.map SliceRef.len).sum + (dp.map SliceRef.len).sum := by
  simp [spqrV1ListCost, slotsToFlat]

/-- Nesting depth `0 .. 4` associated with schema context `ctx ∈ 0 .. 13`. -/
@[expose] def ctxTier (c : Nat) : Nat :=
  if c = 0 then 0
  else if c ≤ 3 then 1
  else if c ≤ 7 then 2
  else if c ≤ 12 then 3
  else 4

theorem ctxTier_le_four (c : Nat) : ctxTier c ≤ 4 := by
  unfold ctxTier; split_ifs <;> omega

/-- Monotonicity and exact top-end anchoring of stacked submessage frames. -/
@[expose] def OrderedEnds (lo topEnd : Nat) : List (Nat × Nat) → Prop
  | [] => lo = topEnd
  | (pCtx, pEnd) :: rest => lo ≤ pEnd ∧ pCtx ≤ 13 ∧ OrderedEnds pEnd topEnd rest

theorem orderedEnds_le_top : ∀ {lo topEnd : Nat} {stk : List (Nat × Nat)},
    OrderedEnds lo topEnd stk → lo ≤ topEnd
  | _, _, [], h => le_of_eq h
  | _, _, _ :: _, ⟨h1, _, h2⟩ => le_trans h1 (orderedEnds_le_top h2)

/-- Parent-child schema context edge invariant along `msgStk`. -/
@[expose] def ValidParent (child pCtx : Nat) : Prop :=
  ctxTier child = ctxTier pCtx + 1 ∧
  (pCtx = 6 → child = 8 ∨ child = 9) ∧
  (pCtx = 10 → child = 13) ∧
  pCtx ≠ 8 ∧ pCtx ≠ 9 ∧ pCtx ≠ 11 ∧ pCtx ≠ 12 ∧ pCtx ≠ 13

/-- Exact tier and parent-edge matching along `msgStk` starting from active `ctx`. -/
@[expose] def ValidMsgTiers : Nat → Nat → List (Nat × Nat) → Prop
  | d, _, [] => d = 0
  | d + 1, child, (pCtx, _) :: rest =>
    ctxTier pCtx = d ∧ ValidParent child pCtx ∧ ValidMsgTiers d pCtx rest
  | 0, _, _ :: _ => False

theorem validMsgTiers_len : ∀ {d c : Nat} {stk : List (Nat × Nat)},
    ValidMsgTiers d c stk → stk.length = d
  | 0, _, [], _ => rfl
  | d + 1, _, [], h => nomatch h
  | d + 1, _, _ :: rest, ⟨_, _, h⟩ => by simp [validMsgTiers_len h]
  | 0, _, _ :: _, h => h.elim

/-- Slot-target invariant when `s.mode ∈ 1 .. 8`. -/
@[expose] def ValidModeTarget (s : SpqrMState) : Prop :=
  s.mode ≤ 8 ∧
  (3 ≤ s.mode → s.grpDepth = 0) ∧
  (s.mode = 3 → 1 ≤ s.target ∧ s.target ≤ 13 ∧ ValidParent s.target s.ctx ∧
    (s.target = 7 → 1 ≤ s.nextVarTag ∧ s.nextVarTag ≤ 11) ∧
    (s.target = 8 ∨ s.target = 9 → s.curLinkIdx ≤ 4 ∧
      (s.curLinkIdx < 4 → s.curLinkIdx + 1 ≤ s.slots 19)) ∧
    (s.target = 13 → s.slots 82 = 1)) ∧
  (s.mode = 4 →
    s.target = 4 ∨ s.target = 5 ∨ s.target = 7 ∨ s.target = 8 ∨
    s.target = 11 ∨ s.target = 17 ∨ s.target = 18 ∨
    (21 ≤ s.target ∧ s.target < 20 + 12 * s.slots 19) ∨
    (68 ≤ s.target ∧ s.target ≤ 79) ∨
    (s.target = 96 ∧ s.slots 95 = 1) ∨
    ((s.target = 100 ∨ s.target = 101) ∧ s.slots 99 = 1)) ∧
  (s.mode = 5 → s.target = 12 ∨ s.target = 15 ∨ (s.target = 83 ∧ s.slots 82 = 1)) ∧
  (s.mode = 6 → s.target = 103 ∧ s.slots 99 = 1) ∧
  (s.mode = 7 →
    s.target = 2 ∨ s.target = 13 ∨
    (22 ≤ s.target ∧ s.target + 1 < 20 + 12 * s.slots 19) ∨
    (68 ≤ s.target ∧ s.target ≤ 78) ∨
    ((s.target = 85 ∨ s.target = 87 ∨ s.target = 89 ∨ s.target = 91 ∨ s.target = 93) ∧
      s.slots 82 = 1)) ∧
  (s.mode = 8 → (s.target ≤ 1 ∧ s.slots 95 = 1) ∨ (s.target = 2 ∧ s.slots 99 = 1))

theorem validModeTarget_zero {s : SpqrMState} (hm : s.mode = 0) : ValidModeTarget s := by
  unfold ValidModeTarget
  rw [hm]
  omega

/-- Complete structural invariant of `SpqrMState` on buffer of length `topEnd`. -/
structure SpqrMInv (topEnd : Nat) (s : SpqrMState) : Prop where
  pos_le : s.pos ≤ s.curEnd
  ends_ord : OrderedEnds s.curEnd topEnd s.msgStk
  tiers_ok : ValidMsgTiers s.msgDepth s.ctx s.msgStk
  err_le : s.err ≤ 1
  ctx_ok : s.err = 0 → s.ctx ≤ 13 ∧ ctxTier s.ctx = s.msgDepth
  fail_state : s.err = 1 → s.pos = topEnd ∧ s.curEnd = topEnd ∧ s.msgDepth = 0 ∧
    s.msgStk = [] ∧ s.mode = 0 ∧ s.acc = 0 ∧ s.shift = 0
  depth_le : s.msgDepth + s.grpDepth ≤ 100
  grp_len : s.grpStk.length = s.grpDepth
  grp_tags : ∀ g ∈ s.grpStk, 1 ≤ g ∧ g < 2 ^ 29
  shift_ok : ∃ vi ≤ 9, s.shift = 7 * vi ∧ (vi = 0 → s.acc = 0)
  acc_lt : s.acc < 2 ^ 64
  mt_ok : ValidModeTarget s
  link_cnt : s.slots 19 ≤ 4 ∧ s.curLinkIdx ≤ 4 ∧
    ((s.ctx = 6 ∨ s.ctx = 8 ∨ s.ctx = 9) → s.curLinkIdx < 4 → s.curLinkIdx + 1 ≤ s.slots 19) ∧
    (∀ k, 20 + 12 * s.slots 19 ≤ k → k < 68 → s.slots k = 0)
  var_tag : s.slots 81 ≤ 11 ∧ s.nextVarTag ≤ 11
  v1_flags : s.slots 82 ≤ 1 ∧ s.slots 95 ≤ 1 ∧ s.slots 99 ≤ 1 ∧
    ((s.ctx = 10 ∨ s.ctx = 13) → s.slots 82 = 1) ∧
    (s.ctx = 11 → s.slots 95 = 1) ∧
    (s.ctx = 12 → s.slots 99 = 1)
  uc_zero : s.slots 82 = 0 → ∀ k, 82 ≤ k → k ≤ 94 → s.slots k = 0
  enc_zero : s.slots 95 = 0 → s.slots 96 = 0 ∧ s.encPtsRev = [] ∧ s.encPolysRev = []
  dec_zero : s.slots 99 = 0 → (∀ k, 99 ≤ k → k ≤ 103 → s.slots k = 0) ∧ s.decPtsRev = []

theorem spqrMInv_curEnd_le {topEnd : Nat} {s : SpqrMState} (h : SpqrMInv topEnd s) :
    s.curEnd ≤ topEnd :=
  orderedEnds_le_top h.ends_ord

theorem spqrMInv_msgDepth_le {topEnd : Nat} {s : SpqrMState} (h : SpqrMInv topEnd s) :
    s.msgDepth ≤ 4 := by
  by_cases he : s.err = 0
  · rw [← (h.ctx_ok he).2]; exact ctxTier_le_four s.ctx
  · have he1 : s.err = 1 := by have := h.err_le; omega
    rw [(h.fail_state he1).2.2.1]; decide

theorem spqrMInit_inv (topEnd : Nat) : SpqrMInv topEnd (spqrMInit topEnd) where
  pos_le := by simp [spqrMInit]
  ends_ord := rfl
  tiers_ok := rfl
  err_le := by simp [spqrMInit]
  ctx_ok _ := ⟨by simp [spqrMInit], rfl⟩
  fail_state h := by simp [spqrMInit] at h
  depth_le := by simp [spqrMInit]
  grp_len := rfl
  grp_tags _ h := by simp [spqrMInit] at h
  shift_ok := ⟨0, by decide, rfl, fun _ => rfl⟩
  acc_lt := by simp [spqrMInit]
  mt_ok := validModeTarget_zero rfl
  link_cnt := ⟨by simp [spqrMInit], by simp [spqrMInit], by simp [spqrMInit],
    fun _ _ _ => rfl⟩
  var_tag := ⟨by simp [spqrMInit], by simp [spqrMInit]⟩
  v1_flags := ⟨by simp [spqrMInit], by simp [spqrMInit], by simp [spqrMInit],
    by simp [spqrMInit], by simp [spqrMInit], by simp [spqrMInit]⟩
  uc_zero _ _ _ _ := rfl
  enc_zero _ := ⟨rfl, rfl, rfl⟩
  dec_zero _ := ⟨fun _ _ _ => rfl, rfl⟩

theorem spqrMFail_inv {topEnd : Nat} {s : SpqrMState} (h : SpqrMInv topEnd s) :
    SpqrMInv topEnd (spqrMFail topEnd s) where
  pos_le := le_rfl
  ends_ord := rfl
  tiers_ok := rfl
  err_le := le_rfl
  ctx_ok h0 := by simp [spqrMFail] at h0
  fail_state _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  depth_le := by have := h.depth_le; dsimp only [spqrMFail]; omega
  grp_len := h.grp_len
  grp_tags := h.grp_tags
  shift_ok := ⟨0, by decide, rfl, fun _ => rfl⟩
  acc_lt := by dsimp only [spqrMFail]; norm_num
  mt_ok := validModeTarget_zero rfl
  link_cnt := h.link_cnt
  var_tag := h.var_tag
  v1_flags := h.v1_flags
  uc_zero := h.uc_zero
  enc_zero := h.enc_zero
  dec_zero := h.dec_zero

private theorem no_err_of_zero {err : Nat} (herr : err = 0) {P : Prop} : err = 1 → P :=
  fun h1 => absurd (herr.symm.trans h1) (by decide)

private theorem spqrErr_zero_of_act {topEnd : Nat} {s : SpqrMState}
    (h : SpqrMInv topEnd s) (hact : s.pos < s.curEnd ∨ 0 < s.msgDepth) : s.err = 0 := by
  by_cases he0 : s.err = 0
  · exact he0
  · have he1 : s.err = 1 := by have := h.err_le; omega
    obtain ⟨_, _, _, _⟩ := h.fail_state he1; omega

private theorem spqrMInv_reset {topEnd pos' m' tgt' : Nat} {s : SpqrMState}
    (h : SpqrMInv topEnd s) (herr : s.err = 0) (hp' : pos' ≤ s.curEnd)
    (hmt : ValidModeTarget { s with pos := pos', acc := 0, shift := 0, mode := m', target := tgt' }) :
    SpqrMInv topEnd { s with pos := pos', acc := 0, shift := 0, mode := m', target := tgt' } :=
  { pos_le := hp', ends_ord := h.ends_ord, tiers_ok := h.tiers_ok, err_le := h.err_le,
    ctx_ok := h.ctx_ok, fail_state := no_err_of_zero herr, depth_le := h.depth_le,
    grp_len := h.grp_len, grp_tags := h.grp_tags,
    shift_ok := ⟨0, by decide, rfl, fun _ => rfl⟩, acc_lt := by norm_num, mt_ok := hmt,
    link_cnt := h.link_cnt, var_tag := h.var_tag, v1_flags := h.v1_flags,
    uc_zero := h.uc_zero, enc_zero := h.enc_zero, dec_zero := h.dec_zero }

private theorem spqrSkipNonEnd_preserves {topEnd p1 tag wt : Nat} {s : SpqrMState}
    (h : SpqrMInv topEnd s) (herr : s.err = 0) (hp1 : p1 = s.pos + 1) (hlt : s.pos < s.curEnd)
    (htag1 : 1 ≤ tag) (htag29 : tag < 2 ^ 29) (_hwt4 : wt ≠ 4)
    (hd100 : s.msgDepth + s.grpDepth < 100) :
    let s0 : SpqrMState := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
    let s' := spqrSkipNonEnd topEnd p1 tag wt s0
    SpqrMInv topEnd s' ∧ p1 ≤ s'.pos ∧ s'.msgDepth ≤ s.msgDepth := by
  have hce := spqrMInv_curEnd_le h
  set s0 : SpqrMState := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  have hp1_le : p1 ≤ s.curEnd := by omega
  have hs0_inv : SpqrMInv topEnd s0 := spqrMInv_reset h herr hp1_le (validModeTarget_zero rfl)
  dsimp only; unfold spqrSkipNonEnd
  by_cases hw0 : wt = 0
  · rw [ite_eq_left hw0]
    exact ⟨spqrMInv_reset hs0_inv herr hp1_le (by unfold ValidModeTarget; dsimp only [s0]; omega), le_rfl, le_rfl⟩
  · rw [ite_eq_right hw0]
    by_cases hw2 : wt = 2
    · rw [ite_eq_left hw2]
      exact ⟨spqrMInv_reset hs0_inv herr hp1_le (by unfold ValidModeTarget; dsimp only [s0]; omega), le_rfl, le_rfl⟩
    · rw [ite_eq_right hw2]
      by_cases hw3 : wt = 3
      · rw [ite_eq_left hw3]
        exact ⟨{ hs0_inv with
          depth_le := by dsimp only [s0]; omega,
          grp_len := by dsimp only [s0]; simp [h.grp_len],
          grp_tags := fun g hg => by
            dsimp only [s0] at hg
            rcases List.mem_cons.mp hg with rfl | hmem
            · exact ⟨htag1, htag29⟩
            · exact h.grp_tags g hmem,
          mt_ok := validModeTarget_zero rfl }, le_rfl, le_rfl⟩
      · rw [ite_eq_right hw3]
        by_cases hw5 : wt = 5
        · rw [ite_eq_left hw5]
          by_cases hrem : s0.curEnd - p1 < 4
          · rw [ite_eq_left hrem]; exact ⟨spqrMFail_inv hs0_inv, by dsimp only [spqrMFail]; omega, Nat.zero_le _⟩
          · rw [ite_eq_right hrem]
            exact ⟨spqrMInv_reset hs0_inv herr (by omega) (validModeTarget_zero rfl),
              by dsimp only; omega, le_rfl⟩
        · rw [ite_eq_right hw5]
          by_cases hrem : s0.curEnd - p1 < 8
          · rw [ite_eq_left hrem]; exact ⟨spqrMFail_inv hs0_inv, by dsimp only [spqrMFail]; omega, Nat.zero_le _⟩
          · rw [ite_eq_right hrem]
            exact ⟨spqrMInv_reset hs0_inv herr (by omega) (validModeTarget_zero rfl),
              by dsimp only; omega, le_rfl⟩

private theorem setSlot_preserve_inv {topEnd p1 pos' : Nat} {s : SpqrMState}
    (h : SpqrMInv topEnd s) (herr : s.err = 0)
    (_hp1_le : p1 ≤ pos') (hpos'_le : pos' ≤ s.curEnd)
    (slot v : Nat)
    (hne19 : slot ≠ 19) (hne81 : slot ≠ 81)
    (hne82 : slot ≠ 82) (hne95 : slot ≠ 95) (hne99 : slot ≠ 99)
    (hlink : 20 + 12 * s.slots 19 ≤ slot → slot < 68 → False)
    (huc : 82 ≤ slot → slot ≤ 94 → s.slots 82 = 1)
    (henc : slot = 96 → s.slots 95 = 1)
    (hdec : 99 ≤ slot → slot ≤ 103 → s.slots 99 = 1) :
    SpqrMInv topEnd
      { s with pos := pos', acc := 0, shift := 0, mode := 0, slots := setSlot s.slots slot v } := by
  refine
    { pos_le := hpos'_le
      ends_ord := h.ends_ord
      tiers_ok := h.tiers_ok
      err_le := h.err_le
      ctx_ok := h.ctx_ok
      fail_state := no_err_of_zero herr
      depth_le := h.depth_le
      grp_len := h.grp_len
      grp_tags := h.grp_tags
      shift_ok := ⟨0, by decide, rfl, fun _ => rfl⟩
      acc_lt := by norm_num
      mt_ok := validModeTarget_zero rfl
      link_cnt := ⟨by simpa [setSlot, Function.update_apply, hne19.symm] using h.link_cnt.1,
        h.link_cnt.2.1,
        fun hc hi => by
          simpa [setSlot, Function.update_apply, hne19.symm] using h.link_cnt.2.2.1 hc hi,
        fun k hk1 hk2 => by
          simp only [setSlot, Function.update_apply, ite_eq_right hne19.symm] at hk1
          by_cases hks : k = slot
          · subst hks; exact (hlink hk1 hk2).elim
          · simp only [setSlot, Function.update_apply, ite_eq_right hks]
            exact h.link_cnt.2.2.2 k hk1 hk2⟩
      var_tag := ⟨by simpa [setSlot, Function.update_apply, hne81.symm] using h.var_tag.1,
        h.var_tag.2⟩
      v1_flags := ⟨by simpa [setSlot, Function.update_apply, hne82.symm] using h.v1_flags.1,
        by simpa [setSlot, Function.update_apply, hne95.symm] using h.v1_flags.2.1,
        by simpa [setSlot, Function.update_apply, hne99.symm] using h.v1_flags.2.2.1,
        fun hc => by
          simpa [setSlot, Function.update_apply, hne82.symm] using h.v1_flags.2.2.2.1 hc,
        fun hc => by
          simpa [setSlot, Function.update_apply, hne95.symm] using h.v1_flags.2.2.2.2.1 hc,
        fun hc => by
          simpa [setSlot, Function.update_apply, hne99.symm] using h.v1_flags.2.2.2.2.2 hc⟩
      uc_zero := fun hz k hk1 hk2 => by
        have hz0 : s.slots 82 = 0 := by
          simpa [setSlot, Function.update_apply, hne82.symm] using hz
        by_cases hks : k = slot
        · subst hks; have := huc hk1 hk2; omega
        · simp only [setSlot, Function.update_apply, ite_eq_right hks]
          exact h.uc_zero hz0 k hk1 hk2
      enc_zero := fun hz => by
        have hz0 : s.slots 95 = 0 := by
          simpa [setSlot, Function.update_apply, hne95.symm] using hz
        have hne96 : 96 ≠ slot := fun heq => by have := henc heq.symm; omega
        exact ⟨by simpa [setSlot, Function.update_apply, hne96] using (h.enc_zero hz0).1,
          (h.enc_zero hz0).2.1, (h.enc_zero hz0).2.2⟩
      dec_zero := fun hz => by
        have hz0 : s.slots 99 = 0 := by
          simpa [setSlot, Function.update_apply, hne99.symm] using hz
        refine ⟨fun k hk1 hk2 => ?_, (h.dec_zero hz0).2⟩
        by_cases hks : k = slot
        · subst hks; have := hdec hk1 hk2; omega
        · simp only [setSlot, Function.update_apply, ite_eq_right hks]
          exact (h.dec_zero hz0).1 k hk1 hk2 }

private theorem spqrEnterSub_preserves {topEnd p1 val : Nat} {s : SpqrMState}
    (h : SpqrMInv topEnd s) (herr : s.err = 0) (hm3 : s.mode = 3)
    (hp1 : p1 = s.pos + 1) (hlt : s.pos < s.curEnd)
    (hval : ¬ s.curEnd - p1 < val) :
    let s0 : SpqrMState := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
    let s' := spqrEnterSub p1 val s0
    SpqrMInv topEnd s' ∧ s'.pos = p1 ∧ s'.msgDepth = s.msgDepth + 1 := by
  obtain ⟨hctx_le, htier⟩ := h.ctx_ok herr
  have hgrp0 : s.grpDepth = 0 := h.mt_ok.2.1 (by omega)
  obtain ⟨htgt1, htgt13, hvpar, ht7, ht89, ht13⟩ := h.mt_ok.2.2.1 hm3
  have hd_le3 : s.msgDepth ≤ 3 := by
    have ht_le4 := ctxTier_le_four s.target
    have := hvpar.1; omega
  set s0 : SpqrMState := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  have hbase_pos : p1 ≤ p1 + val := Nat.le_add_right _ _
  have hbase_end : p1 + val ≤ s0.curEnd := by dsimp only [s0]; omega
  have hbase_ord : OrderedEnds (p1 + val) topEnd ((s0.ctx, s0.curEnd) :: s0.msgStk) :=
    ⟨hbase_end, hctx_le, h.ends_ord⟩
  have hbase_tiers : ValidMsgTiers (s0.msgDepth + 1) s.target ((s0.ctx, s0.curEnd) :: s0.msgStk) :=
    ⟨htier, hvpar, h.tiers_ok⟩
  have hbase_ctx : s.target ≤ 13 ∧ ctxTier s.target = s.msgDepth + 1 :=
    ⟨htgt13, by rw [hvpar.1, htier]⟩
  have hbase_depth : (s.msgDepth + 1) + s.grpDepth ≤ 100 := by omega
  have hmk_simple : ∀ (nc slot : Nat) (hnc_eq : s.target = nc)
      (hs_ne : slot ≠ 19 ∧ slot ≠ 81 ∧
        (20 + 12 * s.slots 19 ≤ slot → slot < 68 → False) ∧
        (82 ≤ slot → slot ≤ 94 → slot = 82 ∨ s.slots 82 = 1) ∧
        (slot = 95 ∨ slot = 96 → slot = 95) ∧
        (99 ≤ slot → slot ≤ 103 → slot = 99))
      (hlink_ctx : (nc = 6 ∨ nc = 8 ∨ nc = 9) →
        s.curLinkIdx < 4 → s.curLinkIdx + 1 ≤ s.slots 19)
      (hv1_10 : nc = 10 ∨ nc = 13 → setSlot s.slots slot 1 82 = 1)
      (hv1_11 : nc = 11 → setSlot s.slots slot 1 95 = 1)
      (hv1_12 : nc = 12 → setSlot s.slots slot 1 99 = 1),
      SpqrMInv topEnd
        { s with pos := p1, curEnd := p1 + val, ctx := nc, msgDepth := s.msgDepth + 1, msgStk := (s.ctx, s.curEnd) :: s.msgStk, mode := 0, target := nc, acc := 0, shift := 0, slots := setSlot s.slots slot 1 } := by
    intro nc slot hnc_eq ⟨hne19, hne81, hnot20, huc, henc, hdec⟩ hlink_ctx hv1_10 hv1_11 hv1_12
    refine
      { pos_le := hbase_pos
        ends_ord := hbase_ord
        tiers_ok := by rw [← hnc_eq]; exact hbase_tiers
        err_le := h.err_le
        ctx_ok := fun _ => by rw [← hnc_eq]; exact hbase_ctx
        fail_state := no_err_of_zero herr
        depth_le := hbase_depth
        grp_len := h.grp_len
        grp_tags := h.grp_tags
        shift_ok := ⟨0, by decide, rfl, fun _ => rfl⟩
        acc_lt := by norm_num
        mt_ok := validModeTarget_zero rfl
        link_cnt := ⟨by simpa [setSlot, Function.update_apply, hne19.symm] using h.link_cnt.1,
          h.link_cnt.2.1,
          fun hc hi => by
            simp only [setSlot, Function.update_apply, ite_eq_right hne19.symm]
            exact hlink_ctx hc hi,
          fun k hk1 hk2 => by
            simp only [setSlot, Function.update_apply, ite_eq_right hne19.symm] at hk1
            by_cases hks : k = slot
            · subst hks; exact (hnot20 hk1 hk2).elim
            · simp only [setSlot, Function.update_apply, ite_eq_right hks]
              exact h.link_cnt.2.2.2 k hk1 hk2⟩
        var_tag := ⟨by simpa [setSlot, Function.update_apply, hne81.symm] using h.var_tag.1,
          h.var_tag.2⟩
        v1_flags := ⟨by simp only [setSlot, Function.update_apply]; split_ifs <;> [decide; exact h.v1_flags.1],
          by simp only [setSlot, Function.update_apply]; split_ifs <;> [decide; exact h.v1_flags.2.1],
          by simp only [setSlot, Function.update_apply]; split_ifs <;> [decide; exact h.v1_flags.2.2.1],
          hv1_10, hv1_11, hv1_12⟩
        uc_zero := fun hz k hk1 hk2 => by
          dsimp only at hz ⊢
          by_cases hks : k = slot
          · subst hks
            rcases huc hk1 hk2 with rfl | h82
            · simp [setSlot] at hz
            · simp only [setSlot, Function.update_apply] at hz
              (split_ifs at hz; omega)
          · simp only [setSlot, Function.update_apply, ite_eq_right hks]
            have hz0 : s.slots 82 = 0 := by
              by_cases h82s : 82 = slot
              · subst h82s; simp [setSlot] at hz
              · simpa [setSlot, Function.update_apply, h82s] using hz
            exact h.uc_zero hz0 k hk1 hk2
        enc_zero := fun hz => by
          have hz0 : s.slots 95 = 0 := by
            by_cases h95s : 95 = slot
            · subst h95s; simp [setSlot] at hz
            · simpa [setSlot, Function.update_apply, h95s] using hz
          have hne96 : 96 ≠ slot := fun heq => by have := henc (Or.inr heq.symm); omega
          exact ⟨by simpa [setSlot, Function.update_apply, hne96] using (h.enc_zero hz0).1,
            (h.enc_zero hz0).2.1, (h.enc_zero hz0).2.2⟩
        dec_zero := fun hz => by
          have hz0 : s.slots 99 = 0 := by
            by_cases h99s : 99 = slot
            · subst h99s; simp [setSlot] at hz
            · simpa [setSlot, Function.update_apply, h99s] using hz
          refine ⟨fun k hk1 hk2 => ?_, (h.dec_zero hz0).2⟩
          by_cases hks : k = slot
          · subst hks; have := hdec hk1 hk2; subst this; simp [setSlot] at hz
          · simp only [setSlot, Function.update_apply, ite_eq_right hks]
            exact (h.dec_zero hz0).1 k hk1 hk2 }
  dsimp only [spqrEnterSub, s0]
  rcases (show s.target = 1 ∨ s.target = 2 ∨ s.target = 3 ∨ s.target = 4 ∨ s.target = 5 ∨
      s.target = 6 ∨ s.target = 7 ∨ s.target = 8 ∨ s.target = 9 ∨ s.target = 10 ∨
      s.target = 11 ∨ s.target = 12 ∨ s.target = 13 by omega) with
    hnc | hnc | hnc | hnc | hnc | hnc | hnc | hnc | hnc | hnc | hnc | hnc | hnc
  · simp only [hnc, ↓reduceIte, and_self, and_true]
    exact hmk_simple 1 1 hnc ⟨by decide, by decide, by omega, by omega, by omega, by omega⟩
      (by omega) (by omega) (by omega) (by omega)
  · simp only [hnc, Nat.reduceEqDiff, ↓reduceIte, and_self, and_true]
    exact hmk_simple 2 10 hnc ⟨by decide, by decide, by omega, by omega, by omega, by omega⟩
      (by omega) (by omega) (by omega) (by omega)
  · simp only [hnc, Nat.reduceEqDiff, ↓reduceIte, and_self, and_true]
    exact hmk_simple 3 80 hnc ⟨by decide, by decide, by omega, by omega, by omega, by omega⟩
      (by omega) (by omega) (by omega) (by omega)
  · simp only [hnc, Nat.reduceEqDiff, ↓reduceIte, and_self, and_true]
    exact hmk_simple 4 6 hnc ⟨by decide, by decide, by omega, by omega, by omega, by omega⟩
      (by omega) (by omega) (by omega) (by omega)
  · simp only [hnc, Nat.reduceEqDiff, ↓reduceIte, and_self, and_true]
    exact hmk_simple 5 16 hnc ⟨by decide, by decide, by omega, by omega, by omega, by omega⟩
      (by omega) (by omega) (by omega) (by omega)
  · simp only [hnc, Nat.reduceEqDiff, ↓reduceIte, and_self, and_true]
    have hcnt4 : s.slots 19 ≤ 4 := h.link_cnt.1
    set idx := if s.slots 19 < 4 then s.slots 19 else 4
    set cnt' := if s.slots 19 < 4 then s.slots 19 + 1 else 4
    have hidx4 : idx ≤ 4 := by dsimp only [idx]; split_ifs <;> omega
    have hcnt'4 : cnt' ≤ 4 := by dsimp only [cnt']; split_ifs <;> omega
    have hidx_cnt' : idx < 4 → idx + 1 ≤ cnt' := by dsimp only [idx, cnt']; split_ifs <;> omega
    have hcnt_le : s.slots 19 ≤ idx := by dsimp only [idx]; split_ifs <;> omega
    have hcnt'_le_idx : cnt' ≤ idx + 1 := by dsimp only [idx, cnt']; split_ifs <;> omega
    exact {
      pos_le := hbase_pos, ends_ord := hbase_ord,
      tiers_ok := by rw [← hnc]; exact hbase_tiers, err_le := h.err_le,
      ctx_ok := fun _ => by rw [← hnc]; exact hbase_ctx,
      fail_state := no_err_of_zero herr, depth_le := hbase_depth,
      grp_len := h.grp_len, grp_tags := h.grp_tags,
      shift_ok := ⟨0, by decide, rfl, fun _ => rfl⟩, acc_lt := by norm_num,
      mt_ok := validModeTarget_zero rfl,
      link_cnt := ⟨by
          dsimp only [clearRange, setSlot]
          rw [ite_eq_right (by omega), Function.update_self]; exact hcnt'4,
        hidx4,
        fun _ hi => by
          dsimp only [clearRange, setSlot] at hi ⊢
          rw [ite_eq_right (by omega), Function.update_self]; exact hidx_cnt' hi,
        fun k hk1 hk2 => by
          dsimp only [clearRange, setSlot] at hk1 ⊢
          rw [ite_eq_right (by omega), Function.update_self] at hk1
          by_cases hcr : 20 + 12 * idx ≤ k ∧ k < 20 + 12 * idx + 12
          · rw [ite_eq_left hcr]
          · rw [ite_eq_right hcr, Function.update_of_ne (by omega)]
            refine h.link_cnt.2.2.2 k ?_ hk2
            by_cases hlt4 : s.slots 19 < 4 <;>
              simp only [idx, cnt', hlt4, ↓reduceIte] at hk1 hcr <;> omega⟩,
      var_tag := ⟨by
        dsimp only [clearRange, setSlot]
        rw [ite_eq_right (by omega), Function.update_of_ne (by decide)]
        exact h.var_tag.1, h.var_tag.2⟩,
      v1_flags := ⟨by
          dsimp only [clearRange, setSlot]
          rw [ite_eq_right (by omega), Function.update_of_ne (by decide)]; exact h.v1_flags.1,
        by dsimp only [clearRange, setSlot]
           rw [ite_eq_right (by omega), Function.update_of_ne (by decide)]; exact h.v1_flags.2.1,
        by dsimp only [clearRange, setSlot]
           rw [ite_eq_right (by omega), Function.update_of_ne (by decide)]; exact h.v1_flags.2.2.1,
        fun hc => by dsimp only at hc; omega,
        fun hc => by dsimp only at hc; omega,
        fun hc => by dsimp only at hc; omega⟩,
      uc_zero := fun hz k hk1 hk2 => by
        dsimp only [clearRange, setSlot] at hz ⊢
        rw [ite_eq_right (by omega), Function.update_of_ne (by decide)] at hz
        rw [ite_eq_right (by omega), Function.update_of_ne (by omega)]
        exact h.uc_zero hz k hk1 hk2,
      enc_zero := fun hz => by
        dsimp only [clearRange, setSlot] at hz ⊢
        rw [ite_eq_right (by omega), Function.update_of_ne (by decide)] at hz
        rw [ite_eq_right (by omega), Function.update_of_ne (by decide)]
        exact h.enc_zero hz,
      dec_zero := fun hz => by
        dsimp only [clearRange, setSlot] at hz ⊢
        rw [ite_eq_right (by omega), Function.update_of_ne (by decide)] at hz
        refine ⟨fun k hk1 hk2 => ?_, (h.dec_zero hz).2⟩
        rw [ite_eq_right (by omega), Function.update_of_ne (by omega)]
        exact (h.dec_zero hz).1 k hk1 hk2 }
  · simp only [hnc, Nat.reduceEqDiff, ↓reduceIte]
    obtain ⟨hvt1, hvt11⟩ := ht7 hnc
    by_cases heq81 : s.slots 81 = s.nextVarTag
    · rw [ite_eq_left heq81]
      exact ⟨{
        pos_le := hbase_pos, ends_ord := hbase_ord,
        tiers_ok := by rw [← hnc]; exact hbase_tiers, err_le := h.err_le,
        ctx_ok := fun _ => by rw [← hnc]; exact hbase_ctx,
        fail_state := no_err_of_zero herr, depth_le := hbase_depth,
        grp_len := h.grp_len, grp_tags := h.grp_tags,
        shift_ok := ⟨0, by decide, rfl, fun _ => rfl⟩, acc_lt := by norm_num,
        mt_ok := validModeTarget_zero rfl,
        link_cnt := ⟨h.link_cnt.1, h.link_cnt.2.1, fun hc => by dsimp only at hc; omega, h.link_cnt.2.2.2⟩,
        var_tag := h.var_tag,
        v1_flags := ⟨h.v1_flags.1, h.v1_flags.2.1, h.v1_flags.2.2.1,
          fun hc => by dsimp only at hc; omega,
          fun hc => by dsimp only at hc; omega,
          fun hc => by dsimp only at hc; omega⟩,
        uc_zero := h.uc_zero, enc_zero := h.enc_zero, dec_zero := h.dec_zero }, rfl, rfl⟩
    · rw [ite_eq_right heq81]
      exact ⟨{
        pos_le := hbase_pos, ends_ord := hbase_ord,
        tiers_ok := by rw [← hnc]; exact hbase_tiers, err_le := h.err_le,
        ctx_ok := fun _ => by rw [← hnc]; exact hbase_ctx,
        fail_state := no_err_of_zero herr, depth_le := hbase_depth,
        grp_len := h.grp_len, grp_tags := h.grp_tags,
        shift_ok := ⟨0, by decide, rfl, fun _ => rfl⟩, acc_lt := by norm_num,
        mt_ok := validModeTarget_zero rfl,
        link_cnt := ⟨by simp only [setSlot, clearRange, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [ite_eq_right (by omega)]; exact h.link_cnt.1,
          h.link_cnt.2.1, fun hc => by dsimp only at hc; omega,
          fun k hk1 hk2 => by
            simp only [setSlot, clearRange, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte] at hk1 ⊢
            split_ifs at hk1 ⊢ <;> first | omega | exact h.link_cnt.2.2.2 k (by omega) hk2⟩,
        var_tag := ⟨by dsimp only [setSlot]; rw [Function.update_self]; exact hvt11, h.var_tag.2⟩,
        v1_flags := ⟨by simp only [setSlot, clearRange, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [ite_eq_left (by omega)]; decide,
          by simp only [setSlot, clearRange, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [ite_eq_left (by omega)]; decide,
          by simp only [setSlot, clearRange, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [ite_eq_left (by omega)]; decide,
          fun hc => by dsimp only at hc; omega,
          fun hc => by dsimp only at hc; omega,
          fun hc => by dsimp only at hc; omega⟩,
        uc_zero := fun _ k hk1 hk2 => by
          simp only [setSlot, clearRange, Function.update_apply]
          split_ifs <;> omega,
        enc_zero := fun _ => ⟨by
          simp only [setSlot, clearRange, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
          rw [ite_eq_left (by omega)], rfl, rfl⟩,
        dec_zero := fun _ => ⟨fun k hk1 hk2 => by
          simp only [setSlot, clearRange, Function.update_apply]
          split_ifs <;> omega, rfl⟩ }, rfl, rfl⟩
  · simp only [hnc, Nat.reduceEqDiff, ↓reduceIte, and_self, and_true]
    obtain ⟨hidx4, hidx_lt⟩ := ht89 (Or.inl hnc)
    refine hmk_simple 8 (20 + 12 * s.curLinkIdx) hnc
      ⟨by omega, by omega, fun hk1 hk2 => ?_, by omega, by omega, by omega⟩
      (fun _ hi => hidx_lt hi) (by omega) (by omega) (by omega)
    have := hidx_lt (by omega); omega
  · simp only [hnc, Nat.reduceEqDiff, ↓reduceIte, and_self, and_true]
    obtain ⟨hidx4, hidx_lt⟩ := ht89 (Or.inr hnc)
    refine hmk_simple 9 (26 + 12 * s.curLinkIdx) hnc
      ⟨by omega, by omega, fun hk1 hk2 => ?_, by omega, by omega, by omega⟩
      (fun _ hi => hidx_lt hi) (by omega) (by omega) (by omega)
    have := hidx_lt (by omega); omega
  · simp only [hnc, Nat.reduceEqDiff, ↓reduceIte, and_self, and_true]
    exact hmk_simple 10 82 hnc
      ⟨by decide, by decide, by omega, fun _ _ => Or.inl rfl, by omega, by omega⟩
      (by omega) (fun _ => by simp [setSlot]) (by omega) (by omega)
  · simp only [hnc, Nat.reduceEqDiff, ↓reduceIte, and_self, and_true]
    exact hmk_simple 11 95 hnc
      ⟨by decide, by decide, by omega, by omega, fun _ => rfl, by omega⟩
      (by omega) (by omega) (fun _ => by simp [setSlot]) (by omega)
  · simp only [hnc, Nat.reduceEqDiff, ↓reduceIte, and_self, and_true]
    exact hmk_simple 12 99 hnc
      ⟨by decide, by decide, by omega, by omega, by omega, fun _ _ => rfl⟩
      (by omega) (by omega) (by omega) (fun _ => by simp [setSlot])
  · simp only [hnc, Nat.reduceEqDiff, ↓reduceIte, and_self, and_true]
    have h82 : s.slots 82 = 1 := ht13 hnc
    exact hmk_simple 13 84 hnc
      ⟨by decide, by decide, by omega, fun _ _ => Or.inr h82, by omega, by omega⟩
      (by omega) (fun _ => by simpa [setSlot, Function.update_apply] using h82) (by omega) (by omega)

private theorem spqrFinishVal_preserves {topEnd p1 val : Nat} {s : SpqrMState}
    (h : SpqrMInv topEnd s) (herr : s.err = 0) (hm0 : s.mode ≠ 0)
    (hp1 : p1 = s.pos + 1) (hlt : s.pos < s.curEnd) :
    let s' := spqrFinishVal topEnd p1 val s
    SpqrMInv topEnd s' ∧ p1 ≤ s'.pos ∧ s'.msgDepth ≤ s.msgDepth + 1 := by
  have hm_le8 : s.mode ≤ 8 := h.mt_ok.1
  have hp1_le : p1 ≤ s.curEnd := by omega
  have hce := spqrMInv_curEnd_le h
  have hs0_inv : SpqrMInv topEnd { s with pos := p1, acc := 0, shift := 0, mode := 0 } :=
    spqrMInv_reset h herr hp1_le (validModeTarget_zero rfl)
  dsimp only; unfold spqrFinishVal
  rcases (show s.mode = 1 ∨ s.mode = 2 ∨ s.mode = 3 ∨ s.mode = 4 ∨ s.mode = 5 ∨
      s.mode = 6 ∨ s.mode = 7 ∨ s.mode = 8 by omega) with
    hm | hm | hm | hm | hm | hm | hm | hm
  · simp only [hm, ↓reduceIte]; exact ⟨hs0_inv, le_rfl, by omega⟩
  · simp only [hm, Nat.reduceEqDiff, ↓reduceIte]
    by_cases hrem : s.curEnd - p1 < val
    · rw [ite_eq_left hrem]; exact ⟨spqrMFail_inv hs0_inv, by dsimp only [spqrMFail]; omega, Nat.zero_le _⟩
    · rw [ite_eq_right hrem]
      exact ⟨spqrMInv_reset h herr (by omega) (validModeTarget_zero rfl), by dsimp only; omega, by dsimp only; omega⟩
  · simp only [hm, Nat.reduceEqDiff, ↓reduceIte]
    by_cases hrem : s.curEnd - p1 < val
    · rw [ite_eq_left hrem]; exact ⟨spqrMFail_inv hs0_inv, by dsimp only [spqrMFail]; omega, Nat.zero_le _⟩
    · rw [ite_eq_right hrem]
      obtain ⟨hi, hp, hd⟩ := spqrEnterSub_preserves h herr hm hp1 hlt hrem
      exact ⟨hi, by omega, by omega⟩
  · simp only [hm, Nat.reduceEqDiff, ↓reduceIte]
    have hm4 := h.mt_ok.2.2.2.1 hm; have h19 : s.slots 19 ≤ 4 := h.link_cnt.1
    exact ⟨setSlot_preserve_inv h herr le_rfl hp1_le s.target (val % 2 ^ 32)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), le_rfl, by omega⟩
  · simp only [hm, Nat.reduceEqDiff, ↓reduceIte]
    have hm5 := h.mt_ok.2.2.2.2.1 hm
    exact ⟨setSlot_preserve_inv h herr le_rfl hp1_le s.target val
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), le_rfl, by omega⟩
  · simp only [hm, Nat.reduceEqDiff, ↓reduceIte]
    obtain ⟨ht103, h99⟩ := h.mt_ok.2.2.2.2.2.1 hm
    exact ⟨setSlot_preserve_inv h herr le_rfl hp1_le s.target (if val = 0 then 0 else 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), le_rfl, by omega⟩
  · simp only [hm, Nat.reduceEqDiff, ↓reduceIte]
    by_cases hrem : s.curEnd - p1 < val
    · rw [ite_eq_left hrem]; exact ⟨spqrMFail_inv hs0_inv, by dsimp only [spqrMFail]; omega, Nat.zero_le _⟩
    · rw [ite_eq_right hrem]
      have hm7 := h.mt_ok.2.2.2.2.2.2.1 hm; have h19 : s.slots 19 ≤ 4 := h.link_cnt.1
      have h1 := setSlot_preserve_inv h herr le_rfl hp1_le s.target p1
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have h2 := setSlot_preserve_inv h1 herr (p1 := p1) (pos' := p1 + val)
        (Nat.le_add_right _ _) (by dsimp only; omega) (s.target + 1) val
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by dsimp only [setSlot]; rw [Function.update_of_ne (by omega)]; omega)
        (by dsimp only [setSlot]; rw [Function.update_of_ne (by omega)]; omega)
        (by dsimp only [setSlot]; rw [Function.update_of_ne (by omega)]; omega)
        (by dsimp only [setSlot]; rw [Function.update_of_ne (by omega)]; omega)
      exact ⟨h2, by dsimp only; omega, by dsimp only; omega⟩
  · simp only [hm, Nat.reduceEqDiff, ↓reduceIte]
    by_cases hrem : s.curEnd - p1 < val
    · rw [ite_eq_left hrem]; exact ⟨spqrMFail_inv hs0_inv, by dsimp only [spqrMFail]; omega, Nat.zero_le _⟩
    · rw [ite_eq_right hrem]
      have hm8 := h.mt_ok.2.2.2.2.2.2.2 hm
      have hbase : SpqrMInv topEnd { s with pos := p1 + val, acc := 0, shift := 0, mode := 0 } :=
        spqrMInv_reset h herr (by omega) (validModeTarget_zero rfl)
      by_cases ht0 : s.target = 0
      · rw [ite_eq_left ht0]; have h95 : s.slots 95 = 1 := by omega
        exact ⟨{ hbase with enc_zero := fun hz => absurd (hz.symm.trans h95) (by decide) },
          by dsimp only; omega, by dsimp only; omega⟩
      · rw [ite_eq_right ht0]
        by_cases ht1 : s.target = 1
        · rw [ite_eq_left ht1]; have h95 : s.slots 95 = 1 := by omega
          exact ⟨{ hbase with enc_zero := fun hz => absurd (hz.symm.trans h95) (by decide) },
            by dsimp only; omega, by dsimp only; omega⟩
        · rw [ite_eq_right ht1]; have h99 : s.slots 99 = 1 := by omega
          exact ⟨{ hbase with dec_zero := fun hz => absurd (hz.symm.trans h99) (by decide) },
            by dsimp only; omega, by dsimp only; omega⟩

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
private theorem spqrDispatchSchema_preserves {topEnd p1 tag wt : Nat} {s : SpqrMState}
    (h : SpqrMInv topEnd s) (herr : s.err = 0) (hgrp0 : s.grpDepth = 0)
    (hp1 : p1 = s.pos + 1) (hlt : s.pos < s.curEnd)
    (htag1 : 1 ≤ tag) (htag29 : tag < 2 ^ 29) :
    let s0 : SpqrMState := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
    let s' := spqrDispatchSchema topEnd p1 tag wt s0
    SpqrMInv topEnd s' ∧ p1 ≤ s'.pos ∧ s'.msgDepth ≤ s.msgDepth := by
  obtain ⟨hctx_le, _⟩ := h.ctx_ok herr
  have hce := spqrMInv_curEnd_le h; have hp1_le : p1 ≤ s.curEnd := by omega
  set s0 : SpqrMState := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  have hs0_inv : SpqrMInv topEnd s0 := spqrMInv_reset h herr hp1_le (validModeTarget_zero rfl)
  have hfail : SpqrMInv topEnd (spqrMFail topEnd s0) ∧
      p1 ≤ (spqrMFail topEnd s0).pos ∧ (spqrMFail topEnd s0).msgDepth ≤ s.msgDepth :=
    ⟨spqrMFail_inv hs0_inv, by dsimp only [spqrMFail]; omega, Nat.zero_le _⟩
  have hskip : SpqrMInv topEnd
      (if wt = 4 then spqrMFail topEnd s0
       else if s0.msgDepth + s0.grpDepth = 100 then spqrMFail topEnd s0
       else spqrSkipNonEnd topEnd p1 tag wt s0) ∧
      p1 ≤ (if wt = 4 then spqrMFail topEnd s0
            else if s0.msgDepth + s0.grpDepth = 100 then spqrMFail topEnd s0
            else spqrSkipNonEnd topEnd p1 tag wt s0).pos ∧
      (if wt = 4 then spqrMFail topEnd s0
       else if s0.msgDepth + s0.grpDepth = 100 then spqrMFail topEnd s0
       else spqrSkipNonEnd topEnd p1 tag wt s0).msgDepth ≤ s.msgDepth := by
    by_cases hw4 : wt = 4
    · rw [ite_eq_left hw4]; exact hfail
    · rw [ite_eq_right hw4]
      by_cases hd100 : s0.msgDepth + s0.grpDepth = 100
      · rw [ite_eq_left hd100]; exact hfail
      · rw [ite_eq_right hd100]
        exact spqrSkipNonEnd_preserves h herr hp1 hlt htag1 htag29 hw4
          (by have := h.depth_le; dsimp only [s0] at hd100; omega)
  have hmt_tac : ∀ {c m tgt : Nat},
      ValidModeTarget { s0 with ctx := c, mode := m, target := tgt } → s.ctx = c →
      SpqrMInv topEnd { s0 with ctx := c, mode := m, target := tgt } ∧
      p1 ≤ ({ s0 with ctx := c, mode := m, target := tgt } : SpqrMState).pos ∧
      ({ s0 with ctx := c, mode := m, target := tgt } : SpqrMState).msgDepth ≤ s.msgDepth :=
    fun {c m tgt} hmt hc =>
      ⟨{ hs0_inv with
         tiers_ok := by dsimp only [s0]; rw [← hc]; exact h.tiers_ok,
         ctx_ok := fun he => by dsimp only [s0]; rw [← hc]; exact h.ctx_ok he,
         fail_state := no_err_of_zero herr,
         mt_ok := hmt,
         link_cnt := ⟨h.link_cnt.1, h.link_cnt.2.1,
           fun hcx hi => h.link_cnt.2.2.1 (by dsimp only at hcx; omega) hi, h.link_cnt.2.2.2⟩,
         v1_flags := ⟨h.v1_flags.1, h.v1_flags.2.1, h.v1_flags.2.2.1,
           fun hcx => h.v1_flags.2.2.2.1 (by dsimp only at hcx; omega),
           fun hcx => h.v1_flags.2.2.2.2.1 (by dsimp only at hcx; omega),
           fun hcx => h.v1_flags.2.2.2.2.2 (by dsimp only at hcx; omega)⟩ },
       le_rfl, le_rfl⟩
  have hctx_simp : ∀ c, s.ctx = c → s0.ctx = c := fun _ hc => hc
  by_cases hc3 : s.ctx = 3
  · simp only [spqrDispatchSchema, hctx_simp 3 hc3, Nat.reduceEqDiff, ↓reduceIte]
    by_cases ht11 : 1 ≤ tag ∧ tag ≤ 11
    · rw [ite_eq_left ht11]
      by_cases hw2 : wt = 2
      · rw [ite_eq_left hw2]
        exact ⟨{ hs0_inv with
            tiers_ok := by rw [← hc3]; exact h.tiers_ok,
            ctx_ok := fun he => by rw [← hc3]; exact h.ctx_ok he,
            fail_state := no_err_of_zero herr,
            mt_ok := by
              simp +zetaDelta only [ValidModeTarget, ValidParent, ctxTier, s0, hgrp0,
                Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, ne_eq, not_false_eq_true,
                eq_self, le_refl, implies_true, false_implies, true_implies,
                and_self, and_true, true_and, false_and, and_false,
                or_self, false_or, or_false, true_or, or_true]; omega,
            link_cnt := ⟨h.link_cnt.1, h.link_cnt.2.1,
              fun hcx hi => h.link_cnt.2.2.1 (by dsimp only at hcx; omega) hi, h.link_cnt.2.2.2⟩,
            var_tag := ⟨h.var_tag.1, ht11.2⟩,
            v1_flags := ⟨h.v1_flags.1, h.v1_flags.2.1, h.v1_flags.2.2.1,
              fun hcx => h.v1_flags.2.2.2.1 (by dsimp only at hcx; omega),
              fun hcx => h.v1_flags.2.2.2.2.1 (by dsimp only at hcx; omega),
              fun hcx => h.v1_flags.2.2.2.2.2 (by dsimp only at hcx; omega)⟩ }, le_rfl, le_rfl⟩
      · rw [ite_eq_right hw2]; exact hfail
    · rw [ite_eq_right ht11]; exact hskip
  have hi4 := h.link_cnt.2.1
  have hlink_ctx := h.link_cnt.2.2.1
  have hv82 := h.v1_flags.2.2.2.1
  have hv95 := h.v1_flags.2.2.2.2.1
  have hv99 := h.v1_flags.2.2.2.2.2
  rcases (show s.ctx = 0 ∨ s.ctx = 1 ∨ s.ctx = 2 ∨ s.ctx = 4 ∨ s.ctx = 5 ∨
      s.ctx = 6 ∨ s.ctx = 7 ∨ s.ctx = 8 ∨ s.ctx = 9 ∨ s.ctx = 10 ∨ s.ctx = 11 ∨
      s.ctx = 12 ∨ s.ctx = 13 by omega) with
    hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
  all_goals
    simp only [spqrDispatchSchema, hctx_simp _ hc, Nat.reduceEqDiff, ↓reduceIte]
    try (have hl : s.curLinkIdx < 4 → s.curLinkIdx + 1 ≤ s.slots 19 := by first | exact hlink_ctx (Or.inl hc) | exact hlink_ctx (Or.inr (Or.inl hc)) | exact hlink_ctx (Or.inr (Or.inr hc)))
    try (have h82 : s.slots 82 = 1 := by first | exact hv82 (Or.inl hc) | exact hv82 (Or.inr hc))
    try have h95 := hv95 hc
    try have h99 := hv99 hc
    iterate 9 (all_goals first
      | exact hskip
      | exact hfail
      | (refine hmt_tac ?_ hc;
         simp +zetaDelta only [ValidModeTarget, ValidParent, ctxTier, s0, hgrp0,
           Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, ne_eq, not_false_eq_true,
           eq_self, le_refl, implies_true, false_implies, true_implies,
           and_self, and_true, true_and, false_and, and_false,
           or_self, false_or, or_false, true_or, or_true];
         first | done | omega | exact ⟨hi4, by assumption⟩)
      | split
      | skip)

private theorem spqrFinishKey_preserves {topEnd p1 key : Nat} {s : SpqrMState}
    (h : SpqrMInv topEnd s) (herr : s.err = 0)
    (hp1 : p1 = s.pos + 1) (hlt : s.pos < s.curEnd) :
    let s' := spqrFinishKey topEnd p1 key s
    SpqrMInv topEnd s' ∧ p1 ≤ s'.pos ∧ s'.msgDepth ≤ s.msgDepth := by
  have hce := spqrMInv_curEnd_le h; have hp1_le : p1 ≤ s.curEnd := by omega
  set s0 : SpqrMState := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  have hs0_inv : SpqrMInv topEnd s0 := spqrMInv_reset h herr hp1_le (validModeTarget_zero rfl)
  dsimp only; unfold spqrFinishKey
  by_cases hk8 : key < 8
  · rw [ite_eq_left hk8]; exact ⟨spqrMFail_inv hs0_inv, by dsimp only [spqrMFail]; omega, Nat.zero_le _⟩
  · rw [ite_eq_right hk8]
    by_cases hk32 : 0 < (key >>> 32)
    · rw [ite_eq_left hk32]; exact ⟨spqrMFail_inv hs0_inv, by dsimp only [spqrMFail]; omega, Nat.zero_le _⟩
    · rw [ite_eq_right hk32]; dsimp only
      set wt := key &&& 7; set tag := key >>> 3
      have htag1 : 1 ≤ tag := by dsimp only [tag]; rw [Nat.shiftRight_eq_div_pow]; omega
      have htag29 : tag < 2 ^ 29 := by dsimp only [tag]; rw [Nat.shiftRight_eq_div_pow] at hk32 ⊢; omega
      by_cases hwt5 : 5 < wt
      · rw [ite_eq_left hwt5]; exact ⟨spqrMFail_inv hs0_inv, by dsimp only [spqrMFail]; omega, Nat.zero_le _⟩
      · rw [ite_eq_right hwt5]
        by_cases hgrp0 : s0.grpDepth = 0
        · rw [ite_eq_left hgrp0]; exact spqrDispatchSchema_preserves h herr hgrp0 hp1 hlt htag1 htag29
        · rw [ite_eq_right hgrp0]
          by_cases hw4 : wt = 4
          · rw [ite_eq_left hw4]
            by_cases hmatch : tag = s0.grpStk.headD 0
            · rw [ite_eq_left hmatch]
              cases hgs : s.grpStk with
              | nil => have := h.grp_len; rw [hgs] at this; exact absurd this.symm hgrp0
              | cons g rest =>
                exact ⟨{ hs0_inv with
                  depth_le := by have := h.depth_le; dsimp only [s0]; omega,
                  grp_len := by have := h.grp_len; rw [hgs] at this; dsimp only [List.tail_cons]; simp only [List.length_cons] at this; omega,
                  grp_tags := fun g' hg' => by
                    dsimp only [List.tail_cons] at hg'
                    exact h.grp_tags g' (by rw [hgs]; exact List.mem_cons_of_mem g hg'),
                  mt_ok := validModeTarget_zero rfl }, le_rfl, le_rfl⟩
            · rw [ite_eq_right hmatch]; exact ⟨spqrMFail_inv hs0_inv, by dsimp only [spqrMFail]; omega, Nat.zero_le _⟩
          · rw [ite_eq_right hw4]
            by_cases hd100 : s0.msgDepth + s0.grpDepth = 100
            · rw [ite_eq_left hd100]; exact ⟨spqrMFail_inv hs0_inv, by dsimp only [spqrMFail]; omega, Nat.zero_le _⟩
            · rw [ite_eq_right hd100]
              exact spqrSkipNonEnd_preserves h herr hp1 hlt htag1 htag29 hw4
                (by have := h.depth_le; dsimp only [s0] at hd100; omega)

/-- Active step of `spqrMStep` preserves `SpqrMInv` and strictly decreases `spqrMMeasure`. -/
theorem spqrMStep_preserves (bs : Bytes) {topEnd : Nat} {s : SpqrMState}
    (h : SpqrMInv topEnd s) (hact : s.pos < s.curEnd ∨ 0 < s.msgDepth) :
    SpqrMInv topEnd (spqrMStep bs topEnd s) ∧
    spqrMMeasure topEnd (spqrMStep bs topEnd s) < spqrMMeasure topEnd s := by
  have herr : s.err = 0 := by
    by_cases he0 : s.err = 0
    · exact he0
    · have he1 : s.err = 1 := by have := h.err_le; omega
      obtain ⟨hp, hc, hd, _⟩ := h.fail_state he1
      omega
  have hce := spqrMInv_curEnd_le h
  obtain ⟨vi, hvi9, hsh_vi, hvi0_acc⟩ := h.shift_ok
  unfold spqrMStep
  by_cases hlt : s.pos < s.curEnd
  · rw [ite_eq_left hlt]
    dsimp only
    set b := (bs.getD s.pos 0#8).toNat
    set p1 := s.pos + 1
    have hb256 : b < 256 := (bs.getD s.pos 0#8).isLt
    by_cases hb128 : b < 128
    · rw [ite_eq_left hb128]
      by_cases hs0 : s.shift = 0
      · rw [ite_eq_left hs0]
        by_cases hm0 : s.mode = 0
        · rw [ite_eq_left hm0]
          obtain ⟨hi, hp, hd⟩ := spqrFinishKey_preserves (p1 := p1) h herr rfl hlt (key := b)
          exact ⟨hi, by unfold spqrMMeasure; omega⟩
        · rw [ite_eq_right hm0]
          obtain ⟨hi, hp, hd⟩ := spqrFinishVal_preserves (p1 := p1) h herr hm0 rfl hlt (val := b)
          exact ⟨hi, by unfold spqrMMeasure; omega⟩
      · rw [ite_eq_right hs0]
        by_cases hovf : s.shift = 63 ∧ 1 < b
        · rw [ite_eq_left hovf]
          exact ⟨spqrMFail_inv h, by unfold spqrMMeasure spqrMFail; dsimp only; omega⟩
        · rw [ite_eq_right hovf]
          by_cases hm0 : s.mode = 0
          · rw [ite_eq_left hm0]
            obtain ⟨hi, hp, hd⟩ := spqrFinishKey_preserves (p1 := p1) h herr rfl hlt
              (key := s.acc ||| (b <<< s.shift))
            exact ⟨hi, by unfold spqrMMeasure; omega⟩
          · rw [ite_eq_right hm0]
            obtain ⟨hi, hp, hd⟩ := spqrFinishVal_preserves (p1 := p1) h herr hm0 rfl hlt
              (val := s.acc ||| (b <<< s.shift))
            exact ⟨hi, by unfold spqrMMeasure; omega⟩
    · rw [ite_eq_right hb128]
      by_cases hs63 : s.shift = 63
      · rw [ite_eq_left hs63]
        exact ⟨spqrMFail_inv h, by unfold spqrMMeasure spqrMFail; dsimp only; omega⟩
      · rw [ite_eq_right hs63]
        have hvi_lt9 : vi < 9 := by omega
        have h7f : b &&& 127 < 128 := by
          rw [show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
          exact Nat.mod_lt _ (by decide)
        have hchunk_lt : ((b &&& 127) <<< s.shift) < 2 ^ 64 := by
          rw [hsh_vi, Nat.shiftLeft_eq]
          calc (b &&& 127) * 2 ^ (7 * vi)
              < 2 ^ 7 * 2 ^ (7 * 8) :=
                Nat.mul_lt_mul_of_lt_of_le h7f
                  (Nat.pow_le_pow_right (by norm_num) (by omega)) (by norm_num)
            _ < 2 ^ 64 := by norm_num
        refine ⟨{
          pos_le := by dsimp only; omega,
          ends_ord := h.ends_ord, tiers_ok := h.tiers_ok, err_le := h.err_le,
          ctx_ok := h.ctx_ok, fail_state := no_err_of_zero herr, depth_le := h.depth_le,
          grp_len := h.grp_len, grp_tags := h.grp_tags,
          shift_ok := ⟨vi + 1, by omega, by dsimp only; omega, fun h0 => by omega⟩,
          acc_lt := Nat.or_lt_two_pow h.acc_lt hchunk_lt,
          mt_ok := h.mt_ok, link_cnt := h.link_cnt, var_tag := h.var_tag, v1_flags := h.v1_flags,
          uc_zero := h.uc_zero, enc_zero := h.enc_zero, dec_zero := h.dec_zero },
          by unfold spqrMMeasure; dsimp only; omega⟩
  · rw [ite_eq_right hlt]
    have hpos_eq : s.pos = s.curEnd := by have := h.pos_le; omega
    have hd_pos : 0 < s.msgDepth := by omega
    by_cases hok : s.shift = 0 ∧ s.mode = 0 ∧ s.grpDepth = 0
    · rw [ite_eq_left hok]
      obtain ⟨d', hd_eq⟩ : ∃ d', s.msgDepth = d' + 1 := ⟨s.msgDepth - 1, by omega⟩
      cases hms : s.msgStk with
      | nil =>
        have ht := h.tiers_ok; rw [hd_eq, hms] at ht; nomatch ht
      | cons hd tl =>
        rcases hd with ⟨pCtx, pEnd⟩
        have hord := h.ends_ord; rw [hms] at hord
        obtain ⟨hce_pEnd, hpCtx13, hord_tl⟩ := hord
        have hpEnd_le : pEnd ≤ topEnd := orderedEnds_le_top hord_tl
        have htier := h.tiers_ok; rw [hd_eq, hms] at htier
        obtain ⟨hpCtx_tier, hvpar, htier_tl⟩ := htier
        dsimp only [List.headD_cons, List.tail_cons]
        rw [ite_eq_left hpEnd_le]
        refine ⟨{
          pos_le := by dsimp only; omega
          ends_ord := hord_tl
          tiers_ok := by rw [show s.msgDepth - 1 = d' by omega]; exact htier_tl
          err_le := h.err_le
          ctx_ok := fun _ => ⟨hpCtx13, by rw [show s.msgDepth - 1 = d' by omega]; exact hpCtx_tier⟩
          fail_state := no_err_of_zero herr
          depth_le := by dsimp only; have := h.depth_le; omega
          grp_len := h.grp_len
          grp_tags := h.grp_tags
          shift_ok := h.shift_ok
          acc_lt := h.acc_lt
          mt_ok := by
            unfold ValidModeTarget; dsimp only; rw [hok.2.1]; omega
          link_cnt := ⟨h.link_cnt.1, h.link_cnt.2.1,
            fun hc hi => by
              rcases hc with hc6 | hc8 | hc9
              · rcases hvpar.2.1 hc6 with hs8 | hs9
                · exact h.link_cnt.2.2.1 (Or.inr (Or.inl hs8)) hi
                · exact h.link_cnt.2.2.1 (Or.inr (Or.inr hs9)) hi
              · exact absurd hc8 hvpar.2.2.2.1
              · exact absurd hc9 hvpar.2.2.2.2.1,
            h.link_cnt.2.2.2⟩
          var_tag := h.var_tag
          v1_flags := ⟨h.v1_flags.1, h.v1_flags.2.1, h.v1_flags.2.2.1,
            fun hc => by
              rcases hc with hc10 | hc13
              · exact h.v1_flags.2.2.2.1 (Or.inr (hvpar.2.2.1 hc10))
              · exact absurd hc13 hvpar.2.2.2.2.2.2.2,
            fun hc => absurd hc hvpar.2.2.2.2.2.1,
            fun hc => absurd hc hvpar.2.2.2.2.2.2.1⟩
          uc_zero := h.uc_zero
          enc_zero := h.enc_zero
          dec_zero := h.dec_zero },
          by unfold spqrMMeasure; dsimp only; omega⟩
    · rw [ite_eq_right hok]
      exact ⟨spqrMFail_inv h, by unfold spqrMMeasure spqrMFail; dsimp only; omega⟩

/-- `spqrMRunAux` with fuel `≥ spqrMMeasure topEnd s` reaches an inactive state (`pos = curEnd` and
`msgDepth = 0`) and is independent of excess fuel. -/
theorem spqrMRunAux_fuel_irrel (bs : Bytes) (topEnd : Nat) :
    ∀ (f1 f2 : Nat) (s : SpqrMState),
      SpqrMInv topEnd s →
      spqrMMeasure topEnd s ≤ f1 → spqrMMeasure topEnd s ≤ f2 →
      spqrMRunAux bs topEnd f1 s = spqrMRunAux bs topEnd f2 s ∧
      SpqrMInv topEnd (spqrMRunAux bs topEnd f1 s) ∧
      ¬ ((spqrMRunAux bs topEnd f1 s).pos < (spqrMRunAux bs topEnd f1 s).curEnd ∨
         0 < (spqrMRunAux bs topEnd f1 s).msgDepth)
  | 0, f2, s, hinv, hf1, _ => by
    have hm0 : spqrMMeasure topEnd s = 0 := by omega
    have hnact : ¬ (s.pos < s.curEnd ∨ 0 < s.msgDepth) := by
      have hce := spqrMInv_curEnd_le hinv
      unfold spqrMMeasure at hm0; omega
    cases f2 with
    | zero => exact ⟨rfl, hinv, hnact⟩
    | succ k => simp [spqrMRunAux, hnact, hinv]
  | f1 + 1, 0, s, hinv, _, hf2 => by
    have hm0 : spqrMMeasure topEnd s = 0 := by omega
    have hnact : ¬ (s.pos < s.curEnd ∨ 0 < s.msgDepth) := by
      have hce := spqrMInv_curEnd_le hinv
      unfold spqrMMeasure at hm0; omega
    simp [spqrMRunAux, hnact, hinv]
  | f1 + 1, f2 + 1, s, hinv, hf1, hf2 => by
    simp only [spqrMRunAux]
    by_cases hact : s.pos < s.curEnd ∨ 0 < s.msgDepth
    · rw [ite_eq_left hact, ite_eq_left hact]
      obtain ⟨hinv', hlt⟩ := spqrMStep_preserves bs hinv hact
      exact spqrMRunAux_fuel_irrel bs topEnd f1 f2 (spqrMStep bs topEnd s) hinv'
        (by omega) (by omega)
    · rw [ite_eq_right hact, ite_eq_right hact]
      exact ⟨rfl, hinv, hact⟩

/-- Canonical fuel-exact run of `spqrMStep` from any `SpqrMInv` state. -/
@[expose] def spqrMRun (bs : Bytes) (topEnd : Nat) (s : SpqrMState) : SpqrMState :=
  spqrMRunAux bs topEnd (spqrMMeasure topEnd s) s

theorem spqrMRun_eq_aux (bs : Bytes) {topEnd f : Nat} {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (hf : spqrMMeasure topEnd s ≤ f) :
    spqrMRun bs topEnd s = spqrMRunAux bs topEnd f s :=
  (spqrMRunAux_fuel_irrel bs topEnd (spqrMMeasure topEnd s) f s hinv le_rfl hf).1

theorem spqrMRun_step (bs : Bytes) {topEnd : Nat} {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (hact : s.pos < s.curEnd ∨ 0 < s.msgDepth) :
    spqrMRun bs topEnd (spqrMStep bs topEnd s) = spqrMRun bs topEnd s := by
  obtain ⟨hinv', hlt⟩ := spqrMStep_preserves bs hinv hact
  obtain ⟨m, hm⟩ : ∃ m, spqrMMeasure topEnd s = m + 1 := ⟨spqrMMeasure topEnd s - 1, by omega⟩
  unfold spqrMRun
  conv_rhs => rw [hm, spqrMRunAux, ite_eq_left hact]
  exact (spqrMRunAux_fuel_irrel bs topEnd _ m _ hinv' le_rfl (by omega)).1

theorem spqrMRun_done (bs : Bytes) {topEnd : Nat} {s : SpqrMState}
    (_hinv : SpqrMInv topEnd s) (hnact : ¬ (s.pos < s.curEnd ∨ 0 < s.msgDepth)) :
    spqrMRun bs topEnd s = s := by
  unfold spqrMRun
  cases spqrMMeasure topEnd s with
  | zero => rfl
  | succ m => simp [spqrMRunAux, hnact]

/-- Pop up to `k` finished submessage frames (`pos = curEnd ∧ 0 < msgDepth`). -/
@[expose] def spqrPopAll (bs : Bytes) (topEnd : Nat) : Nat → SpqrMState → SpqrMState
  | 0, s => s
  | k + 1, s =>
    if ¬ s.pos < s.curEnd ∧ 0 < s.msgDepth then
      spqrPopAll bs topEnd k (spqrMStep bs topEnd s)
    else s

theorem spqrPopAll_preserves (bs : Bytes) {topEnd : Nat} :
    ∀ (k : Nat) {s : SpqrMState} (_hinv : SpqrMInv topEnd s),
      SpqrMInv topEnd (spqrPopAll bs topEnd k s) ∧
      spqrMMeasure topEnd (spqrPopAll bs topEnd k s) ≤ spqrMMeasure topEnd s ∧
      spqrMRun bs topEnd (spqrPopAll bs topEnd k s) = spqrMRun bs topEnd s ∧
      (s.msgDepth ≤ k →
        (spqrPopAll bs topEnd k s).pos = (spqrPopAll bs topEnd k s).curEnd →
        (spqrPopAll bs topEnd k s).msgDepth = 0)
  | 0, s, hinv =>
    ⟨hinv, le_rfl, rfl, fun hd _ => by simp only [spqrPopAll]; omega⟩
  | k + 1, s, hinv => by
    simp only [spqrPopAll]
    by_cases hp : ¬ s.pos < s.curEnd ∧ 0 < s.msgDepth
    · rw [ite_eq_left hp]
      have hact : s.pos < s.curEnd ∨ 0 < s.msgDepth := Or.inr hp.2
      obtain ⟨hinv1, hlt1⟩ := spqrMStep_preserves bs hinv hact
      have hstep_depth : (spqrMStep bs topEnd s).msgDepth ≤ s.msgDepth - 1 := by
        unfold spqrMStep
        rw [ite_eq_right hp.1]
        split_ifs <;> dsimp only [spqrMFail] <;> omega
      obtain ⟨hinv2, hle2, hrun2, hdone2⟩ := spqrPopAll_preserves bs k hinv1
      exact ⟨hinv2, le_trans hle2 (le_of_lt hlt1),
        hrun2.trans (spqrMRun_step bs hinv hact),
        fun hd heq => hdone2 (by omega) heq⟩
    · rw [ite_eq_right hp]
      have hce := hinv.pos_le
      exact ⟨hinv, le_rfl, rfl, fun _ heq => by omega⟩

/-- One RAM loop-body macro-step: consumes 1 byte (fusing a 2nd byte when a key transitions to
`s1.mode ≠ 0` with `s1.pos < s1.curEnd`), then pops all `≤ 4` finished submessage frames. -/
@[expose] def spqrMacroStep (bs : Bytes) (topEnd : Nat) (s : SpqrMState) : SpqrMState :=
  let s1 := spqrMStep bs topEnd s
  let sMid :=
    if s.mode = 0 ∧ s1.mode ≠ 0 ∧ s1.pos < s1.curEnd then
      spqrMStep bs topEnd s1
    else s1
  spqrPopAll bs topEnd 4 sMid

theorem spqrMacroStep_preserves (bs : Bytes) {topEnd : Nat} {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (hlt : s.pos < s.curEnd) :
    let s' := spqrMacroStep bs topEnd s
    SpqrMInv topEnd s' ∧
    spqrMMeasure topEnd s' < spqrMMeasure topEnd s ∧
    spqrMRun bs topEnd s' = spqrMRun bs topEnd s ∧
    (s'.pos = s'.curEnd → s'.msgDepth = 0) := by
  dsimp only [spqrMacroStep]
  obtain ⟨hinv1, hlt1⟩ := spqrMStep_preserves bs hinv (Or.inl hlt)
  have hr1 := spqrMRun_step bs hinv (Or.inl hlt)
  by_cases hf : s.mode = 0 ∧ (spqrMStep bs topEnd s).mode ≠ 0 ∧
      (spqrMStep bs topEnd s).pos < (spqrMStep bs topEnd s).curEnd
  · rw [ite_eq_left hf]
    obtain ⟨hinv2, hlt2⟩ := spqrMStep_preserves bs hinv1 (Or.inl hf.2.2)
    have hr2 := spqrMRun_step bs hinv1 (Or.inl hf.2.2)
    obtain ⟨hinvP, hleP, hrunP, hdoneP⟩ := spqrPopAll_preserves bs 4 hinv2
    exact ⟨hinvP, lt_of_le_of_lt hleP (lt_trans hlt2 hlt1),
      hrunP.trans (hr2.trans hr1), hdoneP (spqrMInv_msgDepth_le hinv2)⟩
  · rw [ite_eq_right hf]
    obtain ⟨hinvP, hleP, hrunP, hdoneP⟩ := spqrPopAll_preserves bs 4 hinv1
    exact ⟨hinvP, lt_of_le_of_lt hleP hlt1,
      hrunP.trans hr1, hdoneP (spqrMInv_msgDepth_le hinv1)⟩

/-- Remaining `spqrMacroStep` iterations from a normalized `SpqrMInv` state. -/
@[expose] def spqrMacroRem (bs : Bytes) (topEnd : Nat) (s : SpqrMState) : Nat :=
  if h : s.pos < s.curEnd ∧ spqrMMeasure topEnd (spqrMacroStep bs topEnd s) < spqrMMeasure topEnd s then
    have _ := h.2
    spqrMacroRem bs topEnd (spqrMacroStep bs topEnd s) + 1
  else 0
termination_by spqrMMeasure topEnd s
decreasing_by exact h.2

theorem spqrMacroRem_done (bs : Bytes) {topEnd : Nat} {s : SpqrMState}
    (h : ¬ s.pos < s.curEnd) : spqrMacroRem bs topEnd s = 0 := by
  rw [spqrMacroRem]; simp [h]

theorem spqrMacroRem_step (bs : Bytes) {topEnd : Nat} {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (hlt : s.pos < s.curEnd) :
    spqrMacroRem bs topEnd s = spqrMacroRem bs topEnd (spqrMacroStep bs topEnd s) + 1 := by
  have hm := (spqrMacroStep_preserves bs hinv hlt).2.1
  conv_lhs => rw [spqrMacroRem]
  simp [hlt, hm]

/-- `n`-step iterate of `spqrMacroStep`. -/
@[expose] def spqrMacroIter (bs : Bytes) (topEnd : Nat) : Nat → SpqrMState → SpqrMState
  | 0, s => s
  | n + 1, s => spqrMacroIter bs topEnd n (spqrMacroStep bs topEnd s)

theorem spqrMacroIter_succ_right (bs : Bytes) (topEnd : Nat) :
    ∀ (n : Nat) (s : SpqrMState),
      spqrMacroIter bs topEnd (n + 1) s = spqrMacroStep bs topEnd (spqrMacroIter bs topEnd n s)
  | 0, _ => rfl
  | n + 1, s => spqrMacroIter_succ_right bs topEnd n (spqrMacroStep bs topEnd s)

theorem spqrMacroIter_spec (bs : Bytes) {topEnd : Nat}
    (n : Nat) {s : SpqrMState} (hinv : SpqrMInv topEnd s)
    (hnorm : s.pos = s.curEnd → s.msgDepth = 0)
    (hn : n ≤ spqrMacroRem bs topEnd s) :
    let sn := spqrMacroIter bs topEnd n s
    SpqrMInv topEnd sn ∧
    (sn.pos = sn.curEnd → sn.msgDepth = 0) ∧
    spqrMRun bs topEnd sn = spqrMRun bs topEnd s ∧
    spqrMacroRem bs topEnd sn = spqrMacroRem bs topEnd s - n ∧
    (n < spqrMacroRem bs topEnd s → sn.pos < sn.curEnd) := by
  induction n generalizing s with
  | zero =>
    exact ⟨hinv, hnorm, rfl, by simp [spqrMacroIter], fun hn0 =>
      Classical.byContradiction fun hnl => by
        dsimp only [spqrMacroIter] at hnl
        rw [spqrMacroRem_done bs hnl] at hn0; omega⟩
  | succ k ih =>
    have hlt : s.pos < s.curEnd :=
      Classical.byContradiction fun hnl => by rw [spqrMacroRem_done bs hnl] at hn; omega
    rw [spqrMacroRem_step bs hinv hlt] at hn
    obtain ⟨hinv1, _, hrun1, hnorm1⟩ := spqrMacroStep_preserves bs hinv hlt
    obtain ⟨hinvN, hnormN, hrunN, hremN, hltN⟩ := ih hinv1 hnorm1 (by omega)
    refine ⟨hinvN, hnormN, hrunN.trans hrun1, ?_, fun hn' => ?_⟩
    · rw [spqrMacroIter, hremN, spqrMacroRem_step bs hinv hlt]; omega
    · rw [spqrMacroRem_step bs hinv hlt] at hn'
      exact hltN (by omega)

theorem spqrMacroIter_measure_strict {bs : Bytes} {topEnd : Nat}
    {i j : Nat} {s : SpqrMState} (hinv : SpqrMInv topEnd s)
    (hnorm : s.pos = s.curEnd → s.msgDepth = 0)
    (hij : i < j) (hj : j ≤ spqrMacroRem bs topEnd s) :
    spqrMMeasure topEnd (spqrMacroIter bs topEnd j s) <
      spqrMMeasure topEnd (spqrMacroIter bs topEnd i s) := by
  induction j, hij using Nat.le_induction with
  | base =>
    rw [spqrMacroIter_succ_right]
    obtain ⟨hi_inv, _, _, _, hi_lt⟩ := spqrMacroIter_spec bs i hinv hnorm (by omega)
    exact (spqrMacroStep_preserves bs hi_inv (hi_lt hj)).2.1
  | succ m _ ihm =>
    rw [spqrMacroIter_succ_right]
    obtain ⟨hm_inv, _, _, _, hm_lt⟩ := spqrMacroIter_spec bs m hinv hnorm (by omega)
    exact lt_trans (spqrMacroStep_preserves bs hm_inv (hm_lt hj)).2.1 (ihm (by omega))

theorem spqrMacroIter_full_eq (bs : Bytes) :
    let K := spqrMacroRem bs bs.length (spqrMInit bs.length)
    spqrMacroIter bs bs.length K (spqrMInit bs.length) =
      spqrMRunAux bs bs.length (6 * bs.length) (spqrMInit bs.length) := by
  set s0 := spqrMInit bs.length
  set K := spqrMacroRem bs bs.length s0
  have hinv0 : SpqrMInv bs.length s0 := spqrMInit_inv bs.length
  have hnorm0 : s0.pos = s0.curEnd → s0.msgDepth = 0 := fun _ => rfl
  obtain ⟨hinvK, hnormK, hrunK, hremK, _⟩ :=
    spqrMacroIter_spec bs K hinv0 hnorm0 le_rfl
  set sK := spqrMacroIter bs bs.length K s0
  have hnlt : ¬ sK.pos < sK.curEnd := fun hlt => by
    have := spqrMacroRem_step bs hinvK hlt
    omega
  have heq_end : sK.pos = sK.curEnd := by have := hinvK.pos_le; omega
  have hd0 : sK.msgDepth = 0 := hnormK heq_end
  have hnact : ¬ (sK.pos < sK.curEnd ∨ 0 < sK.msgDepth) := by omega
  have hdone : spqrMRun bs bs.length sK = sK := spqrMRun_done bs hinvK hnact
  have hm0 : spqrMMeasure bs.length s0 ≤ 6 * bs.length := by
    simp [s0, spqrMInit, spqrMMeasure]
  exact hdone.symm.trans (hrunK.trans (spqrMRun_eq_aux bs hinv0 hm0))

private theorem spqrPopAll_lift {P : SpqrMState → Prop} (bs : Bytes) {topEnd : Nat}
    (hstep : ∀ {s : SpqrMState}, SpqrMInv topEnd s → P s → (s.pos < s.curEnd ∨ 0 < s.msgDepth) →
      P (spqrMStep bs topEnd s)) :
    ∀ (k : Nat) {s : SpqrMState}, SpqrMInv topEnd s → P s → P (spqrPopAll bs topEnd k s)
  | 0, _, _, hp => hp
  | k + 1, s, hinv, hp => by
    simp only [spqrPopAll]
    by_cases hpop : ¬ s.pos < s.curEnd ∧ 0 < s.msgDepth
    · rw [ite_eq_left hpop]
      exact spqrPopAll_lift bs hstep k (spqrMStep_preserves bs hinv (Or.inr hpop.2)).1
        (hstep hinv hp (Or.inr hpop.2))
    · rw [ite_eq_right hpop]; exact hp

private theorem spqrMacroStep_lift {P : SpqrMState → Prop} (bs : Bytes) {topEnd : Nat}
    (hstep : ∀ {s : SpqrMState}, SpqrMInv topEnd s → P s → (s.pos < s.curEnd ∨ 0 < s.msgDepth) →
      P (spqrMStep bs topEnd s))
    {s : SpqrMState} (hinv : SpqrMInv topEnd s) (hp : P s) (hlt : s.pos < s.curEnd) :
    P (spqrMacroStep bs topEnd s) := by
  dsimp only [spqrMacroStep]
  have hinv1 := (spqrMStep_preserves bs hinv (Or.inl hlt)).1
  have hp1 := hstep hinv hp (Or.inl hlt)
  by_cases hf : s.mode = 0 ∧ (spqrMStep bs topEnd s).mode ≠ 0 ∧
      (spqrMStep bs topEnd s).pos < (spqrMStep bs topEnd s).curEnd
  · rw [ite_eq_left hf]
    exact spqrPopAll_lift bs hstep 4 (spqrMStep_preserves bs hinv1 (Or.inl hf.2.2)).1
      (hstep hinv1 hp1 (Or.inl hf.2.2))
  · rw [ite_eq_right hf]; exact spqrPopAll_lift bs hstep 4 hinv1 hp1

private theorem spqrMacroIter_lift {P : SpqrMState → Prop} (bs : Bytes) {topEnd : Nat}
    (hm : ∀ {s : SpqrMState}, SpqrMInv topEnd s → P s → s.pos < s.curEnd → P (spqrMacroStep bs topEnd s)) :
    ∀ (n : Nat) {s : SpqrMState}, SpqrMInv topEnd s → P s → n ≤ spqrMacroRem bs topEnd s →
      P (spqrMacroIter bs topEnd n s)
  | 0, _, _, hp, _ => hp
  | n + 1, s, hinv, hp, hn => by
    have hlt : s.pos < s.curEnd :=
      Classical.byContradiction fun hnl => by rw [spqrMacroRem_done bs hnl] at hn; omega
    rw [spqrMacroRem_step bs hinv hlt] at hn
    exact spqrMacroIter_lift bs hm n (spqrMacroStep_preserves bs hinv hlt).1 (hm hinv hp hlt) (by omega)

private theorem spqrMStep_inv_elim {P : SpqrMState → Prop} (bs : Bytes) {topEnd : Nat} {s : SpqrMState}
    (hfail : P (spqrMFail topEnd s))
    (hkey : s.pos < s.curEnd → s.mode = 0 → ∀ key, P (spqrFinishKey topEnd (s.pos + 1) key s))
    (hval : s.pos < s.curEnd → s.mode ≠ 0 → ∀ val, P (spqrFinishVal topEnd (s.pos + 1) val s))
    (hcont : s.pos < s.curEnd → ∀ b, ¬ b < 128 → s.shift ≠ 63 →
      P { s with pos := s.pos + 1, acc := s.acc ||| ((b &&& 127) <<< s.shift), shift := s.shift + 7 })
    (hpop : ¬ s.pos < s.curEnd → s.shift = 0 ∧ s.mode = 0 ∧ s.grpDepth = 0 →
      P (let (pCtx, pEnd) := s.msgStk.headD (0, topEnd)
         { s with curEnd := if pEnd ≤ topEnd then pEnd else topEnd, ctx := pCtx, msgDepth := s.msgDepth - 1, msgStk := s.msgStk.tail })) :
    P (spqrMStep bs topEnd s) := by
  unfold spqrMStep
  by_cases hlt : s.pos < s.curEnd
  · rw [ite_eq_left hlt]; dsimp only
    by_cases hb : (bs.getD s.pos 0#8).toNat < 128
    · rw [ite_eq_left hb]
      by_cases hs0 : s.shift = 0
      · rw [ite_eq_left hs0]
        by_cases hm0 : s.mode = 0
        · rw [ite_eq_left hm0]; exact hkey hlt hm0 _
        · rw [ite_eq_right hm0]; exact hval hlt hm0 _
      · rw [ite_eq_right hs0]
        by_cases hovf : s.shift = 63 ∧ 1 < (bs.getD s.pos 0#8).toNat
        · rw [ite_eq_left hovf]; exact hfail
        · rw [ite_eq_right hovf]
          by_cases hm0 : s.mode = 0
          · rw [ite_eq_left hm0]; exact hkey hlt hm0 _
          · rw [ite_eq_right hm0]; exact hval hlt hm0 _
    · rw [ite_eq_right hb]
      by_cases hs63 : s.shift = 63
      · rw [ite_eq_left hs63]; exact hfail
      · rw [ite_eq_right hs63]; exact hcont hlt _ hb hs63
  · rw [ite_eq_right hlt]
    by_cases hok : s.shift = 0 ∧ s.mode = 0 ∧ s.grpDepth = 0
    · rw [ite_eq_left hok]; exact hpop hlt hok
    · rw [ite_eq_right hok]; exact hfail

/-- Total live `repeated bytes` slice nodes across `FlatV1`. -/
@[expose] def spqrNodeCount (s : SpqrMState) : Nat :=
  s.encPtsRev.length + s.encPolysRev.length + s.decPtsRev.length

/-- Every live `repeated bytes` slice node consumed `≥ 2` input bytes (`≥ 1` key + `≥ 1` len). -/
@[expose] def spqrNodeBound (s : SpqrMState) : Prop :=
  2 * spqrNodeCount s + (if s.mode = 8 then 1 else 0) ≤ s.pos

private theorem spqrSkipNonEnd_lists {topEnd p1 tag wt : Nat} {s0 : SpqrMState} :
    (spqrSkipNonEnd topEnd p1 tag wt s0).encPtsRev = s0.encPtsRev ∧
    (spqrSkipNonEnd topEnd p1 tag wt s0).encPolysRev = s0.encPolysRev ∧
    (spqrSkipNonEnd topEnd p1 tag wt s0).decPtsRev = s0.decPtsRev := by
  unfold spqrSkipNonEnd spqrMFail; split_ifs <;> exact ⟨rfl, rfl, rfl⟩

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
private theorem spqrDispatchSchema_lists {topEnd p1 tag wt : Nat} {s0 : SpqrMState} :
    (spqrDispatchSchema topEnd p1 tag wt s0).encPtsRev = s0.encPtsRev ∧
    (spqrDispatchSchema topEnd p1 tag wt s0).encPolysRev = s0.encPolysRev ∧
    (spqrDispatchSchema topEnd p1 tag wt s0).decPtsRev = s0.decPtsRev := by
  by_cases hge : 13 ≤ s0.ctx
  · unfold spqrDispatchSchema; repeat rw [ite_eq_right (by omega)]
    dsimp only; iterate 6 (all_goals first | exact ⟨rfl, rfl, rfl⟩ | exact spqrSkipNonEnd_lists | split | skip)
  · rcases (show s0.ctx = 0 ∨ s0.ctx = 1 ∨ s0.ctx = 2 ∨ s0.ctx = 3 ∨ s0.ctx = 4 ∨ s0.ctx = 5 ∨
        s0.ctx = 6 ∨ s0.ctx = 7 ∨ s0.ctx = 8 ∨ s0.ctx = 9 ∨ s0.ctx = 10 ∨ s0.ctx = 11 ∨
        s0.ctx = 12 by omega) with
      hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    all_goals
      simp only [spqrDispatchSchema, hc, Nat.reduceEqDiff, ↓reduceIte]
      iterate 9 (all_goals first | exact ⟨rfl, rfl, rfl⟩ | exact spqrSkipNonEnd_lists | split | skip)

private theorem spqrDispatchSchema_nodes {topEnd p1 tag wt : Nat} {s0 : SpqrMState} :
    spqrNodeCount (spqrDispatchSchema topEnd p1 tag wt s0) = spqrNodeCount s0 := by
  obtain ⟨h1, h2, h3⟩ := spqrDispatchSchema_lists (topEnd := topEnd) (p1 := p1) (tag := tag) (wt := wt) (s0 := s0)
  simp [spqrNodeCount, h1, h2, h3]

private theorem spqrFinishKey_nodes {topEnd p1 key : Nat} {s : SpqrMState} :
    spqrNodeCount (spqrFinishKey topEnd p1 key s) = spqrNodeCount s := by
  unfold spqrFinishKey; dsimp only
  split_ifs
  all_goals first
    | rfl
    | exact spqrDispatchSchema_nodes
    | (obtain ⟨e1, e2, e3⟩ := spqrSkipNonEnd_lists (topEnd := topEnd) (p1 := p1)
         (tag := key >>> 3) (wt := key &&& 7)
         (s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 });
       simp [spqrNodeCount, e1, e2, e3])

private theorem spqrEnterSub_nodes {p1 val : Nat} {s0 : SpqrMState} :
    spqrNodeCount (spqrEnterSub p1 val s0) ≤ spqrNodeCount s0 := by
  by_cases hge : 13 ≤ s0.target
  · simp (discharger := omega) only [spqrEnterSub, ite_eq_right]; exact le_rfl
  · rcases (show s0.target = 0 ∨ s0.target = 1 ∨ s0.target = 2 ∨ s0.target = 3 ∨ s0.target = 4 ∨
        s0.target = 5 ∨ s0.target = 6 ∨ s0.target = 7 ∨ s0.target = 8 ∨ s0.target = 9 ∨
        s0.target = 10 ∨ s0.target = 11 ∨ s0.target = 12 by omega) with
      hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    all_goals
      simp only [spqrEnterSub, hc, Nat.reduceEqDiff, ↓reduceIte]
      try split_ifs
      all_goals simp [spqrNodeCount]

private theorem spqrEnterSub_mode {p1 val : Nat} {s0 : SpqrMState} :
    (spqrEnterSub p1 val s0).mode = s0.mode := by
  by_cases hge : 13 ≤ s0.target
  · simp (discharger := omega) only [spqrEnterSub, ite_eq_right]
  · rcases (show s0.target = 0 ∨ s0.target = 1 ∨ s0.target = 2 ∨ s0.target = 3 ∨ s0.target = 4 ∨
        s0.target = 5 ∨ s0.target = 6 ∨ s0.target = 7 ∨ s0.target = 8 ∨ s0.target = 9 ∨
        s0.target = 10 ∨ s0.target = 11 ∨ s0.target = 12 by omega) with
      hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    all_goals
      simp only [spqrEnterSub, hc, Nat.reduceEqDiff, ↓reduceIte]
      try split_ifs
      all_goals rfl

theorem spqrMStep_nodeBound (bs : Bytes) {topEnd : Nat} {s : SpqrMState}
    (h : SpqrMInv topEnd s) (hb : spqrNodeBound s)
    (hact : s.pos < s.curEnd ∨ 0 < s.msgDepth) :
    spqrNodeBound (spqrMStep bs topEnd s) := by
  have herr := spqrErr_zero_of_act h hact
  have hpos_top : s.pos ≤ topEnd := le_trans h.pos_le (spqrMInv_curEnd_le h)
  have hfail_nb : ∀ s0 : SpqrMState, spqrNodeCount s0 ≤ spqrNodeCount s →
      spqrNodeBound (spqrMFail topEnd s0) := fun s0 hle => by
    simp only [spqrNodeBound, spqrNodeCount, spqrMFail, Nat.reduceEqDiff, ↓reduceIte] at hb hle ⊢
    split_ifs at hb <;> omega
  refine spqrMStep_inv_elim bs (hfail_nb s le_rfl)
    (fun hlt hm0 val => by
      have hcnt := spqrFinishKey_nodes (topEnd := topEnd) (p1 := s.pos + 1) (key := val) (s := s)
      obtain ⟨_, hp, _⟩ := spqrFinishKey_preserves (p1 := s.pos + 1) h herr rfl hlt (key := val)
      unfold spqrNodeBound at hb ⊢; rw [hm0] at hb; split_ifs at hb ⊢ <;> omega)
    (fun hlt hm0 val => by
      have hm_le8 : s.mode ≤ 8 := h.mt_ok.1
      have hnb_le : 2 * spqrNodeCount s ≤ s.pos := by unfold spqrNodeBound at hb; split_ifs at hb <;> omega
      unfold spqrFinishVal
      rcases (show s.mode = 1 ∨ s.mode = 2 ∨ s.mode = 3 ∨ s.mode = 4 ∨ s.mode = 5 ∨
          s.mode = 6 ∨ s.mode = 7 ∨ s.mode = 8 by omega) with hm | hm | hm | hm | hm | hm | hm | hm
      · simp +zetaDelta only [hm, spqrNodeBound, spqrNodeCount, Nat.reduceEqDiff, ↓reduceIte] at hnb_le ⊢; omega
      · simp only [hm, Nat.reduceEqDiff, ↓reduceIte]
        by_cases hrem : s.curEnd - (s.pos + 1) < val
        · rw [ite_eq_left hrem]; exact hfail_nb _ le_rfl
        · rw [ite_eq_right hrem]; simp +zetaDelta only [spqrNodeBound, spqrNodeCount, Nat.reduceEqDiff, ↓reduceIte] at hnb_le ⊢; omega
      · simp only [hm, Nat.reduceEqDiff, ↓reduceIte]
        by_cases hrem : s.curEnd - (s.pos + 1) < val
        · rw [ite_eq_left hrem]; exact hfail_nb _ le_rfl
        · rw [ite_eq_right hrem]
          have he : spqrNodeCount (spqrEnterSub (s.pos + 1) val { s with pos := s.pos + 1, acc := 0, shift := 0, mode := 0 }) ≤ spqrNodeCount s := spqrEnterSub_nodes
          obtain ⟨_, hp_eq, _⟩ := spqrEnterSub_preserves h herr hm rfl hlt hrem
          unfold spqrNodeBound; rw [spqrEnterSub_mode, hp_eq]; dsimp only; rw [ite_eq_right (by decide)]; omega
      · simp +zetaDelta only [hm, spqrNodeBound, spqrNodeCount, Nat.reduceEqDiff, ↓reduceIte] at hnb_le ⊢; omega
      · simp +zetaDelta only [hm, spqrNodeBound, spqrNodeCount, Nat.reduceEqDiff, ↓reduceIte] at hnb_le ⊢; omega
      · simp +zetaDelta only [hm, spqrNodeBound, spqrNodeCount, Nat.reduceEqDiff, ↓reduceIte] at hnb_le ⊢; omega
      · simp only [hm, Nat.reduceEqDiff, ↓reduceIte]
        by_cases hrem : s.curEnd - (s.pos + 1) < val
        · rw [ite_eq_left hrem]; exact hfail_nb _ le_rfl
        · rw [ite_eq_right hrem]; simp +zetaDelta only [spqrNodeBound, spqrNodeCount, Nat.reduceEqDiff, ↓reduceIte] at hnb_le ⊢; omega
      · simp only [hm, Nat.reduceEqDiff, ↓reduceIte]
        have hnb8 : 2 * spqrNodeCount s + 1 ≤ s.pos := by unfold spqrNodeBound at hb; rw [ite_eq_left hm] at hb; exact hb
        by_cases hrem : s.curEnd - (s.pos + 1) < val
        · rw [ite_eq_left hrem]; exact hfail_nb _ le_rfl
        · rw [ite_eq_right hrem]
          split_ifs <;> (simp +zetaDelta only [spqrNodeBound, spqrNodeCount, List.length_cons, Nat.reduceEqDiff, ↓reduceIte] at hnb8 ⊢; omega))
    (fun _ _ _ _ => by unfold spqrNodeBound at hb ⊢; dsimp only [spqrNodeCount] at hb ⊢; omega)
    (fun _ _ => hb)

theorem spqrPopAll_nodeBound (bs : Bytes) {topEnd : Nat} (k : Nat) {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (hb : spqrNodeBound s) : spqrNodeBound (spqrPopAll bs topEnd k s) :=
  spqrPopAll_lift bs (fun hi hp ha => spqrMStep_nodeBound bs hi hp ha) k hinv hb

theorem spqrMacroStep_nodeBound (bs : Bytes) {topEnd : Nat} {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (hb : spqrNodeBound s) (hlt : s.pos < s.curEnd) :
    spqrNodeBound (spqrMacroStep bs topEnd s) :=
  spqrMacroStep_lift bs (fun hi hp ha => spqrMStep_nodeBound bs hi hp ha) hinv hb hlt

theorem spqrMacroIter_nodeBound (bs : Bytes) {topEnd : Nat} (n : Nat) {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (hb : spqrNodeBound s) (hn : n ≤ spqrMacroRem bs topEnd s) :
    spqrNodeBound (spqrMacroIter bs topEnd n s) :=
  spqrMacroIter_lift bs (fun hi hp hlt => spqrMacroStep_nodeBound bs hi hp hlt) n hinv hb hn

/-- Monotone slice-position sum for `Unchunked` / `ProtoAuthenticator` slices `85..94`. -/
@[expose] def spqrUcSliceSum (s : SpqrMState) : Nat :=
  s.slots 85 + s.slots 87 + s.slots 89 + s.slots 91 + s.slots 93

/-- Whenever `spqrUcSliceSum s = 0`, all 10 words `s.slots 85 .. s.slots 94` are `0`. -/
@[expose] def spqrUcSliceInv (s : SpqrMState) : Prop :=
  spqrUcSliceSum s = 0 → ∀ k, 85 ≤ k → k ≤ 94 → s.slots k = 0

private theorem setSlot_ucSlice_preserve {s : SpqrMState} (hu : spqrUcSliceInv s)
    (slot v : Nat) (hout : slot < 85 ∨ 94 < slot) :
    spqrUcSliceInv { s with slots := setSlot s.slots slot v } ∧
    (spqrUcSliceSum { s with slots := setSlot s.slots slot v } = spqrUcSliceSum s) := by
  have hsum : spqrUcSliceSum { s with slots := setSlot s.slots slot v } = spqrUcSliceSum s := by
    dsimp only [spqrUcSliceSum, setSlot]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
  refine ⟨fun hz k hk1 hk2 => ?_, hsum⟩
  rw [hsum] at hz
  dsimp only [setSlot]
  rw [Function.update_of_ne (by omega)]
  exact hu hz k hk1 hk2

private theorem spqrSkipNonEnd_slots {topEnd p1 tag wt : Nat} {s0 : SpqrMState} :
    (spqrSkipNonEnd topEnd p1 tag wt s0).slots = s0.slots := by
  unfold spqrSkipNonEnd spqrMFail; split_ifs <;> rfl

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
private theorem spqrDispatchSchema_slots {topEnd p1 tag wt : Nat} {s0 : SpqrMState} :
    (spqrDispatchSchema topEnd p1 tag wt s0).slots = s0.slots := by
  by_cases hge : 13 ≤ s0.ctx
  · simp (discharger := omega) only [spqrDispatchSchema, ite_eq_right]
    iterate 6 (all_goals first | rfl | exact spqrSkipNonEnd_slots | split | skip)
  · rcases (show s0.ctx = 0 ∨ s0.ctx = 1 ∨ s0.ctx = 2 ∨ s0.ctx = 3 ∨ s0.ctx = 4 ∨ s0.ctx = 5 ∨
        s0.ctx = 6 ∨ s0.ctx = 7 ∨ s0.ctx = 8 ∨ s0.ctx = 9 ∨ s0.ctx = 10 ∨ s0.ctx = 11 ∨
        s0.ctx = 12 by omega) with
      hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    all_goals
      simp only [spqrDispatchSchema, hc, Nat.reduceEqDiff, ↓reduceIte]
      iterate 9 (all_goals first | rfl | exact spqrSkipNonEnd_slots | split | skip)

private theorem spqrFinishKey_slots {topEnd p1 key : Nat} {s : SpqrMState} :
    (spqrFinishKey topEnd p1 key s).slots = s.slots := by
  unfold spqrFinishKey; dsimp only
  split_ifs
  all_goals first | rfl | exact spqrDispatchSchema_slots | exact spqrSkipNonEnd_slots

theorem spqrMStep_ucSliceInv (bs : Bytes) {topEnd : Nat} {s : SpqrMState}
    (h : SpqrMInv topEnd s) (hu : spqrUcSliceInv s)
    (hact : s.pos < s.curEnd ∨ 0 < s.msgDepth) :
    spqrUcSliceInv (spqrMStep bs topEnd s) := by
  have herr := spqrErr_zero_of_act h hact
  refine spqrMStep_inv_elim bs hu
    (fun _ _ key hz k hk1 hk2 => by
      dsimp only [spqrUcSliceSum] at hz; rw [spqrFinishKey_slots] at hz ⊢; exact hu hz k hk1 hk2)
    (fun _ hm0 val => by
      have hm_le8 : s.mode ≤ 8 := h.mt_ok.1
      unfold spqrFinishVal
      rcases (show s.mode = 1 ∨ s.mode = 2 ∨ s.mode = 3 ∨ s.mode = 4 ∨ s.mode = 5 ∨
          s.mode = 6 ∨ s.mode = 7 ∨ s.mode = 8 by omega) with hm | hm | hm | hm | hm | hm | hm | hm
      · simp only [hm, ↓reduceIte]; exact hu
      · simp only [hm, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> exact hu
      · simp only [hm, Nat.reduceEqDiff, ↓reduceIte]
        by_cases hrem : s.curEnd - (s.pos + 1) < val
        · rw [ite_eq_left hrem]; exact hu
        · rw [ite_eq_right hrem]
          have htgt := h.mt_ok.2.2.1 hm
          unfold spqrEnterSub; dsimp only
          rcases (show s.target = 1 ∨ s.target = 2 ∨ s.target = 3 ∨ s.target = 4 ∨
              s.target = 5 ∨ s.target = 6 ∨ s.target = 7 ∨ s.target = 8 ∨ s.target = 9 ∨
              s.target = 10 ∨ s.target = 11 ∨ s.target = 12 ∨ s.target = 13 by omega) with
            hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
          · simp only [hc, ↓reduceIte]; exact (setSlot_ucSlice_preserve hu 1 1 (by omega)).1
          · simp only [hc, Nat.reduceEqDiff, ↓reduceIte]; exact (setSlot_ucSlice_preserve hu 10 1 (by omega)).1
          · simp only [hc, Nat.reduceEqDiff, ↓reduceIte]; exact (setSlot_ucSlice_preserve hu 80 1 (by omega)).1
          · simp only [hc, Nat.reduceEqDiff, ↓reduceIte]; exact (setSlot_ucSlice_preserve hu 6 1 (by omega)).1
          · simp only [hc, Nat.reduceEqDiff, ↓reduceIte]; exact (setSlot_ucSlice_preserve hu 16 1 (by omega)).1
          · simp only [hc, Nat.reduceEqDiff, ↓reduceIte]
            set idx := if s.slots 19 < 4 then s.slots 19 else 4
            have hi4 : idx ≤ 4 := by dsimp +zetaDelta only [idx]; split_ifs <;> omega
            intro hz k hk1 hk2
            have hz' : spqrUcSliceSum s = 0 := by
              dsimp only [spqrUcSliceSum, clearRange, setSlot] at hz
              rw [ite_eq_right (by omega), Function.update_of_ne (by decide),
                  ite_eq_right (by omega), Function.update_of_ne (by decide),
                  ite_eq_right (by omega), Function.update_of_ne (by decide),
                  ite_eq_right (by omega), Function.update_of_ne (by decide),
                  ite_eq_right (by omega), Function.update_of_ne (by decide)] at hz; exact hz
            dsimp only [clearRange, setSlot]; rw [ite_eq_right (by omega), Function.update_of_ne (by omega)]
            exact hu hz' k hk1 hk2
          · simp only [hc, Nat.reduceEqDiff, ↓reduceIte]
            by_cases heq81 : s.slots 81 = s.nextVarTag
            · rw [ite_eq_left heq81]; exact hu
            · rw [ite_eq_right heq81]
              intro _ k hk1 hk2; dsimp only [setSlot]; rw [Function.update_of_ne (by omega)]
              unfold clearRange; rw [ite_eq_left (by omega)]
          · simp only [hc, Nat.reduceEqDiff, ↓reduceIte]; have hi4 := h.link_cnt.2.1
            exact (setSlot_ucSlice_preserve hu (20 + 12 * s.curLinkIdx) 1 (by omega)).1
          · simp only [hc, Nat.reduceEqDiff, ↓reduceIte]; have hi4 := h.link_cnt.2.1
            exact (setSlot_ucSlice_preserve hu (26 + 12 * s.curLinkIdx) 1 (by omega)).1
          · simp only [hc, Nat.reduceEqDiff, ↓reduceIte]; exact (setSlot_ucSlice_preserve hu 82 1 (by omega)).1
          · simp only [hc, Nat.reduceEqDiff, ↓reduceIte]; exact (setSlot_ucSlice_preserve hu 95 1 (by omega)).1
          · simp only [hc, Nat.reduceEqDiff, ↓reduceIte]; exact (setSlot_ucSlice_preserve hu 99 1 (by omega)).1
          · simp only [hc, Nat.reduceEqDiff, ↓reduceIte]; exact (setSlot_ucSlice_preserve hu 84 1 (by omega)).1
      · simp only [hm, Nat.reduceEqDiff, ↓reduceIte]; have hm4 := h.mt_ok.2.2.2.1 hm; have h19 := h.link_cnt.1
        exact (setSlot_ucSlice_preserve hu s.target (val % 2 ^ 32) (by omega)).1
      · simp only [hm, Nat.reduceEqDiff, ↓reduceIte]; have hm5 := h.mt_ok.2.2.2.2.1 hm
        exact (setSlot_ucSlice_preserve hu s.target val (by omega)).1
      · simp only [hm, Nat.reduceEqDiff, ↓reduceIte]; have hm6 := h.mt_ok.2.2.2.2.2.1 hm
        exact (setSlot_ucSlice_preserve hu s.target _ (by omega)).1
      · simp only [hm, Nat.reduceEqDiff, ↓reduceIte]
        by_cases hrem : s.curEnd - (s.pos + 1) < val
        · rw [ite_eq_left hrem]; exact hu
        · rw [ite_eq_right hrem]
          have hm7 := h.mt_ok.2.2.2.2.2.2.1 hm; have h19 := h.link_cnt.1
          by_cases hlow : s.target < 85
          · exact (setSlot_ucSlice_preserve (setSlot_ucSlice_preserve hu s.target (s.pos + 1) (by omega)).1 (s.target + 1) val (by omega)).1
          · have ht_cases : s.target = 85 ∨ s.target = 87 ∨ s.target = 89 ∨ s.target = 91 ∨ s.target = 93 := by omega
            intro hz; exfalso; dsimp only [spqrUcSliceSum, setSlot] at hz
            rcases ht_cases with ht | ht | ht | ht | ht <;>
              (rw [ht] at hz; simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte] at hz; omega)
      · simp only [hm, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> exact hu)
    (fun _ _ _ _ => hu)
    (fun _ _ => hu)

theorem spqrPopAll_ucSliceInv (bs : Bytes) {topEnd : Nat} (k : Nat) {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (hu : spqrUcSliceInv s) : spqrUcSliceInv (spqrPopAll bs topEnd k s) :=
  spqrPopAll_lift bs (fun hi hp ha => spqrMStep_ucSliceInv bs hi hp ha) k hinv hu

theorem spqrMacroStep_ucSliceInv (bs : Bytes) {topEnd : Nat} {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (hu : spqrUcSliceInv s) (hlt : s.pos < s.curEnd) :
    spqrUcSliceInv (spqrMacroStep bs topEnd s) :=
  spqrMacroStep_lift bs (fun hi hp ha => spqrMStep_ucSliceInv bs hi hp ha) hinv hu hlt

theorem spqrMacroIter_ucSliceInv (bs : Bytes) {topEnd : Nat} (n : Nat) {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (hu : spqrUcSliceInv s) (hn : n ≤ spqrMacroRem bs topEnd s) :
    spqrUcSliceInv (spqrMacroIter bs topEnd n s) :=
  spqrMacroIter_lift bs (fun hi hp hlt => spqrMacroStep_ucSliceInv bs hi hp hlt) n hinv hu hn

/-- Auth-present invariant: `ctx = 13` (and `mode = 7` on `85, 87`) implies `slots 84 = 1`, and
`slots 84 = 0` implies `slots 85 .. 88 = 0`. -/
@[expose] def spqrAuthInv (s : SpqrMState) : Prop :=
  (s.err = 0 → (s.ctx = 13 ∨ (s.mode = 7 ∧ (s.target = 85 ∨ s.target = 87))) → s.slots 84 = 1) ∧
  (s.slots 84 = 0 → ∀ k, 85 ≤ k → k ≤ 88 → s.slots k = 0)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
private theorem spqrDispatchSchema_auth {topEnd p1 tag wt : Nat} {s0 : SpqrMState}
    (hm0 : s0.mode = 0) (hctx : s0.ctx ≤ 13) (hidx : s0.curLinkIdx ≤ 4)
    (hc13 : s0.ctx = 13 → s0.slots 84 = 1) :
    let s' := spqrDispatchSchema topEnd p1 tag wt s0
    s'.err = 0 → (s'.ctx = 13 ∨ (s'.mode = 7 ∧ (s'.target = 85 ∨ s'.target = 87))) →
      s0.slots 84 = 1 := by
  have hsk : ∀ s1 : SpqrMState, s1 = spqrSkipNonEnd topEnd p1 tag wt s0 →
      s1.err = 0 → s0.ctx ≠ 13 →
      (s1.ctx = 13 ∨ (s1.mode = 7 ∧ (s1.target = 85 ∨ s1.target = 87))) →
      s0.slots 84 = 1 := by
    intro s1 hs1 he hne hcond; subst hs1
    unfold spqrSkipNonEnd spqrMFail at he hcond
    split_ifs at he hcond <;> dsimp only at he hcond <;> omega
  by_cases h13 : s0.ctx = 13
  · dsimp only; intros _ _; exact hc13 h13
  rcases (show s0.ctx = 0 ∨ s0.ctx = 1 ∨ s0.ctx = 2 ∨ s0.ctx = 3 ∨ s0.ctx = 4 ∨ s0.ctx = 5 ∨
      s0.ctx = 6 ∨ s0.ctx = 7 ∨ s0.ctx = 8 ∨ s0.ctx = 9 ∨ s0.ctx = 10 ∨ s0.ctx = 11 ∨
      s0.ctx = 12 by omega) with
    hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
  all_goals
    simp only [spqrDispatchSchema, hc, Nat.reduceEqDiff, ↓reduceIte]
    iterate 9 (all_goals first
      | (intro he hcond; dsimp only [spqrMFail] at he hcond; omega)
      | (intro _ hcond; dsimp only at hcond; omega)
      | (intro he hcond; exact hsk _ rfl he (by omega) hcond)
      | split | skip)

theorem spqrMStep_authInv (bs : Bytes) {topEnd : Nat} {s : SpqrMState}
    (h : SpqrMInv topEnd s) (ha : spqrAuthInv s)
    (hact : s.pos < s.curEnd ∨ 0 < s.msgDepth) :
    spqrAuthInv (spqrMStep bs topEnd s) := by
  have herr := spqrErr_zero_of_act h hact
  have hfail_a : ∀ s0 : SpqrMState, (∀ k, s0.slots k = s.slots k) → spqrAuthInv (spqrMFail topEnd s0) := fun s0 hsl =>
    ⟨fun he => by simp [spqrMFail] at he,
     fun hz k hk1 hk2 => by dsimp only [spqrMFail] at hz ⊢; rw [hsl] at hz ⊢; exact ha.2 hz k hk1 hk2⟩
  refine spqrMStep_inv_elim bs (hfail_a s (fun _ => rfl))
    (fun _ _ key => by
      refine ⟨?_, fun hz k hk1 hk2 => by rw [spqrFinishKey_slots] at hz ⊢; exact ha.2 hz k hk1 hk2⟩
      unfold spqrFinishKey; dsimp only; split_ifs
      all_goals first
        | (intro he; simp [spqrMFail] at he; done)
        | (intro he hcond; rw [spqrDispatchSchema_slots]
           exact spqrDispatchSchema_auth rfl (h.ctx_ok herr).1 h.link_cnt.2.1 (fun hc => ha.1 herr (Or.inl hc)) he hcond)
        | (intro _ hcond; dsimp only at hcond; simp only [false_and, or_false] at hcond; exact ha.1 herr (Or.inl hcond))
        | (intro he hcond; rw [spqrSkipNonEnd_slots]; unfold spqrSkipNonEnd spqrMFail at he hcond
           split_ifs at he hcond <;> simp only [Nat.reduceEqDiff, false_and, or_false] at he hcond <;>
             exact ha.1 herr (Or.inl hcond)))
    (fun _ _ val => by
      have hm_le8 : s.mode ≤ 8 := h.mt_ok.1
      have hout : ∀ (slot v : Nat), (slot < 84 ∨ 88 < slot) →
          spqrAuthInv ({ s with pos := s.pos + 1, acc := 0, shift := 0, mode := 0, slots := setSlot s.slots slot v }) := by
        intro slot v ho
        refine ⟨fun _ hcond => ?_, fun hz k hk1 hk2 => ?_⟩
        · dsimp only [setSlot] at hcond ⊢; rw [Function.update_of_ne (by omega)]
          rcases hcond with hc13 | ⟨_, _⟩
          · exact ha.1 herr (Or.inl hc13)
          · omega
        · dsimp only [setSlot] at hz ⊢; rw [Function.update_of_ne (by omega)] at hz
          rw [Function.update_of_ne (by omega)]; exact ha.2 hz k hk1 hk2
      unfold spqrFinishVal
      rcases (show s.mode = 1 ∨ s.mode = 2 ∨ s.mode = 3 ∨ s.mode = 4 ∨ s.mode = 5 ∨
          s.mode = 6 ∨ s.mode = 7 ∨ s.mode = 8 by omega) with hm | hm | hm | hm | hm | hm | hm | hm
      · simp only [hm, ↓reduceIte]; exact ⟨fun _ hc => ha.1 herr (Or.inl (by dsimp only at hc; omega)), ha.2⟩
      · simp only [hm, Nat.reduceEqDiff, ↓reduceIte]
        split_ifs
        · exact hfail_a _ (fun _ => rfl)
        · exact ⟨fun _ hc => ha.1 herr (Or.inl (by dsimp only at hc; omega)), ha.2⟩
      · simp only [hm, Nat.reduceEqDiff, ↓reduceIte]
        by_cases hrem : s.curEnd - (s.pos + 1) < val
        · rw [ite_eq_left hrem]; exact hfail_a _ (fun _ => rfl)
        · rw [ite_eq_right hrem]
          have htgt := h.mt_ok.2.2.1 hm; unfold spqrEnterSub; dsimp only
          have hnc_out : ∀ (nc slot : Nat), nc < 13 → (slot < 84 ∨ 88 < slot) →
              spqrAuthInv ({ s with pos := s.pos + 1, curEnd := s.pos + 1 + val, ctx := nc, target := nc, msgDepth := s.msgDepth + 1, msgStk := (s.ctx, s.curEnd) :: s.msgStk, mode := 0, slots := setSlot s.slots slot 1, acc := 0, shift := 0 }) := by
            intro nc slot hnc ho
            refine ⟨fun _ hc => by dsimp only at hc; omega, fun hz k hk1 hk2 => ?_⟩
            dsimp only [setSlot] at hz ⊢; rw [Function.update_of_ne (by omega)] at hz
            rw [Function.update_of_ne (by omega)]; exact ha.2 hz k hk1 hk2
          rcases (show s.target = 1 ∨ s.target = 2 ∨ s.target = 3 ∨ s.target = 4 ∨
              s.target = 5 ∨ s.target = 6 ∨ s.target = 7 ∨ s.target = 8 ∨ s.target = 9 ∨
              s.target = 10 ∨ s.target = 11 ∨ s.target = 12 ∨ s.target = 13 by omega) with
            hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
          · simp only [hc, ↓reduceIte]; exact hnc_out 1 1 (by decide) (by omega)
          · simp only [hc, Nat.reduceEqDiff, ↓reduceIte]; exact hnc_out 2 10 (by decide) (by omega)
          · simp only [hc, Nat.reduceEqDiff, ↓reduceIte]; exact hnc_out 3 80 (by decide) (by omega)
          · simp only [hc, Nat.reduceEqDiff, ↓reduceIte]; exact hnc_out 4 6 (by decide) (by omega)
          · simp only [hc, Nat.reduceEqDiff, ↓reduceIte]; exact hnc_out 5 16 (by decide) (by omega)
          · simp only [hc, Nat.reduceEqDiff, ↓reduceIte]
            set idx := if s.slots 19 < 4 then s.slots 19 else 4
            have hi4 : idx ≤ 4 := by dsimp +zetaDelta only [idx]; split_ifs <;> omega
            refine ⟨fun _ hcond => by dsimp only at hcond; omega, fun hz k hk1 hk2 => ?_⟩
            dsimp only [clearRange, setSlot] at hz ⊢
            rw [ite_eq_right (by omega), Function.update_of_ne (by decide)] at hz
            rw [ite_eq_right (by omega), Function.update_of_ne (by omega)]; exact ha.2 hz k hk1 hk2
          · simp only [hc, Nat.reduceEqDiff, ↓reduceIte]
            by_cases heq81 : s.slots 81 = s.nextVarTag
            · rw [ite_eq_left heq81]; exact ⟨fun _ hcond => by dsimp only at hcond; omega, ha.2⟩
            · rw [ite_eq_right heq81]
              refine ⟨fun _ hcond => by dsimp only at hcond; omega, fun _ k hk1 hk2 => ?_⟩
              dsimp only [setSlot]; rw [Function.update_of_ne (by omega)]; unfold clearRange; rw [ite_eq_left (by omega)]
          · simp only [hc, Nat.reduceEqDiff, ↓reduceIte]; have hi4 := h.link_cnt.2.1
            exact hnc_out 8 (20 + 12 * s.curLinkIdx) (by decide) (by omega)
          · simp only [hc, Nat.reduceEqDiff, ↓reduceIte]; have hi4 := h.link_cnt.2.1
            exact hnc_out 9 (26 + 12 * s.curLinkIdx) (by decide) (by omega)
          · simp only [hc, Nat.reduceEqDiff, ↓reduceIte]; exact hnc_out 10 82 (by decide) (by omega)
          · simp only [hc, Nat.reduceEqDiff, ↓reduceIte]; exact hnc_out 11 95 (by decide) (by omega)
          · simp only [hc, Nat.reduceEqDiff, ↓reduceIte]; exact hnc_out 12 99 (by decide) (by omega)
          · simp only [hc, Nat.reduceEqDiff, ↓reduceIte]
            exact ⟨fun _ _ => by dsimp only [setSlot]; rw [Function.update_self],
              fun hz => by dsimp only [setSlot] at hz; rw [Function.update_self] at hz; omega⟩
      · simp only [hm, Nat.reduceEqDiff, ↓reduceIte]; have hm4 := h.mt_ok.2.2.2.1 hm; have h19 := h.link_cnt.1
        exact hout s.target (val % 2 ^ 32) (by omega)
      · simp only [hm, Nat.reduceEqDiff, ↓reduceIte]; have hm5 := h.mt_ok.2.2.2.2.1 hm
        exact hout s.target val (by omega)
      · simp only [hm, Nat.reduceEqDiff, ↓reduceIte]; have hm6 := h.mt_ok.2.2.2.2.2.1 hm
        exact hout s.target _ (by omega)
      · simp only [hm, Nat.reduceEqDiff, ↓reduceIte]
        by_cases hrem : s.curEnd - (s.pos + 1) < val
        · rw [ite_eq_left hrem]; exact hfail_a _ (fun _ => rfl)
        · rw [ite_eq_right hrem]
          have hm7 := h.mt_ok.2.2.2.2.2.2.1 hm; have h19 := h.link_cnt.1
          by_cases h85 : s.target = 85 ∨ s.target = 87
          · have h84' : setSlot (setSlot s.slots s.target (s.pos + 1)) (s.target + 1) val 84 = 1 := by
              dsimp only [setSlot]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
              exact ha.1 herr (Or.inr ⟨hm, h85⟩)
            exact ⟨fun _ _ => h84', fun hz => absurd (hz.symm.trans h84') (by decide)⟩
          · refine ⟨fun _ hcond => ?_, fun hz k hk1 hk2 => ?_⟩
            · dsimp only [setSlot] at hcond ⊢; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
              exact ha.1 herr (Or.inl (by omega))
            · dsimp only [setSlot] at hz ⊢; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)] at hz
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact ha.2 hz k hk1 hk2
      · simp only [hm, Nat.reduceEqDiff, ↓reduceIte]
        by_cases hrem : s.curEnd - (s.pos + 1) < val
        · rw [ite_eq_left hrem]; exact hfail_a _ (fun _ => rfl)
        · rw [ite_eq_right hrem]
          split_ifs <;> exact ⟨fun _ hc => ha.1 herr (Or.inl (by dsimp only at hc; omega)), ha.2⟩)
    (fun _ _ _ _ => ha)
    (fun hlt hok => by
      have hd_pos : 0 < s.msgDepth := by omega
      obtain ⟨d', hd_eq⟩ : ∃ d', s.msgDepth = d' + 1 := ⟨s.msgDepth - 1, by omega⟩
      cases hms : s.msgStk with
      | nil => have ht := h.tiers_ok; rw [hd_eq, hms] at ht; nomatch ht
      | cons hd tl =>
        rcases hd with ⟨pCtx, pEnd⟩
        have htier := h.tiers_ok; rw [hd_eq, hms] at htier
        have hne13 : pCtx ≠ 13 := htier.2.1.2.2.2.2.2.2.2
        dsimp only [List.headD_cons, List.tail_cons]
        exact ⟨fun _ hcond => by dsimp only at hcond; rw [hok.2.1] at hcond; omega, ha.2⟩)

theorem spqrPopAll_authInv (bs : Bytes) {topEnd : Nat} (k : Nat) {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (ha : spqrAuthInv s) : spqrAuthInv (spqrPopAll bs topEnd k s) :=
  spqrPopAll_lift bs (fun hi hp ha' => spqrMStep_authInv bs hi hp ha') k hinv ha

theorem spqrMacroStep_authInv (bs : Bytes) {topEnd : Nat} {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (ha : spqrAuthInv s) (hlt : s.pos < s.curEnd) :
    spqrAuthInv (spqrMacroStep bs topEnd s) :=
  spqrMacroStep_lift bs (fun hi hp ha' => spqrMStep_authInv bs hi hp ha') hinv ha hlt

theorem spqrMacroIter_authInv (bs : Bytes) {topEnd : Nat} (n : Nat) {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (ha : spqrAuthInv s) (hn : n ≤ spqrMacroRem bs topEnd s) :
    spqrAuthInv (spqrMacroIter bs topEnd n s) :=
  spqrMacroIter_lift bs (fun hi hp hlt => spqrMacroStep_authInv bs hi hp hlt) n hinv ha hn


/-- Exact link-relative slot offset invariant for `mode ∈ {4, 7}` and `target = 5` parent context. -/
@[expose] def spqrTargetCtxInv (s : SpqrMState) : Prop :=
  (s.mode = 3 ∧ s.target = 5 → s.ctx = 2) ∧
  (s.mode = 4 ∧ 20 ≤ s.target ∧ s.target < 80 →
    s.target = 21 + 12 * s.curLinkIdx ∨ s.target = 27 + 12 * s.curLinkIdx) ∧
  (s.mode = 7 ∧ 20 ≤ s.target ∧ s.target < 80 →
    s.target = 22 + 12 * s.curLinkIdx ∨ s.target = 24 + 12 * s.curLinkIdx ∨
    s.target = 28 + 12 * s.curLinkIdx ∨ s.target = 30 + 12 * s.curLinkIdx)

theorem spqrMInit_targetCtxInv (topEnd : Nat) : spqrTargetCtxInv (spqrMInit topEnd) := by
  simp [spqrTargetCtxInv, spqrMInit]

private theorem spqrMFail_targetCtx {topEnd : Nat} {s0 : SpqrMState} :
    spqrTargetCtxInv (spqrMFail topEnd s0) := by
  simp [spqrTargetCtxInv, spqrMFail]

private theorem spqrSkipNonEnd_targetCtx {topEnd p1 tag wt : Nat} {s0 : SpqrMState}
    (hm0 : s0.mode = 0) : spqrTargetCtxInv (spqrSkipNonEnd topEnd p1 tag wt s0) := by
  unfold spqrSkipNonEnd
  split_ifs <;> simp [spqrTargetCtxInv, spqrMFail, hm0]

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
private theorem spqrDispatchSchema_targetCtx {topEnd p1 tag wt : Nat} {s0 : SpqrMState}
    (hm0 : s0.mode = 0) (hctx : s0.ctx ≤ 13) (_hidx : s0.curLinkIdx ≤ 4) :
    spqrTargetCtxInv (spqrDispatchSchema topEnd p1 tag wt s0) := by
  have hsk := spqrSkipNonEnd_targetCtx (topEnd := topEnd) (p1 := p1) (tag := tag) (wt := wt) hm0
  have hfl := spqrMFail_targetCtx (topEnd := topEnd) (s0 := s0)
  rcases (show s0.ctx = 0 ∨ s0.ctx = 1 ∨ s0.ctx = 2 ∨ s0.ctx = 3 ∨ s0.ctx = 4 ∨ s0.ctx = 5 ∨
      s0.ctx = 6 ∨ s0.ctx = 7 ∨ s0.ctx = 8 ∨ s0.ctx = 9 ∨ s0.ctx = 10 ∨ s0.ctx = 11 ∨
      s0.ctx = 12 ∨ s0.ctx = 13 by omega) with
    hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
  all_goals
    simp only [spqrDispatchSchema, hc, Nat.reduceEqDiff, ↓reduceIte]
    iterate 9 (all_goals first
      | exact hfl
      | exact hsk
      | (dsimp only [spqrTargetCtxInv]; refine ⟨?_, ?_, ?_⟩ <;> omega)
      | split | skip)

private theorem spqrFinishVal_mode_zero {topEnd p1 val : Nat} {s : SpqrMState} :
    (spqrFinishVal topEnd p1 val s).mode = 0 := by
  unfold spqrFinishVal; dsimp only
  split_ifs <;> first | rfl | exact spqrEnterSub_mode

theorem spqrMStep_targetCtxInv (bs : Bytes) {topEnd : Nat} {s : SpqrMState}
    (h : SpqrMInv topEnd s) (ht : spqrTargetCtxInv s)
    (hact : s.pos < s.curEnd ∨ 0 < s.msgDepth) :
    spqrTargetCtxInv (spqrMStep bs topEnd s) := by
  have herr := spqrErr_zero_of_act h hact
  refine spqrMStep_inv_elim bs spqrMFail_targetCtx
    (fun _ _ key => by
      unfold spqrFinishKey; dsimp only; split_ifs
      all_goals first
        | exact spqrMFail_targetCtx
        | exact spqrDispatchSchema_targetCtx rfl (h.ctx_ok herr).1 h.link_cnt.2.1
        | exact spqrSkipNonEnd_targetCtx rfl
        | (simp [spqrTargetCtxInv]; done))
    (fun _ _ _ => by simp [spqrTargetCtxInv, spqrFinishVal_mode_zero])
    (fun _ _ _ _ => ht)
    (fun _ hok => by simp [spqrTargetCtxInv, hok.2.1])

theorem spqrPopAll_targetCtxInv (bs : Bytes) {topEnd : Nat} (k : Nat) {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (ht : spqrTargetCtxInv s) : spqrTargetCtxInv (spqrPopAll bs topEnd k s) :=
  spqrPopAll_lift bs (fun hi hp ha => spqrMStep_targetCtxInv bs hi hp ha) k hinv ht

theorem spqrMacroStep_targetCtxInv (bs : Bytes) {topEnd : Nat} {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (ht : spqrTargetCtxInv s) (hlt : s.pos < s.curEnd) :
    spqrTargetCtxInv (spqrMacroStep bs topEnd s) :=
  spqrMacroStep_lift bs (fun hi hp ha => spqrMStep_targetCtxInv bs hi hp ha) hinv ht hlt

theorem spqrMacroIter_targetCtxInv (bs : Bytes) {topEnd : Nat} (n : Nat) {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (ht : spqrTargetCtxInv s) (hn : n ≤ spqrMacroRem bs topEnd s) :
    spqrTargetCtxInv (spqrMacroIter bs topEnd n s) :=
  spqrMacroIter_lift bs (fun hi hp hlt => spqrMacroStep_targetCtxInv bs hi hp hlt) n hinv ht hn

/-- Fused-byte invariant: at every `spqrMacroIter` loop head with `pos < curEnd`, any active value
mode (`mode ≠ 0`) is already mid-varint (`shift ≠ 0`), since 1-byte values were fused with their key. -/
@[expose] def spqrFusedInv (s : SpqrMState) : Prop :=
  s.pos < s.curEnd → s.mode ≠ 0 → s.shift ≠ 0

theorem spqrMInit_fusedInv (topEnd : Nat) : spqrFusedInv (spqrMInit topEnd) := by
  simp [spqrFusedInv, spqrMInit]

private theorem spqrSkipNonEnd_shift {topEnd p1 tag wt : Nat} {s0 : SpqrMState}
    (hsh : s0.shift = 0) : (spqrSkipNonEnd topEnd p1 tag wt s0).shift = 0 := by
  unfold spqrSkipNonEnd; split_ifs <;> simp [spqrMFail, hsh]

private theorem spqrDispatchSchema_shift {topEnd p1 tag wt : Nat} {s0 : SpqrMState}
    (hsh : s0.shift = 0) : (spqrDispatchSchema topEnd p1 tag wt s0).shift = 0 := by
  have hsk := spqrSkipNonEnd_shift (topEnd := topEnd) (p1 := p1) (tag := tag) (wt := wt) hsh
  by_cases hge : 13 ≤ s0.ctx
  · simp (discharger := omega) only [spqrDispatchSchema, ite_eq_right]
    split_ifs <;> first | exact hsh | rfl | exact hsk
  · rcases (show s0.ctx = 0 ∨ s0.ctx = 1 ∨ s0.ctx = 2 ∨ s0.ctx = 3 ∨ s0.ctx = 4 ∨ s0.ctx = 5 ∨
        s0.ctx = 6 ∨ s0.ctx = 7 ∨ s0.ctx = 8 ∨ s0.ctx = 9 ∨ s0.ctx = 10 ∨ s0.ctx = 11 ∨
        s0.ctx = 12 by omega) with
      hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    all_goals
      simp only [spqrDispatchSchema, hc, Nat.reduceEqDiff, ↓reduceIte]
      split_ifs <;> first | exact hsh | rfl | exact hsk

private theorem spqrFinishKey_shift_zero {topEnd p1 key : Nat} {s : SpqrMState} :
    (spqrFinishKey topEnd p1 key s).shift = 0 := by
  unfold spqrFinishKey; dsimp only; split_ifs
  all_goals first | rfl | exact spqrDispatchSchema_shift rfl | exact spqrSkipNonEnd_shift rfl

private theorem spqrMStep_mode_zero_step (bs : Bytes) {topEnd : Nat} {s : SpqrMState}
    (hlt : s.pos < s.curEnd) (hm0 : s.mode = 0)
    (hm1 : (spqrMStep bs topEnd s).mode ≠ 0) :
    (spqrMStep bs topEnd s).shift = 0 := by
  unfold spqrMStep at hm1 ⊢
  rw [ite_eq_left hlt] at hm1 ⊢; dsimp only at hm1 ⊢
  by_cases hb : (bs.getD s.pos 0#8).toNat < 128
  · rw [ite_eq_left hb] at hm1 ⊢
    by_cases hs0 : s.shift = 0
    · rw [ite_eq_left hs0, ite_eq_left hm0]; exact spqrFinishKey_shift_zero
    · rw [ite_eq_right hs0] at hm1 ⊢
      by_cases hovf : s.shift = 63 ∧ 1 < (bs.getD s.pos 0#8).toNat
      · rw [ite_eq_left hovf] at hm1; simp [spqrMFail] at hm1
      · rw [ite_eq_right hovf] at hm1 ⊢
        rw [ite_eq_left hm0]; exact spqrFinishKey_shift_zero
  · rw [ite_eq_right hb] at hm1
    by_cases hs63 : s.shift = 63
    · rw [ite_eq_left hs63] at hm1; simp [spqrMFail] at hm1
    · rw [ite_eq_right hs63] at hm1; exact absurd hm0 hm1

private theorem spqrMStep_val_step (bs : Bytes) {topEnd : Nat} {s : SpqrMState}
    (hlt : s.pos < s.curEnd) (hm : s.mode ≠ 0) :
    (spqrMStep bs topEnd s).mode = 0 ∨ (spqrMStep bs topEnd s).shift ≠ 0 := by
  unfold spqrMStep; rw [ite_eq_left hlt]; dsimp only
  by_cases hb : (bs.getD s.pos 0#8).toNat < 128
  · rw [ite_eq_left hb]
    by_cases hs0 : s.shift = 0
    · rw [ite_eq_left hs0, ite_eq_right hm]; exact Or.inl spqrFinishVal_mode_zero
    · rw [ite_eq_right hs0]
      by_cases hovf : s.shift = 63 ∧ 1 < (bs.getD s.pos 0#8).toNat
      · rw [ite_eq_left hovf]; exact Or.inl rfl
      · rw [ite_eq_right hovf]; rw [ite_eq_right hm]
        exact Or.inl spqrFinishVal_mode_zero
  · rw [ite_eq_right hb]
    by_cases hs63 : s.shift = 63
    · rw [ite_eq_left hs63]; exact Or.inl rfl
    · rw [ite_eq_right hs63]; exact Or.inr (by dsimp only; omega)

private theorem spqrPopAll_fusedInv (bs : Bytes) {topEnd : Nat} :
    ∀ (k : Nat) {s : SpqrMState}, SpqrMInv topEnd s → spqrFusedInv s →
      spqrFusedInv (spqrPopAll bs topEnd k s)
  | 0, _, _, hf => hf
  | k + 1, s, hinv, hf => by
    simp only [spqrPopAll]
    by_cases hp : ¬ s.pos < s.curEnd ∧ 0 < s.msgDepth
    · rw [ite_eq_left hp]
      have hinv1 := (spqrMStep_preserves bs hinv (Or.inr hp.2)).1
      have hf1 : spqrFusedInv (spqrMStep bs topEnd s) := by
        unfold spqrMStep; rw [ite_eq_right hp.1]
        by_cases hok : s.shift = 0 ∧ s.mode = 0 ∧ s.grpDepth = 0
        · rw [ite_eq_left hok]; intro _ hm; exact absurd hok.2.1 hm
        · rw [ite_eq_right hok]; simp [spqrFusedInv, spqrMFail]
      exact spqrPopAll_fusedInv bs k hinv1 hf1
    · rw [ite_eq_right hp]; exact hf

theorem spqrMacroStep_fusedInv (bs : Bytes) {topEnd : Nat} {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (_hfused : spqrFusedInv s) (hlt : s.pos < s.curEnd) :
    spqrFusedInv (spqrMacroStep bs topEnd s) := by
  dsimp only [spqrMacroStep]
  set s1 := spqrMStep bs topEnd s
  have hinv1 := (spqrMStep_preserves bs hinv (Or.inl hlt)).1
  by_cases hf : s.mode = 0 ∧ s1.mode ≠ 0 ∧ s1.pos < s1.curEnd
  · rw [ite_eq_left hf]
    have hf2 : spqrFusedInv (spqrMStep bs topEnd s1) := by
      intro _ hm2
      rcases spqrMStep_val_step bs hf.2.2 hf.2.1 with hz | hsh
      · exact absurd hz hm2
      · exact hsh
    exact spqrPopAll_fusedInv bs 4 (spqrMStep_preserves bs hinv1 (Or.inl hf.2.2)).1 hf2
  · rw [ite_eq_right hf]
    have hf1 : spqrFusedInv s1 := by
      intro hlt1 hm1
      by_cases hm0 : s.mode = 0
      · exact absurd ⟨hm0, hm1, hlt1⟩ hf
      · rcases spqrMStep_val_step bs hlt hm0 with hz | hsh
        · exact absurd hz hm1
        · exact hsh
    exact spqrPopAll_fusedInv bs 4 hinv1 hf1

theorem spqrMacroIter_fusedInv (bs : Bytes) {topEnd : Nat} (n : Nat) {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (hf : spqrFusedInv s) (hn : n ≤ spqrMacroRem bs topEnd s) :
    spqrFusedInv (spqrMacroIter bs topEnd n s) :=
  spqrMacroIter_lift bs (fun hi hp hlt => spqrMacroStep_fusedInv bs hi hp hlt) n hinv hf hn

end PureInvariants

/-! ## 2. Potential function `spqrPot` and amortised step-budget bounds -/

section PotentialBounds

/-- Stack-frame pop credit pushed on `spqrEnterSub` (by parent context `pCtx`). -/
@[expose] def framePot (pCtx : Nat) : Nat :=
  if pCtx = 0 ∨ pCtx = 1 then 11
  else if pCtx = 2 ∨ pCtx = 3 then 5
  else if pCtx = 7 then 3
  else if pCtx = 10 then 15
  else 10

/-- Total pop credit stored across `s.msgStk`. -/
@[expose] def msgStkPot : List (Nat × Nat) → Nat
  | [] => 0
  | (pCtx, _) :: rest => framePot pCtx + msgStkPot rest

/-- Varint-continuation potential stored when `s.shift > 0` (split by `s.mode`). -/
@[expose] def varintPot (mode shift : Nat) : Nat :=
  if shift = 0 then 0
  else if mode = 0 then (if shift = 63 then 15 else 11)
  else if mode = 1 then (if shift = 63 then 14 else 10)
  else if mode = 2 then (if shift = 63 then 16 else 12)
  else (if shift = 63 then 35 else 31)

/-- Base potential of parser state `s` (before adding `spqrStateListCost s`). -/
@[expose] def spqrBasePot (w topEnd : Nat) (s : SpqrMState) : Nat :=
  (2662 * (topEnd - s.pos)) / 64 +
  10 * ((9 * topEnd) / w - (9 * s.pos) / w) +
  varintPot s.mode s.shift +
  msgStkPot s.msgStk +
  8 * (100 - s.grpDepth) +
  6 * (if s.grpDepth = 0 then 0 else 1) +
  16 * (4 - s.slots 19) +
  24 * (if s.pos < topEnd then 1 else 0) +
  90 * (1 - s.err)

/-- Full potential `Ψ(s) = spqrBasePot w topEnd s + spqrStateListCost s`. -/
@[expose] def spqrPot (w topEnd : Nat) (s : SpqrMState) : Nat :=
  spqrBasePot w topEnd s + spqrStateListCost s

theorem spqrPot_init_le {w : Nat} (hw : 64 ≤ w) (n : Nat) :
    spqrPot w n (spqrMInit n) ≤ 43 * n + 978 := by
  unfold spqrPot spqrBasePot varintPot spqrStateListCost msgStkPot spqrMInit
  simp only [List.length_nil, List.map_nil, List.sum_nil, Nat.sub_zero, Nat.mul_zero,
    Nat.zero_div, ↓reduceIte]
  have hq : (9 * n) / w ≤ (9 * n) / 64 := Nat.div_le_div_left hw (by decide)
  have hq64 : 64 * ((9 * n) / 64) ≤ 9 * n := Nat.mul_div_le (9 * n) 64
  have hb64 : 64 * ((2662 * n) / 64) ≤ 2662 * n := Nat.mul_div_le (2662 * n) 64
  split_ifs <;> omega

theorem spqrStateListCost_le_pot (w topEnd : Nat) (s : SpqrMState) :
    spqrStateListCost s ≤ spqrPot w topEnd s :=
  Nat.le_add_left _ _

theorem word_cross_step {w topEnd pos : Nat} (hw : 64 ≤ w) (hpos : pos < topEnd) :
    (if 9 < w - (9 * pos) % w then 10 else 20) +
      10 * ((9 * topEnd) / w - (9 * (pos + 1)) / w) ≤
    10 + 10 * ((9 * topEnd) / w - (9 * pos) / w) := by
  have hw0 : 0 < w := by omega
  have hdiv : w * ((9 * pos) / w) + (9 * pos) % w = 9 * pos := Nat.div_add_mod (9 * pos) w
  have hmod_lt : (9 * pos) % w < w := Nat.mod_lt _ hw0
  have htop : (9 * (pos + 1)) / w ≤ (9 * topEnd) / w :=
    Nat.div_le_div_right (by omega)
  by_cases hfast : 9 < w - (9 * pos) % w
  · rw [ite_eq_left hfast]
    have heq : (9 * (pos + 1)) / w = (9 * pos) / w := by
      have h1 : 9 * (pos + 1) = ((9 * pos) % w + 9) + ((9 * pos) / w) * w := by
        rw [Nat.mul_comm ((9 * pos) / w) w]; omega
      rw [h1, Nat.add_mul_div_right _ _ hw0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [heq]
  · rw [ite_eq_right hfast]
    have hgt : (9 * pos) / w + 1 ≤ (9 * (pos + 1)) / w := by
      have h1 : w * ((9 * pos) / w + 1) ≤ 9 * (pos + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      calc (9 * pos) / w + 1
          = (((9 * pos) / w + 1) * w) / w := (Nat.mul_div_cancel _ hw0).symm
        _ ≤ (9 * (pos + 1)) / w := Nat.div_le_div_right (by rw [Nat.mul_comm]; exact h1)
    omega

theorem word_cross_mono {w topEnd p1 p2 : Nat} (hle : p1 ≤ p2) :
    10 * ((9 * topEnd) / w - (9 * p2) / w) ≤ 10 * ((9 * topEnd) / w - (9 * p1) / w) := by
  have hdiv : (9 * p1) / w ≤ (9 * p2) / w := Nat.div_le_div_right (by omega)
  omega

theorem byte_pot_drop1 {topEnd p : Nat} (hp : p + 1 ≤ topEnd) :
    41 + (2662 * (topEnd - (p + 1))) / 64 ≤ (2662 * (topEnd - p)) / 64 := by
  omega

theorem byte_pot_drop2 {topEnd p : Nat} (hp : p + 2 ≤ topEnd) :
    83 + (2662 * (topEnd - (p + 2))) / 64 ≤ (2662 * (topEnd - p)) / 64 := by
  omega

theorem byte_pot_drop1_val {topEnd p val : Nat} (hp : p + 1 + val ≤ topEnd) :
    41 + 41 * val + (2662 * (topEnd - (p + 1 + val))) / 64 ≤ (2662 * (topEnd - p)) / 64 := by
  omega

theorem byte_pot_drop2_val {topEnd p val : Nat} (hp : p + 2 + val ≤ topEnd) :
    83 + 41 * val + (2662 * (topEnd - (p + 2 + val))) / 64 ≤ (2662 * (topEnd - p)) / 64 := by
  omega

theorem spqrPot_fail_drop {w topEnd : Nat} {s s0 : SpqrMState}
    (herr : s.err = 0) (hpos : s.pos < topEnd)
    (hgd : s0.grpDepth = s.grpDepth) (h19 : s0.slots 19 = s.slots 19)
    (hlc : spqrStateListCost (spqrMFail topEnd s0) = spqrStateListCost s) :
    spqrPot w topEnd (spqrMFail topEnd s0) + 114 +
      (2662 * (topEnd - s.pos)) / 64 + 10 * ((9 * topEnd) / w - (9 * s.pos) / w) +
      varintPot s.mode s.shift + msgStkPot s.msgStk ≤
    spqrPot w topEnd s := by
  unfold spqrPot
  rw [hlc]
  unfold spqrBasePot spqrMFail
  dsimp only [varintPot, msgStkPot]
  rw [hgd, h19, ite_eq_left hpos]
  simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_div, lt_self_iff_false, ↓reduceIte, herr]
  omega

end PotentialBounds

/-! ## 3. Uniform `21 × 128` macro-free Word-RAM parser blocks and `SmallP` (`0` wide bits) -/

section RamCode

/-- Relocatable `while ¬ exitCnd` loop wrapper `[.branch exitCnd (o + body.length + 2)] ++ body ++ [.jump o]`. -/
@[expose] def loopCode (exitCnd : RAMCond numRegs) (body : List (RAMInstr numRegs)) (o : Nat) :
    List (RAMInstr numRegs) :=
  .branch exitCnd (o + body.length + 2) :: (body ++ [.jump o])

@[simp] theorem loopCode_length (exitCnd : RAMCond numRegs) (body : List (RAMInstr numRegs))
    (o : Nat) : (loopCode exitCnd body o).length = body.length + 2 := by
  simp [loopCode]

theorem smallP_loopCode {N : Nat} (exitCnd : RAMCond numRegs) (body : List (RAMInstr numRegs))
    (o : Nat) (hb : SmallP N body) (ho : o + (body.length + 2) ≤ N) :
    SmallP N (loopCode exitCnd body o) := by
  simp only [loopCode, smallP_append, SmallP, SmallF]
  exact ⟨by omega, hb, by omega, trivial⟩

private theorem sp_readByteBlock {N o : Nat} (hN : 912 ≤ N) (ho : o + 26 ≤ N) :
    SmallP N (readByteBlock o) := by
  have hSlow : SmallP N slowReadCode := by
    simp only [slowReadCode, SmallP, SmallF, true_and, and_true]; omega
  have hFast : SmallP N fastReadCode := by
    simp only [fastReadCode, SmallP, SmallF, true_and, and_true]; omega
  refine smallP_append.mpr ⟨by simp only [SmallP, SmallF, true_and, and_true]; omega,
    smallP_iteCode _ _ _ _ hSlow hFast (by simp; omega)⟩

/-- Fail transition `spqrMFail` (14 instrs). -/

@[expose] def spqrFailCode : List (RAMInstr numRegs) :=
  [.const t2 112, .bin .add t2 regHp t2, .const t3 1, .store t2 t3, .const t3 2,
   .bin .add t2 t2 t3, .load rPos t2, .copy rDepth rPos, .const t3 10, .bin .sub rEnd t2 t3,
   .const rMode 0, .const rShift 0, .const t1 0, .const t2 0]

/-- Bit-buffer synchronization to `9 * rPos` from `mem[hp + 117] = x + 1` (15 instrs). -/

@[expose] def spqrSyncCode : List (RAMInstr numRegs) :=
  [.const t1 9, .bin .mul t1 t1 rPos, .bin .div t2 t1 rW, .bin .mod t1 t1 rW,
   .bin .sub rRem rW t1, .const rPtr 117, .bin .add rPtr regHp rPtr, .load rPtr rPtr,
   .bin .add rPtr rPtr t2, .load rBuf rPtr, .bin .and rBuf rBuf rMask,
   .bin .shiftRight rBuf rBuf t1, .const t3 1, .bin .add rPtr rPtr t3]

@[expose] def spqrContOkCode : List (RAMInstr numRegs) :=
  [.const t2 128, .bin .sub t1 t1 t2, .bin .shiftLeft t1 t1 rShift, .const t2 9,
   .bin .add t2 regHp t2, .load t3 t2, .bin .or t3 t3 t1, .store t2 t3, .const t2 7,
   .bin .add rShift rShift t2]

@[expose] def c63_t3 : List (RAMInstr numRegs) :=
  [.const t3 63]

@[expose] def spqrContIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq rShift t3) (spqrContOkCode) (spqrFailCode) o

@[expose] def spqrContArm (o : Nat) : List (RAMInstr numRegs) :=
  c63_t3 ++ (spqrContIte (o + 1))

@[expose] def spqrMergeOkCode : List (RAMInstr numRegs) :=
  [.bin .shiftLeft t1 t1 rShift, .const t2 9, .bin .add t2 regHp t2, .load t3 t2,
   .bin .or t1 t3 t1, .const rShift 0, .store t2 rShift]

@[expose] def c1_t3 : List (RAMInstr numRegs) :=
  [.const t3 1]

@[expose] def spqrMerge63Ite (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t3 t1) (spqrMergeOkCode) (spqrFailCode) o

@[expose] def spqrMerge63Disp (o : Nat) : List (RAMInstr numRegs) :=
  c1_t3 ++ (spqrMerge63Ite (o + 1))

@[expose] def spqrMergeShiftIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt rShift t3) (spqrMerge63Disp (o + 1)) (spqrMergeOkCode) o

@[expose] def spqrMergeShiftBlock (o : Nat) : List (RAMInstr numRegs) :=
  c63_t3 ++ (spqrMergeShiftIte (o + 1))

@[expose] def popOneCode : List (RAMInstr numRegs) :=
  [.bin .sub rEnd rEnd t1, .load rDepth rEnd, .bin .sub rEnd rEnd t1, .load rAcc rEnd]

@[expose] def popLvl3Inner (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t3 rEnd) ([]) (popOneCode) o

@[expose] def popLvl3Ite (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq rPos rDepth) ([]) (popLvl3Inner (o + 2)) o

@[expose] def popLvl3 (o : Nat) : List (RAMInstr numRegs) :=
  popOneCode ++ (popLvl3Ite (o + 4))

@[expose] def popLvl2Inner (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t3 rEnd) ([]) (popLvl3 (o + 2)) o

@[expose] def popLvl2Ite (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq rPos rDepth) ([]) (popLvl2Inner (o + 2)) o

@[expose] def popLvl2 (o : Nat) : List (RAMInstr numRegs) :=
  popOneCode ++ (popLvl2Ite (o + 4))

@[expose] def popLvl1Inner (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t3 rEnd) ([]) (popLvl2 (o + 2)) o

@[expose] def popLvl1Ite (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq rPos rDepth) ([]) (popLvl1Inner (o + 2)) o

@[expose] def popLvl1 (o : Nat) : List (RAMInstr numRegs) :=
  popOneCode ++ (popLvl1Ite (o + 4))

@[expose] def spqrPopGuardPre : List (RAMInstr numRegs) :=
  [.const t1 1, .const t2 254, .bin .sub t2 t2 rAcc, .bin .or t2 t2 rShift,
   .bin .or t2 t2 rMode]

@[expose] def spqrPopGuardIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t2 t1) (spqrFailCode) (popLvl1 (o + 16)) o

@[expose] def spqrPopActive (o : Nat) : List (RAMInstr numRegs) :=
  spqrPopGuardPre ++ (spqrPopGuardIte (o + 5))

@[expose] def spqrPopSlowPre : List (RAMInstr numRegs) :=
  [.const t3 104, .bin .add t3 regHp t3]

@[expose] def spqrPopSlowIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t3 rEnd) ([]) (spqrPopActive (o + 2)) o

@[expose] def spqrPopSlow (o : Nat) : List (RAMInstr numRegs) :=
  spqrPopSlowPre ++ (spqrPopSlowIte (o + 2))

@[expose] def spqrPopTail (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt rPos rDepth) (spqrPopSlow (o + 1)) ([]) o

@[expose] def unkLookupCode : List (RAMInstr numRegs) :=
  [.const t2 7, .bin .and t3 t1 t2, .const t2 254, .bin .add t2 regHp t2, .load t2 t2,
   .bin .add t2 t2 t3, .load rMode t2]

@[expose] def contFirstCode : List (RAMInstr numRegs) :=
  [.bin .sub t1 t1 t2, .const t2 9, .bin .add t2 regHp t2, .store t2 t1, .const rShift 7,
   .const t2 0]

@[expose] def c128_t2 : List (RAMInstr numRegs) :=
  [.const t2 128]

@[expose] def fuseContIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t1 t2) (contFirstCode) ([]) o

@[expose] def fuseRead2Inner (o : Nat) : List (RAMInstr numRegs) :=
  (readByteBlock o) ++ c128_t2 ++ (fuseContIte (o + 27))

@[expose] def c0_t2 : List (RAMInstr numRegs) :=
  [.const t2 0]

@[expose] def fusePosChk (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt rPos rDepth) (c0_t2) (fuseRead2Inner (o + 3)) o

@[expose] def subPosPre : List (RAMInstr numRegs) :=
  [.bin .sub t3 rDepth rPos]

@[expose] def addPosT2 : List (RAMInstr numRegs) :=
  [.bin .add rPos rPos t2]

@[expose] def clrModeT2 : List (RAMInstr numRegs) :=
  [.const rMode 0, .const t2 0]

@[expose] def skipFixedOk : List (RAMInstr numRegs) :=
  [.bin .add rPos rPos t2, .const t1 9, .bin .mul t1 t1 rPos, .bin .div t2 t1 rW,
   .bin .mod t1 t1 rW, .bin .sub rRem rW t1, .const rPtr 117, .bin .add rPtr regHp rPtr,
   .load rPtr rPtr, .bin .add rPtr rPtr t2, .load rBuf rPtr, .bin .and rBuf rBuf rMask,
   .bin .shiftRight rBuf rBuf t1, .const t3 1, .bin .add rPtr rPtr t3, .const rMode 0,
   .const t2 0]

@[expose] def skipFixedIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t3 t2) (skipFixedOk) (spqrFailCode) o

@[expose] def skipFixedBy (o : Nat) : List (RAMInstr numRegs) :=
  subPosPre ++ (skipFixedIte (o + 1))

@[expose] def keyStartGroup0 : List (RAMInstr numRegs) :=
  [.const t3 113, .bin .add t3 regHp t3, .store t3 rAcc, .const rAcc 153,
   .bin .add t1 t1 rMode, .bin .add t3 regHp rAcc, .store t3 t1, .copy rMode rShift,
   .const t2 0]

@[expose] def c2_t3 : List (RAMInstr numRegs) :=
  [.const t3 2]

@[expose] def c8_t2 : List (RAMInstr numRegs) :=
  [.const t2 8]

@[expose] def c4_t2 : List (RAMInstr numRegs) :=
  [.const t2 4]

@[expose] def skipFixedChoose (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq rMode t3) (c8_t2) (c4_t2) o

@[expose] def skipFixedArm (o : Nat) : List (RAMInstr numRegs) :=
  c2_t3 ++ (skipFixedChoose (o + 1)) ++ (skipFixedBy (o + 5))

@[expose] def keyTailOtherIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq rMode rShift) (skipFixedArm (o + 1)) (spqrFailCode) o

@[expose] def keyTailIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq rMode t3) (keyTailOtherIte (o + 1)) (keyStartGroup0) o

@[expose] def keyTailSchema (o : Nat) : List (RAMInstr numRegs) :=
  c1_t3 ++ (keyTailIte (o + 1))

@[expose] def shr32_t2 : List (RAMInstr numRegs) :=
  [.const t2 32, .bin .shiftRight t2 t1 t2]

@[expose] def c0_rMode : List (RAMInstr numRegs) :=
  [.const rMode 0]

@[expose] def keyGe128Ite (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq t2 rShift) (c0_rMode) (unkLookupCode) o

@[expose] def keyGe128Check (o : Nat) : List (RAMInstr numRegs) :=
  shr32_t2 ++ (keyGe128Ite (o + 2))

@[expose] def keyGe126Ite (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t1 t2) (keyGe128Check (o + 1)) (c0_rMode) o

@[expose] def keyGe126Schema (o : Nat) : List (RAMInstr numRegs) :=
  c128_t2 ++ (keyGe126Ite (o + 1))

@[expose] def c126_t2 : List (RAMInstr numRegs) :=
  [.const t2 126]

@[expose] def tblHitCode : List (RAMInstr numRegs) :=
  [.bin .add rMode rAcc t1, .load rMode rMode]

@[expose] def schemaLookupIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t1 t2) (keyGe126Schema (o + 1)) (tblHitCode) o

@[expose] def c96_t2 : List (RAMInstr numRegs) :=
  [.const t2 96]

@[expose] def schemaPostIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t2 rMode) (keyTailSchema (o + 1)) (fusePosChk (o + 69)) o

@[expose] def schemaDispBody (o : Nat) : List (RAMInstr numRegs) :=
  c126_t2 ++ (schemaLookupIte (o + 1)) ++ c96_t2 ++ (schemaPostIte (o + 22))

@[expose] def c153_t3 : List (RAMInstr numRegs) :=
  [.const t3 153]

@[expose] def endGrpSubCode : List (RAMInstr numRegs) :=
  [.const t3 1, .bin .sub rAcc rAcc t3, .const t2 0]

@[expose] def endGrpTopCode : List (RAMInstr numRegs) :=
  [.const t3 113, .bin .add t3 regHp t3, .load rAcc t3, .const t2 0]

@[expose] def endGrpIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq rAcc t3) (endGrpSubCode) (endGrpTopCode) o

@[expose] def endGroupMatch (o : Nat) : List (RAMInstr numRegs) :=
  c153_t3 ++ (endGrpIte (o + 1))

@[expose] def groupStartCode : List (RAMInstr numRegs) :=
  [.const t3 1, .bin .add rAcc rAcc t3, .bin .add t1 t1 t3, .bin .add t3 regHp rAcc,
   .store t3 t1, .const t2 0]

@[expose] def groupOtherTailIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq rMode rShift) (skipFixedArm (o + 1)) (spqrFailCode) o

@[expose] def groupOtherPostIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t2 rMode) (groupOtherTailIte (o + 1)) (fusePosChk (o + 57)) o

@[expose] def groupOtherWt (o : Nat) : List (RAMInstr numRegs) :=
  unkLookupCode ++ c96_t2 ++ (groupOtherPostIte (o + 8))

@[expose] def wt3Pre : List (RAMInstr numRegs) :=
  [.const t2 7, .bin .and t3 t1 t2, .const t2 3]

@[expose] def groupNonEndIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq t3 t2) (groupOtherWt (o + 1)) (groupStartCode) o

@[expose] def groupNonEndOk (o : Nat) : List (RAMInstr numRegs) :=
  wt3Pre ++ (groupNonEndIte (o + 3))

@[expose] def grpDepthPre : List (RAMInstr numRegs) :=
  [.bin .sub t2 rEnd regHp, .bin .add t2 t2 rAcc, .bin .add t2 t2 rAcc, .const t3 608]

@[expose] def grpDepthIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t2 t3) (spqrFailCode) (groupNonEndOk (o + 16)) o

@[expose] def grpDepthCheck (o : Nat) : List (RAMInstr numRegs) :=
  grpDepthPre ++ (grpDepthIte (o + 4))

@[expose] def grpHi32Ite (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq t2 rShift) (spqrFailCode) (grpDepthCheck (o + 16)) o

@[expose] def grpHi32Check (o : Nat) : List (RAMInstr numRegs) :=
  shr32_t2 ++ (grpHi32Ite (o + 2))

@[expose] def c7_t2 : List (RAMInstr numRegs) :=
  [.const t2 7]

@[expose] def grpMinKeyIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t2 t1) (spqrFailCode) (grpHi32Check (o + 16)) o

@[expose] def groupNotEnd (o : Nat) : List (RAMInstr numRegs) :=
  c7_t2 ++ (grpMinKeyIte (o + 1))

@[expose] def grpLoadTop : List (RAMInstr numRegs) :=
  [.bin .add t2 regHp rAcc, .load t2 t2]

@[expose] def groupDispIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq t1 t2) (groupNotEnd (o + 1)) (endGroupMatch (o + 171)) o

@[expose] def groupDispBody (o : Nat) : List (RAMInstr numRegs) :=
  grpLoadTop ++ (groupDispIte (o + 2))

@[expose] def c253_t2 : List (RAMInstr numRegs) :=
  [.const t2 253]

@[expose] def keyDispIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t2 rAcc) (groupDispBody (o + 1)) (schemaDispBody (o + 185)) o

@[expose] def keyDisp (o : Nat) : List (RAMInstr numRegs) :=
  c253_t2 ++ (keyDispIte (o + 1))

@[expose] def c1_t1 : List (RAMInstr numRegs) :=
  [.const t1 1]

@[expose] def valBoolClamp (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt rShift t1) ([]) (c1_t1) o

@[expose] def valBoolStore : List (RAMInstr numRegs) :=
  [.const t3 103, .bin .add t3 regHp t3, .store t3 t1, .load t1 regHp, .const t2 49,
   .bin .add t3 t3 t2, .store t3 t1, .const rMode 0]

@[expose] def valBoolCode (o : Nat) : List (RAMInstr numRegs) :=
  (valBoolClamp o) ++ valBoolStore

@[expose] def valU64_12 : List (RAMInstr numRegs) :=
  [.const t3 12, .bin .add t3 regHp t3, .store t3 t1, .const rMode 0]

@[expose] def valU64_15 : List (RAMInstr numRegs) :=
  [.const t3 15, .bin .add t3 regHp t3, .store t3 t1, .const rMode 0]

@[expose] def valU64_83 : List (RAMInstr numRegs) :=
  [.const t3 83, .bin .add t3 regHp t3, .store t3 t1, .load t1 regHp, .const t2 49,
   .bin .add t3 t3 t2, .store t3 t1, .const rMode 0]

@[expose] def c106_t2 : List (RAMInstr numRegs) :=
  [.const t2 106]

@[expose] def valU64HiIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq rMode t2) (valU64_83) (valU64_15) o

@[expose] def valU64Hi (o : Nat) : List (RAMInstr numRegs) :=
  c106_t2 ++ (valU64HiIte (o + 1))

@[expose] def c105_t2 : List (RAMInstr numRegs) :=
  [.const t2 105]

@[expose] def valU64Ite (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq rMode t2) (valU64Hi (o + 1)) (valU64_12) o

@[expose] def valU64Disp (o : Nat) : List (RAMInstr numRegs) :=
  c105_t2 ++ (valU64Ite (o + 1))

@[expose] def c103_t2 : List (RAMInstr numRegs) :=
  [.const t2 103]

@[expose] def val103orU64Ite (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq rMode t2) (valU64Disp (o + 1)) (c0_rMode) o

@[expose] def val103orU64 (o : Nat) : List (RAMInstr numRegs) :=
  c103_t2 ++ (val103orU64Ite (o + 1))

@[expose] def c104_t2 : List (RAMInstr numRegs) :=
  [.const t2 104]

@[expose] def val103to107Ite (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq rMode t2) (val103orU64 (o + 1)) (valBoolCode (o + 28)) o

@[expose] def val103to107 (o : Nat) : List (RAMInstr numRegs) :=
  c104_t2 ++ (val103to107Ite (o + 1))

@[expose] def valU32MaskPre : List (RAMInstr numRegs) :=
  [.const t3 1, .const t2 32, .bin .shiftLeft t2 t3 t2, .bin .sub t2 t2 t3,
   .bin .and t1 t1 t2, .const t3 211]

@[expose] def valU32DirectPre : List (RAMInstr numRegs) :=
  [.const t2 110, .bin .sub t2 rMode t2, .bin .add t2 regHp t2, .store t2 t1,
   .const t3 205]

@[expose] def valU32StampTail : List (RAMInstr numRegs) :=
  [.load t3 regHp, .const rMode 49, .bin .add t2 t2 rMode, .store t2 t3, .const rMode 0]

@[expose] def valU32StampIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t3 rMode) (c0_rMode) (valU32StampTail) o

@[expose] def valU32Direct (o : Nat) : List (RAMInstr numRegs) :=
  valU32DirectPre ++ (valU32StampIte (o + 5))

@[expose] def valU32LinkCode : List (RAMInstr numRegs) :=
  [.const t2 116, .bin .add t2 regHp t2, .load t2 t2, .const t3 191,
   .bin .sub rMode rMode t3, .bin .add t2 t2 rMode, .store t2 t1, .const rMode 0]

@[expose] def valU32KindIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t3 rMode) (valU32Direct (o + 1)) (valU32LinkCode) o

@[expose] def valU32Code (o : Nat) : List (RAMInstr numRegs) :=
  valU32MaskPre ++ (valU32KindIte (o + 6))

@[expose] def enterSub7Push : List (RAMInstr numRegs) :=
  [.store rEnd rAcc, .const t3 1, .bin .add rEnd rEnd t3, .store rEnd rDepth,
   .bin .add rEnd rEnd t3, .bin .add rDepth rPos t1, .const t3 102, .bin .sub t3 rMode t3,
   .bin .add t3 regHp t3, .load rAcc t3]

@[expose] def enterSub7PushIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt rShift t1) ([]) (enterSub7Push) o

@[expose] def enterSub7VtPre : List (RAMInstr numRegs) :=
  [.const t2 220, .bin .sub rMode rMode t2, .const t3 81, .bin .add t3 regHp t3,
   .load t2 t3]

@[expose] def enterSub7FlipCode : List (RAMInstr numRegs) :=
  [.store t3 rMode, .load t1 regHp, .const t2 1, .bin .add t1 t1 t2, .store regHp t1,
   .const rMode 0]

@[expose] def enterSub7FlipIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq t2 rMode) (enterSub7FlipCode) (c0_rMode) o

@[expose] def enterSub7Ok (o : Nat) : List (RAMInstr numRegs) :=
  (enterSub7PushIte o) ++ enterSub7VtPre ++ (enterSub7FlipIte (o + 17))

@[expose] def enterSub7DispIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t3 t1) (enterSub7Ok (o + 1)) (spqrFailCode) o

@[expose] def enterSub7Disp (o : Nat) : List (RAMInstr numRegs) :=
  subPosPre ++ (enterSub7DispIte (o + 1))

@[expose] def c113_t2 : List (RAMInstr numRegs) :=
  [.const t2 113]

@[expose] def val103to218Ite (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t2 rMode) (val103to107 (o + 1)) (valU32Code (o + 42)) o

@[expose] def val103to218 (o : Nat) : List (RAMInstr numRegs) :=
  c113_t2 ++ (val103to218Ite (o + 1))

@[expose] def c220_t2 : List (RAMInstr numRegs) :=
  [.const t2 220]

@[expose] def val103to231Ite (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t2 rMode) (val103to218 (o + 1)) (enterSub7Disp (o + 74)) o

@[expose] def val103to231 (o : Nat) : List (RAMInstr numRegs) :=
  c220_t2 ++ (val103to231Ite (o + 1))

@[expose] def mode8WriteCode : List (RAMInstr numRegs) :=
  [.bin .add t3 regHp rMode, .load t2 t3, .store t3 regFp, .store regFp rPos, .const t3 1,
   .bin .add regFp regFp t3, .store regFp t1, .bin .add regFp regFp t3, .store regFp t2,
   .bin .add regFp regFp t3, .const rMode 0]

@[expose] def skipBytesAdvSync : List (RAMInstr numRegs) :=
  [.bin .add rPos rPos t1, .const t1 9, .bin .mul t1 t1 rPos, .bin .div t2 t1 rW,
   .bin .mod t1 t1 rW, .bin .sub rRem rW t1, .const rPtr 117, .bin .add rPtr regHp rPtr,
   .load rPtr rPtr, .bin .add rPtr rPtr t2, .load rBuf rPtr, .bin .and rBuf rBuf rMask,
   .bin .shiftRight rBuf rBuf t1, .const t3 1, .bin .add rPtr rPtr t3]

@[expose] def skipBytesTail (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq t1 rMode) (skipBytesAdvSync) ([]) o

@[expose] def mode8OkBlock (o : Nat) : List (RAMInstr numRegs) :=
  mode8WriteCode ++ (skipBytesTail (o + 11))

@[expose] def mode8DispIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t3 t1) (mode8OkBlock (o + 1)) (spqrFailCode) o

@[expose] def mode8Disp (o : Nat) : List (RAMInstr numRegs) :=
  subPosPre ++ (mode8DispIte (o + 1))

@[expose] def valLt232Ite (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt rMode t2) (val103to231 (o + 1)) (mode8Disp (o + 120)) o

@[expose] def valLt232 (o : Nat) : List (RAMInstr numRegs) :=
  c103_t2 ++ (valLt232Ite (o + 1))

@[expose] def enterSub10Push : List (RAMInstr numRegs) :=
  [.store rEnd rAcc, .const t3 1, .bin .add rEnd rEnd t3, .store rEnd rDepth,
   .bin .add rEnd rEnd t3, .bin .add rDepth rPos t1, .const t2 81, .bin .add t2 regHp t2,
   .load t2 t2, .const t3 255, .bin .add t3 regHp t3, .load t3 t3, .bin .add t3 t3 t2,
   .load rAcc t3]

@[expose] def enterSub10PushIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt rShift t1) ([]) (enterSub10Push) o

@[expose] def enterSub10Tail : List (RAMInstr numRegs) :=
  [.const t1 1, .const t3 82, .bin .add t3 regHp t3, .store t3 t1, .load t1 regHp,
   .const rMode 49, .bin .add t3 t3 rMode, .store t3 t1, .const rMode 0]

@[expose] def enterSub10Ok (o : Nat) : List (RAMInstr numRegs) :=
  (enterSub10PushIte o) ++ enterSub10Tail

@[expose] def enterSub5Push : List (RAMInstr numRegs) :=
  [.store rEnd rAcc, .const t3 1, .bin .add rEnd rEnd t3, .store rEnd rDepth,
   .bin .add rEnd rEnd t3, .bin .add rDepth rPos t1, .const t3 384, .bin .add rAcc rAcc t3]

@[expose] def enterSub5PushIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt rShift t1) ([]) (enterSub5Push) o

@[expose] def enterSub5Tail : List (RAMInstr numRegs) :=
  [.const t1 1, .const t3 16, .bin .add t3 regHp t3, .store t3 t1, .const rMode 0]

@[expose] def enterSub5Ok (o : Nat) : List (RAMInstr numRegs) :=
  (enterSub5PushIte o) ++ enterSub5Tail

@[expose] def c350_t3 : List (RAMInstr numRegs) :=
  [.const t3 350]

@[expose] def valSliceDirectPre : List (RAMInstr numRegs) :=
  [.const t2 250, .bin .sub t2 rMode t2, .bin .add t2 regHp t2, .store t2 rPos,
   .const t3 1, .bin .add t3 t2 t3, .store t3 t1, .const t3 334]

@[expose] def valSliceStampTail : List (RAMInstr numRegs) :=
  [.load t3 regHp, .const rMode 49, .bin .add t2 t2 rMode, .store t2 t3, .const rMode 1,
   .bin .add t2 t2 rMode, .store t2 t3, .const rMode 0]

@[expose] def valSliceStampIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t3 rMode) (c0_rMode) (valSliceStampTail) o

@[expose] def valSliceDirect (o : Nat) : List (RAMInstr numRegs) :=
  valSliceDirectPre ++ (valSliceStampIte (o + 8))

@[expose] def valSliceLinkCode : List (RAMInstr numRegs) :=
  [.const t2 116, .bin .add t2 regHp t2, .load t2 t2, .const t3 330,
   .bin .sub rMode rMode t3, .bin .add t2 t2 rMode, .store t2 rPos, .const t3 1,
   .bin .add t3 t2 t3, .store t3 t1, .const rMode 0]

@[expose] def valSliceKindIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t3 rMode) (valSliceDirect (o + 1)) (valSliceLinkCode) o

@[expose] def valSliceWrite (o : Nat) : List (RAMInstr numRegs) :=
  c350_t3 ++ (valSliceKindIte (o + 1))

@[expose] def c361_t2 : List (RAMInstr numRegs) :=
  [.const t2 361]

@[expose] def valGe250Choose (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt rMode t2) (c0_rMode) (valSliceWrite (o + 3)) o

@[expose] def valGe250Ok (o : Nat) : List (RAMInstr numRegs) :=
  c361_t2 ++ (valGe250Choose (o + 1)) ++ (skipBytesTail (o + 37))

@[expose] def c233_t2 : List (RAMInstr numRegs) :=
  [.const t2 233]

@[expose] def val233to361Ite (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t2 rMode) (enterSub5Ok (o + 1)) (valGe250Ok (o + 17)) o

@[expose] def val233to361Ok (o : Nat) : List (RAMInstr numRegs) :=
  c233_t2 ++ (val233to361Ite (o + 1))

@[expose] def valGe232Ok (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq rMode t2) (val233to361Ok (o + 1)) (enterSub10Ok (o + 74)) o

@[expose] def valGe232Ite (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t3 t1) (valGe232Ok (o + 1)) (spqrFailCode) o

@[expose] def valGe232 (o : Nat) : List (RAMInstr numRegs) :=
  subPosPre ++ (valGe232Ite (o + 1))

@[expose] def c232_t2 : List (RAMInstr numRegs) :=
  [.const t2 232]

@[expose] def valLt400Ite (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt rMode t2) (valGe232 (o + 1)) (valLt232 (o + 118)) o

@[expose] def valLt400 (o : Nat) : List (RAMInstr numRegs) :=
  c232_t2 ++ (valLt400Ite (o + 1))

@[expose] def enterRowPushCode : List (RAMInstr numRegs) :=
  [.store rEnd rAcc, .const t3 1, .bin .add rEnd rEnd t3, .store rEnd rDepth,
   .bin .add rEnd rEnd t3, .bin .add rDepth rPos t1, .copy rAcc rMode]

@[expose] def enterRowPushIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt rShift t1) ([]) (enterRowPushCode) o

@[expose] def enterRowLoadMeta : List (RAMInstr numRegs) :=
  [.const t3 126, .bin .add t3 rMode t3, .load t2 t3]

@[expose] def enterKind1Pre : List (RAMInstr numRegs) :=
  [.load t1 regHp, .const t3 95, .bin .add t3 regHp t3, .load rMode t3]

@[expose] def enterKind1Init : List (RAMInstr numRegs) :=
  [.store t3 t1, .const rMode 0, .bin .add t3 t3 t2, .bin .add t3 t3 t2, .store t3 rMode,
   .bin .add t3 t3 t2, .store t3 rMode]

@[expose] def enterKind1Ite (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq rMode t1) (enterKind1Init) (c0_rMode) o

@[expose] def enterKind1 (o : Nat) : List (RAMInstr numRegs) :=
  enterKind1Pre ++ (enterKind1Ite (o + 4))

@[expose] def enterKind2Pre : List (RAMInstr numRegs) :=
  [.load t1 regHp, .const t3 99, .bin .add t3 regHp t3, .load t2 t3]

@[expose] def enterKind2Init : List (RAMInstr numRegs) :=
  [.store t3 t1, .const rMode 0, .const t1 3, .bin .add t3 t3 t1, .store t3 rMode]

@[expose] def enterKind2Ite (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq t2 t1) (enterKind2Init) (c0_rMode) o

@[expose] def enterKind2 (o : Nat) : List (RAMInstr numRegs) :=
  enterKind2Pre ++ (enterKind2Ite (o + 4))

@[expose] def enterKind3 : List (RAMInstr numRegs) :=
  [.const t1 1, .const t3 84, .bin .add t3 regHp t3, .store t3 t1, .load t1 regHp,
   .const rMode 49, .bin .add t3 t3 rMode, .store t3 t1, .const rMode 0]

@[expose] def enterKind8Pre : List (RAMInstr numRegs) :=
  [.const t3 19, .bin .add t3 regHp t3, .load t1 t3, .const t2 4]

@[expose] def enterKind8Ge : List (RAMInstr numRegs) :=
  [.const t1 48, .bin .add t1 regHp t1, .const t3 116, .bin .add t3 regHp t3,
   .store t3 t1, .const rMode 0]

@[expose] def enterKind8Lt : List (RAMInstr numRegs) :=
  [.const t2 1, .bin .add t2 t1 t2, .store t3 t2, .const t2 12, .bin .mul t1 t1 t2,
   .bin .add t1 regHp t1, .const t3 116, .bin .add t3 regHp t3, .store t3 t1,
   .const rMode 0]

@[expose] def enterKind8Ite (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t1 t2) (enterKind8Ge) (enterKind8Lt) o

@[expose] def enterKind8 (o : Nat) : List (RAMInstr numRegs) :=
  enterKind8Pre ++ (enterKind8Ite (o + 4))

@[expose] def enterOneFlag : List (RAMInstr numRegs) :=
  [.const t3 127, .bin .add t3 rMode t3, .load t3 t3, .const t1 1, .store t3 t1,
   .const rMode 0]

@[expose] def enterKindDir : List (RAMInstr numRegs) :=
  [.const t3 116, .bin .add t3 regHp t3, .load t1 t3, .bin .add t1 t1 t2, .const t3 1,
   .store t1 t3, .const rMode 0]

@[expose] def c8_t3 : List (RAMInstr numRegs) :=
  [.const t3 8]

@[expose] def enterKindGe8Ite (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t3 t2) (enterOneFlag) (enterKindDir) o

@[expose] def enterKindGe8 (o : Nat) : List (RAMInstr numRegs) :=
  c8_t3 ++ (enterKindGe8Ite (o + 1))

@[expose] def enterKind1or2Ite (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq t2 t3) (enterKind2 (o + 1)) (enterKind1 (o + 14)) o

@[expose] def enterKind1or2 (o : Nat) : List (RAMInstr numRegs) :=
  c1_t3 ++ (enterKind1or2Ite (o + 1))

@[expose] def c3_t3 : List (RAMInstr numRegs) :=
  [.const t3 3]

@[expose] def enterKindLt7Ite (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t2 t3) (enterKind8 (o + 1)) (enterKind1or2 (o + 24)) o

@[expose] def enterKindLt7 (o : Nat) : List (RAMInstr numRegs) :=
  c3_t3 ++ (enterKindLt7Ite (o + 1))

@[expose] def c7_t3 : List (RAMInstr numRegs) :=
  [.const t3 7]

@[expose] def enterKindNot3Ite (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t3 t2) (enterKindLt7 (o + 1)) (enterKindGe8 (o + 56)) o

@[expose] def enterKindNot3 (o : Nat) : List (RAMInstr numRegs) :=
  c7_t3 ++ (enterKindNot3Ite (o + 1))

@[expose] def enterKindTreeIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq t2 t3) (enterKindNot3 (o + 1)) (enterKind3) o

@[expose] def enterKindTree (o : Nat) : List (RAMInstr numRegs) :=
  c3_t3 ++ (enterKindTreeIte (o + 1))

@[expose] def enterRowOk (o : Nat) : List (RAMInstr numRegs) :=
  (enterRowPushIte o) ++ enterRowLoadMeta ++ (enterKindTree (o + 12))

@[expose] def enterRowSubIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t3 t1) (enterRowOk (o + 1)) (spqrFailCode) o

@[expose] def enterRowSub (o : Nat) : List (RAMInstr numRegs) :=
  subPosPre ++ (enterRowSubIte (o + 1))

@[expose] def c399_t2 : List (RAMInstr numRegs) :=
  [.const t2 399]

@[expose] def valDispIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t2 rMode) (valLt400 (o + 1)) (enterRowSub (o + 287)) o

@[expose] def valDisp (o : Nat) : List (RAMInstr numRegs) :=
  c399_t2 ++ (valDispIte (o + 1))

@[expose] def c0_t3 : List (RAMInstr numRegs) :=
  [.const t3 0]

@[expose] def termMergeIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq rShift t3) (spqrMergeShiftBlock (o + 1)) ([]) o

@[expose] def termKeyIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq rMode rShift) ([]) (keyDisp (o + 2)) o

@[expose] def termValIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt rShift t2) ([]) (valDisp (o + 2)) o

@[expose] def spqrTermArm (o : Nat) : List (RAMInstr numRegs) :=
  c0_t3 ++ (termMergeIte (o + 1)) ++ (termKeyIte (o + 37)) ++ (termValIte (o + 354))

@[expose] def spqrByteIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t1 t2) (spqrContArm (o + 1)) (spqrTermArm (o + 29)) o

@[expose] def spqrBody (o : Nat) : List (RAMInstr numRegs) :=
  (readByteBlock o) ++ c128_t2 ++ (spqrByteIte (o + 27)) ++ (spqrPopTail (o + 814))

@[expose] def spqrLoop (o : Nat) : List (RAMInstr numRegs) :=
  loopCode (.eq rPos rDepth) (spqrBody (o + 1)) o

@[expose] def proHdr (w dst : Nat) : List (RAMInstr numRegs) :=
  [.const t1 1, .const t2 dst, .bin .add t2 regFp t2, .bin .add t2 t2 t1, .load t1 t2,
   .load rDepth t1, .const t2 1, .bin .sub rDepth rDepth t2, .const t3 9,
   .bin .div rDepth rDepth t3, .bin .add t1 t1 t2, .const rW w, .bin .sub rMask rW t2,
   .bin .shiftLeft t3 t2 rMask, .bin .sub rMask t3 t2, .bin .add rMask t3 rMask,
   .store regHp t2, .copy rEnd regFp, .copy rPos t1, .const rShift 1,
   .bin .add t1 regHp rShift, .const rRem 19, .const rBuf 0]

@[expose] def proZ8 : List (RAMInstr numRegs) :=
  [.store t1 rBuf, .bin .add t1 t1 rShift, .store t1 rBuf, .bin .add t1 t1 rShift,
   .store t1 rBuf, .bin .add t1 t1 rShift, .store t1 rBuf, .bin .add t1 t1 rShift,
   .store t1 rBuf, .bin .add t1 t1 rShift, .store t1 rBuf, .bin .add t1 t1 rShift,
   .store t1 rBuf, .bin .add t1 t1 rShift, .store t1 rBuf, .bin .add t1 t1 rShift]

@[expose] def proZ9 : List (RAMInstr numRegs) :=
  [.store t1 rBuf, .bin .add t1 t1 rShift, .store t1 rBuf, .bin .add t1 t1 rShift,
   .store t1 rBuf, .bin .add t1 t1 rShift, .store t1 rBuf, .bin .add t1 t1 rShift,
   .store t1 rBuf, .bin .add t1 t1 rShift, .store t1 rBuf, .bin .add t1 t1 rShift,
   .store t1 rBuf, .bin .add t1 t1 rShift, .store t1 rBuf, .bin .add t1 t1 rShift,
   .bin .sub rRem rRem rShift]

@[expose] def proZLoop (o : Nat) : List (RAMInstr numRegs) :=
  loopCode (.eq rRem rBuf) (proZ9) o

@[expose] def proMeta : List (RAMInstr numRegs) :=
  [.const t2 114, .bin .add t2 regHp t2, .store t2 rDepth, .bin .add t2 t2 rShift,
   .store t2 rEnd, .bin .add t2 t2 rShift, .store t2 regHp, .bin .add t2 t2 rShift,
   .store t2 rPos, .const t3 3, .bin .mul rAcc rDepth t3, .const t3 400,
   .bin .add rAcc rAcc t3, .bin .add rAcc regHp rAcc, .bin .add t2 t2 rShift,
   .store t2 rAcc, .const t2 254, .bin .add t2 regHp t2, .const t3 912,
   .bin .add t3 rAcc t3, .store t2 t3, .bin .add t2 t2 rShift, .const t3 21,
   .const rMode 128, .bin .mul t3 t3 rMode, .bin .add t3 rAcc t3, .store t2 t3]

@[expose] def proMaskSetupA : List (RAMInstr numRegs) :=
  [.const t1 200, .bin .add t1 regHp t1, .const rPos 15, .const rEnd 7, .const rPtr 3,
   .store t1 rEnd, .bin .add t1 t1 rShift, .store t1 rPos, .bin .add t1 t1 rShift,
   .const t2 63, .store t1 t2, .bin .add t1 t1 rShift, .const t2 11,
   .bin .shiftLeft t2 rShift t2, .bin .sub t2 t2 rShift, .store t1 t2,
   .bin .add t1 t1 rShift, .store t1 rPtr, .bin .add t1 t1 rShift, .store t1 rPtr,
   .bin .add t1 t1 rShift, .store t1 rPtr, .bin .add t1 t1 rShift, .store t1 rShift]

@[expose] def proMaskSetupB : List (RAMInstr numRegs) :=
  [.bin .add t1 t1 rShift, .store t1 rPtr, .bin .add t1 t1 rShift, .store t1 rPtr,
   .bin .add t1 t1 rShift, .const t2 5, .store t1 t2, .bin .add t1 t1 rShift,
   .store t1 rEnd, .bin .add t1 t1 rShift, .store t1 rEnd, .bin .add t1 t1 rShift,
   .store t1 rEnd, .bin .add t1 t1 rShift, .store t1 rPtr, .bin .add t1 t1 rShift,
   .store t1 rEnd, .bin .add t1 t1 rShift, .store t1 rPos, .bin .add t1 t1 rShift,
   .const t2 31, .store t1 t2, .bin .add t1 t1 rShift, .store t1 rEnd,
   .bin .add t1 t1 rShift, .store t1 rPos, .bin .add t1 t1 rShift, .store t1 rPtr]

@[expose] def proMaskInit : List (RAMInstr numRegs) :=
  [.const rMode 200, .bin .add rMode regHp rMode, .copy t1 rAcc, .const rPos 103,
   .const rEnd 3, .const rPtr 361, .const regFp 2, .const rRem 21]

@[expose] def proWriteUnk : List (RAMInstr numRegs) :=
  [.store t1 rPos, .bin .add t1 t1 rShift, .store t1 rEnd, .bin .add t1 t1 rShift,
   .store t1 rPtr, .bin .add t1 t1 rShift, .store t1 rShift, .bin .add t1 t1 rShift,
   .store t1 rBuf, .bin .add t1 t1 rShift, .store t1 regFp, .bin .add t1 t1 rShift,
   .store t1 rBuf, .bin .add t1 t1 rShift, .store t1 rBuf, .bin .add t1 t1 rShift]

@[expose] def proInnerPre : List (RAMInstr numRegs) :=
  [.bin .and t3 t2 rShift]

@[expose] def proInnerIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq t3 rBuf) (proZ8) (proWriteUnk) o

@[expose] def proInnerPost : List (RAMInstr numRegs) :=
  [.bin .shiftRight t2 t2 rShift, .bin .sub rW rW rShift]

@[expose] def proInnerBody (o : Nat) : List (RAMInstr numRegs) :=
  proInnerPre ++ (proInnerIte (o + 1)) ++ proInnerPost

@[expose] def proInner15 (o : Nat) : List (RAMInstr numRegs) :=
  loopCode (.eq rW rBuf) (proInnerBody (o + 1)) o

@[expose] def proOuterMid : List (RAMInstr numRegs) :=
  [.load t2 rMode, .const rW 15]

@[expose] def proOuterPost : List (RAMInstr numRegs) :=
  [.bin .add rMode rMode rShift, .bin .sub rRem rRem rShift]

@[expose] def proOuterBody (o : Nat) : List (RAMInstr numRegs) :=
  proZ8 ++ proOuterMid ++ (proInner15 (o + 18)) ++ proOuterPost

@[expose] def proOuter21 (o : Nat) : List (RAMInstr numRegs) :=
  loopCode (.eq rRem rBuf) (proOuterBody (o + 1)) o

@[expose] def proRow3Pre : List (RAMInstr numRegs) :=
  [.const t2 394, .bin .add t2 rAcc t2, .const t3 221, .const rPos 8, .const rRem 11]

@[expose] def proRow3Body : List (RAMInstr numRegs) :=
  [.store t2 t3, .bin .add t2 t2 rPos, .bin .add t3 t3 rShift, .bin .sub rRem rRem rShift]

@[expose] def proRow3Lp (o : Nat) : List (RAMInstr numRegs) :=
  loopCode (.eq rRem rBuf) (proRow3Body) o

@[expose] def proRow3 (o : Nat) : List (RAMInstr numRegs) :=
  proRow3Pre ++ (proRow3Lp (o + 5))

@[expose] def proFin (w : Nat) : List (RAMInstr numRegs) :=
  [.const rW w, .const t2 256, .bin .add regFp regHp t2, .const t2 114,
   .bin .add t2 regHp t2, .load rDepth t2, .const t3 10, .bin .sub rEnd t2 t3,
   .const rPos 0, .const rMode 0, .const rShift 0, .const t1 9, .bin .mul t1 t1 rPos,
   .bin .div t2 t1 rW, .bin .mod t1 t1 rW, .bin .sub rRem rW t1, .const rPtr 117,
   .bin .add rPtr regHp rPtr, .load rPtr rPtr, .bin .add rPtr rPtr t2, .load rBuf rPtr,
   .bin .and rBuf rBuf rMask, .bin .shiftRight rBuf rBuf t1, .const t3 1,
   .bin .add rPtr rPtr t3]

@[expose] def proPatch1 : List (RAMInstr numRegs) :=
  [.const rMode 128, .const rBuf 8, .const rPos 2, .const rEnd 6, .const rPtr 10,
   .const t3 8, .const t2 254, .bin .add t2 rAcc t2, .store t2 t3, .bin .add t2 t2 rMode,
   .store t2 t3, .bin .add t2 t2 rMode, .store t2 t3, .bin .add t2 t2 rMode, .store t2 t3,
   .bin .add t2 t2 rMode, .store t2 t3, .const t3 107, .const t2 14, .bin .mul t2 t2 rMode,
   .bin .add t2 rAcc t2, .const t1 8, .bin .add t2 t2 t1, .store t2 t3]

@[expose] def proPatch2 : List (RAMInstr numRegs) :=
  [.bin .add t2 t2 rMode, .store t2 t3, .bin .add t2 t2 rMode, .store t2 t3,
   .bin .add t2 t2 rMode, .store t2 t3, .const t3 232, .const t2 7, .bin .mul t2 t2 rMode,
   .bin .add t2 rAcc t2, .const t1 10, .bin .add t2 t2 t1, .store t2 t3,
   .bin .add t2 t2 rMode, .store t2 t3, .bin .add t2 t2 rMode, .store t2 t3,
   .bin .add t2 t2 rMode, .store t2 t3, .bin .add t2 t2 rMode, .store t2 t3, .const t3 339,
   .const t2 15, .bin .mul t2 t2 rMode]

@[expose] def proPatch3 : List (RAMInstr numRegs) :=
  [.bin .add t2 rAcc t2, .const t1 26, .bin .add t2 t2 t1, .store t2 t3,
   .bin .add t2 t2 rMode, .store t2 t3, .bin .add t2 t2 rMode, .store t2 t3, .const t3 341,
   .const t2 16, .bin .mul t2 t2 rMode, .bin .add t2 rAcc t2, .const t1 34,
   .bin .add t2 t2 t1, .store t2 t3, .bin .add t2 t2 rMode, .store t2 t3, .const t3 7,
   .bin .mul t3 t3 rMode, .bin .add t3 rAcc t3, .const t2 119, .bin .add t2 regHp t2,
   .store t2 t3, .const t3 8]

@[expose] def proPatch4 : List (RAMInstr numRegs) :=
  [.bin .mul t3 t3 rMode, .bin .add t3 rAcc t3, .const t2 120, .bin .add t2 regHp t2,
   .store t2 t3, .bin .add t2 t2 rPos, .store t2 t3, .const t1 5, .bin .add t2 t2 t1,
   .store t2 t3, .bin .add t2 t2 rPos, .store t2 t3, .const t3 9, .bin .mul t3 t3 rMode,
   .bin .add t3 rAcc t3, .const t2 124, .bin .add t2 regHp t2, .store t2 t3,
   .bin .add t2 t2 rShift, .store t2 t3, .const t1 3, .bin .add t2 t2 t1, .store t2 t3,
   .const t3 10]

@[expose] def proPatch5 : List (RAMInstr numRegs) :=
  [.bin .mul t3 t3 rMode, .bin .add t3 rAcc t3, .const t2 123, .bin .add t2 regHp t2,
   .store t2 t3, .const t3 11, .bin .mul t3 t3 rMode, .bin .add t3 rAcc t3, .const t2 121,
   .bin .add t2 regHp t2, .store t2 t3, .const t1 5, .bin .add t2 t2 t1, .store t2 t3,
   .const t3 14, .bin .mul t3 t3 rMode, .bin .add t3 rAcc t3, .const t2 21,
   .bin .mul t2 t2 rMode, .bin .add t2 rAcc t2, .store t2 t3, .bin .add t2 t2 rShift,
   .store t2 t3, .const t1 5]

@[expose] def proPatch6 : List (RAMInstr numRegs) :=
  [.bin .add t2 t2 t1, .store t2 t3, .const t1 5, .bin .add t2 t2 t1, .store t2 t3,
   .const t3 15, .bin .mul t3 t3 rMode, .bin .add t3 rAcc t3, .const t2 21,
   .bin .mul t2 t2 rMode, .bin .add t2 rAcc t2, .const t1 3, .bin .add t2 t2 t1,
   .store t2 t3, .const t1 4, .bin .add t2 t2 t1, .store t2 t3, .const t3 16,
   .bin .mul t3 t3 rMode, .bin .add t3 rAcc t3, .const t2 21, .bin .mul t2 t2 rMode,
   .bin .add t2 rAcc t2, .const t1 2]

@[expose] def proPatch7 : List (RAMInstr numRegs) :=
  [.bin .add t2 t2 t1, .store t2 t3, .bin .add t2 t2 rPos, .store t2 t3,
   .bin .add t2 t2 rShift, .store t2 t3, .const t3 17, .bin .mul t3 t3 rMode,
   .bin .add t3 rAcc t3, .const t2 21, .bin .mul t2 t2 rMode, .bin .add t2 rAcc t2,
   .const t1 8, .bin .add t2 t2 t1, .store t2 t3, .bin .add t2 t2 rShift, .store t2 t3,
   .bin .add t2 t2 rShift, .store t2 t3, .const t3 18, .bin .mul t3 t3 rMode,
   .bin .add t3 rAcc t3, .const t2 8, .bin .mul t2 t2 rMode]

@[expose] def proPatch8 : List (RAMInstr numRegs) :=
  [.bin .add t2 rAcc t2, .const t1 18, .bin .add t2 t2 t1, .store t2 t3, .const t1 384,
   .bin .add t2 t2 t1, .store t2 t3, .const t3 19, .bin .mul t3 t3 rMode,
   .bin .add t3 rAcc t3, .const t2 9, .bin .mul t2 t2 rMode, .bin .add t2 rAcc t2,
   .const t1 18, .bin .add t2 t2 t1, .store t2 t3, .const t1 136, .bin .add t2 t2 t1,
   .store t2 t3, .bin .add t2 t2 rMode, .store t2 t3, .const t3 20, .bin .mul t3 t3 rMode,
   .bin .add t3 rAcc t3]

@[expose] def proPatch9 : List (RAMInstr numRegs) :=
  [.const t2 14, .bin .mul t2 t2 rMode, .bin .add t2 rAcc t2, .const t1 18,
   .bin .add t2 t2 t1, .store t2 t3, .bin .add t2 t2 rMode, .store t2 t3,
   .bin .add t2 t2 rMode, .store t2 t3, .bin .add t2 t2 rMode, .store t2 t3, .const t2 10,
   .bin .add t2 rAcc t2, .const t3 128, .bin .add t3 rAcc t3, .store t2 t3,
   .bin .add t2 t2 rBuf, .const t3 256, .bin .add t3 rAcc t3, .store t2 t3,
   .bin .add t2 t2 rBuf, .const t3 384, .bin .add t3 rAcc t3]

@[expose] def proPatch10 : List (RAMInstr numRegs) :=
  [.store t2 t3, .const t1 112, .bin .add t2 t2 t1, .const t3 252, .store t2 t3,
   .bin .add t2 t2 rEnd, .const t3 114, .store t2 t3, .bin .add t2 t2 rBuf,
   .bin .add t3 t3 rShift, .store t2 t3, .bin .add t2 t2 rPtr, .const t3 512,
   .bin .add t3 rAcc t3, .store t2 t3, .const t1 93, .bin .add t2 t2 t1, .const t3 1,
   .bin .add t3 regHp t3, .store t2 t3, .const t1 9, .bin .add t2 t2 t1, .const t3 121,
   .store t2 t3]

@[expose] def proPatch11 : List (RAMInstr numRegs) :=
  [.bin .add t2 t2 rBuf, .const t3 105, .store t2 t3, .bin .add t2 t2 rPtr, .const t3 6,
   .bin .mul t3 t3 rMode, .bin .add t3 rAcc t3, .store t2 t3, .bin .add t2 t2 rBuf,
   .const t3 263, .store t2 t3, .bin .add t2 t2 rEnd, .const t3 106, .store t2 t3,
   .bin .add t2 t2 rPtr, .const t3 233, .store t2 t3, .const t1 77, .bin .add t2 t2 t1,
   .const t3 10, .bin .add t3 regHp t3, .store t2 t3, .bin .add t2 t2 rMode, .const t3 80]

@[expose] def proPatch12 : List (RAMInstr numRegs) :=
  [.bin .add t3 regHp t3, .store t2 t3, .const t1 9, .bin .add t2 t2 t1, .const t3 117,
   .store t2 t3, .bin .add t2 t2 rBuf, .bin .add t3 t3 rShift, .store t2 t3, .const t1 111,
   .bin .add t2 t2 t1, .const t3 6, .bin .add t3 regHp t3, .store t2 t3, .const t1 9,
   .bin .add t2 t2 t1, .const t3 127, .store t2 t3, .bin .add t2 t2 rBuf,
   .bin .add t3 t3 rShift, .store t2 t3, .const t1 111, .bin .add t2 t2 t1, .const t3 16]

@[expose] def proPatch13 : List (RAMInstr numRegs) :=
  [.bin .add t3 regHp t3, .store t2 t3, .const t1 11, .bin .add t2 t2 t1, .const t3 12,
   .bin .mul t3 t3 rMode, .bin .add t3 rAcc t3, .store t2 t3, .bin .add t2 t2 rBuf,
   .const t3 13, .bin .mul t3 t3 rMode, .bin .add t3 rAcc t3, .store t2 t3, .const t1 108,
   .bin .add t2 t2 t1, .const t3 4, .store t2 t3, .const t1 5, .bin .mul t1 t1 rMode,
   .bin .add t2 t2 t1, .const t1 10, .bin .add t2 t2 t1, .const t3 212, .store t2 t3]

@[expose] def proPatch14 : List (RAMInstr numRegs) :=
  [.bin .add t2 t2 rPtr, .const t3 352, .store t2 t3, .bin .add t2 t2 rBuf,
   .bin .add t3 t3 rPos, .store t2 t3, .const t1 100, .bin .add t2 t2 t1, .const t3 20,
   .store t2 t3, .bin .add t2 t2 rPtr, .const t3 218, .store t2 t3, .bin .add t2 t2 rPtr,
   .const t3 358, .store t2 t3, .bin .add t2 t2 rBuf, .bin .add t3 t3 rPos, .store t2 t3,
   .const t1 100, .bin .add t2 t2 t1, .const t3 26, .store t2 t3, .const t1 428]

@[expose] def proPatch15 : List (RAMInstr numRegs) :=
  [.bin .add t2 t2 t1, .const t3 343, .store t2 t3, .const t1 94, .bin .add t2 t2 t1,
   .const t3 206, .store t2 t3, .bin .add t2 t2 rPtr, .const t3 97, .store t2 t3,
   .bin .add t2 t2 rBuf, .bin .add t3 t3 rShift, .store t2 t3, .const t1 100,
   .bin .add t2 t2 t1, .const t3 1, .store t2 t3, .bin .add t2 t2 rPtr, .const t3 210,
   .store t2 t3, .bin .add t2 t2 rBuf, .bin .add t3 t3 rShift, .store t2 t3,
   .bin .add t2 t2 rPtr]

@[expose] def proPatch16 : List (RAMInstr numRegs) :=
  [.const t3 102, .store t2 t3, .bin .add t2 t2 rEnd, .bin .add t3 t3 rPos, .store t2 t3,
   .const t1 94, .bin .add t2 t2 t1, .const t3 2, .store t2 t3, .const t1 12,
   .bin .add t2 t2 t1, .const t3 335, .store t2 t3, .bin .add t2 t2 rBuf,
   .bin .add t3 t3 rPos, .store t2 t3, .const t1 108, .bin .add t2 t2 t1, .const t3 3,
   .store t2 t3]

@[expose] def proSetup (w dst o : Nat) : List (RAMInstr numRegs) :=
  (proHdr w dst) ++ (proZLoop (o + 23)) ++ proMeta ++ proMaskSetupA ++ proMaskSetupB ++ proMaskInit ++ (proOuter21 (o + 129)) ++ (proRow3 (o + 190))

@[expose] def proPatchAll : List (RAMInstr numRegs) :=
  proPatch1 ++ proPatch2 ++ proPatch3 ++ proPatch4 ++ proPatch5 ++ proPatch6 ++ proPatch7 ++ proPatch8

@[expose] def proPatchRest : List (RAMInstr numRegs) :=
  proPatch9 ++ proPatch10 ++ proPatch11 ++ proPatch12 ++ proPatch13 ++ proPatch14 ++ proPatch15 ++ proPatch16

/-- Full `21 × 128` table & scratch initialization prologue (606 instrs). -/

@[expose] def spqrPrologue (w dst o : Nat) : List (RAMInstr numRegs) :=
  (proSetup w dst o) ++ proPatchAll ++ proPatchRest ++ (proFin w)

@[expose] def postChk : List (RAMInstr numRegs) :=
  [.const t2 112, .bin .add t2 regHp t2, .load t1 t2, .bin .or t1 t1 rShift,
   .bin .or t1 t1 rMode, .const t2 254, .bin .sub t2 t2 rAcc, .bin .or t1 t1 t2,
   .const t2 104, .bin .add t2 regHp t2, .bin .xor t2 rEnd t2, .bin .or t1 t1 t2,
   .const t2 114, .bin .add t2 regHp t2, .load t2 t2, .bin .xor t2 rPos t2,
   .bin .or t1 t1 t2, .const t3 0]

@[expose] def postErr : List (RAMInstr numRegs) :=
  [.const t2 115, .bin .add t2 regHp t2, .load t2 t2, .copy rMode regHp,
   .copy regHp regFp, .copy regFp t2, .const rAcc 0]

@[expose] def postNorm95Pre : List (RAMInstr numRegs) :=
  [.const t2 95, .bin .add t2 regHp t2, .load rShift t2]

@[expose] def postNorm95Clr : List (RAMInstr numRegs) :=
  [.store t2 t3, .const rShift 2, .bin .add t2 t2 rShift, .store t2 t3, .const rShift 1,
   .bin .add t2 t2 rShift, .store t2 t3]

@[expose] def postNormSet1 : List (RAMInstr numRegs) :=
  [.const rShift 1, .store t2 rShift]

@[expose] def postNorm95Ite (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq rShift t1) (postNorm95Clr) (postNormSet1) o

@[expose] def postNorm95 (o : Nat) : List (RAMInstr numRegs) :=
  postNorm95Pre ++ (postNorm95Ite (o + 3))

@[expose] def postNorm99Pre : List (RAMInstr numRegs) :=
  [.const t2 99, .bin .add t2 regHp t2, .load rShift t2]

@[expose] def postNorm99Clr : List (RAMInstr numRegs) :=
  [.store t2 t3, .const rShift 3, .bin .add t2 t2 rShift, .store t2 t3]

@[expose] def postNorm99Ite (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq rShift t1) (postNorm99Clr) (postNormSet1) o

@[expose] def postNorm99 (o : Nat) : List (RAMInstr numRegs) :=
  postNorm99Pre ++ (postNorm99Ite (o + 3))

@[expose] def postProtect : List (RAMInstr numRegs) :=
  [.const t2 144, .bin .add t2 regHp t2, .store t2 t1, .const rShift 2,
   .bin .add t2 t2 rShift, .store t2 t1, .const rShift 1, .bin .add t2 t2 rShift,
   .store t2 t1, .bin .add t2 t2 rShift, .store t2 t1, .const rShift 3,
   .bin .add t2 t2 rShift, .store t2 t1]

@[expose] def postLoop82Init : List (RAMInstr numRegs) :=
  [.const rPtr 82, .bin .add rPtr regHp rPtr, .const rRem 22, .const rBuf 49]

@[expose] def postLoop82Pre : List (RAMInstr numRegs) :=
  [.bin .add t2 rPtr rBuf, .load rShift t2]

@[expose] def postLoop82Clr : List (RAMInstr numRegs) :=
  [.store rPtr t3]

@[expose] def postLoop82Ite (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq rShift t1) (postLoop82Clr) ([]) o

@[expose] def postLoop82Adv : List (RAMInstr numRegs) :=
  [.const rShift 1, .bin .add rPtr rPtr rShift, .bin .sub rRem rRem rShift]

@[expose] def postLoop82Body (o : Nat) : List (RAMInstr numRegs) :=
  postLoop82Pre ++ (postLoop82Ite (o + 2)) ++ postLoop82Adv

@[expose] def postLoop82Lp (o : Nat) : List (RAMInstr numRegs) :=
  loopCode (.eq rRem t3) (postLoop82Body (o + 1)) o

@[expose] def postLoop82 (o : Nat) : List (RAMInstr numRegs) :=
  postLoop82Init ++ (postLoop82Lp (o + 4))

@[expose] def postGenGt1 (o : Nat) : List (RAMInstr numRegs) :=
  (postNorm95 o) ++ (postNorm99 (o + 14)) ++ postProtect ++ (postLoop82 (o + 39))

@[expose] def postOkPre : List (RAMInstr numRegs) :=
  [.load t1 regHp, .const t3 0, .const t2 1]

@[expose] def postOkGenIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt t2 t1) ([]) (postGenGt1 (o + 2)) o

@[expose] def postFinOk : List (RAMInstr numRegs) :=
  [.const t2 117, .bin .add t2 regHp t2, .load t1 t2, .store regHp t1, .const t2 115,
   .bin .add t2 regHp t2, .load t2 t2, .copy rMode regHp, .copy regHp regFp, .copy regFp t2,
   .const rAcc 1]

@[expose] def postOkBody (o : Nat) : List (RAMInstr numRegs) :=
  postOkPre ++ (postOkGenIte (o + 3)) ++ postFinOk

@[expose] def postTopIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq t1 t3) (postErr) (postOkBody (o + 9)) o

/-- Post-loop validity check, V1 generation normalization, and epilogue (96 instrs). -/

@[expose] def spqrPostCheck (o : Nat) : List (RAMInstr numRegs) :=
  postChk ++ (postTopIte (o + 18))

/-- Complete macro-free SPQR state wire parser block (1,573 instrs, 0 wide bits). -/

@[expose] def spqrParseBlock (w dst o : Nat) : List (RAMInstr numRegs) :=
  (spqrPrologue w dst o) ++ (spqrLoop (o + 606)) ++ (spqrPostCheck (o + 1477))

@[simp] theorem spqrFailCode_length : (spqrFailCode).length = 14 := rfl
@[simp] theorem spqrSyncCode_length : (spqrSyncCode).length = 14 := rfl
@[simp] theorem spqrContOkCode_length : (spqrContOkCode).length = 10 := rfl
@[simp] theorem c63_t3_length : (c63_t3).length = 1 := rfl
@[simp] theorem spqrContIte_length (o : Nat) : (spqrContIte o).length = 26 := by simp [spqrContIte]
@[simp] theorem spqrContArm_length (o : Nat) : (spqrContArm o).length = 27 := by simp [spqrContArm]
@[simp] theorem spqrMergeOkCode_length : (spqrMergeOkCode).length = 7 := rfl
@[simp] theorem c1_t3_length : (c1_t3).length = 1 := rfl
@[simp] theorem spqrMerge63Ite_length (o : Nat) : (spqrMerge63Ite o).length = 23 := by simp [spqrMerge63Ite]
@[simp] theorem spqrMerge63Disp_length (o : Nat) : (spqrMerge63Disp o).length = 24 := by simp [spqrMerge63Disp]
@[simp] theorem spqrMergeShiftIte_length (o : Nat) : (spqrMergeShiftIte o).length = 33 := by simp [spqrMergeShiftIte]
@[simp] theorem spqrMergeShiftBlock_length (o : Nat) : (spqrMergeShiftBlock o).length = 34 := by simp [spqrMergeShiftBlock]
@[simp] theorem popOneCode_length : (popOneCode).length = 4 := rfl
@[simp] theorem popLvl3Inner_length (o : Nat) : (popLvl3Inner o).length = 6 := by simp [popLvl3Inner]
@[simp] theorem popLvl3Ite_length (o : Nat) : (popLvl3Ite o).length = 8 := by simp [popLvl3Ite]
@[simp] theorem popLvl3_length (o : Nat) : (popLvl3 o).length = 12 := by simp [popLvl3]
@[simp] theorem popLvl2Inner_length (o : Nat) : (popLvl2Inner o).length = 14 := by simp [popLvl2Inner]
@[simp] theorem popLvl2Ite_length (o : Nat) : (popLvl2Ite o).length = 16 := by simp [popLvl2Ite]
@[simp] theorem popLvl2_length (o : Nat) : (popLvl2 o).length = 20 := by simp [popLvl2]
@[simp] theorem popLvl1Inner_length (o : Nat) : (popLvl1Inner o).length = 22 := by simp [popLvl1Inner]
@[simp] theorem popLvl1Ite_length (o : Nat) : (popLvl1Ite o).length = 24 := by simp [popLvl1Ite]
@[simp] theorem popLvl1_length (o : Nat) : (popLvl1 o).length = 28 := by simp [popLvl1]
@[simp] theorem spqrPopGuardPre_length : (spqrPopGuardPre).length = 5 := rfl
@[simp] theorem spqrPopGuardIte_length (o : Nat) : (spqrPopGuardIte o).length = 44 := by simp [spqrPopGuardIte]
@[simp] theorem spqrPopActive_length (o : Nat) : (spqrPopActive o).length = 49 := by simp [spqrPopActive]
@[simp] theorem spqrPopSlowPre_length : (spqrPopSlowPre).length = 2 := rfl
@[simp] theorem spqrPopSlowIte_length (o : Nat) : (spqrPopSlowIte o).length = 51 := by simp [spqrPopSlowIte]
@[simp] theorem spqrPopSlow_length (o : Nat) : (spqrPopSlow o).length = 53 := by simp [spqrPopSlow]
@[simp] theorem spqrPopTail_length (o : Nat) : (spqrPopTail o).length = 55 := by simp [spqrPopTail]
@[simp] theorem unkLookupCode_length : (unkLookupCode).length = 7 := rfl
@[simp] theorem contFirstCode_length : (contFirstCode).length = 6 := rfl
@[simp] theorem c128_t2_length : (c128_t2).length = 1 := rfl
@[simp] theorem fuseContIte_length (o : Nat) : (fuseContIte o).length = 8 := by simp [fuseContIte]
@[simp] theorem fuseRead2Inner_length (o : Nat) : (fuseRead2Inner o).length = 35 := by simp [fuseRead2Inner]
@[simp] theorem c0_t2_length : (c0_t2).length = 1 := rfl
@[simp] theorem fusePosChk_length (o : Nat) : (fusePosChk o).length = 38 := by simp [fusePosChk]
@[simp] theorem subPosPre_length : (subPosPre).length = 1 := rfl
@[simp] theorem addPosT2_length : (addPosT2).length = 1 := rfl
@[simp] theorem clrModeT2_length : (clrModeT2).length = 2 := rfl
@[simp] theorem skipFixedOk_length : (skipFixedOk).length = 17 := rfl
@[simp] theorem skipFixedIte_length (o : Nat) : (skipFixedIte o).length = 33 := by simp [skipFixedIte]
@[simp] theorem skipFixedBy_length (o : Nat) : (skipFixedBy o).length = 34 := by simp [skipFixedBy]
@[simp] theorem keyStartGroup0_length : (keyStartGroup0).length = 9 := rfl
@[simp] theorem c2_t3_length : (c2_t3).length = 1 := rfl
@[simp] theorem c8_t2_length : (c8_t2).length = 1 := rfl
@[simp] theorem c4_t2_length : (c4_t2).length = 1 := rfl
@[simp] theorem skipFixedChoose_length (o : Nat) : (skipFixedChoose o).length = 4 := by simp [skipFixedChoose]
@[simp] theorem skipFixedArm_length (o : Nat) : (skipFixedArm o).length = 39 := by simp [skipFixedArm]
@[simp] theorem keyTailOtherIte_length (o : Nat) : (keyTailOtherIte o).length = 55 := by simp [keyTailOtherIte]
@[simp] theorem keyTailIte_length (o : Nat) : (keyTailIte o).length = 66 := by simp [keyTailIte]
@[simp] theorem keyTailSchema_length (o : Nat) : (keyTailSchema o).length = 67 := by simp [keyTailSchema]
@[simp] theorem shr32_t2_length : (shr32_t2).length = 2 := rfl
@[simp] theorem c0_rMode_length : (c0_rMode).length = 1 := rfl
@[simp] theorem keyGe128Ite_length (o : Nat) : (keyGe128Ite o).length = 10 := by simp [keyGe128Ite]
@[simp] theorem keyGe128Check_length (o : Nat) : (keyGe128Check o).length = 12 := by simp [keyGe128Check]
@[simp] theorem keyGe126Ite_length (o : Nat) : (keyGe126Ite o).length = 15 := by simp [keyGe126Ite]
@[simp] theorem keyGe126Schema_length (o : Nat) : (keyGe126Schema o).length = 16 := by simp [keyGe126Schema]
@[simp] theorem c126_t2_length : (c126_t2).length = 1 := rfl
@[simp] theorem tblHitCode_length : (tblHitCode).length = 2 := rfl
@[simp] theorem schemaLookupIte_length (o : Nat) : (schemaLookupIte o).length = 20 := by simp [schemaLookupIte]
@[simp] theorem c96_t2_length : (c96_t2).length = 1 := rfl
@[simp] theorem schemaPostIte_length (o : Nat) : (schemaPostIte o).length = 107 := by simp [schemaPostIte]
@[simp] theorem schemaDispBody_length (o : Nat) : (schemaDispBody o).length = 129 := by simp [schemaDispBody]
@[simp] theorem c153_t3_length : (c153_t3).length = 1 := rfl
@[simp] theorem endGrpSubCode_length : (endGrpSubCode).length = 3 := rfl
@[simp] theorem endGrpTopCode_length : (endGrpTopCode).length = 4 := rfl
@[simp] theorem endGrpIte_length (o : Nat) : (endGrpIte o).length = 9 := by simp [endGrpIte]
@[simp] theorem endGroupMatch_length (o : Nat) : (endGroupMatch o).length = 10 := by simp [endGroupMatch]
@[simp] theorem groupStartCode_length : (groupStartCode).length = 6 := rfl
@[simp] theorem groupOtherTailIte_length (o : Nat) : (groupOtherTailIte o).length = 55 := by simp [groupOtherTailIte]
@[simp] theorem groupOtherPostIte_length (o : Nat) : (groupOtherPostIte o).length = 95 := by simp [groupOtherPostIte]
@[simp] theorem groupOtherWt_length (o : Nat) : (groupOtherWt o).length = 103 := by simp [groupOtherWt]
@[simp] theorem wt3Pre_length : (wt3Pre).length = 3 := rfl
@[simp] theorem groupNonEndIte_length (o : Nat) : (groupNonEndIte o).length = 111 := by simp [groupNonEndIte]
@[simp] theorem groupNonEndOk_length (o : Nat) : (groupNonEndOk o).length = 114 := by simp [groupNonEndOk]
@[simp] theorem grpDepthPre_length : (grpDepthPre).length = 4 := rfl
@[simp] theorem grpDepthIte_length (o : Nat) : (grpDepthIte o).length = 130 := by simp [grpDepthIte]
@[simp] theorem grpDepthCheck_length (o : Nat) : (grpDepthCheck o).length = 134 := by simp [grpDepthCheck]
@[simp] theorem grpHi32Ite_length (o : Nat) : (grpHi32Ite o).length = 150 := by simp [grpHi32Ite]
@[simp] theorem grpHi32Check_length (o : Nat) : (grpHi32Check o).length = 152 := by simp [grpHi32Check]
@[simp] theorem c7_t2_length : (c7_t2).length = 1 := rfl
@[simp] theorem grpMinKeyIte_length (o : Nat) : (grpMinKeyIte o).length = 168 := by simp [grpMinKeyIte]
@[simp] theorem groupNotEnd_length (o : Nat) : (groupNotEnd o).length = 169 := by simp [groupNotEnd]
@[simp] theorem grpLoadTop_length : (grpLoadTop).length = 2 := rfl
@[simp] theorem groupDispIte_length (o : Nat) : (groupDispIte o).length = 181 := by simp [groupDispIte]
@[simp] theorem groupDispBody_length (o : Nat) : (groupDispBody o).length = 183 := by simp [groupDispBody]
@[simp] theorem c253_t2_length : (c253_t2).length = 1 := rfl
@[simp] theorem keyDispIte_length (o : Nat) : (keyDispIte o).length = 314 := by simp [keyDispIte]
@[simp] theorem keyDisp_length (o : Nat) : (keyDisp o).length = 315 := by simp [keyDisp]
@[simp] theorem c1_t1_length : (c1_t1).length = 1 := rfl
@[simp] theorem valBoolClamp_length (o : Nat) : (valBoolClamp o).length = 3 := by simp [valBoolClamp]
@[simp] theorem valBoolStore_length : (valBoolStore).length = 8 := rfl
@[simp] theorem valBoolCode_length (o : Nat) : (valBoolCode o).length = 11 := by simp [valBoolCode]
@[simp] theorem valU64_12_length : (valU64_12).length = 4 := rfl
@[simp] theorem valU64_15_length : (valU64_15).length = 4 := rfl
@[simp] theorem valU64_83_length : (valU64_83).length = 8 := rfl
@[simp] theorem c106_t2_length : (c106_t2).length = 1 := rfl
@[simp] theorem valU64HiIte_length (o : Nat) : (valU64HiIte o).length = 14 := by simp [valU64HiIte]
@[simp] theorem valU64Hi_length (o : Nat) : (valU64Hi o).length = 15 := by simp [valU64Hi]
@[simp] theorem c105_t2_length : (c105_t2).length = 1 := rfl
@[simp] theorem valU64Ite_length (o : Nat) : (valU64Ite o).length = 21 := by simp [valU64Ite]
@[simp] theorem valU64Disp_length (o : Nat) : (valU64Disp o).length = 22 := by simp [valU64Disp]
@[simp] theorem c103_t2_length : (c103_t2).length = 1 := rfl
@[simp] theorem val103orU64Ite_length (o : Nat) : (val103orU64Ite o).length = 25 := by simp [val103orU64Ite]
@[simp] theorem val103orU64_length (o : Nat) : (val103orU64 o).length = 26 := by simp [val103orU64]
@[simp] theorem c104_t2_length : (c104_t2).length = 1 := rfl
@[simp] theorem val103to107Ite_length (o : Nat) : (val103to107Ite o).length = 39 := by simp [val103to107Ite]
@[simp] theorem val103to107_length (o : Nat) : (val103to107 o).length = 40 := by simp [val103to107]
@[simp] theorem valU32MaskPre_length : (valU32MaskPre).length = 6 := rfl
@[simp] theorem valU32DirectPre_length : (valU32DirectPre).length = 5 := rfl
@[simp] theorem valU32StampTail_length : (valU32StampTail).length = 5 := rfl
@[simp] theorem valU32StampIte_length (o : Nat) : (valU32StampIte o).length = 8 := by simp [valU32StampIte]
@[simp] theorem valU32Direct_length (o : Nat) : (valU32Direct o).length = 13 := by simp [valU32Direct]
@[simp] theorem valU32LinkCode_length : (valU32LinkCode).length = 8 := rfl
@[simp] theorem valU32KindIte_length (o : Nat) : (valU32KindIte o).length = 23 := by simp [valU32KindIte]
@[simp] theorem valU32Code_length (o : Nat) : (valU32Code o).length = 29 := by simp [valU32Code]
@[simp] theorem enterSub7Push_length : (enterSub7Push).length = 10 := rfl
@[simp] theorem enterSub7PushIte_length (o : Nat) : (enterSub7PushIte o).length = 12 := by simp [enterSub7PushIte]
@[simp] theorem enterSub7VtPre_length : (enterSub7VtPre).length = 5 := rfl
@[simp] theorem enterSub7FlipCode_length : (enterSub7FlipCode).length = 6 := rfl
@[simp] theorem enterSub7FlipIte_length (o : Nat) : (enterSub7FlipIte o).length = 9 := by simp [enterSub7FlipIte]
@[simp] theorem enterSub7Ok_length (o : Nat) : (enterSub7Ok o).length = 26 := by simp [enterSub7Ok]
@[simp] theorem enterSub7DispIte_length (o : Nat) : (enterSub7DispIte o).length = 42 := by simp [enterSub7DispIte]
@[simp] theorem enterSub7Disp_length (o : Nat) : (enterSub7Disp o).length = 43 := by simp [enterSub7Disp]
@[simp] theorem c113_t2_length : (c113_t2).length = 1 := rfl
@[simp] theorem val103to218Ite_length (o : Nat) : (val103to218Ite o).length = 71 := by simp [val103to218Ite]
@[simp] theorem val103to218_length (o : Nat) : (val103to218 o).length = 72 := by simp [val103to218]
@[simp] theorem c220_t2_length : (c220_t2).length = 1 := rfl
@[simp] theorem val103to231Ite_length (o : Nat) : (val103to231Ite o).length = 117 := by simp [val103to231Ite]
@[simp] theorem val103to231_length (o : Nat) : (val103to231 o).length = 118 := by simp [val103to231]
@[simp] theorem mode8WriteCode_length : (mode8WriteCode).length = 11 := rfl
@[simp] theorem skipBytesAdvSync_length : (skipBytesAdvSync).length = 15 := rfl
@[simp] theorem skipBytesTail_length (o : Nat) : (skipBytesTail o).length = 17 := by simp [skipBytesTail]
@[simp] theorem mode8OkBlock_length (o : Nat) : (mode8OkBlock o).length = 28 := by simp [mode8OkBlock]
@[simp] theorem mode8DispIte_length (o : Nat) : (mode8DispIte o).length = 44 := by simp [mode8DispIte]
@[simp] theorem mode8Disp_length (o : Nat) : (mode8Disp o).length = 45 := by simp [mode8Disp]
@[simp] theorem valLt232Ite_length (o : Nat) : (valLt232Ite o).length = 165 := by simp [valLt232Ite]
@[simp] theorem valLt232_length (o : Nat) : (valLt232 o).length = 166 := by simp [valLt232]
@[simp] theorem enterSub10Push_length : (enterSub10Push).length = 14 := rfl
@[simp] theorem enterSub10PushIte_length (o : Nat) : (enterSub10PushIte o).length = 16 := by simp [enterSub10PushIte]
@[simp] theorem enterSub10Tail_length : (enterSub10Tail).length = 9 := rfl
@[simp] theorem enterSub10Ok_length (o : Nat) : (enterSub10Ok o).length = 25 := by simp [enterSub10Ok]
@[simp] theorem enterSub5Push_length : (enterSub5Push).length = 8 := rfl
@[simp] theorem enterSub5PushIte_length (o : Nat) : (enterSub5PushIte o).length = 10 := by simp [enterSub5PushIte]
@[simp] theorem enterSub5Tail_length : (enterSub5Tail).length = 5 := rfl
@[simp] theorem enterSub5Ok_length (o : Nat) : (enterSub5Ok o).length = 15 := by simp [enterSub5Ok]
@[simp] theorem c350_t3_length : (c350_t3).length = 1 := rfl
@[simp] theorem valSliceDirectPre_length : (valSliceDirectPre).length = 8 := rfl
@[simp] theorem valSliceStampTail_length : (valSliceStampTail).length = 8 := rfl
@[simp] theorem valSliceStampIte_length (o : Nat) : (valSliceStampIte o).length = 11 := by simp [valSliceStampIte]
@[simp] theorem valSliceDirect_length (o : Nat) : (valSliceDirect o).length = 19 := by simp [valSliceDirect]
@[simp] theorem valSliceLinkCode_length : (valSliceLinkCode).length = 11 := rfl
@[simp] theorem valSliceKindIte_length (o : Nat) : (valSliceKindIte o).length = 32 := by simp [valSliceKindIte]
@[simp] theorem valSliceWrite_length (o : Nat) : (valSliceWrite o).length = 33 := by simp [valSliceWrite]
@[simp] theorem c361_t2_length : (c361_t2).length = 1 := rfl
@[simp] theorem valGe250Choose_length (o : Nat) : (valGe250Choose o).length = 36 := by simp [valGe250Choose]
@[simp] theorem valGe250Ok_length (o : Nat) : (valGe250Ok o).length = 54 := by simp [valGe250Ok]
@[simp] theorem c233_t2_length : (c233_t2).length = 1 := rfl
@[simp] theorem val233to361Ite_length (o : Nat) : (val233to361Ite o).length = 71 := by simp [val233to361Ite]
@[simp] theorem val233to361Ok_length (o : Nat) : (val233to361Ok o).length = 72 := by simp [val233to361Ok]
@[simp] theorem valGe232Ok_length (o : Nat) : (valGe232Ok o).length = 99 := by simp [valGe232Ok]
@[simp] theorem valGe232Ite_length (o : Nat) : (valGe232Ite o).length = 115 := by simp [valGe232Ite]
@[simp] theorem valGe232_length (o : Nat) : (valGe232 o).length = 116 := by simp [valGe232]
@[simp] theorem c232_t2_length : (c232_t2).length = 1 := rfl
@[simp] theorem valLt400Ite_length (o : Nat) : (valLt400Ite o).length = 284 := by simp [valLt400Ite]
@[simp] theorem valLt400_length (o : Nat) : (valLt400 o).length = 285 := by simp [valLt400]
@[simp] theorem enterRowPushCode_length : (enterRowPushCode).length = 7 := rfl
@[simp] theorem enterRowPushIte_length (o : Nat) : (enterRowPushIte o).length = 9 := by simp [enterRowPushIte]
@[simp] theorem enterRowLoadMeta_length : (enterRowLoadMeta).length = 3 := rfl
@[simp] theorem enterKind1Pre_length : (enterKind1Pre).length = 4 := rfl
@[simp] theorem enterKind1Init_length : (enterKind1Init).length = 7 := rfl
@[simp] theorem enterKind1Ite_length (o : Nat) : (enterKind1Ite o).length = 10 := by simp [enterKind1Ite]
@[simp] theorem enterKind1_length (o : Nat) : (enterKind1 o).length = 14 := by simp [enterKind1]
@[simp] theorem enterKind2Pre_length : (enterKind2Pre).length = 4 := rfl
@[simp] theorem enterKind2Init_length : (enterKind2Init).length = 5 := rfl
@[simp] theorem enterKind2Ite_length (o : Nat) : (enterKind2Ite o).length = 8 := by simp [enterKind2Ite]
@[simp] theorem enterKind2_length (o : Nat) : (enterKind2 o).length = 12 := by simp [enterKind2]
@[simp] theorem enterKind3_length : (enterKind3).length = 9 := rfl
@[simp] theorem enterKind8Pre_length : (enterKind8Pre).length = 4 := rfl
@[simp] theorem enterKind8Ge_length : (enterKind8Ge).length = 6 := rfl
@[simp] theorem enterKind8Lt_length : (enterKind8Lt).length = 10 := rfl
@[simp] theorem enterKind8Ite_length (o : Nat) : (enterKind8Ite o).length = 18 := by simp [enterKind8Ite]
@[simp] theorem enterKind8_length (o : Nat) : (enterKind8 o).length = 22 := by simp [enterKind8]
@[simp] theorem enterOneFlag_length : (enterOneFlag).length = 6 := rfl
@[simp] theorem enterKindDir_length : (enterKindDir).length = 7 := rfl
@[simp] theorem c8_t3_length : (c8_t3).length = 1 := rfl
@[simp] theorem enterKindGe8Ite_length (o : Nat) : (enterKindGe8Ite o).length = 15 := by simp [enterKindGe8Ite]
@[simp] theorem enterKindGe8_length (o : Nat) : (enterKindGe8 o).length = 16 := by simp [enterKindGe8]
@[simp] theorem enterKind1or2Ite_length (o : Nat) : (enterKind1or2Ite o).length = 28 := by simp [enterKind1or2Ite]
@[simp] theorem enterKind1or2_length (o : Nat) : (enterKind1or2 o).length = 29 := by simp [enterKind1or2]
@[simp] theorem c3_t3_length : (c3_t3).length = 1 := rfl
@[simp] theorem enterKindLt7Ite_length (o : Nat) : (enterKindLt7Ite o).length = 53 := by simp [enterKindLt7Ite]
@[simp] theorem enterKindLt7_length (o : Nat) : (enterKindLt7 o).length = 54 := by simp [enterKindLt7]
@[simp] theorem c7_t3_length : (c7_t3).length = 1 := rfl
@[simp] theorem enterKindNot3Ite_length (o : Nat) : (enterKindNot3Ite o).length = 72 := by simp [enterKindNot3Ite]
@[simp] theorem enterKindNot3_length (o : Nat) : (enterKindNot3 o).length = 73 := by simp [enterKindNot3]
@[simp] theorem enterKindTreeIte_length (o : Nat) : (enterKindTreeIte o).length = 84 := by simp [enterKindTreeIte]
@[simp] theorem enterKindTree_length (o : Nat) : (enterKindTree o).length = 85 := by simp [enterKindTree]
@[simp] theorem enterRowOk_length (o : Nat) : (enterRowOk o).length = 97 := by simp [enterRowOk]
@[simp] theorem enterRowSubIte_length (o : Nat) : (enterRowSubIte o).length = 113 := by simp [enterRowSubIte]
@[simp] theorem enterRowSub_length (o : Nat) : (enterRowSub o).length = 114 := by simp [enterRowSub]
@[simp] theorem c399_t2_length : (c399_t2).length = 1 := rfl
@[simp] theorem valDispIte_length (o : Nat) : (valDispIte o).length = 401 := by simp [valDispIte]
@[simp] theorem valDisp_length (o : Nat) : (valDisp o).length = 402 := by simp [valDisp]
@[simp] theorem c0_t3_length : (c0_t3).length = 1 := rfl
@[simp] theorem termMergeIte_length (o : Nat) : (termMergeIte o).length = 36 := by simp [termMergeIte]
@[simp] theorem termKeyIte_length (o : Nat) : (termKeyIte o).length = 317 := by simp [termKeyIte]
@[simp] theorem termValIte_length (o : Nat) : (termValIte o).length = 404 := by simp [termValIte]
@[simp] theorem spqrTermArm_length (o : Nat) : (spqrTermArm o).length = 758 := by simp [spqrTermArm]
@[simp] theorem spqrByteIte_length (o : Nat) : (spqrByteIte o).length = 787 := by simp [spqrByteIte]
@[simp] theorem spqrBody_length (o : Nat) : (spqrBody o).length = 869 := by simp [spqrBody]
@[simp] theorem spqrLoop_length (o : Nat) : (spqrLoop o).length = 871 := by simp [spqrLoop]
@[simp] theorem proHdr_length (w dst : Nat) : (proHdr w dst).length = 23 := rfl
@[simp] theorem proZ8_length : (proZ8).length = 16 := rfl
@[simp] theorem proZ9_length : (proZ9).length = 17 := rfl
@[simp] theorem proZLoop_length (o : Nat) : (proZLoop o).length = 19 := by simp [proZLoop]
@[simp] theorem proMeta_length : (proMeta).length = 27 := rfl
@[simp] theorem proMaskSetupA_length : (proMaskSetupA).length = 24 := rfl
@[simp] theorem proMaskSetupB_length : (proMaskSetupB).length = 28 := rfl
@[simp] theorem proMaskInit_length : (proMaskInit).length = 8 := rfl
@[simp] theorem proWriteUnk_length : (proWriteUnk).length = 16 := rfl
@[simp] theorem proInnerPre_length : (proInnerPre).length = 1 := rfl
@[simp] theorem proInnerIte_length (o : Nat) : (proInnerIte o).length = 34 := by simp [proInnerIte]
@[simp] theorem proInnerPost_length : (proInnerPost).length = 2 := rfl
@[simp] theorem proInnerBody_length (o : Nat) : (proInnerBody o).length = 37 := by simp [proInnerBody]
@[simp] theorem proInner15_length (o : Nat) : (proInner15 o).length = 39 := by simp [proInner15]
@[simp] theorem proOuterMid_length : (proOuterMid).length = 2 := rfl
@[simp] theorem proOuterPost_length : (proOuterPost).length = 2 := rfl
@[simp] theorem proOuterBody_length (o : Nat) : (proOuterBody o).length = 59 := by simp [proOuterBody]
@[simp] theorem proOuter21_length (o : Nat) : (proOuter21 o).length = 61 := by simp [proOuter21]
@[simp] theorem proRow3Pre_length : (proRow3Pre).length = 5 := rfl
@[simp] theorem proRow3Body_length : (proRow3Body).length = 4 := rfl
@[simp] theorem proRow3Lp_length (o : Nat) : (proRow3Lp o).length = 6 := by simp [proRow3Lp]
@[simp] theorem proRow3_length (o : Nat) : (proRow3 o).length = 11 := by simp [proRow3]
@[simp] theorem proFin_length (w : Nat) : (proFin w).length = 25 := rfl
@[simp] theorem proPatch1_length : (proPatch1).length = 24 := rfl
@[simp] theorem proPatch2_length : (proPatch2).length = 24 := rfl
@[simp] theorem proPatch3_length : (proPatch3).length = 24 := rfl
@[simp] theorem proPatch4_length : (proPatch4).length = 24 := rfl
@[simp] theorem proPatch5_length : (proPatch5).length = 24 := rfl
@[simp] theorem proPatch6_length : (proPatch6).length = 24 := rfl
@[simp] theorem proPatch7_length : (proPatch7).length = 24 := rfl
@[simp] theorem proPatch8_length : (proPatch8).length = 24 := rfl
@[simp] theorem proPatch9_length : (proPatch9).length = 24 := rfl
@[simp] theorem proPatch10_length : (proPatch10).length = 24 := rfl
@[simp] theorem proPatch11_length : (proPatch11).length = 24 := rfl
@[simp] theorem proPatch12_length : (proPatch12).length = 24 := rfl
@[simp] theorem proPatch13_length : (proPatch13).length = 24 := rfl
@[simp] theorem proPatch14_length : (proPatch14).length = 24 := rfl
@[simp] theorem proPatch15_length : (proPatch15).length = 24 := rfl
@[simp] theorem proPatch16_length : (proPatch16).length = 20 := rfl
@[simp] theorem proSetup_length (w dst o : Nat) : (proSetup w dst o).length = 201 := by simp [proSetup]
@[simp] theorem proPatchAll_length : (proPatchAll).length = 192 := by simp [proPatchAll]
@[simp] theorem proPatchRest_length : (proPatchRest).length = 188 := by simp [proPatchRest]
@[simp] theorem spqrPrologue_length (w dst o : Nat) : (spqrPrologue w dst o).length = 606 := by simp [spqrPrologue]
@[simp] theorem postChk_length : (postChk).length = 18 := rfl
@[simp] theorem postErr_length : (postErr).length = 7 := rfl
@[simp] theorem postNorm95Pre_length : (postNorm95Pre).length = 3 := rfl
@[simp] theorem postNorm95Clr_length : (postNorm95Clr).length = 7 := rfl
@[simp] theorem postNormSet1_length : (postNormSet1).length = 2 := rfl
@[simp] theorem postNorm95Ite_length (o : Nat) : (postNorm95Ite o).length = 11 := by simp [postNorm95Ite]
@[simp] theorem postNorm95_length (o : Nat) : (postNorm95 o).length = 14 := by simp [postNorm95]
@[simp] theorem postNorm99Pre_length : (postNorm99Pre).length = 3 := rfl
@[simp] theorem postNorm99Clr_length : (postNorm99Clr).length = 4 := rfl
@[simp] theorem postNorm99Ite_length (o : Nat) : (postNorm99Ite o).length = 8 := by simp [postNorm99Ite]
@[simp] theorem postNorm99_length (o : Nat) : (postNorm99 o).length = 11 := by simp [postNorm99]
@[simp] theorem postProtect_length : (postProtect).length = 14 := rfl
@[simp] theorem postLoop82Init_length : (postLoop82Init).length = 4 := rfl
@[simp] theorem postLoop82Pre_length : (postLoop82Pre).length = 2 := rfl
@[simp] theorem postLoop82Clr_length : (postLoop82Clr).length = 1 := rfl
@[simp] theorem postLoop82Ite_length (o : Nat) : (postLoop82Ite o).length = 3 := by simp [postLoop82Ite]
@[simp] theorem postLoop82Adv_length : (postLoop82Adv).length = 3 := rfl
@[simp] theorem postLoop82Body_length (o : Nat) : (postLoop82Body o).length = 8 := by simp [postLoop82Body]
@[simp] theorem postLoop82Lp_length (o : Nat) : (postLoop82Lp o).length = 10 := by simp [postLoop82Lp]
@[simp] theorem postLoop82_length (o : Nat) : (postLoop82 o).length = 14 := by simp [postLoop82]
@[simp] theorem postGenGt1_length (o : Nat) : (postGenGt1 o).length = 53 := by simp [postGenGt1]
@[simp] theorem postOkPre_length : (postOkPre).length = 3 := rfl
@[simp] theorem postOkGenIte_length (o : Nat) : (postOkGenIte o).length = 55 := by simp [postOkGenIte]
@[simp] theorem postFinOk_length : (postFinOk).length = 11 := rfl
@[simp] theorem postOkBody_length (o : Nat) : (postOkBody o).length = 69 := by simp [postOkBody]
@[simp] theorem postTopIte_length (o : Nat) : (postTopIte o).length = 78 := by simp [postTopIte]
@[simp] theorem spqrPostCheck_length (o : Nat) : (spqrPostCheck o).length = 96 := by simp [spqrPostCheck]
@[simp] theorem spqrParseBlock_length (w dst o : Nat) : (spqrParseBlock w dst o).length = 1573 := by simp [spqrParseBlock]

section SmallProofs

private theorem sp_spqrPrologue {N w dst o : Nat} (hN : 912 ≤ N) (hwN : w ≤ N) (hd : dst ≤ N)
    (ho : o + 606 ≤ N) : SmallP N (spqrPrologue w dst o) := by
  smallP_auto

private theorem sp_keyDisp {N o : Nat} (hN : 912 ≤ N) (ho : o + 315 ≤ N) :
    SmallP N (keyDisp o) := by
  smallP_auto

private theorem sp_valDisp {N o : Nat} (hN : 912 ≤ N) (ho : o + 402 ≤ N) :
    SmallP N (valDisp o) := by
  smallP_auto

private theorem sp_spqrPostCheck {N o : Nat} (hN : 912 ≤ N) (ho : o + 96 ≤ N) :
    SmallP N (spqrPostCheck o) := by
  smallP_auto

private theorem sp_spqrLoop {N o : Nat} (hN : 912 ≤ N) (ho : o + 871 ≤ N) :
    SmallP N (spqrLoop o) := by
  refine smallP_loopCode _ _ _ ?_ (by simp; omega)
  refine smallP_append.mpr ⟨smallP_append.mpr ⟨smallP_append.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · smallP_auto
  · smallP_auto
  · refine smallP_iteCode _ _ _ _ (by smallP_auto) ?_ (by simp; omega)
    refine smallP_append.mpr ⟨smallP_append.mpr ⟨smallP_append.mpr ⟨by smallP_auto, by smallP_auto⟩,
      smallP_iteCode _ _ _ _ trivial (sp_keyDisp hN (by omega)) (by simp; omega)⟩,
      smallP_iteCode _ _ _ _ trivial (sp_valDisp hN (by omega)) (by simp; omega)⟩
  · smallP_auto

theorem sp_spqrParseBlock {N w dst o : Nat} (hwN : w ≤ N) (hd : dst ≤ N)
    (ho : o + 1573 ≤ N) : SmallP N (spqrParseBlock w dst o) :=
  smallP_append.mpr ⟨smallP_append.mpr
    ⟨sp_spqrPrologue (by omega) hwN hd (by omega), sp_spqrLoop (by omega) (by omega)⟩,
    sp_spqrPostCheck (by omega) (by omega)⟩

end SmallProofs

theorem wideSum_spqrParseBlock {N w dst o : Nat} (hwN : w ≤ N) (hd : dst ≤ N)
    (ho : o + 1573 ≤ N) : wideSum N (spqrParseBlock w dst o) = 0 :=
  wideSum_of_smallP (by omega) (sp_spqrParseBlock hwN hd ho)

end RamCode

/-! ## 4. Shared Word-RAM state & `21 × 128` `KeyTableAt` invariants for parallel `DetB` -/

section RamInv

section LoopCombinator

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

/-- Direct counted loop `DetB` rule by induction on `K` (requires NO `readState` / `κ` witness!). -/
theorem det_loopInd {o lb : Nat} (tB : Nat → Nat) (cnd : RAMCond numRegs)
    (Inv : Nat → RAMCfg numRegs → Prop)
    (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hB : ∀ k, ∃ g, DetB (spec := spec) w M p (o + 1) lb (Inv (k + 1)) g
      (fun _ c' => Inv k c') (tB k)) :
    ∀ K, ∃ g, DetB (spec := spec) w M p o (lb + 2) (Inv K) g (fun _ c' => Inv 0 c') (loopT tB K)
  | 0 => by
    have h0 := (spec_branch (spec := spec) (w := w) (M := M) (o := o) cnd (o + lb + 2) hbr
      (by omega)).mono (Pre' := fun c => c.pc = o ∧ Inv 0 c) (fun _ h => h.1)
      (fun _ _ _ h => h) le_rfl
    have h1 := CodeSpec.widen (lo := o) (hi := o + (lb + 2)) ⟨le_rfl, by omega⟩ h0
      (fun c c' ⟨hc, hI0⟩ h => by
        rw [h, hcnd0 c hc hI0]; simp only [ite_true, goto_pc, InR]; omega)
    have h2 : CodeSpec w M p o (o + (lb + 2)) (fun c => c.pc = o ∧ Inv 0 c)
        (fun _ c' => c'.pc = o + (lb + 2) ∧ Inv 0 c') (loopT tB 0)
        (fun c => pure (some (goto c (o + lb + 2)))) :=
      (h1.mono (fun _ h => h)
        (fun c c' ⟨hc, hI0⟩ h => by
          subst h; rw [hcnd0 c hc hI0]; exact ⟨by simp; omega, hInv 0 c _ hI0⟩)
        (by simp [loopT_zero])).congr_f
        (fun c ⟨hc, hI0⟩ => by simp [hcnd0 c hc hI0])
    exact ⟨fun c => goto c (o + lb + 2), det_of h2⟩
  | K + 1 => by
    obtain ⟨gTail, hTail⟩ := det_loopInd tB cnd Inv hbr hj hInv hcnd0 hcndS hB K
    obtain ⟨gBK, hBK⟩ := hB K
    have hBK_cs : CodeSpec w M p (o + 1) (o + 1 + lb)
        (fun c => c.pc = o + 1 ∧ Inv (K + 1) c)
        (fun _ c' => c'.pc = o + 1 + lb ∧ Inv K c') (tB K)
        (fun c => pure (some (gBK c))) :=
      hBK.mono (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.2⟩) le_rfl
    have hBJ := jumpAfter hBK_cs hj (by simp only [InR]; omega)
    have hTail_cs : CodeSpec w M p o (o + (lb + 2))
        (fun c => c.pc = o ∧ Inv K c)
        (fun _ c' => c'.pc = o + (lb + 2) ∧ Inv 0 c') (loopT tB K)
        (fun c => pure (some (gTail c))) :=
      hTail.mono (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.2⟩) le_rfl
    have hC := CodeSpec.seq' (lo := o) (hi := o + (lb + 2)) ⟨by omega, by omega⟩ hBJ hTail_cs
      (fun _ _ _ ⟨h1, c'', h2, heq⟩ => ⟨h1, heq ▸ hInv K c'' o h2⟩)
    have hA := (spec_branch (spec := spec) (w := w) (M := M) (o := o) cnd (o + lb + 2) hbr
      (by omega)).mono (Pre' := fun c => c.pc = o ∧ Inv (K + 1) c) (fun _ h => h.1)
      (fun _ _ _ h => h) le_rfl
    have hAll : CodeSpec w M p o (o + (lb + 2)) (fun c => c.pc = o ∧ Inv (K + 1) c)
        (fun _ c' => c'.pc = o + (lb + 2) ∧ Inv 0 c') (loopT tB (K + 1))
        (fun c => pure (some (gTail (goto (gBK (goto c (o + 1))) o)))) :=
      ((CodeSpec.seq' ⟨le_rfl, by omega⟩ hA hC (fun c c' ⟨hc, hK⟩ h => by
          subst h; rw [hcndS K c hc hK]; exact ⟨by simp, hInv _ c _ hK⟩)).congr_f
        (fun c ⟨hc, hK⟩ => by
          simp only [hcndS K c hc hK, Bool.false_eq_true, ite_false, obind_pure_some])).mono
        (fun _ h => h)
        (fun _ _ _ ⟨_, _, _, _, h⟩ => h)
        (by rw [loopT_succ]; omega)
    exact ⟨fun c => gTail (goto (gBK (goto c (o + 1))) o), det_of hAll⟩

/-- Wrapper around `det_loopInd` extracting `.branch` and `.jump` directly from `BlockAt p o (loopCode ...)`. -/
theorem det_loopBlock {o lb : Nat} (tB : Nat → Nat) (cnd : RAMCond numRegs)
    (body : List (RAMInstr numRegs)) (Inv : Nat → RAMCfg numRegs → Prop)
    (hb : BlockAt p o (loopCode cnd body o))
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hB : ∀ k, ∃ g, DetB (spec := spec) w M p (o + 1) lb (Inv (k + 1)) g
      (fun _ c' => Inv k c') (tB k))
    (K : Nat) (hlb : body.length = lb := by simp; try omega) :
    ∃ g, DetB (spec := spec) w M p o (lb + 2) (Inv K) g (fun _ c' => Inv 0 c') (loopT tB K) := by
  subst hlb
  have hb' : BlockAt p o
      ([RAMInstr.branch cnd (o + body.length + 2)] ++ (body ++ [RAMInstr.jump o])) := hb
  exact det_loopInd tB cnd Inv hb'.left.singleton hb'.right.right.singleton
    hInv hcnd0 hcndS hB K

end LoopCombinator

/-- Row index `0 .. 20` in the `21 × 128` `keyTable` for `(ctx, vt)`. -/
@[expose] def rowOf (ctx vt : Nat) : Nat :=
  if ctx ≤ 6 then ctx
  else if ctx = 7 then
    let e := v1EncTag vt
    let d := v1DecTag vt
    if e = 0 ∧ d = 0 then 7
    else if e = 2 ∧ d = 0 then 8
    else if e = 0 ∧ d = 2 then 9
    else if e = 0 ∧ d = 3 then 10
    else 11
  else if ctx = 8 ∨ ctx = 9 then ctx + 4
  else if ctx = 10 then
    let mb := v1MaxBytesTag vt
    if mb ≤ 2 then 14
    else if mb = 3 then 15
    else if mb = 4 then 16
    else 17
  else ctx + 7

theorem rowOf_le_twenty {ctx vt : Nat} (hc : ctx ≤ 13) : rowOf ctx vt ≤ 20 := by
  unfold rowOf; dsimp only; split_ifs <;> omega

theorem rowOf_lt_seven {ctx vt1 vt2 : Nat} (hc : ctx ≤ 6) :
    rowOf ctx vt1 = rowOf ctx vt2 := by
  simp [rowOf, hc]

@[expose] def encMTMode3 (auxBase tgt vt : Nat) : Nat :=
  if tgt ≤ 6 then
    if tgt = 1 then auxBase + 128 * 1
    else if tgt = 2 then auxBase + 128 * 2
    else if tgt = 3 then auxBase + 128 * 3
    else if tgt = 4 then auxBase + 128 * 4
    else if tgt = 5 then 233
    else auxBase + 128 * 6
  else
    if tgt = 7 then 220 + vt
    else if tgt = 8 then auxBase + 128 * 12
    else if tgt = 9 then auxBase + 128 * 13
    else if tgt = 10 then 232
    else if tgt = 11 then auxBase + 128 * 18
    else if tgt = 12 then auxBase + 128 * 19
    else auxBase + 128 * 20

theorem encMTMode3_pos (auxBase tgt vt : Nat) : 0 < encMTMode3 auxBase tgt vt := by
  unfold encMTMode3; split_ifs <;> omega

/-- Register `rMode` encoding of `(s.mode, s.target, s.nextVarTag)` relative to `auxBase`. -/
@[expose] def encMT (auxBase : Nat) (s : SpqrMState) : Nat :=
  if s.mode = 0 then 0
  else if s.mode = 1 then 103
  else if s.mode = 2 then 361
  else if s.mode = 3 then encMTMode3 auxBase s.target s.nextVarTag
  else if s.mode = 4 then
    if 20 ≤ s.target ∧ s.target < 80 then
      if (s.target - 20) % 12 = 1 then 212 else 218
    else 110 + s.target
  else if s.mode = 5 then
    if s.target = 12 then 105 else if s.target = 15 then 106 else 107
  else if s.mode = 6 then 104
  else if s.mode = 7 then
    if 20 ≤ s.target ∧ s.target < 80 then
      350 + (s.target - 20) % 12
    else 250 + s.target
  else
    if s.target = 0 then 97 else if s.target = 1 then 98 else 102

theorem encMT_pos_of_ne_zero {auxBase : Nat} {s : SpqrMState} (h0 : s.mode ≠ 0) :
    0 < encMT auxBase s := by
  have hm3 := encMTMode3_pos auxBase s.target s.nextVarTag
  unfold encMT
  rw [ite_eq_right h0]
  by_cases h1 : s.mode = 1
  · rw [ite_eq_left h1]; decide
  · rw [ite_eq_right h1]
    by_cases h2 : s.mode = 2
    · rw [ite_eq_left h2]; decide
    · rw [ite_eq_right h2]; split_ifs <;> omega

theorem encMT_eq_zero_iff {auxBase : Nat} {s : SpqrMState} (_hm : s.mode ≤ 8) :
    encMT auxBase s = 0 ↔ s.mode = 0 := by
  by_cases h0 : s.mode = 0
  · simp [encMT, h0]
  · have hp := encMT_pos_of_ne_zero (auxBase := auxBase) h0
    omega

/-- Register `rAcc` encoding: active row pointer when `grpDepth = 0`, else `152 + grpDepth`. -/
@[expose] def encCtx (auxBase : Nat) (s : SpqrMState) : Nat :=
  if s.grpDepth = 0 then auxBase + 128 * rowOf s.ctx (s.slots 81)
  else 152 + s.grpDepth

/-- Pure specification of unknown wire-type dispatch `[103, 3, 361, 1, 0, 2, 0, 0]`. -/
@[expose] def unkWtEntry (wt : Nat) : Nat :=
  if wt = 0 then 103
  else if wt = 1 then 3
  else if wt = 2 then 361
  else if wt = 3 then 1
  else if wt = 5 then 2
  else 0

/-- Pure specification of cell `(r, key)` (`r ≤ 20`, `key < 126`) in the `21 × 128` `keyTable`. -/
@[expose] def keyTableCell (auxBase r key : Nat) : Nat :=
  if key < 8 then 0
  else
    let tag := key >>> 3
    let wt := key &&& 7
    let unk := unkWtEntry wt
    let reqVar (v : Nat) := if wt = 0 then v else 0
    let reqLen (v : Nat) := if wt = 2 then v else 0
    if r = 0 then
      if tag = 1 then reqLen (auxBase + 128 * 1)
      else if tag = 2 then reqLen (auxBase + 128 * 2)
      else if tag = 3 then reqLen (auxBase + 128 * 3)
      else unk
    else if r = 1 then
      if tag = 1 then reqLen 252
      else if tag = 2 then reqVar 114
      else if tag = 3 then reqVar 115
      else if tag = 4 then reqLen (auxBase + 128 * 4)
      else unk
    else if r = 2 then
      if tag = 1 then reqVar 121
      else if tag = 2 then reqVar 105
      else if tag = 3 then reqLen (auxBase + 128 * 6)
      else if tag = 4 then reqLen 263
      else if tag = 5 then reqVar 106
      else if tag = 6 then reqLen 233
      else unk
    else if r = 3 then
      if tag ≤ 11 then reqLen (220 + tag) else unk
    else if r = 4 then
      if tag = 1 then reqVar 117 else if tag = 2 then reqVar 118 else unk
    else if r = 5 then
      if tag = 1 then reqVar 127 else if tag = 2 then reqVar 128 else unk
    else if r = 6 then
      if tag = 1 then reqLen (auxBase + 128 * 12)
      else if tag = 2 then reqLen (auxBase + 128 * 13)
      else unk
    else if r = 7 then
      if tag = 1 then reqLen 232 else unk
    else if r = 8 then
      if tag = 1 then reqLen 232
      else if tag = 2 then reqLen (auxBase + 128 * 18)
      else unk
    else if r = 9 then
      if tag = 1 then reqLen 232
      else if tag = 2 then reqLen (auxBase + 128 * 19)
      else unk
    else if r = 10 then
      if tag = 1 then reqLen 232
      else if tag = 3 then reqLen (auxBase + 128 * 19)
      else unk
    else if r = 11 then
      if tag = 1 then reqLen 232
      else if tag = 2 then reqLen (auxBase + 128 * 18)
      else if tag = 3 then reqLen (auxBase + 128 * 19)
      else unk
    else if r = 12 then
      if tag = 1 then reqVar 212
      else if tag = 2 then reqLen 352
      else if tag = 3 then reqLen 354
      else unk
    else if r = 13 then
      if tag = 1 then reqVar 218
      else if tag = 2 then reqLen 358
      else if tag = 3 then reqLen 360
      else unk
    else if r = 14 then
      if tag = 1 then reqVar 107
      else if tag = 2 then reqLen (auxBase + 128 * 20)
      else unk
    else if r = 15 then
      if tag = 1 then reqVar 107
      else if tag = 2 then reqLen (auxBase + 128 * 20)
      else if tag = 3 then reqLen 339
      else unk
    else if r = 16 then
      if tag = 1 then reqVar 107
      else if tag = 2 then reqLen (auxBase + 128 * 20)
      else if tag = 3 then reqLen 339
      else if tag = 4 then reqLen 341
      else unk
    else if r = 17 then
      if tag = 1 then reqVar 107
      else if tag = 2 then reqLen (auxBase + 128 * 20)
      else if tag = 3 then reqLen 339
      else if tag = 4 then reqLen 341
      else if tag = 5 then reqLen 343
      else unk
    else if r = 18 then
      if tag = 1 then reqVar 206
      else if tag = 2 then reqLen 97
      else if tag = 3 then reqLen 98
      else unk
    else if r = 19 then
      if tag = 1 then reqVar 210
      else if tag = 2 then reqVar 211
      else if tag = 3 then reqLen 102
      else if tag = 4 then reqVar 104
      else unk
    else
      if tag = 1 then reqLen 335
      else if tag = 2 then reqLen 337
      else unk

/-- Row metadata `mem[auxBase + 128 * r + 126]` driving `enterKindTree`. -/
@[expose] def rowMeta126 (r : Nat) : Nat :=
  if r = 18 then 1
  else if r = 19 then 2
  else if r = 20 then 3
  else if r = 6 then 4
  else if 1 ≤ r ∧ r ≤ 5 then 8
  else if r = 12 then 20
  else if r = 13 then 26
  else 0

/-- Presence-flag slot offset `mem[auxBase + 128 * r + 127] = hp + rowFlagSlot r` for `r ∈ 1..5`. -/
@[expose] def rowFlagSlot (r : Nat) : Nat :=
  if r = 1 then 1
  else if r = 2 then 10
  else if r = 3 then 80
  else if r = 4 then 6
  else 16

/-- Immutable `21 × 128` dispatch table and cached row-pointer tables initialized by `spqrPrologue`. -/
structure KeyTableAt (mem : Nat → Nat) (hp auxBase : Nat) : Prop where
  aux_cached : mem (hp + 118) = auxBase
  unk_cached : mem (hp + 254) = auxBase + 912
  uc_cached  : mem (hp + 255) = auxBase + 2688
  unk_cells  : ∀ wt, wt < 8 → mem (auxBase + 912 + wt) = unkWtEntry wt
  key_cells  : ∀ r key, r ≤ 20 → key < 126 →
                 mem (auxBase + 128 * r + key) = keyTableCell auxBase r key
  meta_cells : ∀ r, r ≤ 20 → mem (auxBase + 128 * r + 126) = rowMeta126 r
  flag_cells : ∀ r, 1 ≤ r → r ≤ 5 → mem (auxBase + 128 * r + 127) = hp + rowFlagSlot r
  chk_ptrs   : ∀ vt, 1 ≤ vt → vt ≤ 11 → mem (hp + 118 + vt) = auxBase + 128 * rowOf 7 vt
  uc_ptrs    : ∀ vt, vt ≤ 11 → mem (auxBase + 2688 + vt) = auxBase + 128 * rowOf 10 vt

theorem KeyTableAt_upd {mem : Nat → Nat} {hp auxBase a v : Nat}
    (htbl : KeyTableAt mem hp auxBase) (haux : hp + 256 ≤ auxBase)
    (ha : a < hp + 118 ∨ (hp + 129 < a ∧ a ≠ hp + 254 ∧ a ≠ hp + 255 ∧ a < auxBase)) :
    KeyTableAt (Function.update mem a v) hp auxBase where
  aux_cached := by rw [Function.update_of_ne (by omega)]; exact htbl.aux_cached
  unk_cached := by rw [Function.update_of_ne (by omega)]; exact htbl.unk_cached
  uc_cached  := by rw [Function.update_of_ne (by omega)]; exact htbl.uc_cached
  unk_cells wt hwt := by rw [Function.update_of_ne (by omega)]; exact htbl.unk_cells wt hwt
  key_cells r key hr hk := by rw [Function.update_of_ne (by omega)]; exact htbl.key_cells r key hr hk
  meta_cells r hr := by rw [Function.update_of_ne (by omega)]; exact htbl.meta_cells r hr
  flag_cells r h1 h5 := by rw [Function.update_of_ne (by omega)]; exact htbl.flag_cells r h1 h5
  chk_ptrs vt h1 h11 := by rw [Function.update_of_ne (by omega)]; exact htbl.chk_ptrs vt h1 h11
  uc_ptrs vt h11 := by rw [Function.update_of_ne (by omega)]; exact htbl.uc_ptrs vt h11

/-- Memory layout of the 4-frame submessage stack in `mem[hp + 104 .. hp + 104 + 2 * d)`. -/
@[expose] def MsgStkMem (mem : Nat → Nat) (hp auxBase vt : Nat) :
    List (Nat × Nat) → Prop
  | [] => True
  | (pCtx, pEnd) :: rest =>
    mem (hp + 104 + 2 * rest.length) = auxBase + 128 * rowOf pCtx vt ∧
    mem (hp + 104 + 2 * rest.length + 1) = pEnd ∧
    MsgStkMem mem hp auxBase vt rest

theorem MsgStkMem_upd {mem : Nat → Nat} {hp auxBase vt a v : Nat}
    {stk : List (Nat × Nat)} (hms : MsgStkMem mem hp auxBase vt stk)
    (ha : a < hp + 104 ∨ hp + 104 + 2 * stk.length ≤ a) :
    MsgStkMem (Function.update mem a v) hp auxBase vt stk := by
  induction stk with
  | nil => trivial
  | cons hd tl ih =>
    rcases hd with ⟨pCtx, pEnd⟩
    simp only [List.length_cons] at ha
    obtain ⟨h1, h2, h3⟩ := hms
    refine ⟨?_, ?_, ih h3 (by omega)⟩
    · rw [Function.update_of_ne (by omega)]; exact h1
    · rw [Function.update_of_ne (by omega)]; exact h2

theorem MsgStkMem_vt_irrel {mem : Nat → Nat} {hp auxBase vt1 vt2 : Nat}
    {stk : List (Nat × Nat)} (hms : MsgStkMem mem hp auxBase vt1 stk)
    (hctx : ∀ pCtx pEnd, (pCtx, pEnd) ∈ stk → pCtx ≤ 6) :
    MsgStkMem mem hp auxBase vt2 stk := by
  induction stk with
  | nil => trivial
  | cons hd tl ih =>
    rcases hd with ⟨pCtx, pEnd⟩
    obtain ⟨h1, h2, h3⟩ := hms
    have hp6 : pCtx ≤ 6 := hctx pCtx pEnd (List.Mem.head _)
    rw [rowOf_lt_seven hp6 (vt2 := vt2)] at h1
    exact ⟨h1, h2, ih h3 (fun c e hm => hctx c e (List.Mem.tail _ hm))⟩

theorem SliceChain_mono_hi {mem : Nat → Nat} {lo hi1 hi2 : Nat} (hle : hi1 ≤ hi2) :
    ∀ {ptr : Nat} {xs : List SliceRef},
      SliceChain mem lo hi1 ptr xs → SliceChain mem lo hi2 ptr xs
  | _, [], h => h
  | _, _ :: _, ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, by omega, h3, h4, SliceChain_mono_hi hle h5⟩

theorem SliceChain_upd_out {mem : Nat → Nat} {lo hi a v : Nat} (ha : a < lo ∨ hi ≤ a) :
    ∀ {ptr : Nat} {xs : List SliceRef},
      SliceChain mem lo hi ptr xs → SliceChain (Function.update mem a v) lo hi ptr xs
  | _, [], h => h
  | _, _ :: _, ⟨h1, h2, h3, h4, h5⟩ => by
    refine ⟨h1, h2, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact h3
    · rw [Function.update_of_ne (by omega)]; exact h4
    · rw [Function.update_of_ne (by omega)]; exact SliceChain_upd_out ha h5

/-- Is-scalar-stamped-V1-slot predicate (`82..94, 96, 100, 101, 103`). -/
@[expose] def isV1ScalarSlot (k : Nat) : Prop :=
  (82 ≤ k ∧ k ≤ 94) ∨ k = 96 ∨ k = 100 ∨ k = 101 ∨ k = 103

/-- Generation-stamped V1 memory invariant across `mem[hp]`, `mem[hp + 80..103]`, `mem[hp + 131..152]`,
and the write-once `SliceChain` arena `[hp + 256, hpDyn)`. -/
structure SpqrV1MemRel (mem : Nat → Nat) (hp hpDyn : Nat) (s : SpqrMState) : Prop where
  gen_pos    : 1 ≤ mem hp ∧ mem hp ≤ 1 + s.pos
  slot80     : mem (hp + 80) = s.slots 80
  slot81     : mem (hp + 81) = s.slots 81
  stamps_le  : ∀ k, 82 ≤ k → k ≤ 103 → mem (hp + 49 + k) ≤ mem hp
  scalars    : ∀ k, isV1ScalarSlot k →
                 (mem (hp + 49 + k) = mem hp → mem (hp + k) = s.slots k) ∧
                 (mem (hp + 49 + k) < mem hp → s.slots k = 0 ∧ (mem hp = 1 → mem (hp + k) = 0))
  enc_le     : mem (hp + 95) ≤ mem hp
  enc_on     : s.slots 95 = 1 →
                 mem (hp + 95) = mem hp ∧
                 SliceChain mem (hp + 256) hpDyn (mem (hp + 97)) s.encPtsRev ∧
                 SliceChain mem (hp + 256) hpDyn (mem (hp + 98)) s.encPolysRev
  enc_off    : s.slots 95 = 0 →
                 mem (hp + 95) < mem hp ∧
                 (mem hp = 1 → mem (hp + 95) = 0 ∧ mem (hp + 97) = 0 ∧ mem (hp + 98) = 0)
  dec_le     : mem (hp + 99) ≤ mem hp
  dec_on     : s.slots 99 = 1 →
                 mem (hp + 99) = mem hp ∧
                 SliceChain mem (hp + 256) hpDyn (mem (hp + 102)) s.decPtsRev
  dec_off    : s.slots 99 = 0 →
                 mem (hp + 99) < mem hp ∧
                 (mem hp = 1 → mem (hp + 99) = 0 ∧ mem (hp + 102) = 0)

theorem SpqrV1MemRel_upd_nonV1 {mem : Nat → Nat} {hp hpDyn a v : Nat} {s : SpqrMState}
    (hv1 : SpqrV1MemRel mem hp hpDyn s)
    (ha : a ≠ hp ∧ (a < hp + 80 ∨ (hp + 103 < a ∧ (a < hp + 131 ∨ hp + 152 < a))) ∧
          (a < hp + 256 ∨ hpDyn ≤ a)) :
    SpqrV1MemRel (Function.update mem a v) hp hpDyn s where
  gen_pos := by rw [Function.update_of_ne (by omega)]; exact hv1.gen_pos
  slot80 := by rw [Function.update_of_ne (by omega)]; exact hv1.slot80
  slot81 := by rw [Function.update_of_ne (by omega)]; exact hv1.slot81
  stamps_le k hk1 hk2 := by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hv1.stamps_le k hk1 hk2
  scalars k hk := by
    have hk_rng : 82 ≤ k ∧ k ≤ 103 := by unfold isV1ScalarSlot at hk; omega
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    exact hv1.scalars k hk
  enc_le := by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hv1.enc_le
  enc_on h95 := by
    obtain ⟨he, hc1, hc2⟩ := hv1.enc_on h95
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact ⟨he, SliceChain_upd_out ha.2.2 hc1, SliceChain_upd_out ha.2.2 hc2⟩
  enc_off h95 := by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hv1.enc_off h95
  dec_le := by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hv1.dec_le
  dec_on h99 := by
    obtain ⟨hd, hc3⟩ := hv1.dec_on h99
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    exact ⟨hd, SliceChain_upd_out ha.2.2 hc3⟩
  dec_off h99 := by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    exact hv1.dec_off h99

/-- Complete Word-RAM loop invariant matching `s : SpqrMState` at scratch base `hp`
with `auxBase = hp + 400 + 3 * topEnd` (parameterized by `(queries, regs, mem)` so `goto` is defeq!). -/
structure SpqrCoreInv (w fp hp x topEnd q0 : Nat) (m0 : Nat → Nat) (s : SpqrMState)
    (queries : Nat) (regs : Fin numRegs → Nat) (mem : Nat → Nat) : Prop where
  queries_eq : queries = q0
  reg_hp     : regs regHp = hp
  hp_dyn_lo  : hp + 256 ≤ regs regFp
  hp_dyn_hi  : regs regFp ≤ hp + 256 + 3 * s.pos
  reg_w      : regs rW = w
  reg_mask   : regs rMask = 2 ^ w - 1
  reg_end    : regs rEnd = hp + 104 + 2 * s.msgDepth
  reg_pos    : regs rPos = s.pos
  reg_depth  : regs rDepth = s.curEnd
  reg_mode   : regs rMode = encMT (hp + 400 + 3 * topEnd) s
  reg_acc    : regs rAcc = encCtx (hp + 400 + 3 * topEnd) s
  reg_shift  : regs rShift = s.shift
  mem_low    : ∀ addr, addr < hp → mem addr = m0 addr
  vn_slots   : ∀ k, 1 ≤ k → k ≤ 8 → mem (hp + k) = s.slots k
  ch_slots   : ∀ k, 10 ≤ k → k ≤ 67 → mem (hp + k) = s.slots k
  acc_slot   : mem (hp + 9) = s.acc
  err_slot   : mem (hp + 112) = s.err
  saved_ctx  : s.grpDepth ≠ 0 →
                 mem (hp + 113) =
                   (hp + 400 + 3 * topEnd) + 128 * rowOf s.ctx (s.slots 81)
  top_slot   : mem (hp + 114) = topEnd
  fp_slot    : mem (hp + 115) = fp
  link_slot  : mem (hp + 116) = hp + 12 * s.curLinkIdx
  x1_slot    : mem (hp + 117) = x + 1
  msg_stk    : MsgStkMem mem hp (hp + 400 + 3 * topEnd) (s.slots 81) s.msgStk
  grp_stk    : ∀ j, 1 ≤ j → j ≤ s.grpDepth →
                 mem (hp + 152 + j) = ((s.grpStk.getD (s.grpDepth - j) 0) <<< 3) ||| 4
  v1_rel     : SpqrV1MemRel mem hp (regs regFp) s
  tbl_rel    : KeyTableAt mem hp (hp + 400 + 3 * topEnd)

/-- Full loop-head invariant (including pure invariants and cached bit-reader sync when `pos < topEnd`). -/
@[expose] def SpqrStateInv (w fp hp x topEnd q0 : Nat) (m0 : Nat → Nat) (s : SpqrMState)
    (c : RAMCfg numRegs) : Prop :=
  SpqrMInv topEnd s ∧
  spqrAuthInv s ∧
  spqrUcSliceInv s ∧
  spqrTargetCtxInv s ∧
  spqrFusedInv s ∧
  SpqrCoreInv w fp hp x topEnd q0 m0 s c.queries c.data.regs c.data.mem ∧
  (s.pos < topEnd → SmBufSync w x m0 s.pos c)

theorem spqrStateInv_goto {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {s : SpqrMState}
    (c : RAMCfg numRegs) (pc' : Nat) (h : SpqrStateInv w fp hp x topEnd q0 m0 s c) :
    SpqrStateInv w fp hp x topEnd q0 m0 s (goto c pc') := h

end RamInv

end Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse
