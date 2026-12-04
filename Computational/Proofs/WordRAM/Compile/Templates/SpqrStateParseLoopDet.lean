/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseKeyDet -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseValDet -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrCore
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac

/-!
# `DetB` Proofs for Loop Body & Outer Loop (`SpqrStateParseLoopDet`, lane L1d)

Untrusted. Composes `readByte_det`, `spqrContArm_det`, `spqrMergeShiftBlock_det`, `keyDisp_det`,
`keyDisp_err_zero_det`, `valDisp_det`, and `spqrPopTail_det` into `spqrBody_det`, and lifts it
across `K := spqrMacroRem bs bs.length (spqrMInit bs.length)` iterations via `det_loopBlock` to
prove `spqrLoop_det`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseLoopDet

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMCond Fits)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll
  execs_cons execs_nil execs_queries)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length fits_64)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes (SpqrMState spqrMInit spqrMFail
  spqrSkipNonEnd spqrDispatchSchema spqrFinishKey spqrFinishVal spqrMStep spqrMRunAux)
open Computational.Proofs.WordRAM.Compile.Templates.SignalMsgParse (rW rMask
  rEnd rPos rDepth rMode rAcc rShift t1 t2 t3 readByteBlock readByteBlock_length
  det_mono_len ite_true_det1 ite_false_detP ite_else_block ite_then_block
  SmBufSync readByte_det)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse (
  OrderedEnds validMsgTiers_len SpqrMInv spqrMInv_curEnd_le spqrMInit_inv spqrMFail_inv
  spqrMStep_preserves spqrPopAll spqrMacroStep spqrMacroStep_preserves spqrMacroRem
  spqrMacroRem_step spqrMacroIter spqrMacroIter_succ_right spqrMacroIter_spec
  spqrMacroIter_full_eq spqrUcSliceInv spqrMStep_ucSliceInv spqrMacroStep_ucSliceInv
  spqrAuthInv spqrMStep_authInv spqrMacroStep_authInv spqrTargetCtxInv
  spqrMStep_targetCtxInv spqrMacroStep_targetCtxInv spqrFusedInv spqrMacroStep_fusedInv
  c128_t2 c0_t3 spqrContArm spqrMergeShiftBlock keyDisp valDisp
  termMergeIte termKeyIte termValIte spqrTermArm spqrByteIte spqrPopTail spqrBody spqrLoop
  c128_t2_length c0_t3_length spqrContArm_length spqrMergeShiftBlock_length
  keyDisp_length valDisp_length termMergeIte_length termKeyIte_length termValIte_length
  spqrTermArm_length spqrByteIte_length spqrPopTail_length spqrBody_length spqrLoop_length
  det_loopBlock encMT encMT_pos_of_ne_zero SpqrCoreInv SpqrStateInv)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseKeyDet (
  det_nil SpqrCoreOrErr spqrCoreOrErr_of_core spqrCore_of_advPos
  spqrContArm_det spqrMergeShiftBlock_det popTailStepBound spqrPopTail_det
  KeyDispPost keyDispStepBound keyDisp_det keyDisp_err_zero_det)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseValDet (
  valDispStepBound spqrValRamOut spqrPopAll_valRamOut_eq spqrValRamOut_all_invs valDisp_det)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore (detVacEx)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrCore (
  spqrCore_regOnly smBufSync_avoid)

section LoopDetProofs

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

/-! ## 1. Loop-body step bound & unified loop-head invariant -/

@[expose] def spqrBodyStepBoundLocal (w : Nat) (bs : Bytes) (s : SpqrMState) : Nat :=
  let b := (bs.getD s.pos 0#8).toNat
  let p1 := s.pos + 1
  let rb := if 9 < w - (9 * s.pos) % w then 10 else 20
  if 128 ≤ b then
    rb + 1 + (if s.shift = 63 then 18 else 15) +
      popTailStepBound bs bs.length (spqrMStep bs bs.length s)
  else if s.shift = 63 ∧ 1 < b then
    rb + 61
  else
    let mergeSteps := if s.shift = 0 then 1 else if s.shift = 63 then 15 else 11
    let val := s.acc ||| (b <<< s.shift)
    if s.mode = 0 then
      let s1 := spqrFinishKey bs.length p1 val s
      let b2 := (bs.getD p1 0#8).toNat
      if s1.err = 0 ∧ s1.mode ≠ 0 ∧ p1 < s1.curEnd ∧ b2 < 128 then
        rb + 5 + mergeSteps + keyDispStepBound w bs val s + valDispStepBound b2 s1 +
          popTailStepBound bs bs.length (spqrValRamOut bs.length (p1 + 1) b2 s1)
      else
        let sMid := if s1.err = 0 ∧ s1.mode ≠ 0 ∧ p1 < s1.curEnd then
                      spqrMStep bs bs.length s1
                    else s1
        rb + 6 + mergeSteps + keyDispStepBound w bs val s +
          popTailStepBound bs bs.length sMid
    else
      rb + 6 + mergeSteps + valDispStepBound val s +
        popTailStepBound bs bs.length (spqrValRamOut bs.length p1 val s)

@[expose] def SpqrLoopStateInv (w fp hp x topEnd q0 : Nat) (m0 : Nat → Nat) (s : SpqrMState)
    (c : RAMCfg numRegs) : Prop :=
  SpqrMInv topEnd s ∧
  spqrAuthInv s ∧
  spqrUcSliceInv s ∧
  spqrTargetCtxInv s ∧
  spqrFusedInv s ∧
  SpqrCoreOrErr w fp hp x topEnd q0 m0 s c.queries c.data.regs c.data.mem ∧
  (s.pos < topEnd → SmBufSync w x m0 s.pos c)

/-! ## 2. Pure bridge & composable `DetB` helpers -/

private theorem iteT1 {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o L ot lt tT tB : Nat}
    {Pre PreT Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (iteCode cnd e t o))
    (hT : ∃ gT, DetB (spec := spec) w M p ot lt PreT gT (fun _ c' => Post c') tT)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = true)
    (hPT : ∀ c, c.pc = o → Pre c → PreT (goto c ot) := by intro _ _ h; exact h)
    (hot : o + e.length + 2 = ot := by first | (simp; rfl) | (simp; try omega))
    (hlt : t.length = lt := by first | (simp; rfl) | (simp; try omega))
    (hL : e.length + 2 + lt = L := by first | (simp; rfl) | (simp; try omega))
    (ht : tT + 1 ≤ tB := by omega) :
    ∃ g, DetB (spec := spec) w M p o L Pre g (fun _ c' => Post c') tB := by
  obtain ⟨gT, hgT⟩ := hT
  obtain ⟨g, hg⟩ := ite_true_det1 cnd e t o hb Pre hgT hc hPT hot hlt
  exact ⟨g, det_mono_len hg hL (fun _ h => h) (fun _ _ _ h => h) ht⟩

private theorem iteF2 {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o L le tE tB : Nat}
    {Pre PreE Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (iteCode cnd e t o))
    (hE : ∃ gE, DetB (spec := spec) w M p (o + 1) le PreE gE (fun _ c' => Post c') tE)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hPE : ∀ c, c.pc = o → Pre c → PreE (goto c (o + 1)) := by intro _ _ h; exact h)
    (hPost : ∀ c pc', Post c → Post (goto c pc') := by intro _ _ h; exact h)
    (hle : e.length = le := by first | (simp; rfl) | (simp; try omega))
    (hL : le + 2 + t.length = L := by first | (simp; rfl) | (simp; try omega))
    (ht : tE + 2 ≤ tB := by omega) :
    ∃ g, DetB (spec := spec) w M p o L Pre g (fun _ c' => Post c') tB := by
  obtain ⟨gE, hgE⟩ := hE
  obtain ⟨g, hg⟩ := ite_false_detP cnd e t o hb Pre hPost hgE hc hPE hle
  exact ⟨g, det_mono_len hg hL (fun _ h => h) (fun _ _ _ h => h) ht⟩

private theorem seqEx {o n1 n2 n t1 t2 tB : Nat} {Pre Mid Post : RAMCfg numRegs → Prop}
    (h1 : ∃ g1, DetB (spec := spec) w M p o n1 Pre g1 (fun _ c1 => Mid c1) t1)
    (h2 : ∃ g2, DetB (spec := spec) w M p (o + n1) n2 Mid g2 (fun _ c2 => Post c2) t2)
    (hn : n1 + n2 = n := by first | rfl | omega) (ht : t1 + t2 ≤ tB := by first | exact le_rfl | omega) :
    ∃ g, DetB (spec := spec) w M p o n Pre g (fun _ c' => Post c') tB := by
  obtain ⟨_, hg1⟩ := h1; obtain ⟨_, hg2⟩ := h2
  exact ⟨_, det_mono_len (det_seq hg1 hg2 (fun _ _ _ h => h)) hn
    (fun _ h => h) (fun _ _ _ h => h.2) ht⟩

private theorem spqrCoreOrErr_regs_pos_depth {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat}
    {s : SpqrMState} {queries : Nat} {regs : Fin numRegs → Nat} {mem : Nat → Nat}
    (hc : SpqrCoreOrErr w fp hp x topEnd q0 m0 s queries regs mem) :
    regs rPos = s.pos ∧ regs rDepth = s.curEnd := by
  unfold SpqrCoreOrErr at hc; split_ifs at hc <;> exact ⟨hc.reg_pos, hc.reg_depth⟩

private theorem spqrErr_zero_of_lt {topEnd : Nat} {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (hlt : s.pos < s.curEnd) : s.err = 0 := by
  have hce := spqrMInv_curEnd_le hinv
  by_contra hne
  have := (hinv.fail_state (by have := hinv.err_le; omega)).1
  omega

private theorem term_val_lt_64 {topEnd b : Nat} {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (hb : b < 128) (hno : ¬ (s.shift = 63 ∧ 1 < b)) :
    (s.acc ||| (b <<< s.shift)) < 2 ^ 64 := by
  obtain ⟨vi, hvi, hsh, _⟩ := hinv.shift_ok
  refine Nat.or_lt_two_pow hinv.acc_lt ?_
  rw [hsh, Nat.shiftLeft_eq]
  rcases (show vi = 0 ∨ vi = 1 ∨ vi = 2 ∨ vi = 3 ∨ vi = 4 ∨ vi = 5 ∨ vi = 6 ∨ vi = 7 ∨
      vi = 8 ∨ vi = 9 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem spqrMStep_term_eq (bs : Bytes) {topEnd : Nat} {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (hlt : s.pos < s.curEnd)
    (hb_lt : (bs.getD s.pos 0#8).toNat < 128)
    (hno : ¬ (s.shift = 63 ∧ 1 < (bs.getD s.pos 0#8).toNat)) :
    let val := s.acc ||| ((bs.getD s.pos 0#8).toNat <<< s.shift)
    spqrMStep bs topEnd s =
      if s.mode = 0 then spqrFinishKey topEnd (s.pos + 1) val s
      else spqrFinishVal topEnd (s.pos + 1) val s := by
  dsimp only; unfold spqrMStep; rw [ite_eq_left hlt]; dsimp only; rw [ite_eq_left hb_lt]
  by_cases hsh0 : s.shift = 0
  · obtain ⟨vi, _, hsh_vi, hacc0⟩ := hinv.shift_ok
    have ha0 : s.acc = 0 := hacc0 (by omega)
    rw [ite_eq_left hsh0, ha0, hsh0]; simp
  · rw [ite_eq_right hsh0, ite_eq_right hno]

private def KeepPASE (s0 d : SpqrMState) : Prop :=
  d.mode = 0 ∨ (d.pos = s0.pos ∧ d.acc = s0.acc ∧ d.shift = s0.shift ∧ d.err = s0.err)

private theorem spqrSkipNonEnd_keepPASE {topEnd p1 tag wt : Nat} {s0 : SpqrMState}
    (hm0 : s0.mode = 0) : KeepPASE s0 (spqrSkipNonEnd topEnd p1 tag wt s0) := by
  unfold spqrSkipNonEnd
  split_ifs <;> first | exact Or.inl hm0 | exact Or.inl rfl | exact Or.inr ⟨rfl, rfl, rfl, rfl⟩

private theorem spqrDispatchSchema_keepPASE {topEnd p1 tag wt : Nat} {s0 : SpqrMState}
    (hm0 : s0.mode = 0) : KeepPASE s0 (spqrDispatchSchema topEnd p1 tag wt s0) := by
  have hSkip : KeepPASE s0 (if wt = 4 then spqrMFail topEnd s0
      else if s0.msgDepth + s0.grpDepth = 100 then spqrMFail topEnd s0
      else spqrSkipNonEnd topEnd p1 tag wt s0) := by
    split_ifs <;> first | exact Or.inl rfl | exact spqrSkipNonEnd_keepPASE hm0
  have hReq : ∀ (cond : Prop) [Decidable cond] (m tgt vt : Nat),
      KeepPASE s0 (if cond then { s0 with mode := m, target := tgt, nextVarTag := vt }
        else spqrMFail topEnd s0) := fun _ _ _ _ _ => by
    split_ifs <;> first | exact Or.inr ⟨rfl, rfl, rfl, rfl⟩ | exact Or.inl rfl
  unfold spqrDispatchSchema; dsimp only
  rcases (show s0.ctx = 0 ∨ s0.ctx = 1 ∨ s0.ctx = 2 ∨ s0.ctx = 3 ∨ s0.ctx = 4 ∨ s0.ctx = 5 ∨
      s0.ctx = 6 ∨ s0.ctx = 7 ∨ s0.ctx = 8 ∨ s0.ctx = 9 ∨ s0.ctx = 10 ∨ s0.ctx = 11 ∨
      s0.ctx = 12 ∨ 13 ≤ s0.ctx by omega) with
    hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
  all_goals first
    | (simp only [hc, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;>
        first | exact hSkip | exact spqrSkipNonEnd_keepPASE hm0 | exact hReq _ _ _ _ | exact Or.inl rfl | exact Or.inr ⟨rfl, rfl, rfl, rfl⟩)
    | (have : ∀ k ≤ 12, s0.ctx ≠ k := fun k hk => by omega
       simp only [this 0 (by decide), this 1 (by decide), this 2 (by decide), this 3 (by decide),
         this 4 (by decide), this 5 (by decide), this 6 (by decide), this 7 (by decide),
         this 8 (by decide), this 9 (by decide), this 10 (by decide), this 11 (by decide),
         this 12 (by decide), ↓reduceIte]
       split_ifs <;> first | exact hSkip | exact spqrSkipNonEnd_keepPASE hm0 | exact hReq _ _ _ _ | exact Or.inl rfl | exact Or.inr ⟨rfl, rfl, rfl, rfl⟩)

private theorem spqrFinishKey_mode_ne_zero {topEnd p1 key : Nat} {s : SpqrMState}
    (herr : s.err = 0) (hm_ne : (spqrFinishKey topEnd p1 key s).mode ≠ 0) :
    let s1 := spqrFinishKey topEnd p1 key s
    s1.pos = p1 ∧ s1.acc = 0 ∧ s1.shift = 0 ∧ s1.err = 0 := by
  dsimp only; unfold spqrFinishKey at hm_ne ⊢; dsimp only at hm_ne ⊢
  set s0 : SpqrMState := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  have hKeep : KeepPASE s0 (if key < 8 then spqrMFail topEnd s0
      else if 0 < (key >>> 32) then spqrMFail topEnd s0
      else if 5 < (key &&& 7) then spqrMFail topEnd s0
      else if s0.grpDepth = 0 then spqrDispatchSchema topEnd p1 (key >>> 3) (key &&& 7) s0
      else if (key &&& 7) = 4 then
        if (key >>> 3) = s0.grpStk.headD 0 then
          { s0 with grpDepth := s0.grpDepth - 1, grpStk := s0.grpStk.tail }
        else spqrMFail topEnd s0
      else if s0.msgDepth + s0.grpDepth = 100 then spqrMFail topEnd s0
      else spqrSkipNonEnd topEnd p1 (key >>> 3) (key &&& 7) s0) := by
    split_ifs
    all_goals first
      | exact Or.inl rfl | exact spqrDispatchSchema_keepPASE rfl | exact spqrSkipNonEnd_keepPASE rfl
  rcases hKeep with hm_z | ⟨hp, ha, hsh, he⟩
  · exact absurd hm_z hm_ne
  · exact ⟨hp, ha, hsh, he.trans herr⟩

private theorem clearShiftAcc_inv {topEnd : Nat} {s : SpqrMState} (h : SpqrMInv topEnd s) :
    SpqrMInv topEnd { s with acc := 0, shift := 0 } :=
  { h with
    fail_state := fun he => by
      obtain ⟨hp, hce, hmd, hms, hmo, _, _⟩ := h.fail_state he
      exact ⟨hp, hce, hmd, hms, hmo, rfl, rfl⟩
    shift_ok := ⟨0, by decide, rfl, fun _ => rfl⟩
    acc_lt := by simp }

/-! ## 3. `spqrBody_det` and `spqrLoop_det` -/

/-- Deterministic Word-RAM execution of one `spqrBody o` iteration (`869` instructions) from any
active loop head (`s.pos < s.curEnd`), advancing `SpqrLoopStateInv` to `spqrMacroStep bs bs.length s`
in at most `spqrBodyStepBoundLocal w bs s` steps. -/
theorem spqrBody_det (o : Nat) (hb : BlockAt p o (spqrBody o))
    {hb0 fp hp x q0 : Nat} {m0 : Nat → Nat} (bs : Bytes) (s : SpqrMState)
    (hw : 64 ≤ w)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hfit : Fits w (hp + 9 * bs.length + 3200))
    (hlt : s.pos < s.curEnd) :
    ∃ g, DetB (spec := spec) w M p o 869
      (fun c => SpqrLoopStateInv w fp hp x bs.length q0 m0 s c)
      g
      (fun _ c' => SpqrLoopStateInv w fp hp x bs.length q0 m0 (spqrMacroStep bs bs.length s) c')
      (spqrBodyStepBoundLocal w bs s) := by
  by_cases hPure : SpqrMInv bs.length s ∧ spqrAuthInv s ∧ spqrUcSliceInv s ∧
      spqrTargetCtxInv s ∧ spqrFusedInv s
  swap
  · exact detVacEx fun _ h => hPure ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  rcases hPure with ⟨hinv, hauth, huc, htc, hfused⟩
  have hMacroInvs : let s' := spqrMacroStep bs bs.length s
      SpqrMInv bs.length s' ∧ spqrAuthInv s' ∧ spqrUcSliceInv s' ∧
        spqrTargetCtxInv s' ∧ spqrFusedInv s' :=
    ⟨(spqrMacroStep_preserves bs hinv hlt).1, spqrMacroStep_authInv bs hinv hauth hlt,
     spqrMacroStep_ucSliceInv bs hinv huc hlt, spqrMacroStep_targetCtxInv bs hinv htc hlt,
     spqrMacroStep_fusedInv bs hinv hfused hlt⟩
  have hce : s.curEnd ≤ bs.length := spqrMInv_curEnd_le hinv
  have hpos_lt : s.pos < bs.length := lt_of_lt_of_le hlt hce
  have herr : s.err = 0 := spqrErr_zero_of_lt hinv hlt
  set b := (bs.getD s.pos 0#8).toNat
  set p1 := s.pos + 1
  set rb := if 9 < w - (9 * s.pos) % w then 10 else 20
  have hbRB : BlockAt p o (readByteBlock o) := hb.left.left.left
  have hbC128 : BlockAt p (o + 26) c128_t2 := by simpa using hb.left.left.right
  have hbBIte : BlockAt p (o + 27) (spqrByteIte (o + 27)) := by simpa using hb.left.right
  have hbPop : BlockAt p (o + 814) (spqrPopTail (o + 814)) := by simpa using hb.right
  let Pre (c : RAMCfg numRegs) : Prop := SpqrLoopStateInv w fp hp x bs.length q0 m0 s c
  let Post (c' : RAMCfg numRegs) : Prop :=
    SpqrLoopStateInv w fp hp x bs.length q0 m0 (spqrMacroStep bs bs.length s) c'
  let MidRB (c1 : RAMCfg numRegs) : Prop :=
    SpqrCoreInv w fp hp x bs.length q0 m0 { s with pos := p1 } c1.queries c1.data.regs c1.data.mem ∧
    c1.data.regs regFp ≤ hp + 256 + 3 * s.pos ∧ c1.data.mem hp ≤ 1 + s.pos ∧
    c1.data.regs t1 = b ∧ SmBufSync w x m0 p1 c1
  let Mid128 (c2 : RAMCfg numRegs) : Prop :=
    SpqrCoreInv w fp hp x bs.length q0 m0 { s with pos := p1 } c2.queries c2.data.regs c2.data.mem ∧
    c2.data.regs regFp ≤ hp + 256 + 3 * s.pos ∧ c2.data.mem hp ≤ 1 + s.pos ∧
    c2.data.regs t1 = b ∧ c2.data.regs t2 = 128 ∧ (p1 < bs.length → SmBufSync w x m0 p1 c2)
  have hPre128 : ∃ g, DetB (spec := spec) w M p o 27 Pre g (fun _ c2 => Mid128 c2) (rb + 1) := by
    obtain ⟨gRB, hRB0⟩ := readByte_det (spec := spec) (w := w) (M := M) (p := p) o hbRB
      hw hBlob hpos_lt (fits_mono hfit (by omega))
    have hRB : DetB (spec := spec) w M p o 26 Pre gRB (fun _ c1 => MidRB c1) rb :=
      hRB0.mono'
        (fun c hL => by
          have hc : SpqrCoreInv w fp hp x bs.length q0 m0 s c.queries c.data.regs c.data.mem := by
            have hce0 := hL.2.2.2.2.2.1; unfold SpqrCoreOrErr at hce0; rwa [ite_eq_left herr] at hce0
          exact ⟨hc.reg_w, hc.reg_mask, hc.reg_pos, hL.2.2.2.2.2.2 hpos_lt, hc.mem_low⟩)
        (fun c _ hL ⟨hq, hmem, hP, ht1, hk, hbs'⟩ => by
          have hc : SpqrCoreInv w fp hp x bs.length q0 m0 s c.queries c.data.regs c.data.mem := by
            have hce0 := hL.2.2.2.2.2.1; unfold SpqrCoreOrErr at hce0; rwa [ite_eq_left herr] at hce0
          exact ⟨spqrCore_of_advPos hc hq hmem hP (by omega) hk,
            by rw [hk.2.1]; exact hc.hp_dyn_hi, by rw [hmem]; exact hc.v1_rel.gen_pos.2, ht1, hbs'⟩)
        le_rfl
    have hC128 : DetB (spec := spec) w M p (o + 26) 1 MidRB (execs c128_t2)
        (fun _ c2 => Mid128 c2) 1 :=
      (det_straight (spec := spec) (w := w) (M := M) (p := p) c128_t2 (o + 26) hbC128).mono'
        (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩)
        (fun c1 _ ⟨hc1, hfp, hgen, ht1, hbs1⟩ _ =>
          ⟨spqrCore_regOnly hc1 (by rfl), by det_simp [c128_t2]; exact hfp,
           by det_simp [c128_t2]; exact hgen, by det_simp [c128_t2, ht1],
           by det_simp [c128_t2], fun _ => smBufSync_avoid hbs1 (by rfl)⟩) le_rfl
    exact seqEx ⟨_, hRB⟩ ⟨_, hC128⟩
  have finishPop : ∀ (sTail : SpqrMState) (tBIte : Nat),
      SpqrMInv bs.length sTail →
      spqrMacroStep bs bs.length s = spqrPopAll bs bs.length 4 sTail →
      (∃ g, DetB (spec := spec) w M p (o + 27) 787 Mid128 g
        (fun _ c => SpqrCoreOrErr w fp hp x bs.length q0 m0 sTail c.queries c.data.regs c.data.mem ∧
          (sTail.pos < bs.length → SmBufSync w x m0 sTail.pos c)) tBIte) →
      rb + 1 + tBIte + popTailStepBound bs bs.length sTail ≤ spqrBodyStepBoundLocal w bs s →
      ∃ g, DetB (spec := spec) w M p o 869 Pre g (fun _ c' => Post c')
        (spqrBodyStepBoundLocal w bs s) := by
    intro sTail tBIte hinvT hMacroEq hBIte htB
    obtain ⟨gPop, hPop0⟩ := spqrPopTail_det (spec := spec) (w := w) (M := M) (p := p)
      (o + 814) hbPop (fp := fp) (hp := hp) (x := x) (q0 := q0) (m0 := m0) bs sTail hw hfit hinvT
    have hPop : ∃ g, DetB (spec := spec) w M p (o + 814) 55
        (fun c => SpqrCoreOrErr w fp hp x bs.length q0 m0 sTail c.queries c.data.regs c.data.mem ∧
          (sTail.pos < bs.length → SmBufSync w x m0 sTail.pos c))
        g (fun _ c' => Post c') (popTailStepBound bs bs.length sTail) :=
      ⟨gPop, hPop0.mono' (fun _ h => h) (fun _ _ _ ⟨hcOut, hbsOut⟩ => by
        dsimp only [Post]; rw [hMacroEq]; have hInvs' := hMacroEq ▸ hMacroInvs
        exact ⟨hInvs'.1, hInvs'.2.1, hInvs'.2.2.1, hInvs'.2.2.2.1, hInvs'.2.2.2.2, hcOut, hbsOut⟩)
        le_rfl⟩
    exact seqEx (seqEx hPre128 hBIte) hPop (by omega) htB
  by_cases hb_ge : 128 ≤ b
  · have hb_not_lt : ¬ (b < 128) := by omega
    let s1 := spqrMStep bs bs.length s
    have hinv1 : SpqrMInv bs.length s1 := (spqrMStep_preserves bs hinv (Or.inl hlt)).1
    have hMacroEq : spqrMacroStep bs bs.length s = spqrPopAll bs bs.length 4 s1 := by
      have hnf : ¬ (s.mode = 0 ∧ s1.mode ≠ 0 ∧ s1.pos < s1.curEnd) := by
        rintro ⟨hm0, hm1, _⟩; apply hm1; dsimp only [s1]; unfold spqrMStep
        rw [ite_eq_left hlt]; dsimp only; rw [ite_eq_right hb_not_lt]
        split_ifs <;> simp [spqrMFail, hm0]
      dsimp only [spqrMacroStep]; rw [ite_eq_right hnf]
    obtain ⟨gCont, hCont0⟩ := spqrContArm_det (spec := spec) (w := w) (M := M) (p := p)
      (o + 28) (ite_else_block hbBIte) (fp := fp) (hp := hp) (x := x) (q0 := q0) (m0 := m0) bs s
      hw hfit hinv hlt hb_ge
    refine finishPop s1 ((if s.shift = 63 then 16 else 13) + 2) hinv1 hMacroEq
      (iteF2 hbBIte (PreE := Mid128) ⟨gCont, hCont0.mono' (fun _ ⟨hc, _, _, ht1, _, hbs⟩ => ⟨hc, ht1, hbs⟩)
        (fun _ _ _ h => h) le_rfl⟩
        fun _ _ ⟨_, _, _, ht1, ht2, _⟩ => by
          simp only [condHolds, decide_eq_false_iff_not, ht1, ht2]; exact hb_not_lt) ?_
    unfold spqrBodyStepBoundLocal; dsimp only [rb]; rw [ite_eq_left hb_ge]; dsimp only [s1]; split_ifs <;> omega
  · have hb_lt : b < 128 := by omega
    have hbTerm : BlockAt p (o + 56) (spqrTermArm (o + 56)) := by simpa using ite_then_block hbBIte
    have hbC0 : BlockAt p (o + 56) c0_t3 := hbTerm.left.left.left
    have hbMergeIte : BlockAt p (o + 57) (termMergeIte (o + 57)) := by simpa using hbTerm.left.left.right
    have hbKeyIte : BlockAt p (o + 93) (termKeyIte (o + 93)) := by simpa using hbTerm.left.right
    have hbValIte : BlockAt p (o + 410) (termValIte (o + 410)) := by simpa using hbTerm.right
    let MidC0 (c3 : RAMCfg numRegs) : Prop := Mid128 c3 ∧ c3.data.regs t3 = 0
    have hC0Det : ∃ g, DetB (spec := spec) w M p (o + 56) 1 Mid128 g (fun _ c3 => MidC0 c3) 1 :=
      ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) c0_t3 (o + 56) hbC0).mono'
        (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩)
        (fun c2 _ ⟨hc2, hfp, hgen, ht1, ht2, hbs2⟩ _ =>
          ⟨⟨spqrCore_regOnly hc2 (by rfl), by det_simp [c0_t3]; exact hfp,
            by det_simp [c0_t3]; exact hgen, by det_simp [c0_t3, ht1],
            by det_simp [c0_t3, ht2], fun h => smBufSync_avoid (hbs2 h) (by rfl)⟩,
           by det_simp [c0_t3]⟩) le_rfl⟩
    have finishTerm : ∀ (sTail : SpqrMState) (tTerm : Nat),
        SpqrMInv bs.length sTail →
        spqrMacroStep bs bs.length s = spqrPopAll bs bs.length 4 sTail →
        (∃ g, DetB (spec := spec) w M p (o + 56) 758 Mid128 g
          (fun _ c => SpqrCoreOrErr w fp hp x bs.length q0 m0 sTail c.queries c.data.regs c.data.mem ∧
            (sTail.pos < bs.length → SmBufSync w x m0 sTail.pos c)) tTerm) →
        rb + 1 + (tTerm + 1) + popTailStepBound bs bs.length sTail ≤ spqrBodyStepBoundLocal w bs s →
        ∃ g, DetB (spec := spec) w M p o 869 Pre g (fun _ c' => Post c')
          (spqrBodyStepBoundLocal w bs s) :=
      fun sTail tTerm hinvT hMacroEq hTerm htB =>
        finishPop sTail (tTerm + 1) hinvT hMacroEq
          (iteT1 hbBIte hTerm fun _ _ ⟨_, _, _, ht1, ht2, _⟩ => by
            simp only [condHolds, decide_eq_true_eq, ht1, ht2]; exact hb_lt) htB
    by_cases hovf : s.shift = 63 ∧ 1 < b
    · have hsh_ne0 : s.shift ≠ 0 := by omega
      let sf := spqrMFail bs.length s
      have hsf_inv : SpqrMInv bs.length sf := spqrMFail_inv hinv
      have hMacroFail : spqrMacroStep bs bs.length s = spqrPopAll bs bs.length 4 sf := by
        have hs1 : spqrMStep bs bs.length s = sf := by
          unfold spqrMStep; rw [ite_eq_left hlt]; dsimp only
          rw [ite_eq_left hb_lt, ite_eq_right hsh_ne0, ite_eq_left hovf]
        dsimp only [spqrMacroStep]; rw [hs1, ite_eq_right (by simp [sf, spqrMFail])]
      obtain ⟨gMSB, hMSB0⟩ := spqrMergeShiftBlock_det (spec := spec) (w := w) (M := M) (p := p)
        (o + 58) (ite_else_block hbMergeIte) (fp := fp) (hp := hp) (x := x) (q0 := q0) (b := b)
        (m0 := m0) bs s hw hfit hinv hlt hb_lt
      let MidOvf1 (c4 : RAMCfg numRegs) : Prop :=
        SpqrCoreOrErr w fp hp x bs.length q0 m0 sf c4.queries c4.data.regs c4.data.mem ∧
        c4.data.regs rMode = 0 ∧ c4.data.regs rShift = 0 ∧ c4.data.regs t1 = 0 ∧ c4.data.regs t2 = 0
      let MidOvf2 (c5 : RAMCfg numRegs) : Prop :=
        SpqrCoreOrErr w fp hp x bs.length q0 m0 sf c5.queries c5.data.regs c5.data.mem ∧
        c5.data.regs t2 = 0
      have hMIte := iteF2 hbMergeIte (Pre := MidC0) (PreE := MidC0) (Post := MidOvf1) (tE := 20)
        ⟨gMSB, hMSB0.mono' (fun _ ⟨⟨hc, hfp, hgen, ht1, _, hbs⟩, _⟩ => ⟨hc, hfp, hgen, ht1, hbs⟩)
          (fun _ _ _ h => by simp only [hovf, and_self, ↓reduceIte] at h; exact h) (by simp [hovf])⟩
        (tB := 22) fun _ _ ⟨⟨hc3, _, _, _, _, _⟩, ht3⟩ => by
          simp only [condHolds, decide_eq_false_iff_not]; rw [hc3.reg_shift, ht3]; exact hsh_ne0
      obtain ⟨gKD, hKD0⟩ := keyDisp_err_zero_det (spec := spec) (w := w) (M := M) (p := p)
        (o + 95) (by simpa using ite_then_block hbKeyIte) (fp := fp) (hp := hp) (x := x) (q0 := q0)
        (m0 := m0) bs s hw hfit hinv herr
      have hKIte : ∃ g, DetB (spec := spec) w M p (o + 93) 317 MidOvf1 g (fun _ c5 => MidOvf2 c5) 28 :=
        iteT1 hbKeyIte (PreT := MidOvf1)
          ⟨gKD, hKD0.mono' (fun _ ⟨hc, _, _, ht1, _⟩ => ⟨hc, ht1⟩) (fun _ _ _ h => h) le_rfl⟩
          fun _ _ ⟨_, hm0, hsh0, _, _⟩ => by
            simp only [condHolds, decide_eq_true_eq, hm0, hsh0]
      have hVIte : ∃ g, DetB (spec := spec) w M p (o + 410) 404 MidOvf2 g
          (fun _ c => SpqrCoreOrErr w fp hp x bs.length q0 m0 sf c.queries c.data.regs c.data.mem ∧
            (sf.pos < bs.length → SmBufSync w x m0 sf.pos c)) 2 :=
        iteF2 hbValIte (PreE := MidOvf2)
          ⟨id, (det_nil (o + 411) MidOvf2).mono' (fun _ h => h)
            (fun _ _ ⟨hc, _⟩ _ => ⟨hc, fun hlt_f => by simp [sf, spqrMFail] at hlt_f⟩) le_rfl⟩
          fun _ _ ⟨_, ht2⟩ => by simp [condHolds, ht2]
      refine finishTerm sf 53 hsf_inv hMacroFail
        (seqEx (seqEx (seqEx hC0Det hMIte) hKIte) hVIte) ?_
      have hPopFail : popTailStepBound bs bs.length sf = 6 := by simp [popTailStepBound, sf, spqrMFail]
      unfold spqrBodyStepBoundLocal; dsimp only
      rw [ite_eq_right hb_ge, ite_eq_left hovf, hPopFail]
    · set val := s.acc ||| (b <<< s.shift)
      set mergeSteps := if s.shift = 0 then 1 else if s.shift = 63 then 15 else 11
      have hval_lt : val < 2 ^ 64 := term_val_lt_64 hinv hb_lt hovf
      have hStepEq := spqrMStep_term_eq bs hinv hlt hb_lt hovf
      let PostMerge (c4 : RAMCfg numRegs) : Prop :=
        SpqrCoreInv w fp hp x bs.length q0 m0 { s with pos := p1, acc := 0, shift := 0 }
          c4.queries c4.data.regs c4.data.mem ∧
        c4.data.regs regFp ≤ hp + 256 + 3 * s.pos ∧ c4.data.mem hp ≤ 1 + s.pos ∧
        c4.data.regs t1 = val ∧ 0 < c4.data.regs t2 ∧ (p1 < bs.length → SmBufSync w x m0 p1 c4)
      have hMergeIte : ∃ gM, DetB (spec := spec) w M p (o + 57) 36 MidC0 gM
          (fun _ c4 => PostMerge c4) mergeSteps := by
        by_cases hsh0 : s.shift = 0
        · obtain ⟨vi, _, hsh_vi, hacc0⟩ := hinv.shift_ok
          have ha0 : s.acc = 0 := hacc0 (by omega)
          have hval_b : val = b := by simp [val, ha0, hsh0]
          have hs_upd : ({ s with pos := p1, acc := 0, shift := 0 } : SpqrMState) =
              { s with pos := p1 } := by
            cases s; dsimp only at ha0 hsh0 ⊢; subst ha0; subst hsh0; rfl
          exact iteT1 hbMergeIte
            ⟨id, (det_nil (o + 93) MidC0).mono' (fun _ h => h)
              (fun _ _ ⟨⟨hc, hfp, hgen, ht1, ht2, hbs⟩, _⟩ _ =>
                ⟨hs_upd ▸ hc, hfp, hgen, hval_b ▸ ht1, by omega, hbs⟩) le_rfl⟩
            (fun _ _ ⟨⟨hc3, _, _, _, _, _⟩, ht3⟩ => by
              simp only [condHolds, decide_eq_true_eq]; rw [hc3.reg_shift, ht3]; exact hsh0)
            (ht := by simp [mergeSteps, hsh0])
        · obtain ⟨gMSB, hMSB0⟩ := spqrMergeShiftBlock_det (spec := spec) (w := w) (M := M) (p := p)
            (o + 58) (ite_else_block hbMergeIte) (fp := fp) (hp := hp) (x := x) (q0 := q0) (b := b)
            (m0 := m0) bs s hw hfit hinv hlt hb_lt
          exact iteF2 hbMergeIte (PreE := MidC0) (tE := if s.shift = 63 then 13 else 9)
            ⟨gMSB, hMSB0.mono'
              (fun _ ⟨⟨hc, hfp, hgen, ht1, _, hbs⟩, _⟩ => ⟨hc, hfp, hgen, ht1, hbs⟩)
              (fun _ _ _ h => by
                rw [ite_eq_right hovf] at h
                rcases h with ⟨hc4, hfp4, hgen4, ht1_4, _, ht2_4, hbs4⟩
                exact ⟨hc4, hfp4, hgen4, ht1_4, by omega, hbs4⟩) (by simp [hovf])⟩
            (fun _ _ ⟨⟨hc3, _, _, _, _, _⟩, ht3⟩ => by
              simp only [condHolds, decide_eq_false_iff_not]; rw [hc3.reg_shift, ht3]; exact hsh0)
            (ht := by simp only [mergeSteps, hsh0, ↓reduceIte]; split_ifs <;> omega)
      have hC0Merge := seqEx hC0Det hMergeIte
      have finishValDisp : ∀ (sBase : SpqrMState) (pN vN tPre : Nat) (MidV : RAMCfg numRegs → Prop),
          SpqrMInv bs.length sBase → spqrAuthInv sBase → spqrUcSliceInv sBase →
          spqrTargetCtxInv sBase → sBase.err = 0 → sBase.mode ≠ 0 →
          sBase.shift = 0 → sBase.acc = 0 → pN = sBase.pos + 1 → sBase.pos < sBase.curEnd →
          vN < 2 ^ 64 →
          SpqrMInv bs.length (spqrFinishVal bs.length pN vN sBase) →
          spqrAuthInv (spqrFinishVal bs.length pN vN sBase) →
          spqrUcSliceInv (spqrFinishVal bs.length pN vN sBase) →
          spqrTargetCtxInv (spqrFinishVal bs.length pN vN sBase) →
          spqrMacroStep bs bs.length s = spqrPopAll bs bs.length 4 (spqrValRamOut bs.length pN vN sBase) →
          (∃ g, DetB (spec := spec) w M p (o + 56) 354 Mid128 g (fun _ c => MidV c) tPre) →
          (∀ c, MidV c →
            SpqrCoreInv w fp hp x bs.length q0 m0 { sBase with pos := pN } c.queries c.data.regs c.data.mem ∧
            c.data.regs regFp ≤ hp + 256 + 3 * sBase.pos ∧ c.data.mem hp ≤ 1 + sBase.pos ∧
            c.data.regs t1 = vN ∧ (pN < bs.length → SmBufSync w x m0 pN c)) →
          (∀ c, c.pc = o + 410 → MidV c → condHolds c (.lt rShift t2) = true) →
          rb + 1 + (tPre + (valDispStepBound vN sBase + 1) + 1) +
            popTailStepBound bs bs.length (spqrValRamOut bs.length pN vN sBase) ≤
            spqrBodyStepBoundLocal w bs s →
          ∃ g, DetB (spec := spec) w M p o 869 Pre g (fun _ c' => Post c')
            (spqrBodyStepBoundLocal w bs s) := by
        intro sBase pN vN tPre MidV hinvB hauthB hucB htcB herrB hmB hshB haccB hpN hltB hvN
          hFinv hFauth hFuc hFtc hMacroB hPreV hMidToVD hCondV htB
        have hsOut_inv : SpqrMInv bs.length (spqrValRamOut bs.length pN vN sBase) :=
          (spqrValRamOut_all_invs bs hinvB hFinv hFauth hFuc hFtc).1
        obtain ⟨gVD, hVD0⟩ := valDisp_det (spec := spec) (w := w) (M := M) (p := p)
          (o + 412) (by simpa using ite_then_block hbValIte) (hb0 := hb0) (fp := fp) (hp := hp)
          (x := x) (q0 := q0) (m0 := m0) (bs := bs) sBase pN vN
          hw hBlob hfit hinvB hauthB hucB htcB herrB hmB hshB haccB hpN hltB hvN
        have hVIte := iteT1 hbValIte (Pre := MidV)
          (PreT := fun c => SpqrCoreInv w fp hp x bs.length q0 m0 { sBase with pos := pN }
              c.queries c.data.regs c.data.mem ∧
            c.data.regs regFp ≤ hp + 256 + 3 * sBase.pos ∧ c.data.mem hp ≤ 1 + sBase.pos ∧
            c.data.regs t1 = vN ∧ (pN < bs.length → SmBufSync w x m0 pN c))
          (Post := fun c => SpqrCoreOrErr w fp hp x bs.length q0 m0 (spqrValRamOut bs.length pN vN sBase)
              c.queries c.data.regs c.data.mem ∧
            ((spqrValRamOut bs.length pN vN sBase).pos < bs.length →
              SmBufSync w x m0 (spqrValRamOut bs.length pN vN sBase).pos c))
          ⟨gVD, hVD0.mono' (fun _ h => h) (fun _ _ _ ⟨hc, hbs⟩ => ⟨spqrCoreOrErr_of_core hc, hbs⟩) le_rfl⟩
          hCondV (tB := valDispStepBound vN sBase + 1) (hPT := fun c _ h => hMidToVD c h)
        exact finishTerm _ _ hsOut_inv hMacroB (seqEx hPreV hVIte) htB
      by_cases hm0 : s.mode = 0
      · let s1 := spqrFinishKey bs.length p1 val s
        have hs1_eq_step : spqrMStep bs bs.length s = s1 := by rw [hStepEq, ite_eq_left hm0]
        have hinv1 : SpqrMInv bs.length s1 := hs1_eq_step ▸ (spqrMStep_preserves bs hinv (Or.inl hlt)).1
        have hs0_eq : ({ s with pos := p1, acc := 0, shift := 0 } : SpqrMState) =
            { s with pos := p1, acc := 0, shift := 0, mode := 0 } := by
          cases s; dsimp only at hm0 ⊢; subst hm0; rfl
        obtain ⟨gKD, hKD0⟩ := keyDisp_det (spec := spec) (w := w) (M := M) (p := p)
          (o + 95) (by simpa using ite_then_block hbKeyIte) (hb0 := hb0) (fp := fp) (hp := hp)
          (x := x) (q0 := q0) (key := val) (m0 := m0) bs s hw hBlob hfit hinv herr hlt hval_lt
        have hPreVal := seqEx hC0Merge
          (iteT1 hbKeyIte (Pre := PostMerge) (PreT := PostMerge)
            ⟨gKD, hKD0.mono' (fun _ ⟨hc4, _, _, ht1_4, _, hbs4⟩ => ⟨hs0_eq ▸ hc4, ht1_4, hbs4⟩)
              (fun _ _ _ h => h) le_rfl⟩
            (fun _ _ ⟨hc4, _, _, _, _, _⟩ => by
              simp only [condHolds, decide_eq_true_eq]; rw [hc4.reg_mode, hc4.reg_shift]; simp [encMT, hm0])
            (tB := keyDispStepBound w bs val s + 1))
        set b2 := (bs.getD p1 0#8).toNat
        by_cases hfuse : s1.err = 0 ∧ s1.mode ≠ 0 ∧ p1 < s1.curEnd ∧ b2 < 128
        · rcases hfuse with ⟨hs1_err0, hs1_mne0, hp1_lt_ce, hb2_lt⟩
          obtain ⟨hs1_pos, hs1_acc, hs1_sh, _⟩ := spqrFinishKey_mode_ne_zero herr hs1_mne0
          have hfuse_kd : s1.err = 0 ∧ s1.mode ≠ 0 ∧ s1.pos < s1.curEnd ∧
              (bs.getD s1.pos 0#8).toNat < 128 := by rw [hs1_pos]; exact ⟨hs1_err0, hs1_mne0, hp1_lt_ce, hb2_lt⟩
          have hs2_step : spqrMStep bs bs.length s1 = spqrFinishVal bs.length (p1 + 1) b2 s1 := by
            have hstep1 := spqrMStep_term_eq bs hinv1 (by omega)
              (by rw [hs1_pos]; exact hb2_lt) (by rw [hs1_sh]; simp)
            dsimp only at hstep1; rw [hs1_pos, hs1_acc, hs1_sh, ite_eq_right hs1_mne0] at hstep1
            simpa only [Nat.zero_or, Nat.shiftLeft_zero] using hstep1
          have hauth1 := hs1_eq_step ▸ spqrMStep_authInv bs hinv hauth (Or.inl hlt)
          have huc1 := hs1_eq_step ▸ spqrMStep_ucSliceInv bs hinv huc (Or.inl hlt)
          have htc1 := hs1_eq_step ▸ spqrMStep_targetCtxInv bs hinv htc (Or.inl hlt)
          have hlt1 : s1.pos < s1.curEnd := hs1_pos.symm ▸ hp1_lt_ce
          refine finishValDisp s1 (p1 + 1) b2 _ (KeyDispPost w fp hp x q0 m0 bs s1)
            hinv1 hauth1 huc1 htc1
            hs1_err0 hs1_mne0 hs1_sh hs1_acc (congrArg (· + 1) hs1_pos.symm)
            hlt1 (lt_trans hb2_lt (by decide))
            (hs2_step ▸ (spqrMStep_preserves bs hinv1 (Or.inl hlt1)).1)
            (hs2_step ▸ spqrMStep_authInv bs hinv1 hauth1 (Or.inl hlt1))
            (hs2_step ▸ spqrMStep_ucSliceInv bs hinv1 huc1 (Or.inl hlt1))
            (hs2_step ▸ spqrMStep_targetCtxInv bs hinv1 htc1 (Or.inl hlt1))
            (by dsimp only [spqrMacroStep]; rw [hs1_eq_step, ite_eq_left ⟨hm0, hs1_mne0, by omega⟩,
                  hs2_step, ← spqrPopAll_valRamOut_eq bs hinv1 hs1_err0])
            hPreVal
            (fun _ hkp => by
              unfold KeyDispPost at hkp; rw [ite_eq_left hfuse_kd] at hkp
              rcases hkp with ⟨hc5, hfp5, hgen5, ht1_5, _, hbs5⟩
              rw [hs1_pos] at hc5 ht1_5 hbs5; exact ⟨hc5, hfp5, hgen5, ht1_5, hbs5⟩)
            (fun _ _ hkp => by
              unfold KeyDispPost at hkp; rw [ite_eq_left hfuse_kd] at hkp
              rcases hkp with ⟨hc5, _, _, _, ht2_5, _⟩
              simp only [condHolds, decide_eq_true_eq]; rw [hc5.reg_shift, ht2_5]; dsimp only; rw [hs1_sh]; decide) ?_
          unfold spqrBodyStepBoundLocal; dsimp only
          rw [ite_eq_right hb_ge, ite_eq_right hovf, ite_eq_left hm0,
              ite_eq_left ⟨hs1_err0, hs1_mne0, hp1_lt_ce, hb2_lt⟩]
          dsimp only [rb, p1, b, val, s1, b2, mergeSteps]; omega
        · have hfuse_kd_not : ¬ (s1.err = 0 ∧ s1.mode ≠ 0 ∧ s1.pos < s1.curEnd ∧
              (bs.getD s1.pos 0#8).toNat < 128) := by
            rintro ⟨he1, hm1, hp1_lt, hb2_k⟩
            obtain ⟨hs1_pos, _, _, _⟩ := spqrFinishKey_mode_ne_zero herr hm1
            rw [hs1_pos] at hp1_lt hb2_k; exact hfuse ⟨he1, hm1, hp1_lt, hb2_k⟩
          let sMid := if s1.err = 0 ∧ s1.mode ≠ 0 ∧ p1 < s1.curEnd then spqrMStep bs bs.length s1 else s1
          have hsMid_kd_eq : (if s1.err = 0 ∧ s1.mode ≠ 0 ∧ s1.pos < s1.curEnd then
                spqrMStep bs bs.length s1 else s1) = sMid := by
            dsimp only [sMid]
            by_cases hm1 : s1.mode ≠ 0
            · rw [(spqrFinishKey_mode_ne_zero herr hm1).1]
            · simp [Classical.not_not.mp hm1]
          have hMacroNonFuse : spqrMacroStep bs bs.length s = spqrPopAll bs bs.length 4 sMid := by
            dsimp only [spqrMacroStep, sMid]; rw [hs1_eq_step]
            have hiff : (s.mode = 0 ∧ s1.mode ≠ 0 ∧ s1.pos < s1.curEnd) ↔
                (s1.err = 0 ∧ s1.mode ≠ 0 ∧ p1 < s1.curEnd) :=
              ⟨fun ⟨_, hm1, hlt1⟩ => let ⟨hp, _, _, he⟩ := spqrFinishKey_mode_ne_zero herr hm1; ⟨he, hm1, hp ▸ hlt1⟩,
               fun ⟨_, hm1, hp1_lt⟩ => let ⟨hp, _, _, _⟩ := spqrFinishKey_mode_ne_zero herr hm1; ⟨hm0, hm1, hp.symm ▸ hp1_lt⟩⟩
            by_cases hc_mid : s1.err = 0 ∧ s1.mode ≠ 0 ∧ p1 < s1.curEnd
            · rw [ite_eq_left (hiff.mpr hc_mid), ite_eq_left hc_mid]
            · rw [ite_eq_right (mt hiff.mp hc_mid), ite_eq_right hc_mid]
          have hsMid_inv : SpqrMInv bs.length sMid := by
            dsimp only [sMid]; split_ifs with hc_mid
            · exact (spqrMStep_preserves bs hinv1 (Or.inl ((spqrFinishKey_mode_ne_zero herr hc_mid.2.1).1.symm ▸ hc_mid.2.2))).1
            · exact hinv1
          have hVIte := iteF2 (w := w) (M := M) hbValIte
            (Pre := KeyDispPost w fp hp x q0 m0 bs s1) (PreE := KeyDispPost w fp hp x q0 m0 bs s1)
            (Post := fun c => SpqrCoreOrErr w fp hp x bs.length q0 m0 sMid c.queries c.data.regs c.data.mem ∧
              (sMid.pos < bs.length → SmBufSync w x m0 sMid.pos c))
            ⟨id, (det_nil (spec := spec) (w := w) (M := M) (o + 411) (KeyDispPost w fp hp x q0 m0 bs s1)).mono' (fun _ h => h)
              (fun _ _ hkp _ => by
                unfold KeyDispPost at hkp; rw [ite_eq_right hfuse_kd_not] at hkp
                dsimp only at hkp; rw [hsMid_kd_eq] at hkp; exact ⟨hkp.1, hkp.2.2⟩) le_rfl⟩
            (tB := 2) (hPost := fun _ _ h => h) fun _ _ hkp => by
              unfold KeyDispPost at hkp; rw [ite_eq_right hfuse_kd_not] at hkp
              simp [condHolds, hkp.2.1]
          refine finishTerm sMid _ hsMid_inv hMacroNonFuse (seqEx hPreVal hVIte) ?_
          unfold spqrBodyStepBoundLocal; dsimp only
          rw [ite_eq_right hb_ge, ite_eq_right hovf, ite_eq_left hm0, ite_eq_right hfuse]
          dsimp only [rb, p1, b, val, s1, sMid, mergeSteps]; omega
      · let sZ : SpqrMState := { s with acc := 0, shift := 0 }
        have hPreVal := seqEx hC0Merge
          (iteF2 hbKeyIte ⟨id, det_nil (o + 94) PostMerge⟩ (tB := 2)
            fun _ _ ⟨hc4, _, _, _, _, _⟩ => by
              simp only [condHolds, decide_eq_false_iff_not]; rw [hc4.reg_mode, hc4.reg_shift]
              have := encMT_pos_of_ne_zero (auxBase := hp + 400 + 3 * bs.length)
                (s := { s with pos := p1, acc := 0, shift := 0 }) hm0
              dsimp only; omega)
        have hs1_val : spqrMStep bs bs.length s = spqrFinishVal bs.length p1 val s := by
          rw [hStepEq, ite_eq_right hm0]
        refine finishValDisp sZ p1 val _ PostMerge (clearShiftAcc_inv hinv) hauth huc htc
          herr hm0 rfl rfl rfl hlt hval_lt
          (hs1_val ▸ (spqrMStep_preserves bs hinv (Or.inl hlt)).1)
          (hs1_val ▸ spqrMStep_authInv bs hinv hauth (Or.inl hlt))
          (hs1_val ▸ spqrMStep_ucSliceInv bs hinv huc (Or.inl hlt))
          (hs1_val ▸ spqrMStep_targetCtxInv bs hinv htc (Or.inl hlt))
          (by dsimp only [spqrMacroStep]
              rw [ite_eq_right (fun h => hm0 h.1), hs1_val, ← spqrPopAll_valRamOut_eq bs hinv herr]; rfl)
          hPreVal (fun _ ⟨hc5, hfp5, hgen5, ht1_5, _, hbs5⟩ => ⟨hc5, hfp5, hgen5, ht1_5, hbs5⟩)
          (fun _ _ ⟨hc5, _, _, _, ht2_pos, _⟩ => by
            simp only [condHolds, decide_eq_true_eq]; rw [hc5.reg_shift]; exact ht2_pos) ?_
        unfold spqrBodyStepBoundLocal; dsimp only
        rw [ite_eq_right hb_ge, ite_eq_right hovf, ite_eq_right hm0]
        change rb + 1 + (1 + mergeSteps + 2 + (valDispStepBound val s + 1) + 1) +
            popTailStepBound bs bs.length (spqrValRamOut bs.length p1 val s) ≤ _
        dsimp only [rb, p1, b, val, mergeSteps]; omega

/-- Deterministic Word-RAM execution of `spqrLoop o` (`871` instructions) from `spqrMInit bs.length`
to `sf := spqrMRunAux bs bs.length (6 * bs.length) (spqrMInit bs.length)` with `sf.pos = bs.length`
and `sf.msgDepth = 0`. -/
theorem spqrLoop_det (o : Nat) (hb : BlockAt p o (spqrLoop o))
    {hb0 fp hp x q0 : Nat} {m0 : Nat → Nat} {bs : Bytes}
    (hw : 64 ≤ w)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hfit : Fits w (hp + 9 * bs.length + 3200)) :
    let s0 := spqrMInit bs.length
    let K := spqrMacroRem bs bs.length s0
    let sf := spqrMRunAux bs bs.length (6 * bs.length) s0
    ∃ g, DetB (spec := spec) w M p o 871
      (fun c => SpqrStateInv w fp hp x bs.length q0 m0 s0 c)
      g
      (fun _ c' =>
        SpqrLoopStateInv w fp hp x bs.length q0 m0 sf c' ∧
        sf.pos = bs.length ∧ sf.msgDepth = 0)
      (loopT (fun k => spqrBodyStepBoundLocal w bs (spqrMacroIter bs bs.length (K - (k + 1)) s0)) K) := by
  dsimp only
  set s0 := spqrMInit bs.length
  set K := spqrMacroRem bs bs.length s0
  set sf := spqrMRunAux bs bs.length (6 * bs.length) s0
  have hinv0 : SpqrMInv bs.length s0 := spqrMInit_inv bs.length
  have hnorm0 : s0.pos = s0.curEnd → s0.msgDepth = 0 := fun _ => rfl
  have hsK_eq_sf : spqrMacroIter bs bs.length K s0 = sf := spqrMacroIter_full_eq bs
  obtain ⟨hinvK, hnormK, _, hremK, _⟩ := spqrMacroIter_spec bs K hinv0 hnorm0 le_rfl
  have hsf_eq_end : (spqrMacroIter bs bs.length K s0).pos = (spqrMacroIter bs bs.length K s0).curEnd := by
    have hlt_f : ¬ (spqrMacroIter bs bs.length K s0).pos < (spqrMacroIter bs bs.length K s0).curEnd :=
      fun hlt => by have := spqrMacroRem_step bs hinvK hlt; omega
    have := hinvK.pos_le; omega
  have hsf_md0 : (spqrMacroIter bs bs.length K s0).msgDepth = 0 := hnormK hsf_eq_end
  have hsf_ce_top : (spqrMacroIter bs bs.length K s0).curEnd = bs.length := by
    have heo := hinvK.ends_ord
    rwa [List.eq_nil_of_length_eq_zero ((validMsgTiers_len hinvK.tiers_ok).trans hsf_md0)] at heo
  have hbBody : BlockAt p (o + 1) (spqrBody (o + 1)) :=
    (show BlockAt p o ([RAMInstr.branch (.eq rPos rDepth) (o + (spqrBody (o + 1)).length + 2)] ++
      (spqrBody (o + 1) ++ [RAMInstr.jump o])) from hb).right.left
  let Inv (k : Nat) (c : RAMCfg numRegs) : Prop :=
    k ≤ K ∧ SpqrLoopStateInv w fp hp x bs.length q0 m0 (spqrMacroIter bs bs.length (K - k) s0) c
  obtain ⟨gLoop, hLoop0⟩ := det_loopBlock (spec := spec) (w := w) (M := M) (p := p)
    (o := o) (lb := 869)
    (fun k => spqrBodyStepBoundLocal w bs (spqrMacroIter bs bs.length (K - (k + 1)) s0))
    (.eq rPos rDepth) (spqrBody (o + 1)) Inv hb (fun _ _ _ h => h)
    (fun c _ ⟨_, hL⟩ => by
      simp only [Nat.sub_zero] at hL
      obtain ⟨hrP, hrD⟩ := spqrCoreOrErr_regs_pos_depth hL.2.2.2.2.2.1
      simp only [condHolds, decide_eq_true_eq, hrP, hrD]; exact hsf_eq_end)
    (fun k c _ ⟨hk, hL⟩ => by
      have := (spqrMacroIter_spec bs (K - (k + 1)) hinv0 hnorm0 (by omega)).2.2.2.2 (by omega)
      obtain ⟨hrP, hrD⟩ := spqrCoreOrErr_regs_pos_depth hL.2.2.2.2.2.1
      simp only [condHolds, decide_eq_false_iff_not, hrP, hrD]; omega)
    (fun k => by
      by_cases hk : k + 1 ≤ K
      · set sk := spqrMacroIter bs bs.length (K - (k + 1)) s0
        have hlt_k := (spqrMacroIter_spec bs (K - (k + 1)) hinv0 hnorm0 (by omega)).2.2.2.2 (by omega)
        have hiter_step : spqrMacroIter bs bs.length (K - k) s0 = spqrMacroStep bs bs.length sk := by
          rw [show K - k = (K - (k + 1)) + 1 by omega, spqrMacroIter_succ_right]
        obtain ⟨gB, hB0⟩ := spqrBody_det (spec := spec) (w := w) (M := M) (p := p)
          (o + 1) hbBody bs sk hw hBlob hfit hlt_k
        exact ⟨gB, hB0.mono' (fun _ h => h.2) (fun _ _ _ h => ⟨by omega, hiter_step.symm ▸ h⟩) le_rfl⟩
      · exact detVacEx fun _ h => hk h.1)
    K
  exact ⟨gLoop, hLoop0.mono'
    (fun _ hS => ⟨le_rfl, by
      simp only [Nat.sub_self, spqrMacroIter]
      exact ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1,
        spqrCoreOrErr_of_core hS.2.2.2.2.2.1, hS.2.2.2.2.2.2⟩⟩)
    (fun _ _ _ ⟨_, hL⟩ => by
      simp only [Nat.sub_zero, hsK_eq_sf] at hL
      exact ⟨hL, by rw [← hsK_eq_sf, hsf_eq_end, hsf_ce_top], hsK_eq_sf ▸ hsf_md0⟩) le_rfl⟩

end LoopDetProofs

end Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseLoopDet
