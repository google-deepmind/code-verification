/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.Core.V5.Tier1.Mem2Reg
public import ProofLib.Core.V5.MidProg.Rules
public import ProofLib.Core.V4.Tactics.Alloca
public import ProofLib.Core.V4.Tactics.ErasedStep

/-!
# Tier-1 Promoted-IR & Pure-Buffer Stepping Tactics + `MidProg` Bridges (`Tier1.Tactics`)

ISA-agnostic (`prooflib-core`, ZERO target-ISA imports) stepping tactics and Tier-1 ↔ Tier-0
(`MidProg`) bridges, reusing `CorePureEval` with zero duplicated pure-op evaluator:
1. **Tier-1 ↔ `MidProg` Bridges**: `wpProgCall_of_{mem2reg,wpPromotedBlock,bufReaches}[_noKept]`,
   `wpProgCall_of_pureReaches`, and `wpFuncM_prog{Call,TailCall,LiftedCall}*`.
2. **Pure-Buffer Tactics**: `buf_step_blk` (`buf_enter`), `buf_pure` / `buf_pure N`, `buf_step`,
   `buf_steps` / `buf_steps N`, `buf_load`, `buf_load_uninit`, `buf_store`, `buf_branch`, `buf_br`,
   `buf_ret`, `buf_split_ops`.
3. **Promoted-WP Tactics**: `funcm_step_blk` (`funcm_enter`), `funcm_pure` / `funcm_pure N`
   (using `whnfDefault` on `retArity?`/`outFields`), `funcm_step`, `funcm_steps` / `funcm_steps N`,
   `funcm_load`, `funcm_store`, `funcm_branch`, `funcm_br`, `funcm_ret`, `funcm_call`,
   `funcm_lifted_call`, `sep_pick`.
-/

set_option autoImplicit false

namespace ProofLib.Core.V5

public section

open ProofLib.V4
open AtomSep (Dfrac)
open AtomSep.IPM (IpmLogic)

/-! ## 1. Tier-1 ↔ Tier-0 (`MidProg`) Bridge Lemmas -/

private theorem midAllocaResAux_eq_boundedAllocasAux {Prop_ : Type} (L : IpmLogic Prop_) :
    ∀ (idx : Nat) (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64),
      midAllocaResAux L idx allocas ab = boundedAllocasAux L idx allocas ab
  | _, [], _ => rfl
  | idx, _ :: rest, ab => by simp only [midAllocaResAux, boundedAllocasAux, midAllocaResAux_eq_boundedAllocasAux L (idx + 1) rest ab]
theorem midAllocaRes_eq_boundedAllocas {Prop_ : Type} (L : IpmLogic Prop_) (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64) :
    midAllocaRes L allocas ab = boundedAllocas L allocas ab := midAllocaResAux_eq_boundedAllocasAux L 0 allocas ab
instance instV4ArchSysFrameMidArch {Prop_ : Type} (A : V4Arch Prop_) (callRec : CallHandler Prop_)
    [h : V4ArchSysFrame A] : V4ArchSysFrame (midArch A callRec) where sysFrame := h.sysFrame
instance instV4ArchSysFrameProgArch {Prop_ : Type} (A : V4Arch Prop_) (P : MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    [h : HasSyscallFrame A .erased] : V4ArchSysFrame (progArch A .erased P ext cfg onExit) where sysFrame := h.frame_l

section MidProgBridge
variable {Prop_ : Type} {A : V4Arch Prop_} {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg}
  {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
  {sym : SymId} {cc : CallConvId} {mf : MidFn} {args : List Val} {Pre : Prop_} {k : List Val → Prop_}

private theorem progArch_logic_eq : (progArch A .erased P ext cfg onExit).logic = A.logic := rfl

private theorem wpProgCall_of_boundedFnTerm (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc)
    (hBody : ∀ ab, mf.abPred ab →
      let A' := progArch A .erased P ext cfg onExit
      A'.logic.Entails (A'.logic.sepConj Pre (boundedAllocas A'.logic mf.fn.allocas ab))
        (wpFnTerm A' .erased ext cfg mf.fn ab
          (fun rs => A'.logic.bupd (A'.logic.sepConj (boundedAllocas A'.logic mf.fn.allocas ab) (k rs)))
          (fun rs => A'.logic.bupd (A'.logic.sepConj (boundedAllocas A'.logic mf.fn.allocas ab) (k rs))) onExit args)) :
    A.logic.Entails Pre (wpProgCall A .erased P ext cfg onExit sym cc args k) :=
  wpProgCall_enter hLookup hCc fun ab hAb => by
    have h := hBody ab hAb; dsimp only at h; rw [progArch_logic_eq] at h; simpa only [midAllocaRes_eq_boundedAllocas] using h

theorem wpProgCall_of_mem2reg [hSys : HasSyscallFrame A .erased] (plan : Mem2RegPlan) (fuel : Nat)
    (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc) (hValid : checkMem2Reg mf.fn plan = true)
    (hBody : ∀ ab, mf.abPred ab → A.logic.Entails (A.logic.sepConj Pre (planKeptRes A.logic mf.fn.allocas plan ab))
      (wpFuncM (progArch A .erased P ext cfg onExit) ext cfg onExit
        (fun (vals, _) => A.logic.bupd (A.logic.sepConj (planKeptRes A.logic mf.fn.allocas plan ab) (k vals)))
        (fun vals => A.logic.bupd (A.logic.sepConj (planKeptRes A.logic mf.fn.allocas plan ab) (k vals)))
        (runPromotedFn (promoteFn mf.fn plan) (A.symAddr ext) ab (A.tlsBase cfg) fuel args))) :
    A.logic.Entails Pre (wpProgCall A .erased P ext cfg onExit sym cc args k) :=
  wpProgCall_of_boundedFnTerm hLookup hCc fun ab hAb =>
    mem2reg_wpFnTerm_intro (progArch A .erased P ext cfg onExit) ext cfg ab onExit (hSys.frame_l cfg onExit) mf.fn plan hValid Pre k k fuel args (hBody ab hAb)
theorem wpProgCall_of_mem2reg_noKept [hSys : HasSyscallFrame A .erased] (plan : Mem2RegPlan) (fuel : Nat)
    (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc) (hValid : checkMem2Reg mf.fn plan = true) (hNil : plan.kept = [])
    (hBody : ∀ ab, mf.abPred ab → A.logic.Entails Pre (wpFuncM (progArch A .erased P ext cfg onExit) ext cfg onExit
      (fun (vals, _) => k vals) k (runPromotedFn (promoteFn mf.fn plan) (A.symAddr ext) ab (A.tlsBase cfg) fuel args))) :
    A.logic.Entails Pre (wpProgCall A .erased P ext cfg onExit sym cc args k) :=
  wpProgCall_of_boundedFnTerm hLookup hCc fun ab hAb =>
    mem2reg_wpFnTerm_noKept (progArch A .erased P ext cfg onExit) ext cfg ab onExit (hSys.frame_l cfg onExit) mf.fn plan hValid hNil Pre k k fuel args (hBody ab hAb)
theorem wpProgCall_of_wpPromotedBlock (plan : Mem2RegPlan) (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc)
    (hValid : checkMem2Reg mf.fn plan = true)
    (hEntry : ∀ ab, mf.abPred ab → A.logic.Entails (A.logic.sepConj Pre (planKeptRes A.logic mf.fn.allocas plan ab))
      (wpPromotedBlock (progArch A .erased P ext cfg onExit) ext cfg ab onExit mf.fn plan k k mf.fn.entry args (initRegs plan))) :
    A.logic.Entails Pre (wpProgCall A .erased P ext cfg onExit sym cc args k) :=
  wpProgCall_of_boundedFnTerm hLookup hCc fun ab hAb =>
    wpFnTerm_of_wpPromotedBlock (progArch A .erased P ext cfg onExit) ext cfg ab onExit mf.fn plan hValid Pre k k args (hEntry ab hAb)
theorem wpProgCall_of_wpPromotedBlock_noKept (plan : Mem2RegPlan) (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc)
    (hValid : checkMem2Reg mf.fn plan = true) (hNil : plan.kept = [])
    (hEntry : ∀ ab, mf.abPred ab → A.logic.Entails Pre
      (wpPromotedBlock (progArch A .erased P ext cfg onExit) ext cfg ab onExit mf.fn plan k k mf.fn.entry args (initRegs plan))) :
    A.logic.Entails Pre (wpProgCall A .erased P ext cfg onExit sym cc args k) :=
  wpProgCall_of_boundedFnTerm hLookup hCc fun ab hAb =>
    wpFnTerm_of_wpPromotedBlock_noKept (progArch A .erased P ext cfg onExit) ext cfg ab onExit mf.fn plan hValid hNil Pre k k args (hEntry ab hAb)
instance instBufRawSoundProgArch {Prop_ : Type} {A : V4Arch Prop_} {raw : BufRawSem}
    {lm : LeakModel} {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    [hRaw : BufRawSound raw A cfg] :
    BufRawSound raw (progArch A lm P ext cfg onExit) cfg where
  rawTable_ok := hRaw.rawTable_ok
  rawRel_ok := hRaw.rawRel_ok

theorem wpProgCall_of_bufReaches {rets : List Val} {raw : BufRawSem}
    [hSys : HasSyscallFrame A .erased] [BufRawSound raw A cfg]
    (plan : Mem2RegPlan) (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc) (hValid : checkMem2Reg mf.fn plan = true)
    (hBody : ∀ ab, mf.abPred ab → ∃ (m₀ m₁ : BufMem) (F : Prop_),
      A.logic.Entails (A.logic.sepConj Pre (planKeptRes A.logic mf.fn.allocas plan ab)) (A.logic.sepConj (interpBufMem A.logic m₀) F) ∧
      BufReaches (promoteFn mf.fn plan) (A.symAddr ext) ab (A.tlsBase cfg) (fun out m' => (∃ nrs, out = .ret rets nrs) ∧ m' = m₁) mf.fn.entry args (initRegs plan) m₀ raw ∧
      A.logic.Entails (A.logic.sepConj (interpBufMem A.logic m₁) F) (A.logic.bupd (A.logic.sepConj (planKeptRes A.logic mf.fn.allocas plan ab) (k rets)))) :
    A.logic.Entails Pre (wpProgCall A .erased P ext cfg onExit sym cc args k) :=
  wpProgCall_of_boundedFnTerm hLookup hCc fun ab hAb =>
    let ⟨m₀, m₁, F, hPre, hReach, hPost⟩ := hBody ab hAb
    wpFnTerm_of_bufReaches (progArch A .erased P ext cfg onExit) ext cfg ab onExit (hSys.frame_l cfg onExit) mf.fn plan hValid args rets m₀ m₁ Pre F k k hPre hReach hPost
theorem wpProgCall_of_bufReaches_noKept {rets : List Val} {m₀ m₁ : BufMem} {F : Prop_} {raw : BufRawSem}
    [hSys : HasSyscallFrame A .erased] [BufRawSound raw A cfg]
    (plan : Mem2RegPlan) (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc) (hValid : checkMem2Reg mf.fn plan = true) (hNil : plan.kept = [])
    (hReach : ∀ ab, mf.abPred ab → BufReaches (promoteFn mf.fn plan) (A.symAddr ext) ab (A.tlsBase cfg)
      (fun out m' => (∃ nrs, out = .ret rets nrs) ∧ m' = m₁) mf.fn.entry args (initRegs plan) m₀ raw)
    (hPost : A.logic.Entails (A.logic.sepConj (interpBufMem A.logic m₁) F) (k rets)) :
    A.logic.Entails (A.logic.sepConj (interpBufMem A.logic m₀) F) (wpProgCall A .erased P ext cfg onExit sym cc args k) :=
  wpProgCall_of_boundedFnTerm hLookup hCc fun ab hAb =>
    wpFnTerm_of_bufReaches_noKept (progArch A .erased P ext cfg onExit) ext cfg ab onExit (hSys.frame_l cfg onExit) mf.fn plan hValid hNil args rets m₀ m₁ F k k (hReach ab hAb) hPost
theorem wpProgCall_of_pureReaches {rets : List Val} {raw : BufRawSem}
    [hSys : HasSyscallFrame A .erased] [BufRawSound raw A cfg]
    (plan : Mem2RegPlan) (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc) (hValid : checkMem2Reg mf.fn plan = true) (hNil : plan.kept = [])
    (hReach : ∀ ab, mf.abPred ab → BufReaches (promoteFn mf.fn plan) (A.symAddr ext) ab (A.tlsBase cfg)
      (fun out m' => (∃ nrs, out = .ret rets nrs) ∧ m' = []) mf.fn.entry args (initRegs plan) [] raw)
    (hPost : A.logic.Entails Pre (k rets)) :
    A.logic.Entails Pre (wpProgCall A .erased P ext cfg onExit sym cc args k) :=
  wpProgCall_of_boundedFnTerm hLookup hCc fun ab hAb =>
    wpFnTerm_of_pureReaches (progArch A .erased P ext cfg onExit) ext cfg ab onExit (hSys.frame_l cfg onExit) mf.fn plan hValid hNil args rets Pre k k (hReach ab hAb) hPost

private def mkPointSpec (P_c : Prop_) (Q_c : List Val → Prop_) : V4CallSpec Prop_ :=
  ⟨cc, fun vs => A.logic.sepConj (A.logic.pure (vs = args)) P_c, fun _ rs => Q_c rs⟩
private theorem mkPointSpec_hasCall {P_c : Prop_} {Q_c : List Val → Prop_}
    (h : A.logic.Entails P_c (wpProgCall A .erased P ext cfg onExit sym cc args Q_c)) :
    (progArch A .erased P ext cfg onExit).hasCall ext sym cc (mkPointSpec (A := A) (cc := cc) (args := args) P_c Q_c) :=
  fun _ => A.logic.pure_sepConj_elim_left fun hEq => hEq ▸ h

theorem wpFuncM_progCall_lemma {α : Type} {kC : List Val → FuncM α} {P_callee F : Prop_} {Q_callee : List Val → Prop_}
    {post : α → Prop_} {tailPost : List Val → Prop_}
    (hSpec : A.logic.Entails P_callee (wpProgCall A .erased P ext cfg onExit sym cc args Q_callee))
    (hPre : A.logic.Entails Pre (A.logic.sepConj P_callee F))
    (hCont : ∀ rs, A.logic.Entails (A.logic.sepConj (Q_callee rs) F) (wpFuncM (progArch A .erased P ext cfg onExit) ext cfg onExit post tailPost (kC rs))) :
    A.logic.Entails Pre (wpFuncM (progArch A .erased P ext cfg onExit) ext cfg onExit post tailPost (.call sym cc args kC)) := by
  let L := A.logic
  exact L.entails_trans (L.entails_trans hPre (L.sepConj_mono (L.pure_sepConj_intro_left (rfl : args = args) (L.entails_refl _)) (L.entails_refl _)))
    (wpFuncM_call_intro (progArch A .erased P ext cfg onExit) ext cfg onExit _ (mkPointSpec_hasCall hSpec) fun rs => by rw [progArch_logic_eq, L.sepConj_comm]; exact hCont rs)
theorem wpFuncM_progCall_spec {α : Type} {kC : List Val → FuncM α} {F : Prop_} {S : MidSpec Prop_} {post : α → Prop_} {tailPost : List Val → Prop_}
    (hSpec : MidSpecOk A .erased P ext cfg onExit sym cc S) (hPre : A.logic.Entails Pre (A.logic.sepConj (S.pre args) F))
    (hCont : ∀ rs, A.logic.Entails (A.logic.sepConj (S.post args rs) F) (wpFuncM (progArch A .erased P ext cfg onExit) ext cfg onExit post tailPost (kC rs))) :
    A.logic.Entails Pre (wpFuncM (progArch A .erased P ext cfg onExit) ext cfg onExit post tailPost (.call sym cc args kC)) :=
  wpFuncM_progCall_lemma (hSpec args) hPre hCont

/-- Tier-1 `bupd`-precondition internal call in `wpFuncM` under `progArch`: absorbs `|==>` via
    `wpProgCall_bupd_elim` and frames `F` across the call. -/
theorem wpFuncM_progCall_bupd {α : Type} {kC : List Val → FuncM α} {P_callee F : Prop_} {Q_callee : List Val → Prop_}
    {post : α → Prop_} {tailPost : List Val → Prop_} [hSys : HasSyscallFrame A .erased]
    (hSpec : A.logic.Entails P_callee (wpProgCall A .erased P ext cfg onExit sym cc args Q_callee))
    (hPre : A.logic.Entails Pre (A.logic.bupd (A.logic.sepConj P_callee F)))
    (hCont : ∀ rs, A.logic.Entails (A.logic.sepConj (Q_callee rs) F)
      (wpFuncM (progArch A .erased P ext cfg onExit) ext cfg onExit post tailPost (kC rs))) :
    A.logic.Entails Pre
      (wpFuncM (progArch A .erased P ext cfg onExit) ext cfg onExit post tailPost (.call sym cc args kC)) := by
  let L := A.logic
  have hFramed : L.Entails (L.sepConj P_callee F)
      (wpProgCall A .erased P ext cfg onExit sym cc args (fun rs => L.sepConj (Q_callee rs) F)) := by
    rw [L.sepConj_comm]
    refine L.entails_trans (L.sepConj_mono (L.entails_refl _) hSpec)
      (L.entails_trans (wpProgCall_frame_l A .erased P ext cfg onExit (hSys.frame_l cfg onExit) sym cc args Q_callee F) ?_)
    exact wpProgCall_mono A .erased P ext cfg onExit fun rs => by
      rw [L.sepConj_comm]; exact L.entails_refl _
  have hBupd : L.Entails Pre
      (wpProgCall A .erased P ext cfg onExit sym cc args (fun rs => L.sepConj (Q_callee rs) F)) :=
    wpProgCall_bupd hPre hFramed
  exact L.entails_trans (L.entails_of_eq (L.sepConj_emp Pre).symm) <|
    L.entails_trans (L.sepConj_mono (L.pure_sepConj_intro_left (rfl : args = args) (L.entails_refl _)) (L.entails_refl _)) <|
      wpFuncM_call_intro (progArch A .erased P ext cfg onExit) ext cfg onExit _ (mkPointSpec_hasCall hBupd) fun rs => by
        rw [progArch_logic_eq, L.emp_sepConj]; exact hCont rs

/-- Tier-1 `bupd`-precondition external call in `wpFuncM` under `progArch` (`P.fns sym = none`):
    absorbs `|==>` before entering the external call and frames `F` across it. -/
theorem wpFuncM_call_bupd {α : Type} {kC : List Val → FuncM α} {spec : V4CallSpec Prop_}
    {F : Prop_} {post : α → Prop_} {tailPost : List Val → Prop_} [hSys : HasSyscallFrame A .erased]
    (hNone : P.fns sym = none) (hExt : A.hasCall ext sym cc spec)
    (hPre : A.logic.Entails Pre (A.logic.bupd (A.logic.sepConj (spec.pre args) F)))
    (hCont : ∀ rs, A.logic.Entails (A.logic.sepConj (spec.post args rs) F)
      (wpFuncM (progArch A .erased P ext cfg onExit) ext cfg onExit post tailPost (kC rs))) :
    A.logic.Entails Pre
      (wpFuncM (progArch A .erased P ext cfg onExit) ext cfg onExit post tailPost (.call sym cc args kC)) :=
  wpFuncM_progCall_bupd
    (P_callee := spec.pre args) (Q_callee := spec.post args)
    (wpProgCall_ext hNone hExt (A.logic.entails_of_eq (A.logic.sepConj_emp _).symm) fun rs => by
      rw [A.logic.sepConj_emp]; exact A.logic.entails_refl _)
    hPre hCont
theorem wpFuncM_progTailCall_lemma {α : Type} {P_callee F : Prop_} {Q_callee : List Val → Prop_} {post : α → Prop_} {tailPost : List Val → Prop_}
    (hSpec : A.logic.Entails P_callee (wpProgCall A .erased P ext cfg onExit sym cc args Q_callee))
    (hPre : A.logic.Entails Pre (A.logic.sepConj P_callee F)) (hCont : ∀ rs, A.logic.Entails (A.logic.sepConj (Q_callee rs) F) (tailPost rs)) :
    A.logic.Entails Pre (wpFuncM (progArch A .erased P ext cfg onExit) ext cfg onExit post tailPost (.tailCall sym cc args)) := by
  let L := A.logic
  exact L.entails_trans (L.entails_trans hPre (L.sepConj_mono (L.pure_sepConj_intro_left (rfl : args = args) (L.entails_refl _)) (L.entails_refl _)))
    (wpFuncM_tailCall_intro (progArch A .erased P ext cfg onExit) ext cfg onExit _ (mkPointSpec_hasCall hSpec) fun rs => by rw [progArch_logic_eq, L.sepConj_comm]; exact hCont rs)
theorem wpFuncM_progLiftedCall_lemma {α : Type} {cells : List (BitVec 64 × MemW × Option Val)} {kC : List Val → List (Option Val) → FuncM α}
    {P_callee F : Prop_} {Q_callee : List Val → Prop_} {post : α → Prop_} {tailPost : List Val → Prop_} [hSys : HasSyscallFrame A .erased]
    (hSpec : A.logic.Entails P_callee (wpProgCall A .erased P ext cfg onExit sym cc args Q_callee))
    (hPre : A.logic.Entails (A.logic.sepConj Pre (outCellsRes A.logic cells)) (A.logic.sepConj P_callee F))
    (hPost : ∀ rs, A.logic.Entails (A.logic.sepConj F (Q_callee rs)) (A.logic.sepExistsT fun nextVals : List (Option Val) =>
      A.logic.sepConj (A.logic.pure (nextVals.length = cells.length ∧ outValsWf cells nextVals))
        (A.logic.sepConj (outCellsRes A.logic (updateCellVals cells nextVals)) (wpFuncM (progArch A .erased P ext cfg onExit) ext cfg onExit post tailPost (kC rs nextVals))))) :
    A.logic.Entails Pre (wpFuncM (progArch A .erased P ext cfg onExit) ext cfg onExit post tailPost (.liftedCall sym cc args cells kC)) := by
  let L := A.logic
  have hFramed : L.Entails (L.sepConj P_callee F) (wpProgCall A .erased P ext cfg onExit sym cc args (fun rs => L.sepConj F (Q_callee rs))) := by
    rw [L.sepConj_comm]; exact L.entails_trans (L.sepConj_mono (L.entails_refl _) hSpec) (wpProgCall_frame_l A .erased P ext cfg onExit (hSys.frame_l cfg onExit) sym cc args Q_callee F)
  exact L.entails_trans (L.entails_of_eq (L.sepConj_emp Pre).symm)
    (wpFuncM_liftedCall_intro (progArch A .erased P ext cfg onExit) ext cfg onExit _ (mkPointSpec_hasCall hFramed)
      (L.entails_trans hPre (L.pure_sepConj_intro_left (rfl : args = args) (L.entails_refl _))) fun rs => by rw [progArch_logic_eq, L.emp_sepConj]; exact hPost rs)
theorem wpFuncM_progLiftedCall_1_lemma {α : Type} {addr : BitVec 64} {w : MemW} {curVal : Option Val} {kC : List Val → List (Option Val) → FuncM α}
    {P_callee F : Prop_} {Q_callee : List Val → Prop_} {post : α → Prop_} {tailPost : List Val → Prop_} [hSys : HasSyscallFrame A .erased]
    (hSpec : A.logic.Entails P_callee (wpProgCall A .erased P ext cfg onExit sym cc args Q_callee))
    (hPre : A.logic.Entails (A.logic.sepConj Pre (outCellRes A.logic (addr, w, curVal))) (A.logic.sepConj P_callee F))
    (hPost : ∀ rs, A.logic.Entails (A.logic.sepConj F (Q_callee rs)) (A.logic.sepExistsT fun nextVal : Option Val =>
      A.logic.sepConj (A.logic.pure (match nextVal with | none => True | some v => v.ty = w.toTy))
        (A.logic.sepConj (outCellRes A.logic (addr, w, nextVal)) (wpFuncM (progArch A .erased P ext cfg onExit) ext cfg onExit post tailPost (kC rs [nextVal]))))) :
    A.logic.Entails Pre (wpFuncM (progArch A .erased P ext cfg onExit) ext cfg onExit post tailPost (.liftedCall sym cc args [(addr, w, curVal)] kC)) := by
  let L := A.logic
  refine wpFuncM_progLiftedCall_lemma hSpec (by simp only [outCellsRes, L.sepConj_emp]; exact hPre) fun rs =>
    L.entails_trans (hPost rs) (L.sepExistsT_elim fun nv => L.entails_trans ?_ (L.sepExistsT_intro _ [nv]))
  refine L.pure_sepConj_elim_left fun hTy => L.pure_sepConj_intro_left ⟨rfl, ⟨hTy, trivial⟩⟩ ?_
  simp only [updateCellVals, outCellsRes, L.sepConj_emp]; exact L.entails_refl _

end MidProgBridge

/-! ## 2. Explicit-Value Stepping Lemmas for `BufFuncMReaches` & `wpFuncM` -/

section BufStepLemmas
variable {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
  {rest : List PromotedOp} {env : List Val} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
  {m : BufMem} {Q : α → BufMem → Prop} {raw : BufRawSem}

theorem buf_step_pure_val {pop : CorePureOp} {argVars : List VarId} {v : Val}
    (hVal : evalCorePureOp symAddr ab tls pop (envGetList env argVars) = v)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (v :: env) regs k) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.pure pop argVars) :: rest) env regs k) Q raw := by simp only [evalPromotedOps, hVal]; exact hCont
theorem buf_step_regLoad_val {idx : Nat} {w : MemW} {v : Val} (hGet : regGet regs idx = some v)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (v :: env) regs k) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.regLoad idx w :: rest) env regs k) Q raw := by simp only [evalPromotedOps, hGet]; exact hCont
theorem buf_step_regStore_val {idx : Nat} {w : MemW} {valVar : VarId} {regs' : RegEnv} {v : Val}
    (hNorm : normStoreVal w (envGet env valVar) = v) (hSet : regSet regs idx v = regs')
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest env regs' k) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.regStore idx w valVar :: rest) env regs k) Q raw := by simp only [evalPromotedOps, hNorm, hSet]; exact hCont
theorem buf_step_isaRaw_rel {id : RawId} {eff : RawEffect} {timing : RawTiming} {retTys : List Ty}
    {argVars : List VarId} {ins : List Val}
    (hTab : raw.rawTable id = some (eff, timing, retTys))
    (hIns : envGetList env argVars = ins)
    (hCont : ∀ outs : List Val, raw.rawRel id ins outs → outs.length = retTys.length →
      BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (outs.reverse ++ env) regs k) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw id argVars) :: rest) env regs k) Q raw := by
  simp only [evalPromotedOps, hIns]; exact BufFuncMReaches.isaRaw hTab hCont
theorem buf_step_isaRaw_det {id : RawId} {eff : RawEffect} {timing : RawTiming} {retTys : List Ty}
    {argVars : List VarId} {ins outs : List Val}
    (hTab : raw.rawTable id = some (eff, timing, retTys))
    (hIns : envGetList env argVars = ins)
    (hDet : ∀ outs', raw.rawRel id ins outs' → outs' = outs)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (outs.reverse ++ env) regs k) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw id argVars) :: rest) env regs k) Q raw := by
  simp only [evalPromotedOps, hIns]; exact BufFuncMReaches.isaRaw_det hTab hDet hCont
theorem buf_step_isaRaw_det1 {id : RawId} {eff : RawEffect} {timing : RawTiming} {retTys : List Ty}
    {argVars : List VarId} {ins : List Val} {out : Val}
    (hTab : raw.rawTable id = some (eff, timing, retTys))
    (hIns : envGetList env argVars = ins)
    (hDet : ∀ outs', raw.rawRel id ins outs' → outs' = [out])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (out :: env) regs k) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw id argVars) :: rest) env regs k) Q raw :=
  buf_step_isaRaw_det hTab hIns hDet hCont
theorem buf_step_load_at {w : MemW} {addrVar : VarId} (idx : Nat) {c : BufCell} {addr : BitVec 64} {v : Val}
    (hAddr : (envGet env addrVar).as64 = addr) (hAt : m[idx]? = some c) (hRead : c.read addr w = some v)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (v :: env) regs k) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.load w addrVar) :: rest) env regs k) Q raw := by simp only [evalPromotedOps, hAddr]; exact BufFuncMReaches.load_at hAt hRead hCont
theorem buf_step_store_at {w : MemW} {addrVar valVar : VarId} (idx : Nat) {c : BufCell} {addr : BitVec 64} {v : Val} {cs' : List BufCell}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = v) (hAt : m[idx]? = some c) (hWrite : c.write addr w v = some cs')
    (hCont : BufFuncMReaches (BufMem.replaceAt m idx cs') (evalPromotedOps symAddr ab tls rest env regs k) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.store w addrVar valVar) :: rest) env regs k) Q raw := by simp only [evalPromotedOps, hAddr, hVal]; exact BufFuncMReaches.store_at hAt hWrite hCont
theorem buf_step_store_at_eq {w : MemW} {addrVar valVar : VarId} (idx : Nat) {c : BufCell} {addr : BitVec 64} {v : Val} {cs' : List BufCell} {m' : BufMem}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = v) (hAt : m[idx]? = some c) (hWrite : c.write addr w v = some cs')
    (hRep : BufMem.replaceAt m idx cs' = m')
    (hCont : BufFuncMReaches m' (evalPromotedOps symAddr ab tls rest env regs k) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.store w addrVar valVar) :: rest) env regs k) Q raw := by
  subst hRep; exact buf_step_store_at idx hAddr hVal hAt hWrite hCont
theorem buf_step_load_uninit_exact_at {w : MemW} {addrVar : VarId} (idx : Nat) {base : BitVec 64}
    (hAddr : (envGet env addrVar).as64 = base) (hAt : m[idx]? = some (.uninit base w.bytes))
    (hCont : ∀ bs : List (BitVec 8), bs.length = w.bytes → BufFuncMReaches (BufMem.replaceAt m idx [.init base .full bs]) (evalPromotedOps symAddr ab tls rest (Val.decodeLE w bs :: env) regs k) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.load w addrVar) :: rest) env regs k) Q raw := by simp only [evalPromotedOps, hAddr]; exact BufFuncMReaches.load_uninit_exact_at hAt hCont
theorem buf_step_load_uninit_exact_at_eq {w : MemW} {addrVar : VarId} (idx : Nat) {base : BitVec 64}
    {mkM' : List (BitVec 8) → BufMem}
    (hAddr : (envGet env addrVar).as64 = base) (hAt : m[idx]? = some (.uninit base w.bytes))
    (hRep : ∀ bs : List (BitVec 8), BufMem.replaceAt m idx [.init base .full bs] = mkM' bs)
    (hCont : ∀ bs : List (BitVec 8), bs.length = w.bytes → BufFuncMReaches (mkM' bs) (evalPromotedOps symAddr ab tls rest (Val.decodeLE w bs :: env) regs k) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.load w addrVar) :: rest) env regs k) Q raw :=
  buf_step_load_uninit_exact_at idx hAddr hAt fun bs hLen => by rw [hRep bs]; exact hCont bs hLen
theorem buf_step_term_ret {retVars : List VarId} {vs : List Val} {QS : StepOutcome → BufMem → Prop}
    (hVs : envGetList env retVars = vs) (hQ : QS (.ret vs regs) m) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls [] env regs (fun e r => evalPromotedTerm (.ret retVars) e r)) QS raw := by simp only [evalPromotedOps, evalPromotedTerm, hVs]; exact BufFuncMReaches.ret hQ
theorem buf_step_term_br {tgt : BlockId} {argVars : List VarId} {vs : List Val} {QS : StepOutcome → BufMem → Prop}
    (hVs : envGetList env argVars = vs) (hQ : QS (.jump tgt vs regs) m) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls [] env regs (fun e r => evalPromotedTerm (.br tgt argVars) e r)) QS raw := by simp only [evalPromotedOps, evalPromotedTerm, hVs]; exact BufFuncMReaches.ret hQ
theorem buf_step_term_condBr {condVar : VarId} {tb : BlockId} {tArgs : List VarId} {eb : BlockId} {eArgs : List VarId}
    {b : Bool} {tvs evs : List Val} {QS : StepOutcome → BufMem → Prop}
    (hCond : (envGet env condVar).asBool = b) (hT : envGetList env tArgs = tvs) (hE : envGetList env eArgs = evs)
    (hQ : if b then QS (.jump tb tvs regs) m else QS (.jump eb evs regs) m) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls [] env regs (fun e r => evalPromotedTerm (.condBr condVar tb tArgs eb eArgs) e r)) QS raw := by
  simp only [evalPromotedOps, evalPromotedTerm, hCond, hT, hE]; cases b <;> simpa only [Bool.false_eq_true, ↓reduceIte] using BufFuncMReaches.ret hQ

@[expose] def allOrigPure : List PromotedOp → Bool | [] => true | .orig (.pure _ _) :: tl => allOrigPure tl | _ => false
theorem evalPromotedOps_split_pure (ops₁ ops₂ : List PromotedOp) (hPure : allOrigPure ops₁ = true) (env0 : List Val) (regs0 : RegEnv) (k0 : List Val → RegEnv → FuncM α) :
    evalPromotedOps symAddr ab tls (ops₁ ++ ops₂) env0 regs0 k0 = evalPromotedOps symAddr ab tls ops₁ env0 regs0 (fun e' r' => evalPromotedOps symAddr ab tls ops₂ e' r' k0) := by
  induction ops₁ generalizing env0 with
  | nil => rfl
  | cons op _ ih => cases op with | orig o => (cases o with | pure _ _ => exact ih hPure _ | _ => cases hPure) | _ => cases hPure
theorem buf_split_ops (n : Nat) {ops : List PromotedOp} (hPure : allOrigPure (ops.take n) = true)
    (h : BufFuncMReaches m (evalPromotedOps symAddr ab tls (ops.take n) env regs (fun e' r' => evalPromotedOps symAddr ab tls (ops.drop n) e' r' k)) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls ops env regs k) Q raw := by rw [← List.take_append_drop n ops, evalPromotedOps_split_pure _ _ hPure]; exact h

end BufStepLemmas

section FuncMStepLemmas
variable {Prop_ α : Type} {A : V4Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
  {post : α → Prop_} {tailPost : List Val → Prop_} {P : Prop_}
  {rest : List PromotedOp} {env : List Val} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}

theorem funcm_step_pure_val {pop : CorePureOp} {argVars : List VarId} {v : Val}
    (hVal : evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) pop (envGetList env argVars) = v)
    (hCont : A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) rest (v :: env) regs k))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) (.orig (.pure pop argVars) :: rest) env regs k)) := by simp only [evalPromotedOps, hVal]; exact hCont
theorem funcm_step_regLoad_val {idx : Nat} {w : MemW} {v : Val} (hGet : regGet regs idx = some v)
    (hCont : A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) rest (v :: env) regs k))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) (.regLoad idx w :: rest) env regs k)) := by simp only [evalPromotedOps, hGet]; exact hCont
theorem funcm_step_regStore_val {idx : Nat} {w : MemW} {valVar : VarId} {regs' : RegEnv} {v : Val}
    (hNorm : normStoreVal w (envGet env valVar) = v) (hSet : regSet regs idx v = regs')
    (hCont : A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) rest env regs' k))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) (.regStore idx w valVar :: rest) env regs k)) := by simp only [evalPromotedOps, hNorm, hSet]; exact hCont
theorem funcm_step_term_ret {postS : StepOutcome → Prop_} {retVars : List VarId} {vs : List Val}
    (hVs : envGetList env retVars = vs) (hCont : A.logic.Entails P (postS (.ret vs regs))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit postS tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) [] env regs (fun e r => evalPromotedTerm (.ret retVars) e r))) := by simp only [evalPromotedOps, evalPromotedTerm, hVs, wpFuncM]; exact hCont
theorem funcm_step_term_br {postS : StepOutcome → Prop_} {tgt : BlockId} {argVars : List VarId} {vs : List Val}
    (hVs : envGetList env argVars = vs) (hCont : A.logic.Entails P (postS (.jump tgt vs regs))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit postS tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) [] env regs (fun e r => evalPromotedTerm (.br tgt argVars) e r))) := by simp only [evalPromotedOps, evalPromotedTerm, hVs, wpFuncM]; exact hCont
theorem funcm_step_term_condBr {postS : StepOutcome → Prop_} {condVar : VarId} {tb : BlockId} {tArgs : List VarId} {eb : BlockId} {eArgs : List VarId}
    {b : Bool} {tvs evs : List Val} (hCond : (envGet env condVar).asBool = b) (hT : envGetList env tArgs = tvs) (hE : envGetList env eArgs = evs)
    (hCont : A.logic.Entails P (if b then postS (.jump tb tvs regs) else postS (.jump eb evs regs))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit postS tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) [] env regs (fun e r => evalPromotedTerm (.condBr condVar tb tArgs eb eArgs) e r))) := by
  simp only [evalPromotedOps, evalPromotedTerm, hCond, hT, hE]; cases b <;> simpa only [Bool.false_eq_true, ↓reduceIte, wpFuncM] using hCont
theorem funcm_step_term_tailCall {postS : StepOutcome → Prop_} {sym : SymId} {cc : CallConvId} {argVars : List VarId} {vs : List Val}
    (hVs : envGetList env argVars = vs) (hCont : A.logic.Entails P (wpFuncM A envCtx cfg onExit postS tailPost (.tailCall sym cc vs))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit postS tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) [] env regs (fun e r => evalPromotedTerm (.tailCall sym cc argVars) e r))) := by simp only [evalPromotedOps, evalPromotedTerm, hVs]; exact hCont
theorem funcm_step_call_val {sym : SymId} {cc : CallConvId} {argVars : List VarId} {vs : List Val} (hVs : envGetList env argVars = vs)
    (hCont : A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (.call sym cc vs fun rs => evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) rest (rs.reverse ++ env) regs k))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) (.orig (.call sym cc argVars) :: rest) env regs k)) := by simp only [evalPromotedOps, hVs]; exact hCont
theorem funcm_step_callGuard_val {sym : SymId} {cc : CallConvId} {argVars : List VarId} {retArity : Nat} {vs : List Val} (hVs : envGetList env argVars = vs)
    (hCont : A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (.call sym cc vs fun rs =>
      if rs.length == retArity then evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) rest (rs.reverse ++ env) regs k else .unreachable))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) (.callGuard sym cc argVars retArity :: rest) env regs k)) := by simp only [evalPromotedOps, hVs]; exact hCont
theorem funcm_step_liftedCall_val {sym : SymId} {cc : CallConvId} {argVars : List VarId} {outFields : List (Nat × PromotedField)}
    {retArity? retArityNorm : Option Nat} {vs : List Val} {cells : List (BitVec 64 × MemW × Option Val)} {fieldIdxs : List Nat}
    (hVs : envGetList env argVars = vs) (hCells : outFields.map (fun (idx, f) => (ab f.slot + BitVec.ofNat 64 f.off, f.w, regGet regs idx)) = cells)
    (hIdxs : outFields.map Prod.fst = fieldIdxs) (hArity : retArity? = retArityNorm)
    (hCont : A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (.liftedCall sym cc vs cells fun rs newVals =>
      let regs' := regSetMany regs fieldIdxs newVals
      match retArityNorm with
      | none => evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) rest (rs.reverse ++ env) regs' k
      | some r => if rs.length == r then evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) rest (rs.reverse ++ env) regs' k else .unreachable))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) (.liftedCall sym cc argVars outFields retArity? :: rest) env regs k)) := by
  subst hVs hCells hIdxs hArity; cases retArity? <;> exact hCont
theorem funcm_step_load_val {w : MemW} {addrVar : VarId} {addr : BitVec 64} (hAddr : (envGet env addrVar).as64 = addr)
    (hCont : A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (.load w addr fun v => evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) rest (v :: env) regs k))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) (.orig (.load w addrVar) :: rest) env regs k)) := by simp only [evalPromotedOps, hAddr]; exact hCont
theorem funcm_step_store_val {w : MemW} {addrVar valVar : VarId} {addr : BitVec 64} {v : Val}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = v)
    (hCont : A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (.store w addr v fun () => evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) rest env regs k))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) (.orig (.store w addrVar valVar) :: rest) env regs k)) := by simp only [evalPromotedOps, hAddr, hVal]; exact hCont
theorem funcm_step_isaRaw_val {id : RawId} {argVars : List VarId} {vs : List Val} (hVs : envGetList env argVars = vs)
    (hCont : A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (.isaRaw id vs fun outs => evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) rest (outs.reverse ++ env) regs k))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) (.orig (.isaRaw id argVars) :: rest) env regs k)) := by simp only [evalPromotedOps, hVs]; exact hCont
theorem funcm_load_ptsTo_pulled {w : MemW} {a : BitVec 64} {kL : Val → FuncM α} {dq : Dfrac} {bs : List (BitVec 8)} {F : Prop_}
    (hPull : P = A.logic.sepConj (A.logic.ptsTo a dq bs) F) (hLen : bs.length = w.bytes)
    (hK : A.logic.Entails (A.logic.sepConj F (A.logic.ptsTo a dq bs)) (wpFuncM A envCtx cfg onExit post tailPost (kL (Val.decodeLE w bs)))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (.load w a kL)) := by rw [hPull]; exact wpFuncM_load_ptsTo A envCtx cfg onExit hLen hK
theorem funcm_load_slice_pulled {w : MemW} {base addr : BitVec 64} {off : Nat} {kL : Val → FuncM α}
    {dq : Dfrac} {bs : List (BitVec 8)} {F : Prop_}
    (hPull : P = A.logic.sepConj (A.logic.ptsTo base dq bs) F)
    (hAddr : addr = base + BitVec.ofNat 64 off) (hBound : off + w.bytes ≤ bs.length)
    (hK : A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (kL (Val.decodeLE w ((bs.drop off).take w.bytes))))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (.load w addr kL)) := by
  letI : IpmLogic Prop_ := A.logic
  subst hAddr; rw [hPull]
  have hFocus := AtomSep.IPM.EnvsEntails.ptsTo_focus_ro_wandG (L := A.logic)
    (base := base) (dq := dq) (bs := bs) (off := off) (len := w.bytes) hBound
  refine A.logic.entails_trans (IpmLogic.sepConj_mono_left F hFocus) ?_
  rw [A.logic.sepConj_assoc]
  have hLen : ((bs.drop off).take w.bytes).length = w.bytes := by
    simp [List.length_take, List.length_drop]; omega
  refine wpFuncM_load_ptsTo A envCtx cfg onExit hLen ?_
  rw [A.logic.sepConj_comm, ← A.logic.sepConj_assoc]
  refine A.logic.entails_trans (IpmLogic.sepConj_mono_left F (IpmLogic.sepImp_mp_symm _ _)) ?_
  rwa [← hPull]
theorem funcm_load_byte0_eq_pulled {base : BitVec 64} {kL : Val → FuncM α}
    {dq : Dfrac} {bs tail : List (BitVec 8)} {b0 : BitVec 8} {F : Prop_}
    (hPull : P = A.logic.sepConj (A.logic.ptsTo base dq bs) F)
    (hCons : bs = b0 :: tail)
    (hK : A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (kL (.int .w8 b0)))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (.load .w8 base kL)) := by
  have hBound : 0 + MemW.w8.bytes ≤ bs.length := by rw [hCons]; simp [MemW.bytes]
  refine funcm_load_slice_pulled hPull (BitVec.add_zero base).symm hBound ?_
  have hTake : Val.decodeLE .w8 ((bs.drop 0).take MemW.w8.bytes) = .int .w8 b0 := by
    rw [hCons]; rfl
  rwa [hTake]
theorem funcm_load_uninit_pulled {w : MemW} {a : BitVec 64} {kL : Val → FuncM α} {F : Prop_}
    (hPull : P = A.logic.sepConj (A.logic.ptsToUninit a w.bytes) F)
    (hK : ∀ bs : List (BitVec 8), bs.length = w.bytes → A.logic.Entails (A.logic.sepConj F (A.logic.ptsTo a .full bs)) (wpFuncM A envCtx cfg onExit post tailPost (kL (Val.decodeLE w bs)))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (.load w a kL)) := by rw [hPull]; exact wpFuncM_load_uninit A envCtx cfg onExit hK
theorem funcm_store_full_pulled {w : MemW} {a : BitVec 64} {v : Val} {kS : Unit → FuncM α} {oldBs : List (BitVec 8)} {F : Prop_}
    (hPull : P = A.logic.sepConj (A.logic.ptsTo a .full oldBs) F) (hLen : oldBs.length = w.bytes)
    (hK : A.logic.Entails (A.logic.sepConj F (A.logic.ptsTo a .full (Val.encodeLE w v))) (wpFuncM A envCtx cfg onExit post tailPost (kS ()))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (.store w a v kS)) := by rw [hPull]; exact wpFuncM_store_full A envCtx cfg onExit hLen hK
theorem funcm_store_uninit_pulled {w : MemW} {a : BitVec 64} {v : Val} {kS : Unit → FuncM α} {F : Prop_}
    (hPull : P = A.logic.sepConj (A.logic.ptsToUninit a w.bytes) F)
    (hK : A.logic.Entails (A.logic.sepConj F (A.logic.ptsTo a .full (Val.encodeLE w v))) (wpFuncM A envCtx cfg onExit post tailPost (kS ()))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (.store w a v kS)) := by rw [hPull]; exact wpFuncM_store_uninit A envCtx cfg onExit hK

end FuncMStepLemmas

theorem sep_pick_entails {Prop_ : Type} [L : IpmLogic Prop_] {P T R Q : Prop_}
    (hEq : P = L.sepConj T R) (hGoal : L.Entails (L.sepConj T R) Q) : L.Entails P Q := by rw [hEq]; exact hGoal

theorem tier1_plan_eq_of_entryAbs (plan : Mem2RegPlan) (eabs : List (List AbsPtr))
    (h : plan.entryAbs = eabs) :
    plan = { plan with entryAbs := eabs } := by
  cases plan; simp only at h; subst h; rfl

theorem tier1_inferEntryAbs_eq {fn : ProofLib.V4.V4Fn}
    {retArities : List (ProofLib.V4.CallConvId × Nat)} {table : List (List AbsPtr)}
    (hEq : beqAbsPtrTable (inferEntryAbs fn retArities) table = true) :
    inferEntryAbs fn retArities = table :=
  eq_of_beqAbsPtrTable hEq

end

/-! ## 3. Kernel-Safe MetaM Engine (Reusing `CorePureEval`) -/

meta section

open Lean Meta Elab Tactic AtomSep.IPM ProofLib.V4.Tactics

private def valTy : Expr := mkConst ``ProofLib.V4.Val
private def listValTy : Expr := mkApp (mkConst ``List [Level.zero]) valTy
private def optValTy : Expr := mkApp (mkConst ``Option [Level.zero]) valTy
private def someVal (v : Expr) : Expr := mkApp2 (mkConst ``Option.some [Level.zero]) valTy v
private def finishGoal (g : MVarId) (subTy : Expr) (mkPf : Expr → Expr) : TacticM Bool := do
  let mv ← mkFreshExprMVar subTy; g.assign (mkPf mv); replaceMainGoal [mv.mvarId!]; return true

private partial def unpackListDefault (e : Expr) (whnfHd : Bool := false) : MetaM (List Expr × Option Expr) := do
  let e' ← whnfDefault e
  if e'.isAppOfArity ``List.nil 1 then return ([], none)
  else if e'.isAppOfArity ``List.cons 3 then
    let hd ← if whnfHd then whnfDefault e'.getAppArgs[1]! else pure e'.getAppArgs[1]!
    let (tl, rest?) ← unpackListDefault e'.getAppArgs[2]! whnfHd; return (hd :: tl, rest?)
  else return ([], some e')
private partial def unpackRegEnv (e : Expr) : MetaM (List Expr × Option Expr) := do
  let e' ← whnfR e
  let e' ← if e'.isAppOfArity ``List.nil 1 || e'.isAppOfArity ``List.cons 3 then pure e' else whnfDefault e'
  if e'.isAppOfArity ``List.nil 1 then return ([], none)
  else if e'.isAppOfArity ``List.cons 3 then
    let (tl, rest?) ← unpackRegEnv e'.getAppArgs[2]!; return (e'.getAppArgs[1]! :: tl, rest?)
  else return ([], some e)
public def evalEnvAs64Pf (envExpr idxExpr : Expr) : MetaM (Expr × Expr) := do
  let (rawVal, hGet) ← evalEnvGetPf envExpr idxExpr; let v' ← whnfR rawVal
  let hAs0 ← mkCongrArg (mkConst ``ProofLib.V4.Val.as64) hGet
  if v'.isAppOfArity ``ProofLib.V4.Val.int 2 then
    if ← withTransparency .reducible <| isDefEq v'.getAppArgs[0]! (mkConst ``ProofLib.V4.W.w64) then
      return (v'.getAppArgs[1]!, ← mkEqTrans hAs0 (mkApp (mkConst ``val_as64_int) v'.getAppArgs[1]!))
  return (mkApp (mkConst ``ProofLib.V4.Val.as64) rawVal, hAs0)
public def evalEnvAsBoolPf (envExpr idxExpr : Expr) : MetaM (Expr × Expr) := do
  let (rawVal, hGet) ← evalEnvGetPf envExpr idxExpr; let v' ← whnfR rawVal
  let hAs0 ← mkCongrArg (mkConst ``ProofLib.V4.Val.asBool) hGet
  if v'.isAppOfArity ``ProofLib.V4.Val.bool 1 then
    return (v'.getAppArgs[0]!, ← mkEqTrans hAs0 (mkApp (mkConst ``val_asBool_bool) v'.getAppArgs[0]!))
  return (mkApp (mkConst ``ProofLib.V4.Val.asBool) rawVal, hAs0)
private def extractTermFromCont? (k : Expr) : MetaM (Option Expr) := do
  let k' ← whnfR k
  if k'.isAppOfArity ``evalPromotedTerm 1 && !k'.getAppArgs[0]!.hasLooseBVars then
    return some (← whnfR k'.getAppArgs[0]!)
  match k' with
  | .lam _ _ (.lam _ _ body _) _ =>
      if body.isAppOfArity ``evalPromotedTerm 3 && !body.getAppArgs[0]!.hasLooseBVars then
        return some (← whnfR body.getAppArgs[0]!)
      return none
  | .lam _ _ body _ =>
      if body.isAppOfArity ``evalPromotedTerm 2 && !body.getAppArgs[0]!.hasLooseBVars then
        return some (← whnfR body.getAppArgs[0]!)
      return none
  | _ => return none
private partial def unfoldToConst? (target : Name) (e : Expr) : MetaM (Option Expr) := do
  let e' ← whnfR e; if e'.getAppFn.constName? == some target then return some e'
  if let some e'' ← unfoldDefinition? e' then return ← unfoldToConst? target e'' else return none
private def stripGoalMData : TacticM Expr := do
  let g ← getMainGoal; let gType0 ← g.withContext <| instantiateMVars (← g.getType)
  let gType := gType0.consumeMData; if gType0.isMData then replaceMainGoal [← g.withContext <| g.replaceTargetDefEq gType]
  return gType
/-! ### Fast MetaM `inferEntryAbs` & Structural O(N) `promoteBlock` Proof Engine -/

private inductive MetaAbsPtr where
  | unknown
  | const64 (c : UInt64)
  | alloca (s : Nat) (off : UInt64)
  deriving BEq, Hashable, Inhabited

private def absPtrTy : Expr := mkConst ``AbsPtr
private def listAbsPtrTy : Expr := mkApp (mkConst ``List [Level.zero]) absPtrTy
private def tableAbsPtrTy : Expr := mkApp (mkConst ``List [Level.zero]) listAbsPtrTy

private def reifyBv64 (v : UInt64) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit v.toNat)

private def reifyAbsPtr : MetaAbsPtr → Expr
  | .unknown => mkConst ``AbsPtr.unknown
  | .const64 c => mkApp (mkConst ``AbsPtr.const64) (reifyBv64 c)
  | .alloca s off => mkApp2 (mkConst ``AbsPtr.alloca) (mkNatLit s) (reifyBv64 off)

private def reifyAbsPtrList (xs : List MetaAbsPtr) : Expr :=
  packListPrefix absPtrTy (xs.map reifyAbsPtr) none

private def reifyAbsPtrTable (tbl : List (List MetaAbsPtr)) : Expr :=
  packListPrefix listAbsPtrTy (tbl.map reifyAbsPtrList) none

private def uint64OfInt (i : Int) : UInt64 :=
  match i with
  | .ofNat n => UInt64.ofNat n
  | .negSucc k =>
      let m := (k + 1) % 18446744073709551616
      if m == 0 then 0 else UInt64.ofNat (18446744073709551616 - m)

private partial def evalIntLit? (e : Expr) (fuel : Nat := 12) : MetaM (Option Int) := do
  if fuel == 0 then return none
  let e' := e.consumeMData
  if e'.isAppOfArity ``Int.ofNat 1 then
    return (← evalNatLit? e'.getAppArgs[0]!).map Int.ofNat
  if e'.isAppOfArity ``Int.negSucc 1 then
    return (← evalNatLit? e'.getAppArgs[0]!).map Int.negSucc
  if e'.isAppOfArity ``OfNat.ofNat 3 then
    return (← evalNatLit? e'.getAppArgs[1]!).map Int.ofNat
  if e'.isAppOfArity ``Neg.neg 3 then
    return (← evalIntLit? e'.getAppArgs[2]! (fuel - 1)).map (-·)
  let ew ← whnfDefault e'
  if ew == e' then return none
  evalIntLit? ew (fuel - 1)

private partial def evalBv64Lit? (e : Expr) (fuel : Nat := 12) : MetaM (Option UInt64) := do
  if fuel == 0 then return none
  let e' := e.consumeMData
  if e'.isAppOfArity ``BitVec.ofNat 2 then
    return (← evalNatLit? e'.getAppArgs[1]!).map UInt64.ofNat
  if e'.isAppOfArity ``OfNat.ofNat 3 then
    return (← evalNatLit? e'.getAppArgs[1]!).map UInt64.ofNat
  if e'.isAppOfArity ``BitVec.ofInt 2 then
    return (← evalIntLit? e'.getAppArgs[1]!).map uint64OfInt
  if e'.isAppOfArity ``BitVec.ofFin 2 then
    let finE := e'.getAppArgs[1]!.consumeMData
    if finE.isAppOfArity ``Fin.mk 3 then
      return (← evalNatLit? finE.getAppArgs[1]!).map UInt64.ofNat
  let ew ← whnfDefault e'
  if ew == e' then return none
  evalBv64Lit? ew (fuel - 1)

private def evalAbsPtrLit? (e : Expr) : MetaM (Option MetaAbsPtr) := do
  let e' ← whnfR e
  let e' ← if e'.getAppFn.constName? == some ``AbsPtr.unknown ||
      e'.getAppFn.constName? == some ``AbsPtr.const64 ||
      e'.getAppFn.constName? == some ``AbsPtr.alloca then pure e' else whnfDefault e'
  match e'.getAppFn.constName?, e'.getAppArgs with
  | some ``AbsPtr.unknown, #[] => return some .unknown
  | some ``AbsPtr.const64, #[c] => return (← evalBv64Lit? c).map .const64
  | some ``AbsPtr.alloca, #[s, o] =>
      let some sn ← evalNatLit? s | return none
      let some on ← evalBv64Lit? o | return none
      return some (.alloca sn on)
  | _, _ => return none

private def metaAbsAdd64 : MetaAbsPtr → MetaAbsPtr → MetaAbsPtr
  | .alloca s o, .const64 c | .const64 c, .alloca s o => .alloca s (o + c)
  | .const64 c1, .const64 c2 => .const64 (c1 + c2)
  | _, _ => .unknown

private def metaAbsSub64 : MetaAbsPtr → MetaAbsPtr → MetaAbsPtr
  | .alloca s o, .const64 c => .alloca s (o - c)
  | .const64 c1, .const64 c2 => .const64 (c1 - c2)
  | _, _ => .unknown

private def metaAbsOr64 : MetaAbsPtr → MetaAbsPtr → MetaAbsPtr
  | .alloca s o, .const64 c | .const64 c, .alloca s o => if c == 0 then .alloca s o else .unknown
  | _, _ => .unknown

private def metaAbsJoin (a b : MetaAbsPtr) : MetaAbsPtr :=
  if a == b then a else .unknown

private def metaAlignAbsList : Nat → List MetaAbsPtr → List MetaAbsPtr
  | 0, _ => []
  | n + 1, [] => .unknown :: metaAlignAbsList n []
  | n + 1, a :: as => a :: metaAlignAbsList n as

private def metaLookupRetArity (retArities : List (Nat × Nat)) (cc : Nat) : Option Nat :=
  (retArities.find? fun p => p.1 == cc).map Prod.snd

private inductive MetaAbsOp where
  | const64 (c : UInt64)
  | allocaAddr (s : Nat) (off : UInt64)
  | binAdd64 (a b : Nat)
  | binSub64 (a b : Nat)
  | binOr64 (a b : Nat)
  | pushUnknown
  | keepEnv
  | call (cc : Nat)
  | clearEnv

private def decodeNatList? (e : Expr) : MetaM (Option (List Nat)) := do
  let (xs, tail?) ← unpackListDefault e false
  if tail?.isSome then return none
  let mut out : Array Nat := #[]
  for x in xs do
    let some n ← evalNatLit? x | return none
    out := out.push n
  return some out.toList

private def decodeRetArities? (e : Expr) : MetaM (Option (List (Nat × Nat))) := do
  let (xs, tail?) ← unpackListDefault e false
  if tail?.isSome then return none
  let mut out : Array (Nat × Nat) := #[]
  for p in xs do
    let p' ← whnfDefault p
    if !p'.isAppOfArity ``Prod.mk 4 then return none
    let some cc ← evalNatLit? p'.getAppArgs[2]! | return none
    let some ar ← evalNatLit? p'.getAppArgs[3]! | return none
    out := out.push (cc, ar)
  return some out.toList

private def headToCtor (e : Expr) : MetaM Expr := do
  let e1 ← whnfR e
  match e1.getAppFn with
  | .const nm _ =>
      if let some (.ctorInfo _) := (← getEnv).find? nm then return e1
      whnfDefault e1
  | _ => whnfDefault e1

private def decodeOpForAbs? (opExpr : Expr) : MetaM (Option MetaAbsOp) := do
  let op ← headToCtor opExpr
  match op.getAppFn.constName?, op.getAppArgs with
  | some ``ProofLib.V4.Op.pure, #[popE, argsE] =>
      let pop ← headToCtor popE
      match pop.getAppFn.constName?, pop.getAppArgs with
      | some ``ProofLib.V4.CorePureOp.const, #[wE, cE] =>
          let w ← headToCtor wE
          if w.isConstOf ``ProofLib.V4.W.w64 then
            let some c ← evalBv64Lit? cE | return none
            return some (.const64 c)
          return some .pushUnknown
      | some ``ProofLib.V4.CorePureOp.allocaAddr, #[sE, oE] =>
          let some s ← evalNatLit? sE | return none
          let some o ← evalIntLit? oE | return none
          return some (.allocaAddr s (uint64OfInt o))
      | some ``ProofLib.V4.CorePureOp.bin, #[bopE, wE] =>
          let w ← headToCtor wE
          if !w.isConstOf ``ProofLib.V4.W.w64 then return some .pushUnknown
          let bop ← headToCtor bopE
          let some args ← decodeNatList? argsE | return none
          match bop.constName?, args with
          | some ``ProofLib.V4.BinOp.add, [a, b] => return some (.binAdd64 a b)
          | some ``ProofLib.V4.BinOp.sub, [a, b] => return some (.binSub64 a b)
          | some ``ProofLib.V4.BinOp.or, [a, b] => return some (.binOr64 a b)
          | _, _ => return some .pushUnknown
      | _, _ => return some .pushUnknown
  | some ``ProofLib.V4.Op.undef, _
  | some ``ProofLib.V4.Op.load, _
  | some ``ProofLib.V4.Op.loadAtm, _
  | some ``ProofLib.V4.Op.rmwAtm, _
  | some ``ProofLib.V4.Op.casAtm, _
  | some ``ProofLib.V4.Op.storeExcl, _
  | some ``ProofLib.V4.Op.syscall, _ => return some .pushUnknown
  | some ``ProofLib.V4.Op.assert, _
  | some ``ProofLib.V4.Op.store, _
  | some ``ProofLib.V4.Op.storeAtm, _ => return some .keepEnv
  | some ``ProofLib.V4.Op.call, #[_, ccE, _]
  | some ``ProofLib.V4.Op.callInd, #[_, ccE, _] =>
      let some cc ← evalNatLit? ccE | return none
      return some (.call cc)
  | some ``ProofLib.V4.Op.isaRaw, _ => return some .clearEnv
  | _, _ => return none

private def decodeTermEdges? (termExpr : Expr) : MetaM (Option (List (Nat × List Nat))) := do
  let t ← headToCtor termExpr
  match t.getAppFn.constName?, t.getAppArgs with
  | some ``ProofLib.V4.Term.br, #[tgtE, argsE] =>
      let some tgt ← evalNatLit? tgtE | return none
      let some args ← decodeNatList? argsE | return none
      return some [(tgt, args)]
  | some ``ProofLib.V4.Term.condBr, #[_, tbE, taE, ebE, eaE] =>
      let some tb ← evalNatLit? tbE | return none
      let some ta ← decodeNatList? taE | return none
      let some eb ← evalNatLit? ebE | return none
      let some ea ← decodeNatList? eaE | return none
      return some [(tb, ta), (eb, ea)]
  | some ``ProofLib.V4.Term.switch, #[_, armsE, defE] =>
      let (armExprs, tail?) ← unpackListDefault armsE false
      if tail?.isSome then return none
      let mut arms : Array (Nat × List Nat) := #[]
      for arm in armExprs do
        let a ← whnfDefault arm
        if !a.isAppOfArity ``Prod.mk 4 then return none
        let some tgt ← evalNatLit? a.getAppArgs[2]! | return none
        let some args ← decodeNatList? a.getAppArgs[3]! | return none
        arms := arms.push (tgt, args)
      let d ← headToCtor defE
      if d.isAppOfArity ``Option.some 2 then
        let p ← whnfDefault d.getAppArgs[1]!
        if !p.isAppOfArity ``Prod.mk 4 then return none
        let some tgt ← evalNatLit? p.getAppArgs[2]! | return none
        let some args ← decodeNatList? p.getAppArgs[3]! | return none
        return some ((tgt, args) :: arms.toList)
      else if d.isAppOfArity ``Option.none 1 then
        return some arms.toList
      else return none
  | some ``ProofLib.V4.Term.ret, _
  | some ``ProofLib.V4.Term.tailCall, _
  | some ``ProofLib.V4.Term.tailCallInd, _
  | some ``ProofLib.V4.Term.unreachable, _ => return some []
  | _, _ => return none

private structure MetaAbsBlock where
  paramLen : Nat
  ops : Array MetaAbsOp
  edges : List (Nat × List Nat)
  deriving Inhabited

private def metaRunAbsOps (retArities : List (Nat × Nat)) (initRev : List MetaAbsPtr)
    (ops : Array MetaAbsOp) : Array MetaAbsPtr := Id.run do
  -- Store stack bottom-to-top so index `v` from top is `arr[arr.size - 1 - v]`.
  let mut st : Array MetaAbsPtr := initRev.reverse.toArray
  let get (s : Array MetaAbsPtr) (v : Nat) : MetaAbsPtr :=
    if v < s.size then s[s.size - 1 - v]! else .unknown
  for op in ops do
    match op with
    | .const64 c => st := st.push (.const64 c)
    | .allocaAddr s o => st := st.push (.alloca s o)
    | .binAdd64 a b => st := st.push (metaAbsAdd64 (get st a) (get st b))
    | .binSub64 a b => st := st.push (metaAbsSub64 (get st a) (get st b))
    | .binOr64 a b => st := st.push (metaAbsOr64 (get st a) (get st b))
    | .pushUnknown => st := st.push .unknown
    | .keepEnv => pure ()
    | .call cc =>
        match metaLookupRetArity retArities cc with
        | some r => for _ in [:r] do st := st.push .unknown
        | none => st := #[]
    | .clearEnv => st := #[]
  return st

private def metaInferEntryAbs (entry : Nat) (blocks : Array MetaAbsBlock)
    (retArities : List (Nat × Nat)) : List (List MetaAbsPtr) := Id.run do
  let n := blocks.size
  let runLoop (initSt : Array (Option (List MetaAbsPtr))) (initDirty : Array Bool) :
      Array (Option (List MetaAbsPtr)) := Id.run do
    let mut st := initSt
    let mut dirty := initDirty
    for _ in [:n + 2] do
      let mut changed := false
      for bid in [:n] do
        if dirty[bid]! then
          dirty := dirty.set! bid false
          if let some curAbs := st[bid]! then
            let blk := blocks[bid]!
            if !blk.edges.isEmpty then
              let aenvEnd := metaRunAbsOps retArities curAbs.reverse blk.ops
              let getEnd (v : Nat) : MetaAbsPtr :=
                if v < aenvEnd.size then aenvEnd[aenvEnd.size - 1 - v]! else .unknown
              for (tgt, args) in blk.edges do
                if tgt < n then
                  let aligned := metaAlignAbsList blocks[tgt]!.paramLen (args.map getEnd)
                  match st[tgt]! with
                  | none =>
                      st := st.set! tgt (some aligned)
                      dirty := dirty.set! tgt true
                      changed := true
                  | some cur =>
                      let next := List.zipWith metaAbsJoin cur aligned
                      if next != cur then
                        st := st.set! tgt (some next)
                        dirty := dirty.set! tgt true
                        changed := true
      if !changed then break
    return st
  let initSt : Array (Option (List MetaAbsPtr)) :=
    (Array.range n).map fun bid =>
      if bid == entry then some (List.replicate blocks[bid]!.paramLen .unknown) else none
  let initDirty : Array Bool := (Array.range n).map fun bid => bid == entry
  let reached := runLoop initSt initDirty
  let finalSt :=
    if reached.all Option.isSome then reached
    else
      let seeded := (Array.range n).map fun bid =>
        some (reached[bid]!.getD (List.replicate blocks[bid]!.paramLen .unknown))
      let seededDirty := reached.map Option.isNone
      runLoop seeded seededDirty
  ((Array.range n).map fun bid =>
    finalSt[bid]!.getD (List.replicate blocks[bid]!.paramLen .unknown)).toList

private def decodeV4FnForAbs? (fnExpr : Expr) : MetaM (Option (Nat × Array MetaAbsBlock)) := do
  let fnC ← headToCtor fnExpr
  if !fnC.isAppOfArity ``ProofLib.V4.V4Fn.mk 4 then return none
  let some entry ← evalNatLit? fnC.getAppArgs[1]! | return none
  let (blkExprs, tail?) ← unpackListDefault fnC.getAppArgs[3]! false
  if tail?.isSome then return none
  let mut out : Array MetaAbsBlock := #[]
  for bE in blkExprs do
    let b ← headToCtor bE
    if !b.isAppOfArity ``ProofLib.V4.V4Block.mk 3 then return none
    let (params, pTail?) ← unpackListDefault b.getAppArgs[0]! false
    if pTail?.isSome then return none
    let some edges ← decodeTermEdges? b.getAppArgs[2]! | return none
    let opsArr ←
      if edges.isEmpty then pure #[]
      else
        let (opExprs, oTail?) ← unpackListDefault b.getAppArgs[1]! false
        if oTail?.isSome then return none
        let mut arr : Array MetaAbsOp := #[]
        for opE in opExprs do
          let some mo ← decodeOpForAbs? opE | return none
          arr := arr.push mo
        pure arr
    out := out.push { paramLen := params.length, ops := opsArr, edges }
  return some (entry, out)

/-- In-process MetaM cache for opaque `inferEntryAbs fn retArities` tables (e.g. un-materialized
    `L2.raiseFn`), avoiding repeated MetaM WHNF across multi-block `buf_enter`/`funcm_enter` calls. -/
private initialize tier1EntryAbsMetaCache :
    IO.Ref (Std.HashMap (Expr × Expr) (List (List MetaAbsPtr))) ← IO.mkRef {}

/-- Unfold only the `Mem2RegPlan` head to extract field `fieldIdx` without reducing its value. -/
private def headUnfoldPlanField? (plan : Expr) (fieldIdx : Nat) (fuel : Nat := 12) :
    MetaM (Option Expr) := do
  let mut cur := plan.consumeMData
  for _ in [:fuel] do
    cur := (← whnfR cur).consumeMData
    if cur.isAppOfArity ``Mem2RegPlan.mk 4 then
      return some cur.getAppArgs[fieldIdx]!
    match ← unfoldDefinition? cur with
    | some next => cur := next.consumeMData
    | none => return none
  return none

/-- Unwrap light head definitions on an `entryAbs` expression without unfolding `inferEntryAbs`. -/
private def unwrapEntryAbsHead (e : Expr) (fuel : Nat := 8) : MetaM Expr := do
  let mut cur := e.consumeMData
  for _ in [:fuel] do
    cur := (← whnfR cur).consumeMData
    if cur.isAppOfArity ``inferEntryAbs 2 ||
       cur.isAppOfArity ``List.nil 1 ||
       cur.isAppOfArity ``List.cons 3 then
      return cur
    match ← unfoldDefinition? cur with
    | some next => cur := next.consumeMData
    | none => return cur
  return cur

/-- Check local context for a cached equality `plan.entryAbs = table` or `entryAbsRaw = table`. -/
private def findLocalEntryAbsEq? (plan entryAbsRaw : Expr) :
    MetaM (Option (List (List MetaAbsPtr) × Expr × Expr)) := do
  let planProj := mkApp (mkConst ``Mem2RegPlan.entryAbs) plan
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if let some (_, lhs, rhs) := ty.eq? then
      let lhsOk ← withTransparency .reducible <| (isDefEq lhs planProj) <||> (isDefEq lhs entryAbsRaw)
      if lhsOk then
        let (rows, tail?) ← unpackListPrefix rhs
        if tail?.isNone then
          let mut tbl : Array (List MetaAbsPtr) := #[]
          let mut allOk := true
          for row in rows do
            let (elems, rTail?) ← unpackListPrefix row
            if rTail?.isSome then allOk := false; break
            let mut rowNative : Array MetaAbsPtr := #[]
            for el in elems do
              if let some a ← evalAbsPtrLit? el then rowNative := rowNative.push a
              else allOk := false; break
            if !allOk then break
            tbl := tbl.push rowNative.toList
          if allOk then
            return some (tbl.toList, rhs, ldecl.toExpr)
  return none

private structure ResolvedEntryAbs where
  tableNative : List (List MetaAbsPtr)
  tableExpr   : Expr
  hTable      : Expr  -- `plan.entryAbs = tableExpr`
  planConc?   : Option (Expr × Expr) := none  -- `(planConc, hPlan : plan = planConc)`

private def evalEntryAbsTableNative? (head fnArg retArg : Expr) :
    MetaM (Option (List (List MetaAbsPtr))) := do
  -- Fast path 1: concrete `V4Fn.mk` decoded directly in MetaM (< 10ms, zero WHNF on `inferEntryAbs`).
  if let some (entry, blocks) ← decodeV4FnForAbs? fnArg then
    if let some retNative ← decodeRetArities? retArg then
      return some (metaInferEntryAbs entry blocks retNative)
  -- Fast path 2: in-process MetaM cache for closed opaque `fnArg` (e.g. top-level `L2.raiseFn`).
  let fnArg ← instantiateMVars fnArg
  let retArg ← instantiateMVars retArg
  let canCache := !fnArg.hasFVar && !fnArg.hasMVar && !retArg.hasFVar && !retArg.hasMVar
  let key := (fnArg, retArg)
  if canCache then
    if let some cached := (← tier1EntryAbsMetaCache.get)[key]? then
      return some cached
  let (rows, tail?) ← unpackListDefault head false
  if tail?.isSome then return none
  let mut tbl : Array (List MetaAbsPtr) := #[]
  for row in rows do
    let (elems, rTail?) ← unpackListDefault row false
    if rTail?.isSome then return none
    let mut rNative : Array MetaAbsPtr := #[]
    for el in elems do
      let some a ← evalAbsPtrLit? el | return none
      rNative := rNative.push a
    tbl := tbl.push rNative.toList
  let res := tbl.toList
  if canCache then
    tier1EntryAbsMetaCache.modify fun m => m.insert key res
  return some res

/-- Resolve `plan.entryAbs` into a concrete table and kernel proof WITHOUT calling `whnfDefault`
    on `inferEntryAbs` for concrete `V4Fn`s (and caching opaque `fn` evaluations across blocks). -/
private def resolvePlanEntryAbs? (plan : Expr) : MetaM (Option ResolvedEntryAbs) := do
  let some entryAbsRaw ← headUnfoldPlanField? plan 2 | return none
  let head ← unwrapEntryAbsHead entryAbsRaw
  if head.isAppOfArity ``List.nil 1 then
    let nilTbl := mkApp (mkConst ``List.nil [Level.zero]) listAbsPtrTy
    return some { tableNative := [], tableExpr := nilTbl, hTable := ← mkEqRefl nilTbl }
  if head.isAppOfArity ``List.cons 3 then
    let (rows, tail?) ← unpackListDefault head false
    if tail?.isSome then return none
    let mut tbl : Array (List MetaAbsPtr) := #[]
    for row in rows do
      let (elems, rTail?) ← unpackListDefault row false
      if rTail?.isSome then return none
      let mut rNative : Array MetaAbsPtr := #[]
      for el in elems do
        let some a ← evalAbsPtrLit? el | return none
        rNative := rNative.push a
      tbl := tbl.push rNative.toList
    let tableNative := tbl.toList
    let tableExpr := reifyAbsPtrTable tableNative
    return some { tableNative, tableExpr, hTable := ← mkEqRefl tableExpr }
  if head.isAppOfArity ``inferEntryAbs 2 then
    let fnArg := head.getAppArgs[0]!
    let retArg := head.getAppArgs[1]!
    if let some (tableNative, tableExpr, hTable) ← findLocalEntryAbsEq? plan head then
      let planConc := mkApp4 (mkConst ``Mem2RegPlan.mk)
        (mkApp (mkConst ``Mem2RegPlan.fields) plan)
        (mkApp (mkConst ``Mem2RegPlan.kept) plan)
        tableExpr
        (mkApp (mkConst ``Mem2RegPlan.retArities) plan)
      let hPlan := mkApp3 (mkConst ``tier1_plan_eq_of_entryAbs) plan tableExpr hTable
      return some { tableNative, tableExpr, hTable, planConc? := some (planConc, hPlan) }
    let some tableNative ← evalEntryAbsTableNative? head fnArg retArg | return none
    let tableExpr := reifyAbsPtrTable tableNative
    let hTable := mkAppN (mkConst ``tier1_inferEntryAbs_eq)
      #[fnArg, retArg, tableExpr, ← mkEqRefl (mkConst ``Bool.true)]
    let planConc := mkApp4 (mkConst ``Mem2RegPlan.mk)
      (mkApp (mkConst ``Mem2RegPlan.fields) plan)
      (mkApp (mkConst ``Mem2RegPlan.kept) plan)
      tableExpr
      (mkApp (mkConst ``Mem2RegPlan.retArities) plan)
    let hPlan := mkApp3 (mkConst ``tier1_plan_eq_of_entryAbs) plan tableExpr hTable
    return some { tableNative, tableExpr, hTable, planConc? := some (planConc, hPlan) }
  return none

private inductive PromStep where
  | pureSimple (opE popE argsE aE : Expr) (newAbs : MetaAbsPtr)
  | pureBin (kind : Nat) (opE v1E v2E a1E a2E resE : Expr) (v1 v2 : Nat) (newAbs : MetaAbsPtr)
  | loadReg (opE wE addrE : Expr) (addr s : Nat) (off : UInt64) (wNm : Name) (idx : Nat)
  | loadOrigUnknown (opE wE addrE : Expr) (addr : Nat)
  | loadOrigConst (opE wE addrE cE : Expr) (addr : Nat)
  | loadOrigNone (opE wE addrE : Expr) (addr s : Nat) (off : UInt64) (wNm : Name)
  | storeReg (opE wE addrE valE : Expr) (addr s : Nat) (off : UInt64) (wNm : Name) (idx : Nat)
  | storeOrigUnknown (opE wE addrE valE : Expr) (addr : Nat)
  | storeOrigConst (opE wE addrE valE cE : Expr) (addr : Nat)
  | storeOrigNone (opE wE addrE valE : Expr) (addr s : Nat) (off : UInt64) (wNm : Name)
  | generic (opE popE : Expr) (nextAenv : List MetaAbsPtr)

private def decodePromotedFields? (fieldsExpr : Expr) :
    MetaM (Option (Expr × Array (Nat × UInt64 × Name))) := do
  let (elems, tail?) ← unpackListDefault fieldsExpr false
  if tail?.isSome then return none
  let mut normElems : Array Expr := #[]
  let mut native : Array (Nat × UInt64 × Name) := #[]
  for fE in elems do
    let f ← headToCtor fE
    if !f.isAppOfArity ``PromotedField.mk 3 then return none
    let some s ← evalNatLit? f.getAppArgs[0]! | return none
    let some off ← evalNatLit? f.getAppArgs[1]! | return none
    let w ← headToCtor f.getAppArgs[2]!
    let some wNm := w.constName? | return none
    normElems := normElems.push (mkApp3 (mkConst ``PromotedField.mk) (mkNatLit s) (mkNatLit off) (mkConst wNm))
    native := native.push (s, UInt64.ofNat off, wNm)
  let packed := packListPrefix (mkConst ``PromotedField) normElems.toList none
  return some (packed, native)

private def findPromotedFieldNative (fields : Array (Nat × UInt64 × Name))
    (s : Nat) (off : UInt64) (wNm : Name) : Option Nat := Id.run do
  for i in [:fields.size] do
    let (fs, foff, fw) := fields[i]!
    if fs == s && foff == off && fw == wNm then return some i
  return none

/-- Prove `absEnvGet aenvFVars[top] v = target` in O(v / 16) steps using `absEnvGet_skip16/4/succ/zero`. -/
private partial def proveAbsEnvGet (aenvFVars pushedElems : Array Expr) (resetTop : Nat)
    (top v : Nat) (target : Expr) : MetaM Expr := do
  let mkTrans (lhs mid rhs h1 h2 : Expr) : Expr :=
    mkApp6 (mkConst ``Eq.trans [Level.one]) absPtrTy lhs mid rhs h1 h2
  let mkGet (ae : Expr) (n : Nat) : Expr :=
    mkApp2 (mkConst ``absEnvGet) ae (mkNatLit n)
  let curFVar := aenvFVars[top]!
  if v ≥ 16 && top ≥ resetTop + 16 then
    let nextTop := top - 16
    let nextV := v - 16
    let restFVar := aenvFVars[nextTop]!
    let mut skipArgs : Array Expr := #[]
    for j in [:16] do
      skipArgs := skipArgs.push pushedElems[top - 1 - j]!
    skipArgs := skipArgs.push restFVar
    skipArgs := skipArgs.push (mkNatLit nextV)
    let hSkip := mkAppN (mkConst ``absEnvGet_skip16) skipArgs
    let hRest ← proveAbsEnvGet aenvFVars pushedElems resetTop nextTop nextV target
    return mkTrans (mkGet curFVar v) (mkGet restFVar nextV) target hSkip hRest
  if v ≥ 4 && top ≥ resetTop + 4 then
    let nextTop := top - 4
    let nextV := v - 4
    let restFVar := aenvFVars[nextTop]!
    let hSkip := mkAppN (mkConst ``absEnvGet_skip4)
      #[pushedElems[top - 1]!, pushedElems[top - 2]!, pushedElems[top - 3]!, pushedElems[top - 4]!,
        restFVar, mkNatLit nextV]
    let hRest ← proveAbsEnvGet aenvFVars pushedElems resetTop nextTop nextV target
    return mkTrans (mkGet curFVar v) (mkGet restFVar nextV) target hSkip hRest
  if v ≥ 1 && top ≥ resetTop + 1 then
    let nextTop := top - 1
    let nextV := v - 1
    let restFVar := aenvFVars[nextTop]!
    let hSkip := mkApp3 (mkConst ``absEnvGet_succ) pushedElems[top - 1]! restFVar (mkNatLit nextV)
    let hRest ← proveAbsEnvGet aenvFVars pushedElems resetTop nextTop nextV target
    return mkTrans (mkGet curFVar v) (mkGet restFVar nextV) target hSkip hRest
  if v == 0 && top ≥ resetTop + 1 then
    return mkApp2 (mkConst ``absEnvGet_zero) pushedElems[top - 1]! aenvFVars[top - 1]!
  if top == 0 then
    return mkApp (mkConst ``absEnvGet_nil) (mkNatLit v)
  mkEqRefl target

/-- Build a strictly linear-size `let`-shared structural proof of
    `promoteOps fieldsExpr retArExpr (reifyAbsPtrList initAenv) rawOps = opsPacked`
    with hoisted per-slot `findPromotedField` proofs and O(v/16) `absEnvGet` proofs. -/
private def provePromoteOps? (fieldsExpr retArExpr : Expr)
    (fieldsNative : Array (Nat × UInt64 × Name)) (retArNative : List (Nat × Nat))
    (initAenv : List MetaAbsPtr) (rawOpExprs : List Expr) : MetaM (Option (Expr × Expr)) := do
  -- Pass 1: simulate `promoteOps` in native MetaM (< 0.5ms, zero WHNF on promoteOps).
  let mut curStack : Array MetaAbsPtr := initAenv.reverse.toArray
  let getCur (st : Array MetaAbsPtr) (v : Nat) : MetaAbsPtr :=
    if v < st.size then st[st.size - 1 - v]! else .unknown
  let mut steps : Array PromStep := #[]
  let mut popExprs : Array Expr := #[]
  let mut findKeys : Array (Nat × UInt64 × Name × Option Nat) := #[]
  let mut findSeen : Std.HashMap (Nat × UInt64 × Name) Nat := {}
  let addFindKey (s : Nat) (off : UInt64) (wNm : Name) (res? : Option Nat)
      (keys : Array (Nat × UInt64 × Name × Option Nat))
      (seen : Std.HashMap (Nat × UInt64 × Name) Nat) :=
    let key := (s, off, wNm)
    if seen.contains key then (keys, seen)
    else (keys.push (s, off, wNm, res?), seen.insert key keys.size)
  for opE in rawOpExprs do
    let op ← headToCtor opE
    match op.getAppFn.constName?, op.getAppArgs with
    | some ``ProofLib.V4.Op.pure, #[popE, argsE] =>
        let pop ← headToCtor popE
        match pop.getAppFn.constName?, pop.getAppArgs with
        | some ``ProofLib.V4.CorePureOp.const, #[wE, cE] =>
            let w ← headToCtor wE
            if w.isConstOf ``ProofLib.V4.W.w64 then
              let some c ← evalBv64Lit? cE | return none
              let a : MetaAbsPtr := .const64 c
              let aE := reifyAbsPtr a
              steps := steps.push (.pureSimple op popE argsE aE a)
              popExprs := popExprs.push (mkApp (mkConst ``PromotedOp.orig) op)
              curStack := curStack.push a
            else
              steps := steps.push (.pureSimple op popE argsE (mkConst ``AbsPtr.unknown) .unknown)
              popExprs := popExprs.push (mkApp (mkConst ``PromotedOp.orig) op)
              curStack := curStack.push .unknown
        | some ``ProofLib.V4.CorePureOp.allocaAddr, #[sE, oE] =>
            let some s ← evalNatLit? sE | return none
            let some o ← evalIntLit? oE | return none
            let a : MetaAbsPtr := .alloca s (uint64OfInt o)
            let aE := reifyAbsPtr a
            steps := steps.push (.pureSimple op popE argsE aE a)
            popExprs := popExprs.push (mkApp (mkConst ``PromotedOp.orig) op)
            curStack := curStack.push a
        | some ``ProofLib.V4.CorePureOp.bin, #[bopE, wE] =>
            let w ← headToCtor wE
            let bop ← headToCtor bopE
            let isTargetBop := w.isConstOf ``ProofLib.V4.W.w64 &&
              (bop.isConstOf ``ProofLib.V4.BinOp.add ||
               bop.isConstOf ``ProofLib.V4.BinOp.sub ||
               bop.isConstOf ``ProofLib.V4.BinOp.or)
            if isTargetBop then
              let some args ← decodeNatList? argsE | return none
              match args with
              | [v1, v2] =>
                  let a1 := getCur curStack v1
                  let a2 := getCur curStack v2
                  let (kind, res) :=
                    if bop.isConstOf ``ProofLib.V4.BinOp.add then (0, metaAbsAdd64 a1 a2)
                    else if bop.isConstOf ``ProofLib.V4.BinOp.sub then (1, metaAbsSub64 a1 a2)
                    else (2, metaAbsOr64 a1 a2)
                  steps := steps.push (.pureBin kind op (mkNatLit v1) (mkNatLit v2)
                    (reifyAbsPtr a1) (reifyAbsPtr a2) (reifyAbsPtr res) v1 v2 res)
                  popExprs := popExprs.push (mkApp (mkConst ``PromotedOp.orig) op)
                  curStack := curStack.push res
              | _ =>
                  steps := steps.push (.pureSimple op popE argsE (mkConst ``AbsPtr.unknown) .unknown)
                  popExprs := popExprs.push (mkApp (mkConst ``PromotedOp.orig) op)
                  curStack := curStack.push .unknown
            else
              steps := steps.push (.pureSimple op popE argsE (mkConst ``AbsPtr.unknown) .unknown)
              popExprs := popExprs.push (mkApp (mkConst ``PromotedOp.orig) op)
              curStack := curStack.push .unknown
        | _, _ =>
            steps := steps.push (.pureSimple op popE argsE (mkConst ``AbsPtr.unknown) .unknown)
            popExprs := popExprs.push (mkApp (mkConst ``PromotedOp.orig) op)
            curStack := curStack.push .unknown
    | some ``ProofLib.V4.Op.load, #[wE, addrE] =>
        let w ← headToCtor wE
        let some wNm := w.constName? | return none
        let some addr ← evalNatLit? addrE | return none
        match getCur curStack addr with
        | .unknown =>
            steps := steps.push (.loadOrigUnknown op (mkConst wNm) (mkNatLit addr) addr)
            popExprs := popExprs.push (mkApp (mkConst ``PromotedOp.orig) op)
        | .const64 c =>
            steps := steps.push (.loadOrigConst op (mkConst wNm) (mkNatLit addr) (reifyBv64 c) addr)
            popExprs := popExprs.push (mkApp (mkConst ``PromotedOp.orig) op)
        | .alloca s off =>
            let res? := findPromotedFieldNative fieldsNative s off wNm
            let (fk, fs) := addFindKey s off wNm res? findKeys findSeen
            findKeys := fk; findSeen := fs
            match res? with
            | some idx =>
                steps := steps.push (.loadReg op (mkConst wNm) (mkNatLit addr) addr s off wNm idx)
                popExprs := popExprs.push (mkApp2 (mkConst ``PromotedOp.regLoad) (mkNatLit idx) (mkConst wNm))
            | none =>
                steps := steps.push (.loadOrigNone op (mkConst wNm) (mkNatLit addr) addr s off wNm)
                popExprs := popExprs.push (mkApp (mkConst ``PromotedOp.orig) op)
        curStack := curStack.push .unknown
    | some ``ProofLib.V4.Op.store, #[wE, addrE, valE] =>
        let w ← headToCtor wE
        let some wNm := w.constName? | return none
        let some addr ← evalNatLit? addrE | return none
        match getCur curStack addr with
        | .unknown =>
            steps := steps.push (.storeOrigUnknown op (mkConst wNm) (mkNatLit addr) valE addr)
            popExprs := popExprs.push (mkApp (mkConst ``PromotedOp.orig) op)
        | .const64 c =>
            steps := steps.push (.storeOrigConst op (mkConst wNm) (mkNatLit addr) valE (reifyBv64 c) addr)
            popExprs := popExprs.push (mkApp (mkConst ``PromotedOp.orig) op)
        | .alloca s off =>
            let res? := findPromotedFieldNative fieldsNative s off wNm
            let (fk, fs) := addFindKey s off wNm res? findKeys findSeen
            findKeys := fk; findSeen := fs
            match res? with
            | some idx =>
                steps := steps.push (.storeReg op (mkConst wNm) (mkNatLit addr) valE addr s off wNm idx)
                popExprs := popExprs.push (mkApp3 (mkConst ``PromotedOp.regStore) (mkNatLit idx) (mkConst wNm) valE)
            | none =>
                steps := steps.push (.storeOrigNone op (mkConst wNm) (mkNatLit addr) valE addr s off wNm)
                popExprs := popExprs.push (mkApp (mkConst ``PromotedOp.orig) op)
    | _, _ =>
        -- Rare op (`call`, `callInd`, `undef`, `assert`, atomics, `syscall`, `isaRaw`): compute 1-op step.
        let curList := curStack.toList.reverse
        let curExpr := reifyAbsPtrList curList
        let singleOp := packListPrefix (mkConst ``ProofLib.V4.Op) [op] none
        let (pops1, _) ← unpackListDefault (mkApp4 (mkConst ``promoteOps) fieldsExpr retArExpr curExpr singleOp) true
        let some popE := pops1.head? | return none
        let some mo ← decodeOpForAbs? op | return none
        match mo with
        | .pushUnknown => curStack := curStack.push .unknown
        | .keepEnv => pure ()
        | .call cc =>
            match metaLookupRetArity retArNative cc with
            | some r => for _ in [:r] do curStack := curStack.push .unknown
            | none => curStack := #[]
        | .clearEnv => curStack := #[]
        | _ => return none
        steps := steps.push (.generic op popE curStack.toList.reverse)
        popExprs := popExprs.push popE
  -- Pass 2: build `let`-shared proof term with hoisted `hFind` proofs and `let`-bound `aenv` stack.
  let opsPacked := packListPrefix (mkConst ``PromotedOp) popExprs.toList none
  let rec bindFinds (i : Nat) (findFVars : Array Expr) : MetaM Expr := do
    if h : i < findKeys.size then
      let (s, off, wNm, res?) := findKeys[i]
      let lhs := mkApp4 (mkConst ``findPromotedField) fieldsExpr (mkNatLit s) (reifyBv64 off) (mkConst wNm)
      let rhs := match res? with
        | some idx => mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Nat) (mkNatLit idx)
        | none => mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``Nat)
      let eqTy ← mkEq lhs rhs
      withLetDecl (Name.mkSimple s!"_hFind{i}") eqTy (← mkEqRefl rhs) fun fv => do
        let body ← bindFinds (i + 1) (findFVars.push fv)
        mkLetFVars #[fv] body
    else
      -- Push `initAenv` (reversed, bottom-to-top) onto `[]` so all lookups share one uniform `let`-stack.
      let initElems : Array Expr := (initAenv.reverse.map reifyAbsPtr).toArray
      let rec bindInit (j : Nat) (aenvFVars pushedElems : Array Expr) : MetaM Expr := do
        if hj : j < initElems.size then
          let el := initElems[j]
          let val := mkApp3 (mkConst ``List.cons [Level.zero]) absPtrTy el aenvFVars.back!
          withLetDecl (Name.mkSimple s!"_ai{j}") listAbsPtrTy val fun fv => do
            let body ← bindInit (j + 1) (aenvFVars.push fv) (pushedElems.push el)
            mkLetFVars #[fv] body
        else
          -- Walk steps forward, introducing `let _a<k> := el :: _a<k-1>` whenever `aenv` changes,
          -- and folding the structural `promoteOps_cons_*` proof on the way back out!
          let rec walkSteps (k : Nat) (aenvFVars pushedElems : Array Expr) (resetTop : Nat) :
              MetaM (Expr × Expr × Expr) := do
            if hk : k < steps.size then
              let curTop := aenvFVars.size - 1
              let curAe := aenvFVars[curTop]!
              let st := steps[k]
              match st with
              | .pureSimple opE popE argsE aE _ =>
                  let nextVal := mkApp3 (mkConst ``List.cons [Level.zero]) absPtrTy aE curAe
                  withLetDecl (Name.mkSimple s!"_a{k}") listAbsPtrTy nextVal fun nextFv => do
                    let (restRaw, restPop, hRest) ←
                      walkSteps (k + 1) (aenvFVars.push nextFv) (pushedElems.push aE) resetTop
                    let hEval ← mkEqRefl aE
                    let hStep := mkAppN (mkConst ``promoteOps_cons_pure)
                      #[fieldsExpr, retArExpr, curAe, popE, argsE, restRaw, aE, restPop, hEval, hRest]
                    let pf ← mkLetFVars #[nextFv] hStep
                    return (mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``ProofLib.V4.Op) opE restRaw,
                            mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``PromotedOp) (mkApp (mkConst ``PromotedOp.orig) opE) restPop,
                            pf)
              | .pureBin kind opE v1E v2E a1E a2E resE v1 v2 _ =>
                  let nextVal := mkApp3 (mkConst ``List.cons [Level.zero]) absPtrTy resE curAe
                  withLetDecl (Name.mkSimple s!"_a{k}") listAbsPtrTy nextVal fun nextFv => do
                    let (restRaw, restPop, hRest) ←
                      walkSteps (k + 1) (aenvFVars.push nextFv) (pushedElems.push resE) resetTop
                    let h1 ← proveAbsEnvGet aenvFVars pushedElems resetTop curTop v1 a1E
                    let h2 ← proveAbsEnvGet aenvFVars pushedElems resetTop curTop v2 a2E
                    let hRes ← mkEqRefl resE
                    let evalThm := if kind == 0 then ``evalAbsPure_add_w64
                      else if kind == 1 then ``evalAbsPure_sub_w64 else ``evalAbsPure_or_w64
                    let hEval := mkAppN (mkConst evalThm) #[curAe, v1E, v2E, a1E, a2E, resE, h1, h2, hRes]
                    let popE := opE.getAppArgs[0]!
                    let argsE := opE.getAppArgs[1]!
                    let hStep := mkAppN (mkConst ``promoteOps_cons_pure)
                      #[fieldsExpr, retArExpr, curAe, popE, argsE, restRaw, resE, restPop, hEval, hRest]
                    let pf ← mkLetFVars #[nextFv] hStep
                    return (mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``ProofLib.V4.Op) opE restRaw,
                            mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``PromotedOp) (mkApp (mkConst ``PromotedOp.orig) opE) restPop,
                            pf)
              | .loadReg opE wE addrE addr s off wNm idx =>
                  let unk := mkConst ``AbsPtr.unknown
                  let nextVal := mkApp3 (mkConst ``List.cons [Level.zero]) absPtrTy unk curAe
                  withLetDecl (Name.mkSimple s!"_a{k}") listAbsPtrTy nextVal fun nextFv => do
                    let (restRaw, restPop, hRest) ←
                      walkSteps (k + 1) (aenvFVars.push nextFv) (pushedElems.push unk) resetTop
                    let targetA := reifyAbsPtr (.alloca s off)
                    let hAddr ← proveAbsEnvGet aenvFVars pushedElems resetTop curTop addr targetA
                    let hFind := findFVars[findSeen[(s, off, wNm)]!]!
                    let hStep := mkAppN (mkConst ``promoteOps_cons_load_reg)
                      #[fieldsExpr, retArExpr, curAe, wE, addrE, restRaw,
                        mkNatLit s, reifyBv64 off, mkNatLit idx, restPop, hAddr, hFind, hRest]
                    let pf ← mkLetFVars #[nextFv] hStep
                    return (mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``ProofLib.V4.Op) opE restRaw,
                            mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``PromotedOp)
                              (mkApp2 (mkConst ``PromotedOp.regLoad) (mkNatLit idx) wE) restPop,
                            pf)
              | .loadOrigUnknown opE wE addrE addr =>
                  let unk := mkConst ``AbsPtr.unknown
                  let nextVal := mkApp3 (mkConst ``List.cons [Level.zero]) absPtrTy unk curAe
                  withLetDecl (Name.mkSimple s!"_a{k}") listAbsPtrTy nextVal fun nextFv => do
                    let (restRaw, restPop, hRest) ←
                      walkSteps (k + 1) (aenvFVars.push nextFv) (pushedElems.push unk) resetTop
                    let hAddr ← proveAbsEnvGet aenvFVars pushedElems resetTop curTop addr unk
                    let hStep := mkAppN (mkConst ``promoteOps_cons_load_orig_unknown)
                      #[fieldsExpr, retArExpr, curAe, wE, addrE, restRaw, restPop, hAddr, hRest]
                    let pf ← mkLetFVars #[nextFv] hStep
                    return (mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``ProofLib.V4.Op) opE restRaw,
                            mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``PromotedOp) (mkApp (mkConst ``PromotedOp.orig) opE) restPop,
                            pf)
              | .loadOrigConst opE wE addrE cE addr =>
                  let unk := mkConst ``AbsPtr.unknown
                  let nextVal := mkApp3 (mkConst ``List.cons [Level.zero]) absPtrTy unk curAe
                  withLetDecl (Name.mkSimple s!"_a{k}") listAbsPtrTy nextVal fun nextFv => do
                    let (restRaw, restPop, hRest) ←
                      walkSteps (k + 1) (aenvFVars.push nextFv) (pushedElems.push unk) resetTop
                    let hAddr ← proveAbsEnvGet aenvFVars pushedElems resetTop curTop addr (mkApp (mkConst ``AbsPtr.const64) cE)
                    let hStep := mkAppN (mkConst ``promoteOps_cons_load_orig_const64)
                      #[fieldsExpr, retArExpr, curAe, wE, addrE, restRaw, cE, restPop, hAddr, hRest]
                    let pf ← mkLetFVars #[nextFv] hStep
                    return (mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``ProofLib.V4.Op) opE restRaw,
                            mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``PromotedOp) (mkApp (mkConst ``PromotedOp.orig) opE) restPop,
                            pf)
              | .loadOrigNone opE wE addrE addr s off wNm =>
                  let unk := mkConst ``AbsPtr.unknown
                  let nextVal := mkApp3 (mkConst ``List.cons [Level.zero]) absPtrTy unk curAe
                  withLetDecl (Name.mkSimple s!"_a{k}") listAbsPtrTy nextVal fun nextFv => do
                    let (restRaw, restPop, hRest) ←
                      walkSteps (k + 1) (aenvFVars.push nextFv) (pushedElems.push unk) resetTop
                    let targetA := reifyAbsPtr (.alloca s off)
                    let hAddr ← proveAbsEnvGet aenvFVars pushedElems resetTop curTop addr targetA
                    let hFind := findFVars[findSeen[(s, off, wNm)]!]!
                    let hStep := mkAppN (mkConst ``promoteOps_cons_load_orig_none)
                      #[fieldsExpr, retArExpr, curAe, wE, addrE, restRaw,
                        mkNatLit s, reifyBv64 off, restPop, hAddr, hFind, hRest]
                    let pf ← mkLetFVars #[nextFv] hStep
                    return (mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``ProofLib.V4.Op) opE restRaw,
                            mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``PromotedOp) (mkApp (mkConst ``PromotedOp.orig) opE) restPop,
                            pf)
              | .storeReg opE wE addrE valE addr s off wNm idx =>
                  let (restRaw, restPop, hRest) ← walkSteps (k + 1) aenvFVars pushedElems resetTop
                  let targetA := reifyAbsPtr (.alloca s off)
                  let hAddr ← proveAbsEnvGet aenvFVars pushedElems resetTop curTop addr targetA
                  let hFind := findFVars[findSeen[(s, off, wNm)]!]!
                  let hStep := mkAppN (mkConst ``promoteOps_cons_store_reg)
                    #[fieldsExpr, retArExpr, curAe, wE, addrE, valE, restRaw,
                      mkNatLit s, reifyBv64 off, mkNatLit idx, restPop, hAddr, hFind, hRest]
                  return (mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``ProofLib.V4.Op) opE restRaw,
                          mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``PromotedOp)
                            (mkApp3 (mkConst ``PromotedOp.regStore) (mkNatLit idx) wE valE) restPop,
                          hStep)
              | .storeOrigUnknown opE wE addrE valE addr =>
                  let (restRaw, restPop, hRest) ← walkSteps (k + 1) aenvFVars pushedElems resetTop
                  let hAddr ← proveAbsEnvGet aenvFVars pushedElems resetTop curTop addr (mkConst ``AbsPtr.unknown)
                  let hStep := mkAppN (mkConst ``promoteOps_cons_store_orig_unknown)
                    #[fieldsExpr, retArExpr, curAe, wE, addrE, valE, restRaw, restPop, hAddr, hRest]
                  return (mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``ProofLib.V4.Op) opE restRaw,
                          mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``PromotedOp) (mkApp (mkConst ``PromotedOp.orig) opE) restPop,
                          hStep)
              | .storeOrigConst opE wE addrE valE cE addr =>
                  let (restRaw, restPop, hRest) ← walkSteps (k + 1) aenvFVars pushedElems resetTop
                  let hAddr ← proveAbsEnvGet aenvFVars pushedElems resetTop curTop addr (mkApp (mkConst ``AbsPtr.const64) cE)
                  let hStep := mkAppN (mkConst ``promoteOps_cons_store_orig_const64)
                    #[fieldsExpr, retArExpr, curAe, wE, addrE, valE, restRaw, cE, restPop, hAddr, hRest]
                  return (mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``ProofLib.V4.Op) opE restRaw,
                          mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``PromotedOp) (mkApp (mkConst ``PromotedOp.orig) opE) restPop,
                          hStep)
              | .storeOrigNone opE wE addrE valE addr s off wNm =>
                  let (restRaw, restPop, hRest) ← walkSteps (k + 1) aenvFVars pushedElems resetTop
                  let targetA := reifyAbsPtr (.alloca s off)
                  let hAddr ← proveAbsEnvGet aenvFVars pushedElems resetTop curTop addr targetA
                  let hFind := findFVars[findSeen[(s, off, wNm)]!]!
                  let hStep := mkAppN (mkConst ``promoteOps_cons_store_orig_none)
                    #[fieldsExpr, retArExpr, curAe, wE, addrE, valE, restRaw,
                      mkNatLit s, reifyBv64 off, restPop, hAddr, hFind, hRest]
                  return (mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``ProofLib.V4.Op) opE restRaw,
                          mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``PromotedOp) (mkApp (mkConst ``PromotedOp.orig) opE) restPop,
                          hStep)
              | .generic opE popE nextAenv =>
                  let nextExpr := reifyAbsPtrList nextAenv
                  withLetDecl (Name.mkSimple s!"_ag{k}") listAbsPtrTy nextExpr fun nextFv => do
                    let newTop := aenvFVars.size
                    let (restRaw, restPop, hRest) ←
                      walkSteps (k + 1) (aenvFVars.push nextFv) (pushedElems.push (mkConst ``AbsPtr.unknown)) newTop
                    let singlePop := packListPrefix (mkConst ``PromotedOp) [popE] none
                    let hStep := mkAppN (mkConst ``promoteOps_cons_generic)
                      #[fieldsExpr, retArExpr, curAe, opE, restRaw, popE, nextFv, restPop,
                        ← mkEqRefl singlePop, ← mkEqRefl nextFv, hRest]
                    let pf ← mkLetFVars #[nextFv] hStep
                    return (mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``ProofLib.V4.Op) opE restRaw,
                            mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``PromotedOp) popE restPop,
                            pf)
            else
              let nilRaw := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``ProofLib.V4.Op)
              let nilPop := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``PromotedOp)
              let hNil := mkApp3 (mkConst ``promoteOps_nil) fieldsExpr retArExpr aenvFVars.back!
              return (nilRaw, nilPop, hNil)
          let (_, _, pf) ← walkSteps 0 aenvFVars pushedElems 0
          return pf
      let nilAbs := mkApp (mkConst ``List.nil [Level.zero]) absPtrTy
      withLetDecl `_aBase listAbsPtrTy nilAbs fun baseFv => do
        let body ← bindInit 0 #[baseFv] #[]
        mkLetFVars #[baseFv] body
  let hProm ← bindFinds 0 #[]
  return some (opsPacked, hProm)

private structure ResolvedBlockProg where
  blkExpr   : Expr
  hBlk      : Expr
  opsExpr   : Expr
  hOps      : Expr
  prog      : Expr
  planConc? : Option (Expr × Expr) := none

/-- Resolve `fn.blocks[bid]? = some blk` linearly (using `reduceL2RaiseFnBlockProof?` for
    `L2.raiseFn` functions) and promote `blk.ops` using the `promoteOps_empty` O(N) fast path
    whenever `plan.fields = []` and `plan.retArities = []`, or our `let`-shared structural
    `promoteOps` proof builder (plus WHNF-free `inferEntryAbs` resolution) otherwise. -/
private def resolveBlockAndPromotedProg (fn plan bid symAddr ab tls vs rs : Expr) :
    MetaM (Option ResolvedBlockProg) :=
  withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 65536)) do
  let (blkExpr, hBlk) ← do
    if let some (bOut, hL2) ← ProofLib.V4.Tactics.reduceL2RaiseFnBlockProof? fn bid false then
      pure (bOut, hL2)
    else
      let lookupExpr ← mkAppM ``GetElem?.getElem? #[mkApp (mkConst ``ProofLib.V4.V4Fn.blocks) fn, bid]
      let lookupW ← whnfDefault lookupExpr
      if !lookupW.isAppOfArity ``Option.some 2 then return none
      pure (lookupW.getAppArgs[1]!, ← mkEqRefl lookupW)
  let (rawOpsExpr, termExpr) ←
    if blkExpr.isAppOfArity ``ProofLib.V4.V4Block.mk 3 then
      pure (blkExpr.getAppArgs[1]!, blkExpr.getAppArgs[2]!)
    else
      pure (← whnfDefault (mkApp (mkConst ``ProofLib.V4.V4Block.ops) blkExpr),
            ← whnfDefault (mkApp (mkConst ``ProofLib.V4.V4Block.term) blkExpr))
  let fieldsW ← whnfDefault (mkApp (mkConst ``Mem2RegPlan.fields) plan)
  let retArW ← whnfDefault (mkApp (mkConst ``Mem2RegPlan.retArities) plan)
  let mut planConc? : Option (Expr × Expr) := none
  let (opsExpr, hOps) ←
    if fieldsW.isAppOfArity ``List.nil 1 && retArW.isAppOfArity ``List.nil 1 then
      let (rawElems, rawTail?) ← unpackListDefault rawOpsExpr false
      let mappedElems := rawElems.map (mkApp (mkConst ``PromotedOp.orig))
      let tailMapped? := rawTail?.map fun t =>
        mkApp4 (mkConst ``List.map [Level.zero, Level.zero])
          (mkConst ``ProofLib.V4.Op) (mkConst ``PromotedOp) (mkConst ``PromotedOp.orig) t
      let opsPacked := packListPrefix (mkConst ``PromotedOp) mappedElems tailMapped?
      let hF ← mkEqRefl fieldsW
      let hR ← mkEqRefl retArW
      let hEmpty := mkApp5 (mkConst ``promoteBlock_ops_empty) plan bid blkExpr hF hR
      pure (opsPacked, hEmpty)
    else
      let fastResult? : Option (Expr × Expr × Option (Expr × Expr)) ← do
        let some bidNat ← evalNatLit? bid | pure none
        let some (fieldsPacked, fieldsNative) ← decodePromotedFields? fieldsW | pure none
        let some retArNative ← decodeRetArities? retArW | pure none
        let some resEntry ← resolvePlanEntryAbs? plan | pure none
        let (rawElems, rawTail?) ← unpackListDefault rawOpsExpr false
        if rawTail?.isSome then pure none
        else
          let initAenv := (resEntry.tableNative.getD bidNat []).reverse
          let initAenvExpr := reifyAbsPtrList initAenv
          let some (opsPacked, hProm) ←
            provePromoteOps? fieldsPacked retArW fieldsNative retArNative initAenv rawElems | pure none
          let hFields ← mkEqRefl fieldsPacked
          let hRet ← mkEqRefl retArW
          let hAenv := mkAppN (mkConst ``entryAbsAt_reverse_of_eq)
            #[plan, bid, resEntry.tableExpr, initAenvExpr, resEntry.hTable, ← mkEqRefl initAenvExpr]
          let rawPacked := packListPrefix (mkConst ``ProofLib.V4.Op) rawElems none
          let hRaw ← mkEqRefl rawPacked
          let hBlockOps := mkAppN (mkConst ``promoteBlock_ops_eq_of_parts)
            #[plan, bid, blkExpr, fieldsPacked, retArW, initAenvExpr, rawPacked, opsPacked,
              hFields, hRet, hAenv, hRaw, hProm]
          pure (some (opsPacked, hBlockOps, resEntry.planConc?))
      match fastResult? with
      | some (opsPacked, hBlockOps, pc?) =>
          planConc? := pc?
          pure (opsPacked, hBlockOps)
      | none =>
          let (opElems, opTail?) ← unpackListDefault
            (mkApp (mkConst ``PromotedBlock.ops) (mkApp3 (mkConst ``promoteBlock) plan bid blkExpr)) true
          let opsPacked := packListPrefix (mkConst ``PromotedOp) opElems opTail?
          pure (opsPacked, ← mkEqRefl opsPacked)
  let (vsElems, vsTail?) ← unpackListPrefix (← whnfDefault (← mkAppM ``List.reverse #[vs]))
  let (rsElems, rsTail?) ← unpackRegEnv rs
  let kExpr ← withLocalDeclD `e listValTy fun e => withLocalDeclD `r (mkConst ``RegEnv) fun r =>
    mkLambdaFVars #[e, r] (mkApp3 (mkConst ``evalPromotedTerm) termExpr e r)
  let prog := mkApp8 (mkConst ``evalPromotedOps) (mkConst ``StepOutcome) symAddr ab tls
    opsExpr (packListPrefix valTy vsElems vsTail?) (packListPrefix optValTy rsElems rsTail?) kExpr
  return some { blkExpr, hBlk, opsExpr, hOps, prog, planConc? }

private inductive PrefixStep where
  | origPure (pop argVarsExpr nextOps curEnvExpr curRegsExpr newVal hVal : Expr)
  | regLoad (idxExpr wExpr nextOps curEnvExpr curRegsExpr newVal hGet : Expr)
  | regStore (idxExpr wExpr valVarExpr nextOps curEnvExpr curRegsExpr nextRegsExpr newVal hNorm hSet : Expr)
  deriving Inhabited

/-- Walk up to `maxSteps` leading `.orig (.pure ..)`, `.regLoad`, `.regStore` ops via `CorePureEval`. -/
private def walkPromotedPrefix (symAddr ab tlsBase opsExpr envExpr regsExpr : Expr) (maxSteps : Nat := 512) :
    MetaM (Array PrefixStep × Expr × List Expr × Option Expr × List Expr × Option Expr) := do
  let (initElems, envTail?) ← unpackListPrefix envExpr; let (initRegs, regTail?) ← unpackRegEnv regsExpr
  let mut (curElems, curRegs, curOps, steps) := (initElems, initRegs, opsExpr, (#[] : Array PrefixStep))
  for _ in [:maxSteps] do
    let opsWhnf ← whnfR curOps; if !opsWhnf.isAppOfArity ``List.cons 3 then break
    let (opHd, opTl) := (← whnfR opsWhnf.getAppArgs[1]!, opsWhnf.getAppArgs[2]!)
    let (curEnvExpr, curRegsExpr) := (packListPrefix valTy curElems envTail?, packListPrefix optValTy curRegs regTail?)
    match opHd.getAppFn.constName?, opHd.getAppArgs with
    | some ``PromotedOp.orig, #[innerOp] =>
        let inner ← whnfR innerOp
        match inner.getAppFn.constName?, inner.getAppArgs with
        | some ``ProofLib.V4.Op.pure, #[pop, argVarsExpr] =>
            let (argValsExpr, hArgs) ← evalEnvGetListPf curEnvExpr argVarsExpr
            let (argVals, argTail?) ← unpackListPrefix argValsExpr; if argTail?.isSome then break
            let (newVal, hEval) ← evalCorePureOpSafe symAddr ab tlsBase pop argVals
            let hVal ← mkEqTrans (← mkCongrArg (mkApp4 (mkConst ``ProofLib.V4.evalCorePureOp) symAddr ab tlsBase pop) hArgs) hEval
            steps := steps.push (.origPure pop argVarsExpr opTl curEnvExpr curRegsExpr newVal hVal)
            curElems := newVal :: curElems; curOps := opTl
        | _, _ => break
    | some ``PromotedOp.regLoad, #[idxExpr, wExpr] =>
        let some idx ← evalNatLit? idxExpr | break
        let some slotExpr := curRegs[idx]? | break
        let slotWhnf ← whnfDefault slotExpr; if !slotWhnf.isAppOfArity ``Option.some 2 then break
        let newVal := slotWhnf.getAppArgs[1]!
        steps := steps.push (.regLoad idxExpr wExpr opTl curEnvExpr curRegsExpr newVal (← mkEqRefl (someVal newVal)))
        curElems := newVal :: curElems; curOps := opTl
    | some ``PromotedOp.regStore, #[idxExpr, wExpr, valVarExpr] =>
        let some idx ← evalNatLit? idxExpr | break
        if idx ≥ curRegs.length then break
        let (rawVal, hGetVal) ← evalEnvGetPf curEnvExpr valVarExpr
        let (newVal, hNorm0) ← evalNormStoreValSafe wExpr rawVal
        let hNorm ← mkEqTrans (← mkCongrArg (mkApp (mkConst ``normStoreVal) wExpr) hGetVal) hNorm0
        let nextRegs := curRegs.set idx (someVal newVal); let nextRegsExpr := packListPrefix optValTy nextRegs regTail?
        steps := steps.push (.regStore idxExpr wExpr valVarExpr opTl curEnvExpr curRegsExpr nextRegsExpr newVal hNorm (← mkEqRefl nextRegsExpr))
        curRegs := nextRegs; curOps := opTl
    | _, _ => break
  return (steps, curOps, curElems, envTail?, curRegs, regTail?)

private def reduceLiftedCallOutFields (ab regsExpr outFields : Expr) : MetaM (Expr × Expr × Expr × Expr) := do
  let (pairs, _) ← unpackListDefault outFields; let (curRegs, _) ← unpackRegEnv regsExpr
  let cellTy ← mkAppM ``Prod #[mkApp (mkConst ``BitVec) (mkNatLit 64), ← mkAppM ``Prod #[mkConst ``ProofLib.V4.MemW, optValTy]]
  let mut (cells, idxs) := (([] : List Expr), ([] : List Expr))
  for p in pairs do
    let p' ← whnfDefault p; if !p'.isAppOfArity ``Prod.mk 4 then break
    let (idxExpr, f') := (← whnfDefault p'.getAppArgs[2]!, ← whnfDefault p'.getAppArgs[3]!)
    let addr ← mkAppM ``HAdd.hAdd #[mkApp ab (← whnfDefault (mkApp (mkConst ``PromotedField.slot) f')),
      mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (← whnfDefault (mkApp (mkConst ``PromotedField.off) f'))]
    let curV ← match ← evalNatLit? idxExpr with
      | some i => if let some v := curRegs[i]? then whnfDefault v else whnfDefault (mkApp2 (mkConst ``regGet) regsExpr idxExpr)
      | none => whnfDefault (mkApp2 (mkConst ``regGet) regsExpr idxExpr)
    cells := cells ++ [← mkAppM ``Prod.mk #[addr, ← mkAppM ``Prod.mk #[← whnfDefault (mkApp (mkConst ``PromotedField.w) f'), curV]]]
    idxs := idxs ++ [idxExpr]
  let (ce, ie) := (packListPrefix cellTy cells none, packListPrefix (mkConst ``Nat) idxs none)
  return (ce, ← mkEqRefl ce, ie, ← mkEqRefl ie)

/-! ### Tier 1/2 (`BufReaches` / `BufFuncMReaches`) Runners -/

/-- Match `BufReaches pfn symAddr ab tls Stop b vs rs m raw` (or unfolded `BufReachesAux`),
    returning canonical args `#[pfn, symAddr, ab, tls, Stop, b, vs, rs, m, raw]`. -/
public def matchBufReaches? (e : Expr) : Option (Array Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``BufReaches 10 then
    some e.getAppArgs
  else if e.isAppOfArity ``BufReachesAux 10 then
    let a := e.getAppArgs
    some #[a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[0]!]
  else none

/-- Match `BufFuncMReaches m prog Q raw` (or unfolded `BufFuncMReachesAux`),
    returning canonical args `#[α, m, prog, Q, raw]`. -/
public def matchBufFuncMReaches? (e : Expr) : Option (Array Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``BufFuncMReaches 5 then
    some e.getAppArgs
  else if e.isAppOfArity ``BufFuncMReachesAux 5 then
    let a := e.getAppArgs
    some #[a[0]!, a[2]!, a[3]!, a[4]!, a[1]!]
  else none

public def mkBufReaches (pfn symAddr ab tls stop b vs rs m raw : Expr) : Expr :=
  mkAppN (mkConst ``BufReaches) #[pfn, symAddr, ab, tls, stop, b, vs, rs, m, raw]

public def mkBufFuncMReaches (α m prog Q raw : Expr) : Expr :=
  mkApp5 (mkConst ``BufFuncMReaches) α m prog Q raw

public def runBufEnter? : TacticM (Except MessageData Unit) := do
  let mut gType ← stripGoalMData; let mut g ← getMainGoal
  if gType.isAppOfArity ``ite 5 then
    let reduced ← g.withContext <| whnfDefault gType
    if (matchBufReaches? reduced).isSome then
      g ← g.change reduced; replaceMainGoal [g]; gType := reduced
  let some a := matchBufReaches? gType | return .error m!"not BufReaches (fn={gType.getAppFn})"
  let pfnWhnf ← g.withContext <| whnfR a[0]!
  if !pfnWhnf.isAppOfArity ``promoteFn 2 then return .error m!"pfn not promoteFn"
  let (fn, plan) := (pfnWhnf.getAppArgs[0]!, pfnWhnf.getAppArgs[1]!)
  let some _ ← g.withContext <| evalNatLit? a[5]! | return .error m!"bid not nat lit"
  g.withContext do
    let some res ←
        resolveBlockAndPromotedProg fn plan a[5]! a[1]! a[2]! a[3]! a[6]! a[7]!
      | return .error m!"could not resolve block {a[5]!}"
    let (blkExpr, hBlk, opsExpr, hOps, funcm) :=
      (res.blkExpr, res.hBlk, res.opsExpr, res.hOps, res.prog)
    let contQ ← withLocalDeclD `out (mkConst ``StepOutcome) fun out => withLocalDeclD `m₁ (mkConst ``BufMem) fun m₁ => do
      let retBr ← withLocalDeclD `vals listValTy fun vals => withLocalDeclD `nrs (mkConst ``RegEnv) fun nrs =>
        mkLambdaFVars #[vals, nrs] (mkApp2 a[4]! (mkApp2 (mkConst ``StepOutcome.ret) vals nrs) m₁)
      let jmpBr ← withLocalDeclD `nb (mkConst ``ProofLib.V4.BlockId) fun nb => withLocalDeclD `nvs listValTy fun nvs =>
        withLocalDeclD `nrs (mkConst ``RegEnv) fun nrs =>
          mkLambdaFVars #[nb, nvs, nrs] (mkBufReaches a[0]! a[1]! a[2]! a[3]! a[4]! nb nvs nrs m₁ a[9]!)
      mkLambdaFVars #[out, m₁] (mkApp4 (mkConst ``StepOutcome.rec [Level.one]) (← withLocalDeclD `_ (mkConst ``StepOutcome) fun x => mkLambdaFVars #[x] (mkSort Level.zero)) jmpBr retBr out)
    let _ ← finishGoal g (mkBufFuncMReaches (mkConst ``StepOutcome) a[8]! funcm contQ a[9]!)
      fun mv => mkAppN (mkConst ``BufReaches.step_blk_eq)
        #[a[9]!, fn, plan, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, blkExpr, hBlk, opsExpr, hOps, a[6]!, a[7]!, a[8]!, mv]
    return .ok ()

public def runBufEnter : TacticM Bool := return (← runBufEnter?).isOk

public def runBufTerm? (filter? : Option Name := none) : TacticM Bool := do
  let gType ← stripGoalMData; let g ← getMainGoal
  g.withContext do
    let some a := matchBufFuncMReaches? gType | return false
    let (m, prog, Q, raw) := (a[1]!, ← whnfR a[2]!, a[3]!, a[4]!)
    if !prog.isAppOfArity ``evalPromotedOps 8 then return false
    let e := prog.getAppArgs; if !(← whnfR e[4]!).isAppOfArity ``List.nil 1 then return false
    let some term ← extractTermFromCont? e[7]! | return false
    let (env, regs, tName) := (e[5]!, e[6]!, term.getAppFn.constName?)
    if let some req := filter? then if tName != some req then return false
    let base := #[e[1]!, e[2]!, e[3]!, env, regs, m, raw]
    match tName, term.getAppArgs with
    | some ``ProofLib.V4.Term.ret, #[retVars] =>
        let (vs, hVs) ← evalEnvGetListPf env retVars
        finishGoal g (← whnfCore (mkApp2 Q (mkApp2 (mkConst ``StepOutcome.ret) vs regs) m)) fun mv => mkAppN (mkConst ``buf_step_term_ret) (base ++ #[retVars, vs, Q, hVs, mv])
    | some ``ProofLib.V4.Term.br, #[tgt, argVars] =>
        let (vs, hVs) ← evalEnvGetListPf env argVars
        finishGoal g (← whnfCore (mkApp2 Q (mkApp3 (mkConst ``StepOutcome.jump) tgt vs regs) m)) fun mv => mkAppN (mkConst ``buf_step_term_br) (base ++ #[tgt, argVars, vs, Q, hVs, mv])
    | some ``ProofLib.V4.Term.condBr, #[condVar, tb, tArgs, eb, eArgs] =>
        let (b, hCond) ← evalEnvAsBoolPf env condVar; let (tvs, hT) ← evalEnvGetListPf env tArgs; let (evs, hE) ← evalEnvGetListPf env eArgs
        let qT ← whnfCore (mkApp2 Q (mkApp3 (mkConst ``StepOutcome.jump) tb tvs regs) m); let qE ← whnfCore (mkApp2 Q (mkApp3 (mkConst ``StepOutcome.jump) eb evs regs) m)
        finishGoal g (← mkAppM ``ite #[← mkAppM ``Eq #[b, mkConst ``Bool.true], qT, qE]) fun mv => mkAppN (mkConst ``buf_step_term_condBr) (base ++ #[condVar, tb, tArgs, eb, eArgs, b, tvs, evs, Q, hCond, hT, hE, mv])
    | _, _ => return false

public def runBufPure (maxSteps? : Option Nat := none) : TacticM Bool := do
  let gType ← stripGoalMData; let g ← getMainGoal
  let some a := matchBufFuncMReaches? gType | return false
  let prog ← g.withContext <| whnfR a[2]!
  if !prog.isAppOfArity ``evalPromotedOps 8 then return false
  let e := prog.getAppArgs
  let didOps ← g.withContext do
    let (steps, remOps, curElems, envTail?, curRegs, regTail?) ← walkPromotedPrefix e[1]! e[2]! e[3]! e[4]! e[5]! e[6]! (maxSteps?.getD 512)
    if steps.isEmpty then return false
    finishGoal g (mkBufFuncMReaches a[0]! a[1]!
      (mkApp8 (mkConst ``evalPromotedOps) a[0]! e[1]! e[2]! e[3]! remOps (packListPrefix valTy curElems envTail?) (packListPrefix optValTy curRegs regTail?) e[7]!) a[3]! a[4]!) fun mv => Id.run do
      let mut pf := mv
      for i in [:steps.size] do
        match steps[steps.size - 1 - i]! with
        | .origPure pop av nextOps env regs nv hVal => pf := mkAppN (mkConst ``buf_step_pure_val) #[a[0]!, e[1]!, e[2]!, e[3]!, nextOps, env, regs, e[7]!, a[1]!, a[3]!, a[4]!, pop, av, nv, hVal, pf]
        | .regLoad idx w nextOps env regs nv hGet => pf := mkAppN (mkConst ``buf_step_regLoad_val) #[a[0]!, e[1]!, e[2]!, e[3]!, nextOps, env, regs, e[7]!, a[1]!, a[3]!, a[4]!, idx, w, nv, hGet, pf]
        | .regStore idx w vv nextOps env regs nr nv hN hS => pf := mkAppN (mkConst ``buf_step_regStore_val) #[a[0]!, e[1]!, e[2]!, e[3]!, nextOps, env, regs, e[7]!, a[1]!, a[3]!, a[4]!, idx, w, vv, nr, nv, hN, hS, pf]
      return pf
  if maxSteps?.isSome then return didOps
  let didTerm ← runBufTerm?; return didOps || didTerm

/-! ### Extensible Tier-1 `FuncM.isaRaw` Stepper Registry (`@[buf_isa_raw]` / `buf_isa_raw`) -/

/-- Persistent environment registry mapping optional numeric `RawId` (`some id` for exact opcode
    steppers, `none` for generic fallbacks) to Tier-1 `BufFuncMReaches` `Op.isaRaw` stepper
    theorem names. -/
initialize bufIsaRawExt :
    SimplePersistentEnvExtension (Option Nat × Name) (Std.HashMap (Option Nat) (Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (key, decl) =>
      m.insert key ((m.getD key #[]).push decl)
    addImportedFn := fun arr =>
      arr.foldl (init := {}) fun m entries =>
        entries.foldl (init := m) fun m' (key, decl) =>
          m'.insert key ((m'.getD key #[]).push decl)
  }

/-- Register a Tier-1 `BufFuncMReaches` `Op.isaRaw` stepper theorem for `buf_isa_raw` / `buf_steps` /
    `v5_vcgen`. -/
def registerBufIsaRaw (key : Option Nat) (decl : Name) : CoreM Unit :=
  modifyEnv fun env => bufIsaRawExt.addEntry env (key, decl)

syntax (name := bufIsaRawAttr) "buf_isa_raw" (ppSpace num)? : attr

initialize registerBuiltinAttribute {
  name := `bufIsaRawAttr
  descr := "Register a Tier-1 `BufFuncMReaches` `Op.isaRaw` stepper theorem for `buf_isa_raw` and `buf_steps`"
  add := fun decl stx _ => do
    let key? : Option Nat ← match stx with
      | `(attr| buf_isa_raw $n:num) => pure (some n.getNat)
      | `(attr| buf_isa_raw) => pure none
      | _ => throwError "invalid `buf_isa_raw` attribute syntax"
    registerBufIsaRaw key? decl
}

private partial def bufContBinders? (ty : Expr) (acc : Nat := 0) : MetaM (Option Nat) := do
  let ty ← instantiateMVars ty
  if (matchBufFuncMReaches? ty).isSome then
    return some acc
  match ty.consumeMData with
  | .forallE n d b bi =>
      withLocalDecl n bi d fun x =>
        bufContBinders? (b.instantiate1 x) (acc + 1)
  | _ => return none

private def tryCloseBufSideGoal (mv : MVarId) (tac : TSyntax `tactic) : TacticM Bool := do
  try
    let gs ← evalTacticAt tac mv
    return gs.isEmpty
  catch _ => return false

/-- Try stepping a leading `.orig (.isaRaw id argVars)` in a Tier-1 `BufFuncMReaches` goal via
    registered `@[buf_isa_raw]` stepper theorems (exact `RawId` hits first, then generic fallbacks),
    normalizing ground raw-ID decode arithmetic via `normGroundRawExpr`. -/
public def runBufIsaRaw : TacticM Bool := withMainContext do
  let target0 ← stripGoalMData
  let goal ← getMainGoal
  let some a := matchBufFuncMReaches? target0 | return false
  let prog ← whnfR a[2]!
  if !prog.isAppOfArity ``evalPromotedOps 8 then return false
  let e := prog.getAppArgs
  let ops ← whnfR e[4]!
  if !ops.isAppOfArity ``List.cons 3 then return false
  let hd ← whnfR ops.getAppArgs[1]!
  if !hd.isAppOfArity ``PromotedOp.orig 1 then return false
  let inner ← whnfR hd.getAppArgs[0]!
  if !inner.isAppOfArity ``ProofLib.V4.Op.isaRaw 2 then return false
  let some rawId ← evalNatLit? inner.getAppArgs[0]! | return false
  let extMap := bufIsaRawExt.getState (← getEnv)
  let cands := (extMap.getD (some rawId) #[]) ++ (extMap.getD none #[])
  if cands.isEmpty then return false
  let (insExpr, hIns) ← evalEnvGetListPf e[5]! inner.getAppArgs[1]!
  for thmName in cands do
    let st ← saveState
    try
      let ok ← withCurrHeartbeats <| withOptions (fun o => maxHeartbeats.set o 40000) do
        let thm ← mkConstWithFreshMVarLevels thmName
        let thmTy ← inferType thm
        let (mvars, bis, concl) ← forallMetaTelescopeReducing thmTy
        if !(← isDefEq concl target0) then return false
        -- Pass 1: synthesize typeclass instances and match `hIns : envGetList env argVars = ...`.
        for i in [:mvars.size] do
          if bis[i]!.isInstImplicit && !(← mvars[i]!.mvarId!.isAssigned) then
            let mvTy ← instantiateMVars (← mvars[i]!.mvarId!.getType)
            if let some inst ← synthInstance? mvTy then
              let _ ← isDefEq mvars[i]! inst
        for i in [:mvars.size] do
          let mv := mvars[i]!
          if ← mv.mvarId!.isAssigned then continue
          let mvTy ← instantiateMVars (← mv.mvarId!.getType)
          if let some (_, lhsEq, rhsEq) := mvTy.eq? then
            if lhsEq.consumeMData.isAppOfArity ``ProofLib.V4.envGetList 2 then
              let hInsTy ← inferType hIns
              if ← isDefEq mvTy hInsTy then
                let _ ← isDefEq mv hIns
              else if ← isDefEq insExpr rhsEq then
                let _ ← isDefEq mv hIns
        for i in [:mvars.size] do
          if bis[i]!.isInstImplicit && !(← mvars[i]!.mvarId!.isAssigned) then
            let mvTy ← instantiateMVars (← mvars[i]!.mvarId!.getType)
            if let some inst ← synthInstance? mvTy then
              let _ ← isDefEq mvars[i]! inst
        -- Pass 2a: solve equality side conditions (`hTab`, `hEv`, ...) with ground normalization.
        for i in [:mvars.size] do
          let mv := mvars[i]!
          if ← mv.mvarId!.isAssigned then continue
          let mvTy ← instantiateMVars (← mv.mvarId!.getType)
          if let some (_, lhsEq, rhsEq) := mvTy.eq? then
            let lhs0 := lhsEq.consumeMData
            let lhsRed ← if lhs0.isAppOfArity ``BitVec.ofNat 2 then pure lhs0 else whnfDefault lhs0
            let lhsNorm ← normGroundRawExpr lhsRed
            let lhsUse ← if (← isDefEq lhsEq lhsNorm) then pure lhsNorm else pure lhsRed
            if ← isDefEq lhsUse rhsEq then
              mv.mvarId!.assign (← mkEqRefl lhsUse)
        -- Pass 2b: collect continuation goal and discharge remaining propositional side conditions.
        let mut contGoals : List (MVarId × Nat) := []
        let mut allOk := true
        for i in [:mvars.size] do
          let mv := mvars[i]!
          if ← mv.mvarId!.isAssigned then continue
          let mvTy ← instantiateMVars (← mv.mvarId!.getType)
          if let some nBinders ← bufContBinders? mvTy then
            contGoals := contGoals ++ [(mv.mvarId!, nBinders)]
            continue
          if !(← isProp mvTy) then
            allOk := false
            break
          if ← tryCloseBufSideGoal mv.mvarId! (← `(tactic| first | rfl | decide)) then
            continue
          allOk := false
          break
        if !allOk || contGoals.length > 1 then return false
        let pf ← instantiateMVars (mkAppN thm mvars)
        if ← isDefEq (← inferType pf) target0 then
          goal.assign pf
          let finalGoals ← contGoals.mapM fun (g, nBinders) =>
            if nBinders == 0 then pure g
            else do
              let (_, g') ← g.introN nBinders
              return g'
          replaceMainGoal finalGoals
          return true
        return false
      if ok then return true
      restoreState st
    catch _ =>
      restoreState st
  return false

public def extractBufHeadOp (name : String) (opCtor : Name) (opArity : Nat) : TacticM (MVarId × Array Expr × Array Expr × Expr × Expr) := do
  let gType ← stripGoalMData; let g ← getMainGoal
  let some a := matchBufFuncMReaches? gType | throwError "{name}: goal is not `BufFuncMReaches`"
  let prog ← g.withContext <| whnfR a[2]!
  if !prog.isAppOfArity ``evalPromotedOps 8 then throwError "{name}: program is not `evalPromotedOps`"
  let e := prog.getAppArgs; let ops ← g.withContext <| whnfR e[4]!
  if !ops.isAppOfArity ``List.cons 3 then throwError "{name}: ops list is empty"
  let hd ← g.withContext <| whnfR ops.getAppArgs[1]!
  if !hd.isAppOfArity ``PromotedOp.orig 1 then throwError "{name}: head op is not `PromotedOp.orig`"
  let inner ← g.withContext <| whnfR hd.getAppArgs[0]!
  if !inner.isAppOfArity opCtor opArity then throwError "{name}: unexpected head op `{inner}`"
  return (g, a, e, inner, ops.getAppArgs[2]!)

public def mkBufAtGoal (m idxExpr target : Expr) : TacticM (Expr × Bool) := do
  let mv ← mkFreshExprMVar (← mkAppM ``Eq #[← mkAppM ``GetElem?.getElem? #[m, idxExpr], mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``BufCell) target])
  return (mv, ← try let _ ← evalTacticAt (← `(tactic| rfl)) mv.mvarId!; pure true catch _ => pure false)

public def runBufLoad (idxExpr : Expr) : TacticM Unit := do
  let (g, a, e, inner, opTl) ← extractBufHeadOp "buf_load" ``ProofLib.V4.Op.load 2
  let (w, addrVar) := (inner.getAppArgs[0]!, inner.getAppArgs[1]!)
  g.withContext do
    let (addr, hAddr) ← evalEnvAs64Pf e[5]! addrVar; let cMv ← mkFreshExprMVar (mkConst ``BufCell); let vMv ← mkFreshExprMVar valTy
    let (hAtMv, hAtOk) ← mkBufAtGoal a[1]! idxExpr cMv; let cVal ← instantiateMVars cMv
    let hReadMv ← mkFreshExprMVar (← mkAppM ``Eq #[mkApp3 (mkConst ``BufCell.read) cVal addr w, someVal vMv])
    let contMv ← mkFreshExprMVar (mkBufFuncMReaches a[0]! a[1]! (mkApp8 (mkConst ``evalPromotedOps) a[0]! e[1]! e[2]! e[3]! opTl (mkApp3 (mkConst ``List.cons [Level.zero]) valTy vMv e[5]!) e[6]! e[7]!) a[3]! a[4]!)
    g.assign (mkAppN (mkConst ``buf_step_load_at) #[a[0]!, e[1]!, e[2]!, e[3]!, opTl, e[5]!, e[6]!, e[7]!, a[1]!, a[3]!, a[4]!, w, addrVar, idxExpr, cVal, addr, vMv, hAddr, hAtMv, hReadMv, contMv])
    replaceMainGoal ((if hAtOk then [] else [hAtMv.mvarId!]) ++ [hReadMv.mvarId!, contMv.mvarId!])

/-- Reduce `BufMem.replaceAt m idx rep` when `idx` is a literal Nat within the literal prefix of `m`. -/
public def reduceBufReplaceAt (m idxExpr rep : Expr) : MetaM (Expr × Expr) := do
  let raw := mkApp3 (mkConst ``BufMem.replaceAt) m idxExpr rep
  let bufTy := mkConst ``BufCell
  let some idx ← evalNatLit? idxExpr | return (raw, ← mkEqRefl raw)
  let (elems, tail?) ← unpackListPrefix m
  if idx ≥ elems.length then return (raw, ← mkEqRefl raw)
  let pre := elems.take idx
  let suf := elems.drop (idx + 1)
  let (repElems, repTail?) ← unpackListPrefix rep
  if repTail?.isNone then
    let res := packListPrefix bufTy (pre ++ repElems ++ suf) tail?
    if ← withTransparency .default <| isDefEq raw res then
      return (res, ← mkEqRefl res)
  if suf.isEmpty && tail?.isNone then
    let res := packListPrefix bufTy pre (some rep)
    let mut pf : Expr := mkApp2 (mkConst ``List.append_nil [Level.zero]) bufTy rep
    for c in pre.reverse do
      pf ← mkCongrArg (mkApp2 (mkConst ``List.cons [Level.zero]) bufTy c) pf
    if ← withTransparency .default <| isDefEq (← inferType pf) (← mkEq raw res) then
      return (res, pf)
  else
    let sufExpr := packListPrefix bufTy suf tail?
    let repSuf ← mkAppM ``HAppend.hAppend #[rep, sufExpr]
    let res := packListPrefix bufTy pre (some repSuf)
    if ← withTransparency .default <| isDefEq raw res then
      return (res, ← mkEqRefl res)
  return (raw, ← mkEqRefl raw)

public def runBufStore (idxExpr : Expr) : TacticM Unit := do
  let (g, a, e, inner, opTl) ← extractBufHeadOp "buf_store" ``ProofLib.V4.Op.store 3
  let (w, addrVar, valVar) := (inner.getAppArgs[0]!, inner.getAppArgs[1]!, inner.getAppArgs[2]!)
  g.withContext do
    let (addr, hAddr) ← evalEnvAs64Pf e[5]! addrVar; let (val, hVal) ← evalEnvGetPf e[5]! valVar
    let cMv ← mkFreshExprMVar (mkConst ``BufCell); let csTy := mkApp (mkConst ``List [Level.zero]) (mkConst ``BufCell)
    let csMv ← mkFreshExprMVar csTy; let (hAtMv, hAtOk) ← mkBufAtGoal a[1]! idxExpr cMv; let cVal ← instantiateMVars cMv
    let hWriteMv ← mkFreshExprMVar (← mkAppM ``Eq #[mkApp4 (mkConst ``BufCell.write) cVal addr w val, mkApp2 (mkConst ``Option.some [Level.zero]) csTy csMv])
    let (mNext, hRep) ← reduceBufReplaceAt a[1]! idxExpr csMv
    let contMv ← mkFreshExprMVar (mkBufFuncMReaches a[0]! mNext (mkApp8 (mkConst ``evalPromotedOps) a[0]! e[1]! e[2]! e[3]! opTl e[5]! e[6]! e[7]!) a[3]! a[4]!)
    g.assign (mkAppN (mkConst ``buf_step_store_at_eq) #[a[0]!, e[1]!, e[2]!, e[3]!, opTl, e[5]!, e[6]!, e[7]!, a[1]!, a[3]!, a[4]!, w, addrVar, valVar, idxExpr, cVal, addr, val, csMv, mNext, hAddr, hVal, hAtMv, hWriteMv, hRep, contMv])
    replaceMainGoal ((if hAtOk then [] else [hAtMv.mvarId!]) ++ [hWriteMv.mvarId!, contMv.mvarId!])

public def runBufLoadUninit (idxExpr : Expr) : TacticM Unit := do
  let (g, a, e, inner, opTl) ← extractBufHeadOp "buf_load_uninit" ``ProofLib.V4.Op.load 2
  let (w, addrVar) := (inner.getAppArgs[0]!, inner.getAppArgs[1]!)
  g.withContext do
    let (base, hAddr) ← evalEnvAs64Pf e[5]! addrVar; let wBytes := mkApp (mkConst ``ProofLib.V4.MemW.bytes) w
    let (hAtMv, hAtOk) ← mkBufAtGoal a[1]! idxExpr (mkApp2 (mkConst ``BufCell.uninit) base wBytes)
    let bv8ListTy := mkApp (mkConst ``List [Level.zero]) (mkApp (mkConst ``BitVec) (mkNatLit 8))
    let (mkM', hRepAll) ← withLocalDeclD `bs bv8ListTy fun bs => do
      let cellList := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``BufCell) (mkApp3 (mkConst ``BufCell.init) base (mkConst ``AtomSep.Dfrac.full) bs) (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``BufCell))
      let (mNext, hRep) ← reduceBufReplaceAt a[1]! idxExpr cellList
      return (← mkLambdaFVars #[bs] mNext, ← mkLambdaFVars #[bs] hRep)
    let contTy ← withLocalDeclD `bs bv8ListTy fun bs => do
      withLocalDeclD `hBs (← mkAppM ``Eq #[← mkAppM ``List.length #[bs], wBytes]) fun hBs => do
        mkForallFVars #[bs, hBs] (mkBufFuncMReaches a[0]! (Expr.beta mkM' #[bs])
          (mkApp8 (mkConst ``evalPromotedOps) a[0]! e[1]! e[2]! e[3]! opTl (mkApp3 (mkConst ``List.cons [Level.zero]) valTy (mkApp2 (mkConst ``ProofLib.V4.Val.decodeLE) w bs) e[5]!) e[6]! e[7]!) a[3]! a[4]!)
    let contMv ← mkFreshExprMVar contTy
    g.assign (mkAppN (mkConst ``buf_step_load_uninit_exact_at_eq) #[a[0]!, e[1]!, e[2]!, e[3]!, opTl, e[5]!, e[6]!, e[7]!, a[1]!, a[3]!, a[4]!, w, addrVar, idxExpr, base, mkM', hAddr, hAtMv, hRepAll, contMv])
    replaceMainGoal ((if hAtOk then [] else [hAtMv.mvarId!]) ++ [contMv.mvarId!])

/-! ### Tier 3 (`wpPromotedBlock` / `wpFuncM`) Runners -/

private def solveSysFrame (ops : IpmOps) (propTy arch cfg onExit : Expr) : TacticM (Expr × Bool) := do
  let kTy ← mkArrow valTy propTy
  let ty ← withLocalDeclD `R propTy fun R => withLocalDeclD `nr (mkApp (mkConst ``BitVec) (mkNatLit 64)) fun nr =>
    withLocalDeclD `sargs listValTy fun sargs => withLocalDeclD `k kTy fun k => do
      let wpSys := mkApp6 (mkConst ``ProofLib.V4.V4Arch.wpSyscall) propTy arch (mkConst ``ProofLib.V4.LeakModel.erased) cfg onExit nr
      let k' ← withLocalDeclD `r valTy fun r => mkLambdaFVars #[r] (mkApp4 (mkConst ``IpmLogic.sepConj) propTy ops.logic R (mkApp k r))
      mkForallFVars #[R, nr, sargs, k] (mkApp4 (mkConst ``IpmLogic.Entails) propTy ops.logic (mkApp4 (mkConst ``IpmLogic.sepConj) propTy ops.logic R (mkApp2 wpSys sargs k)) (mkApp2 wpSys sargs k'))
  let mv ← mkFreshExprMVar ty
  let ok ← match ← trySynthInstance (mkApp2 (mkConst ``V4ArchSysFrame) propTy arch) with
    | .some inst => mv.mvarId!.assign (mkApp5 (mkConst ``V4ArchSysFrame.sysFrame) propTy arch inst cfg onExit); pure true
    | _ => match ← trySynthInstance (mkApp3 (mkConst ``HasSyscallFrame) propTy arch (mkConst ``ProofLib.V4.LeakModel.erased)) with
      | .some inst => mv.mvarId!.assign (mkApp6 (mkConst ``HasSyscallFrame.frame_l) propTy arch (mkConst ``ProofLib.V4.LeakModel.erased) inst cfg onExit); pure true
      | _ => try let _ ← evalTacticAt (← `(tactic| first | assumption | (intro _ _ _ _; exact IpmLogic.entails_refl _))) mv.mvarId!; pure true catch _ => pure false
  return (mv, ok)

/-- Fast `.reducible`-transparency lookup for `checkMem2Reg fn plan = true` in the local context
    (avoids `assumption`'s `.default` `isDefEq` unfolding `inferEntryAbs`/`checkMem2Reg` against
    unrelated `Eq` hypotheses). -/
private def findLocalCheckMem2Reg? (fn plan : Expr) : MetaM (Option Expr) := do
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if let some (_, lhs, rhs) := ty.eq? then
      let rhs' := rhs.consumeMData
      if rhs'.isConstOf ``Bool.true then
        let lhs' := lhs.consumeMData
        if lhs'.isAppOfArity ``checkMem2Reg 2 then
          if ← withTransparency .reducible <|
              (isDefEq lhs'.getAppArgs[0]! fn) <&&> (isDefEq lhs'.getAppArgs[1]! plan) then
            return some ldecl.toExpr
  return none

/-- Resolve `checkMem2Reg fn plan = true` using `checkMem2Reg_empty`, a local hypothesis
    (`findLocalCheckMem2Reg?`), or `decide +kernel` (with `planConc?` transport if available). -/
private def solveCheckMem2Reg? (fn plan : Expr) (planConc? : Option (Expr × Expr)) :
    TacticM (Except MessageData Expr) := do
  if ← withTransparency .default <| isDefEq plan (mkConst ``Mem2RegPlan.empty) then
    return .ok (mkApp (mkConst ``checkMem2Reg_empty) fn)
  if let some hLoc ← findLocalCheckMem2Reg? fn plan then
    return .ok hLoc
  match planConc? with
  | some (planC, hPlan) =>
      let subMv ← mkFreshExprMVar (← mkAppM ``Eq #[mkApp2 (mkConst ``checkMem2Reg) fn planC, mkConst ``Bool.true])
      try if !(← evalTacticAt (← `(tactic| first | decide +kernel | decide)) subMv.mvarId!).isEmpty then
            return .error m!"checkMem2Reg failed"
      catch e => return .error m!"checkMem2Reg threw: {e.toMessageData}"
      return .ok (mkAppN (mkConst ``checkMem2Reg_of_eq) #[fn, fn, plan, planC, ← mkEqRefl fn, hPlan, ← instantiateMVars subMv])
  | none =>
      let validTy ← mkAppM ``Eq #[mkApp2 (mkConst ``checkMem2Reg) fn plan, mkConst ``Bool.true]
      let hValidMv ← mkFreshExprMVar validTy
      try if !(← evalTacticAt (← `(tactic| first | decide +kernel | decide)) hValidMv.mvarId!).isEmpty then
            return .error m!"checkMem2Reg failed"
      catch e => return .error m!"checkMem2Reg threw: {e.toMessageData}"
      return .ok (← instantiateMVars hValidMv)

public def runFuncMEnter? : TacticM (Except MessageData Unit) := do
  let _ ← stripGoalMData
  let some (ops, lhs, rhs0) ← normalizeGoalToIpmEntails | return .error m!"not entailment"
  let g ← getMainGoal
  let some rhs ← g.withContext <| unfoldToConst? ``wpPromotedBlock rhs0 | return .error m!"rhs not wpPromotedBlock"
  if !rhs.isAppOfArity ``wpPromotedBlock 13 then return .error m!"wpPromotedBlock arity {rhs.getAppNumArgs}"
  let a := rhs.getAppArgs; let (propTy, arch, envCtx, cfg, ab, onExit, fn, plan, post, tailPost, bid, fnArgs, regs) := (a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[10]!, a[11]!, a[12]!)
  let some _ ← g.withContext <| evalNatLit? bid | return .error m!"bid not nat lit"
  g.withContext do
    let some res ←
        resolveBlockAndPromotedProg fn plan bid
          (mkApp3 (mkConst ``ProofLib.V4.V4Arch.symAddr) propTy arch envCtx) ab
          (mkApp3 (mkConst ``ProofLib.V4.V4Arch.tlsBase) propTy arch cfg) fnArgs regs
      | return .error m!"could not resolve block {bid}"
    let (blkExpr, hBlk, opsExpr, hOps, funcm) :=
      (res.blkExpr, res.hBlk, res.opsExpr, res.hOps, res.prog)
    let hValid ← match ← solveCheckMem2Reg? fn plan res.planConc? with
      | .ok h => pure h
      | .error msg => return .error msg
    let (hSysMv, hSysOk) ← solveSysFrame ops propTy arch cfg onExit
    let keptTy ← mkAppM ``Eq #[← mkAppM ``Mem2RegPlan.kept #[plan], mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``KeptRange)]
    let hNilMv ← mkFreshExprMVar keptTy
    let isNoKept ← do
      if let some keptRaw ← headUnfoldPlanField? plan 1 then
        let keptW ← whnfDefault keptRaw
        if keptW.isAppOfArity ``List.nil 1 then
          hNilMv.mvarId!.assign (← mkEqRefl keptW); pure true
        else pure false
      else
        try pure (← evalTacticAt (← `(tactic| first | rfl | assumption)) hNilMv.mvarId!).isEmpty
        catch _ => pure false
    let keptRes := mkApp5 (mkConst ``planKeptRes) propTy ops.logic (mkApp (mkConst ``ProofLib.V4.V4Fn.allocas) fn) plan ab
    let wrapBupd (f vals : Expr) := mkApp3 (mkConst ``IpmLogic.bupd) propTy ops.logic (if isNoKept then mkApp f vals else mkApp4 (mkConst ``IpmLogic.sepConj) propTy ops.logic keptRes (mkApp f vals))
    let postOut ← withLocalDeclD `out (mkConst ``StepOutcome) fun out => do
      let retBr ← withLocalDeclD `vals listValTy fun vals => withLocalDeclD `_nrs (mkConst ``RegEnv) fun nrs => mkLambdaFVars #[vals, nrs] (wrapBupd post vals)
      let jmpBr ← withLocalDeclD `nb (mkConst ``ProofLib.V4.BlockId) fun nb => withLocalDeclD `nvs listValTy fun nvs => withLocalDeclD `nrs (mkConst ``RegEnv) fun nrs =>
        mkLambdaFVars #[nb, nvs, nrs] (mkAppN (mkConst ``wpPromotedBlock) #[propTy, arch, envCtx, cfg, ab, onExit, fn, plan, post, tailPost, nb, nvs, nrs])
      mkLambdaFVars #[out] (mkApp4 (mkConst ``StepOutcome.rec [Level.one]) (← withLocalDeclD `_ (mkConst ``StepOutcome) fun x => mkLambdaFVars #[x] propTy) jmpBr retBr out)
    let tailOut ← withLocalDeclD `vals listValTy fun vals => mkLambdaFVars #[vals] (wrapBupd tailPost vals)
    let wpGoal := mkAppN (mkConst ``wpFuncM) #[propTy, mkConst ``StepOutcome, arch, envCtx, cfg, onExit, postOut, tailOut, funcm]
    let subMv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) propTy ops.logic lhs wpGoal)
    let stepLemma := if isNoKept then mkAppN (mkConst ``wpPromotedBlock_step_blk_noKept_eq) #[propTy, arch, envCtx, cfg, ab, onExit, hSysMv, fn, plan, hValid, hNilMv, post, tailPost, bid, blkExpr, hBlk, opsExpr, hOps, fnArgs, regs]
      else mkAppN (mkConst ``wpPromotedBlock_step_blk_eq) #[propTy, arch, envCtx, cfg, ab, onExit, hSysMv, fn, plan, hValid, post, tailPost, bid, blkExpr, hBlk, opsExpr, hOps, fnArgs, regs]
    g.assign (mkAppN (mkConst ``IpmLogic.entails_trans) #[propTy, ops.logic, lhs, wpGoal, rhs, subMv, stepLemma])
    replaceMainGoal (if hSysOk then [subMv.mvarId!] else [subMv.mvarId!, hSysMv.mvarId!]); return .ok ()

public def runFuncMEnter : TacticM Bool := return (← runFuncMEnter?).isOk

public def runFuncMTail? (filter? : Option Name := none) : TacticM Bool := do
  let _ ← stripGoalMData
  let some (ops, lhs, rhs0) ← normalizeGoalToIpmEntails | return false
  let g ← getMainGoal
  g.withContext do
    let some rhs ← unfoldToConst? ``wpFuncM rhs0 | return false
    if !rhs.isAppOfArity ``wpFuncM 9 then return false
    let w := rhs.getAppArgs; let (propTy, α, arch, envCtx, cfg, onExit, post, tailPost) := (w[0]!, w[1]!, w[2]!, w[3]!, w[4]!, w[5]!, w[6]!, w[7]!)
    let prog ← whnfR w[8]!; if !prog.isAppOfArity ``evalPromotedOps 8 then return false
    let e := prog.getAppArgs; let (ab, opsWhnf, env, regs, k) := (e[2]!, ← whnfR e[4]!, e[5]!, e[6]!, e[7]!)
    let mkEnt (r : Expr) := mkApp4 (mkConst ``IpmLogic.Entails) propTy ops.logic lhs r
    let mkWp (p : Expr) := mkAppN (mkConst ``wpFuncM) #[propTy, α, arch, envCtx, cfg, onExit, post, tailPost, p]
    let mkEval (opTl env' regs' : Expr) := mkApp8 (mkConst ``evalPromotedOps) α e[1]! ab e[3]! opTl env' regs' k
    let mkGuard (rs r inner : Expr) : MetaM Expr := do
      let cond ← mkAppM ``BEq.beq #[← mkAppM ``List.length #[rs], r]
      return mkApp5 (mkConst ``ite [Level.one]) (mkApp (mkConst ``FuncM) α) (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) cond (mkConst ``Bool.true)) (mkApp2 (mkConst ``instDecidableEqBool) cond (mkConst ``Bool.true)) inner (mkApp (mkConst ``FuncM.unreachable) α)
    if opsWhnf.isAppOfArity ``List.nil 1 then
      let some term ← extractTermFromCont? k | return false
      let tName := term.getAppFn.constName?; if let some req := filter? then if tName != some req then return false
      let tBase := #[propTy, arch, envCtx, cfg, ab, onExit, tailPost, lhs, env, regs, post]
      match tName, term.getAppArgs with
      | some ``ProofLib.V4.Term.ret, #[retVars] =>
          let (vs, hVs) ← evalEnvGetListPf env retVars
          finishGoal g (mkEnt (← whnfCore (mkApp post (mkApp2 (mkConst ``StepOutcome.ret) vs regs)))) fun mv => mkAppN (mkConst ``funcm_step_term_ret) (tBase ++ #[retVars, vs, hVs, mv])
      | some ``ProofLib.V4.Term.br, #[tgt, argVars] =>
          let (vs, hVs) ← evalEnvGetListPf env argVars
          finishGoal g (mkEnt (← whnfCore (mkApp post (mkApp3 (mkConst ``StepOutcome.jump) tgt vs regs)))) fun mv => mkAppN (mkConst ``funcm_step_term_br) (tBase ++ #[tgt, argVars, vs, hVs, mv])
      | some ``ProofLib.V4.Term.condBr, #[condVar, tb, tArgs, eb, eArgs] =>
          let (b, hCond) ← evalEnvAsBoolPf env condVar; let (tvs, hT) ← evalEnvGetListPf env tArgs; let (evs, hE) ← evalEnvGetListPf env eArgs
          let pT ← whnfCore (mkApp post (mkApp3 (mkConst ``StepOutcome.jump) tb tvs regs)); let pE ← whnfCore (mkApp post (mkApp3 (mkConst ``StepOutcome.jump) eb evs regs))
          finishGoal g (mkEnt (← mkAppM ``ite #[← mkAppM ``Eq #[b, mkConst ``Bool.true], pT, pE])) fun mv => mkAppN (mkConst ``funcm_step_term_condBr) (tBase ++ #[condVar, tb, tArgs, eb, eArgs, b, tvs, evs, hCond, hT, hE, mv])
      | some ``ProofLib.V4.Term.tailCall, #[sym, cc, argVars] =>
          let (vs, hVs) ← evalEnvGetListPf env argVars
          finishGoal g (mkEnt (mkAppN (mkConst ``wpFuncM) #[propTy, mkConst ``StepOutcome, arch, envCtx, cfg, onExit, post, tailPost, mkApp4 (mkConst ``FuncM.tailCall) (mkConst ``StepOutcome) sym cc vs])) fun mv => mkAppN (mkConst ``funcm_step_term_tailCall) (tBase ++ #[sym, cc, argVars, vs, hVs, mv])
      | _, _ => return false
    else if opsWhnf.isAppOfArity ``List.cons 3 then
      if filter?.isSome then return false
      let (opHd, opTl) := (← whnfDefault opsWhnf.getAppArgs[1]!, opsWhnf.getAppArgs[2]!)
      let oBase := #[propTy, α, arch, envCtx, cfg, ab, onExit, post, tailPost, lhs, opTl, env, regs, k]
      let mkRevEnv (xs : Expr) : MetaM Expr := do mkAppM ``HAppend.hAppend #[← mkAppM ``List.reverse #[xs], env]
      match opHd.getAppFn.constName?, opHd.getAppArgs with
      | some ``PromotedOp.callGuard, #[sym, cc, argVars, retArity] =>
          let (vs, hVs) ← evalEnvGetListPf env argVars
          let cont ← withLocalDeclD `rs listValTy fun rs => do mkLambdaFVars #[rs] (← mkGuard rs retArity (mkEval opTl (← mkRevEnv rs) regs))
          finishGoal g (mkEnt (mkWp (mkApp5 (mkConst ``FuncM.call) α sym cc vs cont))) fun mv => mkAppN (mkConst ``funcm_step_callGuard_val) (oBase ++ #[sym, cc, argVars, retArity, vs, hVs, mv])
      | some ``PromotedOp.liftedCall, #[sym, cc, argVars, outFields, retArity?] =>
          let (vs, hVs) ← evalEnvGetListPf env argVars
          let (cellsNorm, hCells, fieldIdxs, hIdxs) ← reduceLiftedCallOutFields ab regs outFields
          let r0 ← whnfDefault retArity?
          let retArityNorm ← if r0.isAppOfArity ``Option.some 2 then pure (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Nat) (← whnfDefault r0.getAppArgs[1]!)) else pure r0
          let hArity ← mkEqRefl retArityNorm
          let lCont ← withLocalDeclD `rs listValTy fun rs => withLocalDeclD `newVals (mkApp (mkConst ``List [Level.zero]) optValTy) fun newVals => do
            let inner := mkEval opTl (← mkRevEnv rs) (mkApp3 (mkConst ``regSetMany) regs fieldIdxs newVals)
            let body ← if retArityNorm.isAppOfArity ``Option.some 2 then mkGuard rs retArityNorm.getAppArgs[1]! inner else pure inner
            mkLambdaFVars #[rs, newVals] body
          finishGoal g (mkEnt (mkWp (mkApp6 (mkConst ``FuncM.liftedCall) α sym cc vs cellsNorm lCont))) fun mv => mkAppN (mkConst ``funcm_step_liftedCall_val) (oBase ++ #[sym, cc, argVars, outFields, retArity?, retArityNorm, vs, cellsNorm, fieldIdxs, hVs, hCells, hIdxs, hArity, mv])
      | some ``PromotedOp.orig, #[innerOp] =>
          let inner ← whnfR innerOp
          match inner.getAppFn.constName?, inner.getAppArgs with
          | some ``ProofLib.V4.Op.call, #[sym, cc, argVars] =>
              let (vs, hVs) ← evalEnvGetListPf env argVars
              let cont ← withLocalDeclD `rs listValTy fun rs => do mkLambdaFVars #[rs] (mkEval opTl (← mkRevEnv rs) regs)
              finishGoal g (mkEnt (mkWp (mkApp5 (mkConst ``FuncM.call) α sym cc vs cont))) fun mv => mkAppN (mkConst ``funcm_step_call_val) (oBase ++ #[sym, cc, argVars, vs, hVs, mv])
          | some ``ProofLib.V4.Op.load, #[wLd, addrVar] =>
              let (addr, hAddr) ← evalEnvAs64Pf env addrVar
              let cont ← withLocalDeclD `v valTy fun v => mkLambdaFVars #[v] (mkEval opTl (mkApp3 (mkConst ``List.cons [Level.zero]) valTy v env) regs)
              finishGoal g (mkEnt (mkWp (mkApp4 (mkConst ``FuncM.load) α wLd addr cont))) fun mv => mkAppN (mkConst ``funcm_step_load_val) (oBase ++ #[wLd, addrVar, addr, hAddr, mv])
          | some ``ProofLib.V4.Op.store, #[wSt, addrVar, valVar] =>
              let (addr, hAddr) ← evalEnvAs64Pf env addrVar; let (val, hVal) ← evalEnvGetPf env valVar
              let cont ← withLocalDeclD `_u (mkConst ``Unit) fun u => mkLambdaFVars #[u] (mkEval opTl env regs)
              finishGoal g (mkEnt (mkWp (mkApp5 (mkConst ``FuncM.store) α wSt addr val cont))) fun mv => mkAppN (mkConst ``funcm_step_store_val) (oBase ++ #[wSt, addrVar, valVar, addr, val, hAddr, hVal, mv])
          | some ``ProofLib.V4.Op.isaRaw, #[rawId, argVars] =>
              let (vs, hVs) ← evalEnvGetListPf env argVars
              let cont ← withLocalDeclD `outs listValTy fun outs => do mkLambdaFVars #[outs] (mkEval opTl (← mkRevEnv outs) regs)
              finishGoal g (mkEnt (mkWp (mkApp4 (mkConst ``FuncM.isaRaw) α rawId vs cont))) fun mv => mkAppN (mkConst ``funcm_step_isaRaw_val) (oBase ++ #[rawId, argVars, vs, hVs, mv])
          | _, _ => return false
      | _, _ => return false
    else return false

public def runFuncMPure (maxSteps? : Option Nat := none) : TacticM Bool := do
  let _ ← stripGoalMData
  let some (ops, lhs, rhs0) ← normalizeGoalToIpmEntails | return false
  let g ← getMainGoal
  let some rhs ← g.withContext <| unfoldToConst? ``wpFuncM rhs0 | return false
  if !rhs.isAppOfArity ``wpFuncM 9 then return false
  let w := rhs.getAppArgs; let prog ← g.withContext <| whnfR w[8]!
  if !prog.isAppOfArity ``evalPromotedOps 8 then return false
  let e := prog.getAppArgs
  let didOps ← g.withContext do
    let (steps, remOps, curElems, envTail?, curRegs, regTail?) ← walkPromotedPrefix e[1]! e[2]! e[3]! e[4]! e[5]! e[6]! (maxSteps?.getD 512)
    if steps.isEmpty then return false
    let remWp := mkAppN (mkConst ``wpFuncM) #[w[0]!, w[1]!, w[2]!, w[3]!, w[4]!, w[5]!, w[6]!, w[7]!,
      mkApp8 (mkConst ``evalPromotedOps) w[1]! e[1]! e[2]! e[3]! remOps (packListPrefix valTy curElems envTail?) (packListPrefix optValTy curRegs regTail?) e[7]!]
    finishGoal g (mkApp4 (mkConst ``IpmLogic.Entails) w[0]! ops.logic lhs remWp) fun mv => Id.run do
      let mut pf := mv
      for i in [:steps.size] do
        match steps[steps.size - 1 - i]! with
        | .origPure pop av nextOps env regs nv hVal => pf := mkAppN (mkConst ``funcm_step_pure_val) #[w[0]!, w[1]!, w[2]!, w[3]!, w[4]!, e[2]!, w[5]!, w[6]!, w[7]!, lhs, nextOps, env, regs, e[7]!, pop, av, nv, hVal, pf]
        | .regLoad idx wE nextOps env regs nv hGet => pf := mkAppN (mkConst ``funcm_step_regLoad_val) #[w[0]!, w[1]!, w[2]!, w[3]!, w[4]!, e[2]!, w[5]!, w[6]!, w[7]!, lhs, nextOps, env, regs, e[7]!, idx, wE, nv, hGet, pf]
        | .regStore idx wE vv nextOps env regs nr nv hN hS => pf := mkAppN (mkConst ``funcm_step_regStore_val) #[w[0]!, w[1]!, w[2]!, w[3]!, w[4]!, e[2]!, w[5]!, w[6]!, w[7]!, lhs, nextOps, env, regs, e[7]!, idx, wE, vv, nr, nv, hN, hS, pf]
      return pf
  if maxSteps?.isSome then return didOps
  let didTail ← runFuncMTail?; return didOps || didTail

private def tryAutoLen (bs wMem : Expr) : TacticM (Expr × Bool) := do
  let mv ← mkFreshExprMVar (← mkAppM ``Eq #[← mkAppM ``List.length #[bs], mkApp (mkConst ``ProofLib.V4.MemW.bytes) wMem])
  return (mv, ← try pure (← evalTacticAt (← `(tactic|
    first | rfl | assumption
          | (simp only [ProofLib.V4.MemW.bytes, ProofLib.V4.Val.encodeLE_length,
              List.length_cons, List.length_nil, AsmCore.leBytes16, AsmCore.leBytes32,
              AsmCore.leBytes64, AsmCore.leBytes128]; try rfl)
          | decide | omega)) mv.mvarId!).isEmpty catch _ => pure false)
public def runFuncMMem (isStore : Bool) : TacticM Unit := do
  let _ ← runFuncMTail?
  let some (ops, lhs, rhs0) ← normalizeGoalToIpmEntails | throwError "funcm_{if isStore then "store" else "load"}: not an entailment"
  let g ← getMainGoal
  g.withContext do
    let some rhs ← unfoldToConst? ``wpFuncM rhs0 | throwError "funcm mem: RHS is not `wpFuncM`"
    let w := rhs.getAppArgs; let prog ← whnfR w[8]!
    let (wMem, addr, val?, k) ←
      if isStore then if prog.isAppOfArity ``FuncM.store 5 then pure (prog.getAppArgs[1]!, prog.getAppArgs[2]!, some prog.getAppArgs[3]!, prog.getAppArgs[4]!) else throwError "funcm_store: head is not `FuncM.store`"
      else if prog.isAppOfArity ``FuncM.load 4 then pure (prog.getAppArgs[1]!, prog.getAppArgs[2]!, none, prog.getAppArgs[3]!) else throwError "funcm_load: head is not `FuncM.load`"
    let wBytes := mkApp (mkConst ``ProofLib.V4.MemW.bytes) wMem
    let isW8 := (← whnfR wMem).isConstOf ``ProofLib.V4.MemW.w8
    let mkWp (p : Expr) := mkAppN (mkConst ``wpFuncM) #[w[0]!, w[1]!, w[2]!, w[3]!, w[4]!, w[5]!, w[6]!, w[7]!, p]
    let mkEnt (l r : Expr) := ops.entailsFn?.elim
      (mkApp4 (mkConst ``IpmLogic.Entails) w[0]! ops.logic l r) (mkApp2 · l r)
    let mkSep (a b : Expr) := ops.sepConjFn?.elim
      (mkApp4 (mkConst ``IpmLogic.sepConj) w[0]! ops.logic a b) (mkApp2 · a b)
    let mkPtsFull (bs : Expr) := ops.ptsToFn?.elim
      (mkApp5 (mkConst ``IpmLogic.ptsTo) w[0]! ops.logic addr (mkConst ``AtomSep.Dfrac.full) bs)
      (mkApp3 · addr (mkConst ``AtomSep.Dfrac.full) bs)
    let mBase := #[w[0]!, w[1]!, w[2]!, w[3]!, w[4]!, w[5]!, w[6]!, w[7]!, lhs, wMem, addr]
    let atoms := flattenSepConj ops lhs
    -- Pass 0: byte-0 `.w8` load directly from scalar `ptsToU64` / `ptsToU32` / `ptsToU16`
    if !isStore && isW8 then
      for atom in atoms do
        if let some (pAddr, dq, bs, true) ← matchPtsTo? ops atom then
          if ← withTransparency .reducible <| isDefEq pAddr addr then
            let bsC := bs.consumeMData
            let headInfo? : Option (Expr × Expr × Expr) ← do
              if let some a := matchApp? bsC ``AsmCore.leBytes64 1 then
                let hC := mkApp (mkConst ``leBytes64_head_eq) a[0]!
                pure (some (mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 64) (mkNatLit 8) a[0]!, hC, ← inferType hC))
              else if let some a := matchApp? bsC ``AsmCore.leBytes32 1 then
                let hC := mkApp (mkConst ``leBytes32_head_eq) a[0]!
                pure (some (mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 32) (mkNatLit 8) a[0]!, hC, ← inferType hC))
              else if let some a := matchApp? bsC ``AsmCore.leBytes16 1 then
                let hC := mkApp (mkConst ``leBytes16_head_eq) a[0]!
                pure (some (mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 16) (mkNatLit 8) a[0]!, hC, ← inferType hC))
              else pure none
            if let some (b0, hCons, hConsTy) := headInfo? then
              if let some (_, _, rhsEq) := hConsTy.eq? then
                if let some consA := matchApp? rhsEq ``List.cons 3 then
                  if let some (rest, hPull) ← buildSepPullExact? ops lhs atom then
                    let lhsClean ← denormalizeIpmExpr ops lhs
                    let contMv ← mkFreshExprMVar (mkEnt lhsClean (mkWp (mkApp k (mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w8) b0))))
                    let pf := mkAppN (mkConst ``funcm_load_byte0_eq_pulled)
                      #[w[0]!, w[1]!, w[2]!, w[3]!, w[4]!, w[5]!, w[6]!, w[7]!, lhs, pAddr, k, dq, bs, consA[2]!, b0, rest, hPull, hCons, contMv]
                    if ← isDefEq (← inferType pf) (mkApp4 (mkConst ``IpmLogic.Entails) w[0]! ops.logic lhs rhs0) then
                      g.assign pf; replaceMainGoal [contMv.mvarId!]; return
    for atom in atoms do
      let ptsMatch? ← matchPtsTo? ops atom
      let uninitMatch? := matchPtsToUninit? ops atom
      match ptsMatch?, uninitMatch? with
      | some (pAddr, dq, bs, _), _ =>
          if !(← withTransparency .reducible <| isDefEq pAddr addr) then continue
          let some (rest, hPull) ← buildSepPullExact? ops lhs atom | continue
          let restClean ← denormalizeIpmExpr ops rest
          match isStore, val? with
          | false, _ =>
              let (hLenMv, hLenOk) ← tryAutoLen bs wMem
              if !hLenOk then continue
              let contMv ← mkFreshExprMVar (mkEnt (mkSep restClean atom) (mkWp (mkApp k (mkApp2 (mkConst ``ProofLib.V4.Val.decodeLE) wMem bs))))
              g.assign (mkAppN (mkConst ``funcm_load_ptsTo_pulled) (mBase ++ #[k, dq, bs, rest, hPull, hLenMv, contMv]))
              replaceMainGoal [contMv.mvarId!]; return
          | true, some val =>
              if !(← withTransparency .reducible <| isDefEq dq (mkConst ``AtomSep.Dfrac.full)) then continue
              let (hLenMv, hLenOk) ← tryAutoLen bs wMem
              let contTy := mkEnt (mkSep restClean (mkPtsFull (mkApp2 (mkConst ``ProofLib.V4.Val.encodeLE) wMem val))) (mkWp (mkApp k (mkConst ``Unit.unit)))
              let contMv ← mkFreshExprMVar contTy
              g.assign (mkAppN (mkConst ``funcm_store_full_pulled) (mBase ++ #[val, k, bs, rest, hPull, hLenMv, contMv]))
              replaceMainGoal (if hLenOk then [contMv.mvarId!] else [hLenMv.mvarId!, contMv.mvarId!]); return
          | _, _ => continue
      | none, some (uAddr, uLen) =>
          if !(← withTransparency .reducible <| isDefEq uAddr addr) then continue
          if !(← withTransparency .default <| isDefEq uLen wBytes) then continue
          let some (rest, hPull) ← buildSepPullExact? ops lhs atom | continue
          let restClean ← denormalizeIpmExpr ops rest
          match isStore, val? with
          | false, _ =>
              let contTy ← withLocalDeclD `bs (mkApp (mkConst ``List [Level.zero]) (mkApp (mkConst ``BitVec) (mkNatLit 8))) fun bs => do
                withLocalDeclD `hBs (← mkAppM ``Eq #[← mkAppM ``List.length #[bs], wBytes]) fun hBs =>
                  mkForallFVars #[bs, hBs] (mkEnt (mkSep restClean (mkPtsFull bs)) (mkWp (mkApp k (mkApp2 (mkConst ``ProofLib.V4.Val.decodeLE) wMem bs))))
              let _ ← finishGoal g contTy fun cmv => mkAppN (mkConst ``funcm_load_uninit_pulled) (mBase ++ #[k, rest, hPull, cmv]); return
          | true, some val =>
              let contTy := mkEnt (mkSep restClean (mkPtsFull (mkApp2 (mkConst ``ProofLib.V4.Val.encodeLE) wMem val))) (mkWp (mkApp k (mkConst ``Unit.unit)))
              let _ ← finishGoal g contTy fun cmv => mkAppN (mkConst ``funcm_store_uninit_pulled) (mBase ++ #[val, k, rest, hPull, cmv]); return
          | _, _ => continue
      | none, none => continue
    -- Pass 2 (loads only): whole-buffer `ptsTo base dq bs` slice load at `base + off` or `base`
    if !isStore then
      let mut candidates : Array (Expr × Expr × Option Expr) := #[]
      if let some addA := matchApp? addr.consumeMData ``HAdd.hAdd 6 then
        if let some (_, kOff) ← extractBvLit? addA[5]! then
          candidates := candidates.push (addA[4]!, mkNatLit kOff, none)
        else if let some ofn := matchApp? addA[5]!.consumeMData ``BitVec.ofNat 2 then
          candidates := candidates.push (addA[4]!, ofn[1]!, none)
      candidates := candidates.push (addr, mkNatLit 0, some (← mkAppM ``bv_add_zero #[addr]))
      let bv8Ty := mkApp (mkConst ``BitVec) (mkNatLit 8)
      for atom in atoms do
        if let some (pBase, dq, bs, false) ← matchPtsTo? ops atom then
          for (candBase, offExpr, hZero?) in candidates do
            if ← withTransparency .reducible <| isDefEq pBase candBase then
              let boundTy ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offExpr, wBytes],
                mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty bs]
              let boundMv ← mkFreshExprMVar (some boundTy)
              let okBound ← try pure (← evalTacticAt (← `(tactic| first | (simp only [ProofLib.V4.MemW.bytes]; omega) | omega | decide)) boundMv.mvarId!).isEmpty catch _ => pure false
              if okBound then
                if let some (rest, hPull) ← buildSepPullExact? ops lhs atom then
                  let hAddr ← match hZero? with
                    | some hZ => mkEqSymm hZ
                    | none => mkEqRefl addr
                  let dropBs := mkApp3 (mkConst ``List.drop [Level.zero]) bv8Ty offExpr bs
                  let sliceBs := mkApp3 (mkConst ``List.take [Level.zero]) bv8Ty wBytes dropBs
                  let lhsClean ← denormalizeIpmExpr ops lhs
                  let contMv ← mkFreshExprMVar (mkEnt lhsClean (mkWp (mkApp k (mkApp2 (mkConst ``ProofLib.V4.Val.decodeLE) wMem sliceBs))))
                  let pf := mkAppN (mkConst ``funcm_load_slice_pulled)
                    #[w[0]!, w[1]!, w[2]!, w[3]!, w[4]!, w[5]!, w[6]!, w[7]!, lhs, wMem, pBase, addr, offExpr, k, dq, bs, rest, hPull, hAddr, ← instantiateMVars boundMv, contMv]
                  if ← isDefEq (← inferType pf) (mkApp4 (mkConst ``IpmLogic.Entails) w[0]! ops.logic lhs rhs0) then
                    g.assign pf; replaceMainGoal [contMv.mvarId!]; return
    throwError "funcm_{if isStore then "store" else "load"}: no matching cell for `{addr}` in LHS"

public def runSepPick (targetExpr : Expr) : TacticM Unit := do
  let _ ← stripGoalMData
  let some (ops, lhs, rhs) ← normalizeGoalToIpmEntails | throwError "sep_pick: not an entailment"
  let g ← getMainGoal
  g.withContext do
    let some (rest, hEq) ← buildSepPullExact? ops lhs targetExpr | throwError "sep_pick: could not find `{targetExpr}` in LHS"
    let _ ← finishGoal g (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic (mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic targetExpr rest) rhs)
      fun mv => mkAppN (mkConst ``sep_pick_entails) #[ops.propTy, ops.logic, lhs, targetExpr, rest, rhs, hEq, mv]
/-- Extract `(fn, plan, isWpPromoted)` from a `BufReaches (promoteFn fn plan) ...` or
    `wpPromotedBlock ... fn plan ...` goal without unfolding `plan.entryAbs`. -/
private def extractTier1FnPlanFromGoal? : TacticM (Option (Expr × Expr × Bool)) := do
  let gs ← getGoals
  let some g := gs.head? | return none
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let ty := ty.consumeMData
    if let some a := matchBufReaches? ty then
      let pfnW ← whnfR a[0]!
      if pfnW.isAppOfArity ``promoteFn 2 then
        return some (pfnW.getAppArgs[0]!, pfnW.getAppArgs[1]!, false)
    if let some (_, _, rhs0) ← normalizeGoalToIpmEntails then
      if let some rhs ← unfoldToConst? ``wpPromotedBlock rhs0 then
        if rhs.isAppOfArity ``wpPromotedBlock 13 then
          return some (rhs.getAppArgs[6]!, rhs.getAppArgs[7]!, true)
    return none

/-- Hoist shared `plan.entryAbs = table` (for `inferEntryAbs` plans) and `checkMem2Reg fn plan = true`
    (for `wpPromotedBlock` goals) ONCE across a multi-block `buf_steps`/`funcm_steps` loop,
    returning the hoisted `FVarId`s so they are cleared from remaining open goals afterwards. -/
private def tryHoistTier1CertsForSteps? : TacticM (Array FVarId) := do
  let some (fn, plan, isWp) ← extractTier1FnPlanFromGoal? | return #[]
  let mut hoisted : Array FVarId := #[]
  let mut planConc? : Option (Expr × Expr) := none
  -- 1. Hoist `_hTier1EntryAbs : plan.entryAbs = table` if `plan.entryAbs` is `inferEntryAbs`
  --    (or reuse an existing local `plan.entryAbs = table` hypothesis for step 2).
  let gs ← getGoals
  if let some g := gs.head? then
    let res? ← g.withContext do
      if let some entryAbsRaw ← headUnfoldPlanField? plan 2 then
        let head ← unwrapEntryAbsHead entryAbsRaw
        if head.isAppOfArity ``inferEntryAbs 2 then
          if let some (_, tableExpr, hTable) ← findLocalEntryAbsEq? plan head then
            return some (none, tableExpr, hTable)
          if let some resEntry ← withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 65536))
              (resolvePlanEntryAbs? plan) then
            let eqTy ← mkEq (mkApp (mkConst ``Mem2RegPlan.entryAbs) plan) resEntry.tableExpr
            let g1 ← g.assert `_hTier1EntryAbs eqTy resEntry.hTable
            let (fv, g2) ← g1.intro1P
            return some (some (fv, g2), resEntry.tableExpr, mkFVar fv)
      return none
    if let some (hoisted?, tableExpr, hTableExpr) := res? then
      if let some (fv, g2) := hoisted? then
        hoisted := hoisted.push fv
        replaceMainGoal [g2]
      let planC := mkApp4 (mkConst ``Mem2RegPlan.mk)
        (mkApp (mkConst ``Mem2RegPlan.fields) plan)
        (mkApp (mkConst ``Mem2RegPlan.kept) plan)
        tableExpr
        (mkApp (mkConst ``Mem2RegPlan.retArities) plan)
      let hPlan := mkApp3 (mkConst ``tier1_plan_eq_of_entryAbs) plan tableExpr hTableExpr
      planConc? := some (planC, hPlan)
  -- 2. For `wpPromotedBlock` goals, hoist `_hTier1Valid : checkMem2Reg fn plan = true` once.
  if isWp then
    let gs2 ← getGoals
    if let some g := gs2.head? then
      let needsValid ← g.withContext do
        if ← withTransparency .default <| isDefEq plan (mkConst ``Mem2RegPlan.empty) then
          return false
        return (← findLocalCheckMem2Reg? fn plan).isNone
      if needsValid then
        let hValid? ← g.withContext <| solveCheckMem2Reg? fn plan planConc?
        if let .ok hValid := hValid? then
          let (fv, g2) ← g.withContext do
            let validTy ← mkAppM ``Eq #[mkApp2 (mkConst ``checkMem2Reg) fn plan, mkConst ``Bool.true]
            let g1 ← g.assert `_hTier1Valid validTy hValid
            g1.intro1P
          hoisted := hoisted.push fv
          replaceMainGoal [g2]
  return hoisted

private def runStepsLoop (maxN : Nat) (doPure doEnter : TacticM Bool) (errEnter : TacticM (Except MessageData Unit)) (name : String) (requireProgress : Bool) : TacticM Unit := do
  let mut hoistedFVars : Array FVarId := #[]
  let mut didHoist := false
  let mut any := false
  for _ in [:maxN] do
    if ← doPure then any := true
    else
      if maxN > 1 && !didHoist then
        didHoist := true
        hoistedFVars ← tryHoistTier1CertsForSteps?
      if ← doEnter then any := true; let _ ← doPure else break
  if !hoistedFVars.isEmpty then
    let gs ← getGoals
    let gs' ← gs.mapM fun g => do
      let mut cur := g
      for i in [:hoistedFVars.size] do
        cur ← cur.tryClear hoistedFVars[hoistedFVars.size - 1 - i]!
      return cur
    setGoals gs'
  if requireProgress && !any then if let .error msg ← errEnter then throwError "{name}: no progress ({msg})"
/-! ## 4. Tactic Syntax & Elaborators -/

private def runBufPureOrIsaRaw : TacticM Bool := do
  if ← runBufPure none then return true
  runBufIsaRaw

elab "buf_step_blk" : tactic => do if let .error msg ← runBufEnter? then throwError "buf_step_blk: {msg}"
elab "buf_enter" : tactic => do if let .error msg ← runBufEnter? then throwError "buf_enter: {msg}"
elab "buf_pure" : tactic => do if !(← runBufPure none) then throwError "buf_pure: no pure/register ops or terminator"
elab "buf_pure" n:num : tactic => do if !(← runBufPure (some n.getNat)) then throwError "buf_pure: no pure/register ops"
elab "buf_isa_raw" : tactic => do if !(← runBufIsaRaw) then throwError "buf_isa_raw: no registered `Op.isaRaw` stepper matches the goal head"
elab "buf_step" : tactic => runStepsLoop 1 runBufPureOrIsaRaw runBufEnter runBufEnter? "buf_step" true
elab "buf_steps" : tactic => runStepsLoop 64 runBufPureOrIsaRaw runBufEnter runBufEnter? "buf_steps" true
elab "buf_steps" n:num : tactic => runStepsLoop n.getNat runBufPureOrIsaRaw runBufEnter runBufEnter? "buf_steps" false
elab "buf_load" idx:term : tactic => do runBufLoad (← elabTerm idx (some (mkConst ``Nat)))
elab "buf_load_uninit" idx:term : tactic => do runBufLoadUninit (← elabTerm idx (some (mkConst ``Nat)))
elab "buf_store" idx:term : tactic => do runBufStore (← elabTerm idx (some (mkConst ``Nat)))
elab "buf_branch" : tactic => do let _ ← runBufTerm? (some ``ProofLib.V4.Term.condBr); evalTactic (← `(tactic| split))
elab "buf_br" : tactic => do if !(← runBufTerm? (some ``ProofLib.V4.Term.br)) then throwError "buf_br: not at `.br`"
elab "buf_ret" : tactic => do if !(← runBufTerm? (some ``ProofLib.V4.Term.ret)) then throwError "buf_ret: not at `.ret`"
elab "funcm_step_blk" : tactic => do if let .error msg ← runFuncMEnter? then throwError "funcm_step_blk: {msg}"
elab "funcm_enter" : tactic => do if let .error msg ← runFuncMEnter? then throwError "funcm_enter: {msg}"
elab "funcm_pure" : tactic => do if !(← runFuncMPure none) then throwError "funcm_pure: no pure/register ops or terminator"
elab "funcm_pure" n:num : tactic => do if !(← runFuncMPure (some n.getNat)) then throwError "funcm_pure: no pure/register ops"
elab "funcm_step" : tactic => runStepsLoop 1 (runFuncMPure none) runFuncMEnter runFuncMEnter? "funcm_step" true
elab "funcm_steps" : tactic => runStepsLoop 64 (runFuncMPure none) runFuncMEnter runFuncMEnter? "funcm_steps" true
elab "funcm_steps" n:num : tactic => runStepsLoop n.getNat (runFuncMPure none) runFuncMEnter runFuncMEnter? "funcm_steps" false
elab "funcm_load" : tactic => runFuncMMem false
elab "funcm_store" : tactic => runFuncMMem true
elab "funcm_branch" : tactic => do let _ ← runFuncMTail? (some ``ProofLib.V4.Term.condBr); evalTactic (← `(tactic| split))
elab "funcm_br" : tactic => do if !(← runFuncMTail? (some ``ProofLib.V4.Term.br)) then throwError "funcm_br: not at `.br`"
elab "funcm_ret" : tactic => do if !(← runFuncMTail? (some ``ProofLib.V4.Term.ret)) then throwError "funcm_ret: not at `.ret`"
private def restoreConcreteGoalsTier1 : TacticM Unit := do
  setGoals <| ← (← getGoals).mapM fun g => g.withContext do
    let target ← instantiateMVars (← g.getType)
    if let some a := matchApp? target ``IpmLogic.Entails 4 then
      let ops ← mkIpmOps a[0]! a[1]!
      if let some fn := ops.entailsFn? then
        let concrete := mkApp2 fn a[2]! a[3]!
        if concrete != target then return ← try g.change concrete catch _ => pure g
    return g

elab "funcm_call" h:term : tactic => do
  let _ ← runFuncMTail?
  evalTactic (← `(tactic| first | refine wpFuncM_call_intro _ _ _ _ _ $h ?_ | apply wpFuncM_progCall_spec $h | apply wpFuncM_progCall_lemma $h | apply wpFuncM_progCall_bupd $h | apply wpFuncM_call_bupd rfl $h | refine wpFuncM_tailCall_intro _ _ _ _ _ $h ?_ | apply wpFuncM_progTailCall_lemma $h))
  restoreConcreteGoalsTier1
elab "funcm_lifted_call" h:term : tactic => do
  let _ ← runFuncMTail?
  evalTactic (← `(tactic| first | refine wpFuncM_liftedCall_1_intro _ _ _ _ _ $h ?_ ?_ | refine wpFuncM_liftedCall_intro _ _ _ _ _ $h ?_ ?_ | refine wpFuncM_liftedCall_1_bupd_intro _ _ _ _ _ $h ?_ ?_ ?_ | refine wpFuncM_liftedCall_bupd_intro _ _ _ _ _ $h ?_ ?_ ?_ | apply wpFuncM_progLiftedCall_1_lemma $h | apply wpFuncM_progLiftedCall_lemma $h))
  restoreConcreteGoalsTier1
elab "sep_pick" t:term : tactic => do runSepPick (← elabTerm t none)

end

end ProofLib.Core.V5
