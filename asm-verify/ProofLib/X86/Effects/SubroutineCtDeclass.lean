/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import SpecsX86.Ct
public import ProofLib.X86.Effects.SubroutineCt
public import ProofLib.X86.Effects.SubroutineCtAlloc
import ProofLib.X86.Core.ModelSyscalls
import ProofLib.X86.Sep.Tactics
meta import Lean

/-!
# x86-64 Constant-Time Declassification Bridge & Reusable Code-Slice Steppers (`ProofLib.X86.Effects.SubroutineCtDeclass`)

- **Layer / Role**: Opt-in untrusted verification infrastructure (`ProofLib:X86`, `Role::Proof`, `0 TCB`).
- **Purpose**:
  1. **Compositional `DeclassReaches` combinators & single-`.branch` adequacy**: lifts site-avoiding
     `SpecsX86.ModelStepReaches` derivations into `SpecsX86.DeclassReaches`, composes Phase-1 /
     `.branch` cut / Phase-2 obligations (`SingleBranchDeclassPhases`), and proves
     `subroutine_ct_declass_single_branch` and `computesCTDeclass_of_single_branch` for
     `SpecsX86.ComputesCTDeclass`.
  2. **Reusable `X86.codeAt` slice steppers**: `codeAt_slice`, `codeAt_extract_slice`,
     `step_pure_ct_ctx`, `step_mem_read_ct_ctx`, `step_mem_write_ptsTo_ct_ctx`, `step_ret_ct`,
     `step_ret_ct_ctx`, and `step_rep_stosb_zero_loop_ct_ctx` (constant-time `rep stosb` buffer
     zeroization under `.classicCt`).
-/

set_option autoImplicit false

namespace X86.Effects

open AsmCore X86 SpecsX86
open scoped SpecsX86

public section

/-! ## 1. Trace-Avoidance & `ModelStepReaches` / `DeclassReaches` Combinators

`traceAvoidsSites` is re-exported from `ProofLib.X86.Effects.SubroutineCtAlloc`. -/

private theorem ctTrace?_nil : AsmCore.ctTrace? ([] : List X86.Effect) = some [] := rfl

private theorem ctTrace?_cons (e : X86.Effect) (es : List X86.Effect) :
    AsmCore.ctTrace? (e :: es) =
      match AsmCore.ctEffect? e, AsmCore.ctTrace? es with
      | some e', some es' => some (e' :: es')
      | _, _ => none := by
  simp only [AsmCore.ctTrace?, List.mapM_cons]
  cases AsmCore.ctEffect? e with
  | none => rfl
  | some e' =>
    cases List.mapM AsmCore.ctEffect? es with
    | none => rfl
    | some es' => rfl

theorem ctTrace?_append_some {tr₁ tr₂ t₁ t₂ : List X86.Effect}
    (h₁ : AsmCore.ctTrace? tr₁ = some t₁) (h₂ : AsmCore.ctTrace? tr₂ = some t₂) :
    AsmCore.ctTrace? (tr₁ ++ tr₂) = some (t₁ ++ t₂) := by
  induction tr₁ generalizing t₁ with
  | nil =>
    rw [ctTrace?_nil] at h₁
    injection h₁ with h₁; subst h₁
    simpa using h₂
  | cons e es ih =>
    rw [ctTrace?_cons] at h₁
    cases he : AsmCore.ctEffect? e with
    | none => rw [he] at h₁; cases h₁
    | some e' =>
      cases hrest : AsmCore.ctTrace? es with
      | none => rw [he, hrest] at h₁; cases h₁
      | some t1' =>
        rw [he, hrest] at h₁
        injection h₁ with h₁; subst h₁
        rw [List.cons_append, ctTrace?_cons, he, ih hrest]
        rfl

theorem ctTrace?_append_of_some {tr₁ tr₂ t : List X86.Effect}
    (h : AsmCore.ctTrace? (tr₁ ++ tr₂) = some t) :
    ∃ t₁ t₂, AsmCore.ctTrace? tr₁ = some t₁ ∧ AsmCore.ctTrace? tr₂ = some t₂ ∧ t = t₁ ++ t₂ := by
  induction tr₁ generalizing t with
  | nil => exact ⟨[], t, rfl, h, rfl⟩
  | cons e es ih =>
    rw [List.cons_append, ctTrace?_cons] at h
    cases he : AsmCore.ctEffect? e with
    | none => rw [he] at h; cases h
    | some e' =>
      cases hrest : AsmCore.ctTrace? (es ++ tr₂) with
      | none => rw [he, hrest] at h; cases h
      | some t' =>
        rw [he, hrest] at h
        injection h with h; subst h
        obtain ⟨t₁', t₂, h1, h2, ht'⟩ := ih hrest
        exact ⟨e' :: t₁', t₂, by rw [ctTrace?_cons, he, h1], h2, by simp [ht']⟩

theorem ctTrace?_mem_pc_of_mem {tr t : List X86.Effect}
    (h : AsmCore.ctTrace? tr = some t) {rip : BitVec 64} (hmem : X86.Effect.pc rip ∈ tr) :
    X86.Effect.pc rip ∈ t := by
  induction tr generalizing t with
  | nil => cases hmem
  | cons e es ih =>
    rw [ctTrace?_cons] at h
    cases he : AsmCore.ctEffect? e with
    | none => rw [he] at h; cases h
    | some e' =>
      cases hrest : AsmCore.ctTrace? es with
      | none => rw [he, hrest] at h; cases h
      | some t' =>
        rw [he, hrest] at h
        injection h with h; subst h
        rcases List.mem_cons.mp hmem with rfl | htail
        · simp [AsmCore.ctEffect?] at he; subst he; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hrest htail)

theorem ctTrace?_append_prefix_cancel {t₁ t₂ t₃ : List X86.Effect}
    (h : t₁ ++ t₂ = t₁ ++ t₃) : t₂ = t₃ :=
  List.append_cancel_left h

theorem stepEffects_classicCt_head_pc (prog : X86.Program) (s s' : X86.State) :
    X86.Effect.pc s.rip ∈ SpecsX86.LeakageModel.classicCt.stepEffects prog s s' := by
  simp only [SpecsX86.LeakageModel.stepEffects, X86.stepEffects]
  cases prog.fetchMem s.mem s.rip <;> exact List.mem_cons_self

theorem ModelStepReaches.mono {model : SpecsX86.LeakageModel} {envM : SpecsX86.EnvModel}
    {oracle : envM.Oracle} {d₁ d₂ : X86.State → List X86.Effect → Prop}
    {s : X86.State} {tr : List X86.Effect}
    (himp : ∀ sf tr', d₁ sf tr' → d₂ sf tr')
    (h : SpecsX86.ModelStepReaches model envM oracle d₁ s tr) :
    SpecsX86.ModelStepReaches model envM oracle d₂ s tr := by
  induction h with
  | here hd => exact .here (himp _ _ hd)
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem DeclassReaches.mono {model : SpecsX86.LeakageModel} {envM : SpecsX86.EnvModel}
    {oracle : envM.Oracle} {entryRsp : BitVec 64} {sites : SpecsX86.CutMap} {splice : Bool}
    {d₁ d₂ : X86.State → List X86.Effect → Prop}
    {leaks : List SpecsX86.Declass} {s : X86.State} {tr : List X86.Effect}
    (himp : ∀ sf tr', d₁ sf tr' → d₂ sf tr')
    (h : SpecsX86.DeclassReaches model envM oracle entryRsp sites splice d₁ leaks s tr) :
    SpecsX86.DeclassReaches model envM oracle entryRsp sites splice d₂ leaks s tr := by
  induction h with
  | here hd => exact .here (himp _ _ hd)
  | stepNormal hrun hno hprog _ ih => exact .stepNormal hrun hno hprog ih
  | stepValue hrun hcut hact hprog _ ih => exact .stepValue hrun hcut hact hprog ih
  | stepBranch hrun hcut hfetch hbr hchk _ ih => exact .stepBranch hrun hcut hfetch hbr hchk ih

private theorem modelStepReaches_exists_tail {prog : X86.Program}
    {done : X86.State → List X86.Effect → Prop} {st : X86.State} {tr0 : List X86.Effect}
    (hr : SpecsX86.ModelStepReaches .classicCt (SpecsX86.EnvModel.ofProgram prog) () done st tr0) :
    ∃ sf tr_tail, done sf (tr0 ++ tr_tail) := by
  induction hr with
  | here hd => exact ⟨_, [], by simpa using hd⟩
  | step _ hpr _ ih' =>
    obtain ⟨s1, hs1⟩ := hpr
    obtain ⟨sf, tr_t, hsf⟩ := ih' s1 hs1
    exact ⟨sf, SpecsX86.LeakageModel.classicCt.stepEffects prog _ s1 ++ tr_t,
      by simpa [SpecsX86.EnvModel.ofProgram, List.append_assoc] using hsf⟩

/-- Lift a `ModelStepReaches` derivation under `.classicCt` and `EnvModel.ofProgram prog` into
    `DeclassReaches ... []` whenever every step's projected suffix avoids `sites`. -/
theorem DeclassReaches.of_modelStepReaches_ctTrace_avoiding
    {prog : X86.Program} {entryRsp : BitVec 64} {sites : SpecsX86.CutMap} {splice : Bool}
    {done : X86.State → List X86.Effect → Prop}
    {s : X86.State} {tr : List X86.Effect} {t_pfx t_suf : List X86.Effect}
    (hct_pfx : AsmCore.ctTrace? tr = some t_pfx)
    (hav : traceAvoidsSites sites t_suf)
    (hdone_ct : ∀ sf tr', done sf tr' → AsmCore.ctTrace? tr' = some (t_pfx ++ t_suf))
    (hreach : SpecsX86.ModelStepReaches .classicCt (SpecsX86.EnvModel.ofProgram prog) () done s tr) :
    SpecsX86.DeclassReaches .classicCt (SpecsX86.EnvModel.ofProgram prog) () entryRsp sites splice
      done [] s tr := by
  induction hreach generalizing t_pfx t_suf with
  | here hd => exact .here hd
  | @step s tr hrun hprog hnext ih =>
    obtain ⟨sWit, hsWit⟩ := hprog
    obtain ⟨sf, tr_tail, hsf⟩ := modelStepReaches_exists_tail (hnext sWit hsWit)
    have hct_full := hdone_ct sf _ hsf
    rw [List.append_assoc] at hct_full
    obtain ⟨t1, t_rest, hct1, hct_rest, hteq⟩ := ctTrace?_append_of_some hct_full
    rw [hct_pfx] at hct1; injection hct1 with ht1; subst ht1
    have ht_rest_eq : t_rest = t_suf := (ctTrace?_append_prefix_cancel hteq).symm
    rw [ht_rest_eq] at hct_rest
    obtain ⟨t_step, t_tail, hct_step, _, hsplit⟩ := ctTrace?_append_of_some hct_rest
    have hpc_in_step : X86.Effect.pc s.rip ∈ t_step :=
      ctTrace?_mem_pc_of_mem hct_step (stepEffects_classicCt_head_pc prog s sWit)
    have hnoCut : sites.lookup s.rip = none :=
      hav s.rip (by rw [hsplit]; exact List.mem_append_left _ hpc_in_step)
    refine .stepNormal hrun hnoCut ⟨sWit, hsWit⟩ fun s' hs' => ?_
    obtain ⟨sf', tr_tail', hsf'⟩ := modelStepReaches_exists_tail (hnext s' hs')
    have hct_full' := hdone_ct sf' _ hsf'
    rw [List.append_assoc] at hct_full'
    obtain ⟨t1', t_rest', hct1', hct_rest', hteq'⟩ := ctTrace?_append_of_some hct_full'
    rw [hct_pfx] at hct1'; injection hct1' with ht1'; subst ht1'
    have ht_rest_eq' : t_rest' = t_suf := (ctTrace?_append_prefix_cancel hteq').symm
    rw [ht_rest_eq'] at hct_rest'
    obtain ⟨t_step', t_tail', hct_step', _, hsplit'⟩ := ctTrace?_append_of_some hct_rest'
    refine ih s' hs' (t_pfx := t_pfx ++ t_step') (t_suf := t_tail')
      (ctTrace?_append_some hct_pfx hct_step')
      (fun rip hmem => hav rip (by rw [hsplit']; exact List.mem_append_right _ hmem))
      (fun sf0 tr0 hd0 => by
        rw [List.append_assoc, ← hsplit']
        exact hdone_ct sf0 tr0 hd0)

/-- Bind a site-avoiding `ModelStepReaches` Phase-1 prefix directly into a Phase-2
    `DeclassReaches` continuation. -/
theorem DeclassReaches.bind_avoiding
    {prog : X86.Program} {entryRsp : BitVec 64} {sites : SpecsX86.CutMap} {splice : Bool}
    {mid done : X86.State → List X86.Effect → Prop}
    {leaks : List SpecsX86.Declass} {s : X86.State} {tr : List X86.Effect}
    {t_pfx t_suf : List X86.Effect}
    (hct_pfx : AsmCore.ctTrace? tr = some t_pfx)
    (hav : traceAvoidsSites sites t_suf)
    (hmid_ct : ∀ s_mid tr_mid, mid s_mid tr_mid → AsmCore.ctTrace? tr_mid = some (t_pfx ++ t_suf))
    (hpre : SpecsX86.ModelStepReaches .classicCt (SpecsX86.EnvModel.ofProgram prog) () mid s tr)
    (hcont : ∀ s_mid tr_mid, mid s_mid tr_mid →
      SpecsX86.DeclassReaches .classicCt (SpecsX86.EnvModel.ofProgram prog) () entryRsp sites
        splice done leaks s_mid tr_mid) :
    SpecsX86.DeclassReaches .classicCt (SpecsX86.EnvModel.ofProgram prog) () entryRsp sites splice
      done leaks s tr := by
  have h1 := DeclassReaches.of_modelStepReaches_ctTrace_avoiding
    (entryRsp := entryRsp) (sites := sites) (splice := splice) hct_pfx hav hmid_ct hpre
  clear hct_pfx hav hmid_ct hpre
  generalize hls : ([] : List SpecsX86.Declass) = ls at h1
  induction h1 with
  | here hd => exact hcont _ _ hd
  | stepNormal hrun hno hprog _ ih => exact .stepNormal hrun hno hprog fun s' hs' => ih s' hs' hls
  | stepValue _ _ _ _ _ _ => cases hls
  | stepBranch _ _ _ _ _ _ _ => cases hls

/-! ## 2. Single-`.branch` Cut Phase Composition (`ComputesCTDeclass`) -/

/-- Uniform postcondition predicate required by `SpecsX86.subroutine_ct_declass_with`. -/
@[expose] def DeclassExitPost (retAddr : BitVec 64) (st : X86.State)
    (outcomePred : X86.State → Prop) (exitEnv : SpecsX86.ExitEnv) (exitStatus : ExecStatus)
    (trace : List X86.Effect) (sf : X86.State) (tr : List X86.Effect) : Prop :=
  outcomePred sf ∧
  sf.status = exitStatus ∧
  (SpecsX86.Returned retAddr st sf →
    SpecsX86.LeakageModel.classicCt.Exit st sf ∧ SpecsX86.ExitEnv.ofState sf = exitEnv) ∧
  AsmCore.ctTrace? tr = some trace

/-- Unified single-pass phase obligations for a single `.branch invert` cut at `cutRip` under
    `SpecsX86.LeakageModel.classicCt` and `EnvModel.ofProgram prog`. -/
@[expose] def SingleBranchDeclassPhases
    {Layout Pub : Type} {Sec : Pub → Type}
    (prog : X86.Program) (abi : SpecsX86.AbiPolicy)
    (codeLoaded : X86.Memory → Prop) (entry_rip : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (spec : SpecsX86.Spec (Layout × Sigma Sec))
    (entryInv : X86.State → Prop)
    (bOf : (p : Pub) → Sec p → Bool)
    (cutRip : BitVec 64) (invert : Bool)
    (CutInv : SpecsX86.CallEnv → Layout → (p : Pub) → Sec p → SpecsX86.SepProp →
      X86.State → X86.State → Prop) : Prop :=
  ∀ (cenv : SpecsX86.CallEnv) (loc : Layout) (p : Pub),
    validLayout cenv.rsp loc p →
    ∃ (t₁ : List X86.Effect),
      traceAvoidsSites [(cutRip, .branch invert)] t₁ ∧
      (∀ (s : Sec p) (R : SpecsX86.SepProp) (st : X86.State),
        SpecsX86.CtEntryOk .classicCt codeLoaded entry_rip entryInv cenv st →
        (st.mem ⊨ (cenv.rsp ↦₆₄ cenv.retAddr) ∗ spec.pre (loc, ⟨p, s⟩) st ∗ R) →
        SpecsX86.ModelStepReaches .classicCt (SpecsX86.EnvModel.ofProgram prog) ()
          (fun st_cut tr₁ =>
            CutInv cenv loc p s R st st_cut ∧
            st_cut.status = .Running ∧ st_cut.rip = cutRip ∧
            (∃ inst insnLen actual nextRip takenTarget,
              prog.fetchMem st_cut.mem cutRip = some (inst, insnLen) ∧
              SpecsX86.condBranchInfo? st_cut inst insnLen = some (actual, nextRip, takenTarget) ∧
              actual = (bOf p s != invert)) ∧
            AsmCore.ctTrace? tr₁ = some t₁)
          st []) ∧
      (∀ (b : Bool), (∃ s : Sec p, bOf p s = b) →
        ∃ (t₂ : List X86.Effect) (exitEnv : SpecsX86.ExitEnv) (exitStatus : ExecStatus),
          traceAvoidsSites [(cutRip, .branch invert)] t₂ ∧
          let taken := b != invert
          let t_cut : List X86.Effect := [.pc cutRip, .branch taken]
          ∀ (s : Sec p) (R : SpecsX86.SepProp) (st st_cut : X86.State) (tr₁ : List X86.Effect)
              (inst : X86.Instr) (insnLen : Nat) (actual : Bool) (nextRip takenTarget : BitVec 64),
            CutInv cenv loc p s R st st_cut →
            st_cut.status = .Running → st_cut.rip = cutRip →
            prog.fetchMem st_cut.mem cutRip = some (inst, insnLen) →
            SpecsX86.condBranchInfo? st_cut inst insnLen = some (actual, nextRip, takenTarget) →
            actual = (bOf p s != invert) →
            AsmCore.ctTrace? tr₁ = some t₁ →
            let st_after := st_cut.setRip (if taken then takenTarget else nextRip)
            SpecsX86.ModelStepReaches .classicCt (SpecsX86.EnvModel.ofProgram prog) ()
              (DeclassExitPost cenv.retAddr st
                (fun sf => SpecsX86.SubroutineStop cenv.retAddr st sf ∧
                  (bOf p s = b → SpecsX86.SubroutineOutcomeWith abi spec cenv.retAddr (loc, ⟨p, s⟩) R st sf))
                exitEnv exitStatus ((t₁ ++ t_cut) ++ t₂))
              st_after (tr₁ ++ t_cut))

/-- Compositional single-`.branch` cut theorem for `SpecsX86.subroutine_ct_declass_with`. -/
theorem subroutine_ct_declass_single_branch
    {Layout Pub : Type} {Sec : Pub → Type}
    {prog : X86.Program} {abi : SpecsX86.AbiPolicy}
    {codeLoaded : X86.Memory → Prop} {entry_rip : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop}
    {spec : SpecsX86.Spec (Layout × Sigma Sec)} {entryInv : X86.State → Prop}
    {bOf : (p : Pub) → Sec p → Bool}
    (cutRip : BitVec 64) (invert : Bool)
    (CutInv : SpecsX86.CallEnv → Layout → (p : Pub) → Sec p → SpecsX86.SepProp →
      X86.State → X86.State → Prop)
    (hphases : SingleBranchDeclassPhases prog abi codeLoaded entry_rip validLayout spec
      entryInv bOf cutRip invert CutInv) :
    SpecsX86.subroutine_ct_declass_with .classicCt (SpecsX86.EnvModel.ofProgram prog) abi
      codeLoaded entry_rip validLayout spec (fun p s => [.bit (bOf p s)]) entryInv := by
  refine ⟨[(cutRip, .branch invert)], fun _ _ cenv _ loc p hvl vs hvs => ?_⟩
  rcases hvs with ⟨sWit, rfl⟩
  obtain ⟨t₁, ht₁_av, hP1, hP2⟩ := hphases cenv loc p hvl
  obtain ⟨t₂, exitEnv, exitStatus, ht₂_av, hP2_all⟩ := hP2 (bOf p sWit) ⟨sWit, rfl⟩
  let taken := bOf p sWit != invert
  let t_cut : List X86.Effect := [.pc cutRip, .branch taken]
  have hct_cut : AsmCore.ctTrace? t_cut = some t_cut := rfl
  refine ⟨(t₁ ++ t_cut) ++ t₂, exitEnv, exitStatus, ?_, ?_⟩
  · intro s R st hleak hOk _ hPre
    have hb : bOf p s = bOf p sWit := by simpa using hleak
    refine DeclassReaches.bind_avoiding (t_pfx := []) (t_suf := t₁) rfl ht₁_av
      (fun _ _ hd => by simpa using hd.2.2.2.2) (hP1 s R st hOk hPre) ?_
    rintro st_cut tr₁ ⟨hCut, hrun, hrip, ⟨inst, insnLen, actual, nextRip, takenTarget, hfetch, hbr, hact⟩, htr₁⟩
    refine .stepBranch (invert := invert) hrun (by simp [SpecsX86.CutMap.lookup, hrip])
      (by rwa [hrip]) hbr (fun _ => hact.trans (by rw [hb])) ?_
    have hreach := hP2_all s R st st_cut tr₁ inst insnLen actual nextRip takenTarget
      hCut hrun hrip hfetch hbr hact htr₁
    have hcut_eq : SpecsX86.forcedBranchEffects .classicCt st_cut taken = t_cut := by
      simp [SpecsX86.forcedBranchEffects, t_cut, taken, hrip]
    dsimp only
    change SpecsX86.DeclassReaches .classicCt (SpecsX86.EnvModel.ofProgram prog) () cenv.rsp
      [(cutRip, .branch invert)] false _ []
      (st_cut.setRip (if taken then takenTarget else nextRip))
      (tr₁ ++ SpecsX86.forcedBranchEffects .classicCt st_cut taken)
    rw [hcut_eq]
    refine DeclassReaches.mono ?_ (DeclassReaches.of_modelStepReaches_ctTrace_avoiding
      (t_pfx := t₁ ++ t_cut) (t_suf := t₂)
      (ctTrace?_append_some htr₁ hct_cut) ht₂_av (fun _ _ hd => hd.2.2.2) hreach)
    intro sf tr ⟨⟨_, hOut⟩, hstat, hexit, htr⟩
    exact ⟨hOut hb, hstat, hexit, htr⟩
  · intro s₀ R₀ st₀ hOk₀ _ hPre₀
    refine DeclassReaches.bind_avoiding (t_pfx := []) (t_suf := t₁) rfl ht₁_av
      (fun _ _ hd => by simpa using hd.2.2.2.2) (hP1 s₀ R₀ st₀ hOk₀ hPre₀) ?_
    rintro st_cut tr₁ ⟨hCut, hrun, hrip, ⟨inst, insnLen, actual, nextRip, takenTarget, hfetch, hbr, hact⟩, htr₁⟩
    refine .stepBranch (invert := invert) hrun (by simp [SpecsX86.CutMap.lookup, hrip])
      (by rwa [hrip]) hbr (fun h => by cases h) ?_
    have hreach := hP2_all s₀ R₀ st₀ st_cut tr₁ inst insnLen actual nextRip takenTarget
      hCut hrun hrip hfetch hbr hact htr₁
    have hcut_eq : SpecsX86.forcedBranchEffects .classicCt st_cut taken = t_cut := by
      simp [SpecsX86.forcedBranchEffects, t_cut, taken, hrip]
    dsimp only
    change SpecsX86.DeclassReaches .classicCt (SpecsX86.EnvModel.ofProgram prog) () cenv.rsp
      [(cutRip, .branch invert)] true _ []
      (st_cut.setRip (if taken then takenTarget else nextRip))
      (tr₁ ++ SpecsX86.forcedBranchEffects .classicCt st_cut taken)
    rw [hcut_eq]
    refine DeclassReaches.mono ?_ (DeclassReaches.of_modelStepReaches_ctTrace_avoiding
      (t_pfx := t₁ ++ t_cut) (t_suf := t₂)
      (ctTrace?_append_some htr₁ hct_cut) ht₂_av (fun _ _ hd => hd.2.2.2) hreach)
    intro sf tr ⟨⟨hStop, _⟩, hstat, hexit, htr⟩
    exact ⟨hStop, hstat, hexit, htr⟩

/-- Top-level `SpecsX86.ComputesCTDeclass` wrapper for a single `.branch` declassification cut. -/
theorem computesCTDeclass_of_single_branch
    {Layout Pub : Type} {Sec Out : Pub → Type}
    {prog : X86.Program} {abi : SpecsX86.AbiPolicy}
    {codeLoaded : X86.Memory → Prop} {entry_rip : BitVec 64}
    {f : (p : Pub) → Sec p → Out p}
    {bOf : (p : Pub) → Sec p → Bool}
    {enc : SpecsX86.FnEncoding Layout Pub Sec Out}
    {entryInv : X86.State → Prop}
    (cutRip : BitVec 64) (invert : Bool)
    (htot : enc.TotalOnSecrets .classicCt (SpecsX86.EnvModel.ofProgram prog) codeLoaded entry_rip entryInv)
    (CutInv : SpecsX86.CallEnv → Layout → (p : Pub) → Sec p → SpecsX86.SepProp →
      X86.State → X86.State → Prop)
    (hphases : SingleBranchDeclassPhases prog abi codeLoaded entry_rip enc.validLayout
      (enc.toSpec f) entryInv bOf cutRip invert CutInv) :
    SpecsX86.ComputesCTDeclass .classicCt (SpecsX86.EnvModel.ofProgram prog) codeLoaded entry_rip
      f (fun p s => [.bit (bOf p s)]) enc abi entryInv :=
  ⟨htot, subroutine_ct_declass_single_branch cutRip invert CutInv hphases⟩

/-! ## 3. Reusable `X86.codeAt` Slicing & Constant-Time Steppers -/

/-- Project a contiguous instruction slice `[off, off + len)` out of `X86.codeAt base code`. -/
theorem codeAt_slice {base : BitVec 64} {code : List (BitVec 8)} (off len : Nat)
    (hbound : code.length ≤ 2 ^ 64) (hle : off + len ≤ code.length) :
    X86.Entails (X86.codeAt base code)
      (X86.codeAt (base + BitVec.ofNat 64 off) ((code.drop off).take len)) := by
  have hsplit : code = code.take off ++ ((code.drop off).take len ++ code.drop (off + len)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have htake_len : (code.take off).length = off := List.length_take_of_le (by omega)
  have h1len : (code.take off).length + ((code.drop off).take len ++ code.drop (off + len)).length ≤ 2 ^ 64 := by
    have := congrArg List.length hsplit
    rw [List.length_append] at this; omega
  have h2len : ((code.drop off).take len).length + (code.drop (off + len)).length ≤ 2 ^ 64 := by
    have := congrArg List.length hsplit
    rw [List.length_append, List.length_append] at this; omega
  have hca : X86.codeAt base code =
      X86.codeAt base (code.take off ++ ((code.drop off).take len ++ code.drop (off + len))) :=
    congrArg (X86.codeAt base) hsplit
  rw [hca, X86.codeAt_append h1len, htake_len, X86.codeAt_append h2len]
  exact X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _)

/-- Duplicate persistent `X86.codeAt base code` while slicing out `[off, off + len)`. -/
theorem codeAt_extract_slice {base : BitVec 64} {code : List (BitVec 8)} (off len : Nat)
    (hbound : code.length ≤ 2 ^ 64) (hle : off + len ≤ code.length) :
    X86.Entails (X86.codeAt base code)
      (X86.sepConj (X86.codeAt base code)
        (X86.codeAt (base + BitVec.ofNat 64 off) ((code.drop off).take len))) :=
  X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _))
    (X86.sepConj_mono (X86.Entails.refl _) (codeAt_slice off len hbound hle))

theorem agreeExcept_readReg64 {uf : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 uf rb1 rb2) (r : Reg64) :
    rb2.readReg64 r = rb1.readReg64 r :=
  (h.1 r (by cases r <;> rfl)).symm

theorem agreeExcept_readReg8 {uf : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 uf rb1 rb2) (r : Reg8) :
    rb2.readReg8 r = rb1.readReg8 r := by
  simp only [X86Regs.readReg8, show rb2.regs.get r.toReg64 = rb1.regs.get r.toReg64 from
    agreeExcept_readReg64 h r.toReg64]

theorem agreeExcept_df {uf : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 uf rb1 rb2) :
    rb2.rflags.df = rb1.rflags.df :=
  h.2.2.1.2.2.2.2.2.2.symm

theorem agreeExcept_mxcsr {uf : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 uf rb1 rb2) :
    rb2.mxcsr = rb1.mxcsr :=
  h.2.2.2.1

theorem agreeExcept_zf {uf : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 uf rb1 rb2) (hzf : uf.zf = false) :
    rb2.rflags.zf = rb1.rflags.zf :=
  (h.2.2.1.2.2.2.1 hzf).symm

section X86CtxSteppers
open scoped _root_.X86.SepNotation

private theorem extractLsb'_append_extractLsb' {w : Nat} (v : BitVec w) (s n m : Nat) :
    v.extractLsb' (s + m) n ++ v.extractLsb' s m = v.extractLsb' s (n + m) := by
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  split
  · rfl
  · congr 1; omega

private theorem append_extractLsb'_64 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  have h1 : v.extractLsb' 56 8 ++ v.extractLsb' 48 8 = v.extractLsb' 48 16 :=
    extractLsb'_append_extractLsb' v 48 8 8
  have h2 : v.extractLsb' 48 16 ++ v.extractLsb' 40 8 = v.extractLsb' 40 24 :=
    extractLsb'_append_extractLsb' v 40 16 8
  have h3 : v.extractLsb' 40 24 ++ v.extractLsb' 32 8 = v.extractLsb' 32 32 :=
    extractLsb'_append_extractLsb' v 32 24 8
  have h4 : v.extractLsb' 32 32 ++ v.extractLsb' 24 8 = v.extractLsb' 24 40 :=
    extractLsb'_append_extractLsb' v 24 32 8
  have h5 : v.extractLsb' 24 40 ++ v.extractLsb' 16 8 = v.extractLsb' 16 48 :=
    extractLsb'_append_extractLsb' v 16 40 8
  have h6 : v.extractLsb' 16 48 ++ v.extractLsb' 8 8 = v.extractLsb' 8 56 :=
    extractLsb'_append_extractLsb' v 8 48 8
  have h7 : v.extractLsb' 8 56 ++ v.extractLsb' 0 8 = v.extractLsb' 0 64 :=
    extractLsb'_append_extractLsb' v 0 56 8
  rw [h1, h2, h3, h4, h5, h6, h7]
  exact BitVec.extractLsb'_eq_self (x := v)

/-- Traced `ret` (`0xC3`) step reading the exclusive return-address slot `X86.retSlot rsp retAddr`. -/
theorem step_ret_ct {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc rsp retAddr : BitVec 64} {rb : X86Regs} {ct : List X86.Effect}
    (hrsp : rb.readReg64 .rsp = rsp) :
    X86.ReachesEff Program.noSyscalls onExit pc
      (X86.codeAt pc [0xC3#8] ∗ X86.regsOwn rb ∗ X86.retSlot rsp retAddr ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct)
      (fun pc' =>
        ⌜pc' = retAddr⌝ ∗ X86.regsOwn (rb.writeReg64 .rsp (rsp + 8#64)) ∗
        X86.retSlot rsp retAddr ∗ X86.ctUnboundedCtx ∗
        X86.ctTraceOwn (ct ++ [.pc pc, .memRead rsp 8])) := by
  have hdec : X86.decode [0xC3#8] = some (.ret 0#16, 1) := by decide +kernel
  have hraw := X86.ReachesEff.step_mem_read_ct
    (prog := Program.noSyscalls) (onExit := onExit)
    (pc := pc) (nextPc := retAddr) (addr := rsp) (bs := [0xC3#8]) (inst := .ret 0#16)
    (rb := rb) (rb' := rb.writeReg64 .rsp (rsp + 8#64)) (q := .full)
    (memBs := AsmCore.leBytes64 retAddr) (ug := 0#16) (uf := RFlagsMask.none)
    (ct := ct) (ctDelta := [.pc pc, .memRead rsp 8])
    rfl (by decide) (by decide) hdec (fun s hRun hRip hRb hCan hBytes => by
      have hsRsp : s.readReg64 .rsp = rsp := by
        have := congrArg (fun r => r.readReg64 .rsp) hRb
        simpa [X86Regs.ofState, X86Regs.readReg64, CpuState.readReg64] using this.trans hrsp
      have hcan8 : s.mem.canRead rsp 8 = true := by simpa [AsmCore.leBytes64] using hCan
      have hread64 : s.mem.read64 rsp = retAddr := by
        have hb : ∀ i (hi : i < 8), s.mem.read8 (rsp + BitVec.ofNat 64 i) =
            (AsmCore.leBytes64 retAddr)[i]'(by simpa [AsmCore.leBytes64] using hi) :=
          fun i hi => hBytes i (by simpa [AsmCore.leBytes64] using hi)
        have h0 := hb 0 (by omega); have h1 := hb 1 (by omega)
        have h2 := hb 2 (by omega); have h3 := hb 3 (by omega)
        have h4 := hb 4 (by omega); have h5 := hb 5 (by omega)
        have h6 := hb 6 (by omega); have h7 := hb 7 (by omega)
        simp only [AsmCore.Mem.read64]
        change s.mem.read8 (rsp + BitVec.ofNat 64 7) ++ s.mem.read8 (rsp + BitVec.ofNat 64 6) ++
          s.mem.read8 (rsp + BitVec.ofNat 64 5) ++ s.mem.read8 (rsp + BitVec.ofNat 64 4) ++
          s.mem.read8 (rsp + BitVec.ofNat 64 3) ++ s.mem.read8 (rsp + BitVec.ofNat 64 2) ++
          s.mem.read8 (rsp + BitVec.ofNat 64 1) ++ s.mem.read8 (rsp + BitVec.ofNat 64 0) = retAddr
        rw [h0, h1, h2, h3, h4, h5, h6, h7]
        simp only [AsmCore.leBytes64, List.getElem_cons_zero, List.getElem_cons_succ]
        exact append_extractLsb'_64 retAddr
      have hrop : X86.readOpSize s.mem .Q64 rsp = some retAddr := by
        simp [X86.readOpSize, hcan8, hread64]
      have hzero : (0#16 : BitVec 16).zeroExtend 64 = 0#64 := rfl
      have hadd0 : rsp + 8#64 + 0#64 = rsp + 8#64 := BitVec.add_zero _
      have hexec : X86.execInstPure (.ret 0#16) [0xC3#8].length s =
          EvalResult.pure ((s.writeReg64 .rsp (rsp + 8#64)).setRip retAddr) := by
        dsimp only [X86.execInstPure, X86.execInstWithSvc]
        simp only [hsRsp, hrop, hzero, hadd0]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hexec]; exact hRun
      · rw [hexec]; rfl
      · subst hRb; rw [hexec]; rfl
      · rw [hexec]; rfl
      · rw [hexec]; rfl
      · rw [hexec]; rfl
      · rw [hexec]; rfl
      · rw [hexec]; rfl
      · rw [hexec]; rfl
      · intro s' _
        unfold X86.instEffects X86.classicCtLeakVals X86.instEffectsBase; dsimp only []
        simp [X86.memReadEff, hsRsp, hcan8, AsmCore.ctTrace?, AsmCore.ctEffect?])
  refine X86.ReachesEff.conseq X86.Entails.rfl hraw fun pc' => ?_
  refine X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono ?_ X86.Entails.rfl)
  refine X86.sepExists_elim fun rbFinal => X86.pure_sepConj_elim_left fun hag => ?_
  rw [X86Regs.agreeExcept_zero_iff.mp hag]
  exact X86.Entails.rfl

/-- Traced `ret` (`0xC3`) step directly inside persistent `X86.codeAt base code`. -/
theorem step_ret_ct_ctx {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {base rsp retAddr : BitVec 64} {code : List (BitVec 8)} {off : Nat}
    {rb : X86Regs} {ct : List X86.Effect} {F : X86.SepProp}
    (hbound : code.length ≤ 2 ^ 64) (hoff : off + 1 ≤ code.length)
    (hslice : (code.drop off).take 1 = [0xC3#8])
    (hrsp : rb.readReg64 .rsp = rsp) :
    X86.ReachesEff Program.noSyscalls onExit (base + BitVec.ofNat 64 off)
      (X86.codeAt base code ∗ X86.regsOwn rb ∗ X86.retSlot rsp retAddr ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F)
      (fun pc' =>
        ⌜pc' = retAddr⌝ ∗ X86.codeAt base code ∗
        X86.regsOwn (rb.writeReg64 .rsp (rsp + 8#64)) ∗ X86.retSlot rsp retAddr ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ [.pc (base + BitVec.ofNat 64 off), .memRead rsp 8]) ∗ F) := by
  have hstep := step_ret_ct (onExit := onExit) (pc := base + BitVec.ofNat 64 off)
    (rsp := rsp) (retAddr := retAddr) (rb := rb) (ct := ct) hrsp
  have hfr := X86.ReachesEff.frame (F := X86.codeAt base code ∗ F) hstep
  refine X86.ReachesEff.conseq ?_ hfr (fun _ => by sep_perm)
  refine X86.Entails.trans
    (X86.sepConj_mono (codeAt_extract_slice off 1 hbound hoff) X86.Entails.rfl) ?_
  rw [hslice]
  sep_perm

/-- Traced pure instruction step inside persistent `X86.codeAt base code`. -/
theorem step_pure_ct_ctx {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {base nextPc : BitVec 64} {code : List (BitVec 8)} {off len : Nat}
    {inst : X86.Instr} {rb rb' : X86Regs} {uf : RFlagsMask} {ct ctDelta : List X86.Effect}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hbound : code.length ≤ 2 ^ 64) (hoff : off + len ≤ code.length)
    (hpos : 1 ≤ len) (hle15 : len ≤ 15)
    (hdec : X86.decode ((code.drop off).take len) = some (inst, len))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = base + BitVec.ofNat 64 off → X86Regs.ofState s = rb →
      let res := X86.execInstPure inst len s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      res.state.mem = s.mem ∧ res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = uf ∧
      ∀ s', res.Agrees s' →
        AsmCore.ctTrace? (.pc (base + BitVec.ofNat 64 off) :: X86.instEffects s s' inst len) =
          some ctDelta)
    (hcont : ∀ rbFinal : X86Regs, X86Regs.agreeExcept 0#16 uf rb' rbFinal →
      X86.ReachesEff Program.noSyscalls onExit nextPc
        (X86.codeAt base code ∗ X86.regsOwn rbFinal ∗
          X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ ctDelta) ∗ F)
        post)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    X86.ReachesEff Program.noSyscalls onExit (base + BitVec.ofNat 64 off)
      (X86.codeAt base code ∗ X86.regsOwn rb ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F)
      post := by
  have hlen : ((code.drop off).take len).length = len := by
    simp only [List.length_take, List.length_drop]; omega
  have hstep := X86.ReachesEff.step_pure_ct
    (prog := Program.noSyscalls) (onExit := onExit)
    (pc := base + BitVec.ofNat 64 off) (nextPc := nextPc)
    (bs := (code.drop off).take len) (inst := inst)
    (rb := rb) (rb' := rb') (ug := 0#16) (uf := uf) (ct := ct) (ctDelta := ctDelta)
    rfl (by omega) (by omega) (by rw [hlen]; exact hdec) (by rw [hlen]; exact heval) hdet hnoHi32
  have hfr := X86.ReachesEff.frame (F := X86.codeAt base code ∗ F) hstep
  refine X86.ReachesEff.trans (X86.ReachesEff.mono_pre ?_ hfr) fun pc' => ?_
  · refine X86.Entails.trans
      (X86.sepConj_mono (codeAt_extract_slice off len hbound hoff) X86.Entails.rfl) ?_
    sep_perm
  · refine X86.ReachesEff.mono_pre (by sep_perm :
      ((⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 uf rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ ctDelta)) ∗
        (X86.codeAt base code ∗ F)) ⊢
      (⌜pc' = nextPc⌝ ∗
        (((∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 uf rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
          X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ ctDelta)) ∗
          (X86.codeAt base code ∗ F)))) ?_
    refine X86.ReachesEff.pure_left fun hpc => ?_
    subst hpc
    have hperm2 : X86.Entails
      (((∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 uf rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ ctDelta)) ∗
        (X86.codeAt base code ∗ F))
      ((∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 uf rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
        (X86.codeAt base code ∗
          X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ ctDelta) ∗ F)) := by sep_perm
    refine X86.ReachesEff.mono_pre hperm2 ?_
    rw [X86.sepExists_sepConj_left]
    refine X86.ReachesEff.exists_left fun rbFinal => ?_
    refine X86.ReachesEff.mono_pre (by sep_perm) ?_
    refine X86.ReachesEff.pure_left fun hag => ?_
    exact X86.ReachesEff.mono_pre (by sep_perm) (hcont rbFinal hag)

/-- Traced memory-read instruction step inside persistent `X86.codeAt base code`. -/
theorem step_mem_read_ct_ctx {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {base nextPc addr : BitVec 64} {code : List (BitVec 8)} {off len : Nat}
    {inst : X86.Instr} {rb rb' : X86Regs} {q : AtomSep.Dfrac} {memBs : List (BitVec 8)}
    {uf : RFlagsMask} {ct ctDelta : List X86.Effect}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hbound : code.length ≤ 2 ^ 64) (hoff : off + len ≤ code.length)
    (hpos : 1 ≤ len) (hle15 : len ≤ 15)
    (hdec : X86.decode ((code.drop off).take len) = some (inst, len))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = base + BitVec.ofNat 64 off → X86Regs.ofState s = rb →
      s.mem.canRead addr memBs.length = true →
      (∀ i (hi : i < memBs.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) →
      let res := X86.execInstPure inst len s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      res.state.mem = s.mem ∧ res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = uf ∧
      ∀ s', res.Agrees s' →
        AsmCore.ctTrace? (.pc (base + BitVec.ofNat 64 off) :: X86.instEffects s s' inst len) =
          some ctDelta)
    (hcont : ∀ rbFinal : X86Regs, X86Regs.agreeExcept 0#16 uf rb' rbFinal →
      X86.ReachesEff Program.noSyscalls onExit nextPc
        (X86.codeAt base code ∗ X86.regsOwn rbFinal ∗ X86.ptsTo addr q memBs ∗
          X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ ctDelta) ∗ F)
        post)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : X86.isLdmxcsr inst = false := by rfl) :
    X86.ReachesEff Program.noSyscalls onExit (base + BitVec.ofNat 64 off)
      (X86.codeAt base code ∗ X86.regsOwn rb ∗ X86.ptsTo addr q memBs ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F)
      post := by
  have hlen : ((code.drop off).take len).length = len := by
    simp only [List.length_take, List.length_drop]; omega
  have hstep := X86.ReachesEff.step_mem_read_ct
    (prog := Program.noSyscalls) (onExit := onExit)
    (pc := base + BitVec.ofNat 64 off) (nextPc := nextPc) (addr := addr)
    (bs := (code.drop off).take len) (inst := inst)
    (rb := rb) (rb' := rb') (q := q) (memBs := memBs) (ug := 0#16) (uf := uf)
    (ct := ct) (ctDelta := ctDelta)
    rfl (by omega) (by omega) (by rw [hlen]; exact hdec) (by rw [hlen]; exact heval) hdet hnoHi32 hnoLdmxcsr
  have hfr := X86.ReachesEff.frame (F := X86.codeAt base code ∗ F) hstep
  refine X86.ReachesEff.trans (X86.ReachesEff.mono_pre ?_ hfr) fun pc' => ?_
  · refine X86.Entails.trans
      (X86.sepConj_mono (codeAt_extract_slice off len hbound hoff) X86.Entails.rfl) ?_
    sep_perm
  · refine X86.ReachesEff.mono_pre (by sep_perm :
      ((⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 uf rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
        X86.ptsTo addr q memBs ∗ X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ ctDelta)) ∗
        (X86.codeAt base code ∗ F)) ⊢
      (⌜pc' = nextPc⌝ ∗
        (((∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 uf rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
          X86.ptsTo addr q memBs ∗ X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ ctDelta)) ∗
          (X86.codeAt base code ∗ F)))) ?_
    refine X86.ReachesEff.pure_left fun hpc => ?_
    subst hpc
    have hperm2 : X86.Entails
      (((∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 uf rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
        X86.ptsTo addr q memBs ∗ X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ ctDelta)) ∗
        (X86.codeAt base code ∗ F))
      ((∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 uf rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
        (X86.codeAt base code ∗ X86.ptsTo addr q memBs ∗
          X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ ctDelta) ∗ F)) := by sep_perm
    refine X86.ReachesEff.mono_pre hperm2 ?_
    rw [X86.sepExists_sepConj_left]
    refine X86.ReachesEff.exists_left fun rbFinal => ?_
    refine X86.ReachesEff.mono_pre (by sep_perm) ?_
    refine X86.ReachesEff.pure_left fun hag => ?_
    exact X86.ReachesEff.mono_pre (by sep_perm) (hcont rbFinal hag)

/-- Traced memory-write instruction step onto `X86.ptsTo addr .full oldBs` inside persistent
    `X86.codeAt base code`. -/
theorem step_mem_write_ptsTo_ct_ctx {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {base nextPc addr : BitVec 64} {code : List (BitVec 8)} {off len : Nat}
    {inst : X86.Instr} {rb rb' : X86Regs} {oldBs newBs : List (BitVec 8)}
    {uf : RFlagsMask} {ct ctDelta : List X86.Effect}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hbound : code.length ≤ 2 ^ 64) (hoff : off + len ≤ code.length)
    (hpos : 1 ≤ len) (hle15 : len ≤ 15)
    (hdec : X86.decode ((code.drop off).take len) = some (inst, len))
    (hlenEq : newBs.length = oldBs.length) (hnewFit : newBs.length ≤ 2 ^ 64)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = base + BitVec.ofNat 64 off → X86Regs.ofState s = rb →
      s.mem.canWrite addr newBs.length = true →
      s.mem.canRead addr oldBs.length = true →
      (∀ i (hi : i < oldBs.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = oldBs[i]'hi) →
      let res := X86.execInstPure inst len s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      res.state.mem = s.mem.writeBytes addr newBs ∧ res.state.fsBase = s.fsBase ∧
      res.state.gsBase = s.gsBase ∧ res.state.os = s.os ∧
      res.undefGpr = 0#16 ∧ res.undefFlags = uf ∧
      ∀ s', res.Agrees s' →
        AsmCore.ctTrace? (.pc (base + BitVec.ofNat 64 off) :: X86.instEffects s s' inst len) =
          some ctDelta)
    (hcont : ∀ rbFinal : X86Regs, X86Regs.agreeExcept 0#16 uf rb' rbFinal →
      X86.ReachesEff Program.noSyscalls onExit nextPc
        (X86.codeAt base code ∗ X86.regsOwn rbFinal ∗ X86.ptsTo addr .full newBs ∗
          X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ ctDelta) ∗ F)
        post)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : X86.isLdmxcsr inst = false := by rfl) :
    X86.ReachesEff Program.noSyscalls onExit (base + BitVec.ofNat 64 off)
      (X86.codeAt base code ∗ X86.regsOwn rb ∗ X86.ptsTo addr .full oldBs ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F)
      post := by
  have hlen : ((code.drop off).take len).length = len := by
    simp only [List.length_take, List.length_drop]; omega
  have hstep := X86.ReachesEff.step_mem_write_ptsTo_ct
    (prog := Program.noSyscalls) (onExit := onExit)
    (pc := base + BitVec.ofNat 64 off) (nextPc := nextPc) (addr := addr)
    (bs := (code.drop off).take len) (inst := inst)
    (rb := rb) (rb' := rb') (bsOld := oldBs) (bsNew := newBs) (ug := 0#16) (uf := uf)
    (ct := ct) (ctDelta := ctDelta)
    rfl (by omega) (by omega) (by rw [hlen]; exact hdec) hlenEq
    (fun s hRun hRip hRb hCw hCr hBytes => by
      rw [hlen]
      obtain ⟨h1, h2, h3, hmem, h5, h6, h7, h8, h9, h10⟩ := heval s hRun hRip hRb hCw hCr hBytes
      refine ⟨h1, h2, h3,
        fun a => hmem ▸ AtomSep.LinuxMem.writeBytes_perm s.mem addr newBs a,
        fun a => hmem ▸ AtomSep.LinuxMem.writeBytes_anon s.mem addr newBs a,
        fun i hi => hmem ▸ AtomSep.LinuxMem.writeBytes_in s.mem addr newBs hnewFit i hi,
        fun a hout => hmem ▸ AtomSep.LinuxMem.writeBytes_cells_out s.mem addr newBs hnewFit hout,
        h5, h6, h7, h8, h9, h10⟩) hdet hnoHi32 hnoLdmxcsr
  have hfr := X86.ReachesEff.frame (F := X86.codeAt base code ∗ F) hstep
  refine X86.ReachesEff.trans (X86.ReachesEff.mono_pre ?_ hfr) fun pc' => ?_
  · refine X86.Entails.trans
      (X86.sepConj_mono (codeAt_extract_slice off len hbound hoff) X86.Entails.rfl) ?_
    sep_perm
  · refine X86.ReachesEff.mono_pre (by sep_perm :
      ((⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 uf rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
        X86.ptsTo addr .full newBs ∗ X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ ctDelta)) ∗
        (X86.codeAt base code ∗ F)) ⊢
      (⌜pc' = nextPc⌝ ∗
        (((∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 uf rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
          X86.ptsTo addr .full newBs ∗ X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ ctDelta)) ∗
          (X86.codeAt base code ∗ F)))) ?_
    refine X86.ReachesEff.pure_left fun hpc => ?_
    subst hpc
    have hperm2 : X86.Entails
      (((∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 uf rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
        X86.ptsTo addr .full newBs ∗ X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ ctDelta)) ∗
        (X86.codeAt base code ∗ F))
      ((∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 uf rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
        (X86.codeAt base code ∗ X86.ptsTo addr .full newBs ∗
          X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ ctDelta) ∗ F)) := by sep_perm
    refine X86.ReachesEff.mono_pre hperm2 ?_
    rw [X86.sepExists_sepConj_left]
    refine X86.ReachesEff.exists_left fun rbFinal => ?_
    refine X86.ReachesEff.mono_pre (by sep_perm) ?_
    refine X86.ReachesEff.pure_left fun hag => ?_
    exact X86.ReachesEff.mono_pre (by sep_perm) (hcont rbFinal hag)

/-- Exact public `.classicCt` effect trace emitted by `rep stosb` (`F3 AA`) zeroizing `n` bytes
    starting at `dst` with `al = 0#8` and `DF = false` (for `n > 0`). -/
@[expose] def repStosbZeroTrace (pc dst : BitVec 64) : Nat → List X86.Effect
  | 0 => []
  | n + 1 =>
    [.pc pc, .memWrite dst 1, .nonDit [BitVec.ofNat 64 (n + 1), 0#64, 0#64]] ++
      repStosbZeroTrace pc (dst + 1#64) n

/-- Traced `rep stosb` (`F3 AA`) zeroization loop over a non-empty buffer `oldBs` (`n ≥ 1`),
    overwriting `oldBs` with `List.replicate oldBs.length 0#8` while emitting the strictly public
    operand-level `.nonDit [rem, 0, 0]` trace `repStosbZeroTrace`. -/
theorem step_rep_stosb_zero_loop_ct_ctx
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {base : BitVec 64} {code : List (BitVec 8)} {off : Nat}
    (hbound : code.length ≤ 2 ^ 64) (hoff : off + 2 ≤ code.length)
    (hslice : (code.drop off).take 2 = [0xF3#8, 0xAA#8])
    (dst : BitVec 64) (oldBs : List (BitVec 8))
    (hne : 0 < oldBs.length) (hfit : oldBs.length < 2 ^ 64)
    (rb : X86Regs) (ct : List X86.Effect) (F : X86.SepProp)
    (hal : rb.readReg8 .al = 0#8)
    (hrdi : rb.readReg64 .rdi = dst)
    (hrcx : rb.readReg64 .rcx = BitVec.ofNat 64 oldBs.length)
    (hdf : rb.rflags.df = false) :
    X86.ReachesEff Program.noSyscalls onExit (base + BitVec.ofNat 64 off)
      (X86.codeAt base code ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full oldBs ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F)
      (fun pc' =>
        ⌜pc' = base + BitVec.ofNat 64 (off + 2)⌝ ∗
        X86.codeAt base code ∗
        X86.regsOwn ((rb.writeReg64 .rdi (dst + BitVec.ofNat 64 oldBs.length)).writeReg64 .rcx 0#64) ∗
        X86.ptsTo dst .full (List.replicate oldBs.length 0#8) ∗
        X86.ctUnboundedCtx ∗
        X86.ctTraceOwn (ct ++ repStosbZeroTrace (base + BitVec.ofNat 64 off) dst oldBs.length) ∗ F) := by
  have hdec : X86.decode ((code.drop off).take 2) = some (.stos .B8 .rep, 2) := by
    rw [hslice]; decide +kernel
  induction oldBs generalizing dst rb ct F with
  | nil => simp at hne
  | cons b rest ih =>
    have hlen_cons : (b :: rest).length = rest.length + 1 := rfl
    have hsplit_pts : X86.ptsTo dst .full (b :: rest) =
        (X86.ptsTo dst .full [b] ∗ X86.ptsTo (dst + 1#64) .full rest) := by
      have h1 : (b :: rest) = [b] ++ rest := rfl
      rw [h1, X86.ptsTo_append (by simp at hfit ⊢; omega)]
      simp
    have hrcx_ne0 : BitVec.ofNat 64 (rest.length + 1) ≠ 0#64 := by
      intro heq
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa [hlen_cons] using hfit)] at this
      simp at this
    have hsub1 : BitVec.ofNat 64 (rest.length + 1) - 1#64 = BitVec.ofNat 64 rest.length := by
      rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
    cases rest with
    | nil =>
      have hpc2 : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 2 =
          base + BitVec.ofNat 64 (off + 2) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      refine step_mem_write_ptsTo_ct_ctx hbound hoff (by decide) (by decide) hdec rfl (by decide)
        (nextPc := base + BitVec.ofNat 64 (off + 2))
        (rb' := (rb.writeReg64 .rdi (dst + 1#64)).writeReg64 .rcx 0#64)
        (newBs := [0#8]) (uf := RFlagsMask.none)
        (ctDelta := [.pc (base + BitVec.ofNat 64 off), .memWrite dst 1,
          .nonDit [1#64, 0#64, 0#64]])
        (fun s hRun hRip hRb hCan _ _ => by
          have hsRdi : s.readReg64 .rdi = dst := by
            have := congrArg (fun r => r.readReg64 .rdi) hRb
            simpa [X86Regs.ofState, X86Regs.readReg64, CpuState.readReg64] using this.trans hrdi
          have hsRcx : s.readReg64 .rcx = 1#64 := by
            have := congrArg (fun r => r.readReg64 .rcx) hRb
            simpa [X86Regs.ofState, X86Regs.readReg64, CpuState.readReg64] using this.trans hrcx
          have hsAl : s.readRegSize .B8 .rax = 0#64 := by
            have h1 : s.regs.get .rax = rb.regs.get .rax := by
              have := congrArg (fun r => r.readReg64 .rax) hRb
              simpa [X86Regs.ofState, X86Regs.readReg64, CpuState.readReg64] using this
            have h2 : (rb.regs.get .rax).extractLsb' 0 8 = 0#8 := by
              simpa [X86Regs.readReg8, Reg8.toReg64, Reg8.isHigh] using hal
            simp only [CpuState.readRegSize, CpuState.readReg8, Reg8.lowOfReg64, Reg8.toReg64,
              Reg8.isHigh, Bool.false_eq_true, ↓reduceIte, h1, h2]
            rfl
          have hsDf : s.rflags.df = false := by
            have := congrArg (fun r => r.rflags.df) hRb
            simpa [X86Regs.ofState] using this.trans hdf
          have hcan1 : s.mem.canWrite dst 1 = true := hCan
          have hwop : X86.writeOpSize s.mem .B8 dst 0#64 = some (s.mem.write8 dst 0#8) := by
            simp [X86.writeOpSize, hcan1]
          have hwb : s.mem.writeBytes dst [0#8] = s.mem.write8 dst 0#8 := by
            simp [AsmCore.Mem.writeBytes]
          have hrep : (RepPrefix.rep != RepPrefix.none) = true := rfl
          have hrcx_aft : ((s.setMem (s.mem.write8 dst 0#8)).writeReg64 .rdi (dst + 1#64)).readReg64 .rcx = 1#64 := by
            simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setMem, RegFile.get, RegFile.set] using hsRcx
          have hexec : X86.execInstPure (.stos .B8 .rep) 2 s =
              EvalResult.pure
                ((((s.setMem (s.mem.write8 dst 0#8)).writeReg64 .rdi (dst + 1#64)).writeReg64 .rcx 0#64).setRip
                  (base + BitVec.ofNat 64 (off + 2))) := by
            (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [hrep, hsRcx, hsRdi, hsAl, hsDf, hwop,
              X86.stringStepDelta, hrcx_aft, hRip, hpc2])
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
          · rw [hexec]; exact hRun
          · rw [hexec]; rfl
          · rw [hexec]; subst hRb; rfl
          · rw [hexec]; exact hwb.symm
          · rw [hexec]; rfl
          · rw [hexec]; rfl
          · rw [hexec]; rfl
          · rw [hexec]; rfl
          · rw [hexec]; rfl
          · unfold X86.instEffects X86.classicCtLeakVals X86.instEffectsBase; dsimp only []
            simp [X86.memWriteEff, X86.dfBit, hrep, hsRcx, hsRdi, hsAl, hsDf, hcan1,
              AsmCore.ctTrace?, AsmCore.ctEffect?])
        fun rbFinal hag => by
          rw [X86Regs.agreeExcept_zero_iff.mp hag]
          have htr_eq : repStosbZeroTrace (base + BitVec.ofNat 64 off) dst 1 =
              [.pc (base + BitVec.ofNat 64 off), .memWrite dst 1, .nonDit [1#64, 0#64, 0#64]] := by
            simp [repStosbZeroTrace]
          simp only [List.length_singleton, htr_eq]
          refine X86.ReachesEff.conseq X86.Entails.rfl (X86.ReachesEff.refl _ _ _ _) fun pc' => ?_
          refine X86.pure_sepConj_elim_left fun hpc' => X86.pure_sepConj_intro_left hpc' ?_
          sep_perm
    | cons b2 rest2 =>
      let tail := b2 :: rest2
      have hrem_ne0 : BitVec.ofNat 64 tail.length ≠ 0#64 := by
        intro heq
        have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp [tail] at hfit ⊢; omega)] at this
        simp [tail] at this
      have hrem_beq : (BitVec.ofNat 64 tail.length == 0#64) = false :=
        beq_false_of_ne hrem_ne0
      have hrcx_beq : (BitVec.ofNat 64 (tail.length + 1) == 0#64) = false :=
        beq_false_of_ne hrcx_ne0
      rw [hsplit_pts]
      refine X86.ReachesEff.mono_pre (by sep_perm :
        (X86.codeAt base code ∗ X86.regsOwn rb ∗
          (X86.ptsTo dst .full [b] ∗ X86.ptsTo (dst + 1#64) .full tail) ∗
          X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F) ⊢
        (X86.codeAt base code ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full [b] ∗
          X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗
          (X86.ptsTo (dst + 1#64) .full tail ∗ F))) ?_
      refine step_mem_write_ptsTo_ct_ctx hbound hoff (by decide) (by decide) hdec rfl (by decide)
        (nextPc := base + BitVec.ofNat 64 off)
        (rb' := (rb.writeReg64 .rdi (dst + 1#64)).writeReg64 .rcx (BitVec.ofNat 64 tail.length))
        (newBs := [0#8]) (uf := RFlagsMask.none)
        (ctDelta := [.pc (base + BitVec.ofNat 64 off), .memWrite dst 1,
          .nonDit [BitVec.ofNat 64 (tail.length + 1), 0#64, 0#64]])
        (fun s hRun hRip hRb hCan _ _ => by
          have hsRdi : s.readReg64 .rdi = dst := by
            have := congrArg (fun r => r.readReg64 .rdi) hRb
            simpa [X86Regs.ofState, X86Regs.readReg64, CpuState.readReg64] using this.trans hrdi
          have hsRcx : s.readReg64 .rcx = BitVec.ofNat 64 (tail.length + 1) := by
            have := congrArg (fun r => r.readReg64 .rcx) hRb
            simpa [X86Regs.ofState, X86Regs.readReg64, CpuState.readReg64, tail] using this.trans hrcx
          have hsAl : s.readRegSize .B8 .rax = 0#64 := by
            have h1 : s.regs.get .rax = rb.regs.get .rax := by
              have := congrArg (fun r => r.readReg64 .rax) hRb
              simpa [X86Regs.ofState, X86Regs.readReg64, CpuState.readReg64] using this
            have h2 : (rb.regs.get .rax).extractLsb' 0 8 = 0#8 := by
              simpa [X86Regs.readReg8, Reg8.toReg64, Reg8.isHigh] using hal
            simp only [CpuState.readRegSize, CpuState.readReg8, Reg8.lowOfReg64, Reg8.toReg64,
              Reg8.isHigh, Bool.false_eq_true, ↓reduceIte, h1, h2]
            rfl
          have hsDf : s.rflags.df = false := by
            have := congrArg (fun r => r.rflags.df) hRb
            simpa [X86Regs.ofState] using this.trans hdf
          have hcan1 : s.mem.canWrite dst 1 = true := hCan
          have hwop : X86.writeOpSize s.mem .B8 dst 0#64 = some (s.mem.write8 dst 0#8) := by
            simp [X86.writeOpSize, hcan1]
          have hwb : s.mem.writeBytes dst [0#8] = s.mem.write8 dst 0#8 := by
            simp [AsmCore.Mem.writeBytes]
          have hsub1_t : BitVec.ofNat 64 (tail.length + 1) - 1#64 = BitVec.ofNat 64 tail.length := hsub1
          have hrcx_ne0_t : BitVec.ofNat 64 (tail.length + 1) ≠ 0#64 := hrcx_ne0
          have hrep : (RepPrefix.rep != RepPrefix.none) = true := rfl
          have hrcx_aft : ((s.setMem (s.mem.write8 dst 0#8)).writeReg64 .rdi (dst + 1#64)).readReg64 .rcx =
              BitVec.ofNat 64 (tail.length + 1) := by
            simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setMem, RegFile.get, RegFile.set] using hsRcx
          have hexec : X86.execInstPure (.stos .B8 .rep) 2 s =
              EvalResult.pure
                (((s.setMem (s.mem.write8 dst 0#8)).writeReg64 .rdi (dst + 1#64)).writeReg64 .rcx
                  (BitVec.ofNat 64 tail.length)) := by
            (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [hrep, hsRcx, hrcx_beq, hsRdi, hsAl,
              hsDf, hwop, X86.stringStepDelta, hrcx_aft, hsub1_t, hrem_beq, Bool.false_eq_true,
              ↓reduceIte])
            simp [CpuState.setRip, CpuState.writeReg64, CpuState.setMem]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
          · rw [hexec]; exact hRun
          · rw [hexec]; exact hRip
          · rw [hexec]; subst hRb; rfl
          · rw [hexec]; exact hwb.symm
          · rw [hexec]; rfl
          · rw [hexec]; rfl
          · rw [hexec]; rfl
          · rw [hexec]; rfl
          · rw [hexec]; rfl
          · unfold X86.instEffects X86.classicCtLeakVals X86.instEffectsBase; dsimp only []
            simp [X86.memWriteEff, X86.dfBit, hrep, hsRcx, hsRdi, hsAl, hsDf, hcan1, hrcx_ne0_t,
              AsmCore.ctTrace?, AsmCore.ctEffect?])
        fun rbFinal hag => by
          rw [X86Regs.agreeExcept_zero_iff.mp hag]
          let rb1 := (rb.writeReg64 .rdi (dst + 1#64)).writeReg64 .rcx (BitVec.ofNat 64 tail.length)
          have hih := ih (dst + 1#64) (by simp) (by simp at hfit ⊢; omega)
            rb1 (ct ++ [.pc (base + BitVec.ofNat 64 off), .memWrite dst 1,
              .nonDit [BitVec.ofNat 64 (tail.length + 1), 0#64, 0#64]])
            (X86.ptsTo dst .full [0#8] ∗ F)
            (by simpa [rb1, X86Regs.readReg8, X86Regs.writeReg64, Reg8.toReg64, Reg8.isHigh,
              RegFile.get, RegFile.set] using hal)
            (by simp [rb1, X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set])
            (by simp [rb1, tail, X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set])
            (by simpa [rb1, X86Regs.writeReg64] using hdf)
          refine X86.ReachesEff.conseq (by sep_perm) hih fun pc' => ?_
          refine X86.pure_sepConj_elim_left fun hpc' => X86.pure_sepConj_intro_left hpc' ?_
          have hrdi_eq : dst + 1#64 + BitVec.ofNat 64 tail.length =
              dst + BitVec.ofNat 64 (b :: tail).length := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            congr 1; simp [tail, Nat.add_comm]
          have hrb_eq :
              ((rb1.writeReg64 .rdi (dst + 1#64 + BitVec.ofNat 64 tail.length)).writeReg64 .rcx 0#64) =
              ((rb.writeReg64 .rdi (dst + BitVec.ofNat 64 (b :: tail).length)).writeReg64 .rcx 0#64) := by
            rw [hrdi_eq]
            cases rb with
            | mk regs xmms rflags mxcsr =>
              simp only [rb1, X86Regs.writeReg64, X86Regs.mk.injEq, and_true]
              cases regs; rfl
          have hpts_join : (X86.ptsTo dst .full [0#8] ∗
              X86.ptsTo (dst + 1#64) .full (List.replicate tail.length 0#8)) =
              X86.ptsTo dst .full (List.replicate (b :: tail).length 0#8) := by
            have h1 : List.replicate (b :: tail).length 0#8 =
                [0#8] ++ List.replicate tail.length 0#8 := rfl
            rw [h1, X86.ptsTo_append (by simp [tail] at hfit ⊢; omega)]
            simp
          have htr_join :
              ct ++ [.pc (base + BitVec.ofNat 64 off), .memWrite dst 1,
                .nonDit [BitVec.ofNat 64 (tail.length + 1), 0#64, 0#64]] ++
                repStosbZeroTrace (base + BitVec.ofNat 64 off) (dst + 1#64) tail.length =
              ct ++ repStosbZeroTrace (base + BitVec.ofNat 64 off) dst (b :: tail).length := by
            rw [List.append_assoc]
            rfl
          rw [hrb_eq, htr_join, ← hpts_join]
          sep_perm

/-- Traced `nop` instruction step (any 1..15 byte encoding decoded as `Instr.nop`) inside
    persistent `X86.codeAt base code`. -/
theorem step_nop_ct_ctx {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {base : BitVec 64} {code : List (BitVec 8)} {off len : Nat}
    {rb : X86Regs} {ct : List X86.Effect}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hbound : code.length ≤ 2 ^ 64) (hoff : off + len ≤ code.length)
    (hpos : 1 ≤ len) (hle15 : len ≤ 15)
    (hdec : X86.decode ((code.drop off).take len) = some (.nop, len))
    (hcont : X86.ReachesEff Program.noSyscalls onExit (base + BitVec.ofNat 64 (off + len))
      (X86.codeAt base code ∗ X86.regsOwn rb ∗ X86.ctUnboundedCtx ∗
        X86.ctTraceOwn (ct ++ [.pc (base + BitVec.ofNat 64 off)]) ∗ F)
      post) :
    X86.ReachesEff Program.noSyscalls onExit (base + BitVec.ofNat 64 off)
      (X86.codeAt base code ∗ X86.regsOwn rb ∗ X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F)
      post := by
  have hpc : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 len =
      base + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine step_pure_ct_ctx hbound hoff hpos hle15 hdec
    (nextPc := base + BitVec.ofNat 64 (off + len)) (rb' := rb) (uf := RFlagsMask.none)
    (ctDelta := [.pc (base + BitVec.ofNat 64 off)])
    (fun s hRun hRip hRb => by
      refine ⟨by (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [EvalResult.pure, CpuState.setRip, hRun]),
        by (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [EvalResult.pure, CpuState.setRip, hRip, hpc]),
        by subst hRb; rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun _ _ => ?_⟩
      unfold X86.instEffects X86.classicCtLeakVals X86.instEffectsBase; dsimp only []
      simp [AsmCore.ctTrace?, AsmCore.ctEffect?])
    (fun rbFinal hag => by
      rw [X86Regs.agreeExcept_zero_iff.mp hag]
      exact hcont)

end X86CtxSteppers

/-! ## 4. Two-Phase `X86.ReachesEff` Single-Branch Declassification Adequacy (`.noSyscalls`) -/

/-- Memory metadata & frozen-byte equivalence preserved by every non-syscall x86-64 step. -/
@[expose] def MemMetaEq (m1 m2 : X86.Memory) : Prop :=
  (∀ a, m2.perm a = m1.perm a) ∧ (∀ a, (m1.perm a).frozen = true → m2.cells a = m1.cells a)

theorem MemMetaEq.refl (m : X86.Memory) : MemMetaEq m m :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem MemMetaEq.trans {m1 m2 m3 : X86.Memory} (h12 : MemMetaEq m1 m2) (h23 : MemMetaEq m2 m3) :
    MemMetaEq m1 m3 :=
  ⟨fun a => (h23.1 a).trans (h12.1 a),
   fun a hf => (h23.2 a (by rwa [h12.1 a])).trans (h12.2 a hf)⟩

theorem MemMetaEq.codeBytesLoaded {base : BitVec 64} {code : List (BitVec 8)}
    {m1 m2 : X86.Memory} (hcode : SpecsX86.CodeBytesLoaded base code m1)
    (hm : MemMetaEq m1 m2) : SpecsX86.CodeBytesLoaded base code m2 := fun i hi => by
  have h := hcode i hi
  have hc : m2.cells (base + BitVec.ofNat 64 i) = m1.cells (base + BitVec.ofNat 64 i) :=
    hm.2 _ (by rw [h.1]; decide)
  refine ⟨?_, ?_, ?_⟩
  · show m2.perm _ = _; unfold AsmCore.Mem.perm; rw [hc]; exact h.1
  · show m2.isLazyFree _ = _; unfold AsmCore.Mem.isLazyFree; rw [hc]; exact h.2.1
  · show m2.read8 _ = _; unfold AsmCore.Mem.read8; rw [hc]; exact h.2.2

theorem MemMetaEq.elfCodeLoaded {img : AsmCore.Process.ElfImage} {m1 m2 : X86.Memory}
    (hcode : SpecsX86.ElfCodeLoaded img m1) (hm : MemMetaEq m1 m2) :
    SpecsX86.ElfCodeLoaded img m2 := fun r hr hrxro i hi => by
  have h := hcode r hr hrxro i hi
  have hfr : (m1.perm (r.start + BitVec.ofNat 64 i)).frozen = true := by
    rw [h.1]; rcases hrxro with hrx | hro
    · rw [hrx]; decide
    · rw [hro]; decide
  have hc : m2.cells (r.start + BitVec.ofNat 64 i) = m1.cells (r.start + BitVec.ofNat 64 i) :=
    hm.2 _ hfr
  refine ⟨?_, ?_, ?_⟩
  · show m2.perm _ = _; unfold AsmCore.Mem.perm; rw [hc]; exact h.1
  · show m2.isLazyFree _ = _; unfold AsmCore.Mem.isLazyFree; rw [hc]; exact h.2.1
  · show m2.read8 _ = _; unfold AsmCore.Mem.read8; rw [hc]; exact h.2.2

private theorem memMetaEq_writeBytes {m : X86.Memory} {va : BitVec 64} {bs : List (BitVec 8)}
    (hcw : m.canWrite va bs.length = true) :
    MemMetaEq m (m.writeBytes va bs) :=
  ⟨AtomSep.LinuxMem.writeBytes_perm m va bs, AtomSep.LinuxMem.writeBytes_keepsFrozen hcw⟩

private theorem write32_eq_wb (m : X86.Memory) (addr : BitVec 64) (val : BitVec 32) :
    m.write32 addr val = m.writeBytes addr (AsmCore.leBytes32 val) := by
  unfold AsmCore.Mem.write32 AsmCore.leBytes32
  have h0 : addr + 0#64 = addr := BitVec.add_zero addr
  have h2 : addr + 1#64 + 1#64 = addr + 2#64 := by rw [BitVec.add_assoc]; rfl
  have h3 : addr + 2#64 + 1#64 = addr + 3#64 := by rw [BitVec.add_assoc]; rfl
  simp only [AsmCore.Mem.writeBytes, h0, h2, h3]

private theorem write64_eq_wb (m : X86.Memory) (addr val : BitVec 64) :
    m.write64 addr val = m.writeBytes addr (AsmCore.leBytes64 val) := by
  unfold AsmCore.Mem.write64 AsmCore.leBytes64
  have h0 : addr + 0#64 = addr := BitVec.add_zero addr
  have h2 : addr + 1#64 + 1#64 = addr + 2#64 := by rw [BitVec.add_assoc]; rfl
  have h3 : addr + 2#64 + 1#64 = addr + 3#64 := by rw [BitVec.add_assoc]; rfl
  have h4 : addr + 3#64 + 1#64 = addr + 4#64 := by rw [BitVec.add_assoc]; rfl
  have h5 : addr + 4#64 + 1#64 = addr + 5#64 := by rw [BitVec.add_assoc]; rfl
  have h6 : addr + 5#64 + 1#64 = addr + 6#64 := by rw [BitVec.add_assoc]; rfl
  have h7 : addr + 6#64 + 1#64 = addr + 7#64 := by rw [BitVec.add_assoc]; rfl
  simp only [AsmCore.Mem.writeBytes, h0, h2, h3, h4, h5, h6, h7]

private theorem write128_eq_wb (m : X86.Memory) (addr : BitVec 64) (val : BitVec 128) :
    m.write128 addr val = m.writeBytes addr (AsmCore.leBytes128 val) := by
  unfold AsmCore.Mem.write128 AsmCore.leBytes128
  simp only [write64_eq_wb]
  have hcat : ∀ (m0 : X86.Memory) (a : BitVec 64) (l1 l2 : List (BitVec 8)),
      m0.writeBytes a (l1 ++ l2) = (m0.writeBytes a l1).writeBytes (a + BitVec.ofNat 64 l1.length) l2 := by
    intro m0 a l1 l2
    induction l1 generalizing m0 a with
    | nil => simp [AsmCore.Mem.writeBytes]
    | cons b tl ih =>
      simp only [List.cons_append, AsmCore.Mem.writeBytes, List.length_cons]
      rw [ih (m0.write8 a b) (a + 1#64)]
      have haddr : a + 1#64 + BitVec.ofNat 64 tl.length = a + BitVec.ofNat 64 (tl.length + 1) := by
        rw [BitVec.add_assoc]; congr 1
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm]
      rw [haddr]
  rw [hcat]; rfl

private theorem writeOpSize_memMetaEq {m m' : X86.Memory} {sz : OpSize} {va v : BitVec 64}
    (hw : X86.writeOpSize m sz va v = some m') : MemMetaEq m m' := by
  unfold X86.writeOpSize at hw
  split at hw
  · cases hw
  · rename_i hcw
    have hcw' : m.canWrite va sz.bytes = true := by
      cases hc : m.canWrite va sz.bytes with
      | true => rfl
      | false => simp [hc] at hcw
    injection hw with hm'; subst hm'
    cases sz with
    | B8 =>
      have heq : m.write8 va (v.truncate 8) = m.writeBytes va [v.truncate 8] := by
        simp [AsmCore.Mem.writeBytes]
      rw [heq]; exact memMetaEq_writeBytes hcw'
    | W16 =>
      have heq : m.write16 va (v.truncate 16) = m.writeBytes va (AsmCore.leBytes16 (v.truncate 16)) := by
        unfold AsmCore.Mem.write16 AsmCore.leBytes16
        have h0 : va + 0#64 = va := BitVec.add_zero va
        simp only [AsmCore.Mem.writeBytes, h0]
      rw [heq]; exact memMetaEq_writeBytes (by simpa [AsmCore.leBytes16] using hcw')
    | D32 =>
      rw [write32_eq_wb]
      exact memMetaEq_writeBytes (by simpa [AsmCore.leBytes32] using hcw')
    | Q64 =>
      rw [write64_eq_wb]
      exact memMetaEq_writeBytes (by simpa [AsmCore.leBytes64] using hcw')

private theorem allPerm_split_meta {m : X86.Memory} {P : Option AsmCore.Perm → Bool}
    (b : BitVec 64) (n1 n2 : Nat)
    (h : m.allPerm P b (n1 + n2) = true) :
    m.allPerm P b n1 = true ∧ m.allPerm P (b + BitVec.ofNat 64 n1) n2 = true := by
  induction n1 generalizing b with
  | zero => simpa [AsmCore.Mem.allPerm] using h
  | succ k ih =>
    rw [Nat.succ_add] at h
    simp only [AsmCore.Mem.allPerm, Bool.and_eq_true] at h ⊢
    obtain ⟨h1, h2⟩ := ih (b + 1#64) h.2
    have hadd : (b + 1#64) + BitVec.ofNat 64 k = b + BitVec.ofNat 64 (k + 1) := by
      rw [BitVec.add_assoc]; congr 1; rw [BitVec.add_comm]; exact (BitVec.ofNat_add k 1).symm
    exact ⟨⟨h.1, h1⟩, hadd ▸ h2⟩

private theorem allPerm_congr_meta {m1 m2 : X86.Memory} {P : Option AsmCore.Perm → Bool}
    (h : MemMetaEq m1 m2) (b : BitVec 64) (n : Nat) :
    m2.allPerm P b n = m1.allPerm P b n := by
  induction n generalizing b with
  | zero => rfl
  | succ k ih => simp only [AsmCore.Mem.allPerm, h.1 b, ih]

private theorem write128_memMetaEq_of_canWrite {m : X86.Memory} {va : BitVec 64} {v : BitVec 128}
    (hcw : m.canWrite va 16 = true) : MemMetaEq m (m.write128 va v) := by
  rw [write128_eq_wb]
  exact memMetaEq_writeBytes (by simpa [AsmCore.leBytes128, AsmCore.leBytes64] using hcw)

private theorem writeMem128_memMetaEq {m m' : X86.Memory} {va : BitVec 64} {v : BitVec 128}
    {al : Bool} (hw : X86.writeMem128 m va v al = .ok m') : MemMetaEq m m' := by
  unfold X86.writeMem128 at hw
  split at hw
  · cases hw
  · split at hw
    · cases hw
    · rename_i hcw
      have hcw' : m.canWrite va 16 = true := by
        cases hc : m.canWrite va 16 with
        | true => rfl
        | false => simp [hc] at hcw
      injection hw with hm'; subst hm'
      exact write128_memMetaEq_of_canWrite hcw'

private theorem writeMem256_memMetaEq {m m' : X86.Memory} {va : BitVec 64} {v : BitVec 256}
    {al : Bool} (hw : X86.writeMem256 m va v al = .ok m') : MemMetaEq m m' := by
  unfold X86.writeMem256 at hw
  split at hw
  · cases hw
  · split at hw
    · cases hw
    · rename_i hcw
      have hcw' : m.canWrite va 32 = true := by
        cases hc : m.canWrite va 32 with
        | true => rfl
        | false => simp [hc] at hcw
      injection hw with hm'; subst hm'
      obtain ⟨hcwLo, hcwHi⟩ := allPerm_split_meta va 16 16 hcw'
      have h1 := write128_memMetaEq_of_canWrite (v := v.extractLsb' 0 128) hcwLo
      have hcwHi' : (m.write128 va (v.extractLsb' 0 128)).canWrite (va + 16#64) 16 = true := by
        unfold AsmCore.Mem.canWrite
        rw [allPerm_congr_meta h1]; exact hcwHi
      exact h1.trans (write128_memMetaEq_of_canWrite hcwHi')

private theorem writeMem512_memMetaEq {m m' : X86.Memory} {va : BitVec 64} {v : BitVec 512}
    {al : Bool} (hw : X86.writeMem512 m va v al = .ok m') : MemMetaEq m m' := by
  unfold X86.writeMem512 at hw
  split at hw
  · cases hw
  · split at hw
    · cases hw
    · rename_i hcw
      have hcw' : m.canWrite va 64 = true := by
        cases hc : m.canWrite va 64 with
        | true => rfl
        | false => simp [hc] at hcw
      injection hw with hm'; subst hm'
      obtain ⟨hcw0, hcwRest1⟩ := allPerm_split_meta va 16 48 hcw'
      obtain ⟨hcw1, hcwRest2⟩ := allPerm_split_meta (va + 16#64) 16 32 hcwRest1
      obtain ⟨hcw2, hcw3⟩ := allPerm_split_meta ((va + 16#64) + 16#64) 16 16 hcwRest2
      have ha32 : (va + 16#64) + 16#64 = va + 32#64 := by bv_omega
      have ha48 : ((va + 16#64) + 16#64) + 16#64 = va + 48#64 := by bv_omega
      rw [ha32] at hcw2
      rw [ha48] at hcw3
      have h0 := write128_memMetaEq_of_canWrite (v := v.extractLsb' 0 128) hcw0
      have hcw1' : (m.write128 va (v.extractLsb' 0 128)).canWrite (va + 16#64) 16 = true := by
        unfold AsmCore.Mem.canWrite; rw [allPerm_congr_meta h0]; exact hcw1
      have h1 := h0.trans (write128_memMetaEq_of_canWrite (v := v.extractLsb' 128 128) hcw1')
      have hcw2' : ((m.write128 va (v.extractLsb' 0 128)).write128 (va + 16#64)
          (v.extractLsb' 128 128)).canWrite (va + 32#64) 16 = true := by
        unfold AsmCore.Mem.canWrite; rw [allPerm_congr_meta h1]; exact hcw2
      have h2 := h1.trans (write128_memMetaEq_of_canWrite (v := v.extractLsb' 256 128) hcw2')
      have hcw3' : (((m.write128 va (v.extractLsb' 0 128)).write128 (va + 16#64)
          (v.extractLsb' 128 128)).write128 (va + 32#64)
          (v.extractLsb' 256 128)).canWrite (va + 48#64) 16 = true := by
        unfold AsmCore.Mem.canWrite; rw [allPerm_congr_meta h2]; exact hcw3
      exact h2.trans (write128_memMetaEq_of_canWrite hcw3')

private theorem writeMemContig512_memMetaEq {m m' : X86.Memory} {va : BitVec 64} {nBytes : Nat}
    {v : BitVec 512} (hw : X86.writeMemContig512 m va nBytes v = .ok m') : MemMetaEq m m' := by
  unfold X86.writeMemContig512 at hw
  split at hw
  · exact writeMem128_memMetaEq hw
  · exact writeMem256_memMetaEq hw
  · exact writeMem512_memMetaEq hw
  · cases hw

private theorem evexWriteMaskedMem_memMetaEq {nBytes : Nat} {elem : SseElemSize} {mask : EvexMask}
    {reqAl : Bool} {alMask : BitVec 64} {addr : MemAddr} {val : BitVec 512} {len : Nat}
    {s : X86.State} {m' : X86.Memory}
    (hw : X86.evexWriteMaskedMem nBytes elem mask reqAl alMask addr val len s = .ok m') :
    MemMetaEq s.mem m' := by
  unfold X86.evexWriteMaskedMem at hw
  dsimp only [] at hw
  split at hw
  · cases hw
  · split at hw
    · exact writeMemContig512_memMetaEq hw
    · have hgo : ∀ (k i : Nat) (mem m1 : X86.Memory),
          nBytes / elem.bytes - i ≤ k →
          X86.evexWriteMaskedMem.go elem val (X86.evalAddr s addr len) (nBytes / elem.bytes)
            elem.bits (s.readKMask mask.mask) i mem = .ok m1 →
          MemMetaEq mem m1 := by
        intro k
        induction k with
        | zero =>
          intro i mem m1 hk hres
          unfold X86.evexWriteMaskedMem.go at hres
          split at hres
          · omega
          · injection hres with hm; subst hm; exact MemMetaEq.refl mem
        | succ k ih =>
          intro i mem m1 hk hres
          unfold X86.evexWriteMaskedMem.go at hres
          split at hres
          · split at hres
            · dsimp only [] at hres
              split at hres
              · rename_i mNext hw'
                exact (writeOpSize_memMetaEq hw').trans (ih (i + 1) mNext m1 (by omega) hres)
              · cases hres
            · exact ih (i + 1) mem m1 (by omega) hres
          · injection hres with hm; subst hm; exact MemMetaEq.refl mem
      exact hgo (nBytes / elem.bytes) 0 s.mem m' (Nat.le_refl _) hw

private theorem writeVexWidth_mem_eq (w : VexWidth) (r : XmmReg) (v : BitVec 256) (s : X86.State) :
    (X86.writeVexWidth w r v s).mem = s.mem := by cases w <;> rfl

private theorem writeVexWidth_os_eq (w : VexWidth) (r : XmmReg) (v : BitVec 256) (s : X86.State) :
    (X86.writeVexWidth w r v s).os = s.os := by cases w <;> rfl

private theorem writeZmm_mem_eq (s : X86.State) (r : ZmmReg) (v : BitVec 512) :
    (s.writeZmm r v).mem = s.mem := by unfold CpuState.writeZmm; cases r.toXmm? <;> rfl

private theorem writeZmm_os_eq (s : X86.State) (r : ZmmReg) (v : BitVec 512) :
    (s.writeZmm r v).os = s.os := by unfold CpuState.writeZmm; cases r.toXmm? <;> rfl

private theorem writeZmmWidth_mem_eq (w : VecWidth) (r : ZmmReg) (v : BitVec 512) (s : X86.State) :
    (X86.writeZmmWidth w r v s).mem = s.mem := by cases w <;> simp [X86.writeZmmWidth, writeZmm_mem_eq]

private theorem writeZmmWidth_os_eq (w : VecWidth) (r : ZmmReg) (v : BitVec 512) (s : X86.State) :
    (X86.writeZmmWidth w r v s).os = s.os := by cases w <;> simp [X86.writeZmmWidth, writeZmm_os_eq]

private theorem writeRmOperand_preserves_meta {s s' : X86.State} {sz : OpSize}
    {op : RmOperand} {v : BitVec 64} {len : Nat}
    (hw : X86.writeRmOperand s sz op v len = .ok s') :
    MemMetaEq s.mem s'.mem ∧ s'.os = s.os := by
  cases op with
  | reg _ =>
    injection hw with hs'; subst hs'
    cases sz <;> exact ⟨MemMetaEq.refl _, rfl⟩
  | reg8 _ =>
    injection hw with hs'; subst hs'
    exact ⟨MemMetaEq.refl _, rfl⟩
  | mem addr =>
    simp only [X86.writeRmOperand] at hw
    cases hwo : X86.writeOpSize s.mem sz (X86.evalAddr s addr len) v with
    | none => rw [hwo] at hw; cases hw
    | some m' =>
      rw [hwo] at hw; injection hw with hs'; subst hs'
      exact ⟨writeOpSize_memMetaEq hwo, rfl⟩

private theorem writePextrDst_preserves_meta {s s' : X86.State} {sz : OpSize}
    {dst : RmOperand} {v : BitVec 64} {len : Nat}
    (hw : X86.writePextrDst s sz dst v len = .ok s') :
    MemMetaEq s.mem s'.mem ∧ s'.os = s.os := by
  cases dst with
  | reg _ => injection hw with hs'; subst hs'; exact ⟨MemMetaEq.refl _, rfl⟩
  | reg8 _ => injection hw with hs'; subst hs'; exact ⟨MemMetaEq.refl _, rfl⟩
  | mem addr =>
    simp only [X86.writePextrDst] at hw
    cases hwo : X86.writeOpSize s.mem sz (X86.evalAddr s addr len) v with
    | none => rw [hwo] at hw; cases hw
    | some m' =>
      rw [hwo] at hw; injection hw with hs'; subst hs'
      exact ⟨writeOpSize_memMetaEq hwo, rfl⟩

private def StatePresMeta (s st : X86.State) : Prop :=
  MemMetaEq s.mem st.mem ∧ st.os = s.os

private def EvalPresMeta (s : X86.State) (res : EvalResult LinuxOsState AsmCore.LinuxVmMeta) : Prop :=
  StatePresMeta s res.state

private theorem writeRegSize_mem_eq (st : X86.State) (sz : OpSize) (r : Reg64) (v : BitVec 64) :
    (st.writeRegSize sz r v).mem = st.mem := by cases sz <;> rfl

private theorem writeRegSize_os_eq (st : X86.State) (sz : OpSize) (r : Reg64) (v : BitVec 64) :
    (st.writeRegSize sz r v).os = st.os := by cases sz <;> rfl

private theorem memMetaEq_of_statePresMeta (s st : X86.State) (h : StatePresMeta s st) :
    MemMetaEq s.mem st.mem := h.1

private theorem osEq_of_statePresMeta (s st : X86.State) (h : StatePresMeta s st) :
    st.os = s.os := h.2

private theorem statePresMeta_mk (s : X86.State)
    (regs : RegFile) (xmms : XmmRegFile) (vecHi : VecHiFile) (kmasks : KMaskRegFile)
    (rip : BitVec 64) (rflags : RFlags) (mxcsr : BitVec 32) (fsBase gsBase : BitVec 64)
    (mem : X86.Memory) (status : AsmCore.ExecStatus) (cpu : CpuProfile) (os : LinuxOsState)
    (hm : MemMetaEq s.mem mem) (hos : os = s.os) :
    StatePresMeta s ⟨regs, xmms, vecHi, kmasks, rip, rflags, mxcsr, fsBase, gsBase, mem, status, cpu, os⟩ :=
  ⟨hm, hos⟩

private theorem memMetaEq_trans_aux (m1 m2 m3 : X86.Memory) (h1 : MemMetaEq m1 m2)
    (h2 : MemMetaEq m2 m3) : MemMetaEq m1 m3 := h1.trans h2

private theorem memMetaEq_ite (m : X86.Memory) (c : Prop) [Decidable c] (t e : X86.Memory)
    (ht : MemMetaEq m t) (he : MemMetaEq m e) : MemMetaEq m (if c then t else e) := by
  split <;> assumption

private theorem memMetaEq_dite (m : X86.Memory) (c : Prop) [Decidable c]
    (t : c → X86.Memory) (e : ¬c → X86.Memory)
    (ht : ∀ h, MemMetaEq m (t h)) (he : ∀ h, MemMetaEq m (e h)) :
    MemMetaEq m (dite c t e) := by
  split
  · exact ht ‹_›
  · exact he ‹_›

private theorem memMetaEq_cond (m : X86.Memory) (b : Bool) (t e : X86.Memory)
    (ht : MemMetaEq m t) (he : MemMetaEq m e) : MemMetaEq m (cond b t e) := by
  cases b <;> assumption

private theorem statePresMeta_refl (s : X86.State) : StatePresMeta s s :=
  ⟨MemMetaEq.refl _, rfl⟩

private theorem statePresMeta_trans (s s1 s2 : X86.State) (h1 : StatePresMeta s s1)
    (h2 : StatePresMeta s1 s2) : StatePresMeta s s2 :=
  ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

private theorem statePresMeta_setMem (s st : X86.State) (m' : X86.Memory)
    (hst : StatePresMeta s st) (hm : MemMetaEq s.mem m') : StatePresMeta s (st.setMem m') :=
  ⟨hm, hst.2⟩

private theorem statePresMeta_setRip (s st : X86.State) (v : BitVec 64)
    (h : StatePresMeta s st) : StatePresMeta s (st.setRip v) := h

private theorem statePresMeta_setRFlags (s st : X86.State) (v : RFlags)
    (h : StatePresMeta s st) : StatePresMeta s (st.setRFlags v) := h

private theorem statePresMeta_setMxcsr (s st : X86.State) (v : BitVec 32)
    (h : StatePresMeta s st) : StatePresMeta s (st.setMxcsr v) := h

private theorem statePresMeta_setFsBase (s st : X86.State) (v : BitVec 64)
    (h : StatePresMeta s st) : StatePresMeta s (st.setFsBase v) := h

private theorem statePresMeta_setGsBase (s st : X86.State) (v : BitVec 64)
    (h : StatePresMeta s st) : StatePresMeta s (st.setGsBase v) := h

private theorem statePresMeta_setStatus (s st : X86.State) (v : AsmCore.ExecStatus)
    (h : StatePresMeta s st) : StatePresMeta s (st.setStatus v) := h

private theorem statePresMeta_fault (s st : X86.State) (msg : String)
    (h : StatePresMeta s st) : StatePresMeta s (st.fault msg) := h

private theorem statePresMeta_writeReg64 (s st : X86.State) (r : Reg64) (v : BitVec 64)
    (h : StatePresMeta s st) : StatePresMeta s (st.writeReg64 r v) := h

private theorem statePresMeta_writeReg32 (s st : X86.State) (r : Reg64) (v : BitVec 32)
    (h : StatePresMeta s st) : StatePresMeta s (st.writeReg32 r v) := h

private theorem statePresMeta_writeReg16 (s st : X86.State) (r : Reg64) (v : BitVec 16)
    (h : StatePresMeta s st) : StatePresMeta s (st.writeReg16 r v) := h

private theorem statePresMeta_writeReg8 (s st : X86.State) (r : Reg8) (v : BitVec 8)
    (h : StatePresMeta s st) : StatePresMeta s (st.writeReg8 r v) := h

private theorem statePresMeta_writeRegSize (s st : X86.State) (sz : OpSize) (r : Reg64)
    (v : BitVec 64) (h : StatePresMeta s st) : StatePresMeta s (st.writeRegSize sz r v) :=
  ⟨by rw [writeRegSize_mem_eq]; exact h.1, by rw [writeRegSize_os_eq]; exact h.2⟩

private theorem statePresMeta_writeXmm (s st : X86.State) (r : XmmReg) (v : BitVec 128)
    (h : StatePresMeta s st) : StatePresMeta s (st.writeXmm r v) := h

private theorem statePresMeta_writeVexXmm (s st : X86.State) (r : XmmReg) (v : BitVec 128)
    (h : StatePresMeta s st) : StatePresMeta s (st.writeVexXmm r v) := h

private theorem statePresMeta_writeYmm (s st : X86.State) (r : XmmReg) (v : BitVec 256)
    (h : StatePresMeta s st) : StatePresMeta s (st.writeYmm r v) := h

private theorem statePresMeta_writeKMask (s st : X86.State) (r : KMaskReg) (v : BitVec 64)
    (h : StatePresMeta s st) : StatePresMeta s (st.writeKMask r v) := h

private theorem statePresMeta_writeZmm (s st : X86.State) (r : ZmmReg) (v : BitVec 512)
    (h : StatePresMeta s st) : StatePresMeta s (st.writeZmm r v) :=
  ⟨by rw [writeZmm_mem_eq]; exact h.1, by rw [writeZmm_os_eq]; exact h.2⟩

private theorem statePresMeta_zeroUpperZmm0_15 (s st : X86.State) (h : StatePresMeta s st) :
    StatePresMeta s st.zeroUpperZmm0_15 := h

private theorem statePresMeta_zeroAllZmm0_15 (s st : X86.State) (h : StatePresMeta s st) :
    StatePresMeta s st.zeroAllZmm0_15 := h

private theorem statePresMeta_writeVexWidth (s st : X86.State) (w : VexWidth) (r : XmmReg)
    (v : BitVec 256) (h : StatePresMeta s st) : StatePresMeta s (X86.writeVexWidth w r v st) :=
  ⟨by rw [writeVexWidth_mem_eq]; exact h.1, by rw [writeVexWidth_os_eq]; exact h.2⟩

private theorem statePresMeta_writeZmmWidth (s st : X86.State) (w : VecWidth) (r : ZmmReg)
    (v : BitVec 512) (h : StatePresMeta s st) : StatePresMeta s (X86.writeZmmWidth w r v st) :=
  ⟨by rw [writeZmmWidth_mem_eq]; exact h.1, by rw [writeZmmWidth_os_eq]; exact h.2⟩

private theorem statePresMeta_ite (s : X86.State) (c : Prop) [Decidable c] (t e : X86.State)
    (ht : StatePresMeta s t) (he : StatePresMeta s e) : StatePresMeta s (if c then t else e) := by
  split <;> assumption

private theorem statePresMeta_dite (s : X86.State) (c : Prop) [Decidable c]
    (t : c → X86.State) (e : ¬c → X86.State)
    (ht : ∀ h, StatePresMeta s (t h)) (he : ∀ h, StatePresMeta s (e h)) :
    StatePresMeta s (dite c t e) := by
  split
  · exact ht ‹_›
  · exact he ‹_›

private theorem statePresMeta_cond (s : X86.State) (b : Bool) (t e : X86.State)
    (ht : StatePresMeta s t) (he : StatePresMeta s e) : StatePresMeta s (cond b t e) := by
  cases b <;> assumption

private theorem evalPresMeta_pure (s st : X86.State) (h : StatePresMeta s st) :
    EvalPresMeta s (EvalResult.pure st) := h

private theorem evalPresMeta_fault (s st : X86.State) (msg : String) (h : StatePresMeta s st) :
    EvalPresMeta s (EvalResult.fault st msg) := h

private theorem evalPresMeta_mk (s st : X86.State) (uf : RFlagsMask) (ug ugh : BitVec 16)
    (h : StatePresMeta s st) : EvalPresMeta s (EvalResult.mk st uf ug ugh) := h

private theorem evalPresMeta_ite (s : X86.State) (c : Prop) [Decidable c]
    (t e : EvalResult LinuxOsState AsmCore.LinuxVmMeta)
    (ht : EvalPresMeta s t) (he : EvalPresMeta s e) : EvalPresMeta s (if c then t else e) := by
  split <;> assumption

private theorem evalPresMeta_dite (s : X86.State) (c : Prop) [Decidable c]
    (t : c → EvalResult LinuxOsState AsmCore.LinuxVmMeta)
    (e : ¬c → EvalResult LinuxOsState AsmCore.LinuxVmMeta)
    (ht : ∀ h, EvalPresMeta s (t h)) (he : ∀ h, EvalPresMeta s (e h)) :
    EvalPresMeta s (dite c t e) := by
  split
  · exact ht ‹_›
  · exact he ‹_›

private theorem evalPresMeta_cond (s : X86.State) (b : Bool)
    (t e : EvalResult LinuxOsState AsmCore.LinuxVmMeta)
    (ht : EvalPresMeta s t) (he : EvalPresMeta s e) : EvalPresMeta s (cond b t e) := by
  cases b <;> assumption

private theorem evalPresMeta_except_casesOn (s : X86.State) {α β : Type}
    (x : Except α β)
    (fe : α → EvalResult LinuxOsState AsmCore.LinuxVmMeta)
    (fo : β → EvalResult LinuxOsState AsmCore.LinuxVmMeta)
    (he : ∀ a, EvalPresMeta s (fe a))
    (ho : ∀ b, x = .ok b → EvalPresMeta s (fo b)) :
    EvalPresMeta s (Except.casesOn (motive := fun _ => EvalResult LinuxOsState AsmCore.LinuxVmMeta) x fe fo) := by
  cases h : x with
  | error a => exact he a
  | ok b => exact ho b h

private theorem evalPresMeta_option_casesOn (s : X86.State) {α : Type}
    (x : Option α)
    (fn : EvalResult LinuxOsState AsmCore.LinuxVmMeta)
    (fs : α → EvalResult LinuxOsState AsmCore.LinuxVmMeta)
    (hn : EvalPresMeta s fn)
    (hs : ∀ a, x = .some a → EvalPresMeta s (fs a)) :
    EvalPresMeta s (Option.casesOn (motive := fun _ => EvalResult LinuxOsState AsmCore.LinuxVmMeta) x fn fs) := by
  cases h : x with
  | none => exact hn
  | some a => exact hs a h

private theorem statePresMeta_except_casesOn (s : X86.State) {α β : Type}
    (x : Except α β)
    (fe : α → X86.State)
    (fo : β → X86.State)
    (he : ∀ a, StatePresMeta s (fe a))
    (ho : ∀ b, x = .ok b → StatePresMeta s (fo b)) :
    StatePresMeta s (Except.casesOn (motive := fun _ => X86.State) x fe fo) := by
  cases h : x with
  | error a => exact he a
  | ok b => exact ho b h

private theorem statePresMeta_option_casesOn (s : X86.State) {α : Type}
    (x : Option α)
    (fn : X86.State)
    (fs : α → X86.State)
    (hn : StatePresMeta s fn)
    (hs : ∀ a, x = .some a → StatePresMeta s (fs a)) :
    StatePresMeta s (Option.casesOn (motive := fun _ => X86.State) x fn fs) := by
  cases h : x with
  | none => exact hn
  | some a => exact hs a h

end

meta section
open Lean Meta Elab Tactic

private structure MetaSynthCtx where
  stateProofs : Std.HashMap FVarId Expr := {}
  memProofs   : Std.HashMap FVarId Expr := {}
  elseProofs  : Std.HashMap FVarId Expr := {}

private partial def resolveLetVal (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if e.isHeadBetaTarget then
    return ← resolveLetVal e.headBeta
  match e with
  | .fvar id =>
    match (← getLCtx).find? id with
    | some (.ldecl _ _ _ _ val _ _) => resolveLetVal val
    | _ => return e
  | _ =>
    if let .const cname _ := e.getAppFn then
      if ← isMatcher cname then
        if let .reduced e' ← reduceMatcher? e then
          return ← resolveLetVal e'
    return e

private def isCasesOnName (env : Environment) (n : Name) : Bool :=
  match n with
  | .str p "casesOn" =>
    match env.find? p with
    | some (.inductInfo _) => true
    | _ => false
  | _ => false

private def isRecName (env : Environment) (n : Name) : Bool :=
  match n with
  | .str p "rec" =>
    match env.find? p with
    | some (.inductInfo _) => true
    | _ => false
  | _ => false

private inductive TargetKind
  | eval | state | mem

private def mkPredApp (kind : TargetKind) (s e : Expr) : Expr :=
  match kind with
  | .eval  => mkApp2 (mkConst ``EvalPresMeta) s e
  | .state => mkApp2 (mkConst ``StatePresMeta) s e
  | .mem   =>
    let smem := mkApp3 (mkConst ``X86.CpuState.mem) (mkConst ``X86.LinuxOsState) (mkConst ``AsmCore.LinuxVmMeta) s
    mkApp2 (mkConst ``MemMetaEq) smem e

private def isWriteExceptName (n : Name) : Bool :=
  n == ``X86.writeRmOperand || n == ``X86.writePextrDst ||
  n == ``X86.writeMem128 || n == ``X86.writeMem256 || n == ``X86.writeMem512 ||
  n == ``X86.writeMemContig512 || n == ``X86.evexWriteMaskedMem

private def isWriteOptionName (n : Name) : Bool :=
  n == ``X86.writeOpSize

private def unfoldConstHead (e : Expr) : MetaM (Option Expr) := do
  if let .const cname clevels := e.getAppFn then
    if let some (.defnInfo val) := (← getEnv).find? cname then
      let body := val.value.instantiateLevelParams val.levelParams clevels
      return some (body.beta e.getAppArgs)
  return none

private def isSparseCasesOnName (n : Name) : Bool :=
  match n with
  | .str _ s => s.startsWith "_sparseCasesOn_"
  | _ => false

private def isEvalHelperName (n : Name) : Bool :=
  match n with
  | .str (.str .anonymous "X86") s =>
    s == "execInstPure" || s == "execInstWithSvc" || s.startsWith "eval"
  | _ => false

/-- Pure `CpuState` updaters of shape `fn OsExt VmExt st extraArgs...` mapped to `(lemmaName, totalArity)`. -/
private def pureCpuUpdaters : Std.HashMap Name (Name × Nat) :=
  Std.HashMap.ofList [
    (``X86.CpuState.setRip,           (``statePresMeta_setRip, 4)),
    (``X86.CpuState.setRFlags,        (``statePresMeta_setRFlags, 4)),
    (``X86.CpuState.setMxcsr,         (``statePresMeta_setMxcsr, 4)),
    (``X86.CpuState.setFsBase,        (``statePresMeta_setFsBase, 4)),
    (``X86.CpuState.setGsBase,        (``statePresMeta_setGsBase, 4)),
    (``X86.CpuState.setStatus,        (``statePresMeta_setStatus, 4)),
    (``X86.CpuState.fault,            (``statePresMeta_fault, 4)),
    (``X86.CpuState.writeReg64,       (``statePresMeta_writeReg64, 5)),
    (``X86.CpuState.writeReg32,       (``statePresMeta_writeReg32, 5)),
    (``X86.CpuState.writeReg16,       (``statePresMeta_writeReg16, 5)),
    (``X86.CpuState.writeReg8,        (``statePresMeta_writeReg8, 5)),
    (``X86.CpuState.writeRegSize,     (``statePresMeta_writeRegSize, 6)),
    (``X86.CpuState.writeXmm,         (``statePresMeta_writeXmm, 5)),
    (``X86.CpuState.writeVexXmm,      (``statePresMeta_writeVexXmm, 5)),
    (``X86.CpuState.writeYmm,         (``statePresMeta_writeYmm, 5)),
    (``X86.CpuState.writeKMask,       (``statePresMeta_writeKMask, 5)),
    (``X86.CpuState.writeZmm,         (``statePresMeta_writeZmm, 5)),
    (``X86.CpuState.zeroUpperZmm0_15, (``statePresMeta_zeroUpperZmm0_15, 3)),
    (``X86.CpuState.zeroAllZmm0_15,   (``statePresMeta_zeroAllZmm0_15, 3))
  ]

/-- Memory-write functions of shape `fn VmExt inst m0 ...` returning `Except`/`Option` memory. -/
private def memWriteLemmas : Std.HashMap Name Name :=
  Std.HashMap.ofList [
    (``X86.writeOpSize,       ``writeOpSize_memMetaEq),
    (``X86.writeMem128,       ``writeMem128_memMetaEq),
    (``X86.writeMem256,       ``writeMem256_memMetaEq),
    (``X86.writeMem512,       ``writeMem512_memMetaEq),
    (``X86.writeMemContig512, ``writeMemContig512_memMetaEq)
  ]

private def mkStateMemExpr (s : Expr) : Expr :=
  mkApp3 (mkConst ``X86.CpuState.mem) (mkConst ``X86.LinuxOsState) (mkConst ``AsmCore.LinuxVmMeta) s

mutual

private partial def synthOsEq (ctx : MetaSynthCtx) (s o : Expr) : MetaM Expr := do
  let o := o.consumeMData
  if o.isHeadBetaTarget then
    return ← synthOsEq ctx s o.headBeta
  if let .proj _ 12 st := o then
    let pst ← synthStatePresMeta ctx s st
    return mkApp3 (mkConst ``osEq_of_statePresMeta) s st pst
  let fn := o.getAppFn
  let args := o.getAppArgs
  if fn.isConstOf ``X86.CpuState.os && args.size == 3 then
    let st := args[2]!
    let pst ← synthStatePresMeta ctx s st
    return mkApp3 (mkConst ``osEq_of_statePresMeta) s st pst
  if let .fvar id := o then
    if let some (.ldecl _ _ _ _ val _ _) := (← getLCtx).find? id then
      return ← synthOsEq ctx s val
  throwError "solve_meta: unsupported os term {o}"

private partial def synthMemMetaEq (ctx : MetaSynthCtx) (s m : Expr) : MetaM Expr := do
  let m := m.consumeMData
  if m.isHeadBetaTarget then
    return ← synthMemMetaEq ctx s m.headBeta
  if let .app (.fvar kid) arg := m then
    if let some hk := ctx.elseProofs[kid]? then
      return mkApp hk arg
  if let .proj _ 9 st := m then
    let pst ← synthStatePresMeta ctx s st
    return mkApp3 (mkConst ``memMetaEq_of_statePresMeta) s st pst
  let fn := m.getAppFn
  let args := m.getAppArgs
  if fn.isConstOf ``X86.CpuState.mem && args.size == 3 then
    let st := args[2]!
    let pst ← synthStatePresMeta ctx s st
    return mkApp3 (mkConst ``memMetaEq_of_statePresMeta) s st pst
  if let .fvar id := m then
    if let some p := ctx.memProofs[id]? then
      return p
    if let some (.ldecl _ _ _ _ val _ _) := (← getLCtx).find? id then
      return ← synthMemMetaEq ctx s val
  if let .letE n ty val body _ := m then
    return ← withLetDecl n ty val fun fvar => do
      let p ← synthMemMetaEq ctx s (body.instantiate1 fvar)
      mkLetFVars #[fvar] p (generalizeNondepLet := false)
  if fn.isConstOf ``ite && args.size == 5 then
    let pt ← synthMemMetaEq ctx s args[3]!
    let pe ← synthMemMetaEq ctx s args[4]!
    return mkAppN (mkConst ``memMetaEq_ite) #[mkApp3 (mkConst ``X86.CpuState.mem) (mkConst ``X86.LinuxOsState) (mkConst ``AsmCore.LinuxVmMeta) s, args[1]!, args[2]!, args[3]!, args[4]!, pt, pe]
  if fn.isConstOf ``dite && args.size == 5 then
    let c := args[1]!
    let pt ← withLocalDeclD `hc c fun hc => do
      mkLambdaFVars #[hc] (← synthMemMetaEq ctx s (args[3]!.beta #[hc]))
    let pe ← withLocalDeclD `hnc (mkNot c) fun hnc => do
      mkLambdaFVars #[hnc] (← synthMemMetaEq ctx s (args[4]!.beta #[hnc]))
    return mkAppN (mkConst ``memMetaEq_dite) #[mkApp3 (mkConst ``X86.CpuState.mem) (mkConst ``X86.LinuxOsState) (mkConst ``AsmCore.LinuxVmMeta) s, c, args[2]!, args[3]!, args[4]!, pt, pe]
  if fn.isConstOf ``cond && args.size == 4 then
    let pt ← synthMemMetaEq ctx s args[2]!
    let pe ← synthMemMetaEq ctx s args[3]!
    return mkAppN (mkConst ``memMetaEq_cond) #[mkApp3 (mkConst ``X86.CpuState.mem) (mkConst ``X86.LinuxOsState) (mkConst ``AsmCore.LinuxVmMeta) s, args[1]!, args[2]!, args[3]!, pt, pe]
  if let .const cname clevels := fn then
    if (← isMatcher cname) || isSparseCasesOnName cname then
      match ← reduceMatcher? m with
      | .reduced m' => return ← synthMemMetaEq ctx s m'
      | _ =>
        if let some m' ← unfoldConstHead m then
          return ← synthMemMetaEq ctx s m'
    let env ← getEnv
    if isCasesOnName env cname then
      return ← synthCasesOn .mem ctx s cname clevels args
    if isRecName env cname then
      return ← synthRec .mem ctx s cname clevels args
  throwError "solve_meta: unsupported memory term {m}"

private partial def synthStatePresMeta (ctx : MetaSynthCtx) (s st : Expr) : MetaM Expr := do
  let st := st.consumeMData
  if st.isHeadBetaTarget then
    return ← synthStatePresMeta ctx s st.headBeta
  if let .app (.fvar kid) arg := st then
    if let some hk := ctx.elseProofs[kid]? then
      return mkApp hk arg
  if st == s then
    return mkApp (mkConst ``statePresMeta_refl) s
  if let .fvar id := st then
    if let some p := ctx.stateProofs[id]? then
      return p
    if let some (.ldecl _ _ _ _ val _ _) := (← getLCtx).find? id then
      return ← synthStatePresMeta ctx s val
  if let .letE n ty val body _ := st then
    return ← withLetDecl n ty val fun fvar => do
      let p ← synthStatePresMeta ctx s (body.instantiate1 fvar)
      mkLetFVars #[fvar] p (generalizeNondepLet := false)
  let fn := st.getAppFn
  let args := st.getAppArgs
  if let .const cname clevels := fn then
    -- Fast O(1) table lookup for pure CpuState updaters
    if let some (lemName, arity) := pureCpuUpdaters[cname]? then
      if args.size == arity then
        let st0 := args[2]!
        let p0 ← synthStatePresMeta ctx s st0
        return mkAppN (mkConst lemName) (#[s, st0] ++ args[3:arity].toArray ++ #[p0])
    if cname == ``X86.CpuState.mk && args.size == 15 then
      let hm ← synthMemMetaEq ctx s args[11]!
      let hos ← synthOsEq ctx s args[14]!
      return mkAppN (mkConst ``statePresMeta_mk) (#[s] ++ args[2:15].toArray ++ #[hm, hos])
    if cname == ``X86.CpuState.setMem && args.size == 4 then
      let pst ← synthStatePresMeta ctx s args[2]!
      let pm ← synthMemMetaEq ctx s args[3]!
      return mkAppN (mkConst ``statePresMeta_setMem) #[s, args[2]!, args[3]!, pst, pm]
    if cname == ``X86.writeVexWidth && args.size == 6 then
      return mkAppN (mkConst ``statePresMeta_writeVexWidth) #[s, args[5]!, args[2]!, args[3]!, args[4]!, ← synthStatePresMeta ctx s args[5]!]
    if cname == ``X86.writeZmmWidth && args.size == 6 then
      return mkAppN (mkConst ``statePresMeta_writeZmmWidth) #[s, args[5]!, args[2]!, args[3]!, args[4]!, ← synthStatePresMeta ctx s args[5]!]
    if cname == ``ite && args.size == 5 then
      let pt ← synthStatePresMeta ctx s args[3]!
      let pe ← synthStatePresMeta ctx s args[4]!
      return mkAppN (mkConst ``statePresMeta_ite) #[s, args[1]!, args[2]!, args[3]!, args[4]!, pt, pe]
    if cname == ``dite && args.size == 5 then
      let c := args[1]!
      let pt ← withLocalDeclD `hc c fun hc => do
        mkLambdaFVars #[hc] (← synthStatePresMeta ctx s (args[3]!.beta #[hc]))
      let pe ← withLocalDeclD `hnc (mkNot c) fun hnc => do
        mkLambdaFVars #[hnc] (← synthStatePresMeta ctx s (args[4]!.beta #[hnc]))
      return mkAppN (mkConst ``statePresMeta_dite) #[s, c, args[2]!, args[3]!, args[4]!, pt, pe]
    if cname == ``cond && args.size == 4 then
      let pt ← synthStatePresMeta ctx s args[2]!
      let pe ← synthStatePresMeta ctx s args[3]!
      return mkAppN (mkConst ``statePresMeta_cond) #[s, args[1]!, args[2]!, args[3]!, pt, pe]
    -- Matcher or casesOn returning X86.State
    if (← isMatcher cname) || isSparseCasesOnName cname then
      match ← reduceMatcher? st with
      | .reduced st' => return ← synthStatePresMeta ctx s st'
      | _ =>
        if let some st' ← unfoldConstHead st then
          return ← synthStatePresMeta ctx s st'
    let env ← getEnv
    if isCasesOnName env cname then
      return ← synthCasesOn .state ctx s cname clevels args
    if isRecName env cname then
      return ← synthRec .state ctx s cname clevels args
  throwError "solve_meta: unsupported state term {st}"

private partial def registerWriteHyp (ctx : MetaSynthCtx) (s discrVal b h : Expr) :
    MetaM MetaSynthCtx := do
  let wfn := discrVal.getAppFn
  let wargs := discrVal.getAppArgs
  if let .const wn _ := wfn then
    if (wn == ``X86.writeRmOperand || wn == ``X86.writePextrDst) && wargs.size == 8 then
      let s0 := wargs[3]!
      let ps0 ← synthStatePresMeta ctx s s0
      let lem := if wn == ``X86.writeRmOperand then ``writeRmOperand_preserves_meta else ``writePextrDst_preserves_meta
      let pstep ← mkAppM lem #[h]
      let pb := mkAppN (mkConst ``statePresMeta_trans) #[s, s0, b, ps0, pstep]
      return { ctx with stateProofs := ctx.stateProofs.insert b.fvarId! pb }
    if let some lem := memWriteLemmas[wn]? then
      if wargs.size == 6 then
        let m0 := wargs[2]!
        let pm0 ← synthMemMetaEq ctx s m0
        let pstep ← mkAppM lem #[h]
        let pm := mkAppN (mkConst ``memMetaEq_trans_aux) #[mkStateMemExpr s, m0, b, pm0, pstep]
        return { ctx with memProofs := ctx.memProofs.insert b.fvarId! pm }
    if wn == ``X86.evexWriteMaskedMem && wargs.size == 12 then
      let s0 := wargs[11]!
      let ps0 ← synthStatePresMeta ctx s s0
      let pm0 := mkApp3 (mkConst ``memMetaEq_of_statePresMeta) s s0 ps0
      let pstep ← mkAppM ``evexWriteMaskedMem_memMetaEq #[h]
      let pm := mkAppN (mkConst ``memMetaEq_trans_aux) #[mkStateMemExpr s, mkStateMemExpr s0, b, pm0, pstep]
      return { ctx with memProofs := ctx.memProofs.insert b.fvarId! pm }
  return ctx

private partial def synthByKind (kind : TargetKind) (ctx : MetaSynthCtx) (s e : Expr) : MetaM Expr :=
  match kind with
  | .eval  => synthEvalPresMeta ctx s e
  | .state => synthStatePresMeta ctx s e
  | .mem   => synthMemMetaEq ctx s e

private partial def synthRec (kind : TargetKind) (ctx : MetaSynthCtx) (s : Expr)
    (cname : Name) (clevels : List Level) (args : Array Expr) : MetaM Expr := do
  let indName := cname.getPrefix
  let indVal ← getConstInfoInduct indName
  let numParams := indVal.numParams
  let numIndices := indVal.numIndices
  let numCtors := indVal.ctors.length
  if numIndices != 0 then
    throwError "solve_meta: indexed rec {cname} not supported"
  let needed := numParams + 2 + numCtors
  if args.size < needed then
    throwError "solve_meta: underapplied rec {cname}"
  let params := args[:numParams].toArray
  let motive := args[numParams]!
  let alts := args[numParams + 1 : numParams + 1 + numCtors].toArray
  let discr := args[numParams + 1 + numCtors]!
  let extraArgs := args[needed:].toArray
  let discrType ← inferType discr
  -- Sparse matchers (`_sparseCasesOn_`) pass 1 dependent continuation `f : (h : Nat.hasNotBit ...) → R`.
  -- Abstract `k` in the motive together with `hk : ∀ h, P (k h)` so `f` is synthesized once and stays well-typed.
  if extraArgs.size == 1 then
    let f := extraArgs[0]!
    let motiveRes ← withLocalDeclD `x discrType fun x => whnf (motive.beta #[x])
    if motiveRes.isForall then
      let newMotive ← withLocalDeclD `x discrType fun x => do
        let mTy ← whnf (motive.beta #[x])
        let .forallE kn kTy _ _ := mTy | throwError "solve_meta: unexpected sparse rec motive"
        withLocalDeclD kn kTy fun k => do
          let kTyW ← whnf kTy
          let .forallE hn hTy _ _ := kTyW | throwError "solve_meta: unexpected sparse rec cont type"
          let hkTy ← withLocalDeclD hn hTy fun h => do
            mkForallFVars #[h] (mkPredApp kind s (mkApp k h))
          withLocalDeclD `hk hkTy fun hk => do
            let eWithX := mkApp (mkApp (mkAppN (mkApp (mkAppN (mkConst cname clevels) params) motive) alts) x) k
            mkLambdaFVars #[x] (← mkForallFVars #[k, hk] (mkPredApp kind s eWithX))
      let mut newAlts : Array Expr := Array.mkEmpty numCtors
      for j in [:numCtors] do
        let ctorName := indVal.ctors[j]!
        let ctorVal ← getConstInfoCtor ctorName
        let alt := alts[j]!
        let altTy ← inferType alt
        let newAlt ← forallBoundedTelescope altTy (some (ctorVal.numFields + 1)) fun xs _ => do
          let k := xs.back!
          let kTyW ← whnf (← inferType k)
          let .forallE hn hTy _ _ := kTyW | throwError "solve_meta: unexpected sparse alt cont"
          let hkTy ← withLocalDeclD hn hTy fun h => do
            mkForallFVars #[h] (mkPredApp kind s (mkApp k h))
          withLocalDeclD `hk hkTy fun hk => do
            let ctx' := { ctx with elseProofs := ctx.elseProofs.insert k.fvarId! hk }
            let p ← synthByKind kind ctx' s (alt.beta xs)
            mkLambdaFVars (xs.push hk) p
        newAlts := newAlts.push newAlt
      let fTyW ← whnf (← inferType f)
      let .forallE hn hTy _ _ := fTyW | throwError "solve_meta: unexpected sparse f type"
      let pf ← withLocalDeclD hn hTy fun h => do
        mkLambdaFVars #[h] (← synthByKind kind ctx s (f.beta #[h]))
      let newLevels := Level.zero :: clevels.tail!
      let recApp := mkApp (mkAppN (mkApp (mkAppN (mkConst cname newLevels) params) newMotive) newAlts) discr
      return mkApp2 recApp f pf
  let newMotive ← withLocalDeclD `x discrType fun x => do
    let eWithX := mkAppN (mkApp (mkAppN (mkApp (mkAppN (mkConst cname clevels) params) motive) alts) x) extraArgs
    mkLambdaFVars #[x] (mkPredApp kind s eWithX)
  let mut newAlts : Array Expr := Array.mkEmpty numCtors
  for j in [:numCtors] do
    let ctorName := indVal.ctors[j]!
    let ctorVal ← getConstInfoCtor ctorName
    let alt := alts[j]!
    let altTy ← inferType alt
    let newAlt ← forallBoundedTelescope altTy ctorVal.numFields fun xs _ => do
      let altBody := mkAppN (alt.beta xs) extraArgs
      let p ← synthByKind kind ctx s altBody
      mkLambdaFVars xs p
    newAlts := newAlts.push newAlt
  let newLevels := Level.zero :: clevels.tail!
  return mkApp (mkAppN (mkApp (mkAppN (mkConst cname newLevels) params) newMotive) newAlts) discr

private partial def synthCasesOn (kind : TargetKind) (ctx : MetaSynthCtx) (s : Expr)
    (cname : Name) (clevels : List Level) (args : Array Expr) : MetaM Expr := do
  let indName := cname.getPrefix
  let indVal ← getConstInfoInduct indName
  let numParams := indVal.numParams
  let numIndices := indVal.numIndices
  let numCtors := indVal.ctors.length
  if numIndices != 0 then
    throwError "solve_meta: indexed casesOn {cname} not supported"
  let needed := numParams + 2 + numCtors
  if args.size < needed then
    throwError "solve_meta: underapplied casesOn {cname}"
  let params := args[:numParams].toArray
  let motive := args[numParams]!
  let discr := args[numParams + 1]!
  let alts := args[numParams + 2 : needed].toArray
  let extraArgs := args[needed:].toArray
  -- O(1) structure-eta fast path for `Prod.casesOn` (`let (a, b) := e; ...`):
  -- avoids duplicating nested `alts` into `newMotive` on multi-lane FP evaluators.
  if cname == ``Prod.casesOn then
    let bodyFn := alts[0]!
    let synthWith (p : Expr) : MetaM Expr :=
      synthByKind kind ctx s (mkAppN (bodyFn.beta #[Expr.proj ``Prod 0 p, Expr.proj ``Prod 1 p]) extraArgs)
    if discr.isFVar then
      return ← synthWith discr
    else
      let discrTy ← inferType discr
      return ← withLetDecl `p discrTy discr fun p => do
        mkLetFVars #[p] (← synthWith p) (generalizeNondepLet := false)
  -- Special fast-path for Except/Option writes so we get `hw : discr = .ok b` / `.some b`
  if extraArgs.isEmpty then
    let discrVal ← resolveLetVal discr
    if cname == ``Except.casesOn && isWriteExceptName discrVal.getAppFn.constName then
      if kind matches .eval | .state then
        let α := params[0]!
        let β := params[1]!
        let fe := alts[0]!
        let fo := alts[1]!
        let pe ← withLocalDeclD `a α fun a => do
          mkLambdaFVars #[a] (← synthByKind kind ctx s (fe.beta #[a]))
        let po ← withLocalDeclD `b β fun b => do
          let okExpr := mkApp3 (mkConst ``Except.ok [Level.zero, Level.zero]) α β b
          let eqTy ← mkEq discr okExpr
          withLocalDeclD `hw eqTy fun hw => do
            let ctx' ← registerWriteHyp ctx s discrVal b hw
            let pb ← synthByKind kind ctx' s (fo.beta #[b])
            mkLambdaFVars #[b, hw] pb
        let lem := match kind with
          | .eval => ``evalPresMeta_except_casesOn
          | _     => ``statePresMeta_except_casesOn
        return mkAppN (mkConst lem) #[s, α, β, discr, fe, fo, pe, po]
    if cname == ``Option.casesOn && isWriteOptionName discrVal.getAppFn.constName then
      if kind matches .eval | .state then
        let α := params[0]!
        let fnArm := alts[0]!
        let fs := alts[1]!
        let pn ← synthByKind kind ctx s fnArm
        let ps ← withLocalDeclD `b α fun b => do
          let someExpr := mkApp2 (mkConst ``Option.some [Level.zero]) α b
          let eqTy ← mkEq discr someExpr
          withLocalDeclD `hw eqTy fun hw => do
            let ctx' ← registerWriteHyp ctx s discrVal b hw
            let pb ← synthByKind kind ctx' s (fs.beta #[b])
            mkLambdaFVars #[b, hw] pb
        let lem := match kind with
          | .eval => ``evalPresMeta_option_casesOn
          | _     => ``statePresMeta_option_casesOn
        return mkAppN (mkConst lem) #[s, α, discr, fnArm, fs, pn, ps]
  -- Generic zero-splitter Ind.casesOn proof construction
  let discrType ← inferType discr
  let newMotive ← withLocalDeclD `x discrType fun x => do
    let eWithX := mkAppN (mkAppN (mkApp (mkApp (mkAppN (mkConst cname clevels) params) motive) x) alts) extraArgs
    mkLambdaFVars #[x] (mkPredApp kind s eWithX)
  let mut newAlts : Array Expr := Array.mkEmpty numCtors
  for j in [:numCtors] do
    let ctorName := indVal.ctors[j]!
    let ctorVal ← getConstInfoCtor ctorName
    let alt := alts[j]!
    let altTy ← inferType alt
    let newAlt ← forallBoundedTelescope altTy ctorVal.numFields fun xs _ => do
      let altBody := mkAppN (alt.beta xs) extraArgs
      let p ← synthByKind kind ctx s altBody
      mkLambdaFVars xs p
    newAlts := newAlts.push newAlt
  let newLevels := Level.zero :: clevels.tail!
  return mkAppN (mkApp (mkApp (mkAppN (mkConst cname newLevels) params) newMotive) discr) newAlts

private partial def synthEvalPresMeta (ctx : MetaSynthCtx) (s e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if e.isHeadBetaTarget then
    return ← synthEvalPresMeta ctx s e.headBeta
  if let .app (.fvar kid) arg := e then
    if let some hk := ctx.elseProofs[kid]? then
      return mkApp hk arg
  if let .letE n ty val body _ := e then
    return ← withLetDecl n ty val fun fvar => do
      let p ← synthEvalPresMeta ctx s (body.instantiate1 fvar)
      mkLetFVars #[fvar] p (generalizeNondepLet := false)
  let fn := e.getAppFn
  let args := e.getAppArgs
  if let .const cname clevels := fn then
    if cname == ``X86.EvalResult.pure && args.size == 3 then
      return mkApp3 (mkConst ``evalPresMeta_pure) s args[2]! (← synthStatePresMeta ctx s args[2]!)
    if cname == ``X86.EvalResult.fault && args.size == 4 then
      return mkApp4 (mkConst ``evalPresMeta_fault) s args[2]! args[3]! (← synthStatePresMeta ctx s args[2]!)
    if cname == ``X86.EvalResult.mk && args.size == 6 then
      return mkAppN (mkConst ``evalPresMeta_mk) #[s, args[2]!, args[3]!, args[4]!, args[5]!, ← synthStatePresMeta ctx s args[2]!]
    if cname == ``ite && args.size == 5 then
      let pt ← synthEvalPresMeta ctx s args[3]!
      let pe ← synthEvalPresMeta ctx s args[4]!
      return mkAppN (mkConst ``evalPresMeta_ite) #[s, args[1]!, args[2]!, args[3]!, args[4]!, pt, pe]
    if cname == ``dite && args.size == 5 then
      let c := args[1]!
      let pt ← withLocalDeclD `hc c fun hc => do
        mkLambdaFVars #[hc] (← synthEvalPresMeta ctx s (args[3]!.beta #[hc]))
      let pe ← withLocalDeclD `hnc (mkNot c) fun hnc => do
        mkLambdaFVars #[hnc] (← synthEvalPresMeta ctx s (args[4]!.beta #[hnc]))
      return mkAppN (mkConst ``evalPresMeta_dite) #[s, c, args[2]!, args[3]!, args[4]!, pt, pe]
    if cname == ``cond && args.size == 4 then
      let pt ← synthEvalPresMeta ctx s args[2]!
      let pe ← synthEvalPresMeta ctx s args[3]!
      return mkAppN (mkConst ``evalPresMeta_cond) #[s, args[1]!, args[2]!, args[3]!, pt, pe]
    if (← isMatcher cname) || isSparseCasesOnName cname then
      match ← reduceMatcher? e with
      | .reduced e' => return ← synthEvalPresMeta ctx s e'
      | _ =>
        if let some e' ← unfoldConstHead e then
          return ← synthEvalPresMeta ctx s e'
    let env ← getEnv
    if isCasesOnName env cname then
      return ← synthCasesOn .eval ctx s cname clevels args
    if isRecName env cname then
      return ← synthRec .eval ctx s cname clevels args
    if isEvalHelperName cname then
      if let some e' ← unfoldConstHead e then
        return ← synthEvalPresMeta ctx s e'
  throwError "solve_meta: unsupported eval term {e}"

end

end

local elab "solve_meta" : tactic => do
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.withContext do
    let target ← goal.getType
    let target := target.consumeMData
    let fn := target.getAppFn
    let args := target.getAppArgs
    if fn.isConstOf ``EvalPresMeta && args.size == 2 then
      let proof ← synthEvalPresMeta {} args[0]! args[1]!
      goal.assign proof
    else if fn.isConstOf ``StatePresMeta && args.size == 2 then
      let proof ← synthStatePresMeta {} args[0]! args[1]!
      goal.assign proof
    else
      throwError "solve_meta: expected EvalPresMeta or StatePresMeta goal, got {target}"

public section

private theorem evalCmpxchg16b_preserves_meta (addr : MemAddr) (len : Nat) (s : X86.State) :
    EvalPresMeta s (X86.evalCmpxchg16b addr len s) := by
  unfold X86.evalCmpxchg16b; dsimp only
  split
  · solve_meta
  · split
    · solve_meta
    · split
      · solve_meta
      · split
        · solve_meta
        · rename_i hcw
          have hcw' : s.mem.canWrite (X86.evalAddr s addr len) 16 = true := by
            cases h : s.mem.canWrite (X86.evalAddr s addr len) 16 <;> simp_all
          split
          · exact ⟨by
              dsimp only [EvalResult.pure, CpuState.setRip, CpuState.setRFlags, CpuState.setMem]
              rw [write128_eq_wb]
              exact memMetaEq_writeBytes (by simpa [AsmCore.leBytes128, AsmCore.leBytes64] using hcw'), rfl⟩
          · solve_meta

private theorem evalVexMaskmovStore_preserves_meta (w : VexWidth) (kind : VexMaskmovKind)
    (addr : MemAddr) (mask src : XmmReg) (len : Nat) (s : X86.State) :
    EvalPresMeta s (X86.evalVexMaskmovStore w kind addr mask src len s) := by
  unfold X86.evalVexMaskmovStore; dsimp only
  split
  · solve_meta
  · have hgo : ∀ (k i : Nat) (mem m' : X86.Memory),
        w.bytes / kind.elemBytes - i ≤ k →
        X86.evalVexMaskmovStore.go (X86.evalAddr s addr len) (X86.readVexReg w mask s)
          (X86.readVexReg w src s) kind.elemBytes (kind.elemBytes * 8)
          (if kind.elemBytes == 4 then OpSize.D32 else OpSize.Q64)
          (w.bytes / kind.elemBytes) i mem = .ok m' →
        MemMetaEq mem m' := by
      intro k
      induction k with
      | zero =>
        intro i mem m' hk hres
        unfold X86.evalVexMaskmovStore.go at hres
        split at hres
        · omega
        · injection hres with hm; subst hm; exact MemMetaEq.refl mem
      | succ k ih =>
        intro i mem m' hk hres
        unfold X86.evalVexMaskmovStore.go at hres
        split at hres
        · split at hres
          · dsimp only [] at hres
            split at hres
            · cases hres
            · rename_i m1 hw
              exact (writeOpSize_memMetaEq hw).trans (ih (i + 1) m1 m' (by omega) hres)
          · exact ih (i + 1) mem m' (by omega) hres
        · injection hres with hm; subst hm; exact MemMetaEq.refl mem
    split
    · solve_meta
    · rename_i m' hres
      exact ⟨hgo (w.bytes / kind.elemBytes) 0 s.mem m' (Nat.le_refl _) hres, rfl⟩

private theorem evalEvexCompressExpand_preserves_meta (isComp : Bool) (sz : SseElemSize)
    (w : VecWidth) (dst src : ZmmRm) (mask : EvexMask) (len : Nat) (s : X86.State) :
    EvalPresMeta s (X86.evalEvexCompressExpand isComp sz w dst src mask len s) := by
  unfold X86.evalEvexCompressExpand; dsimp only
  split
  · solve_meta
  · cases isComp with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases dst with
      | mem _ => solve_meta
      | reg _ => solve_meta
    | true =>
      simp only [↓reduceIte]
      cases src with
      | mem _ => solve_meta
      | reg _ =>
        cases dst with
        | reg _ => solve_meta
        | mem addr =>
          dsimp only []
          split
          · solve_meta
          · split
            · solve_meta
            · have hwd : ∀ (cnt : Nat) (va : BitVec 64) (dense : BitVec 512) (fuel k : Nat)
                  (mem : X86.Memory),
                  cnt - k ≤ fuel →
                  MemMetaEq mem
                    (X86.evalEvexCompressExpand.writeDense sz sz.bits cnt dense va k mem) := by
                intro cnt va dense fuel
                induction fuel with
                | zero =>
                  intro k mem hle
                  unfold X86.evalEvexCompressExpand.writeDense
                  split
                  · omega
                  · exact MemMetaEq.refl mem
                | succ fuel ih =>
                  intro k mem hle
                  unfold X86.evalEvexCompressExpand.writeDense
                  split
                  · dsimp only []
                    split
                    · rename_i mNext hw'
                      exact (writeOpSize_memMetaEq hw').trans (ih (k + 1) mNext (by omega))
                    · exact MemMetaEq.refl mem
                  · exact MemMetaEq.refl mem
              exact ⟨hwd (X86.evexMaskPopcount s mask (w.bytes / sz.bytes)) (X86.evalAddr s addr len)
                _ (X86.evexMaskPopcount s mask (w.bytes / sz.bytes)) 0 s.mem (Nat.le_refl _), rfl⟩

private theorem evalAlu_preserves_meta (op : AluOp) (sz : OpSize) (dst : RmOperand)
    (src : Operand) (len : Nat) (s : X86.State) :
    EvalPresMeta s (X86.evalAlu op sz dst src len s) := by solve_meta

private theorem evalMulDiv_preserves_meta (op : MulDivOp) (sz : OpSize) (src : RmOperand)
    (len : Nat) (s : X86.State) :
    EvalPresMeta s (X86.evalMulDiv op sz src len s) := by solve_meta

private theorem evalShift_preserves_meta (op : ShiftOp) (sz : OpSize) (dst : RmOperand)
    (cnt : ShiftCount) (len : Nat) (s : X86.State) :
    EvalPresMeta s (X86.evalShift op sz dst cnt len s) := by solve_meta

private theorem evalShldShrd_preserves_meta (isLeft : Bool) (sz : OpSize) (dst : RmOperand)
    (src : Reg64) (cnt : ShiftCount) (len : Nat) (s : X86.State) :
    EvalPresMeta s (X86.evalShldShrd isLeft sz dst src cnt len s) := by solve_meta

private theorem evalSseCvt_preserves_meta (op : SseCvtOp) (dst : XmmReg) (src : XmmRm)
    (len : Nat) (s : X86.State) :
    EvalPresMeta s (X86.evalSseCvt op dst src len s) := by solve_meta

private theorem evalVexCvt_preserves_meta (w : VexWidth) (op : SseCvtOp) (dst : XmmReg)
    (src : XmmRm) (len : Nat) (s : X86.State) :
    EvalPresMeta s (X86.evalVexCvt w op dst src len s) := by solve_meta

private theorem evalVexFma_preserves_meta (kind : FmaKind) (order : FmaOrder) (shape : FmaShape)
    (dst src1 : XmmReg) (src2 : XmmRm) (len : Nat) (s : X86.State) :
    EvalPresMeta s (X86.evalVexFma kind order shape dst src1 src2 len s) := by solve_meta

private theorem evalEvexUnary_preserves_meta (op : EvexUnaryOp) (w : VecWidth) (dst : ZmmReg)
    (src : ZmmRm) (imm : BitVec 8) (mask : EvexMask) (len : Nat) (s : X86.State) :
    EvalPresMeta s (X86.evalEvexUnary op w dst src imm mask len s) := by solve_meta

private theorem evalEvexBin_preserves_meta (op : EvexBinOp) (w : VecWidth) (dst src1 : ZmmReg)
    (src2 : ZmmRm) (mask : EvexMask) (len : Nat) (s : X86.State) :
    EvalPresMeta s (X86.evalEvexBin op w dst src1 src2 mask len s) := by solve_meta

private theorem evalEvexBinImm_preserves_meta (op : EvexBinImmOp) (w : VecWidth)
    (dst src1 : ZmmReg) (src2 : ZmmRm) (imm : BitVec 8) (mask : EvexMask) (len : Nat)
    (s : X86.State) :
    EvalPresMeta s (X86.evalEvexBinImm op w dst src1 src2 imm mask len s) := by solve_meta

private theorem evalEvexTernary_preserves_meta (op : EvexTernaryOp) (w : VecWidth)
    (dst src1 : ZmmReg) (src2 : ZmmRm) (imm : BitVec 8) (mask : EvexMask) (len : Nat)
    (s : X86.State) :
    EvalPresMeta s (X86.evalEvexTernary op w dst src1 src2 imm mask len s) := by solve_meta

private theorem evalEvexLaneXfer_preserves_meta (isExtract : Bool) (op : EvexLaneXferOp)
    (w : VecWidth) (dst : ZmmRm) (src1 : ZmmReg) (src2 : ZmmRm) (imm : BitVec 8)
    (mask : EvexMask) (len : Nat) (s : X86.State) :
    EvalPresMeta s (X86.evalEvexLaneXfer isExtract op w dst src1 src2 imm mask len s) := by
  solve_meta

private theorem execInstPure_preserves_meta (inst : X86.Instr) (len : Nat) (s : X86.State)
    (hnsvc : inst ≠ .syscall) :
    MemMetaEq s.mem (X86.execInstPure inst len s).state.mem ∧
    (X86.execInstPure inst len s).state.os = s.os := by
  change EvalPresMeta s (X86.execInstPure inst len s)
  cases inst with
  | syscall => exact absurd rfl hnsvc
  | alu op sz dst src => exact evalAlu_preserves_meta op sz dst src len s
  | lockAlu op sz addr src => exact evalAlu_preserves_meta op sz (.mem addr) src len s
  | mulDiv op sz src => exact evalMulDiv_preserves_meta op sz src len s
  | shift op sz dst cnt => exact evalShift_preserves_meta op sz dst cnt len s
  | shld sz dst src cnt => exact evalShldShrd_preserves_meta true sz dst src cnt len s
  | shrd sz dst src cnt => exact evalShldShrd_preserves_meta false sz dst src cnt len s
  | sseCvt op dst src => exact evalSseCvt_preserves_meta op dst src len s
  | vexCvt w op dst src => exact evalVexCvt_preserves_meta w op dst src len s
  | vexFma kind order shape dst src1 src2 =>
    exact evalVexFma_preserves_meta kind order shape dst src1 src2 len s
  | evexUnary op w dst src imm mask =>
    exact evalEvexUnary_preserves_meta op w dst src imm mask len s
  | evexBin op w dst src1 src2 mask =>
    exact evalEvexBin_preserves_meta op w dst src1 src2 mask len s
  | evexBinImm op w dst src1 src2 imm mask =>
    exact evalEvexBinImm_preserves_meta op w dst src1 src2 imm mask len s
  | evexTernary op w dst src1 src2 imm mask =>
    exact evalEvexTernary_preserves_meta op w dst src1 src2 imm mask len s
  | evexLaneXfer isExtract op w dst src1 src2 imm mask =>
    exact evalEvexLaneXfer_preserves_meta isExtract op w dst src1 src2 imm mask len s
  | cmpxchg16b addr | lockCmpxchg16b addr => exact evalCmpxchg16b_preserves_meta addr len s
  | vexMoveStore w _ _ _ => cases w <;> solve_meta
  | vexMaskmovStore w kind addr mask src => exact evalVexMaskmovStore_preserves_meta w kind addr mask src len s
  | evexCompressExpand isComp sz w dst src mask => exact evalEvexCompressExpand_preserves_meta isComp sz w dst src mask len s
  | _ => solve_meta

private theorem step_noSyscalls_preserves_meta {s s' : X86.State}
    (hs : X86.Step Program.noSyscalls s s') :
    MemMetaEq s.mem s'.mem ∧ s'.os = s.os := by
  cases hs with
  | exec _ _ hnsvc _ hagree =>
    rcases hagree with ⟨_, _, _, _, _, _, _, _, _, hmem, _, _, hos⟩
    rw [hmem, hos]
    exact execInstPure_preserves_meta _ _ s hnsvc
  | exec_nondet _ _ _ hhw =>
    obtain ⟨hm, ho, _⟩ := X86.Model.nondetHwStep_preserves hhw
    rw [hm, ho]; exact ⟨MemMetaEq.refl _, rfl⟩
  | exec_svc _ _ hsvc =>
    rcases hsvc with ⟨sRaw, rcx', r11', hrel, rfl⟩
    have hsRaw : sRaw = X86.noSyscalls (X86.syscallPreState _ s) := hrel
    subst hsRaw
    have hmem_eq : ∀ (pre : X86.State),
        (X86.wrapSvcState pre (X86.noSyscalls pre)).mem = pre.mem := by
      intro pre
      cases hm : pre.mem with
      | mk cells =>
        simp only [X86.wrapSvcState, X86.noSyscalls, CpuState.setStatus, hm]
        congr 1; funext a
        cases hc : cells a with
        | none => rfl
        | some c =>
          rcases c with ⟨op, b⟩
          cases op with
          | none => rfl
          | some pv =>
            rcases pv with ⟨p, v⟩
            dsimp only; cases p.frozen <;> rfl
    simp only [CpuState.writeReg64, hmem_eq, X86.syscallPreState]
    exact ⟨MemMetaEq.refl _, rfl⟩
  | halt_unmapped _ _ _ => exact ⟨MemMetaEq.refl _, rfl⟩
  | extern _ hext _ =>
    simp [Program.noSyscalls, Program.pureWithSvc, CpuProgram.ofSvc,
      CpuProgram.externAt?, CpuProgram.hookAtOff?] at hext
  | extern_fault _ hext _ =>
    simp [Program.noSyscalls, Program.pureWithSvc, CpuProgram.ofSvc,
      CpuProgram.externAt?, CpuProgram.hookAtOff?] at hext

private theorem stepReachesTrace_noSyscalls_with_meta
    {done : X86.State → List X86.Effect → Prop} {s0 : X86.State} {tr : List X86.Effect}
    (hr : X86.StepReachesTrace Program.noSyscalls done s0 tr) :
    X86.StepReachesTrace Program.noSyscalls
      (fun sf eff => done sf eff ∧ MemMetaEq s0.mem sf.mem ∧ sf.os = s0.os) s0 tr := by
  induction hr with
  | here hd => exact .here ⟨hd, MemMetaEq.refl _, rfl⟩
  | step hrun hprog _ ih =>
    refine .step hrun hprog fun s' hs' => ?_
    have ⟨hm1, ho1⟩ := step_noSyscalls_preserves_meta hs'
    have hsub := ih s' hs'
    have hmono : ∀ {d1 d2 : X86.State → List X86.Effect → Prop} {st t},
        (∀ sf e, d1 sf e → d2 sf e) →
        X86.StepReachesTrace Program.noSyscalls d1 st t →
        X86.StepReachesTrace Program.noSyscalls d2 st t := by
      intro d1 d2 st t himp h
      induction h with
      | here hd => exact .here (himp _ _ hd)
      | step hr0 hp0 _ ih0 => exact .step hr0 hp0 ih0
    exact hmono (fun sf e ⟨hd, hm2, ho2⟩ => ⟨hd, hm1.trans hm2, ho2.trans ho1⟩) hsub

private theorem stepReachesTrace_prepend_to_modelStepReaches_noSyscalls
    {done : X86.State → List X86.Effect → Prop} {s0 : X86.State} {tr0 eff0 : List X86.Effect}
    (hr : X86.StepReachesTrace Program.noSyscalls done s0 eff0) :
    SpecsX86.ModelStepReaches .classicCt SpecsX86.EnvModel.noSyscalls ()
      (fun sf tr => ∃ eff, tr = tr0 ++ eff ∧ done sf eff) s0 (tr0 ++ eff0) := by
  induction hr with
  | here hd => exact .here ⟨_, rfl, hd⟩
  | step hrun hprog _ ih =>
    refine .step hrun hprog fun s' hs' => ?_
    simpa [List.append_assoc, SpecsX86.EnvModel.noSyscalls, SpecsX86.EnvModel.ofProgram,
      SpecsX86.LeakageModel.stepEffects] using ih s' hs'

/-- Direct two-phase `X86.ReachesEff` adequacy bridge for `SpecsX86.ComputesCTDeclass .classicCt
    EnvModel.noSyscalls` across a single `.branch invert` cut at `cutRip`. Automatically frames
    caller heap `R`, exclusive SysV return slot `(cenv.rsp ↦₆₄ cenv.retAddr)`, and TLS bases
    `fsBase`/`gsBase` across both phases with zero raw `Step` unrolling. -/
theorem computesCTDeclass_of_single_branch_reachesEff_classicCt
    {Layout Pub : Type} {Sec Out : Pub → Type}
    (codeLoaded : X86.Memory → Prop) (entry_rip : BitVec 64)
    (f : (p : Pub) → Sec p → Out p)
    (bOf : (p : Pub) → Sec p → Bool)
    (enc : SpecsX86.FnEncoding Layout Pub Sec Out)
    (cutRip : BitVec 64) (invert : Bool)
    {frozenDom : BitVec 64 → Bool} {ctx : X86.SepProp}
    {entryInv : X86.State → Prop}
    (htotal : enc.TotalOnSecrets .classicCt SpecsX86.EnvModel.noSyscalls codeLoaded entry_rip entryInv)
    (hinv_wf : ∀ s0, entryInv s0 → SpecsX86.WellFormedEntry s0)
    (hcode_meta : ∀ m1 m2, codeLoaded m1 → MemMetaEq m1 m2 → codeLoaded m2)
    (hfrozen : ∀ m, codeLoaded m → ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false)
    (hctx : ∀ m, codeLoaded m → X86.Entails (X86.memPool m frozenDom) (X86.bupd ctx))
    (t1Of : SpecsX86.CallEnv → Layout → Pub → List X86.Effect)
    (t2Of : SpecsX86.CallEnv → Layout → Pub → Bool → List X86.Effect)
    (Mid : SpecsX86.CallEnv → Layout → (p : Pub) → Sec p → X86.State → X86.State →
      AtomSep.GroundHeap → Prop)
    (ht1_av : ∀ cenv loc p, traceAvoidsSites [(cutRip, .branch invert)] (t1Of cenv loc p))
    (ht2_av : ∀ cenv loc p b, traceAvoidsSites [(cutRip, .branch invert)] (t2Of cenv loc p b))
    (hPhase1 :
      ∀ (cenv : SpecsX86.CallEnv) (loc : Layout) (p : Pub),
        enc.validLayout cenv.rsp loc p →
        ∀ (s : Sec p) (s0 : X86.State) (h_pre : SpecsX86.Heap),
          SpecsX86.CtEntryOk .classicCt codeLoaded entry_rip entryInv cenv s0 →
          (enc.pre loc p s s0).holds h_pre →
          ∃ (P_pre : X86.SepProp)
            (P_reg1 : BitVec 64 → X86Regs → Prop)
            (R_mid : BitVec 64 → X86Regs → X86.SepProp),
            (∀ pc' rb', X86.SepNoStop (R_mid pc' rb')) ∧
            X86.GroundHoldsExact (toGroundHeap h_pre) P_pre ∧
            X86.ReachesEff Program.noSyscalls (fun _ _ => False) entry_rip
              (X86.sepConj ctx
                (X86.sepConj (X86.regsOwn (X86Regs.ofState s0))
                  (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr)
                    (X86.sepConj P_pre
                      (X86.sepConj X86.ctUnboundedCtx (X86.ctTraceOwn []))))))
              (fun pc' =>
                X86.sepExists fun rb' =>
                  X86.sepConj (X86.pure (pc' = cutRip ∧ P_reg1 pc' rb'))
                    (X86.sepConj (X86.regsOwn rb')
                      (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr)
                        (X86.sepConj (R_mid pc' rb') (X86.ctTraceOwn (t1Of cenv loc p)))))) ∧
            (∀ (st_cut : X86.State) (h_mid : AtomSep.GroundHeap),
              st_cut.status = .Running →
              st_cut.rip = cutRip →
              P_reg1 cutRip (X86Regs.ofState st_cut) →
              st_cut.fsBase = s0.fsBase →
              st_cut.gsBase = s0.gsBase →
              codeLoaded st_cut.mem →
              X86.GroundHoldsAt st_cut h_mid (R_mid cutRip (X86Regs.ofState st_cut)) →
              (∃ inst insnLen actual nextRip takenTarget,
                Program.noSyscalls.fetchMem st_cut.mem cutRip = some (inst, insnLen) ∧
                SpecsX86.condBranchInfo? st_cut inst insnLen = some (actual, nextRip, takenTarget) ∧
                actual = (bOf p s != invert)) ∧
              Mid cenv loc p s s0 st_cut h_mid))
    (hPhase2 :
      ∀ (cenv : SpecsX86.CallEnv) (loc : Layout) (p : Pub),
        enc.validLayout cenv.rsp loc p →
        ∀ (b : Bool), (∃ s : Sec p, bOf p s = b) →
        ∀ (s : Sec p) (s0 st_cut : X86.State) (h_mid : AtomSep.GroundHeap)
          (inst : X86.Instr) (insnLen : Nat) (actual : Bool) (nextRip takenTarget : BitVec 64),
          SpecsX86.CtEntryOk .classicCt codeLoaded entry_rip entryInv cenv s0 →
          Mid cenv loc p s s0 st_cut h_mid →
          st_cut.status = .Running → st_cut.rip = cutRip →
          st_cut.fsBase = s0.fsBase → st_cut.gsBase = s0.gsBase →
          Program.noSyscalls.fetchMem st_cut.mem cutRip = some (inst, insnLen) →
          SpecsX86.condBranchInfo? st_cut inst insnLen = some (actual, nextRip, takenTarget) →
          actual = (bOf p s != invert) →
          let taken := b != invert
          let startRip := if taken then takenTarget else nextRip
          ∃ (h_mid_use : AtomSep.GroundHeap)
            (P_mid : X86.SepProp)
            (P_reg2 : BitVec 64 → X86Regs → Prop)
            (R_post : BitVec 64 → X86Regs → X86.SepProp),
            (∀ pc' rb', X86.SepNoStop (R_post pc' rb')) ∧
            h_mid_use.Sub h_mid ∧
            X86.GroundHoldsExact h_mid_use P_mid ∧
            X86.ReachesEff Program.noSyscalls (fun _ _ => False) startRip
              (X86.sepConj ctx
                (X86.sepConj (X86.regsOwn (X86Regs.ofState st_cut))
                  (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr)
                    (X86.sepConj P_mid
                      (X86.sepConj X86.ctUnboundedCtx (X86.ctTraceOwn []))))))
              (fun pc' =>
                X86.sepExists fun rb' =>
                  X86.sepConj (X86.pure (P_reg2 pc' rb'))
                    (X86.sepConj (X86.regsOwn rb')
                      (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr)
                        (X86.sepConj (R_post pc' rb') (X86.ctTraceOwn (t2Of cenv loc p b)))))) ∧
            (∀ (sf : X86.State) (h_post : AtomSep.GroundHeap),
              sf.status = .Running →
              P_reg2 sf.rip (X86Regs.ofState sf) →
              sf.fsBase = s0.fsBase →
              sf.gsBase = s0.gsBase →
              X86.GroundHoldsAt sf h_post (R_post sf.rip (X86Regs.ofState sf)) →
              sf.rip = cenv.retAddr ∧
              RegsCallingConventionPreserved s0 (X86Regs.ofState sf) ∧
              (bOf p s = b →
                ∃ h_spec : AtomSep.GroundHeap,
                  h_spec.Sub h_post ∧ (enc.post loc p s (f p s) s0 sf).holds (ofGroundHeap h_spec)))) :
    SpecsX86.ComputesCTDeclass .classicCt SpecsX86.EnvModel.noSyscalls codeLoaded entry_rip f
      (fun p s => [.bit (bOf p s)]) enc .sysv entryInv := by
  let CutInv : SpecsX86.CallEnv → Layout → (p : Pub) → Sec p → SpecsX86.SepProp →
      X86.State → X86.State → Prop :=
    fun cenv loc p s R s0 st_cut =>
      SpecsX86.CtEntryOk .classicCt codeLoaded entry_rip entryInv cenv s0 ∧
      st_cut.fsBase = s0.fsBase ∧
      st_cut.gsBase = s0.gsBase ∧
      MemMetaEq s0.mem st_cut.mem ∧
      st_cut.os = s0.os ∧
      ∃ (h_ret1 h_mid : AtomSep.GroundHeap) (h_R : SpecsX86.Heap),
        R.holds h_R ∧
        (cenv.rsp ↦₆₄ cenv.retAddr).holds (ofGroundHeap h_ret1) ∧
        h_ret1.Disjoint h_mid ∧
        (h_ret1.union h_mid).Disjoint (toGroundHeap h_R) ∧
        ((h_ret1.union h_mid).union (toGroundHeap h_R)).Matches st_cut.mem ∧
        Mid cenv loc p s s0 st_cut h_mid
  refine computesCTDeclass_of_single_branch cutRip invert htotal CutInv ?_
  intro cenv loc p hvl
  refine ⟨t1Of cenv loc p, ht1_av cenv loc p, ?_, ?_⟩
  · -- Phase 1
    intro s R s0 hentry hsat
    rcases hsat with ⟨h_all, h_holds, h_matches⟩
    rcases h_holds with ⟨h_ret, h_rest, hd_ret_rest, rfl, h_ret_holds, h_pre_R⟩
    rcases h_pre_R with ⟨h_pre, h_R, hd_pre_R, rfl, h_pre_holds, h_R_holds⟩
    obtain ⟨hsysv, hcenv, _, hinv, hcode⟩ := hentry
    have hwf := hinv_wf s0 hinv
    have hva : ∀ a : BitVec 64, (s0.mem.perm a).mapped = true → a.toNat < X86_USER_VA_LIMIT.toNat :=
      hwf.1
    have hsig := wellFormedEntry_hsig hwf
    obtain ⟨P_pre, P_reg1, R_mid, hns_Rmid, hPpre_ex, hreach1, hmid_ex⟩ :=
      hPhase1 cenv loc p hvl s s0 h_pre ⟨hsysv, hcenv, trivial, hinv, hcode⟩ h_pre_holds
    let g_ret := toGroundHeap h_ret
    let g_pre := toGroundHeap h_pre
    let g_R := toGroundHeap h_R
    have hd_ret_preR : g_ret.Disjoint (g_pre.union g_R) := by
      rw [← toGroundHeap_union]; exact toGroundHeap_disjoint hd_ret_rest
    have hd_pre_R' : g_pre.Disjoint g_R := toGroundHeap_disjoint hd_pre_R
    have hd_ret_pre : g_ret.Disjoint g_pre :=
      AtomSep.GroundHeap.disjoint_symm
        (groundHeap_disjoint_union_right_fst (AtomSep.GroundHeap.disjoint_symm hd_ret_preR))
    have hd_ret_R : g_ret.Disjoint g_R :=
      AtomSep.GroundHeap.disjoint_symm
        (groundHeap_disjoint_union_right_snd hd_pre_R' (AtomSep.GroundHeap.disjoint_symm hd_ret_preR))
    have hd_pre_frame : (g_ret.union g_pre).Disjoint g_R := by
      refine ⟨fun a => ?_, fun γ => ?_, fun γ k => ?_, fun γ m k v h => ?_⟩
      · simp only [AtomSep.GroundHeap.union]
        cases hr : g_ret.phys a with
        | none => exact hd_pre_R'.1 a
        | some _ =>
          rcases hd_ret_R.1 a with h | h | ⟨b, hrb, hRb⟩
          · rw [h] at hr; cases hr
          · exact Or.inr (Or.inl h)
          · rw [hrb] at hr; cases hr; exact Or.inr (Or.inr ⟨b, rfl, hRb⟩)
      · simp only [AtomSep.GroundHeap.union]
        cases hr : g_ret.auth γ with
        | none => exact hd_pre_R'.2.1 γ
        | some _ =>
          rcases hd_ret_R.2.1 γ with h | h
          · rw [h] at hr; cases hr
          · exact Or.inr h
      · simp only [AtomSep.GroundHeap.union]
        cases hr : g_ret.frag γ k with
        | none => exact hd_pre_R'.2.2.1 γ k
        | some _ =>
          rcases hd_ret_R.2.2.1 γ k with h | h
          · rw [h] at hr; cases hr
          · exact Or.inr h
      · rcases h with ⟨hua, hRf⟩ | ⟨hRa, huf⟩
        · simp only [AtomSep.GroundHeap.union] at hua
          cases hr : g_ret.auth γ with
          | some _ => rw [hr] at hua; cases hua; exact hd_ret_R.2.2.2 γ m k v (Or.inl ⟨hr, hRf⟩)
          | none => rw [hr] at hua; exact hd_pre_R'.2.2.2 γ m k v (Or.inl ⟨hua, hRf⟩)
        · simp only [AtomSep.GroundHeap.union] at huf
          cases hr : g_ret.frag γ k with
          | some _ => rw [hr] at huf; cases huf; exact hd_ret_R.2.2.2 γ m k v (Or.inr ⟨hRa, hr⟩)
          | none => rw [hr] at huf; exact hd_pre_R'.2.2.2 γ m k v (Or.inr ⟨hRa, huf⟩)
    have hm_all : ((g_ret.union g_pre).union g_R).Matches s0.mem := by
      rw [groundHeap_union_assoc]
      have hm0 := toGroundHeap_matches h_matches
      rw [toGroundHeap_union, toGroundHeap_union] at hm0
      exact hm0
    have hret_pre_ex :
        X86.GroundHoldsExact (g_ret.union g_pre)
          (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr) P_pre) :=
      X86.GroundHoldsExact.sep hd_ret_pre (groundHoldsExact_retSlot h_ret_holds) hPpre_ex
    have hm_ret_pre : (g_ret.union g_pre).Matches s0.mem :=
      AtomSep.GroundHeap.matches_union_left hd_pre_frame hm_all
    let F_tls : X86.SepProp := X86.sepConj (X86.fsBaseOwn s0.fsBase) (X86.gsBaseOwn s0.gsBase)
    have hpre_at :
        X86.GroundHoldsAt s0 (g_ret.union g_pre)
          (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr) (X86.sepConj P_pre F_tls)) := by
      have hdisj_emp : (g_ret.union g_pre).Disjoint AtomSep.GroundHeap.empty :=
        ⟨fun _ => Or.inr (Or.inl rfl), fun _ => Or.inr rfl, fun _ _ => Or.inr rfl,
         fun _ _ _ _ h => by rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h⟩
      have hunion_emp : (g_ret.union g_pre).union AtomSep.GroundHeap.empty = g_ret.union g_pre := by
        cases hgp : g_ret.union g_pre with
        | mk p1 a1 f1 =>
          refine AtomSep.GroundHeap.ext ?_ ?_ ?_
          · funext a; simp only [AtomSep.GroundHeap.union, AtomSep.GroundHeap.empty]; cases p1 a <;> rfl
          · funext γ; simp only [AtomSep.GroundHeap.union, AtomSep.GroundHeap.empty]; cases a1 γ <;> rfl
          · funext γ k; simp only [AtomSep.GroundHeap.union, AtomSep.GroundHeap.empty]; cases f1 γ k <;> rfl
      have hcomb := X86.GroundHoldsExact.sep_holdsAt hdisj_emp hm_ret_pre hret_pre_ex
        (X86.GroundHoldsAt.fsBase_gsBase_full_holdsAt hva hsig)
      rw [hunion_emp] at hcomb
      exact X86.GroundHoldsAt.entails (by rw [X86.sepConj_assoc]; exact X86.Entails.rfl) hcomb
    have hreach1_framed :
        X86.ReachesEff Program.noSyscalls (fun _ _ => False) entry_rip
          (X86.sepConj ctx
            (X86.sepConj (X86.regsOwn (X86Regs.ofState s0))
              (X86.sepConj
                (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr) (X86.sepConj P_pre F_tls))
                (X86.sepConj X86.ctUnboundedCtx (X86.ctTraceOwn [])))))
          (fun pc' =>
            X86.sepExists fun rb' =>
              X86.sepConj (X86.pure (pc' = cutRip ∧ P_reg1 pc' rb'))
                (X86.sepConj (X86.regsOwn rb')
                  (X86.sepConj
                    (X86.sepConj (X86.fsBaseOwn s0.fsBase)
                      (X86.sepConj (X86.gsBaseOwn s0.gsBase)
                        (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr) (R_mid pc' rb'))))
                    (X86.ctTraceOwn (t1Of cenv loc p))))) := by
      have hf := X86.ReachesEff.frame (F := F_tls) hreach1
      refine X86.ReachesEff.conseq ?_ hf ?_
      · have hswap :
            X86.sepConj
              (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr) (X86.sepConj P_pre F_tls))
              (X86.sepConj X86.ctUnboundedCtx (X86.ctTraceOwn [])) =
            X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr)
              (X86.sepConj P_pre
                (X86.sepConj (X86.sepConj X86.ctUnboundedCtx (X86.ctTraceOwn [])) F_tls)) := by
          rw [X86.sepConj_assoc, X86.sepConj_assoc, X86.sepConj_comm F_tls]
        rw [hswap]; simp only [X86.sepConj_assoc]; exact X86.Entails.rfl
      · intro pc'
        rw [X86.sepConj_comm _ F_tls, X86.sepExists_sepConj_right]
        refine X86.sepExists_elim fun rb' => X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
        have hpost_eq :
            X86.sepConj F_tls
              (X86.sepConj (X86.pure (pc' = cutRip ∧ P_reg1 pc' rb'))
                (X86.sepConj (X86.regsOwn rb')
                  (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr)
                    (X86.sepConj (R_mid pc' rb') (X86.ctTraceOwn (t1Of cenv loc p)))))) =
            X86.sepConj (X86.pure (pc' = cutRip ∧ P_reg1 pc' rb'))
              (X86.sepConj (X86.regsOwn rb')
                (X86.sepConj
                  (X86.sepConj (X86.fsBaseOwn s0.fsBase)
                    (X86.sepConj (X86.gsBaseOwn s0.gsBase)
                      (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr) (R_mid pc' rb'))))
                  (X86.ctTraceOwn (t1Of cenv loc p)))) := by
          rw [X86.sepConj_left_comm F_tls (X86.pure (pc' = cutRip ∧ P_reg1 pc' rb')),
              X86.sepConj_left_comm F_tls (X86.regsOwn rb')]
          dsimp only [F_tls]; simp only [X86.sepConj_assoc]
        rw [hpost_eq]; exact X86.Entails.rfl
    haveI : ∀ pc' rb', X86.SepNoStop
        (X86.sepConj (X86.fsBaseOwn s0.fsBase)
          (X86.sepConj (X86.gsBaseOwn s0.gsBase)
            (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr) (R_mid pc' rb')))) :=
      fun pc' rb' => by haveI := hns_Rmid pc' rb'; infer_instance
    have hsteps1 := stepReachesTrace_noSyscalls_with_meta
      (X86.ReachesEff.ground_adequacy_stepReachesTrace
        (prog := Program.noSyscalls) (s0 := s0) (entryPc := entry_rip)
        (h_pre := g_ret.union g_pre) (h_frame := g_R)
        (frozenDom := frozenDom) (ctx := ctx)
        (P_pre := X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr) (X86.sepConj P_pre F_tls))
        (P_reg := fun pc' rb' => pc' = cutRip ∧ P_reg1 pc' rb')
        (R_post := fun pc' rb' =>
          X86.sepConj (X86.fsBaseOwn s0.fsBase)
            (X86.sepConj (X86.gsBaseOwn s0.gsBase)
              (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr) (R_mid pc' rb'))))
        (ctPost := fun _ _ => t1Of cenv loc p)
        hsysv.2.1 hsysv.1 hva hsig hd_pre_frame hm_all
        (hfrozen s0.mem hcode) (hctx s0.mem hcode) hpre_at hreach1_framed)
    refine stepReachesTrace_to_modelStepReaches_noSyscalls ?_
    have hmono : ∀ {d1 d2 : X86.State → List X86.Effect → Prop} {st t},
        (∀ sf e, d1 sf e → d2 sf e) →
        X86.StepReachesTrace Program.noSyscalls d1 st t →
        X86.StepReachesTrace Program.noSyscalls d2 st t := by
      intro d1 d2 st t himp h
      induction h with
      | here hd => exact .here (himp _ _ hd)
      | step hr0 hp0 _ ih0 => exact .step hr0 hp0 ih0
    refine hmono ?_ hsteps1
    intro st_cut eff1 ⟨⟨h_post1, hrun1, ⟨hrip1, hPreg1⟩, hd_post1_R, hm_post1_R, hRmid_at, hct1⟩, hmeta1, hos1⟩
    obtain ⟨hfs1, hrest1⟩ := X86.GroundHoldsAt.peel_fsBase hRmid_at
    obtain ⟨hgs1, hrest2⟩ := X86.GroundHoldsAt.peel_gsBase hrest1
    obtain ⟨h_ret1, h_mid, hd_ret1_mid, hsub_rm, hret1_holds, hmid_only⟩ :=
      groundHoldsAt_peel_retSlot hrest2
    have hcode1 : codeLoaded st_cut.mem := hcode_meta s0.mem st_cut.mem hcode hmeta1
    have ⟨hbr_ex, hMid⟩ := hmid_ex st_cut h_mid hrun1 hrip1 (hrip1 ▸ hPreg1) hfs1 hgs1 hcode1 (hrip1 ▸ hmid_only)
    have hd_rm_R : (h_ret1.union h_mid).Disjoint g_R :=
      AtomSep.GroundHeap.sub_disjoint_left hsub_rm hd_post1_R
    have hm_rm_R : ((h_ret1.union h_mid).union g_R).Matches st_cut.mem :=
      AtomSep.GroundHeap.sub_union_matches_left hsub_rm hd_post1_R hm_post1_R
    exact ⟨⟨⟨hsysv, hcenv, trivial, hinv, hcode⟩, hfs1, hgs1, hmeta1, hos1,
      h_ret1, h_mid, h_R, h_R_holds, hret1_holds, hd_ret1_mid, hd_rm_R, hm_rm_R, hMid⟩,
      hrun1, hrip1, hbr_ex, hct1⟩
  · -- Phase 2
    intro b hb
    refine ⟨t2Of cenv loc p b, ⟨cenv.fsBase, cenv.gsBase, false, cenv.mxcsrCtrl⟩, .Running,
      ht2_av cenv loc p b, ?_⟩
    intro _ _ s R s0 st_cut tr₁ inst insnLen actual nextRip takenTarget
      hCut hrun1 hrip1 hfetch1 hbr1 hact1 htr₁
    rcases hCut with ⟨hentry, hfs1, hgs1, hmeta1, hos1,
      h_ret1, h_mid, h_R, h_R_holds, hret1_holds, hd_ret1_mid, hd_rm_R, hm_rm_R, hMid⟩
    obtain ⟨hsysv, hcenv, _, hinv, hcode⟩ := hentry
    have hwf := hinv_wf s0 hinv
    let taken := b != invert
    let t_cut : List X86.Effect := [.pc cutRip, .branch taken]
    let st_after := st_cut.setRip (if taken then takenTarget else nextRip)
    have hcode1 : codeLoaded st_cut.mem := hcode_meta s0.mem st_cut.mem hcode hmeta1
    have hva_aft : ∀ a : BitVec 64, (st_after.mem.perm a).mapped = true → a.toNat < X86_USER_VA_LIMIT.toNat := by
      intro a ha; exact hwf.1 a (by rwa [← hmeta1.1 a])
    have hsig_aft : (st_after.os.sigPending &&& ~~~st_after.os.sigMask) = 0#64 ∧
        (st_after.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧
        st_after.os.rlimits = {} := by
      have h0 := wellFormedEntry_hsig hwf
      simpa only [st_after, CpuState.setRip, hos1] using h0
    obtain ⟨h_mid_use, P_mid, P_reg2, R_post, hns_Rpost, hsub_mid, hPmid_ex, hreach2, hpost_ex⟩ :=
      hPhase2 cenv loc p hvl b hb s s0 st_cut h_mid inst insnLen actual nextRip takenTarget
        ⟨hsysv, hcenv, trivial, hinv, hcode⟩ hMid hrun1 hrip1 hfs1 hgs1 hfetch1 hbr1 hact1
    have hd_ret1_use : h_ret1.Disjoint h_mid_use :=
      AtomSep.GroundHeap.disjoint_symm
        (AtomSep.GroundHeap.sub_disjoint_left hsub_mid (AtomSep.GroundHeap.disjoint_symm hd_ret1_mid))
    have hsub_rm_use : (h_ret1.union h_mid_use).Sub (h_ret1.union h_mid) :=
      AtomSep.GroundHeap.sub_union (AtomSep.GroundHeap.sub_refl h_ret1) hsub_mid hd_ret1_mid
    have hd_rm_R_use : (h_ret1.union h_mid_use).Disjoint (toGroundHeap h_R) :=
      AtomSep.GroundHeap.sub_disjoint_left hsub_rm_use hd_rm_R
    have hm_rm_R_use : ((h_ret1.union h_mid_use).union (toGroundHeap h_R)).Matches st_after.mem :=
      AtomSep.GroundHeap.sub_union_matches_left hsub_rm_use hd_rm_R hm_rm_R
    have hret_mid_ex :
        X86.GroundHoldsExact (h_ret1.union h_mid_use)
          (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr) P_mid) := by
      have hret1_ex : X86.GroundHoldsExact h_ret1 (X86.retSlot cenv.rsp cenv.retAddr) := by
        have h := groundHoldsExact_retSlot hret1_holds
        rwa [toGroundHeap_ofGroundHeap] at h
      exact X86.GroundHoldsExact.sep hd_ret1_use hret1_ex hPmid_ex
    have hm_ret_mid : (h_ret1.union h_mid_use).Matches st_after.mem :=
      AtomSep.GroundHeap.matches_union_left hd_rm_R_use hm_rm_R_use
    let F_tls : X86.SepProp := X86.sepConj (X86.fsBaseOwn s0.fsBase) (X86.gsBaseOwn s0.gsBase)
    have hpre2_at :
        X86.GroundHoldsAt st_after (h_ret1.union h_mid_use)
          (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr) (X86.sepConj P_mid F_tls)) := by
      have hdisj_emp : (h_ret1.union h_mid_use).Disjoint AtomSep.GroundHeap.empty :=
        ⟨fun _ => Or.inr (Or.inl rfl), fun _ => Or.inr rfl, fun _ _ => Or.inr rfl,
         fun _ _ _ _ h => by rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h⟩
      have hunion_emp : (h_ret1.union h_mid_use).union AtomSep.GroundHeap.empty = h_ret1.union h_mid_use := by
        cases hgp : h_ret1.union h_mid_use with
        | mk p1 a1 f1 =>
          refine AtomSep.GroundHeap.ext ?_ ?_ ?_
          · funext a; simp only [AtomSep.GroundHeap.union, AtomSep.GroundHeap.empty]; cases p1 a <;> rfl
          · funext γ; simp only [AtomSep.GroundHeap.union, AtomSep.GroundHeap.empty]; cases a1 γ <;> rfl
          · funext γ k; simp only [AtomSep.GroundHeap.union, AtomSep.GroundHeap.empty]; cases f1 γ k <;> rfl
      have hfs_gs : X86.GroundHoldsAt st_after AtomSep.GroundHeap.empty F_tls := by
        have h := X86.GroundHoldsAt.fsBase_gsBase_full_holdsAt hva_aft hsig_aft
        simpa only [st_after, CpuState.setRip, hfs1, hgs1, F_tls] using h
      have hcomb := X86.GroundHoldsExact.sep_holdsAt hdisj_emp hm_ret_mid hret_mid_ex hfs_gs
      rw [hunion_emp] at hcomb
      exact X86.GroundHoldsAt.entails (by rw [X86.sepConj_assoc]; exact X86.Entails.rfl) hcomb
    have hregs_aft : X86Regs.ofState st_after = X86Regs.ofState st_cut := rfl
    have hreach2_framed :
        X86.ReachesEff Program.noSyscalls (fun _ _ => False) (if taken then takenTarget else nextRip)
          (X86.sepConj ctx
            (X86.sepConj (X86.regsOwn (X86Regs.ofState st_after))
              (X86.sepConj
                (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr) (X86.sepConj P_mid F_tls))
                (X86.sepConj X86.ctUnboundedCtx (X86.ctTraceOwn [])))))
          (fun pc' =>
            X86.sepExists fun rb' =>
              X86.sepConj (X86.pure (P_reg2 pc' rb'))
                (X86.sepConj (X86.regsOwn rb')
                  (X86.sepConj
                    (X86.sepConj (X86.fsBaseOwn s0.fsBase)
                      (X86.sepConj (X86.gsBaseOwn s0.gsBase)
                        (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr) (R_post pc' rb'))))
                    (X86.ctTraceOwn (t2Of cenv loc p b))))) := by
      rw [hregs_aft]
      have hf := X86.ReachesEff.frame (F := F_tls) hreach2
      refine X86.ReachesEff.conseq ?_ hf ?_
      · have hswap :
            X86.sepConj
              (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr) (X86.sepConj P_mid F_tls))
              (X86.sepConj X86.ctUnboundedCtx (X86.ctTraceOwn [])) =
            X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr)
              (X86.sepConj P_mid
                (X86.sepConj (X86.sepConj X86.ctUnboundedCtx (X86.ctTraceOwn [])) F_tls)) := by
          rw [X86.sepConj_assoc, X86.sepConj_assoc, X86.sepConj_comm F_tls]
        rw [hswap]; simp only [X86.sepConj_assoc]; exact X86.Entails.rfl
      · intro pc'
        rw [X86.sepConj_comm _ F_tls, X86.sepExists_sepConj_right]
        refine X86.sepExists_elim fun rb' => X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
        have hpost_eq :
            X86.sepConj F_tls
              (X86.sepConj (X86.pure (P_reg2 pc' rb'))
                (X86.sepConj (X86.regsOwn rb')
                  (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr)
                    (X86.sepConj (R_post pc' rb') (X86.ctTraceOwn (t2Of cenv loc p b)))))) =
            X86.sepConj (X86.pure (P_reg2 pc' rb'))
              (X86.sepConj (X86.regsOwn rb')
                (X86.sepConj
                  (X86.sepConj (X86.fsBaseOwn s0.fsBase)
                    (X86.sepConj (X86.gsBaseOwn s0.gsBase)
                      (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr) (R_post pc' rb'))))
                  (X86.ctTraceOwn (t2Of cenv loc p b)))) := by
          rw [X86.sepConj_left_comm F_tls (X86.pure (P_reg2 pc' rb')),
              X86.sepConj_left_comm F_tls (X86.regsOwn rb')]
          dsimp only [F_tls]; simp only [X86.sepConj_assoc]
        rw [hpost_eq]; exact X86.Entails.rfl
    haveI : ∀ pc' rb', X86.SepNoStop
        (X86.sepConj (X86.fsBaseOwn s0.fsBase)
          (X86.sepConj (X86.gsBaseOwn s0.gsBase)
            (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr) (R_post pc' rb')))) :=
      fun pc' rb' => by haveI := hns_Rpost pc' rb'; infer_instance
    have hsteps2 := X86.ReachesEff.ground_adequacy_stepReachesTrace
      (prog := Program.noSyscalls) (s0 := st_after)
      (entryPc := if taken then takenTarget else nextRip)
      (h_pre := h_ret1.union h_mid_use) (h_frame := toGroundHeap h_R)
      (frozenDom := frozenDom) (ctx := ctx)
      (P_pre := X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr) (X86.sepConj P_mid F_tls))
      (P_reg := P_reg2)
      (R_post := fun pc' rb' =>
        X86.sepConj (X86.fsBaseOwn s0.fsBase)
          (X86.sepConj (X86.gsBaseOwn s0.gsBase)
            (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr) (R_post pc' rb'))))
      (ctPost := fun _ _ => t2Of cenv loc p b)
      hrun1 rfl hva_aft hsig_aft hd_rm_R_use hm_rm_R_use
      (hfrozen st_after.mem hcode1) (hctx st_after.mem hcode1) hpre2_at hreach2_framed
    have hmod2 := stepReachesTrace_prepend_to_modelStepReaches_noSyscalls
      (tr0 := tr₁ ++ t_cut) hsteps2
    rw [List.append_nil] at hmod2
    have hmono : ∀ {d1 d2 : X86.State → List X86.Effect → Prop} {st t},
        (∀ sf tr, d1 sf tr → d2 sf tr) →
        SpecsX86.ModelStepReaches .classicCt SpecsX86.EnvModel.noSyscalls () d1 st t →
        SpecsX86.ModelStepReaches .classicCt SpecsX86.EnvModel.noSyscalls () d2 st t := by
      intro d1 d2 st t himp h
      induction h with
      | here hd => exact .here (himp _ _ hd)
      | step hr0 hp0 _ ih0 => exact .step hr0 hp0 ih0
    refine hmono ?_ hmod2
    rintro sf _ ⟨eff2, rfl, h_post2, hsf_run, hPreg2, hd_post2_R, hm_post2_R, hRpost_at, hct2⟩
    obtain ⟨hfs_eq, hrest1⟩ := X86.GroundHoldsAt.peel_fsBase hRpost_at
    obtain ⟨hgs_eq, hrest2⟩ := X86.GroundHoldsAt.peel_gsBase hrest1
    obtain ⟨h_ret', h_after_ret, hd_ret'_after, hsub_ret_after, hret'_holds, hRpost_only⟩ :=
      groundHoldsAt_peel_retSlot hrest2
    obtain ⟨hrip_sf, hcc_regs, hspec_fn⟩ :=
      hpost_ex sf h_after_ret hsf_run hPreg2 hfs_eq hgs_eq hRpost_only
    have hrsp_eq : s0.readReg64 .rsp = cenv.rsp := congrArg SpecsX86.CallEnv.rsp hcenv
    have hfs0_eq : s0.fsBase = cenv.fsBase := congrArg SpecsX86.CallEnv.fsBase hcenv
    have hgs0_eq : s0.gsBase = cenv.gsBase := congrArg SpecsX86.CallEnv.gsBase hcenv
    have hmx0_eq : (s0.mxcsr &&& SpecsX86.mxcsrCtrlMask) = cenv.mxcsrCtrl :=
      congrArg SpecsX86.CallEnv.mxcsrCtrl hcenv
    have hret_ok : SpecsX86.Returned cenv.retAddr s0 sf := ⟨hrip_sf, hcc_regs.1, hsf_run⟩
    have hdf_sf : sf.rflags.df = false := hcc_regs.2.2.2.2.2.2.2.1
    have hmx_sf : (sf.mxcsr &&& SpecsX86.mxcsrCtrlMask) = (s0.mxcsr &&& SpecsX86.mxcsrCtrlMask) :=
      hcc_regs.2.2.2.2.2.2.2.2.1
    have hmx_res_sf : (sf.mxcsr &&& SpecsX86.mxcsrReservedMask) = 0#32 :=
      hcc_regs.2.2.2.2.2.2.2.2.2
    have hcc_ok : SpecsX86.CallingConventionPreservedWith .sysv s0 sf :=
      ⟨⟨hcc_regs.1,
        ⟨hcc_regs.2.1, hcc_regs.2.2.1, hcc_regs.2.2.2.1, hcc_regs.2.2.2.2.1,
         hcc_regs.2.2.2.2.2.1, hcc_regs.2.2.2.2.2.2.1⟩,
        hfs_eq, hgs_eq, hdf_sf, hmx_sf, hmx_res_sf⟩, trivial⟩
    have hct_cut : AsmCore.ctTrace? t_cut = some t_cut := rfl
    have hct_full : AsmCore.ctTrace? ((tr₁ ++ t_cut) ++ eff2) =
        some ((t1Of cenv loc p ++ t_cut) ++ t2Of cenv loc p b) :=
      ctTrace?_append_some (ctTrace?_append_some htr₁ hct_cut) hct2
    refine ⟨⟨Or.inl hret_ok, fun hbeq => ?_⟩, hsf_run, fun _ => ⟨trivial, ?_⟩, hct_full⟩
    · obtain ⟨h_spec, hsub_spec, hspec_holds⟩ := hspec_fn hbeq
      have hd_ret'_spec : h_ret'.Disjoint h_spec :=
        AtomSep.GroundHeap.disjoint_symm
          (AtomSep.GroundHeap.sub_disjoint_left hsub_spec (AtomSep.GroundHeap.disjoint_symm hd_ret'_after))
      have hsub_ret_spec : (h_ret'.union h_spec).Sub h_post2 :=
        AtomSep.GroundHeap.sub_trans
          (AtomSep.GroundHeap.sub_union (AtomSep.GroundHeap.sub_refl h_ret') hsub_spec hd_ret'_after)
          hsub_ret_after
      have hd_rs_R : (h_ret'.union h_spec).Disjoint (toGroundHeap h_R) :=
        AtomSep.GroundHeap.sub_disjoint_left hsub_ret_spec hd_post2_R
      have hm_rs_R : ((h_ret'.union h_spec).union (toGroundHeap h_R)).Matches sf.mem :=
        AtomSep.GroundHeap.sub_union_matches_left hsub_ret_spec hd_post2_R hm_post2_R
      have hd_spec_R : h_spec.Disjoint (toGroundHeap h_R) :=
        groundHeap_disjoint_union_right_snd hd_ret'_spec hd_rs_R
      have hd_ret'_specR : h_ret'.Disjoint (h_spec.union (toGroundHeap h_R)) :=
        groundHeap_disjoint_union_left hd_ret'_spec hd_rs_R
      refine Or.inl ⟨hret_ok, hcc_ok, ⟨ofGroundHeap (h_ret'.union (h_spec.union (toGroundHeap h_R))), ?_, ?_⟩⟩
      · rw [ofGroundHeap_union, ofGroundHeap_union]
        refine ⟨ofGroundHeap h_ret', (ofGroundHeap h_spec).union (ofGroundHeap (toGroundHeap h_R)),
          by rw [← ofGroundHeap_union]; exact ofGroundHeap_disjoint hd_ret'_specR, rfl,
          by rwa [hrsp_eq],
          ⟨ofGroundHeap h_spec, ofGroundHeap (toGroundHeap h_R), ofGroundHeap_disjoint hd_spec_R,
            rfl, hspec_holds, by rwa [ofGroundHeap_toGroundHeap]⟩⟩
      · rw [← groundHeap_union_assoc]; exact ofGroundHeap_matches hm_rs_R
    · simp only [SpecsX86.ExitEnv.ofState, hfs_eq, hgs_eq, hfs0_eq, hgs0_eq, hdf_sf, hmx_sf, hmx0_eq]

end

end X86.Effects
