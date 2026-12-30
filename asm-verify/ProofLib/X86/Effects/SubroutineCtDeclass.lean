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
  h.2.2.2

theorem agreeExcept_zf {uf : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 uf rb1 rb2) (hzf : uf.zf = false) :
    rb2.rflags.zf = rb1.rflags.zf :=
  (h.2.2.1.2.2.2.1 hzf).symm

section X86CtxSteppers
open scoped _root_.X86.SepNotation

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
        ext i hi
        simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
        rw [← BitVec.getLsbD_eq_getElem]
        repeat (first | (congr 1; omega) | split)
      have hrop : X86.readOpSize s.mem .Q64 rsp = some retAddr := by
        simp [X86.readOpSize, hcan8, hread64]
      have hzero : (0#16 : BitVec 16).zeroExtend 64 = 0#64 := rfl
      have hadd0 : rsp + 8#64 + 0#64 = rsp + 8#64 := BitVec.add_zero _
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [hsRsp, hrop, EvalResult.pure,
          CpuState.setRip, CpuState.writeReg64, hRun])
      · (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [hsRsp, hrop, EvalResult.pure,
          CpuState.setRip, CpuState.writeReg64])
      · subst hRb
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [hsRsp, hrop, hzero, hadd0, EvalResult.pure,
          CpuState.setRip, CpuState.writeReg64, X86Regs.ofState, X86Regs.writeReg64])
      · (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [hsRsp, hrop, EvalResult.pure,
          CpuState.setRip, CpuState.writeReg64])
      · (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [hsRsp, hrop, EvalResult.pure,
          CpuState.setRip, CpuState.writeReg64])
      · (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [hsRsp, hrop, EvalResult.pure,
          CpuState.setRip, CpuState.writeReg64])
      · (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [hsRsp, hrop, EvalResult.pure,
          CpuState.setRip, CpuState.writeReg64])
      · (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [hsRsp, hrop, EvalResult.pure])
      · (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [hsRsp, hrop, EvalResult.pure, RFlagsMask.none])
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
    (hdet : inst.isNondetHw = false := by rfl) :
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
    rfl (by omega) (by omega) (by rw [hlen]; exact hdec) (by rw [hlen]; exact heval) hdet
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
    (hdet : inst.isNondetHw = false := by rfl) :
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
    rfl (by omega) (by omega) (by rw [hlen]; exact hdec) (by rw [hlen]; exact heval) hdet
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
    (hdet : inst.isNondetHw = false := by rfl) :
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
        h5, h6, h7, h8, h9, h10⟩) hdet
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

private def EvalPresMeta (s : X86.State) (res : EvalResult LinuxOsState AsmCore.LinuxVmMeta) : Prop :=
  MemMetaEq s.mem res.state.mem ∧ res.state.os = s.os

private theorem writeRegSize_mem_eq (st : X86.State) (sz : OpSize) (r : Reg64) (v : BitVec 64) :
    (st.writeRegSize sz r v).mem = st.mem := by cases sz <;> rfl

private theorem writeRegSize_os_eq (st : X86.State) (sz : OpSize) (r : Reg64) (v : BitVec 64) :
    (st.writeRegSize sz r v).os = st.os := by cases sz <;> rfl

private theorem writeRmOperand_preserves_meta2 {s s1 s2 : X86.State} {sz1 sz2 : OpSize}
    {op1 op2 : RmOperand} {v1 v2 : BitVec 64} {len : Nat}
    (h2 : X86.writeRmOperand s1 sz2 op2 v2 len = .ok s2)
    (h1 : X86.writeRmOperand s sz1 op1 v1 len = .ok s1) :
    MemMetaEq s.mem s2.mem ∧ s2.os = s.os :=
  let ⟨hm1, ho1⟩ := writeRmOperand_preserves_meta h1
  let ⟨hm2, ho2⟩ := writeRmOperand_preserves_meta h2
  ⟨hm1.trans hm2, ho2.trans ho1⟩

local macro "close_meta_step" : tactic =>
  `(tactic| (dsimp only [EvalPresMeta, EvalResult.pure, EvalResult.fault, CpuState.fault,
               CpuState.setRip, CpuState.setRFlags, CpuState.setMxcsr, CpuState.writeReg64,
               CpuState.writeReg32, CpuState.writeReg8, CpuState.writeXmm, CpuState.writeVexXmm,
               CpuState.writeYmm, CpuState.writeKMask,
               CpuState.zeroUpperZmm0_15, CpuState.zeroAllZmm0_15,
               CpuState.setMem, CpuState.setStatus];
             solve
             | (constructor <;> (repeat (first | rfl | rw [writeRegSize_mem_eq] | rw [writeRegSize_os_eq] | rw [writeVexWidth_mem_eq] | rw [writeVexWidth_os_eq] | rw [writeZmm_mem_eq] | rw [writeZmm_os_eq] | rw [writeZmmWidth_mem_eq] | rw [writeZmmWidth_os_eq] | exact MemMetaEq.refl _)))
             | (exact writeRmOperand_preserves_meta (by assumption))
             | (exact writePextrDst_preserves_meta (by assumption))
             | (exact ⟨MemMetaEq.refl _, (writeRmOperand_preserves_meta (by assumption)).2⟩)
             | (exact ⟨writeOpSize_memMetaEq (by assumption), rfl⟩)
             | (exact ⟨writeMem128_memMetaEq (by assumption), rfl⟩)
             | (exact ⟨writeMem256_memMetaEq (by assumption), rfl⟩)
             | (exact ⟨writeMem512_memMetaEq (by assumption), rfl⟩)
             | (exact ⟨evexWriteMaskedMem_memMetaEq (by assumption), rfl⟩)
             | (apply writeRmOperand_preserves_meta2 <;> assumption)
             | (refine ⟨MemMetaEq.trans (writeRmOperand_preserves_meta (by assumption)).1 (by rw [writeRegSize_mem_eq]; exact MemMetaEq.refl _),
                        by rw [writeRegSize_os_eq]; exact (writeRmOperand_preserves_meta (by assumption)).2⟩)
             | (refine ⟨by rw [writeRegSize_mem_eq]; exact (writeRmOperand_preserves_meta (by assumption)).1,
                        by rw [writeRegSize_os_eq]; exact (writeRmOperand_preserves_meta (by assumption)).2⟩)
             | (refine ⟨by rw [writeRegSize_mem_eq]; exact writeOpSize_memMetaEq (by assumption),
                        by rw [writeRegSize_os_eq]⟩)))

local macro "solve_meta_body" : tactic =>
  `(tactic| (repeat (first
    | close_meta_step
    | (split <;> try dsimp only))))

set_option maxHeartbeats 800000 in
private theorem execInstPure_preserves_meta (inst : X86.Instr) (len : Nat) (s : X86.State)
    (hnsvc : inst ≠ .syscall) :
    MemMetaEq s.mem (X86.execInstPure inst len s).state.mem ∧
    (X86.execInstPure inst len s).state.os = s.os := by
  change EvalPresMeta s (X86.execInstPure inst len s)
  cases inst with
  | syscall => exact absurd rfl hnsvc
  | pop sz dst =>
    unfold X86.execInstPure X86.execInstWithSvc; dsimp only
    cases X86.readOpSize s.mem sz _ with
    | none => close_meta_step
    | some v =>
      dsimp only
      cases hw : X86.writeRmOperand (s.writeReg64 .rsp _) sz dst v len with
      | error _ => close_meta_step
      | ok s2 =>
        have ⟨hm, ho⟩ := writeRmOperand_preserves_meta hw
        exact ⟨hm, ho⟩
  | mov _ _ _ | movabs _ _ | lea _ _ _ | jmpRel _ | jccRel _ _ | hlt | ud2 | int3 | nop | pause
  | cld | std | fence _ | prefetch _ _ | prefetchw _ | pmovmskb _ _ | sseShiftImm _ _ _ | pextrw _ _ _
  | movzx _ _ _ _ | movsx _ _ _ _ | movsxd _ _ _ | jmpInd _ | ret _
  | movdToXmm _ _ | movqToXmm _ _ | sseShuffle _ _ _ _ | sseShiftReg _ _ _
  | cvtss2sd _ _ | cvtsd2ss _ _ | cmovcc _ _ _ _ | xchg _ _ _ | setcc _ _
  | push _ _ | callRel _ | callInd _ | movs _ _ | stos _ _ | scas _ _ | cmps _ _
  | xchgMem _ _ _ | movdFromXmm _ _ | movqFromXmm _ _ | stmxcsr _ | ldmxcsr _ =>
    unfold X86.execInstPure X86.execInstWithSvc; dsimp only
    solve_meta_body
  | bswap sz _ =>
    unfold X86.execInstPure X86.execInstWithSvc; dsimp only
    cases sz <;> solve_meta_body
  | signExt op =>
    unfold X86.execInstPure X86.execInstWithSvc; dsimp only
    cases op <;> solve_meta_body
  | alu _ _ _ _ | lockAlu _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalAlu; dsimp only
    solve_meta_body
  | test _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalTest; dsimp only
    solve_meta_body
  | unary _ _ _ | lockIncDec _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalUnary; dsimp only
    solve_meta_body
  | imul2 _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalImul2 X86.evalImulBin; dsimp only
    solve_meta_body
  | imul3 _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalImul3 X86.evalImulBin; dsimp only
    solve_meta_body
  | mulDiv _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalMulDiv; dsimp only
    solve_meta_body
  | shift _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalShift; dsimp only
    solve_meta_body
  | shld sz dst _ _ | shrd sz dst _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalShldShrd; dsimp only
    cases X86.readRmOperand s sz dst len with
    | error _ => close_meta_step
    | ok _ =>
      dsimp only
      split <;>
        (split
         · cases hw : X86.writeRmOperand s sz dst _ len with
           | error _ => close_meta_step
           | ok _ => close_meta_step
         · split
           · cases hw : X86.writeRmOperand s sz dst _ len with
             | error _ => close_meta_step
             | ok _ => dsimp only; split <;> close_meta_step
           · cases hw : X86.writeRmOperand s sz dst _ len with
             | error _ => close_meta_step
             | ok _ => close_meta_step)
  | bitTest _ _ _ _ | lockBitTest _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalBitTest; dsimp only
    solve_meta_body
  | bsf _ _ _ | bsr _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalBitScan; dsimp only
    solve_meta_body
  | tzcnt _ _ _ | lzcnt _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalBitCount X86.evalBitScan; dsimp only
    solve_meta_body
  | popcnt _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalPopcnt; dsimp only
    solve_meta_body
  | pushf _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalPushf; dsimp only; solve_meta_body
  | popf _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalPopf; dsimp only; solve_meta_body
  | lahf =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalLahf; dsimp only; solve_meta_body
  | sahf =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalSahf; dsimp only; solve_meta_body
  | movbeLoad _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalMovbeLoad; dsimp only; solve_meta_body
  | movbeStore _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalMovbeStore; dsimp only; solve_meta_body
  | andn _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalAndn; dsimp only; solve_meta_body
  | bextr _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalBextr; dsimp only; solve_meta_body
  | blsi _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalBlsi; dsimp only; solve_meta_body
  | blsmsk _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalBlsmsk; dsimp only; solve_meta_body
  | blsr _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalBlsr; dsimp only; solve_meta_body
  | bzhi _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalBzhi; dsimp only; solve_meta_body
  | mulx _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalMulx; dsimp only; solve_meta_body
  | pdep _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalPdep; dsimp only; solve_meta_body
  | pext _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalPext; dsimp only; solve_meta_body
  | rorx _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalRorx; dsimp only; solve_meta_body
  | shlx _ _ _ _ | shrx _ _ _ _ | sarx _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalShiftX; dsimp only; solve_meta_body
  | adcx _ _ _ | adox _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalAdcxAdox; dsimp only; solve_meta_body
  | cpuid =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalCpuid; dsimp only; solve_meta_body
  | xgetbv =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalXgetbv; dsimp only; solve_meta_body
  | lods _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalLods; dsimp only; solve_meta_body
  | cmpxchg16b addr | lockCmpxchg16b addr =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalCmpxchg16b; dsimp only
    split
    · close_meta_step
    · split
      · close_meta_step
      · split
        · close_meta_step
        · split
          · close_meta_step
          · rename_i hcw
            have hcw' : s.mem.canWrite (X86.evalAddr s addr len) 16 = true := by
              cases h : s.mem.canWrite (X86.evalAddr s addr len) 16 <;> simp_all
            split
            · dsimp only [EvalPresMeta, EvalResult.pure, CpuState.setRip, CpuState.setRFlags,
                CpuState.setMem]
              refine ⟨?_, rfl⟩
              rw [write128_eq_wb]
              exact memMetaEq_writeBytes (by simpa [AsmCore.leBytes128, AsmCore.leBytes64] using hcw')
            · close_meta_step
  | cmpxchg _ _ _ | lockCmpxchg _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalCmpxchg; dsimp only
    solve_meta_body
  | xadd _ _ _ | lockXadd _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalXadd; dsimp only
    solve_meta_body
  | sseMove128 _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalSseMove128; dsimp only
    solve_meta_body
  | movss _ _ | movsd _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalMovScalar; dsimp only
    solve_meta_body
  | movqXmm _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalMovqXmm; dsimp only
    solve_meta_body
  | sseBitwise _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalSseBitwise; dsimp only
    solve_meta_body
  | ssePackedInt _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalSsePackedInt; dsimp only
    solve_meta_body
  | pinsrw _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalPinsrw; dsimp only
    solve_meta_body
  | sseFpBin _ w _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalSseFpBin; dsimp only
    cases w <;> (dsimp only; solve_meta_body)
  | sseFpSqrt w _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalSseFpSqrt; dsimp only
    cases w <;> (dsimp only; solve_meta_body)
  | sseFpCmp _ w _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalSseFpCmp; dsimp only
    cases w <;> (dsimp only; solve_meta_body)
  | cvtsi2s w _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalCvtSi2S; dsimp only
    cases w <;> (dsimp only; solve_meta_body)
  | cvtts2si w _ _ _ | cvts2si w _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalCvtS2Si; dsimp only
    cases w <;> (dsimp only; solve_meta_body)
  | ssePackedIntExt _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalSsePackedIntExt; dsimp only; solve_meta_body
  | ssePackedFp _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalSsePackedFp; dsimp only; solve_meta_body
  | ssePackedFpCmp _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalSsePackedFpCmp; dsimp only; solve_meta_body
  | sseCvt op _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalSseCvt; dsimp only
    cases op <;> (dsimp only; solve_meta_body)
  | sseRound kind _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalSseRound; dsimp only
    split
    · close_meta_step
    · cases kind <;> (dsimp only; solve_meta_body)
  | sseShufFp _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalSseShufFp; dsimp only; solve_meta_body
  | sseFpLane op _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalSseFpLane; dsimp only
    cases op <;> (dsimp only; solve_meta_body)
  | sseMovmskFp _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalSseMovmskFp; dsimp only; solve_meta_body
  | sseHalfMem op _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalSseHalfMem; dsimp only
    cases op <;> (dsimp only; solve_meta_body)
  | lddqu _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalLddqu; dsimp only; solve_meta_body
  | palignr _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalPalignr; dsimp only; solve_meta_body
  | sseBlendImm _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalSseBlendImm; dsimp only; solve_meta_body
  | sseBlendVar _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalSseBlendVar; dsimp only; solve_meta_body
  | ptest _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalPtest; dsimp only; solve_meta_body
  | ssePmovExt _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalSsePmovExt; dsimp only; solve_meta_body
  | pinsr _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalPinsr; dsimp only; solve_meta_body
  | pextr _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalPextr; dsimp only; solve_meta_body
  | pextrw41 _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalPextrw41; dsimp only; solve_meta_body
  | insertps _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalInsertps; dsimp only; solve_meta_body
  | extractps _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalExtractps; dsimp only; solve_meta_body
  | movnti _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalMovnti; dsimp only; solve_meta_body
  | movnt128 _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalMovnt128; dsimp only; solve_meta_body
  | movntdqa _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalMovntdqa; dsimp only; solve_meta_body
  | crc32 _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalCrc32; dsimp only; solve_meta_body
  | pcmpStr kind _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalPcmpStr; dsimp only
    split
    · close_meta_step
    · cases kind <;> (dsimp only; solve_meta_body)
  | vzeroupper =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVzeroupper; dsimp only; solve_meta_body
  | vzeroall =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVzeroall; dsimp only; solve_meta_body
  | vexMoveLoad _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexMoveLoad; dsimp only; solve_meta_body
  | vexMoveStore w _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexMoveStore; dsimp only
    split
    · close_meta_step
    · cases w <;> (dsimp only; solve_meta_body)
  | vexMovdToXmm _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexMovdToXmm; dsimp only; solve_meta_body
  | vexMovdFromXmm _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexMovdFromXmm; dsimp only; solve_meta_body
  | vexMovqToXmm _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexMovqToXmm; dsimp only; solve_meta_body
  | vexMovqFromXmm _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexMovqFromXmm; dsimp only; solve_meta_body
  | vexMovqXmm _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexMovqXmm; dsimp only; solve_meta_body
  | vexMovqStore _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexMovqStore; dsimp only; solve_meta_body
  | vexMovScalarLoad _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexMovScalarLoad; dsimp only; solve_meta_body
  | vexMovScalarStore _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexMovScalarStore; dsimp only; solve_meta_body
  | vexMovScalarReg _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexMovScalarReg; dsimp only; solve_meta_body
  | vexHalfMemLoad _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexHalfMemLoad; dsimp only; solve_meta_body
  | vexHalfMemStore _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexHalfMemStore; dsimp only; solve_meta_body
  | vexBitwise _ _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexBitwise; dsimp only; solve_meta_body
  | vexTest _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexTest; dsimp only; solve_meta_body
  | vexMovmsk _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexMovmsk; dsimp only; solve_meta_body
  | vexPackedInt _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexPackedInt; dsimp only; solve_meta_body
  | vexPackedIntExt _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexPackedIntExt; dsimp only; solve_meta_body
  | vexShuffle _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexShuffle; dsimp only; solve_meta_body
  | vexShiftImm _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexShiftImm; dsimp only; solve_meta_body
  | vexShiftReg _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexShiftReg; dsimp only; solve_meta_body
  | vexVarShift _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexVarShift; dsimp only; solve_meta_body
  | vexPalignr _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexPalignr; dsimp only; solve_meta_body
  | vexBlendImm _ _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexBlendImm; dsimp only; solve_meta_body
  | vexBlendVar _ _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexBlendVar; dsimp only; solve_meta_body
  | vexPmovExt _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexPmovExt; dsimp only; solve_meta_body
  | vexPinsr _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexPinsr; dsimp only; solve_meta_body
  | vexPextr _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexPextr; dsimp only; solve_meta_body
  | vexInsertps _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexInsertps; dsimp only; solve_meta_body
  | vexExtractps _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexExtractps; dsimp only; solve_meta_body
  | vexBroadcast _ op _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexBroadcast; dsimp only
    split
    · close_meta_step
    · cases op <;> (dsimp only; solve_meta_body)
  | vexInsert128 _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexInsert128; dsimp only; solve_meta_body
  | vexExtract128 _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexExtract128; dsimp only; solve_meta_body
  | vexPerm2x128 _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexPerm2x128; dsimp only; solve_meta_body
  | vexPerm _ _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexPerm; dsimp only; solve_meta_body
  | vexShufFp _ _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexShufFp; dsimp only; solve_meta_body
  | vexFpLane _ op _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexFpLane; dsimp only
    split
    · close_meta_step
    · cases op <;> (dsimp only; solve_meta_body)
  | vexMaskmovLoad _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexMaskmovLoad; dsimp only; solve_meta_body
  | vexMaskmovStore w kind addr mask src =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexMaskmovStore; dsimp only
    split
    · close_meta_step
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
      · close_meta_step
      · rename_i m' hres
        exact ⟨hgo (w.bytes / kind.elemBytes) 0 s.mem m' (Nat.le_refl _) hres, rfl⟩
  | vexScalarFp _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexScalarFp; dsimp only; solve_meta_body
  | vexScalarFpCmp _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexScalarFpCmp; dsimp only; solve_meta_body
  | vexUcomi isSd _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexUcomi X86.evalSseFpCmp; dsimp only
    split
    · close_meta_step
    · cases isSd <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> solve_meta_body
  | vexScalarCvt op _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexScalarCvt; dsimp only
    split
    · close_meta_step
    · cases op <;> (dsimp only; solve_meta_body)
  | vexCvtFpToGp isSd _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexCvtFpToGp X86.evalCvtS2Si; dsimp only
    split
    · close_meta_step
    · cases isSd <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> solve_meta_body
  | vexCvtGpToFp _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexCvtGpToFp; dsimp only; solve_meta_body
  | vexPackedFp _ _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexPackedFp; dsimp only; solve_meta_body
  | vexPackedFpCmp _ _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexPackedFpCmp; dsimp only; solve_meta_body
  | vexCvt _ op _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexCvt; dsimp only
    split
    · close_meta_step
    · cases op <;> (dsimp only; solve_meta_body)
  | vexRound _ kind _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexRound; dsimp only
    split
    · close_meta_step
    · cases kind <;> (dsimp only; solve_meta_body)
  | vcvtph2ps _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVcvtph2ps; dsimp only; solve_meta_body
  | vcvtps2ph w _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVcvtps2ph; dsimp only
    split
    · close_meta_step
    · cases w <;> (dsimp only; solve_meta_body)
  | vexFma _ _ shape _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVexFma; dsimp only
    split
    · close_meta_step
    · cases shape <;> (dsimp only; solve_meta_body)
  | aesRound _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalAesRound; dsimp only; solve_meta_body
  | aesImc _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalAesImc; dsimp only; solve_meta_body
  | aesKeygenAssist _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalAesKeygenAssist; dsimp only; solve_meta_body
  | vaesRound _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVaesRound; dsimp only; solve_meta_body
  | vaesImc _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVaesImc; dsimp only; solve_meta_body
  | vaesKeygenAssist _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVaesKeygenAssist; dsimp only; solve_meta_body
  | pclmulqdq _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalPclmulqdq; dsimp only; solve_meta_body
  | vpclmulqdq _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVpclmulqdq; dsimp only; solve_meta_body
  | shaOp _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalShaOp; dsimp only; solve_meta_body
  | sha1Rnds4 _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalSha1Rnds4; dsimp only; solve_meta_body
  | gf2p8Affine _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalGf2p8Affine; dsimp only; solve_meta_body
  | gf2p8Mul _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalGf2p8Mul; dsimp only; solve_meta_body
  | vgf2p8Affine _ _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVgf2p8Affine; dsimp only; solve_meta_body
  | vgf2p8Mul _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalVgf2p8Mul; dsimp only; solve_meta_body
  | rdrand _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalRdrand; dsimp only; solve_meta_body
  | rdseed _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalRdseed; dsimp only; solve_meta_body
  | rdtsc =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalRdtsc; dsimp only; solve_meta_body
  | rdtscp =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalRdtscp; dsimp only; solve_meta_body
  | cacheFlush _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalCacheFlush; dsimp only; solve_meta_body
  | opmaskMov _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalOpmaskMov; dsimp only; solve_meta_body
  | opmaskBin _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalOpmaskBin; dsimp only; solve_meta_body
  | opmaskNot _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalOpmaskNot; dsimp only; solve_meta_body
  | opmaskShift _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalOpmaskShift; dsimp only; solve_meta_body
  | opmaskTest _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalOpmaskTest; dsimp only; solve_meta_body
  | evexMove _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalEvexMove; dsimp only; solve_meta_body
  | evexMovGpr _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalEvexMovGpr; dsimp only; solve_meta_body
  | evexMovq _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalEvexMovq; dsimp only; solve_meta_body
  | evexUnary _ _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalEvexUnary; dsimp only; solve_meta_body
  | evexBin _ _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalEvexBin; dsimp only; solve_meta_body
  | evexBinImm _ _ _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalEvexBinImm; dsimp only; solve_meta_body
  | evexTernary _ _ _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalEvexTernary; dsimp only; solve_meta_body
  | evexCmpMask _ _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalEvexCmpMask; dsimp only; solve_meta_body
  | evexVecMaskCvt _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalEvexVecMaskCvt; dsimp only; solve_meta_body
  | evexBroadcast _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalEvexBroadcast; dsimp only; solve_meta_body
  | evexBroadcastGpr _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalEvexBroadcastGpr; dsimp only; solve_meta_body
  | evexLaneXfer _ _ _ _ _ _ _ _ =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalEvexLaneXfer; dsimp only; solve_meta_body
  | evexCompressExpand isComp sz w dst src mask =>
    unfold X86.execInstPure X86.execInstWithSvc X86.evalEvexCompressExpand; dsimp only
    split
    · close_meta_step
    · cases isComp with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases dst with
        | mem _ => close_meta_step
        | reg _ => solve_meta_body
      | true =>
        simp only [↓reduceIte]
        cases src with
        | mem _ => close_meta_step
        | reg _ =>
          cases dst with
          | reg _ => close_meta_step
          | mem addr =>
            dsimp only []
            split
            · close_meta_step
            · split
              · close_meta_step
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
