/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Specs.Dsl.Ct
public import ProofLib.Arm64.Effects.Theory

/-!
# Compositional Proof Bridge for Static Breakpoint-Splicing Declassification (`ProofLib.Effects.SubroutineCtDeclass`)

- **Layer / Role**: Untrusted proof infrastructure (`ProofLib:Proof`, opt-in: NOT imported by
  `ProofLib.Effects` or `ProofLib`, so whole-process packages incur zero `Specs.Dsl.Ct` dependency).
- **Purpose**: Compositional lemmas and phase-decomposition theorems for proving
  `Specs.Dsl.subroutine_ct_declass_with` and `Specs.Dsl.ComputesCTDeclass` across `.branch`
  (1-bit control-flow), `.value` (byte-slice), and multi-cut declassification sites:
  1. **Trace & `EnvModel.linuxAlloc` combinators:** `ctEffect?_idem`, `ctHistory_append`,
     `ctHistory_of_ctTrace?`, `AllocOracle.{shift,shift_valid,shift_nil,shift_append,
     shift_congr_ctHistory,shift_eq_of_ctTrace?}`, `phase2_linuxAlloc_adapter`, `traceAvoidsSites`,
     and `DeclassReaches.{mono,bind,prepend_with,prepend_ofProgram,prepend_linuxAlloc,
     of_modelStepReaches_avoiding,of_modelStepReaches_ctTrace_avoiding,bind_avoiding,
     branchCut,valueCut}`.
  2. **`Mem.writeBytes`, `ByteLoc`, `checkCopies`, & `spliceCopies?` framing:** little-endian
     byte-slice round-trips, `sepProp_sepConj_{comm,assoc}`, direct `Mem.writeBytes` frame/update
     rules (`mem_writeBytes_pointsToBytes_frame`, `mem_writeBytes_memRegion_frame`),
     `ByteLoc.writeAt?_eq_some_iff`, `ByteLoc.read?_write?_eq`, bundled `SplicePreserves`,
     `spliceCopies?_{cons,cons_eq_some,append}` for multi-buffer framing, and single- and
     pair-location constructors.
  3. **Compositional phase theorems:** `MultiCutDeclassPhases` / `subroutine_ct_declass_of_phases`,
     `SingleBranchDeclassPhases{,Split}` / `subroutine_ct_declass_single_branch{,_split}` /
     `computesCTDeclass_of_single_branch`, and `SingleValueDeclassPhases{,Split}` /
     `subroutine_ct_declass_single_value{,_split}` / `computesCTDeclass_of_single_value`.
-/

set_option autoImplicit false

public section

namespace AtomSep.Effects

open Arm64 Arm64.Process Specs.Dsl
open scoped Specs.Dsl

/-! ## 1. `ctEffect?`, `ctHistory`, `AllocOracle.shift`, & Trace-Avoidance Helpers -/

/-- `ctEffect?` is idempotent on every projected effect. -/
theorem ctEffect?_idem {e e' : Effect} (h : ctEffect? e = some e') :
    ctEffect? e' = some e' := by
  cases e with
  | varTime => cases h
  | syscall ev =>
    cases ev with
    | write fd data ret =>
      cases data with
      | none => simp only [ctEffect?, Option.some.injEq] at h; subst h; rfl
      | some bs => simp only [ctEffect?, Option.some.injEq] at h; subst h; simp [ctEffect?]
    | pwrite64 fd data pos ret =>
      cases data with
      | none => simp only [ctEffect?, Option.some.injEq] at h; subst h; rfl
      | some bs => simp only [ctEffect?, Option.some.injEq] at h; subst h; simp [ctEffect?]
    | sendto fd data flags dest ret =>
      cases data with
      | none => simp only [ctEffect?, Option.some.injEq] at h; subst h; rfl
      | some bs => simp only [ctEffect?, Option.some.injEq] at h; subst h; simp [ctEffect?]
    | recvfrom fd data trunc ret =>
      cases data with
      | none => simp only [ctEffect?, Option.some.injEq] at h; subst h; rfl
      | some bs => simp only [ctEffect?, Option.some.injEq] at h; subst h; simp [ctEffect?]
    | _ => simp only [ctEffect?, Option.some.injEq] at h; subst h; rfl
  | _ => simp only [ctEffect?, Option.some.injEq] at h; subst h; rfl

/-- `ctHistory` distributes over trace concatenation. -/
theorem ctHistory_append (tr₁ tr₂ : List Effect) :
    ctHistory (tr₁ ++ tr₂) = ctHistory tr₁ ++ ctHistory tr₂ := by
  simp [ctHistory, List.filterMap_append]

/-- Whenever `ctTrace? tr = some t`, `ctHistory tr` equals `t`. -/
theorem ctHistory_of_ctTrace? {tr t : List Effect} (h : ctTrace? tr = some t) :
    ctHistory tr = t := by
  induction tr generalizing t with
  | nil => change some [] = some t at h; cases h; rfl
  | cons e es ih =>
    rw [ctTrace?_cons] at h
    cases he : ctEffect? e <;> cases hes : ctTrace? es <;> simp [he, hes] at h
    subst h
    simp only [ctHistory, List.filterMap_cons, he]
    exact congrArg (_ :: ·) (ih hes)

/-- Whenever `ctTrace? tr = some t`, projecting `t` again via `ctHistory` is the identity. -/
theorem ctHistory_eq_self_of_ctTrace? {tr t : List Effect} (h : ctTrace? tr = some t) :
    ctHistory t = t := by
  induction tr generalizing t with
  | nil => change some [] = some t at h; cases h; rfl
  | cons e es ih =>
    rw [ctTrace?_cons] at h
    cases he : ctEffect? e <;> cases hes : ctTrace? es <;> simp [he, hes] at h
    subst h
    simp only [ctHistory, List.filterMap_cons, ctEffect?_idem he]
    exact congrArg (_ :: ·) (ih hes)

/-- History-shifted allocator oracle prepending `ctHistory pfx` to every query's history, enabling
    prefix prepending for `EnvModel.linuxAlloc` without extra trace-invariance assumptions. -/
@[expose] def _root_.Specs.Dsl.AllocOracle.shift (pfx : List Effect)
    (oracle : AllocOracle) : AllocOracle :=
  fun q => oracle { q with hist := ctHistory pfx ++ q.hist }

/-- Shifting a valid `AllocOracle` by any prefix preserves `AllocOracle.Valid`. -/
theorem _root_.Specs.Dsl.AllocOracle.shift_valid {oracle : AllocOracle} (hval : oracle.Valid)
    (pfx : List Effect) :
    (oracle.shift pfx).Valid := by
  intro tr s hrun halloc
  have hq :
      { AllocQuery.ofState tr s with hist := ctHistory pfx ++ (AllocQuery.ofState tr s).hist } =
        AllocQuery.ofState (pfx ++ tr) s := by
    simp [AllocQuery.ofState, ctHistory_append]
  simpa [AllocOracle.shift, hq] using hval (pfx ++ tr) s hrun halloc

/-- Shifting an `AllocOracle` by the empty prefix is the identity. -/
@[simp] theorem _root_.Specs.Dsl.AllocOracle.shift_nil (oracle : AllocOracle) :
    oracle.shift [] = oracle := by
  funext q; simp [AllocOracle.shift, ctHistory]

/-- Shifting an `AllocOracle` by concatenated prefixes associates cleanly. -/
theorem _root_.Specs.Dsl.AllocOracle.shift_append (oracle : AllocOracle)
    (pfx₁ pfx₂ : List Effect) :
    oracle.shift (pfx₁ ++ pfx₂) = (oracle.shift pfx₁).shift pfx₂ := by
  funext q; simp [AllocOracle.shift, ctHistory_append, List.append_assoc]

/-- Two prefixes with the same `ctHistory` induce the exact same shifted `AllocOracle`. -/
theorem _root_.Specs.Dsl.AllocOracle.shift_congr_ctHistory (oracle : AllocOracle)
    {pfx₁ pfx₂ : List Effect} (h : ctHistory pfx₁ = ctHistory pfx₂) :
    oracle.shift pfx₁ = oracle.shift pfx₂ := by
  funext q; simp [AllocOracle.shift, h]

/-- Whenever `ctTrace? pfx = some t`, shifting by raw `pfx` agrees with shifting by public `t`. -/
theorem _root_.Specs.Dsl.AllocOracle.shift_eq_of_ctTrace? (oracle : AllocOracle)
    {pfx t : List Effect} (h : ctTrace? pfx = some t) :
    oracle.shift pfx = oracle.shift t :=
  oracle.shift_congr_ctHistory ((ctHistory_of_ctTrace? h).trans (ctHistory_eq_self_of_ctTrace? h).symm)

private theorem linuxAlloc_step_shift_iff (oracle : AllocOracle) (pfx tr : List Effect)
    (s s' : State) :
    EnvModel.linuxAlloc.step (oracle.shift pfx) tr s s' ↔
      EnvModel.linuxAlloc.step oracle (pfx ++ tr) s s' := by
  have hq :
      { AllocQuery.ofState tr s with hist := ctHistory pfx ++ (AllocQuery.ofState tr s).hist } =
        AllocQuery.ofState (pfx ++ tr) s := by
    simp [AllocQuery.ofState, ctHistory_append]
  simp [EnvModel.linuxAlloc, AllocOracle.shift, hq]

private theorem linuxAllocRand_step_shift_iff (oracle : AllocOracle) (pfx tr : List Effect)
    (s s' : State) :
    EnvModel.linuxAllocRand.step (oracle.shift pfx) tr s s' ↔
      EnvModel.linuxAllocRand.step oracle (pfx ++ tr) s s' := by
  have hq :
      { AllocQuery.ofState tr s with hist := ctHistory pfx ++ (AllocQuery.ofState tr s).hist } =
        AllocQuery.ofState (pfx ++ tr) s := by
    simp [AllocQuery.ofState, ctHistory_append]
  simp [EnvModel.linuxAllocRand, AllocOracle.shift, hq]

private theorem leakageModel_stepEffects_pc_mem (model : LeakageModel) (prog : Program)
    (s s' : State) :
    Effect.pc s.pc ∈ model.stepEffects prog s s' := by
  have hhd : ∃ rest, Arm64.stepEffects prog s s' = Effect.pc s.pc :: rest := by
    unfold Arm64.stepEffects
    cases prog.fetchState s with
    | none => exact ⟨[], rfl⟩
    | some inst => exact ⟨instEffects s s' inst, rfl⟩
  rcases hhd with ⟨rest, hrest⟩
  cases model with
  | armFeatDit _ => simp [LeakageModel.stepEffects, hrest]
  | armFeatDitPlusFmov _ =>
    simp only [LeakageModel.stepEffects, hrest]; split <;> simp [List.filter_cons, isNotNonDit]
  | classicCt => simp [LeakageModel.stepEffects, hrest, List.filter_cons, isNotNonDit]

/-- No `.pc` event in `tr` hits any breakpoint address registered in `sites`. -/
@[expose] def traceAvoidsSites (sites : CutMap) (tr : List Effect) : Prop :=
  ∀ pc, Effect.pc pc ∈ tr → sites.lookup pc = none

/-- Single-effect boolean check that `e` is not a `.pc` event hitting any entry in `sites`. -/
@[expose] def effectAvoidsSitesB (sites : CutMap) : Effect → Bool
  | .pc pc => (sites.lookup pc).isNone
  | _ => true

/-- Boolean decision procedure for `traceAvoidsSites`. -/
@[expose] def traceAvoidsSitesB (sites : CutMap) (tr : List Effect) : Bool :=
  tr.all (effectAvoidsSitesB sites)

/-- `traceAvoidsSitesB` reflects `traceAvoidsSites`. -/
theorem traceAvoidsSites_iff_bool (sites : CutMap) (tr : List Effect) :
    traceAvoidsSites sites tr ↔ traceAvoidsSitesB sites tr = true := by
  unfold traceAvoidsSites traceAvoidsSitesB
  rw [List.all_eq_true]
  exact ⟨fun h e he => by cases e with | pc pc => simp [effectAvoidsSitesB, h pc he] | _ => rfl,
    fun h pc hpc => by simpa [effectAvoidsSitesB, Option.isNone_iff_eq_none] using h (.pc pc) hpc⟩

/-- Convenience constructor discharging `traceAvoidsSites` from a boolean check. -/
theorem traceAvoidsSites_of_bool {sites : CutMap} {tr : List Effect}
    (h : traceAvoidsSitesB sites tr = true) :
    traceAvoidsSites sites tr :=
  (traceAvoidsSites_iff_bool sites tr).mpr h

/-- The empty trace avoids every `CutMap`. -/
@[simp] theorem traceAvoidsSites_nil (sites : CutMap) :
    traceAvoidsSites sites [] := by
  intro _ h; cases h

/-- Characterization of `traceAvoidsSites` on a cons trace. -/
theorem traceAvoidsSites_cons {sites : CutMap} {e : Effect} {tr : List Effect} :
    traceAvoidsSites sites (e :: tr) ↔
      (∀ pc, e = Effect.pc pc → sites.lookup pc = none) ∧ traceAvoidsSites sites tr :=
  ⟨fun h => ⟨fun pc he => h pc (he ▸ List.mem_cons_self ..),
      fun pc hm => h pc (List.mem_cons_of_mem _ hm)⟩,
   fun ⟨h1, h2⟩ pc hm => (List.mem_cons.mp hm).elim (fun he => h1 pc he.symm) (h2 pc)⟩

/-- Characterization of `traceAvoidsSites` across trace concatenation. -/
theorem traceAvoidsSites_append {sites : CutMap} {tr₁ tr₂ : List Effect} :
    traceAvoidsSites sites (tr₁ ++ tr₂) ↔
      traceAvoidsSites sites tr₁ ∧ traceAvoidsSites sites tr₂ :=
  ⟨fun h => ⟨fun pc hm => h pc (List.mem_append_left _ hm),
      fun pc hm => h pc (List.mem_append_right _ hm)⟩,
   fun ⟨h1, h2⟩ pc hm => (List.mem_append.mp hm).elim (h1 pc) (h2 pc)⟩

/-- For a singleton `CutMap`, `traceAvoidsSites` reduces to every recorded PC differing from `cutPc`. -/
theorem traceAvoidsSites_single_site {cutPc : BitVec 64} {tgt : CutTarget} {tr : List Effect} :
    traceAvoidsSites [(cutPc, tgt)] tr ↔ ∀ pc, Effect.pc pc ∈ tr → pc ≠ cutPc :=
  ⟨fun h pc hm heq => by have hl := h pc hm; subst heq; simp [CutMap.lookup] at hl,
   fun h pc hm => by simp [CutMap.lookup, beq_iff_eq, Ne.symm (h pc hm)]⟩

private theorem mem_ctTrace?_of_pc_mem {tr t : List Effect} {pc : BitVec 64}
    (hct : ctTrace? tr = some t) (hmem : Effect.pc pc ∈ tr) :
    Effect.pc pc ∈ t := by
  induction tr generalizing t with
  | nil => cases hmem
  | cons e es ih =>
    rw [ctTrace?_cons] at hct
    cases he : ctEffect? e <;> cases hes : ctTrace? es <;> simp [he, hes] at hct
    subst hct
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp [ctEffect?] at he; subst he; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih hes hmem')

/-- `traceAvoidsSites` on a projected `ctTrace?` lifts back to the raw trace. -/
theorem traceAvoidsSites_of_ctTrace? {sites : CutMap} {tr t : List Effect}
    (hct : ctTrace? tr = some t) (hav : traceAvoidsSites sites t) :
    traceAvoidsSites sites tr :=
  fun pc hmem => hav pc (mem_ctTrace?_of_pc_mem hct hmem)

private theorem ctTrace?_suffix_of_append {pfx suf t_pfx t_suf : List Effect}
    (hpfx : ctTrace? pfx = some t_pfx)
    (hall : ctTrace? (pfx ++ suf) = some (t_pfx ++ t_suf)) :
    ctTrace? suf = some t_suf := by
  rw [ctTrace?_append, hpfx] at hall
  cases hsuf : ctTrace? suf with
  | none => simp [hsuf] at hall
  | some r =>
    simp only [hsuf, Option.some.injEq] at hall
    exact congrArg some (List.append_cancel_left hall)

/-- `forcedBranchEffects` reduces to `[.pc s.pc, .branch taken]` whenever `s.dit = true`. -/
theorem forcedBranchEffects_of_dit (model : LeakageModel) (s s' : State) (inst : Instr)
    (taken : Bool) (hdit : s.dit = true) :
    forcedBranchEffects model s s' inst taken = [Effect.pc s.pc, Effect.branch taken] := by
  cases model <;> simp [forcedBranchEffects, hdit]

/-- Projected `ctTrace?` of `forcedBranchEffects` when `s.dit = true`. -/
theorem ctTrace?_forcedBranchEffects_of_dit (model : LeakageModel) (s s' : State) (inst : Instr)
    (taken : Bool) (hdit : s.dit = true) :
    ctTrace? (forcedBranchEffects model s s' inst taken) =
      some [Effect.pc s.pc, Effect.branch taken] := by
  rw [forcedBranchEffects_of_dit model s s' inst taken hdit]; rfl

/-! ## 2. Core `ModelStepReaches` & `DeclassReaches` Combinators -/

section ReachCombinators

variable {model : LeakageModel} {envM : EnvModel} {oracle oracle₁ oracle₂ : envM.Oracle}
  {sites : CutMap} {splice : Bool}

/-- Monotonicity of `ModelStepReaches` in its postcondition. -/
theorem _root_.Specs.Dsl.ModelStepReaches.mono {done₁ done₂ : State → List Effect → Prop}
    {s : State} {tr : List Effect}
    (h : ModelStepReaches model envM oracle done₁ s tr)
    (himp : ∀ sf trf, done₁ sf trf → done₂ sf trf) :
    ModelStepReaches model envM oracle done₂ s tr := by
  induction h with
  | here hd => exact .here (himp _ _ hd)
  | step hrun hprog _ ih => exact .step hrun hprog ih

/-- Sequential composition of `ModelStepReaches` derivations. -/
theorem _root_.Specs.Dsl.ModelStepReaches.bind {mid done : State → List Effect → Prop}
    {s : State} {tr : List Effect}
    (h1 : ModelStepReaches model envM oracle mid s tr)
    (h2 : ∀ s' tr', mid s' tr' → ModelStepReaches model envM oracle done s' tr') :
    ModelStepReaches model envM oracle done s tr := by
  induction h1 with
  | here hd => exact h2 _ _ hd
  | step hrun hprog _ ih => exact .step hrun hprog ih

/-- Prepend a trace prefix `pfx` to a `ModelStepReaches` derivation across an oracle-shifting
    step equivalence. -/
theorem _root_.Specs.Dsl.ModelStepReaches.prepend_with {done : State → List Effect → Prop}
    {s : State} {pfx tr : List Effect}
    (hshift : ∀ tr' s s', envM.step oracle₁ tr' s s' ↔ envM.step oracle₂ (pfx ++ tr') s s')
    (h : ModelStepReaches model envM oracle₁ done s tr) :
    ModelStepReaches model envM oracle₂
      (fun sf trOut => ∃ tr₂, trOut = pfx ++ tr₂ ∧ done sf tr₂) s (pfx ++ tr) := by
  induction h with
  | here hd => exact .here ⟨_, rfl, hd⟩
  | @step s tr hrun hprog _ ih =>
    exact .step hrun (let ⟨s', hs'⟩ := hprog; ⟨s', (hshift tr s s').mp hs'⟩)
      fun s' hs' => by simpa [List.append_assoc] using ih s' ((hshift tr s s').mpr hs')

/-- Prepend a trace prefix `pfx` to a `ModelStepReaches` derivation under `EnvModel.ofProgram`. -/
theorem _root_.Specs.Dsl.ModelStepReaches.prepend_ofProgram {prog : Program}
    {done : State → List Effect → Prop} {s : State} {pfx tr : List Effect}
    (h : ModelStepReaches model (.ofProgram prog) () done s tr) :
    ModelStepReaches model (.ofProgram prog) ()
      (fun sf trOut => ∃ tr₂, trOut = pfx ++ tr₂ ∧ done sf tr₂) s (pfx ++ tr) :=
  ModelStepReaches.prepend_with (fun _ _ _ => Iff.rfl) h

/-- Prepend a trace prefix `pfx` to a `ModelStepReaches` derivation under `EnvModel.linuxAlloc`
    using the history-shifted oracle `oracle.shift pfx`. -/
theorem _root_.Specs.Dsl.ModelStepReaches.prepend_linuxAlloc {oracle : AllocOracle}
    {done : State → List Effect → Prop} {s : State} {pfx tr : List Effect}
    (h : ModelStepReaches model .linuxAlloc (oracle.shift pfx) done s tr) :
    ModelStepReaches model .linuxAlloc oracle
      (fun sf trOut => ∃ tr₂, trOut = pfx ++ tr₂ ∧ done sf tr₂) s (pfx ++ tr) :=
  ModelStepReaches.prepend_with (linuxAlloc_step_shift_iff oracle pfx) h

/-- Prepend a trace prefix `pfx` to a `ModelStepReaches` derivation under `EnvModel.linuxAllocRand`
    using the history-shifted oracle `oracle.shift pfx`. -/
theorem _root_.Specs.Dsl.ModelStepReaches.prepend_linuxAllocRand {oracle : AllocOracle}
    {done : State → List Effect → Prop} {s : State} {pfx tr : List Effect}
    (h : ModelStepReaches model .linuxAllocRand (oracle.shift pfx) done s tr) :
    ModelStepReaches model .linuxAllocRand oracle
      (fun sf trOut => ∃ tr₂, trOut = pfx ++ tr₂ ∧ done sf tr₂) s (pfx ++ tr) :=
  ModelStepReaches.prepend_with (linuxAllocRand_step_shift_iff oracle pfx) h

/-- Compose a standalone `EnvModel.linuxAlloc` Phase-2 reachability derivation (proved from the
    empty trace under the publicly shifted oracle `oracle.shift t_pfx`) with any raw trace prefix
    `pfx` whose constant-time projection is `t_pfx`. Because `oracle.shift pfx = oracle.shift t_pfx`,
    Phase 2 can be instantiated once before the raw prefix `pfx` is known. -/
theorem phase2_linuxAlloc_adapter {oracle : AllocOracle} {done : State → Prop}
    {s : State} {pfx t_pfx t₂ : List Effect}
    (hpfx : ctTrace? pfx = some t_pfx)
    (hreach : ModelStepReaches model .linuxAlloc (oracle.shift t_pfx)
      (fun sf tr₂ => done sf ∧ ctTrace? tr₂ = some t₂) s []) :
    ModelStepReaches model .linuxAlloc oracle
      (fun sf trOut => done sf ∧ ctTrace? trOut = some (t_pfx ++ t₂)) s pfx := by
  rw [← oracle.shift_eq_of_ctTrace? hpfx] at hreach
  simpa using hreach.prepend_linuxAlloc.mono fun _ _ ⟨_, htr, hd, hct₂⟩ =>
    ⟨hd, htr ▸ ctTrace?_append_some hpfx hct₂⟩

private theorem modelStepReaches_exists_done {done : State → List Effect → Prop}
    {s : State} {tr : List Effect} (h : ModelStepReaches model envM oracle done s tr) :
    ∃ sf suf, done sf (tr ++ suf) := by
  induction h with
  | here hd => exact ⟨_, [], by simpa using hd⟩
  | step _ hprog _ ih =>
    rcases hprog with ⟨s', hs'⟩
    rcases ih s' hs' with ⟨sf, suf, hd⟩
    exact ⟨sf, _ ++ suf, by simpa [List.append_assoc] using hd⟩

/-- Monotonicity of `DeclassReaches` in its postcondition. -/
theorem _root_.Specs.Dsl.DeclassReaches.mono {done₁ done₂ : State → List Effect → Prop}
    {leaks : List Declass} {s : State} {tr : List Effect}
    (h : DeclassReaches model envM oracle sites splice done₁ leaks s tr)
    (himp : ∀ sf trf, done₁ sf trf → done₂ sf trf) :
    DeclassReaches model envM oracle sites splice done₂ leaks s tr := by
  induction h with
  | here hd => exact .here (himp _ _ hd)
  | stepNormal hrun hnoCut hprog _ ih => exact .stepNormal hrun hnoCut hprog ih
  | stepValue hrun hcut hact hprog _ ih => exact .stepValue hrun hcut hact hprog ih
  | stepBranch hrun hcut hfetch hbr hchk _ ih => exact .stepBranch hrun hcut hfetch hbr hchk ih

/-- Sequential composition of `DeclassReaches` derivations, concatenating their consumed
    declassification lists `leaks₁ ++ leaks₂`. Works for arbitrary `envM` and both `splice` modes. -/
theorem _root_.Specs.Dsl.DeclassReaches.bind {mid done : State → List Effect → Prop}
    {leaks₁ leaks₂ : List Declass} {s : State} {tr : List Effect}
    (h1 : DeclassReaches model envM oracle sites splice mid leaks₁ s tr)
    (h2 : ∀ s' tr', mid s' tr' →
      DeclassReaches model envM oracle sites splice done leaks₂ s' tr') :
    DeclassReaches model envM oracle sites splice done (leaks₁ ++ leaks₂) s tr := by
  induction h1 with
  | here hd => exact h2 _ _ hd
  | stepNormal hrun hnoCut hprog _ ih => exact .stepNormal hrun hnoCut hprog ih
  | stepValue hrun hcut hact hprog _ ih => exact .stepValue hrun hcut hact hprog ih
  | stepBranch hrun hcut hfetch hbr hchk _ ih => exact .stepBranch hrun hcut hfetch hbr hchk ih

/-- Prepend a trace prefix `pfx` to a `DeclassReaches` derivation across an oracle-shifting
    step equivalence. -/
theorem _root_.Specs.Dsl.DeclassReaches.prepend_with {done : State → List Effect → Prop}
    {leaks : List Declass} {s : State} {pfx tr : List Effect}
    (hshift : ∀ tr' s s', envM.step oracle₁ tr' s s' ↔ envM.step oracle₂ (pfx ++ tr') s s')
    (h : DeclassReaches model envM oracle₁ sites splice done leaks s tr) :
    DeclassReaches model envM oracle₂ sites splice
      (fun sf trOut => ∃ tr₂, trOut = pfx ++ tr₂ ∧ done sf tr₂) leaks s (pfx ++ tr) := by
  induction h with
  | here hd => exact .here ⟨_, rfl, hd⟩
  | @stepNormal leaks s tr hrun hnoCut hprog _ ih =>
    exact .stepNormal hrun hnoCut (let ⟨s', hs'⟩ := hprog; ⟨s', (hshift tr s s').mp hs'⟩)
      fun s' hs' => by simpa [List.append_assoc] using ih s' ((hshift tr s s').mpr hs')
  | @stepValue bs rest s sCut tr copies hrun hcut hact hprog _ ih =>
    exact .stepValue hrun hcut hact (let ⟨s', hs'⟩ := hprog; ⟨s', (hshift tr sCut s').mp hs'⟩)
      fun s' hs' => by simpa [List.append_assoc] using ih s' ((hshift tr sCut s').mpr hs')
  | @stepBranch b rest s tr invert actual inst offset hrun hcut hfetch hbr hchk _ ih =>
    exact .stepBranch hrun hcut hfetch hbr hchk (by simpa [List.append_assoc] using ih)

/-- Prepend a trace prefix `pfx` to a `DeclassReaches` derivation under `EnvModel.ofProgram`. -/
theorem _root_.Specs.Dsl.DeclassReaches.prepend_ofProgram {prog : Program}
    {done : State → List Effect → Prop} {leaks : List Declass} {s : State} {pfx tr : List Effect}
    (h : DeclassReaches model (.ofProgram prog) () sites splice done leaks s tr) :
    DeclassReaches model (.ofProgram prog) () sites splice
      (fun sf trOut => ∃ tr₂, trOut = pfx ++ tr₂ ∧ done sf tr₂) leaks s (pfx ++ tr) :=
  DeclassReaches.prepend_with (fun _ _ _ => Iff.rfl) h

/-- Prepend a trace prefix `pfx` to a `DeclassReaches` derivation under `EnvModel.linuxAlloc`
    using the history-shifted oracle `oracle.shift pfx`. -/
theorem _root_.Specs.Dsl.DeclassReaches.prepend_linuxAlloc {oracle : AllocOracle}
    {done : State → List Effect → Prop} {leaks : List Declass} {s : State} {pfx tr : List Effect}
    (h : DeclassReaches model .linuxAlloc (oracle.shift pfx) sites splice done leaks s tr) :
    DeclassReaches model .linuxAlloc oracle sites splice
      (fun sf trOut => ∃ tr₂, trOut = pfx ++ tr₂ ∧ done sf tr₂) leaks s (pfx ++ tr) :=
  DeclassReaches.prepend_with (linuxAlloc_step_shift_iff oracle pfx) h

/-- Prepend a trace prefix `pfx` to a `DeclassReaches` derivation under `EnvModel.linuxAllocRand`
    using the history-shifted oracle `oracle.shift pfx`. -/
theorem _root_.Specs.Dsl.DeclassReaches.prepend_linuxAllocRand {oracle : AllocOracle}
    {done : State → List Effect → Prop} {leaks : List Declass} {s : State} {pfx tr : List Effect}
    (h : DeclassReaches model .linuxAllocRand (oracle.shift pfx) sites splice done leaks s tr) :
    DeclassReaches model .linuxAllocRand oracle sites splice
      (fun sf trOut => ∃ tr₂, trOut = pfx ++ tr₂ ∧ done sf tr₂) leaks s (pfx ++ tr) :=
  DeclassReaches.prepend_with (linuxAllocRand_step_shift_iff oracle pfx) h

private theorem declassReaches_of_modelStepReaches_aux {done : State → List Effect → Prop}
    {s : State} {tr : List Effect} (h : ModelStepReaches model envM oracle done s tr) :
    ∀ (pfx acc : List Effect), tr = pfx ++ acc →
      (∀ sf suf, done sf (pfx ++ suf) → traceAvoidsSites sites suf) →
      DeclassReaches model envM oracle sites splice done [] s tr := by
  induction h with
  | here hd => intro _ _ _ _; exact .here hd
  | @step s tr hrun hprog hnext ih =>
    intro pfx acc htr havoid
    have hnoCut : sites.lookup s.pc = none := by
      rcases hprog with ⟨s', hs'⟩
      rcases modelStepReaches_exists_done (hnext s' hs') with ⟨sf, suf, hd⟩
      exact havoid sf _ (by simpa [htr, List.append_assoc] using hd) s.pc
        (List.mem_append_left suf
          (List.mem_append_right acc (leakageModel_stepEffects_pc_mem model envM.prog s s')))
    exact .stepNormal hrun hnoCut hprog fun s' hs' =>
      ih s' hs' pfx (acc ++ model.stepEffects envM.prog s s') (by simp [htr, List.append_assoc]) havoid

/-- Lift any `ModelStepReaches` derivation whose newly emitted suffix after `pfx` avoids `sites`
    into a zero-leak `DeclassReaches` derivation (working identically for both `splice = false`
    and `splice = true`). The final state `sf` itself is allowed to sit at a PC in `sites`. -/
theorem _root_.Specs.Dsl.DeclassReaches.of_modelStepReaches_avoiding
    {done : State → List Effect → Prop} {s : State} {pfx : List Effect}
    (h : ModelStepReaches model envM oracle done s pfx)
    (havoid : ∀ sf suf, done sf (pfx ++ suf) → traceAvoidsSites sites suf) :
    DeclassReaches model envM oracle sites splice done [] s pfx :=
  declassReaches_of_modelStepReaches_aux h pfx [] (by simp) havoid

/-- Lift any `ModelStepReaches` derivation whose postcondition fixes
    `ctTrace? tr = some (t_pfx ++ t_suf)` from a prefix with `ctTrace? pfx = some t_pfx`, needing
    only `traceAvoidsSites sites t_suf` on the public projected suffix trace `t_suf`. -/
theorem _root_.Specs.Dsl.DeclassReaches.of_modelStepReaches_ctTrace_avoiding
    {done : State → List Effect → Prop} {s : State} {pfx t_pfx t_suf : List Effect}
    (hpfx : ctTrace? pfx = some t_pfx) (havoid : traceAvoidsSites sites t_suf)
    (hct : ∀ sf tr, done sf tr → ctTrace? tr = some (t_pfx ++ t_suf))
    (h : ModelStepReaches model envM oracle done s pfx) :
    DeclassReaches model envM oracle sites splice done [] s pfx :=
  DeclassReaches.of_modelStepReaches_avoiding h fun sf _ hd =>
    traceAvoidsSites_of_ctTrace? (ctTrace?_suffix_of_append hpfx (hct sf _ hd)) havoid

/-- Prefix a `DeclassReaches` tail with a `ModelStepReaches` phase whose projected suffix avoids
    `sites` (useful for multi-cut sequential composition). -/
theorem _root_.Specs.Dsl.DeclassReaches.bind_avoiding {mid done : State → List Effect → Prop}
    {leaks : List Declass} {s : State} {pfx t_pfx t_suf : List Effect}
    (hpfx : ctTrace? pfx = some t_pfx) (havoid : traceAvoidsSites sites t_suf)
    (hct : ∀ sf tr, mid sf tr → ctTrace? tr = some (t_pfx ++ t_suf))
    (h1 : ModelStepReaches model envM oracle mid s pfx)
    (h2 : ∀ s' tr', mid s' tr' →
      DeclassReaches model envM oracle sites splice done leaks s' tr') :
    DeclassReaches model envM oracle sites splice done leaks s pfx :=
  (DeclassReaches.of_modelStepReaches_ctTrace_avoiding hpfx havoid hct h1).bind h2

/-- Execute a single `.branch invert` cut at `cutPc` and continue with `hnext` (uniform across
    `splice = false` and `splice = true`, and arbitrary multi-cut `sites`). -/
theorem _root_.Specs.Dsl.DeclassReaches.branchCut {done : State → List Effect → Prop}
    {b : Bool} {rest : List Declass} {s : State} {tr : List Effect}
    {cutPc : BitVec 64} {invert actual : Bool} {inst : Instr} {offset : BitVec 64}
    (hrun : s.status = .Running) (hpc : s.pc = cutPc)
    (hcut : sites.lookup cutPc = some (.branch invert))
    (hfetch : envM.prog.fetchState s = some inst)
    (hbr : condBranchInfo? s inst = some (actual, offset))
    (hchk : splice = false → actual = (b != invert))
    (hnext :
      let taken := b != invert
      let s' := if taken then s.setPC (cutPc + offset) else s.advancePC
      DeclassReaches model envM oracle sites splice done rest s'
        (tr ++ forcedBranchEffects model s s' inst taken)) :
    DeclassReaches model envM oracle sites splice done (.bit b :: rest) s tr := by
  subst hpc; exact .stepBranch hrun hcut hfetch hbr hchk hnext

/-- Execute a single `.value copies` cut at `cutPc`, take the architectural step from `sCut`,
    and continue with `hnext` (uniform across `splice = false` and `splice = true`, and arbitrary
    multi-cut `sites`). -/
theorem _root_.Specs.Dsl.DeclassReaches.valueCut {done : State → List Effect → Prop}
    {bs : List (BitVec 8)} {rest : List Declass} {s sCut : State} {tr : List Effect}
    {cutPc : BitVec 64} {copies : List SliceCopy}
    (hrun : s.status = .Running) (hpc : s.pc = cutPc)
    (hcut : sites.lookup cutPc = some (.value copies))
    (hact : if splice then spliceCopies? s copies bs = some sCut
            else checkCopies s copies bs = true ∧ sCut = s)
    (hprog : ∃ s', envM.step oracle tr sCut s')
    (hnext : ∀ s', envM.step oracle tr sCut s' →
      DeclassReaches model envM oracle sites splice done rest s'
        (tr ++ model.stepEffects envM.prog sCut s')) :
    DeclassReaches model envM oracle sites splice done (.bytes bs :: rest) s tr := by
  subst hpc; exact .stepValue hrun hcut hact hprog hnext

end ReachCombinators

/-! ## 3. Little-Endian Byte-Slice & `Mem.writeBytes` Framing Rules -/

/-- `bvToLeBytes v n` always has length `n`. -/
@[simp] theorem bvToLeBytes_length {w : Nat} (v : BitVec w) (n : Nat) :
    (bvToLeBytes v n).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [bvToLeBytes, ih]

private theorem bvToLeBytes_eq_of_getLsbD {w : Nat} {a b : BitVec w} :
    ∀ n, (∀ i, i < w → i < 8 * n → a.getLsbD i = b.getLsbD i) →
      bvToLeBytes a n = bvToLeBytes b n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [bvToLeBytes]; congr 1
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
      by_cases hiw : i < w
      · exact h i hiw (by omega)
      · rw [BitVec.getLsbD_of_ge a i (by omega), BitVec.getLsbD_of_ge b i (by omega)]
    · apply bvToLeBytes_eq_of_getLsbD n; intro i hiw hin
      simp only [BitVec.getLsbD_ushiftRight]
      by_cases h8 : 8 + i < w
      · exact h (8 + i) h8 (by omega)
      · rw [BitVec.getLsbD_of_ge a (8 + i) (by omega), BitVec.getLsbD_of_ge b (8 + i) (by omega)]

/-- Round-trip: reading back `bs.length` little-endian bytes written into any `w`-bit word
    recovers `bs` whenever `8 * bs.length ≤ w`. -/
theorem bvToLeBytes_bvWriteLeBytes {w : Nat} (v : BitVec w) (bs : List (BitVec 8))
    (hfit : 8 * bs.length ≤ w) :
    bvToLeBytes (bvWriteLeBytes v bs) bs.length = bs := by
  induction bs generalizing v with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.length_cons] at hfit ⊢
    simp only [bvWriteLeBytes, bvToLeBytes]; congr 1
    · exact BitVec.eq_of_getLsbD_eq fun i hi => by simp [hi, show i < w by omega]
    · have hshift :
          bvToLeBytes (((bvWriteLeBytes (v >>> 8) rest <<< 8) ||| b.zeroExtend w) >>> 8)
            rest.length =
          bvToLeBytes (bvWriteLeBytes (v >>> 8) rest) rest.length :=
        bvToLeBytes_eq_of_getLsbD rest.length fun i hiw _ => by
          have hi8 : 8 + i < w := by omega
          have hi8' : ¬ (8 + i < 8) := by omega
          simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
            BitVec.getLsbD_setWidth, hi8, decide_true, Bool.true_and, hi8', decide_false,
            Bool.not_false]
          rw [BitVec.getLsbD_of_ge b (8 + i) (by omega), Bool.or_false]
          congr 1; omega
      rw [hshift]; exact ih (v >>> 8) (by omega)

private theorem bvWriteLeBytes_bvToLeBytes_getLsbD {w : Nat} (n : Nat) (old v : BitVec w) (i : Nat)
    (hi : i < w) (hn : i < 8 * n) :
    (bvWriteLeBytes old (bvToLeBytes v n)).getLsbD i = v.getLsbD i := by
  induction n generalizing old v i with
  | zero => omega
  | succ n ih =>
    simp only [bvToLeBytes, bvWriteLeBytes, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · simp [h8]
    · simp only [h8, decide_false, Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false]
      rw [ih (old >>> 8) (v >>> 8) (i - 8) (by omega) (by omega), BitVec.getLsbD_ushiftRight]
      congr 1; omega

/-- Writing all 8 little-endian bytes of `v : BitVec 64` overwrites `old` completely with `v`. -/
theorem bvWriteLeBytes_bvToLeBytes_64 (old v : BitVec 64) :
    bvWriteLeBytes old (bvToLeBytes v 8) = v :=
  BitVec.eq_of_getLsbD_eq fun i hi => bvWriteLeBytes_bvToLeBytes_getLsbD 8 old v i hi hi

/-- Writing all 16 little-endian bytes of `v : BitVec 128` overwrites `old` completely with `v`. -/
theorem bvWriteLeBytes_bvToLeBytes_128 (old v : BitVec 128) :
    bvWriteLeBytes old (bvToLeBytes v 16) = v :=
  BitVec.eq_of_getLsbD_eq fun i hi => bvWriteLeBytes_bvToLeBytes_getLsbD 16 old v i hi hi

private theorem inRegion_succ_iff {base a : BitVec 64} {n : Nat} :
    InRegion base (n + 1) a ↔ a = base ∨ (a ≠ base ∧ InRegion (base + 1#64) n a) := by
  simp only [InRegion]
  by_cases heq : a = base
  · subst heq; simp
  · have hpos : (a - base).toNat ≠ 0 := fun h0 => heq (by
      have : a - base = 0#64 := BitVec.eq_of_toNat_eq h0; bv_omega)
    have hdec : (a - (base + 1#64)).toNat = (a - base).toNat - 1 := by bv_omega
    exact ⟨fun h => .inr ⟨heq, by omega⟩, fun h => by
      rcases h with rfl | ⟨_, h⟩
      · exact absurd rfl heq
      · omega⟩

private theorem mem_write8_meta (m : Memory) (addr : BitVec 64) (val : BitVec 8)
    (hmr : m.metaReadable addr = true) (a : BitVec 64) :
    (m.write8 addr val).perm a = m.perm a ∧
    (m.write8 addr val).isAnon a = m.isAnon a ∧
    (m.write8 addr val).isLazyFree a = m.isLazyFree a ∧
    (m.write8 addr val).metaReadable a = m.metaReadable a := by
  by_cases ha : a = addr
  · subst ha
    simp only [Mem.write8, Mem.perm, AsmCore.Mem.isAnon, AsmCore.Mem.isLazyFree, Mem.metaReadable,
      ↓reduceIte] at hmr ⊢
    cases h : m.cells a with
    | none => exact ⟨rfl, rfl, rfl, rfl⟩
    | some cell =>
      rcases cell with ⟨pv, b⟩
      cases pv with
      | none => exact ⟨rfl, rfl, rfl, rfl⟩
      | some pvm =>
        rcases pvm with ⟨p, v⟩
        simp only [h, VmMeta.readable, Bool.not_eq_true'] at hmr
        simp [VmMeta.onWrite, VmMeta.readable, hmr]
  · simp [Mem.write8, Mem.perm, AsmCore.Mem.isAnon, AsmCore.Mem.isLazyFree, Mem.metaReadable, ha]

private theorem mem_allPerm_of_perm_eq {m₁ m₂ : Memory} (hp : ∀ a, m₁.perm a = m₂.perm a)
    (f : Option Perm → Bool) (addr : BitVec 64) :
    ∀ n, m₁.allPerm f addr n = m₂.allPerm f addr n
  | 0 => rfl
  | n + 1 => by simp only [Mem.allPerm, hp addr, mem_allPerm_of_perm_eq hp f (addr + 1#64) n]

private theorem mem_allMetaReadable_of_eq {m₁ m₂ : Memory}
    (hmr : ∀ a, m₁.metaReadable a = m₂.metaReadable a) (addr : BitVec 64) :
    ∀ n, m₁.allMetaReadable addr n = m₂.allMetaReadable addr n
  | 0 => rfl
  | n + 1 => by
    simp only [Mem.allMetaReadable, hmr addr, mem_allMetaReadable_of_eq hmr (addr + 1#64) n]

private theorem mem_writeBytes_meta (m : Memory) (base : BitVec 64) (bs : List (BitVec 8))
    (hmr : m.allMetaReadable base bs.length = true) :
    (∀ a, (m.writeBytes base bs).perm a = m.perm a) ∧
    (∀ a, (m.writeBytes base bs).isAnon a = m.isAnon a) ∧
    (∀ a, (m.writeBytes base bs).isLazyFree a = m.isLazyFree a) ∧
    (∀ a, (m.writeBytes base bs).metaReadable a = m.metaReadable a) := by
  induction bs generalizing m base with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | cons b rest ih =>
    simp only [List.length_cons, Mem.allMetaReadable, Bool.and_eq_true] at hmr
    have h8 := mem_write8_meta m base b hmr.1
    have hmr' : (m.write8 base b).allMetaReadable (base + 1#64) rest.length = true :=
      (mem_allMetaReadable_of_eq (fun a => (h8 a).2.2.2) (base + 1#64) rest.length).trans hmr.2
    rcases ih (m.write8 base b) (base + 1#64) hmr' with ⟨hp, ha, hl, hm⟩
    exact ⟨fun a => (hp a).trans (h8 a).1, fun a => (ha a).trans (h8 a).2.1,
      fun a => (hl a).trans (h8 a).2.2.1, fun a => (hm a).trans (h8 a).2.2.2⟩

private theorem mem_writeBytes_cells_outside (m : Memory) (base : BitVec 64) (bs : List (BitVec 8))
    {a : BitVec 64} (hout : ¬ InRegion base bs.length a) :
    (m.writeBytes base bs).cells a = m.cells a := by
  induction bs generalizing m base with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.length_cons, inRegion_succ_iff, not_or, not_and] at hout
    simp only [Mem.writeBytes]
    rw [ih (m.write8 base b) (base + 1#64) (hout.2 hout.1)]
    simp [Mem.write8, hout.1]

/-- Reading back `bs.length` bytes written at `base` recovers `bs` whenever `bs.length ≤ 2 ^ 64`. -/
theorem mem_readBytes_writeBytes (m : Memory) (base : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64) :
    (m.writeBytes base bs).readBytes base bs.length = bs := by
  induction bs generalizing m base with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.length_cons] at hlen ⊢
    simp only [Mem.writeBytes, Mem.readBytes]; congr 1
    · have hout : ¬ InRegion (base + 1#64) rest.length base := by
        simp only [InRegion, Nat.not_lt]
        have : (base - (base + 1#64)).toNat = 2 ^ 64 - 1 := by bv_omega
        omega
      rw [Mem.read8, mem_writeBytes_cells_outside (m.write8 base b) (base + 1#64) rest hout]
      simp [Mem.write8]
    · exact ih (m.write8 base b) (base + 1#64) (by omega)

private theorem mem_allPerm_at {m : Memory} {f : Option Perm → Bool} {base a : BitVec 64} {n : Nat}
    (hall : m.allPerm f base n = true) (hin : InRegion base n a) :
    f (m.perm a) = true := by
  induction n generalizing base with
  | zero => simp [InRegion] at hin
  | succ n ih =>
    simp only [Mem.allPerm, Bool.and_eq_true] at hall
    rcases inRegion_succ_iff.mp hin with rfl | ⟨_, hin'⟩
    · exact hall.1
    · exact ih hall.2 hin'

/-- Writing bytes to a `canWrite` range preserves every frozen byte (`Mem.KeepsFrozen`). -/
theorem mem_writeBytes_keepsFrozen (m : Memory) (base : BitVec 64) (bs : List (BitVec 8))
    (hcw : m.canWrite base bs.length = true) :
    m.KeepsFrozen (m.writeBytes base bs) := by
  intro a hfr
  have hout : ¬ InRegion base bs.length a := fun hin => by
    have hw := mem_allPerm_at hcw hin
    simp only [Mem.Frozen, Option.frozen, Perm.frozen] at hfr
    cases hp : m.perm a with
    | none => rw [hp] at hfr; cases hfr
    | some p =>
      rw [hp] at hfr hw
      cases p with | mk r w x => cases r <;> cases w <;> cases x <;> simp at hfr hw
  have hcell := mem_writeBytes_cells_outside m base bs hout
  exact ⟨by simp [Mem.read8, hcell], by simp [Mem.perm, hcell], by simp [Mem.vmMeta, hcell]⟩

private theorem mem_keepsFrozen_refl (m : Memory) : m.KeepsFrozen m :=
  fun _ _ => ⟨rfl, rfl, rfl⟩

private theorem mem_keepsFrozen_trans {m₁ m₂ m₃ : Memory}
    (h12 : m₁.KeepsFrozen m₂) (h23 : m₂.KeepsFrozen m₃) :
    m₁.KeepsFrozen m₃ := fun a hfr => by
  rcases h12 a hfr with ⟨hr1, hp1, hv1⟩
  rcases h23 a (by simp only [Mem.Frozen, hp1]; exact hfr) with ⟨hr2, hp2, hv2⟩
  exact ⟨hr2.trans hr1, hp2.trans hp1, hv2.trans hv1⟩

private theorem isLazyFree_eq_of_vmMeta_eq {m m' : Memory} {a : BitVec 64}
    (hvm : m'.vmMeta a = m.vmMeta a) :
    m'.isLazyFree a = m.isLazyFree a := by
  simp only [AsmCore.Mem.isLazyFree, Mem.vmMeta] at hvm ⊢
  cases hc' : m'.cells a <;> cases hc : m.cells a <;> simp [hc', hc] at hvm ⊢
  · rename_i c'; rcases c' with ⟨pv', _⟩; cases pv' <;> simp at hvm ⊢
  · rename_i c; rcases c with ⟨pv, _⟩; cases pv <;> simp at hvm ⊢
  · rename_i c' c; rcases c' with ⟨pv', _⟩; rcases c with ⟨pv, _⟩
    cases pv' <;> cases pv <;> simp at hvm ⊢
    · rw [hvm]

private theorem mem_writeBytes_cells_of_exec (m : Memory) (base : BitVec 64) (bs : List (BitVec 8))
    (hcw : m.canWrite base bs.length = true) {a : BitVec 64} (hx : (m.perm a).x = true) :
    (m.writeBytes base bs).cells a = m.cells a := by
  apply mem_writeBytes_cells_outside
  intro hin
  have hw := mem_allPerm_at hcw hin
  cases hp : m.perm a with
  | none => rw [hp] at hx; cases hx
  | some p => rw [hp] at hx hw; simp [hx] at hw

private theorem mem_fetchMem_of_exec_perm (prog : Program) {m m' : Memory}
    (hp : ∀ a, m'.perm a = m.perm a)
    (hx : ∀ a, (m.perm a).x = true → m'.cells a = m.cells a) (pc : BitVec 64) :
    prog.fetchMem m' pc = prog.fetchMem m pc := by
  have hex : m'.canExec pc 4 = m.canExec pc 4 := mem_allPerm_of_perm_eq hp _ pc 4
  simp only [CpuProgram.fetchMem, hex]
  by_cases halign : pc.toNat % 4 ≠ 0
  · simp [halign]
  · simp only [halign, ↓reduceIte]
    cases hce : m.canExec pc 4 with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hbyte : ∀ k : Nat, k < 4 →
          m'.read8 (pc + BitVec.ofNat 64 k) = m.read8 (pc + BitVec.ofNat 64 k) := fun k hk => by
        have hkx : (m.perm (pc + BitVec.ofNat 64 k)).x = true := mem_allPerm_at hce (by
          simp only [InRegion]
          have : pc + BitVec.ofNat 64 k - pc = BitVec.ofNat 64 k := by bv_omega
          rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk)
        simp only [Mem.read8, hx _ hkx]
      have hread : m'.read32 pc = m.read32 pc := by
        simp only [Mem.read32, hbyte 0 (by omega), hbyte 1 (by omega),
          hbyte 2 (by omega), hbyte 3 (by omega)]
      rw [hread]

/-- Any `Mem.KeepsFrozen` transition preserves `CodeBytesLoaded`. -/
theorem codeBytesLoaded_of_keepsFrozen {base : BitVec 64} {bs : List (BitVec 8)} {m m' : Memory}
    (hkf : m.KeepsFrozen m') (hload : CodeBytesLoaded base bs m) :
    CodeBytesLoaded base bs m' := by
  intro i hi
  rcases hload i hi with ⟨hp, hlf, hr⟩
  have hfr : m.Frozen (base + BitVec.ofNat 64 i) := by simp [Mem.Frozen, hp, Perm.rx, Perm.frozen]
  rcases hkf _ hfr with ⟨hr', hp', hvm'⟩
  exact ⟨hp'.trans hp, (isLazyFree_eq_of_vmMeta_eq hvm').trans hlf, hr'.trans hr⟩

/-! ### Compositional `SepProp` & `Mem.writeBytes` Frame/Update Rules -/

private theorem heap_disjoint_symm {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) : h₂.Disjoint h₁ :=
  ⟨fun a => by
     rcases hd.1 a with h | h | ⟨b, h1, h2⟩
     · exact .inr (.inl h)
     · exact .inl h
     · exact .inr (.inr ⟨b, h2, h1⟩),
   fun γ => (hd.2.1 γ).symm, fun γ k => (hd.2.2.1 γ k).symm,
   fun γ m k v h => hd.2.2.2 γ m k v h.symm⟩

private theorem heap_union_comm {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) :
    h₁.union h₂ = h₂.union h₁ := by
  cases h₁ with | mk p₁ a₁ f₁ =>
  cases h₂ with | mk p₂ a₂ f₂ =>
  simp only [Heap.union]; congr 1
  · funext a
    rcases hd.1 a with h | h | ⟨b, h1, h2⟩
    · change p₁ a = none at h; rw [h]; cases p₂ a <;> rfl
    · change p₂ a = none at h; rw [h]; cases p₁ a <;> rfl
    · change p₁ a = some (.ro b) at h1; change p₂ a = some (.ro b) at h2; rw [h1, h2]
  · funext γ
    rcases hd.2.1 γ with h | h
    · change a₁ γ = none at h; rw [h]; cases a₂ γ <;> rfl
    · change a₂ γ = none at h; rw [h]; cases a₁ γ <;> rfl
  · funext γ k
    rcases hd.2.2.1 γ k with h | h
    · change f₁ γ k = none at h; rw [h]; cases f₂ γ k <;> rfl
    · change f₂ γ k = none at h; rw [h]; cases f₁ γ k <;> rfl

private theorem heap_union_assoc (h₁ h₂ h₃ : Heap) :
    (h₁.union h₂).union h₃ = h₁.union (h₂.union h₃) := by
  cases h₁ with | mk p₁ a₁ f₁ =>
  cases h₂ with | mk p₂ a₂ f₂ =>
  cases h₃ with | mk p₃ a₃ f₃ =>
  simp only [Heap.union]; congr 1
  · funext a; cases p₁ a <;> rfl
  · funext γ; cases a₁ γ <;> rfl
  · funext γ k; cases f₁ γ k <;> rfl

/-- Commutativity of separating conjunction `P ∗ Q = Q ∗ P`. -/
theorem sepProp_sepConj_comm (P Q : SepProp) : P ∗ Q = Q ∗ P := by
  ext h
  exact ⟨fun ⟨h₁, h₂, hd, he, hh₁, hh₂⟩ => ⟨h₂, h₁, heap_disjoint_symm hd, he.trans (heap_union_comm hd), hh₂, hh₁⟩,
    fun ⟨h₂, h₁, hd, he, hh₂, hh₁⟩ => ⟨h₁, h₂, heap_disjoint_symm hd, he.trans (heap_union_comm hd), hh₁, hh₂⟩⟩

private theorem sepProp_sepConj_assoc_lr {P Q R : SepProp} {h : Heap}
    (hh : ((P ∗ Q) ∗ R).holds h) : (P ∗ (Q ∗ R)).holds h := by
  rcases hh with ⟨_, h₃, hd₁₂₃, rfl, ⟨h₁, h₂, hd₁₂, rfl, hh₁, hh₂⟩, hh₃⟩
  have hd₂₃ : h₂.Disjoint h₃ := by
    refine ⟨fun a => ?_, fun γ => ?_, fun γ k => ?_, fun γ m k v h => ?_⟩
    · rcases hd₁₂₃.1 a with h12 | h3 | ⟨b, h12, h3⟩
      · simp only [Heap.union] at h12; cases h1 : h₁.phys a <;> simp [h1] at h12; exact .inl h12
      · exact .inr (.inl h3)
      · simp only [Heap.union] at h12
        cases h1 : h₁.phys a with
        | none => rw [h1] at h12; exact .inr (.inr ⟨b, h12, h3⟩)
        | some _ =>
          rw [h1] at h12; cases h12
          rcases hd₁₂.1 a with h1' | h2' | ⟨b', h1', h2'⟩
          · rw [h1] at h1'; cases h1'
          · exact .inl h2'
          · rw [h1] at h1'; cases h1'; exact .inr (.inr ⟨b, h2', h3⟩)
    · rcases hd₁₂₃.2.1 γ with h12 | h3
      · simp only [Heap.union] at h12; cases h1 : h₁.auth γ <;> simp [h1] at h12; exact .inl h12
      · exact .inr h3
    · rcases hd₁₂₃.2.2.1 γ k with h12 | h3
      · simp only [Heap.union] at h12; cases h1 : h₁.frag γ k <;> simp [h1] at h12; exact .inl h12
      · exact .inr h3
    · rcases h with ⟨hm, hv⟩ | ⟨hm, hv⟩
      · have h1n : h₁.auth γ = none := (hd₁₂.2.1 γ).elim id fun h2 => by rw [hm] at h2; cases h2
        exact hd₁₂₃.2.2.2 γ m k v (.inl ⟨by simp [Heap.union, h1n, hm], hv⟩)
      · have h1n : h₁.frag γ k = none := (hd₁₂.2.2.1 γ k).elim id fun h2 => by rw [hv] at h2; cases h2
        exact hd₁₂₃.2.2.2 γ m k v (.inr ⟨hm, by simp [Heap.union, h1n, hv]⟩)
  have hd₁_₂₃ : h₁.Disjoint (h₂.union h₃) := by
    refine ⟨fun a => ?_, fun γ => ?_, fun γ k => ?_, fun γ m k v h => ?_⟩
    · rcases hd₁₂.1 a with h1 | h2 | ⟨b, h1, h2⟩
      · exact .inl h1
      · rcases hd₁₂₃.1 a with h12 | h3 | ⟨b, h12, h3⟩
        · simp only [Heap.union] at h12
          cases h1 : h₁.phys a with
          | none => exact .inl rfl
          | some _ => simp [h1] at h12
        · exact .inr (.inl (by simp [Heap.union, h2, h3]))
        · simp only [Heap.union] at h12
          cases h1 : h₁.phys a with
          | none => exact .inl rfl
          | some _ => rw [h1] at h12; cases h12; exact .inr (.inr ⟨b, rfl, by simp [Heap.union, h2, h3]⟩)
      · exact .inr (.inr ⟨b, h1, by simp [Heap.union, h2]⟩)
    · rcases hd₁₂.2.1 γ with h1 | h2
      · exact .inl h1
      · rcases hd₁₂₃.2.1 γ with h12 | h3
        · simp only [Heap.union] at h12
          cases h1 : h₁.auth γ with
          | none => exact .inl rfl
          | some _ => simp [h1] at h12
        · exact .inr (by simp [Heap.union, h2, h3])
    · rcases hd₁₂.2.2.1 γ k with h1 | h2
      · exact .inl h1
      · rcases hd₁₂₃.2.2.1 γ k with h12 | h3
        · simp only [Heap.union] at h12
          cases h1 : h₁.frag γ k with
          | none => exact .inl rfl
          | some _ => simp [h1] at h12
        · exact .inr (by simp [Heap.union, h2, h3])
    · rcases h with ⟨hm, hv⟩ | ⟨hm, hv⟩
      · simp only [Heap.union] at hv
        cases h2f : h₂.frag γ k with
        | some v' => rw [h2f] at hv; cases hv; exact hd₁₂.2.2.2 γ m k v (.inl ⟨hm, h2f⟩)
        | none => rw [h2f] at hv; exact hd₁₂₃.2.2.2 γ m k v (.inl ⟨by simp [Heap.union, hm], hv⟩)
      · simp only [Heap.union] at hm
        cases h2a : h₂.auth γ with
        | some m' => rw [h2a] at hm; cases hm; exact hd₁₂.2.2.2 γ m k v (.inr ⟨h2a, hv⟩)
        | none => rw [h2a] at hm; exact hd₁₂₃.2.2.2 γ m k v (.inr ⟨hm, by simp [Heap.union, hv]⟩)
  exact ⟨h₁, h₂.union h₃, hd₁_₂₃, heap_union_assoc h₁ h₂ h₃, hh₁, ⟨h₂, h₃, hd₂₃, rfl, hh₂, hh₃⟩⟩

/-- Associativity of separating conjunction `(P ∗ Q) ∗ R = P ∗ (Q ∗ R)`. -/
theorem sepProp_sepConj_assoc (P Q R : SepProp) : (P ∗ Q) ∗ R = P ∗ (Q ∗ R) := by
  ext h
  refine ⟨sepProp_sepConj_assoc_lr, fun hh => ?_⟩
  rw [sepProp_sepConj_comm P, sepProp_sepConj_comm Q R] at hh
  have hh' := sepProp_sepConj_assoc_lr hh
  rwa [sepProp_sepConj_comm R, sepProp_sepConj_comm Q P] at hh'

private theorem mem_write8_frame_aux {m : Memory} {a : BitVec 64} {old new : BitVec 8}
    {h₁ h₁' hR : Heap}
    (hdisj : h₁.Disjoint hR) (hmat : (h₁.union hR).Matches m)
    (h1a : h₁.phys a = some (.rw old)) (h1'a : h₁'.phys a = some (.rw new))
    (h1'ne : ∀ x, x ≠ a → h₁'.phys x = h₁.phys x)
    (hauth : h₁'.auth = h₁.auth) (hfrag : h₁'.frag = h₁.frag) :
    h₁'.Disjoint hR ∧ (h₁'.union hR).Matches (m.write8 a new) := by
  have haMat := hmat.1 a (.rw old) (by simp [Heap.union, h1a])
  have hmeta := mem_write8_meta m a new haMat.2.2
  have hdisj' : h₁'.Disjoint hR :=
    ⟨fun x => by
      by_cases hx : x = a
      · subst hx
        rcases hdisj.1 x with h1 | h2 | ⟨_, h1, _⟩
        · rw [h1a] at h1; cases h1
        · exact .inr (.inl h2)
        · rw [h1a] at h1; cases h1
      · rw [h1'ne x hx]; exact hdisj.1 x,
     by simpa [hauth] using hdisj.2.1, by simpa [hfrag] using hdisj.2.2.1,
     by simpa [hauth, hfrag] using hdisj.2.2.2⟩
  refine ⟨hdisj', fun x c hc => ?_, by simpa [Heap.union, Heap.GhostValid, hauth, hfrag] using hmat.2⟩
  by_cases hx : x = a
  · subst hx
    simp only [Heap.union, h1'a, Option.some.injEq] at hc
    subst hc
    exact ⟨by simp [Mem.read8, Mem.write8], (hmeta x).1.trans haMat.2.1,
      (hmeta x).2.2.2.trans haMat.2.2⟩
  · have hphys : (h₁'.union hR).phys x = (h₁.union hR).phys x := by simp [Heap.union, h1'ne x hx]
    rw [hphys] at hc
    have hcell : (m.write8 a new).cells x = m.cells x := by simp [Mem.write8, hx]
    have hold := hmat.1 x c hc
    cases c <;> simpa [Mem.read8, Mem.perm, Mem.metaReadable, hcell] using hold

private theorem mem_write8_pointsTo8_frame {m : Memory} {a : BitVec 64} {old new : BitVec 8}
    {R : SepProp} (hsat : m ⊨ pointsTo8 a old ∗ R) :
    m.write8 a new ⊨ pointsTo8 a new ∗ R := by
  rcases hsat with ⟨_, ⟨_, hR, hdisj, rfl, rfl, hhR⟩, hmat⟩
  rcases mem_write8_frame_aux (h₁' := Heap.singleton a new) (a := a) (old := old) (new := new)
      hdisj hmat (by simp [Heap.singleton]) (by simp [Heap.singleton])
      (fun x hx => by simp [Heap.singleton, hx]) rfl rfl with ⟨hdisj', hmat'⟩
  exact ⟨_, ⟨Heap.singleton a new, hR, hdisj', rfl, rfl, hhR⟩, hmat'⟩

/-- Direct `Mem.writeBytes` frame/update rule for `pointsToBytes`: overwriting an owned
    byte-slice buffer updates `pointsToBytes a old` to `pointsToBytes a new` while preserving any
    disjoint frame `R` (including any other disjoint buffers in `R`). -/
theorem mem_writeBytes_pointsToBytes_frame {m : Memory} {a : BitVec 64}
    {old new : List (BitVec 8)} {R : SepProp}
    (hsat : m ⊨ pointsToBytes a old ∗ R) (hlen : old.length = new.length) :
    m.writeBytes a new ⊨ pointsToBytes a new ∗ R := by
  induction old generalizing m a new R with
  | nil => cases new with | nil => exact hsat | cons _ _ => simp at hlen
  | cons b rest ih =>
    cases new with
    | nil => simp at hlen
    | cons b' rest' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [pointsToBytes, Mem.writeBytes] at hsat ⊢
      rw [sepProp_sepConj_assoc] at hsat
      have h1 := mem_write8_pointsTo8_frame (new := b') hsat
      rw [← sepProp_sepConj_assoc, sepProp_sepConj_comm (pointsTo8 a b'),
        sepProp_sepConj_assoc] at h1
      have h2 := ih (R := pointsTo8 a b' ∗ R) h1 hlen
      rw [← sepProp_sepConj_assoc, sepProp_sepConj_comm (pointsToBytes (a + 1#64) rest'),
        sepProp_sepConj_assoc] at h2
      rwa [sepProp_sepConj_assoc]

private theorem mem_write8_memRegion_frame {m : Memory} {base a : BitVec 64} {len : Nat}
    {v : BitVec 8} {R : SepProp}
    (hsat : m ⊨ memRegion base len ∗ R) (ha : InRegion base len a) :
    m.write8 a v ⊨ memRegion base len ∗ R := by
  rcases hsat with ⟨_, ⟨_, hR, hdisj, rfl, ⟨m0, rfl⟩, hhR⟩, hmat⟩
  rcases mem_write8_frame_aux (h₁' := regionHeap base len (m0.write8 a v)) (a := a)
      (old := m0.read8 a) (new := v) hdisj hmat (by simp [regionHeap, ha])
      (by simp [regionHeap, ha, Mem.read8, Mem.write8])
      (fun x hx => by by_cases hr : InRegion base len x <;> simp [regionHeap, hr, Mem.read8, Mem.write8, hx]) rfl rfl with ⟨hdisj', hmat'⟩
  exact ⟨_, ⟨regionHeap base len (m0.write8 a v), hR, hdisj', rfl, ⟨m0.write8 a v, rfl⟩, hhR⟩, hmat'⟩

/-- Direct `Mem.writeBytes` frame rule for `memRegion`: writing any byte slice lying inside
    `[base, base + len)` preserves `memRegion base len ∗ R`. -/
theorem mem_writeBytes_memRegion_frame {m : Memory} {base sub : BitVec 64} {len : Nat}
    {bs : List (BitVec 8)} {R : SepProp}
    (hsat : m ⊨ memRegion base len ∗ R)
    (hsub : ∀ a, InRegion sub bs.length a → InRegion base len a) :
    m.writeBytes sub bs ⊨ memRegion base len ∗ R := by
  induction bs generalizing m sub with
  | nil => exact hsat
  | cons b rest ih =>
    exact ih (mem_write8_memRegion_frame (v := b) hsat (hsub sub (by simp [InRegion]))) fun a ha =>
      hsub a (by
        simp only [List.length_cons, inRegion_succ_iff]
        by_cases heq : a = sub
        · exact .inl heq
        · exact .inr ⟨heq, ha⟩)

private def HeapPhysMatches (h : Heap) (m : Memory) : Prop :=
  ∀ a c, h.phys a = some c →
    match c with
    | .rw b => m.read8 a = b ∧ m.perm a = some Perm.rw ∧ m.metaReadable a = true
    | .ro b => m.read8 a = b ∧ (m.perm a).r = true ∧ m.metaReadable a = true
    | .protNone => m.perm a = some Perm.protNone ∧ m.metaReadable a = true
    | .lazy => m.perm a = some Perm.rw

private theorem pointsToBytes_props_aux {m : Memory} :
    ∀ (addr : BitVec 64) (bs : List (BitVec 8)) (h : Heap),
      (pointsToBytes addr bs).holds h → HeapPhysMatches h m →
      (∀ a, InRegion addr bs.length a → ∃ b, h.phys a = some (.rw b)) ∧
      m.canRead addr bs.length = true ∧ m.canWrite addr bs.length = true ∧
      m.readBytes addr bs.length = bs ∧ bs.length ≤ 2 ^ 64
  | _, [], _, _, _ => ⟨fun _ hin => by simp [InRegion] at hin, rfl, rfl, rfl, by simp⟩
  | addr, b :: rest, h, hh, hpm => by
    rcases hh with ⟨_, h2, hdisj, rfl, rfl, hh2⟩
    have ha := hpm addr (.rw b) (by simp [Heap.union, Heap.singleton])
    have hpm2 : HeapPhysMatches h2 m := fun x c hx => by
      have hne : x ≠ addr := fun heq => by
        subst heq
        rcases hdisj.1 x with h1 | h2 | ⟨_, h1, _⟩
        · simp [Heap.singleton] at h1
        · rw [hx] at h2; cases h2
        · simp [Heap.singleton] at h1
      exact hpm x c (by simp [Heap.union, Heap.singleton, hne, hx])
    rcases pointsToBytes_props_aux (addr + 1#64) rest h2 hh2 hpm2 with
      ⟨hown2, hcr2, hcw2, hrb2, _⟩
    have hlt : rest.length < 2 ^ 64 := by
      by_cases hlt : rest.length < 2 ^ 64
      · exact hlt
      · exfalso
        have hge : 2 ^ 64 ≤ rest.length := Nat.le_of_not_lt hlt
        have hin0 : InRegion (addr + 1#64) rest.length addr := by
          simp only [InRegion]
          have : (addr - (addr + 1#64)).toNat = 2 ^ 64 - 1 := by bv_omega
          omega
        rcases hown2 addr hin0 with ⟨_, hb'⟩
        rcases hdisj.1 addr with h1 | h2 | ⟨_, h1, _⟩
        · simp [Heap.singleton] at h1
        · rw [hb'] at h2; cases h2
        · simp [Heap.singleton] at h1
    simp only [Mem.canRead, Bool.and_eq_true] at hcr2 ⊢
    simp only [Mem.canWrite] at hcw2 ⊢
    refine ⟨fun a hin => ?_,
      ⟨by simp [List.length_cons, Mem.allPerm, ha.2.1, Perm.rw, hcr2.1],
       by simp [List.length_cons, Mem.allMetaReadable, ha.2.2, hcr2.2]⟩,
      by simp [List.length_cons, Mem.allPerm, ha.2.1, Perm.rw, hcw2],
      by simp [List.length_cons, Mem.readBytes, ha.1, hrb2],
      by simp only [List.length_cons]; omega⟩
    rcases inRegion_succ_iff.mp hin with rfl | ⟨hne, hin2⟩
    · exact ⟨b, by simp [Heap.union, Heap.singleton]⟩
    · rcases hown2 a hin2 with ⟨b', hb'⟩
      exact ⟨b', by simp [Heap.union, Heap.singleton, hne, hb']⟩

/-- Extract `canRead`, `canWrite`, `readBytes`, and `bs.length ≤ 2 ^ 64` from
    `m ⊨ pointsToBytes addr bs ∗ R`. -/
theorem pointsToBytes_canRead_canWrite_readBytes {m : Memory} {addr : BitVec 64}
    {bs : List (BitVec 8)} {R : SepProp}
    (hsat : m ⊨ pointsToBytes addr bs ∗ R) :
    m.canRead addr bs.length = true ∧ m.canWrite addr bs.length = true ∧
    m.readBytes addr bs.length = bs ∧ bs.length ≤ 2 ^ 64 := by
  rcases hsat with ⟨_, ⟨h1, _, _, rfl, hh1, _⟩, hmat⟩
  exact (pointsToBytes_props_aux addr bs h1 hh1
    (fun a c hc => hmat.1 a c (by simp [Heap.union, hc]))).2

private theorem allPerm_of_forall_inRegion {m : Memory} {f : Option Perm → Bool}
    {addr : BitVec 64} :
    ∀ n, (∀ a, InRegion addr n a → f (m.perm a) = true) → m.allPerm f addr n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [Mem.allPerm, Bool.and_eq_true]
    exact ⟨h addr (by simp [InRegion]), allPerm_of_forall_inRegion n fun a ha => h a (by
      by_cases heq : a = addr; · exact inRegion_succ_iff.mpr (.inl heq)
      · exact inRegion_succ_iff.mpr (.inr ⟨heq, ha⟩))⟩

private theorem allMetaReadable_of_forall_inRegion {m : Memory} {addr : BitVec 64} :
    ∀ n, (∀ a, InRegion addr n a → m.metaReadable a = true) → m.allMetaReadable addr n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [Mem.allMetaReadable, Bool.and_eq_true]
    exact ⟨h addr (by simp [InRegion]), allMetaReadable_of_forall_inRegion n fun a ha => h a (by
      by_cases heq : a = addr; · exact inRegion_succ_iff.mpr (.inl heq)
      · exact inRegion_succ_iff.mpr (.inr ⟨heq, ha⟩))⟩

/-- Extract `canRead` and `canWrite` for any sub-range `[sub, sub + subLen)` lying inside
    `memRegion base len`. -/
theorem memRegion_canRead_canWrite {m : Memory} {base sub : BitVec 64} {len subLen : Nat}
    {R : SepProp}
    (hsat : m ⊨ memRegion base len ∗ R)
    (hsub : ∀ a, InRegion sub subLen a → InRegion base len a) :
    m.canRead sub subLen = true ∧ m.canWrite sub subLen = true := by
  rcases hsat with ⟨_, ⟨_, _, _, rfl, ⟨m0, rfl⟩, _⟩, hmat⟩
  have hcell : ∀ a, InRegion sub subLen a →
      m.perm a = some Perm.rw ∧ m.metaReadable a = true := fun a ha => by
    rcases hmat.1 a (.rw (m0.read8 a)) (by simp [Heap.union, regionHeap, hsub a ha]) with ⟨_, hp, hmr⟩
    exact ⟨hp, hmr⟩
  exact ⟨by simp only [Mem.canRead, Bool.and_eq_true]
            exact ⟨allPerm_of_forall_inRegion subLen fun a ha => by simp [(hcell a ha).1, Perm.rw],
              allMetaReadable_of_forall_inRegion subLen fun a ha => (hcell a ha).2⟩,
    allPerm_of_forall_inRegion subLen fun a ha => by simp [(hcell a ha).1, Perm.rw]⟩

/-! ## 4. `ByteLoc` / `checkCopies` / `spliceCopies?` Framing & Preservation -/

/-- Exact characterization of when `ByteLoc.writeAt?` succeeds. -/
theorem _root_.Specs.Dsl.ByteLoc.writeAt?_eq_some_iff
    {addrState s s' : State} {loc : ByteLoc} {bs : List (BitVec 8)} :
    ByteLoc.writeAt? addrState s loc bs = some s' ↔
      match loc with
      | .gpr idx =>
          idx.toNat < 30 ∧ bs.length ≤ 8 ∧
          s' = s.writeReg64 (.gpr idx) (bvWriteLeBytes (s.readReg64 (.gpr idx)) bs)
      | .vreg idx =>
          bs.length ≤ 16 ∧
          s' = s.writeVReg128 idx (bvWriteLeBytes (s.readVReg128 idx) bs)
      | .memReg base off =>
          let addr := addrState.readReg64 base + off
          s.mem.canRead addr bs.length = true ∧
          s.mem.canWrite addr bs.length = true ∧
          s' = s.setMem (s.mem.writeBytes addr bs) := by
  cases loc with
  | gpr idx =>
    simp only [ByteLoc.writeAt?]
    by_cases h : idx.toNat < 30 ∧ bs.length ≤ 8
    · simp [h.1, h.2, eq_comm]
    · simp only [Bool.and_eq_true, decide_eq_true_eq, h, ↓reduceIte, reduceCtorEq, false_iff]
      intro ⟨h1, h2, _⟩; exact h ⟨h1, h2⟩
  | vreg idx =>
    simp only [ByteLoc.writeAt?]
    by_cases h : bs.length ≤ 16
    · simp [h, eq_comm]
    · simp [h]
  | memReg base off =>
    simp only [ByteLoc.writeAt?]
    by_cases h : s.mem.canRead (addrState.readReg64 base + off) bs.length = true ∧
        s.mem.canWrite (addrState.readReg64 base + off) bs.length = true
    · simp [h.1, h.2, eq_comm]
    · simp only [Bool.and_eq_true, h, ↓reduceIte, reduceCtorEq, false_iff]
      intro ⟨h1, h2, _⟩; exact h ⟨h1, h2⟩

/-- Round-trip: reading back `bs.length` bytes after `ByteLoc.writeAt?` succeeds and returns `bs`
    whenever `addrState` agrees with `s` on the base register (for `.memReg`) and
    `bs.length ≤ 2 ^ 64`. -/
theorem _root_.Specs.Dsl.ByteLoc.read?_writeAt?_eq {addrState s s' : State} {loc : ByteLoc}
    {bs : List (BitVec 8)}
    (hw : ByteLoc.writeAt? addrState s loc bs = some s')
    (hlen : bs.length ≤ 2 ^ 64)
    (hbase : ∀ base off, loc = .memReg base off → addrState.readReg64 base = s.readReg64 base) :
    ByteLoc.read? s' loc bs.length = some bs := by
  rw [ByteLoc.writeAt?_eq_some_iff] at hw
  cases loc with
  | gpr idx =>
    rcases hw with ⟨hidx, hle, rfl⟩
    have hne31 : (idx == 31#5) = false := beq_false_of_ne fun heq => by
      have : idx.toNat = 31 := by subst heq; decide
      omega
    simp only [ByteLoc.read?, hidx, hle, decide_true, Bool.and_self, ↓reduceIte,
      CpuState.readReg64, CpuState.writeReg64, hne31, Bool.false_eq_true, RegFile.read,
      RegFile.write]
    exact congrArg some (bvToLeBytes_bvWriteLeBytes _ bs (by omega))
  | vreg idx =>
    rcases hw with ⟨hle, rfl⟩
    simp only [ByteLoc.read?, hle, ↓reduceIte, CpuState.readVReg128,
      CpuState.writeVReg128, VRegFile.read, VRegFile.write]
    exact congrArg some (bvToLeBytes_bvWriteLeBytes _ bs (by omega))
  | memReg base off =>
    rcases hw with ⟨hcr, hcw, rfl⟩
    simp only [Mem.canRead, Bool.and_eq_true] at hcr
    have hbaseEq := hbase base off rfl
    rcases mem_writeBytes_meta s.mem (addrState.readReg64 base + off) bs hcr.2 with
      ⟨hpermEq, _, _, hmrEq⟩
    have hcr' : (s.mem.writeBytes (addrState.readReg64 base + off) bs).canRead
        (s.readReg64 base + off) bs.length = true := by
      rw [← hbaseEq, Mem.canRead, mem_allPerm_of_perm_eq hpermEq, mem_allMetaReadable_of_eq hmrEq]
      simp [hcr.1, hcr.2]
    have hcw' : (s.mem.writeBytes (addrState.readReg64 base + off) bs).canWrite
        (s.readReg64 base + off) bs.length = true := by
      rw [← hbaseEq, Mem.canWrite, mem_allPerm_of_perm_eq hpermEq]; exact hcw
    have hreg : (s.setMem (s.mem.writeBytes (addrState.readReg64 base + off) bs)).readReg64 base =
        s.readReg64 base := by cases base <;> rfl
    simp only [ByteLoc.read?]
    rw [hreg]
    simp only [CpuState.setMem, hcr', hcw', Bool.and_self, ↓reduceIte]
    rw [← hbaseEq, mem_readBytes_writeBytes s.mem _ bs hlen]

/-- Round-trip: reading back `bs.length` bytes after `ByteLoc.write?` recovers `bs`. -/
theorem _root_.Specs.Dsl.ByteLoc.read?_write?_eq {s s' : State} {loc : ByteLoc}
    {bs : List (BitVec 8)}
    (hw : ByteLoc.write? s loc bs = some s')
    (hlen : bs.length ≤ 2 ^ 64) :
    ByteLoc.read? s' loc bs.length = some bs :=
  ByteLoc.read?_writeAt?_eq hw hlen (fun _ _ _ => rfl)

/-- Architectural and Linux-VM invariants preserved unconditionally by every successful
    `ByteLoc.writeAt?` and `spliceCopies?` call (`pc`, `sp`, `lr`, `status`, `fpcr`, `fpsr`,
    `dit`, `tpidrEl0`, `exclFails`, `os`, `perm`, `isAnon`, `isLazyFree`, `metaReadable`, and
    `Mem.KeepsFrozen`). -/
structure SplicePreserves (s s' : State) : Prop where
  pc : s'.pc = s.pc
  sp : s'.sp = s.sp
  lr : s'.readReg64 Reg.lr = s.readReg64 Reg.lr
  status : s'.status = s.status
  fpcr : s'.fpcr = s.fpcr
  fpsr : s'.fpsr = s.fpsr
  dit : s'.dit = s.dit
  tpidrEl0 : s'.tpidrEl0 = s.tpidrEl0
  exclFails : s'.exclFails = s.exclFails
  cpu : s'.cpu = s.cpu
  os : s'.os = s.os
  perm : ∀ a, s'.mem.perm a = s.mem.perm a
  isAnon : ∀ a, s'.mem.isAnon a = s.mem.isAnon a
  isLazyFree : ∀ a, s'.mem.isLazyFree a = s.mem.isLazyFree a
  metaReadable : ∀ a, s'.mem.metaReadable a = s.mem.metaReadable a
  keepsFrozen : s.mem.KeepsFrozen s'.mem
  execCells : ∀ a, (s.mem.perm a).x = true → s'.mem.cells a = s.mem.cells a

theorem SplicePreserves.zvaGranule {s s' : State} (h : SplicePreserves s s') :
    s'.zvaGranule = s.zvaGranule := congrArg CpuProfile.zvaGranule h.cpu

theorem SplicePreserves.cacheLine {s s' : State} (h : SplicePreserves s s') :
    s'.cacheLine = s.cacheLine := congrArg CpuProfile.cacheLine h.cpu

/-- Reflexivity of `SplicePreserves`. -/
theorem SplicePreserves.refl (s : State) : SplicePreserves s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, mem_keepsFrozen_refl s.mem, fun _ _ => rfl⟩

/-- Transitivity of `SplicePreserves`. -/
theorem SplicePreserves.trans {s₁ s₂ s₃ : State}
    (h12 : SplicePreserves s₁ s₂) (h23 : SplicePreserves s₂ s₃) :
    SplicePreserves s₁ s₃ :=
  ⟨h23.pc.trans h12.pc, h23.sp.trans h12.sp, h23.lr.trans h12.lr, h23.status.trans h12.status,
    h23.fpcr.trans h12.fpcr, h23.fpsr.trans h12.fpsr, h23.dit.trans h12.dit,
    h23.tpidrEl0.trans h12.tpidrEl0, h23.exclFails.trans h12.exclFails,
    h23.cpu.trans h12.cpu,
    h23.os.trans h12.os, fun a => (h23.perm a).trans (h12.perm a),
    fun a => (h23.isAnon a).trans (h12.isAnon a),
    fun a => (h23.isLazyFree a).trans (h12.isLazyFree a),
    fun a => (h23.metaReadable a).trans (h12.metaReadable a),
    mem_keepsFrozen_trans h12.keepsFrozen h23.keepsFrozen,
    fun a hx => (h23.execCells a (by rw [h12.perm a]; exact hx)).trans (h12.execCells a hx)⟩

/-- `SplicePreserves` preserves `CallEnv.ofState`. -/
theorem SplicePreserves.callEnv {s s' : State} (h : SplicePreserves s s') :
    CallEnv.ofState s' = CallEnv.ofState s := by
  simp [CallEnv.ofState, h.sp, h.lr, h.tpidrEl0, h.dit, h.exclFails, h.fpcr, h.fpsr, h.cpu]

/-- `SplicePreserves` preserves `ExitEnv.ofState`. -/
theorem SplicePreserves.exitEnv {s s' : State} (h : SplicePreserves s s') :
    ExitEnv.ofState s' = ExitEnv.ofState s := by
  simp [ExitEnv.ofState, h.tpidrEl0, h.dit, h.exclFails, h.fpcr, h.fpsr]

/-- `SplicePreserves` preserves `LinuxVmPub.ofState`. -/
theorem SplicePreserves.linuxVmPub {s s' : State} (h : SplicePreserves s s') :
    LinuxVmPub.ofState s' = LinuxVmPub.ofState s := by
  simp [LinuxVmPub.ofState, funext h.perm, funext h.isAnon, funext h.isLazyFree, h.os]

/-- `SplicePreserves` preserves `AsmCore.ValidMmapAddr`. -/
theorem SplicePreserves.validMmapAddr {s s' : State} (h : SplicePreserves s s')
    (vaLim : Nat) (base : BitVec 64) (size : Nat) :
    AsmCore.ValidMmapAddr vaLim s'.mem base size ↔ AsmCore.ValidMmapAddr vaLim s.mem base size := by
  simp only [AsmCore.ValidMmapAddr, Mem.canMap, mem_allPerm_of_perm_eq h.perm]

/-- `SplicePreserves` preserves instruction fetching (`CpuProgram.fetchMem`). -/
theorem SplicePreserves.fetchMem {s s' : State} (h : SplicePreserves s s')
    (prog : Program) (pc : BitVec 64) :
    prog.fetchMem s'.mem pc = prog.fetchMem s.mem pc :=
  mem_fetchMem_of_exec_perm prog h.perm h.execCells pc

/-- `SplicePreserves` preserves any `codeLoaded : Memory → Prop` closed under `Mem.KeepsFrozen`. -/
theorem SplicePreserves.codeLoaded {s s' : State} (h : SplicePreserves s s')
    {codeLoaded : Memory → Prop}
    (hclosed : ∀ {m m' : Memory}, m.KeepsFrozen m' → codeLoaded m → codeLoaded m')
    (hload : codeLoaded s.mem) :
    codeLoaded s'.mem :=
  hclosed h.keepsFrozen hload

/-- `SplicePreserves` preserves `ElfCodeLoaded`. -/
theorem SplicePreserves.elfCodeLoaded {s s' : State} (h : SplicePreserves s s')
    {img : ElfImage} (hload : ElfCodeLoaded img s.mem) :
    ElfCodeLoaded img s'.mem := fun reg hreg hperm i hi => by
  rcases hload reg hreg hperm i hi with ⟨hp, hlf, hr⟩
  have hfr : s.mem.Frozen (reg.start + BitVec.ofNat 64 i) := by
    simp only [Mem.Frozen, hp, Option.frozen]
    rcases hperm with hrx | hro
    · simp [hrx, Perm.rx, Perm.frozen]
    · simp [hro, Perm.ro, Perm.frozen]
  rcases h.keepsFrozen _ hfr with ⟨hr', hp', hvm'⟩
  exact ⟨hp'.trans hp, (isLazyFree_eq_of_vmMeta_eq hvm').trans hlf, hr'.trans hr⟩

/-- `SplicePreserves` preserves `CodeBytesLoaded`. -/
theorem SplicePreserves.codeBytesLoaded {s s' : State} (h : SplicePreserves s s')
    {base : BitVec 64} {code : List (BitVec 8)} (hload : CodeBytesLoaded base code s.mem) :
    CodeBytesLoaded base code s'.mem :=
  codeBytesLoaded_of_keepsFrozen h.keepsFrozen hload

/-- `SplicePreserves` preserves `WellFormedEntry`. -/
theorem SplicePreserves.wellFormedEntry {s s' : State} (h : SplicePreserves s s')
    (hwf : WellFormedEntry s) :
    WellFormedEntry s' :=
  ⟨fun a hmap => hwf.1 a (by rwa [← h.perm a]),
    by simpa [SigStateInv, CpuState.sigPending, CpuState.sigMask, h.os] using hwf.2.1,
    by simpa [h.os] using hwf.2.2.1,
    h.fpcr.trans hwf.2.2.2⟩

section ByteLocLaws

variable {addrState s s' : State} {loc : ByteLoc} {bs : List (BitVec 8)}

/-- Every successful `ByteLoc.writeAt?` preserves all invariants in `SplicePreserves`. -/
theorem _root_.Specs.Dsl.ByteLoc.writeAt?_preserves
    (hw : ByteLoc.writeAt? addrState s loc bs = some s') :
    SplicePreserves s s' := by
  rw [ByteLoc.writeAt?_eq_some_iff] at hw
  cases loc with
  | gpr idx =>
    rcases hw with ⟨hidx, _, rfl⟩
    have hne30 : (30#5 : BitVec 5) ≠ idx := fun heq => by
      have : idx.toNat = 30 := by subst heq; decide
      omega
    have hne31 : (idx == 31#5) = false := beq_false_of_ne fun heq => by
      have : idx.toNat = 31 := by subst heq; decide
      omega
    exact ⟨rfl, rfl, by simp [CpuState.readReg64, CpuState.writeReg64, RegFile.read,
        RegFile.write, hne30, hne31],
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      mem_keepsFrozen_refl _, fun _ _ => rfl⟩
  | vreg idx =>
    rcases hw with ⟨_, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, mem_keepsFrozen_refl _, fun _ _ => rfl⟩
  | memReg base off =>
    rcases hw with ⟨hcr, hcw, rfl⟩
    simp only [Mem.canRead, Bool.and_eq_true] at hcr
    rcases mem_writeBytes_meta s.mem _ bs hcr.2 with ⟨hp, ha, hl, hm⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp, ha, hl, hm,
      mem_writeBytes_keepsFrozen s.mem _ bs hcw, fun _ hx => mem_writeBytes_cells_of_exec s.mem _ bs hcw hx⟩

/-- `ByteLoc.writeAt?` preserves `pc`, `sp`, `status`, `dit`, `tpidrEl0`, and `exclFails`. -/
theorem _root_.Specs.Dsl.ByteLoc.writeAt?_preserves_pc_sp_status_dit_tpidr_exclFails
    (hw : ByteLoc.writeAt? addrState s loc bs = some s') :
    s'.pc = s.pc ∧ s'.sp = s.sp ∧ s'.status = s.status ∧
    s'.dit = s.dit ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.exclFails = s.exclFails :=
  let h := ByteLoc.writeAt?_preserves hw
  ⟨h.pc, h.sp, h.status, h.dit, h.tpidrEl0, h.exclFails⟩

/-- `ByteLoc.writeAt?` preserves architectural memory permissions at every address. -/
theorem _root_.Specs.Dsl.ByteLoc.writeAt?_preserves_perm
    (hw : ByteLoc.writeAt? addrState s loc bs = some s') (a : BitVec 64) :
    s'.mem.perm a = s.mem.perm a :=
  (ByteLoc.writeAt?_preserves hw).perm a

/-- `ByteLoc.writeAt?` preserves any GPR distinct from `loc`. -/
theorem _root_.Specs.Dsl.ByteLoc.writeAt?_preserves_other_gpr
    (hw : ByteLoc.writeAt? addrState s loc bs = some s') {r : Reg}
    (hne : ∀ idx, loc = .gpr idx → r ≠ .gpr idx) :
    s'.readReg64 r = s.readReg64 r := by
  rw [ByteLoc.writeAt?_eq_some_iff] at hw
  cases loc with
  | gpr idx =>
    rcases hw with ⟨_, _, rfl⟩
    cases r with
    | gpr idx' =>
      have hidx : idx' ≠ idx := fun h => hne idx rfl (congrArg Reg.gpr h)
      by_cases h31 : idx = 31#5
      · simp [CpuState.readReg64, CpuState.writeReg64, h31]
      · simp [CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write, hidx,
          beq_false_of_ne h31]
    | sp | xzr => rfl
  | vreg _ => rcases hw with ⟨_, rfl⟩; rfl
  | memReg _ _ => rcases hw with ⟨_, _, rfl⟩; cases r <;> rfl

/-- `ByteLoc.writeAt?` preserves any SIMD register distinct from `loc`. -/
theorem _root_.Specs.Dsl.ByteLoc.writeAt?_preserves_other_vreg
    (hw : ByteLoc.writeAt? addrState s loc bs = some s') {v : BitVec 5}
    (hne : loc ≠ .vreg v) :
    s'.readVReg128 v = s.readVReg128 v := by
  rw [ByteLoc.writeAt?_eq_some_iff] at hw
  cases loc with
  | gpr _ => rcases hw with ⟨_, _, rfl⟩; rfl
  | memReg _ _ => rcases hw with ⟨_, _, rfl⟩; rfl
  | vreg idx =>
    rcases hw with ⟨_, rfl⟩
    simp [CpuState.readVReg128, CpuState.writeVReg128, VRegFile.read, VRegFile.write,
      show v ≠ idx from fun h => hne (congrArg ByteLoc.vreg h.symm)]

/-- `ByteLoc.writeAt?` leaves memory cells outside its written range untouched. -/
theorem _root_.Specs.Dsl.ByteLoc.writeAt?_preserves_other_mem
    (hw : ByteLoc.writeAt? addrState s loc bs = some s') {a : BitVec 64}
    (hout : ∀ base off, loc = .memReg base off →
      ¬ InRegion (addrState.readReg64 base + off) bs.length a) :
    s'.mem.cells a = s.mem.cells a := by
  rw [ByteLoc.writeAt?_eq_some_iff] at hw
  cases loc with
  | gpr _ => rcases hw with ⟨_, _, rfl⟩; rfl
  | vreg _ => rcases hw with ⟨_, rfl⟩; rfl
  | memReg base off => rcases hw with ⟨_, _, rfl⟩; exact mem_writeBytes_cells_outside s.mem _ bs (hout base off rfl)

/-- Single-step `pointsToBytes` frame/update rule for `ByteLoc.writeAt?` on a `.memReg` location. -/
theorem _root_.Specs.Dsl.ByteLoc.writeAt?_pointsToBytes_frame {base : Reg} {off : BitVec 64}
    {oldBs newBs : List (BitVec 8)} {R : SepProp}
    (hw : ByteLoc.writeAt? addrState s (.memReg base off) newBs = some s')
    (hsat : s.mem ⊨ pointsToBytes (addrState.readReg64 base + off) oldBs ∗ R)
    (hlen : oldBs.length = newBs.length) :
    s'.mem ⊨ pointsToBytes (addrState.readReg64 base + off) newBs ∗ R := by
  rw [ByteLoc.writeAt?_eq_some_iff] at hw; rcases hw with ⟨_, _, rfl⟩
  exact mem_writeBytes_pointsToBytes_frame hsat hlen

end ByteLocLaws

/-! ### Compositional `spliceCopies?` Structural Laws & Lifting -/

private def spliceCopiesStep (addrState : State) (bs : List (BitVec 8))
    (acc : State) (c : SliceCopy) : Option State :=
  if 0 < c.len && c.srcOff + c.len ≤ bs.length then
    c.loc.writeAt? addrState acc ((bs.drop c.srcOff).take c.len)
  else none

private theorem spliceCopiesStep_some {addrState acc acc' : State} {bs : List (BitVec 8)}
    {c : SliceCopy} (h : spliceCopiesStep addrState bs acc c = some acc') :
    0 < c.len ∧ c.srcOff + c.len ≤ bs.length ∧
    ((bs.drop c.srcOff).take c.len).length = c.len ∧
    c.loc.writeAt? addrState acc ((bs.drop c.srcOff).take c.len) = some acc' := by
  unfold spliceCopiesStep at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact ⟨hcond.1, hcond.2, by simp only [List.length_take, List.length_drop]; omega, h⟩
  · cases h

private theorem foldlM_spliceCopies_ind (P : State → State → Prop) {addrState : State}
    {bs : List (BitVec 8)}
    (hrefl : ∀ x, P x x) (htrans : ∀ x y z, P x y → P y z → P x z)
    {copies : List SliceCopy} {s s' : State}
    (hf : copies.foldlM (spliceCopiesStep addrState bs) s = some s')
    (hstep : ∀ c ∈ copies, ∀ acc acc',
      0 < c.len → c.srcOff + c.len ≤ bs.length →
      ((bs.drop c.srcOff).take c.len).length = c.len →
      c.loc.writeAt? addrState acc ((bs.drop c.srcOff).take c.len) = some acc' →
      P acc acc') :
    P s s' := by
  induction copies generalizing s with
  | nil => simp only [List.foldlM_nil] at hf; cases hf; exact hrefl s'
  | cons c rest ih =>
    simp only [List.foldlM_cons] at hf
    cases hs1 : spliceCopiesStep addrState bs s c with
    | none => simp [hs1] at hf
    | some s1 =>
      simp only [hs1, bind, Option.bind] at hf
      rcases spliceCopiesStep_some hs1 with ⟨hpos, hbd, hlen, hw⟩
      exact htrans s s1 s'
        (hstep c (List.mem_cons_self ..) s s1 hpos hbd hlen hw)
        (ih hf fun c' hc' => hstep c' (List.mem_cons_of_mem _ hc'))

private theorem spliceCopies?_ind (P : State → State → Prop)
    (hrefl : ∀ x, P x x) (htrans : ∀ x y z, P x y → P y z → P x z)
    {s s' : State} {copies : List SliceCopy} {bs : List (BitVec 8)}
    (hsp : spliceCopies? s copies bs = some s')
    (hstep : ∀ c ∈ copies, ∀ acc acc',
      0 < c.len → c.srcOff + c.len ≤ bs.length →
      ((bs.drop c.srcOff).take c.len).length = c.len →
      c.loc.writeAt? s acc ((bs.drop c.srcOff).take c.len) = some acc' →
      P acc acc') :
    P s s' := by
  change (if copies.isEmpty then none else copies.foldlM (spliceCopiesStep s bs) s) = some s' at hsp
  split at hsp
  · cases hsp
  · exact foldlM_spliceCopies_ind P hrefl htrans hsp hstep

private theorem foldlM_spliceCopies_addrState_congr {a₁ a₂ s : State} {cs : List SliceCopy}
    {bs : List (BitVec 8)}
    (hbase : ∀ c ∈ cs, ∀ r off, c.loc = .memReg r off → a₁.readReg64 r = a₂.readReg64 r) :
    cs.foldlM (spliceCopiesStep a₁ bs) s = cs.foldlM (spliceCopiesStep a₂ bs) s := by
  induction cs generalizing s with
  | nil => rfl
  | cons c rest ih =>
    have hhead : spliceCopiesStep a₁ bs s c = spliceCopiesStep a₂ bs s c := by
      unfold spliceCopiesStep
      cases hloc : c.loc with
      | gpr _ | vreg _ => simp [ByteLoc.writeAt?]
      | memReg r off => simp [ByteLoc.writeAt?, hbase c (List.mem_cons_self ..) r off hloc]
    simp only [List.foldlM_cons, hhead]
    cases spliceCopiesStep a₂ bs s c with
    | none => rfl
    | some s1 => exact ih (fun c' hc' => hbase c' (List.mem_cons_of_mem _ hc'))

/-- Peel the head entry `c` off `spliceCopies? s (c :: cs) bs` when `cs` is non-empty and updating
    `c` preserves every `.memReg` base register referenced by `cs`. -/
theorem spliceCopies?_cons {s s₁ : State} {c : SliceCopy} {cs : List SliceCopy}
    {bs : List (BitVec 8)}
    (hcs : cs ≠ []) (hpos : 0 < c.len) (hbd : c.srcOff + c.len ≤ bs.length)
    (hw : c.loc.writeAt? s s ((bs.drop c.srcOff).take c.len) = some s₁)
    (hbase : ∀ c' ∈ cs, ∀ r off, c'.loc = .memReg r off → s₁.readReg64 r = s.readReg64 r) :
    spliceCopies? s (c :: cs) bs = spliceCopies? s₁ cs bs := by
  have hne : cs.isEmpty = false := by cases cs with | nil => exact absurd rfl hcs | cons _ _ => rfl
  change (c :: cs).foldlM (spliceCopiesStep s bs) s =
    (if cs.isEmpty then none else cs.foldlM (spliceCopiesStep s₁ bs) s₁)
  simp only [hne, Bool.false_eq_true, ↓reduceIte, List.foldlM_cons,
    spliceCopiesStep, hpos, hbd, decide_true, Bool.and_self, hw, bind, Option.bind]
  exact foldlM_spliceCopies_addrState_congr fun c' hc' r off hloc => (hbase c' hc' r off hloc).symm

/-- Destruct `spliceCopies? s (c :: cs) bs = some s'` into the head write and tail splice when
    `cs` is non-empty and the head write preserves every `.memReg` base register in `cs`. -/
theorem spliceCopies?_cons_eq_some {s s' : State} {c : SliceCopy} {cs : List SliceCopy}
    {bs : List (BitVec 8)}
    (hcs : cs ≠ [])
    (hsp : spliceCopies? s (c :: cs) bs = some s')
    (hbase : ∀ s₁, c.loc.writeAt? s s ((bs.drop c.srcOff).take c.len) = some s₁ →
      ∀ c' ∈ cs, ∀ r off, c'.loc = .memReg r off → s₁.readReg64 r = s.readReg64 r) :
    ∃ s₁, 0 < c.len ∧ c.srcOff + c.len ≤ bs.length ∧
      c.loc.writeAt? s s ((bs.drop c.srcOff).take c.len) = some s₁ ∧
      spliceCopies? s₁ cs bs = some s' := by
  have hsp0 := hsp
  change (c :: cs).foldlM (spliceCopiesStep s bs) s = some s' at hsp
  simp only [List.foldlM_cons] at hsp
  cases hs1 : spliceCopiesStep s bs s c with
  | none => simp [hs1] at hsp
  | some s₁ =>
    rcases spliceCopiesStep_some hs1 with ⟨hpos, hbd, _, hw⟩
    refine ⟨s₁, hpos, hbd, hw, ?_⟩
    rw [← spliceCopies?_cons hcs hpos hbd hw (hbase s₁ hw)]
    exact hsp0

/-- Split `spliceCopies? s (c₁ ++ c₂) bs` across two non-empty copy lists whenever `c₁` preserves
    every `.memReg` base register referenced by `c₂`. -/
theorem spliceCopies?_append {s s₁ : State} {c₁ c₂ : List SliceCopy} {bs : List (BitVec 8)}
    (hc₁ : c₁ ≠ []) (hc₂ : c₂ ≠ [])
    (hsp₁ : spliceCopies? s c₁ bs = some s₁)
    (hbase : ∀ c' ∈ c₂, ∀ r off, c'.loc = .memReg r off → s₁.readReg64 r = s.readReg64 r) :
    spliceCopies? s (c₁ ++ c₂) bs = spliceCopies? s₁ c₂ bs := by
  have he₁ : c₁.isEmpty = false := by cases c₁ with | nil => exact absurd rfl hc₁ | cons _ _ => rfl
  have he₂ : c₂.isEmpty = false := by cases c₂ with | nil => exact absurd rfl hc₂ | cons _ _ => rfl
  have he₁₂ : (c₁ ++ c₂).isEmpty = false := by cases c₁ with | nil => exact absurd rfl hc₁ | cons _ _ => rfl
  change (if c₁.isEmpty then none else c₁.foldlM (spliceCopiesStep s bs) s) = some s₁ at hsp₁
  simp only [he₁, Bool.false_eq_true, ↓reduceIte] at hsp₁
  change (if (c₁ ++ c₂).isEmpty then none else (c₁ ++ c₂).foldlM (spliceCopiesStep s bs) s) =
    (if c₂.isEmpty then none else c₂.foldlM (spliceCopiesStep s₁ bs) s₁)
  simp only [he₁₂, he₂, Bool.false_eq_true, ↓reduceIte, List.foldlM_append, hsp₁, bind, Option.bind]
  exact foldlM_spliceCopies_addrState_congr fun c' hc' r off hloc => (hbase c' hc' r off hloc).symm

section SpliceLaws

variable {s s' : State} {copies : List SliceCopy} {bs : List (BitVec 8)}

/-- Every successful `spliceCopies?` preserves all invariants in `SplicePreserves`. -/
theorem spliceCopies?_preserves (hsp : spliceCopies? s copies bs = some s') :
    SplicePreserves s s' :=
  spliceCopies?_ind SplicePreserves SplicePreserves.refl (fun _ _ _ => SplicePreserves.trans) hsp
    fun _ _ _ _ _ _ _ hw => ByteLoc.writeAt?_preserves hw

/-- `spliceCopies?` preserves any `codeLoaded : Memory → Prop` closed under `Mem.KeepsFrozen`. -/
theorem spliceCopies?_preserves_codeLoaded {codeLoaded : Memory → Prop}
    (hclosed : ∀ {m m' : Memory}, m.KeepsFrozen m' → codeLoaded m → codeLoaded m')
    (hsp : spliceCopies? s copies bs = some s') (hload : codeLoaded s.mem) :
    codeLoaded s'.mem :=
  (spliceCopies?_preserves hsp).codeLoaded hclosed hload

/-- `spliceCopies?` preserves `LinuxVmPub.ofState` identically. -/
theorem spliceCopies?_preserves_linuxVmPub (hsp : spliceCopies? s copies bs = some s') :
    LinuxVmPub.ofState s' = LinuxVmPub.ofState s :=
  (spliceCopies?_preserves hsp).linuxVmPub

/-- `spliceCopies?` preserves `AsmCore.ValidMmapAddr`. -/
theorem spliceCopies?_preserves_validMmapAddr (hsp : spliceCopies? s copies bs = some s')
    (vaLim : Nat) (base : BitVec 64) (size : Nat) :
    AsmCore.ValidMmapAddr vaLim s'.mem base size ↔ AsmCore.ValidMmapAddr vaLim s.mem base size :=
  (spliceCopies?_preserves hsp).validMmapAddr vaLim base size

/-- `spliceCopies?` preserves any GPR not targeted by any `.gpr` entry in `copies`. -/
theorem spliceCopies?_preserves_other_gpr (hsp : spliceCopies? s copies bs = some s') {r : Reg}
    (hne : ∀ c ∈ copies, ∀ idx, c.loc = .gpr idx → r ≠ .gpr idx) :
    s'.readReg64 r = s.readReg64 r :=
  spliceCopies?_ind (fun x y => y.readReg64 r = x.readReg64 r)
    (fun _ => rfl) (fun _ _ _ h1 h2 => h2.trans h1) hsp
    fun c hc _ _ _ _ _ hw => ByteLoc.writeAt?_preserves_other_gpr hw (hne c hc)

/-- `spliceCopies?` preserves any SIMD register not targeted by any `.vreg` entry in `copies`. -/
theorem spliceCopies?_preserves_other_vreg (hsp : spliceCopies? s copies bs = some s')
    {v : BitVec 5} (hne : ∀ c ∈ copies, c.loc ≠ .vreg v) :
    s'.readVReg128 v = s.readVReg128 v :=
  spliceCopies?_ind (fun x y => y.readVReg128 v = x.readVReg128 v)
    (fun _ => rfl) (fun _ _ _ h1 h2 => h2.trans h1) hsp
    fun c hc _ _ _ _ _ hw => ByteLoc.writeAt?_preserves_other_vreg hw (hne c hc)

/-- `spliceCopies?` leaves memory cells outside all `.memReg` copy ranges completely unchanged. -/
theorem spliceCopies?_preserves_other_mem (hsp : spliceCopies? s copies bs = some s') {a : BitVec 64}
    (hout : ∀ c ∈ copies, ∀ base off, c.loc = .memReg base off →
      ¬ InRegion (s.readReg64 base + off) c.len a) :
    s'.mem.cells a = s.mem.cells a :=
  spliceCopies?_ind (fun x y => y.mem.cells a = x.mem.cells a)
    (fun _ => rfl) (fun _ _ _ h1 h2 => h2.trans h1) hsp
    fun c hc _ _ _ _ hlen hw => ByteLoc.writeAt?_preserves_other_mem hw fun base off hloc => by
      rw [hlen]; exact hout c hc base off hloc

/-- `spliceCopies?` leaves `s.mem` completely unchanged when `copies` contains no `.memReg` entries. -/
theorem spliceCopies?_mem_eq_of_no_memReg (hsp : spliceCopies? s copies bs = some s')
    (hno : ∀ c ∈ copies, ∀ r off, c.loc ≠ .memReg r off) :
    s'.mem = s.mem :=
  spliceCopies?_ind (fun x y => y.mem = x.mem)
    (fun _ => rfl) (fun _ _ _ h1 h2 => h2.trans h1) hsp
    fun c hc _ _ _ _ _ hw => by
      rw [ByteLoc.writeAt?_eq_some_iff] at hw
      cases hloc : c.loc with
      | gpr _ => rw [hloc] at hw; rcases hw with ⟨_, _, rfl⟩; rfl
      | vreg _ => rw [hloc] at hw; rcases hw with ⟨_, rfl⟩; rfl
      | memReg r off => exact absurd hloc (hno c hc r off)

/-- `spliceCopies?` preserves `memRegion base len ∗ R` whenever every `.memReg` copy range in
    `copies` lies inside `[base, base + len)`. -/
theorem spliceCopies?_preserves_memRegion_sepProp {base : BitVec 64} {len : Nat} {R : SepProp}
    (hsp : spliceCopies? s copies bs = some s') (hsat : s.mem ⊨ memRegion base len ∗ R)
    (hin : ∀ c ∈ copies, ∀ r off, c.loc = .memReg r off →
      ∀ a, InRegion (s.readReg64 r + off) c.len a → InRegion base len a) :
    s'.mem ⊨ memRegion base len ∗ R :=
  spliceCopies?_ind
    (fun x y => x.mem ⊨ memRegion base len ∗ R → y.mem ⊨ memRegion base len ∗ R)
    (fun _ h => h) (fun _ _ _ h1 h2 hs => h2 (h1 hs)) hsp
    (fun c hc _ _ _ _ hlen hw hacc => by
      rw [ByteLoc.writeAt?_eq_some_iff] at hw
      cases hloc : c.loc with
      | gpr _ => rw [hloc] at hw; rcases hw with ⟨_, _, rfl⟩; exact hacc
      | vreg _ => rw [hloc] at hw; rcases hw with ⟨_, rfl⟩; exact hacc
      | memReg r off =>
        rw [hloc] at hw; rcases hw with ⟨_, _, rfl⟩
        exact mem_writeBytes_memRegion_frame hacc fun a ha => hin c hc r off hloc a (hlen ▸ ha))
    hsat

/-- Update `pointsToBytes (s.readReg64 base + off) oldBs ∗ R` across a `spliceCopies?` whose head
    entry writes `(base, off)` with `oldBs.length = len` and whose tail entries target only
    registers. For multiple disjoint memory buffers, peel each copy via `spliceCopies?_cons_eq_some`
    and apply `ByteLoc.writeAt?_pointsToBytes_frame` (with `sepProp_sepConj_{comm,assoc}`). -/
theorem spliceCopies?_pointsToBytes_update {srcOff len : Nat} {base : Reg} {off : BitVec 64}
    {rest : List SliceCopy} {oldBs : List (BitVec 8)} {R : SepProp}
    (hsp : spliceCopies? s (⟨srcOff, len, .memReg base off⟩ :: rest) bs = some s')
    (hsat : s.mem ⊨ pointsToBytes (s.readReg64 base + off) oldBs ∗ R)
    (hlen : oldBs.length = len)
    (hnoMem : ∀ c ∈ rest, ∀ r o, c.loc ≠ .memReg r o) :
    s'.mem ⊨ pointsToBytes (s.readReg64 base + off) ((bs.drop srcOff).take len) ∗ R := by
  cases rest with
  | nil =>
    change [⟨srcOff, len, .memReg base off⟩].foldlM (spliceCopiesStep s bs) s = some s' at hsp
    simp only [List.foldlM_cons, List.foldlM_nil, bind, Option.bind, pure] at hsp
    cases hs1 : spliceCopiesStep s bs s ⟨srcOff, len, .memReg base off⟩ with
    | none => simp [hs1] at hsp
    | some s1 =>
      rw [hs1] at hsp; cases hsp
      rcases spliceCopiesStep_some hs1 with ⟨_, _, hsliceLen, hw⟩
      exact ByteLoc.writeAt?_pointsToBytes_frame hw hsat (hlen.trans hsliceLen.symm)
  | cons c₂ cs₂ =>
    rcases spliceCopies?_cons_eq_some (List.cons_ne_nil c₂ cs₂) hsp
      (fun _ _ c' hc' r o hloc => absurd hloc (hnoMem c' hc' r o)) with
      ⟨s₁, _, hbd, hw₁, hsp₂⟩
    change srcOff + len ≤ bs.length at hbd
    have hsliceLen : ((bs.drop srcOff).take len).length = len := by
      simp only [List.length_take, List.length_drop]; omega
    have h1 := ByteLoc.writeAt?_pointsToBytes_frame hw₁ hsat (hlen.trans hsliceLen.symm)
    rwa [spliceCopies?_mem_eq_of_no_memReg hsp₂ hnoMem]

end SpliceLaws

/-! ### Ergonomic `checkCopies` & `spliceCopies?` Constructors -/

private theorem spliceCopies?_singleton {s : State} {c : SliceCopy} {bs : List (BitVec 8)}
    (hpos : 0 < c.len) (hbd : c.srcOff + c.len ≤ bs.length) :
    spliceCopies? s [c] bs = c.loc.writeAt? s s ((bs.drop c.srcOff).take c.len) := by
  simp only [spliceCopies?, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.foldlM_cons,
    List.foldlM_nil, hpos, hbd, decide_true, Bool.and_self, bind, Option.bind, pure]
  cases c.loc.writeAt? s s ((bs.drop c.srcOff).take c.len) <;> rfl

/-- Single `.gpr` copy check constructor. -/
theorem checkCopies_of_single_gpr {s : State} {srcOff len : Nat} {idx : BitVec 5}
    {bs : List (BitVec 8)}
    (hidx : idx.toNat < 30) (hpos : 0 < len) (hle8 : len ≤ 8) (hbd : srcOff + len ≤ bs.length)
    (heq : bvToLeBytes (s.readReg64 (.gpr idx)) len = (bs.drop srcOff).take len) :
    checkCopies s [⟨srcOff, len, .gpr idx⟩] bs = true := by
  simp [checkCopies, ByteLoc.read?, hidx, hpos, hle8, hbd, heq]

/-- Single `.gpr` splice constructor. -/
theorem spliceCopies?_of_single_gpr {s : State} {srcOff len : Nat} {idx : BitVec 5}
    {bs : List (BitVec 8)}
    (hidx : idx.toNat < 30) (hpos : 0 < len) (hle8 : len ≤ 8) (hbd : srcOff + len ≤ bs.length) :
    spliceCopies? s [⟨srcOff, len, .gpr idx⟩] bs =
      some (s.writeReg64 (.gpr idx)
        (bvWriteLeBytes (s.readReg64 (.gpr idx)) ((bs.drop srcOff).take len))) := by
  rw [spliceCopies?_singleton hpos hbd, ByteLoc.writeAt?_eq_some_iff]
  exact ⟨hidx, by simp [List.length_take, List.length_drop]; omega, rfl⟩

/-- Single `.vreg` copy check constructor. -/
theorem checkCopies_of_single_vreg {s : State} {srcOff len : Nat} {idx : BitVec 5}
    {bs : List (BitVec 8)}
    (hpos : 0 < len) (hle16 : len ≤ 16) (hbd : srcOff + len ≤ bs.length)
    (heq : bvToLeBytes (s.readVReg128 idx) len = (bs.drop srcOff).take len) :
    checkCopies s [⟨srcOff, len, .vreg idx⟩] bs = true := by
  simp [checkCopies, ByteLoc.read?, hpos, hle16, hbd, heq]

/-- Single `.vreg` splice constructor. -/
theorem spliceCopies?_of_single_vreg {s : State} {srcOff len : Nat} {idx : BitVec 5}
    {bs : List (BitVec 8)}
    (hpos : 0 < len) (hle16 : len ≤ 16) (hbd : srcOff + len ≤ bs.length) :
    spliceCopies? s [⟨srcOff, len, .vreg idx⟩] bs =
      some (s.writeVReg128 idx (bvWriteLeBytes (s.readVReg128 idx) ((bs.drop srcOff).take len))) := by
  rw [spliceCopies?_singleton hpos hbd, ByteLoc.writeAt?_eq_some_iff]
  exact ⟨by simp [List.length_take, List.length_drop]; omega, rfl⟩

/-- Single `.memReg` copy check constructor. -/
theorem checkCopies_of_single_memReg {s : State} {srcOff len : Nat} {base : Reg}
    {off : BitVec 64} {bs : List (BitVec 8)}
    (hpos : 0 < len) (hbd : srcOff + len ≤ bs.length)
    (hcr : s.mem.canRead (s.readReg64 base + off) len = true)
    (hcw : s.mem.canWrite (s.readReg64 base + off) len = true)
    (heq : s.mem.readBytes (s.readReg64 base + off) len = (bs.drop srcOff).take len) :
    checkCopies s [⟨srcOff, len, .memReg base off⟩] bs = true := by
  simp [checkCopies, ByteLoc.read?, hpos, hbd, hcr, hcw, heq]

/-- Single `.memReg` splice constructor. -/
theorem spliceCopies?_of_single_memReg {s : State} {srcOff len : Nat} {base : Reg}
    {off : BitVec 64} {bs : List (BitVec 8)}
    (hpos : 0 < len) (hbd : srcOff + len ≤ bs.length)
    (hcr : s.mem.canRead (s.readReg64 base + off) len = true)
    (hcw : s.mem.canWrite (s.readReg64 base + off) len = true) :
    spliceCopies? s [⟨srcOff, len, .memReg base off⟩] bs =
      some (s.setMem (s.mem.writeBytes (s.readReg64 base + off) ((bs.drop srcOff).take len))) := by
  have hlen : ((bs.drop srcOff).take len).length = len := by simp [List.length_take, List.length_drop]; omega
  rw [spliceCopies?_singleton hpos hbd, ByteLoc.writeAt?_eq_some_iff]
  exact ⟨by rwa [hlen], by rwa [hlen], rfl⟩

/-- Combine two non-empty `checkCopies` proofs over concatenated copy lists. -/
theorem checkCopies_append {s : State} {c₁ c₂ : List SliceCopy} {bs : List (BitVec 8)}
    (h₁ : checkCopies s c₁ bs = true) (h₂ : checkCopies s c₂ bs = true) :
    checkCopies s (c₁ ++ c₂) bs = true := by
  cases c₁ with
  | nil => simp [checkCopies] at h₁
  | cons c cs =>
    simp only [checkCopies, List.cons_append, List.isEmpty_cons, Bool.not_false, Bool.true_and,
      List.all_cons, List.all_append, Bool.and_eq_true] at h₁ h₂ ⊢
    exact ⟨h₁.1, h₁.2, h₂.2⟩

/-- Combine two single-location `checkCopies` checks into a 2-location copy list. -/
theorem checkCopies_of_pair {s : State} {c₁ c₂ : SliceCopy} {bs : List (BitVec 8)}
    (h₁ : checkCopies s [c₁] bs = true) (h₂ : checkCopies s [c₂] bs = true) :
    checkCopies s [c₁, c₂] bs = true :=
  checkCopies_append h₁ h₂

/-- Two-location `spliceCopies?` constructor, resolving both locations' memory addresses against
    the pre-splice state `s`. -/
theorem spliceCopies?_of_pair {s s₁ s₂ : State} {c₁ c₂ : SliceCopy} {bs : List (BitVec 8)}
    (hpos₁ : 0 < c₁.len) (hbd₁ : c₁.srcOff + c₁.len ≤ bs.length)
    (hw₁ : c₁.loc.writeAt? s s ((bs.drop c₁.srcOff).take c₁.len) = some s₁)
    (hpos₂ : 0 < c₂.len) (hbd₂ : c₂.srcOff + c₂.len ≤ bs.length)
    (hw₂ : c₂.loc.writeAt? s s₁ ((bs.drop c₂.srcOff).take c₂.len) = some s₂) :
    spliceCopies? s [c₁, c₂] bs = some s₂ := by
  simp [spliceCopies?, hpos₁, hbd₁, hw₁, hpos₂, hbd₂, hw₂]

/-! ## 5. Compositional Phase Theorems & Top-Level `ComputesCTDeclass` Wrappers -/

section PhaseTheorems

/-- Shared terminal postcondition for real and spliced CT-declassification runs. -/
@[expose] def DeclassExitPost (model : LeakageModel) (st : State) (ok : State → Prop)
    (exitEnv : ExitEnv) (exitStatus : ExecStatus) (trace : List Effect) :
    State → List Effect → Prop :=
  fun sf tr =>
    ok sf ∧ sf.status = exitStatus ∧
    (Returned st sf → model.Exit st sf ∧ ExitEnv.ofState sf = exitEnv) ∧
    ctTrace? tr = some trace

section PhaseDefs

variable {Layout Pub : Type} {Sec : Pub → Type}
  (model : LeakageModel) (envM : EnvModel) (abi : AbiPolicy)
  (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
  (validLayout : BitVec 64 → Layout → Pub → Prop)
  (spec : Spec (Layout × Sigma Sec)) (entryInv : State → Prop)

/-- General multi-cut phase obligations for `subroutine_ct_declass_of_phases`: a shared
    site-avoiding preamble `ModelStepReaches` to `MidInv`, followed by real (`splice = false`)
    and spliced (`splice = true`) `DeclassReaches` tails consuming `vs` across `sites`. -/
@[expose] def MultiCutDeclassPhases (leak : (p : Pub) → Sec p → List Declass) (sites : CutMap)
    (MidInv : envM.Oracle → CallEnv → envM.PubState → Layout → (p : Pub) →
      Sec p → SepProp → State → State → Prop) : Prop :=
  ∀ (oracle : envM.Oracle), envM.Valid oracle →
  ∀ (cenv : CallEnv) (envPub : envM.PubState) (loc : Layout) (p : Pub),
    validLayout cenv.sp loc p →
    ∃ (t_pre : List Effect),
      traceAvoidsSites sites t_pre ∧
      (∀ (s : Sec p) (R : SepProp) (st : State),
        CtEntryOk model codeLoaded entry_pc entryInv cenv st →
        envM.pubState st = envPub →
        (st.mem ⊨ spec.pre (loc, ⟨p, s⟩) st ∗ R) →
        ModelStepReaches model envM oracle
          (fun st_mid tr_pre =>
            MidInv oracle cenv envPub loc p s R st st_mid ∧ ctTrace? tr_pre = some t_pre)
          st []) ∧
      (∀ (vs : List Declass), (∃ s : Sec p, leak p s = vs) →
        ∃ (t_tail : List Effect) (exitEnv : ExitEnv) (exitStatus : ExecStatus),
          (∀ (s : Sec p) (R : SepProp) (st st_mid : State) (tr_pre : List Effect),
            leak p s = vs → MidInv oracle cenv envPub loc p s R st st_mid →
            ctTrace? tr_pre = some t_pre →
            DeclassReaches model envM oracle sites false
              (DeclassExitPost model st (SubroutineOutcomeWith abi spec (loc, ⟨p, s⟩) R st)
                exitEnv exitStatus (t_pre ++ t_tail))
              vs st_mid tr_pre) ∧
          (∀ (s₀ : Sec p) (R₀ : SepProp) (st₀ st₀_mid : State) (tr_pre : List Effect),
            MidInv oracle cenv envPub loc p s₀ R₀ st₀ st₀_mid →
            ctTrace? tr_pre = some t_pre →
            DeclassReaches model envM oracle sites true
              (DeclassExitPost model st₀ (SubroutineStop st₀) exitEnv exitStatus (t_pre ++ t_tail))
              vs st₀_mid tr_pre))

/-- Shared Phase-1 obligation for a single `.branch invert` cut at `cutPc`. -/
@[expose] def BranchPhase1 (bOf : (p : Pub) → Sec p → Bool)
    (cutPc : BitVec 64) (invert : Bool)
    (CutInv : envM.Oracle → CallEnv → envM.PubState → Layout → (p : Pub) →
      Sec p → SepProp → State → State → Prop)
    (oracle : envM.Oracle) (cenv : CallEnv) (envPub : envM.PubState)
    (loc : Layout) (p : Pub) (t₁ : List Effect) : Prop :=
  ∀ (s : Sec p) (R : SepProp) (st : State),
    CtEntryOk model codeLoaded entry_pc entryInv cenv st →
    envM.pubState st = envPub →
    (st.mem ⊨ spec.pre (loc, ⟨p, s⟩) st ∗ R) →
    ModelStepReaches model envM oracle
      (fun st_cut tr₁ =>
        CutInv oracle cenv envPub loc p s R st st_cut ∧
        st_cut.status = .Running ∧ st_cut.pc = cutPc ∧
        (∃ inst actual offset,
          envM.prog.fetchState st_cut = some inst ∧
          condBranchInfo? st_cut inst = some (actual, offset) ∧
          actual = (bOf p s != invert)) ∧
        ctTrace? tr₁ = some t₁)
      st []

/-- Shared outer quantifier schema for a single `.branch invert` cut at `cutPc`. -/
@[expose] def SingleBranchDeclassSpec (bOf : (p : Pub) → Sec p → Bool)
    (cutPc : BitVec 64) (invert : Bool)
    (CutInv : envM.Oracle → CallEnv → envM.PubState → Layout → (p : Pub) →
      Sec p → SepProp → State → State → Prop)
    (Phase2 : envM.Oracle → CallEnv → envM.PubState → Layout → (p : Pub) →
      List Effect → Bool → List Effect → List Effect → ExitEnv → ExecStatus → Prop) : Prop :=
  ∀ (oracle : envM.Oracle), envM.Valid oracle →
  ∀ (cenv : CallEnv) (envPub : envM.PubState) (loc : Layout) (p : Pub),
    validLayout cenv.sp loc p →
    ∃ (t₁ : List Effect),
      traceAvoidsSites [(cutPc, .branch invert)] t₁ ∧
      BranchPhase1 model envM codeLoaded entry_pc spec entryInv bOf cutPc invert CutInv
        oracle cenv envPub loc p t₁ ∧
      (∀ (b : Bool), (∃ s : Sec p, bOf p s = b) →
        ∃ (t_cut t₂ : List Effect) (exitEnv : ExitEnv) (exitStatus : ExecStatus),
          traceAvoidsSites [(cutPc, .branch invert)] t₂ ∧
          Phase2 oracle cenv envPub loc p t₁ b t_cut t₂ exitEnv exitStatus)

/-- Split-pass phase obligations for a single `.branch invert` cut at `cutPc`. -/
@[expose] def SingleBranchDeclassPhasesSplit (bOf : (p : Pub) → Sec p → Bool)
    (cutPc : BitVec 64) (invert : Bool)
    (CutInv : envM.Oracle → CallEnv → envM.PubState → Layout → (p : Pub) →
      Sec p → SepProp → State → State → Prop) : Prop :=
  SingleBranchDeclassSpec model envM codeLoaded entry_pc validLayout spec entryInv bOf cutPc
    invert CutInv fun oracle cenv envPub loc p t₁ b t_cut t₂ exitEnv exitStatus =>
    (∀ (s₀ : Sec p) (R₀ : SepProp) (st₀ st₀_cut : State) (tr₁ : List Effect)
        (inst : Instr) (actual : Bool) (offset : BitVec 64),
      CutInv oracle cenv envPub loc p s₀ R₀ st₀ st₀_cut →
      st₀_cut.status = .Running → st₀_cut.pc = cutPc →
      envM.prog.fetchState st₀_cut = some inst →
      condBranchInfo? st₀_cut inst = some (actual, offset) →
      actual = (bOf p s₀ != invert) → ctTrace? tr₁ = some t₁ →
      let taken := b != invert
      let st_after := if taken then st₀_cut.setPC (cutPc + offset) else st₀_cut.advancePC
      let eff_cut := forcedBranchEffects model st₀_cut st_after inst taken
      ctTrace? eff_cut = some t_cut ∧
      ModelStepReaches model envM oracle
        (DeclassExitPost model st₀ (SubroutineStop st₀) exitEnv exitStatus ((t₁ ++ t_cut) ++ t₂))
        st_after (tr₁ ++ eff_cut)) ∧
    (∀ (s : Sec p) (R : SepProp) (st st_cut : State) (tr₁ : List Effect)
        (inst : Instr) (actual : Bool) (offset : BitVec 64),
      bOf p s = b → CutInv oracle cenv envPub loc p s R st st_cut →
      st_cut.status = .Running → st_cut.pc = cutPc →
      envM.prog.fetchState st_cut = some inst →
      condBranchInfo? st_cut inst = some (actual, offset) →
      actual = (bOf p s != invert) → ctTrace? tr₁ = some t₁ →
      let taken := b != invert
      let st_after := if taken then st_cut.setPC (cutPc + offset) else st_cut.advancePC
      let eff_cut := forcedBranchEffects model st_cut st_after inst taken
      ModelStepReaches model envM oracle
        (DeclassExitPost model st (SubroutineOutcomeWith abi spec (loc, ⟨p, s⟩) R st)
          exitEnv exitStatus ((t₁ ++ t_cut) ++ t₂))
        st_after (tr₁ ++ eff_cut))

/-- Unified single-pass phase obligations for a single `.branch invert` cut at `cutPc`. -/
@[expose] def SingleBranchDeclassPhases (bOf : (p : Pub) → Sec p → Bool)
    (cutPc : BitVec 64) (invert : Bool)
    (CutInv : envM.Oracle → CallEnv → envM.PubState → Layout → (p : Pub) →
      Sec p → SepProp → State → State → Prop) : Prop :=
  SingleBranchDeclassSpec model envM codeLoaded entry_pc validLayout spec entryInv bOf cutPc
    invert CutInv fun oracle cenv envPub loc p t₁ b t_cut t₂ exitEnv exitStatus =>
    ∀ (s : Sec p) (R : SepProp) (st st_cut : State) (tr₁ : List Effect)
        (inst : Instr) (actual : Bool) (offset : BitVec 64),
      CutInv oracle cenv envPub loc p s R st st_cut →
      st_cut.status = .Running → st_cut.pc = cutPc →
      envM.prog.fetchState st_cut = some inst →
      condBranchInfo? st_cut inst = some (actual, offset) →
      actual = (bOf p s != invert) → ctTrace? tr₁ = some t₁ →
      let taken := b != invert
      let st_after := if taken then st_cut.setPC (cutPc + offset) else st_cut.advancePC
      let eff_cut := forcedBranchEffects model st_cut st_after inst taken
      ctTrace? eff_cut = some t_cut ∧
      ModelStepReaches model envM oracle
        (DeclassExitPost model st
          (fun sf => SubroutineStop st sf ∧
            (bOf p s = b → SubroutineOutcomeWith abi spec (loc, ⟨p, s⟩) R st sf))
          exitEnv exitStatus ((t₁ ++ t_cut) ++ t₂))
        st_after (tr₁ ++ eff_cut)

/-- Shared Phase-1 obligation for a single `.value copies` cut at `cutPc`. -/
@[expose] def ValuePhase1 (cutPc : BitVec 64)
    (CutInv : envM.Oracle → CallEnv → envM.PubState → Layout → (p : Pub) →
      Sec p → SepProp → State → State → Prop)
    (oracle : envM.Oracle) (cenv : CallEnv) (envPub : envM.PubState)
    (loc : Layout) (p : Pub) (t₁ : List Effect) : Prop :=
  ∀ (s : Sec p) (R : SepProp) (st : State),
    CtEntryOk model codeLoaded entry_pc entryInv cenv st →
    envM.pubState st = envPub →
    (st.mem ⊨ spec.pre (loc, ⟨p, s⟩) st ∗ R) →
    ModelStepReaches model envM oracle
      (fun st_cut tr₁ =>
        CutInv oracle cenv envPub loc p s R st st_cut ∧
        st_cut.status = .Running ∧ st_cut.pc = cutPc ∧ ctTrace? tr₁ = some t₁)
      st []

/-- Shared real-check + dummy-splice bridge from `CutInv` to `PostSpliceInv` at `cutPc`. -/
@[expose] def ValueSpliceBridge (valOf : (p : Pub) → Sec p → List (BitVec 8))
    (cutPc : BitVec 64) (copies : List SliceCopy)
    (CutInv : envM.Oracle → CallEnv → envM.PubState → Layout → (p : Pub) →
      Sec p → SepProp → State → State → Prop)
    (PostSpliceInv : envM.Oracle → CallEnv → envM.PubState → Layout → (p : Pub) →
      List (BitVec 8) → Sec p → SepProp → State → State → Prop)
    (oracle : envM.Oracle) (cenv : CallEnv) (envPub : envM.PubState)
    (loc : Layout) (p : Pub) (bs : List (BitVec 8)) : Prop :=
  (∀ (s : Sec p) (R : SepProp) (st st_cut : State),
    valOf p s = bs → CutInv oracle cenv envPub loc p s R st st_cut →
    st_cut.status = .Running → st_cut.pc = cutPc →
    checkCopies st_cut copies bs = true ∧
    PostSpliceInv oracle cenv envPub loc p bs s R st st_cut) ∧
  (∀ (s₀ : Sec p) (R₀ : SepProp) (st₀ st₀_cut : State),
    CutInv oracle cenv envPub loc p s₀ R₀ st₀ st₀_cut →
    st₀_cut.status = .Running → st₀_cut.pc = cutPc →
    ∃ sCut,
      spliceCopies? st₀_cut copies bs = some sCut ∧
      PostSpliceInv oracle cenv envPub loc p bs s₀ R₀ st₀ sCut)

/-- Shared outer quantifier schema for a single `.value copies` cut at `cutPc`. -/
@[expose] def SingleValueDeclassSpec (valOf : (p : Pub) → Sec p → List (BitVec 8))
    (cutPc : BitVec 64) (copies : List SliceCopy)
    (CutInv : envM.Oracle → CallEnv → envM.PubState → Layout → (p : Pub) →
      Sec p → SepProp → State → State → Prop)
    (PostSpliceInv : envM.Oracle → CallEnv → envM.PubState → Layout → (p : Pub) →
      List (BitVec 8) → Sec p → SepProp → State → State → Prop)
    (Phase2 : envM.Oracle → CallEnv → envM.PubState → Layout → (p : Pub) →
      List Effect → List (BitVec 8) → List Effect → List Effect → ExitEnv → ExecStatus → Prop) :
    Prop :=
  ∀ (oracle : envM.Oracle), envM.Valid oracle →
  ∀ (cenv : CallEnv) (envPub : envM.PubState) (loc : Layout) (p : Pub),
    validLayout cenv.sp loc p →
    ∃ (t₁ : List Effect),
      traceAvoidsSites [(cutPc, .value copies)] t₁ ∧
      ValuePhase1 model envM codeLoaded entry_pc spec entryInv cutPc CutInv
        oracle cenv envPub loc p t₁ ∧
      (∀ (bs : List (BitVec 8)), (∃ s : Sec p, valOf p s = bs) →
        ∃ (t_cut t₂ : List Effect) (exitEnv : ExitEnv) (exitStatus : ExecStatus),
          traceAvoidsSites [(cutPc, .value copies)] t₂ ∧
          ValueSpliceBridge envM valOf cutPc copies CutInv PostSpliceInv
            oracle cenv envPub loc p bs ∧
          Phase2 oracle cenv envPub loc p t₁ bs t_cut t₂ exitEnv exitStatus)

/-- Split-pass phase obligations for a single `.value copies` cut at `cutPc`: forwards
    `status = .Running` and `pc = cutPc` to the splice bridge and Phase 2, and reuses Phase-2
    safety's step-existence and `t_cut` proofs on the real run. -/
@[expose] def SingleValueDeclassPhasesSplit (valOf : (p : Pub) → Sec p → List (BitVec 8))
    (cutPc : BitVec 64) (copies : List SliceCopy)
    (CutInv : envM.Oracle → CallEnv → envM.PubState → Layout → (p : Pub) →
      Sec p → SepProp → State → State → Prop)
    (PostSpliceInv : envM.Oracle → CallEnv → envM.PubState → Layout → (p : Pub) →
      List (BitVec 8) → Sec p → SepProp → State → State → Prop) : Prop :=
  SingleValueDeclassSpec model envM codeLoaded entry_pc validLayout spec entryInv valOf cutPc
    copies CutInv PostSpliceInv fun oracle cenv envPub loc p t₁ bs t_cut t₂ exitEnv exitStatus =>
    (∀ (s₀ : Sec p) (R₀ : SepProp) (st₀ sCut : State) (tr₁ : List Effect),
      PostSpliceInv oracle cenv envPub loc p bs s₀ R₀ st₀ sCut →
      sCut.status = .Running → sCut.pc = cutPc → ctTrace? tr₁ = some t₁ →
      (∃ s', envM.step oracle tr₁ sCut s') ∧
      ∀ s', envM.step oracle tr₁ sCut s' →
        ctTrace? (model.stepEffects envM.prog sCut s') = some t_cut ∧
        ModelStepReaches model envM oracle
          (DeclassExitPost model st₀ (SubroutineStop st₀) exitEnv exitStatus ((t₁ ++ t_cut) ++ t₂))
          s' (tr₁ ++ model.stepEffects envM.prog sCut s')) ∧
    (∀ (s : Sec p) (R : SepProp) (st sCut : State) (tr₁ : List Effect) (s' : State),
      valOf p s = bs → PostSpliceInv oracle cenv envPub loc p bs s R st sCut →
      sCut.status = .Running → sCut.pc = cutPc → ctTrace? tr₁ = some t₁ →
      envM.step oracle tr₁ sCut s' →
      ModelStepReaches model envM oracle
        (DeclassExitPost model st (SubroutineOutcomeWith abi spec (loc, ⟨p, s⟩) R st)
          exitEnv exitStatus ((t₁ ++ t_cut) ++ t₂))
        s' (tr₁ ++ model.stepEffects envM.prog sCut s'))

/-- Unified single-pass phase obligations for a single `.value copies` cut at `cutPc`. -/
@[expose] def SingleValueDeclassPhases (valOf : (p : Pub) → Sec p → List (BitVec 8))
    (cutPc : BitVec 64) (copies : List SliceCopy)
    (CutInv : envM.Oracle → CallEnv → envM.PubState → Layout → (p : Pub) →
      Sec p → SepProp → State → State → Prop)
    (PostSpliceInv : envM.Oracle → CallEnv → envM.PubState → Layout → (p : Pub) →
      List (BitVec 8) → Sec p → SepProp → State → State → Prop) : Prop :=
  SingleValueDeclassSpec model envM codeLoaded entry_pc validLayout spec entryInv valOf cutPc
    copies CutInv PostSpliceInv fun oracle cenv envPub loc p t₁ bs t_cut t₂ exitEnv exitStatus =>
    ∀ (s : Sec p) (R : SepProp) (st sCut : State) (tr₁ : List Effect),
      PostSpliceInv oracle cenv envPub loc p bs s R st sCut →
      sCut.status = .Running → sCut.pc = cutPc → ctTrace? tr₁ = some t₁ →
      (∃ s', envM.step oracle tr₁ sCut s') ∧
      ∀ s', envM.step oracle tr₁ sCut s' →
        ctTrace? (model.stepEffects envM.prog sCut s') = some t_cut ∧
        ModelStepReaches model envM oracle
          (DeclassExitPost model st
            (fun sf => SubroutineStop st sf ∧
              (valOf p s = bs → SubroutineOutcomeWith abi spec (loc, ⟨p, s⟩) R st sf))
            exitEnv exitStatus ((t₁ ++ t_cut) ++ t₂))
          s' (tr₁ ++ model.stepEffects envM.prog sCut s')

end PhaseDefs

section PhaseThms

variable {Layout Pub : Type} {Sec Out : Pub → Type}
  {model : LeakageModel} {envM : EnvModel} {abi : AbiPolicy}
  {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
  {validLayout : BitVec 64 → Layout → Pub → Prop}
  {spec : Spec (Layout × Sigma Sec)} {entryInv : State → Prop}

/-- General multi-cut compositional constructor: combines a shared site-avoiding preamble
    `ModelStepReaches` phase with arbitrary real/spliced `DeclassReaches` tails consuming `vs`
    across `sites`. -/
theorem subroutine_ct_declass_of_phases {leak : (p : Pub) → Sec p → List Declass} (sites : CutMap)
    (MidInv : envM.Oracle → CallEnv → envM.PubState → Layout → (p : Pub) →
      Sec p → SepProp → State → State → Prop)
    (hphases : MultiCutDeclassPhases model envM abi codeLoaded entry_pc validLayout spec
      entryInv leak sites MidInv) :
    subroutine_ct_declass_with model envM abi codeLoaded entry_pc validLayout spec leak entryInv := by
  refine ⟨sites, fun oracle hval cenv envPub loc p hloc vs hvs => ?_⟩
  obtain ⟨t_pre, ht_pre_av, hpre, htail⟩ := hphases oracle hval cenv envPub loc p hloc
  obtain ⟨t_tail, exitEnv, exitStatus, hreal, hsim⟩ := htail vs hvs
  refine ⟨t_pre ++ t_tail, exitEnv, exitStatus, ?_, ?_⟩
  · intro s R st hleak hOk hpub hPre
    exact DeclassReaches.bind_avoiding (t_pfx := []) (t_suf := t_pre) rfl ht_pre_av
      (fun _ _ hd => by simpa using hd.2) (hpre s R st hOk hpub hPre)
      (fun st_mid tr_pre ⟨hMid, htr⟩ => hreal s R st st_mid tr_pre hleak hMid htr)
  · intro s₀ R₀ st₀ hOk₀ hpub₀ hPre₀
    exact DeclassReaches.bind_avoiding (t_pfx := []) (t_suf := t_pre) rfl ht_pre_av
      (fun _ _ hd => by simpa using hd.2) (hpre s₀ R₀ st₀ hOk₀ hpub₀ hPre₀)
      (fun st₀_mid tr_pre ⟨hMid, htr⟩ => hsim s₀ R₀ st₀ st₀_mid tr_pre hMid htr)

/-- Compositional single-`.branch` cut theorem (split-pass form), derived via
    `subroutine_ct_declass_of_phases` and `DeclassReaches.branchCut`. -/
theorem subroutine_ct_declass_single_branch_split {bOf : (p : Pub) → Sec p → Bool}
    (cutPc : BitVec 64) (invert : Bool)
    (CutInv : envM.Oracle → CallEnv → envM.PubState → Layout → (p : Pub) →
      Sec p → SepProp → State → State → Prop)
    (hphases : SingleBranchDeclassPhasesSplit model envM abi codeLoaded entry_pc validLayout spec
      entryInv bOf cutPc invert CutInv) :
    subroutine_ct_declass_with model envM abi codeLoaded entry_pc validLayout spec
      (fun p s => [.bit (bOf p s)]) entryInv := by
  refine subroutine_ct_declass_of_phases [(cutPc, .branch invert)]
    (fun oracle cenv envPub loc p s R st st_cut =>
      CutInv oracle cenv envPub loc p s R st st_cut ∧
      st_cut.status = .Running ∧ st_cut.pc = cutPc ∧
      ∃ inst actual offset,
        envM.prog.fetchState st_cut = some inst ∧
        condBranchInfo? st_cut inst = some (actual, offset) ∧
        actual = (bOf p s != invert))
    fun oracle hval cenv envPub loc p hloc => ?_
  obtain ⟨t₁, ht₁_av, hP1, hP2⟩ := hphases oracle hval cenv envPub loc p hloc
  refine ⟨t₁, ht₁_av, fun s R st hOk hpub hPre =>
    (hP1 s R st hOk hpub hPre).mono fun _ _ ⟨hCut, hrun, hpc, hbr, htr⟩ =>
      ⟨⟨hCut, hrun, hpc, hbr⟩, htr⟩, ?_⟩
  rintro vs ⟨sWit, rfl⟩
  obtain ⟨t_cut, t₂, exitEnv, exitStatus, ht₂_av, hP2_safe, hP2_real⟩ :=
    hP2 (bOf p sWit) ⟨sWit, rfl⟩
  refine ⟨t_cut ++ t₂, exitEnv, exitStatus, ?_, ?_⟩
  · intro s R st st_cut tr₁ hleak ⟨hCut, hrun, hpc, inst, actual, offset, hfetch, hbr, hact⟩ htr₁
    have hb : bOf p s = bOf p sWit := by simpa using hleak
    refine DeclassReaches.branchCut (invert := invert) hrun hpc (by simp [CutMap.lookup]) hfetch hbr
      (fun _ => hact.trans (by rw [hb])) ?_
    have heff := (hP2_safe s R st st_cut tr₁ inst actual offset hCut hrun hpc hfetch hbr hact htr₁).1
    exact (DeclassReaches.of_modelStepReaches_ctTrace_avoiding
      (ctTrace?_append_some htr₁ heff) ht₂_av (fun _ _ hd => hd.2.2.2)
      (hP2_real s R st st_cut tr₁ inst actual offset hb hCut hrun hpc hfetch hbr hact htr₁)).mono
      fun _ _ hd => ⟨hd.1, hd.2.1, hd.2.2.1, by simpa [List.append_assoc] using hd.2.2.2⟩
  · intro s₀ R₀ st₀ st₀_cut tr₁ ⟨hCut, hrun, hpc, inst, actual, offset, hfetch, hbr, hact⟩ htr₁
    refine DeclassReaches.branchCut (invert := invert) hrun hpc (by simp [CutMap.lookup]) hfetch hbr
      (fun h => by cases h) ?_
    rcases hP2_safe s₀ R₀ st₀ st₀_cut tr₁ inst actual offset hCut hrun hpc hfetch hbr hact htr₁ with
      ⟨heff, hreach⟩
    exact (DeclassReaches.of_modelStepReaches_ctTrace_avoiding
      (ctTrace?_append_some htr₁ heff) ht₂_av (fun _ _ hd => hd.2.2.2) hreach).mono
      fun _ _ hd => ⟨hd.1, hd.2.1, hd.2.2.1, by simpa [List.append_assoc] using hd.2.2.2⟩

/-- Compositional single-`.branch` cut theorem (unified single-pass form). -/
theorem subroutine_ct_declass_single_branch {bOf : (p : Pub) → Sec p → Bool}
    (cutPc : BitVec 64) (invert : Bool)
    (CutInv : envM.Oracle → CallEnv → envM.PubState → Layout → (p : Pub) →
      Sec p → SepProp → State → State → Prop)
    (hphases : SingleBranchDeclassPhases model envM abi codeLoaded entry_pc validLayout spec
      entryInv bOf cutPc invert CutInv) :
    subroutine_ct_declass_with model envM abi codeLoaded entry_pc validLayout spec
      (fun p s => [.bit (bOf p s)]) entryInv := by
  refine subroutine_ct_declass_single_branch_split cutPc invert CutInv
    fun oracle hval cenv envPub loc p hloc => ?_
  obtain ⟨t₁, ht₁_av, hP1, hP2⟩ := hphases oracle hval cenv envPub loc p hloc
  refine ⟨t₁, ht₁_av, hP1, fun b hb => ?_⟩
  obtain ⟨t_cut, t₂, exitEnv, exitStatus, ht₂_av, hP2_all⟩ := hP2 b hb
  exact ⟨t_cut, t₂, exitEnv, exitStatus, ht₂_av,
    fun s₀ R₀ st₀ st₀_cut tr₁ inst actual offset hCut hrun hpc hfetch hbr hact htr₁ =>
      let ⟨heff, hreach⟩ := hP2_all s₀ R₀ st₀ st₀_cut tr₁ inst actual offset hCut hrun hpc hfetch hbr hact htr₁
      ⟨heff, hreach.mono fun _ _ hd => ⟨hd.1.1, hd.2.1, hd.2.2.1, hd.2.2.2⟩⟩,
    fun s R st st_cut tr₁ inst actual offset hbeq hCut hrun hpc hfetch hbr hact htr₁ =>
      (hP2_all s R st st_cut tr₁ inst actual offset hCut hrun hpc hfetch hbr hact htr₁).2.mono
        fun _ _ hd => ⟨hd.1.2 hbeq, hd.2.1, hd.2.2.1, hd.2.2.2⟩⟩

/-- Top-level `ComputesCTDeclass` wrapper for a single `.branch` declassification cut. -/
theorem computesCTDeclass_of_single_branch {f : (p : Pub) → Sec p → Out p}
    {bOf : (p : Pub) → Sec p → Bool} {enc : FnEncoding Layout Pub Sec Out}
    (cutPc : BitVec 64) (invert : Bool)
    (htot : enc.TotalOnSecrets model envM codeLoaded entry_pc entryInv)
    (CutInv : envM.Oracle → CallEnv → envM.PubState → Layout → (p : Pub) →
      Sec p → SepProp → State → State → Prop)
    (hphases : SingleBranchDeclassPhases model envM abi codeLoaded entry_pc enc.validLayout
      (enc.toSpec f) entryInv bOf cutPc invert CutInv) :
    ComputesCTDeclass model envM codeLoaded entry_pc f (fun p s => [.bit (bOf p s)]) enc abi
      entryInv :=
  ⟨htot, subroutine_ct_declass_single_branch cutPc invert CutInv hphases⟩

/-- Compositional single-`.value` cut theorem (split-pass form), derived via
    `subroutine_ct_declass_of_phases` and `DeclassReaches.valueCut`. -/
theorem subroutine_ct_declass_single_value_split {valOf : (p : Pub) → Sec p → List (BitVec 8)}
    (cutPc : BitVec 64) (copies : List SliceCopy)
    (CutInv : envM.Oracle → CallEnv → envM.PubState → Layout → (p : Pub) →
      Sec p → SepProp → State → State → Prop)
    (PostSpliceInv : envM.Oracle → CallEnv → envM.PubState → Layout → (p : Pub) →
      List (BitVec 8) → Sec p → SepProp → State → State → Prop)
    (hphases : SingleValueDeclassPhasesSplit model envM abi codeLoaded entry_pc validLayout spec
      entryInv valOf cutPc copies CutInv PostSpliceInv) :
    subroutine_ct_declass_with model envM abi codeLoaded entry_pc validLayout spec
      (fun p s => [.bytes (valOf p s)]) entryInv := by
  refine subroutine_ct_declass_of_phases [(cutPc, .value copies)]
    (fun oracle cenv envPub loc p s R st st_cut =>
      CutInv oracle cenv envPub loc p s R st st_cut ∧
      st_cut.status = .Running ∧ st_cut.pc = cutPc)
    fun oracle hval cenv envPub loc p hloc => ?_
  obtain ⟨t₁, ht₁_av, hP1, hP2⟩ := hphases oracle hval cenv envPub loc p hloc
  refine ⟨t₁, ht₁_av, fun s R st hOk hpub hPre =>
    (hP1 s R st hOk hpub hPre).mono fun _ _ ⟨hCut, hrun, hpc, htr⟩ => ⟨⟨hCut, hrun, hpc⟩, htr⟩, ?_⟩
  rintro vs ⟨sWit, rfl⟩
  obtain ⟨t_cut, t₂, exitEnv, exitStatus, ht₂_av, ⟨hchkReal, hspDummy⟩, hP2_safe, hP2_real⟩ :=
    hP2 (valOf p sWit) ⟨sWit, rfl⟩
  refine ⟨t_cut ++ t₂, exitEnv, exitStatus, ?_, ?_⟩
  · intro s R st st_cut tr₁ hleak ⟨hCut, hrun, hpc⟩ htr₁
    have hbs : valOf p s = valOf p sWit := by simpa using hleak
    rcases hchkReal s R st st_cut hbs hCut hrun hpc with ⟨hchk, hPost⟩
    rcases hP2_safe s R st st_cut tr₁ hPost hrun hpc htr₁ with ⟨hprog, hstepSafe⟩
    refine DeclassReaches.valueCut hrun hpc (by simp [CutMap.lookup]) ⟨hchk, rfl⟩ hprog
      fun s' hs' => ?_
    exact (DeclassReaches.of_modelStepReaches_ctTrace_avoiding
      (ctTrace?_append_some htr₁ (hstepSafe s' hs').1) ht₂_av (fun _ _ hd => hd.2.2.2)
      (hP2_real s R st st_cut tr₁ s' hbs hPost hrun hpc htr₁ hs')).mono
      fun _ _ hd => ⟨hd.1, hd.2.1, hd.2.2.1, by simpa [List.append_assoc] using hd.2.2.2⟩
  · intro s₀ R₀ st₀ st₀_cut tr₁ ⟨hCut, hrun, hpc⟩ htr₁
    rcases hspDummy s₀ R₀ st₀ st₀_cut hCut hrun hpc with ⟨sCut, hsp, hPost⟩
    have hpr := spliceCopies?_preserves hsp
    rcases hP2_safe s₀ R₀ st₀ sCut tr₁ hPost (hpr.status.trans hrun) (hpr.pc.trans hpc) htr₁ with
      ⟨hprog, hstepSafe⟩
    refine DeclassReaches.valueCut hrun hpc (by simp [CutMap.lookup]) hsp hprog fun s' hs' => ?_
    rcases hstepSafe s' hs' with ⟨heff, hreach⟩
    exact (DeclassReaches.of_modelStepReaches_ctTrace_avoiding
      (ctTrace?_append_some htr₁ heff) ht₂_av (fun _ _ hd => hd.2.2.2) hreach).mono
      fun _ _ hd => ⟨hd.1, hd.2.1, hd.2.2.1, by simpa [List.append_assoc] using hd.2.2.2⟩

/-- Compositional single-`.value` cut theorem (unified single-pass form). -/
theorem subroutine_ct_declass_single_value {valOf : (p : Pub) → Sec p → List (BitVec 8)}
    (cutPc : BitVec 64) (copies : List SliceCopy)
    (CutInv : envM.Oracle → CallEnv → envM.PubState → Layout → (p : Pub) →
      Sec p → SepProp → State → State → Prop)
    (PostSpliceInv : envM.Oracle → CallEnv → envM.PubState → Layout → (p : Pub) →
      List (BitVec 8) → Sec p → SepProp → State → State → Prop)
    (hphases : SingleValueDeclassPhases model envM abi codeLoaded entry_pc validLayout spec
      entryInv valOf cutPc copies CutInv PostSpliceInv) :
    subroutine_ct_declass_with model envM abi codeLoaded entry_pc validLayout spec
      (fun p s => [.bytes (valOf p s)]) entryInv := by
  refine subroutine_ct_declass_single_value_split cutPc copies CutInv PostSpliceInv
    fun oracle hval cenv envPub loc p hloc => ?_
  obtain ⟨t₁, ht₁_av, hP1, hP2⟩ := hphases oracle hval cenv envPub loc p hloc
  refine ⟨t₁, ht₁_av, hP1, fun bs hbs => ?_⟩
  obtain ⟨t_cut, t₂, exitEnv, exitStatus, ht₂_av, hbridge, hP2_all⟩ := hP2 bs hbs
  exact ⟨t_cut, t₂, exitEnv, exitStatus, ht₂_av, hbridge,
    fun s₀ R₀ st₀ sCut tr₁ hPost hrun hpc htr₁ =>
      let ⟨hprog, hstep⟩ := hP2_all s₀ R₀ st₀ sCut tr₁ hPost hrun hpc htr₁
      ⟨hprog, fun s' hs' =>
        let ⟨heff, hreach⟩ := hstep s' hs'
        ⟨heff, hreach.mono fun _ _ hd => ⟨hd.1.1, hd.2.1, hd.2.2.1, hd.2.2.2⟩⟩⟩,
    fun s R st sCut tr₁ s' hveq hPost hrun hpc htr₁ hs' =>
      ((hP2_all s R st sCut tr₁ hPost hrun hpc htr₁).2 s' hs').2.mono
        fun _ _ hd => ⟨hd.1.2 hveq, hd.2.1, hd.2.2.1, hd.2.2.2⟩⟩

/-- Top-level `ComputesCTDeclass` wrapper for a single `.value` declassification cut. -/
theorem computesCTDeclass_of_single_value {f : (p : Pub) → Sec p → Out p}
    {valOf : (p : Pub) → Sec p → List (BitVec 8)} {enc : FnEncoding Layout Pub Sec Out}
    (cutPc : BitVec 64) (copies : List SliceCopy)
    (htot : enc.TotalOnSecrets model envM codeLoaded entry_pc entryInv)
    (CutInv : envM.Oracle → CallEnv → envM.PubState → Layout → (p : Pub) →
      Sec p → SepProp → State → State → Prop)
    (PostSpliceInv : envM.Oracle → CallEnv → envM.PubState → Layout → (p : Pub) →
      List (BitVec 8) → Sec p → SepProp → State → State → Prop)
    (hphases : SingleValueDeclassPhases model envM abi codeLoaded entry_pc enc.validLayout
      (enc.toSpec f) entryInv valOf cutPc copies CutInv PostSpliceInv) :
    ComputesCTDeclass model envM codeLoaded entry_pc f (fun p s => [.bytes (valOf p s)]) enc abi
      entryInv :=
  ⟨htot, subroutine_ct_declass_single_value cutPc copies CutInv PostSpliceInv hphases⟩

end PhaseThms

end PhaseTheorems

end AtomSep.Effects
